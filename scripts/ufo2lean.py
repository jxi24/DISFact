#!/usr/bin/env python3
"""ufo2lean.py — generate the Lean model file of DISFact's Feynman rules from a UFO model.

Agent N, decision 1B (NOTES/plan-wave3.md). Usage:

    python3 -I scripts/ufo2lean.py UFO_DIR [-o DISFact/Graphs/Model/SM.lean] [--source TEXT]

What it does
------------
* Reads the UFO files `particles.py`, `parameters.py`, `couplings.py`, `lorentz.py`,
  `vertices.py` and `__init__.py` with Python's `ast` module.  **The UFO code is never executed**
  (no import, no exec): only literal constructor calls `Particle(...)`, `Coupling(...)`,
  `Lorentz(...)`, `Vertex(...)`, `Parameter(...)` are read, and their expression strings are
  parsed as expressions and translated node by node.  Anything outside the supported subset is an
  error, never silently dropped.
* Keeps the tree-level QCD + photon vertices of NOTES/questions.md Q4: every vertex whose
  particles are all among {gluon, photon, gluon ghost/antighost, quarks}, and which contains a
  gluon, a gluon ghost or a photon.  Quark masses are set to zero (Q4); no mass enters these
  vertices anyway, which the script checks (only the parameters `G` and `ee` may appear in their
  couplings).
* Emits a Lean file with:
  - the couplings `GC_n` as functions of the real parameters `G` (g_s) and `ee` (e);
  - the Lorentz structures as functions of the Lorentz slots `x : Fin n → V` (an index contracted
    with the vector `x i`) and the outgoing momenta `p : Fin n → V`, through a metric
    `g : LinearMap.BilinForm ℂ V`; the fermion structure `Gamma(μ,2,1)` becomes a
    `Chain.DiracWord` (`slash (x μ)`);
  - the colour structures with the explicit SU(3) generators `SU3.su3` (`T`, `f`, `Identity`);
  - one definition per UFO vertex (sum over its (colour, Lorentz) coupling entries);
  - the parameter `G` as a function of `aS` (as in the UFO);
  - equalities between vertices that differ only by flavour, proved by `rfl`.
* Appends a fixed, hand-written block (`TEMPLATE_Q4`) with the propagators (Q4, Q5: general ξ)
  and the eikonal / Wilson-line rules (Q7).  This block is **not** derived from the UFO; it is
  part of the reviewed script.
* The header names the UFO source, its version strings and the SHA-256 of every file read.

The generated file is checked in and compiled by `lake build`; it contains no `axiom`,
`implemented_by`, `native_decide` or `sorry`.  The script is a code generator only: everything
it asserts is re-proved by Lean (see also the hand-written checks in `Model/SMChecks.lean`).
"""

from __future__ import annotations

import argparse
import ast
import hashlib
import pathlib
import sys
from fractions import Fraction

GENERATOR_VERSION = "1"

# --------------------------------------------------------------------------------------------
# Reading the UFO with ast (no execution)
# --------------------------------------------------------------------------------------------


def literal(node: ast.AST):
    """Evaluate a literal (str, number, list, dict, tuple, P.x / L.x / C.x attribute)."""
    if isinstance(node, ast.Attribute) and isinstance(node.value, ast.Name):
        return ("ref", node.value.id, node.attr)
    if isinstance(node, ast.List):
        return [literal(e) for e in node.elts]
    if isinstance(node, ast.Tuple):
        return tuple(literal(e) for e in node.elts)
    if isinstance(node, ast.Dict):
        return {literal(k): literal(v) for k, v in zip(node.keys, node.values)}
    return ast.literal_eval(node)


def read_objects(path: pathlib.Path, ctor: str) -> dict[str, dict]:
    """All top-level `NAME = ctor(key = literal, ...)` assignments of a UFO file."""
    tree = ast.parse(path.read_text(), filename=str(path))
    out = {}
    for stmt in tree.body:
        if (isinstance(stmt, ast.Assign) and len(stmt.targets) == 1
                and isinstance(stmt.targets[0], ast.Name)
                and isinstance(stmt.value, ast.Call)
                and isinstance(stmt.value.func, ast.Name) and stmt.value.func.id == ctor):
            kw = {}
            for k in stmt.value.keywords:
                try:
                    kw[k.arg] = literal(k.value)
                except ValueError:
                    kw[k.arg] = None  # non-literal fields (e.g. widths) are not used
            out[stmt.targets[0].id] = kw
    return out


def read_init_strings(path: pathlib.Path) -> dict[str, str]:
    tree = ast.parse(path.read_text(), filename=str(path))
    out = {}
    for stmt in tree.body:
        if (isinstance(stmt, ast.Assign) and len(stmt.targets) == 1
                and isinstance(stmt.targets[0], ast.Name)
                and isinstance(stmt.value, ast.Constant) and isinstance(stmt.value.value, str)):
            out[stmt.targets[0].id] = stmt.value.value
    return out


class UnsupportedError(Exception):
    pass


# --------------------------------------------------------------------------------------------
# Expression translators
# --------------------------------------------------------------------------------------------


def num(value) -> str:
    f = Fraction(str(value)) if isinstance(value, float) else Fraction(value)
    if f.denominator == 1:
        return f"({f.numerator} : ℂ)"
    return f"(({f.numerator} : ℂ) / {f.denominator})"


def binop(op: ast.operator) -> str:
    table = {ast.Add: "+", ast.Sub: "-", ast.Mult: "*", ast.Div: "/"}
    for k, v in table.items():
        if isinstance(op, k):
            return v
    raise UnsupportedError(f"operator {type(op).__name__}")


def coupling_expr(src: str, params: dict[str, str]) -> str:
    """Translate a UFO coupling/parameter value string into a Lean `ℂ` expression."""

    def go(n: ast.AST) -> str:
        if isinstance(n, ast.Expression):
            return go(n.body)
        if isinstance(n, ast.Constant) and isinstance(n.value, (int, float)):
            return num(n.value)
        if isinstance(n, ast.Name):
            if n.id not in params:
                raise UnsupportedError(f"parameter {n.id!r} in {src!r}")
            return params[n.id]
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id == "complex":
            args = [ast.literal_eval(a) for a in n.args]
            if args == [0, 1]:
                return "Complex.I"
            raise UnsupportedError(f"complex{tuple(args)}")
        if (isinstance(n, ast.Call) and isinstance(n.func, ast.Attribute)
                and isinstance(n.func.value, ast.Name) and n.func.value.id == "cmath"
                and n.func.attr == "sqrt" and len(n.args) == 1):
            return f"((Real.sqrt ({go_real(n.args[0])}) : ℝ) : ℂ)"
        if isinstance(n, ast.UnaryOp) and isinstance(n.op, ast.USub):
            return f"(-{go(n.operand)})"
        if isinstance(n, ast.BinOp) and isinstance(n.op, ast.Pow):
            e = n.right
            if isinstance(e, ast.Constant) and isinstance(e.value, int) and e.value >= 0:
                return f"({go(n.left)} ^ {e.value})"
            raise UnsupportedError(f"non-natural power in {src!r}")
        if isinstance(n, ast.BinOp):
            return f"({go(n.left)} {binop(n.op)} {go(n.right)})"
        raise UnsupportedError(f"{ast.dump(n)} in {src!r}")

    def go_real(n: ast.AST) -> str:
        # arguments of cmath.sqrt: real parameters and cmath.pi only
        if isinstance(n, ast.Name) and n.id in params_real:
            return params_real[n.id]
        if (isinstance(n, ast.Attribute) and isinstance(n.value, ast.Name)
                and n.value.id == "cmath" and n.attr == "pi"):
            return "Real.pi"
        raise UnsupportedError(f"sqrt argument {ast.dump(n)} in {src!r}")

    params_real = {"aS": "aS"} if "aS" in params else {}
    return go(ast.parse(src, mode="eval"))


def lorentz_expr(src: str, nslots: int) -> tuple[str, str]:
    """Translate a UFO Lorentz structure.  Returns (kind, lean) with kind 'boson' (a `ℂ` built
    from the metric `g`, slots `x` and momenta `p`) or 'fermion' (a `DiracWord`)."""
    tree = ast.parse(src, mode="eval").body

    def idx(a: ast.AST, what: str) -> int:
        v = ast.literal_eval(a)
        if not isinstance(v, int) or not (1 <= v <= nslots):
            raise UnsupportedError(f"{what} index {v!r} in Lorentz {src!r} (contracted indices "
                                   "are not supported)")
        return v - 1

    if (isinstance(tree, ast.Call) and isinstance(tree.func, ast.Name)
            and tree.func.id == "Gamma"):
        mu, i, j = (ast.literal_eval(a) for a in tree.args)
        if (i, j) != (2, 1):
            raise UnsupportedError(f"Gamma spinor indices {(i, j)} in {src!r}")
        return "fermion", f"Chain.DiracWord.slash (x {idx(tree.args[0], 'Lorentz')})"

    def go(n: ast.AST) -> str:
        if isinstance(n, ast.Constant) and isinstance(n.value, (int, float)):
            return num(n.value)
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name):
            f = n.func.id
            if f == "P" and len(n.args) == 2:
                return f"g (x {idx(n.args[0], 'Lorentz')}) (p {idx(n.args[1], 'particle')})"
            if f == "Metric" and len(n.args) == 2:
                return f"g (x {idx(n.args[0], 'Lorentz')}) (x {idx(n.args[1], 'Lorentz')})"
            raise UnsupportedError(f"Lorentz function {f} in {src!r}")
        if isinstance(n, ast.UnaryOp) and isinstance(n.op, ast.USub):
            return f"(-{go(n.operand)})"
        if isinstance(n, ast.BinOp):
            return f"({go(n.left)} {binop(n.op)} {go(n.right)})"
        raise UnsupportedError(f"{ast.dump(n)} in Lorentz {src!r}")

    return "boson", go(tree)


def color_expr(src: str, nslots: int) -> tuple[str, str]:
    """Translate a UFO colour structure.  Returns (kind, lean): 'matrix' (a 3×3 matrix acting
    along the quark line, spinor-like indices (2, 1)) or 'scalar' (a `ℂ` built from `f`)."""
    tree = ast.parse(src, mode="eval").body

    def args(n: ast.Call) -> list[int]:
        return [ast.literal_eval(a) for a in n.args]

    if isinstance(tree, ast.Call) and isinstance(tree.func, ast.Name):
        if tree.func.id == "Identity" and args(tree) == [1, 2]:
            return "matrix", "(1 : Matrix (Fin 3) (Fin 3) ℂ)"
        if tree.func.id == "T":
            a, i, j = args(tree)
            if (i, j) != (2, 1) or not (1 <= a <= nslots):
                raise UnsupportedError(f"colour {src!r}")
            return "matrix", f"SU3.su3.t (a {a - 1})"

    # products of structure constants, negative labels summed over the adjoint
    factors: list[list[int]] = []

    def collect(n: ast.AST):
        if isinstance(n, ast.BinOp) and isinstance(n.op, ast.Mult):
            collect(n.left)
            collect(n.right)
        elif isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id == "f":
            factors.append(args(n))
        else:
            raise UnsupportedError(f"colour {src!r}")

    collect(tree)
    dummies = sorted({k for fa in factors for k in fa if k < 0}, reverse=True)

    def lab(k: int) -> str:
        if k > 0:
            if k > nslots:
                raise UnsupportedError(f"colour {src!r}")
            return f"(a {k - 1})"
        return f"e{-k}"

    body = " * ".join(f"SU3.su3.structConst {' '.join(lab(k) for k in fa)}" for fa in factors)
    for k in dummies:
        body = f"∑ e{-k}, {body}"
    return "scalar", f"({body})"


# --------------------------------------------------------------------------------------------
# Selection
# --------------------------------------------------------------------------------------------

QUARKS = ["d", "u", "s", "c", "b", "t"]
GLUON, PHOTON, GHOST = "g", "a", "ghG"


def particle_table(parts: dict[str, dict]) -> dict[str, dict]:
    """Map Python names (P.x) to particle records, with the antiparticle flag."""
    table = {}
    for pyname, kw in parts.items():
        table[pyname] = dict(kw, anti=False)
    return table


def classify(pyname: str, ptab: dict) -> str | None:
    """'q:<flavour>', 'qbar:<flavour>', 'g', 'a', 'gh', 'ghbar' or None."""
    if pyname.endswith("__tilde__"):
        base = pyname[: -len("__tilde__")]
        if base in QUARKS:
            return f"qbar:{base}"
        if base == GHOST:
            return "ghbar"
        return None
    if pyname in QUARKS:
        return f"q:{pyname}"
    return {GLUON: "g", PHOTON: "a", GHOST: "gh"}.get(pyname)


# --------------------------------------------------------------------------------------------
# Lean emission
# --------------------------------------------------------------------------------------------

TEMPLATE_Q4 = r'''
/-! ## Propagators and Wilson-line rules (NOT from the UFO)

Written from the decided conventions `NOTES/questions.md` Q4, Q5 and Q7 (this block is a fixed
part of `scripts/ufo2lean.py`, reviewed with it). Denominators `1/(p² ± i0)` and
`1/(n·p ± i0)` are kept apart from the numerators; their `i0` side is `Chain.i0Sign`. Right of
the cut every scalar factor is complex conjugated (`Chain.sideConj`). -/

/-- **[N.P1] Massless quark propagator numerator** (Q4: `i(p̸ + m)/(p² − m² + i0)`, `m = 0`):
the Dirac word `p̸`, with `p` along the fermion flow; the factor `i` (left) or `−i` (right) is
carried by `Chain.LineElem.prop`. -/
def quarkPropWord (p : V) : Chain.DiracWord V := Chain.DiracWord.slash p

/-- **[N.P1]** The quark propagator element on a side of the cut. -/
def quarkProp (left : Bool) (p : V) : Chain.LineElem V := Chain.LineElem.prop left p

/-- **[N.P2] Gluon propagator numerator in general covariant gauge** (Q5:
`−i δ^{ab} [g^{μν} − (1 − ξ) k^μ k^ν / k²] / (k² + i0)`), contracted with the slots `x, y`, left
of the cut; conjugated on the right. Colour `δ^{ab}` is left to the caller. At `k² = 0` the
`ξ`-term is `0` by Lean's `x / 0 = 0` (only `ξ = 1` is used there). -/
noncomputable def gluonPropNum (g : LinearMap.BilinForm ℂ V) (left : Bool) (ξ : ℝ)
    (k x y : V) : ℂ :=
  Chain.sideConj left (-Complex.I) * (g x y - (1 - (ξ : ℂ)) * g k x * g k y / g k k)

/-- **[N.P3] Ghost propagator numerator** (from `L_gh = −c̄ ∂^μ D_μ c`, Q4: `i δ^{ab}/(p² + i0)`),
left of the cut; conjugated on the right. -/
noncomputable def ghostPropNum (left : Bool) : ℂ := Chain.sideConj left Complex.I

/-- **[N.P4] Feynman denominator** `p² ± iδ` (`+` left, `−` right of the cut), `δ → 0⁺` taken by
the evaluator. -/
noncomputable def feynmanDenom (left : Bool) (p2 : ℂ) (δ : ℝ) : ℂ :=
  p2 + (Chain.i0Sign left * δ : ℝ) * Complex.I

/-- **[N.W1] Eikonal (Wilson-line) vertex** (Q7, from `W = P exp(+i g_s ∫ n·A^a T^a)`):
`+i g_s T^a n^μ` left of the cut, `−i g_s T^a n^μ` right of the cut; the Lorentz slot `x` is
contracted with `n`. The colour factor `T^a` is returned separately by `eikonalColor`. -/
noncomputable def eikonalVertex (g : LinearMap.BilinForm ℂ V) (left : Bool) (G : ℝ)
    (n x : V) : ℂ :=
  Chain.sideConj left (Complex.I * G) * g n x

/-- **[N.W1]** Colour factor `T^a` of the eikonal vertex. -/
noncomputable def eikonalColor (a : Adj) : Matrix (Fin 3) (Fin 3) ℂ := SU3.su3.t a

/-- **[N.W2] Eikonal propagator** (Q7): `i/(n·p + iδ)` left of the cut, `−i/(n·p − iδ)` right of
the cut, `p` flowing along the line towards `+∞`, `δ → 0⁺` (`eikonalDenom`). -/
noncomputable def eikonalProp (left : Bool) (np δ : ℝ) : ℂ :=
  Chain.sideConj left Complex.I / ((np : ℂ) + (Chain.i0Sign left * δ : ℝ) * Complex.I)

/-! ## Counterterm vertices (NOT from the UFO; decision Q-H1, project lead 2026-12-03)

The UFO NLO counterterms are not used (Q4). The one-loop MS-bar counterterm vertices are
`ctQuark`: `+i δ₂ p̸` and `ctCurrent`: `+i e Q δ₁ γ^μ`, with **no** bare-coupling factor (the
per-`g²` factor is `μ^{2ε}` since B20, `g₀ = μ^ε Z_g g`; the H2 counterterms are `S_ε^j` × pure
pole and carry their own normalization). Right of the cut the explicit `i`, `e`, `Q` are conjugated;
the counterterm coefficients `δ₂(ε)`, `δ₁(ε)` are **not** conjugated, so that the value stays
meromorphic in complex `ε` (convention question Q-N1, `NOTES/questions.md`). -/

/-- **[N.CT1] Quark field counterterm** (Q-H1): `+i δ₂ p̸` left of the cut, `−i δ₂ p̸` right of
the cut, `p` along the fermion flow; colour `δ_{ij}`. -/
noncomputable def ctQuark (left : Bool) (δ₂ : ℂ) (p : V) : Chain.LineElem V :=
  Chain.LineElem.word
    (Chain.DiracWord.smul (Chain.sideConj left Complex.I * δ₂) (Chain.DiracWord.slash p))

/-- **[N.CT2] Electromagnetic current counterterm** (Q-H1): `+i e Q δ₁ γ^μ` left of the cut,
`−i e Q δ₁ γ^μ` right of the cut, the Lorentz slot `x`; colour `δ_{ij}`. -/
noncomputable def ctCurrent (left : Bool) (ee Q : ℝ) (δ₁ : ℂ) (x : V) : Chain.LineElem V :=
  Chain.LineElem.word
    (Chain.DiracWord.smul (Chain.sideConj left (Complex.I * ee * Q) * δ₁)
      (Chain.DiracWord.slash x))
'''


def emit(ufo: pathlib.Path, source: str) -> str:
    files = ["__init__.py", "particles.py", "parameters.py", "couplings.py", "lorentz.py",
             "vertices.py"]
    sha = {f: hashlib.sha256((ufo / f).read_bytes()).hexdigest() for f in files}
    init = read_init_strings(ufo / "__init__.py")
    first_lines = (ufo / "lorentz.py").read_text().splitlines()[:3]
    fr_line = next((l.strip("# ").strip() for l in first_lines if "FeynRules" in l), "unknown")

    parts = read_objects(ufo / "particles.py", "Particle")
    params = read_objects(ufo / "parameters.py", "Parameter")
    coups = read_objects(ufo / "couplings.py", "Coupling")
    lors = read_objects(ufo / "lorentz.py", "Lorentz")
    verts = read_objects(ufo / "vertices.py", "Vertex")
    ptab = particle_table(parts)

    # sanity checks on the particle content used (Q4, Q17)
    def need(pyname, spin, color):
        if pyname not in parts:
            raise UnsupportedError(f"particle {pyname} missing")
        if parts[pyname].get("spin") != spin or parts[pyname].get("color") != color:
            raise UnsupportedError(f"particle {pyname}: spin/colour "
                                   f"{parts[pyname].get('spin')}/{parts[pyname].get('color')}")
    need(GLUON, 3, 8)
    need(PHOTON, 3, 1)
    need(GHOST, -1, 8)
    for q in QUARKS:
        need(q, 2, 3)

    selected = []
    for vname, kw in verts.items():
        cls = [classify(r[2], ptab) for r in kw["particles"]]
        if any(c is None for c in cls):
            continue
        if not any(c in ("g", "a", "gh", "ghbar") for c in cls):
            continue
        selected.append((vname, kw, cls))
    selected.sort(key=lambda t: int(t[0].split("_")[1]))

    used_coups, used_lors = set(), set()
    for _, kw, _ in selected:
        for c in kw["couplings"].values():
            used_coups.add(c[2])
        for l in kw["lorentz"]:
            used_lors.add(l[2])

    pmap = {"G": "(G : ℂ)", "ee": "(ee : ℂ)"}
    out = []
    w = out.append
    w("/-")
    w("GENERATED FILE — DO NOT EDIT BY HAND.")
    w(f"Generated by scripts/ufo2lean.py (generator version {GENERATOR_VERSION}) from the UFO model")
    w(f"  source:  {source}")
    w(f"  UFO __author__ = {init.get('__author__', '?')!r}, __version__ = "
      f"{init.get('__version__', '?')!r}")
    w(f"  {fr_line}")
    w("  SHA-256 of the files read:")
    for f in files:
        w(f"    {sha[f]}  {f}")
    w("Regenerate with:")
    w("  python3 -I scripts/ufo2lean.py <UFO_DIR> -o DISFact/Graphs/Model/SM.lean --source '<…>'")
    w("-/")
    w("import DISFact.Graphs.FermionChain")
    w("")
    w("set_option linter.style.longLine false")
    w("set_option linter.unusedVariables false")
    w("")
    w("/-!")
    w("# Chapter 3 — Feynman rules of QCD + photon from the SM UFO (Agent N, decision 1B)")
    w("")
    w("Tree-level QCD and photon vertices for massless quarks (`NOTES/questions.md` Q4), generated")
    w("from the UFO named in the header. Conventions of the UFO format:")
    w("* all particles and all momenta `p i` are **outgoing** (UFO standard; verified by the")
    w("  tree-level Ward identity for `q q̄ → g g`, `scripts/oracle/ward_from_lean.py`, decision")
    w("  Q-UFO); `x i` is the Lorentz slot of particle `i` (its index")
    w("  contracted with the vector `x i`); `a i` is the adjoint colour label of particle `i`;")
    w("* a vertex is `∑ coupling · colour · Lorentz` over its UFO coupling entries;")
    w("* the fermion structure `Gamma(μ,2,1)` is the Dirac word `x̸_μ` along the quark line; the")
    w("  colour of a quark vertex is a `3 × 3` matrix along the same line (`T(a,2,1) = T^a`,")
    w("  `Identity(1,2) = 1`).")
    w("The couplings are the UFO's, as functions of `G = g_s` and `ee = e` (real). The checks that")
    w("these are the Q4 rules are in `DISFact/Graphs/Model/SMChecks.lean`. Propagators and the")
    w("Wilson-line rules (Q4, Q5, Q7) are appended at the end, not taken from the UFO.")
    w("-/")
    w("")
    w("namespace DISFact")
    w("")
    w("namespace Model.SM")
    w("")
    w("/-- **[N.M0]** Adjoint colour labels of SU(3). -/")
    w("abbrev Adj : Type := Fin (3 ^ 2 - 1)")
    w("")
    w("variable {V : Type*} [AddCommGroup V] [Module ℂ V]")
    w("")

    # parameter G(aS)
    if "G" in params:
        gval = params["G"]["value"]
        w(f"/-- **[N.M1] Strong coupling from `α_s`**, UFO parameter `G = {gval}`. -/")
        w(f"noncomputable def G_of_aS (aS : ℝ) : ℂ := {coupling_expr(gval, {'aS': 'aS'})}")
        w("")

    w("/-! ## Couplings -/")
    w("")
    for cname in sorted(used_coups, key=lambda s: int(s.split("_")[1])):
        kw = coups[cname]
        val = kw["value"]
        w(f"/-- **[N.GC.{cname}]** UFO coupling `{cname} = {val}`, order {kw.get('order')}. -/")
        w(f"noncomputable def {cname} (G ee : ℝ) : ℂ := {coupling_expr(val, pmap)}")
        w("")

    w("/-! ## Lorentz structures -/")
    w("")
    lkinds = {}
    for lname in sorted(used_lors):
        kw = lors[lname]
        n = len(kw["spins"])
        kind, body = lorentz_expr(kw["structure"], n)
        lkinds[lname] = kind
        w(f"/-- **[N.L.{lname}]** UFO Lorentz structure `{lname}`, spins {kw['spins']}:")
        w(f"`{kw['structure']}`. -/")
        if kind == "fermion":
            w(f"def {lname} (x : Fin {n} → V) : Chain.DiracWord V := {body}")
        else:
            w(f"def {lname} (g : LinearMap.BilinForm ℂ V) (x p : Fin {n} → V) : ℂ :=")
            w(f"  {body}")
        w("")

    w("/-! ## Vertices -/")
    w("")
    groups: dict[tuple, list[str]] = {}
    for vname, kw, cls in selected:
        n = len(cls)
        plist = " ".join(r[2] for r in kw["particles"])
        lnames = [l[2] for l in kw["lorentz"]]
        kinds = {lkinds[l] for l in lnames}
        if len(kinds) != 1:
            raise UnsupportedError(f"{vname}: mixed Lorentz kinds")
        kind = kinds.pop()
        cols = [color_expr(c, n) for c in kw["color"]]
        terms = sorted(kw["couplings"].items())
        if kind == "fermion":
            if len(terms) != 1 or cols[0][0] != "matrix":
                raise UnsupportedError(f"{vname}: fermion vertex with several terms")
            (ci, li), cref = terms[0]
            w(f"/-- **[N.V.{vname}]** UFO vertex `{vname}` ({plist}): coupling `{cref[2]}`,")
            w(f"Lorentz `{lnames[li]}`, colour `{kw['color'][ci]}`. As a fermion-line element on a")
            w("side of the cut (scalar conjugated on the right, `Chain.LineElem.vertex`). -/")
            w(f"noncomputable def {vname} (left : Bool) (G ee : ℝ) (x : Fin {n} → V) : "
              "Chain.LineElem V :=")
            slot = lorentz_expr(lors[lnames[li]]["structure"], n)[1].split("(x ")[1].rstrip(")")
            w(f"  Chain.LineElem.vertex left ({cref[2]} G ee) (x {slot})")
            w("")
            w(f"/-- **[N.V.{vname}]** Colour factor of `{vname}`: `{kw['color'][ci]}`. -/")
            w(f"noncomputable def {vname}_color (a : Fin {n} → Adj) : Matrix (Fin 3) (Fin 3) ℂ :=")
            w(f"  {cols[ci][1]}")
            w("")
            sig = ("fermion", tuple(kw["color"]), tuple(lnames), tuple(
                (k, v[2]) for k, v in terms), tuple(c.split(':')[0] for c in cls))
        else:
            if any(c[0] != "scalar" for c in cols):
                raise UnsupportedError(f"{vname}: bosonic vertex with matrix colour")
            body = " +\n    ".join(
                f"{cref[2]} G ee * {cols[ci][1]} * {lnames[li]} g x p" for (ci, li), cref in terms)
            w(f"/-- **[N.V.{vname}]** UFO vertex `{vname}` ({plist}): "
              + ", ".join(f"`{cref[2]}` · `{kw['color'][ci]}` · `{lnames[li]}`"
                          for (ci, li), cref in terms) + ". -/")
            w(f"noncomputable def {vname} (g : LinearMap.BilinForm ℂ V) (G ee : ℝ) "
              f"(a : Fin {n} → Adj) (x p : Fin {n} → V) : ℂ :=")
            w(f"  {body}")
            w("")
            sig = ("boson", vname)
        groups.setdefault(sig, []).append(vname)

    w("/-! ## Flavour independence -/")
    w("")
    for sig, names in groups.items():
        if sig[0] != "fermion" or len(names) < 2:
            continue
        ref = names[0]
        for other in names[1:]:
            w(f"/-- **[N.V.eq]** `{other}` and `{ref}` are the same rule (flavour independence). -/")
            w(f"theorem {other}_eq_{ref} {{W : Type*}} :")
            w(f"    ({other} : Bool → ℝ → ℝ → (Fin 3 → W) → Chain.LineElem W) = {ref} := rfl")
            w("")
            w(f"/-- **[N.V.eq]** `{other}_color` and `{ref}_color` agree. -/")
            w(f"theorem {other}_color_eq : {other}_color = {ref}_color := rfl")
            w("")

    # named aliases for the evaluator
    def find(pred):
        for vname, kw, cls in selected:
            if pred(cls):
                return vname
        raise UnsupportedError("vertex not found")

    def is_qq(cls, boson, up):
        fl = [c.split(":")[1] for c in cls if c.startswith("q")]
        return (sorted(c.split(":")[0] for c in cls) == sorted(["qbar", "q", boson])
                and fl and fl[0] in (("u", "c", "t") if up else ("d", "s", "b")))

    aliases = {
        "qqg": (find(lambda c: is_qq(c, "g", False)), "quark–gluon vertex `+i g_s γ^μ T^a`"),
        "qqaDown": (find(lambda c: is_qq(c, "a", False)),
                    "photon vertex of a down-type quark (`Q = −1/3`)"),
        "qqaUp": (find(lambda c: is_qq(c, "a", True)),
                  "photon vertex of an up-type quark (`Q = 2/3`)"),
        "ggg": (find(lambda c: sorted(c) == ["g", "g", "g"]), "three-gluon vertex"),
        "gggg": (find(lambda c: sorted(c) == ["g"] * 4), "four-gluon vertex"),
        "ghost": (find(lambda c: sorted(c) == ["g", "gh", "ghbar"]), "ghost–gluon vertex"),
    }
    w("/-! ## Named rules -/")
    w("")
    for alias, (vname, what) in aliases.items():
        w(f"/-- **[N.R.{alias}]** The {what}: UFO vertex `{vname}`. -/")
        w(f"noncomputable abbrev {alias} := @{vname}")
        w("")
        if vname + "_color" in "\n".join(out):
            w(f"/-- **[N.R.{alias}]** Colour factor of the {what}. -/")
            w(f"noncomputable abbrev {alias}_color := @{vname}_color")
            w("")

    w(TEMPLATE_Q4.strip("\n"))
    w("")
    w("end Model.SM")
    w("")
    w("end DISFact")
    w("")
    return "\n".join(out)


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("ufo", type=pathlib.Path)
    ap.add_argument("-o", "--output", type=pathlib.Path,
                    default=pathlib.Path("DISFact/Graphs/Model/SM.lean"))
    ap.add_argument("--source", default=None, help="human-readable origin of the UFO folder")
    a = ap.parse_args(argv)
    try:
        text = emit(a.ufo, a.source or str(a.ufo))
    except UnsupportedError as e:
        print(f"ufo2lean: unsupported UFO construct: {e}", file=sys.stderr)
        return 2
    # the generated file must not contain these anywhere (not even in comments)
    import re
    m = re.search(r"\b(axiom|implemented_by|native_decide|sorry|admit)\b", text)
    if m:
        print(f"ufo2lean: refusing to emit {m.group(0)!r}", file=sys.stderr)
        return 3
    a.output.parent.mkdir(parents=True, exist_ok=True)
    a.output.write_text(text)
    print(f"ufo2lean: wrote {a.output}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
