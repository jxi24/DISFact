#!/usr/bin/env python3
"""Check identical-leg transpositions in an all-outgoing MG5 SM UFO.

UFO Python is read as AST data. For vertices with repeated species, compare
the full tensor on a component basis with symbolic momenta and couplings,
then repeat at seeded random momentum and parameter values.
"""

from __future__ import annotations

import argparse
import ast
from functools import cache
from itertools import combinations, product
import operator
from pathlib import Path
import random
import sys

import sympy as sp
from sympy.physics.matrices import mgamma

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ufo2lean import read_objects


OPERATORS = {ast.Add: operator.add, ast.Sub: operator.sub, ast.Mult: operator.mul,
             ast.Div: operator.truediv, ast.Pow: operator.pow}
METRIC = (1, -1, -1, -1)
DIMENSIONS = {"lorentz": 4, "spinor": 4, "adjoint": 8, "fundamental": 3, None: 1}


def expression(node, name, call):
    """Translate the arithmetic subset without executing Python or SymPy strings."""
    if isinstance(node, ast.Constant) and type(node.value) in (int, float):
        return sp.Rational(str(node.value))
    if isinstance(node, ast.Name):
        return name(node.id)
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, (ast.UAdd, ast.USub)):
        value = expression(node.operand, name, call)
        return -value if isinstance(node.op, ast.USub) else value
    if isinstance(node, ast.BinOp) and type(node.op) in OPERATORS:
        return OPERATORS[type(node.op)](expression(node.left, name, call),
                                        expression(node.right, name, call))
    if isinstance(node, ast.Call) and not node.keywords:
        return call(ast.unparse(node.func), *(expression(x, name, call) for x in node.args))
    raise ValueError(f"unsupported expression: {ast.unparse(node)}")


def parse(src, name, call):
    return expression(ast.parse(src, mode="eval").body, name, call)


def unsupported_name(name):
    raise ValueError(f"unexpected tensor symbol {name}")


def coupling_call(name, *args):
    functions = {"complex": lambda re, im: re + sp.I * im,
                 "complexconjugate": sp.conjugate, "re": sp.re, "im": sp.im,
                 "cmath.sqrt": sp.sqrt}
    if name not in functions:
        raise ValueError(f"unsupported coupling function {name}")
    return functions[name](*args)


def particles(path):
    table = read_objects(path, "Particle")
    for statement in ast.parse(path.read_text(), filename=str(path)).body:
        match statement:
            case ast.Assign(
                targets=[ast.Name(id=alias)],
                value=ast.Call(func=ast.Attribute(value=ast.Name(id=base), attr="anti"),
                               args=[], keywords=[]),
            ):
                part = table[base]
                if part["name"] == part["antiname"]:
                    table[alias] = part
                else:
                    color = part["color"]
                    table[alias] = dict(
                        part, pdg_code=-part["pdg_code"], name=part["antiname"],
                        antiname=part["name"], color=-color if abs(color) == 3 else color,
                    )
    return table


@cache
def generators():
    """Fundamental SU(3) generators with tr(T^a T^b) = δ^{ab}/2."""
    one, i = sp.S.One, sp.I
    matrices = []
    for row, col in ((0, 1), (0, 2), (1, 2)):
        symmetric, antisymmetric = sp.zeros(3), sp.zeros(3)
        symmetric[row, col] = symmetric[col, row] = one / 2
        antisymmetric[row, col], antisymmetric[col, row] = -i / 2, i / 2
        matrices.extend((symmetric, antisymmetric))
    matrices.insert(2, sp.diag(1, -1, 0) / 2)
    matrices.append(sp.diag(1, 1, -2) / (2 * sp.sqrt(3)))
    return tuple(matrices)


@cache
def structure_constant(name, a, b, c):
    ta, tb, tc = (generators()[index] for index in (a, b, c))
    if name == "f":
        return sp.expand(2 * sp.trace((ta * tb - tb * ta) * tc) / sp.I)
    return sp.expand(2 * sp.trace((ta * tb + tb * ta) * tc))


@cache
def projector(chirality):
    return (sp.eye(4) + chirality * mgamma(5)) / 2


def tensors(sector, momenta):
    lorentz, spinor, adjoint, fundamental = "lorentz", "spinor", "adjoint", "fundamental"
    delta = operator.eq
    if sector == "color":
        return {
            "f": ((adjoint,) * 3, lambda *idx: structure_constant("f", *idx)),
            "d": ((adjoint,) * 3, lambda *idx: structure_constant("d", *idx)),
            "T": ((adjoint, fundamental, fundamental), lambda a, i, j: generators()[a][i, j]),
            "Epsilon": ((fundamental,) * 3, sp.LeviCivita),
            "EpsilonBar": ((fundamental,) * 3, sp.LeviCivita),
            "Identity": ((fundamental, fundamental), delta),
            "Identity8": ((adjoint, adjoint), delta),
        }
    return {
        "Metric": ((lorentz, lorentz), lambda i, j: METRIC[i] if i == j else 0),
        "P": ((lorentz, "momentum"), lambda mu, leg: momenta[leg - 1][mu]),
        "Gamma": ((lorentz, spinor, spinor), lambda mu, i, j: mgamma(mu)[i, j]),
        "ProjM": ((spinor, spinor), lambda i, j: projector(-1)[i, j]),
        "ProjP": ((spinor, spinor), lambda i, j: projector(1)[i, j]),
        "Identity": ((spinor, spinor), delta),
    }


def tensor_components(src, slots, primitives):
    """Expand each monomial with its own dummy sums and store nonzero components."""
    def tensor(name, *indices):
        if (name not in primitives or len(indices) != len(primitives[name][0])
                or any(not isinstance(idx, sp.Integer) for idx in indices)):
            raise ValueError(f"unsupported tensor call {name}{indices}")
        return sp.Function(name)(*indices)

    components = {}
    external_ranges = [range(DIMENSIONS[space]) for space in slots]
    expanded = sp.expand(parse(src, unsupported_name, tensor))
    for term in sp.Add.make_args(expanded):
        coefficient, factors = term.as_coeff_Mul()
        calls = []
        dummy = {}
        for factor, power in factors.as_powers_dict().items():
            if factor == 1:
                continue
            if not factor.is_Function or not isinstance(power, sp.Integer) or power < 1:
                raise ValueError(f"unsupported tensor factor {factor}**{power}")
            signature, component = primitives[factor.func.__name__]
            args = tuple(int(arg) for arg in factor.args)
            for label, space in zip(args, signature):
                if space == "momentum" and 1 <= label <= len(slots):
                    continue
                if space != "momentum" and 1 <= label <= len(slots) and slots[label - 1] == space:
                    continue
                if space != "momentum" and label < 0:
                    other, count = dummy.get(label, (space, 0))
                    if other == space:
                        dummy[label] = space, count + int(power)
                        continue
                raise ValueError(f"invalid {space} label {label} in {factor}")
            calls.append((signature, args, cache(component), int(power)))
        if any(count != 2 for _, count in dummy.values()):
            raise ValueError(f"dummy index must occur twice in {term}")
        dummy_ranges = [range(DIMENSIONS[space]) for space, _ in dummy.values()]
        contractions = []
        for values in product(*dummy_ranges):
            weight = coefficient
            for (space, _), value in zip(dummy.values(), values):
                if space == "lorentz":
                    weight *= METRIC[value]
            contractions.append((dict(zip(dummy, values)), weight))

        for indices in product(*external_ranges):
            for summed, weight in contractions:
                value = weight
                for signature, args, component, power in calls:
                    resolved = tuple(label if space == "momentum"
                                     else summed[label] if label < 0 else indices[label - 1]
                                     for label, space in zip(args, signature))
                    value *= component(*resolved) ** power
                    if value == 0:
                        break
                if value != 0:
                    components[indices] = components.get(indices, 0) + value
    return {indices: value for indices, value in components.items() if value != 0}


def vertex_components(entries, colors, lorentz):
    """Build the full sum at each (colour indices, Lorentz/spinor indices)."""
    out = {}
    for (i, j), coupling in entries.items():
        for c, color in colors[i].items():
            for x, kinematic in lorentz[j].items():
                out[c, x] = out.get((c, x), 0) + coupling * color * kinematic
    return {indices: value for indices, value in out.items() if value != 0}


def swap(values, i, j):
    return values[:i] + (values[j],) + values[i + 1:j] + (values[i],) + values[j + 1:]


def difference(original, at_swapped_momenta, i, j, sign):
    """Return a witness for V(swapped) - sign*V, or None for an identity."""
    swapped = {(swap(c, i, j), swap(x, i, j)): value
               for (c, x), value in at_swapped_momenta.items()}
    if sign == 1 and swapped == original:
        return None
    # Components outside the union of supports are zero on both sides.
    for key in dict.fromkeys((*original, *swapped)):
        residual = swapped.get(key, 0) - sign * original.get(key, 0)
        if residual != 0:
            residual = sp.cancel(residual)
            if residual != 0:
                return (*key, residual)
    return None


def momentum_sample(rng, nlegs):
    """Choose off-shell all-outgoing integer momenta with zero total."""
    first = [tuple(rng.randint(-9, 9) for _ in METRIC) for _ in range(nlegs - 1)]
    return (*first, tuple(-sum(components) for components in zip(*first)))


def check_vertex(vertex, parts, swaps, lorentz, couplings, rng):
    color_slots = [{1: None, 3: "fundamental", 8: "adjoint"}[abs(p["color"])] for p in parts]
    lorentz_slots = [{1: None, 2: "spinor", 3: "lorentz"}[abs(p["spin"])] for p in parts]
    color_tables = [tensor_components(src, color_slots, tensors("color", None))
                    for src in vertex["color"]]
    lorentz_sources = [lorentz[ref[2]]["structure"] for ref in vertex["lorentz"]]
    uses_momenta = any(
        isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "P"
        for src in lorentz_sources for node in ast.walk(ast.parse(src, mode="eval"))
    )
    entries = {key: parse(couplings[ref[2]]["value"], sp.Symbol, coupling_call)
               for key, ref in vertex["couplings"].items()}
    params = sorted(set().union(*(expr.free_symbols for expr in entries.values())), key=str)
    symbolic = tuple(tuple(sp.Symbol(f"p{leg}_{mu}") for mu in range(4))
                     for leg in range(1, len(parts) + 1))

    def check(momenta, values):
        def components(at_momenta):
            primitives = tensors("lorentz", at_momenta)
            lorentz_tables = [tensor_components(src, lorentz_slots, primitives)
                              for src in lorentz_sources]
            return vertex_components(values, color_tables, lorentz_tables)

        original = components(momenta)
        # Relabel P's momentum argument here and all external indices in difference().
        return [difference(original, components(swap(momenta, i, j)) if uses_momenta else original,
                           i, j, sign) for i, j, sign in swaps]

    symbolic_failures = check(symbolic, entries)
    numeric_failures = [None] * len(swaps)
    for _ in range(3):
        momenta = momentum_sample(rng, len(parts))
        assignment = {parameter: rng.randint(1, 9) for parameter in params}
        sampled = {key: expr.subs(assignment) for key, expr in entries.items()}
        for index, witness in enumerate(check(momenta, sampled)):
            if witness is not None and numeric_failures[index] is None:
                numeric_failures[index] = witness, momenta, assignment
    return symbolic_failures, numeric_failures


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ufo_dir", type=Path)
    args = parser.parse_args()
    folder = args.ufo_dir
    ptab = particles(folder / "particles.py")
    vertices = read_objects(folder / "vertices.py", "Vertex")
    lorentz = read_objects(folder / "lorentz.py", "Lorentz")
    couplings = read_objects(folder / "couplings.py", "Coupling")
    if not vertices:
        parser.error("no Vertex records found")
    rng = random.Random(97)
    checked = tested = failed = 0
    for name, vertex in vertices.items():
        parts = [ptab[ref[2]] for ref in vertex["particles"]]
        swaps = [(i, j, -1 if parts[i]["spin"] < 0 or parts[i]["spin"] % 2 == 0 else 1)
                 for i, j in combinations(range(len(parts)), 2)
                 if parts[i]["pdg_code"] == parts[j]["pdg_code"]]
        labels = " ".join(p["name"] for p in parts)
        if not swaps:
            print(f"{name}  {labels}  | no identical-leg swaps")
            continue
        checked += 1
        tested += len(swaps)
        try:
            symbolic, numeric = check_vertex(vertex, parts, swaps, lorentz, couplings, rng)
        except (ValueError, KeyError, TypeError, SyntaxError) as error:
            print(f"{name}  {labels}  | ERROR: {error}")
            failed += 1
            continue
        results = []
        for (i, j, sign), sym, num in zip(swaps, symbolic, numeric):
            label = f"{i + 1}↔{j + 1} ({sign:+})"
            results.append(f"{label} {'PASS' if sym is None and num is None else 'FAIL'}")
        print(f"{name}  {labels}  | {', '.join(results)}")
        if any(witness is not None for witness in (*symbolic, *numeric)):
            failed += 1
            for (i, j, _), sym, num in zip(swaps, symbolic, numeric):
                if sym is not None:
                    print(f"  {i + 1}↔{j + 1} symbolic (colour, Lorentz/spinor, difference) = {sym}")
                if num is not None:
                    witness, momenta, parameters = num
                    print(f"  {i + 1}↔{j + 1} numeric (colour, Lorentz/spinor, difference) = {witness}"
                          f" at p={momenta}, parameters={parameters}")
    print(f"{len(vertices)} vertices, {checked} with identical legs, {tested} swaps, "
          f"{failed} failed vertices")
    return int(failed != 0)


if __name__ == "__main__":
    raise SystemExit(main())
