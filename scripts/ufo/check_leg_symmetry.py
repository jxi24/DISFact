#!/usr/bin/env python3
"""Check identical-leg transpositions in an all-outgoing SM UFO.

UFO Python is read as AST data. For vertices with repeated species, compare
the full tensor on a component basis with symbolic momenta and couplings,
then repeat at seeded random momentum and parameter values.
"""

from __future__ import annotations

import argparse
import ast
from functools import cache, lru_cache
from itertools import combinations, product
import operator
from pathlib import Path
import random
import re
import sys

import sympy as sp
from sympy.physics.matrices import mgamma

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ufo2lean import literal, read_objects


OPERATORS = {ast.Add: operator.add, ast.Sub: operator.sub, ast.Mult: operator.mul,
             ast.Div: operator.truediv, ast.Pow: operator.pow}
METRIC = (1, -1, -1, -1)
DIMENSIONS = {"lorentz": 4, "spinor": 4, "adjoint": 8, "fundamental": 3, None: 1}
FOUR_VECTOR = sp.Function("FourVector")
INTERNAL_MOMENTUM = sp.Dummy("internal_momentum")


def expression(node, name, call):
    """Translate the arithmetic subset without executing Python or SymPy strings."""
    if isinstance(node, ast.Constant) and type(node.value) in (int, float):
        return sp.Rational(str(node.value))
    if isinstance(node, ast.Name):
        return name(node.id)
    if isinstance(node, ast.Attribute) and ast.unparse(node) == "cmath.pi":
        return sp.pi
    if isinstance(node, ast.IfExp) and isinstance(node.test, ast.Name):
        return sp.Piecewise(
            (expression(node.body, name, call), sp.Ne(name(node.test.id), 0)),
            (expression(node.orelse, name, call), True),
        )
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


class reglog(sp.Function):
    """Regularized logarithm for the real mass ratios in the checked UFOs."""

    @classmethod
    def eval(cls, argument):
        if argument.is_zero:
            return sp.S.Zero
        if argument.is_number:
            return sp.log(argument)


def coupling_call(name, *args):
    if name == "cond" and len(args) == 3:
        condition, when_zero, otherwise = args
        return sp.Piecewise((otherwise, sp.Ne(condition, 0)), (when_zero, True))
    functions = {"complex": lambda re, im: re + sp.I * im,
                 "complexconjugate": sp.conjugate, "re": sp.re, "im": sp.im,
                 "cmath.sqrt": sp.sqrt, "reglog": reglog,
                 "FourMomentum": momentum_label, "FourVector": FOUR_VECTOR}
    if name not in functions:
        raise ValueError(f"unsupported coupling function {name}")
    return functions[name](*args)


def momentum_label(kind, leg):
    """Encode explicit FeynRules momentum references separately from tensor indices."""
    if kind == sp.Symbol("Incoming") and isinstance(leg, sp.Integer) and leg > 0:
        return leg
    if kind == sp.Symbol("Internal") and leg == 1:
        return INTERNAL_MOMENTUM
    raise ValueError(f"unsupported FourMomentum({kind}, {leg})")


def read_tree_objects(path, ctor):
    """Recover complete AST records from a FeynRules file with malformed records."""
    try:
        return read_objects(path, ctor), []
    except SyntaxError as file_error:
        source = path.read_text()
        starts = list(re.finditer(rf"^([A-Za-z_]\w*)\s*=\s*{ctor}\(", source, re.M))
        if not starts:
            raise file_error

    records, errors = {}, []
    ends = [match.start() for match in starts[1:]] + [len(source)]
    for match, end in zip(starts, ends):
        name = match[1]
        try:
            statement, = ast.parse(source[match.start():end], filename=str(path)).body
            records[name] = {field.arg: literal(field.value) for field in statement.value.keywords}
        except SyntaxError as error:
            line = source.count("\n", 0, match.start()) + (error.lineno or 1)
            errors.append(f"{path.name}:{line} {name}  | ERROR: {error.msg}")
        except (AttributeError, ValueError) as error:
            errors.append(f"{path.name} {name}  | ERROR: {error}")
    if not errors:
        raise file_error
    return records, errors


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


def tensors(sector, momenta, internal=None):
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
        "P": ((lorentz, "momentum"), lambda mu, leg: (momenta[leg - 1] if leg else internal)[mu]),
        "Gamma": ((lorentz, spinor, spinor), lambda mu, i, j: mgamma(mu)[i, j]),
        "ProjM": ((spinor, spinor), lambda i, j: projector(-1)[i, j]),
        "ProjP": ((spinor, spinor), lambda i, j: projector(1)[i, j]),
        "Identity": ((spinor, spinor), delta),
    }


def tensor_components(src, slots, primitives):
    """Expand each monomial with its own dummy sums and store nonzero components."""
    def tensor(name, *indices):
        if name == "FourMomentum":
            return momentum_label(*indices)
        if name == "P" and len(indices) == 2 and indices[1] == INTERNAL_MOMENTUM:
            indices = indices[0], sp.S.Zero
        if (name not in primitives or len(indices) != len(primitives[name][0])
                or any(not isinstance(idx, sp.Integer) for idx in indices)):
            raise ValueError(f"unsupported tensor call {name}{indices}")
        return sp.Function(name)(*indices)

    def tensor_name(name):
        if name in ("Incoming", "Internal"):
            return sp.Symbol(name)
        return unsupported_name(name)

    components = {}
    external_ranges = [range(DIMENSIONS[space]) for space in slots]
    expanded = sp.expand(parse(src, tensor_name, tensor))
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
                if space == "momentum" and 0 <= label <= len(slots):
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


def vertex_components(entries, colors, lorentz, momenta, internal):
    """Build the full sum at each (colour indices, Lorentz/spinor indices)."""
    out = {}
    for (i, j), coupling in entries:
        vectors = coupling.atoms(FOUR_VECTOR)
        kinematics = lorentz[j]
        if vectors:
            kinematics = {}
            for x, kinematic in lorentz[j].items():
                substitutions = {}
                for vector in vectors:
                    label, index = vector.args
                    if not isinstance(index, sp.Integer) or not 1 <= index <= len(x):
                        raise ValueError(f"unsupported Lorentz label in {vector}")
                    mu = x[index - 1]
                    if label in (INTERNAL_MOMENTUM, -INTERNAL_MOMENTUM):
                        component = internal[mu] if label == INTERNAL_MOMENTUM else -internal[mu]
                    elif isinstance(label, sp.Integer) and 1 <= abs(label) <= len(momenta):
                        component = sp.sign(label) * momenta[abs(label) - 1][mu]
                    else:
                        raise ValueError(f"unsupported momentum in {vector}")
                    substitutions[vector] = component
                kinematics[x] = coupling.xreplace(substitutions) * kinematic
        else:
            kinematics = {x: coupling * value for x, value in kinematics.items()}
        for c, color in colors[i].items():
            for x, kinematic in kinematics.items():
                out[c, x] = out.get((c, x), 0) + color * kinematic
    return {indices: value for indices, value in out.items() if value != 0}


def swap(values, i, j):
    return values[:i] + (values[j],) + values[i + 1:j] + (values[i],) + values[j + 1:]


def rational_residual(value):
    """Test for zero with a common denominator and keep the witness factored."""
    numerator, denominator = sp.fraction(sp.together(value))
    numerator = sp.expand(numerator)
    return sp.factor_terms(numerator) / denominator


@lru_cache(maxsize=512)
def normalize_residual(value):
    """Select mass-guarded branches before doing rational arithmetic."""
    value = sp.expand(value)
    branches = value.atoms(sp.Piecewise)
    if not branches:
        return rational_residual(value) if value != 0 else value

    guards = sorted({branch.args[0].cond for branch in branches}, key=sp.default_sort_key)
    cases = []
    for states in product((True, False), repeat=len(guards)):
        enabled = dict(zip(guards, states))
        replacements = {branch: branch.args[0 if enabled[branch.args[0].cond] else 1].expr
                        for branch in branches}
        zeros = {guard.lhs: 0 for guard, active in enabled.items() if not active}
        condition = sp.And(*(guard if active else ~guard for guard, active in enabled.items()))
        cases.append((rational_residual(value.xreplace(replacements).xreplace(zeros)), condition))
    return sp.Piecewise(*cases, (0, True))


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
            residual = normalize_residual(residual)
            if residual != 0:
                return (*key, residual)
    return None


def momentum_sample(rng, nlegs):
    """Choose off-shell all-outgoing integer momenta with zero total."""
    first = [tuple(rng.randint(-9, 9) for _ in METRIC) for _ in range(nlegs - 1)]
    return (*first, tuple(-sum(components) for components in zip(*first)))


def laurent_coefficients(value, ct_parameters):
    """Expand the linear CTParameter references used by loop_sm couplings."""
    sources = value if isinstance(value, dict) else {0: value}
    result = {}
    for power, source in sources.items():
        expr = parse(source, sp.Symbol, coupling_call)
        references = sorted(expr.free_symbols & ct_parameters.keys(), key=str)
        if references:
            try:
                terms = sp.Poly(expr, *references).terms()
            except sp.PolynomialError as error:
                raise ValueError(f"nonlinear CTParameter in {source}") from error
            if any(sum(powers) > 1 for powers, _ in terms):
                raise ValueError(f"nonlinear CTParameter in {source}")
            for powers, factor in terms:
                if 1 in powers:
                    parameter = ct_parameters[references[powers.index(1)]]
                    for offset, coefficient in laurent_coefficients(parameter, {}).items():
                        order = power + offset
                        result[order] = result.get(order, 0) + factor * coefficient
                else:
                    result[power] = result.get(power, 0) + factor
        else:
            result[power] = result.get(power, 0) + expr
    return result


def coefficient_entries(vertex, couplings, ct, ct_parameters):
    """Group full-vertex terms by Laurent exponent, summing over loop-particle groups."""
    coefficients = {}
    for key, ref in vertex["couplings"].items():
        name = ref[2]
        if ct and name.startswith("R2GC_"):
            continue
        i, j = key[:2]
        value = couplings[name]["value"]
        for power, expr in laurent_coefficients(value, ct_parameters).items():
            entries = coefficients.setdefault(power, {})
            entries[i, j] = entries.get((i, j), 0) + expr
    return {power: list(entries.items()) for power, entries in coefficients.items()}


def check_vertex(vertex, parts, swaps, lorentz, couplings, rng, ct, ct_parameters=None):
    color_slots = [{1: None, 3: "fundamental", 8: "adjoint"}[abs(p["color"])] for p in parts]
    lorentz_slots = [{1: None, 2: "spinor", 3: "lorentz"}[abs(p["spin"])] for p in parts]
    coefficients = coefficient_entries(vertex, couplings, ct, ct_parameters or {})
    keys = {key for entries in coefficients.values() for key, _ in entries}
    color_primitives = tensors("color", None)
    if ct and all(slot == "adjoint" for slot in color_slots):
        # FeynRules uses Identity for the adjoint delta as well.
        color_primitives["Identity"] = color_primitives["Identity8"]
    color_tables = {i: tensor_components(vertex["color"][i], color_slots, color_primitives)
                    for i in sorted({i for i, _ in keys})}
    lorentz_sources = {j: lorentz[vertex["lorentz"][j][2]]["structure"]
                       for j in sorted({j for _, j in keys})}
    uses_momenta = any(
        isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "P"
        for src in lorentz_sources.values() for node in ast.walk(ast.parse(src, mode="eval"))
    ) or any(expr.has(FOUR_VECTOR) for entries in coefficients.values() for _, expr in entries)
    params = sorted({symbol for entries in coefficients.values() for _, expr in entries
                     for symbol in expr.free_symbols if symbol != INTERNAL_MOMENTUM}, key=str)
    symbolic = tuple(tuple(sp.Symbol(f"p{leg}_{mu}") for mu in range(4))
                     for leg in range(1, len(parts) + 1))
    symbolic_internal = tuple(sp.Symbol(f"q_{mu}") for mu in range(4)) if ct else None

    def check(momenta, internal, values):
        def components(at_momenta):
            primitives = tensors("lorentz", at_momenta, internal)
            lorentz_tables = {j: tensor_components(src, lorentz_slots, primitives)
                              for j, src in lorentz_sources.items()}
            return {power: vertex_components(entries, color_tables, lorentz_tables, at_momenta, internal)
                    for power, entries in values.items()}

        original = components(momenta)
        # Relabel P's momentum argument here and all external indices in difference().
        failures = {}
        for index, (i, j, sign) in enumerate(swaps):
            at_swapped = components(swap(momenta, i, j)) if uses_momenta else original
            for power in values:
                witness = difference(original[power], at_swapped[power], i, j, sign)
                if witness is not None:
                    failures[index, power] = witness
        return failures

    symbolic_failures = check(symbolic, symbolic_internal, coefficients)
    numeric_failures = {}
    for _ in range(3):
        momenta = momentum_sample(rng, len(parts))
        internal = tuple(rng.randint(-9, 9) for _ in METRIC) if ct else None
        assignment = {parameter: rng.randint(1, 9) for parameter in params}
        sampled = {power: [(key, expr.subs(assignment)) for key, expr in entries]
                   for power, entries in coefficients.items()}
        for key, witness in check(momenta, internal, sampled).items():
            numeric_failures.setdefault(key, (witness, momenta, internal, assignment))
    return symbolic_failures, numeric_failures


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ufo_dir", type=Path)
    parser.add_argument("--ct", action="store_true", help="check UV counterterms with R2 terms excluded")
    args = parser.parse_args()
    folder = args.ufo_dir
    ptab = particles(folder / "particles.py")
    lorentz = read_objects(folder / "lorentz.py", "Lorentz")
    errors = []
    ct_parameters = {}
    if args.ct:
        all_ct = read_objects(folder / "CT_vertices.py", "CTVertex")
        vertices = {name: vertex for name, vertex in all_ct.items() if vertex["type"] == "UV"}
        couplings = read_objects(folder / "CT_couplings.py", "Coupling")
        parameter_path = folder / "CT_parameters.py"
        if parameter_path.is_file():
            ct_parameters = {
                sp.Symbol(name): parameter["value"]
                for name, parameter in read_objects(parameter_path, "CTParameter").items()
            }
        print(f"{len(all_ct)} CTVertex records, {sum(v['type'] == 'R2' for v in all_ct.values())} R2 excluded")
    else:
        vertices, vertex_errors = read_tree_objects(folder / "vertices.py", "Vertex")
        couplings, coupling_errors = read_tree_objects(folder / "couplings.py", "Coupling")
        errors = vertex_errors + coupling_errors
        for error in errors:
            print(error)
    if not vertices:
        parser.error("no UV CTVertex records found" if args.ct else "no Vertex records found")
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
            symbolic, numeric = check_vertex(
                vertex, parts, swaps, lorentz, couplings, rng, args.ct, ct_parameters,
            )
        except (ValueError, KeyError, TypeError, SyntaxError) as error:
            print(f"{name}  {labels}  | ERROR: {error}")
            failed += 1
            continue
        results = []
        failed_swaps = {index for index, _ in symbolic.keys() | numeric.keys()}
        for index, (i, j, sign) in enumerate(swaps):
            label = f"{i + 1}↔{j + 1} ({sign:+})"
            results.append(f"{label} {'FAIL' if index in failed_swaps else 'PASS'}")
        print(f"{name}  {labels}  | {', '.join(results)}")
        if failed_swaps:
            failed += 1
            for index, power in sorted(symbolic.keys() | numeric.keys()):
                i, j, _ = swaps[index]
                label = f"{i + 1}↔{j + 1}"
                if args.ct:
                    label += f" epsilon^{power}"
                if (index, power) in symbolic:
                    print(f"  {label} symbolic (colour, Lorentz/spinor, difference) = {symbolic[index, power]}")
                if (index, power) in numeric:
                    witness, momenta, internal, parameters = numeric[index, power]
                    loop = f", q={internal}" if args.ct else ""
                    print(f"  {label} numeric (colour, Lorentz/spinor, difference) = {witness}"
                          f" at p={momenta}{loop}, parameters={parameters}")
    print(f"{len(vertices)} vertices, {checked} with identical legs, {tested} swaps, "
          f"{failed} failed vertices")
    if errors:
        print(f"{len(errors)} malformed tree records")
    return int(bool(failed or errors))


if __name__ == "__main__":
    raise SystemExit(main())
