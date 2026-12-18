"""Direct checks of assignments, switches, charges and failed hypotheses."""
from itertools import combinations, product
from fractions import Fraction
from basics import (Invalid, check_cover, check_packing, check_pressure, faces,
                    index, key, need, pressure_obstruction, uniform_weights)
from transfer import markers, phase, reduced_cover, validate
from construct import eliminate, lift, two_faces


def subsets(a):
    s = sorted(a, key=key)
    for r in range(len(s) + 1):
        for item in combinations(s, r):
            yield set(item)


def packing(p, k):
    return all(len(x & y) < k - 1 for x, y in combinations(p, 2))


def brute_assign(inc, p):
    options = [[f for f in faces(x) if len(inc[f]) <= 2] for x in p]
    for labels in product(*options):
        pages = [t for f in labels for t in inc[f]]
        if len(set(pages)) == len(pages):
            return True
    return False


def exhaustive(k, n):
    members = {frozenset(x) for x in combinations(range(n), k)}
    packings = [p for p in subsets(members) if packing(p, k)]
    count = instances = successful = menus = tested = grew = passed = flips = after = 0
    for family in subsets(members):
        count += 1
        inc = index(family)
        possible = [p for p in packings if p <= family]
        m = max(map(len, possible))
        try:
            check_pressure(family, k, uniform_weights(family))
        except Invalid:
            pressure = False
        else:
            passed += 1
            pressure = True
            _, _, d, e = reduced_cover(family, k)
            flips += d
            after += e
        for p in possible:
            instances += 1
            match = brute_assign(inc, p)
            need(not pressure or match, "pressure insufficient")
            if k >= 3 and all(sum(len(inc[f]) <= 2 for f in faces(t)) >= 2 for t in p):
                tag, result = two_faces(family, k, p)
                tested += 1
                if tag == "grow":
                    need(len(p) < len(result) <= m, "wrong growth")
                    grew += 1
                else:
                    check_cover(family, result, k, (k - 1) * len(p))
            try:
                a = markers(inc, p)
            except Invalid:
                need(not match, "missed matching")
                continue
            need(match, "unexpected matching")
            menus += 1
            if len(p) == m:
                tag, out, c, _ = phase(family, k, p, a, inc)
                need(tag == "done" and out == p, "maximum enlarged")
                check_cover(family - p, c, k, (k - 1) * m)
                successful += 1
    print(f"k={k}, n={n}: {count} families, {instances} packings, {menus} with markers")
    print(f"  {successful} maximum with markers, {passed} uniform pressure certificates")
    print(f"  {flips} switches, {after} restarts after switches")
    if k >= 3:
        print(f"  {tested} two-face checks including {grew} explicit augmentations")


def read(word):
    return {frozenset(map(int, x)) for x in word.split()}


def sample():
    f = read("012 013 023 134 135 234 235 034")
    w = uniform_weights(f)
    check_pressure(f, 3, w)
    need(len(w) == 2 and len({b for a, b in w}) == 1, "tip example")
    need(sum(w.values()) == 2, "shared tip")
    return f


def hereditary():
    f = sample()
    f2 = {frozenset((i, (i + 1) % 7)) for i in range(7)}
    count = 0
    for g, k in [(f, 3), (f2, 2)]:
        check_pressure(g, k, uniform_weights(g))
        for sub in subsets(g):
            p, c, _, _ = reduced_cover(sub, k)
            check_packing(sub, p)
            check_cover(sub - p, c, k, (k - 1) * len(p))
            count += 1
    print(f"{count} restrictions of the common-tip example and the odd circuit")


def lifted():
    total = checks = 0
    for k in (3, 4, 5, 6):
        base = {frozenset(x) for x in combinations(range(5), 3)}
        a = frozenset(range(10, k + 10))
        for f in subsets(base):
            if not f:
                continue
            try:
                check_pressure(f, 3, uniform_weights(f))
            except Invalid:
                continue
            # Include rows not containing the core, some meeting lifted rows.
            extra = {t | (a - {x}) | {20} for t in f for x in a}
            family = {t | a for t in f} | extra
            p, c, _, _ = lift(family, 3 + k, a)
            for x in family:
                if faces(x).isdisjoint(c):
                    need(packing(p | {x}, 3 + k) and x not in p, "outside conflict")
                    checks += 1
            total += 1
    print(f"{total} lifted link tests, {checks} outside rows checked for extension")
    blocks = [range(6), range(6, 8), range(8, 15), range(15, 23)]
    f = {frozenset(t) for t in product(*blocks)}
    p, c = eliminate(f, 4, [frozenset({v}) for v in blocks[0]])
    print(f"four parts: {len(f)} rows, {len(p)} packed, {len(c)} faces")


def negative():
    a, b, d = (frozenset(map(int, s)) for s in ("012", "013", "024"))
    f = sample()
    w = uniform_weights(f)
    bad = {a, b, d}
    for side in [(0, 3), (1, 3), (0, 4), (2, 4)]:
        for i in range(2):
            bad.add(frozenset((*side, len(bad) + 10)))
    v = uniform_weights(bad)
    need(pressure_obstruction(bad, 3, {b: 1, d: 1}) == (2, 1), 'dual')
    print('dual obstruction checked: demand 2, total benefit 1')
    shared = {b: a & b, d: a & d}
    z = {a, b}
    z_inc = index(z)
    tag, out, c, steps = phase(z, 3, {a}, {a: a & b}, z_inc)
    need(tag == "done" and out == {a} and steps == 1, "reference packing")
    apex = frozenset({9})
    cone = {t | apex for t in z}
    wrong = {e | apex for e in c} | {b}
    cases = [
        (lambda: pressure_obstruction(bad, 3, {d: 1}), "no strict deficit"),
        (lambda: pressure_obstruction(f, 3, {t: 1 for t in (b, frozenset({0, 2, 3}))}),
         "no strict deficit"),
        (lambda: check_pressure(f, 3, {}), "row sum"),
        (lambda: check_pressure(f, 3, {x: 1.0 for x in w}), "weight"),
        (lambda: check_pressure(f, 3, {x: Fraction(-1, 3) for x in w}), "weight"),
        (lambda: check_pressure(bad, 3, v), "pressure"),
        (lambda: markers(index(bad), {b, d}), "Hall obstruction"),
        (lambda: validate(index(bad), {b, d}, shared), "overlapping options"),
        (lambda: validate(z_inc, {a}, {}), "wrong marker domain"),
        (lambda: validate(z_inc, {a}, {a: b}), "not a face of the row"),
        (lambda: validate(index(f), {b}, {b: frozenset({0, 3})}), "too many options"),
        (lambda: check_cover(cone, wrong, 4, 3), "uncovered"),
        (lambda: check_packing(z, z), "packing repeats a face"),
        (lambda: lift(cone, 4, frozenset()), "core size"),
        (lambda: eliminate(cone, 4, []), "incomplete elimination"),
    ]
    for call, reason in cases:
        try:
            call()
        except Invalid as exc:
            need(str(exc) == reason, f"wrong failure: {exc}")
        else:
            raise AssertionError(reason)
    print(f"{len(cases)} negative controls rejected for the expected reasons")


def main():
    for k, n in [(2, 5), (3, 5)]:
        exhaustive(k, n)
    hereditary()
    lifted()
    negative()


if __name__ == "__main__":
    main()
