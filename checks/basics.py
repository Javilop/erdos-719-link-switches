"""Finite families, face incidences, and exact checks of the local test."""
from collections import defaultdict
from fractions import Fraction


class Invalid(ValueError):
    """The input, certificate, or asserted property fails a check."""


def need(test, message):
    if not test:
        raise Invalid(message)


def key(row):
    return tuple(sorted(row))


def faces(row):
    return frozenset(row - {x} for x in row)


def check_size(family, k):
    need(k >= 2 and all(len(x) == k for x in family), "wrong member size")


def index(family):
    incident = defaultdict(set)
    for row in family:
        for f in faces(row):
            incident[f].add(row)
    return dict(incident)


def check_packing(family, packing):
    need(packing <= family, "row outside family")
    used = set()
    for row in packing:
        f = faces(row)
        need(used.isdisjoint(f), "packing repeats a face")
        used.update(f)


def check_cover(family, cover, k, budget):
    need(len(cover) <= budget, "cover too large")
    need(all(len(f) == k - 1 for f in cover), "wrong face size")
    need(all(not faces(row).isdisjoint(cover) for row in family), "uncovered")


def check_pressure(family, k, weights):
    """Use a nonnegative rational number per (sender, receiver).

    A sender with a degree-one face has no outgoing weight.
    """
    check_size(family, k)
    inc = index(family)
    loose = {next(iter(rows)) for rows in inc.values() if len(rows) == 1}
    totals = defaultdict(Fraction)
    loads = defaultdict(dict)
    for (x, y), w in weights.items():
        need(type(w) in (int, Fraction) and w >= 0, "weight")
        need(x in family - loose and y in family and x != y, "endpoints")
        need(inc.get(x & y) == {x, y}, "not a double face")
        totals[x] += w
        a, = x - y
        loads[y][a] = max(loads[y].get(a, 0), w)
    need(all(totals[x] == 1 for x in family - loose), "row sum")
    need(all(sum(d.values()) <= 1 for d in loads.values()), "pressure")


def uniform_weights(family):
    """Simple sufficient test. Other assignments can be checked directly."""
    inc = index(family)
    result = {}
    for x in family:
        if any(len(inc[f]) == 1 for f in faces(x)):
            continue
        choices = [f for f in faces(x) if len(inc[f]) == 2]
        need(choices, "no double or single face")
        for f in choices:
            y, = inc[f] - {x}
            result[x, y] = Fraction(1, len(choices))
    return result


def pressure_obstruction(family, k, weight):
    """Check a strict inequality in the dual test."""
    check_size(family, k)
    inc = index(family)
    for x, w in weight.items():
        need(x in family and all(len(inc[f]) >= 2 for f in faces(x)), "weight domain")
        need(type(w) in (int, Fraction) and w >= 0, "weight")
    total = 0
    for y in family:
        benefit = defaultdict(Fraction)
        for f in faces(y):
            if len(inc[f]) == 2:
                x, = inc[f] - {y}
                z, = x - y
                benefit[z] += weight.get(x, 0)
        total += max(benefit.values(), default=0)
    need(total < sum(weight.values()), "no strict deficit")
    return sum(weight.values()), total
