"""Finite controls for the FO² companion, §§3, 5, 7–9, 12. Python 3.9+.

Check every point and pair on the listed labelled models. This is a direct
implementation for single-colour, single-state labellings, not a model finder.
"""
from itertools import product

if not __debug__:
    raise SystemExit("Run without -O. Checks use Python assertions.")


def relations(v, order, disj, hereditary=True):
    """All pairs are classified. Set inclusions check every relevant triple."""
    d = disj | {(y, x) for x, y in disj}
    lt = {x: {y for a, y in order if a == x} for x in v}
    dr = {x: {y for a, y in d if a == x} for x in v}
    bad = set()
    for x in v:
        assert x not in lt[x] | dr[x] and lt[x].isdisjoint(dr[x])
        for y in lt[x]:
            assert lt[y] <= lt[x]
            bad.update((x, y, z) for z in dr[y] - dr[x])
    if hereditary:
        assert not bad, bad
    r = {(x, y): ('=' if x == y else '<' if y in lt[x] else '>' if x in lt[y]
                  else 'D' if y in dr[x] else 'O') for x, y in product(v, repeat=2)}
    return r, lt, dr, bad


def compare():
    v = list(product(range(2), range(4)))
    order = {((0, i), (1, i)) for i in range(4)}
    counts = [[(1, 0, 0, 2, 1), (0, 1, 0, 1, 2)],
              [(0, 0, 1, 1, 2), (1, 0, 0, 0, 3)]]
    for delta in [1, 2]:
        d = {((0, i), (0, (i+1) % 4)) for i in range(4)}
        d |= {((0, i), (1, (i+delta) % 4)) for i in range(4)}
        r, _, _, bad = relations(v, order, d, False)
        assert len(bad) == (0 if delta == 1 else 4)
        for x in v:
            for level in [0, 1]:
                row = tuple(sum(r[x, y] == t for y in v if y[0] == level) for t in '=<>DO')
                assert row == counts[x[0]][level]
        print(f'Prop. 4 M{delta}: all 16 rows match, {len(bad)} heredity failures.')


def run(program):
    # Commands are (counter, next) or (counter, zero, positive).
    q, a, b = 0, 0, 0
    history = []
    while (q, a, b) not in history:
        history.append((q, a, b))
        if q >= len(program):
            return history, True
        i, *js = program[q]
        p = [a, b]
        if len(js) == 1:
            p[i] += 1
            q = js[0]
        elif p[i] == 0:
            q = js[0]
        else:
            p[i] -= 1
            q = js[1]
        a, b = p
        assert len(history) < 100, "only bounded controls are intended"
    assert (q, a, b) == history[0] and len(history) == 2
    return history, False


def events(v, causes, conflict):
    """All conflict-free downsets by successive additions in the reversed order."""
    todo = [frozenset()]
    seen = set(todo)
    peak = 0
    while todo:
        x = todo.pop()
        enabled = [y for y in v if y not in x and causes[y] <= x and not conflict[y] & x]
        peak = max(peak, len(enabled))
        for y in enabled:
            ext = x | {y}
            if ext not in seen:
                seen.add(ext)
                todo.append(ext)
    return len(seen), peak


def check(program, clock, pad=0, forbid=False, reject=False):
    history, halted = run(program)
    h = len(history) - 1
    chains = range(3 if clock else 2)
    points = [('z', k) for k in range(h+1)]
    p = {z: (a, b, k)[:len(chains)] for k, (z, (_, a, b)) in enumerate(zip(points, history))}
    state = {z: q for z, (q, _, _) in zip(points, history) if q < len(program)}
    zero = {z for z, q in state.items() if len(program[q]) == 3 and p[z][program[q][0]] == 0}
    # Equation (6). The test loop reuses its two time nodes.
    top = [5 * (max(x[a] for x in p.values()) // 5 + 1) for a in chains]
    c = [[(a, l) for l in range(t+1)] for a, t in enumerate(top)]
    v = [x for row in c for x in row] + points + [('pad', i) for i in range(pad)]
    order = {(x, y) for row in c for x in row for y in row if x[1]+2 <= y[1]}
    order |= {(z, y) for z in points for a in chains for y in c[a] if p[z][a] < y[1]}
    d = {(z, y) for z in points for a in chains for y in c[a] if p[z][a] > y[1]}
    d |= {(z, w) for z in points for w in points if z[1]+2 <= w[1]}
    d |= {(x, y) for x in v if x[0] == 'pad' for y in v if x != y}
    r, lt, dr, _ = relations(v, order, d)
    if not clock:
        # Exact overlap clique check by recursively extending a clique.
        def clique(pool, depth=0):
            assert depth <= 4
            for j, x in enumerate(pool):
                clique([y for y in pool[j+1:] if r[x, y] == 'O'], depth+1)
        clique(v)
        nonmin = {y for _, y in order}
        assert all(y[0] in chains for y in nonmin)
        for x, y in product(nonmin, repeat=2):
            if x[0] == y[0] and x[1] % 2 == y[1] % 2:
                assert r[x, y] in '=<>'
    if clock and halted:
        assert h + 1 <= len(v) - pad <= 3*h + 19
        assert all(r[x, y] == '<' for x in c[2][:h+1:2] for y in c[2][:h+1:2] if x[1] < y[1])

    u = {x: tuple(i % 5 for i in pos) for x, pos in p.items()}  # exactly W
    root = points[0]
    def st(x, q):
        return state.get(x) == q if q < len(program) else not forbid
    assert u[root] == (0,)*len(chains) and st(root, 0)
    failed = []
    for x in v:
        overlap = {y for y in v if r[x, y] == 'O'}
        groups = [set(v) for _ in chains]
        groups[0] -= set(u)  # extra conjunct in beta_0
        for a in chains:
            row = set(c[a])
            bot, last = c[a][0], c[a][-1]
            # C2 holds by single-valued labelling. Check all other universal
            # conditions, and intersect target sets for simultaneous witnesses.
            if x in row:
                i = x[1] % 5
                assert not dr[x] & row
                assert all((y[1]-i) % 5 in (1, 4) for y in overlap & row)
                if x != last:
                    groups[a] &= {y for y in overlap & row if (y[1]-i) % 5 == 1}
                if x == bot:
                    assert i == 0 and all(r[x, y] != '>' for y in row)
                    assert all(y[1] % 5 != 4 for y in overlap & row)
                if x == last:
                    assert i == 0 and all(r[x, y] != '<' for y in row)
                    assert all(y[1] % 5 != 1 for y in overlap & row)
            if x in u:
                groups[a] &= {y for y in overlap & row if y[1] % 5 == u[x][a]}
                assert all(y[1] % 5 == u[x][a] for y in overlap & row)
                assert all(r[x, y] != '>' for y in row) and last not in overlap
            if x == root or (x in zero and program[state[x]][0] == a):
                groups[a] &= overlap & {bot}
        assert all(groups), (x, groups)
        succ = {root} if x not in u else set(v)
        if x in state:
            i, *js = program[state[x]]
            target = list(u[x])
            if len(js) == 1:
                q = js[0]
                target[i] += 1
            elif x in zero:
                q = js[0]
            else:
                q = js[1]
                target[i] -= 1
            if clock:
                target[2] += 1
            t = tuple(y % 5 for y in target)
            succ &= {y for y in overlap if st(y, q) and u.get(y) == t}
        if not succ:
            failed.append(x)
    if reject:
        expected = h-1 if halted and forbid else h
        assert failed == [points[expected]], failed
        return 'rejected at z' + str(expected)
    assert not failed, failed
    result = f'{len(v)} points, tops {top}'
    if clock and not pad:
        n, peak = events(v, lt, dr)
        assert peak <= 8
        result += f', {n} downsets, peak enabled {peak}'
    return result


if __name__ == '__main__':
    compare()
    loop = [(0, 1), (0, 2, 0)]
    for forbid in [False, True]:
        result = check(loop, False, forbid=forbid)
        assert result.startswith('14 points')
        print(f'Uncompiled 2-cycle, halt {"forbidden" if forbid else "allowed"}: {result}, grouped clauses pass.')
    print('Same loop with explicit clock, attempted wrap:', check(loop, True, reject=True))
    examples = {'empty': [], 'zero': [(0, 1, 0)], 'mixed': [(0, 1), (0, 2, 1), (1, 3)],
                'two wraps': [(int(j >= 5), j+1) for j in range(11)]}
    for name, program in examples.items():
        h = len(run(program)[0])-1
        print(f'{name}, H={h}: two chains, {check(program, False)}, grouped clauses pass.')
        print(f'{name}, H={h}: clock, {check(program, True)}, bound {3*h+19}.')
        for pad in (1, 3):
            check(program, True, pad=pad)
        if h:
            check(program, False, forbid=True, reject=True)
    print('PASS. Padding by 1 and 3 checked on all clocked halting examples.')
    print('Finite examples only. No claim of model minimality or of a general decision test.')
