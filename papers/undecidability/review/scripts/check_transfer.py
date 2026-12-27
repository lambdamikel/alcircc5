"""Direct set evaluation of the single instance on p. 29, with a full-family control."""
from itertools import combinations
import sys

def check(regions, expected):
    # Integer masks denote unions of three nonempty separated blocks.
    R = set(regions)
    A = {1, 2, 4}
    root = 7
    p = {root}
    assert A <= R and root in R and 0 not in R
    assert all(x & y == 0 for x, y in combinations(A, 2))  # 8.1–8.3
    def below(x, y):
        return x != y and x & y == x
    def minimal(axes):
        covers = {y for y in R if all(below(x, y) for x in axes)}
        return {y for y in covers if not any(below(z, y) for z in covers)}
    d = minimal(A)  # 8.4
    d12, d13, d23 = (minimal(pair) for pair in [(1, 2), (1, 4), (2, 4)])  # 8.5
    # Diamond-1 and its negation at the root, then the translated conjunction.
    move = any(below(y, root) and any(below(y, z) for z in d & p) for y in d23)
    target = root in d and root in p and (root in d and not move)
    print(f'R={sorted(R)} d={d} d12={d12} d13={d13} d23={d23} move={move} translated={target}')
    assert target == expected

if __name__ == '__main__':
    if not __debug__: sys.exit('Run without -O')
    check([1,2,4,7], True)
    check([1,2,4,6,7], False)
    check(range(1,8), False)
