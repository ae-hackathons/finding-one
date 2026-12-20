"""Independent small-game checks for the count regime, without profile tables."""
from functools import lru_cache
from itertools import combinations_with_replacement

def check(n, t):
    worlds = range(1 << n)
    queries = range(1, 1 << n)  # an empty pool conveys no information
    target = [bin(w).count('1') for w in worlds]
    rows = [tuple(bool(w & q) for w in worlds) for q in worlds]

    @lru_cache(None)
    def wins(state, depth):
        if len({target[w] for w in worlds if state[w] <= t}) <= 1:
            return True
        if not depth:
            return False
        return any(all(wins(tuple(min(t+1, state[w] + (rows[q][w] != y))
                                  for w in worlds), depth-1)
                       for y in (False, True)) for q in queries)

    def fixed(depth):
        pairs = [(u, v) for u in worlds for v in worlds if target[u] < target[v]]
        return any(all(sum(rows[q][u] != rows[q][v] for q in design) > 2*t
                       for u, v in pairs)
                   for design in combinations_with_replacement(queries, depth))

    a = n*(t+1)+t
    f = n*(2*t+1)
    start = (0,)*(1 << n)
    assert wins(start, a) and not wins(start, a-1)
    assert fixed(f) and not fixed(f-1)
    print(n, t, a, f)

if __name__ == '__main__':
    print('n t adaptive fixed')
    for n, t in [(1, 0), (1, 1), (2, 0), (2, 1), (2, 2), (3, 0), (3, 1)]:
        check(n, t)
