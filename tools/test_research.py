"""Cross-check both constructive algorithms against independent small oracles."""
from itertools import permutations, product
from math import factorial
from random import Random
import unittest
from optimal import shortest
from railway import verify
from restricted import solve


def wirings(points):
    if not points:
        yield {}
        return
    p = points[0]
    for k,q in enumerate(points[1:],1):
        for rest in wirings(points[1:k]+points[k+1:]):
            yield {p:q,q:p,**rest}


def brute(f, links):
    n = len(f)
    best = n+1
    for m in links:
        for s in range(n):
            seen = set()
            p = s
            while p not in seen:
                seen.add(p)
                p = m[f[p]]
            if p == s and len(seen | {m[x] for x in seen}) == n:
                best = min(best,len(seen))
                if 2*best == n:
                    return best
    return best if best <= n else 0


def tour_count(rows):
    return sum(all(j in rows[i] for i,j in zip((0,)+t,t+(0,)))
               for t in permutations(range(1,len(rows))))


class Research(unittest.TestCase):
    def test_lengths(self):
        for n in (2,4,6):
            links = list(wirings(list(range(n))))
            for f in product(*[[j for j in range(n) if i!=j] for i in range(n)]):
                result = shortest(f)
                self.assertEqual(len(result.arrivals),brute(f,links), f)
                if result.possible:
                    self.assertTrue(verify(f,result))

    def test_scales_and_edge_cases(self):
        with self.assertRaises(ValueError):
            shortest((1,1))
        for n in (10,1000,10000):
            # A path ending in a two-cycle, an even cycle and two odd cycles.
            for route, k in [(list(range(1,n))+[n-2],n//2),
                             (list(range(1,n))+[0],n//2),
                             ([1,2,0]+list(range(4,n))+[3],n//2+1)]:
                self.assertEqual(len(shortest(route).arrivals),k)
        with self.assertRaises(ValueError):
            solve([[0],[0],[1]])
        with self.assertRaises(ValueError):
            solve([[1,1],[0]])

    def test_all_bounded_four(self):
        options = [tuple(j for j in range(4) if mask>>j&1)
                   for mask in range(16) if mask.bit_count()<=2]
        num = wins = total = 0
        for rows in product(options,repeat=4):
            if any(sum(j in row for row in rows)>2 for j in range(4)):
                continue
            num += 1
            expected = tour_count(rows)
            wins += bool(expected)
            total += expected
            ans = solve(rows)
            self.assertEqual(ans.count,expected,rows)
            self.assertEqual(bool(ans.order),bool(expected),rows)
            self.assertEqual(bool(solve(rows,False).witness),bool(expected),rows)
        print(f"Bounded 4 by 4 tables = {num}, feasible = {wins}, winners = {total}")

    def test_block_counts(self):
        rng = Random(734)
        for n in (6,8):
            for _ in range(60):
                left = list(range(n))
                right = left.copy()
                rng.shuffle(left)
                rng.shuffle(right)
                rows = [[] for _ in left]
                # Random unions of complete balanced blocks and even cycles.
                while left:
                    k = rng.randint(1,len(left))
                    dense = rng.choice([True,False])
                    for i,v in enumerate(left[:k]):
                        rows[v] = right[:k] if dense or k<3 else [right[i], right[(i+1)%k]]
                    del left[:k],right[:k]
                self.assertEqual(solve(rows).count,tour_count(rows),rows)
        self.assertEqual(solve([range(20)]*20).count,factorial(19))
        self.assertEqual(solve([[0,1],[0,1],[2,3],[2,3]]).count,0)


if __name__ == "__main__":
    unittest.main()
