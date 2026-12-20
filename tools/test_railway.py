"""Fast regression and property tests, without external dependencies."""
import random
import unittest
from itertools import product
from railway import solve, verify, Result


class TestRailway(unittest.TestCase):
    def check(self, f, expected):
        result = solve(f)
        self.assertEqual(result.possible, expected, (f, result))
        if expected:
            self.assertTrue(verify(f, result))

    def test_examples(self):
        for f in ([1, 0], [1, 0, 0, 4, 3, 3], [2, 3, 4, 4, 5, 4],
                  [1, 0, 2, 3], [1, 2, 3, 3], [0, 1], [1, 2, 0, 4, 3, 5]):
            self.check(f, True)
        for f in ([], [0], [1, 2, 0], [1, 0, 0, 0], [2, 2, 4, 4, 5, 4],
                  [0, 1, 2, 3], [1, 0, 3, 2, 4, 5, 6, 7]):
            self.check(f, False)

    def test_different_starts(self):
        f = (1, 0, 1, 2)
        result = solve(f)
        self.assertEqual(result.arrivals, (3, 1))
        self.assertFalse(verify(f, Result(True, "", result.tracks, (2,))))

    def test_bad_exit(self):
        for f in ([-1, 0], [1, 2], [0.0, 1], [True, False]):
            with self.assertRaises(ValueError):
                solve(f)

    def test_totals_and_no_uturn(self):
        for n, expected in [(1, 0), (2, 4), (3, 0), (4, 203), (5, 0), (6, 33374)]:
            total = 0
            for f in product(range(n), repeat=n):
                r = solve(f)
                total += r.possible
                if all(i != j for i, j in enumerate(f)):
                    sources = set(range(n)) - set(f)
                    local = len(sources) == len({f[i] for i in sources})
                    self.assertEqual(r.possible, n % 2 == 0 and local)
            self.assertEqual(total, expected)

    def test_large(self):
        rng = random.Random(3719)
        for n in (10, 50, 1024, 10000):
            self.check([(i+1) % n for i in range(n)], True)
            self.check([0]*n, False)
            # A long path plus isolated U-turns, with no unused interior ports.
            self.check(list(range(1, n//2+1))+list(range(n//2, n)), True)
            for _ in range(10):
                f = list(range(n))
                rng.shuffle(f)
                seen = set()
                cycles = 0
                for i in range(n):
                    if i in seen:
                        continue
                    cycles += 1
                    while i not in seen:
                        seen.add(i)
                        i = f[i]
                self.check(f, cycles <= n // 2 + 1)


if __name__ == "__main__":
    unittest.main()
