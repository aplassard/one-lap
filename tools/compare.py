"""Check each Python decision and witness against the independent C++ brute-force run."""
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
import sys
from railway import solve, verify

def check(chunk):
    n, start, answers = chunk
    successes = 0
    for i, raw in enumerate(answers, start):
        code = i
        f = []
        for _ in range(n):
            code, j = divmod(code, n)
            f.append(j)
        r = solve(f)
        if r.possible != bool(raw) or (r.possible and not verify(f, r)):
            raise AssertionError((f, r, raw))
        successes += int(r.possible)
    return len(answers), successes

def chunks(data, n):
    for i in range(0, len(data), 40000):
        yield n, i, data[i:i+40000]

if __name__=="__main__":
    nmax = int(sys.argv[1])
    if not 1 <= nmax <= 8:
        raise ValueError("Choose 1 through 8.")
    workers = int(sys.argv[3]) if len(sys.argv)>3 else 4
    with Path(sys.argv[2]).open("rb") as fh, ProcessPoolExecutor(workers) as pool:
        print("ports,maps,verified_witnesses,disagreements")
        for n in range(1,nmax+1):
            data = fh.read(n**n)
            if len(data) != n**n:
                raise ValueError("Missing reference data")
            sums = list(pool.map(check,chunks(data,n)))
            print(n,sum(t[0] for t in sums),sum(t[1] for t in sums),0,sep=",",flush=True)
