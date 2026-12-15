"""Cross-check the inverse recursion with independent forward histograms."""
from collections import Counter, defaultdict
from itertools import product
from witness import pass_once, seed, uniformize, inverse, count


def normalized(n):
    if n == 0:
        yield ()
    else:
        for k in range(1, n+1):
            for w in product(range(1, k+1), repeat=n):
                if len(set(w)) == k:
                    yield w


def check(mode):
    total = 0
    for n in range(8):
        words = list(normalized(n))
        fibers = defaultdict(set)
        for v in words:
            fibers[pass_once(mode, v)].add(v)
        for w in words:
            pre = list(inverse(mode, w))
            assert len(pre) == count(mode, w) == len(fibers[w]), (mode, w)
            assert set(pre) == fibers[w], (mode, w)
        total += len(words)
    print(mode, total, "normalized targets of lengths 0 through 7", flush=True)
    tested = 0
    for k in (2, 3, 4, 5):
        for f in range(13):
            w = uniformize(mode, k, seed(f))
            assert set(Counter(w).values()) == {k}
            assert count(mode, w) == f, (mode, k, f)
            pre = list(inverse(mode, w))
            assert len(pre) == len(set(pre)) == f
            assert all(pass_once(mode, v) == w for v in pre)
            if mode == "hare":
                assert count("tortoise", w) == 0
            else:
                m = max(w) + 1
                v = (m,) + w + (m,)*(k-1)
                assert count("hare", v) == 0 and count("tortoise", v) == f
            tested += 1
    print(mode, tested, "constructed targets", flush=True)


if __name__ == "__main__":
    for algorithm in ("hare", "tortoise"):
        check(algorithm)
