"""Construct uniform targets. Count and enumerate using binary inverse cuts."""
import argparse
from collections import Counter
from functools import lru_cache
from itertools import chain


def pass_once(mode, word):
    """Direct left-to-right simulation, stack top at the right."""
    stack, output = [], []
    for x in word:
        while stack and (stack[-1] < x or (mode == "tortoise" and stack[-1] == x)):
            output.append(stack.pop())
        stack.append(x)
    return tuple(output + stack[::-1])


def splits(mode, word):
    m = word[-1]
    if max(word) != m:
        return
    rest = word[:-1]
    # The pivot is the first maximum for hare and the last for tortoise.
    if m not in rest:
        low, high = 0, len(rest)
    elif mode == "hare":
        low, high = 0, rest.index(m)
    else:
        low, high = len(rest) - rest[::-1].index(m), len(rest)
    for i in range(low, high + 1):
        yield rest[:i], rest[i:]


@lru_cache(maxsize=200000)
def count(mode, word):
    if not word:
        return 1
    return sum(count(mode, a) * count(mode, b) for a, b in splits(mode, word))


def inverse(mode, word):
    if not word:
        yield ()
        return
    for a, b in splits(mode, word):
        if count(mode, a) and count(mode, b):
            for left in inverse(mode, a):
                for right in inverse(mode, b):
                    yield left + word[-1:] + right


def seed(f):
    if f < 0:
        raise ValueError("fertility must be nonnegative")
    if f < 2:
        return (2, 1) if f == 0 else (1,)
    m = f // 2
    return (tuple(range(m, 1, -1)) + (1,) * (1 + f % 2)
            + tuple(range(m + 1, 2*m + 1)))


def uniformize(mode, k, w):
    if mode not in ("hare", "tortoise") or k < 2 or not w:
        raise ValueError("expected hare or tortoise, k >= 2 and a nonempty seed")
    freq = Counter(w)
    if max(freq.values()) > k:
        raise ValueError("seed has too many copies")
    d = k if mode == "hare" else 1

    def close(t, j):
        b = max(t) + 1
        prefix = tuple(chain.from_iterable((x,)*k for x in reversed(range(b, b+j))))
        return prefix + t + (b+j,)*k

    w = close(w, d)
    for x in sorted(freq, reverse=True):
        if freq[x] < k:
            w = close(w + (x,)*(k-freq[x]), d-1)
    return w


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("f", type=int)
    p.add_argument("-k", type=int, default=2)
    p.add_argument("--list", action="store_true", help="print all preimages")
    args = p.parse_args()
    for mode in ("hare", "tortoise"):
        w = uniformize(mode, args.k, seed(args.f))
        print(mode, "target", *w)
        print("fertility", count(mode, w))
        if args.list:
            for v in inverse(mode, w):
                print("  ", *v)
