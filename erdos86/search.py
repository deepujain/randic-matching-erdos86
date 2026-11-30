import argparse
from collections import deque
from itertools import combinations
from pathlib import Path
import random

Edge = tuple[int, int]


def edge(u: int, v: int) -> Edge:
    return (u, v) if u < v else (v, u)


def read_edges(path: Path) -> set[Edge]:
    pairs = [tuple(map(int, line.split())) for line in path.read_text().splitlines() if line.strip()]
    result = {edge(u, v) for u, v in pairs}
    assert len(result) == len(pairs)
    return result


def verify_faces(dimension: int, edges: set[Edge]) -> None:
    vertices = 1 << dimension
    if not all(0 <= u < v < vertices and (u ^ v).bit_count() == 1 for u, v in edges):
        raise ValueError("Invalid hypercube edge")
    for i, j in combinations(range(dimension), 2):
        a, b = 1 << i, 1 << j
        for v in range(vertices):
            if v & (a | b):
                continue
            if all(e in edges for e in [(v, v | a), (v, v | b), (v | a, v | a | b), (v | b, v | a | b)]):
                raise ValueError(f"Square in directions {i}, {j} at {v}")


def maximum_independent_set(vertices: list[int], edges: set[Edge], side: int) -> set[int]:
    left = [v for v in vertices if v.bit_count() % 2 == side]
    left_set = set(left)
    neighbors = {u: [] for u in left}
    for u, v in edges:
        if u not in left_set:
            u, v = v, u
        neighbors[u].append(v)

    mate_left: dict[int, int] = {}
    mate_right: dict[int, int] = {}
    while True:
        levels = {v: 0 for v in left if v not in mate_left}
        queue = deque(levels)
        free_level = len(left) + 1
        while queue:
            u = queue.popleft()
            if levels[u] >= free_level:
                continue
            for v in neighbors[u]:
                if v not in mate_right:
                    free_level = levels[u]
                else:
                    w = mate_right[v]
                    if w not in levels:
                        levels[w] = levels[u] + 1
                        queue.append(w)
        if free_level > len(left):
            break

        def augment(u: int) -> bool:
            for v in neighbors[u]:
                w = mate_right.get(v)
                if (w is None and levels[u] == free_level) or (
                    w is not None and levels.get(w) == levels[u] + 1 and augment(w)
                ):
                    mate_left[u] = v
                    mate_right[v] = u
                    return True
            levels[u] = len(left) + 1
            return False

        for u in left:
            if u not in mate_left and u in levels:
                augment(u)

    reached_left = set(left) - mate_left.keys()
    reached_right: set[int] = set()
    queue = deque(reached_left)
    while queue:
        u = queue.popleft()
        for v in neighbors[u]:
            if v == mate_left.get(u) or v in reached_right:
                continue
            reached_right.add(v)
            w = mate_right[v]
            if w not in reached_left:
                reached_left.add(w)
                queue.append(w)

    cover = (left_set - reached_left) | reached_right
    assert len(cover) == len(mate_left)
    assert all(u in cover or v in cover for u, v in edges)
    return set(vertices) - cover


def hamming_isometry(dimension: int, rng: random.Random) -> list[int]:
    bits = [1 << i for i in range(dimension)]
    rng.shuffle(bits)
    mapping = [rng.randrange(1 << dimension)] * (1 << dimension)
    for v in range(1, len(mapping)):
        low = v & -v
        mapping[v] = mapping[v ^ low] ^ bits[low.bit_length() - 1]
    return mapping


def lift(dimension: int, edges: set[Edge], permutation: list[int], side: int) -> set[Edge]:
    high = 1 << dimension
    right = {edge(permutation[u], permutation[v]) for u, v in edges}
    crossing = maximum_independent_set(list(range(high)), edges & right, side)
    return edges | {(u | high, v | high) for u, v in right} | {(u, u | high) for u in crossing}


def optimize_dimension(dimension: int, edges: set[Edge], direction: int, side: int) -> set[Edge]:
    bit = 1 << direction
    vertices = [v for v in range(1 << dimension) if not v & bit]
    other_edges = {(u, v) for u, v in edges if u ^ v != bit}
    common_edges = {(u, v) for u, v in other_edges if not u & bit and (u | bit, v | bit) in other_edges}
    crossing = maximum_independent_set(vertices, common_edges, side)
    return other_edges | {(v, v | bit) for v in crossing}


def optimize(dimension: int, edges: set[Edge], rng: random.Random, sweeps: int) -> set[Edge]:
    directions = list(range(dimension))
    for _ in range(sweeps):
        before = len(edges)
        rng.shuffle(directions)
        for d in directions:
            edges = optimize_dimension(dimension, edges, d, rng.randrange(2))
        assert len(edges) >= before
        if len(edges) == before:
            break
    return edges


def dump(path: Path, edges: set[Edge]) -> None:
    path.write_text("".join(f"{u} {v}\n" for u, v in sorted(edges)))


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("dim", type=int, help="Dimension of the input graph")
    parser.add_argument("input", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--trials", type=int, default=500)
    parser.add_argument("--seed", type=int, default=86)
    args = parser.parse_args()
    rng = random.Random(args.seed)
    edges = read_edges(args.input)
    verify_faces(args.dim, edges)
    best: set[Edge] = set()
    for i in range(args.trials):
        permutation = hamming_isometry(args.dim, rng)
        candidate = lift(args.dim, edges, permutation, i % 2)
        if len(candidate) + 5 >= len(best) or i % 25 == 0:
            candidate = optimize(args.dim + 1, candidate, rng, 4)
        if len(candidate) > len(best):
            verify_faces(args.dim + 1, candidate)
            best = candidate
            dump(args.output, best)
            print(f"trial {i}: Q{args.dim + 1} has {len(best)} edges", flush=True)


if __name__ == "__main__":
    main()
