"""Verify explicit finite lower bounds for Erdős Problem 86.

Run python3 verify.py in the extracted directory. Vertices are integers whose
binary digits are coordinates. Each input line is one undirected edge.

Construction: lift the published 1,532-edge Q9 witness by @Bil812, align two
copies using cube automorphisms, and select crossing edges using a bipartite
vertex cover of the common horizontal graph. Any square using the new
coordinate needs a common horizontal edge and both crossing edges at its
endpoints. Keeping crossing edges on an independent set rules out those
squares. Coordinate optimizations apply the same argument to each axis.

Input source: https://github.com/Bil812/erdos86-q9-c4
Comparison: https://github.com/rafalwronapl/erdos86-hypercube-c4
"""

from hashlib import sha256
from itertools import combinations
from pathlib import Path
import re


def read_certificate(path: Path, dimension: int) -> list[tuple[int, int]]:
    edges = []
    seen = set()
    limit = 1 << dimension
    for index, line in enumerate(path.read_text(encoding="ascii").splitlines(), 1):
        try:
            u, v = map(int, line.split())
        except ValueError as exc:
            raise ValueError(f"{path.name}:{index}: expected two integers") from exc
        if not (0 <= u < v < limit) or (u ^ v).bit_count() != 1:
            raise ValueError(f"{path.name}:{index}: invalid cube edge {(u, v)}")
        if (u, v) in seen:
            raise ValueError(f"{path.name}:{index}: duplicate edge {(u, v)}")
        seen.add((u, v))
        edges.append((u, v))
    return edges


def check_faces(dimension: int, edges: set[tuple[int, int]]) -> int:
    # Each 4-cycle flips two different coordinates twice, so it is one of
    # these faces. The loop counts each face at its least vertex.
    faces = 0
    for i, j in combinations(range(dimension), 2):
        a, b = 1 << i, 1 << j
        for root in range(1 << dimension):
            if root & (a | b):
                continue
            faces += 1
            u, v, w = root | a, root | b, root | a | b
            if {(root, u), (root, v), (u, w), (v, w)} <= edges:
                raise ValueError(f"4-cycle through face {(root, u, w, v)}")
    return faces


def check_common_neighbors(dimension: int, edges: list[tuple[int, int]]) -> None:
    # This also works for non-cube graphs. Opposite vertices of a 4-cycle
    # have two distinct common neighbors.
    neighbors = [[] for _ in range(1 << dimension)]
    for u, v in edges:
        neighbors[u].append(v)
        neighbors[v].append(u)
    first_center = {}
    for center, row in enumerate(neighbors):
        for pair in combinations(sorted(row), 2):
            if pair in first_center:
                previous = first_center[pair]
                raise ValueError(f"4-cycle at pair {pair}, centers {previous} and {center}")
            first_center[pair] = center


def main() -> None:
    directory = Path(__file__).parent
    for dimension in (10, 11):
        paths = sorted(directory.glob(f"q{dimension}-*-edges.txt"))
        if len(paths) != 1:
            raise ValueError(f"Expected one Q{dimension} certificate")
        path = paths[0]
        name = re.fullmatch(r"q\d+-(\d+)-edges\.txt", path.name)
        if name is None:
            raise ValueError(f"Invalid certificate file name: {path.name}")
        edges = read_certificate(path, dimension)
        expected_count = int(name[1])
        if len(edges) != expected_count:
            raise ValueError(f"Expected {expected_count} edges, found {len(edges)}")
        faces = check_faces(dimension, set(edges))
        check_common_neighbors(dimension, edges)
        print(f"Q{dimension}: {len(edges)} edges, {faces} faces, no 4-cycle")
        print(f"SHA-256 {sha256(path.read_bytes()).hexdigest()}  {path.name}")


if __name__ == "__main__":
    main()
