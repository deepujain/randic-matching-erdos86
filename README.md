# Randić matching bounds and finite certificates for Erdős #86

Research notes and reproducible certificates prepared with OpenAI Codex for [@deepujain](https://github.com/deepujain).

## Randić index and matching number

For a finite simple graph $G$, let $d(u)$ be the degree of vertex $u$, and let $\nu(G)$ be the matching number. The Randić index is $R(G)=\sum_{uv\in E(G)}1/\sqrt{d(u)d(v)}$.

- **Sharp uniform bound.** Every finite simple graph satisfies $R(G)\ge \nu(G)^{2/3}$. A single edge attains equality. Lean verifies the inequality and the explicit lower bound $\tfrac32 k^{2/3}-\tfrac34 k^{1/3}$ for a matching of size $k$. [Lean source](RandicMatching.lean)
- **Optimal limiting constants.** The infimum of $R(G)/k^{2/3}$ over graphs with matching number $k$ tends to $3/\sqrt[3]{2}$ as $k$ tends to infinity. For bipartite graphs the limit is $3$. The written proof contains both lower bounds and constructions attaining the limits. [Written proof](randic/proof.txt)

Akbari, Ghasemi Nezhad, Ghazizadeh, Haslegrave, and Tohidi pose the positive-constant conjecture in Section 5 and suggest $c=1$. The earlier Lean proof by @vjdad4m establishes $c=2^{-1/3}$. The general upper construction for the limiting constant comes from Akbari et al. [Original paper](https://arxiv.org/html/2402.12884v2#S5) · [Earlier Lean proof](https://github.com/lefttosolve2/open-math-agents/pull/37560)

To check the Lean source, install elan and run these commands from the repository root. The project pins Lean and Mathlib. The last two lines printed by Lean list the axioms used by the two theorems. [elan](https://github.com/leanprover/elan)

~~~sh
lake update
lake exe cache get
lake env lean RandicMatching.lean
~~~

## Erdős problem #86

The edge lists certify finite lower bounds for the largest square-free subgraph of the $n$-dimensional hypercube. The asymptotic density question remains open. [Problem statement](https://lefttosolve.com/p/Erdos86.erdos_86)

| Cube | Verified edge count | Edge list |
| --- | ---: | --- |
| $Q_{10}$ | 3,324 | [q10-3324-edges.txt](erdos86/q10-3324-edges.txt) |
| $Q_{11}$ | 7,178 | [q11-7178-edges.txt](erdos86/q11-7178-edges.txt) |

Run the Python verifier from the repository root. It checks each edge and searches for 4-cycles by enumerating both cube faces and pairs of common neighbors. [Verifier](erdos86/verify.py) · [Construction replay and provenance](erdos86/README.txt)

~~~sh
python3 erdos86/verify.py
~~~

The Randić note also records a test on the 21 coordinate cuts of the two witnesses. The Randić estimates give no improvement on those cuts. A maximum matching in the common graph of the two layers gives the exact crossing-edge count for a fixed cut. [Application and numerical example](randic/proof.txt#L170)
