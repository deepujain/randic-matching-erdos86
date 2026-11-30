# Square-free hypercubes and Randić matching bounds

Two results in graph theory, with proof files, figures, and reproducible checks. Prepared with OpenAI Codex for [@deepujain](https://github.com/deepujain).

## Erdős #86 · How many cube edges can we keep?

Start with a hypercube and remove enough edges that no square is left. These two constructions show what is achievable in dimensions 10 and 11. Erdős #86 asks whether the largest possible fraction of retained edges tends to one half as the dimension grows. [Problem statement](https://lefttosolve.com/p/Erdos86.erdos_86)

| Cube | Edges kept | Fraction of the cube |
| --- | ---: | ---: |
| $Q_{10}$ | **3,324** | 64.9% |
| $Q_{11}$ | **7,178** | 63.7% |

![Two cube layers share one edge. Keeping the crossings at both endpoints creates a square. Omitting one of those crossings lets three of the four possible crossings stay.](figures/cube-crossings.png)

Split the cube into two layers. Each layer in the drawing keeps the same blue edge, and the faint lines show the cube outline. Keeping the crossing edges at *both* endpoints of the blue edge creates a square. In general, if a layer has $N$ vertices and the shared-edge graph has maximum matching size $\nu$, exactly $N-\nu$ crossing edges can be kept. The search uses this rule to build the two certificates above. The asymptotic question remains open.

[Download both certificates and the verifier](https://github.com/deepujain/randic-matching-erdos86/releases/download/v1.0.0/Erdos86-finite-certificates.zip) · [Construction replay and provenance](erdos86/README.txt)

## Randić matching · How small can the score be?

The Randić score discounts an edge when its endpoints have many neighbors. If a graph has $k$ pairwise disjoint edges, its score is at least $k^{2/3}$. A single edge attains equality. Lean checks this bound. [Lean proof](RandicMatching.lean)

![The ratio R(G) divided by k to the two-thirds approaches about 2.381 for the general construction and 3 for the bipartite construction. A single edge attains the uniform lower bound of 1.](figures/randic-limits.png)

For large maximum matching size $k$, the lowest possible ratio $R(G)/k^{2/3}$ tends to **$3/\sqrt[3]{2}$** over all graphs and **$3$** over bipartite graphs. The chart plots explicit constructions. The written proof gives lower bounds that meet their limits. [Written proof](randic/proof.txt) · [Companion visual explainer on fractional matching and rank](https://deepujain.github.io/randic-matching-conjecture/)

<details>
<summary>Definitions, verification, and sources</summary>

The Randić index of a finite simple graph is $R(G)=\sum_{uv\in E(G)}1/\sqrt{d(u)d(v)}$, where $d(u)$ is the degree of $u$. Akbari et al. ask for a positive uniform coefficient and suggest $1$. Their generalized windmill supplies the general-graph construction above. An earlier Lean proof establishes the coefficient $2^{-1/3}$. [Original paper](https://arxiv.org/html/2402.12884v2#S5) · [Earlier Lean proof](https://github.com/lefttosolve2/open-math-agents/pull/37560)

Install elan for the Lean check. Figure regeneration uses Python 3.11 or later and Matplotlib. Run the commands from the repository root. The Python verifier checks both edge lists and rules out squares by two independent methods. [elan](https://github.com/leanprover/elan)

~~~sh
lake update
lake exe cache get
lake env lean RandicMatching.lean
python3 erdos86/verify.py
python3 figures/generate.py
~~~

The Randić bound was also tested on all 21 coordinate cuts of the two cube witnesses. On those cuts, counting vertices gave a tighter matching bound. [Numerical example](randic/proof.txt#L170)

</details>
