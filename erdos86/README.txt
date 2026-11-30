Erdős 86 — finite C4-free hypercube constructions

Run "python3 verify.py" after extracting this archive. The verifier checks
edge validity, uniqueness, and edge count, then rules out 4-cycles by
enumerating cube faces and separately by counting common neighbors.

The Q10 and Q11 edge counts are finite lower bounds for ex(Q_n, C4).
Rafal Wrona's published comparison edge lists have 3,304 and 7,164 edges:
https://github.com/rafalwronapl/erdos86-hypercube-c4

Construction replay (Python 3.14.7 used):
1. Download edges_q9_1532.txt from
   https://github.com/Bil812/erdos86-q9-c4/blob/main/edges_q9_1532.txt
   SHA-256 d701bd189b9c79466089a2a1f8601c2fcbf82833f0a7c717938c35da1f52a8b1
   Credit: @Bil812 for the starting Q9 graph.
2. Run python3 search.py 9 edges_q9_1532.txt q10.txt --trials 22 --seed 86
3. Run python3 search.py 10 q10.txt q11.txt --trials 13 --seed 864

The replay produced a byte-for-byte match for both supplied edge lists.

The supplied edge lists can be verified directly without replaying the search.
The asymptotic conjecture remains open.
