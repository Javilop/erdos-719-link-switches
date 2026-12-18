# Running the checks

From the repository root use `python3 -B checks/verify.py`. The driver replays the suite with two hash seeds and compares both outputs to [the record](counts.txt).

- [basics.py](basics.py) checks packings, covers, rational weights for inequality (1) and strict obstructions from (2). The simple weight generator tries equal weights. Failure of those weights alone cannot certify infeasibility.
- [transfer.py](transfer.py) constructs a marking by bipartite matching, checks it, performs switches and restarts after each augmentation.
- [construct.py](construct.py) lifts a reduced cover and handles a supplied sequence of cores. The separate two-face procedure returns a cover or a larger packing.
- [controls.py](controls.py) compares matching against direct enumeration of all marker choices until it finds one or exhausts them. The packing test for the enumeration uses intersection sizes. The final answers are also tested directly for inclusion and size.

The two exhaustive domains are the families of pairs and of triples on five labelled points. The larger tests use specified constructions, including ranks six through nine for the lifting checks. The code accepts explicit rational certificates. The LP feasibility assertion and the unbounded statements use the proofs in the paper.
