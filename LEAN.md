# Switches in links of simplex families in Lean 4

[Paper](paper.pdf) · [Decomposition statements](formal/LinkBridge.lean) · [Public workflow](https://github.com/Javilop/erdos-719-link-switches/actions/workflows/verify.yml)

## Scope

The supplement proves the covering assertions in Theorems 1, 4 and 5, with the original decomposition conclusion under the respective hypotheses of Theorems 4 and 5. The schedule uses the pressure test with a common integer denominator. The general case of Problem 719 remains outside the scope of the statements.

The namespace is `Sauer.Switches`. In Lean, `k` counts the elements in a face and the link rows have size `k+1`. The paper writes `k` for the size of a row. A mark may be shared by at most two members, and the same member cannot occur in the lists of distinct marks.

| Assertion | Formal reference |
| --- | --- |
| A switch strictly increases the number of selected rows outside the reference packing | [Marking.move](formal/LinkOrigin.lean) |
| Theorem 1, including a cover or a larger packing in one phase | [Marking.phase and switch_cover](formal/LinkPhase.lean) |
| Matching with common denominator and construction of the marks | [fractional](formal/LinkFraction.lean) and [assign](formal/LinkAssign.lean) |
| Lemma 2 in integer form, including restrictions to smaller families | [Load.hereditary](formal/LinkLoad.lean) |
| Lifting all points of a core and adding their payments | [untouched](formal/LinkPrices.lean) and [combine](formal/LinkSchedule.lean) |
| Theorem 4 for a deletion schedule, including arbitrary further deletions | [Schedule.pay](formal/LinkSchedule.lean) |
| Cover of the residual family using minimal sets violating Hall’s condition | [sparse_price](formal/LinkBargain.lean) |
| Theorem 5 for one maximum packing | [twin_cover](formal/LinkTwin.lean) |
| The two restricted decomposition statements compared with Formal Conjectures | [erdos_719_switches and erdos_719_twin](formal/LinkBridge.lean) |

Theorem 1 leaves the original packing exempt from payment. The proof maintains a packing of the same size, each of whose members contains some mark. A missed member outside the original packing gives a switch or a strict increase of packing size. Theorem 4 uses the original packing when lifting.

For the pressure test a loose source may assign its full weight to itself. For the other sources the capacity for each target is indexed by the set difference, a singleton for a distinct source with positive weight. A packing containing the target has no other positive sender there. A schedule ends at the empty family and allows empty links. Their deletion steps can be discarded. The integer test is what Lean uses. Clearing denominators, the linear programming duality in Lemma 3, complexity bounds and the worked examples are handled in the article.

For Theorem 5 the proof uses the following argument in place of a connected-component count. Take a minimal set of unpaid members with fewer owners than members. Removing any one member keeps all its owners, since every proper subset satisfies Hall’s inequality. Each such owner sees two members in the set and hence none outside it. There must be a touching pair, which shares one payment. This pays for the set at a cost of at most the number of its owners. Continue on the remaining unpaid members.

## Reproduce from a clean checkout

Use Lean and Mathlib v4.33.1 on a system with Git, curl, Python 3 and the Lean toolchain. The workflow installs Lean on Ubuntu using the pinned helper in `ci`. The unmodified paper and the Python examples have their own job.

```bash
sha256sum --check SHA256SUMS
python3 -B ci/upstream.py --upstream
python3 -B ci/fetch.py
cd formal
lake exe cache get $(cat MathlibModules.txt)
lake build --wfail
lake env lean -DwarningAsError=true Audit.lean > ../axioms.txt
python3 -B ../ci/upstream.py --axioms ../axioms.txt
lake env leanchecker --fresh -v Audit
cd ..
python3 -B ci/negative-lean.py
```

The dependency fetch is for a clean directory. It checks out the precise revisions in the manifest. The release includes 22 local Lean files counting the audit module. The axiom check reads 82 reports and permits only `propext`, `Classical.choice` and `Quot.sound`. The fresh kernel replay is a separate step. The negative controls first recompile twelve unchanged copies of declarations, then change one premise or conclusion per copy. A proof error is required in each changed copy. Those tests measure sensitivity of these proofs to the edits. They do not decide whether the altered claims are true.
