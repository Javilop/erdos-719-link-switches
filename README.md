# Switches in links of simplex families

Javi Lopez · 18 December 2026

[Paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Lean 4](LEAN.md) · [Public checks](https://github.com/Javilop/erdos-719-link-switches/actions/workflows/verify.yml) · [Erdős Problem 719](https://www.erdosproblems.com/719)

## Result

In a family of distinct *k*-sets, a packing has no repeated (*k* − 1)-set, called a face. Mark one face on each row of a maximum packing P. Assume each marked face occurs at most twice and no member of the family contains two of the marks. There is a cover of the family **outside P** by at most (*k* − 1)|P| faces.

The construction switches to a second packing. The first packing specifies which members may be left out. Using the second one for that purpose can give an incorrect cover.

- Theorem 1 gives the switch argument, including a version with no maximum packing computation when all packings admit marks.
- Lemmas 2 and 3 give a sufficient linear test, inheritance under deletions and a dual obstruction.
- Theorem 4 gives a full cover and an Erdős–Sauer decomposition bound when a sequence of links passes the test. A simple case allows exactly one low-degree face per member in each link, with no bound on the other degrees.
- Theorem 5 gives a separate full cover criterion. Two faces of degree at most two suffice on each row of one maximum packing for *k* ≥ 3.

This is a **partial result** on the decomposition problem. The hypotheses constrain the families covered by the theorems.

## Verification

The [Lean 4 supplement](LEAN.md) proves the covering bounds in Theorems 1, 4 and 5 and the two restricted decomposition statements. It uses integer capacities for the pressure test. The article gives the algorithmic analysis and the duality argument. The finite computations are reproducible checks. With Python 3.10 or later, from this directory run

```sh
shasum -a 256 -c SHA256SUMS
python3 -B checks/verify.py
```

[Testing notes](checks/README.md) · [Expected output](checks/counts.txt) · [File hashes](SHA256SUMS)

## Credit and licensing

The paper uses the link argument of C. Davis and contributors. See the [sources](THIRD-PARTY-NOTICES.md) and the bibliography for scope and related work. Javi Lopez directed the research with extensive assistance from OpenAI Codex in mathematics, research, programming, checks, drafting and revision.

[MIT license for code](LICENSE) · [CC BY 4.0 for text and data](LICENSE-DATA)

## Correction to the comparison

The correction in version 1.1.1 concerns the comparison with [Aharoni and Zerbib, Conjecture 1.10](https://arxiv.org/abs/1611.07497). For rows of size *j*, the factor *j* − 1 used for Erdős–Sauer coincides with their conjectured factor ⌈(*j* + 1)/2⌉ for *j* = 3 and 4. Their factor is smaller from *j* = 5 on. The inequalities proved here and the formal statements are unchanged.
