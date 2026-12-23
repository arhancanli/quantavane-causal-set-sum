# The path sum over all causal sets is smaller than their number by a factor 2^(-c n²)

**Arhan Canli** (Quantavane). Preprint, version 2.1, 23 December 2026: [`paper/main.pdf`](paper/main.pdf). Proved in Lean 4. Not peer reviewed.

In causal set theory spacetime is a finite partial order, and quantum gravity is a sum over all of them, weighted by exp(i S) with the Benincasa-Dowker-Glaser action S. Almost all
large partial orders look nothing like a spacetime. The question is whether their contributions cancel.

**Theorem.** Let S = c₀N₀ + ... + c₍K₋₁₎N₍K₋₁₎, where N_j counts the pairs x < y with exactly j elements between them. If b·c₀ is not a multiple of 2π, there is an explicit c > 0 such that,
for all large n, the sum of exp(i b S) over **all** partial orders on n points is at most 2^(-c n²) times the number of them. The same holds for naturally labelled and for unlabelled causal sets.

The proof needs no "typical" order, no saddle point and no leading-order approximation, and it covers the action in every dimension.

**What it does not say.** It compares the sum with the number of orders. It does not show that spacetime-like orders dominate: what is left is still far larger than the number of those. The constant c is tiny
and the threshold for n is not explicit. Smeared (intermediate-scale) actions are not covered.

**Earlier work.** Loomis and Carlip (1709.00064), Mathur, Singh and Surya (2009.07623), and Carlip, Carlip and Surya (2209.00327, 2311.18238) showed suppression for two-level and typical layered orders, to leading order.
Four preprints on Zenodo, all older than the first version of this paper, study exact sums over classes of layered orders; none treats the sum over all orders. S. Kaneko ([7 October 2026](https://doi.org/10.5281/zenodo.23128024)) finds a class of three-layer orders whose sum with the link action grows like exp(0.049 n²) at a coupling where the leading-order estimates predict suppression. An anonymous preprint ([2 December 2026](https://doi.org/10.5281/zenodo.24751936)) shows for two-layer orders that the exact sums do not follow the leading-order estimate; with each isomorphism class counted once, the sum is exponentially large in n² at phase π per link, and for infinitely many n on a set of couplings of positive measure in the window where suppression was predicted. D. Rozhkov ([6 December 2026](https://doi.org/10.5281/zenodo.24890587)) and D. V. Vi ([14 December 2026](https://doi.org/10.5281/zenodo.25191827)) study three-layer orders with the full action in d = 4. Vi's Theorem 3 has the same rate as our theorem, for one class of orders. Kaneko's Proposition 1 is the exact formula for the sum over labelled two-layer orders that our paper uses as a check. We found these works on 23 December 2026, after version 2.0 was public.
We found no earlier bound for the sum over all orders. If you know one, please open an issue and it will be credited.

**Version 2.1** adds this credit. The theorem, the proof and the Lean files are unchanged.

## The idea
In a typical order there is a middle layer and an upper layer, and most links between them can be switched on or off without changing anything else in the action. Each such switch multiplies the sum by (1 + e^(i b c₀))/2, which is smaller
than 1 in size. The *switching lemma* says exactly when a link can be switched, and it holds for every n. The rest of the proof shows that all but a fraction 2^(-c n²) of all orders have at least n²/700 such links.

## The proof is checked by Lean
The whole theorem is proved in Lean 4 with Mathlib, for labelled, naturally labelled and unlabelled causal sets, with the constants of the paper. It has no hypothesis except K ≥ 1, no gaps, and it uses only the three
standard axioms of Lean.

| Statement | Lean name |
|---|---|
| Switching lemma; exact cancellation bound | `QGCaus.switch_set`; `QGCaus.cube_bound` |
| Few graphs cover all triangle-free graphs (from Szemerédi's regularity lemma) | `QGCF.weak_container` |
| Theorem 1, labelled and natural orders | `QGCF.path_sum_le'` |
| Theorem 1, unlabelled orders | `QGCF.path_sum_unl_le'` |
| Theorem 1, the form 2^(-c n²) | `QGCF.path_sum_small'` |

[The workflow "Lean proof"](https://github.com/arhancanli/quantavane-causal-set-sum/actions/workflows/lean.yml) builds everything from the sources on a GitHub machine, searches for gaps, prints the axioms and replays the files through Lean's
kernel. To do it yourself (needs [elan](https://github.com/leanprover/elan)):
```sh
cd lean && lake exe cache get && lake build && lake env lean Statements.lean
```
What Lean cannot check is whether the definitions say what they should. They are short: see `lean/QGCausDefs.lean` for orders and the action, and `unl` in `lean/QGCFUnl.lean` for isomorphism classes.

`tests/` has a brute-force test of the switching lemma for n ≤ 5 and a sample for n = 6, with controls that must fail: `python3 tests/switch_test.py 5`.

## Use of AI
AI tools were used for assistance in all parts of this work: finding and writing the proof, the Lean files, the programs, the literature search, the internal checks and the text. The author takes responsibility for the
content. Nobody outside the project has checked it yet.

## Licence
Copyright (c) 2026 Arhan Canli (Quantavane). Text: CC BY 4.0 (`LICENSE`). Code: MIT (`LICENSE-CODE`).
