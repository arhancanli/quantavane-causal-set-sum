# The path sum over all causal sets is smaller than their number by a factor 2^(-c n²)

**Arhan Canli** (Quantavane). Preprint, 22 December 2026: [`paper/main.pdf`](paper/main.pdf). Not peer reviewed.

In causal set theory spacetime is a finite partial order, and quantum gravity is a sum over all of them, weighted by exp(i S) with the Benincasa-Dowker-Glaser action S. Almost all
large partial orders look nothing like a spacetime. The question is whether their contributions cancel.

**Theorem.** Let S = c₀N₀ + ... + c₍K₋₁₎N₍K₋₁₎, where N_j counts the pairs x < y with exactly j elements between them. If b·c₀ is not a multiple of 2π, there is an explicit c > 0 such that,
for all large n, the sum of exp(i b S) over **all** partial orders on n points is at most 2^(-c n²) times the number of them. The same holds for naturally labelled and for unlabelled causal sets.

The proof needs no "typical" order, no saddle point and no leading-order approximation, and it covers the action in every dimension.

**What it does not say.** It compares the sum with the number of orders. It does not show that spacetime-like orders dominate: what is left is still far larger than the number of those. The constant c is tiny
and the threshold for n is not explicit. Smeared (intermediate-scale) actions are not covered.

**Earlier work.** Loomis and Carlip (1709.00064), Mathur, Singh and Surya (2009.07623), and Carlip, Carlip and Surya (2209.00327, 2311.18238) showed suppression for two-level and typical layered orders. We found no earlier bound for the
sum over all orders. If you know one, please open an issue and it will be credited.

## The idea
In a typical order there is a middle layer and an upper layer, and most links between them can be switched on or off without changing anything else in the action. Each such switch multiplies the sum by (1 + e^(i b c₀))/2, which is smaller
than 1 in size. The *switching lemma* says exactly when a link can be switched, and it holds for every n. The rest of the proof shows that all but a fraction 2^(-c n²) of all orders have at least n²/700 such links.

## What is checked by computer
| Part | Status |
|---|---|
| Switching lemma, cube bound, exact inequality for the sum over all orders | proved in Lean 4, standard axioms only (`lean/`) |
| Counting of switchable links | proof on paper, read twice inside the project; not in Lean |
| Container theorem for triangle-free graphs (Balogh, Morris, Samotij, 1801.04584, Theorem 2.1) | quoted |
| Brute-force test of the lemma, n ≤ 5 and a sample for n = 6, with controls that must fail | `tests/` |

```sh
cd lean && lake exe cache get && lake build      # needs elan; downloads Mathlib
cd tests && python3 switch_test.py 5             # a second
```

## Use of AI
AI tools were used for assistance in all parts of this work: finding and writing the proof, the Lean files, the programs, the literature search, the internal checks and the text. The author takes responsibility for the
content. Nobody outside the project has checked it yet.

## Licence
Copyright (c) 2026 Arhan Canli (Quantavane). Text: CC BY 4.0 (`LICENSE`). Code: MIT (`LICENSE-CODE`).
