# $\operatorname{Rayo}(54) = 2$ and $\operatorname{Rayo}(55) = 3$

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.22089205.svg)](https://doi.org/10.5281/zenodo.22089205)

End-to-end Lean 4.36.0 formalization, manuscript, and independent C++17/Python verification suites proving the exact values of Rayo's function through 55 symbols in Rayo's original primitive first-order language of set theory:

$$
\operatorname{Rayo}(n) =
\begin{cases}
0, & 0 \le n \le 9, \\
1, & 10 \le n \le 29, \\
2, & 30 \le n \le 54, \\
3, & n = 55.
\end{cases}
$$

In particular, under the bounded-length convention permitting *at most* $n$ symbols, **$\operatorname{Rayo}(54) = 2$ and $\operatorname{Rayo}(55) = 3$** (equivalently $\operatorname{Rayo}_{<}(55) = 2$ and $\operatorname{Rayo}_{<}(56) = 3$ under the strict-length convention).

- **Manuscript**: [`paper/main.pdf`](paper/main.pdf) and [`paper/main.tex`](paper/main.tex) (32 pages, 9 tables, 3 figures, technical appendix).
- **Primary end-to-end Lean 4 formalization**: [`lean/Rayo.lean`](lean/Rayo.lean) (Lean 4.36.0 standard library only, no Mathlib, no Lake).
- **Independent C++17/Python verification suites**: [`results/`](results/).
- **Archived v1.0.1 55-symbol upper bound**: [`formula.txt`](formula.txt), [`count.py`](count.py), [`note.tex`](note.tex), [`note.pdf`](note.pdf) (preserved verbatim at the repository root and tag [`v1.0.1`](https://github.com/fbhou/rayo-55/releases/tag/v1.0.1)).

---

## Optimal 55-Symbol Definitions of $2$

The language uses Rayo's primitive grammar:

```text
φ ::= u∈v | u=v | (¬φ) | (φ∧ψ) | ∃u(φ)
```

with every variable, relation symbol ($\in$, $=$), connective ($\neg$, $\wedge$), quantifier ($\exists$), and parenthesis counting as one symbol. Two structurally distinct optimal 55-symbol formulas uniquely define $2 = \{\varnothing, \{\varnothing\}\}$ over the full well-founded universe $V$:

1. **Six-atom, bounded-quantifier formula $\varphi_1$** ([`formula.txt`](formula.txt), v1.0.1; uses Extensionality and Foundation):
   ```text
   ∃a(∃b(((a∈b∧(a∈x∧b∈x))∧(¬∃c(∃d((c∈d∧(d∈x∧(¬a=c)))))))))
   ```
2. **Five-atom, quantifier-depth-2 formula $\varphi_2$** ([`results/Rayo-optimality/upper55.txt`](results/Rayo-optimality/upper55.txt); uses Extensionality only):
   ```text
   (¬∃a((¬(∃b((b∈x∧(¬a=b)))∧(¬(∃b(b∈a)∧∃b((b∈x∧a∈b))))))))
   ```

No formula of length at most 54 uniquely defines any finite ordinal $m \ge 2$, and no formula of length 55 uniquely defines any finite ordinal $m \ge 3$.

---

## End-to-End Lean 4.36.0 Formalization (`lean/`)

The self-contained Lean 4.36.0 development under [`lean/`](lean/) proves both main theorems from raw primitive symbol streams over an explicit universe-polymorphic iterative set universe `Rayo.Iterative.V.{u}` (Aczel well-founded trees modulo extensional bisimulation), with no Mathlib, no Lake, and no external search or proof-compression tools in the trusted computing base.

| Public theorem | Module | Statement | `native_decide` calls |
|---|---|---|---:|
| `Rayo.global_tokens` | [`lean/Proofs/Result.lean`](lean/Proofs/Result.lean) | $\forall n,\; (\exists m \ge 2,\; \mathrm{TokenName}\;V.\{u\}\;n\;m) \leftrightarrow 55 \le n$ | 54 |
| `Rayo.global_threshold` | [`lean/Proofs/Result.lean`](lean/Proofs/Result.lean) | $\forall n,\; 3 \le \mathrm{rayo}\;V.\{u\}\;n \leftrightarrow 55 \le n$ | 54 |
| `Rayo.global_plateau` | [`lean/Proofs/Result.lean`](lean/Proofs/Result.lean) | $\forall n,\; 30 \le n \le 54 \to \mathrm{rayo}\;V.\{u\}\;n = 2$ | 54 |
| `Rayo.global_value` | [`lean/EdgeProofs/Finish.lean`](lean/EdgeProofs/Finish.lean) | $\mathrm{rayo}\;V.\{u\}\;55 = 3$ | 95 |
| `Rayo.result` | [`lean/Rayo.lean`](lean/Rayo.lean) | Conjunction of all four theorems above | 95 |

### Trust boundary and recorded verification

- **Standard axioms only on all structural proofs**: Every parsing, named-shadowing, iterative set-model, analytic-reduction, enumeration-coverage, certificate-soundness, and positive-control theorem (including `Controls.source_names_two`, `Controls.protects_published`, and `Controls.protects_alternate`) uses **0 `native_decide`** and depends only on `propext`, `Classical.choice`, and `Quot.sound` (zero `sorry`, zero custom axioms).
- **Closed computations**: `Rayo.global_threshold` uses 54 closed `native_decide` checks covering 52 disjoint regions (613 batches, 19,557,987 candidates, 12,083 verified exceptions); `Rayo.global_value` and `Rayo.result` add 41 more covering 39 boundary regions (538 batches, 21,292,751 candidates, 10,225 verified exceptions), for 95 in total.
- **Independent kernel replay**: Archived logs under [`lean/verification/`](lean/verification/) record a full clean rebuild from an empty directory (`3,532.9 s` at 5 jobs on Windows x64, [`build.txt`](lean/verification/build.txt)), axiom audit ([`axioms.txt`](lean/verification/axioms.txt)), and empty-environment replays passing both `leanchecker --fresh -v Rayo` and `leanchecker-paranoid --fresh -v Rayo` ([`replay.txt`](lean/verification/replay.txt)).

### Reproducing the Lean 4 proof

Requires Lean 4.36.0 (standard library + bundled `leanc`) and Python 3.9+ (standard library):

```sh
cd lean

# Full end-to-end rebuild from scratch + controls + axiom audit + leanchecker --fresh
python -B verify.py --lean /path/to/lean --jobs 4 --kernel

# Main threshold only (Rayo(54) = 2, 54 native_decide, without boundary)
python -B verify.py --lean /path/to/lean --jobs 4 --main-only --kernel

# Re-run controls, axiom audit, and kernel replay against an existing .build/
python -B verify.py --lean /path/to/lean --inspect --kernel

# Inspect exception archives without invoking Lean
python -B tools/read_case.py
```

See [`lean/README.md`](lean/README.md) and [`lean/PROOF.md`](lean/PROOF.md) for full module and architecture documentation.

---

## Independent C++17/Python Verification Suites (`results/`)

The [`results/`](results/) directory archives the human-readable conceptual proof's independent algorithmic verification suites (using completely distinct representations, $q=3$ Boolean-circuit reductions, dual sparse enumerators, and standalone proof-certificate replay):

- **[`results/Rayo-search/`](results/Rayo-search/)**: Bounded-quantifier and full-universe quantifier-depth-$\le 2$ dynamic-programming searches (`verify.py`, `depth2.py`), confirming optimality of 55 in both fragments, checking $\varphi_2$, and establishing the exact first naming lengths $10, 30, 55$ for $0, 1, 2$ (supplying the $<1\text{ s}$ budget-29 check for the $10 \le n \le 29$ regime of Corollary 1.4).
- **[`results/Rayo-optimality/`](results/Rayo-optimality/)**: Independent $L \le 54$ verification (`verify.py`): dual $q=3$ Boolean circuits (`98,173,067` bit-parallel / `134,154,991` scalar tests for `onechange.in`; `9,139,024` for `nested.in`), dual sparse enumerators (`4,338,504` pruned encodings), standalone certificate replay (`4,338,289` replayed), and Lean 4 proofs of the remaining 215 terminal cases plus $\varphi_2$ ([`Manual.lean`](results/Rayo-optimality/Manual.lean), 216 declarations).
- **[`results/Rayo-optimality/boundary/`](results/Rayo-optimality/boundary/)**: Independent $L = 55$ boundary verification (`verify55.py`): dual enumerators for $(4,6,2)$ and $(4,5,4)$ (`42,536,688` pruned encodings), corrected multi-stage refinement pipeline (`play.cpp` minimal-member edge-orientation fix + upward-chain regression controls, [`corrected.log`](results/Rayo-optimality/boundary/corrected.log)), and 322 Lean 4 terminal theorems ([`Boundary.lean`](results/Rayo-optimality/boundary/Boundary.lean) + [`Corrections.lean`](results/Rayo-optimality/boundary/Corrections.lean)).

Quick checks:

```sh
# Original v1.0.1 55-symbol counter
python count.py

# Restricted-grammar and depth-<=2 initial-value checks (< 5 s)
python results/Rayo-search/verify.py

# Independent C++17/Python threshold and boundary suites (requires g++ -pthread and Lean 4.36.0)
python results/Rayo-optimality/verify.py
python results/Rayo-optimality/boundary/verify55.py
```

---

## Releases, Archived v1.0.1, and Zenodo

The official GitHub–Zenodo integration is enabled for this repository:

- **Stable concept DOI (all versions)**: [`10.5281/zenodo.22089205`](https://doi.org/10.5281/zenodo.22089205)
- **Current release `v2.0.0` (end-to-end Lean 4 formalization, manuscript, and verification suites)**: release [`v2.0.0`](https://github.com/fbhou/rayo-55/releases/tag/v2.0.0), version DOI [`10.5281/zenodo.25729394`](https://doi.org/10.5281/zenodo.25729394)
- **Archived `v1.0.1` (original 6-atom 55-symbol upper bound $\varphi_1$)**: release [`v1.0.1`](https://github.com/fbhou/rayo-55/releases/tag/v1.0.1), version DOI [`10.5281/zenodo.22089268`](https://doi.org/10.5281/zenodo.22089268). The original root files [`formula.txt`](formula.txt), [`count.py`](count.py), [`note.tex`](note.tex), and [`note.pdf`](note.pdf) remain preserved at the repository root for backward compatibility.

---

## Provenance and AI Disclosure

- The earlier v1.0.1 6-atom 55-symbol upper-bound construction $\varphi_1$ arose on 2026-08-25 with OpenAI GPT-5.6 Sol.
- The mathematical derivations, search and verification programs, computations, and complete end-to-end Lean 4.36.0 formalization underlying $\operatorname{Rayo}(54) = 2$ and $\operatorname{Rayo}(55) = 3$ were carried out with GPT-6.3 Astra.
- The English LaTeX manuscript (`paper/main.tex`), repository integration, and independent verification audits were prepared with Antigravity (Gemini 4 Neon).
- The human author (Quanxi Ju) selected the problem, guided the direction of the research, and takes responsibility for the manuscript and repository, but has not personally checked every mathematical argument, program, or formalization line by line.

## License

[MIT + NO CLAUDE License (MITNC-1.0)](LICENSE).
