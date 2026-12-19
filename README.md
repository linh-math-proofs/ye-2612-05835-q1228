# Exact {-1, 0, +1} Linear Circuits for Partial Match Below the Fredman–Volper Exponent

[![Palomar Verified (PALOMAR-2026-12-19-000235)](https://img.shields.io/badge/Palomar-Verified-2ea44f)](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000235&version=1) [![Palomar Mechanical Preflight](https://github.com/linh-math-proofs/ye-2612-05835-q1228/actions/workflows/palomar-preflight.yml/badge.svg)](https://github.com/linh-math-proofs/ye-2612-05835-q1228/actions/workflows/palomar-preflight.yml)

**Author:** Linh V. H. Le (ORCID: [0009-0009-4743-5806](https://orcid.org/0009-0009-4743-5806))  
**Palomar Registry (Lean-verified):** [PALOMAR-2026-12-19-000235](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000235&version=1)  
**Zenodo Archive (Concept DOI):** [https://doi.org/10.5281/zenodo.24963014](https://doi.org/10.5281/zenodo.24963014)  
**Source Problem:** [arXiv:2612.05835](https://arxiv.org/abs/2612.05835)  
**Read:** [Overview](OVERVIEW.pdf) · [Research Note](RESEARCH_NOTE.pdf) · [Review Guide](REVIEW_GUIDE.md) · [Palomar Registry](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000235&version=1)

## Quick Idea (Overview)

[![Research Overview](OVERVIEW.png)](OVERVIEW.pdf)

**Download:** [Overview PDF](https://github.com/linh-math-proofs/ye-2612-05835-q1228/raw/main/OVERVIEW.pdf) · [Research Note PDF](https://github.com/linh-math-proofs/ye-2612-05835-q1228/raw/main/RESEARCH_NOTE.pdf) · [Preview PDFs on Zenodo](https://doi.org/10.5281/zenodo.24963014)

We construct depth-2 linear circuits with entries in {-1, 0, +1} (and {0, 1} on the left) computing the N-th Kronecker power P_1^{⊗N} of the partial-match matrix P_1 = ((1, 0, 1), (0, 1, 1)) with maximum input and output degree O(N^3 2^{(47/160)N}) along N = 2,000,000 d. Hence Γ_δ(P_1; EXACT_Z) <= Γ_δ(P_1; PM1) <= 47/160 = 0.29375 < 1469/5000 = 0.2938 < γ_FV, where γ_FV = 0.293815373... is the Fredman–Volper covering exponent. This answers both parts of Question 12.28 of Lixi Ye (arXiv:2612.05835v1) affirmatively: exact integer circuits beat γ_FV across all query densities via query ownership and a mirror-triangle tensor gadget, without outer orbit superposition.

- **Axioms.** Every verified theorem depends only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). There is no `sorry`, no `native_decide`, and no custom axiom in any proof module (`Defs.lean`, `Solution.lean`, and helper modules); `Challenge.lean` holds `sorry` stubs by design as the challenge specification.
- **Versions.** Lean `v4.35.0` (`leanprover/lean4:v4.35.0`) and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.
- **Size.** 7 Lean modules (6,054 lines total), including the 190-line standalone specification [`Challenge.lean`](Challenge.lean).

## What is proved

The formal statement is fixed in [`Challenge.lean`](Challenge.lean) (190 lines, SHA-256 `f041d6b3d534f509…`), which imports only Mathlib and contains the definitions, sanity anchors, and target theorem statement(s). What a human reviewer must check is only `Challenge.lean` and the Mathlib definitions it uses; Lean's kernel checks everything else.

| declaration | role | module |
|---|---|---|
| `Ye2612.answer` | exported answer / definition | [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean) |
| `Ye2612.main_target` | main verified theorem | [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean) |

**Dictionary to the paper:**

| Lean | Paper |
|---|---|
| `Ye2612.P₁` | Partial-match seed matrix P_1 = ((1, 0, 1), (0, 1, 1)) over Z |
| `Ye2612.partialMatchKron` | Kronecker power P_1^{⊗n} in {0, 1}^{{0,1}^n x {0,1,*}^n} |
| `Ye2612.ExactZCircuit` | Depth-2 EXACT_Z linear circuit C = (L, R) over Z satisfying L R = P_1^{⊗n} |
| `Ye2612.ExactZCircuit.maxDeg` | Maximum circuit degree D(C) = max{deg_L(C), deg_R(C)} |
| `Ye2612.minExactZDeg` | D_{EXACT_Z}(P_1^{⊗n}), minimum maximum degree over all EXACT_Z circuits |
| `Ye2612.deltaExactZ` | Asymptotic degree constant δ_{EXACT_Z}(P_1) = inf_{n >= 1} D_{EXACT_Z}(P_1^{⊗n})^{1/n} |
| `Ye2612.gammaDeltaExactZ` | Asymptotic degree exponent Γ_δ(P_1; EXACT_Z) = log_2 δ_{EXACT_Z}(P_1) |
| `Ye2612.fvPsi` | Fredman–Volper auxiliary function ψ(t) = (1 + t) log_2(1 + t) - t log_2 t |
| `Ye2612.gammaFV` | Fredman–Volper covering exponent γ_FV = 0.293815373... (unique positive root of ψ(t) = 1) |
| `Ye2612.Question1228` | Ye arXiv:2612.05835v1 Question 12.28: Γ_δ(P_1; EXACT_Z) < γ_FV |
| `Ye2612.PM1Circuit` | Depth-2 PM1 linear circuit with all entries of L and R in {-1, 0, +1} |
| `Ye2612.ColoredPM1Circuit.tauVolume` | Colored τ-volume Υ_{C, χ}(τ) = sum_{ζ in Z_use} deg_L(C_ζ)^τ deg_R(C_ζ)^{1 - τ} |
| `Ye2612.exists_fv_colored_circuit` | Lemma 2: Fredman–Volper 1-color PAR circuit C_FV(N, K, r) and τ-volume bound |
| `Ye2612.exists_mirror_triangle_circuit` | Proposition 3: Mirror-triangle (A + 1)-color PM1 circuit C_tri with exponent H(s, τ) |
| `Ye2612.uniform_mixed_slice_rebalancing` | Lemma 4: Uniform mixed-slice rebalancing via finite-sum Gaussian potential Φ(λ) |
| `Ye2612.exists_block_balanced_circuit` | Lemma 5: Random-permutation block balancing lifting (P_{k,S})^{⊗(d-w)} ⊗ (P_{k,S+1})^{⊗w} to P_{kd, K} |
| `Ye2612.cert_triExp_lt_gamma0` | Lemma 6(5): Rational certificate H(s, τ) < γ_0 on [s_-, s_+] x [t_2, t_3] |
| `Ye2612.exists_pm1_circuits_below_r0` | Theorem 1 core bound: PM1 circuits for P_1^{⊗(kd)} of degree <= (N+1) max{(N+1)^2, C_0 N} 2^{(47/160)N} |
| `Ye2612.theorem1_exponent_le` | Theorem 1: Γ_δ(P_1; EXACT_Z) <= 47/160 |
| `Ye2612.main_target` | Affirmative resolution of Question 12.28 (answer = true, Γ_δ(P_1; EXACT_Z) < γ_FV) |

**Scope:** Proves Ye2612.main_target with answer := true, establishing Ye2612.Question1228 (gammaDeltaExactZ < gammaFV) via Ye2612.theorem1_exponent_le (gammaDeltaExactZ <= 47/160) and Ye2612.exists_pm1_circuits_below_r0 (explicit PM1 circuits for P_1^{⊗(2,000,000 d)} of degree O(N^3 2^{(47/160)N})). Independently verified using only standard Lean axioms (propext, Quot.sound, Classical.choice).

**Mechanization boundary:** The entire proof of Theorem 1—including entropy and probabilistic-covering preliminaries, the Fredman–Volper and mirror-triangle colored PM1 circuits, uniform mixed-slice rebalancing, random-permutation block balancing, all ten exact rational-certificate inequalities, and the asymptotic exponent bound Γ_δ(P_1; EXACT_Z) <= 47/160 < γ_FV—is fully mechanized in Lean using only standard axioms. Only the refinement that left-factor entries lie in {0, 1} rather than {-1, 0, +1} is stated in prose without a separate Lean predicate.

See [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) for the verbatim specification, module map, and full trust-base audit.

## Verification status

| check | result |
|---|---|
| Palomar Registry | VERIFIED — independently re-checked and registered as [`PALOMAR-2026-12-19-000235`](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000235&version=1). |
| Lean kernel & Comparator | PASS — verified with `lake build`, `leanchecker`, and `lake comparator --paranoid` (`0` `sorry` in proof modules; axioms: `propext`, `Quot.sound`, `Classical.choice`). |
| Static anti-cheating scan | PASS (`files=7 violations=0`) — comment-stripped scan for `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, and metaprogramming (`Challenge.lean` target stubs exempt from `sorry` only). |
| Frozen specification digests | `Challenge.lean` `f041d6b3d534f509…`, `Defs.lean` `332a424a8297ade5…` (full SHA-256 in [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md)). |
| GitHub Actions preflight | [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml) runs Palomar Mechanical Preflight on `main`. |
| Companion computational sanity check | PASS — [`scripts/verify_alt.py`](scripts/verify_alt.py) (finite/numerical checks accompanying the paper proof, not a formal proof; requires `pip install python-flint`). |

## How to verify

**Prerequisites:**
- **Lean / elan:** Install [elan](https://github.com/leanprover/elan) (automatically selects `leanprover/lean4:v4.35.0` from `lean-toolchain`). Allow ~7 GB of disk space for the prebuilt Mathlib `.olean` cache.
- **Comparator (optional full replay):** On Linux, `lake comparator --paranoid` uses `bubblewrap` (`bwrap`, e.g. `sudo apt install bubblewrap`).
- **Python 3.10+:** Install required packages: `pip install python-flint`.

```bash
git clone https://github.com/linh-math-proofs/ye-2612-05835-q1228
cd ye-2612-05835-q1228
lake exe cache get   # fetch prebuilt Mathlib .olean files
lake build
lake env lean --stdin <<< $'import Solution\n#print axioms Ye2612.main_target'
lake comparator --paranoid   # independent kernel & spec-equivalence check (Linux + bwrap)
python3 -m pip install python-flint
python3 scripts/verify_alt.py
```

## Repository layout

| path | what |
|---|---|
| [`OVERVIEW.pdf`](OVERVIEW.pdf) / [`OVERVIEW.tex`](OVERVIEW.tex) | Short standalone Overview of the result, obstruction, and proof mechanism |
| [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf) / [`RESEARCH_NOTE.tex`](RESEARCH_NOTE.tex) | Complete self-contained Research Note (PDF and LaTeX source) |
| [`Challenge.lean`](Challenge.lean) | **Trusted specification** (standalone problem definitions, sanity anchors, and target theorem) |
| [`Defs.lean`](Defs.lean) | Shared definitions imported by proof modules (matching the definitions in `Challenge.lean`) |
| [`Solution.lean`](Solution.lean) | Top-level Lean 4 proof assembly |
| [`BaseCircuits.lean`](BaseCircuits.lean), [`Preliminaries.lean`](Preliminaries.lean), [`RationalCert.lean`](RationalCert.lean), [`Rebalancing.lean`](Rebalancing.lean) | Supporting Lean 4 proof modules |
| [`comparator.json`](comparator.json) | Comparator target declarations and permitted axiom list |
| [`formalization.yaml`](formalization.yaml) | Machine-readable formalization metadata (Palomar / Mathlib initiative schema v0.4) |
| `lean-toolchain`, `lakefile.toml`, `lake-manifest.json` | Pinned Lean toolchain and Mathlib dependency versions |
| [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) | Human review guide: verbatim specification, module map, anti-cheating scan, and trust base |
| [`scripts/verify_alt.py`](scripts/verify_alt.py) | Independent standalone verification script(s) |
| [`CITATION.cff`](CITATION.cff), [`LICENSE`](LICENSE) | Citation metadata and Apache-2.0 license |

## Trust base

You trust:
- the Lean `v4.35.0` kernel;
- Mathlib (`56a005855ea1`) and its pinned dependencies in `lake-manifest.json`;
- [`Challenge.lean`](Challenge.lean) (or the top-level theorem statements) and the Mathlib definitions it uses.

All proof modules are compiled from source and checked by Lean's kernel.

## Notes

- **AI assistance.** The proof search, computational verification, Lean formalization, and exposition were developed with extensive assistance from AI language models. AI systems are not authors; the author takes full responsibility for the released work.

## License

This repository is licensed under the Apache License, Version 2.0 (SPDX: `Apache-2.0`); see [`LICENSE`](LICENSE).

## Citation

Citation metadata is also provided in [`CITATION.cff`](CITATION.cff):

```bibtex
@misc{le_2026_ye_2612_05835_q1228,
  author       = {Linh V. H. Le},
  title        = {Exact -1, 0, +1 Linear Circuits for Partial Match Below the Fredman–Volper Exponent},
  year         = {2026},
  doi          = {10.5281/zenodo.24963014},
  url          = {https://doi.org/10.5281/zenodo.24963014}
}
```
