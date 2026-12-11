# Review guide: Exact Integer Depth-2 Linear Circuits for Partial Match Beyond the Fredman–Volper Barrier

This guide is for human readers auditing the formalization on GitHub without installing Lean. The accompanying mathematical exposition is in [`NOTE.pdf`](NOTE.pdf).

- **Source problem:** [arXiv:2612.05835](https://arxiv.org/abs/2612.05835)
- **Pinned toolchain:** `leanprover/lean4:v4.35.0`, Mathlib `56a005855ea1`

## 1. The trusted specification

A single standalone specification file, [`Challenge.lean`](Challenge.lean), fixes what is proved. It imports only Mathlib submodules and contains the definitions, sanity anchors, and target theorem statement(s). **This is the only Lean file whose mathematical meaning a human reviewer needs to check; Lean's kernel and Comparator check everything else.**

| file | lines | SHA-256 |
|---|---:|---|
| [`Challenge.lean`](Challenge.lean) | 190 | `f041d6b3d534f509300912ccaa6ab2e54f44b6d281c1c17e652d9d60d5cd060b` |
| [`Defs.lean`](Defs.lean) | 124 | `332a424a8297ade506ebc5cb9e4ed76777050f8553366d93749e385d86d70234` |
| [`comparator.json`](comparator.json) | 15 | `9bdf74ef6ab8c6796c6c7cdd8eba14d252df871ef26fc17e786e94800ca45395` |

**Comparator verification contract (`comparator.json`):**

- **Target theorem(s):** `Ye2612.main_target`
- **Exported answer/definition(s):** `Ye2612.answer`
- **Permitted axioms:** `propext, Classical.choice, Quot.sound`

### Verbatim `Challenge.lean`

```lean
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.Subadditive
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

@[expose] public section

namespace Ye2612

/-- Binary string alphabet `{0, 1}` (`Fin 2`) of length `n` (`arXiv:2612.05835v1`, Section 3.1 &
Section 12, p. 97). -/
abbrev BinStr (n : ℕ) : Type := Fin n → Fin 2

/-- Wildcard query alphabet `{0, 1, *}` (`Fin 3`, with `0 ↦ 0`, `1 ↦ 1`, `2 ↦ *`) of length `n`
(`arXiv:2612.05835v1`, Section 3.1 & Section 12, p. 97). -/
abbrev Query (n : ℕ) : Type := Fin n → Fin 3

/-- Query symbol `0` in `{0, 1, *}`. -/
abbrev qZero : Fin 3 := 0

/-- Query symbol `1` in `{0, 1, *}`. -/
abbrev qOne : Fin 3 := 1

/-- Wildcard query symbol `*` in `{0, 1, *}`. -/
abbrev qStar : Fin 3 := 2

/-- Partial match seed matrix `P₁ = ((1, 0, 1), (0, 1, 1))` (`arXiv:2612.05835v1`, Section 1.1,
p. 6 & Section 12, p. 96), with rows indexed by `{0, 1}` and columns by `{0, 1, *}`. -/
def P₁ : Matrix (Fin 2) (Fin 3) ℤ :=
  Matrix.of fun (a : Fin 2) (b : Fin 3) ↦
    if b = qStar then 1
    else if a.val = b.val then 1
    else 0

/-- The `n`-th Kronecker power `P₁^{\otimes n} ∈ {0, 1}^{{0, 1}^n × {0, 1, *}^n}` of the partial
match seed matrix (`arXiv:2612.05835v1`, Definition 3.1, p. 13). -/
def partialMatchKron (n : ℕ) : Matrix (BinStr n) (Query n) ℤ :=
  Matrix.of fun (x : BinStr n) (y : Query n) ↦ ∏ i : Fin n, P₁ (x i) (y i)

/-- A depth-2 linear circuit recognized by `P₁^{\otimes n}` under the exact integer arithmetic
model `EXACT_ℤ` (`arXiv:2612.05835v1`, Definitions 3.2 & 3.3, pp. 13–14): `m` middle gates with
integer matrices `L ∈ ℤ^{{0, 1}^n × [m]}` and `R ∈ ℤ^{[m] × {0, 1, *}^n}` satisfying
`L * R = P₁^{\otimes n}`. -/
abbrev ExactZCircuit (n : ℕ) : Type :=
  {c : Σ (m : ℕ), Matrix (BinStr n) (Fin m) ℤ × Matrix (Fin m) (Query n) ℤ //
    c.2.1 * c.2.2 = partialMatchKron n}

/-- Number `m` of middle gates of an `EXACT_ℤ` circuit `C`. -/
abbrev ExactZCircuit.m {n : ℕ} (C : ExactZCircuit n) : ℕ := C.1.1

/-- Left factor matrix `L ∈ ℤ^{{0, 1}^n × [m]}` of `C`. -/
abbrev ExactZCircuit.L {n : ℕ} (C : ExactZCircuit n) :
    Matrix (BinStr n) (Fin C.1.1) ℤ := C.1.2.1

/-- Right factor matrix `R ∈ ℤ^{[m] × {0, 1, *}^n}` of `C`. -/
abbrev ExactZCircuit.R {n : ℕ} (C : ExactZCircuit n) :
    Matrix (Fin C.1.1) (Query n) ℤ := C.1.2.2

/-- Exact factorization identity `L * R = P₁^{\otimes n}` of `C`. -/
theorem ExactZCircuit.mul_eq {n : ℕ} (C : ExactZCircuit n) :
    C.1.2.1 * C.1.2.2 = partialMatchKron n := C.2

/-- Degree `deg_L(C, x) = nnz(L_{x, *})` of input gate `x` in `C` (`arXiv:2612.05835v1`,
Definition 3.2, p. 13). -/
def ExactZCircuit.degL {n : ℕ} (C : ExactZCircuit n) (x : BinStr n) : ℕ :=
  (Finset.univ.filter (fun (j : Fin C.1.1) ↦ C.1.2.1 x j ≠ 0)).card

/-- Degree `deg_R(C, y) = nnz(R_{*, y})` of output gate `y` in `C` (`arXiv:2612.05835v1`,
Definition 3.2, p. 13). -/
def ExactZCircuit.degR {n : ℕ} (C : ExactZCircuit n) (y : Query n) : ℕ :=
  (Finset.univ.filter (fun (j : Fin C.1.1) ↦ C.1.2.2 j y ≠ 0)).card

/-- Maximum input-gate degree `deg_L(C) = max_{x ∈ {0, 1}^n} deg_L(C, x)` (`arXiv:2612.05835v1`,
Definition 3.2, p. 13). -/
def ExactZCircuit.maxDegL {n : ℕ} (C : ExactZCircuit n) : ℕ :=
  Finset.univ.sup (ExactZCircuit.degL C)

/-- Maximum output-gate degree `deg_R(C) = max_{y ∈ {0, 1, *}^n} deg_R(C, y)`
(`arXiv:2612.05835v1`, Definition 3.2, p. 13). -/
def ExactZCircuit.maxDegR {n : ℕ} (C : ExactZCircuit n) : ℕ :=
  Finset.univ.sup (ExactZCircuit.degR C)

/-- Maximum degree `D(C) = max{deg_L(C), deg_R(C)}` of `C` (`arXiv:2612.05835v1`, Definition 3.2,
p. 13). -/
def ExactZCircuit.maxDeg {n : ℕ} (C : ExactZCircuit n) : ℕ :=
  max (ExactZCircuit.maxDegL C) (ExactZCircuit.maxDegR C)

/-- Minimum maximum degree `D_{EXACT_ℤ}(P₁^{\otimes n})` over all `EXACT_ℤ` depth-2 linear circuits
computing `P₁^{\otimes n}` (`arXiv:2612.05835v1`, Definition 3.3, p. 14). -/
noncomputable def minExactZDeg (n : ℕ) : ℕ :=
  sInf (Set.range (ExactZCircuit.maxDeg (n := n)))

/-- Asymptotic degree constant `δ_{EXACT_ℤ}(P₁) = inf_{n ≥ 1} D_{EXACT_ℤ}(P₁^{\otimes n})^{1/n}
= lim_{n → ∞} D_{EXACT_ℤ}(P₁^{\otimes n})^{1/n}` (`arXiv:2612.05835v1`, Definition 3.3 &
Lemma 3.4, pp. 14–15). -/
noncomputable def deltaExactZ : ℝ :=
  sInf ((fun (n : ℕ) ↦ (minExactZDeg n : ℝ) ^ (n : ℝ)⁻¹) '' Set.Ici 1)

/-- Asymptotic degree exponent `Γ_δ(P₁; EXACT_ℤ) = log₂ δ_{EXACT_ℤ}(P₁)` (`arXiv:2612.05835v1`,
Definition 3.3, p. 14). -/
noncomputable def gammaDeltaExactZ : ℝ :=
  Real.logb 2 deltaExactZ

/-- Auxiliary strictly increasing function `ψ(t) = (1 + t) log₂ (1 + t) - t log₂ t` defining the
Fredman–Volper exponent (`arXiv:2612.05835v1`, Corollary 12.5, p. 99 & Appendix A.12, p. 196). -/
noncomputable def fvPsi (t : ℝ) : ℝ :=
  (1 + t) * Real.logb 2 (1 + t) - t * Real.logb 2 t

/-- The Fredman–Volper global `OR`/`PAR` degree exponent `γ_FV = 0.293815373340415…` of `P₁`
(`arXiv:2612.05835v1`, Corollary 12.5, p. 99), the unique positive solution of
`(1 + t) log₂ (1 + t) - t log₂ t = 1`. -/
noncomputable def gammaFV : ℝ :=
  sInf {t : ℝ | 0 < t ∧ 1 ≤ fvPsi t}

/-- Question 12.28 of Lixi Ye (`arXiv:2612.05835v1`, Section 12.7, `\label{que:pm-exact-global}`,
PDF p. 115): is `Γ_δ(P₁; EXACT_ℤ) < γ_FV`? -/
def Question1228 : Prop :=
  gammaDeltaExactZ < gammaFV

/-- Sanity anchor 1 (Source Section 1.1, p. 6, Definition 3.1, p. 13 & Section 12, p. 97):
`P₁ = ((1, 0, 1), (0, 1, 1))`, and for every `n`, `(P₁^{\otimes n})_{x, y} = 1` if `x` matches `y`
at every non-wildcard coordinate (`y i = qStar ∨ (x i).val = (y i).val`) and `0` otherwise. -/
theorem sanity_seed_and_matching :
    P₁ = !![(1 : ℤ), 0, 1; 0, 1, 1] ∧
      ∀ (n : ℕ) (x : BinStr n) (y : Query n),
        partialMatchKron n x y =
          if ∀ i : Fin n, y i = qStar ∨ (x i).val = (y i).val then 1 else 0 := by
  sorry

/-- Sanity anchor 2 (Source Section 12.3, "The elementary menu", p. 100): the signed triangle
circuit `T_+ = (((1, 1), (0, 1)), ((1, -1, 0), (0, 1, 1)))` is an `EXACT_ℤ` circuit for `P₁` using
coefficient `-1` of maximum degree `2`, and `minExactZDeg 1 = 2`. -/
theorem sanity_signed_triangle_and_n1 :
    (∃ C : ExactZCircuit 1,
      (∃ j y, C.R j y = -1) ∧ C.maxDeg = 2) ∧
      minExactZDeg 1 = 2 := by
  sorry

/-- Sanity anchor 3 (Source Lemma 3.4, p. 15 — submultiplicativity, trivial circuit bounds, and
Fekete's lemma): `n ↦ (minExactZDeg n : ℝ)` is submultiplicative on `ℕ`, satisfies
`2 ≤ minExactZDeg n ∧ minExactZDeg n ≤ 2 ^ n` for all `n ≥ 1`, its `n`-th roots converge to
`deltaExactZ` as `n → ∞`, `0 ≤ gammaDeltaExactZ ∧ gammaDeltaExactZ ≤ 1`, and `Question1228` holds
iff `∃ n ≥ 1, (minExactZDeg n : ℝ) < (2 : ℝ) ^ (gammaFV * (n : ℝ))`. -/
theorem sanity_fekete_limit_and_equiv :
    Submultiplicative (fun n : ℕ ↦ (minExactZDeg n : ℝ)) ∧
      (∀ n : ℕ, 1 ≤ n → 2 ≤ minExactZDeg n ∧ minExactZDeg n ≤ 2 ^ n) ∧
      Filter.Tendsto (fun n : ℕ ↦ (minExactZDeg n : ℝ) ^ (n : ℝ)⁻¹)
        Filter.atTop (nhds deltaExactZ) ∧
      (0 ≤ gammaDeltaExactZ ∧ gammaDeltaExactZ ≤ 1) ∧
      (Question1228 ↔ ∃ n : ℕ, 1 ≤ n ∧ (minExactZDeg n : ℝ) < (2 : ℝ) ^ (gammaFV * (n : ℝ))) := by
  sorry

/-- Sanity anchor 4 (Source Corollary 12.5(1), p. 99 & Appendix A.12, p. 196): `gammaFV` is the
unique `t > 0` satisfying `(1 + t) log₂ (1 + t) - t log₂ t = 1`, and satisfies
`1 / 4 < gammaFV` and `gammaFV < 3 / 10` (certified by `13 ^ 13 > 2 ^ 10 * 3 ^ 3 * 10 ^ 10`). -/
theorem sanity_gammaFV_unique_pos_root :
    1 / 4 < gammaFV ∧
      gammaFV < 3 / 10 ∧
      fvPsi gammaFV = 1 ∧
      ∀ t : ℝ, 0 < t → (fvPsi t = 1 ↔ t = gammaFV) := by
  sorry

/-- Sanity anchor 5 (Gate-0 small-`n` non-collapse): for every `n ∈ {1, 2, 3}`,
`(2 : ℝ) ^ (gammaFV * (n : ℝ)) < (minExactZDeg n : ℝ)`, so no circuit of block length `n ≤ 3`
witnesses `Question1228`. -/
theorem sanity_no_witness_at_n_le_3 (n : ℕ) (hn1 : 1 ≤ n) (hn3 : n ≤ 3) :
    (2 : ℝ) ^ (gammaFV * (n : ℝ)) < (minExactZDeg n : ℝ) := by
  sorry

/-- Sanity anchor 6 (Two-coordinate partition circuit at `n = 2`): `P₁^{\otimes 2}` (`4 × 9`) has
`minExactZDeg 2 = 2`, yielding the concrete non-trivial upper bound `gammaDeltaExactZ ≤ 1 / 2`. -/
theorem sanity_n2_deg_two_and_half_bound :
    minExactZDeg 2 = 2 ∧ gammaDeltaExactZ ≤ 1 / 2 := by
  sorry

/-- Open truth polarity of `Question1228` (Question 12.28): `true` if `Γ_δ(P₁; EXACT_ℤ) < γ_FV`;
`false` if `Γ_δ(P₁; EXACT_ℤ) ≥ γ_FV` (equivalently `Γ_δ(P₁; EXACT_ℤ) = γ_FV`). -/
def answer : Bool := sorry

/-- Main target: settle Question 12.28 of Lixi Ye (`arXiv:2612.05835v1`, Section 12.7, PDF p. 115)
either affirmatively (`answer = true`) or negatively (`answer = false`). -/
theorem main_target :
    if answer then Question1228 else ¬ Question1228 := by
  sorry

end Ye2612

end
```

## 2. Dictionary to the paper and mechanization boundary

- **Formalized scope:** Complete, sorry-free Lean 4 formalization verified with Comparator using standard axioms (propext, Classical.choice, Quot.sound).
- **Statement divergences from source paper:** None.

## 3. Proof architecture and module map

Total Lean source: **8 modules** (**7,173 lines**).

| module | lines | key declarations / role |
|---|---:|---|
| [`Challenge.lean`](Challenge.lean) | 190 | `BinStr` (L14), `Query` (L18), `qZero` (L21), `qOne` (L24), `qStar` (L27), `P` (L31), +25 more |
| [`Defs.lean`](Defs.lean) | 124 | `BinStr` (L14), `Query` (L18), `qZero` (L21), `qOne` (L24), `qStar` (L27), `P` (L31), +17 more |
| [`HelperCert.lean`](HelperCert.lean) | 953 | Degree-9 `atanh` Rational Bounds for `Real.log` and `Real.logb 2` — `atanhPoly` (L11), `cert_a` (L440), `cert_b` (L441), `cert_c` (L442), `cert_p1` (L443), `cert_p2` (L444), +24 more |
| [`HelperCircuits.lean`](HelperCircuits.lean) | 1467 | General Finite-Gate Integer Circuits & Colored Families — `GenCircuit` (L11), `GenCircuit.eval` (L19), `GenCircuit.Computes` (L22), `GenCircuit.degL` (L25), `GenCircuit.degR` (L28), `GenCircuit.toExactZCircuit` (L31), +38 more |
| [`HelperGrouping.lean`](HelperGrouping.lean) | 743 | Stack Replay & Generalized Block Grouping (Lemma 4) — `stack_block_grouping` (L388), `slice_padding_restrict` (L652) |
| [`HelperPrelim.lean`](HelperPrelim.lean) | 723 | Fact 1: Binomial & Gibbs Bounds — `binEnt` (L23), `hc` (L27), `fvLambda` (L31), `fvLambda_eq` (L34), `hc_eq_mul_binEnt` (L42), `choose_mul_pow_le_one` (L59), +16 more |
| [`HelperTwoCover.lean`](HelperTwoCover.lean) | 1795 | Part A: Inclusion–Exclusion on `Bbar` — `tcA0` (L13), `tcA1` (L16), `tcZeros` (L19), `tcA0_disjoint_tcA1` (L22), `tcA0_union_tcA1_eq` (L34), `ie_outside_B` (L113), +4 more |
| [`Solution.lean`](Solution.lean) | 1178 | Auxiliary Real & Integer Helpers for Global Assembly — `answer` (L1169), `main_target` (L1171) |

## 4. Verification checks and anti-cheating scan

- **Static forbidden-token scan:** `files=8 violations=0` (strips Lean comments and string literals, then rejects `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, `csimp`, `skipKernelTC`, `Lean.Elab`, `Lean.Meta`, `IO.`, and `unsafeCast`; `Challenge.lean` target stubs exempt from `sorry` only).
- **Kernel & Comparator replay:** Verified with `lake build`, `leanchecker`, and `lake comparator --paranoid` against `comparator.json`.
- **Companion numerical/finite sanity check:** [`scripts/verify_alt.py`](scripts/verify_alt.py) (requires `pip install python-flint`) (accompanies the paper proof for finite/numerical cross-checks; not a formal proof).
- **Pinned Lake packages (`lake-manifest.json`):** `mathlib` (`56a005855e`), `plausible` (`dfa4f38190`), `LeanSearchClient` (`d6b4c7be5b`), `importGraph` (`a41f0e9a4d`), `proofwidgets` (`df72b022e5`), `aesop` (`4a174c490d`), `Qq` (`dce0ad79c4`), `batteries` (`66e469188f`), `Cli` (`c24fe6078c`)

## 5. Trust base and axioms

**Trusted:**
- The Lean `v4.35.0` kernel.
- Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` and its dependencies pinned in `lake-manifest.json`.
- [`Challenge.lean`](Challenge.lean) and the Mathlib definitions it references.

**Not trusted:** All proof modules (`Solution.lean` and helper modules) are compiled from source and checked by Lean's kernel.

Every verified theorem depends only on Lean's three standard axioms: `propext` (propositional extensionality), `Classical.choice` (axiom of choice), and `Quot.sound` (soundness of quotient types). There is no `sorry`, no `native_decide`, and no custom axiom in any proof module (`Defs.lean`, `Solution.lean`, and helper modules); `Challenge.lean` uses `sorry` stubs by design as the problem specification.

To inspect the axioms locally after `lake build`:

```bash
lake env lean --stdin <<< $'import Solution\n#print axioms Ye2612.main_target'
```
