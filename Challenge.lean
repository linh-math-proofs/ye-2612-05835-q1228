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
