module
public import Defs
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

namespace Ye2612

/-- Binary entropy `h(x) = -x log₂ x - (1 - x) log₂(1 - x)`. -/
noncomputable def binEnt (x : ℝ) : ℝ :=
  -x * Real.logb 2 x - (1 - x) * Real.logb 2 (1 - x)

/-- Scaled binary entropy `h_c(u, v) = u log₂ u - v log₂ v - (u - v) log₂(u - v)`. -/
noncomputable def hc (u v : ℝ) : ℝ :=
  u * Real.logb 2 u - v * Real.logb 2 v - (u - v) * Real.logb 2 (u - v)

/-- Fredman–Volper exponent function `λ_s(r) = h(s) - h_c(s + r, s)`. -/
noncomputable def fvLambda (s r : ℝ) : ℝ :=
  binEnt s - hc (s + r) s

theorem fvLambda_eq (s r : ℝ) :
    fvLambda s r =
      -(1 - s) * Real.logb 2 (1 - s) - (s + r) * Real.logb 2 (s + r) + r * Real.logb 2 r := by
  unfold fvLambda binEnt hc
  have hsr : s + r - s = r := by ring
  rw [hsr]
  ring

theorem hc_eq_mul_binEnt {u v : ℝ} (hu : 0 < u) (hv0 : 0 ≤ v) (hvu : v ≤ u) :
    hc u v = u * binEnt (v / u) := by
  have hune : u ≠ 0 := ne_of_gt hu
  rcases eq_or_lt_of_le hv0 with rfl | hvpos
  · simp [hc, binEnt]
  · rcases eq_or_lt_of_le hvu with hveq | hvlt
    · rw [hveq]
      simp [hc, binEnt, div_self hune]
    · unfold hc binEnt
      have h1 : 1 - v / u = (u - v) / u := by
        field_simp
      rw [h1, Real.logb_div (ne_of_gt hvpos) hune, Real.logb_div (by linarith) hune]
      field_simp
      ring

/-! ### Fact 1: Binomial & Gibbs Bounds -/

theorem choose_mul_pow_le_one (u v : ℕ) (hvu : v ≤ u) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (Nat.choose u v : ℝ) * p ^ v * (1 - p) ^ (u - v) ≤ 1 := by
  have hsum : (p + (1 - p)) ^ u =
      ∑ j ∈ Finset.range (u + 1), p ^ j * (1 - p) ^ (u - j) * (Nat.choose u j : ℝ) :=
    add_pow p (1 - p) u
  have hp1_sum : p + (1 - p) = 1 := by ring
  rw [hp1_sum, one_pow] at hsum
  have hmem : v ∈ Finset.range (u + 1) := Finset.mem_range.mpr (by omega)
  have hnonneg : ∀ j ∈ Finset.range (u + 1),
      0 ≤ p ^ j * (1 - p) ^ (u - j) * (Nat.choose u j : ℝ) := by
    intro j _
    have h1p : 0 ≤ 1 - p := by linarith
    positivity
  have hle := Finset.single_le_sum hnonneg hmem
  rw [← hsum] at hle
  linarith

theorem choose_le_gibbs (u v : ℕ) (hvu : v ≤ u) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (Nat.choose u v : ℝ) ≤
      (2 : ℝ) ^ (-(v : ℝ) * Real.logb 2 p - ((u - v : ℕ) : ℝ) * Real.logb 2 (1 - p)) := by
  have h1p : 0 < 1 - p := by linarith
  have hbase := choose_mul_pow_le_one u v hvu (le_of_lt hp0) (le_of_lt hp1)
  have hp_eq : p ^ v = (2 : ℝ) ^ ((v : ℝ) * Real.logb 2 p) := by
    rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hp0,
      Real.rpow_natCast]
  have hq_eq : (1 - p) ^ (u - v) = (2 : ℝ) ^ (((u - v : ℕ) : ℝ) * Real.logb 2 (1 - p)) := by
    rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) h1p,
      Real.rpow_natCast]
  rw [hp_eq, hq_eq] at hbase
  let e1 : ℝ := (v : ℝ) * Real.logb 2 p
  let e2 : ℝ := ((u - v : ℕ) : ℝ) * Real.logb 2 (1 - p)
  have hexp_pos : 0 < (2 : ℝ) ^ (-e1 - e2) := by positivity
  have hmul := mul_le_mul_of_nonneg_right hbase (le_of_lt hexp_pos)
  rw [one_mul] at hmul
  have hcancel :
      (Nat.choose u v : ℝ) * (2 : ℝ) ^ e1 * (2 : ℝ) ^ e2 * (2 : ℝ) ^ (-e1 - e2) =
        (Nat.choose u v : ℝ) := by
    rw [mul_assoc ((Nat.choose u v : ℝ)), mul_assoc ((Nat.choose u v : ℝ)),
      ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
    have hz : e1 + e2 + (-e1 - e2) = 0 := by ring
    rw [hz, Real.rpow_zero, mul_one]
  rw [hcancel] at hmul
  have heq : -e1 - e2 = -(v : ℝ) * Real.logb 2 p - ((u - v : ℕ) : ℝ) * Real.logb 2 (1 - p) := by
    dsimp only [e1, e2]
    ring
  rwa [heq] at hmul

theorem choose_le_two_pow_binEnt (u v : ℕ) (hu : 1 ≤ u) (hvu : v ≤ u) :
    (Nat.choose u v : ℝ) ≤ (2 : ℝ) ^ ((u : ℝ) * binEnt ((v : ℝ) / (u : ℝ))) := by
  have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (by omega : 0 < u)
  have hu_ne : (u : ℝ) ≠ 0 := ne_of_gt hu_pos
  rcases eq_or_lt_of_le (Nat.zero_le v) with rfl | hv_pos
  · simp [binEnt]
  · rcases eq_or_lt_of_le hvu with hveq | hv_lt
    · rw [hveq]
      simp [binEnt, div_self hu_ne]
    · have hp0 : 0 < (v : ℝ) / (u : ℝ) := by
        have hv_r : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv_pos
        positivity
      have hp1 : (v : ℝ) / (u : ℝ) < 1 := by
        rw [div_lt_one hu_pos]
        exact_mod_cast hv_lt
      have hgibbs := choose_le_gibbs u v hvu hp0 hp1
      have hsub : ((u - v : ℕ) : ℝ) = (u : ℝ) - (v : ℝ) := Nat.cast_sub hvu
      have hexp :
          -(v : ℝ) * Real.logb 2 ((v : ℝ) / (u : ℝ)) -
              ((u - v : ℕ) : ℝ) * Real.logb 2 (1 - (v : ℝ) / (u : ℝ)) =
            (u : ℝ) * binEnt ((v : ℝ) / (u : ℝ)) := by
        rw [hsub]
        unfold binEnt
        field_simp
      rwa [hexp] at hgibbs

private theorem binom_term_le_peak (u v j : ℕ) (hv0 : 0 < v) (hvu : v < u) (hju : j ≤ u) :
    v ^ j * (u - v) ^ (u - j) * Nat.choose u j ≤
      v ^ v * (u - v) ^ (u - v) * Nat.choose u v := by
  let T : ℕ → ℕ := fun i ↦ v ^ i * (u - v) ^ (u - i) * Nat.choose u i
  change T j ≤ T v
  have hstep : ∀ i : ℕ, i < u →
      (i + 1) * (u - v) * T (i + 1) = (u - i) * v * T i := by
    intro i hi
    dsimp only [T]
    have hch : Nat.choose u (i + 1) * (i + 1) = Nat.choose u i * (u - i) :=
      Nat.choose_succ_right_eq u i
    have hpow : (u - v) ^ (u - i) = (u - v) * (u - v) ^ (u - (i + 1)) := by
      have heq : u - i = (u - (i + 1)) + 1 := by omega
      rw [heq, pow_succ, mul_comm]
    calc
      (i + 1) * (u - v) * (v ^ (i + 1) * (u - v) ^ (u - (i + 1)) * Nat.choose u (i + 1))
          = (Nat.choose u (i + 1) * (i + 1)) * v ^ (i + 1) *
              ((u - v) * (u - v) ^ (u - (i + 1))) := by ring
      _ = (Nat.choose u i * (u - i)) * (v ^ i * v) * (u - v) ^ (u - i) := by
          rw [hch, pow_succ, ← hpow]
      _ = (u - i) * v * (v ^ i * (u - v) ^ (u - i) * Nat.choose u i) := by ring
  rcases le_or_gt v j with hvj | hjv
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hvj
    rw [hd] at hju ⊢
    clear hd hvj
    induction d with
    | zero => simp
    | succ d ih =>
      have hvd_lt : v + d < u := by omega
      have hle_ih : T (v + d) ≤ T v := ih (by omega)
      have hst := hstep (v + d) hvd_lt
      have hcoef : (u - (v + d)) * v ≤ (v + d + 1) * (u - v) := by
        zify [show v ≤ u by omega, show v + d ≤ u by omega]
        have : ((v : ℤ) + d + 1) * (u - v) - (u - (v + d)) * v = d * u + (u - v) := by ring
        have hpos : (0 : ℤ) ≤ d * u + (u - v) := by
          have : (0 : ℤ) ≤ (u : ℤ) - v := by omega
          positivity
        linarith
      have hmul_pos : 0 < (v + d + 1) * (u - v) := Nat.mul_pos (by omega) (by omega)
      have h1 : (v + d + 1) * (u - v) * T (v + d + 1) ≤ (v + d + 1) * (u - v) * T (v + d) := by
        rw [hst]
        exact Nat.mul_le_mul_right _ hcoef
      exact le_trans (Nat.le_of_mul_le_mul_left h1 hmul_pos) hle_ih
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (le_of_lt hjv)
    have hjeq : j = v - d := by omega
    rw [hjeq]
    clear hjeq hd hju hjv
    induction d with
    | zero => simp
    | succ d ih =>
      by_cases hdv : d < v
      · have hle_ih : T (v - d) ≤ T v := ih
        have hsub_succ : v - d = (v - (d + 1)) + 1 := by omega
        have hi_lt : v - (d + 1) < u := by omega
        have hst := hstep (v - (d + 1)) hi_lt
        rw [← hsub_succ] at hst
        have hcoef : (v - d) * (u - v) ≤ (u - (v - (d + 1))) * v := by
          zify [show d ≤ v by omega, show v ≤ u by omega, show v - (d + 1) ≤ u by omega,
            show d + 1 ≤ v by omega]
          have : ((u : ℤ) - (v - (d + 1))) * v - (v - d) * (u - v) = d * u + v := by ring
          have hpos : (0 : ℤ) ≤ d * u + v := by positivity
          linarith
        have hmul_pos : 0 < (u - (v - (d + 1))) * v := Nat.mul_pos (by omega) hv0
        have h1 : (u - (v - (d + 1))) * v * T (v - (d + 1)) ≤
            (u - (v - (d + 1))) * v * T (v - d) := by
          rw [← hst]
          exact Nat.mul_le_mul_right _ hcoef
        exact le_trans (Nat.le_of_mul_le_mul_left h1 hmul_pos) hle_ih
      · have h0 : v - (d + 1) = 0 := by omega
        have h1 : v - d = 0 := by omega
        rw [h0, ← h1]
        exact ih

theorem two_pow_binEnt_le_mul_choose (u v : ℕ) (hvu : v ≤ u) :
    (2 : ℝ) ^ ((u : ℝ) * binEnt ((v : ℝ) / (u : ℝ))) ≤
      ((u + 1 : ℕ) : ℝ) * (Nat.choose u v : ℝ) := by
  rcases eq_or_lt_of_le (Nat.zero_le u) with rfl | hu_pos
  · have hv0 : v = 0 := by omega
    subst hv0
    simp [binEnt]
  · rcases eq_or_lt_of_le (Nat.zero_le v) with rfl | hv_pos
    · simp only [Nat.cast_zero, zero_div, binEnt, neg_zero, Real.logb_zero, mul_zero, sub_zero,
        Real.logb_one, Real.rpow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
      exact_mod_cast (by omega : 1 ≤ u + 1)
    · rcases eq_or_lt_of_le hvu with hveq | hv_lt
      · rw [hveq]
        have hune : (u : ℝ) ≠ 0 := by exact_mod_cast (by omega : u ≠ 0)
        simp [binEnt, div_self hune]
      · have hsum_nat :
            u ^ u = ∑ j ∈ Finset.range (u + 1), v ^ j * (u - v) ^ (u - j) * Nat.choose u j := by
          have := add_pow v (u - v) u
          rwa [Nat.add_sub_of_le (le_of_lt hv_lt)] at this
        have hle_nat :
            u ^ u ≤ (u + 1) * (v ^ v * (u - v) ^ (u - v) * Nat.choose u v) := by
          rw [hsum_nat]
          calc
            (∑ j ∈ Finset.range (u + 1), v ^ j * (u - v) ^ (u - j) * Nat.choose u j)
                ≤ ∑ _j ∈ Finset.range (u + 1), (v ^ v * (u - v) ^ (u - v) * Nat.choose u v) := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              exact binom_term_le_peak u v j hv_pos hv_lt (by rw [Finset.mem_range] at hj; omega)
            _ = (u + 1) * (v ^ v * (u - v) ^ (u - v) * Nat.choose u v) := by
              simp
        have hle_real :
            ((u : ℝ) ^ u) ≤
              ((u + 1 : ℕ) : ℝ) *
                ((v : ℝ) ^ v * ((u - v : ℕ) : ℝ) ^ (u - v) * (Nat.choose u v : ℝ)) := by
          exact_mod_cast hle_nat
        have hu_rpos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu_pos
        have hv_rpos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv_pos
        let p : ℝ := (v : ℝ) / (u : ℝ)
        have hp0 : 0 < p := div_pos hv_rpos hu_rpos
        have hp1 : 0 < 1 - p := by
          dsimp only [p]
          rw [sub_pos, div_lt_one hu_rpos]
          exact_mod_cast hv_lt
        have h1p_eq : 1 - p = ((u - v : ℕ) : ℝ) / (u : ℝ) := by
          dsimp only [p]
          rw [Nat.cast_sub (le_of_lt hv_lt)]
          field_simp
        have hdiv :
            1 ≤ ((u + 1 : ℕ) : ℝ) * (Nat.choose u v : ℝ) *
              (p ^ v * (1 - p) ^ (u - v)) := by
          have hu_pow_pos : (0 : ℝ) < (u : ℝ) ^ u := pow_pos hu_rpos u
          rw [← div_le_div_iff_of_pos_right hu_pow_pos] at hle_real
          rw [div_self (ne_of_gt hu_pow_pos)] at hle_real
          refine le_trans hle_real (le_of_eq ?_)
          dsimp only [p]
          rw [h1p_eq, div_pow, div_pow]
          have hpow_add : (u : ℝ) ^ v * (u : ℝ) ^ (u - v) = (u : ℝ) ^ u := by
            rw [← pow_add, Nat.add_sub_of_le (le_of_lt hv_lt)]
          calc
            ((u + 1 : ℕ) : ℝ) *
                ((v : ℝ) ^ v * ((u - v : ℕ) : ℝ) ^ (u - v) * (Nat.choose u v : ℝ)) / (u : ℝ) ^ u
                = ((u + 1 : ℕ) : ℝ) * (Nat.choose u v : ℝ) *
                    (((v : ℝ) ^ v * ((u - v : ℕ) : ℝ) ^ (u - v)) /
                      ((u : ℝ) ^ v * (u : ℝ) ^ (u - v))) := by
                  rw [hpow_add]
                  ring
            _ = ((u + 1 : ℕ) : ℝ) * (Nat.choose u v : ℝ) *
                  (((v : ℝ) ^ v / (u : ℝ) ^ v) *
                    (((u - v : ℕ) : ℝ) ^ (u - v) / (u : ℝ) ^ (u - v))) := by
                  rw [div_mul_div_comm]
        have hp_rpow : p ^ v = (2 : ℝ) ^ ((v : ℝ) * Real.logb 2 p) := by
          rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hp0,
            Real.rpow_natCast]
        have hq_rpow : (1 - p) ^ (u - v) = (2 : ℝ) ^ (((u - v : ℕ) : ℝ) * Real.logb 2 (1 - p)) := by
          rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hp1,
            Real.rpow_natCast]
        rw [hp_rpow, hq_rpow, ← Real.rpow_add (by norm_num)] at hdiv
        let e : ℝ := (v : ℝ) * Real.logb 2 p + ((u - v : ℕ) : ℝ) * Real.logb 2 (1 - p)
        have hneg_e : -e = (u : ℝ) * binEnt p := by
          dsimp only [e, p]
          rw [Nat.cast_sub (le_of_lt hv_lt)]
          unfold binEnt
          field_simp
          ring
        have hmul := mul_le_mul_of_nonneg_right hdiv
          (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-e))
        rw [one_mul, mul_assoc (((u + 1 : ℕ) : ℝ) * (Nat.choose u v : ℝ)),
          ← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero, mul_one, hneg_e] at hmul
        exact hmul

/-! ### Fact 2: Finite Tuple Counting / Probabilistic Set Cover -/

theorem exists_cover_of_card_lt {U V : Type*} [Fintype U] [Fintype V] [DecidableEq V]
    (R : U → V → Prop) [DecidableRel R] (c M : ℕ)
    (hcov : ∀ u : U, c ≤ (Finset.univ.filter (R u)).card)
    (hlt : Fintype.card U * (Fintype.card V - c) ^ M < Fintype.card V ^ M) :
    ∃ f : Fin M → V, ∀ u : U, ∃ i : Fin M, R u (f i) := by
  classical
  let bad (u : U) : Finset (Fin M → V) :=
    Finset.univ.filter (fun f : Fin M → V ↦ ∀ i : Fin M, ¬ R u (f i))
  have hbad_card : ∀ u : U, (bad u).card ≤ (Fintype.card V - c) ^ M := by
    intro u
    let S : Finset V := Finset.univ \ Finset.univ.filter (R u)
    have hbij : (bad u).card = Fintype.card (Fin M → ↥S) := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun f i ↦ ⟨f.1 i, by
            have hf := (Finset.mem_filter.mp f.2).2 i
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem ↦ hf (Finset.mem_filter.mp hmem).2⟩⟩
          invFun := fun g ↦ ⟨fun i ↦ (g i).1, by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi ↦ ?_⟩
            exact (Finset.mem_sdiff.mp (g i).2).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)⟩
          left_inv := fun f ↦ by ext i; rfl
          right_inv := fun g ↦ by ext i; rfl }
    rw [hbij, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
    have hS : S.card = Fintype.card V - (Finset.univ.filter (R u)).card := by
      dsimp only [S]
      rw [Finset.card_sdiff, Finset.card_univ, Finset.inter_univ]
    rw [hS]
    exact Nat.pow_le_pow_left (Nat.sub_le_sub_left (hcov u) _) M
  let allBad : Finset (Fin M → V) := Finset.univ.biUnion bad
  have hallBad_le : allBad.card < (Finset.univ : Finset (Fin M → V)).card := by
    calc
      allBad.card ≤ ∑ u : U, (bad u).card := Finset.card_biUnion_le
      _ ≤ ∑ _u : U, (Fintype.card V - c) ^ M := Finset.sum_le_sum fun u _ ↦ hbad_card u
      _ = Fintype.card U * (Fintype.card V - c) ^ M := by simp
      _ < Fintype.card V ^ M := hlt
      _ = (Finset.univ : Finset (Fin M → V)).card := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  have hne : (Finset.univ \ allBad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : (Finset.univ : Finset (Fin M → V)) ⊆ allBad := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have := Finset.card_le_card hsub
    omega
  obtain ⟨f, hf⟩ := hne
  have hnotbad : f ∉ allBad := (Finset.mem_sdiff.mp hf).2
  refine ⟨f, fun u ↦ ?_⟩
  by_contra hall
  push Not at hall
  apply hnotbad
  exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u, Finset.mem_filter.mpr ⟨Finset.mem_univ f, hall⟩⟩

theorem exists_cover_of_prob {U V : Type*} [Fintype U] [Fintype V] [DecidableEq V] [Nonempty V]
    (R : U → V → Prop) [DecidableRel R] (c M : ℕ) (q L : ℝ)
    (hc1 : 1 ≤ c)
    (hcov : ∀ u : U, c ≤ (Finset.univ.filter (R u)).card)
    (_hq0 : 0 < q)
    (hq : q ≤ (c : ℝ) / (Fintype.card V : ℝ))
    (hU : (Fintype.card U : ℝ) ≤ Real.exp L)
    (hM : L < q * (M : ℝ)) :
    ∃ f : Fin M → V, ∀ u : U, ∃ i : Fin M, R u (f i) := by
  by_cases hU0 : Fintype.card U = 0
  · have : IsEmpty U := Fintype.card_eq_zero_iff.mp hU0
    exact ⟨fun _ ↦ Classical.arbitrary V, fun u ↦ isEmptyElim u⟩
  · have hU_pos : 0 < Fintype.card U := Nat.pos_of_ne_zero hU0
    have : Nonempty U := Fintype.card_pos_iff.mp hU_pos
    let u₀ : U := Classical.arbitrary U
    have hcV : c ≤ Fintype.card V :=
      le_trans (hcov u₀) ((Finset.card_filter_le _ _).trans_eq Finset.card_univ)
    have hV_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le (by omega : 0 < c) hcV)
    have hsub_le :
        ((Fintype.card V - c : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) * Real.exp (-q) := by
      rw [Nat.cast_sub hcV]
      have h1 : (Fintype.card V : ℝ) - (c : ℝ) =
          (Fintype.card V : ℝ) * (1 - (c : ℝ) / (Fintype.card V : ℝ)) := by
        field_simp
      rw [h1]
      refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hV_pos)
      have h2 : 1 - (c : ℝ) / (Fintype.card V : ℝ) ≤ 1 - q := by linarith
      have h3 : 1 - q ≤ Real.exp (-q) := by
        have := Real.add_one_le_exp (-q)
        linarith
      exact le_trans h2 h3
    have hpow_le :
        ((Fintype.card V - c : ℕ) : ℝ) ^ M ≤
          (Fintype.card V : ℝ) ^ M * Real.exp (-q * (M : ℝ)) := by
      calc
        ((Fintype.card V - c : ℕ) : ℝ) ^ M
            ≤ ((Fintype.card V : ℝ) * Real.exp (-q)) ^ M :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hsub_le M
        _ = (Fintype.card V : ℝ) ^ M * (Real.exp (-q)) ^ M := mul_pow _ _ M
        _ = (Fintype.card V : ℝ) ^ M * Real.exp (-q * (M : ℝ)) := by
          rw [← Real.exp_nat_mul, mul_comm (M : ℝ) (-q)]
    have hprod_lt :
        (Fintype.card U : ℝ) * ((Fintype.card V - c : ℕ) : ℝ) ^ M <
          (Fintype.card V : ℝ) ^ M := by
      calc
        (Fintype.card U : ℝ) * ((Fintype.card V - c : ℕ) : ℝ) ^ M
            ≤ Real.exp L * ((Fintype.card V : ℝ) ^ M * Real.exp (-q * (M : ℝ))) :=
          mul_le_mul hU hpow_le (by positivity) (by positivity)
        _ = (Fintype.card V : ℝ) ^ M * Real.exp (L + (-q * (M : ℝ))) := by
          rw [mul_left_comm, ← Real.exp_add]
        _ < (Fintype.card V : ℝ) ^ M * 1 := by
          refine mul_lt_mul_of_pos_left ?_ (pow_pos hV_pos M)
          rw [Real.exp_lt_one_iff]
          linarith
        _ = (Fintype.card V : ℝ) ^ M := mul_one _
    have hlt_nat : Fintype.card U * (Fintype.card V - c) ^ M < Fintype.card V ^ M := by
      exact_mod_cast hprod_lt
    exact exists_cover_of_card_lt R c M hcov hlt_nat

theorem log_two_lt_one : Real.log 2 < 1 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have hhalf := Real.add_one_le_exp (1 / 2 : ℝ)
  have hsq : ((3 / 2 : ℝ)) ^ 2 ≤ (Real.exp (1 / 2)) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 2
  rw [← Real.exp_nat_mul] at hsq
  norm_num at hsq
  linarith

theorem log_three_lt_two : Real.log 3 < 2 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h1 := Real.add_one_le_exp (1 : ℝ)
  have hsq : (2 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 2
  rw [← Real.exp_nat_mul] at hsq
  norm_num at hsq
  linarith

/-! ### Facts 3 & 4: Calculus of `fvPsi`, `fvLambda`, and `hc` -/

private noncomputable def fvNumer (t : ℝ) : ℝ :=
  (1 + t) * Real.log (1 + t) - t * Real.log t

private theorem fvPsi_eq_div (t : ℝ) : fvPsi t = fvNumer t / Real.log 2 := by
  simp only [fvPsi, fvNumer, Real.logb]
  ring

private theorem continuousOn_fvNumer : ContinuousOn fvNumer (Set.Ioi 0) := by
  refine ContinuousOn.sub ?_ ?_
  · refine (continuousOn_const.add continuousOn_id).mul ?_
    refine Real.continuousOn_log.comp (continuousOn_const.add continuousOn_id) ?_
    intro x hx
    simp only [Set.mem_Ioi] at hx
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    linarith
  · refine continuousOn_id.mul ?_
    refine Real.continuousOn_log.comp continuousOn_id ?_
    intro x hx
    simp only [Set.mem_Ioi] at hx
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    linarith

theorem strictMonoOn_fvPsi : StrictMonoOn fvPsi (Set.Ioi 0) := by
  have hmono_num : StrictMonoOn fvNumer (Set.Ioi 0) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioi (0 : ℝ)) continuousOn_fvNumer
      (f' := fun x ↦ Real.log (1 + x) - Real.log x) ?_ ?_
    · intro x hx
      rw [interior_Ioi] at hx
      simp only [Set.mem_Ioi] at hx
      have hd_in : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 x :=
        (hasDerivAt_id x).const_add (1 : ℝ)
      have hd₁ : HasDerivAt (fun t : ℝ ↦ (1 + t) * Real.log (1 + t))
          ((Real.log (1 + x) + 1) * 1) x :=
        (Real.hasDerivAt_mul_log (by linarith : (1 + x : ℝ) ≠ 0)).comp x hd_in
      have hd₂ : HasDerivAt (fun t : ℝ ↦ t * Real.log t) (Real.log x + 1) x :=
        Real.hasDerivAt_mul_log (ne_of_gt hx)
      have hd : HasDerivAt fvNumer
          (((Real.log (1 + x) + 1) * 1) - (Real.log x + 1)) x :=
        hd₁.fun_sub hd₂
      exact (hd.congr_deriv (by ring)).hasDerivWithinAt
    · intro x hx
      rw [interior_Ioi] at hx
      simp only [Set.mem_Ioi] at hx
      have hlt : Real.log x < Real.log (1 + x) := Real.log_lt_log hx (by linarith)
      linarith
  intro x hx y hy hxy
  rw [fvPsi_eq_div, fvPsi_eq_div]
  exact div_lt_div_of_pos_right (hmono_num hx hy hxy) (Real.log_pos (by norm_num))

private theorem fvPsi_quarter_lt_one : fvPsi (1 / 4) < 1 := by
  rw [fvPsi_eq_div, div_lt_one (Real.log_pos (by norm_num))]
  have hnum : fvNumer (1 / 4) = Real.log ((5 / 4 : ℝ) ^ 5 / (1 / 4 : ℝ)) / 4 := by
    have h₁ : (1 + (1 / 4 : ℝ)) = 5 / 4 := by norm_num
    have hrhs :
        Real.log ((5 / 4 : ℝ) ^ 5 / (1 / 4 : ℝ)) =
          5 * Real.log (5 / 4) - Real.log (1 / 4) := by
      rw [Real.log_div (by positivity) (by norm_num), Real.log_pow]
      norm_num
    rw [fvNumer, h₁, hrhs]
    ring
  have hden : Real.log 2 = Real.log ((2 : ℝ) ^ 4) / 4 := by
    rw [Real.log_pow]
    norm_num
  rw [hnum, hden]
  refine div_lt_div_of_pos_right ?_ (by norm_num)
  refine Real.log_lt_log (by positivity) ?_
  norm_num

private theorem one_lt_fvPsi_three_tenths : 1 < fvPsi (3 / 10) := by
  rw [fvPsi_eq_div, one_lt_div (Real.log_pos (by norm_num))]
  have hnum : fvNumer (3 / 10) = Real.log ((13 / 10 : ℝ) ^ 13 / (3 / 10 : ℝ) ^ 3) / 10 := by
    have h₁ : (1 + (3 / 10 : ℝ)) = 13 / 10 := by norm_num
    have hrhs :
        Real.log ((13 / 10 : ℝ) ^ 13 / (3 / 10 : ℝ) ^ 3) =
          13 * Real.log (13 / 10) - 3 * Real.log (3 / 10) := by
      rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      norm_num
    rw [fvNumer, h₁, hrhs]
    ring
  have hden : Real.log 2 = Real.log ((2 : ℝ) ^ 10) / 10 := by
    rw [Real.log_pow]
    norm_num
  rw [hnum, hden]
  refine div_lt_div_of_pos_right ?_ (by norm_num)
  refine Real.log_lt_log (by positivity) ?_
  norm_num

theorem gammaFV_pos_and_eq : 0 < gammaFV ∧ fvPsi gammaFV = 1 := by
  have hcont : ContinuousOn fvPsi (Set.Icc (1 / 4 : ℝ) (3 / 10)) := by
    have hsub : Set.Icc (1 / 4 : ℝ) (3 / 10) ⊆ Set.Ioi 0 := fun x hx ↦ by
      rw [Set.mem_Icc] at hx; rw [Set.mem_Ioi]; linarith [hx.1]
    have hcont_psi : ContinuousOn fvPsi (Set.Ioi 0) := by
      have heq : fvPsi = fun t ↦ fvNumer t / Real.log 2 := funext fvPsi_eq_div
      rw [heq]; exact continuousOn_fvNumer.div_const (Real.log 2)
    exact hcont_psi.mono hsub
  have hmem : (1 : ℝ) ∈ Set.Icc (fvPsi (1 / 4)) (fvPsi (3 / 10)) :=
    ⟨le_of_lt fvPsi_quarter_lt_one, le_of_lt one_lt_fvPsi_three_tenths⟩
  obtain ⟨r, hrIcc, hr_eq⟩ :=
    intermediate_value_Icc (by norm_num : (1 / 4 : ℝ) ≤ 3 / 10) hcont hmem
  have hr_pos : 0 < r := by linarith [hrIcc.1]
  have hset : {t : ℝ | 0 < t ∧ 1 ≤ fvPsi t} = Set.Ici r := by
    ext t
    change (0 < t ∧ 1 ≤ fvPsi t) ↔ r ≤ t
    constructor
    · rintro ⟨ht, hle⟩
      by_contra hlt
      push Not at hlt
      have := strictMonoOn_fvPsi ht hr_pos hlt
      linarith
    · intro hle
      have ht : 0 < t := lt_of_lt_of_le hr_pos hle
      refine ⟨ht, ?_⟩
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact le_of_eq hr_eq.symm
      · exact le_of_lt (by rw [← hr_eq]; exact strictMonoOn_fvPsi hr_pos ht hlt)
  have hgamma_eq : gammaFV = r := by
    unfold gammaFV
    rw [hset, csInf_Ici]
  rw [hgamma_eq]
  exact ⟨hr_pos, hr_eq⟩

theorem lt_gammaFV_of_fvPsi_lt_one {t : ℝ} (ht : 0 < t) (hlt : fvPsi t < 1) :
    t < gammaFV := by
  obtain ⟨hgpos, hgeq⟩ := gammaFV_pos_and_eq
  by_contra hge
  push Not at hge
  rcases eq_or_lt_of_le hge with rfl | hgt
  · linarith
  · have := strictMonoOn_fvPsi hgpos ht hgt
    linarith

private theorem hasDerivAt_neg_hc {v u : ℝ} (hvu : v < u) (hu0 : 0 < u) :
    HasDerivAt (fun x ↦ -hc x v) (Real.logb 2 ((u - v) / u)) u := by
  have hsub_pos : 0 < u - v := by linarith
  have h1 : HasDerivAt (fun x ↦ x * Real.log x) (Real.log u + 1) u :=
    Real.hasDerivAt_mul_log (ne_of_gt hu0)
  have hin : HasDerivAt (fun x : ℝ ↦ x - v) (1 - 0) u :=
    (hasDerivAt_id u).fun_sub (hasDerivAt_const u v)
  have h2_raw : HasDerivAt ((fun y ↦ y * Real.log y) ∘ (fun x ↦ x - v))
      ((Real.log (u - v) + 1) * (1 - 0)) u :=
    HasDerivAt.comp u (Real.hasDerivAt_mul_log (ne_of_gt hsub_pos)) hin
  have h2 : HasDerivAt (fun x ↦ (x - v) * Real.log (x - v)) (Real.log (u - v) + 1) u :=
    h2_raw.congr_deriv (by ring)
  have h3 : HasDerivAt
      (fun x ↦ (-(x * Real.log x) + v * Real.log v + (x - v) * Real.log (x - v)) / Real.log 2)
      ((-(Real.log u + 1) + 0 + (Real.log (u - v) + 1)) / Real.log 2) u :=
    (((h1.fun_neg.fun_add (hasDerivAt_const u (v * Real.log v))).fun_add h2).div_const
      (Real.log 2))
  have hfun : (fun x ↦ -hc x v) =
      fun x ↦ (-(x * Real.log x) + v * Real.log v + (x - v) * Real.log (x - v)) / Real.log 2 := by
    ext x
    unfold hc Real.logb
    ring
  rw [hfun]
  refine h3.congr_deriv ?_
  rw [Real.logb, Real.log_div (ne_of_gt hsub_pos) (ne_of_gt hu0)]
  ring

theorem hc_mono_left {v u₁ u₂ : ℝ} (hv0 : 0 < v) (hvu₁ : v < u₁) (hu : u₁ ≤ u₂) :
    hc u₁ v ≤ hc u₂ v := by
  have hanti : AntitoneOn (fun x ↦ -hc x v) (Set.Ioi v) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi v) ?_
      (f' := fun x ↦ Real.logb 2 ((x - v) / x)) ?_ ?_
    · intro x hx
      simp only [Set.mem_Ioi] at hx
      exact (hasDerivAt_neg_hc hx (lt_trans hv0 hx)).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioi, Set.mem_Ioi] at hx
      exact (hasDerivAt_neg_hc hx (lt_trans hv0 hx)).hasDerivWithinAt
    · intro x hx
      rw [interior_Ioi, Set.mem_Ioi] at hx
      have hx0 : 0 < x := lt_trans hv0 hx
      have hdiv_pos : 0 < (x - v) / x := div_pos (by linarith) hx0
      have hdiv_le : (x - v) / x ≤ 1 := by
        rw [div_le_one hx0]; linarith
      exact Real.logb_nonpos (by norm_num) (le_of_lt hdiv_pos) hdiv_le
  have h := hanti hvu₁ (lt_of_lt_of_le hvu₁ hu) hu
  linarith

theorem convexOn_neg_hc_left {v : ℝ} (hv0 : 0 < v) :
    ConvexOn ℝ (Set.Ioi v) (fun u ↦ -hc u v) := by
  refine MonotoneOn.convexOn_of_deriv (convex_Ioi v) ?_ ?_ ?_
  · intro x hx
    simp only [Set.mem_Ioi] at hx
    exact (hasDerivAt_neg_hc hx (lt_trans hv0 hx)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi, Set.mem_Ioi] at hx
    exact (hasDerivAt_neg_hc hx (lt_trans hv0 hx)).differentiableAt.differentiableWithinAt
  · intro x hx y hy hxy
    rw [interior_Ioi, Set.mem_Ioi] at hx hy
    have hx0 : 0 < x := lt_trans hv0 hx
    have hy0 : 0 < y := lt_trans hv0 hy
    rw [(hasDerivAt_neg_hc hx hx0).deriv, (hasDerivAt_neg_hc hy hy0).deriv]
    refine Real.logb_le_logb_of_le (by norm_num) (div_pos (by linarith) hx0) ?_
    have h1 : (x - v) / x = 1 - v / x := by field_simp
    have h2 : (y - v) / y = 1 - v / y := by field_simp
    rw [h1, h2]
    have hdiv : v / y ≤ v / x := div_le_div_of_nonneg_left (le_of_lt hv0) hx0 hxy
    linarith

private theorem hasDerivAt_fvLambda {s r : ℝ} (hr : 0 < r) (hs0 : 0 < s) (hs1 : s < 1 - r) :
    HasDerivAt (fun x ↦ fvLambda x r) (Real.logb 2 ((1 - s) / (s + r))) s := by
  have h1s_pos : 0 < 1 - s := by linarith
  have hsr_pos : 0 < s + r := by linarith
  have hin1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (0 - 1) s :=
    (hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id s)
  have hd1_raw : HasDerivAt ((fun y ↦ y * Real.log y) ∘ (fun x ↦ 1 - x))
      ((Real.log (1 - s) + 1) * (0 - 1)) s :=
    HasDerivAt.comp s (Real.hasDerivAt_mul_log (ne_of_gt h1s_pos)) hin1
  have hd1 : HasDerivAt (fun x ↦ (1 - x) * Real.log (1 - x)) (-(Real.log (1 - s) + 1)) s :=
    hd1_raw.congr_deriv (by ring)
  have hin2 : HasDerivAt (fun x : ℝ ↦ x + r) (1 + 0) s :=
    (hasDerivAt_id s).fun_add (hasDerivAt_const s r)
  have hd2_raw : HasDerivAt ((fun y ↦ y * Real.log y) ∘ (fun x ↦ x + r))
      ((Real.log (s + r) + 1) * (1 + 0)) s :=
    HasDerivAt.comp s (Real.hasDerivAt_mul_log (ne_of_gt hsr_pos)) hin2
  have hd2 : HasDerivAt (fun x ↦ (x + r) * Real.log (x + r)) (Real.log (s + r) + 1) s :=
    hd2_raw.congr_deriv (by ring)
  have hd : HasDerivAt
      (fun x ↦ (-((1 - x) * Real.log (1 - x)) - (x + r) * Real.log (x + r) + r * Real.log r) /
        Real.log 2)
      ((-(-(Real.log (1 - s) + 1)) - (Real.log (s + r) + 1) + 0) / Real.log 2) s :=
    (((hd1.fun_neg.fun_sub hd2).fun_add (hasDerivAt_const s (r * Real.log r))).div_const
      (Real.log 2))
  have hfun : (fun x ↦ fvLambda x r) =
      fun x ↦ (-((1 - x) * Real.log (1 - x)) - (x + r) * Real.log (x + r) + r * Real.log r) /
        Real.log 2 := by
    ext x
    rw [fvLambda_eq]
    unfold Real.logb
    ring
  rw [hfun]
  refine hd.congr_deriv ?_
  rw [Real.logb, Real.log_div (ne_of_gt h1s_pos) (ne_of_gt hsr_pos)]
  ring

theorem fvLambda_strictMonoOn_left {r : ℝ} (hr0 : 0 < r) (_hr1 : r < 1) :
    StrictMonoOn (fun s ↦ fvLambda s r) (Set.Ioc 0 ((1 - r) / 2)) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioc 0 ((1 - r) / 2)) ?_
    (f' := fun s ↦ Real.logb 2 ((1 - s) / (s + r))) ?_ ?_
  · intro s hs
    rw [Set.mem_Ioc] at hs
    exact (hasDerivAt_fvLambda hr0 hs.1 (by linarith)).continuousAt.continuousWithinAt
  · intro s hs
    rw [interior_Ioc, Set.mem_Ioo] at hs
    exact (hasDerivAt_fvLambda hr0 hs.1 (by linarith)).hasDerivWithinAt
  · intro s hs
    rw [interior_Ioc, Set.mem_Ioo] at hs
    have hsr : 0 < s + r := by linarith
    have hgt : 1 < (1 - s) / (s + r) := by
      rw [one_lt_div hsr]; linarith
    exact Real.logb_pos (by norm_num) hgt

theorem fvLambda_strictAntiOn_right {r : ℝ} (hr0 : 0 < r) (_hr1 : r < 1) :
    StrictAntiOn (fun s ↦ fvLambda s r) (Set.Ico ((1 - r) / 2) (1 - r)) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ico ((1 - r) / 2) (1 - r)) ?_
    (f' := fun s ↦ Real.logb 2 ((1 - s) / (s + r))) ?_ ?_
  · intro s hs
    rw [Set.mem_Ico] at hs
    exact (hasDerivAt_fvLambda hr0 (by linarith) hs.2).continuousAt.continuousWithinAt
  · intro s hs
    rw [interior_Ico, Set.mem_Ioo] at hs
    exact (hasDerivAt_fvLambda hr0 (by linarith) hs.2).hasDerivWithinAt
  · intro s hs
    rw [interior_Ico, Set.mem_Ioo] at hs
    have h1s : 0 < 1 - s := by linarith
    have hsr : 0 < s + r := by linarith
    have hlt : (1 - s) / (s + r) < 1 := by
      rw [div_lt_one hsr]; linarith
    exact Real.logb_neg (by norm_num) (div_pos h1s hsr) hlt

theorem fvLambda_mid_eq {r : ℝ} (hr0 : 0 < r) :
    fvLambda ((1 - r) / 2) r = 1 + r - fvPsi r := by
  rw [fvLambda_eq]
  have h1 : 1 - (1 - r) / 2 = (1 + r) / 2 := by ring
  have h2 : (1 - r) / 2 + r = (1 + r) / 2 := by ring
  rw [h1, h2]
  have hlog : Real.logb 2 ((1 + r) / 2) = Real.logb 2 (1 + r) - 1 := by
    rw [Real.logb_div (by linarith) (by norm_num), Real.logb_self_eq_one (by norm_num)]
  rw [hlog]
  unfold fvPsi
  ring

theorem fvLambda_le_peak {s r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hs0 : 0 < s) (hs1 : s < 1 - r) :
    fvLambda s r ≤ 1 + r - fvPsi r := by
  rw [← fvLambda_mid_eq hr0]
  rcases le_or_gt s ((1 - r) / 2) with hle | hgt
  · rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_refl _
    · exact le_of_lt (fvLambda_strictMonoOn_left hr0 hr1 ⟨hs0, hle⟩ ⟨by linarith, le_refl _⟩ hlt)
  · exact le_of_lt (fvLambda_strictAntiOn_right hr0 hr1
      ⟨le_refl _, by linarith⟩ ⟨le_of_lt hgt, hs1⟩ hgt)

end Ye2612

end
