module
public import Defs
public import HelperPrelim
public import HelperCert
public import HelperCircuits
public import HelperGrouping
public import HelperTwoCover

@[expose] public section

namespace Ye2612

/-! ### Auxiliary Real & Integer Helpers for Global Assembly -/

private theorem nonempty_sliceQuery {n K : ℕ} (hKN : K ≤ n) : Nonempty (SliceQuery n K) := by
  refine ⟨⟨fun i : Fin n ↦ if i.val < K then qZero else qStar, ?_⟩⟩
  have heq : specPos (fun i : Fin n ↦ if i.val < K then qZero else qStar) =
      (Finset.univ : Finset (Fin K)).map
        ⟨fun j ↦ ⟨j.val, lt_of_lt_of_le j.isLt hKN⟩, fun j₁ j₂ h ↦ Fin.ext (Fin.mk.inj h)⟩ := by
    ext i
    simp only [specPos, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro hne
      split_ifs at hne with hiK
      · exact ⟨⟨i.val, hiK⟩, Fin.ext rfl⟩
      · exact absurd rfl hne
    · rintro ⟨j, rfl⟩
      change (if j.val < K then qZero else qStar) ≠ qStar
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd j.isLt h)]
      decide
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private theorem one_le_nat_add_one_sq (n : ℕ) : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
  have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 1)
  exact one_le_pow₀ h1

private theorem tilt_prod_rpow_eq {P Q e1 e2 kr τ : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) :
    (P * (2 : ℝ) ^ (e1 * kr)) ^ τ * (Q * (2 : ℝ) ^ (e2 * kr)) ^ (1 - τ) =
      (P ^ τ * Q ^ (1 - τ)) * (2 : ℝ) ^ ((τ * e1 + (1 - τ) * e2) * kr) := by
  rw [Real.mul_rpow hP (by positivity), Real.mul_rpow hQ (by positivity),
    ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
  have h1 : e1 * kr * τ + e2 * kr * (1 - τ) = (τ * e1 + (1 - τ) * e2) * kr := by ring
  calc
    P ^ τ * (2 : ℝ) ^ (e1 * kr * τ) * (Q ^ (1 - τ) * (2 : ℝ) ^ (e2 * kr * (1 - τ)))
        = (P ^ τ * Q ^ (1 - τ)) *
            ((2 : ℝ) ^ (e1 * kr * τ) * (2 : ℝ) ^ (e2 * kr * (1 - τ))) := by ring
    _ = (P ^ τ * Q ^ (1 - τ)) * (2 : ℝ) ^ ((τ * e1 + (1 - τ) * e2) * kr) := by
      rw [← Real.rpow_add (by norm_num), h1]

private theorem max_one_tilt_le {X Y B τ : ℝ}
    (hXY : X ^ τ * Y ^ (1 - τ) ≤ B) (hYonly : Y ^ (1 - τ) ≤ B) :
    (max 1 X) ^ τ * Y ^ (1 - τ) ≤ B := by
  rcases le_or_gt 1 X with h1X | hX1
  · rw [max_eq_right h1X]
    exact hXY
  · rw [max_eq_left (le_of_lt hX1), Real.one_rpow, one_mul]
    exact hYonly

private theorem logb2_between_eighth_and_one {p : ℝ} (hlo : 1 / 8 ≤ p) (hhi : p ≤ 1) :
    -3 ≤ Real.logb 2 p ∧ Real.logb 2 p ≤ 0 := by
  have hp0 : 0 < p := by linarith
  refine ⟨?_, Real.logb_nonpos (by norm_num) (le_of_lt hp0) hhi⟩
  have h8 : (1 / 8 : ℝ) = ((2 : ℝ) ^ (3 : ℕ))⁻¹ := by norm_num
  have hle := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) hlo
  rw [h8, Real.logb_inv, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hle
  norm_num at hle
  exact hle

private theorem cert_gibbsR_bounds {s mu th : ℝ}
    (hslo : cert_s_lo ≤ s) (hshi : s ≤ cert_s_hi)
    (hmulo : cert_a ≤ mu) (hmuhi : mu ≤ 2 * cert_a)
    (hthlo : mu ≤ th) (hthhi : th ≤ 2 * mu) :
    0 ≤ gibbsR cert_a cert_b cert_p3 cert_p4 s mu th ∧
      gibbsR cert_a cert_b cert_p3 cert_p4 s mu th ≤ 51 / 100 := by
  have hb_p3 := logb2_between_eighth_and_one (p := cert_p3)
    (by unfold cert_p3; norm_num) (by unfold cert_p3; norm_num)
  have hb_1p3 := logb2_between_eighth_and_one (p := 1 - cert_p3)
    (by unfold cert_p3; norm_num) (by unfold cert_p3; norm_num)
  have hb_p4 := logb2_between_eighth_and_one (p := cert_p4)
    (by unfold cert_p4; norm_num) (by unfold cert_p4; norm_num)
  have hb_1p4 := logb2_between_eighth_and_one (p := 1 - cert_p4)
    (by unfold cert_p4; norm_num) (by unfold cert_p4; norm_num)
  unfold gibbsR
  dsimp only [cert_a, cert_b, cert_s_lo, cert_s_hi] at hslo hshi hmulo hmuhi hthlo hthhi ⊢
  constructor <;> nlinarith

/-! ### Step 1: Symbolic-Parameter Balanced Circuits on Danger-Band Block Slices -/

private abbrev RebalZ (A : ℕ) : Fin 3 → Type
  | 0 => Unit
  | 1 => Unit
  | 2 => TcColor A

private instance instFintypeRebalZ (A : ℕ) (i : Fin 3) : Fintype (RebalZ A i) :=
  match i with
  | 0 => inferInstanceAs (Fintype Unit)
  | 1 => inferInstanceAs (Fintype Unit)
  | 2 => inferInstanceAs (Fintype (TcColor A))

private theorem exists_band_rebalanced_gen (k A B_sz C_sz S : ℕ)
    (hk1 : 1 ≤ k) (hA1 : 1 ≤ A) (hBC : B_sz + C_sz = k)
    (h4AC : 4 * A ≤ C_sz) (h2AS : 2 * A < S) (hCkS : C_sz - 2 * A < k - S)
    (ha_eq : (A : ℝ) / (k : ℝ) = cert_a)
    (hb_eq : (B_sz : ℝ) / (k : ℝ) = cert_b)
    (hc_eq : (C_sz : ℝ) / (k : ℝ) = cert_c)
    (hslo : cert_s_lo ≤ (S : ℝ) / (k : ℝ))
    (hshi : (S : ℝ) / (k : ℝ) ≤ cert_s_hi)
    (hfv1_lt : S + Nat.ceil (cert_r1 * (k : ℝ)) < k)
    (hfv2_lt : S + Nat.ceil (cert_r2 * (k : ℝ)) < k)
    (hM_eq : (2 : ℝ) ^ (cert_gamma1 * (k : ℝ)) =
      6 * ((k + 1 : ℕ) : ℝ) ^ 10 * (2 : ℝ) ^ (cert_gamma0 * (k : ℝ))) :
    ∃ C_S : ℝ, 0 < C_S ∧
      ∀ d : ℕ, ∃ E : GenCircuit (Fin d → BinStr k) (Fin d → SliceQuery k S),
        E.Computes (kronPowFunc (sliceTarget k S) d) ∧
        (∀ x, (E.degL x : ℝ) ≤ C_S * ((2 : ℝ) ^ (cert_gamma1 * (k : ℝ))) ^ d) ∧
        (∀ y, (E.degR y : ℝ) ≤ C_S * ((2 : ℝ) ^ (cert_gamma1 * (k : ℝ))) ^ d) := by
  have hS1 : 1 ≤ S := by omega
  have hSk1 : S ≤ k - 1 := by omega
  have hSk : S ≤ k := by omega
  have _ : Nonempty (SliceQuery k S) := nonempty_sliceQuery hSk
  let s : ℝ := (S : ℝ) / (k : ℝ)
  let fv1 := fvSliceCircuit k S cert_r1 hk1 hS1 hSk1 (by unfold cert_r1; norm_num)
  have hfv1_lam : fvLambda s cert_r1 ≤ 1 + cert_r1 - fvPsi cert_r1 :=
    fvLambda_le_peak (by unfold cert_r1; norm_num) (by unfold cert_r1; norm_num)
      (by unfold cert_s_lo at hslo; linarith)
      (by unfold cert_s_hi at hshi; unfold cert_r1; linarith)
  let fv2 := fvSliceCircuit k S cert_r2 hk1 hS1 hSk1 (by unfold cert_r2; norm_num)
  have hfv2_lam : fvLambda s cert_r2 ≤ 1 + cert_r2 - fvPsi cert_r2 :=
    fvLambda_le_peak (by unfold cert_r2; norm_num) (by unfold cert_r2; norm_num)
      (by unfold cert_s_lo at hslo; linarith)
      (by unfold cert_s_hi at hshi; unfold cert_r2; linarith)
  obtain ⟨sub_tc, htc_comp, htc_L, htc_R⟩ :=
    exists_twocover_colored_circuit k S A B_sz C_sz
      cert_p1 cert_p2 cert_p3 cert_p4
      hk1 hA1 hBC h4AC h2AS hCkS
      (by unfold cert_p1; norm_num) (by unfold cert_p1; norm_num)
      (by unfold cert_p2; norm_num) (by unfold cert_p2; norm_num)
      (by unfold cert_p3; norm_num) (by unfold cert_p3; norm_num)
      (by unfold cert_p4; norm_num) (by unfold cert_p4; norm_num)
  let B : ∀ i : Fin 3, RebalZ A i → GenCircuit (BinStr k) (SliceQuery k S)
    | 0, _ => fv1.1
    | 1, _ => fv2.1
    | 2, c => sub_tc c
  let raw_a0 : ℝ := ((k + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ ((1 + cert_r1 - fvPsi cert_r1) * (k : ℝ))
  let raw_a1 : ℝ := ((k + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ ((1 + cert_r2 - fvPsi cert_r2) * (k : ℝ))
  let raw_a2 (c : TcColor A) : ℝ :=
    let mu : ℝ := ((A + c.1.val : ℕ) : ℝ) / (k : ℝ)
    let th : ℝ := ((A + c.1.val + c.2.val : ℕ) : ℝ) / (k : ℝ)
    6 * ((k + 1 : ℕ) : ℝ) ^ 8 * (2 : ℝ) ^ ((k : ℝ) * gibbsL cert_a cert_c cert_p1 cert_p2 s mu th)
  let a_fn : ∀ i : Fin 3, RebalZ A i → ℝ
    | 0, _ => max 1 raw_a0
    | 1, _ => max 1 raw_a1
    | 2, c => max 1 (raw_a2 c)
  let b_fn : ∀ i : Fin 3, RebalZ A i → ℝ
    | 0, _ => 2 * (2 : ℝ) ^ (cert_r1 * (k : ℝ))
    | 1, _ => 2 * (2 : ℝ) ^ (cert_r2 * (k : ℝ))
    | 2, c =>
        let mu : ℝ := ((A + c.1.val : ℕ) : ℝ) / (k : ℝ)
        let th : ℝ := ((A + c.1.val + c.2.val : ℕ) : ℝ) / (k : ℝ)
        ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ ((k : ℝ) * gibbsR cert_a cert_b cert_p3 cert_p4 s mu th)
  let M : ℝ := (2 : ℝ) ^ (cert_gamma1 * (k : ℝ))
  have hM0 : 0 < M := by dsimp only [M]; positivity
  let ε : ℝ := M / 4
  have hε0 : 0 < ε := by dsimp only [ε]; positivity
  have hM_half : M - 2 * ε = 3 * ((k + 1 : ℕ) : ℝ) ^ 10 * (2 : ℝ) ^ (cert_gamma0 * (k : ℝ)) := by
    dsimp only [M, ε]
    linarith [hM_eq]
  have hcomp_all : ∀ (i : Fin 3) (x : BinStr k) (y : SliceQuery k S),
      (∑ z : RebalZ A i, (B i z).eval x y) = sliceTarget k S x y := by
    intro i x y
    fin_cases i
    · simpa [RebalZ, B] using fv1.2.1 x y
    · simpa [RebalZ, B] using fv2.2.1 x y
    · exact htc_comp x y
  have ha1_all : ∀ (i : Fin 3) (z : RebalZ A i), 1 ≤ a_fn i z := by
    intro i z
    fin_cases i <;> exact le_max_left 1 _
  have hmu_th_bounds : ∀ c : TcColor A,
      let mu : ℝ := ((A + c.1.val : ℕ) : ℝ) / (k : ℝ)
      let th : ℝ := ((A + c.1.val + c.2.val : ℕ) : ℝ) / (k : ℝ)
      cert_a ≤ mu ∧ mu ≤ 2 * cert_a ∧ mu ≤ th ∧ th ≤ 2 * mu := by
    intro c mu th
    have hc1 := c.1.isLt
    have hc2 := c.2.isLt
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← ha_eq]
      exact div_le_div_of_nonneg_right
        (by exact_mod_cast (by omega : A ≤ A + c.1.val)) (le_of_lt hk_pos)
    · rw [← ha_eq]
      have h2 : 2 * ((A : ℝ) / (k : ℝ)) = ((2 * A : ℕ) : ℝ) / (k : ℝ) := by push_cast; ring
      rw [h2]
      exact div_le_div_of_nonneg_right
        (by exact_mod_cast (by omega : A + c.1.val ≤ 2 * A)) (le_of_lt hk_pos)
    · exact div_le_div_of_nonneg_right
        (by exact_mod_cast (by omega : A + c.1.val ≤ A + c.1.val + c.2.val)) (le_of_lt hk_pos)
    · have h2 : 2 * mu = ((2 * (A + c.1.val) : ℕ) : ℝ) / (k : ℝ) := by
        dsimp only [mu]; push_cast; ring
      rw [h2]
      exact div_le_div_of_nonneg_right
        (by exact_mod_cast (by omega : A + c.1.val + c.2.val ≤ 2 * (A + c.1.val))) (le_of_lt hk_pos)
  have hb1_all : ∀ (i : Fin 3) (z : RebalZ A i), 1 ≤ b_fn i z := by
    intro i z
    fin_cases i
    · dsimp only [b_fn]
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (cert_r1 * (k : ℝ)) :=
        Real.one_le_rpow (by norm_num) (by unfold cert_r1; positivity)
      linarith
    · dsimp only [b_fn]
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (cert_r2 * (k : ℝ)) :=
        Real.one_le_rpow (by norm_num) (by unfold cert_r2; positivity)
      linarith
    · dsimp only [b_fn]
      obtain ⟨hm1, hm2, ht1, ht2⟩ := hmu_th_bounds z
      have hgR0 := (cert_gibbsR_bounds hslo hshi hm1 hm2 ht1 ht2).1
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) * gibbsR cert_a cert_b cert_p3 cert_p4 s _ _) :=
        Real.one_le_rpow (by norm_num) (mul_nonneg (Nat.cast_nonneg k) hgR0)
      have hk1_r : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 1)
      calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ ((k : ℝ) * gibbsR cert_a cert_b cert_p3 cert_p4 s _ _) :=
        mul_le_mul hk1_r h1 zero_le_one (by positivity)
  have hdegL_all : ∀ (i : Fin 3) (z : RebalZ A i) (x : BinStr k), ((B i z).degL x : ℝ) ≤ a_fn i z := by
    intro i z x
    fin_cases i
    · refine le_trans ?_ (le_max_right 1 raw_a0)
      refine le_trans (fv1.2.2.2.2 hfv1_lt x) ?_
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_right hfv1_lam (Nat.cast_nonneg k))
    · refine le_trans ?_ (le_max_right 1 raw_a1)
      refine le_trans (fv2.2.2.2.2 hfv2_lt x) ?_
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_right hfv2_lam (Nat.cast_nonneg k))
    · refine le_trans ?_ (le_max_right 1 (raw_a2 z))
      have h := htc_L z x
      dsimp only at h
      rw [ha_eq, hc_eq] at h
      exact h
  have hdegR_all : ∀ (i : Fin 3) (z : RebalZ A i) (y : SliceQuery k S), ((B i z).degR y : ℝ) ≤ b_fn i z := by
    intro i z y
    fin_cases i
    · exact fv1.2.2.1 y
    · exact fv2.2.2.1 y
    · have h := htc_R z y
      dsimp only at h
      rw [ha_eq, hb_eq] at h
      exact h
  have hvol_all : ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 →
      ∃ i : Fin 3, (∑ z : RebalZ A i, (a_fn i z) ^ τ * (b_fn i z) ^ (1 - τ)) ≤ M - 2 * ε := by
    intro τ hτ0 hτ1
    rw [hM_half]
    have h1τ0 : 0 ≤ 1 - τ := by linarith
    have h1τ1 : 1 - τ ≤ 1 := by linarith
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    have hk1_ge1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 1)
    have hk1_ge2 : (2 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + 1)
    have hk_sq_ge1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := one_le_nat_add_one_sq k
    have h2k10 : 2 * ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 3 * ((k + 1 : ℕ) : ℝ) ^ 10 := by
      have hp : ((k + 1 : ℕ) : ℝ) ^ 2 ≤ ((k + 1 : ℕ) : ℝ) ^ 10 :=
        pow_le_pow_right₀ hk1_ge1 (by decide)
      linarith
    by_cases h_le_t2 : τ ≤ cert_t2
    · refine ⟨0, ?_⟩
      simp only [RebalZ, Fintype.sum_unique, a_fn, b_fn]
      refine le_trans (max_one_tilt_le ?_ ?_)
        (mul_le_mul_of_nonneg_right h2k10 (by positivity))
      · rw [tilt_prod_rpow_eq (by positivity) (by norm_num)]
        have hP : (((k + 1 : ℕ) : ℝ) ^ 2) ^ τ ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by
          simpa using Real.rpow_le_rpow_of_exponent_le hk_sq_ge1 hτ1
        have hQ : (2 : ℝ) ^ (1 - τ) ≤ 2 := by
          simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h1τ1
        have hpre : (((k + 1 : ℕ) : ℝ) ^ 2) ^ τ * (2 : ℝ) ^ (1 - τ) ≤ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 := by
          have := mul_le_mul hP hQ (by positivity) (by positivity)
          linarith
        have hexp := le_of_lt (cert_fv_r1 hτ0 h_le_t2)
        exact mul_le_mul hpre
          (Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (mul_le_mul_of_nonneg_right hexp (le_of_lt hk_pos)))
          (by positivity) (by positivity)
      · rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (by norm_num)]
        have hQ : (2 : ℝ) ^ (1 - τ) ≤ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 := by
          have h2 : (2 : ℝ) ^ (1 - τ) ≤ 2 := by
            simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h1τ1
          linarith
        have hexp : cert_r1 * (k : ℝ) * (1 - τ) ≤ cert_gamma0 * (k : ℝ) := by
          have hr1_lt : cert_r1 * (1 - τ) ≤ cert_gamma0 := by
            unfold cert_r1 cert_gamma0; linarith
          calc cert_r1 * (k : ℝ) * (1 - τ) = (cert_r1 * (1 - τ)) * (k : ℝ) := by ring
          _ ≤ cert_gamma0 * (k : ℝ) := mul_le_mul_of_nonneg_right hr1_lt (le_of_lt hk_pos)
        exact mul_le_mul hQ (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp)
          (by positivity) (by positivity)
    · by_cases h_ge_t3 : cert_t3 ≤ τ
      · refine ⟨1, ?_⟩
        simp only [RebalZ, Fintype.sum_unique, a_fn, b_fn]
        refine le_trans (max_one_tilt_le ?_ ?_)
          (mul_le_mul_of_nonneg_right h2k10 (by positivity))
        · rw [tilt_prod_rpow_eq (by positivity) (by norm_num)]
          have hP : (((k + 1 : ℕ) : ℝ) ^ 2) ^ τ ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by
            simpa using Real.rpow_le_rpow_of_exponent_le hk_sq_ge1 hτ1
          have hQ : (2 : ℝ) ^ (1 - τ) ≤ 2 := by
            simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h1τ1
          have hpre : (((k + 1 : ℕ) : ℝ) ^ 2) ^ τ * (2 : ℝ) ^ (1 - τ) ≤ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 := by
            have := mul_le_mul hP hQ (by positivity) (by positivity)
            linarith
          have hexp := le_of_lt (cert_fv_r2 h_ge_t3 hτ1)
          exact mul_le_mul hpre
            (Real.rpow_le_rpow_of_exponent_le (by norm_num)
              (mul_le_mul_of_nonneg_right hexp (le_of_lt hk_pos)))
            (by positivity) (by positivity)
        · rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (by norm_num)]
          have hQ : (2 : ℝ) ^ (1 - τ) ≤ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 := by
            have h2 : (2 : ℝ) ^ (1 - τ) ≤ 2 := by
              simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h1τ1
            linarith
          have hexp : cert_r2 * (k : ℝ) * (1 - τ) ≤ cert_gamma0 * (k : ℝ) := by
            have hr2_lt : cert_r2 * (1 - τ) ≤ cert_gamma0 := by
              unfold cert_t3 at h_ge_t3
              unfold cert_r2 cert_gamma0
              linarith
            calc cert_r2 * (k : ℝ) * (1 - τ) = (cert_r2 * (1 - τ)) * (k : ℝ) := by ring
            _ ≤ cert_gamma0 * (k : ℝ) := mul_le_mul_of_nonneg_right hr2_lt (le_of_lt hk_pos)
          exact mul_le_mul hQ (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp)
            (by positivity) (by positivity)
      · have ht_lo : cert_t2 ≤ τ := le_of_lt (not_le.mp h_le_t2)
        have ht_hi : τ ≤ cert_t3 := le_of_lt (not_le.mp h_ge_t3)
        refine ⟨2, ?_⟩
        dsimp only [RebalZ, instFintypeRebalZ, a_fn, b_fn]
        have hper_c : ∀ c : TcColor A,
            let mu : ℝ := ((A + c.1.val : ℕ) : ℝ) / (k : ℝ)
            let th : ℝ := ((A + c.1.val + c.2.val : ℕ) : ℝ) / (k : ℝ)
            (max 1 (raw_a2 c)) ^ τ *
                (((k + 1 : ℕ) : ℝ) *
                  (2 : ℝ) ^ ((k : ℝ) * gibbsR cert_a cert_b cert_p3 cert_p4 s mu th)) ^ (1 - τ) ≤
              6 * ((k + 1 : ℕ) : ℝ) ^ 7 * (2 : ℝ) ^ (cert_gamma0 * (k : ℝ)) := by
          intro c mu th
          obtain ⟨hm1, hm2, hth1, hth2⟩ := hmu_th_bounds c
          have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := lt_of_lt_of_le zero_lt_one hk1_ge1
          refine max_one_tilt_le ?_ ?_
          · dsimp only [raw_a2]
            rw [mul_comm (k : ℝ) (gibbsL _ _ _ _ _ _ _), mul_comm (k : ℝ) (gibbsR _ _ _ _ _ _ _)]
            rw [tilt_prod_rpow_eq (by positivity) (le_of_lt hk1_pos)]
            have hpre :
                (6 * ((k + 1 : ℕ) : ℝ) ^ 8) ^ τ * ((k + 1 : ℕ) : ℝ) ^ (1 - τ) ≤
                  6 * ((k + 1 : ℕ) : ℝ) ^ 7 := by
              rw [Real.mul_rpow (by norm_num) (by positivity), mul_assoc]
              have h6 : (6 : ℝ) ^ τ ≤ 6 := by
                simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 6) hτ1
              have hk_pow : (((k + 1 : ℕ) : ℝ) ^ (8 : ℕ)) ^ τ * ((k + 1 : ℕ) : ℝ) ^ (1 - τ) ≤
                  ((k + 1 : ℕ) : ℝ) ^ (7 : ℕ) := by
                rw [← Real.rpow_natCast ((k + 1 : ℕ) : ℝ) 8,
                  ← Real.rpow_natCast ((k + 1 : ℕ) : ℝ) 7,
                  ← Real.rpow_mul (le_of_lt hk1_pos),
                  ← Real.rpow_add hk1_pos]
                refine Real.rpow_le_rpow_of_exponent_le hk1_ge1 ?_
                unfold cert_t3 at ht_hi
                push_cast
                linarith
              exact mul_le_mul h6 hk_pow (by positivity) (by norm_num)
            have hgibbs := le_of_lt (cert_twocover_gibbs hslo hshi ht_lo ht_hi hm1 hm2 hth1 hth2)
            unfold gibbsVal at hgibbs
            exact mul_le_mul hpre
              (Real.rpow_le_rpow_of_exponent_le (by norm_num)
                (mul_le_mul_of_nonneg_right hgibbs (le_of_lt hk_pos)))
              (by positivity) (by positivity)
          · rw [Real.mul_rpow (le_of_lt hk1_pos) (by positivity), ← Real.rpow_mul (by norm_num)]
            have hQ : ((k + 1 : ℕ) : ℝ) ^ (1 - τ) ≤ 6 * ((k + 1 : ℕ) : ℝ) ^ 7 := by
              have h1 : ((k + 1 : ℕ) : ℝ) ^ (1 - τ) ≤ ((k + 1 : ℕ) : ℝ) := by
                simpa using Real.rpow_le_rpow_of_exponent_le hk1_ge1 h1τ1
              have h7 : ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ (7 : ℕ) :=
                le_self_pow₀ hk1_ge1 (by decide)
              linarith
            have hgR_hi := (cert_gibbsR_bounds hslo hshi hm1 hm2 hth1 hth2).2
            have hexp : (k : ℝ) * gibbsR cert_a cert_b cert_p3 cert_p4 s mu th * (1 - τ) ≤
                cert_gamma0 * (k : ℝ) := by
              have h1t_le : 1 - τ ≤ 68 / 125 := by unfold cert_t2 at ht_lo; linarith
              have hprod : gibbsR cert_a cert_b cert_p3 cert_p4 s mu th * (1 - τ) ≤ cert_gamma0 := by
                refine le_trans (mul_le_mul hgR_hi h1t_le h1τ0 (by norm_num)) ?_
                unfold cert_gamma0; norm_num
              calc (k : ℝ) * gibbsR cert_a cert_b cert_p3 cert_p4 s mu th * (1 - τ)
                  = (gibbsR cert_a cert_b cert_p3 cert_p4 s mu th * (1 - τ)) * (k : ℝ) := by ring
              _ ≤ cert_gamma0 * (k : ℝ) := mul_le_mul_of_nonneg_right hprod (le_of_lt hk_pos)
            exact mul_le_mul hQ (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp)
              (by positivity) (by positivity)
        have hJ_le : (Fintype.card (TcColor A) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by
          exact_mod_cast tcColor_card_le A k (by omega)
        have h9_10 : 6 * ((k + 1 : ℕ) : ℝ) ^ 9 ≤ 3 * ((k + 1 : ℕ) : ℝ) ^ 10 := by
          have hmul := mul_le_mul_of_nonneg_right hk1_ge2
            (by positivity : (0 : ℝ) ≤ 3 * ((k + 1 : ℕ) : ℝ) ^ 9)
          linarith [show ((k + 1 : ℕ) : ℝ) * (3 * ((k + 1 : ℕ) : ℝ) ^ 9) =
            3 * ((k + 1 : ℕ) : ℝ) ^ 10 by ring]
        calc
          (∑ c : TcColor A,
              (max 1 (raw_a2 c)) ^ τ *
                (((k + 1 : ℕ) : ℝ) *
                  (2 : ℝ) ^ ((k : ℝ) * gibbsR cert_a cert_b cert_p3 cert_p4 s
                    (((A + c.1.val : ℕ) : ℝ) / (k : ℝ))
                    (((A + c.1.val + c.2.val : ℕ) : ℝ) / (k : ℝ)))) ^ (1 - τ))
              ≤ ∑ _c : TcColor A,
                  (6 * ((k + 1 : ℕ) : ℝ) ^ 7 * (2 : ℝ) ^ (cert_gamma0 * (k : ℝ))) :=
            Finset.sum_le_sum fun c _ ↦ hper_c c
          _ = (Fintype.card (TcColor A) : ℝ) *
                (6 * ((k + 1 : ℕ) : ℝ) ^ 7 * (2 : ℝ) ^ (cert_gamma0 * (k : ℝ))) := by simp
          _ ≤ ((k + 1 : ℕ) : ℝ) ^ 2 *
                (6 * ((k + 1 : ℕ) : ℝ) ^ 7 * (2 : ℝ) ^ (cert_gamma0 * (k : ℝ))) :=
            mul_le_mul_of_nonneg_right hJ_le (by positivity)
          _ = 6 * ((k + 1 : ℕ) : ℝ) ^ 9 * (2 : ℝ) ^ (cert_gamma0 * (k : ℝ)) := by ring
          _ ≤ 3 * ((k + 1 : ℕ) : ℝ) ^ 10 * (2 : ℝ) ^ (cert_gamma0 * (k : ℝ)) :=
            mul_le_mul_of_nonneg_right h9_10 (by positivity)
  exact elementary_rebalancing (sliceTarget k S) (RebalZ A) B a_fn b_fn M ε
    hcomp_all ha1_all hb1_all hdegL_all hdegR_all hM0 hε0 hvol_all

private theorem exists_band_grouped_gen (k S_lo S_hi : ℕ)
    (hk1 : 1 ≤ k) (hSk : S_hi ≤ k)
    (hent_nn : 0 ≤ binEnt (1 / (k : ℝ)))
    (hsingle : ∀ S : ℕ, S_lo ≤ S → S ≤ S_hi →
      ∃ C_S : ℝ, 0 < C_S ∧
        ∀ d : ℕ, ∃ E : GenCircuit (Fin d → BinStr k) (Fin d → SliceQuery k S),
          E.Computes (kronPowFunc (sliceTarget k S) d) ∧
          (∀ x, (E.degL x : ℝ) ≤ C_S * ((2 : ℝ) ^ (cert_gamma1 * (k : ℝ))) ^ d) ∧
          (∀ y, (E.degR y : ℝ) ≤ C_S * ((2 : ℝ) ^ (cert_gamma1 * (k : ℝ))) ^ d)) :
    ∃ C_max : ℝ, 1 ≤ C_max ∧
      ∀ (S d : ℕ), S_lo ≤ S → S ≤ S_hi → 1 ≤ d →
        ∃ C : GenCircuit (BinStr (k * d)) (SliceQuery (k * d) (S * d)),
          C.Computes (sliceTarget (k * d) (S * d)) ∧
          (∀ x, (C.degL x : ℝ) ≤
            C_max * (2 : ℝ) ^ ((cert_gamma1 + binEnt (1 / (k : ℝ))) *
              ((k * d : ℕ) : ℝ))) ∧
          (∀ y, (C.degR y : ℝ) ≤
            C_max * (2 : ℝ) ^ ((cert_gamma1 + binEnt (1 / (k : ℝ))) *
              ((k * d : ℕ) : ℝ))) := by
  let BandIdx := {S : ℕ // S_lo ≤ S ∧ S ≤ S_hi}
  let finBand : Finset ℕ := Finset.Icc S_lo S_hi
  have hex : ∀ S : BandIdx,
      ∃ C_S : ℝ, 0 < C_S ∧
        ∀ d : ℕ, ∃ E : GenCircuit (Fin d → BinStr k) (Fin d → SliceQuery k S.1),
          E.Computes (kronPowFunc (sliceTarget k S.1) d) ∧
          (∀ x, (E.degL x : ℝ) ≤ C_S * ((2 : ℝ) ^ (cert_gamma1 * (k : ℝ))) ^ d) ∧
          (∀ y, (E.degR y : ℝ) ≤ C_S * ((2 : ℝ) ^ (cert_gamma1 * (k : ℝ))) ^ d) :=
    fun S ↦ hsingle S.1 S.2.1 S.2.2
  let C_of (S : ℕ) : ℝ :=
    if h : S_lo ≤ S ∧ S ≤ S_hi then Classical.choose (hex ⟨S, h⟩) else 0
  have hC_nonneg : ∀ S ∈ finBand, 0 ≤ C_of S := by
    intro S _hmem
    dsimp only [C_of]
    split_ifs with h
    · exact le_of_lt (Classical.choose_spec (hex ⟨S, h⟩)).1
    · exact le_rfl
  let C_max : ℝ := 1 + ∑ S ∈ finBand, C_of S
  have hCmax1 : 1 ≤ C_max := by
    dsimp only [C_max]
    have := Finset.sum_nonneg hC_nonneg
    linarith
  refine ⟨C_max, hCmax1, ?_⟩
  intro S d hS_lo hS_hi hd1
  have hS_bnd : S_lo ≤ S ∧ S ≤ S_hi := ⟨hS_lo, hS_hi⟩
  obtain ⟨E, hE_comp, hE_L, hE_R⟩ := (Classical.choose_spec (hex ⟨S, hS_bnd⟩)).2 d
  have hCS_le : Classical.choose (hex ⟨S, hS_bnd⟩) ≤ C_max := by
    have hmem : S ∈ finBand := Finset.mem_Icc.mpr hS_bnd
    have heq : Classical.choose (hex ⟨S, hS_bnd⟩) = C_of S := by
      dsimp only [C_of]
      split_ifs
      rfl
    rw [heq]
    have hs := Finset.single_le_sum hC_nonneg hmem
    dsimp only [C_max]
    linarith
  have hpow_d : ((2 : ℝ) ^ (cert_gamma1 * (k : ℝ))) ^ d =
      (2 : ℝ) ^ (cert_gamma1 * ((k * d : ℕ) : ℝ)) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
    congr 1
    push_cast
    ring
  obtain ⟨C, hC_comp, hC_L, hC_R⟩ :=
    stack_block_grouping k d S hk1 hd1 (le_trans hS_hi hSk) E hE_comp
      (C_max * (2 : ℝ) ^ (cert_gamma1 * ((k * d : ℕ) : ℝ)))
      (C_max * (2 : ℝ) ^ (cert_gamma1 * ((k * d : ℕ) : ℝ)))
      (fun x' ↦ le_trans (hE_L x') (by rw [hpow_d]; exact mul_le_mul_of_nonneg_right hCS_le (by positivity)))
      (fun y' ↦ le_trans (hE_R y') (by rw [hpow_d]; exact mul_le_mul_of_nonneg_right hCS_le (by positivity)))
  refine ⟨C, hC_comp, ?_, ?_⟩
  · intro x
    refine le_trans (hC_L x) (le_of_eq ?_)
    have hexp :
        (2 : ℝ) ^ (binEnt (1 / (k : ℝ)) * ((k * d : ℕ) : ℝ)) *
            (C_max * (2 : ℝ) ^ (cert_gamma1 * ((k * d : ℕ) : ℝ))) =
          C_max * ((2 : ℝ) ^ (cert_gamma1 * ((k * d : ℕ) : ℝ)) *
            (2 : ℝ) ^ (binEnt (1 / (k : ℝ)) * ((k * d : ℕ) : ℝ))) := by ring
    rw [hexp, ← Real.rpow_add (by norm_num)]
    congr 2
    ring
  · intro y
    refine le_trans (hC_R y) ?_
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hkd_nn : (0 : ℝ) ≤ ((k * d : ℕ) : ℝ) := Nat.cast_nonneg _
    have hadd : cert_gamma1 ≤ cert_gamma1 + binEnt (1 / (k : ℝ)) := by linarith
    exact mul_le_mul_of_nonneg_right hadd hkd_nn

private theorem exists_band_grouped_circuits :
    ∃ C_max : ℝ, 1 ≤ C_max ∧
      ∀ (S d : ℕ), 6800000 ≤ S → S ≤ 7320000 → 1 ≤ d →
        ∃ C : GenCircuit (BinStr (cert_k * d)) (SliceQuery (cert_k * d) (S * d)),
          C.Computes (sliceTarget (cert_k * d) (S * d)) ∧
          (∀ x, (C.degL x : ℝ) ≤
            C_max * (2 : ℝ) ^ ((cert_gamma1 + binEnt (1 / (cert_k : ℝ))) *
              ((cert_k * d : ℕ) : ℝ))) ∧
          (∀ y, (C.degR y : ℝ) ≤
            C_max * (2 : ℝ) ^ ((cert_gamma1 + binEnt (1 / (cert_k : ℝ))) *
              ((cert_k * d : ℕ) : ℝ))) := by
  have hent_nn : 0 ≤ binEnt (1 / (cert_k : ℝ)) := by
    unfold binEnt cert_k
    have h1 := Real.logb_nonpos (b := 2) (x := 1 / (20000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    have h2 := Real.logb_nonpos (b := 2) (x := 1 - 1 / (20000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    linarith
  have hM_eq : (2 : ℝ) ^ (cert_gamma1 * (cert_k : ℝ)) =
      6 * ((cert_k + 1 : ℕ) : ℝ) ^ 10 * (2 : ℝ) ^ (cert_gamma0 * (cert_k : ℝ)) := by
    unfold cert_gamma1
    have hk_ne : (cert_k : ℝ) ≠ 0 := by unfold cert_k; norm_num
    have hpoly_pos : (0 : ℝ) < 6 * ((cert_k + 1 : ℕ) : ℝ) ^ 10 := by unfold cert_k; positivity
    rw [add_mul, div_mul_cancel₀ _ hk_ne, Real.rpow_add (by norm_num),
      Real.rpow_logb (by norm_num) (by norm_num) hpoly_pos, mul_comm]
  refine exists_band_grouped_gen cert_k 6800000 7320000
    (by unfold cert_k; omega) (by unfold cert_k; omega) hent_nn (fun S hS_lo hS_hi ↦ ?_)
  have hslo : cert_s_lo ≤ (S : ℝ) / (cert_k : ℝ) := by
    unfold cert_s_lo cert_k
    have : (6800000 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS_lo
    linarith
  have hshi : (S : ℝ) / (cert_k : ℝ) ≤ cert_s_hi := by
    unfold cert_s_hi cert_k
    have : (S : ℝ) ≤ (7320000 : ℝ) := by exact_mod_cast hS_hi
    linarith
  have hfv1_lt : S + Nat.ceil (cert_r1 * (cert_k : ℝ)) < cert_k := by
    have hprod : cert_r1 * (cert_k : ℝ) = ((5600000 : ℕ) : ℝ) := by
      unfold cert_r1 cert_k; norm_num
    rw [hprod, Nat.ceil_natCast]; unfold cert_k; omega
  have hfv2_lt : S + Nat.ceil (cert_r2 * (cert_k : ℝ)) < cert_k := by
    have hprod : cert_r2 * (cert_k : ℝ) = ((6100000 : ℕ) : ℝ) := by
      unfold cert_r2 cert_k; norm_num
    rw [hprod, Nat.ceil_natCast]; unfold cert_k; omega
  exact exists_band_rebalanced_gen cert_k 250000 12000000 8000000 S
    (by unfold cert_k; omega) (by omega) (by unfold cert_k; omega) (by omega)
    (by omega) (by unfold cert_k; omega)
    (by unfold cert_a cert_k; norm_num)
    (by unfold cert_b cert_k; norm_num)
    (by unfold cert_c cert_k; norm_num)
    hslo hshi hfv1_lt hfv2_lt hM_eq

/-! ### Step 2: Slice Circuits for Arbitrary `N ≥ 1` and `K ∈ {0, ..., N}` -/

private theorem ceil_div_spec (a b : ℕ) (hb : 0 < b) :
    a ≤ ((a + b - 1) / b) * b ∧ ((a + b - 1) / b) * b ≤ a + b - 1 := by
  refine ⟨?_, Nat.div_mul_le_self (a + b - 1) b⟩
  have h1 := Nat.div_add_mod (a + b - 1) b
  have h2 := Nat.mod_lt (a + b - 1) hb
  rw [Nat.mul_comm]
  omega

private theorem bound_ceil_block (a b N k : ℕ) (hb : 0 < b) (h4b : k ≤ 4 * b)
    (hround : 2 * k * a ≤ 2 * N * b + N) :
    k * (k * ((a + b - 1) / b)) ≤ (k + 2) * N + k * k := by
  let q := (a + b - 1) / b
  have hqb : q * b ≤ a + b := le_trans (ceil_div_spec a b hb).2 (by omega)
  have h2b_pos : 0 < 2 * b := by omega
  have hkN : k * N ≤ 2 * b * (2 * N) := by
    have := Nat.mul_le_mul_right N h4b
    linarith
  have hmul : 2 * b * (k * (k * q)) ≤ 2 * b * ((k + 2) * N + k * k) := by
    calc
      2 * b * (k * (k * q)) = k * k * (2 * (q * b)) := by ring
      _ ≤ k * k * (2 * (a + b)) := Nat.mul_le_mul_left (k * k) (Nat.mul_le_mul_left 2 hqb)
      _ = k * (2 * k * a) + 2 * b * (k * k) := by ring
      _ ≤ k * (2 * N * b + N) + 2 * b * (k * k) :=
        Nat.add_le_add_right (Nat.mul_le_mul_left k hround) _
      _ = 2 * b * (k * N) + k * N + 2 * b * (k * k) := by ring
      _ ≤ 2 * b * (k * N) + 2 * b * (2 * N) + 2 * b * (k * k) :=
        Nat.add_le_add_right (Nat.add_le_add_left hkN _) _
      _ = 2 * b * ((k + 2) * N + k * k) := by ring
  exact Nat.le_of_mul_le_mul_left hmul h2b_pos

private theorem caseC_padding_bounds (N K : ℕ) (hN1 : 1 ≤ N)
    (hlo : cert_s_lo ≤ (K : ℝ) / (N : ℝ)) (hhi : (K : ℝ) / (N : ℝ) ≤ cert_s_hi) :
    let k := cert_k
    let S := (2 * k * K + N) / (2 * N)
    let d := max ((K + S - 1) / S) ((N - K + (k - S) - 1) / (k - S))
    6800000 ≤ S ∧ S ≤ 7320000 ∧ 1 ≤ d ∧ K ≤ S * d ∧ N - K ≤ (k - S) * d ∧
      ((k * d : ℕ) : ℝ) ≤ (1 + 2 / (k : ℝ)) * (N : ℝ) + (k : ℝ) := by
  intro k S d
  have hk_eq : k = 20000000 := rfl
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hlo_nat : 17 * N ≤ 50 * K := by
    unfold cert_s_lo at hlo
    have h1 : (17 / 50 : ℝ) * (N : ℝ) ≤ (K : ℝ) := (le_div_iff₀ hN_pos).mp hlo
    have h2 : (17 : ℝ) * (N : ℝ) ≤ 50 * (K : ℝ) := by linarith
    exact_mod_cast h2
  have hhi_nat : 500 * K ≤ 183 * N := by
    unfold cert_s_hi at hhi
    have h1 : (K : ℝ) ≤ (183 / 500 : ℝ) * (N : ℝ) := (div_le_iff₀ hN_pos).mp hhi
    have h2 : 500 * (K : ℝ) ≤ (183 : ℝ) * (N : ℝ) := by linarith
    exact_mod_cast h2
  have hK1 : 1 ≤ K := by omega
  have hKN : K ≤ N := by omega
  have hS_lo : 6800000 ≤ S := by
    dsimp only [S]
    rw [Nat.le_div_iff_mul_le (by omega : 0 < 2 * N)]
    rw [hk_eq]
    omega
  have hS_hi : S ≤ 7320000 := by
    have hlt : S < 7320001 := by
      dsimp only [S]
      rw [Nat.div_lt_iff_lt_mul (by omega : 0 < 2 * N)]
      rw [hk_eq]
      omega
    omega
  have hdiv_le : 2 * N * S ≤ 2 * k * K + N := by
    have := Nat.div_mul_le_self (2 * k * K + N) (2 * N)
    change S * (2 * N) ≤ 2 * k * K + N at this
    linarith
  have hround1 : 2 * k * K ≤ 2 * N * S + N := by
    have h1 := Nat.div_add_mod (2 * k * K + N) (2 * N)
    have h2 := Nat.mod_lt (2 * k * K + N) (by omega : 0 < 2 * N)
    change 2 * N * S + (2 * k * K + N) % (2 * N) = 2 * k * K + N at h1
    linarith
  have hround2 : 2 * k * (N - K) ≤ 2 * N * (k - S) + N := by
    have hk_ge_S : S ≤ k := by rw [hk_eq]; omega
    have h1 : 2 * k * (N - K) + 2 * k * K = 2 * k * N := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hKN]
    have h2 : 2 * N * (k - S) + 2 * N * S = 2 * k * N := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hk_ge_S]
      ring
    linarith
  let d₁ := (K + S - 1) / S
  let d₂ := (N - K + (k - S) - 1) / (k - S)
  have hS_pos : 0 < S := by omega
  have hkS_pos : 0 < k - S := by rw [hk_eq]; omega
  have hd1_K : K ≤ S * d₁ := by
    rw [Nat.mul_comm]; exact (ceil_div_spec K S hS_pos).1
  have hd2_NK : N - K ≤ (k - S) * d₂ := by
    rw [Nat.mul_comm]; exact (ceil_div_spec (N - K) (k - S) hkS_pos).1
  have hd_ge1 : 1 ≤ d := by
    rcases Nat.eq_zero_or_pos d₁ with hd0 | hdpos
    · exfalso
      have hK0 : K ≤ S * 0 := hd0 ▸ hd1_K
      rw [Nat.mul_zero] at hK0
      omega
    · exact le_trans hdpos (le_max_left d₁ d₂)
  have hK_Sd : K ≤ S * d := le_trans hd1_K (Nat.mul_le_mul_left S (le_max_left d₁ d₂))
  have hNK_kSd : N - K ≤ (k - S) * d :=
    le_trans hd2_NK (Nat.mul_le_mul_left (k - S) (le_max_right d₁ d₂))
  have hbd1 : k * (k * d₁) ≤ (k + 2) * N + k * k :=
    bound_ceil_block K S N k hS_pos (by rw [hk_eq]; omega) hround1
  have hbd2 : k * (k * d₂) ≤ (k + 2) * N + k * k :=
    bound_ceil_block (N - K) (k - S) N k hkS_pos (by rw [hk_eq]; omega) hround2
  have hkkd : k * (k * d) ≤ (k + 2) * N + k * k := by
    change k * (k * max d₁ d₂) ≤ _
    rcases max_cases d₁ d₂ with ⟨hmax, _⟩ | ⟨hmax, _⟩ <;> rw [hmax]
    · exact hbd1
    · exact hbd2
  have hkkd_r : (k : ℝ) * ((k * d : ℕ) : ℝ) ≤ ((k : ℝ) + 2) * (N : ℝ) + (k : ℝ) * (k : ℝ) := by
    have hcast : ((k * (k * d) : ℕ) : ℝ) ≤ (((k + 2) * N + k * k : ℕ) : ℝ) := by
      exact_mod_cast hkkd
    push_cast at hcast ⊢
    linarith
  have hk_pos_r : (0 : ℝ) < (k : ℝ) := by rw [hk_eq]; norm_num
  have hk_ne_r : (k : ℝ) ≠ 0 := ne_of_gt hk_pos_r
  have hkd_r : ((k * d : ℕ) : ℝ) ≤ (1 + 2 / (k : ℝ)) * (N : ℝ) + (k : ℝ) := by
    rw [← mul_le_mul_iff_right₀ hk_pos_r]
    have hrhs : (k : ℝ) * ((1 + 2 / (k : ℝ)) * (N : ℝ) + (k : ℝ)) =
        ((k : ℝ) + 2) * (N : ℝ) + (k : ℝ) * (k : ℝ) := by
      field_simp
    rwa [hrhs]
  exact ⟨hS_lo, hS_hi, hd_ge1, hK_Sd, hNK_kSd, hkd_r⟩

private theorem exists_slice_circuit_all_K (C_max : ℝ) (hCmax1 : 1 ≤ C_max)
    (hgrouped : ∀ (S d : ℕ), 6800000 ≤ S → S ≤ 7320000 → 1 ≤ d →
      ∃ C : GenCircuit (BinStr (cert_k * d)) (SliceQuery (cert_k * d) (S * d)),
        C.Computes (sliceTarget (cert_k * d) (S * d)) ∧
        (∀ x, (C.degL x : ℝ) ≤
          C_max * (2 : ℝ) ^ ((cert_gamma1 + binEnt (1 / (cert_k : ℝ))) *
            ((cert_k * d : ℕ) : ℝ))) ∧
        (∀ y, (C.degR y : ℝ) ≤
          C_max * (2 : ℝ) ^ ((cert_gamma1 + binEnt (1 / (cert_k : ℝ))) *
            ((cert_k * d : ℕ) : ℝ)))) :
    let C_pad : ℝ :=
      C_max * (2 : ℝ) ^ ((cert_gamma1 + binEnt (1 / (cert_k : ℝ))) * (cert_k : ℝ))
    ∀ (N K : ℕ), 1 ≤ N → K ≤ N →
      ∃ C : GenCircuit (BinStr N) (SliceQuery N K),
        C.Computes (sliceTarget N K) ∧
        (∀ x, (C.degL x : ℝ) ≤
          (2 * ((N + 1 : ℕ) : ℝ) ^ 2 + C_pad) *
            (2 : ℝ) ^ ((29371 / 100000 : ℝ) * (N : ℝ))) ∧
        (∀ y, (C.degR y : ℝ) ≤
          (2 * ((N + 1 : ℕ) : ℝ) ^ 2 + C_pad) *
            (2 : ℝ) ^ ((29371 / 100000 : ℝ) * (N : ℝ))) := by
  intro C_pad N K hN1 hKN
  have hCpad_pos : 0 < C_pad := by
    dsimp only [C_pad]
    have : 0 < C_max := lt_of_lt_of_le zero_lt_one hCmax1
    positivity
  have hpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((29371 / 100000 : ℝ) * (N : ℝ)) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  have h1_le_bound :
      (1 : ℝ) ≤ (2 * ((N + 1 : ℕ) : ℝ) ^ 2 + C_pad) *
        (2 : ℝ) ^ ((29371 / 100000 : ℝ) * (N : ℝ)) := by
    have hN1_sq : (1 : ℝ) ≤ 2 * ((N + 1 : ℕ) : ℝ) ^ 2 + C_pad := by
      have := one_le_nat_add_one_sq N
      linarith
    calc (1 : ℝ) = 1 * 1 := by ring
    _ ≤ (2 * ((N + 1 : ℕ) : ℝ) ^ 2 + C_pad) *
          (2 : ℝ) ^ ((29371 / 100000 : ℝ) * (N : ℝ)) :=
      mul_le_mul hN1_sq hpow_ge1 zero_le_one (by positivity)
  rcases eq_or_lt_of_le (Nat.zero_le K) with rfl | hK_pos
  · let C₀ : GenCircuit (BinStr N) (SliceQuery N 0) :=
      { Mid := Unit
        fintypeMid := inferInstance
        L := fun _ _ ↦ 1
        R := fun _ _ ↦ 1 }
    refine ⟨C₀, ?_, ?_, ?_⟩
    · intro x y
      simp only [C₀, GenCircuit.eval, Fintype.sum_unique, mul_one, sliceTarget,
        partialMatchKron_eq_ite]
      have hall : ∀ i : Fin N, y.1 i = qStar ∨ (x i).val = (y.1 i).val := by
        intro i
        left
        have hemp : specPos y.1 = ∅ := Finset.card_eq_zero.mp y.2
        by_contra hne
        have hmem : i ∈ specPos y.1 := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
        rw [hemp] at hmem
        exact Finset.notMem_empty i hmem
      exact (ite_eq_left_iff.mpr (fun h ↦ absurd hall h)).symm
    · intro x
      have h1 : C₀.degL x ≤ 1 := (Finset.card_filter_le _ _).trans_eq rfl
      exact le_trans (by exact_mod_cast h1) h1_le_bound
    · intro y
      have h1 : C₀.degR y ≤ 1 := (Finset.card_filter_le _ _).trans_eq rfl
      exact le_trans (by exact_mod_cast h1) h1_le_bound
  rcases eq_or_lt_of_le hKN with rfl | hK_lt_N
  · classical
    let yToStr (y : SliceQuery K K) : BinStr K :=
      fun i ↦ ⟨(y.1 i).val % 2, Nat.mod_lt _ (by decide)⟩
    let CN : GenCircuit (BinStr K) (SliceQuery K K) :=
      { Mid := BinStr K
        fintypeMid := inferInstance
        L := fun x m ↦ if x = m then 1 else 0
        R := fun m y ↦ if m = yToStr y then 1 else 0 }
    refine ⟨CN, ?_, ?_, ?_⟩
    · intro x y
      unfold GenCircuit.eval
      dsimp only [CN]
      rw [Finset.sum_eq_single x]
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), one_mul]
        rw [sliceTarget, partialMatchKron_eq_ite]
        have huniv : specPos y.1 = Finset.univ :=
          Finset.eq_univ_of_card (specPos y.1) (y.2.trans (Fintype.card_fin K).symm)
        have hnot_star : ∀ i : Fin K, y.1 i ≠ qStar := by
          intro i
          have : i ∈ specPos y.1 := by rw [huniv]; exact Finset.mem_univ i
          exact (Finset.mem_filter.mp this).2
        have hval_eq : ∀ i : Fin K, (yToStr y i).val = (y.1 i).val := by
          intro i
          dsimp only [yToStr]
          have hlt2 : (y.1 i).val < 2 := by
            have hns := hnot_star i
            have := (y.1 i).isLt
            have hne2 : (y.1 i).val ≠ 2 := fun h2 ↦ hns (Fin.ext h2)
            omega
          exact Nat.mod_eq_of_lt hlt2
        by_cases hxy : x = yToStr y
        · have hall : ∀ i : Fin K, y.1 i = qStar ∨ (x i).val = (y.1 i).val := by
            intro i; right; rw [hxy, hval_eq i]
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hxy h),
            ite_eq_left_iff.mpr (fun h ↦ absurd hall h)]
        · have hnall : ¬ ∀ i : Fin K, y.1 i = qStar ∨ (x i).val = (y.1 i).val := by
            intro hall
            apply hxy
            funext i
            apply Fin.ext
            rw [hval_eq i]
            exact (hall i).resolve_left (hnot_star i)
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hxy),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hnall)]
      · intro m _ hne
        have hxm : x ≠ m := Ne.symm hne
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hxm), zero_mul]
      · intro hmem; exact absurd (Finset.mem_univ x) hmem
    · intro x
      have hsub : Finset.univ.filter (fun m : BinStr K ↦ CN.L x m ≠ 0) ⊆ {x} := by
        intro m hm
        have hne := (Finset.mem_filter.mp hm).2
        dsimp only [CN] at hne
        by_cases hxm : x = m
        · exact Finset.mem_singleton.mpr hxm.symm
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hxm)] at hne
          exact absurd rfl hne
      have h1 : CN.degL x ≤ 1 :=
        le_trans (Finset.card_le_card hsub) (le_of_eq (Finset.card_singleton x))
      exact le_trans (by exact_mod_cast h1) h1_le_bound
    · intro y
      have hsub : Finset.univ.filter (fun m : BinStr K ↦ CN.R m y ≠ 0) ⊆ {yToStr y} := by
        intro m hm
        have hne := (Finset.mem_filter.mp hm).2
        dsimp only [CN] at hne
        by_cases hmy : m = yToStr y
        · exact Finset.mem_singleton.mpr hmy
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmy)] at hne
          exact absurd rfl hne
      have h1 : CN.degR y ≤ 1 :=
        le_trans (Finset.card_le_card hsub) (le_of_eq (Finset.card_singleton _))
      exact le_trans (by exact_mod_cast h1) h1_le_bound
  let s : ℝ := (K : ℝ) / (N : ℝ)
  by_cases hband : cert_s_lo ≤ s ∧ s ≤ cert_s_hi
  · obtain ⟨hS_lo, hS_hi, hd1, hK_Sd, hNK_kSd, hkd_r⟩ :=
      caseC_padding_bounds N K hN1 hband.1 hband.2
    let S := (2 * cert_k * K + N) / (2 * N)
    let d := max ((K + S - 1) / S) ((N - K + (cert_k - S) - 1) / (cert_k - S))
    obtain ⟨Cg, hCg_comp, hCg_L, hCg_R⟩ := hgrouped S d hS_lo hS_hi hd1
    have hNK_sub : N - K ≤ cert_k * d - S * d := by
      rw [← Nat.sub_mul]
      exact hNK_kSd
    have hSd_kd : S * d ≤ cert_k * d := Nat.mul_le_mul_right d (by unfold cert_k; omega)
    obtain ⟨C', hC'_comp, hC'_L, hC'_R⟩ :=
      slice_padding_restrict hKN hK_Sd hNK_sub hSd_kd Cg hCg_comp
    have hCg_bound :
        C_max * (2 : ℝ) ^ ((cert_gamma1 + binEnt (1 / (cert_k : ℝ))) * ((cert_k * d : ℕ) : ℝ)) ≤
          (2 * ((N + 1 : ℕ) : ℝ) ^ 2 + C_pad) *
            (2 : ℝ) ^ ((29371 / 100000 : ℝ) * (N : ℝ)) := by
      have hg_pos : 0 ≤ cert_gamma1 + binEnt (1 / (cert_k : ℝ)) := by
        have hg1 : 0 ≤ cert_gamma1 := by
          unfold cert_gamma1 cert_gamma0 cert_k
          have hlog : 0 ≤ Real.logb 2 (6 * ((20000000 + 1 : ℕ) : ℝ) ^ 10) :=
            Real.logb_nonneg (by norm_num) (by norm_num)
          positivity
        have hent : 0 ≤ binEnt (1 / (cert_k : ℝ)) := by
          unfold binEnt cert_k
          have h1 := Real.logb_nonpos (b := 2) (x := 1 / (20000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
          have h2 := Real.logb_nonpos (b := 2) (x := 1 - 1 / (20000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
          linarith
        linarith
      have hover := le_of_lt cert_final_overhead
      have hexp1 :
          (cert_gamma1 + binEnt (1 / (cert_k : ℝ))) * ((cert_k * d : ℕ) : ℝ) ≤
            (cert_gamma1 + binEnt (1 / (cert_k : ℝ))) * (cert_k : ℝ) +
              (29371 / 100000 : ℝ) * (N : ℝ) := by
        have hstep1 := mul_le_mul_of_nonneg_left hkd_r hg_pos
        have hstep2 :
            (cert_gamma1 + binEnt (1 / (cert_k : ℝ))) * (1 + 2 / (cert_k : ℝ)) * (N : ℝ) ≤
              (29371 / 100000 : ℝ) * (N : ℝ) :=
          mul_le_mul_of_nonneg_right hover (Nat.cast_nonneg N)
        linarith
      calc
        C_max * (2 : ℝ) ^ ((cert_gamma1 + binEnt (1 / (cert_k : ℝ))) * ((cert_k * d : ℕ) : ℝ))
            ≤ C_max * (2 : ℝ) ^ ((cert_gamma1 + binEnt (1 / (cert_k : ℝ))) * (cert_k : ℝ) +
                (29371 / 100000 : ℝ) * (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp1)
            (by linarith)
        _ = C_pad * (2 : ℝ) ^ ((29371 / 100000 : ℝ) * (N : ℝ)) := by
          dsimp only [C_pad]
          rw [Real.rpow_add (by norm_num), ← mul_assoc]
        _ ≤ (2 * ((N + 1 : ℕ) : ℝ) ^ 2 + C_pad) *
              (2 : ℝ) ^ ((29371 / 100000 : ℝ) * (N : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have : (0 : ℝ) ≤ 2 * ((N + 1 : ℕ) : ℝ) ^ 2 := by positivity
          linarith
    refine ⟨C', hC'_comp, ?_, ?_⟩
    · intro x
      obtain ⟨x', hx'⟩ := hC'_L x
      rw [hx']
      exact le_trans (hCg_L x') hCg_bound
    · intro y
      obtain ⟨y', hy'⟩ := hC'_R y
      rw [hy']
      exact le_trans (hCg_R y') hCg_bound
  · have hout : s < cert_s_lo ∨ cert_s_hi < s := by
      by_cases h1 : cert_s_lo ≤ s
      · exact Or.inr (not_le.mp (fun h2 ↦ hband ⟨h1, h2⟩))
      · exact Or.inl (not_le.mp h1)
    let fv0 := fvSliceCircuit N K cert_r0 hN1 hK_pos (by omega) (by unfold cert_r0; norm_num)
    have hg0_le : cert_gamma0 ≤ (29371 / 100000 : ℝ) := by unfold cert_gamma0; norm_num
    have hr0_le : cert_r0 ≤ (29371 / 100000 : ℝ) := by unfold cert_r0; norm_num
    refine ⟨fv0.1, fv0.2.1, ?_, ?_⟩
    · intro x
      by_cases hge : K + Nat.ceil (cert_r0 * (N : ℝ)) ≥ N
      · exact le_trans (by exact_mod_cast fv0.2.2.2.1 hge x) h1_le_bound
      · have hlt : K + Nat.ceil (cert_r0 * (N : ℝ)) < N := not_le.mp hge
        have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
        have hs0 : 0 < s := by
          dsimp only [s]
          have : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
          positivity
        have hs1 : s < 1 - cert_r0 := by
          have hlt_r : (K : ℝ) + (Nat.ceil (cert_r0 * (N : ℝ)) : ℝ) < (N : ℝ) := by
            exact_mod_cast hlt
          have hceil := Nat.le_ceil (cert_r0 * (N : ℝ))
          have hsum_lt : (K : ℝ) < (1 - cert_r0) * (N : ℝ) := by linarith
          dsimp only [s]
          exact (div_lt_iff₀ hN_pos).mpr hsum_lt
        have hlam_lt := le_of_lt (cert_outside_band hs0 hs1 hout)
        have hlam_29371 : fvLambda s cert_r0 ≤ (29371 / 100000 : ℝ) := le_trans hlam_lt hg0_le
        calc
          (fv0.1.degL x : ℝ)
              ≤ ((N + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (fvLambda s cert_r0 * (N : ℝ)) :=
            fv0.2.2.2.2 hlt x
          _ ≤ (2 * ((N + 1 : ℕ) : ℝ) ^ 2 + C_pad) *
                (2 : ℝ) ^ ((29371 / 100000 : ℝ) * (N : ℝ)) := by
            refine mul_le_mul ?_
              (Real.rpow_le_rpow_of_exponent_le (by norm_num)
                (mul_le_mul_of_nonneg_right hlam_29371 (Nat.cast_nonneg N)))
              (by positivity) (by positivity)
            have : (0 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ^ 2 := by positivity
            linarith
    · intro y
      calc
        (fv0.1.degR y : ℝ) ≤ 2 * (2 : ℝ) ^ (cert_r0 * (N : ℝ)) := fv0.2.2.1 y
        _ ≤ (2 * ((N + 1 : ℕ) : ℝ) ^ 2 + C_pad) *
              (2 : ℝ) ^ ((29371 / 100000 : ℝ) * (N : ℝ)) := by
          refine mul_le_mul ?_
            (Real.rpow_le_rpow_of_exponent_le (by norm_num)
              (mul_le_mul_of_nonneg_right hr0_le (Nat.cast_nonneg N)))
            (by positivity) (by positivity)
          have := one_le_nat_add_one_sq N
          linarith

/-! ### Step 3: Concatenation Across Slices & Affirmative Resolution of Question 12.28 -/

private theorem mul_16_le_pow_16 (t : ℕ) (ht : 1 ≤ t) : 16 * t ≤ 16 ^ t := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le ht
  clear ht
  induction u with
  | zero => decide
  | succ u ih =>
    have h1 : 16 * (1 + (u + 1)) ≤ 16 * (16 * (1 + u)) := by omega
    have h2 : 16 * (16 * (1 + u)) ≤ 16 * 16 ^ (1 + u) := Nat.mul_le_mul_left 16 ih
    have h3 : 16 * 16 ^ (1 + u) = 16 ^ (1 + (u + 1)) := by
      have heq : 1 + (u + 1) = (1 + u) + 1 := by omega
      rw [heq, pow_succ, Nat.mul_comm]
    omega

private theorem pow_four_16_le_two_pow (t : ℕ) (ht : 1 ≤ t) :
    (16 * t) ^ 4 ≤ 2 ^ (16 * t) := by
  calc
    (16 * t) ^ 4 ≤ (16 ^ t) ^ 4 := Nat.pow_le_pow_left (mul_16_le_pow_16 t ht) 4
    _ = (2 ^ 4) ^ (t * 4) := by rw [← pow_mul]; rfl
    _ = 2 ^ (16 * t) := by
      rw [← pow_mul]
      congr 1
      ring

private theorem exists_full_circuit_all_N :
    ∃ B_poly : ℕ, 1 ≤ B_poly ∧
      ∀ N : ℕ, 1 ≤ N →
        ∃ C : ExactZCircuit N,
          (C.maxDeg : ℝ) ≤
            (B_poly : ℝ) * ((N + 1 : ℕ) : ℝ) ^ 3 *
              (2 : ℝ) ^ ((29371 / 100000 : ℝ) * (N : ℝ)) := by
  classical
  obtain ⟨C_max, hCmax1, hgrouped⟩ := exists_band_grouped_circuits
  let hslice := exists_slice_circuit_all_K C_max hCmax1 hgrouped
  let C_pad : ℝ :=
    C_max * (2 : ℝ) ^ ((cert_gamma1 + binEnt (1 / (cert_k : ℝ))) * (cert_k : ℝ))
  let B_poly : ℕ := Nat.ceil C_pad + 4
  have hB1 : 1 ≤ B_poly := by dsimp only [B_poly]; omega
  refine ⟨B_poly, hB1, ?_⟩
  intro N hN1
  have hex_K : ∀ K_idx : Fin (N + 1),
      ∃ C : GenCircuit (BinStr N) (SliceQuery N K_idx.val),
        C.Computes (sliceTarget N K_idx.val) ∧
        (∀ x, (C.degL x : ℝ) ≤
          (2 * ((N + 1 : ℕ) : ℝ) ^ 2 + C_pad) *
            (2 : ℝ) ^ ((29371 / 100000 : ℝ) * (N : ℝ))) ∧
        (∀ y, (C.degR y : ℝ) ≤
          (2 * ((N + 1 : ℕ) : ℝ) ^ 2 + C_pad) *
            (2 : ℝ) ^ ((29371 / 100000 : ℝ) * (N : ℝ))) :=
    fun K_idx ↦ hslice N K_idx.val hN1 (by have := K_idx.isLt; omega)
  let CK (K_idx : Fin (N + 1)) := Classical.choose (hex_K K_idx)
  have hCK_comp : ∀ K_idx, (CK K_idx).Computes (sliceTarget N K_idx.val) :=
    fun K_idx ↦ (Classical.choose_spec (hex_K K_idx)).1
  have hCK_L : ∀ K_idx x, ((CK K_idx).degL x : ℝ) ≤
      (2 * ((N + 1 : ℕ) : ℝ) ^ 2 + C_pad) * (2 : ℝ) ^ ((29371 / 100000 : ℝ) * (N : ℝ)) :=
    fun K_idx ↦ (Classical.choose_spec (hex_K K_idx)).2.1
  have hCK_R : ∀ K_idx y, ((CK K_idx).degR y : ℝ) ≤
      (2 * ((N + 1 : ℕ) : ℝ) ^ 2 + C_pad) * (2 : ℝ) ^ ((29371 / 100000 : ℝ) * (N : ℝ)) :=
    fun K_idx ↦ (Classical.choose_spec (hex_K K_idx)).2.2
  let extK (K_idx : Fin (N + 1)) : GenCircuit (BinStr N) (Query N) :=
    { Mid := (CK K_idx).Mid
      fintypeMid := (CK K_idx).fintypeMid
      L := (CK K_idx).L
      R := fun m y ↦ if h : (specPos y).card = K_idx.val then (CK K_idx).R m ⟨y, h⟩ else 0 }
  let C_full := sigmaGenCircuit extK
  have hfull_comp : C_full.Computes (fun x y ↦ partialMatchKron N x y) := by
    intro x y
    rw [sigmaGenCircuit_eval]
    have hy_le : (specPos y).card ≤ N :=
      (Finset.card_le_univ (specPos y)).trans_eq (Fintype.card_fin N)
    let K₀ : Fin (N + 1) := ⟨(specPos y).card, Nat.lt_succ_of_le hy_le⟩
    rw [Finset.sum_eq_single K₀]
    · unfold GenCircuit.eval
      dsimp only [extK]
      have hK₀ : (specPos y).card = K₀.val := rfl
      simp only [hK₀, ↓reduceDIte]
      exact hCK_comp K₀ x ⟨y, hK₀⟩
    · intro K_idx _ hne
      unfold GenCircuit.eval
      dsimp only [extK]
      have hneq : (specPos y).card ≠ K_idx.val := fun heq ↦ hne (Fin.ext heq.symm)
      simp only [hneq, ↓reduceDIte, mul_zero, Finset.sum_const_zero]
    · intro hmem; exact absurd (Finset.mem_univ K₀) hmem
  let D_real : ℝ :=
    (B_poly : ℝ) * ((N + 1 : ℕ) : ℝ) ^ 3 * (2 : ℝ) ^ ((29371 / 100000 : ℝ) * (N : ℝ))
  have hD_ge :
      ((N + 1 : ℕ) : ℝ) *
          ((2 * ((N + 1 : ℕ) : ℝ) ^ 2 + C_pad) *
            (2 : ℝ) ^ ((29371 / 100000 : ℝ) * (N : ℝ))) ≤ D_real := by
    dsimp only [D_real]
    have hCpad_le : C_pad ≤ ((Nat.ceil C_pad : ℕ) : ℝ) := Nat.le_ceil C_pad
    have hN1_ge1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ^ 2 := one_le_nat_add_one_sq N
    have hCpad_mul : C_pad ≤ ((Nat.ceil C_pad : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ) ^ 2 := by
      calc C_pad ≤ ((Nat.ceil C_pad : ℕ) : ℝ) * 1 := by linarith
      _ ≤ ((Nat.ceil C_pad : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hN1_ge1 (Nat.cast_nonneg _)
    have hpre : 2 * ((N + 1 : ℕ) : ℝ) ^ 2 + C_pad ≤ (B_poly : ℝ) * ((N + 1 : ℕ) : ℝ) ^ 2 := by
      have hB_cast : (B_poly : ℝ) = ((Nat.ceil C_pad : ℕ) : ℝ) + 4 := by
        dsimp only [B_poly]; push_cast; ring
      rw [hB_cast]
      linarith
    have h1 :
        ((N + 1 : ℕ) : ℝ) * (2 * ((N + 1 : ℕ) : ℝ) ^ 2 + C_pad) ≤
          (B_poly : ℝ) * ((N + 1 : ℕ) : ℝ) ^ 3 := by
      have := mul_le_mul_of_nonneg_left hpre (Nat.cast_nonneg (N + 1))
      linarith [show ((N + 1 : ℕ) : ℝ) * ((B_poly : ℝ) * ((N + 1 : ℕ) : ℝ) ^ 2) =
        (B_poly : ℝ) * ((N + 1 : ℕ) : ℝ) ^ 3 by ring]
    have h2 :
        ((N + 1 : ℕ) : ℝ) *
            ((2 * ((N + 1 : ℕ) : ℝ) ^ 2 + C_pad) *
              (2 : ℝ) ^ ((29371 / 100000 : ℝ) * (N : ℝ))) =
          (((N + 1 : ℕ) : ℝ) * (2 * ((N + 1 : ℕ) : ℝ) ^ 2 + C_pad)) *
            (2 : ℝ) ^ ((29371 / 100000 : ℝ) * (N : ℝ)) := by ring
    rw [h2]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hD_nn : 0 ≤ D_real := by dsimp only [D_real]; positivity
  let D_nat : ℕ := Nat.floor D_real
  have hDnat_le : (D_nat : ℝ) ≤ D_real := Nat.floor_le hD_nn
  have hL_nat : ∀ x : BinStr N, C_full.degL x ≤ D_nat := by
    intro x
    refine Nat.le_floor ?_
    have h1 : (C_full.degL x : ℝ) ≤ ∑ K_idx : Fin (N + 1), ((CK K_idx).degL x : ℝ) := by
      exact_mod_cast sigmaGenCircuit_degL_le extK x
    refine le_trans h1 (le_trans ?_ hD_ge)
    calc
      (∑ K_idx : Fin (N + 1), ((CK K_idx).degL x : ℝ))
          ≤ ∑ _K_idx : Fin (N + 1),
              ((2 * ((N + 1 : ℕ) : ℝ) ^ 2 + C_pad) *
                (2 : ℝ) ^ ((29371 / 100000 : ℝ) * (N : ℝ))) :=
        Finset.sum_le_sum fun K_idx _ ↦ hCK_L K_idx x
      _ = ((N + 1 : ℕ) : ℝ) *
            ((2 * ((N + 1 : ℕ) : ℝ) ^ 2 + C_pad) *
              (2 : ℝ) ^ ((29371 / 100000 : ℝ) * (N : ℝ))) := by simp
  have hR_nat : ∀ y : Query N, C_full.degR y ≤ D_nat := by
    intro y
    refine Nat.le_floor ?_
    have h1 : (C_full.degR y : ℝ) ≤ ∑ K_idx : Fin (N + 1), ((extK K_idx).degR y : ℝ) := by
      exact_mod_cast sigmaGenCircuit_degR_le extK y
    have hextR : ∀ K_idx : Fin (N + 1),
        ((extK K_idx).degR y : ℝ) ≤
          (2 * ((N + 1 : ℕ) : ℝ) ^ 2 + C_pad) *
            (2 : ℝ) ^ ((29371 / 100000 : ℝ) * (N : ℝ)) := by
      intro K_idx
      by_cases h : (specPos y).card = K_idx.val
      · have heq : (extK K_idx).degR y = (CK K_idx).degR ⟨y, h⟩ := by
          unfold GenCircuit.degR
          dsimp only [extK]
          simp only [h, ↓reduceDIte]
        rw [heq]
        exact hCK_R K_idx ⟨y, h⟩
      · have h0 : (extK K_idx).degR y = 0 := by
          unfold GenCircuit.degR
          dsimp only [extK]
          simp only [h, ↓reduceDIte, ne_self_iff_false, Finset.filter_false, Finset.card_empty]
        rw [h0, Nat.cast_zero]
        have : 0 ≤ C_pad := by
          dsimp only [C_pad]
          have : 0 ≤ C_max := by linarith
          positivity
        positivity
    refine le_trans h1 (le_trans ?_ hD_ge)
    calc
      (∑ K_idx : Fin (N + 1), ((extK K_idx).degR y : ℝ))
          ≤ ∑ _K_idx : Fin (N + 1),
              ((2 * ((N + 1 : ℕ) : ℝ) ^ 2 + C_pad) *
                (2 : ℝ) ^ ((29371 / 100000 : ℝ) * (N : ℝ))) :=
        Finset.sum_le_sum fun K_idx _ ↦ hextR K_idx
      _ = ((N + 1 : ℕ) : ℝ) *
            ((2 * ((N + 1 : ℕ) : ℝ) ^ 2 + C_pad) *
              (2 : ℝ) ^ ((29371 / 100000 : ℝ) * (N : ℝ))) := by simp
  refine ⟨C_full.toExactZCircuit hfull_comp, ?_⟩
  have hmax : (C_full.toExactZCircuit hfull_comp).maxDeg ≤ D_nat :=
    GenCircuit.toExactZCircuit_maxDeg_le C_full hfull_comp D_nat hL_nat hR_nat
  exact le_trans (by exact_mod_cast hmax) hDnat_le

private theorem question1228_holds : Question1228 := by
  obtain ⟨B_poly, hB1, hfull⟩ := exists_full_circuit_all_N
  let t : ℕ := B_poly * (25001 ^ 3)
  have ht1 : 1 ≤ t := by
    dsimp only [t]
    exact Nat.mul_pos hB1 (by decide)
  let m : ℕ := 16 * t
  let N : ℕ := 25000 * m
  have hN1 : 1 ≤ N := by dsimp only [N, m]; omega
  obtain ⟨C, hC_deg⟩ := hfull N hN1
  have hpoly_le_pow :
      (B_poly : ℝ) * ((N + 1 : ℕ) : ℝ) ^ 3 ≤ (2 : ℝ) ^ ((4 / 100000 : ℝ) * (N : ℝ)) := by
    have hN1_le : N + 1 ≤ 25001 * m := by dsimp only [N, m]; omega
    have hnat_ineq : B_poly * (N + 1) ^ 3 ≤ 2 ^ m := by
      calc
        B_poly * (N + 1) ^ 3 ≤ B_poly * (25001 * m) ^ 3 :=
          Nat.mul_le_mul_left B_poly (Nat.pow_le_pow_left hN1_le 3)
        _ = t * m ^ 3 := by dsimp only [t]; ring
        _ ≤ m * m ^ 3 := Nat.mul_le_mul_right (m ^ 3) (by dsimp only [m]; omega)
        _ = (16 * t) ^ 4 := by dsimp only [m]; ring
        _ ≤ 2 ^ (16 * t) := pow_four_16_le_two_pow t ht1
    have hreal_ineq : ((B_poly * (N + 1) ^ 3 : ℕ) : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by
      exact_mod_cast hnat_ineq
    have hexp_eq : (4 / 100000 : ℝ) * (N : ℝ) = (m : ℝ) := by
      dsimp only [N]
      push_cast
      ring
    rw [hexp_eq, Real.rpow_natCast]
    simpa using hreal_ineq
  have hC_bound : (C.maxDeg : ℝ) ≤ (2 : ℝ) ^ ((29375 / 100000 : ℝ) * (N : ℝ)) := by
    calc
      (C.maxDeg : ℝ)
          ≤ (B_poly : ℝ) * ((N + 1 : ℕ) : ℝ) ^ 3 *
              (2 : ℝ) ^ ((29371 / 100000 : ℝ) * (N : ℝ)) := hC_deg
      _ ≤ (2 : ℝ) ^ ((4 / 100000 : ℝ) * (N : ℝ)) *
            (2 : ℝ) ^ ((29371 / 100000 : ℝ) * (N : ℝ)) :=
        mul_le_mul_of_nonneg_right hpoly_le_pow (by positivity)
      _ = (2 : ℝ) ^ ((29375 / 100000 : ℝ) * (N : ℝ)) := by
        rw [← Real.rpow_add (by norm_num)]
        congr 1
        ring
  have hmin_le : (minExactZDeg N : ℝ) ≤ (2 : ℝ) ^ ((29375 / 100000 : ℝ) * (N : ℝ)) := by
    have hnat : minExactZDeg N ≤ C.maxDeg := Nat.sInf_le ⟨C, rfl⟩
    exact le_trans (by exact_mod_cast hnat) hC_bound
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
  have hroot_le : (minExactZDeg N : ℝ) ^ (N : ℝ)⁻¹ ≤ (2 : ℝ) ^ (29375 / 100000 : ℝ) := by
    have hpow := Real.rpow_le_rpow (Nat.cast_nonneg _) hmin_le (le_of_lt (inv_pos.mpr hN_pos))
    have hrhs :
        ((2 : ℝ) ^ ((29375 / 100000 : ℝ) * (N : ℝ))) ^ (N : ℝ)⁻¹ =
          (2 : ℝ) ^ (29375 / 100000 : ℝ) := by
      rw [← Real.rpow_mul (by norm_num), mul_assoc, mul_inv_cancel₀ hN_ne, mul_one]
    rwa [hrhs] at hpow
  let S_set := (fun n : ℕ ↦ (minExactZDeg n : ℝ) ^ (n : ℝ)⁻¹) '' Set.Ici 1
  have hbdd : BddBelow S_set := ⟨0, by rintro _ ⟨n, _, rfl⟩; positivity⟩
  have hne_set : S_set.Nonempty := Set.nonempty_Ici.image _
  have hdelta_nn : 0 ≤ deltaExactZ := by
    unfold deltaExactZ
    exact le_csInf hne_set (by rintro _ ⟨n, _, rfl⟩; positivity)
  have hdelta_le : deltaExactZ ≤ (2 : ℝ) ^ (29375 / 100000 : ℝ) := by
    unfold deltaExactZ
    exact le_trans (csInf_le hbdd ⟨N, Set.mem_Ici.mpr hN1, rfl⟩) hroot_le
  unfold Question1228 gammaDeltaExactZ
  have hgfv : (2938 / 10000 : ℝ) < gammaFV := cert_gamma_lo_lt_gammaFV
  rcases eq_or_lt_of_le hdelta_nn with h0 | hpos
  · rw [← h0, Real.logb_zero]
    linarith
  · have hlog_le := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos hdelta_le
    rw [Real.logb_rpow (by norm_num) (by norm_num)] at hlog_le
    linarith

def answer : Bool := true

theorem main_target :
    if answer then Question1228 else ¬ Question1228 := by
  change Question1228
  exact question1228_holds

end Ye2612

end
