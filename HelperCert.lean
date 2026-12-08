module
public import Defs
public import HelperPrelim

@[expose] public section

namespace Ye2612

/-! ### Degree-9 `atanh` Rational Bounds for `Real.log` and `Real.logb 2` -/

noncomputable def atanhPoly (x : ℝ) : ℝ :=
  2 * (x + x ^ 3 / 3 + x ^ 5 / 5 + x ^ 7 / 7)

private theorem hasDerivAt_atanhPoly (x : ℝ) :
    HasDerivAt atanhPoly (2 * (1 + x ^ 2 + x ^ 4 + x ^ 6)) x := by
  unfold atanhPoly
  have h1 : HasDerivAt (fun t : ℝ ↦ t) 1 x := hasDerivAt_id x
  have h3 : HasDerivAt (fun t : ℝ ↦ t ^ 3 / 3) ((3 : ℝ) * x ^ (3 - 1) / 3) x :=
    (hasDerivAt_pow 3 x).div_const 3
  have h5 : HasDerivAt (fun t : ℝ ↦ t ^ 5 / 5) ((5 : ℝ) * x ^ (5 - 1) / 5) x :=
    (hasDerivAt_pow 5 x).div_const 5
  have h7 : HasDerivAt (fun t : ℝ ↦ t ^ 7 / 7) ((7 : ℝ) * x ^ (7 - 1) / 7) x :=
    (hasDerivAt_pow 7 x).div_const 7
  have hsum := (((h1.fun_add h3).fun_add h5).fun_add h7).const_mul (2 : ℝ)
  exact hsum.congr_deriv (by ring)

private theorem hasDerivAt_log_one_add_sub_one_sub {x : ℝ} (hx : |x| < 1) :
    HasDerivAt (fun t : ℝ ↦ Real.log (1 + t) - Real.log (1 - t)) (2 / (1 - x ^ 2)) x := by
  have hlt := abs_lt.mp hx
  have h1p : (0 : ℝ) < 1 + x := by linarith
  have h1m : (0 : ℝ) < 1 - x := by linarith
  have hin_p : HasDerivAt (fun t : ℝ ↦ 1 + t) (0 + 1) x :=
    (hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_id x)
  have hin_m : HasDerivAt (fun t : ℝ ↦ 1 - t) (0 - 1) x :=
    (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)
  have hdp_raw : HasDerivAt (Real.log ∘ fun t : ℝ ↦ 1 + t) ((1 + x)⁻¹ * (0 + 1)) x :=
    HasDerivAt.comp x (Real.hasDerivAt_log (ne_of_gt h1p)) hin_p
  have hdm_raw : HasDerivAt (Real.log ∘ fun t : ℝ ↦ 1 - t) ((1 - x)⁻¹ * (0 - 1)) x :=
    HasDerivAt.comp x (Real.hasDerivAt_log (ne_of_gt h1m)) hin_m
  have hd := hdp_raw.fun_sub hdm_raw
  refine hd.congr_deriv ?_
  have hne_p : 1 + x ≠ 0 := ne_of_gt h1p
  have hne_m : 1 - x ≠ 0 := ne_of_gt h1m
  have hne_sq : 1 - x ^ 2 ≠ 0 := by nlinarith
  field_simp
  ring

private theorem atanh_bounds_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    atanhPoly x ≤ Real.log ((1 + x) / (1 - x)) ∧
      Real.log ((1 + x) / (1 - x)) ≤ atanhPoly x + (8 / 27 : ℝ) * x ^ 9 := by
  have h1p : 0 < 1 + x := by linarith
  have h1m : 0 < 1 - x := by linarith
  rw [Real.log_div (ne_of_gt h1p) (ne_of_gt h1m)]
  constructor
  · have hmono : MonotoneOn
        (fun t : ℝ ↦ (Real.log (1 + t) - Real.log (1 - t)) - atanhPoly t)
        (Set.Icc 0 (1 / 2)) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 (1 / 2)) ?_
        (f' := fun t ↦ 2 / (1 - t ^ 2) - 2 * (1 + t ^ 2 + t ^ 4 + t ^ 6)) ?_ ?_
      · intro t ht
        rw [Set.mem_Icc] at ht
        have habs : |t| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
        exact ((hasDerivAt_log_one_add_sub_one_sub habs).fun_sub
          (hasDerivAt_atanhPoly t)).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Icc, Set.mem_Ioo] at ht
        have habs : |t| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
        exact ((hasDerivAt_log_one_add_sub_one_sub habs).fun_sub
          (hasDerivAt_atanhPoly t)).hasDerivWithinAt
      · intro t ht
        rw [interior_Icc, Set.mem_Ioo] at ht
        have hsq : 0 < 1 - t ^ 2 := by nlinarith
        have hid : 2 / (1 - t ^ 2) - 2 * (1 + t ^ 2 + t ^ 4 + t ^ 6) =
            2 * t ^ 8 / (1 - t ^ 2) := by
          field_simp
          ring
        rw [hid]
        positivity
    have h0 := hmono ⟨le_refl 0, by norm_num⟩ ⟨hx0, hx1⟩ hx0
    simp only [add_zero, Real.log_one, sub_zero, atanhPoly, zero_pow (by norm_num : 3 ≠ 0),
      zero_pow (by norm_num : 5 ≠ 0), zero_pow (by norm_num : 7 ≠ 0), zero_div, mul_zero] at h0
    unfold atanhPoly
    linarith
  · have hmono : MonotoneOn
        (fun t : ℝ ↦ atanhPoly t + (8 / 27 : ℝ) * t ^ 9 - (Real.log (1 + t) - Real.log (1 - t)))
        (Set.Icc 0 (1 / 2)) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 (1 / 2)) ?_
        (f' := fun t ↦ 2 * (1 + t ^ 2 + t ^ 4 + t ^ 6) + (8 / 3 : ℝ) * t ^ 8 - 2 / (1 - t ^ 2))
        ?_ ?_
      · intro t ht
        rw [Set.mem_Icc] at ht
        have habs : |t| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
        have hd9 : HasDerivAt (fun u : ℝ ↦ (8 / 27 : ℝ) * u ^ 9) ((8 / 3 : ℝ) * t ^ 8) t := by
          exact ((hasDerivAt_pow 9 t).const_mul (8 / 27 : ℝ)).congr_deriv (by ring)
        exact (((hasDerivAt_atanhPoly t).fun_add hd9).fun_sub
          (hasDerivAt_log_one_add_sub_one_sub habs)).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Icc, Set.mem_Ioo] at ht
        have habs : |t| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
        have hd9 : HasDerivAt (fun u : ℝ ↦ (8 / 27 : ℝ) * u ^ 9) ((8 / 3 : ℝ) * t ^ 8) t := by
          exact ((hasDerivAt_pow 9 t).const_mul (8 / 27 : ℝ)).congr_deriv (by ring)
        exact (((hasDerivAt_atanhPoly t).fun_add hd9).fun_sub
          (hasDerivAt_log_one_add_sub_one_sub habs)).hasDerivWithinAt
      · intro t ht
        rw [interior_Icc, Set.mem_Ioo] at ht
        have hsq : 0 < 1 - t ^ 2 := by nlinarith
        have h14 : 0 ≤ 1 - 4 * t ^ 2 := by nlinarith
        have hid : 2 * (1 + t ^ 2 + t ^ 4 + t ^ 6) + (8 / 3 : ℝ) * t ^ 8 - 2 / (1 - t ^ 2) =
            2 * t ^ 8 * (1 - 4 * t ^ 2) / (3 * (1 - t ^ 2)) := by
          field_simp
          ring
        rw [hid]
        positivity
    have h0 := hmono ⟨le_refl 0, by norm_num⟩ ⟨hx0, hx1⟩ hx0
    simp only [add_zero, Real.log_one, sub_zero, atanhPoly, zero_pow (by norm_num : 3 ≠ 0),
      zero_pow (by norm_num : 5 ≠ 0), zero_pow (by norm_num : 7 ≠ 0),
      zero_pow (by norm_num : 9 ≠ 0), zero_div, mul_zero] at h0
    unfold atanhPoly
    linarith

private theorem atanh_bounds {x ax : ℝ} (hax : ax = |x|) (hle : ax ≤ 1 / 2) :
    atanhPoly x - (8 / 27 : ℝ) * ax ^ 9 ≤ Real.log ((1 + x) / (1 - x)) ∧
      Real.log ((1 + x) / (1 - x)) ≤ atanhPoly x + (8 / 27 : ℝ) * ax ^ 9 := by
  subst hax
  rcases le_or_gt 0 x with hx0 | hxneg
  · rw [abs_of_nonneg hx0] at hle ⊢
    have ⟨hlo, hhi⟩ := atanh_bounds_nonneg hx0 hle
    have herr : 0 ≤ (8 / 27 : ℝ) * x ^ 9 := by positivity
    exact ⟨by linarith, hhi⟩
  · have hnx0 : 0 ≤ -x := by linarith
    have hnx1 : -x ≤ 1 / 2 := by rwa [abs_of_neg hxneg] at hle
    rw [abs_of_neg hxneg]
    have ⟨hlo, hhi⟩ := atanh_bounds_nonneg hnx0 hnx1
    have hpoly : atanhPoly (-x) = -atanhPoly x := by unfold atanhPoly; ring
    have hlog : Real.log ((1 + -x) / (1 - -x)) = -Real.log ((1 + x) / (1 - x)) := by
      have h1p : 0 < 1 + x := by linarith
      have h1m : 0 < 1 - x := by linarith
      have heq1 : (1 + -x) / (1 - -x) = ((1 + x) / (1 - x))⁻¹ := by
        rw [inv_div]; ring_nf
      rw [heq1, Real.log_inv]
    rw [hpoly, hlog] at hlo hhi
    have herr : 0 ≤ (8 / 27 : ℝ) * (-x) ^ 9 := by positivity
    exact ⟨by linarith, by linarith⟩

private theorem log_two_bounds :
    (6931467 / 10000000 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ (6931475 / 10000000 : ℝ) := by
  have h1 := atanh_bounds (x := 1 / 7) (ax := 1 / 7) (by norm_num) (by norm_num)
  have h2 := atanh_bounds (x := 1 / 5) (ax := 1 / 5) (by norm_num) (by norm_num)
  have hr1 : ((1 : ℝ) + 1 / 7) / (1 - 1 / 7) = 4 / 3 := by norm_num
  have hr2 : ((1 : ℝ) + 1 / 5) / (1 - 1 / 5) = 3 / 2 := by norm_num
  rw [hr1] at h1
  rw [hr2] at h2
  have hlog2 : Real.log 2 = Real.log (4 / 3) + Real.log (3 / 2) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [hlog2]
  unfold atanhPoly at h1 h2
  constructor <;> linarith

private theorem logb2_bounds_of_decomp (q : ℝ) (m : ℤ) (x ax lo hi : ℝ)
    (hax : ax = |x|)
    (hle : ax ≤ 1 / 2)
    (hq : q = (2 : ℝ) ^ m * ((1 + x) / (1 - x)))
    (hlo1 : (lo - (m : ℝ)) * (6931467 / 10000000 : ℝ) ≤ atanhPoly x - (8 / 27 : ℝ) * ax ^ 9)
    (hlo2 : (lo - (m : ℝ)) * (6931475 / 10000000 : ℝ) ≤ atanhPoly x - (8 / 27 : ℝ) * ax ^ 9)
    (hhi1 : atanhPoly x + (8 / 27 : ℝ) * ax ^ 9 ≤ (hi - (m : ℝ)) * (6931467 / 10000000 : ℝ))
    (hhi2 : atanhPoly x + (8 / 27 : ℝ) * ax ^ 9 ≤ (hi - (m : ℝ)) * (6931475 / 10000000 : ℝ)) :
    lo ≤ Real.logb 2 q ∧ Real.logb 2 q ≤ hi := by
  obtain ⟨hln_lo, hln_hi⟩ := atanh_bounds hax hle
  obtain ⟨hl2_lo, hl2_hi⟩ := log_two_bounds
  have hl2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hx_lt : |x| < 1 := by linarith
  have hx_bd := abs_lt.mp hx_lt
  have hu_pos : 0 < (1 + x) / (1 - x) := div_pos (by linarith) (by linarith)
  have h2m_pos : 0 < (2 : ℝ) ^ m := by positivity
  have hlogb_eq : Real.logb 2 q = (m : ℝ) + Real.log ((1 + x) / (1 - x)) / Real.log 2 := by
    rw [hq, Real.logb, Real.log_mul (ne_of_gt h2m_pos) (ne_of_gt hu_pos), Real.log_zpow]
    field_simp
  rw [hlogb_eq]
  constructor
  · have hmul : (lo - (m : ℝ)) * Real.log 2 ≤ Real.log ((1 + x) / (1 - x)) := by
      rcases le_or_gt 0 (lo - (m : ℝ)) with hpos | hneg
      · have : (lo - (m : ℝ)) * Real.log 2 ≤ (lo - (m : ℝ)) * (6931475 / 10000000 : ℝ) :=
          mul_le_mul_of_nonneg_left hl2_hi hpos
        linarith
      · have : (lo - (m : ℝ)) * Real.log 2 ≤ (lo - (m : ℝ)) * (6931467 / 10000000 : ℝ) :=
          mul_le_mul_of_nonpos_left hl2_lo (le_of_lt hneg)
        linarith
    have hdiv : lo - (m : ℝ) ≤ Real.log ((1 + x) / (1 - x)) / Real.log 2 :=
      (le_div_iff₀ hl2_pos).mpr hmul
    linarith
  · have hmul : Real.log ((1 + x) / (1 - x)) ≤ (hi - (m : ℝ)) * Real.log 2 := by
      rcases le_or_gt 0 (hi - (m : ℝ)) with hpos | hneg
      · have : (hi - (m : ℝ)) * (6931467 / 10000000 : ℝ) ≤ (hi - (m : ℝ)) * Real.log 2 :=
          mul_le_mul_of_nonneg_left hl2_lo hpos
        linarith
      · have : (hi - (m : ℝ)) * (6931475 / 10000000 : ℝ) ≤ (hi - (m : ℝ)) * Real.log 2 :=
          mul_le_mul_of_nonpos_left hl2_hi (le_of_lt hneg)
        linarith
    have hdiv : Real.log ((1 + x) / (1 - x)) / Real.log 2 ≤ hi - (m : ℝ) :=
      (div_le_iff₀ hl2_pos).mpr hmul
    linarith

/-! ### Verified `logb 2` Intervals on All 29 Certificate Arguments -/

private theorem logb2_1_40 :
    (-10643857 / 2000000 : ℝ) ≤ Real.logb 2 (1 / 40 : ℝ) ∧
      Real.logb 2 (1 / 40 : ℝ) ≤ (-26609639 / 5000000 : ℝ) :=
  logb2_bounds_of_decomp (1 / 40) (-5) (-1 / 9) (1 / 9) (-10643857 / 2000000) (-26609639 / 5000000)
    (by norm_num) (by norm_num) (by norm_num)
    (by unfold atanhPoly; norm_num) (by unfold atanhPoly; norm_num)
    (by unfold atanhPoly; norm_num) (by unfold atanhPoly; norm_num)

private theorem logb2_2_35 :
    (-41292833 / 10000000 : ℝ) ≤ Real.logb 2 (2 / 35 : ℝ) ∧
      Real.logb 2 (2 / 35 : ℝ) ≤ (-10323207 / 2500000 : ℝ) :=
  logb2_bounds_of_decomp (2 / 35) (-4) (-3 / 67) (3 / 67) (-41292833 / 10000000) (-10323207 / 2500000)
    (by norm_num) (by norm_num) (by norm_num)
    (by unfold atanhPoly; norm_num) (by unfold atanhPoly; norm_num)
    (by unfold atanhPoly; norm_num) (by unfold atanhPoly; norm_num)

private theorem logb2_5_34 :
    (-553107 / 200000 : ℝ) ≤ Real.logb 2 (5 / 34 : ℝ) ∧
      Real.logb 2 (5 / 34 : ℝ) ≤ (-1728459 / 625000 : ℝ) :=
  logb2_bounds_of_decomp (5 / 34) (-3) (3 / 37) (3 / 37) (-553107 / 200000) (-1728459 / 625000)
    (by norm_num) (by norm_num) (by norm_num)
    (by unfold atanhPoly; norm_num) (by unfold atanhPoly; norm_num)
    (by unfold atanhPoly; norm_num) (by unfold atanhPoly; norm_num)

private theorem logb2_259_1000 :
    (-9744881 / 5000000 : ℝ) ≤ Real.logb 2 (259 / 1000 : ℝ) ∧
      Real.logb 2 (259 / 1000 : ℝ) ≤ (-9744879 / 5000000 : ℝ) :=
  logb2_bounds_of_decomp (259 / 1000) (-2) (9 / 509) (9 / 509) (-9744881 / 5000000) (-9744879 / 5000000)
    (by norm_num) (by norm_num) (by norm_num)
    (by unfold atanhPoly; norm_num) (by unfold atanhPoly; norm_num)
    (by unfold atanhPoly; norm_num) (by unfold atanhPoly; norm_num)

private theorem logb2_7_25 :
    (-3673003 / 2000000 : ℝ) ≤ Real.logb 2 (7 / 25 : ℝ) ∧
      Real.logb 2 (7 / 25 : ℝ) ≤ (-1836501 / 1000000 : ℝ) :=
  logb2_bounds_of_decomp (7 / 25) (-2) (3 / 53) (3 / 53) (-3673003 / 2000000) (-1836501 / 1000000)
    (by norm_num) (by norm_num) (by norm_num)
    (by unfold atanhPoly; norm_num) (by unfold atanhPoly; norm_num)
    (by unfold atanhPoly; norm_num) (by unfold atanhPoly; norm_num)

private theorem logb2_57_200 :
    (-565927 / 312500 : ℝ) ≤ Real.logb 2 (57 / 200 : ℝ) ∧
      Real.logb 2 (57 / 200 : ℝ) ≤ (-18109659 / 10000000 : ℝ) :=
  logb2_bounds_of_decomp (57 / 200) (-2) (7 / 107) (7 / 107) (-565927 / 312500) (-18109659 / 10000000)
    (by norm_num) (by norm_num) (by norm_num)
    (by unfold atanhPoly; norm_num) (by unfold atanhPoly; norm_num)
    (by unfold atanhPoly; norm_num) (by unfold atanhPoly; norm_num)

private theorem logb2_5873_20000 :
    (-17678307 / 10000000 : ℝ) ≤ Real.logb 2 (5873 / 20000 : ℝ) ∧
      Real.logb 2 (5873 / 20000 : ℝ) ≤ (-17678301 / 10000000 : ℝ) :=
  logb2_bounds_of_decomp (5873 / 20000) (-2) (873 / 10873) (873 / 10873) (-17678307 / 10000000) (-17678301 / 10000000)
    (by norm_num) (by norm_num) (by norm_num)
    (by unfold atanhPoly; norm_num) (by unfold atanhPoly; norm_num)
    (by unfold atanhPoly; norm_num) (by unfold atanhPoly; norm_num)

private theorem logb2_1469_5000 :
    (-883547 / 500000 : ℝ) ≤ Real.logb 2 (1469 / 5000 : ℝ) ∧
      Real.logb 2 (1469 / 5000 : ℝ) ≤ (-8835467 / 5000000 : ℝ) :=
  logb2_bounds_of_decomp (1469 / 5000) (-2) (219 / 2719) (219 / 2719) (-883547 / 500000) (-8835467 / 5000000)
    (by norm_num) (by norm_num) (by norm_num)
    (by unfold atanhPoly; norm_num) (by unfold atanhPoly; norm_num)
    (by unfold atanhPoly; norm_num) (by unfold atanhPoly; norm_num)

private theorem logb2_61_200 :
    (-17131191 / 10000000 : ℝ) ≤ Real.logb 2 (61 / 200 : ℝ) ∧
      Real.logb 2 (61 / 200 : ℝ) ≤ (-3426237 / 2000000 : ℝ) :=
  logb2_bounds_of_decomp (61 / 200) (-2) (11 / 111) (11 / 111) (-17131191 / 10000000) (-3426237 / 2000000)
    (by norm_num) (by norm_num) (by norm_num)
    (by unfold atanhPoly; norm_num) (by unfold atanhPoly; norm_num)
    (by unfold atanhPoly; norm_num) (by unfold atanhPoly; norm_num)

private theorem logb2_63_200 :
    (-8332883 / 5000000 : ℝ) ≤ Real.logb 2 (63 / 200 : ℝ) ∧
      Real.logb 2 (63 / 200 : ℝ) ≤ (-16665759 / 10000000 : ℝ) :=
  logb2_bounds_of_decomp (63 / 200) (-2) (13 / 113) (13 / 113) (-8332883 / 5000000) (-16665759 / 10000000)
    (by norm_num) (by norm_num) (by norm_num)
    (by unfold atanhPoly; norm_num) (by unfold atanhPoly; norm_num)
    (by unfold atanhPoly; norm_num) (by unfold atanhPoly; norm_num)

private theorem logb2_13_40 :
    (-16214887 / 10000000 : ℝ) ≤ Real.logb 2 (13 / 40 : ℝ) ∧
      Real.logb 2 (13 / 40 : ℝ) ≤ (-101343 / 62500 : ℝ) :=
  logb2_bounds_of_decomp (13 / 40) (-2) (3 / 23) (3 / 23) (-16214887 / 10000000) (-101343 / 62500)
    (by norm_num) (by norm_num) (by norm_num)
    (by unfold atanhPoly; norm_num) (by unfold atanhPoly; norm_num)
    (by unfold atanhPoly; norm_num) (by unfold atanhPoly; norm_num)

private theorem logb2_17_50 :
    (-15563939 / 10000000 : ℝ) ≤ Real.logb 2 (17 / 50 : ℝ) ∧
      Real.logb 2 (17 / 50 : ℝ) ≤ (-15563927 / 10000000 : ℝ) :=
  logb2_bounds_of_decomp (17 / 50) (-1) (-4 / 21) (4 / 21) (-15563939 / 10000000) (-15563927 / 10000000)
    (by norm_num) (by norm_num) (by norm_num)
    (by unfold atanhPoly; norm_num) (by unfold atanhPoly; norm_num)
    (by unfold atanhPoly; norm_num) (by unfold atanhPoly; norm_num)

private theorem logb2_341_1000 :
    (-15521569 / 10000000 : ℝ) ≤ Real.logb 2 (341 / 1000 : ℝ) ∧
      Real.logb 2 (341 / 1000 : ℝ) ≤ (-15521557 / 10000000 : ℝ) :=
  logb2_bounds_of_decomp (341 / 1000) (-1) (-159 / 841) (159 / 841) (-15521569 / 10000000) (-15521557 / 10000000)
    (by norm_num) (by norm_num) (by norm_num)
    (by unfold atanhPoly; norm_num) (by unfold atanhPoly; norm_num)
    (by unfold atanhPoly; norm_num) (by unfold atanhPoly; norm_num)

private theorem logb2_9_26 :
    (-15305153 / 10000000 : ℝ) ≤ Real.logb 2 (9 / 26 : ℝ) ∧
      Real.logb 2 (9 / 26 : ℝ) ≤ (-7652571 / 5000000 : ℝ) :=
  logb2_bounds_of_decomp (9 / 26) (-1) (-2 / 11) (2 / 11) (-15305153 / 10000000) (-7652571 / 5000000)
    (by norm_num) (by norm_num) (by norm_num)
    (by unfold atanhPoly; norm_num) (by unfold atanhPoly; norm_num)
    (by unfold atanhPoly; norm_num) (by unfold atanhPoly; norm_num)

private theorem logb2_183_500 :
    (-14500849 / 10000000 : ℝ) ≤ Real.logb 2 (183 / 500 : ℝ) ∧
      Real.logb 2 (183 / 500 : ℝ) ≤ (-14500841 / 10000000 : ℝ) :=
  logb2_bounds_of_decomp (183 / 500) (-1) (-67 / 433) (67 / 433) (-14500849 / 10000000) (-14500841 / 10000000)
    (by norm_num) (by norm_num) (by norm_num)
    (by unfold atanhPoly; norm_num) (by unfold atanhPoly; norm_num)
    (by unfold atanhPoly; norm_num) (by unfold atanhPoly; norm_num)

private theorem logb2_3_8 :
    (-14150379 / 10000000 : ℝ) ≤ Real.logb 2 (3 / 8 : ℝ) ∧
      Real.logb 2 (3 / 8 : ℝ) ≤ (-14150371 / 10000000 : ℝ) :=
  logb2_bounds_of_decomp (3 / 8) (-1) (-1 / 7) (1 / 7) (-14150379 / 10000000) (-14150371 / 10000000)
    (by norm_num) (by norm_num) (by norm_num)
    (by unfold atanhPoly; norm_num) (by unfold atanhPoly; norm_num)
    (by unfold atanhPoly; norm_num) (by unfold atanhPoly; norm_num)

private theorem logb2_2_5 :
    (-2643857 / 2000000 : ℝ) ≤ Real.logb 2 (2 / 5 : ℝ) ∧
      Real.logb 2 (2 / 5 : ℝ) ≤ (-6609639 / 5000000 : ℝ) :=
  logb2_bounds_of_decomp (2 / 5) (-1) (-1 / 9) (1 / 9) (-2643857 / 2000000) (-6609639 / 5000000)
    (by norm_num) (by norm_num) (by norm_num)
    (by unfold atanhPoly; norm_num) (by unfold atanhPoly; norm_num)
    (by unfold atanhPoly; norm_num) (by unfold atanhPoly; norm_num)

private theorem logb2_3_5 :
    (-7369659 / 10000000 : ℝ) ≤ Real.logb 2 (3 / 5 : ℝ) ∧
      Real.logb 2 (3 / 5 : ℝ) ≤ (-7369653 / 10000000 : ℝ) :=
  logb2_bounds_of_decomp (3 / 5) (-1) (1 / 11) (1 / 11) (-7369659 / 10000000) (-7369653 / 10000000)
    (by norm_num) (by norm_num) (by norm_num)
    (by unfold atanhPoly; norm_num) (by unfold atanhPoly; norm_num)
    (by unfold atanhPoly; norm_num) (by unfold atanhPoly; norm_num)

private theorem logb2_12673_20000 :
    (-3291211 / 5000000 : ℝ) ≤ Real.logb 2 (12673 / 20000 : ℝ) ∧
      Real.logb 2 (12673 / 20000 : ℝ) ≤ (-1316483 / 2000000 : ℝ) :=
  logb2_bounds_of_decomp (12673 / 20000) (-1) (2673 / 22673) (2673 / 22673) (-3291211 / 5000000) (-1316483 / 2000000)
    (by norm_num) (by norm_num) (by norm_num)
    (by unfold atanhPoly; norm_num) (by unfold atanhPoly; norm_num)
    (by unfold atanhPoly; norm_num) (by unfold atanhPoly; norm_num)

private theorem logb2_317_500 :
    (-821807 / 1250000 : ℝ) ≤ Real.logb 2 (317 / 500 : ℝ) ∧
      Real.logb 2 (317 / 500 : ℝ) ≤ (-6574449 / 10000000 : ℝ) :=
  logb2_bounds_of_decomp (317 / 500) (-1) (67 / 567) (67 / 567) (-821807 / 1250000) (-6574449 / 10000000)
    (by norm_num) (by norm_num) (by norm_num)
    (by unfold atanhPoly; norm_num) (by unfold atanhPoly; norm_num)
    (by unfold atanhPoly; norm_num) (by unfold atanhPoly; norm_num)

private theorem logb2_17_26 :
    (-1532443 / 2500000 : ℝ) ≤ Real.logb 2 (17 / 26 : ℝ) ∧
      Real.logb 2 (17 / 26 : ℝ) ≤ (-1225953 / 2000000 : ℝ) :=
  logb2_bounds_of_decomp (17 / 26) (-1) (2 / 15) (2 / 15) (-1532443 / 2500000) (-1225953 / 2000000)
    (by norm_num) (by norm_num) (by norm_num)
    (by unfold atanhPoly; norm_num) (by unfold atanhPoly; norm_num)
    (by unfold atanhPoly; norm_num) (by unfold atanhPoly; norm_num)

private theorem logb2_13193_20000 :
    (-6002277 / 10000000 : ℝ) ≤ Real.logb 2 (13193 / 20000 : ℝ) ∧
      Real.logb 2 (13193 / 20000 : ℝ) ≤ (-6002269 / 10000000 : ℝ) :=
  logb2_bounds_of_decomp (13193 / 20000) (-1) (3193 / 23193) (3193 / 23193) (-6002277 / 10000000) (-6002269 / 10000000)
    (by norm_num) (by norm_num) (by norm_num)
    (by unfold atanhPoly; norm_num) (by unfold atanhPoly; norm_num)
    (by unfold atanhPoly; norm_num) (by unfold atanhPoly; norm_num)

private theorem logb2_33_50 :
    (-46833 / 78125 : ℝ) ≤ Real.logb 2 (33 / 50 : ℝ) ∧
      Real.logb 2 (33 / 50 : ℝ) ≤ (-749327 / 1250000 : ℝ) :=
  logb2_bounds_of_decomp (33 / 50) (-1) (4 / 29) (4 / 29) (-46833 / 78125) (-749327 / 1250000)
    (by norm_num) (by norm_num) (by norm_num)
    (by unfold atanhPoly; norm_num) (by unfold atanhPoly; norm_num)
    (by unfold atanhPoly; norm_num) (by unfold atanhPoly; norm_num)

private theorem logb2_27_40 :
    (-1417603 / 2500000 : ℝ) ≤ Real.logb 2 (27 / 40 : ℝ) ∧
      Real.logb 2 (27 / 40 : ℝ) ≤ (-5670399 / 10000000 : ℝ) :=
  logb2_bounds_of_decomp (27 / 40) 0 (-13 / 67) (13 / 67) (-1417603 / 2500000) (-5670399 / 10000000)
    (by norm_num) (by norm_num) (by norm_num)
    (by unfold atanhPoly; norm_num) (by unfold atanhPoly; norm_num)
    (by unfold atanhPoly; norm_num) (by unfold atanhPoly; norm_num)

private theorem logb2_29_34 :
    (-1147411 / 5000000 : ℝ) ≤ Real.logb 2 (29 / 34 : ℝ) ∧
      Real.logb 2 (29 / 34 : ℝ) ≤ (-71713 / 312500 : ℝ) :=
  logb2_bounds_of_decomp (29 / 34) 0 (-5 / 63) (5 / 63) (-1147411 / 5000000) (-71713 / 312500)
    (by norm_num) (by norm_num) (by norm_num)
    (by unfold atanhPoly; norm_num) (by unfold atanhPoly; norm_num)
    (by unfold atanhPoly; norm_num) (by unfold atanhPoly; norm_num)

private theorem logb2_33_35 :
    (-848891 / 10000000 : ℝ) ≤ Real.logb 2 (33 / 35 : ℝ) ∧
      Real.logb 2 (33 / 35 : ℝ) ≤ (-848887 / 10000000 : ℝ) :=
  logb2_bounds_of_decomp (33 / 35) 0 (-1 / 34) (1 / 34) (-848891 / 10000000) (-848887 / 10000000)
    (by norm_num) (by norm_num) (by norm_num)
    (by unfold atanhPoly; norm_num) (by unfold atanhPoly; norm_num)
    (by unfold atanhPoly; norm_num) (by unfold atanhPoly; norm_num)

private theorem logb2_32_25 :
    (712287 / 2000000 : ℝ) ≤ Real.logb 2 (32 / 25 : ℝ) ∧
      Real.logb 2 (32 / 25 : ℝ) ≤ (1780721 / 5000000 : ℝ) :=
  logb2_bounds_of_decomp (32 / 25) 0 (7 / 57) (7 / 57) (712287 / 2000000) (1780721 / 5000000)
    (by norm_num) (by norm_num) (by norm_num)
    (by unfold atanhPoly; norm_num) (by unfold atanhPoly; norm_num)
    (by unfold atanhPoly; norm_num) (by unfold atanhPoly; norm_num)

private theorem logb2_6469_5000 :
    (3716143 / 10000000 : ℝ) ≤ Real.logb 2 (6469 / 5000 : ℝ) ∧
      Real.logb 2 (6469 / 5000 : ℝ) ≤ (74323 / 200000 : ℝ) :=
  logb2_bounds_of_decomp (6469 / 5000) 0 (1469 / 11469) (1469 / 11469) (3716143 / 10000000) (74323 / 200000)
    (by norm_num) (by norm_num) (by norm_num)
    (by unfold atanhPoly; norm_num) (by unfold atanhPoly; norm_num)
    (by unfold atanhPoly; norm_num) (by unfold atanhPoly; norm_num)

private theorem logb2_261_200 :
    (768099 / 2000000 : ℝ) ≤ Real.logb 2 (261 / 200 : ℝ) ∧
      Real.logb 2 (261 / 200 : ℝ) ≤ (1920251 / 5000000 : ℝ) :=
  logb2_bounds_of_decomp (261 / 200) 0 (61 / 461) (61 / 461) (768099 / 2000000) (1920251 / 5000000)
    (by norm_num) (by norm_num) (by norm_num)
    (by unfold atanhPoly; norm_num) (by unfold atanhPoly; norm_num)
    (by unfold atanhPoly; norm_num) (by unfold atanhPoly; norm_num)

/-! ### Explicit Rational Certificate Parameters (`PROOF.md` Section 6) -/

noncomputable def cert_a : ℝ := 1 / 80
noncomputable def cert_b : ℝ := 3 / 5
noncomputable def cert_c : ℝ := 2 / 5
noncomputable def cert_p1 : ℝ := 2 / 35
noncomputable def cert_p2 : ℝ := 27 / 40
noncomputable def cert_p3 : ℝ := 29 / 34
noncomputable def cert_p4 : ℝ := 9 / 26

noncomputable def cert_s_lo : ℝ := 17 / 50
noncomputable def cert_s_hi : ℝ := 183 / 500
noncomputable def cert_r0 : ℝ := 5873 / 20000
noncomputable def cert_r1 : ℝ := 7 / 25
noncomputable def cert_r2 : ℝ := 61 / 200
noncomputable def cert_t2 : ℝ := 57 / 125
noncomputable def cert_t3 : ℝ := 12 / 25

noncomputable def cert_gamma0 : ℝ := 29366 / 100000
noncomputable def cert_gamma_lo : ℝ := 2938 / 10000
def cert_k : ℕ := 20000000

noncomputable def cert_gamma1 : ℝ :=
  cert_gamma0 + Real.logb 2 (6 * ((cert_k + 1 : ℕ) : ℝ) ^ 10) / (cert_k : ℝ)

noncomputable def tcKappa (a c s : ℝ) : ℝ :=
  binEnt c - hc s (2 * a) - hc (1 - s) (c - 2 * a)

noncomputable def gibbsL (a c p1 p2 s mu th : ℝ) : ℝ :=
  tcKappa a c s
    - mu * Real.logb 2 p1
    - (c - mu) * Real.logb 2 (1 - p1)
    - th * Real.logb 2 p2
    - (2 * mu - th) * Real.logb 2 (1 - p2)
    - 4 * mu

noncomputable def gibbsR (a b p3 p4 s mu th : ℝ) : ℝ :=
  (b - s + 2 * a)
    - (mu - a) * Real.logb 2 p3
    - (2 * a - mu) * Real.logb 2 (1 - p3)
    - (th - mu) * Real.logb 2 p4
    - (2 * mu - th) * Real.logb 2 (1 - p4)

noncomputable def gibbsVal (s tau mu th : ℝ) : ℝ :=
  tau * gibbsL cert_a cert_c cert_p1 cert_p2 s mu th +
    (1 - tau) * gibbsR cert_a cert_b cert_p3 cert_p4 s mu th

/-! ### Lemma 6(1): Lower Bound on `gammaFV` -/

theorem fvPsi_cert_gamma_lo_lt_one : fvPsi cert_gamma_lo < 1 := by
  unfold fvPsi cert_gamma_lo
  have h1 : (1 : ℝ) + 2938 / 10000 = 6469 / 5000 := by norm_num
  have h2 : (2938 / 10000 : ℝ) = 1469 / 5000 := by norm_num
  rw [h1, h2]
  have b1 := logb2_6469_5000.2
  have b2 := logb2_1469_5000.1
  linarith

theorem cert_gamma_lo_lt_gammaFV : cert_gamma_lo < gammaFV :=
  lt_gammaFV_of_fvPsi_lt_one (by unfold cert_gamma_lo; norm_num) fvPsi_cert_gamma_lo_lt_one

/-! ### Lemma 6(2): Outside Danger Band `[s_-, s_+]` -/

private theorem fvLambda_s_lo_lt : fvLambda cert_s_lo cert_r0 < cert_gamma0 := by
  rw [fvLambda_eq]
  unfold cert_s_lo cert_r0 cert_gamma0
  have h1 : (1 : ℝ) - 17 / 50 = 33 / 50 := by norm_num
  have h2 : (17 / 50 : ℝ) + 5873 / 20000 = 12673 / 20000 := by norm_num
  rw [h1, h2]
  have b1 := logb2_33_50.1
  have b2 := logb2_12673_20000.1
  have b3 := logb2_5873_20000.2
  linarith

private theorem fvLambda_s_hi_lt : fvLambda cert_s_hi cert_r0 < cert_gamma0 := by
  rw [fvLambda_eq]
  unfold cert_s_hi cert_r0 cert_gamma0
  have h1 : (1 : ℝ) - 183 / 500 = 317 / 500 := by norm_num
  have h2 : (183 / 500 : ℝ) + 5873 / 20000 = 13193 / 20000 := by norm_num
  rw [h1, h2]
  have b1 := logb2_317_500.1
  have b2 := logb2_13193_20000.1
  have b3 := logb2_5873_20000.2
  linarith

theorem cert_outside_band {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1 - cert_r0)
    (hout : s < cert_s_lo ∨ cert_s_hi < s) :
    fvLambda s cert_r0 < cert_gamma0 := by
  have hr0_pos : 0 < cert_r0 := by unfold cert_r0; norm_num
  have hr0_lt1 : cert_r0 < 1 := by unfold cert_r0; norm_num
  rcases hout with hlt | hgt
  · have hslo_mem : cert_s_lo ∈ Set.Ioc 0 ((1 - cert_r0) / 2) := by
      unfold cert_s_lo cert_r0; constructor <;> norm_num
    have hs_mem : s ∈ Set.Ioc 0 ((1 - cert_r0) / 2) :=
      ⟨hs0, le_trans (le_of_lt hlt) hslo_mem.2⟩
    exact lt_trans (fvLambda_strictMonoOn_left hr0_pos hr0_lt1 hs_mem hslo_mem hlt) fvLambda_s_lo_lt
  · have hshi_mem : cert_s_hi ∈ Set.Ico ((1 - cert_r0) / 2) (1 - cert_r0) := by
      unfold cert_s_hi cert_r0; constructor <;> norm_num
    have hs_mem : s ∈ Set.Ico ((1 - cert_r0) / 2) (1 - cert_r0) :=
      ⟨le_trans hshi_mem.1 (le_of_lt hgt), hs1⟩
    exact lt_trans (fvLambda_strictAntiOn_right hr0_pos hr0_lt1 hshi_mem hs_mem hgt) fvLambda_s_hi_lt

/-! ### Lemma 6(3) & 6(4): Inside Band for `τ ∈ [0, t₂]` and `τ ∈ [t₃, 1]` -/

theorem cert_fv_r1 {tau : ℝ} (ht0 : 0 ≤ tau) (ht1 : tau ≤ cert_t2) :
    tau * (1 + cert_r1 - fvPsi cert_r1) + (1 - tau) * cert_r1 < cert_gamma0 := by
  have hpsi_lo : (24252099 / 25000000 : ℝ) ≤ fvPsi cert_r1 := by
    unfold fvPsi cert_r1
    have h1 : (1 : ℝ) + 7 / 25 = 32 / 25 := by norm_num
    rw [h1]
    have b1 := logb2_32_25.1
    have b2 := logb2_7_25.2
    linarith
  dsimp only [cert_r1, cert_t2, cert_gamma0] at hpsi_lo ht0 ht1 ⊢
  nlinarith

theorem cert_fv_r2 {tau : ℝ} (ht0 : cert_t3 ≤ tau) (_ht1 : tau ≤ 1) :
    tau * (1 + cert_r2 - fvPsi cert_r2) + (1 - tau) * cert_r2 < cert_gamma0 := by
  have hpsi_lo : (102368574 / 100000000 : ℝ) ≤ fvPsi cert_r2 := by
    unfold fvPsi cert_r2
    have h1 : (1 : ℝ) + 61 / 200 = 261 / 200 := by norm_num
    rw [h1]
    have b1 := logb2_261_200.1
    have b2 := logb2_61_200.2
    linarith
  dsimp only [cert_r2, cert_t3, cert_gamma0] at hpsi_lo ht0 _ht1 ⊢
  nlinarith

/-! ### Lemma 6(5): Inside Band for `τ ∈ [t₂, t₃]` via Two-Cover Gibbs Function -/

private theorem tcKappa_s_lo_le : tcKappa cert_a cert_c cert_s_lo ≤ (190987 / 1000000 : ℝ) := by
  unfold tcKappa binEnt hc cert_a cert_c cert_s_lo
  have h1 : (1 : ℝ) - 2 / 5 = 3 / 5 := by norm_num
  have h2 : (2 : ℝ) * (1 / 80) = 1 / 40 := by norm_num
  have h4 : (1 : ℝ) - 17 / 50 = 33 / 50 := by norm_num
  have h6 : (1 : ℝ) - 17 / 50 - (2 / 5 - 2 * (1 / 80)) = 57 / 200 := by norm_num
  rw [h6, h1, h2, h4]
  have h5' : (2 / 5 : ℝ) - 1 / 40 = 3 / 8 := by norm_num
  have h3' : (17 / 50 : ℝ) - 1 / 40 = 63 / 200 := by norm_num
  rw [h5', h3']
  have bc1 := logb2_2_5.1
  have bc2 := logb2_3_5.1
  have bs := logb2_17_50.1
  have b2a := logb2_1_40.2
  have bs2a := logb2_63_200.2
  have b1s := logb2_33_50.1
  have bc2a := logb2_3_8.2
  have b1sc := logb2_57_200.2
  linarith

private theorem tcKappa_s_hi_le : tcKappa cert_a cert_c cert_s_hi ≤ (220746 / 1000000 : ℝ) := by
  unfold tcKappa binEnt hc cert_a cert_c cert_s_hi
  have h1 : (1 : ℝ) - 2 / 5 = 3 / 5 := by norm_num
  have h2 : (2 : ℝ) * (1 / 80) = 1 / 40 := by norm_num
  have h4 : (1 : ℝ) - 183 / 500 = 317 / 500 := by norm_num
  have h6 : (1 : ℝ) - 183 / 500 - (2 / 5 - 2 * (1 / 80)) = 259 / 1000 := by norm_num
  rw [h6, h1, h2, h4]
  have h5' : (2 / 5 : ℝ) - 1 / 40 = 3 / 8 := by norm_num
  have h3' : (183 / 500 : ℝ) - 1 / 40 = 341 / 1000 := by norm_num
  rw [h5', h3']
  have bc1 := logb2_2_5.1
  have bc2 := logb2_3_5.1
  have bs := logb2_183_500.1
  have b2a := logb2_1_40.2
  have bs2a := logb2_341_1000.2
  have b1s := logb2_317_500.1
  have bc2a := logb2_3_8.2
  have b1sc := logb2_259_1000.2
  linarith

private theorem gibbsVal_corners_at_s_tau {s tau : ℝ}
    (hs : s = cert_s_lo ∨ s = cert_s_hi)
    (htau : tau = cert_t2 ∨ tau = cert_t3) :
    gibbsVal s tau cert_a cert_a < cert_gamma0 ∧
      gibbsVal s tau cert_a (2 * cert_a) < cert_gamma0 ∧
      gibbsVal s tau (2 * cert_a) (2 * cert_a) < cert_gamma0 ∧
      gibbsVal s tau (2 * cert_a) (4 * cert_a) < cert_gamma0 := by
  have hp1_1 : (1 : ℝ) - cert_p1 = 33 / 35 := by unfold cert_p1; norm_num
  have hp2_1 : (1 : ℝ) - cert_p2 = 13 / 40 := by unfold cert_p2; norm_num
  have hp3_1 : (1 : ℝ) - cert_p3 = 5 / 34 := by unfold cert_p3; norm_num
  have hp4_1 : (1 : ℝ) - cert_p4 = 17 / 26 := by unfold cert_p4; norm_num
  have bp1 := logb2_2_35.1
  have bp1c := logb2_33_35.1
  have bp2 := logb2_27_40.1
  have bp2c := logb2_13_40.1
  have bp3 := logb2_29_34.1
  have bp3c := logb2_5_34.1
  have bp4 := logb2_9_26.1
  have bp4c := logb2_17_26.1
  rcases hs with rfl | rfl <;> rcases htau with rfl | rfl
  · have hkap := tcKappa_s_lo_le
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · unfold gibbsVal gibbsL gibbsR
      rw [hp1_1, hp2_1, hp3_1, hp4_1]
      dsimp only [cert_p1, cert_p2, cert_p3, cert_p4, cert_a, cert_b, cert_c, cert_s_lo,
        cert_t2, cert_gamma0] at hkap ⊢
      linarith
  · have hkap := tcKappa_s_lo_le
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · unfold gibbsVal gibbsL gibbsR
      rw [hp1_1, hp2_1, hp3_1, hp4_1]
      dsimp only [cert_p1, cert_p2, cert_p3, cert_p4, cert_a, cert_b, cert_c, cert_s_lo,
        cert_t3, cert_gamma0] at hkap ⊢
      linarith
  · have hkap := tcKappa_s_hi_le
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · unfold gibbsVal gibbsL gibbsR
      rw [hp1_1, hp2_1, hp3_1, hp4_1]
      dsimp only [cert_p1, cert_p2, cert_p3, cert_p4, cert_a, cert_b, cert_c, cert_s_hi,
        cert_t2, cert_gamma0] at hkap ⊢
      linarith
  · have hkap := tcKappa_s_hi_le
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · unfold gibbsVal gibbsL gibbsR
      rw [hp1_1, hp2_1, hp3_1, hp4_1]
      dsimp only [cert_p1, cert_p2, cert_p3, cert_p4, cert_a, cert_b, cert_c, cert_s_hi,
        cert_t3, cert_gamma0] at hkap ⊢
      linarith

private theorem tcKappa_convex_segment {s : ℝ} (hslo : cert_s_lo ≤ s) (hshi : s ≤ cert_s_hi) :
    let w_lo := (cert_s_hi - s) / (cert_s_hi - cert_s_lo)
    let w_hi := (s - cert_s_lo) / (cert_s_hi - cert_s_lo)
    tcKappa cert_a cert_c s ≤
      w_lo * tcKappa cert_a cert_c cert_s_lo + w_hi * tcKappa cert_a cert_c cert_s_hi := by
  intro w_lo w_hi
  have hden : (0 : ℝ) < cert_s_hi - cert_s_lo := by unfold cert_s_lo cert_s_hi; norm_num
  have hw_lo : 0 ≤ w_lo := div_nonneg (by linarith) (le_of_lt hden)
  have hw_hi : 0 ≤ w_hi := div_nonneg (by linarith) (le_of_lt hden)
  have hw_sum : w_lo + w_hi = 1 := by
    dsimp only [w_lo, w_hi]
    field_simp
    ring
  have hs_comb : w_lo * cert_s_lo + w_hi * cert_s_hi = s := by
    dsimp only [w_lo, w_hi]
    field_simp
    ring
  have h1s_comb : w_lo * (1 - cert_s_lo) + w_hi * (1 - cert_s_hi) = 1 - s := by
    linear_combination -hs_comb + hw_sum
  have hconv1 := convexOn_neg_hc_left (v := 2 * cert_a) (by unfold cert_a; norm_num)
  have hconv2 := convexOn_neg_hc_left (v := cert_c - 2 * cert_a) (by unfold cert_a cert_c; norm_num)
  have hm1_lo : cert_s_lo ∈ Set.Ioi (2 * cert_a) := by
    rw [Set.mem_Ioi]; unfold cert_s_lo cert_a; norm_num
  have hm1_hi : cert_s_hi ∈ Set.Ioi (2 * cert_a) := by
    rw [Set.mem_Ioi]; unfold cert_s_hi cert_a; norm_num
  have hm2_lo : 1 - cert_s_lo ∈ Set.Ioi (cert_c - 2 * cert_a) := by
    rw [Set.mem_Ioi]; unfold cert_s_lo cert_c cert_a; norm_num
  have hm2_hi : 1 - cert_s_hi ∈ Set.Ioi (cert_c - 2 * cert_a) := by
    rw [Set.mem_Ioi]; unfold cert_s_hi cert_c cert_a; norm_num
  have hc1 := hconv1.2 hm1_lo hm1_hi hw_lo hw_hi hw_sum
  have hc2 := hconv2.2 hm2_lo hm2_hi hw_lo hw_hi hw_sum
  simp only [smul_eq_mul] at hc1 hc2
  rw [hs_comb] at hc1
  rw [h1s_comb] at hc2
  unfold tcKappa
  have hbin : binEnt cert_c = w_lo * binEnt cert_c + w_hi * binEnt cert_c := by
    linear_combination -hw_sum * binEnt cert_c
  linarith

private theorem gibbsVal_trapezoid_at_s_tau {s tau mu th : ℝ}
    (hs : s = cert_s_lo ∨ s = cert_s_hi)
    (htau : tau = cert_t2 ∨ tau = cert_t3)
    (hmulo : cert_a ≤ mu) (hmuhi : mu ≤ 2 * cert_a)
    (hthlo : mu ≤ th) (hthhi : th ≤ 2 * mu) :
    gibbsVal s tau mu th < cert_gamma0 := by
  obtain ⟨hc1, hc2, hc3, hc4⟩ := gibbsVal_corners_at_s_tau hs htau
  have ha_pos : (0 : ℝ) < cert_a := by unfold cert_a; norm_num
  have ha_ne : cert_a ≠ 0 := ne_of_gt ha_pos
  rcases le_or_gt th (2 * cert_a) with hth_le | hth_gt
  · let w1 : ℝ := (2 * cert_a - th) / cert_a
    let w2 : ℝ := (th - mu) / cert_a
    let w3 : ℝ := (mu - cert_a) / cert_a
    have hw1 : 0 ≤ w1 := div_nonneg (by linarith) (le_of_lt ha_pos)
    have hw2 : 0 ≤ w2 := div_nonneg (by linarith) (le_of_lt ha_pos)
    have hw3 : 0 ≤ w3 := div_nonneg (by linarith) (le_of_lt ha_pos)
    have hw_sum : w1 + w2 + w3 = 1 := by dsimp only [w1, w2, w3]; field_simp; ring
    have hmu_eq : w1 * cert_a + w2 * cert_a + w3 * (2 * cert_a) = mu := by
      dsimp only [w1, w2, w3]; field_simp; ring
    have hth_eq : w1 * cert_a + w2 * (2 * cert_a) + w3 * (2 * cert_a) = th := by
      dsimp only [w1, w2, w3]; field_simp; ring
    have haff :
        gibbsVal s tau mu th =
          w1 * gibbsVal s tau cert_a cert_a +
            w2 * gibbsVal s tau cert_a (2 * cert_a) +
            w3 * gibbsVal s tau (2 * cert_a) (2 * cert_a) := by
      unfold gibbsVal gibbsL gibbsR
      rw [← hmu_eq, ← hth_eq]
      linear_combination
        -(tau * (tcKappa cert_a cert_c s - cert_c * Real.logb 2 (1 - cert_p1)) +
          (1 - tau) *
            ((cert_b - s + 2 * cert_a) + cert_a * Real.logb 2 cert_p3 -
              2 * cert_a * Real.logb 2 (1 - cert_p3))) * hw_sum
    rw [haff]
    have hbd :
        w1 * gibbsVal s tau cert_a cert_a +
            w2 * gibbsVal s tau cert_a (2 * cert_a) +
            w3 * gibbsVal s tau (2 * cert_a) (2 * cert_a) <
          (w1 + w2 + w3) * cert_gamma0 := by
      rcases eq_or_lt_of_le hw1 with hw1_0 | hw1_p
      · rw [← hw1_0, zero_mul, zero_add, zero_add]
        rcases eq_or_lt_of_le hw2 with hw2_0 | hw2_p
        · rw [← hw2_0, zero_mul, zero_add, zero_add]
          have hw3_1 : w3 = 1 := by linarith
          rw [hw3_1, one_mul, one_mul]; exact hc3
        · nlinarith
      · nlinarith
    rwa [hw_sum, one_mul] at hbd
  · let u2 : ℝ := (2 * cert_a - mu) / cert_a
    let u3 : ℝ := (2 * mu - th) / (2 * cert_a)
    let u4 : ℝ := (th - 2 * cert_a) / (2 * cert_a)
    have hu2 : 0 ≤ u2 := div_nonneg (by linarith) (le_of_lt ha_pos)
    have hu3 : 0 ≤ u3 := div_nonneg (by linarith) (by positivity)
    have hu4 : 0 < u4 := div_pos (by linarith) (by positivity)
    have hu_sum : u2 + u3 + u4 = 1 := by dsimp only [u2, u3, u4]; field_simp; ring
    have hmu_eq : u2 * cert_a + u3 * (2 * cert_a) + u4 * (2 * cert_a) = mu := by
      dsimp only [u2, u3, u4]; field_simp; ring
    have hth_eq : u2 * (2 * cert_a) + u3 * (2 * cert_a) + u4 * (4 * cert_a) = th := by
      dsimp only [u2, u3, u4]; field_simp; ring
    have haff :
        gibbsVal s tau mu th =
          u2 * gibbsVal s tau cert_a (2 * cert_a) +
            u3 * gibbsVal s tau (2 * cert_a) (2 * cert_a) +
            u4 * gibbsVal s tau (2 * cert_a) (4 * cert_a) := by
      unfold gibbsVal gibbsL gibbsR
      rw [← hmu_eq, ← hth_eq]
      linear_combination
        -(tau * (tcKappa cert_a cert_c s - cert_c * Real.logb 2 (1 - cert_p1)) +
          (1 - tau) *
            ((cert_b - s + 2 * cert_a) + cert_a * Real.logb 2 cert_p3 -
              2 * cert_a * Real.logb 2 (1 - cert_p3))) * hu_sum
    rw [haff]
    have hbd :
        u2 * gibbsVal s tau cert_a (2 * cert_a) +
            u3 * gibbsVal s tau (2 * cert_a) (2 * cert_a) +
            u4 * gibbsVal s tau (2 * cert_a) (4 * cert_a) <
          (u2 + u3 + u4) * cert_gamma0 := by nlinarith
    rwa [hu_sum, one_mul] at hbd

theorem cert_twocover_gibbs {s tau mu th : ℝ}
    (hslo : cert_s_lo ≤ s) (hshi : s ≤ cert_s_hi)
    (htlo : cert_t2 ≤ tau) (hthi : tau ≤ cert_t3)
    (hmulo : cert_a ≤ mu) (hmuhi : mu ≤ 2 * cert_a)
    (hthlo : mu ≤ th) (hthhi : th ≤ 2 * mu) :
    gibbsVal s tau mu th < cert_gamma0 := by
  have hs_at_tau : ∀ t : ℝ, (t = cert_t2 ∨ t = cert_t3) → gibbsVal s t mu th < cert_gamma0 := by
    intro t ht
    have ht_nonneg : 0 ≤ t := by
      rcases ht with rfl | rfl
      · unfold cert_t2; norm_num
      · unfold cert_t3; norm_num
    let w_lo : ℝ := (cert_s_hi - s) / (cert_s_hi - cert_s_lo)
    let w_hi : ℝ := (s - cert_s_lo) / (cert_s_hi - cert_s_lo)
    have hden : (0 : ℝ) < cert_s_hi - cert_s_lo := by unfold cert_s_lo cert_s_hi; norm_num
    have hw_lo : 0 ≤ w_lo := div_nonneg (by linarith) (le_of_lt hden)
    have hw_hi : 0 ≤ w_hi := div_nonneg (by linarith) (le_of_lt hden)
    have hw_sum : w_lo + w_hi = 1 := by dsimp only [w_lo, w_hi]; field_simp; ring
    have hs_comb : w_lo * cert_s_lo + w_hi * cert_s_hi = s := by
      dsimp only [w_lo, w_hi]; field_simp; ring
    have hkap := tcKappa_convex_segment hslo hshi
    change tcKappa cert_a cert_c s ≤
      w_lo * tcKappa cert_a cert_c cert_s_lo + w_hi * tcKappa cert_a cert_c cert_s_hi at hkap
    have hval_le :
        gibbsVal s t mu th ≤
          w_lo * gibbsVal cert_s_lo t mu th + w_hi * gibbsVal cert_s_hi t mu th := by
      have hmul_t := mul_le_mul_of_nonneg_left hkap ht_nonneg
      unfold gibbsVal gibbsL gibbsR
      have hlin :
          t * (- mu * Real.logb 2 cert_p1 - (cert_c - mu) * Real.logb 2 (1 - cert_p1) -
                th * Real.logb 2 cert_p2 - (2 * mu - th) * Real.logb 2 (1 - cert_p2) - 4 * mu) +
            (1 - t) * ((cert_b - s + 2 * cert_a) - (mu - cert_a) * Real.logb 2 cert_p3 -
                (2 * cert_a - mu) * Real.logb 2 (1 - cert_p3) - (th - mu) * Real.logb 2 cert_p4 -
                (2 * mu - th) * Real.logb 2 (1 - cert_p4)) =
          w_lo * (t * (- mu * Real.logb 2 cert_p1 - (cert_c - mu) * Real.logb 2 (1 - cert_p1) -
                th * Real.logb 2 cert_p2 - (2 * mu - th) * Real.logb 2 (1 - cert_p2) - 4 * mu) +
            (1 - t) * ((cert_b - cert_s_lo + 2 * cert_a) - (mu - cert_a) * Real.logb 2 cert_p3 -
                (2 * cert_a - mu) * Real.logb 2 (1 - cert_p3) - (th - mu) * Real.logb 2 cert_p4 -
                (2 * mu - th) * Real.logb 2 (1 - cert_p4))) +
          w_hi * (t * (- mu * Real.logb 2 cert_p1 - (cert_c - mu) * Real.logb 2 (1 - cert_p1) -
                th * Real.logb 2 cert_p2 - (2 * mu - th) * Real.logb 2 (1 - cert_p2) - 4 * mu) +
            (1 - t) * ((cert_b - cert_s_hi + 2 * cert_a) - (mu - cert_a) * Real.logb 2 cert_p3 -
                (2 * cert_a - mu) * Real.logb 2 (1 - cert_p3) - (th - mu) * Real.logb 2 cert_p4 -
                (2 * mu - th) * Real.logb 2 (1 - cert_p4))) := by
        rw [← hs_comb]
        linear_combination
          -(t * (- mu * Real.logb 2 cert_p1 - (cert_c - mu) * Real.logb 2 (1 - cert_p1) -
                th * Real.logb 2 cert_p2 - (2 * mu - th) * Real.logb 2 (1 - cert_p2) - 4 * mu) +
            (1 - t) * ((cert_b + 2 * cert_a) - (mu - cert_a) * Real.logb 2 cert_p3 -
                (2 * cert_a - mu) * Real.logb 2 (1 - cert_p3) - (th - mu) * Real.logb 2 cert_p4 -
                (2 * mu - th) * Real.logb 2 (1 - cert_p4))) * hw_sum
      linarith
    have hlo_lt := gibbsVal_trapezoid_at_s_tau (Or.inl rfl) ht hmulo hmuhi hthlo hthhi
    have hhi_lt := gibbsVal_trapezoid_at_s_tau (Or.inr rfl) ht hmulo hmuhi hthlo hthhi
    rcases eq_or_lt_of_le hw_lo with hw0 | hwp
    · have hw1 : w_hi = 1 := by linarith
      rw [← hw0, hw1, zero_mul, one_mul, zero_add] at hval_le
      exact lt_of_le_of_lt hval_le hhi_lt
    · have hsum_lt :
          w_lo * gibbsVal cert_s_lo t mu th + w_hi * gibbsVal cert_s_hi t mu th <
            (w_lo + w_hi) * cert_gamma0 := by nlinarith
      rw [hw_sum, one_mul] at hsum_lt
      exact lt_of_le_of_lt hval_le hsum_lt
  have ht2_lt := hs_at_tau cert_t2 (Or.inl rfl)
  have ht3_lt := hs_at_tau cert_t3 (Or.inr rfl)
  let v2 : ℝ := (cert_t3 - tau) / (cert_t3 - cert_t2)
  let v3 : ℝ := (tau - cert_t2) / (cert_t3 - cert_t2)
  have htden : (0 : ℝ) < cert_t3 - cert_t2 := by unfold cert_t2 cert_t3; norm_num
  have hv2 : 0 ≤ v2 := div_nonneg (by linarith) (le_of_lt htden)
  have hv3 : 0 ≤ v3 := div_nonneg (by linarith) (le_of_lt htden)
  have hv_sum : v2 + v3 = 1 := by dsimp only [v2, v3]; field_simp; ring
  have htau_comb : v2 * cert_t2 + v3 * cert_t3 = tau := by
    dsimp only [v2, v3]; field_simp; ring
  have htau_aff :
      gibbsVal s tau mu th = v2 * gibbsVal s cert_t2 mu th + v3 * gibbsVal s cert_t3 mu th := by
    unfold gibbsVal
    rw [← htau_comb]
    linear_combination -gibbsR cert_a cert_b cert_p3 cert_p4 s mu th * hv_sum
  rw [htau_aff]
  rcases eq_or_lt_of_le hv2 with hv0 | hvp
  · have hv1 : v3 = 1 := by linarith
    rw [← hv0, hv1, zero_mul, one_mul, zero_add]
    exact ht3_lt
  · have hsum_lt :
        v2 * gibbsVal s cert_t2 mu th + v3 * gibbsVal s cert_t3 mu th <
          (v2 + v3) * cert_gamma0 := by nlinarith
    rwa [hv_sum, one_mul] at hsum_lt

/-! ### Finite Block Size `k = 20,000,000` Overhead Bound -/

theorem cert_final_overhead :
    (cert_gamma1 + binEnt (1 / (cert_k : ℝ))) * (1 + 2 / (cert_k : ℝ)) <
      (29371 / 100000 : ℝ) := by
  have hk1_lt : ((cert_k + 1 : ℕ) : ℝ) < (2 : ℝ) ^ (25 : ℕ) := by
    unfold cert_k; norm_num
  have hpow_lt : 6 * ((cert_k + 1 : ℕ) : ℝ) ^ 10 < (2 : ℝ) ^ (253 : ℕ) := by
    have h10 : ((cert_k + 1 : ℕ) : ℝ) ^ 10 < ((2 : ℝ) ^ (25 : ℕ)) ^ 10 :=
      pow_lt_pow_left₀ hk1_lt (by positivity) (by norm_num)
    have h6 : (6 : ℝ) < (2 : ℝ) ^ (3 : ℕ) := by norm_num
    calc
      6 * ((cert_k + 1 : ℕ) : ℝ) ^ 10 < (2 : ℝ) ^ (3 : ℕ) * ((2 : ℝ) ^ (25 : ℕ)) ^ 10 :=
        mul_lt_mul'' h6 h10 (by norm_num) (by positivity)
      _ = (2 : ℝ) ^ (253 : ℕ) := by rw [← pow_mul, ← pow_add]
  have hlog_poly : Real.logb 2 (6 * ((cert_k + 1 : ℕ) : ℝ) ^ 10) < 253 := by
    have hpos : (0 : ℝ) < 6 * ((cert_k + 1 : ℕ) : ℝ) ^ 10 := by
      unfold cert_k; positivity
    have hlt := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) hpos hpow_lt
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, Nat.cast_ofNat] at hlt
    exact hlt
  have hgamma1_lt : cert_gamma1 < (29366 / 100000 : ℝ) + 253 / 20000000 := by
    unfold cert_gamma1 cert_gamma0 cert_k
    have hdiv : Real.logb 2 (6 * ((20000000 + 1 : ℕ) : ℝ) ^ 10) / (20000000 : ℝ) <
        253 / 20000000 := by
      exact div_lt_div_of_pos_right (by simpa [cert_k] using hlog_poly) (by norm_num)
    linarith
  have hent_lt : binEnt (1 / (cert_k : ℝ)) < 27 / 20000000 := by
    unfold binEnt cert_k
    simp only [Nat.cast_ofNat]
    let x : ℝ := 1 / 20000000
    change -x * Real.logb 2 x - (1 - x) * Real.logb 2 (1 - x) < 27 / 20000000
    have hx_pos : 0 < x := by dsimp only [x]; norm_num
    have h1x_pos : 0 < 1 - x := by dsimp only [x]; norm_num
    have ht1 : -x * Real.logb 2 x < 25 / 20000000 := by
      have hlogx : Real.logb 2 x = -Real.logb 2 20000000 := by
        dsimp only [x]
        rw [one_div, Real.logb_inv]
      have h20m : Real.logb 2 (20000000 : ℝ) < 25 := by
        have hlt := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by norm_num)
          (by norm_num : (20000000 : ℝ) < (2 : ℝ) ^ (25 : ℕ))
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, Nat.cast_ofNat] at hlt
        exact hlt
      rw [hlogx]
      dsimp only [x]
      linarith
    have ht2 : -(1 - x) * Real.logb 2 (1 - x) < 2 / 20000000 := by
      have hinv : Real.logb 2 (1 - x) = -Real.log ((1 - x)⁻¹) / Real.log 2 := by
        rw [Real.logb, Real.log_inv, neg_neg]
      have hlog_inv : Real.log ((1 - x)⁻¹) ≤ (1 - x)⁻¹ - 1 :=
        Real.log_le_sub_one_of_pos (inv_pos.mpr h1x_pos)
      have hmul_le : (1 - x) * Real.log ((1 - x)⁻¹) ≤ x := by
        have := mul_le_mul_of_nonneg_left hlog_inv (le_of_lt h1x_pos)
        have hrhs : (1 - x) * ((1 - x)⁻¹ - 1) = x := by
          have hne : 1 - x ≠ 0 := ne_of_gt h1x_pos
          field_simp
          ring
        rwa [hrhs] at this
      have hl2 := log_two_bounds.1
      have hl2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hrewrite : -(1 - x) * Real.logb 2 (1 - x) =
          ((1 - x) * Real.log ((1 - x)⁻¹)) / Real.log 2 := by
        rw [hinv]
        ring
      rw [hrewrite, div_lt_iff₀ hl2_pos]
      dsimp only [x] at hmul_le ⊢
      linarith
    linarith
  have hpos_sum : 0 ≤ cert_gamma1 + binEnt (1 / (cert_k : ℝ)) := by
    have hg1 : 0 ≤ cert_gamma1 := by
      unfold cert_gamma1 cert_gamma0 cert_k
      have hge1 : (1 : ℝ) ≤ 6 * ((20000000 + 1 : ℕ) : ℝ) ^ 10 := by norm_num
      have hlog_nn : 0 ≤ Real.logb 2 (6 * ((20000000 + 1 : ℕ) : ℝ) ^ 10) :=
        Real.logb_nonneg (by norm_num) hge1
      positivity
    have hb_nn : 0 ≤ binEnt (1 / (cert_k : ℝ)) := by
      unfold binEnt cert_k
      have h1 : Real.logb 2 (1 / (20000000 : ℝ)) ≤ 0 :=
        Real.logb_nonpos (by norm_num) (by norm_num) (by norm_num)
      have h2 : Real.logb 2 (1 - 1 / (20000000 : ℝ)) ≤ 0 :=
        Real.logb_nonpos (by norm_num) (by norm_num) (by norm_num)
      have hx : (0 : ℝ) ≤ 1 / (20000000 : ℝ) := by norm_num
      have h1x : (0 : ℝ) ≤ 1 - 1 / (20000000 : ℝ) := by norm_num
      nlinarith
    linarith
  nlinarith [show (0 : ℝ) < 1 + 2 / (cert_k : ℝ) by unfold cert_k; norm_num,
    show (2 / (cert_k : ℝ)) = 2 / 20000000 by unfold cert_k; norm_num]

end Ye2612

end
