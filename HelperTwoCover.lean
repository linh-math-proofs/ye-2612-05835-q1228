module
public import Defs
public import HelperPrelim
public import HelperCert
public import HelperCircuits

@[expose] public section

namespace Ye2612

/-! ### Part A: Inclusion–Exclusion on `Bbar` -/

def tcA0 {k : ℕ} (Bbar : Finset (Fin k)) (y : Query k) : Finset (Fin k) :=
  Bbar.filter (fun i ↦ y i = qZero)

def tcA1 {k : ℕ} (Bbar : Finset (Fin k)) (y : Query k) : Finset (Fin k) :=
  Bbar.filter (fun i ↦ y i = qOne)

def tcZeros {k : ℕ} (S : Finset (Fin k)) (x : BinStr k) : Finset (Fin k) :=
  S.filter (fun i ↦ x i = 0)

theorem tcA0_disjoint_tcA1 {k : ℕ} (Bbar : Finset (Fin k)) (y : Query k) :
    Disjoint (tcA0 Bbar y) (tcA1 Bbar y) := by
  rw [Finset.disjoint_left]
  intro i h0 h1
  have hy0 : y i = qZero := (Finset.mem_filter.mp h0).2
  have hy1 : y i = qOne := (Finset.mem_filter.mp h1).2
  rw [hy0] at hy1
  exact absurd hy1 (by decide)

private theorem q_ne_qStar_iff (s : Fin 3) : s ≠ qStar ↔ s = qZero ∨ s = qOne := by
  fin_cases s <;> decide

theorem tcA0_union_tcA1_eq {k : ℕ} (Bbar : Finset (Fin k)) (y : Query k) :
    tcA0 Bbar y ∪ tcA1 Bbar y = Bbar ∩ specPos y := by
  ext i
  simp only [Finset.mem_union, tcA0, tcA1, Finset.mem_filter, Finset.mem_inter, specPos,
    Finset.mem_univ, true_and, q_ne_qStar_iff]
  tauto

private theorem symbol_match_iff (a : Fin 2) (b : Fin 3) :
    (b = qStar ∨ a.val = b.val) ↔ ((b = qZero → a = 0) ∧ (b = qOne → a ≠ 0)) := by
  fin_cases a <;> fin_cases b <;> decide

private theorem union_inter_right_of_disjoint {α : Type} [DecidableEq α]
    {A₀ A₁ V : Finset α} (hd : Disjoint A₀ A₁) (hV : V ⊆ A₁) :
    (A₀ ∪ V) ∩ A₁ = V := by
  ext x
  simp only [Finset.mem_inter, Finset.mem_union]
  constructor
  · rintro ⟨hxA₀ | hxV, hxA₁⟩
    · exact absurd hxA₁ (Finset.disjoint_left.mp hd hxA₀)
    · exact hxV
  · intro hxV
    exact ⟨Or.inr hxV, hV hxV⟩

private theorem sum_powerset_neg_one_pow {α : Type} [DecidableEq α] (W : Finset α) :
    (∑ V ∈ W.powerset, (-1 : ℤ) ^ V.card) = if W = ∅ then 1 else 0 := by
  induction W using Finset.induction_on with
  | empty => simp
  | @insert a s ha _ih =>
    have hne : insert a s ≠ ∅ := Finset.insert_ne_empty a s
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
    have hpow_eq : (insert a s).powerset = s.powerset ∪ s.powerset.image (insert a) := by
      ext V
      simp only [Finset.mem_powerset, Finset.mem_union, Finset.mem_image]
      constructor
      · intro hV
        by_cases haV : a ∈ V
        · right
          refine ⟨V.erase a, ?_, Finset.insert_erase haV⟩
          intro x hx
          have hx_ne : x ≠ a := Finset.ne_of_mem_erase hx
          have hx_mem : x ∈ insert a s := hV (Finset.mem_of_mem_erase hx)
          exact (Finset.mem_insert.mp hx_mem).resolve_left hx_ne
        · left
          intro x hx
          have hx_ne : x ≠ a := fun heq ↦ haV (heq ▸ hx)
          exact (Finset.mem_insert.mp (hV hx)).resolve_left hx_ne
      · rintro (hV | ⟨U, hU, rfl⟩)
        · exact Finset.Subset.trans hV (Finset.subset_insert a s)
        · exact Finset.insert_subset_insert a hU
    have hdisj : Disjoint s.powerset (s.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro V hVs hVi
      rcases Finset.mem_image.mp hVi with ⟨U, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hVs (Finset.mem_insert_self a U))
    have hinj : ∀ U₁ ∈ s.powerset, ∀ U₂ ∈ s.powerset, insert a U₁ = insert a U₂ → U₁ = U₂ := by
      intro U₁ hU₁ U₂ hU₂ heq
      have ha1 : a ∉ U₁ := fun h ↦ ha (Finset.mem_powerset.mp hU₁ h)
      have ha2 : a ∉ U₂ := fun h ↦ ha (Finset.mem_powerset.mp hU₂ h)
      ext x
      constructor
      · intro hx
        have hxa : x ≠ a := fun h ↦ ha1 (h ▸ hx)
        have hmem : x ∈ insert a U₂ := heq ▸ Finset.mem_insert_of_mem hx
        exact (Finset.mem_insert.mp hmem).resolve_left hxa
      · intro hx
        have hxa : x ≠ a := fun h ↦ ha2 (h ▸ hx)
        have hmem : x ∈ insert a U₁ := heq.symm ▸ Finset.mem_insert_of_mem hx
        exact (Finset.mem_insert.mp hmem).resolve_left hxa
    rw [hpow_eq, Finset.sum_union hdisj, Finset.sum_image hinj]
    have h2 :
        (∑ U ∈ s.powerset, (-1 : ℤ) ^ (insert a U).card) =
          -(∑ U ∈ s.powerset, (-1 : ℤ) ^ U.card) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun U hU ↦ ?_
      have haU : a ∉ U := fun h ↦ ha (Finset.mem_powerset.mp hU h)
      rw [Finset.card_insert_of_notMem haU, pow_succ]
      ring
    rw [h2, add_neg_cancel]

theorem ie_outside_B {k : ℕ} (Bbar : Finset (Fin k)) (x : BinStr k) (y : Query k) :
    (∑ U ∈ Bbar.powerset,
      if U ⊆ tcZeros Bbar x ∧ tcA0 Bbar y ⊆ U ∧ U ⊆ tcA0 Bbar y ∪ tcA1 Bbar y
      then (-1 : ℤ) ^ (U ∩ tcA1 Bbar y).card else 0) =
    if ∀ i ∈ Bbar, y i = qStar ∨ (x i).val = (y i).val then 1 else 0 := by
  let A₀ := tcA0 Bbar y
  let A₁ := tcA1 Bbar y
  let Z := tcZeros Bbar x
  have hd : Disjoint A₀ A₁ := tcA0_disjoint_tcA1 Bbar y
  have hmatch_iff :
      (∀ i ∈ Bbar, y i = qStar ∨ (x i).val = (y i).val) ↔ (A₀ ⊆ Z ∧ A₁ ∩ Z = ∅) := by
    constructor
    · intro hall
      refine ⟨?_, ?_⟩
      · intro i hi
        obtain ⟨hiB, hy0⟩ := Finset.mem_filter.mp hi
        have hm := (symbol_match_iff (x i) (y i)).mp (hall i hiB)
        exact Finset.mem_filter.mpr ⟨hiB, hm.1 hy0⟩
      · rw [Finset.eq_empty_iff_forall_notMem]
        intro i hi
        obtain ⟨hi1, hiZ⟩ := Finset.mem_inter.mp hi
        obtain ⟨hiB, hy1⟩ := Finset.mem_filter.mp hi1
        have hx0 : x i = 0 := (Finset.mem_filter.mp hiZ).2
        have hm := (symbol_match_iff (x i) (y i)).mp (hall i hiB)
        exact hm.2 hy1 hx0
    · rintro ⟨hsub0, hemp1⟩ i hiB
      rw [symbol_match_iff]
      refine ⟨fun hy0 ↦ ?_, fun hy1 hx0 ↦ ?_⟩
      · exact (Finset.mem_filter.mp (hsub0 (Finset.mem_filter.mpr ⟨hiB, hy0⟩))).2
      · have hmem : i ∈ A₁ ∩ Z :=
          Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hiB, hy1⟩, Finset.mem_filter.mpr ⟨hiB, hx0⟩⟩
        rw [hemp1] at hmem
        exact Finset.notMem_empty i hmem
  by_cases hA₀Z : A₀ ⊆ Z
  · let W := A₁ ∩ Z
    let S_good := Bbar.powerset.filter (fun U ↦ U ⊆ Z ∧ A₀ ⊆ U ∧ U ⊆ A₀ ∪ A₁)
    have hsum_filt :
        (∑ U ∈ Bbar.powerset,
          if U ⊆ Z ∧ A₀ ⊆ U ∧ U ⊆ A₀ ∪ A₁ then (-1 : ℤ) ^ (U ∩ A₁).card else 0) =
        ∑ U ∈ S_good, (-1 : ℤ) ^ (U ∩ A₁).card := by
      rw [← Finset.sum_filter]
    change (∑ U ∈ Bbar.powerset,
      if U ⊆ Z ∧ A₀ ⊆ U ∧ U ⊆ A₀ ∪ A₁ then (-1 : ℤ) ^ (U ∩ A₁).card else 0) = _
    rw [hsum_filt]
    have hbij :
        (∑ V ∈ W.powerset, (-1 : ℤ) ^ V.card) =
          ∑ U ∈ S_good, (-1 : ℤ) ^ (U ∩ A₁).card := by
      refine Finset.sum_bij (fun V _ ↦ A₀ ∪ V) ?_ ?_ ?_ ?_
      · intro V hV
        have hVW : V ⊆ A₁ ∩ Z := Finset.mem_powerset.mp hV
        have hVA₁ : V ⊆ A₁ := Finset.Subset.trans hVW Finset.inter_subset_left
        have hVZ : V ⊆ Z := Finset.Subset.trans hVW Finset.inter_subset_right
        have hA₀B : A₀ ⊆ Bbar := Finset.filter_subset _ _
        have hA₁B : A₁ ⊆ Bbar := Finset.filter_subset _ _
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
          (Finset.union_subset hA₀B (Finset.Subset.trans hVA₁ hA₁B)), ?_,
          Finset.subset_union_left, Finset.union_subset_union_right hVA₁⟩
        exact Finset.union_subset hA₀Z hVZ
      · intro V₁ hV₁ V₂ hV₂ heq
        have hV₁A₁ : V₁ ⊆ A₁ :=
          Finset.Subset.trans (Finset.mem_powerset.mp hV₁) Finset.inter_subset_left
        have hV₂A₁ : V₂ ⊆ A₁ :=
          Finset.Subset.trans (Finset.mem_powerset.mp hV₂) Finset.inter_subset_left
        have h1 := union_inter_right_of_disjoint hd hV₁A₁
        have h2 := union_inter_right_of_disjoint hd hV₂A₁
        rw [← h1, ← h2, heq]
      · intro U hU
        obtain ⟨_, hUZ, hA₀U, hUsub⟩ := Finset.mem_filter.mp hU
        refine ⟨U ∩ A₁, ?_, ?_⟩
        · refine Finset.mem_powerset.mpr ?_
          intro x hx
          obtain ⟨hxU, hxA₁⟩ := Finset.mem_inter.mp hx
          exact Finset.mem_inter.mpr ⟨hxA₁, hUZ hxU⟩
        · ext x
          simp only [Finset.mem_union, Finset.mem_inter]
          constructor
          · rintro (hxA₀ | ⟨hxU, _⟩)
            · exact hA₀U hxA₀
            · exact hxU
          · intro hxU
            rcases Finset.mem_union.mp (hUsub hxU) with hxA₀ | hxA₁
            · exact Or.inl hxA₀
            · exact Or.inr ⟨hxU, hxA₁⟩
      · intro V hV
        have hVA₁ : V ⊆ A₁ :=
          Finset.Subset.trans (Finset.mem_powerset.mp hV) Finset.inter_subset_left
        rw [union_inter_right_of_disjoint hd hVA₁]
    rw [← hbij, sum_powerset_neg_one_pow]
    by_cases hW : W = ∅
    · have hm : ∀ i ∈ Bbar, y i = qStar ∨ (x i).val = (y i).val :=
        hmatch_iff.mpr ⟨hA₀Z, hW⟩
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hW h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hm h)]
    · have hnm : ¬ ∀ i ∈ Bbar, y i = qStar ∨ (x i).val = (y i).val := by
        intro hm
        exact hW (hmatch_iff.mp hm).2
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hW),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hnm)]
  · have hnm : ¬ ∀ i ∈ Bbar, y i = qStar ∨ (x i).val = (y i).val := by
      intro hm
      exact hA₀Z (hmatch_iff.mp hm).1
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnm)]
    refine Finset.sum_eq_zero fun U _ ↦ ?_
    split_ifs with hc
    · exact absurd (Finset.Subset.trans hc.2.1 hc.1) hA₀Z
    · rfl

/-! ### Part B: Central Binomial Lower Bound & Balancing Pair Cover (Step 2) -/

private theorem binEnt_half : binEnt (1 / 2) = 1 := by
  unfold binEnt
  have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have h2 : Real.logb 2 (1 / 2 : ℝ) = -1 := by
    rw [one_div, Real.logb_inv, Real.logb_self_eq_one (by norm_num)]
  rw [h1, h2]
  ring

private theorem two_pow_two_mul_le_mul_central_choose (m : ℕ) :
    (2 : ℝ) ^ (2 * m) ≤ ((2 * m + 1 : ℕ) : ℝ) * (Nat.choose (2 * m) m : ℝ) := by
  rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos
  · simp
  · have h := two_pow_binEnt_le_mul_choose (2 * m) m (by omega)
    have hdiv : (m : ℝ) / ((2 * m : ℕ) : ℝ) = 1 / 2 := by
      have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
      push_cast
      field_simp
    rw [hdiv, binEnt_half, mul_one] at h
    have hrpow : (2 : ℝ) ^ (((2 * m : ℕ) : ℝ)) = (2 : ℝ) ^ (2 * m) := Real.rpow_natCast 2 (2 * m)
    rwa [hrpow] at h

private theorem flipSym_to_qZero (s : Fin 3) (hs : s ≠ qStar) :
    flipSym s (if s = qZero then 0 else 1) = qZero := by
  fin_cases s <;> first | contradiction | rfl

private theorem flipSym_to_qOne (s : Fin 3) (hs : s ≠ qStar) :
    flipSym s (if s = qOne then 0 else 1) = qOne := by
  fin_cases s <;> first | contradiction | rfl

theorem exists_balancing_pair_cover (k S A B_sz C_sz : ℕ)
    (hk1 : 1 ≤ k) (hA1 : 1 ≤ A) (hBC : B_sz + C_sz = k)
    (h4AC : 4 * A ≤ C_sz) (h2AS : 2 * A < S) (hCkS : C_sz - 2 * A < k - S) :
    let a : ℝ := (A : ℝ) / (k : ℝ)
    let c_rat : ℝ := (C_sz : ℝ) / (k : ℝ)
    let s : ℝ := (S : ℝ) / (k : ℝ)
    ∃ (M_F : ℕ)
      (F : Fin M_F → ↥(Finset.powersetCard C_sz (Finset.univ : Finset (Fin k))) × BinStr k),
      1 ≤ M_F ∧
      (M_F : ℝ) ≤ 3 * ((k + 1 : ℕ) : ℝ) ^ 4 * (2 : ℝ) ^ ((k : ℝ) * tcKappa a c_rat s) ∧
      ∀ y : SliceQuery k S, ∃ i : Fin M_F,
        (tcA0 (F i).1.1 (flipQuery y.1 (F i).2)).card = A ∧
        (tcA1 (F i).1.1 (flipQuery y.1 (F i).2)).card = A := by
  classical
  intro a c_rat s
  have hSk : S < k := by omega
  have hCk : C_sz ≤ k := by omega
  let UType := SliceQuery k S
  let VType := ↥(Finset.powersetCard C_sz (Finset.univ : Finset (Fin k))) × BinStr k
  have hcardV : Fintype.card VType = Nat.choose k C_sz * 2 ^ k := by
    dsimp only [VType]
    rw [Fintype.card_prod, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin]
    simp [BinStr]
  have hV_pos : 0 < Fintype.card VType := by
    rw [hcardV]
    exact Nat.mul_pos (Nat.choose_pos hCk) (by positivity)
  have _ : Nonempty VType := Fintype.card_pos_iff.mp hV_pos
  let R (y : UType) (v : VType) : Prop :=
    (tcA0 v.1.1 (flipQuery y.1 v.2)).card = A ∧ (tcA1 v.1.1 (flipQuery y.1 v.2)).card = A
  let c_cnt : ℕ :=
    Nat.choose S (2 * A) * Nat.choose (k - S) (C_sz - 2 * A) * Nat.choose (2 * A) A *
      2 ^ (k - 2 * A)
  have hc_pos : 1 ≤ c_cnt := by
    dsimp only [c_cnt]
    have h1 : 0 < Nat.choose S (2 * A) := Nat.choose_pos (by omega)
    have h2 : 0 < Nat.choose (k - S) (C_sz - 2 * A) := Nat.choose_pos (by omega)
    have h3 : 0 < Nat.choose (2 * A) A := Nat.choose_pos (by omega)
    have h4 : 0 < 2 ^ (k - 2 * A) := by positivity
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos h1 h2) h3) h4
  have hcov : ∀ y : UType, c_cnt ≤ (Finset.univ.filter (R y)).card := by
    intro y
    let Sy := specPos y.1
    let Wy := (Finset.univ : Finset (Fin k)) \ Sy
    have hSy_card : Sy.card = S := y.2
    have hWy_card : Wy.card = k - S := by
      dsimp only [Wy]
      rw [Finset.card_sdiff, Finset.card_univ, Fintype.card_fin, Finset.inter_univ, hSy_card]
    let Dom :=
      Σ (S_out : ↥(Finset.powersetCard (2 * A) Sy)),
        ↥(Finset.powersetCard (C_sz - 2 * A) Wy) ×
        ↥(Finset.powersetCard A S_out.1) ×
        (↥((Finset.univ : Finset (Fin k)) \ S_out.1) → Fin 2)
    have hDom_card : Fintype.card Dom = c_cnt := by
      dsimp only [Dom]
      rw [Fintype.card_sigma]
      have hfib : ∀ S_out : ↥(Finset.powersetCard (2 * A) Sy),
          Fintype.card
            (↥(Finset.powersetCard (C_sz - 2 * A) Wy) ×
              ↥(Finset.powersetCard A S_out.1) ×
              (↥((Finset.univ : Finset (Fin k)) \ S_out.1) → Fin 2)) =
            Nat.choose (k - S) (C_sz - 2 * A) * Nat.choose (2 * A) A * 2 ^ (k - 2 * A) := by
        intro S_out
        have hS_card : S_out.1.card = 2 * A := (Finset.mem_powersetCard.mp S_out.2).2
        have hrem_card : ((Finset.univ : Finset (Fin k)) \ S_out.1).card = k - 2 * A := by
          rw [Finset.card_sdiff, Finset.card_univ, Fintype.card_fin,
            Finset.inter_eq_left.mpr (Finset.subset_univ _), hS_card]
        rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_coe, Fintype.card_coe,
          Finset.card_powersetCard, Finset.card_powersetCard, hWy_card, hS_card,
          Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, hrem_card]
        ring
      simp_rw [hfib]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, Finset.card_powersetCard,
        hSy_card, smul_eq_mul]
      dsimp only [c_cnt]
      ring
    let mkPhi (d : Dom) : BinStr k := fun t ↦
      if ht : t ∈ d.1.1 then
        if t ∈ d.2.2.1.1 then
          if y.1 t = qZero then 0 else 1
        else
          if y.1 t = qOne then 0 else 1
      else
        d.2.2.2 ⟨t, Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, ht⟩⟩
    let mkBbar (d : Dom) : ↥(Finset.powersetCard C_sz (Finset.univ : Finset (Fin k))) :=
      ⟨d.1.1 ∪ d.2.1.1, by
        obtain ⟨hS_sub, hS_card⟩ := Finset.mem_powersetCard.mp d.1.2
        obtain ⟨hW_sub, hW_card⟩ := Finset.mem_powersetCard.mp d.2.1.2
        have hdisj : Disjoint d.1.1 d.2.1.1 := by
          rw [Finset.disjoint_left]
          intro x hxS hxW
          exact (Finset.mem_sdiff.mp (hW_sub hxW)).2 (hS_sub hxS)
        refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
        rw [Finset.card_union_of_disjoint hdisj, hS_card, hW_card]
        omega⟩
    have hA0_eq : ∀ d : Dom, tcA0 (mkBbar d).1 (flipQuery y.1 (mkPhi d)) = d.2.2.1.1 := by
      intro d
      obtain ⟨hS_sub, _⟩ := Finset.mem_powersetCard.mp d.1.2
      obtain ⟨hW_sub, _⟩ := Finset.mem_powersetCard.mp d.2.1.2
      obtain ⟨hA0_sub, _⟩ := Finset.mem_powersetCard.mp d.2.2.1.2
      ext t
      simp only [tcA0, Finset.mem_filter]
      constructor
      · rintro ⟨ht_un, hflip0⟩
        rcases Finset.mem_union.mp ht_un with htS | htW
        · dsimp only [flipQuery, mkPhi] at hflip0
          simp only [htS, ↓reduceDIte] at hflip0
          have hne_star : y.1 t ≠ qStar := (Finset.mem_filter.mp (hS_sub htS)).2
          by_cases htA : t ∈ d.2.2.1.1
          · exact htA
          · simp only [htA, ↓reduceIte] at hflip0
            rw [flipSym_to_qOne (y.1 t) hne_star] at hflip0
            exact absurd hflip0 (by decide)
        · have hnotSy : t ∉ Sy := (Finset.mem_sdiff.mp (hW_sub htW)).2
          have hystar : y.1 t = qStar := by
            by_contra hne
            exact hnotSy (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hne⟩)
          have hfstar : flipQuery y.1 (mkPhi d) t = qStar :=
            (flipSym_eq_qStar_iff (y.1 t) (mkPhi d t)).mpr hystar
          rw [hfstar] at hflip0
          exact absurd hflip0 (by decide)
      · intro htA
        have htS : t ∈ d.1.1 := hA0_sub htA
        have hne_star : y.1 t ≠ qStar := (Finset.mem_filter.mp (hS_sub htS)).2
        refine ⟨Finset.mem_union_left _ htS, ?_⟩
        dsimp only [flipQuery, mkPhi]
        simp only [htS, ↓reduceDIte, htA, ↓reduceIte]
        exact flipSym_to_qZero (y.1 t) hne_star
    have hA1_eq : ∀ d : Dom, tcA1 (mkBbar d).1 (flipQuery y.1 (mkPhi d)) = d.1.1 \ d.2.2.1.1 := by
      intro d
      obtain ⟨hS_sub, _⟩ := Finset.mem_powersetCard.mp d.1.2
      obtain ⟨hW_sub, _⟩ := Finset.mem_powersetCard.mp d.2.1.2
      ext t
      simp only [tcA1, Finset.mem_filter, Finset.mem_sdiff]
      constructor
      · rintro ⟨ht_un, hflip1⟩
        rcases Finset.mem_union.mp ht_un with htS | htW
        · refine ⟨htS, fun htA ↦ ?_⟩
          have hne_star : y.1 t ≠ qStar := (Finset.mem_filter.mp (hS_sub htS)).2
          dsimp only [flipQuery, mkPhi] at hflip1
          simp only [htS, ↓reduceDIte, htA, ↓reduceIte] at hflip1
          rw [flipSym_to_qZero (y.1 t) hne_star] at hflip1
          exact absurd hflip1 (by decide)
        · have hnotSy : t ∉ Sy := (Finset.mem_sdiff.mp (hW_sub htW)).2
          have hystar : y.1 t = qStar := by
            by_contra hne
            exact hnotSy (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hne⟩)
          have hfstar : flipQuery y.1 (mkPhi d) t = qStar :=
            (flipSym_eq_qStar_iff (y.1 t) (mkPhi d t)).mpr hystar
          rw [hfstar] at hflip1
          exact absurd hflip1 (by decide)
      · rintro ⟨htS, htnotA⟩
        have hne_star : y.1 t ≠ qStar := (Finset.mem_filter.mp (hS_sub htS)).2
        refine ⟨Finset.mem_union_left _ htS, ?_⟩
        dsimp only [flipQuery, mkPhi]
        simp only [htS, ↓reduceDIte, htnotA, ↓reduceIte]
        exact flipSym_to_qOne (y.1 t) hne_star
    let emb : Dom ↪ {v : VType // R y v} :=
      { toFun := fun d ↦ ⟨(mkBbar d, mkPhi d), by
          obtain ⟨hA0_sub, hA0_card⟩ := Finset.mem_powersetCard.mp d.2.2.1.2
          have hS_card : d.1.1.card = 2 * A := (Finset.mem_powersetCard.mp d.1.2).2
          dsimp only [R]
          rw [hA0_eq d, hA1_eq d, hA0_card, Finset.card_sdiff,
            Finset.inter_eq_left.mpr hA0_sub, hS_card, hA0_card]
          omega⟩
        inj' := by
          intro d₁ d₂ heq
          have hpair := Subtype.mk.inj heq
          have hBbar_eq : (mkBbar d₁).1 = (mkBbar d₂).1 :=
            congrArg Subtype.val (Prod.mk.inj hpair).1
          have hPhi_eq : mkPhi d₁ = mkPhi d₂ := (Prod.mk.inj hpair).2
          have hinter_Sy : ∀ d : Dom, (mkBbar d).1 ∩ Sy = d.1.1 := by
            intro d
            obtain ⟨hS_sub, _⟩ := Finset.mem_powersetCard.mp d.1.2
            obtain ⟨hW_sub, _⟩ := Finset.mem_powersetCard.mp d.2.1.2
            ext x
            simp only [mkBbar, Finset.mem_inter, Finset.mem_union]
            constructor
            · rintro ⟨hxS | hxW, hxSy⟩
              · exact hxS
              · exact absurd hxSy (Finset.mem_sdiff.mp (hW_sub hxW)).2
            · intro hxS
              exact ⟨Or.inl hxS, hS_sub hxS⟩
          have hinter_Wy : ∀ d : Dom, (mkBbar d).1 ∩ Wy = d.2.1.1 := by
            intro d
            obtain ⟨hS_sub, _⟩ := Finset.mem_powersetCard.mp d.1.2
            obtain ⟨hW_sub, _⟩ := Finset.mem_powersetCard.mp d.2.1.2
            ext x
            simp only [mkBbar, Finset.mem_inter, Finset.mem_union]
            constructor
            · rintro ⟨hxS | hxW, hxWy⟩
              · exact absurd (hS_sub hxS) (Finset.mem_sdiff.mp hxWy).2
              · exact hxW
            · intro hxW
              exact ⟨Or.inr hxW, hW_sub hxW⟩
          have h1S := hinter_Sy d₁
          have h2S := hinter_Sy d₂
          have h1W := hinter_Wy d₁
          have h2W := hinter_Wy d₂
          have h1A := hA0_eq d₁
          have h2A := hA0_eq d₂
          rcases d₁ with ⟨S₁, ⟨W₁, A0₁, φ₁⟩⟩
          rcases d₂ with ⟨S₂, ⟨W₂, A0₂, φ₂⟩⟩
          dsimp only at h1S h2S h1W h2W h1A h2A
          have hS_eq : S₁ = S₂ := Subtype.ext (by rw [← h1S, hBbar_eq, h2S])
          subst hS_eq
          have hW_eq : W₁ = W₂ := Subtype.ext (by rw [← h1W, hBbar_eq, h2W])
          have hA_eq : A0₁ = A0₂ := Subtype.ext (by rw [← h1A, hBbar_eq, hPhi_eq, h2A])
          have hφ_eq : φ₁ = φ₂ := by
            funext u
            have hu_not : u.1 ∉ S₁.1 := (Finset.mem_sdiff.mp u.2).2
            have hv := congrFun hPhi_eq u.1
            dsimp only [mkPhi] at hv
            simp only [hu_not, ↓reduceDIte] at hv
            exact hv
          subst hW_eq hA_eq hφ_eq
          rfl }
    have hle := Fintype.card_le_of_embedding emb
    rw [hDom_card, Fintype.card_subtype] at hle
    exact hle
  let q : ℝ := (c_cnt : ℝ) / (Fintype.card VType : ℝ)
  have hq0 : 0 < q := by
    dsimp only [q]
    have hc_r : (0 : ℝ) < (c_cnt : ℝ) := by exact_mod_cast (by omega : 0 < c_cnt)
    have hV_r : (0 : ℝ) < (Fintype.card VType : ℝ) := by exact_mod_cast hV_pos
    positivity
  have hq_le1 : q ≤ 1 := by
    dsimp only [q]
    rw [div_le_one (by exact_mod_cast hV_pos)]
    have hy₀ : UType :=
      ⟨fun i ↦ if i.val < S then qZero else qStar, by
        have heq : specPos (fun i : Fin k ↦ if i.val < S then qZero else qStar) =
            (Finset.univ : Finset (Fin S)).map
              ⟨fun j ↦ ⟨j.val, lt_trans j.isLt hSk⟩, fun j₁ j₂ h ↦ Fin.ext (Fin.mk.inj h)⟩ := by
          ext i
          simp only [specPos, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
          constructor
          · intro hne
            split_ifs at hne with hiS
            · exact ⟨⟨i.val, hiS⟩, Fin.ext rfl⟩
            · exact absurd rfl hne
          · rintro ⟨j, rfl⟩
            change (if j.val < S then qZero else qStar) ≠ qStar
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd j.isLt h)]
            decide
        rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]⟩
    have hc_le_V : c_cnt ≤ Fintype.card VType :=
      le_trans (hcov hy₀) ((Finset.card_filter_le _ _).trans_eq Finset.card_univ)
    exact_mod_cast hc_le_V
  let L_exp : ℝ := 2 * (k : ℝ)
  have hU_exp : (Fintype.card UType : ℝ) ≤ Real.exp L_exp := by
    have hcard_le : Fintype.card UType ≤ 3 ^ k := by
      calc
        Fintype.card UType ≤ Fintype.card (Query k) := Fintype.card_subtype_le _
        _ = 3 ^ k := by simp [Query]
    calc
      (Fintype.card UType : ℝ) ≤ ((3 ^ k : ℕ) : ℝ) := by exact_mod_cast hcard_le
      _ = Real.exp ((k : ℝ) * Real.log 3) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
          Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3), mul_comm]
      _ ≤ Real.exp L_exp := by
        rw [Real.exp_le_exp]
        dsimp only [L_exp]
        have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        nlinarith [log_three_lt_two]
  let M_F : ℕ := Nat.floor (L_exp / q) + 1
  have hMF1 : 1 ≤ M_F := by omega
  have hMF_gt : L_exp < q * (M_F : ℝ) := by
    have hlt : L_exp / q < (M_F : ℝ) := by
      dsimp only [M_F]
      rw [Nat.cast_add, Nat.cast_one]
      exact Nat.lt_floor_add_one _
    rwa [div_lt_iff₀ hq0, mul_comm] at hlt
  obtain ⟨F, hF⟩ := exists_cover_of_prob R c_cnt M_F q L_exp hc_pos hcov hq0 (le_refl q)
    hU_exp hMF_gt
  refine ⟨M_F, F, hMF1, ?_, hF⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
  have hs_pos : 0 < s := by
    dsimp only [s]
    have : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (by omega : 0 < S)
    positivity
  have h1s_pos : 0 < 1 - s := by
    dsimp only [s]
    rw [sub_pos, div_lt_one hk_pos]
    exact_mod_cast hSk
  have h1s_eq : 1 - s = ((k - S : ℕ) : ℝ) / (k : ℝ) := by
    dsimp only [s]
    rw [Nat.cast_sub (le_of_lt hSk)]
    field_simp
  have hc2a_eq : c_rat - 2 * a = ((C_sz - 2 * A : ℕ) : ℝ) / (k : ℝ) := by
    dsimp only [c_rat, a]
    rw [Nat.cast_sub (by omega : 2 * A ≤ C_sz)]
    push_cast
    field_simp
  have hch_kC : (Nat.choose k C_sz : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) * binEnt c_rat) :=
    choose_le_two_pow_binEnt k C_sz hk1 hCk
  have hch_S2A :
      (2 : ℝ) ^ ((k : ℝ) * hc s (2 * a)) ≤ ((k + 1 : ℕ) : ℝ) * (Nat.choose S (2 * A) : ℝ) := by
    have hraw := two_pow_binEnt_le_mul_choose S (2 * A) (by omega)
    have hhc : (k : ℝ) * hc s (2 * a) = (S : ℝ) * binEnt (((2 * A : ℕ) : ℝ) / (S : ℝ)) := by
      have h2a_nn : 0 ≤ 2 * a := by dsimp only [a]; positivity
      have h2a_le : 2 * a ≤ s := by
        have h2a_eq : 2 * a = ((2 * A : ℕ) : ℝ) / (k : ℝ) := by
          dsimp only [a]; push_cast; ring
        rw [h2a_eq]
        dsimp only [s]
        exact div_le_div_of_nonneg_right (by exact_mod_cast (le_of_lt h2AS)) (le_of_lt hk_pos)
      rw [hc_eq_mul_binEnt hs_pos h2a_nn h2a_le]
      have hratio : (2 * a) / s = ((2 * A : ℕ) : ℝ) / (S : ℝ) := by
        dsimp only [a, s]
        have hS_ne : (S : ℝ) ≠ 0 := by exact_mod_cast (by omega : S ≠ 0)
        push_cast
        field_simp
      rw [hratio]
      dsimp only [s]
      field_simp
    rw [hhc]
    refine le_trans hraw ?_
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    exact_mod_cast (by omega : S + 1 ≤ k + 1)
  have hch_kSC :
      (2 : ℝ) ^ ((k : ℝ) * hc (1 - s) (c_rat - 2 * a)) ≤
        ((k + 1 : ℕ) : ℝ) * (Nat.choose (k - S) (C_sz - 2 * A) : ℝ) := by
    have hraw := two_pow_binEnt_le_mul_choose (k - S) (C_sz - 2 * A) (by omega)
    have hhc : (k : ℝ) * hc (1 - s) (c_rat - 2 * a) =
        ((k - S : ℕ) : ℝ) * binEnt (((C_sz - 2 * A : ℕ) : ℝ) / ((k - S : ℕ) : ℝ)) := by
      have hnn : 0 ≤ c_rat - 2 * a := by rw [hc2a_eq]; positivity
      have hle : c_rat - 2 * a ≤ 1 - s := by
        rw [hc2a_eq, h1s_eq]
        exact div_le_div_of_nonneg_right (by exact_mod_cast (le_of_lt hCkS)) (le_of_lt hk_pos)
      rw [hc_eq_mul_binEnt h1s_pos hnn hle]
      have hratio : (c_rat - 2 * a) / (1 - s) =
          ((C_sz - 2 * A : ℕ) : ℝ) / ((k - S : ℕ) : ℝ) := by
        rw [hc2a_eq, h1s_eq]
        have hkS_ne : ((k - S : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : k - S ≠ 0)
        field_simp
      rw [hratio, h1s_eq]
      field_simp
    rw [hhc]
    refine le_trans hraw ?_
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    exact_mod_cast (by omega : k - S + 1 ≤ k + 1)
  have hch_2AA :
      ((2 : ℝ) ^ (2 * A)) ≤ ((k + 1 : ℕ) : ℝ) * (Nat.choose (2 * A) A : ℝ) := by
    refine le_trans (two_pow_two_mul_le_mul_central_choose A) ?_
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    exact_mod_cast (by omega : 2 * A + 1 ≤ k + 1)
  have hq_inv :
      1 / q ≤ ((k + 1 : ℕ) : ℝ) ^ 3 * (2 : ℝ) ^ ((k : ℝ) * tcKappa a c_rat s) := by
    have h1q_eq : 1 / q =
        ((Nat.choose k C_sz : ℝ) * (2 : ℝ) ^ (2 * A)) /
          ((Nat.choose S (2 * A) : ℝ) * (Nat.choose (k - S) (C_sz - 2 * A) : ℝ) *
            (Nat.choose (2 * A) A : ℝ)) := by
      dsimp only [q, c_cnt]
      rw [hcardV]
      have hpow_split : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - 2 * A) * (2 : ℝ) ^ (2 * A) := by
        rw [← pow_add, Nat.sub_add_cancel (by omega : 2 * A ≤ k)]
      push_cast
      rw [hpow_split]
      have h2rem_ne : ((2 : ℝ) ^ (k - 2 * A)) ≠ 0 := by positivity
      field_simp
    rw [h1q_eq]
    have hden_pos :
        (0 : ℝ) < (Nat.choose S (2 * A) : ℝ) * (Nat.choose (k - S) (C_sz - 2 * A) : ℝ) *
          (Nat.choose (2 * A) A : ℝ) := by
      have h1 : 0 < Nat.choose S (2 * A) := Nat.choose_pos (by omega)
      have h2 : 0 < Nat.choose (k - S) (C_sz - 2 * A) := Nat.choose_pos (by omega)
      have h3 : 0 < Nat.choose (2 * A) A := Nat.choose_pos (by omega)
      positivity
    rw [div_le_iff₀ hden_pos]
    have hprod_low :
        (2 : ℝ) ^ ((k : ℝ) * hc s (2 * a)) *
            (2 : ℝ) ^ ((k : ℝ) * hc (1 - s) (c_rat - 2 * a)) *
            ((2 : ℝ) ^ (2 * A)) ≤
          (((k + 1 : ℕ) : ℝ) ^ 3) *
            ((Nat.choose S (2 * A) : ℝ) * (Nat.choose (k - S) (C_sz - 2 * A) : ℝ) *
              (Nat.choose (2 * A) A : ℝ)) := by
      have h12 := mul_le_mul hch_S2A hch_kSC (by positivity) (by positivity)
      have h123 := mul_le_mul h12 hch_2AA (by positivity) (by positivity)
      refine le_trans h123 (le_of_eq ?_)
      ring
    have hmul1 := mul_le_mul hch_kC hprod_low (by positivity) (by positivity)
    have hmul2 := mul_le_mul_of_nonneg_right hmul1
      (by positivity : (0 : ℝ) ≤
        (2 : ℝ) ^ (-((k : ℝ) * hc s (2 * a)) - (k : ℝ) * hc (1 - s) (c_rat - 2 * a)))
    have hlhs_eq :
        (Nat.choose k C_sz : ℝ) *
            ((2 : ℝ) ^ ((k : ℝ) * hc s (2 * a)) *
              (2 : ℝ) ^ ((k : ℝ) * hc (1 - s) (c_rat - 2 * a)) * ((2 : ℝ) ^ (2 * A))) *
            (2 : ℝ) ^ (-((k : ℝ) * hc s (2 * a)) - (k : ℝ) * hc (1 - s) (c_rat - 2 * a)) =
          (Nat.choose k C_sz : ℝ) * (2 : ℝ) ^ (2 * A) := by
      have hcancel :
          (2 : ℝ) ^ ((k : ℝ) * hc s (2 * a)) *
              (2 : ℝ) ^ ((k : ℝ) * hc (1 - s) (c_rat - 2 * a)) *
              (2 : ℝ) ^ (-((k : ℝ) * hc s (2 * a)) - (k : ℝ) * hc (1 - s) (c_rat - 2 * a)) = 1 := by
        rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
        have hz : (k : ℝ) * hc s (2 * a) + (k : ℝ) * hc (1 - s) (c_rat - 2 * a) +
            (-((k : ℝ) * hc s (2 * a)) - (k : ℝ) * hc (1 - s) (c_rat - 2 * a)) = 0 := by ring
        rw [hz, Real.rpow_zero]
      calc
        (Nat.choose k C_sz : ℝ) *
            ((2 : ℝ) ^ ((k : ℝ) * hc s (2 * a)) *
              (2 : ℝ) ^ ((k : ℝ) * hc (1 - s) (c_rat - 2 * a)) * ((2 : ℝ) ^ (2 * A))) *
            (2 : ℝ) ^ (-((k : ℝ) * hc s (2 * a)) - (k : ℝ) * hc (1 - s) (c_rat - 2 * a))
            = (Nat.choose k C_sz : ℝ) * ((2 : ℝ) ^ (2 * A)) *
                ((2 : ℝ) ^ ((k : ℝ) * hc s (2 * a)) *
                  (2 : ℝ) ^ ((k : ℝ) * hc (1 - s) (c_rat - 2 * a)) *
                  (2 : ℝ) ^ (-((k : ℝ) * hc s (2 * a)) - (k : ℝ) * hc (1 - s) (c_rat - 2 * a))) := by
              ring
        _ = (Nat.choose k C_sz : ℝ) * (2 : ℝ) ^ (2 * A) := by rw [hcancel, mul_one]
    have hrhs_eq :
        (2 : ℝ) ^ ((k : ℝ) * binEnt c_rat) *
            ((((k + 1 : ℕ) : ℝ) ^ 3) *
              ((Nat.choose S (2 * A) : ℝ) * (Nat.choose (k - S) (C_sz - 2 * A) : ℝ) *
                (Nat.choose (2 * A) A : ℝ))) *
            (2 : ℝ) ^ (-((k : ℝ) * hc s (2 * a)) - (k : ℝ) * hc (1 - s) (c_rat - 2 * a)) =
          ((k + 1 : ℕ) : ℝ) ^ 3 * (2 : ℝ) ^ ((k : ℝ) * tcKappa a c_rat s) *
            ((Nat.choose S (2 * A) : ℝ) * (Nat.choose (k - S) (C_sz - 2 * A) : ℝ) *
              (Nat.choose (2 * A) A : ℝ)) := by
      have hexp_eq :
          (2 : ℝ) ^ ((k : ℝ) * binEnt c_rat) *
              (2 : ℝ) ^ (-((k : ℝ) * hc s (2 * a)) - (k : ℝ) * hc (1 - s) (c_rat - 2 * a)) =
            (2 : ℝ) ^ ((k : ℝ) * tcKappa a c_rat s) := by
        rw [← Real.rpow_add (by norm_num)]
        congr 1
        unfold tcKappa
        ring
      calc
        (2 : ℝ) ^ ((k : ℝ) * binEnt c_rat) *
            ((((k + 1 : ℕ) : ℝ) ^ 3) *
              ((Nat.choose S (2 * A) : ℝ) * (Nat.choose (k - S) (C_sz - 2 * A) : ℝ) *
                (Nat.choose (2 * A) A : ℝ))) *
            (2 : ℝ) ^ (-((k : ℝ) * hc s (2 * a)) - (k : ℝ) * hc (1 - s) (c_rat - 2 * a))
            = ((k + 1 : ℕ) : ℝ) ^ 3 *
                ((2 : ℝ) ^ ((k : ℝ) * binEnt c_rat) *
                  (2 : ℝ) ^ (-((k : ℝ) * hc s (2 * a)) - (k : ℝ) * hc (1 - s) (c_rat - 2 * a))) *
                ((Nat.choose S (2 * A) : ℝ) * (Nat.choose (k - S) (C_sz - 2 * A) : ℝ) *
                  (Nat.choose (2 * A) A : ℝ)) := by ring
        _ = ((k + 1 : ℕ) : ℝ) ^ 3 * (2 : ℝ) ^ ((k : ℝ) * tcKappa a c_rat s) *
              ((Nat.choose S (2 * A) : ℝ) * (Nat.choose (k - S) (C_sz - 2 * A) : ℝ) *
                (Nat.choose (2 * A) A : ℝ)) := by rw [hexp_eq]
    rwa [hlhs_eq, hrhs_eq] at hmul2
  have hfl : (Nat.floor (L_exp / q) : ℝ) ≤ L_exp / q :=
    Nat.floor_le (div_nonneg (by dsimp only [L_exp]; positivity) (le_of_lt hq0))
  have h1q : 1 ≤ 1 / q := one_le_one_div hq0 hq_le1
  have hMF_q : (M_F : ℝ) ≤ 3 * ((k + 1 : ℕ) : ℝ) * (1 / q) := by
    dsimp only [M_F, L_exp] at hfl ⊢
    have h2k1 : 2 * (k : ℝ) + 1 ≤ 3 * ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hdiv_eq : 2 * (k : ℝ) / q = 2 * (k : ℝ) * (1 / q) := by ring
    rw [Nat.cast_add, Nat.cast_one]
    have hstep1 : (Nat.floor (2 * (k : ℝ) / q) : ℝ) + 1 ≤ (2 * (k : ℝ) + 1) * (1 / q) := by
      linarith
    have h1q_nn : 0 ≤ 1 / q := by positivity
    exact le_trans hstep1 (mul_le_mul_of_nonneg_right h2k1 h1q_nn)
  calc
    (M_F : ℝ) ≤ 3 * ((k + 1 : ℕ) : ℝ) * (1 / q) := hMF_q
    _ ≤ 3 * ((k + 1 : ℕ) : ℝ) *
          (((k + 1 : ℕ) : ℝ) ^ 3 * (2 : ℝ) ^ ((k : ℝ) * tcKappa a c_rat s)) :=
      mul_le_mul_of_nonneg_left hq_inv (by positivity)
    _ = 3 * ((k + 1 : ℕ) : ℝ) ^ 4 * (2 : ℝ) ^ ((k : ℝ) * tcKappa a c_rat s) := by ring

/-! ### Part C: Factored Raw Two-Cover Colored Circuit & Degree Lemmas -/

abbrev TcColor (A : ℕ) : Type :=
  Σ j_idx : Fin (A + 1), Fin (A + j_idx.val + 1)

theorem tcColor_card_le (A k : ℕ) (hAk : 2 * A ≤ k) :
    Fintype.card (TcColor A) ≤ (k + 1) ^ 2 := by
  dsimp only [TcColor]
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  calc
    (∑ j_idx : Fin (A + 1), (A + j_idx.val + 1)) ≤ ∑ _j_idx : Fin (A + 1), (k + 1) := by
      refine Finset.sum_le_sum fun j_idx _ ↦ ?_
      have := j_idx.isLt
      omega
    _ = (A + 1) * (k + 1) := by simp
    _ ≤ (k + 1) * (k + 1) := Nat.mul_le_mul_right (k + 1) (by omega)
    _ = (k + 1) ^ 2 := (sq (k + 1)).symm

private structure TcCoverBundle (k S A C_sz : ℕ) where
  M_F : ℕ
  Bbar : Fin M_F → Finset (Fin k)
  φ : Fin M_F → BinStr k
  hBbar_card : ∀ i, (Bbar i).card = C_sz
  ownerF : SliceQuery k S → Fin M_F
  hownerF_A0 : ∀ y, (tcA0 (Bbar (ownerF y)) (flipQuery y.1 (φ (ownerF y)))).card = A
  hownerF_A1 : ∀ y, (tcA1 (Bbar (ownerF y)) (flipQuery y.1 (φ (ownerF y)))).card = A
  M_Q : Fin M_F → Fin (A + 1) → ℕ
  Q_fam : ∀ (i : Fin M_F) (j_idx : Fin (A + 1)),
    Fin (M_Q i j_idx) → ↥(Finset.powersetCard (2 * (A + j_idx.val)) (Bbar i))
  ownerQ : ∀ (i : Fin M_F) (j_idx : Fin (A + 1)),
    ↥(Finset.powersetCard (A + j_idx.val) (Bbar i)) → Fin (M_Q i j_idx)
  hownerQ_sub : ∀ (i : Fin M_F) (j_idx : Fin (A + 1))
    (U : ↥(Finset.powersetCard (A + j_idx.val) (Bbar i))),
    U.1 ⊆ (Q_fam i j_idx (ownerQ i j_idx U)).1

private def TcCoverBundle.BSet {k S A C_sz : ℕ} (D : TcCoverBundle k S A C_sz)
    (i : Fin D.M_F) : Finset (Fin k) :=
  Finset.univ \ D.Bbar i

private theorem TcCoverBundle.BSet_card {k S A C_sz : ℕ} (D : TcCoverBundle k S A C_sz)
    (B_sz : ℕ) (hBC : B_sz + C_sz = k) (i : Fin D.M_F) :
    (D.BSet i).card = B_sz := by
  dsimp only [TcCoverBundle.BSet]
  rw [Finset.card_sdiff, Finset.card_univ, Fintype.card_fin,
    Finset.inter_eq_left.mpr (Finset.subset_univ _), D.hBbar_card i]
  omega

private abbrev TcSigmaQ {k S A C_sz : ℕ} (D : TcCoverBundle k S A C_sz)
    (i : Fin D.M_F) (j_idx : Fin (A + 1)) (r : Fin (D.M_Q i j_idx)) (t : ℕ) : Type :=
  {σ_Q : ↥((D.Q_fam i j_idx r).1) → Fin 2 //
    (Finset.univ.filter (fun q ↦ σ_Q q = 0)).card = t}

private abbrev TcMidRaw {k S A C_sz : ℕ} (D : TcCoverBundle k S A C_sz)
    (c : TcColor A) : Type :=
  Σ (i : Fin D.M_F) (r : Fin (D.M_Q i c.1)),
    (↥(D.BSet i) → Fin 2) × TcSigmaQ D i c.1 r (A + c.1.val + c.2.val)

open scoped Classical in
private noncomputable def tcRawSub {k S A C_sz : ℕ} (D : TcCoverBundle k S A C_sz)
    (c : TcColor A) : GenCircuit (BinStr k) (SliceQuery k S) where
  Mid := TcMidRaw D c
  fintypeMid := inferInstance
  L := fun x g ↦
    if (∀ b : ↥(D.BSet g.1), flipBit (x b.1) (D.φ g.1 b.1) = g.2.2.1 b) ∧
       (∀ q : ↥((D.Q_fam g.1 c.1 g.2.1).1), flipBit (x q.1) (D.φ g.1 q.1) = g.2.2.2.1 q)
    then 1 else 0
  R := fun g y ↦
    if g.1 = D.ownerF y then
      let y' := (flipSliceQuery y (D.φ g.1)).1
      if ∀ b : ↥(D.BSet g.1), y' b.1 = qStar ∨ (g.2.2.1 b).val = (y' b.1).val then
        ∑ U ∈ (Finset.powersetCard (A + c.1.val) (D.Bbar g.1)).attach,
          if D.ownerQ g.1 c.1 U = g.2.1 ∧
             (∀ u ∈ U.1, ∀ hq : u ∈ (D.Q_fam g.1 c.1 g.2.1).1, g.2.2.2.1 ⟨u, hq⟩ = 0) ∧
             tcA0 (D.Bbar g.1) y' ⊆ U.1 ∧ U.1 ⊆ tcA0 (D.Bbar g.1) y' ∪ tcA1 (D.Bbar g.1) y'
          then (-1 : ℤ) ^ (U.1 ∩ tcA1 (D.Bbar g.1) y').card
          else 0
      else 0
    else 0

private theorem tcRawSub_eval_sum {k S A C_sz : ℕ} (D : TcCoverBundle k S A C_sz)
    (x : BinStr k) (y : SliceQuery k S) :
    (∑ c : TcColor A, (tcRawSub D c).eval x y) = sliceTarget k S x y := by
  classical
  let i₀ := D.ownerF y
  let x' := flipStr x (D.φ i₀)
  let y' := flipSliceQuery y (D.φ i₀)
  have hA0_card : (tcA0 (D.Bbar i₀) y'.1).card = A := D.hownerF_A0 y
  have hA1_card : (tcA1 (D.Bbar i₀) y'.1).card = A := D.hownerF_A1 y
  have heval_c : ∀ c : TcColor A,
      (tcRawSub D c).eval x y =
        (if ∀ b : ↥(D.BSet i₀), y'.1 b.1 = qStar ∨ (x' b.1).val = (y'.1 b.1).val then (1 : ℤ) else 0) *
          ∑ r : Fin (D.M_Q i₀ c.1),
            if (tcZeros (D.Q_fam i₀ c.1 r).1 x').card = A + c.1.val + c.2.val then
              ∑ U ∈ (Finset.powersetCard (A + c.1.val) (D.Bbar i₀)).attach,
                if D.ownerQ i₀ c.1 U = r ∧
                   U.1 ⊆ tcZeros (D.Bbar i₀) x' ∧
                   tcA0 (D.Bbar i₀) y'.1 ⊆ U.1 ∧ U.1 ⊆ tcA0 (D.Bbar i₀) y'.1 ∪ tcA1 (D.Bbar i₀) y'.1
                then (-1 : ℤ) ^ (U.1 ∩ tcA1 (D.Bbar i₀) y'.1).card
                else 0
            else 0 := by
    intro c
    unfold GenCircuit.eval tcRawSub
    dsimp only [TcMidRaw]
    rw [Fintype.sum_sigma]
    rw [Finset.sum_eq_single i₀]
    · rw [Fintype.sum_sigma, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Fintype.sum_prod_type]
      let σB₀ : ↥(D.BSet i₀) → Fin 2 := fun b ↦ x' b.1
      rw [Finset.sum_eq_single σB₀]
      · have hB_cond : ∀ b : ↥(D.BSet i₀), flipBit (x b.1) (D.φ i₀ b.1) = σB₀ b := fun _ ↦ rfl
        let σQ_raw : ↥((D.Q_fam i₀ c.1 r).1) → Fin 2 := fun q ↦ x' q.1
        have hcard_z :
            (Finset.univ.filter (fun q ↦ σQ_raw q = 0)).card =
              (tcZeros (D.Q_fam i₀ c.1 r).1 x').card := by
          let embQ : ↥((D.Q_fam i₀ c.1 r).1) ↪ Fin k := ⟨Subtype.val, Subtype.val_injective⟩
          rw [← Finset.card_map embQ]
          congr 1
          ext t
          simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, tcZeros,
            embQ, σQ_raw]
          constructor
          · rintro ⟨⟨t', ht'⟩, hx0, rfl⟩
            exact ⟨ht', hx0⟩
          · rintro ⟨ht', hx0⟩
            exact ⟨⟨t, ht'⟩, hx0, rfl⟩
        by_cases hzt : (tcZeros (D.Q_fam i₀ c.1 r).1 x').card = A + c.1.val + c.2.val
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hzt h)]
          let σQ₀ : TcSigmaQ D i₀ c.1 r (A + c.1.val + c.2.val) :=
            ⟨σQ_raw, hcard_z.trans hzt⟩
          rw [Finset.sum_eq_single σQ₀]
          · have hQ_cond : ∀ q : ↥((D.Q_fam i₀ c.1 r).1),
                flipBit (x q.1) (D.φ i₀ q.1) = σQ₀.1 q := fun _ ↦ rfl
            have hL1 :
                (if (∀ b : ↥(D.BSet i₀), flipBit (x b.1) (D.φ i₀ b.1) = σB₀ b) ∧
                    (∀ q : ↥((D.Q_fam i₀ c.1 r).1), flipBit (x q.1) (D.φ i₀ q.1) = σQ₀.1 q)
                 then (1 : ℤ) else 0) = 1 :=
              ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hB_cond, hQ_cond⟩ h)
            rw [hL1, one_mul, ite_eq_left_iff.mpr (fun h ↦ absurd (rfl : i₀ = D.ownerF y) h)]
            by_cases hmB : ∀ b : ↥(D.BSet i₀), y'.1 b.1 = qStar ∨ (σB₀ b).val = (y'.1 b.1).val
            · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmB h),
                ite_eq_left_iff.mpr (fun h ↦ absurd hmB h), one_mul]
              refine Finset.sum_congr rfl fun U _ ↦ ?_
              by_cases how : D.ownerQ i₀ c.1 U = r
              · have hQ_eq : (D.Q_fam i₀ c.1 (D.ownerQ i₀ c.1 U)).1 = (D.Q_fam i₀ c.1 r).1 :=
                  congrArg (fun idx ↦ (D.Q_fam i₀ c.1 idx).1) how
                have hUQ : U.1 ⊆ (D.Q_fam i₀ c.1 r).1 := by
                  rw [← hQ_eq]; exact D.hownerQ_sub i₀ c.1 U
                have hUB : U.1 ⊆ D.Bbar i₀ := (Finset.mem_powersetCard.mp U.2).1
                have hzero_iff :
                    (∀ u ∈ U.1, ∀ hq : u ∈ (D.Q_fam i₀ c.1 r).1, σQ₀.1 ⟨u, hq⟩ = 0) ↔
                      U.1 ⊆ tcZeros (D.Bbar i₀) x' := by
                  constructor
                  · intro hz u hu
                    exact Finset.mem_filter.mpr ⟨hUB hu, hz u hu (hUQ hu)⟩
                  · intro hsub u hu _
                    exact (Finset.mem_filter.mp (hsub hu)).2
                by_cases hcond : U.1 ⊆ tcZeros (D.Bbar i₀) x' ∧
                    tcA0 (D.Bbar i₀) y'.1 ⊆ U.1 ∧ U.1 ⊆ tcA0 (D.Bbar i₀) y'.1 ∪ tcA1 (D.Bbar i₀) y'.1
                · have hcondL : D.ownerQ i₀ c.1 U = r ∧
                      (∀ u ∈ U.1, ∀ hq : u ∈ (D.Q_fam i₀ c.1 r).1, σQ₀.1 ⟨u, hq⟩ = 0) ∧
                      tcA0 (D.Bbar i₀) y'.1 ⊆ U.1 ∧ U.1 ⊆ tcA0 (D.Bbar i₀) y'.1 ∪ tcA1 (D.Bbar i₀) y'.1 :=
                    ⟨how, hzero_iff.mpr hcond.1, hcond.2⟩
                  have hcondR : D.ownerQ i₀ c.1 U = r ∧
                      U.1 ⊆ tcZeros (D.Bbar i₀) x' ∧
                      tcA0 (D.Bbar i₀) y'.1 ⊆ U.1 ∧ U.1 ⊆ tcA0 (D.Bbar i₀) y'.1 ∪ tcA1 (D.Bbar i₀) y'.1 :=
                    ⟨how, hcond⟩
                  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcondL h),
                    ite_eq_left_iff.mpr (fun h ↦ absurd hcondR h)]
                · have hnL : ¬ (D.ownerQ i₀ c.1 U = r ∧
                      (∀ u ∈ U.1, ∀ hq : u ∈ (D.Q_fam i₀ c.1 r).1, σQ₀.1 ⟨u, hq⟩ = 0) ∧
                      tcA0 (D.Bbar i₀) y'.1 ⊆ U.1 ∧ U.1 ⊆ tcA0 (D.Bbar i₀) y'.1 ∪ tcA1 (D.Bbar i₀) y'.1) :=
                    fun h ↦ hcond ⟨hzero_iff.mp h.2.1, h.2.2⟩
                  have hnR : ¬ (D.ownerQ i₀ c.1 U = r ∧
                      U.1 ⊆ tcZeros (D.Bbar i₀) x' ∧
                      tcA0 (D.Bbar i₀) y'.1 ⊆ U.1 ∧ U.1 ⊆ tcA0 (D.Bbar i₀) y'.1 ∪ tcA1 (D.Bbar i₀) y'.1) :=
                    fun h ↦ hcond h.2
                  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnL),
                    ite_eq_right_iff.mpr (fun h ↦ absurd h hnR)]
              · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.1 how),
                  ite_eq_right_iff.mpr (fun h ↦ absurd h.1 how)]
            · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmB),
                ite_eq_right_iff.mpr (fun h ↦ absurd h hmB), zero_mul]
          · intro σQ _ hne
            have hnotQ : ¬ ∀ q : ↥((D.Q_fam i₀ c.1 r).1),
                flipBit (x q.1) (D.φ i₀ q.1) = σQ.1 q := by
              intro hall
              apply hne
              apply Subtype.ext
              funext q
              exact (hall q).symm
            have hL0 :
                (if (∀ b : ↥(D.BSet i₀), flipBit (x b.1) (D.φ i₀ b.1) = σB₀ b) ∧
                    (∀ q : ↥((D.Q_fam i₀ c.1 r).1), flipBit (x q.1) (D.φ i₀ q.1) = σQ.1 q)
                 then (1 : ℤ) else 0) = 0 :=
              ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hnotQ)
            rw [hL0, zero_mul]
          · intro hmem
            exact absurd (Finset.mem_univ σQ₀) hmem
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hzt), mul_zero]
          refine Finset.sum_eq_zero fun σQ _ ↦ ?_
          have hnotQ : ¬ ∀ q : ↥((D.Q_fam i₀ c.1 r).1),
              flipBit (x q.1) (D.φ i₀ q.1) = σQ.1 q := by
            intro hall
            have hfun : σQ.1 = σQ_raw := funext fun q ↦ (hall q).symm
            have hc_eq : (Finset.univ.filter (fun q ↦ σQ.1 q = 0)).card =
                (tcZeros (D.Q_fam i₀ c.1 r).1 x').card := by
              rw [hfun, hcard_z]
            exact hzt (hc_eq.symm.trans σQ.2)
          have hL0 :
              (if (∀ b : ↥(D.BSet i₀), flipBit (x b.1) (D.φ i₀ b.1) = σB₀ b) ∧
                  (∀ q : ↥((D.Q_fam i₀ c.1 r).1), flipBit (x q.1) (D.φ i₀ q.1) = σQ.1 q)
               then (1 : ℤ) else 0) = 0 :=
            ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hnotQ)
          rw [hL0, zero_mul]
      · intro σB _ hne
        have hnotB : ¬ ∀ b : ↥(D.BSet i₀), flipBit (x b.1) (D.φ i₀ b.1) = σB b := by
          intro hall
          exact hne (funext fun b ↦ (hall b).symm)
        refine Finset.sum_eq_zero fun σQ _ ↦ ?_
        have hL0 :
            (if (∀ b : ↥(D.BSet i₀), flipBit (x b.1) (D.φ i₀ b.1) = σB b) ∧
                (∀ q : ↥((D.Q_fam i₀ c.1 r).1), flipBit (x q.1) (D.φ i₀ q.1) = σQ.1 q)
             then (1 : ℤ) else 0) = 0 :=
          ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hnotB)
        rw [hL0, zero_mul]
      · intro hmem
        exact absurd (Finset.mem_univ σB₀) hmem
    · intro i _ hne
      rw [Fintype.sum_sigma]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun σB _ ↦ Finset.sum_eq_zero fun σQ _ ↦ ?_
      have hne' : i ≠ D.ownerF y := hne
      rw [ite_eq_right_iff.mpr (fun h : i = D.ownerF y ↦ absurd h hne'), mul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ i₀) hmem
  simp_rw [heval_c]
  rw [← Finset.mul_sum]
  have hsum_j :
      (∑ c : TcColor A,
        ∑ r : Fin (D.M_Q i₀ c.1),
          if (tcZeros (D.Q_fam i₀ c.1 r).1 x').card = A + c.1.val + c.2.val then
            ∑ U ∈ (Finset.powersetCard (A + c.1.val) (D.Bbar i₀)).attach,
              if D.ownerQ i₀ c.1 U = r ∧
                 U.1 ⊆ tcZeros (D.Bbar i₀) x' ∧
                 tcA0 (D.Bbar i₀) y'.1 ⊆ U.1 ∧ U.1 ⊆ tcA0 (D.Bbar i₀) y'.1 ∪ tcA1 (D.Bbar i₀) y'.1
              then (-1 : ℤ) ^ (U.1 ∩ tcA1 (D.Bbar i₀) y'.1).card
              else 0
          else 0) =
      ∑ U ∈ (D.Bbar i₀).powerset,
        if U ⊆ tcZeros (D.Bbar i₀) x' ∧
           tcA0 (D.Bbar i₀) y'.1 ⊆ U ∧ U ⊆ tcA0 (D.Bbar i₀) y'.1 ∪ tcA1 (D.Bbar i₀) y'.1
        then (-1 : ℤ) ^ (U ∩ tcA1 (D.Bbar i₀) y'.1).card else 0 := by
    dsimp only [TcColor]
    rw [Fintype.sum_sigma]
    have hper_j : ∀ j_idx : Fin (A + 1),
        (∑ dt : Fin (A + j_idx.val + 1),
          ∑ r : Fin (D.M_Q i₀ j_idx),
            if (tcZeros (D.Q_fam i₀ j_idx r).1 x').card = A + j_idx.val + dt.val then
              ∑ U ∈ (Finset.powersetCard (A + j_idx.val) (D.Bbar i₀)).attach,
                if D.ownerQ i₀ j_idx U = r ∧
                   U.1 ⊆ tcZeros (D.Bbar i₀) x' ∧
                   tcA0 (D.Bbar i₀) y'.1 ⊆ U.1 ∧ U.1 ⊆ tcA0 (D.Bbar i₀) y'.1 ∪ tcA1 (D.Bbar i₀) y'.1
                then (-1 : ℤ) ^ (U.1 ∩ tcA1 (D.Bbar i₀) y'.1).card
                else 0
            else 0) =
        ∑ U ∈ Finset.powersetCard (A + j_idx.val) (D.Bbar i₀),
          if U ⊆ tcZeros (D.Bbar i₀) x' ∧
             tcA0 (D.Bbar i₀) y'.1 ⊆ U ∧ U ⊆ tcA0 (D.Bbar i₀) y'.1 ∪ tcA1 (D.Bbar i₀) y'.1
          then (-1 : ℤ) ^ (U ∩ tcA1 (D.Bbar i₀) y'.1).card else 0 := by
      intro j_idx
      rw [Finset.sum_comm]
      have hper_r : ∀ r : Fin (D.M_Q i₀ j_idx),
          (∑ dt : Fin (A + j_idx.val + 1),
            if (tcZeros (D.Q_fam i₀ j_idx r).1 x').card = A + j_idx.val + dt.val then
              ∑ U ∈ (Finset.powersetCard (A + j_idx.val) (D.Bbar i₀)).attach,
                if D.ownerQ i₀ j_idx U = r ∧
                   U.1 ⊆ tcZeros (D.Bbar i₀) x' ∧
                   tcA0 (D.Bbar i₀) y'.1 ⊆ U.1 ∧ U.1 ⊆ tcA0 (D.Bbar i₀) y'.1 ∪ tcA1 (D.Bbar i₀) y'.1
                then (-1 : ℤ) ^ (U.1 ∩ tcA1 (D.Bbar i₀) y'.1).card
                else 0
            else 0) =
          ∑ U ∈ (Finset.powersetCard (A + j_idx.val) (D.Bbar i₀)).attach,
            if D.ownerQ i₀ j_idx U = r ∧
               U.1 ⊆ tcZeros (D.Bbar i₀) x' ∧
               tcA0 (D.Bbar i₀) y'.1 ⊆ U.1 ∧ U.1 ⊆ tcA0 (D.Bbar i₀) y'.1 ∪ tcA1 (D.Bbar i₀) y'.1
            then (-1 : ℤ) ^ (U.1 ∩ tcA1 (D.Bbar i₀) y'.1).card
            else 0 := by
        intro r
        let zc := (tcZeros (D.Q_fam i₀ j_idx r).1 x').card
        have hzc_hi : zc ≤ 2 * (A + j_idx.val) := by
          calc zc ≤ ((D.Q_fam i₀ j_idx r).1).card := Finset.card_filter_le _ _
          _ = 2 * (A + j_idx.val) := (Finset.mem_powersetCard.mp (D.Q_fam i₀ j_idx r).2).2
        by_cases hzc_lo : A + j_idx.val ≤ zc
        · let dt₀ : Fin (A + j_idx.val + 1) := ⟨zc - (A + j_idx.val), by omega⟩
          rw [Finset.sum_eq_single dt₀]
          · have heq : zc = A + j_idx.val + dt₀.val := by dsimp only [dt₀]; omega
            exact ite_eq_left_iff.mpr (fun h ↦ absurd heq h)
          · intro dt _ hne
            have hneq : zc ≠ A + j_idx.val + dt.val := by
              intro heq; apply hne; apply Fin.ext; dsimp only [dt₀]; omega
            exact ite_eq_right_iff.mpr (fun h ↦ absurd h hneq)
          · intro hmem; exact absurd (Finset.mem_univ dt₀) hmem
        · have hsum_dt0 :
              (∑ dt : Fin (A + j_idx.val + 1),
                if zc = A + j_idx.val + dt.val then
                  ∑ U ∈ (Finset.powersetCard (A + j_idx.val) (D.Bbar i₀)).attach,
                    if D.ownerQ i₀ j_idx U = r ∧
                       U.1 ⊆ tcZeros (D.Bbar i₀) x' ∧
                       tcA0 (D.Bbar i₀) y'.1 ⊆ U.1 ∧ U.1 ⊆ tcA0 (D.Bbar i₀) y'.1 ∪ tcA1 (D.Bbar i₀) y'.1
                    then (-1 : ℤ) ^ (U.1 ∩ tcA1 (D.Bbar i₀) y'.1).card
                    else 0
                else 0) = 0 := by
            refine Finset.sum_eq_zero fun dt _ ↦ ?_
            exact ite_eq_right_iff.mpr (fun h ↦ by omega)
          rw [hsum_dt0]
          symm
          refine Finset.sum_eq_zero fun U _ ↦ ?_
          split_ifs with hc
          · exfalso
            apply hzc_lo
            have hUQ : U.1 ⊆ (D.Q_fam i₀ j_idx r).1 := hc.1 ▸ D.hownerQ_sub i₀ j_idx U
            have hUzQ : U.1 ⊆ tcZeros (D.Q_fam i₀ j_idx r).1 x' := by
              intro u hu
              exact Finset.mem_filter.mpr ⟨hUQ hu, (Finset.mem_filter.mp (hc.2.1 hu)).2⟩
            have hU_card : U.1.card = A + j_idx.val := (Finset.mem_powersetCard.mp U.2).2
            rw [← hU_card]
            exact Finset.card_le_card hUzQ
          · rfl
      simp_rw [hper_r]
      rw [Finset.sum_comm]
      have hatt : ∀ U ∈ (Finset.powersetCard (A + j_idx.val) (D.Bbar i₀)).attach,
          (∑ r : Fin (D.M_Q i₀ j_idx),
            if D.ownerQ i₀ j_idx U = r ∧
               U.1 ⊆ tcZeros (D.Bbar i₀) x' ∧
               tcA0 (D.Bbar i₀) y'.1 ⊆ U.1 ∧ U.1 ⊆ tcA0 (D.Bbar i₀) y'.1 ∪ tcA1 (D.Bbar i₀) y'.1
            then (-1 : ℤ) ^ (U.1 ∩ tcA1 (D.Bbar i₀) y'.1).card
            else 0) =
          if U.1 ⊆ tcZeros (D.Bbar i₀) x' ∧
             tcA0 (D.Bbar i₀) y'.1 ⊆ U.1 ∧ U.1 ⊆ tcA0 (D.Bbar i₀) y'.1 ∪ tcA1 (D.Bbar i₀) y'.1
          then (-1 : ℤ) ^ (U.1 ∩ tcA1 (D.Bbar i₀) y'.1).card
          else 0 := by
        intro U _
        rw [Finset.sum_eq_single (D.ownerQ i₀ j_idx U)]
        · by_cases h2 : U.1 ⊆ tcZeros (D.Bbar i₀) x' ∧
              tcA0 (D.Bbar i₀) y'.1 ⊆ U.1 ∧ U.1 ⊆ tcA0 (D.Bbar i₀) y'.1 ∪ tcA1 (D.Bbar i₀) y'.1
          · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨rfl, h2⟩ h),
              ite_eq_left_iff.mpr (fun h ↦ absurd h2 h)]
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.2 h2),
              ite_eq_right_iff.mpr (fun h ↦ absurd h h2)]
        · intro r _ hne
          have hner : D.ownerQ i₀ j_idx U ≠ r := Ne.symm hne
          exact ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hner)
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      rw [Finset.sum_congr rfl hatt]
      exact Finset.sum_attach (Finset.powersetCard (A + j_idx.val) (D.Bbar i₀))
        (fun U ↦ if U ⊆ tcZeros (D.Bbar i₀) x' ∧
            tcA0 (D.Bbar i₀) y'.1 ⊆ U ∧ U ⊆ tcA0 (D.Bbar i₀) y'.1 ∪ tcA1 (D.Bbar i₀) y'.1
          then (-1 : ℤ) ^ (U ∩ tcA1 (D.Bbar i₀) y'.1).card else 0)
    simp_rw [hper_j]
    symm
    calc
      (∑ U ∈ (D.Bbar i₀).powerset,
          if U ⊆ tcZeros (D.Bbar i₀) x' ∧
             tcA0 (D.Bbar i₀) y'.1 ⊆ U ∧ U ⊆ tcA0 (D.Bbar i₀) y'.1 ∪ tcA1 (D.Bbar i₀) y'.1
          then (-1 : ℤ) ^ (U ∩ tcA1 (D.Bbar i₀) y'.1).card else 0)
          = ∑ U ∈ (D.Bbar i₀).powerset,
              ∑ j_idx : Fin (A + 1),
                if U.card = A + j_idx.val then
                  if U ⊆ tcZeros (D.Bbar i₀) x' ∧
                     tcA0 (D.Bbar i₀) y'.1 ⊆ U ∧ U ⊆ tcA0 (D.Bbar i₀) y'.1 ∪ tcA1 (D.Bbar i₀) y'.1
                  then (-1 : ℤ) ^ (U ∩ tcA1 (D.Bbar i₀) y'.1).card else 0
                else 0 := by
        refine Finset.sum_congr rfl fun U _ ↦ ?_
        by_cases hc : U ⊆ tcZeros (D.Bbar i₀) x' ∧
            tcA0 (D.Bbar i₀) y'.1 ⊆ U ∧ U ⊆ tcA0 (D.Bbar i₀) y'.1 ∪ tcA1 (D.Bbar i₀) y'.1
        · have hlo : A ≤ U.card := by
            rw [← hA0_card]; exact Finset.card_le_card hc.2.1
          have hhi : U.card ≤ 2 * A := by
            have hun_card : (tcA0 (D.Bbar i₀) y'.1 ∪ tcA1 (D.Bbar i₀) y'.1).card = 2 * A := by
              rw [Finset.card_union_of_disjoint (tcA0_disjoint_tcA1 (D.Bbar i₀) y'.1),
                hA0_card, hA1_card]
              omega
            rw [← hun_card]; exact Finset.card_le_card hc.2.2
          let j₀ : Fin (A + 1) := ⟨U.card - A, by omega⟩
          rw [Finset.sum_eq_single j₀]
          · have heq : U.card = A + j₀.val := by dsimp only [j₀]; omega
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd heq h)]
          · intro j_idx _ hne
            have hneq : U.card ≠ A + j_idx.val := by
              intro heq; apply hne; apply Fin.ext; dsimp only [j₀]; omega
            exact ite_eq_right_iff.mpr (fun h ↦ absurd h hneq)
          · intro hmem; exact absurd (Finset.mem_univ j₀) hmem
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hc)]
          symm
          refine Finset.sum_eq_zero fun j_idx _ ↦ ?_
          exact ite_self 0
      _ = ∑ j_idx : Fin (A + 1),
            ∑ U ∈ Finset.powersetCard (A + j_idx.val) (D.Bbar i₀),
              if U ⊆ tcZeros (D.Bbar i₀) x' ∧
                 tcA0 (D.Bbar i₀) y'.1 ⊆ U ∧ U ⊆ tcA0 (D.Bbar i₀) y'.1 ∪ tcA1 (D.Bbar i₀) y'.1
              then (-1 : ℤ) ^ (U ∩ tcA1 (D.Bbar i₀) y'.1).card else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j_idx _ ↦ ?_
        rw [← Finset.sum_filter]
        congr 1
        ext U
        simp [Finset.mem_powersetCard, Finset.mem_powerset]
  rw [hsum_j, ie_outside_B (D.Bbar i₀) x' y'.1]
  rw [← sliceTarget_flip x (D.φ i₀) y]
  change _ = partialMatchKron k x' y'.1
  rw [partialMatchKron_eq_ite]
  by_cases hall : ∀ t : Fin k, y'.1 t = qStar ∨ (x' t).val = (y'.1 t).val
  · have hB : ∀ b : ↥(D.BSet i₀), y'.1 b.1 = qStar ∨ (x' b.1).val = (y'.1 b.1).val :=
      fun b ↦ hall b.1
    have hBb : ∀ t ∈ D.Bbar i₀, y'.1 t = qStar ∨ (x' t).val = (y'.1 t).val :=
      fun t _ ↦ hall t
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hB h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hBb h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hall h), one_mul]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hall)]
    by_cases hB : ∀ b : ↥(D.BSet i₀), y'.1 b.1 = qStar ∨ (x' b.1).val = (y'.1 b.1).val
    · have hnotBb : ¬ ∀ t ∈ D.Bbar i₀, y'.1 t = qStar ∨ (x' t).val = (y'.1 t).val := by
        intro hBb
        apply hall
        intro t
        by_cases ht : t ∈ D.Bbar i₀
        · exact hBb t ht
        · exact hB ⟨t, Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, ht⟩⟩
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hB h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hnotBb), mul_zero]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hB), zero_mul]

private def tcRbd (A B_sz S : ℕ) (c : TcColor A) : ℕ :=
  2 ^ (B_sz + 2 * A - S) * Nat.choose A c.1.val * Nat.choose (A + c.1.val) c.2.val

private theorem tcRawSub_degR_le {k S A B_sz C_sz : ℕ} (D : TcCoverBundle k S A C_sz)
    (hBC : B_sz + C_sz = k) (_h2AS : 2 * A < S) (_hCkS : C_sz - 2 * A < k - S)
    (c : TcColor A) (y : SliceQuery k S) :
    (tcRawSub D c).degR y ≤ tcRbd A B_sz S c := by
  classical
  let j := A + c.1.val
  let t_z := A + c.1.val + c.2.val
  let i₀ := D.ownerF y
  let y' := (flipSliceQuery y (D.φ i₀)).1
  let B₀ := D.BSet i₀
  let Bbar₀ := D.Bbar i₀
  let A₀ := tcA0 Bbar₀ y'
  let A₁ := tcA1 Bbar₀ y'
  have hA₀_card : A₀.card = A := D.hownerF_A0 y
  have hA₁_card : A₁.card = A := D.hownerF_A1 y
  have hd_A : Disjoint A₀ A₁ := tcA0_disjoint_tcA1 Bbar₀ y'
  let WB := B₀ \ specPos y'
  have hWB_card : WB.card = B_sz + 2 * A - S := by
    have hspec_y' : (specPos y').card = S := by
      dsimp only [y', flipSliceQuery]
      rw [specPos_flipQuery, y.2]
    have hspec_Bbar : (Bbar₀ ∩ specPos y').card = 2 * A := by
      rw [← tcA0_union_tcA1_eq, Finset.card_union_of_disjoint hd_A, hA₀_card, hA₁_card]
      omega
    have hspec_split : (B₀ ∩ specPos y').card + (Bbar₀ ∩ specPos y').card = (specPos y').card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext u
        simp only [Finset.mem_union, Finset.mem_inter, B₀, TcCoverBundle.BSet, Finset.mem_sdiff,
          Finset.mem_univ, true_and]
        tauto
      · rw [Finset.disjoint_left]
        intro u hu1 hu2
        exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hu1).1).2 (Finset.mem_inter.mp hu2).1
    dsimp only [WB]
    rw [Finset.card_sdiff, Finset.inter_comm, D.BSet_card B_sz hBC i₀]
    omega
  let mkU (V : ↥(Finset.powersetCard c.1.val A₁)) : ↥(Finset.powersetCard j Bbar₀) :=
    ⟨A₀ ∪ V.1, by
      obtain ⟨hV_sub, hV_card⟩ := Finset.mem_powersetCard.mp V.2
      have hdisj : Disjoint A₀ V.1 := Finset.disjoint_of_subset_right hV_sub hd_A
      refine Finset.mem_powersetCard.mpr ⟨Finset.union_subset (Finset.filter_subset _ _)
        (Finset.Subset.trans hV_sub (Finset.filter_subset _ _)), ?_⟩
      rw [Finset.card_union_of_disjoint hdisj, hA₀_card, hV_card]⟩
  let Q_of (V : ↥(Finset.powersetCard c.1.val A₁)) : Finset (Fin k) :=
    (D.Q_fam i₀ c.1 (D.ownerQ i₀ c.1 (mkU V))).1
  let IdxR : Type :=
    (↥WB → Fin 2) ×
    (Σ V : ↥(Finset.powersetCard c.1.val A₁),
      ↥(Finset.powersetCard c.2.val (Q_of V \ (mkU V).1)))
  have hIdxR_card : Fintype.card IdxR = tcRbd A B_sz S c := by
    dsimp only [IdxR, tcRbd]
    rw [Fintype.card_prod, Fintype.card_sigma, Fintype.card_fun, Fintype.card_coe,
      Fintype.card_fin, hWB_card]
    have hfib : ∀ V : ↥(Finset.powersetCard c.1.val A₁),
        Fintype.card ↥(Finset.powersetCard c.2.val (Q_of V \ (mkU V).1)) =
          Nat.choose (A + c.1.val) c.2.val := by
      intro V
      rw [Fintype.card_coe, Finset.card_powersetCard]
      have hUQ : (mkU V).1 ⊆ Q_of V := D.hownerQ_sub i₀ c.1 (mkU V)
      have hQ_card : (Q_of V).card = 2 * j :=
        (Finset.mem_powersetCard.mp (D.Q_fam i₀ c.1 (D.ownerQ i₀ c.1 (mkU V))).2).2
      have hU_card : (mkU V).1.card = j := (Finset.mem_powersetCard.mp (mkU V).2).2
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hUQ, hQ_card, hU_card]
      dsimp only [j]
      congr 1
      omega
    simp_rw [hfib]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, Finset.card_powersetCard,
      hA₁_card, smul_eq_mul, mul_assoc]
  let buildSigmaB (w : ↥WB → Fin 2) : ↥B₀ → Fin 2 := fun b ↦
    if hb : b.1 ∈ WB then w ⟨b.1, hb⟩
    else ⟨(y' b.1).val % 2, Nat.mod_lt _ (by decide)⟩
  let buildGate (idx : IdxR) : TcMidRaw D c :=
    let w := idx.1
    let V := idx.2.1
    let Zrem := idx.2.2
    let U := mkU V
    let r := D.ownerQ i₀ c.1 U
    let Q := (D.Q_fam i₀ c.1 r).1
    let σQ_fn : ↥Q → Fin 2 := fun q ↦ if q.1 ∈ U.1 ∪ Zrem.1 then 0 else 1
    have hσQ_card : (Finset.univ.filter (fun q ↦ σQ_fn q = 0)).card = t_z := by
      obtain ⟨hZr_sub, hZr_card⟩ := Finset.mem_powersetCard.mp Zrem.2
      have hUQ : U.1 ⊆ Q := D.hownerQ_sub i₀ c.1 U
      have hZrQ : Zrem.1 ⊆ Q := Finset.Subset.trans hZr_sub Finset.sdiff_subset
      have hdisj_UZ : Disjoint U.1 Zrem.1 := by
        rw [Finset.disjoint_left]
        intro x hxU hxZ
        exact (Finset.mem_sdiff.mp (hZr_sub hxZ)).2 hxU
      let embQ : ↥Q ↪ Fin k := ⟨Subtype.val, Subtype.val_injective⟩
      rw [← Finset.card_map embQ]
      have hmap_eq :
          (Finset.univ.filter (fun q : ↥Q ↦ σQ_fn q = 0)).map embQ = U.1 ∪ Zrem.1 := by
        ext x
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, embQ, σQ_fn]
        constructor
        · rintro ⟨⟨x', hx'⟩, hite, rfl⟩
          split_ifs at hite with hmem
          · exact hmem
          · exact absurd hite (by decide)
        · intro hmem
          have hxQ : x ∈ Q := (Finset.union_subset hUQ hZrQ) hmem
          refine ⟨⟨x, hxQ⟩, ?_, rfl⟩
          exact ite_eq_left_iff.mpr (fun h ↦ absurd hmem h)
      rw [hmap_eq, Finset.card_union_of_disjoint hdisj_UZ,
        (Finset.mem_powersetCard.mp U.2).2, hZr_card]
    ⟨i₀, r, (buildSigmaB w, ⟨σQ_fn, hσQ_card⟩)⟩
  have hsub :
      Finset.univ.filter (fun g : TcMidRaw D c ↦ (tcRawSub D c).R g y ≠ 0) ⊆
        (Finset.univ : Finset IdxR).image buildGate := by
    intro g hg
    have hR_ne := (Finset.mem_filter.mp hg).2
    rcases g with ⟨i, r, σB, σQ⟩
    dsimp only [tcRawSub] at hR_ne
    split_ifs at hR_ne with hi hmB
    · subst hi
      obtain ⟨U, _, hU_term⟩ := Finset.exists_ne_zero_of_sum_ne_zero hR_ne
      split_ifs at hU_term with hU_cond
      · rcases hU_cond with ⟨hr_eq, hU_zero, hA₀U, hU_un⟩
        subst hr_eq
        let w : ↥WB → Fin 2 := fun b ↦ σB ⟨b.1, (Finset.mem_sdiff.mp b.2).1⟩
        have hσB_eq : buildSigmaB w = σB := by
          funext b
          dsimp only [buildSigmaB, w]
          split_ifs with hbW
          · rfl
          · have hb_spec : b.1 ∈ specPos y' := by
              by_contra hns
              exact hbW (Finset.mem_sdiff.mpr ⟨b.2, hns⟩)
            have hnot_star : y' b.1 ≠ qStar := (Finset.mem_filter.mp hb_spec).2
            have hval_eq : (σB b).val = (y' b.1).val := (hmB b).resolve_left hnot_star
            apply Fin.ext
            dsimp only
            rw [← hval_eq, Nat.mod_eq_of_lt (σB b).isLt]
        let V_set := U.1 ∩ A₁
        have hUV : A₀ ∪ V_set = U.1 := by
          ext x
          simp only [Finset.mem_union, V_set, Finset.mem_inter]
          constructor
          · rintro (hx0 | ⟨hxU, _⟩)
            · exact hA₀U hx0
            · exact hxU
          · intro hxU
            rcases Finset.mem_union.mp (hU_un hxU) with hx0 | hx1
            · exact Or.inl hx0
            · exact Or.inr ⟨hxU, hx1⟩
        have hV_mem : V_set ∈ Finset.powersetCard c.1.val A₁ := by
          have hdisj : Disjoint A₀ V_set :=
            Finset.disjoint_of_subset_right Finset.inter_subset_right hd_A
          have hU_card : U.1.card = j := (Finset.mem_powersetCard.mp U.2).2
          have hsum_c : A₀.card + V_set.card = j := by
            rw [← Finset.card_union_of_disjoint hdisj, hUV, hU_card]
          rw [hA₀_card] at hsum_c
          exact Finset.mem_powersetCard.mpr
            ⟨Finset.inter_subset_right, by dsimp only [j] at hsum_c; omega⟩
        let V : ↥(Finset.powersetCard c.1.val A₁) := ⟨V_set, hV_mem⟩
        have hmkU_eq : mkU V = U := Subtype.ext hUV
        clear hg hR_ne hU_term
        revert σQ hU_zero
        rw [← hmkU_eq]
        intro σQ hU_zero
        let Q := (D.Q_fam i₀ c.1 (D.ownerQ i₀ c.1 (mkU V))).1
        let embQ : ↥Q ↪ Fin k := ⟨Subtype.val, Subtype.val_injective⟩
        let ZQ_set : Finset (Fin k) :=
          (Finset.univ.filter (fun q : ↥Q ↦ σQ.1 q = 0)).map embQ
        have hZQ_card : ZQ_set.card = t_z := by
          dsimp only [ZQ_set, t_z]
          rw [Finset.card_map]
          exact σQ.2
        have hZQ_sub : ZQ_set ⊆ Q := by
          intro x hx
          rcases Finset.mem_map.mp hx with ⟨q, _, rfl⟩
          exact q.2
        have hU_sub_ZQ : (mkU V).1 ⊆ ZQ_set := by
          intro x hx
          have hxQ : x ∈ Q := D.hownerQ_sub i₀ c.1 (mkU V) hx
          refine Finset.mem_map.mpr ⟨⟨x, hxQ⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          exact hU_zero x hx hxQ
        let Zrem_set := ZQ_set \ (mkU V).1
        have hZrem_mem : Zrem_set ∈ Finset.powersetCard c.2.val (Q \ (mkU V).1) := by
          refine Finset.mem_powersetCard.mpr
            ⟨Finset.sdiff_subset_sdiff hZQ_sub (Finset.Subset.refl _), ?_⟩
          dsimp only [Zrem_set]
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hU_sub_ZQ, hZQ_card,
            (Finset.mem_powersetCard.mp (mkU V).2).2]
          dsimp only [t_z, j]
          omega
        let Zrem : ↥(Finset.powersetCard c.2.val (Q \ (mkU V).1)) := ⟨Zrem_set, hZrem_mem⟩
        refine Finset.mem_image.mpr ⟨(w, ⟨V, Zrem⟩), Finset.mem_univ _, ?_⟩
        have hUZ_eq : (mkU V).1 ∪ Zrem.1 = ZQ_set :=
          Finset.union_sdiff_of_subset hU_sub_ZQ
        have hfn_eq : ∀ q : ↥Q,
            (if q.1 ∈ (mkU V).1 ∪ Zrem.1 then (0 : Fin 2) else 1) = σQ.1 q := by
          intro q
          rw [hUZ_eq]
          have hmem_iff : q.1 ∈ ZQ_set ↔ σQ.1 q = 0 := by
            dsimp only [ZQ_set]
            simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, embQ]
            constructor
            · rintro ⟨q', hq0, hval⟩
              have hqq : q' = q := Subtype.ext hval
              rwa [← hqq]
            · intro hq0
              exact ⟨q, hq0, rfl⟩
          by_cases h0 : σQ.1 q = 0
          · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hmem_iff.mpr h0) h), h0]
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hmem_iff.mp h) h0)]
            generalize hqv : σQ.1 q = qv at h0 ⊢
            fin_cases qv
            · exact absurd rfl h0
            · rfl
        dsimp only [buildGate]
        rw [hσB_eq]
        congr 3
        apply Subtype.ext
        funext q
        exact hfn_eq q
      · exact absurd rfl hU_term
    · exact absurd rfl hR_ne
    · exact absurd rfl hR_ne
  calc
    (tcRawSub D c).degR y ≤ ((Finset.univ : Finset IdxR).image buildGate).card :=
      Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset IdxR).card := Finset.card_image_le
    _ = tcRbd A B_sz S c := by rw [Finset.card_univ, hIdxR_card]

private theorem tcRawSub_avg_degL_le {k S A B_sz C_sz : ℕ} (D : TcCoverBundle k S A C_sz)
    (hBC : B_sz + C_sz = k) (h4AC : 4 * A ≤ C_sz)
    (hMF_le : (D.M_F : ℝ) ≤
      3 * ((k + 1 : ℕ) : ℝ) ^ 4 *
        (2 : ℝ) ^ ((k : ℝ) * tcKappa ((A : ℝ) / (k : ℝ)) ((C_sz : ℝ) / (k : ℝ)) ((S : ℝ) / (k : ℝ))))
    (hMQ_le : ∀ (i : Fin D.M_F) (j_idx : Fin (A + 1)),
      (D.M_Q i j_idx : ℝ) ≤
        ((k + 1 : ℕ) : ℝ) ^ 2 * (Nat.choose C_sz (A + j_idx.val) : ℝ) *
          (2 : ℝ) ^ (-(2 * ((A + j_idx.val : ℕ) : ℝ))))
    (c : TcColor A) :
    let j := A + c.1.val
    let t_z := A + c.1.val + c.2.val
    (∑ x : BinStr k, ((tcRawSub D c).degL x : ℝ)) / ((2 : ℝ) ^ k) ≤
      3 * ((k + 1 : ℕ) : ℝ) ^ 6 *
        (2 : ℝ) ^ ((k : ℝ) * tcKappa ((A : ℝ) / (k : ℝ)) ((C_sz : ℝ) / (k : ℝ)) ((S : ℝ) / (k : ℝ)) -
          4 * (j : ℝ)) *
        (Nat.choose C_sz j : ℝ) * (Nat.choose (2 * j) t_z : ℝ) := by
  classical
  intro j t_z
  have hper_gate : ∀ g : TcMidRaw D c,
      (Finset.univ.filter (fun x : BinStr k ↦ (tcRawSub D c).L x g ≠ 0)).card ≤
        2 ^ (C_sz - 2 * j) := by
    intro g
    let i := g.1
    let r := g.2.1
    let Q := (D.Q_fam i c.1 r).1
    let rem := (Finset.univ : Finset (Fin k)) \ (D.BSet i ∪ Q)
    have hQ_sub : Q ⊆ D.Bbar i := (Finset.mem_powersetCard.mp (D.Q_fam i c.1 r).2).1
    have hQ_card : Q.card = 2 * j := (Finset.mem_powersetCard.mp (D.Q_fam i c.1 r).2).2
    have hdisj_BQ : Disjoint (D.BSet i) Q :=
      Finset.disjoint_of_subset_right hQ_sub Finset.sdiff_disjoint
    have hrem_card : rem.card = C_sz - 2 * j := by
      dsimp only [rem]
      rw [Finset.card_sdiff, Finset.card_univ, Fintype.card_fin,
        Finset.inter_eq_left.mpr (Finset.subset_univ _),
        Finset.card_union_of_disjoint hdisj_BQ, D.BSet_card B_sz hBC i, hQ_card]
      have := c.1.isLt
      omega
    let proj : {x : BinStr k // (tcRawSub D c).L x g ≠ 0} → (↥rem → Fin 2) :=
      fun x u ↦ x.1 u.1
    have hinj : Function.Injective proj := by
      intro x₁ x₂ heq
      have hL₁ := x₁.2
      have hL₂ := x₂.2
      dsimp only [tcRawSub] at hL₁ hL₂
      split_ifs at hL₁ with hc₁
      · split_ifs at hL₂ with hc₂
        · apply Subtype.ext
          funext t
          by_cases htB : t ∈ D.BSet i
          · have h1 := hc₁.1 ⟨t, htB⟩
            have h2 := hc₂.1 ⟨t, htB⟩
            have hfb : flipBit (x₁.1 t) (D.φ i t) = flipBit (x₂.1 t) (D.φ i t) := h1.trans h2.symm
            calc x₁.1 t = flipBit (flipBit (x₁.1 t) (D.φ i t)) (D.φ i t) :=
                  (flipBit_invol (x₁.1 t) (D.φ i t)).symm
            _ = flipBit (flipBit (x₂.1 t) (D.φ i t)) (D.φ i t) := by rw [hfb]
            _ = x₂.1 t := flipBit_invol (x₂.1 t) (D.φ i t)
          · by_cases htQ : t ∈ Q
            · have h1 := hc₁.2 ⟨t, htQ⟩
              have h2 := hc₂.2 ⟨t, htQ⟩
              have hfb : flipBit (x₁.1 t) (D.φ i t) = flipBit (x₂.1 t) (D.φ i t) := h1.trans h2.symm
              calc x₁.1 t = flipBit (flipBit (x₁.1 t) (D.φ i t)) (D.φ i t) :=
                    (flipBit_invol (x₁.1 t) (D.φ i t)).symm
              _ = flipBit (flipBit (x₂.1 t) (D.φ i t)) (D.φ i t) := by rw [hfb]
              _ = x₂.1 t := flipBit_invol (x₂.1 t) (D.φ i t)
            · have ht_rem : t ∈ rem :=
                Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, fun hun ↦
                  (Finset.mem_union.mp hun).elim htB htQ⟩
              exact congrFun heq ⟨t, ht_rem⟩
        · exact absurd rfl hL₂
      · exact absurd rfl hL₁
    have hcard_le := Fintype.card_le_of_injective proj hinj
    rw [Fintype.card_subtype, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, hrem_card]
      at hcard_le
    exact hcard_le
  have hSigmaQ_card : ∀ (i : Fin D.M_F) (r : Fin (D.M_Q i c.1)),
      Fintype.card (TcSigmaQ D i c.1 r t_z) ≤ Nat.choose (2 * j) t_z := by
    intro i r
    let Q := (D.Q_fam i c.1 r).1
    have hQ_card : Q.card = 2 * j := (Finset.mem_powersetCard.mp (D.Q_fam i c.1 r).2).2
    let toPow : TcSigmaQ D i c.1 r t_z → ↥(Finset.powersetCard t_z (Finset.univ : Finset ↥Q)) :=
      fun σ ↦ ⟨Finset.univ.filter (fun q ↦ σ.1 q = 0),
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, σ.2⟩⟩
    have hinj : Function.Injective toPow := by
      intro σ₁ σ₂ heq
      have hset : Finset.univ.filter (fun q ↦ σ₁.1 q = 0) =
          Finset.univ.filter (fun q ↦ σ₂.1 q = 0) := Subtype.mk.inj heq
      apply Subtype.ext
      funext q
      have hiff : σ₁.1 q = 0 ↔ σ₂.1 q = 0 := by
        have := Finset.ext_iff.mp hset q
        simpa using this
      generalize h1_eq : σ₁.1 q = v1 at hiff ⊢
      generalize h2_eq : σ₂.1 q = v2 at hiff ⊢
      fin_cases v1 <;> fin_cases v2 <;> simp_all
    have hle := Fintype.card_le_of_injective toPow hinj
    rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_coe, hQ_card]
      at hle
    exact hle
  have hMid_card :
      (Fintype.card (TcMidRaw D c) : ℝ) ≤
        (D.M_F : ℝ) *
          (((k + 1 : ℕ) : ℝ) ^ 2 * (Nat.choose C_sz j : ℝ) * (2 : ℝ) ^ (-(2 * (j : ℝ)))) *
          ((2 : ℝ) ^ B_sz * (Nat.choose (2 * j) t_z : ℝ)) := by
    have hnat : Fintype.card (TcMidRaw D c) ≤
        ∑ i : Fin D.M_F, D.M_Q i c.1 * (2 ^ B_sz * Nat.choose (2 * j) t_z) := by
      dsimp only [TcMidRaw]
      rw [Fintype.card_sigma]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Fintype.card_sigma]
      calc
        (∑ r : Fin (D.M_Q i c.1), Fintype.card ((↥(D.BSet i) → Fin 2) × TcSigmaQ D i c.1 r t_z))
            ≤ ∑ _r : Fin (D.M_Q i c.1), (2 ^ B_sz * Nat.choose (2 * j) t_z) := by
          refine Finset.sum_le_sum fun r _ ↦ ?_
          rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin,
            D.BSet_card B_sz hBC i]
          exact Nat.mul_le_mul_left _ (hSigmaQ_card i r)
        _ = D.M_Q i c.1 * (2 ^ B_sz * Nat.choose (2 * j) t_z) := by simp
    have hreal : (Fintype.card (TcMidRaw D c) : ℝ) ≤
        ∑ i : Fin D.M_F, (D.M_Q i c.1 : ℝ) * ((2 : ℝ) ^ B_sz * (Nat.choose (2 * j) t_z : ℝ)) := by
      exact_mod_cast hnat
    refine le_trans hreal ?_
    calc
      (∑ i : Fin D.M_F, (D.M_Q i c.1 : ℝ) * ((2 : ℝ) ^ B_sz * (Nat.choose (2 * j) t_z : ℝ)))
          ≤ ∑ _i : Fin D.M_F,
              (((k + 1 : ℕ) : ℝ) ^ 2 * (Nat.choose C_sz j : ℝ) * (2 : ℝ) ^ (-(2 * (j : ℝ)))) *
                ((2 : ℝ) ^ B_sz * (Nat.choose (2 * j) t_z : ℝ)) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact mul_le_mul_of_nonneg_right (hMQ_le i c.1) (by positivity)
      _ = (D.M_F : ℝ) *
            (((k + 1 : ℕ) : ℝ) ^ 2 * (Nat.choose C_sz j : ℝ) * (2 : ℝ) ^ (-(2 * (j : ℝ)))) *
            ((2 : ℝ) ^ B_sz * (Nat.choose (2 * j) t_z : ℝ)) := by
        simp [mul_assoc]
  have hsum_swap :
      (∑ x : BinStr k, (tcRawSub D c).degL x) =
        ∑ g : TcMidRaw D c, (Finset.univ.filter (fun x : BinStr k ↦ (tcRawSub D c).L x g ≠ 0)).card := by
    unfold GenCircuit.degL
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  have hsum_nat :
      (∑ x : BinStr k, (tcRawSub D c).degL x) ≤ Fintype.card (TcMidRaw D c) * 2 ^ (C_sz - 2 * j) := by
    rw [hsum_swap]
    calc
      (∑ g : TcMidRaw D c, (Finset.univ.filter (fun x : BinStr k ↦ (tcRawSub D c).L x g ≠ 0)).card)
          ≤ ∑ _g : TcMidRaw D c, 2 ^ (C_sz - 2 * j) := Finset.sum_le_sum fun g _ ↦ hper_gate g
      _ = Fintype.card (TcMidRaw D c) * 2 ^ (C_sz - 2 * j) := by simp
  have hsum_real :
      (∑ x : BinStr k, ((tcRawSub D c).degL x : ℝ)) ≤
        (Fintype.card (TcMidRaw D c) : ℝ) * ((2 : ℝ) ^ (C_sz - 2 * j)) := by
    exact_mod_cast hsum_nat
  have hpow_comb :
      ((2 : ℝ) ^ B_sz) * ((2 : ℝ) ^ (C_sz - 2 * j)) / ((2 : ℝ) ^ k) =
        (2 : ℝ) ^ (-(2 * (j : ℝ))) := by
    have h2j_C : 2 * j ≤ C_sz := by have := c.1.isLt; omega
    have hadd : B_sz + (C_sz - 2 * j) = k - 2 * j := by omega
    have h2j_k : 2 * j ≤ k := by omega
    rw [← pow_add, hadd, ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
    congr 1
    rw [Nat.cast_sub h2j_k]
    push_cast
    ring
  let kap := tcKappa ((A : ℝ) / (k : ℝ)) ((C_sz : ℝ) / (k : ℝ)) ((S : ℝ) / (k : ℝ))
  calc
    (∑ x : BinStr k, ((tcRawSub D c).degL x : ℝ)) / ((2 : ℝ) ^ k)
        ≤ ((Fintype.card (TcMidRaw D c) : ℝ) * ((2 : ℝ) ^ (C_sz - 2 * j))) / ((2 : ℝ) ^ k) :=
      div_le_div_of_nonneg_right hsum_real (by positivity)
    _ ≤ ((D.M_F : ℝ) *
          (((k + 1 : ℕ) : ℝ) ^ 2 * (Nat.choose C_sz j : ℝ) * (2 : ℝ) ^ (-(2 * (j : ℝ)))) *
          ((2 : ℝ) ^ B_sz * (Nat.choose (2 * j) t_z : ℝ)) *
          ((2 : ℝ) ^ (C_sz - 2 * j))) / ((2 : ℝ) ^ k) := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact mul_le_mul_of_nonneg_right hMid_card (by positivity)
    _ = (D.M_F : ℝ) * ((k + 1 : ℕ) : ℝ) ^ 2 *
          (Nat.choose C_sz j : ℝ) * (Nat.choose (2 * j) t_z : ℝ) *
          (2 : ℝ) ^ (-(2 * (j : ℝ))) *
          (((2 : ℝ) ^ B_sz) * ((2 : ℝ) ^ (C_sz - 2 * j)) / ((2 : ℝ) ^ k)) := by
      ring
    _ = (D.M_F : ℝ) * ((k + 1 : ℕ) : ℝ) ^ 2 *
          (Nat.choose C_sz j : ℝ) * (Nat.choose (2 * j) t_z : ℝ) *
          ((2 : ℝ) ^ (-(2 * (j : ℝ))) * (2 : ℝ) ^ (-(2 * (j : ℝ)))) := by
      rw [hpow_comb]; ring
    _ ≤ (3 * ((k + 1 : ℕ) : ℝ) ^ 4 * (2 : ℝ) ^ ((k : ℝ) * kap)) *
          ((k + 1 : ℕ) : ℝ) ^ 2 *
          (Nat.choose C_sz j : ℝ) * (Nat.choose (2 * j) t_z : ℝ) *
          ((2 : ℝ) ^ (-(2 * (j : ℝ))) * (2 : ℝ) ^ (-(2 * (j : ℝ)))) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact mul_le_mul_of_nonneg_right hMF_le (by positivity)
    _ = 3 * ((k + 1 : ℕ) : ℝ) ^ 6 *
          ((2 : ℝ) ^ ((k : ℝ) * kap) *
            (2 : ℝ) ^ (-(2 * (j : ℝ))) * (2 : ℝ) ^ (-(2 * (j : ℝ)))) *
          (Nat.choose C_sz j : ℝ) * (Nat.choose (2 * j) t_z : ℝ) := by ring
    _ = 3 * ((k + 1 : ℕ) : ℝ) ^ 6 *
          (2 : ℝ) ^ ((k : ℝ) * kap - 4 * (j : ℝ)) *
          (Nat.choose C_sz j : ℝ) * (Nat.choose (2 * j) t_z : ℝ) := by
      rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
      have hex : (k : ℝ) * kap + -(2 * (j : ℝ)) + -(2 * (j : ℝ)) =
          (k : ℝ) * kap - 4 * (j : ℝ) := by ring
      rw [hex]

private theorem gibbsL_exp_eq (k C_sz j t_z : ℕ) (a p1 p2 s : ℝ)
    (hk1 : 1 ≤ k) (hjC : j ≤ C_sz) (ht2j : t_z ≤ 2 * j) :
    let c_rat : ℝ := (C_sz : ℝ) / (k : ℝ)
    let mu : ℝ := (j : ℝ) / (k : ℝ)
    let th : ℝ := (t_z : ℝ) / (k : ℝ)
    ((k : ℝ) * tcKappa a c_rat s - 4 * (j : ℝ)) +
        (-(j : ℝ) * Real.logb 2 p1 - ((C_sz - j : ℕ) : ℝ) * Real.logb 2 (1 - p1)) +
        (-(t_z : ℝ) * Real.logb 2 p2 - ((2 * j - t_z : ℕ) : ℝ) * Real.logb 2 (1 - p2)) =
      (k : ℝ) * gibbsL a c_rat p1 p2 s mu th := by
  intro c_rat mu th
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  rw [Nat.cast_sub hjC, Nat.cast_sub ht2j]
  unfold gibbsL
  dsimp only [c_rat, mu, th]
  push_cast
  field_simp
  ring

private theorem gibbsR_exp_eq (k S A B_sz j_val dt_val : ℕ) (p3 p4 : ℝ)
    (hk1 : 1 ≤ k) (hSB : S ≤ B_sz + 2 * A) (hjA : j_val ≤ A) (hdtj : dt_val ≤ A + j_val) :
    let a : ℝ := (A : ℝ) / (k : ℝ)
    let b_rat : ℝ := (B_sz : ℝ) / (k : ℝ)
    let s : ℝ := (S : ℝ) / (k : ℝ)
    let mu : ℝ := ((A + j_val : ℕ) : ℝ) / (k : ℝ)
    let th : ℝ := ((A + j_val + dt_val : ℕ) : ℝ) / (k : ℝ)
    ((B_sz + 2 * A - S : ℕ) : ℝ) +
        (-(j_val : ℝ) * Real.logb 2 p3 - ((A - j_val : ℕ) : ℝ) * Real.logb 2 (1 - p3)) +
        (-(dt_val : ℝ) * Real.logb 2 p4 - ((A + j_val - dt_val : ℕ) : ℝ) * Real.logb 2 (1 - p4)) =
      (k : ℝ) * gibbsR a b_rat p3 p4 s mu th := by
  intro a b_rat s mu th
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  rw [Nat.cast_sub hSB, Nat.cast_sub hjA, Nat.cast_sub hdtj]
  unfold gibbsR
  dsimp only [a, b_rat, s, mu, th]
  push_cast
  field_simp
  ring

/-! ### Part D: Lemma 3 — Generalized Two-Cover `EXACT_ℤ` Colored Circuit -/

theorem exists_twocover_colored_circuit (k S A B_sz C_sz : ℕ)
    (p1 p2 p3 p4 : ℝ)
    (hk1 : 1 ≤ k) (hA1 : 1 ≤ A) (hBC : B_sz + C_sz = k)
    (h4AC : 4 * A ≤ C_sz) (h2AS : 2 * A < S) (hCkS : C_sz - 2 * A < k - S)
    (hp1_0 : 0 < p1) (hp1_1 : p1 < 1)
    (hp2_0 : 0 < p2) (hp2_1 : p2 < 1)
    (hp3_0 : 0 < p3) (hp3_1 : p3 < 1)
    (hp4_0 : 0 < p4) (hp4_1 : p4 < 1) :
    let a : ℝ := (A : ℝ) / (k : ℝ)
    let b_rat : ℝ := (B_sz : ℝ) / (k : ℝ)
    let c_rat : ℝ := (C_sz : ℝ) / (k : ℝ)
    let s : ℝ := (S : ℝ) / (k : ℝ)
    ∃ sub : TcColor A → GenCircuit (BinStr k) (SliceQuery k S),
      (∀ x y, (∑ c : TcColor A, (sub c).eval x y) = sliceTarget k S x y) ∧
      (∀ (c : TcColor A) (x : BinStr k),
        let mu : ℝ := ((A + c.1.val : ℕ) : ℝ) / (k : ℝ)
        let th : ℝ := ((A + c.1.val + c.2.val : ℕ) : ℝ) / (k : ℝ)
        ((sub c).degL x : ℝ) ≤
          6 * ((k + 1 : ℕ) : ℝ) ^ 8 *
            (2 : ℝ) ^ ((k : ℝ) * gibbsL a c_rat p1 p2 s mu th)) ∧
      (∀ (c : TcColor A) (y : SliceQuery k S),
        let mu : ℝ := ((A + c.1.val : ℕ) : ℝ) / (k : ℝ)
        let th : ℝ := ((A + c.1.val + c.2.val : ℕ) : ℝ) / (k : ℝ)
        ((sub c).degR y : ℝ) ≤
          ((k + 1 : ℕ) : ℝ) *
            (2 : ℝ) ^ ((k : ℝ) * gibbsR a b_rat p3 p4 s mu th)) := by
  classical
  intro a b_rat c_rat s
  obtain ⟨M_F, F, _hMF1, hMF_le, hF_cov⟩ :=
    exists_balancing_pair_cover k S A B_sz C_sz hk1 hA1 hBC h4AC h2AS hCkS
  have hex_Q : ∀ (i : Fin M_F) (j_idx : Fin (A + 1)),
      let j := A + j_idx.val
      ∃ (M_Q : ℕ) (Qf : Fin M_Q → ↥(Finset.powersetCard (2 * j) (F i).1.1)),
        (M_Q : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 * (Nat.choose C_sz j : ℝ) * (2 : ℝ) ^ (-(2 * (j : ℝ))) ∧
        ∀ U : ↥(Finset.powersetCard j (F i).1.1), ∃ r : Fin M_Q, U.1 ⊆ (Qf r).1 := by
    intro i j_idx
    let j := A + j_idx.val
    have hBbar_c : (F i).1.1.card = C_sz := (Finset.mem_powersetCard.mp (F i).1.2).2
    have hj_le : j ≤ 2 * j := by omega
    have h2j_C : 2 * j ≤ (F i).1.1.card := by rw [hBbar_c]; have := j_idx.isLt; omega
    have hC_k : (F i).1.1.card ≤ k := by rw [hBbar_c]; omega
    obtain ⟨M_Q, Qf, _, hMQ_bd, hQf_cov⟩ :=
      exists_superset_cover (F i).1.1 j (2 * j) k hj_le h2j_C hC_k hk1
    rw [hBbar_c] at hMQ_bd
    refine ⟨M_Q, Qf, ?_, hQf_cov⟩
    have hch_2j_pos : (0 : ℝ) < (Nat.choose (2 * j) j : ℝ) := by
      exact_mod_cast Nat.choose_pos hj_le
    have hcent := two_pow_two_mul_le_mul_central_choose j
    have h2j1_k1 : ((2 * j + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
      have := j_idx.isLt; exact_mod_cast (by omega : 2 * j + 1 ≤ k + 1)
    have hpow_le : (2 : ℝ) ^ (2 * j) ≤ ((k + 1 : ℕ) : ℝ) * (Nat.choose (2 * j) j : ℝ) :=
      le_trans hcent (mul_le_mul_of_nonneg_right h2j1_k1 (le_of_lt hch_2j_pos))
    have hinv_le : 1 / (Nat.choose (2 * j) j : ℝ) ≤
        ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(2 * (j : ℝ))) := by
      rw [div_le_iff₀ hch_2j_pos]
      have hmul := mul_le_mul_of_nonneg_right hpow_le
        (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-(2 * (j : ℝ))))
      have hlhs : ((2 : ℝ) ^ (2 * j)) * (2 : ℝ) ^ (-(2 * (j : ℝ))) = 1 := by
        have hrp : ((2 : ℝ) ^ (2 * j)) = (2 : ℝ) ^ (2 * (j : ℝ)) := by
          rw [← Real.rpow_natCast]; push_cast; rfl
        rw [hrp, ← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
      rw [hlhs] at hmul
      refine le_trans hmul (le_of_eq ?_)
      ring
    calc
      (M_Q : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * (Nat.choose C_sz j : ℝ) * (1 / (Nat.choose (2 * j) j : ℝ)) := by
        simpa [div_eq_mul_inv] using hMQ_bd
      _ ≤ ((k + 1 : ℕ) : ℝ) * (Nat.choose C_sz j : ℝ) *
            (((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(2 * (j : ℝ)))) :=
        mul_le_mul_of_nonneg_left hinv_le (by positivity)
      _ = ((k + 1 : ℕ) : ℝ) ^ 2 * (Nat.choose C_sz j : ℝ) * (2 : ℝ) ^ (-(2 * (j : ℝ))) := by ring
  let D : TcCoverBundle k S A C_sz :=
    { M_F := M_F
      Bbar := fun i ↦ (F i).1.1
      φ := fun i ↦ (F i).2
      hBbar_card := fun i ↦ (Finset.mem_powersetCard.mp (F i).1.2).2
      ownerF := fun y ↦ Classical.choose (hF_cov y)
      hownerF_A0 := fun y ↦ (Classical.choose_spec (hF_cov y)).1
      hownerF_A1 := fun y ↦ (Classical.choose_spec (hF_cov y)).2
      M_Q := fun i j_idx ↦ Classical.choose (hex_Q i j_idx)
      Q_fam := fun i j_idx ↦ Classical.choose (Classical.choose_spec (hex_Q i j_idx))
      ownerQ := fun i j_idx U ↦
        Classical.choose ((Classical.choose_spec (Classical.choose_spec (hex_Q i j_idx))).2 U)
      hownerQ_sub := fun i j_idx U ↦
        Classical.choose_spec ((Classical.choose_spec (Classical.choose_spec (hex_Q i j_idx))).2 U) }
  have hMQ_le : ∀ (i : Fin D.M_F) (j_idx : Fin (A + 1)),
      (D.M_Q i j_idx : ℝ) ≤
        ((k + 1 : ℕ) : ℝ) ^ 2 * (Nat.choose C_sz (A + j_idx.val) : ℝ) *
          (2 : ℝ) ^ (-(2 * ((A + j_idx.val : ℕ) : ℝ))) :=
    fun i j_idx ↦ (Classical.choose_spec (Classical.choose_spec (hex_Q i j_idx))).1
  have _ : Nonempty (TcColor A) := ⟨⟨⟨0, Nat.zero_lt_succ A⟩, ⟨0, Nat.zero_lt_succ _⟩⟩⟩
  obtain ⟨sub', hsub'_comp, hsub'_L, hsub'_R⟩ :=
    exists_repaired_colored_circuit k S (tcRawSub D) (tcRawSub_eval_sum D) (tcRbd A B_sz S)
      (tcRawSub_degR_le D hBC h2AS hCkS)
  refine ⟨sub', hsub'_comp, ?_, ?_⟩
  · intro c x mu th
    let j := A + c.1.val
    let t_z := A + c.1.val + c.2.val
    have hjC : j ≤ C_sz := by have := c.1.isLt; omega
    have ht2j : t_z ≤ 2 * j := by have := c.2.isLt; dsimp only [t_z, j]; omega
    have hJ_le : (Fintype.card (TcColor A) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast tcColor_card_le A k (by omega)
    have havg := tcRawSub_avg_degL_le D hBC h4AC hMF_le hMQ_le c
    have hg1 := choose_le_gibbs C_sz j hjC hp1_0 hp1_1
    have hg2 := choose_le_gibbs (2 * j) t_z ht2j hp2_0 hp2_1
    have havg_nn : 0 ≤ (∑ u : BinStr k, ((tcRawSub D c).degL u : ℝ)) / ((2 : ℝ) ^ k) :=
      div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (by positivity)
    calc
      ((sub' c).degL x : ℝ)
          ≤ 2 * (Fintype.card (TcColor A) : ℝ) *
              ((∑ u : BinStr k, ((tcRawSub D c).degL u : ℝ)) / ((2 : ℝ) ^ k)) := hsub'_L c x
      _ ≤ 2 * (((k + 1 : ℕ) : ℝ) ^ 2) *
            (3 * ((k + 1 : ℕ) : ℝ) ^ 6 *
              (2 : ℝ) ^ ((k : ℝ) * tcKappa a c_rat s - 4 * (j : ℝ)) *
              (Nat.choose C_sz j : ℝ) * (Nat.choose (2 * j) t_z : ℝ)) := by
        have h2J : 2 * (Fintype.card (TcColor A) : ℝ) ≤ 2 * (((k + 1 : ℕ) : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hJ_le (by norm_num)
        exact mul_le_mul h2J havg havg_nn (by positivity)
      _ = 6 * ((k + 1 : ℕ) : ℝ) ^ 8 *
            (2 : ℝ) ^ ((k : ℝ) * tcKappa a c_rat s - 4 * (j : ℝ)) *
            ((Nat.choose C_sz j : ℝ) * (Nat.choose (2 * j) t_z : ℝ)) := by ring
      _ ≤ 6 * ((k + 1 : ℕ) : ℝ) ^ 8 *
            (2 : ℝ) ^ ((k : ℝ) * tcKappa a c_rat s - 4 * (j : ℝ)) *
            ((2 : ℝ) ^ (-(j : ℝ) * Real.logb 2 p1 - ((C_sz - j : ℕ) : ℝ) * Real.logb 2 (1 - p1)) *
              (2 : ℝ) ^ (-(t_z : ℝ) * Real.logb 2 p2 -
                ((2 * j - t_z : ℕ) : ℝ) * Real.logb 2 (1 - p2))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul hg1 hg2 (Nat.cast_nonneg _) (by positivity)
      _ = 6 * ((k + 1 : ℕ) : ℝ) ^ 8 *
            (2 : ℝ) ^ ((k : ℝ) * gibbsL a c_rat p1 p2 s mu th) := by
        rw [← mul_assoc (6 * ((k + 1 : ℕ) : ℝ) ^ 8 * _),
          mul_assoc (6 * ((k + 1 : ℕ) : ℝ) ^ 8),
          mul_assoc (6 * ((k + 1 : ℕ) : ℝ) ^ 8),
          ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
        congr 2
        exact gibbsL_exp_eq k C_sz j t_z a p1 p2 s hk1 hjC ht2j
  · intro c y mu th
    let j := A + c.1.val
    have hjA : c.1.val ≤ A := by have := c.1.isLt; omega
    have hdtj : c.2.val ≤ j := by have := c.2.isLt; dsimp only [j]; omega
    have hSB : S ≤ B_sz + 2 * A := by omega
    have hg3 := choose_le_gibbs A c.1.val hjA hp3_0 hp3_1
    have hg4 := choose_le_gibbs j c.2.val hdtj hp4_0 hp4_1
    have hR_nat := hsub'_R c y
    have hR_real : ((sub' c).degR y : ℝ) ≤
        ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ ((B_sz + 2 * A - S : ℕ) : ℝ) *
          ((Nat.choose A c.1.val : ℝ) * (Nat.choose j c.2.val : ℝ)) := by
      have hcast : ((sub' c).degR y : ℝ) ≤ (((k + 1) * tcRbd A B_sz S c : ℕ) : ℝ) := by
        exact_mod_cast hR_nat
      refine le_trans hcast (le_of_eq ?_)
      dsimp only [tcRbd, j]
      push_cast
      rw [Real.rpow_natCast]
      ring
    calc
      ((sub' c).degR y : ℝ)
          ≤ ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ ((B_sz + 2 * A - S : ℕ) : ℝ) *
              ((2 : ℝ) ^ (-(c.1.val : ℝ) * Real.logb 2 p3 -
                  ((A - c.1.val : ℕ) : ℝ) * Real.logb 2 (1 - p3)) *
                (2 : ℝ) ^ (-(c.2.val : ℝ) * Real.logb 2 p4 -
                  ((j - c.2.val : ℕ) : ℝ) * Real.logb 2 (1 - p4))) := by
        refine le_trans hR_real ?_
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul hg3 hg4 (Nat.cast_nonneg _) (by positivity)
      _ = ((k + 1 : ℕ) : ℝ) *
            (2 : ℝ) ^ ((k : ℝ) * gibbsR a b_rat p3 p4 s mu th) := by
        rw [← mul_assoc (((k + 1 : ℕ) : ℝ) * _),
          mul_assoc ((k + 1 : ℕ) : ℝ),
          mul_assoc ((k + 1 : ℕ) : ℝ),
          ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
        congr 2
        exact gibbsR_exp_eq k S A B_sz c.1.val c.2.val p3 p4 hk1 hSB hjA hdtj

end Ye2612

end
