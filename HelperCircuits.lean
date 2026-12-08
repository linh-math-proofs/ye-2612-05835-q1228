module
public import Defs
public import HelperPrelim

@[expose] public section

namespace Ye2612

/-! ### General Finite-Gate Integer Circuits & Colored Families -/

structure GenCircuit (X Y : Type) where
  Mid : Type
  fintypeMid : Fintype Mid
  L : X → Mid → ℤ
  R : Mid → Y → ℤ

attribute [instance] GenCircuit.fintypeMid

def GenCircuit.eval {X Y : Type} (C : GenCircuit X Y) (x : X) (y : Y) : ℤ :=
  ∑ m : C.Mid, C.L x m * C.R m y

def GenCircuit.Computes {X Y : Type} (C : GenCircuit X Y) (M : X → Y → ℤ) : Prop :=
  ∀ x y, C.eval x y = M x y

def GenCircuit.degL {X Y : Type} (C : GenCircuit X Y) (x : X) : ℕ :=
  (Finset.univ.filter (fun m : C.Mid ↦ C.L x m ≠ 0)).card

def GenCircuit.degR {X Y : Type} (C : GenCircuit X Y) (y : Y) : ℕ :=
  (Finset.univ.filter (fun m : C.Mid ↦ C.R m y ≠ 0)).card

noncomputable def GenCircuit.toExactZCircuit {n : ℕ} (C : GenCircuit (BinStr n) (Query n))
    (hcomp : C.Computes (fun x y ↦ partialMatchKron n x y)) : ExactZCircuit n :=
  let e : C.Mid ≃ Fin (Fintype.card C.Mid) := Fintype.equivFin C.Mid
  ⟨⟨Fintype.card C.Mid,
    (Matrix.of fun x j ↦ C.L x (e.symm j), Matrix.of fun j y ↦ C.R (e.symm j) y)⟩, by
    ext x y
    simp only [Matrix.mul_apply, Matrix.of_apply]
    exact (e.symm.sum_comp (fun m ↦ C.L x m * C.R m y)).trans (hcomp x y)⟩

theorem GenCircuit.toExactZCircuit_maxDeg_le {n : ℕ} (C : GenCircuit (BinStr n) (Query n))
    (hcomp : C.Computes (fun x y ↦ partialMatchKron n x y)) (D : ℕ)
    (hL : ∀ x, C.degL x ≤ D) (hR : ∀ y, C.degR y ≤ D) :
    (C.toExactZCircuit hcomp).maxDeg ≤ D := by
  let e : C.Mid ≃ Fin (Fintype.card C.Mid) := Fintype.equivFin C.Mid
  refine max_le ?_ ?_
  · refine Finset.sup_le fun x _ ↦ ?_
    have hcard : (C.toExactZCircuit hcomp).degL x = C.degL x := by
      dsimp only [ExactZCircuit.degL, GenCircuit.degL, GenCircuit.toExactZCircuit, Matrix.of_apply]
      rw [← Finset.card_map e.symm.toEmbedding]
      congr 1
      ext m
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact (Finset.mem_filter.mp hj).2
      · intro hm
        exact ⟨e m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [e] using hm⟩,
          e.symm_apply_apply m⟩
    rw [hcard]
    exact hL x
  · refine Finset.sup_le fun y _ ↦ ?_
    have hcard : (C.toExactZCircuit hcomp).degR y = C.degR y := by
      dsimp only [ExactZCircuit.degR, GenCircuit.degR, GenCircuit.toExactZCircuit, Matrix.of_apply]
      rw [← Finset.card_map e.symm.toEmbedding]
      congr 1
      ext m
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact (Finset.mem_filter.mp hj).2
      · intro hm
        exact ⟨e m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [e] using hm⟩,
          e.symm_apply_apply m⟩
    rw [hcard]
    exact hR y

def sigmaGenCircuit {X Y I : Type} [Fintype I] (F : I → GenCircuit X Y) : GenCircuit X Y where
  Mid := Σ i : I, (F i).Mid
  fintypeMid := inferInstance
  L := fun x p ↦ (F p.1).L x p.2
  R := fun p y ↦ (F p.1).R p.2 y

theorem sigmaGenCircuit_eval {X Y I : Type} [Fintype I] (F : I → GenCircuit X Y) (x : X) (y : Y) :
    (sigmaGenCircuit F).eval x y = ∑ i : I, (F i).eval x y := by
  unfold sigmaGenCircuit GenCircuit.eval
  exact Fintype.sum_sigma (f := fun p : (Σ i : I, (F i).Mid) ↦ (F p.1).L x p.2 * (F p.1).R p.2 y)

theorem sigmaGenCircuit_degL_le {X Y I : Type} [Fintype I] (F : I → GenCircuit X Y) (x : X) :
    (sigmaGenCircuit F).degL x ≤ ∑ i : I, (F i).degL x := by
  classical
  unfold sigmaGenCircuit GenCircuit.degL
  dsimp only
  have hsub :
      Finset.univ.filter (fun p : (Σ i : I, (F i).Mid) ↦ (F p.1).L x p.2 ≠ 0) ⊆
        Finset.univ.sigma (fun i : I ↦ Finset.univ.filter (fun m : (F i).Mid ↦ (F i).L x m ≠ 0)) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sigma] at hp ⊢
    exact hp
  exact le_trans (Finset.card_le_card hsub) (le_of_eq (Finset.card_sigma _ _))

theorem sigmaGenCircuit_degR_le {X Y I : Type} [Fintype I] (F : I → GenCircuit X Y) (y : Y) :
    (sigmaGenCircuit F).degR y ≤ ∑ i : I, (F i).degR y := by
  classical
  unfold sigmaGenCircuit GenCircuit.degR
  dsimp only
  have hsub :
      Finset.univ.filter (fun p : (Σ i : I, (F i).Mid) ↦ (F p.1).R p.2 y ≠ 0) ⊆
        Finset.univ.sigma (fun i : I ↦ Finset.univ.filter (fun m : (F i).Mid ↦ (F i).R m y ≠ 0)) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sigma] at hp ⊢
    exact hp
  exact le_trans (Finset.card_le_card hsub) (le_of_eq (Finset.card_sigma _ _))

def prodGenCircuit {X₁ Y₁ X₂ Y₂ : Type}
    (C₁ : GenCircuit X₁ Y₁) (C₂ : GenCircuit X₂ Y₂) : GenCircuit (X₁ × X₂) (Y₁ × Y₂) where
  Mid := C₁.Mid × C₂.Mid
  fintypeMid := inferInstance
  L := fun x p ↦ C₁.L x.1 p.1 * C₂.L x.2 p.2
  R := fun p y ↦ C₁.R p.1 y.1 * C₂.R p.2 y.2

theorem prodGenCircuit_eval {X₁ Y₁ X₂ Y₂ : Type}
    (C₁ : GenCircuit X₁ Y₁) (C₂ : GenCircuit X₂ Y₂) (x : X₁ × X₂) (y : Y₁ × Y₂) :
    (prodGenCircuit C₁ C₂).eval x y = C₁.eval x.1 y.1 * C₂.eval x.2 y.2 := by
  unfold prodGenCircuit GenCircuit.eval
  dsimp only
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun m₁ _ ↦ Finset.sum_congr rfl fun m₂ _ ↦ ?_
  ring

theorem prodGenCircuit_degL_le {X₁ Y₁ X₂ Y₂ : Type}
    (C₁ : GenCircuit X₁ Y₁) (C₂ : GenCircuit X₂ Y₂) (x : X₁ × X₂) :
    (prodGenCircuit C₁ C₂).degL x ≤ C₁.degL x.1 * C₂.degL x.2 := by
  classical
  unfold prodGenCircuit GenCircuit.degL
  dsimp only
  have hsub :
      Finset.univ.filter (fun p : C₁.Mid × C₂.Mid ↦ C₁.L x.1 p.1 * C₂.L x.2 p.2 ≠ 0) ⊆
        (Finset.univ.filter (fun m₁ ↦ C₁.L x.1 m₁ ≠ 0)) ×ˢ
          (Finset.univ.filter (fun m₂ ↦ C₂.L x.2 m₂ ≠ 0)) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mul_ne_zero_iff,
      Finset.mem_product] at hp ⊢
    exact hp
  exact le_trans (Finset.card_le_card hsub) (le_of_eq (Finset.card_product _ _))

theorem prodGenCircuit_degR_le {X₁ Y₁ X₂ Y₂ : Type}
    (C₁ : GenCircuit X₁ Y₁) (C₂ : GenCircuit X₂ Y₂) (y : Y₁ × Y₂) :
    (prodGenCircuit C₁ C₂).degR y ≤ C₁.degR y.1 * C₂.degR y.2 := by
  classical
  unfold prodGenCircuit GenCircuit.degR
  dsimp only
  have hsub :
      Finset.univ.filter (fun p : C₁.Mid × C₂.Mid ↦ C₁.R p.1 y.1 * C₂.R p.2 y.2 ≠ 0) ⊆
        (Finset.univ.filter (fun m₁ ↦ C₁.R m₁ y.1 ≠ 0)) ×ˢ
          (Finset.univ.filter (fun m₂ ↦ C₂.R m₂ y.2 ≠ 0)) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mul_ne_zero_iff,
      Finset.mem_product] at hp ⊢
    exact hp
  exact le_trans (Finset.card_le_card hsub) (le_of_eq (Finset.card_product _ _))

def pullbackGenCircuit {X Y X' Y' : Type} (f : X → X') (g : Y → Y')
    (C : GenCircuit X' Y') : GenCircuit X Y where
  Mid := C.Mid
  fintypeMid := C.fintypeMid
  L := fun x m ↦ C.L (f x) m
  R := fun m y ↦ C.R m (g y)

theorem pullbackGenCircuit_eval {X Y X' Y' : Type} (f : X → X') (g : Y → Y')
    (C : GenCircuit X' Y') (x : X) (y : Y) :
    (pullbackGenCircuit f g C).eval x y = C.eval (f x) (g y) := rfl

theorem pullbackGenCircuit_degL {X Y X' Y' : Type} (f : X → X') (g : Y → Y')
    (C : GenCircuit X' Y') (x : X) :
    (pullbackGenCircuit f g C).degL x = C.degL (f x) := rfl

theorem pullbackGenCircuit_degR {X Y X' Y' : Type} (f : X → X') (g : Y → Y')
    (C : GenCircuit X' Y') (y : Y) :
    (pullbackGenCircuit f g C).degR y = C.degR (g y) := rfl

structure ColCircuit (X Y : Type) where
  Color : Type
  fintypeColor : Fintype Color
  nonemptyColor : Nonempty Color
  sub : Color → GenCircuit X Y

attribute [instance] ColCircuit.fintypeColor ColCircuit.nonemptyColor

def ColCircuit.Computes {X Y : Type} (B : ColCircuit X Y) (M : X → Y → ℤ) : Prop :=
  ∀ x y, (∑ z : B.Color, (B.sub z).eval x y) = M x y

def kronPowFunc {X Y : Type} (M : X → Y → ℤ) (d : ℕ) (x : Fin d → X) (y : Fin d → Y) : ℤ :=
  ∏ i : Fin d, M (x i) (y i)

/-! ### Reusable Superset Covering Lemma (Fact 2 applied to `powersetCard`) -/

theorem exists_superset_cover {α : Type} [DecidableEq α] (E : Finset α) (s b m : ℕ)
    (hsb : s ≤ b) (hbE : b ≤ E.card) (hEm : E.card ≤ m) (hm1 : 1 ≤ m) :
    ∃ (M : ℕ) (f : Fin M → ↥(Finset.powersetCard b E)),
      1 ≤ M ∧
      (M : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * (Nat.choose E.card s : ℝ) / (Nat.choose b s : ℝ) ∧
      ∀ U : ↥(Finset.powersetCard s E), ∃ i : Fin M, U.1 ⊆ (f i).1 := by
  let UType := ↥(Finset.powersetCard s E)
  let VType := ↥(Finset.powersetCard b E)
  have hcardU : Fintype.card UType = Nat.choose E.card s := by
    rw [Fintype.card_coe, Finset.card_powersetCard]
  have hcardV : Fintype.card VType = Nat.choose E.card b := by
    rw [Fintype.card_coe, Finset.card_powersetCard]
  have hch_b_pos : 0 < Nat.choose b s := Nat.choose_pos hsb
  have hch_E_pos : 0 < Nat.choose E.card b := Nat.choose_pos hbE
  have hch_Es_pos : 0 < Nat.choose E.card s := Nat.choose_pos (le_trans hsb hbE)
  have _ : Nonempty VType := Fintype.card_pos_iff.mp (by rw [hcardV]; exact hch_E_pos)
  let c : ℕ := Nat.choose (E.card - s) (b - s)
  have hc_pos : 1 ≤ c := Nat.choose_pos (Nat.sub_le_sub_right hbE s)
  have hcov : ∀ u : UType, c ≤ (Finset.univ.filter (fun v : VType ↦ u.1 ⊆ v.1)).card := by
    intro u
    obtain ⟨hu_sub, hu_card⟩ := Finset.mem_powersetCard.mp u.2
    let rem := E \ u.1
    have hrem_card : rem.card = E.card - s := by
      dsimp only [rem]
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hu_sub, hu_card]
    let emb : ↥(Finset.powersetCard (b - s) rem) ↪ VType :=
      { toFun := fun w ↦ ⟨u.1 ∪ w.1, by
          obtain ⟨hw_sub, hw_card⟩ := Finset.mem_powersetCard.mp w.2
          have hdisj : Disjoint u.1 w.1 := by
            rw [Finset.disjoint_left]
            intro a ha_u ha_w
            exact (Finset.mem_sdiff.mp (hw_sub ha_w)).2 ha_u
          refine Finset.mem_powersetCard.mpr ⟨Finset.union_subset hu_sub
            (le_trans hw_sub Finset.sdiff_subset), ?_⟩
          rw [Finset.card_union_of_disjoint hdisj, hu_card, hw_card]
          omega⟩
        inj' := by
          intro w₁ w₂ heq
          have hu_val : u.1 ∪ w₁.1 = u.1 ∪ w₂.1 := congrArg Subtype.val heq
          apply Subtype.ext
          ext a
          have hw₁_sub := (Finset.mem_powersetCard.mp w₁.2).1
          have hw₂_sub := (Finset.mem_powersetCard.mp w₂.2).1
          constructor
          · intro ha₁
            have hnotu : a ∉ u.1 := (Finset.mem_sdiff.mp (hw₁_sub ha₁)).2
            have hin : a ∈ u.1 ∪ w₂.1 := hu_val ▸ Finset.mem_union_right _ ha₁
            exact (Finset.mem_union.mp hin).resolve_left hnotu
          · intro ha₂
            have hnotu : a ∉ u.1 := (Finset.mem_sdiff.mp (hw₂_sub ha₂)).2
            have hin : a ∈ u.1 ∪ w₁.1 := hu_val.symm ▸ Finset.mem_union_right _ ha₂
            exact (Finset.mem_union.mp hin).resolve_left hnotu }
    have hsub : (Finset.univ : Finset ↥(Finset.powersetCard (b - s) rem)).map emb ⊆
        Finset.univ.filter (fun v : VType ↦ u.1 ⊆ v.1) := by
      intro v hv
      rcases Finset.mem_map.mp hv with ⟨w, _, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_left⟩
    calc
      c = (Finset.powersetCard (b - s) rem).card := by
        rw [Finset.card_powersetCard, hrem_card]
      _ = ((Finset.univ : Finset ↥(Finset.powersetCard (b - s) rem)).map emb).card := by
        rw [Finset.card_map, Finset.card_univ, Fintype.card_coe]
      _ ≤ (Finset.univ.filter (fun v : VType ↦ u.1 ⊆ v.1)).card :=
        Finset.card_le_card hsub
  let q : ℝ := (Nat.choose b s : ℝ) / (Nat.choose E.card s : ℝ)
  have hq0 : 0 < q := by dsimp only [q]; positivity
  have hq_le_one : q ≤ 1 := by
    dsimp only [q]
    rw [div_le_one (by exact_mod_cast hch_Es_pos)]
    exact_mod_cast Nat.choose_le_choose s hbE
  have hq_ratio : q ≤ (c : ℝ) / (Fintype.card VType : ℝ) := by
    rw [hcardV]
    dsimp only [q, c]
    have hid_nat : Nat.choose E.card b * Nat.choose b s =
        Nat.choose E.card s * Nat.choose (E.card - s) (b - s) :=
      Nat.choose_mul hsb
    have hid_real : (Nat.choose E.card b : ℝ) * (Nat.choose b s : ℝ) =
        (Nat.choose E.card s : ℝ) * (Nat.choose (E.card - s) (b - s) : ℝ) := by
      exact_mod_cast hid_nat
    apply le_of_eq
    rw [div_eq_div_iff (by exact_mod_cast (ne_of_gt hch_Es_pos))
      (by exact_mod_cast (ne_of_gt hch_E_pos))]
    linarith
  let M : ℕ := Nat.floor ((m : ℝ) / q) + 1
  have hM1 : 1 ≤ M := by omega
  have hM_gt : (m : ℝ) < q * (M : ℝ) := by
    have hlt : (m : ℝ) / q < (M : ℝ) := by
      dsimp only [M]
      rw [Nat.cast_add, Nat.cast_one]
      exact Nat.lt_floor_add_one _
    rwa [div_lt_iff₀ hq0, mul_comm] at hlt
  have hM_le : (M : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * (Nat.choose E.card s : ℝ) / (Nat.choose b s : ℝ) := by
    have hfl : (Nat.floor ((m : ℝ) / q) : ℝ) ≤ (m : ℝ) / q :=
      Nat.floor_le (div_nonneg (Nat.cast_nonneg m) (le_of_lt hq0))
    have h1q : 1 ≤ 1 / q := one_le_one_div hq0 hq_le_one
    have hsum : (M : ℝ) ≤ ((m + 1 : ℕ) : ℝ) / q := by
      dsimp only [M]
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_add, Nat.cast_one, add_div]
      linarith
    refine le_trans hsum (le_of_eq ?_)
    dsimp only [q]
    field_simp
  have hU_exp : (Fintype.card UType : ℝ) ≤ Real.exp (m : ℝ) := by
    rw [hcardU]
    have hch_2 : Nat.choose E.card s ≤ 2 ^ m :=
      le_trans (Nat.choose_le_two_pow E.card s) (Nat.pow_le_pow_right (by decide) hEm)
    calc
      (Nat.choose E.card s : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast hch_2
      _ = Real.exp ((m : ℝ) * Real.log 2) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
          Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
      _ ≤ Real.exp (m : ℝ) := by
        rw [Real.exp_le_exp]
        have hm_pos : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        nlinarith [log_two_lt_one]
  obtain ⟨f, hf⟩ := exists_cover_of_prob (fun (u : UType) (v : VType) ↦ u.1 ⊆ v.1)
    c M q (m : ℝ) hc_pos hcov hq0 hq_ratio hU_exp hM_gt
  exact ⟨M, f, hM1, hM_le, hf⟩

/-! ### Partial-Match Slices & Flip Symmetries -/

theorem P₁_eq_ite (a : Fin 2) (b : Fin 3) :
    P₁ a b = if b = qStar ∨ a.val = b.val then 1 else 0 := by
  fin_cases a <;> fin_cases b <;> rfl

theorem partialMatchKron_eq_ite (n : ℕ) (x : BinStr n) (y : Query n) :
    partialMatchKron n x y =
      if ∀ i : Fin n, y i = qStar ∨ (x i).val = (y i).val then 1 else 0 := by
  change (∏ i : Fin n, P₁ (x i) (y i)) = _
  split_ifs with h
  · refine Finset.prod_eq_one fun i _ ↦ ?_
    rw [P₁_eq_ite]
    split_ifs with hi
    · rfl
    · exact absurd (h i) hi
  · push Not at h
    obtain ⟨i₀, hi₀⟩ := h
    apply Finset.prod_eq_zero (Finset.mem_univ i₀)
    rw [P₁_eq_ite]
    split_ifs with hi
    · rcases hi with h1 | h2
      · exact absurd h1 hi₀.1
      · exact absurd h2 hi₀.2
    · rfl

def specPos {n : ℕ} (y : Query n) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n ↦ y i ≠ qStar)

abbrev SliceQuery (n K : ℕ) : Type :=
  {y : Query n // (specPos y).card = K}

def sliceTarget (n K : ℕ) (x : BinStr n) (y : SliceQuery n K) : ℤ :=
  partialMatchKron n x y.1

def flipBit (a b : Fin 2) : Fin 2 :=
  ⟨(a.val + b.val) % 2, Nat.mod_lt _ (by decide)⟩

theorem flipBit_invol (a b : Fin 2) : flipBit (flipBit a b) b = a := by
  fin_cases a <;> fin_cases b <;> rfl

theorem flipBit_comm (a b : Fin 2) : flipBit a b = flipBit b a := by
  fin_cases a <;> fin_cases b <;> rfl

def flipStr {n : ℕ} (x psi : BinStr n) : BinStr n :=
  fun i ↦ flipBit (x i) (psi i)

theorem flipStr_invol {n : ℕ} (x psi : BinStr n) : flipStr (flipStr x psi) psi = x := by
  funext i
  exact flipBit_invol (x i) (psi i)

theorem flipStr_comm {n : ℕ} (x psi : BinStr n) : flipStr x psi = flipStr psi x := by
  funext i
  exact flipBit_comm (x i) (psi i)

def flipSym (s : Fin 3) (b : Fin 2) : Fin 3 :=
  if h : s.val < 2 then ⟨(s.val + b.val) % 2, by omega⟩ else qStar

theorem flipSym_eq_qStar_iff (s : Fin 3) (b : Fin 2) :
    flipSym s b = qStar ↔ s = qStar := by
  fin_cases s <;> fin_cases b <;> decide

theorem P₁_flip (a b : Fin 2) (s : Fin 3) :
    P₁ (flipBit a b) (flipSym s b) = P₁ a s := by
  fin_cases a <;> fin_cases b <;> fin_cases s <;> rfl

def flipQuery {n : ℕ} (y : Query n) (psi : BinStr n) : Query n :=
  fun i ↦ flipSym (y i) (psi i)

theorem specPos_flipQuery {n : ℕ} (y : Query n) (psi : BinStr n) :
    specPos (flipQuery y psi) = specPos y := by
  ext i
  simp only [specPos, Finset.mem_filter, Finset.mem_univ, true_and, flipQuery,
    ne_eq, flipSym_eq_qStar_iff]

def flipSliceQuery {n K : ℕ} (y : SliceQuery n K) (psi : BinStr n) : SliceQuery n K :=
  ⟨flipQuery y.1 psi, by rw [specPos_flipQuery, y.2]⟩

theorem sliceTarget_flip {n K : ℕ} (x psi : BinStr n) (y : SliceQuery n K) :
    sliceTarget n K (flipStr x psi) (flipSliceQuery y psi) = sliceTarget n K x y := by
  unfold sliceTarget partialMatchKron flipSliceQuery flipStr flipQuery
  simp only [Matrix.of_apply]
  refine Finset.prod_congr rfl fun i _ ↦ P₁_flip (x i) (psi i) (y.1 i)

/-! ### Lemma 1: Fredman–Volper `PAR` Circuit on `P_{N, K}` -/

noncomputable def fvSliceCircuit (N K : ℕ) (r : ℝ)
    (hN1 : 1 ≤ N) (hK1 : 1 ≤ K) (hKN : K ≤ N - 1) (_hr0 : 0 < r) :
    {C : GenCircuit (BinStr N) (SliceQuery N K) //
      C.Computes (sliceTarget N K) ∧
      (∀ y, (C.degR y : ℝ) ≤ 2 * (2 : ℝ) ^ (r * (N : ℝ))) ∧
      (K + Nat.ceil (r * (N : ℝ)) ≥ N → ∀ x, C.degL x ≤ 1) ∧
      (K + Nat.ceil (r * (N : ℝ)) < N →
        ∀ x, (C.degL x : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ^ 2 *
          (2 : ℝ) ^ (fvLambda ((K : ℝ) / (N : ℝ)) r * (N : ℝ)))} := by
  classical
  let β : ℕ := min N (K + Nat.ceil (r * (N : ℝ)))
  have hKβ : K ≤ β := le_min (by omega) (Nat.le_add_right K _)
  have hβN : β ≤ N := min_le_left N _
  let E : Finset (Fin N) := Finset.univ
  have hE_card : E.card = N := by simp [E]
  have hcov_ex :
      ∃ (M : ℕ) (f : Fin M → ↥(Finset.powersetCard β E)),
        (K + Nat.ceil (r * (N : ℝ)) ≥ N → M = 1) ∧
        (K + Nat.ceil (r * (N : ℝ)) < N →
          (M : ℝ) ≤ ((N + 1 : ℕ) : ℝ) * (Nat.choose N K : ℝ) / (Nat.choose β K : ℝ)) ∧
        ∀ U : ↥(Finset.powersetCard K E), ∃ i : Fin M, U.1 ⊆ (f i).1 := by
    by_cases hge : K + Nat.ceil (r * (N : ℝ)) ≥ N
    · have hβ_eq : β = N := min_eq_left hge
      have hmemE : E ∈ Finset.powersetCard β E :=
        Finset.mem_powersetCard.mpr ⟨Finset.Subset.refl E, by rw [hE_card, hβ_eq]⟩
      refine ⟨1, fun _ ↦ ⟨E, hmemE⟩, fun _ ↦ rfl, fun hlt ↦ absurd hge (not_le.mpr hlt), ?_⟩
      intro U
      exact ⟨⟨0, by decide⟩, Finset.subset_univ _⟩
    · have hlt : K + Nat.ceil (r * (N : ℝ)) < N := not_le.mp hge
      obtain ⟨M, f, _, hM_le, hf⟩ :=
        exists_superset_cover E K β N hKβ (by rw [hE_card]; exact hβN)
          (by rw [hE_card]) hN1
      rw [hE_card] at hM_le
      exact ⟨M, f, fun hge' ↦ absurd hge' hge, fun _ ↦ hM_le, hf⟩
  let M : ℕ := Classical.choose hcov_ex
  let f := Classical.choose (Classical.choose_spec hcov_ex)
  obtain ⟨hM_eq1, hM_bd, hf_cov⟩ := Classical.choose_spec (Classical.choose_spec hcov_ex)
  let owner (y : SliceQuery N K) : Fin M :=
    Classical.choose (hf_cov ⟨specPos y.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, y.2⟩⟩)
  have howner_sub : ∀ y : SliceQuery N K, specPos y.1 ⊆ (f (owner y)).1 := fun y ↦
    Classical.choose_spec
      (hf_cov ⟨specPos y.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, y.2⟩⟩)
  let MidType := Σ i : Fin M, (↥((f i).1) → Fin 2)
  let C : GenCircuit (BinStr N) (SliceQuery N K) :=
    { Mid := MidType
      fintypeMid := inferInstance
      L := fun x p ↦ if (fun j : ↥((f p.1).1) ↦ x j.1) = p.2 then 1 else 0
      R := fun p y ↦
        if p.1 = owner y ∧ (∀ j : ↥((f p.1).1), y.1 j.1 = qStar ∨ (p.2 j).val = (y.1 j.1).val)
        then 1 else 0 }
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · intro x y
    unfold GenCircuit.eval
    let m₀ : MidType := ⟨owner y, fun j ↦ x j.1⟩
    rw [Finset.sum_eq_single m₀]
    · dsimp only [C, m₀]
      simp only [↓reduceIte, true_and, one_mul]
      rw [sliceTarget, partialMatchKron_eq_ite]
      by_cases hall : ∀ i : Fin N, y.1 i = qStar ∨ (x i).val = (y.1 i).val
      · have hsub_m : ∀ j : ↥((f (owner y)).1), y.1 j.1 = qStar ∨ (x j.1).val = (y.1 j.1).val :=
          fun j ↦ hall j.1
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hsub_m h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hall h)]
      · have hnot_sub : ¬ (∀ j : ↥((f (owner y)).1), y.1 j.1 = qStar ∨ (x j.1).val = (y.1 j.1).val) := by
          intro hsub_m
          apply hall
          intro i
          by_cases hstar : y.1 i = qStar
          · exact Or.inl hstar
          · exact hsub_m ⟨i, howner_sub y (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hstar⟩)⟩
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_sub),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hall)]
    · intro p _ hpne
      by_cases hp1 : p.1 = owner y
      · have hp2 : (fun j : ↥((f p.1).1) ↦ x j.1) ≠ p.2 := by
          intro heq
          apply hpne
          rcases p with ⟨i, σ⟩
          dsimp only at hp1 heq
          subst hp1
          subst heq
          rfl
        have hL0 : C.L x p = 0 := by dsimp only [C]; simp [hp2]
        rw [hL0, zero_mul]
      · have hR0 : C.R p y = 0 := by dsimp only [C]; simp [hp1]
        rw [hR0, mul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ m₀) hmem
  · intro y
    let B := (f (owner y)).1
    have hB_card : B.card = β := (Finset.mem_powersetCard.mp (f (owner y)).2).2
    let W := B \ specPos y.1
    have hW_card : W.card = β - K := by
      dsimp only [W]
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (howner_sub y), hB_card, y.2]
    let buildSigma (w : ↥W → Fin 2) : ↥B → Fin 2 := fun j ↦
      if hj : j.1 ∈ W then w ⟨j.1, hj⟩
      else ⟨(y.1 j.1).val % 2, Nat.mod_lt _ (by decide)⟩
    let embR : (↥W → Fin 2) ↪ MidType :=
      { toFun := fun w ↦ ⟨owner y, buildSigma w⟩
        inj' := by
          intro w₁ w₂ heq
          have hfn : buildSigma w₁ = buildSigma w₂ := eq_of_heq (Sigma.mk.inj heq).2
          funext ⟨a, ha⟩
          have haB : a ∈ B := (Finset.mem_sdiff.mp ha).1
          have hval := congrFun hfn ⟨a, haB⟩
          simpa [buildSigma, ha] using hval }
    have hsub :
        Finset.univ.filter (fun p : MidType ↦ C.R p y ≠ 0) ⊆ Finset.univ.map embR := by
      intro p hp
      have hR := (Finset.mem_filter.mp hp).2
      dsimp only [C] at hR
      split_ifs at hR with hcond
      · rcases p with ⟨i, σ⟩
        rcases hcond with ⟨rfl, hmatch⟩
        rw [Finset.mem_map]
        refine ⟨fun a ↦ σ ⟨a.1, (Finset.mem_sdiff.mp a.2).1⟩, Finset.mem_univ _, ?_⟩
        dsimp only [embR]
        refine Sigma.ext rfl (heq_of_eq (funext fun j ↦ ?_))
        change buildSigma (fun a ↦ σ ⟨a.1, (Finset.mem_sdiff.mp a.2).1⟩) j = σ j
        dsimp only [buildSigma]
        split_ifs with hjW
        · rfl
        · have hj_spec : j.1 ∈ specPos y.1 := by
            by_contra hns
            exact hjW (Finset.mem_sdiff.mpr ⟨j.2, hns⟩)
          have hnot_star : y.1 j.1 ≠ qStar := (Finset.mem_filter.mp hj_spec).2
          have hval_eq : (σ j).val = (y.1 j.1).val := (hmatch j).resolve_left hnot_star
          apply Fin.ext
          dsimp only
          rw [← hval_eq, Nat.mod_eq_of_lt (σ j).isLt]
      · exact absurd rfl hR
    have hdeg_nat : C.degR y ≤ 2 ^ (β - K) := by
      calc
        C.degR y ≤ (Finset.univ.map embR).card := Finset.card_le_card hsub
        _ = Fintype.card (↥W → Fin 2) := by rw [Finset.card_map, Finset.card_univ]
        _ = 2 ^ W.card := by simp
        _ = 2 ^ (β - K) := by rw [hW_card]
    have hβK_le : β - K ≤ Nat.ceil (r * (N : ℝ)) := by
      have : β ≤ K + Nat.ceil (r * (N : ℝ)) := min_le_right _ _
      omega
    have hpow_nat : C.degR y ≤ 2 ^ Nat.ceil (r * (N : ℝ)) :=
      le_trans hdeg_nat (Nat.pow_le_pow_right (by decide) hβK_le)
    have hceil_lt : (Nat.ceil (r * (N : ℝ)) : ℝ) ≤ r * (N : ℝ) + 1 := by
      have hpos : 0 < r * (N : ℝ) := by positivity
      exact le_of_lt (Nat.ceil_lt_add_one (le_of_lt hpos))
    calc
      (C.degR y : ℝ) ≤ ((2 ^ Nat.ceil (r * (N : ℝ)) : ℕ) : ℝ) := by exact_mod_cast hpow_nat
      _ = (2 : ℝ) ^ (Nat.ceil (r * (N : ℝ)) : ℝ) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
      _ ≤ (2 : ℝ) ^ (r * (N : ℝ) + 1) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hceil_lt
      _ = 2 * (2 : ℝ) ^ (r * (N : ℝ)) := by
        rw [Real.rpow_add (by norm_num), Real.rpow_one, mul_comm]
  · intro hge x
    have hM1 := hM_eq1 hge
    let embL : Fin M ↪ MidType :=
      { toFun := fun i ↦ ⟨i, fun j ↦ x j.1⟩
        inj' := fun i₁ i₂ heq ↦ (Sigma.mk.inj heq).1 }
    have hsub : Finset.univ.filter (fun p : MidType ↦ C.L x p ≠ 0) ⊆ Finset.univ.map embL := by
      intro p hp
      have hL := (Finset.mem_filter.mp hp).2
      dsimp only [C] at hL
      split_ifs at hL with heq
      · rcases p with ⟨i, σ⟩
        dsimp only at heq
        subst heq
        exact Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
      · exact absurd rfl hL
    calc
      C.degL x ≤ (Finset.univ.map embL).card := Finset.card_le_card hsub
      _ = M := by rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
      _ = 1 := hM1
  · intro hlt x
    let embL : Fin M ↪ MidType :=
      { toFun := fun i ↦ ⟨i, fun j ↦ x j.1⟩
        inj' := fun i₁ i₂ heq ↦ (Sigma.mk.inj heq).1 }
    have hsub : Finset.univ.filter (fun p : MidType ↦ C.L x p ≠ 0) ⊆ Finset.univ.map embL := by
      intro p hp
      have hL := (Finset.mem_filter.mp hp).2
      dsimp only [C] at hL
      split_ifs at hL with heq
      · rcases p with ⟨i, σ⟩
        dsimp only at heq
        subst heq
        exact Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
      · exact absurd rfl hL
    have hdeg_le_M : C.degL x ≤ M := by
      calc
        C.degL x ≤ (Finset.univ.map embL).card := Finset.card_le_card hsub
        _ = M := by rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have hβ_eq : β = K + Nat.ceil (r * (N : ℝ)) := min_eq_right (le_of_lt hlt)
    have hβ_pos : 1 ≤ β := by omega
    let s : ℝ := (K : ℝ) / (N : ℝ)
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    have hs_pos : 0 < s := by
      dsimp only [s]
      have : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
      positivity
    have hsr_le_β : s + r ≤ (β : ℝ) / (N : ℝ) := by
      dsimp only [s]
      rw [hβ_eq, Nat.cast_add, add_div]
      have hceil : r * (N : ℝ) ≤ (Nat.ceil (r * (N : ℝ)) : ℝ) := Nat.le_ceil _
      have hdiv : r ≤ (Nat.ceil (r * (N : ℝ)) : ℝ) / (N : ℝ) := (le_div_iff₀ hN_pos).mpr hceil
      linarith
    have hsr_gt_s : s < s + r := by linarith
    have hhc_mono : hc (s + r) s ≤ hc ((β : ℝ) / (N : ℝ)) s :=
      hc_mono_left hs_pos hsr_gt_s hsr_le_β
    have hs_le_βN : s ≤ (β : ℝ) / (N : ℝ) := le_trans (le_of_lt hsr_gt_s) hsr_le_β
    have hch_NK : (Nat.choose N K : ℝ) ≤ (2 : ℝ) ^ ((N : ℝ) * binEnt s) :=
      choose_le_two_pow_binEnt N K hN1 (by omega)
    have hch_βK_raw := two_pow_binEnt_le_mul_choose β K hKβ
    have hβ_pos_r : (0 : ℝ) < (β : ℝ) / (N : ℝ) := lt_of_lt_of_le hs_pos hs_le_βN
    have hhc_β :
        (β : ℝ) * binEnt ((K : ℝ) / (β : ℝ)) = (N : ℝ) * hc ((β : ℝ) / (N : ℝ)) s := by
      have hβr : (0 : ℝ) < (β : ℝ) := by exact_mod_cast hβ_pos
      have heq1 := hc_eq_mul_binEnt hβ_pos_r (le_of_lt hs_pos) hs_le_βN
      have hdiv_eq : s / ((β : ℝ) / (N : ℝ)) = (K : ℝ) / (β : ℝ) := by
        dsimp only [s]; field_simp
      rw [heq1, hdiv_eq]
      field_simp
    rw [hhc_β] at hch_βK_raw
    have hch_βK_pos : (0 : ℝ) < (Nat.choose β K : ℝ) := by
      exact_mod_cast (Nat.choose_pos hKβ)
    have hβ1_le : ((β + 1 : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : β + 1 ≤ N + 1)
    have hratio :
        (Nat.choose N K : ℝ) / (Nat.choose β K : ℝ) ≤
          ((N + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (fvLambda s r * (N : ℝ)) := by
      rw [div_le_iff₀ hch_βK_pos]
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ ((N : ℝ) * hc ((β : ℝ) / (N : ℝ)) s) := by positivity
      have h1 : (Nat.choose N K : ℝ) * (2 : ℝ) ^ ((N : ℝ) * hc ((β : ℝ) / (N : ℝ)) s) ≤
          (2 : ℝ) ^ ((N : ℝ) * binEnt s) * ((N + 1 : ℕ) : ℝ) * (Nat.choose β K : ℝ) := by
        have hch_βK_N : (2 : ℝ) ^ ((N : ℝ) * hc ((β : ℝ) / (N : ℝ)) s) ≤
            ((N + 1 : ℕ) : ℝ) * (Nat.choose β K : ℝ) :=
          le_trans hch_βK_raw (mul_le_mul_of_nonneg_right hβ1_le (le_of_lt hch_βK_pos))
        calc
          (Nat.choose N K : ℝ) * (2 : ℝ) ^ ((N : ℝ) * hc ((β : ℝ) / (N : ℝ)) s)
              ≤ (2 : ℝ) ^ ((N : ℝ) * binEnt s) * (((N + 1 : ℕ) : ℝ) * (Nat.choose β K : ℝ)) :=
            mul_le_mul hch_NK hch_βK_N (le_of_lt h2pos) (by positivity)
          _ = (2 : ℝ) ^ ((N : ℝ) * binEnt s) * ((N + 1 : ℕ) : ℝ) * (Nat.choose β K : ℝ) := by ring
      have hmul_inv := mul_le_mul_of_nonneg_right h1
        (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-((N : ℝ) * hc ((β : ℝ) / (N : ℝ)) s)))
      have hlhs :
          (Nat.choose N K : ℝ) * (2 : ℝ) ^ ((N : ℝ) * hc ((β : ℝ) / (N : ℝ)) s) *
              (2 : ℝ) ^ (-((N : ℝ) * hc ((β : ℝ) / (N : ℝ)) s)) =
            (Nat.choose N K : ℝ) := by
        rw [mul_assoc, ← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero, mul_one]
      rw [hlhs] at hmul_inv
      refine le_trans hmul_inv ?_
      have hrhs_eq :
          (2 : ℝ) ^ ((N : ℝ) * binEnt s) * ((N + 1 : ℕ) : ℝ) * (Nat.choose β K : ℝ) *
              (2 : ℝ) ^ (-((N : ℝ) * hc ((β : ℝ) / (N : ℝ)) s)) =
            ((N + 1 : ℕ) : ℝ) *
              (2 : ℝ) ^ ((N : ℝ) * (binEnt s - hc ((β : ℝ) / (N : ℝ)) s)) *
              (Nat.choose β K : ℝ) := by
        have hsub_eq : (N : ℝ) * binEnt s + -((N : ℝ) * hc ((β : ℝ) / (N : ℝ)) s) =
            (N : ℝ) * (binEnt s - hc ((β : ℝ) / (N : ℝ)) s) := by ring
        calc
          (2 : ℝ) ^ ((N : ℝ) * binEnt s) * ((N + 1 : ℕ) : ℝ) * (Nat.choose β K : ℝ) *
              (2 : ℝ) ^ (-((N : ℝ) * hc ((β : ℝ) / (N : ℝ)) s))
              = ((N + 1 : ℕ) : ℝ) *
                  ((2 : ℝ) ^ ((N : ℝ) * binEnt s) *
                    (2 : ℝ) ^ (-((N : ℝ) * hc ((β : ℝ) / (N : ℝ)) s))) *
                  (Nat.choose β K : ℝ) := by ring
          _ = ((N + 1 : ℕ) : ℝ) *
                (2 : ℝ) ^ ((N : ℝ) * (binEnt s - hc ((β : ℝ) / (N : ℝ)) s)) *
                (Nat.choose β K : ℝ) := by
              rw [← Real.rpow_add (by norm_num), hsub_eq]
      rw [hrhs_eq]
      refine mul_le_mul_of_nonneg_right ?_ (le_of_lt hch_βK_pos)
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      unfold fvLambda
      nlinarith
    calc
      (C.degL x : ℝ) ≤ (M : ℝ) := by exact_mod_cast hdeg_le_M
      _ ≤ ((N + 1 : ℕ) : ℝ) * (Nat.choose N K : ℝ) / (Nat.choose β K : ℝ) := hM_bd hlt
      _ = ((N + 1 : ℕ) : ℝ) * ((Nat.choose N K : ℝ) / (Nat.choose β K : ℝ)) := by ring
      _ ≤ ((N + 1 : ℕ) : ℝ) * (((N + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (fvLambda s r * (N : ℝ))) :=
        mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = ((N + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (fvLambda s r * (N : ℝ)) := by ring

/-! ### Lemma 2: One-Sided Flip Orbit Repair -/

theorem exists_repaired_colored_circuit {Z : Type} [Fintype Z] [Nonempty Z]
    (k S : ℕ) (sub : Z → GenCircuit (BinStr k) (SliceQuery k S))
    (hcomp : ∀ x y, (∑ z : Z, (sub z).eval x y) = sliceTarget k S x y)
    (Rbd : Z → ℕ)
    (hR : ∀ z y, (sub z).degR y ≤ Rbd z) :
    ∃ sub' : Z → GenCircuit (BinStr k) (SliceQuery k S),
      (∀ x y, (∑ z : Z, (sub' z).eval x y) = sliceTarget k S x y) ∧
      (∀ z x, ((sub' z).degL x : ℝ) ≤
        2 * (Fintype.card Z : ℝ) *
          ((∑ u : BinStr k, ((sub z).degL u : ℝ)) / ((2 : ℝ) ^ k))) ∧
      (∀ z y, (sub' z).degR y ≤ (k + 1) * Rbd z) := by
  classical
  let J : ℕ := Fintype.card Z
  have hJ_pos : 0 < J := Fintype.card_pos
  have hJ_rpos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJ_pos
  have hcardX : Fintype.card (BinStr k) = 2 ^ k := by simp [BinStr]
  let avgL (z : Z) : ℝ := (∑ u : BinStr k, ((sub z).degL u : ℝ)) / ((2 : ℝ) ^ k)
  let badZ (z : Z) : Finset (BinStr k) :=
    Finset.univ.filter (fun x : BinStr k ↦ 2 * (J : ℝ) * avgL z < ((sub z).degL x : ℝ))
  have hbadZ_bound : ∀ z : Z, 2 * (J : ℝ) * ((badZ z).card : ℝ) < (2 : ℝ) ^ k := by
    intro z
    by_cases hemp : badZ z = ∅
    · rw [hemp, Finset.card_empty, Nat.cast_zero, mul_zero]
      positivity
    · obtain ⟨x₀, hx₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      have hx₀_gt : 2 * (J : ℝ) * avgL z < ((sub z).degL x₀ : ℝ) := (Finset.mem_filter.mp hx₀).2
      have havg_nn : 0 ≤ avgL z := by
        dsimp only [avgL]
        exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (by positivity)
      have havg_pos : 0 < avgL z := by
        rcases eq_or_lt_of_le havg_nn with h0 | hpos
        · exfalso
          have h0' : avgL z = 0 := h0.symm
          rw [h0', mul_zero] at hx₀_gt
          have hsum0 : (∑ u : BinStr k, ((sub z).degL u : ℝ)) = 0 := by
            dsimp only [avgL] at h0'
            exact (div_eq_zero_iff.mp h0').resolve_right (by positivity)
          have hx0_le : ((sub z).degL x₀ : ℝ) ≤ ∑ u : BinStr k, ((sub z).degL u : ℝ) :=
            Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ x₀)
          linarith
        · exact hpos
      have hsum_lt :
          ((badZ z).card : ℝ) * (2 * (J : ℝ) * avgL z) <
            ∑ x ∈ badZ z, ((sub z).degL x : ℝ) := by
        have := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_iff_ne_empty.mpr hemp)
          (fun x hx ↦ (Finset.mem_filter.mp hx).2)
        simpa using this
      have hsub_sum :
          (∑ x ∈ badZ z, ((sub z).degL x : ℝ)) ≤ ∑ u : BinStr k, ((sub z).degL u : ℝ) :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.cast_nonneg _)
      have htot_eq : (∑ u : BinStr k, ((sub z).degL u : ℝ)) = ((2 : ℝ) ^ k) * avgL z := by
        dsimp only [avgL]; field_simp
      have hprod : (2 * (J : ℝ) * ((badZ z).card : ℝ)) * avgL z < ((2 : ℝ) ^ k) * avgL z := by
        linarith
      exact lt_of_mul_lt_mul_right hprod (le_of_lt havg_pos)
  let allBad : Finset (BinStr k) := Finset.univ.biUnion badZ
  have hallBad_lt : 2 * allBad.card < 2 ^ k := by
    have hcard_le : (allBad.card : ℝ) ≤ ∑ z : Z, ((badZ z).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have hmul_le :
        2 * (J : ℝ) * (allBad.card : ℝ) ≤ ∑ z : Z, (2 * (J : ℝ) * ((badZ z).card : ℝ)) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hcard_le (by positivity)
    have hsum_lt :
        (∑ z : Z, (2 * (J : ℝ) * ((badZ z).card : ℝ))) < ∑ _z : Z, ((2 : ℝ) ^ k) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun z _ ↦ hbadZ_bound z)
    have hrhs : (∑ _z : Z, ((2 : ℝ) ^ k)) = (J : ℝ) * ((2 : ℝ) ^ k) := by simp [J]
    have hreal : (J : ℝ) * (2 * (allBad.card : ℝ)) < (J : ℝ) * ((2 : ℝ) ^ k) := by linarith
    have h2 : 2 * (allBad.card : ℝ) < (2 : ℝ) ^ k :=
      lt_of_mul_lt_mul_left hreal (le_of_lt hJ_rpos)
    exact_mod_cast h2
  let good : Finset (BinStr k) := Finset.univ \ allBad
  have hgood_card : good.card = 2 ^ k - allBad.card := by
    dsimp only [good]
    rw [Finset.card_sdiff, Finset.card_univ, hcardX, Finset.inter_univ]
  have hcov_good :
      ∀ x : BinStr k, good.card ≤
        (Finset.univ.filter (fun psi : BinStr k ↦ flipStr x psi ∈ good)).card := by
    intro x
    let eFlip : BinStr k ≃ BinStr k :=
      { toFun := fun psi ↦ flipStr x psi
        invFun := fun u ↦ flipStr x u
        left_inv := fun psi ↦ by dsimp only; rw [flipStr_comm x psi, flipStr_comm x _, flipStr_invol]
        right_inv := fun u ↦ by dsimp only; rw [flipStr_comm x u, flipStr_comm x _, flipStr_invol] }
    have hmap :
        good.map eFlip.symm.toEmbedding ⊆
          Finset.univ.filter (fun psi : BinStr k ↦ flipStr x psi ∈ good) := by
      intro psi hpsi
      rcases Finset.mem_map.mp hpsi with ⟨u, hu, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.toEmbedding_apply]
      change eFlip (eFlip.symm u) ∈ good
      simpa using hu
    exact le_trans (by rw [Finset.card_map]) (Finset.card_le_card hmap)
  have hpow_lt :
      Fintype.card (BinStr k) * (Fintype.card (BinStr k) - good.card) ^ (k + 1) <
        Fintype.card (BinStr k) ^ (k + 1) := by
    rw [hcardX, hgood_card]
    have hsub_eq : 2 ^ k - (2 ^ k - allBad.card) = allBad.card := by
      have : allBad.card ≤ 2 ^ k := by omega
      omega
    rw [hsub_eq]
    calc
      2 ^ k * allBad.card ^ (k + 1)
          ≤ 2 ^ (k + 1) * allBad.card ^ (k + 1) := by
            refine Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
      _ = (2 * allBad.card) ^ (k + 1) := (Nat.mul_pow 2 allBad.card (k + 1)).symm
      _ < (2 ^ k) ^ (k + 1) := Nat.pow_lt_pow_left hallBad_lt (by omega)
  obtain ⟨psis, hpsis⟩ :=
    exists_cover_of_card_lt (fun x psi : BinStr k ↦ flipStr x psi ∈ good) good.card (k + 1)
      hcov_good hpow_lt
  let idxOf (x : BinStr k) : Fin (k + 1) := Classical.choose (hpsis x)
  have hidx_good : ∀ x : BinStr k, flipStr x (psis (idxOf x)) ∈ good :=
    fun x ↦ Classical.choose_spec (hpsis x)
  let sub' (z : Z) : GenCircuit (BinStr k) (SliceQuery k S) :=
    { Mid := (sub z).Mid × Fin (k + 1)
      fintypeMid := inferInstance
      L := fun x p ↦ if p.2 = idxOf x then (sub z).L (flipStr x (psis p.2)) p.1 else 0
      R := fun p y ↦ (sub z).R p.1 (flipSliceQuery y (psis p.2)) }
  refine ⟨sub', ?_, ?_, ?_⟩
  · intro x y
    have hper_z : ∀ z : Z, (sub' z).eval x y =
        (sub z).eval (flipStr x (psis (idxOf x))) (flipSliceQuery y (psis (idxOf x))) := by
      intro z
      unfold GenCircuit.eval
      dsimp only [sub']
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.sum_eq_single (idxOf x)]
      · simp
      · intro i _ hne
        simp [hne]
      · intro hmem
        exact absurd (Finset.mem_univ (idxOf x)) hmem
    simp_rw [hper_z]
    rw [hcomp, sliceTarget_flip]
  · intro z x
    let x' := flipStr x (psis (idxOf x))
    have hx'_good : x' ∈ good := hidx_good x
    have hx'_not_bad : x' ∉ badZ z := by
      intro hbz
      exact (Finset.mem_sdiff.mp hx'_good).2 (Finset.mem_biUnion.mpr ⟨z, Finset.mem_univ z, hbz⟩)
    have hx'_le : ((sub z).degL x' : ℝ) ≤ 2 * (J : ℝ) * avgL z := by
      by_contra hgt
      push Not at hgt
      exact hx'_not_bad (Finset.mem_filter.mpr ⟨Finset.mem_univ x', hgt⟩)
    let embL : (sub z).Mid ↪ (sub z).Mid × Fin (k + 1) :=
      { toFun := fun m ↦ (m, idxOf x)
        inj' := fun m₁ m₂ h ↦ (Prod.mk.inj h).1 }
    have hsub :
        Finset.univ.filter (fun p : (sub z).Mid × Fin (k + 1) ↦ (sub' z).L x p ≠ 0) ⊆
          (Finset.univ.filter (fun m : (sub z).Mid ↦ (sub z).L x' m ≠ 0)).map embL := by
      intro p hp
      have hL := (Finset.mem_filter.mp hp).2
      dsimp only [sub'] at hL
      split_ifs at hL with hi
      · rcases p with ⟨m, i⟩
        dsimp only at hi
        subst hi
        exact Finset.mem_map.mpr ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hL⟩, rfl⟩
      · exact absurd rfl hL
    have hdeg_le : (sub' z).degL x ≤ (sub z).degL x' := by
      calc
        (sub' z).degL x ≤ ((Finset.univ.filter (fun m ↦ (sub z).L x' m ≠ 0)).map embL).card :=
          Finset.card_le_card hsub
        _ = (sub z).degL x' := Finset.card_map _
    exact le_trans (by exact_mod_cast hdeg_le) hx'_le
  · intro z y
    have hsub :
        Finset.univ.filter (fun p : (sub z).Mid × Fin (k + 1) ↦ (sub' z).R p y ≠ 0) ⊆
          (Finset.univ : Finset (Fin (k + 1))).biUnion (fun i ↦
            (Finset.univ.filter (fun m : (sub z).Mid ↦
              (sub z).R m (flipSliceQuery y (psis i)) ≠ 0)).map
              ⟨fun m ↦ (m, i), fun m₁ m₂ h ↦ (Prod.mk.inj h).1⟩) := by
      intro p hp
      have hR := (Finset.mem_filter.mp hp).2
      dsimp only [sub'] at hR
      rcases p with ⟨m, i⟩
      refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩
      exact Finset.mem_map.mpr ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hR⟩, rfl⟩
    calc
      (sub' z).degR y
          ≤ ∑ i : Fin (k + 1),
              ((Finset.univ.filter (fun m : (sub z).Mid ↦
                (sub z).R m (flipSliceQuery y (psis i)) ≠ 0)).map
                ⟨fun m ↦ (m, i), fun m₁ m₂ h ↦ (Prod.mk.inj h).1⟩).card :=
        le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
      _ = ∑ i : Fin (k + 1), (sub z).degR (flipSliceQuery y (psis i)) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.card_map _
      _ ≤ ∑ _i : Fin (k + 1), Rbd z := Finset.sum_le_sum fun i _ ↦ hR z _
      _ = (k + 1) * Rbd z := by simp

/-! ### Lemma 5: Self-Contained Elementary Rebalancing Lemma -/

private theorem abs_exp_sub_exp_le {x y B : ℝ} (hx : x ≤ B) (hy : y ≤ B) :
    |Real.exp x - Real.exp y| ≤ Real.exp B * |x - y| := by
  rcases le_total y x with hyx | hxy
  · have hnonneg : 0 ≤ Real.exp x - Real.exp y := sub_nonneg.mpr (Real.exp_le_exp.mpr hyx)
    rw [abs_of_nonneg hnonneg, abs_of_nonneg (sub_nonneg.mpr hyx)]
    have h2 : 1 - Real.exp (y - x) ≤ x - y := by linarith [Real.add_one_le_exp (y - x)]
    have hmul := mul_le_mul_of_nonneg_left h2 (Real.exp_nonneg x)
    have hexp : Real.exp x * (1 - Real.exp (y - x)) = Real.exp x - Real.exp y := by
      rw [mul_sub, mul_one, ← Real.exp_add, add_sub_cancel]
    rw [hexp] at hmul
    exact le_trans hmul (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hx) (by linarith))
  · have hnonneg : 0 ≤ Real.exp y - Real.exp x := sub_nonneg.mpr (Real.exp_le_exp.mpr hxy)
    rw [abs_sub_comm, abs_of_nonneg hnonneg, abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]
    have h2 : 1 - Real.exp (x - y) ≤ y - x := by linarith [Real.add_one_le_exp (x - y)]
    have hmul := mul_le_mul_of_nonneg_left h2 (Real.exp_nonneg y)
    have hexp : Real.exp y * (1 - Real.exp (x - y)) = Real.exp y - Real.exp x := by
      rw [mul_sub, mul_one, ← Real.exp_add, add_sub_cancel]
    rw [hexp] at hmul
    exact le_trans hmul (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hy) (by linarith))

private theorem rpow_tilt_lipschitz {u v A τ₁ τ₂ : ℝ}
    (hu1 : 1 ≤ u) (huA : u ≤ A) (hv1 : 1 ≤ v) (hvA : v ≤ A)
    (hτ₁0 : 0 ≤ τ₁) (hτ₁1 : τ₁ ≤ 1) (hτ₂0 : 0 ≤ τ₂) (hτ₂1 : τ₂ ≤ 1) :
    |u ^ τ₁ * v ^ (1 - τ₁) - u ^ τ₂ * v ^ (1 - τ₂)| ≤ A * Real.log A * |τ₁ - τ₂| := by
  have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu1
  have hv0 : 0 < v := lt_of_lt_of_le zero_lt_one hv1
  have hA0 : 0 < A := lt_of_lt_of_le zero_lt_one (le_trans hu1 huA)
  have hlogu0 : 0 ≤ Real.log u := Real.log_nonneg hu1
  have hlogv0 : 0 ≤ Real.log v := Real.log_nonneg hv1
  have hloguA : Real.log u ≤ Real.log A := Real.log_le_log hu0 huA
  have hlogvA : Real.log v ≤ Real.log A := Real.log_le_log hv0 hvA
  let e₁ := τ₁ * Real.log u + (1 - τ₁) * Real.log v
  let e₂ := τ₂ * Real.log u + (1 - τ₂) * Real.log v
  have hrw1 : u ^ τ₁ * v ^ (1 - τ₁) = Real.exp e₁ := by
    rw [Real.rpow_def_of_pos hu0, Real.rpow_def_of_pos hv0, ← Real.exp_add]
    dsimp only [e₁]; ring_nf
  have hrw2 : u ^ τ₂ * v ^ (1 - τ₂) = Real.exp e₂ := by
    rw [Real.rpow_def_of_pos hu0, Real.rpow_def_of_pos hv0, ← Real.exp_add]
    dsimp only [e₂]; ring_nf
  have he₁ : e₁ ≤ Real.log A := by dsimp only [e₁]; nlinarith
  have he₂ : e₂ ≤ Real.log A := by dsimp only [e₂]; nlinarith
  rw [hrw1, hrw2]
  have habs_exp := abs_exp_sub_exp_le he₁ he₂
  rw [Real.exp_log hA0] at habs_exp
  have hdiff : e₁ - e₂ = (τ₁ - τ₂) * (Real.log u - Real.log v) := by
    dsimp only [e₁, e₂]; ring
  have hlog_diff : |Real.log u - Real.log v| ≤ Real.log A :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have he_diff : |e₁ - e₂| ≤ |τ₁ - τ₂| * Real.log A := by
    rw [hdiff, abs_mul]
    exact mul_le_mul_of_nonneg_left hlog_diff (abs_nonneg _)
  calc
    |Real.exp e₁ - Real.exp e₂| ≤ A * |e₁ - e₂| := habs_exp
    _ ≤ A * (|τ₁ - τ₂| * Real.log A) := mul_le_mul_of_nonneg_left he_diff (le_of_lt hA0)
    _ = A * Real.log A * |τ₁ - τ₂| := by ring

private noncomputable def rebalG (T : ℕ) (K lam : ℝ) (r : ℕ) : ℝ :=
  (1 - (r : ℝ) / (T : ℝ)) * Real.log lam - (K / 2) * ((r : ℝ) / (T : ℝ)) ^ 2

private noncomputable def rebalPhi (T : ℕ) (K lam : ℝ) : ℝ :=
  ∑ r ∈ Finset.range (T + 1), Real.exp (rebalG T K lam r)

private theorem rebalPhi_nonneg (T : ℕ) (K lam : ℝ) : 0 ≤ rebalPhi T K lam :=
  Finset.sum_nonneg fun _ _ ↦ Real.exp_nonneg _

private theorem rebalPhi_base {T : ℕ} {K lam : ℝ} (hT1 : 1 ≤ T) (hK0 : 0 < K) (hlam : 0 < lam) :
    1 + lam ≤ Real.exp (K / 2) * rebalPhi T K lam := by
  have h0T : (0 : ℕ) ≠ T := by omega
  have hT_ne : (T : ℝ) ≠ 0 := by exact_mod_cast (by omega : T ≠ 0)
  have hsub_pair : ({0, T} : Finset ℕ) ⊆ Finset.range (T + 1) := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
  have hphi_ge : Real.exp (rebalG T K lam 0) + Real.exp (rebalG T K lam T) ≤ rebalPhi T K lam := by
    unfold rebalPhi
    have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun r ↦ Real.exp (rebalG T K lam r))
      hsub_pair (fun _ _ _ ↦ Real.exp_nonneg _)
    rwa [Finset.sum_pair h0T] at this
  have hg0 : Real.exp (rebalG T K lam 0) = lam := by
    unfold rebalG
    simp [Real.exp_log hlam]
  have hgT : Real.exp (rebalG T K lam T) = Real.exp (-(K / 2)) := by
    unfold rebalG
    rw [div_self hT_ne]
    congr 1
    ring
  rw [hg0, hgT] at hphi_ge
  have hmul_exp := mul_le_mul_of_nonneg_left hphi_ge (Real.exp_nonneg (K / 2))
  have h1 : Real.exp (K / 2) * Real.exp (-(K / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hk_ge1 : 1 ≤ Real.exp (K / 2) := Real.one_le_exp (by linarith)
  nlinarith

private theorem rebalPhi_contract_step {Z : Type} [Fintype Z]
    (a b : Z → ℝ) (T : ℕ) (K M ε δ LA lam : ℝ) (r_star : ℕ)
    (hT2 : 2 ≤ T) (hK0 : 0 < K) (hlam : 0 < lam) (hε0 : 0 < ε) (hLA0 : 0 ≤ LA)
    (h1T : 1 / (T : ℝ) ≤ δ)
    (htail : LA * Real.exp (-(K / (T : ℝ) ^ 2)) ≤ ε / ((T + 1 : ℕ) : ℝ))
    (ha1 : ∀ z, 1 ≤ a z) (hb1 : ∀ z, 1 ≤ b z)
    (hr_star_mem : r_star ∈ Finset.range (T + 1))
    (hr_star_max : ∀ r ∈ Finset.range (T + 1), rebalG T K lam r ≤ rebalG T K lam r_star)
    (hUps_LA : ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 → (∑ z : Z, (a z) ^ τ * (b z) ^ (1 - τ)) ≤ LA)
    (hUps_near : ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 → |τ - (r_star : ℝ) / (T : ℝ)| ≤ δ →
      (∑ z : Z, (a z) ^ τ * (b z) ^ (1 - τ)) ≤ M - ε)
    (hMε_nn : 0 ≤ M - ε) :
    (∑ z : Z, a z * rebalPhi T K (lam * b z / a z)) ≤ M * rebalPhi T K lam := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hT_ne : (T : ℝ) ≠ 0 := ne_of_gt hT_pos
  let Ups (τ : ℝ) : ℝ := ∑ z : Z, (a z) ^ τ * (b z) ^ (1 - τ)
  have hdiag : (∑ z : Z, a z * rebalPhi T K (lam * b z / a z)) =
      ∑ r ∈ Finset.range (T + 1), Ups ((r : ℝ) / (T : ℝ)) * Real.exp (rebalG T K lam r) := by
    unfold rebalPhi
    dsimp only [Ups]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    have ha0 : 0 < a z := lt_of_lt_of_le zero_lt_one (ha1 z)
    have hb0 : 0 < b z := lt_of_lt_of_le zero_lt_one (hb1 z)
    let τ : ℝ := (r : ℝ) / (T : ℝ)
    change a z * Real.exp ((1 - τ) * Real.log (lam * b z / a z) - (K / 2) * τ ^ 2) =
      (a z) ^ τ * (b z) ^ (1 - τ) * Real.exp ((1 - τ) * Real.log lam - (K / 2) * τ ^ 2)
    rw [Real.rpow_def_of_pos ha0, Real.rpow_def_of_pos hb0]
    conv_lhs => rw [← Real.exp_log ha0]
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    rw [Real.exp_log ha0, Real.log_div (ne_of_gt (mul_pos hlam hb0)) (ne_of_gt ha0),
      Real.log_mul (ne_of_gt hlam) (ne_of_gt hb0)]
    ring
  rw [hdiag]
  have hr_star_le : r_star ≤ T := by have := Finset.mem_range.mp hr_star_mem; omega
  have hterm_le : ∀ r ∈ Finset.range (T + 1),
      Ups ((r : ℝ) / (T : ℝ)) * Real.exp (rebalG T K lam r) ≤
        (M - ε) * Real.exp (rebalG T K lam r) +
          (ε / ((T + 1 : ℕ) : ℝ)) * rebalPhi T K lam := by
    intro r hr
    have hr_le : r ≤ T := by have := Finset.mem_range.mp hr; omega
    let τ : ℝ := (r : ℝ) / (T : ℝ)
    have hτ0 : 0 ≤ τ := div_nonneg (Nat.cast_nonneg _) (le_of_lt hT_pos)
    have hτ1 : τ ≤ 1 := (div_le_one hT_pos).mpr (by exact_mod_cast hr_le)
    by_cases hnear : r_star ≤ r + 1 ∧ r ≤ r_star + 1
    · have habs_r : |(r : ℝ) - (r_star : ℝ)| ≤ 1 := by
        have hle1 : (r_star : ℝ) ≤ (r : ℝ) + 1 := by exact_mod_cast hnear.1
        have hle2 : (r : ℝ) ≤ (r_star : ℝ) + 1 := by exact_mod_cast hnear.2
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hdist : |τ - (r_star : ℝ) / (T : ℝ)| ≤ δ := by
        have hdiv_eq : |τ - (r_star : ℝ) / (T : ℝ)| = |(r : ℝ) - (r_star : ℝ)| / (T : ℝ) := by
          dsimp only [τ]
          rw [← sub_div, abs_div, abs_of_pos hT_pos]
        rw [hdiv_eq]
        exact le_trans (div_le_div_of_nonneg_right habs_r (le_of_lt hT_pos)) h1T
      have hu := hUps_near τ hτ0 hτ1 hdist
      have h1 : Ups τ * Real.exp (rebalG T K lam r) ≤ (M - ε) * Real.exp (rebalG T K lam r) :=
        mul_le_mul_of_nonneg_right hu (Real.exp_nonneg _)
      have hadd_nn : 0 ≤ (ε / ((T + 1 : ℕ) : ℝ)) * rebalPhi T K lam :=
        mul_nonneg (by positivity) (rebalPhi_nonneg T K lam)
      linarith
    · have hfar : r_star + 2 ≤ r ∨ r + 2 ≤ r_star := by omega
      have hexp_tail :
          Real.exp (rebalG T K lam r) ≤ Real.exp (-(K / (T : ℝ) ^ 2)) * rebalPhi T K lam := by
        rcases hfar with hhi | hlo
        · have hr1_mem : r_star + 1 ∈ Finset.range (T + 1) := Finset.mem_range.mpr (by omega)
          have hmax1 : rebalG T K lam (r_star + 1) ≤ rebalG T K lam r_star :=
            hr_star_max (r_star + 1) hr1_mem
          have hs_mem : r - 2 ∈ Finset.range (T + 1) := Finset.mem_range.mpr (by omega)
          have hrs_cast : ((r - 2 : ℕ) : ℝ) = (r : ℝ) - 2 := by
            exact_mod_cast Nat.cast_sub (by omega : 2 ≤ r)
          have hrs1_cast : ((r_star + 1 : ℕ) : ℝ) = (r_star : ℝ) + 1 := by push_cast; ring
          have hquad : rebalG T K lam (r - 2) - rebalG T K lam r =
              2 * (rebalG T K lam r_star - rebalG T K lam (r_star + 1)) +
                (K / (T : ℝ) ^ 2) * (2 * ((r : ℝ) - (r_star : ℝ) - 2) + 1) := by
            unfold rebalG
            rw [hrs_cast, hrs1_cast]
            field_simp
            ring
          have hrr : (0 : ℝ) ≤ (r : ℝ) - (r_star : ℝ) - 2 := by
            have : (r_star : ℝ) + 2 ≤ (r : ℝ) := by exact_mod_cast hhi
            linarith
          have hKT_pos : 0 < K / (T : ℝ) ^ 2 := by positivity
          have hdiff_ge : K / (T : ℝ) ^ 2 ≤ rebalG T K lam (r - 2) - rebalG T K lam r := by
            nlinarith
          have hg_le : rebalG T K lam r ≤ -(K / (T : ℝ) ^ 2) + rebalG T K lam (r - 2) := by
            linarith
          have hs_phi : Real.exp (rebalG T K lam (r - 2)) ≤ rebalPhi T K lam :=
            Finset.single_le_sum (fun _ _ ↦ Real.exp_nonneg _) hs_mem
          calc
            Real.exp (rebalG T K lam r)
                ≤ Real.exp (-(K / (T : ℝ) ^ 2) + rebalG T K lam (r - 2)) :=
              Real.exp_le_exp.mpr hg_le
            _ = Real.exp (-(K / (T : ℝ) ^ 2)) * Real.exp (rebalG T K lam (r - 2)) :=
              Real.exp_add _ _
            _ ≤ Real.exp (-(K / (T : ℝ) ^ 2)) * rebalPhi T K lam :=
              mul_le_mul_of_nonneg_left hs_phi (Real.exp_nonneg _)
        · have hr1_mem : r_star - 1 ∈ Finset.range (T + 1) := Finset.mem_range.mpr (by omega)
          have hmax1 : rebalG T K lam (r_star - 1) ≤ rebalG T K lam r_star :=
            hr_star_max (r_star - 1) hr1_mem
          have hs_mem : r + 2 ∈ Finset.range (T + 1) := Finset.mem_range.mpr (by omega)
          have hrs_cast : ((r_star - 1 : ℕ) : ℝ) = (r_star : ℝ) - 1 := by
            exact_mod_cast Nat.cast_sub (by omega : 1 ≤ r_star)
          have hr2_cast : ((r + 2 : ℕ) : ℝ) = (r : ℝ) + 2 := by push_cast; ring
          have hquad : rebalG T K lam (r + 2) - rebalG T K lam r =
              2 * (rebalG T K lam r_star - rebalG T K lam (r_star - 1)) +
                (K / (T : ℝ) ^ 2) * (2 * ((r_star : ℝ) - (r : ℝ) - 2) + 1) := by
            unfold rebalG
            rw [hrs_cast, hr2_cast]
            field_simp
            ring
          have hrr : (0 : ℝ) ≤ (r_star : ℝ) - (r : ℝ) - 2 := by
            have : (r : ℝ) + 2 ≤ (r_star : ℝ) := by exact_mod_cast hlo
            linarith
          have hKT_pos : 0 < K / (T : ℝ) ^ 2 := by positivity
          have hdiff_ge : K / (T : ℝ) ^ 2 ≤ rebalG T K lam (r + 2) - rebalG T K lam r := by
            nlinarith
          have hg_le : rebalG T K lam r ≤ -(K / (T : ℝ) ^ 2) + rebalG T K lam (r + 2) := by
            linarith
          have hs_phi : Real.exp (rebalG T K lam (r + 2)) ≤ rebalPhi T K lam :=
            Finset.single_le_sum (fun _ _ ↦ Real.exp_nonneg _) hs_mem
          calc
            Real.exp (rebalG T K lam r)
                ≤ Real.exp (-(K / (T : ℝ) ^ 2) + rebalG T K lam (r + 2)) :=
              Real.exp_le_exp.mpr hg_le
            _ = Real.exp (-(K / (T : ℝ) ^ 2)) * Real.exp (rebalG T K lam (r + 2)) :=
              Real.exp_add _ _
            _ ≤ Real.exp (-(K / (T : ℝ) ^ 2)) * rebalPhi T K lam :=
              mul_le_mul_of_nonneg_left hs_phi (Real.exp_nonneg _)
      have h1 : Ups τ * Real.exp (rebalG T K lam r) ≤
          LA * (Real.exp (-(K / (T : ℝ) ^ 2)) * rebalPhi T K lam) :=
        mul_le_mul (hUps_LA τ hτ0 hτ1) hexp_tail (Real.exp_nonneg _) hLA0
      have h2 : LA * (Real.exp (-(K / (T : ℝ) ^ 2)) * rebalPhi T K lam) ≤
          (ε / ((T + 1 : ℕ) : ℝ)) * rebalPhi T K lam := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right htail (rebalPhi_nonneg T K lam)
      have hnn : 0 ≤ (M - ε) * Real.exp (rebalG T K lam r) :=
        mul_nonneg hMε_nn (Real.exp_nonneg _)
      linarith
  calc
    (∑ r ∈ Finset.range (T + 1), Ups ((r : ℝ) / (T : ℝ)) * Real.exp (rebalG T K lam r))
        ≤ ∑ r ∈ Finset.range (T + 1),
            ((M - ε) * Real.exp (rebalG T K lam r) +
              (ε / ((T + 1 : ℕ) : ℝ)) * rebalPhi T K lam) :=
      Finset.sum_le_sum hterm_le
    _ = (M - ε) * rebalPhi T K lam +
          ((T + 1 : ℕ) : ℝ) * ((ε / ((T + 1 : ℕ) : ℝ)) * rebalPhi T K lam) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
      rfl
    _ = M * rebalPhi T K lam := by
      have hne : ((T + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp
      ring

private theorem rebal_tree_induction {X Y : Type} {h : ℕ} (M_mat : X → Y → ℤ)
    (Z : Fin h → Type) [∀ i, Fintype (Z i)]
    (B : ∀ i : Fin h, Z i → GenCircuit X Y)
    (a b : ∀ i : Fin h, Z i → ℝ)
    (T : ℕ) (K M : ℝ)
    (hT1 : 1 ≤ T) (hK0 : 0 < K) (hM0 : 0 < M)
    (hcomp : ∀ (i : Fin h) (x : X) (y : Y), (∑ z : Z i, (B i z).eval x y) = M_mat x y)
    (ha1 : ∀ i z, 1 ≤ a i z) (hb1 : ∀ i z, 1 ≤ b i z)
    (hdegL : ∀ i z x, ((B i z).degL x : ℝ) ≤ a i z)
    (hdegR : ∀ i z y, ((B i z).degR y : ℝ) ≤ b i z)
    (hcontract : ∀ lam : ℝ, 0 < lam →
      ∃ i : Fin h, (∑ z : Z i, a i z * rebalPhi T K (lam * b i z / a i z)) ≤
        M * rebalPhi T K lam) :
    ∀ (d : ℕ) (lam : ℝ), 0 < lam →
      ∃ E : GenCircuit (Fin d → X) (Fin d → Y),
        E.Computes (kronPowFunc M_mat d) ∧
        ∀ x y, (E.degL x : ℝ) + lam * (E.degR y : ℝ) ≤
          Real.exp (K / 2) * M ^ d * rebalPhi T K lam := by
  intro d
  induction d with
  | zero =>
    intro lam hlam
    let E₀ : GenCircuit (Fin 0 → X) (Fin 0 → Y) :=
      { Mid := Unit
        fintypeMid := inferInstance
        L := fun _ _ ↦ 1
        R := fun _ _ ↦ 1 }
    refine ⟨E₀, ?_, ?_⟩
    · intro x y
      simp [E₀, GenCircuit.eval, kronPowFunc]
    · intro x y
      have hL1 : E₀.degL x ≤ 1 := by
        have : Fintype.card E₀.Mid = 1 := rfl
        exact (Finset.card_filter_le _ _).trans_eq this
      have hR1 : E₀.degR y ≤ 1 := by
        have : Fintype.card E₀.Mid = 1 := rfl
        exact (Finset.card_filter_le _ _).trans_eq this
      have hLR : (E₀.degL x : ℝ) + lam * (E₀.degR y : ℝ) ≤ 1 + lam := by
        have hLr : (E₀.degL x : ℝ) ≤ 1 := by exact_mod_cast hL1
        have hRr : (E₀.degR y : ℝ) ≤ 1 := by exact_mod_cast hR1
        nlinarith
      have hbase := rebalPhi_base hT1 hK0 hlam
      simpa using le_trans hLR hbase
  | succ d ih =>
    intro lam hlam
    obtain ⟨i, hi_step⟩ := hcontract lam hlam
    have hex_sub : ∀ z : Z i,
        ∃ Ez : GenCircuit (Fin d → X) (Fin d → Y),
          Ez.Computes (kronPowFunc M_mat d) ∧
          ∀ x' y', (Ez.degL x' : ℝ) + (lam * b i z / a i z) * (Ez.degR y' : ℝ) ≤
            Real.exp (K / 2) * M ^ d * rebalPhi T K (lam * b i z / a i z) := by
      intro z
      have ha0 : 0 < a i z := lt_of_lt_of_le zero_lt_one (ha1 i z)
      have hb0 : 0 < b i z := lt_of_lt_of_le zero_lt_one (hb1 i z)
      exact ih (lam * b i z / a i z) (by positivity)
    let Ez (z : Z i) := Classical.choose (hex_sub z)
    have hEz_comp : ∀ z, (Ez z).Computes (kronPowFunc M_mat d) :=
      fun z ↦ (Classical.choose_spec (hex_sub z)).1
    have hEz_deg : ∀ z x' y',
        ((Ez z).degL x' : ℝ) + (lam * b i z / a i z) * ((Ez z).degR y' : ℝ) ≤
          Real.exp (K / 2) * M ^ d * rebalPhi T K (lam * b i z / a i z) :=
      fun z ↦ (Classical.choose_spec (hex_sub z)).2
    let splitX (x : Fin (d + 1) → X) : X × (Fin d → X) := (x 0, fun j ↦ x j.succ)
    let splitY (y : Fin (d + 1) → Y) : Y × (Fin d → Y) := (y 0, fun j ↦ y j.succ)
    let piece (z : Z i) : GenCircuit (Fin (d + 1) → X) (Fin (d + 1) → Y) :=
      pullbackGenCircuit splitX splitY (prodGenCircuit (B i z) (Ez z))
    let Ed1 := sigmaGenCircuit piece
    refine ⟨Ed1, ?_, ?_⟩
    · intro x y
      rw [sigmaGenCircuit_eval]
      have hp : ∀ z : Z i, (piece z).eval x y =
          (B i z).eval (x 0) (y 0) * kronPowFunc M_mat d (fun j ↦ x j.succ) (fun j ↦ y j.succ) := by
        intro z
        rw [pullbackGenCircuit_eval, prodGenCircuit_eval, hEz_comp z]
      simp_rw [hp, ← Finset.sum_mul, hcomp i (x 0) (y 0)]
      unfold kronPowFunc
      exact (Fin.prod_univ_succ fun j : Fin (d + 1) ↦ M_mat (x j) (y j)).symm
    · intro x y
      have hL_sum : (Ed1.degL x : ℝ) ≤
          ∑ z : Z i, a i z * ((Ez z).degL (fun j ↦ x j.succ) : ℝ) := by
        have h1 : (Ed1.degL x : ℝ) ≤ ∑ z : Z i, ((piece z).degL x : ℝ) := by
          exact_mod_cast sigmaGenCircuit_degL_le piece x
        refine le_trans h1 (Finset.sum_le_sum fun z _ ↦ ?_)
        have h2 : (piece z).degL x ≤ (B i z).degL (x 0) * (Ez z).degL (fun j ↦ x j.succ) := by
          rw [pullbackGenCircuit_degL]
          exact prodGenCircuit_degL_le (B i z) (Ez z) (splitX x)
        have h2r : ((piece z).degL x : ℝ) ≤
            ((B i z).degL (x 0) : ℝ) * ((Ez z).degL (fun j ↦ x j.succ) : ℝ) := by
          exact_mod_cast h2
        exact le_trans h2r (mul_le_mul_of_nonneg_right (hdegL i z (x 0)) (Nat.cast_nonneg _))
      have hR_sum : (Ed1.degR y : ℝ) ≤
          ∑ z : Z i, b i z * ((Ez z).degR (fun j ↦ y j.succ) : ℝ) := by
        have h1 : (Ed1.degR y : ℝ) ≤ ∑ z : Z i, ((piece z).degR y : ℝ) := by
          exact_mod_cast sigmaGenCircuit_degR_le piece y
        refine le_trans h1 (Finset.sum_le_sum fun z _ ↦ ?_)
        have h2 : (piece z).degR y ≤ (B i z).degR (y 0) * (Ez z).degR (fun j ↦ y j.succ) := by
          rw [pullbackGenCircuit_degR]
          exact prodGenCircuit_degR_le (B i z) (Ez z) (splitY y)
        have h2r : ((piece z).degR y : ℝ) ≤
            ((B i z).degR (y 0) : ℝ) * ((Ez z).degR (fun j ↦ y j.succ) : ℝ) := by
          exact_mod_cast h2
        exact le_trans h2r (mul_le_mul_of_nonneg_right (hdegR i z (y 0)) (Nat.cast_nonneg _))
      have hcomb : (Ed1.degL x : ℝ) + lam * (Ed1.degR y : ℝ) ≤
          ∑ z : Z i, a i z *
            (((Ez z).degL (fun j ↦ x j.succ) : ℝ) +
              (lam * b i z / a i z) * ((Ez z).degR (fun j ↦ y j.succ) : ℝ)) := by
        have hmulR := mul_le_mul_of_nonneg_left hR_sum (le_of_lt hlam)
        have hlin :
            (∑ z : Z i, a i z * ((Ez z).degL (fun j ↦ x j.succ) : ℝ)) +
                lam * (∑ z : Z i, b i z * ((Ez z).degR (fun j ↦ y j.succ) : ℝ)) =
              ∑ z : Z i, a i z *
                (((Ez z).degL (fun j ↦ x j.succ) : ℝ) +
                  (lam * b i z / a i z) * ((Ez z).degR (fun j ↦ y j.succ) : ℝ)) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          have hane : a i z ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (ha1 i z))
          field_simp
        linarith
      calc
        (Ed1.degL x : ℝ) + lam * (Ed1.degR y : ℝ)
            ≤ ∑ z : Z i, a i z *
                (Real.exp (K / 2) * M ^ d * rebalPhi T K (lam * b i z / a i z)) :=
          le_trans hcomb (Finset.sum_le_sum fun z _ ↦
            mul_le_mul_of_nonneg_left (hEz_deg z _ _) (by linarith [ha1 i z]))
        _ = Real.exp (K / 2) * M ^ d * ∑ z : Z i, a i z * rebalPhi T K (lam * b i z / a i z) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ ↦ by ring
        _ ≤ Real.exp (K / 2) * M ^ d * (M * rebalPhi T K lam) :=
          mul_le_mul_of_nonneg_left hi_step (by positivity)
        _ = Real.exp (K / 2) * M ^ (d + 1) * rebalPhi T K lam := by rw [pow_succ]; ring

theorem elementary_rebalancing {X Y : Type} [Nonempty X] [Nonempty Y] {h : ℕ} (M_mat : X → Y → ℤ)
    (Z : Fin h → Type) [∀ i, Fintype (Z i)]
    (B : ∀ i : Fin h, Z i → GenCircuit X Y)
    (a b : ∀ i : Fin h, Z i → ℝ)
    (M ε : ℝ)
    (hcomp : ∀ (i : Fin h) (x : X) (y : Y), (∑ z : Z i, (B i z).eval x y) = M_mat x y)
    (ha1 : ∀ i z, 1 ≤ a i z) (hb1 : ∀ i z, 1 ≤ b i z)
    (hdegL : ∀ i z x, ((B i z).degL x : ℝ) ≤ a i z)
    (hdegR : ∀ i z y, ((B i z).degR y : ℝ) ≤ b i z)
    (hM0 : 0 < M) (hε0 : 0 < ε)
    (hvol : ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 →
      ∃ i : Fin h, (∑ z : Z i, (a i z) ^ τ * (b i z) ^ (1 - τ)) ≤ M - 2 * ε) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ d : ℕ, ∃ E : GenCircuit (Fin d → X) (Fin d → Y),
        E.Computes (kronPowFunc M_mat d) ∧
        (∀ x, (E.degL x : ℝ) ≤ C₀ * M ^ d) ∧
        (∀ y, (E.degR y : ℝ) ≤ C₀ * M ^ d) := by
  let A_max : ℝ := 2 + ∑ i : Fin h, ∑ z : Z i, (a i z + b i z)
  let L_max : ℝ := 1 + ∑ i : Fin h, (Fintype.card (Z i) : ℝ)
  have hA_ge2 : 2 ≤ A_max := by
    dsimp only [A_max]
    have hsum_nn : 0 ≤ ∑ i : Fin h, ∑ z : Z i, (a i z + b i z) :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun z _ ↦ by
        have := ha1 i z; have := hb1 i z; linarith
    linarith
  have hL_ge1 : 1 ≤ L_max := by
    dsimp only [L_max]
    have hsum_nn : (0 : ℝ) ≤ ∑ i : Fin h, (Fintype.card (Z i) : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    linarith
  have ha_le_A : ∀ i z, a i z ≤ A_max := by
    intro i z
    have hz : a i z + b i z ≤ ∑ z' : Z i, (a i z' + b i z') :=
      Finset.single_le_sum (f := fun z' : Z i ↦ a i z' + b i z')
        (fun z' _ ↦ by have := ha1 i z'; have := hb1 i z'; linarith) (Finset.mem_univ z)
    have hi : (∑ z' : Z i, (a i z' + b i z')) ≤ ∑ i' : Fin h, ∑ z' : Z i', (a i' z' + b i' z') :=
      Finset.single_le_sum (f := fun i' : Fin h ↦ ∑ z' : Z i', (a i' z' + b i' z'))
        (fun i' _ ↦ Finset.sum_nonneg fun z' _ ↦ by have := ha1 i' z'; have := hb1 i' z'; linarith)
        (Finset.mem_univ i)
    dsimp only [A_max]
    have := hb1 i z
    linarith
  have hb_le_A : ∀ i z, b i z ≤ A_max := by
    intro i z
    have hz : a i z + b i z ≤ ∑ z' : Z i, (a i z' + b i z') :=
      Finset.single_le_sum (f := fun z' : Z i ↦ a i z' + b i z')
        (fun z' _ ↦ by have := ha1 i z'; have := hb1 i z'; linarith) (Finset.mem_univ z)
    have hi : (∑ z' : Z i, (a i z' + b i z')) ≤ ∑ i' : Fin h, ∑ z' : Z i', (a i' z' + b i' z') :=
      Finset.single_le_sum (f := fun i' : Fin h ↦ ∑ z' : Z i', (a i' z' + b i' z'))
        (fun i' _ ↦ Finset.sum_nonneg fun z' _ ↦ by have := ha1 i' z'; have := hb1 i' z'; linarith)
        (Finset.mem_univ i)
    dsimp only [A_max]
    have := ha1 i z
    linarith
  have hcard_le_L : ∀ i : Fin h, (Fintype.card (Z i) : ℝ) ≤ L_max := by
    intro i
    have hi : (Fintype.card (Z i) : ℝ) ≤ ∑ i' : Fin h, (Fintype.card (Z i') : ℝ) :=
      Finset.single_le_sum (f := fun i' : Fin h ↦ (Fintype.card (Z i') : ℝ))
        (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ i)
    dsimp only [L_max]
    linarith
  have hlogA_pos : 0 < Real.log A_max := Real.log_pos (by linarith)
  let δ : ℝ := ε / (L_max * A_max * Real.log A_max + 1)
  have hδ_pos : 0 < δ := div_pos hε0 (by positivity)
  let T : ℕ := Nat.ceil (2 / δ) + 2
  have hT2 : 2 ≤ T := by dsimp only [T]; omega
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have h1T_le_δ : 1 / (T : ℝ) ≤ δ := by
    have h2δ : 2 / δ ≤ (T : ℝ) := by
      dsimp only [T]
      have := Nat.le_ceil (2 / δ)
      push_cast
      linarith
    have h2 : 2 ≤ (T : ℝ) * δ := (div_le_iff₀ hδ_pos).mp h2δ
    rw [div_le_iff₀ hT_pos]
    linarith
  let K : ℝ := (T : ℝ) ^ 2 * Real.log (((T + 1 : ℕ) : ℝ) * L_max * A_max / ε + 1) + 1
  have harg_pos : 0 < ((T + 1 : ℕ) : ℝ) * L_max * A_max / ε + 1 := by
    have : 0 ≤ ((T + 1 : ℕ) : ℝ) * L_max * A_max / ε := by positivity
    linarith
  have hK_pos : 0 < K := by
    dsimp only [K]
    have harg_ge1 : 1 ≤ ((T + 1 : ℕ) : ℝ) * L_max * A_max / ε + 1 := by
      have : 0 ≤ ((T + 1 : ℕ) : ℝ) * L_max * A_max / ε := by positivity
      linarith
    have hlog_nn : 0 ≤ Real.log (((T + 1 : ℕ) : ℝ) * L_max * A_max / ε + 1) :=
      Real.log_nonneg harg_ge1
    positivity
  have htail_small :
      (L_max * A_max) * Real.exp (-(K / (T : ℝ) ^ 2)) ≤ ε / ((T + 1 : ℕ) : ℝ) := by
    have hKT : Real.log (((T + 1 : ℕ) : ℝ) * L_max * A_max / ε + 1) ≤ K / (T : ℝ) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      dsimp only [K]
      linarith
    have hexp_ge : ((T + 1 : ℕ) : ℝ) * L_max * A_max / ε + 1 ≤ Real.exp (K / (T : ℝ) ^ 2) := by
      rw [← Real.exp_log harg_pos]
      exact Real.exp_le_exp.mpr hKT
    have hgt : ((T + 1 : ℕ) : ℝ) * L_max * A_max / ε ≤ Real.exp (K / (T : ℝ) ^ 2) := by linarith
    have hmul1 : ((T + 1 : ℕ) : ℝ) * L_max * A_max ≤ Real.exp (K / (T : ℝ) ^ 2) * ε :=
      (div_le_iff₀ hε0).mp hgt
    have hmul2 := mul_le_mul_of_nonneg_right hmul1 (Real.exp_nonneg (-(K / (T : ℝ) ^ 2)))
    have hcancel :
        Real.exp (K / (T : ℝ) ^ 2) * ε * Real.exp (-(K / (T : ℝ) ^ 2)) = ε := by
      calc
        Real.exp (K / (T : ℝ) ^ 2) * ε * Real.exp (-(K / (T : ℝ) ^ 2))
            = ε * (Real.exp (K / (T : ℝ) ^ 2) * Real.exp (-(K / (T : ℝ) ^ 2))) := by ring
        _ = ε * 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        _ = ε := mul_one ε
    rw [hcancel] at hmul2
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hcontract : ∀ lam : ℝ, 0 < lam →
      ∃ i : Fin h, (∑ z : Z i, a i z * rebalPhi T K (lam * b i z / a i z)) ≤
        M * rebalPhi T K lam := by
    intro lam hlam
    obtain ⟨r_star, hr_star_mem, hr_star_max⟩ :=
      Finset.exists_max_image (Finset.range (T + 1)) (rebalG T K lam) Finset.nonempty_range_add_one
    have hr_star_le : r_star ≤ T := by have := Finset.mem_range.mp hr_star_mem; omega
    let τ_star : ℝ := (r_star : ℝ) / (T : ℝ)
    have hτ_star0 : 0 ≤ τ_star := div_nonneg (Nat.cast_nonneg _) (le_of_lt hT_pos)
    have hτ_star1 : τ_star ≤ 1 := (div_le_one hT_pos).mpr (by exact_mod_cast hr_star_le)
    obtain ⟨i, hi_vol⟩ := hvol τ_star hτ_star0 hτ_star1
    have hMε_nn : 0 ≤ M - ε := by
      have hUps_nn : 0 ≤ ∑ z : Z i, (a i z) ^ τ_star * (b i z) ^ (1 - τ_star) :=
        Finset.sum_nonneg fun z _ ↦ by
          have hu0 : 0 ≤ a i z := by linarith [ha1 i z]
          have hv0 : 0 ≤ b i z := by linarith [hb1 i z]
          positivity
      linarith
    have hUps_LA : ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 →
        (∑ z : Z i, (a i z) ^ τ * (b i z) ^ (1 - τ)) ≤ L_max * A_max := by
      intro τ hτ0 hτ1
      calc
        (∑ z : Z i, (a i z) ^ τ * (b i z) ^ (1 - τ)) ≤ ∑ _z : Z i, A_max := by
          refine Finset.sum_le_sum fun z _ ↦ ?_
          have hu0 : 0 < a i z := lt_of_lt_of_le zero_lt_one (ha1 i z)
          have hv0 : 0 < b i z := lt_of_lt_of_le zero_lt_one (hb1 i z)
          have hA0 : 0 < A_max := by linarith
          rw [Real.rpow_def_of_pos hu0, Real.rpow_def_of_pos hv0, ← Real.exp_add,
            ← Real.exp_log hA0, Real.exp_le_exp]
          have hlu : Real.log (a i z) ≤ Real.log A_max := Real.log_le_log hu0 (ha_le_A i z)
          have hlv : Real.log (b i z) ≤ Real.log A_max := Real.log_le_log hv0 (hb_le_A i z)
          nlinarith
        _ = (Fintype.card (Z i) : ℝ) * A_max := by simp
        _ ≤ L_max * A_max := mul_le_mul_of_nonneg_right (hcard_le_L i) (by linarith)
    have hUps_near : ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 → |τ - τ_star| ≤ δ →
        (∑ z : Z i, (a i z) ^ τ * (b i z) ^ (1 - τ)) ≤ M - ε := by
      intro τ hτ0 hτ1 hdist
      have hdiff :
          (∑ z : Z i, (a i z) ^ τ * (b i z) ^ (1 - τ)) -
            (∑ z : Z i, (a i z) ^ τ_star * (b i z) ^ (1 - τ_star)) ≤
          L_max * A_max * Real.log A_max * |τ - τ_star| := by
        rw [← Finset.sum_sub_distrib]
        calc
          (∑ z : Z i, ((a i z) ^ τ * (b i z) ^ (1 - τ) - (a i z) ^ τ_star * (b i z) ^ (1 - τ_star)))
              ≤ ∑ z : Z i, |(a i z) ^ τ * (b i z) ^ (1 - τ) - (a i z) ^ τ_star * (b i z) ^ (1 - τ_star)| :=
            Finset.sum_le_sum fun _ _ ↦ le_abs_self _
          _ ≤ ∑ _z : Z i, (A_max * Real.log A_max * |τ - τ_star|) :=
            Finset.sum_le_sum fun z _ ↦
              rpow_tilt_lipschitz (ha1 i z) (ha_le_A i z) (hb1 i z) (hb_le_A i z)
                hτ0 hτ1 hτ_star0 hτ_star1
          _ = (Fintype.card (Z i) : ℝ) * (A_max * Real.log A_max * |τ - τ_star|) := by simp
          _ ≤ L_max * (A_max * Real.log A_max * |τ - τ_star|) :=
            mul_le_mul_of_nonneg_right (hcard_le_L i) (by positivity)
          _ = L_max * A_max * Real.log A_max * |τ - τ_star| := by ring
      have hstep : L_max * A_max * Real.log A_max * |τ - τ_star| ≤ ε := by
        calc
          L_max * A_max * Real.log A_max * |τ - τ_star|
              ≤ L_max * A_max * Real.log A_max * δ :=
            mul_le_mul_of_nonneg_left hdist (by positivity)
          _ ≤ (L_max * A_max * Real.log A_max + 1) * δ :=
            mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hδ_pos)
          _ = ε := mul_div_cancel₀ ε (ne_of_gt (by positivity))
      linarith
    exact ⟨i, rebalPhi_contract_step (a i) (b i) T K M ε δ (L_max * A_max) lam r_star
      hT2 hK_pos hlam hε0 (by positivity) h1T_le_δ htail_small (ha1 i) (hb1 i)
      hr_star_mem hr_star_max hUps_LA hUps_near hMε_nn⟩
  have htree := rebal_tree_induction M_mat Z B a b T K M (by omega) hK_pos hM0
    hcomp ha1 hb1 hdegL hdegR hcontract
  let C₀ : ℝ := Real.exp (K / 2) * rebalPhi T K 1 + 1
  have hPhi1_nn : 0 ≤ rebalPhi T K 1 := rebalPhi_nonneg T K 1
  have hC₀_pos : 0 < C₀ := by dsimp only [C₀]; positivity
  refine ⟨C₀, hC₀_pos, fun d ↦ ?_⟩
  obtain ⟨E, hE_comp, hE_deg⟩ := htree d 1 zero_lt_one
  refine ⟨E, hE_comp, ?_, ?_⟩
  · intro x
    let y₀ : Fin d → Y := fun _ ↦ Classical.arbitrary Y
    have h := hE_deg x y₀
    have hR_nn : (0 : ℝ) ≤ (E.degR y₀ : ℝ) := Nat.cast_nonneg _
    have hM_nn : 0 ≤ M ^ d := pow_nonneg (le_of_lt hM0) d
    dsimp only [C₀]
    nlinarith
  · intro y
    let x₀ : Fin d → X := fun _ ↦ Classical.arbitrary X
    have h := hE_deg x₀ y
    have hL_nn : (0 : ℝ) ≤ (E.degL x₀ : ℝ) := Nat.cast_nonneg _
    have hM_nn : 0 ≤ M ^ d := pow_nonneg (le_of_lt hM0) d
    dsimp only [C₀]
    nlinarith

end Ye2612

end
