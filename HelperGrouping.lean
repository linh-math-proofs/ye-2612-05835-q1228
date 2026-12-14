module
public import Defs
public import HelperPrelim
public import HelperCircuits

@[expose] public section

namespace Ye2612

/-! ### Stack Replay & Generalized Block Grouping (Lemma 4) -/

private def winCount (p : ℕ → Bool) (w : List ℕ) : ℕ :=
  (w.filter p).length

private theorem winCount_append (p : ℕ → Bool) (u v : List ℕ) :
    winCount p (u ++ v) = winCount p u + winCount p v := by
  unfold winCount
  rw [List.filter_append, List.length_append]

private theorem winCount_cons (p : ℕ → Bool) (a : ℕ) (w : List ℕ) :
    winCount p (a :: w) = (if p a then 1 else 0) + winCount p w := by
  unfold winCount
  rw [List.filter_cons]
  split_ifs <;> simp [Nat.add_comm]

private theorem winCount_slide_step (p : ℕ → Bool) (k i : ℕ) (stk : List ℕ)
    (hi : i + 1 + k ≤ stk.length) :
    winCount p ((stk.drop i).take k) ≤ winCount p ((stk.drop (i + 1)).take k) + 1 ∧
      winCount p ((stk.drop (i + 1)).take k) ≤ winCount p ((stk.drop i).take k) + 1 := by
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
  · simp [winCount]
  · obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le hk_pos
    have hdrop_ne : stk.drop i ≠ [] := by
      intro hemp
      have hlen := congrArg List.length hemp
      rw [List.length_drop, List.length_nil] at hlen
      omega
    obtain ⟨a, tl, hcons⟩ := List.exists_cons_of_ne_nil hdrop_ne
    have hdrop_succ : stk.drop (i + 1) = tl := by
      have : stk.drop (i + 1) = (stk.drop i).drop 1 := by rw [List.drop_drop, Nat.add_comm]
      rw [this, hcons, List.drop_succ_cons, List.drop_zero]
    have htl_len : 1 + k' ≤ tl.length := by
      have hlen := congrArg List.length hcons
      rw [List.length_drop, List.length_cons] at hlen
      omega
    have h1 : (stk.drop i).take (1 + k') = a :: tl.take k' := by
      rw [hcons, Nat.add_comm 1 k', List.take_succ_cons]
    have h2 : (stk.drop (i + 1)).take (1 + k') = tl.take k' ++ (tl.drop k').take 1 := by
      rw [hdrop_succ, Nat.add_comm 1 k', List.take_add]
    rw [h1, h2, winCount_cons, winCount_append]
    have hle1 : winCount p ((tl.drop k').take 1) ≤ 1 := by
      unfold winCount
      calc
        ((tl.drop k').take 1 |>.filter p).length ≤ ((tl.drop k').take 1).length :=
          List.length_filter_le _ _
        _ ≤ 1 := List.length_take_le 1 _
    split_ifs <;> omega

private theorem list_partition_sum_winCount (p : ℕ → Bool) (k : ℕ) :
    ∀ (q : ℕ) (stk : List ℕ), stk.length = k * q →
      winCount p stk = ∑ j ∈ Finset.range q, winCount p ((stk.drop (k * j)).take k)
  | 0, stk, hlen => by
      have hnil : stk = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
      subst hnil
      simp [winCount]
  | q + 1, stk, hlen => by
      have hsplit : stk = stk.take k ++ stk.drop k := (List.take_append_drop k stk).symm
      have hdrop_len : (stk.drop k).length = k * q := by
        rw [List.length_drop, hlen]
        ring_nf
        omega
      have ih := list_partition_sum_winCount p k q (stk.drop k) hdrop_len
      conv_lhs => rw [hsplit, winCount_append]
      rw [ih, Finset.sum_range_succ']
      simp only [Nat.mul_zero, List.drop_zero]
      rw [Nat.add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [List.drop_drop]
      have heq : k + k * j = k * (j + 1) := by ring
      rw [heq]

private def runStack (k S : ℕ) (p : ℕ → Bool) : ℕ → List ℕ × List (List ℕ) × Finset ℕ
  | 0 => ([], [], ∅)
  | t + 1 =>
      let (stk, blks, pops) := runStack k S p t
      let stk1 := t :: stk
      if k ≤ stk1.length ∧ winCount p (stk1.take k) = S then
        (stk1.drop k, stk1.take k :: blks, insert t pops)
      else
        (stk1, blks, pops)

private def replayStack (k : ℕ) (pops : Finset ℕ) : ℕ → List ℕ × List (List ℕ)
  | 0 => ([], [])
  | t + 1 =>
      let (stk, blks) := replayStack k pops t
      let stk1 := t :: stk
      if t ∈ pops then
        (stk1.drop k, stk1.take k :: blks)
      else
        (stk1, blks)

private theorem runStack_invariants (k S : ℕ) (hk1 : 1 ≤ k) (p : ℕ → Bool) (n : ℕ) :
    let (stk, blks, pops) := runStack k S p n
    stk.length + k * blks.length = n ∧
    winCount p stk + S * blks.length = winCount p (List.range n) ∧
    pops.card = blks.length ∧
    (∀ x ∈ pops, x < n) ∧
    (∀ b ∈ blks, b.length = k ∧ winCount p b = S ∧ ∀ x ∈ b, x < n) ∧
    (∀ x ∈ stk, x < n) ∧
    (∀ x, x < n → x ∈ stk ∨ ∃ b ∈ blks, x ∈ b) ∧
    (∀ i, i + k ≤ stk.length → winCount p ((stk.drop i).take k) ≠ S) := by
  induction n with
  | zero =>
    dsimp only [runStack]
    refine ⟨by simp, by simp [winCount], by simp, by simp, by simp, by simp, by simp, ?_⟩
    intro i hi
    simp only [List.length_nil] at hi
    omega
  | succ t ih =>
    rcases hprev : runStack k S p t with ⟨stk, blks, pops⟩
    rw [hprev] at ih
    rcases ih with ⟨hlen, hcnt, hpcard, hplt, hblks, hstk_lt, hcov, hwin⟩
    have hrange_succ : winCount p (List.range (t + 1)) =
        winCount p (List.range t) + (if p t then 1 else 0) := by
      rw [List.range_succ, winCount_append]
      unfold winCount
      rw [List.filter_cons]
      split_ifs <;> rfl
    dsimp only [runStack]
    rw [hprev]
    dsimp only
    let stk1 := t :: stk
    have hstk1_len : stk1.length = stk.length + 1 := List.length_cons
    have hstk1_cnt : winCount p stk1 = (if p t then 1 else 0) + winCount p stk :=
      winCount_cons p t stk
    split_ifs with hpop
    · dsimp only
      rcases hpop with ⟨hk_le, htake_S⟩
      have htake_len : (stk1.take k).length = k := List.length_take_of_le hk_le
      have hsplit1 : stk1 = stk1.take k ++ stk1.drop k := (List.take_append_drop k stk1).symm
      have ht_notin_pops : t ∉ pops := fun hmem ↦ Nat.lt_irrefl t (hplt t hmem)
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [List.length_drop, hstk1_len, List.length_cons]
        have : k ≤ stk.length + 1 := hk_le
        have : k * (blks.length + 1) = k * blks.length + k := by ring
        omega
      · have hcnt_split : winCount p stk1 = winCount p (stk1.take k) + winCount p (stk1.drop k) := by
          conv_lhs => rw [hsplit1, winCount_append]
        dsimp only [stk1] at hcnt_split hstk1_cnt
        rw [List.length_cons, hrange_succ, Nat.mul_add, Nat.mul_one]
        omega
      · rw [Finset.card_insert_of_notMem ht_notin_pops, List.length_cons, hpcard]
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hmem
        · omega
        · exact Nat.lt_succ_of_lt (hplt x hmem)
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hmem
        · refine ⟨htake_len, htake_S, fun x hx ↦ ?_⟩
          have hx1 : x ∈ stk1 := List.mem_of_mem_take hx
          rcases List.mem_cons.mp hx1 with rfl | hxs
          · omega
          · exact Nat.lt_succ_of_lt (hstk_lt x hxs)
        · obtain ⟨hb1, hb2, hb3⟩ := hblks b hmem
          exact ⟨hb1, hb2, fun x hx ↦ Nat.lt_succ_of_lt (hb3 x hx)⟩
      · intro x hx
        have hx1 : x ∈ stk1 := List.mem_of_mem_drop hx
        rcases List.mem_cons.mp hx1 with rfl | hxs
        · omega
        · exact Nat.lt_succ_of_lt (hstk_lt x hxs)
      · intro x hx
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hx) with rfl | hlt
        · have hin1 : x ∈ stk1 := List.mem_cons_self
          rw [hsplit1] at hin1
          rcases List.mem_append.mp hin1 with htk | hdr
          · exact Or.inr ⟨stk1.take k, List.mem_cons_self, htk⟩
          · exact Or.inl hdr
        · rcases hcov x hlt with hxs | ⟨b, hb, hxb⟩
          · have hin1 : x ∈ stk1 := List.mem_cons_of_mem t hxs
            rw [hsplit1] at hin1
            rcases List.mem_append.mp hin1 with htk | hdr
            · exact Or.inr ⟨stk1.take k, List.mem_cons_self, htk⟩
            · exact Or.inl hdr
          · exact Or.inr ⟨b, List.mem_cons_of_mem _ hb, hxb⟩
      · intro i hi
        obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le hk1
        have hdrop_eq : List.drop (1 + k') (t :: stk) = stk.drop k' := by
          rw [Nat.add_comm 1 k', List.drop_succ_cons]
        rw [hdrop_eq] at hi ⊢
        rw [List.drop_drop]
        rw [List.length_drop] at hi
        exact hwin (k' + i) (by omega)
    · dsimp only
      refine ⟨?_, ?_, hpcard, ?_, ?_, ?_, ?_, ?_⟩
      · rw [List.length_cons]; omega
      · rw [winCount_cons, hrange_succ]; omega
      · intro x hx; exact Nat.lt_succ_of_lt (hplt x hx)
      · intro b hb
        obtain ⟨hb1, hb2, hb3⟩ := hblks b hb
        exact ⟨hb1, hb2, fun x hx ↦ Nat.lt_succ_of_lt (hb3 x hx)⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hxs
        · omega
        · exact Nat.lt_succ_of_lt (hstk_lt x hxs)
      · intro x hx
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hx) with rfl | hlt
        · exact Or.inl List.mem_cons_self
        · rcases hcov x hlt with hxs | ⟨b, hb, hxb⟩
          · exact Or.inl (List.mem_cons_of_mem t hxs)
          · exact Or.inr ⟨b, hb, hxb⟩
      · intro i hi
        cases i with
        | zero =>
          simp only [Nat.zero_add, List.drop_zero] at hi ⊢
          intro heq
          exact hpop ⟨hi, heq⟩
        | succ i' =>
          rw [List.drop_succ_cons]
          rw [List.length_cons] at hi
          exact hwin i' (by omega)

private theorem runStack_finishes_empty (k d S : ℕ) (hk1 : 1 ≤ k) (p : ℕ → Bool)
    (htot : winCount p (List.range (k * d)) = S * d) :
    let (stk, blks, _) := runStack k S p (k * d)
    stk = [] ∧ blks.length = d := by
  have hinv := runStack_invariants k S hk1 p (k * d)
  rcases hrun : runStack k S p (k * d) with ⟨stk, blks, pops⟩
  rw [hrun] at hinv
  rcases hinv with ⟨hlen, hcnt, _, _, _, _, _, hwin⟩
  have hr_le : blks.length ≤ d := by
    by_contra hgt
    have : d + 1 ≤ blks.length := by omega
    have : k * (d + 1) ≤ k * blks.length := Nat.mul_le_mul_left k this
    have : k * d + k ≤ k * blks.length := by ring_nf at this ⊢; omega
    omega
  let q := d - blks.length
  have hstk_len : stk.length = k * q := by
    dsimp only [q]
    have : k * (d - blks.length) + k * blks.length = k * d := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hr_le]
    omega
  have hstk_cnt : winCount p stk = S * q := by
    dsimp only [q]
    rw [htot] at hcnt
    have : S * (d - blks.length) + S * blks.length = S * d := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hr_le]
    omega
  rcases eq_or_lt_of_le (Nat.zero_le q) with hq0 | hq_pos
  · have hlen0 : stk.length = 0 := by rw [hstk_len, ← hq0, Nat.mul_zero]
    exact ⟨List.eq_nil_of_length_eq_zero hlen0, by omega⟩
  · exfalso
    let f (i : ℕ) : ℕ := winCount p ((stk.drop i).take k)
    have hf_ne : ∀ i ≤ k * (q - 1), f i ≠ S := by
      intro i hi
      apply hwin i
      have : k * (q - 1) + k = k * q := by
        have : (q - 1) + 1 = q := by omega
        calc k * (q - 1) + k = k * ((q - 1) + 1) := by ring
        _ = k * q := by rw [this]
      omega
    have hf_step : ∀ i, i + 1 ≤ k * (q - 1) → f i ≤ f (i + 1) + 1 ∧ f (i + 1) ≤ f i + 1 := by
      intro i hi
      apply winCount_slide_step p k i stk
      have : k * (q - 1) + k = k * q := by
        have : (q - 1) + 1 = q := by omega
        calc k * (q - 1) + k = k * ((q - 1) + 1) := by ring
        _ = k * q := by rw [this]
      omega
    have hpart := list_partition_sum_winCount p k q stk hstk_len
    change winCount p stk = ∑ j ∈ Finset.range q, f (k * j) at hpart
    rcases lt_trichotomy (f 0) S with hlt0 | heq0 | hgt0
    · have hall_lt : ∀ i ≤ k * (q - 1), f i < S := by
        intro i
        induction i with
        | zero => intro _; exact hlt0
        | succ i ih =>
          intro hi
          have hprev := ih (by omega)
          have hst := (hf_step i hi).2
          have hne := hf_ne (i + 1) hi
          omega
      have hsum_lt : (∑ j ∈ Finset.range q, f (k * j)) < ∑ _j ∈ Finset.range q, S := by
        refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) ?_
        intro j hj
        have hj_le : j ≤ q - 1 := by have := Finset.mem_range.mp hj; omega
        exact hall_lt (k * j) (Nat.mul_le_mul_left k hj_le)
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum_lt
      have hcomm : q * S = S * q := Nat.mul_comm q S
      omega
    · exact hf_ne 0 (Nat.zero_le _) heq0
    · have hall_gt : ∀ i ≤ k * (q - 1), S < f i := by
        intro i
        induction i with
        | zero => intro _; exact hgt0
        | succ i ih =>
          intro hi
          have hprev := ih (by omega)
          have hst := (hf_step i hi).1
          have hne := hf_ne (i + 1) hi
          omega
      have hsum_gt : (∑ _j ∈ Finset.range q, S) < ∑ j ∈ Finset.range q, f (k * j) := by
        refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) ?_
        intro j hj
        have hj_le : j ≤ q - 1 := by have := Finset.mem_range.mp hj; omega
        exact hall_gt (k * j) (Nat.mul_le_mul_left k hj_le)
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum_gt
      have hcomm : q * S = S * q := Nat.mul_comm q S
      omega

private theorem mem_pops_later_unchanged (k S : ℕ) (p : ℕ → Bool) :
    ∀ {m n : ℕ}, m ≤ n → ∀ t < m,
      (t ∈ (runStack k S p n).2.2 ↔ t ∈ (runStack k S p m).2.2) := by
  intro m n hmn
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction u with
  | zero => simp
  | succ u ih =>
    intro t htm
    have ih_t := ih (Nat.le_add_right m u) t htm
    dsimp only [runStack]
    rcases hprev : runStack k S p (m + u) with ⟨stk, blks, pops⟩
    rw [hprev] at ih_t
    dsimp only at ih_t ⊢
    split_ifs
    · simp only [Finset.mem_insert]
      have hne : t ≠ m + u := by omega
      simp [hne, ih_t]
    · exact ih_t

private theorem replayStack_eq_runStack (k S : ℕ) (hk1 : 1 ≤ k) (p : ℕ → Bool) (N : ℕ) :
    let popsN := (runStack k S p N).2.2
    ∀ n ≤ N, replayStack k popsN n = ((runStack k S p n).1, (runStack k S p n).2.1) := by
  intro popsN n
  induction n with
  | zero => intro _; rfl
  | succ t ih =>
    intro htN
    have ih_t := ih (by omega)
    have hmem_iff : t ∈ popsN ↔ t ∈ (runStack k S p (t + 1)).2.2 :=
      mem_pops_later_unchanged k S p htN t (by omega)
    have hplt := (runStack_invariants k S hk1 p t)
    rcases hprev : runStack k S p t with ⟨stk, blks, pops⟩
    rw [hprev] at hplt ih_t
    have ht_notin : t ∉ pops := fun h ↦ Nat.lt_irrefl t (hplt.2.2.2.1 t h)
    have hpop_iff : t ∈ popsN ↔ k ≤ (t :: stk).length ∧ winCount p ((t :: stk).take k) = S := by
      rw [hmem_iff]
      dsimp only [runStack]
      rw [hprev]
      dsimp only
      split_ifs with hc
      · exact ⟨fun _ ↦ hc, fun _ ↦ Finset.mem_insert_self t pops⟩
      · exact ⟨fun h ↦ absurd h ht_notin, fun h ↦ absurd h hc⟩
    dsimp only [replayStack, runStack]
    rw [ih_t, hprev]
    dsimp only
    split_ifs with htin hc hc
    · rfl
    · exact absurd (hpop_iff.mp htin) hc
    · exact absurd (hpop_iff.mpr hc) htin
    · rfl

private theorem nodup_runStack (k S : ℕ) (hk1 : 1 ≤ k) (p : ℕ → Bool) (n : ℕ) :
    let (stk, blks, _) := runStack k S p n
    stk.Nodup ∧ ∀ b ∈ blks, b.Nodup := by
  induction n with
  | zero => simp [runStack]
  | succ t ih =>
    have hinv := runStack_invariants k S hk1 p t
    rcases hprev : runStack k S p t with ⟨stk, blks, pops⟩
    rw [hprev] at ih hinv
    rcases ih with ⟨hnd_stk, hnd_blks⟩
    have ht_notin_stk : t ∉ stk := fun h ↦ Nat.lt_irrefl t (hinv.2.2.2.2.2.1 t h)
    have hnd1 : (t :: stk).Nodup := List.nodup_cons.mpr ⟨ht_notin_stk, hnd_stk⟩
    dsimp only [runStack]
    rw [hprev]
    dsimp only
    split_ifs
    · refine ⟨hnd1.sublist (List.drop_sublist _ _), fun b hb ↦ ?_⟩
      rcases List.mem_cons.mp hb with rfl | hmem
      · exact hnd1.sublist (List.take_sublist _ _)
      · exact hnd_blks b hmem
    · exact ⟨hnd1, hnd_blks⟩

/-- Lemma 4 (Generalized Block Grouping): converts a circuit `E` for `(P_{k, S})^{\otimes d}`
into a circuit `C` for `P_{k * d, S * d}` multiplying left degree by at most
`2 ^ (h(1 / k) * k * d)` and preserving right degree. -/
theorem stack_block_grouping (k d S : ℕ) (hk1 : 1 ≤ k) (hd1 : 1 ≤ d) (_hSk : S ≤ k)
    (E : GenCircuit (Fin d → BinStr k) (Fin d → SliceQuery k S))
    (hE_comp : E.Computes (kronPowFunc (sliceTarget k S) d))
    (dL dR : ℝ)
    (hE_L : ∀ x', (E.degL x' : ℝ) ≤ dL)
    (hE_R : ∀ y', (E.degR y' : ℝ) ≤ dR) :
    ∃ C : GenCircuit (BinStr (k * d)) (SliceQuery (k * d) (S * d)),
      C.Computes (sliceTarget (k * d) (S * d)) ∧
      (∀ x, (C.degL x : ℝ) ≤
        (2 : ℝ) ^ (binEnt (1 / (k : ℝ)) * ((k * d : ℕ) : ℝ)) * dL) ∧
      (∀ y, (C.degR y : ℝ) ≤ dR) := by
  classical
  let N' := k * d
  have hN'1 : 1 ≤ N' := Nat.mul_pos hk1 hd1
  let PopSub := ↥(Finset.powersetCard d (Finset.range N'))
  let isValidPop (P : PopSub) : Prop :=
    let res := replayStack k P.1 N'
    res.1 = [] ∧ res.2.length = d ∧ ∀ b ∈ res.2, b.length = k ∧ ∀ x ∈ b, x < N'
  let ValidPop := {P : PopSub // isValidPop P}
  let blockIdx (P : ValidPop) (r : Fin d) (j : Fin k) : Fin N' :=
    let blks := (replayStack k P.1.1 N').2
    have hr : r.val < blks.length := by rw [P.2.2.1]; exact r.isLt
    let b := blks[r.val]
    have hb_mem : b ∈ blks := List.getElem_mem hr
    have hj : j.val < b.length := by rw [(P.2.2.2 b hb_mem).1]; exact j.isLt
    ⟨b[j.val], (P.2.2.2 b hb_mem).2 b[j.val] (List.getElem_mem hj)⟩
  have hy_has_pop : ∀ y : SliceQuery N' (S * d),
      ∃ P : ValidPop,
        (∀ t : Fin N', ∃ (r : Fin d) (j : Fin k), blockIdx P r j = t) ∧
        (∀ r : Fin d, (specPos (fun j : Fin k ↦ y.1 (blockIdx P r j))).card = S) := by
    intro y
    let p (t : ℕ) : Bool := if ht : t < N' then decide (y.1 ⟨t, ht⟩ ≠ qStar) else false
    have hp_range : winCount p (List.range N') = S * d := by
      unfold winCount
      have hlen_eq : ((List.range N').filter p).length = (specPos y.1).card := by
        have hnd : ((List.range N').filter p).Nodup := List.nodup_range.filter p
        rw [← List.toFinset_card_of_nodup hnd]
        let emb : Fin N' ↪ ℕ := ⟨Fin.val, fun a b h ↦ Fin.ext h⟩
        rw [← Finset.card_map emb]
        congr 1
        ext t
        simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Finset.mem_map,
          specPos, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨htN, hpt⟩
          dsimp only [p] at hpt
          simp only [htN, ↓reduceDIte, decide_eq_true_eq] at hpt
          exact ⟨⟨t, htN⟩, hpt, rfl⟩
        · rintro ⟨⟨t', ht'⟩, hne, rfl⟩
          refine ⟨ht', ?_⟩
          change (if ht : t' < N' then decide (y.1 ⟨t', ht⟩ ≠ qStar) else false) = true
          simp [ht', hne]
      rw [hlen_eq, y.2]
    have hinv := runStack_invariants k S hk1 p N'
    have hemp := runStack_finishes_empty k d S hk1 p hp_range
    have hnd := nodup_runStack k S hk1 p N'
    have hrep := replayStack_eq_runStack k S hk1 p N' N' (le_refl N')
    rcases hrun : runStack k S p N' with ⟨stk, blks, pops⟩
    rw [hrun] at hinv hemp hnd hrep
    dsimp only at hinv hemp hnd hrep
    rcases hemp with ⟨rfl, hblks_len⟩
    rcases hinv with ⟨_, _, hpcard, hplt, hblks_prop, _, hcov, _⟩
    have hpops_sub : pops ∈ Finset.powersetCard d (Finset.range N') := by
      refine Finset.mem_powersetCard.mpr ⟨fun x hx ↦ Finset.mem_range.mpr (hplt x hx), ?_⟩
      rw [hpcard, hblks_len]
    have hvalid : isValidPop ⟨pops, hpops_sub⟩ := by
      dsimp only [isValidPop]
      rw [hrep]
      exact ⟨rfl, hblks_len, fun b hb ↦ ⟨(hblks_prop b hb).1, (hblks_prop b hb).2.2⟩⟩
    let P : ValidPop := ⟨⟨pops, hpops_sub⟩, hvalid⟩
    have hblockIdx_eq : ∀ (r : Fin d) (j : Fin k),
        (blockIdx P r j).val =
          (blks[r.val]'(by rw [hblks_len]; exact r.isLt))[j.val]'(by
            rw [(hblks_prop _ (List.getElem_mem _)).1]; exact j.isLt) := by
      intro r j
      have hblks_eq : (replayStack k pops N').2 = blks := congrArg Prod.snd hrep
      dsimp only [blockIdx, P]
      simp only [hblks_eq]
    refine ⟨P, ?_, ?_⟩
    · intro t
      rcases hcov t.val t.isLt with hnil | ⟨b, hb_mem, htb⟩
      · cases hnil
      · obtain ⟨r_idx, hr_lt, rfl⟩ := List.getElem_of_mem hb_mem
        obtain ⟨j_idx, hj_lt, hbj⟩ := List.getElem_of_mem htb
        let r : Fin d := ⟨r_idx, by omega⟩
        let j : Fin k := ⟨j_idx, by rw [(hblks_prop _ hb_mem).1] at hj_lt; exact hj_lt⟩
        refine ⟨r, j, Fin.ext ?_⟩
        rw [hblockIdx_eq r j]
        exact hbj
    · intro r
      let b := blks[r.val]'(by rw [hblks_len]; exact r.isLt)
      have hb_mem : b ∈ blks := List.getElem_mem _
      obtain ⟨hb_len, hb_cnt, hb_lt⟩ := hblks_prop b hb_mem
      have hb_nd : b.Nodup := hnd.2 b hb_mem
      have hnd_filt : (b.filter p).Nodup := hb_nd.filter p
      conv_rhs => rw [← hb_cnt]
      unfold winCount
      rw [← List.toFinset_card_of_nodup hnd_filt]
      let embJ : Fin k ↪ ℕ :=
        { toFun := fun j ↦ b[j.val]'(by rw [hb_len]; exact j.isLt)
          inj' := by
            intro j₁ j₂ heq
            dsimp only at heq
            exact Fin.ext ((hb_nd.getElem_inj_iff).mp heq) }
      rw [← Finset.card_map embJ]
      congr 1
      ext t
      simp only [Finset.mem_map, specPos, Finset.mem_filter, Finset.mem_univ, true_and,
        List.mem_toFinset, List.mem_filter, embJ]
      constructor
      · rintro ⟨j, hj_ne, rfl⟩
        have hmem_b : b[j.val]'(by rw [hb_len]; exact j.isLt) ∈ b := List.getElem_mem _
        have ht_lt : b[j.val]'(by rw [hb_len]; exact j.isLt) < N' := hb_lt _ hmem_b
        refine ⟨hmem_b, ?_⟩
        change (if ht : b[j.val]'(by rw [hb_len]; exact j.isLt) < N' then
          decide (y.1 ⟨_, ht⟩ ≠ qStar) else false) = true
        simp only [ht_lt, ↓reduceDIte, decide_eq_true_eq]
        have hfin_eq : (⟨b[j.val]'(by rw [hb_len]; exact j.isLt), ht_lt⟩ : Fin N') =
            blockIdx P r j := Fin.ext (hblockIdx_eq r j).symm
        rwa [hfin_eq]
      · rintro ⟨hmem_b, hpt⟩
        obtain ⟨j_idx, hj_lt, hbj⟩ := List.getElem_of_mem hmem_b
        let j : Fin k := ⟨j_idx, by rw [hb_len] at hj_lt; exact hj_lt⟩
        refine ⟨j, ?_, hbj⟩
        have ht_lt : t < N' := hb_lt t hmem_b
        dsimp only [p] at hpt
        simp only [ht_lt, ↓reduceDIte, decide_eq_true_eq] at hpt
        have hfin_eq : blockIdx P r j = ⟨t, ht_lt⟩ := by
          apply Fin.ext
          rw [hblockIdx_eq r j]
          exact hbj
        rwa [hfin_eq]
  let ownerP (y : SliceQuery N' (S * d)) : ValidPop := Classical.choose (hy_has_pop y)
  have howner_surj : ∀ (y : SliceQuery N' (S * d)) (t : Fin N'),
      ∃ (r : Fin d) (j : Fin k), blockIdx (ownerP y) r j = t :=
    fun y ↦ (Classical.choose_spec (hy_has_pop y)).1
  have howner_card : ∀ (y : SliceQuery N' (S * d)) (r : Fin d),
      (specPos (fun j : Fin k ↦ y.1 (blockIdx (ownerP y) r j))).card = S :=
    fun y ↦ (Classical.choose_spec (hy_has_pop y)).2
  let sliceY (y : SliceQuery N' (S * d)) : Fin d → SliceQuery k S :=
    fun r ↦ ⟨fun j ↦ y.1 (blockIdx (ownerP y) r j), howner_card y r⟩
  let sliceX (P : ValidPop) (x : BinStr N') : Fin d → BinStr k :=
    fun r j ↦ x (blockIdx P r j)
  let C : GenCircuit (BinStr N') (SliceQuery N' (S * d)) :=
    { Mid := E.Mid × ValidPop
      fintypeMid := inferInstance
      L := fun x p ↦ E.L (sliceX p.2 x) p.1
      R := fun p y ↦ if p.2 = ownerP y then E.R p.1 (sliceY y) else 0 }
  refine ⟨C, ?_, ?_, ?_⟩
  · intro x y
    unfold GenCircuit.eval
    dsimp only [C]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ m : E.Mid,
        (∑ P : ValidPop, E.L (sliceX P x) m *
          (if P = ownerP y then E.R m (sliceY y) else 0)) =
        E.L (sliceX (ownerP y) x) m * E.R m (sliceY y) := by
      intro m
      rw [Finset.sum_eq_single (ownerP y)]
      · simp
      · intro P _ hne; simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    simp_rw [hinner]
    change E.eval (sliceX (ownerP y) x) (sliceY y) = sliceTarget N' (S * d) x y
    rw [hE_comp]
    unfold kronPowFunc sliceTarget
    simp only [partialMatchKron_eq_ite]
    by_cases hall : ∀ t : Fin N', y.1 t = qStar ∨ (x t).val = (y.1 t).val
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hall h)]
      refine Finset.prod_eq_one fun r _ ↦ ?_
      have hr_all : ∀ j : Fin k,
          (sliceY y r).1 j = qStar ∨ (sliceX (ownerP y) x r j).val = ((sliceY y r).1 j).val :=
        fun j ↦ hall (blockIdx (ownerP y) r j)
      exact ite_eq_left_iff.mpr (fun h ↦ absurd hr_all h)
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hall)]
      push Not at hall
      obtain ⟨t₀, ht₀⟩ := hall
      obtain ⟨r₀, j₀, hblk₀⟩ := howner_surj y t₀
      apply Finset.prod_eq_zero (Finset.mem_univ r₀)
      have hr_not : ¬ ∀ j : Fin k,
          (sliceY y r₀).1 j = qStar ∨ (sliceX (ownerP y) x r₀ j).val = ((sliceY y r₀).1 j).val := by
        intro hr_all
        have hj := hr_all j₀
        dsimp only [sliceY, sliceX] at hj
        rw [hblk₀] at hj
        rcases hj with h1 | h2
        · exact ht₀.1 h1
        · exact ht₀.2 h2
      exact ite_eq_right_iff.mpr (fun h ↦ absurd h hr_not)
  · intro x
    have hcard_VP : Fintype.card ValidPop ≤ Nat.choose N' d := by
      calc
        Fintype.card ValidPop ≤ Fintype.card PopSub := Fintype.card_subtype_le _
        _ = (Finset.powersetCard d (Finset.range N')).card := Fintype.card_coe _
        _ = Nat.choose N' d := by rw [Finset.card_powersetCard, Finset.card_range]
    have hsub :
        Finset.univ.filter (fun p : E.Mid × ValidPop ↦ C.L x p ≠ 0) ⊆
          (Finset.univ : Finset ValidPop).biUnion (fun P ↦
            (Finset.univ.filter (fun m : E.Mid ↦ E.L (sliceX P x) m ≠ 0)).map
              ⟨fun m ↦ (m, P), fun m₁ m₂ h ↦ (Prod.mk.inj h).1⟩) := by
      intro p hp
      have hL := (Finset.mem_filter.mp hp).2
      dsimp only [C] at hL
      rcases p with ⟨m, P⟩
      refine Finset.mem_biUnion.mpr ⟨P, Finset.mem_univ P, ?_⟩
      exact Finset.mem_map.mpr ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hL⟩, rfl⟩
    have hdeg_nat : C.degL x ≤ ∑ P : ValidPop, E.degL (sliceX P x) := by
      calc
        C.degL x ≤ ∑ P : ValidPop,
            ((Finset.univ.filter (fun m : E.Mid ↦ E.L (sliceX P x) m ≠ 0)).map
              ⟨fun m ↦ (m, P), fun m₁ m₂ h ↦ (Prod.mk.inj h).1⟩).card :=
          le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
        _ = ∑ P : ValidPop, E.degL (sliceX P x) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.card_map _
    have hdL_nn : 0 ≤ dL :=
      le_trans (Nat.cast_nonneg _) (hE_L (fun _ _ ↦ 0))
    have hch_ent : (Nat.choose N' d : ℝ) ≤
        (2 : ℝ) ^ (binEnt (1 / (k : ℝ)) * (N' : ℝ)) := by
      have hdN' : d ≤ N' := by
        dsimp only [N']
        calc d = 1 * d := (Nat.one_mul d).symm
        _ ≤ k * d := Nat.mul_le_mul_right d hk1
      have hch := choose_le_two_pow_binEnt N' d hN'1 hdN'
      have hdiv : (d : ℝ) / (N' : ℝ) = 1 / (k : ℝ) := by
        dsimp only [N']
        rw [Nat.cast_mul]
        have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
        have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
        field_simp
      rw [hdiv, mul_comm (N' : ℝ)] at hch
      exact hch
    calc
      (C.degL x : ℝ) ≤ ∑ P : ValidPop, (E.degL (sliceX P x) : ℝ) := by exact_mod_cast hdeg_nat
      _ ≤ ∑ _P : ValidPop, dL := Finset.sum_le_sum fun P _ ↦ hE_L (sliceX P x)
      _ = (Fintype.card ValidPop : ℝ) * dL := by simp
      _ ≤ (Nat.choose N' d : ℝ) * dL :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_VP) hdL_nn
      _ ≤ (2 : ℝ) ^ (binEnt (1 / (k : ℝ)) * (N' : ℝ)) * dL :=
        mul_le_mul_of_nonneg_right hch_ent hdL_nn
  · intro y
    let embR : E.Mid ↪ E.Mid × ValidPop :=
      { toFun := fun m ↦ (m, ownerP y)
        inj' := fun m₁ m₂ h ↦ (Prod.mk.inj h).1 }
    have hsub :
        Finset.univ.filter (fun p : E.Mid × ValidPop ↦ C.R p y ≠ 0) ⊆
          (Finset.univ.filter (fun m : E.Mid ↦ E.R m (sliceY y) ≠ 0)).map embR := by
      intro p hp
      have hR := (Finset.mem_filter.mp hp).2
      dsimp only [C] at hR
      split_ifs at hR with hP
      · rcases p with ⟨m, P⟩
        dsimp only at hP
        subst hP
        exact Finset.mem_map.mpr ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hR⟩, rfl⟩
      · exact absurd rfl hR
    have hdeg_le : C.degR y ≤ E.degR (sliceY y) := by
      calc
        C.degR y ≤ ((Finset.univ.filter (fun m : E.Mid ↦ E.R m (sliceY y) ≠ 0)).map embR).card :=
          Finset.card_le_card hsub
        _ = E.degR (sliceY y) := Finset.card_map _
    exact le_trans (by exact_mod_cast hdeg_le) (hE_R (sliceY y))

/-! ### Slice Padding Embedding (`P_{N, K} ↪ P_{k * d, S * d}`) -/

theorem slice_padding_restrict {N K M_len T_spec : ℕ}
    (hKN : K ≤ N) (hKT : K ≤ T_spec) (hNK : N - K ≤ M_len - T_spec)
    (hTM : T_spec ≤ M_len)
    (C : GenCircuit (BinStr M_len) (SliceQuery M_len T_spec))
    (hcomp : C.Computes (sliceTarget M_len T_spec)) :
    ∃ C' : GenCircuit (BinStr N) (SliceQuery N K),
      C'.Computes (sliceTarget N K) ∧
      (∀ x, ∃ x', C'.degL x = C.degL x') ∧
      (∀ y, ∃ y', C'.degR y = C.degR y') := by
  let u := T_spec - K
  have hNu_le : N + u ≤ M_len := by omega
  let padX (x : BinStr N) : BinStr M_len :=
    fun i ↦ if hi : i.val < N then x ⟨i.val, hi⟩ else 0
  let padYRaw (y : Query N) : Query M_len :=
    fun i ↦
      if hi : i.val < N then y ⟨i.val, hi⟩
      else if i.val < N + u then qZero
      else qStar
  have hpad_card : ∀ y : SliceQuery N K, (specPos (padYRaw y.1)).card = T_spec := by
    intro y
    let S₁ : Finset (Fin M_len) :=
      (specPos y.1).map ⟨fun j ↦ ⟨j.val, lt_of_lt_of_le j.isLt (by omega)⟩,
        fun j₁ j₂ h ↦ Fin.ext (Fin.mk.inj h)⟩
    let S₂ : Finset (Fin M_len) :=
      (Finset.univ : Finset (Fin u)).map ⟨fun t ↦ ⟨N + t.val, by omega⟩,
        fun t₁ t₂ h ↦ Fin.ext (by have := Fin.mk.inj h; omega)⟩
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      rcases Finset.mem_map.mp hi₁ with ⟨j, _, rfl⟩
      rcases Finset.mem_map.mp hi₂ with ⟨t, _, heq⟩
      have hval := Fin.mk.inj heq
      have := j.isLt
      omega
    have hunion : specPos (padYRaw y.1) = S₁ ∪ S₂ := by
      ext i
      simp only [specPos, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        S₁, S₂, Finset.mem_map]
      constructor
      · intro hne
        dsimp only [padYRaw] at hne
        split_ifs at hne with hiN hiNu
        · exact Or.inl ⟨⟨i.val, hiN⟩, hne, Fin.ext rfl⟩
        · exact Or.inr ⟨⟨i.val - N, by omega⟩, Fin.ext (by change N + (i.val - N) = i.val; omega)⟩
        · exact absurd rfl hne
      · rintro (⟨j, hj, rfl⟩ | ⟨t, rfl⟩)
        · change padYRaw y.1 ⟨j.val, _⟩ ≠ qStar
          dsimp only [padYRaw]
          simp [j.isLt, hj]
        · change padYRaw y.1 ⟨N + t.val, _⟩ ≠ qStar
          dsimp only [padYRaw]
          have hnotN : ¬ (N + t.val < N) := by omega
          have hltNu : N + t.val < N + u := by omega
          simp only [hnotN, ↓reduceDIte, hltNu, ↓reduceIte]
          decide
    rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
      Finset.card_univ, Fintype.card_fin, y.2]
    omega
  let padY (y : SliceQuery N K) : SliceQuery M_len T_spec :=
    ⟨padYRaw y.1, hpad_card y⟩
  let C' := pullbackGenCircuit padX padY C
  refine ⟨C', ?_, fun x ↦ ⟨padX x, rfl⟩, fun y ↦ ⟨padY y, rfl⟩⟩
  intro x y
  rw [pullbackGenCircuit_eval, hcomp]
  unfold sliceTarget
  simp only [partialMatchKron_eq_ite]
  by_cases hall : ∀ i : Fin N, y.1 i = qStar ∨ (x i).val = (y.1 i).val
  · have hall' : ∀ i : Fin M_len, (padY y).1 i = qStar ∨ (padX x i).val = ((padY y).1 i).val := by
      intro i
      dsimp only [padX, padY, padYRaw]
      split_ifs with hiN hiNu
      · exact hall ⟨i.val, hiN⟩
      · exact Or.inr rfl
      · exact Or.inl rfl
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hall' h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hall h)]
  · have hnot' : ¬ ∀ i : Fin M_len,
        (padY y).1 i = qStar ∨ (padX x i).val = ((padY y).1 i).val := by
      intro hall'
      apply hall
      intro j
      have hjM : j.val < M_len := lt_of_lt_of_le j.isLt (by omega)
      have h := hall' ⟨j.val, hjM⟩
      dsimp only [padX, padY, padYRaw] at h
      simp only [j.isLt, ↓reduceDIte] at h
      exact h
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot'),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hall)]

end Ye2612

end
