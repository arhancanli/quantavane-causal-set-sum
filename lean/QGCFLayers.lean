import QGCFTools

/-! # Block (c), first part: no four alternating blocks; layers (Lemma 7) -/

namespace QGCF
open Finset Filter
open scoped Classical
noncomputable section

variable {n : ℕ}

/-- The claim in the proof of Lemma 7. -/
theorem no_four {K : ℕ} (hK : 1 ≤ K) (hn : 1 ≤ n) {σ : Equiv.Perm (Fin n)} {A : Finset (Fin n)}
    {r : Rel n} (hr : IsOrd r) (hreg : Regular (be K * n) (cross σ A) (Rout A r))
    {X1 Y1 X2 Y2 : Finset (Fin n)} (h1 : X1 ×ˢ Y1 ⊆ cross σ A) (h2 : Y1 ×ˢ X2 ⊆ cross σ A)
    (h3 : X2 ×ˢ Y2 ⊆ cross σ A) (h4 : X1 ×ˢ Y2 ⊆ cross σ A) (c1 : 4 * be K * n ≤ X1.card)
    (c2 : 4 * be K * n ≤ Y1.card) (c3 : 4 * be K * n ≤ X2.card) (c4 : 4 * be K * n ≤ Y2.card) :
    False := by
  have ht : 0 < be K * n := mul_pos (be_pos hK) (by exact_mod_cast hn)
  have a1 := reg_up ht hreg h1 (by linarith)
  have a2 := reg_dn ht hreg h3 (by linarith)
  have b1 := card_split X1 (richUp (Rout A r) X1 Y1)
  have b2 := card_split Y2 (richDn (Rout A r) X2 Y2)
  have i1 : X1 ∩ richUp (Rout A r) X1 Y1 = richUp (Rout A r) X1 Y1 :=
    inter_eq_right.2 (filter_subset _ _)
  have i2 : Y2 ∩ richDn (Rout A r) X2 Y2 = richDn (Rout A r) X2 Y2 :=
    inter_eq_right.2 (filter_subset _ _)
  rw [i1] at b1
  rw [i2] at b2
  have key : ∀ x ∈ richUp (Rout A r) X1 Y1, ∀ y ∈ richDn (Rout A r) X2 Y2, (x, y) ∉ Rout A r := by
    intro x hx y hy hxy
    have d1 : (Y1.card : ℝ) ≤ 4 * (nUp (Rout A r) x Y1).card := by exact_mod_cast (mem_filter.1 hx).2
    have d2 : (X2.card : ℝ) ≤ 4 * (nDn (Rout A r) y X2).card := by exact_mod_cast (mem_filter.1 hy).2
    have := reg_empty ht hreg (S := nUp (Rout A r) x Y1) (T := nDn (Rout A r) y X2)
      ((product_subset_product (filter_subset _ _) (filter_subset _ _)).trans h2)
      (fun a ha b hb hab => Rout_V hxy (Rout_r (mem_nUp.1 ha).2)
        (hr.2 _ _ _ (Rout_r hab) (Rout_r (mem_nDn.1 hb).2)))
    rcases this with h | h <;> linarith
  rcases reg_empty ht hreg (S := richUp (Rout A r) X1 Y1) (T := richDn (Rout A r) X2 Y2)
    ((product_subset_product (filter_subset _ _) (filter_subset _ _)).trans h4) key with h | h <;>
    linarith

/-- Number of elements of `Q` at positions below `i`. -/
def cnt (σ : Equiv.Perm (Fin n)) (Q : Finset (Fin n)) (i : ℕ) : ℕ :=
  (Q.filter fun v => (σ v).val < i).card

theorem cnt_mono (σ : Equiv.Perm (Fin n)) (Q : Finset (Fin n)) {i j : ℕ} (h : i ≤ j) :
    cnt σ Q i ≤ cnt σ Q j :=
  card_le_card fun _ hv => mem_filter.2 ⟨(mem_filter.1 hv).1, (mem_filter.1 hv).2.trans_le h⟩

theorem cnt_step (σ : Equiv.Perm (Fin n)) (Q : Finset (Fin n)) (i : ℕ) :
    cnt σ Q (i + 1) ≤ cnt σ Q i + 1 := by
  have h1 : (Q.filter fun v => (σ v).val < i + 1) ⊆
      (Q.filter fun v => (σ v).val < i) ∪ (univ.filter fun v => (σ v).val = i) := by
    intro v hv
    obtain ⟨h1, h2⟩ := mem_filter.1 hv
    rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h | h
    · exact mem_union_left _ (mem_filter.2 ⟨h1, h⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, h⟩)
  have h2 : (univ.filter fun v => (σ v).val = i).card ≤ 1 := by
    refine card_le_one.2 fun a ha b hb => σ.injective (Fin.ext ?_)
    rw [(mem_filter.1 ha).2, (mem_filter.1 hb).2]
  exact (card_le_card h1).trans ((card_union_le _ _).trans (Nat.add_le_add_left h2 _))

theorem cnt_top (σ : Equiv.Perm (Fin n)) (Q : Finset (Fin n)) : cnt σ Q n = Q.card := by
  unfold cnt; rw [filter_true_of_mem fun v _ => (σ v).isLt]

/-- Every intermediate value is taken. -/
theorem cnt_ivt (σ : Equiv.Perm (Fin n)) (Q : Finset (Fin n)) (T : ℕ) :
    ∀ m : ℕ, T ≤ cnt σ Q m → ∃ i ≤ m, cnt σ Q i = T := by
  intro m
  induction m with
  | zero =>
    intro h
    refine ⟨0, le_rfl, ?_⟩
    have : cnt σ Q 0 = 0 := by unfold cnt; simp
    omega
  | succ m ih =>
    intro h
    by_cases h1 : T ≤ cnt σ Q m
    · obtain ⟨i, hi, h2⟩ := ih h1
      exact ⟨i, by omega, h2⟩
    · have := cnt_step σ Q m
      exact ⟨m + 1, le_rfl, by omega⟩

/-- Elements of `Q` at positions in `[i, j)`. -/
def slab (σ : Equiv.Perm (Fin n)) (Q : Finset (Fin n)) (i j : ℕ) : Finset (Fin n) :=
  Q.filter fun v => i ≤ (σ v).val ∧ (σ v).val < j

theorem slab_card (σ : Equiv.Perm (Fin n)) (Q : Finset (Fin n)) {i j : ℕ} (h : i ≤ j) :
    (slab σ Q i j).card + cnt σ Q i = cnt σ Q j := by
  unfold slab cnt
  rw [← card_union_of_disjoint]
  · congr 1
    ext v
    simp only [mem_union, mem_filter]
    constructor
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, h3⟩
      · exact ⟨h1, by omega⟩
    · rintro ⟨h1, h2⟩
      by_cases h3 : i ≤ (σ v).val
      · exact Or.inl ⟨h1, h3, h2⟩
      · exact Or.inr ⟨h1, by omega⟩
  · rw [disjoint_left]
    intro v h1 h2
    have := (mem_filter.1 h1).2.1
    have := (mem_filter.1 h2).2
    omega

/-- Two slabs in different sides, one after the other. -/
theorem slab_cross {σ : Equiv.Perm (Fin n)} {A P Q : Finset (Fin n)}
    (hPQ : ∀ a ∈ P, ∀ b ∈ Q, ¬(a ∈ A ↔ b ∈ A)) {i j k l : ℕ} (h : j ≤ k) :
    slab σ P i j ×ˢ slab σ Q k l ⊆ cross σ A := by
  rintro ⟨a, b⟩ hp
  obtain ⟨h1, h2⟩ := mem_product.1 hp
  obtain ⟨h3, h4, h5⟩ := mem_filter.1 h1
  obtain ⟨h6, h7, h8⟩ := mem_filter.1 h2
  refine mem_cross.2 ⟨Fin.lt_def.2 ?_, hPQ a h3 b h6⟩
  have h5 : (σ a).val < j := h5
  have h7 : k ≤ (σ b).val := h7
  omega

/-- The cut, with `α` the side that reaches `N` elements first and `μ` the other side. -/
theorem layers_aux {K : ℕ} (hK : 1 ≤ K) (hn2 : 3 ≤ be K * n) {σ : Equiv.Perm (Fin n)}
    {A α μ : Finset (Fin n)} (hu : ∀ v, v ∈ α ∨ v ∈ μ)
    (hd : ∀ a ∈ α, ∀ b ∈ μ, ¬(a ∈ A ↔ b ∈ A)) (hs : (α.card : ℝ) + μ.card = n)
    (ha : (1 / 2 - be K) * n ≤ α.card) (hm : (1 / 2 - be K) * n ≤ μ.card)
    (hno : ∀ X1 Y1 X2 Y2 : Finset (Fin n), X1 ×ˢ Y1 ⊆ cross σ A → Y1 ×ˢ X2 ⊆ cross σ A →
        X2 ×ˢ Y2 ⊆ cross σ A → X1 ×ˢ Y2 ⊆ cross σ A → 4 * be K * n ≤ X1.card →
        4 * be K * n ≤ Y1.card → 4 * be K * n ≤ X2.card → 4 * be K * n ≤ Y2.card → False)
    {N i1 : ℕ} (hN : N = ⌈4 * be K * n⌉₊) (h1 : cnt σ α i1 = N) (h2 : cnt σ μ i1 ≤ N) :
    ∃ L1 M L3, Layers K σ A L1 M L3 := by
  have hd' : ∀ a ∈ μ, ∀ b ∈ α, ¬(a ∈ A ↔ b ∈ A) := fun a h1 b h2 h => hd b h2 a h1 h.symm
  have hN1 : 4 * be K * n ≤ N := by rw [hN]; exact Nat.le_ceil _
  have hN2 : (N : ℝ) < 4 * be K * n + 1 := by rw [hN]; exact Nat.ceil_lt_add_one (by linarith)
  have hb : be K * n * 10 ^ 13 ≤ (n : ℝ) := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith [be_le hK]
  have hNpos : 1 ≤ N := by
    have : (0 : ℝ) < N := by linarith
    exact_mod_cast this
  -- the second cut
  have k2 : cnt σ μ i1 + N ≤ cnt σ μ n := by
    rw [cnt_top]
    have : ((cnt σ μ i1 + N : ℕ) : ℝ) ≤ μ.card := by
      have : ((cnt σ μ i1 : ℕ) : ℝ) ≤ N := by exact_mod_cast h2
      push_cast; linarith
    exact_mod_cast this
  obtain ⟨i2, hi2, e2⟩ := cnt_ivt σ μ _ n k2
  have h12 : i1 ≤ i2 := by
    by_contra h
    have := cnt_mono σ μ (by omega : i2 ≤ i1)
    omega
  -- the third cut
  obtain ⟨i3, hi3, h23, f1, f2⟩ : ∃ i3 ≤ n, i2 ≤ i3 ∧ (slab σ α i2 i3).card ≤ N ∧
      ((slab σ μ i3 n).card : ℝ) ≤ 4 * be K * n := by
    by_cases hcase : cnt σ α i2 + N ≤ cnt σ α n
    · obtain ⟨i3, hi3, e3⟩ := cnt_ivt σ α _ n hcase
      have h23 : i2 ≤ i3 := by
        by_contra h
        have := cnt_mono σ α (by omega : i3 ≤ i2)
        omega
      have g2 := slab_card σ α h23
      refine ⟨i3, hi3, h23, by omega, ?_⟩
      by_contra hc
      have g0 := slab_card σ α (Nat.zero_le i1)
      have g0' : cnt σ α 0 = 0 := by unfold cnt; simp
      have g1 := slab_card σ μ h12
      refine hno (slab σ α 0 i1) (slab σ μ i1 i2) (slab σ α i2 i3) (slab σ μ i3 n)
        (slab_cross hd le_rfl) (slab_cross hd' le_rfl) (slab_cross hd le_rfl)
        (slab_cross hd (h12.trans h23)) ?_ ?_ ?_ (not_le.1 hc).le
      · rw [show (slab σ α 0 i1).card = N by omega]; exact hN1
      · rw [show (slab σ μ i1 i2).card = N by omega]; exact hN1
      · rw [show (slab σ α i2 i3).card = N by omega]; exact hN1
    · refine ⟨n, le_rfl, hi2, ?_, ?_⟩
      · have := slab_card σ α hi2
        omega
      · have : slab σ μ n n = ∅ := filter_eq_empty_iff.2 fun v _ h => by omega
        rw [this, card_empty, Nat.cast_zero]; linarith
  have c1 := slab_card σ α (Nat.zero_le i2)
  have c1' : cnt σ α 0 = 0 := by unfold cnt; simp
  have c2 := slab_card σ α h23
  have c3 := slab_card σ α hi3
  have c4 := slab_card σ μ h23
  have c5 := slab_card σ μ hi3
  rw [cnt_top] at c3 c5
  have f1' : ((slab σ α i2 i3).card : ℝ) ≤ N := by exact_mod_cast f1
  have e2' : (cnt σ μ i2 : ℝ) ≤ 2 * N := by
    have : cnt σ μ i2 ≤ 2 * N := by omega
    exact_mod_cast this
  have r1 : ((slab σ α 0 i2).card : ℝ) + (slab σ α i2 i3).card + (slab σ α i3 n).card =
      α.card := by
    have : (slab σ α 0 i2).card + (slab σ α i2 i3).card + (slab σ α i3 n).card = α.card := by
      omega
    exact_mod_cast this
  have r2 : ((slab σ μ i2 i3).card : ℝ) + cnt σ μ i2 + (slab σ μ i3 n).card = μ.card := by
    have : (slab σ μ i2 i3).card + cnt σ μ i2 + (slab σ μ i3 n).card = μ.card := by omega
    exact_mod_cast this
  have hrest : (slab σ α 0 i2 ∪ slab σ μ i2 i3 ∪ slab σ α i3 n)ᶜ ⊆
      (μ.filter fun v => (σ v).val < i2) ∪ (slab σ α i2 i3 ∪ slab σ μ i3 n) := by
    intro v hv
    have hv := mem_compl.1 hv
    have hvn := (σ v).isLt
    simp only [slab, mem_union, mem_filter, not_or, not_and] at hv ⊢
    obtain ⟨⟨v1, v2⟩, v3⟩ := hv
    rcases hu v with h | h
    · right; left
      refine ⟨h, ?_, ?_⟩
      · by_contra k; exact v1 h (Nat.zero_le _) (by omega)
      · by_contra k; exact v3 h (by omega) hvn
    · by_cases k1 : (σ v).val < i2
      · exact Or.inl ⟨h, k1⟩
      · right; right
        refine ⟨h, ?_, hvn⟩
        by_contra k; exact v2 h (by omega) (by omega)
  have hrest' := card_le_add3 hrest
  have hcm : (((μ.filter fun v => (σ v).val < i2).card : ℕ) : ℝ) = cnt σ μ i2 := rfl
  have c0 : (0 : ℝ) ≤ cnt σ μ i2 := Nat.cast_nonneg _
  have c0' : (0 : ℝ) ≤ (slab σ μ i3 n).card := Nat.cast_nonneg _
  refine ⟨slab σ α 0 i2, slab σ μ i2 i3, slab σ α i3 n, slab_cross hd le_rfl,
    slab_cross hd' le_rfl, ?_, by linarith, by linarith, by linarith, by linarith⟩
  intro a h1 b h2
  have h3 := (mem_filter.1 h1).2.2
  have h4 := (mem_filter.1 h2).2.1
  exact Fin.lt_def.2 (by omega)

/-- The combinatorial part of Lemma 7: cut along `σ` at three positions. No order is involved. -/
theorem layers_of_no_four {K : ℕ} (hK : 1 ≤ K) : ∀ᶠ n : ℕ in atTop,
    ∀ (σ : Equiv.Perm (Fin n)) (A : Finset (Fin n)), (1 / 2 - be K) * n ≤ A.card →
      (1 / 2 - be K) * n ≤ (Aᶜ).card →
      (∀ X1 Y1 X2 Y2 : Finset (Fin n), X1 ×ˢ Y1 ⊆ cross σ A → Y1 ×ˢ X2 ⊆ cross σ A →
        X2 ×ˢ Y2 ⊆ cross σ A → X1 ×ˢ Y2 ⊆ cross σ A → 4 * be K * n ≤ X1.card →
        4 * be K * n ≤ Y1.card → 4 * be K * n ≤ X2.card → 4 * be K * n ≤ Y2.card → False) →
      ∃ L1 M L3, Layers K σ A L1 M L3 := by
  have hb := be_pos hK
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (3 / be K)] with n hn σ A h1 h2 hno
  have hn2 : 3 ≤ be K * n := by
    have := (div_le_iff₀ hb).1 hn
    linarith
  have hs : (A.card : ℝ) + Aᶜ.card = n := by
    have := card_add_card_compl A
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  have hbn : be K * n * 10 ^ 13 ≤ (n : ℝ) := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith [be_le hK]
  have hN2 : (⌈4 * be K * n⌉₊ : ℝ) < 4 * be K * n + 1 := Nat.ceil_lt_add_one (by linarith)
  have e1 : ⌈4 * be K * n⌉₊ ≤ cnt σ A n := by
    rw [cnt_top]
    have : (⌈4 * be K * n⌉₊ : ℝ) ≤ A.card := by linarith
    exact_mod_cast this
  have e2 : ⌈4 * be K * n⌉₊ ≤ cnt σ Aᶜ n := by
    rw [cnt_top]
    have : (⌈4 * be K * n⌉₊ : ℝ) ≤ Aᶜ.card := by linarith
    exact_mod_cast this
  obtain ⟨i, -, hi⟩ := cnt_ivt σ A _ n e1
  obtain ⟨j, -, hj⟩ := cnt_ivt σ Aᶜ _ n e2
  rcases le_total i j with hij | hij
  · exact layers_aux hK hn2 (α := A) (μ := Aᶜ) (fun v => by rw [mem_compl]; exact em _)
      (fun a ha b hb h => mem_compl.1 hb (h.1 ha)) hs h1 h2 hno rfl hi
      ((cnt_mono σ Aᶜ hij).trans hj.le)
  · exact layers_aux hK hn2 (α := Aᶜ) (μ := A) (fun v => by rw [mem_compl]; exact (em _).symm)
      (fun a ha b hb h => mem_compl.1 ha (h.2 hb)) (by linarith) h2 h1 hno rfl hj
      ((cnt_mono σ A hij).trans hi.le)

end
end QGCF
