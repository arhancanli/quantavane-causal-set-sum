import QGCausDefs

/-! # Counting tools: union bound, restriction of subsets, greedy covering, regular sets -/

namespace QGCF
open Finset
open scoped Classical
noncomputable section

variable {n : ℕ}

theorem union_bound {ι α : Type*} (I : Finset ι) (F : Finset α) (P : ι → α → Prop)
    [∀ i, DecidablePred (P i)] [DecidablePred fun R => ∃ i ∈ I, P i R] (M : ℝ)
    (h : ∀ i ∈ I, ((F.filter (P i)).card : ℝ) ≤ M) :
    ((F.filter fun R => ∃ i ∈ I, P i R).card : ℝ) ≤ I.card * M := by
  have h1 : (F.filter fun R => ∃ i ∈ I, P i R) ⊆ I.biUnion fun i => F.filter (P i) := by
    intro R hR
    obtain ⟨hF, i, hi, hP⟩ := mem_filter.1 hR
    exact mem_biUnion.2 ⟨i, hi, mem_filter.2 ⟨hF, hP⟩⟩
  calc ((F.filter fun R => ∃ i ∈ I, P i R).card : ℝ)
      ≤ ((∑ i ∈ I, (F.filter (P i)).card : ℕ) : ℝ) := by
        exact_mod_cast (card_le_card h1).trans card_biUnion_le
    _ = ∑ i ∈ I, ((F.filter (P i)).card : ℝ) := by push_cast; rfl
    _ ≤ ∑ _i ∈ I, M := sum_le_sum h
    _ = I.card * M := by rw [sum_const, nsmul_eq_mul]

/-- The same for unification against a goal (the instance is not searched). -/
theorem union_bound' {ι α : Type*} (I : Finset ι) (F : Finset α) (P : ι → α → Prop)
    [∀ i, DecidablePred (P i)] {_ : DecidablePred fun R => ∃ i ∈ I, P i R} (M : ℝ)
    (h : ∀ i ∈ I, ((F.filter (P i)).card : ℝ) ≤ M) :
    ((F.filter fun R => ∃ i ∈ I, P i R).card : ℝ) ≤ I.card * M := union_bound I F P M h

theorem card_or_le {α : Type*} (F : Finset α) (P Q : α → Prop) [DecidablePred P] [DecidablePred Q]
    [DecidablePred fun r => P r ∨ Q r] :
    ((F.filter fun r => P r ∨ Q r).card : ℝ) ≤ (F.filter P).card + (F.filter Q).card := by
  have h : (F.filter fun r => P r ∨ Q r) ⊆ F.filter P ∪ F.filter Q := by
    intro r hr
    obtain ⟨h1, h2 | h2⟩ := mem_filter.1 hr
    · exact mem_union_left _ (mem_filter.2 ⟨h1, h2⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨h1, h2⟩)
  exact_mod_cast (card_le_card h).trans (card_union_le _ _)

/-- Subsets of `C` with a condition on the part in `B ⊆ C` only. -/
theorem powerset_restrict {α : Type*} [DecidableEq α] (C B : Finset α) (hB : B ⊆ C)
    (P : Finset α → Prop) [DecidablePred P] :
    (C.powerset.filter fun R => P (R ∩ B)).card =
      2 ^ (C.card - B.card) * (B.powerset.filter P).card := by
  have h0 : (C \ B).card = C.card - B.card := card_sdiff_of_subset hB
  rw [← h0, ← card_powerset, ← card_product]
  refine card_nbij' (fun R => (R \ B, R ∩ B)) (fun p => p.1 ∪ p.2) ?_ ?_ ?_ ?_
  · intro R hR
    obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hR)
    refine mem_coe.2 ?_
    exact mem_product.2 ⟨mem_powerset.2 (sdiff_subset_sdiff (mem_powerset.1 h1) le_rfl),
      mem_filter.2 ⟨mem_powerset.2 inter_subset_right, h2⟩⟩
  · rintro ⟨S, T⟩ h
    obtain ⟨h1, h2⟩ := mem_product.1 (mem_coe.1 h)
    obtain ⟨h3, h4⟩ := mem_filter.1 h2
    have hS := mem_powerset.1 h1
    have hT := mem_powerset.1 h3
    have e : (S ∪ T) ∩ B = T := by
      ext a
      simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨h5 | h5, h6⟩
        · exact absurd h6 (mem_sdiff.1 (hS h5)).2
        · exact h5
      · exact fun h5 => ⟨Or.inr h5, hT h5⟩
    refine mem_coe.2 (mem_filter.2 ⟨mem_powerset.2 (union_subset (hS.trans sdiff_subset)
      (hT.trans hB)), ?_⟩)
    show P ((S ∪ T) ∩ B)
    rw [e]; exact h4
  · intro R _; exact sdiff_union_inter R B
  · rintro ⟨S, T⟩ h
    obtain ⟨h1, h2⟩ := mem_product.1 (mem_coe.1 h)
    have hS := mem_powerset.1 h1
    have hT := mem_powerset.1 (mem_filter.1 h2).1
    refine Prod.ext ?_ ?_
    · show (S ∪ T) \ B = S
      ext a
      simp only [mem_sdiff, mem_union]
      constructor
      · rintro ⟨h5 | h5, h6⟩
        · exact h5
        · exact absurd (hT h5) h6
      · exact fun h5 => ⟨Or.inl h5, (mem_sdiff.1 (hS h5)).2⟩
    · show (S ∪ T) ∩ B = T
      ext a
      simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨h5 | h5, h6⟩
        · exact absurd h6 (mem_sdiff.1 (hS h5)).2
        · exact h5
      · exact fun h5 => ⟨Or.inr h5, hT h5⟩

/-- Subsets of `C` that miss `Q`. -/
theorem miss_count {α : Type*} [DecidableEq α] (C Q : Finset α) (hQ : Q ⊆ C) :
    ((C.powerset.filter fun R => Disjoint R Q).card : ℝ) ≤ (2 : ℝ) ^ ((C.card : ℝ) - Q.card) := by
  have h1 : (C.powerset.filter fun R => Disjoint R Q) ⊆ (C \ Q).powerset := by
    intro R hR
    obtain ⟨h1, h2⟩ := mem_filter.1 hR
    exact mem_powerset.2 fun a ha => mem_sdiff.2 ⟨mem_powerset.1 h1 ha, disjoint_left.1 h2 ha⟩
  have h2 := card_le_card h1
  rw [card_powerset, card_sdiff_of_subset hQ] at h2
  rw [← Nat.cast_sub (card_le_card hQ), Real.rpow_natCast]
  exact_mod_cast h2

/-- The greedy selection of Section 6, Step 3, without recursion: take `J ⊆ B` of maximal size with
`d * |J| ≤ |⋃_J S|`. -/
theorem greedy_cover {ι α : Type*} [DecidableEq ι] [DecidableEq α] (S : ι → Finset α) (B : Finset ι) (d c M : ℝ) (hd : 0 < d)
    (hM : ((B.biUnion S).card : ℝ) ≤ M)
    (hJ : ∀ J ⊆ B, (J.card : ℝ) ≤ M / d → ((J.biUnion S).card : ℝ) ≤ c) :
    ((B.biUnion S).card : ℝ) ≤ c + B.card * d := by
  have hne : (B.powerset.filter fun J => d * (J.card : ℝ) ≤ ((J.biUnion S).card : ℝ)).Nonempty :=
    ⟨∅, mem_filter.2 ⟨empty_mem_powerset _, by simp⟩⟩
  obtain ⟨J, hJm, hmax⟩ := exists_max_image _ (fun J => J.card) hne
  obtain ⟨hJB, hJd⟩ := mem_filter.1 hJm
  rw [mem_powerset] at hJB
  have h1 : ((J.biUnion S).card : ℝ) ≤ c := by
    refine hJ J hJB ((le_div_iff₀ hd).2 ?_)
    have : ((J.biUnion S).card : ℝ) ≤ (B.biUnion S).card := by
      exact_mod_cast card_le_card (biUnion_subset_biUnion_of_subset_left _ hJB)
    linarith [mul_comm d (J.card : ℝ)]
  have h2 : ∀ u ∈ B, ((S u \ J.biUnion S).card : ℝ) ≤ d := by
    intro u hu
    by_contra hlt
    have hlt := not_le.1 hlt
    have huJ : u ∉ J := by
      intro huJ
      have : S u \ J.biUnion S = ∅ := sdiff_eq_empty_iff_subset.2 (subset_biUnion_of_mem S huJ)
      rw [this, card_empty, Nat.cast_zero] at hlt
      linarith
    have hcard : (((insert u J).biUnion S).card : ℝ) =
        (S u \ J.biUnion S).card + (J.biUnion S).card := by
      rw [biUnion_insert, ← sdiff_union_self_eq_union, card_union_of_disjoint sdiff_disjoint]
      push_cast; rfl
    have hins : insert u J ∈
        B.powerset.filter fun J => d * (J.card : ℝ) ≤ ((J.biUnion S).card : ℝ) := by
      refine mem_filter.2 ⟨mem_powerset.2 (insert_subset hu hJB), ?_⟩
      rw [hcard, card_insert_of_notMem huJ]
      push_cast
      linarith [mul_add d (J.card : ℝ) 1]
    have h7 := hmax _ hins
    rw [card_insert_of_notMem huJ] at h7
    omega
  have h3 : B.biUnion S ⊆ J.biUnion S ∪ B.biUnion fun u => S u \ J.biUnion S := by
    intro a ha
    obtain ⟨u, hu, hau⟩ := mem_biUnion.1 ha
    by_cases h : a ∈ J.biUnion S
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_biUnion.2 ⟨u, hu, mem_sdiff.2 ⟨hau, h⟩⟩)
  have h4 : ((B.biUnion fun u => S u \ J.biUnion S).card : ℝ) ≤ B.card * d := by
    calc ((B.biUnion fun u => S u \ J.biUnion S).card : ℝ)
        ≤ ((∑ u ∈ B, (S u \ J.biUnion S).card : ℕ) : ℝ) := by exact_mod_cast card_biUnion_le
      _ = ∑ u ∈ B, ((S u \ J.biUnion S).card : ℝ) := by push_cast; rfl
      _ ≤ ∑ _u ∈ B, d := sum_le_sum h2
      _ = B.card * d := by rw [sum_const, nsmul_eq_mul]
  have h5 : ((B.biUnion S).card : ℝ) ≤
      (J.biUnion S).card + (B.biUnion fun u => S u \ J.biUnion S).card := by
    exact_mod_cast (card_le_card h3).trans (card_union_le _ _)
  linarith

/-- Cards of unions as reals. -/
theorem card_le_add {α : Type*} [DecidableEq α] {S P Q : Finset α} (h : S ⊆ P ∪ Q) :
    (S.card : ℝ) ≤ P.card + Q.card := by
  exact_mod_cast (card_le_card h).trans (card_union_le _ _)

theorem card_le_add3 {α : Type*} [DecidableEq α] {S P Q T : Finset α} (h : S ⊆ P ∪ (Q ∪ T)) :
    (S.card : ℝ) ≤ P.card + (Q.card + T.card) :=
  (card_le_add h).trans (add_le_add le_rfl (card_le_add (Subset.refl _)))

theorem card_le_five {α : Type*} [DecidableEq α] {S A B C D E : Finset α} {e : ℝ}
    (h : S ⊆ A ∪ (B ∪ (C ∪ (D ∪ E)))) (hA : (A.card : ℝ) ≤ e) (hB : (B.card : ℝ) ≤ e)
    (hC : (C.card : ℝ) ≤ e) (hD : (D.card : ℝ) ≤ e) (hE : (E.card : ℝ) ≤ e) :
    (S.card : ℝ) ≤ 5 * e := by
  have h1 := card_le_add h
  have h2 := card_le_add (Subset.refl (B ∪ (C ∪ (D ∪ E))))
  have h3 := card_le_add (Subset.refl (C ∪ (D ∪ E)))
  have h4 := card_le_add (Subset.refl (D ∪ E))
  linarith

theorem card_le_two {α : Type*} [DecidableEq α] {S A B : Finset α} {a b e : ℝ}
    (h : S ⊆ A ∪ B) (hA : (A.card : ℝ) ≤ a) (hB : (B.card : ℝ) ≤ b) (he : a + b ≤ e) :
    (S.card : ℝ) ≤ e :=
  (card_le_add h).trans ((add_le_add hA hB).trans he)

theorem card_mono_real {α : Type*} {S P : Finset α} (h : S ⊆ P) : (S.card : ℝ) ≤ P.card := by
  exact_mod_cast card_le_card h

theorem card_le_n (S : Finset (Fin n)) : (S.card : ℝ) ≤ n := by
  have := card_le_univ S
  rw [Fintype.card_fin] at this
  exact_mod_cast this

/-- Count pairs column by column: `a` special columns, at most `b` pairs in the others. -/
theorem count_cols {F : Rel n} (Spec : Finset (Fin n)) (T : Fin n → Finset (Fin n)) {a b : ℝ}
    (h1 : ∀ x m, (x, m) ∈ F → m ∉ Spec → x ∈ T m)
    (h2 : ∀ m, m ∉ Spec → ((T m).card : ℝ) ≤ b) (hb : 0 ≤ b) (hS : (Spec.card : ℝ) ≤ a) :
    (F.card : ℝ) ≤ n * a + n * b := by
  have h3 : F ⊆ (univ ×ˢ Spec) ∪ (univ \ Spec).biUnion fun m => (T m).image fun x => (x, m) := by
    rintro ⟨x, m⟩ hp
    by_cases hm : m ∈ Spec
    · exact mem_union_left _ (mem_product.2 ⟨mem_univ _, hm⟩)
    · exact mem_union_right _ (mem_biUnion.2 ⟨m, mem_sdiff.2 ⟨mem_univ _, hm⟩,
        mem_image.2 ⟨x, h1 x m hp hm, rfl⟩⟩)
  have h4 : (((univ : Finset (Fin n)) ×ˢ Spec).card : ℝ) ≤ n * a := by
    rw [card_product, card_univ, Fintype.card_fin]
    push_cast
    exact mul_le_mul_of_nonneg_left hS (Nat.cast_nonneg n)
  have h5 : (((univ \ Spec).biUnion fun m => (T m).image fun x => (x, m)).card : ℝ) ≤ n * b := by
    calc (((univ \ Spec).biUnion fun m => (T m).image fun x => (x, m)).card : ℝ)
        ≤ ((∑ m ∈ univ \ Spec, ((T m).image fun x => (x, m)).card : ℕ) : ℝ) := by
          exact_mod_cast card_biUnion_le
      _ = ∑ m ∈ univ \ Spec, (((T m).image fun x => (x, m)).card : ℝ) := by push_cast; rfl
      _ ≤ ∑ _m ∈ univ \ Spec, b := sum_le_sum fun m hm =>
          (Nat.cast_le.2 card_image_le).trans (h2 m (mem_sdiff.1 hm).2)
      _ = (univ \ Spec).card * b := by rw [sum_const, nsmul_eq_mul]
      _ ≤ n * b := mul_le_mul_of_nonneg_right (card_le_n _) hb
  exact (card_le_add h3).trans (add_le_add h4 h5)

/-- The same row by row. -/
theorem count_rows {F : Rel n} (Spec : Finset (Fin n)) (T : Fin n → Finset (Fin n)) {a b : ℝ}
    (h1 : ∀ x m, (x, m) ∈ F → x ∉ Spec → m ∈ T x)
    (h2 : ∀ x, x ∉ Spec → ((T x).card : ℝ) ≤ b) (hb : 0 ≤ b) (hS : (Spec.card : ℝ) ≤ a) :
    (F.card : ℝ) ≤ n * a + n * b := by
  have h := count_cols (F := F.image Prod.swap) Spec T (a := a) (b := b) (fun x m hp hm => by
    obtain ⟨⟨u, v⟩, h3, h4⟩ := mem_image.1 hp
    simp only [Prod.swap_prod_mk, Prod.mk.injEq] at h4
    obtain ⟨h5, h6⟩ := h4
    subst h5; subst h6
    exact h1 _ _ h3 hm) h2 hb hS
  rwa [card_image_of_injective _ Prod.swap_injective] at h

/-- (R1). -/
theorem reg_empty {t : ℝ} (ht : 0 < t) {C R : Rel n} (h : Regular t C R) {S T : Finset (Fin n)}
    (hST : S ×ˢ T ⊆ C) (he : ∀ a ∈ S, ∀ b ∈ T, (a, b) ∉ R) :
    (S.card : ℝ) < t ∨ (T.card : ℝ) < t := by
  by_contra hc
  rw [not_or, not_lt, not_lt] at hc
  have h1 := h S T hST hc.1 hc.2
  have h2 : R ∩ S ×ˢ T = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro ⟨a, b⟩ hab
    obtain ⟨h3, h4⟩ := mem_inter.1 hab
    obtain ⟨h5, h6⟩ := mem_product.1 h4
    exact he a h5 b h6 h3
  rw [h2, card_empty, mul_zero] at h1
  have h3 : 0 < S.card := by exact_mod_cast ht.trans_le hc.1
  have h4 : 0 < T.card := by exact_mod_cast ht.trans_le hc.2
  exact absurd h1 (not_le.2 (Nat.mul_pos h3 h4))

/-- (R2), lower side. -/
theorem reg_up {t : ℝ} (ht : 0 < t) {C R : Rel n} (h : Regular t C R) {S T : Finset (Fin n)}
    (hST : S ×ˢ T ⊆ C) (hT : t ≤ T.card) : ((S \ richUp R S T).card : ℝ) < t := by
  by_contra hc
  have hc := not_lt.1 hc
  have h1 := h _ T ((product_subset_product sdiff_subset le_rfl).trans hST) hc hT
  have h2 : ∀ x ∈ S \ richUp R S T, 4 * (nUp R x T).card < T.card := fun x hx => by
    obtain ⟨hx1, hx2⟩ := mem_sdiff.1 hx
    by_contra hl
    exact hx2 (mem_filter.2 ⟨hx1, not_lt.1 hl⟩)
  have h3 : (R ∩ (S \ richUp R S T) ×ˢ T).card ≤ ∑ x ∈ S \ richUp R S T, (nUp R x T).card := by
    have : R ∩ (S \ richUp R S T) ×ˢ T ⊆
        (S \ richUp R S T).biUnion fun x => (nUp R x T).image fun y => (x, y) := by
      rintro ⟨a, b⟩ hab
      obtain ⟨h3, h4⟩ := mem_inter.1 hab
      obtain ⟨h5, h6⟩ := mem_product.1 h4
      exact mem_biUnion.2 ⟨a, h5, mem_image.2 ⟨b, mem_nUp.2 ⟨h6, h3⟩, rfl⟩⟩
    exact (card_le_card this).trans (card_biUnion_le.trans (sum_le_sum fun x _ => card_image_le))
  have hpos : 0 < (S \ richUp R S T).card := by exact_mod_cast ht.trans_le hc
  have h4 : ∑ x ∈ S \ richUp R S T, 4 * (nUp R x T).card < ∑ _x ∈ S \ richUp R S T, T.card :=
    sum_lt_sum_of_nonempty (card_pos.1 hpos) h2
  rw [← mul_sum, sum_const, smul_eq_mul] at h4
  linarith

/-- (R2), upper side. -/
theorem reg_dn {t : ℝ} (ht : 0 < t) {C R : Rel n} (h : Regular t C R) {S T : Finset (Fin n)}
    (hST : S ×ˢ T ⊆ C) (hS : t ≤ S.card) : ((T \ richDn R S T).card : ℝ) < t := by
  by_contra hc
  have hc := not_lt.1 hc
  have h1 := h S _ ((product_subset_product le_rfl sdiff_subset).trans hST) hS hc
  have h2 : ∀ y ∈ T \ richDn R S T, 4 * (nDn R y S).card < S.card := fun x hx => by
    obtain ⟨hx1, hx2⟩ := mem_sdiff.1 hx
    by_contra hl
    exact hx2 (mem_filter.2 ⟨hx1, not_lt.1 hl⟩)
  have h3 : (R ∩ S ×ˢ (T \ richDn R S T)).card ≤ ∑ y ∈ T \ richDn R S T, (nDn R y S).card := by
    have : R ∩ S ×ˢ (T \ richDn R S T) ⊆
        (T \ richDn R S T).biUnion fun y => (nDn R y S).image fun x => (x, y) := by
      rintro ⟨a, b⟩ hab
      obtain ⟨h3, h4⟩ := mem_inter.1 hab
      obtain ⟨h5, h6⟩ := mem_product.1 h4
      exact mem_biUnion.2 ⟨b, h6, mem_image.2 ⟨a, mem_nDn.2 ⟨h5, h3⟩, rfl⟩⟩
    exact (card_le_card this).trans (card_biUnion_le.trans (sum_le_sum fun x _ => card_image_le))
  have hpos : 0 < (T \ richDn R S T).card := by exact_mod_cast ht.trans_le hc
  have h4 : ∑ x ∈ T \ richDn R S T, 4 * (nDn R x S).card < ∑ _x ∈ T \ richDn R S T, S.card :=
    sum_lt_sum_of_nonempty (card_pos.1 hpos) h2
  rw [← mul_sum, sum_const, smul_eq_mul] at h4
  linarith [mul_comm S.card (T \ richDn R S T).card]

end
end QGCF
