import QGCFLinks
import QGCFEv1
import QGCFEv2
import QGCFEv3
import QGCFEv4

/-! # Block (e), assembly: all events in one class `Cls σ A H` -/

namespace QGCF
open Finset Filter
open scoped Classical
noncomputable section

variable {n : ℕ}

theorem evB_nonneg (K : ℕ) (C : Rel n) : 0 ≤ evB K C := by unfold evB; positivity

/-- Count a class fibre by fibre over `R \ (X × Y)`. -/
theorem fib_count {σ : Equiv.Perm (Fin n)} {A : Finset (Fin n)} {H : Rel n} {X Y : Finset (Fin n)}
    {K : ℕ} (hXY : X ×ˢ Y ⊆ cross σ A) (P : Rel n → Prop) [DecidablePred P]
    (hM : ∀ r0 ∈ Cls σ A H, (((Cls σ A H).filter fun r =>
      P r ∧ Rout A r \ X ×ˢ Y = Rout A r0 \ X ×ˢ Y).card : ℝ) ≤ evB K (X ×ˢ Y)) :
    (((Cls σ A H).filter P).card : ℝ) ≤ evB K (cross σ A) := by
  have h1 := card_eq_sum_card_image (fun r => Rout A r \ X ×ˢ Y) ((Cls σ A H).filter P)
  have h2 : ∀ Q ∈ ((Cls σ A H).filter P).image (fun r => Rout A r \ X ×ˢ Y),
      ((((Cls σ A H).filter P).filter fun r => Rout A r \ X ×ˢ Y = Q).card : ℝ) ≤
        evB K (X ×ˢ Y) := by
    intro Q hQ
    obtain ⟨r0, hr0, rfl⟩ := mem_image.1 hQ
    rw [filter_filter]
    exact hM r0 (mem_filter.1 hr0).1
  have h3 : ((Cls σ A H).filter P).image (fun r => Rout A r \ X ×ˢ Y) ⊆
      (cross σ A \ X ×ˢ Y).powerset := by
    intro Q hQ
    obtain ⟨r0, hr0, rfl⟩ := mem_image.1 hQ
    exact mem_powerset.2 (sdiff_subset_sdiff
      (Rout_sub (mem_Cls.1 (mem_filter.1 hr0).1).2.1) le_rfl)
  have h4 : ((((Cls σ A H).filter P).image (fun r => Rout A r \ X ×ˢ Y)).card : ℝ) ≤
      (2 : ℝ) ^ (((cross σ A).card : ℝ) - (X ×ˢ Y).card) := by
    have := card_le_card h3
    rw [card_powerset, card_sdiff_of_subset hXY] at this
    rw [← Nat.cast_sub (card_le_card hXY), Real.rpow_natCast]
    exact_mod_cast this
  calc (((Cls σ A H).filter P).card : ℝ)
      = ∑ Q ∈ ((Cls σ A H).filter P).image (fun r => Rout A r \ X ×ˢ Y),
        ((((Cls σ A H).filter P).filter fun r => Rout A r \ X ×ˢ Y = Q).card : ℝ) := by
        exact_mod_cast h1
    _ ≤ (((Cls σ A H).filter P).image (fun r => Rout A r \ X ×ˢ Y)).card * evB K (X ×ˢ Y) := by
        refine (sum_le_sum h2).trans (le_of_eq ?_)
        rw [sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ (((cross σ A).card : ℝ) - (X ×ˢ Y).card) * evB K (X ×ˢ Y) :=
        mul_le_mul_of_nonneg_right h4 (evB_nonneg _ _)
    _ = evB K (cross σ A) := by
        unfold evB
        rw [← Real.rpow_add two_pos]
        congr 1; ring

/-- A fibre injects into the subsets of `X × Y`. -/
theorem fib_inj {σ : Equiv.Perm (Fin n)} {A : Finset (Fin n)} {H : Rel n} {X Y : Finset (Fin n)}
    (P B : Rel n → Prop) [DecidablePred P] [DecidablePred B] (r0 : Rel n)
    (hB : ∀ r ∈ Cls σ A H, P r → Rout A r \ X ×ˢ Y = Rout A r0 \ X ×ˢ Y → B (Rout A r ∩ X ×ˢ Y)) :
    ((Cls σ A H).filter fun r => P r ∧ Rout A r \ X ×ˢ Y = Rout A r0 \ X ×ˢ Y).card ≤
      ((X ×ˢ Y).powerset.filter B).card := by
  refine card_le_card_of_injOn (fun r => Rout A r ∩ X ×ˢ Y) (fun r hr => ?_)
    fun r hr r' hr' e => ?_
  · obtain ⟨h1, h2, h3⟩ := mem_filter.1 (mem_coe.1 hr)
    exact mem_coe.2 (mem_filter.2 ⟨mem_powerset.2 inter_subset_right, hB r h1 h2 h3⟩)
  · obtain ⟨h1, -, h3⟩ := mem_filter.1 (mem_coe.1 hr)
    obtain ⟨h4, -, h6⟩ := mem_filter.1 (mem_coe.1 hr')
    refine cls_inj σ A H (mem_coe.2 h1) (mem_coe.2 h4) ?_
    have e' : Rout A r ∩ X ×ˢ Y = Rout A r' ∩ X ×ˢ Y := e
    rw [← sdiff_union_inter (Rout A r) (X ×ˢ Y), ← sdiff_union_inter (Rout A r') (X ×ˢ Y), h3, h6,
      e']

theorem bad4_count {K : ℕ} (hK : 1 ≤ K) : ∀ᶠ n : ℕ in atTop,
    ∀ (σ : Equiv.Perm (Fin n)) (A X Y : Finset (Fin n)) (H : Rel n), X ×ˢ Y ⊆ cross σ A →
      (((Cls σ A H).filter fun r => Bad4 K X Y (fun u => Up r u ∩ X) (Rout A r)).card : ℝ) ≤
        evB K (cross σ A) := by
  filter_upwards [bad4_fixed hK] with n h σ A X Y H hXY
  refine fib_count hXY _ fun r0 hr0 => ?_
  refine le_trans ?_ (h X Y fun u => Up r0 u ∩ X)
  refine Nat.cast_le.2 (fib_inj _ _ r0 fun r hr hP e => ?_)
  obtain ⟨E, hE, Ys, hYs, hc, hb⟩ := hP
  refine ⟨E, hE, Ys, hYs, hc, fun m hm => ?_⟩
  have e1 : (fun u => Up r0 u ∩ X) = fun u => Up r u ∩ X :=
    funext fun u => (Up_fib hXY hr hr0 e u).symm
  have e2 : nDn (Rout A r ∩ X ×ˢ Y) m X = nDn (Rout A r) m X := by
    ext x
    rw [mem_nDn, mem_nDn]
    exact and_congr_right fun hx => ⟨fun k => (mem_inter.1 k).1,
      fun k => mem_inter.2 ⟨k, mem_product.2 ⟨hx, hYs hm⟩⟩⟩
  rw [e1, e2]; exact hb m hm

theorem bad5_count {K : ℕ} (hK : 1 ≤ K) : ∀ᶠ n : ℕ in atTop,
    ∀ (σ : Equiv.Perm (Fin n)) (A X Y : Finset (Fin n)) (H : Rel n), X ×ˢ Y ⊆ cross σ A →
      (((Cls σ A H).filter fun r => Bad5 K X Y (fun v => Dn r v ∩ Y) (Rout A r)).card : ℝ) ≤
        evB K (cross σ A) := by
  filter_upwards [bad5_fixed hK] with n h σ A X Y H hXY
  refine fib_count hXY _ fun r0 hr0 => ?_
  refine le_trans ?_ (h X Y fun u => Dn r0 u ∩ Y)
  refine Nat.cast_le.2 (fib_inj _ _ r0 fun r hr hP e => ?_)
  obtain ⟨E, hE, Xs, hXs, hc, hb⟩ := hP
  refine ⟨E, hE, Xs, hXs, hc, fun m hm => ?_⟩
  have e1 : (fun u => Dn r0 u ∩ Y) = fun u => Dn r u ∩ Y :=
    funext fun u => (Dn_fib hXY hr hr0 e u).symm
  have e2 : nUp (Rout A r ∩ X ×ˢ Y) m Y = nUp (Rout A r) m Y := by
    ext x
    rw [mem_nUp, mem_nUp]
    exact and_congr_right fun hx => ⟨fun k => (mem_inter.1 k).1,
      fun k => mem_inter.2 ⟨k, mem_product.2 ⟨hXs hm, hx⟩⟩⟩
  rw [e1, e2]; exact hb m hm

set_option maxHeartbeats 1600000 in
/-- **(8) of the text**: all exceptional events together, in one class. -/
theorem bad_total {K : ℕ} (hK : 1 ≤ K) : ∀ᶠ n : ℕ in atTop,
    ∀ (σ : Equiv.Perm (Fin n)) (A Z X Y : Finset (Fin n)) (H : Rel n),
      (((Cls σ A H).filter (BadAll K σ A Z X Y)).card : ℝ) ≤
        (2 : ℝ) ^ (((cross σ A).card : ℝ) - 2 * de K * (n : ℝ) ^ 2) := by
  filter_upwards [bad1_count hK, bad2_count hK, bad2'_count hK, bad3_count hK, bad4_count hK,
    bad5_count hK] with n b1 b2 b2' b3 b4 b5 σ A Z X Y H
  have e8 : (2 : ℝ) ^ (((cross σ A).card : ℝ) - 2 * de K * (n : ℝ) ^ 2) =
      8 * evB K (cross σ A) := by
    unfold evB
    rw [Real.rpow_sub two_pos _ 3]; norm_num; ring
  have h0 := evB_nonneg K (cross σ A)
  have t1 : (((Cls σ A H).filter fun r =>
      ¬Regular (be K * n) (cross σ A) (Rout A r)).card : ℝ) ≤ evB K (cross σ A) :=
    (Nat.cast_le.2 (cls_transfer σ A H fun R => ¬Regular (be K * n) (cross σ A) R)).trans (b1 _)
  have t2 : (((Cls σ A H).filter fun r => Config σ A Z X Y ∧ BadEv K σ A X Y r).card : ℝ) ≤
      5 * evB K (cross σ A) := by
    by_cases hc : Config σ A Z X Y
    · have hd : Disjoint X Y := disjoint_left.2 fun a h1 h2 =>
        lt_irrefl _ (mem_cross.1 (hc.hXY (mem_product.2 ⟨h1, h2⟩))).1
      have s2 := (Nat.cast_le (α := ℝ).2 (cls_transfer σ A H (Bad2 K σ X Y))).trans
        (b2 σ _ X Y hc.hXY hc.cX)
      have s2' := (Nat.cast_le (α := ℝ).2 (cls_transfer σ A H (Bad2' K σ X Y))).trans
        (b2' σ _ X Y hc.hXY hc.cY)
      have s3 := (Nat.cast_le (α := ℝ).2 (cls_transfer σ A H (Bad3 K X Y))).trans
        (b3 _ X Y hc.hXY hd)
      have s4 := b4 σ A X Y H hc.hXY
      have s5 := b5 σ A X Y H hc.hXY
      have hsub : ((Cls σ A H).filter fun r => Config σ A Z X Y ∧ BadEv K σ A X Y r) ⊆
          ((Cls σ A H).filter fun r => Bad2 K σ X Y (Rout A r)) ∪
          (((Cls σ A H).filter fun r => Bad2' K σ X Y (Rout A r)) ∪
          (((Cls σ A H).filter fun r => Bad3 K X Y (Rout A r)) ∪
          (((Cls σ A H).filter fun r => Bad4 K X Y (fun u => Up r u ∩ X) (Rout A r)) ∪
          ((Cls σ A H).filter fun r => Bad5 K X Y (fun v => Dn r v ∩ Y) (Rout A r))))) := by
        intro r hr
        obtain ⟨hr1, -, hr2⟩ := mem_filter.1 hr
        rcases hr2 with k | k | k | k | k
        · exact mem_union_left _ (mem_filter.2 ⟨hr1, k⟩)
        · exact mem_union_right _ (mem_union_left _ (mem_filter.2 ⟨hr1, k⟩))
        · exact mem_union_right _ (mem_union_right _ (mem_union_left _ (mem_filter.2 ⟨hr1, k⟩)))
        · exact mem_union_right _ (mem_union_right _ (mem_union_right _ (mem_union_left _
            (mem_filter.2 ⟨hr1, k⟩))))
        · exact mem_union_right _ (mem_union_right _ (mem_union_right _ (mem_union_right _
            (mem_filter.2 ⟨hr1, k⟩))))
      exact card_le_five hsub s2 s2' s3 s4 s5
    · have e : ((Cls σ A H).filter fun r => Config σ A Z X Y ∧ BadEv K σ A X Y r) = ∅ :=
        filter_eq_empty_iff.2 fun r _ h => hc h.1
      rw [e, card_empty, Nat.cast_zero]
      linarith
  have hsub : (Cls σ A H).filter (BadAll K σ A Z X Y) ⊆
      ((Cls σ A H).filter fun r => ¬Regular (be K * n) (cross σ A) (Rout A r)) ∪
      ((Cls σ A H).filter fun r => Config σ A Z X Y ∧ BadEv K σ A X Y r) := by
    intro r hr
    obtain ⟨hr1, hr2⟩ := mem_filter.1 hr
    rcases hr2 with k | k
    · exact mem_union_left _ (mem_filter.2 ⟨hr1, k⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨hr1, k⟩)
  rw [e8]
  exact card_le_two hsub t1 t2 (by linarith)

end
end QGCF
