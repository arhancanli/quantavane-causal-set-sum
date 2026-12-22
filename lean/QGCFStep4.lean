import QGCFStep1

/-! # Block (f), Step 4: condition (b2), from (S2) and the failure of `ℬ₅` -/

namespace QGCF
open Finset Filter
open scoped Classical
noncomputable section

variable {n : ℕ}

variable {K : ℕ} (hK : 1 ≤ K) (hn : 1 ≤ n) {σ : Equiv.Perm (Fin n)} {A Z X Y : Finset (Fin n)}
  {r : Rel n} {E : Finset (Fin n)} (h : Nice K σ A Z X Y r)

/-- `Bad'(x)`. -/
def badS' (K : ℕ) (r : Rel n) (E : Finset (Fin n)) (x : Fin n) : Finset (Fin n) :=
  (Top (sT K n) r).filter fun v => (Up r x ∩ Dn r v ∩ E0 K r E).card < K

include hK hn h in
theorem step4_claim (hF : Fair K r E) {x : Fin n} (hx : x ∈ X)
    (h5 : ¬Pb4 K (E0 K r E ∩ Y) (fun v => Dn r v ∩ Y) (nUp (Rout A r) x Y))
    {J : Finset (Fin n)} (hJ : J ⊆ badS' K r E x) (hc : (J.card : ℝ) ≤ n / DD K) :
    ((J.biUnion fun v => Dn r v ∩ Y).card : ℝ) ≤ (ze + om K) * n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hDp := DD_pos hK
  have h7 : (0 : ℝ) ≤ be K * n := mul_nonneg (be_pos hK).le (Nat.cast_nonneg n)
  have h8 : om K * n = 400 * (be K * n) := by unfold om; ring
  have q1 := h.c3.a
  have q2 : (0 : ℝ) ≤ (((Z ∪ X ∪ Y)ᶜ.card : ℕ) : ℝ) := Nat.cast_nonneg _
  have q3 : (0 : ℝ) ≤ ((Top (sT K n) r \ Y).card : ℝ) := Nat.cast_nonneg _
  have q4 : (0 : ℝ) ≤ ((Y \ Top (sT K n) r).card : ℝ) := Nat.cast_nonneg _
  have hJL : J ⊆ Top (sT K n) r := hJ.trans (filter_subset _ _)
  have a1 : ((nUp (Rout A r) x Y ∩ (E0 K r E ∩ Y ∩ J.biUnion fun v => Dn r v ∩ Y)).card : ℝ) ≤
      K * n / DD K := by
    have s1 : nUp (Rout A r) x Y ∩ (E0 K r E ∩ Y ∩ J.biUnion fun v => Dn r v ∩ Y) ⊆
        J.biUnion fun v => Up r x ∩ Dn r v ∩ E0 K r E := by
      intro z hz
      obtain ⟨z1, z2⟩ := mem_inter.1 hz
      obtain ⟨z3, z4⟩ := mem_inter.1 z2
      obtain ⟨u, hu, z5⟩ := mem_biUnion.1 z4
      exact mem_biUnion.2 ⟨u, hu, mem_inter.2 ⟨mem_inter.2 ⟨
        mem_Up.2 (Rout_r (mem_nUp.1 z1).2), (mem_inter.1 z5).1⟩, (mem_inter.1 z3).1⟩⟩
    have s2 : (J.biUnion fun v => Up r x ∩ Dn r v ∩ E0 K r E).card ≤ J.card * K :=
      card_biUnion_le_card_mul _ _ _ fun u hu => (mem_filter.1 (hJ hu)).2.le
    have s3 : ((J.card * K : ℕ) : ℝ) ≤ n / DD K * K := by
      push_cast; exact mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg K)
    calc _ ≤ ((J.card * K : ℕ) : ℝ) := Nat.cast_le.2 ((card_le_card s1).trans s2)
      _ ≤ n / DD K * K := s3
      _ = K * n / DD K := by ring
  have a2 : ((E0 K r E ∩ Y ∩ J.biUnion fun v => Dn r v ∩ Y).card : ℝ) < ze * n / 8 := by
    by_contra k
    exact h5 ⟨J, hc, not_lt.1 k, a1⟩
  have hoz : om K ≤ ze / 8 := by
    have := be_le hK
    unfold om ze; norm_num at this ⊢; linarith
  have hoz' := mul_le_mul_of_nonneg_right hoz (by linarith : (0 : ℝ) ≤ n)
  have a3 : ((WJ' K r J).card : ℝ) < ze * n := by
    by_contra k
    have k1 : ((WJ' K r J).card : ℝ) ≤ 4 * (WJ' K r J ∩ E).card := by
      exact_mod_cast hF.s2 J hJL hc (not_lt.1 k)
    have k2 : WJ' K r J ∩ E ⊆ (E0 K r E ∩ Y ∩ J.biUnion fun v => Dn r v ∩ Y) ∪
        (Top (sT K n) r \ Y) := by
      intro z hz
      obtain ⟨z1, z2⟩ := mem_inter.1 hz
      obtain ⟨z3, z4⟩ := mem_inter.1 z1
      by_cases hX : z ∈ Y
      · obtain ⟨u, hu, z5⟩ := mem_biUnion.1 z4
        refine mem_union_left _ (mem_inter.2 ⟨mem_inter.2 ⟨mem_compl.2 fun k => ?_, hX⟩,
          mem_biUnion.2 ⟨u, hu, mem_inter.2 ⟨z5, hX⟩⟩⟩)
        rcases mem_union.1 k with k | k
        · exact (mem_sdiff.1 k).2 z2
        · exact (mem_sdiff.1 k).2 z2
      · exact mem_union_right _ (mem_sdiff.2 ⟨z3, hX⟩)
    have k3 := card_le_add k2
    have k5 := not_lt.1 k
    linarith
  have a4 : (J.biUnion fun v => Dn r v ∩ Y) ⊆ WJ' K r J ∪ (Y \ Top (sT K n) r) := by
    intro z hz
    obtain ⟨u, hu, z1⟩ := mem_biUnion.1 hz
    obtain ⟨z2, z3⟩ := mem_inter.1 z1
    by_cases hB : z ∈ Top (sT K n) r
    · exact mem_union_left _ (mem_inter.2 ⟨hB, mem_biUnion.2 ⟨u, hu, z2⟩⟩)
    · exact mem_union_right _ (mem_sdiff.2 ⟨z3, hB⟩)
  have a5 := card_le_add a4
  linarith

include hK hn h in
set_option maxHeartbeats 1600000 in
theorem step4 (hD : DD K ≤ n) (hF : Fair K r E) :
    (((X1 K A X Y r E ×ˢ Y1 K A X Y r E).filter fun p =>
      ¬Cb2 K r (E0 K r E) p.1 p.2).card : ℝ) ≤ (be K + 2 * ze + om K) * (n : ℝ) ^ 2 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hDp := DD_pos hK
  have h7 : (0 : ℝ) ≤ be K * n := mul_nonneg (be_pos hK).le (Nat.cast_nonneg n)
  have h8 : om K * n = 400 * (be K * n) := by unfold om; ring
  have hz0 : (0 : ℝ) ≤ ze := by unfold ze; norm_num
  have ho0 : (0 : ℝ) ≤ om K := by unfold om; linarith [be_pos hK]
  obtain ⟨-, p2, -⟩ := poor hK hn h
  obtain ⟨L, hLd⟩ : ∃ L : Finset (Fin n), L = (Z ∪ X ∪ Y)ᶜ ∪ (Y \ richDn (Rout A r) X Y) :=
    ⟨_, rfl⟩
  have hL : (L.card : ℝ) ≤ om K * n := by
    have a1 := card_le_add hLd.subset
    have p3 := h.c3.a
    have h9 : (0 : ℝ) ≤ ((Top (sT K n) r \ Y).card : ℝ) := Nat.cast_nonneg _
    have h10 : (0 : ℝ) ≤ ((Y \ Top (sT K n) r).card : ℝ) := Nat.cast_nonneg _
    linarith
  obtain ⟨Sp, hSp⟩ : ∃ Sp : Finset (Fin n), Sp = X.filter fun x =>
    Pb4 K (E0 K r E ∩ Y) (fun v => Dn r v ∩ Y) (nUp (Rout A r) x Y) := ⟨_, rfl⟩
  have hSpc : (Sp.card : ℝ) ≤ be K * n := by
    by_contra k
    refine h.nb (Or.inr (Or.inr (Or.inr (Or.inr ⟨E0 K r E ∩ Y, inter_subset_right, Sp, ?_,
      (not_le.1 k).le, fun m hm => ?_⟩))))
    · rw [hSp]; exact filter_subset _ _
    · rw [hSp] at hm; exact (mem_filter.1 hm).2
  have hb0 : (0 : ℝ) ≤ (2 * ze + om K) * n :=
    mul_nonneg (by linarith) (by linarith)
  have hcol := count_rows (F := (X1 K A X Y r E ×ˢ Y1 K A X Y r E).filter fun p =>
      ¬Cb2 K r (E0 K r E) p.1 p.2) Sp
    (fun x => if x ∈ X then ((badS' K r E x) ∩ L).biUnion fun v => Dn r v ∩ Y else ∅)
    (a := be K * n) (b := (2 * ze + om K) * n) (fun x m hp hx => ?_) (fun x hx => ?_)
    hb0 hSpc
  · refine hcol.trans (le_of_eq ?_)
    ring
  · obtain ⟨hp1, hp2⟩ := mem_filter.1 hp
    obtain ⟨hx1, hm1⟩ := mem_product.1 hp1
    obtain ⟨hmo, hmB⟩ := mem_inter.1 hm1
    obtain ⟨hmY, hmo⟩ := mem_filter.1 hmo
    have hxX : x ∈ X := (mem_filter.1 (mem_inter.1 hx1).1).1
    have hmT : m ∈ Top (sT K n) r := (mem_sdiff.1 hmB).1
    rw [if_pos hxX]
    unfold Cb2 at hp2
    obtain ⟨v, hv⟩ := not_forall.1 hp2
    obtain ⟨hmv, hv⟩ := Classical.not_imp.1 hv
    refine mem_biUnion.2 ⟨v, mem_inter.2 ⟨mem_filter.2 ⟨mem_Top.2 ?_, ?_⟩, ?_⟩,
      mem_inter.2 ⟨mem_Dn.2 hmv, hmY⟩⟩
    · exact (card_mono_real fun z hz =>
        mem_Up.2 (h.ord.2 _ _ _ hmv (mem_Up.1 hz))).trans (mem_Top.1 hmT)
    · have : Up r x ∩ Dn r v = btw r x v := by
        ext z; rw [mem_inter, mem_Up, mem_Dn, mem_btw]
      rw [this]; exact not_le.1 hv
    · rw [hLd]
      by_cases hvC : v ∈ Z ∪ X ∪ Y
      · rcases mem_union.1 hvC with hvC | hvY
        · rcases mem_union.1 hvC with hvZ | hvX
          · exact absurd (h.lin _ _ hmv) (not_lt.2 (h.cfg.hZY v hvZ m hmY).le)
          · exact absurd (h.lin _ _ hmv)
              (not_lt.2 (mem_cross.1 (h.cfg.hXY (mem_product.2 ⟨hvX, hmY⟩))).1.le)
        · exact mem_union_right _ (mem_sdiff.2 ⟨hvY, fun k => (hmo v k).2 hmv⟩)
      · exact mem_union_left _ (mem_compl.2 hvC)
  · by_cases hxX : x ∈ X
    · simp only [if_pos hxX]
      have hx5 : ¬Pb4 K (E0 K r E ∩ Y) (fun v => Dn r v ∩ Y) (nUp (Rout A r) x Y) := fun k =>
        hx (by rw [hSp]; exact mem_filter.2 ⟨hxX, k⟩)
      have g := greedy_cover (fun v => Dn r v ∩ Y) (badS' K r E x ∩ L) (DD K)
        ((ze + om K) * n) n hDp (card_le_n _) fun J hJ hc =>
          step4_claim hK hn h hF hxX hx5 (hJ.trans inter_subset_left) hc
      have g1 := card_mono_real (inter_subset_right : badS' K r E x ∩ L ⊆ L)
      have g2 := mul_le_mul_of_nonneg_right (g1.trans hL) hDp.le
      have g3 : om K * n * DD K = ze * n := by rw [← om_DD hK]; ring
      linarith
    · simp only [if_neg hxX, card_empty, Nat.cast_zero]
      exact hb0

end
end QGCF
