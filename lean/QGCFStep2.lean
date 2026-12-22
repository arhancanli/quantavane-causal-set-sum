import QGCFStep1

/-! # Block (f), Step 2: condition (d), from the failure of `ℬ₃` -/

namespace QGCF
open Finset Filter
open scoped Classical
noncomputable section

variable {n : ℕ}

variable {K : ℕ} (hK : 1 ≤ K) (hn : 1 ≤ n) {σ : Equiv.Perm (Fin n)} {A Z X Y : Finset (Fin n)}
  {r : Rel n} {E : Finset (Fin n)} (h : Nice K σ A Z X Y r)

include hK hn h in
theorem step2 : (((X1 K A X Y r E ×ˢ Y1 K A X Y r E).filter fun p =>
    ¬Cd r p.1 p.2).card : ℝ) ≤ 2 * om K * (n : ℝ) ^ 2 := by
  obtain ⟨V, hVd⟩ : ∃ V : Finset (Fin n), V = (Z ∪ X ∪ Y)ᶜ ∪ ((X \ richUp (Rout A r) X Y) ∪
    (Y \ richDn (Rout A r) X Y)) := ⟨_, rfl⟩
  have h7 : (0 : ℝ) ≤ be K * n := mul_nonneg (be_pos hK).le (Nat.cast_nonneg n)
  have h8 : om K * n = 400 * (be K * n) := by unfold om; ring
  have hV : (V.card : ℝ) ≤ om K * n := by
    have a1 := card_le_add3 hVd.subset
    obtain ⟨p1, p2, -⟩ := poor hK hn h
    have p3 := h.c3.a
    have h9 : (0 : ℝ) ≤ ((Top (sT K n) r \ Y).card : ℝ) := Nat.cast_nonneg _
    have h10 : (0 : ℝ) ≤ ((Y \ Top (sT K n) r).card : ℝ) := Nat.cast_nonneg _
    linarith
  by_contra hc
  refine h.nb (Or.inr (Or.inr (Or.inl ⟨V, hV, fun y => Dn r y ∩ X, fun y => Up r y ∩ Y,
    fun y _ => ⟨inter_subset_right, inter_subset_right⟩, (not_le.1 hc).le.trans ?_, ?_⟩)))
  · refine card_mono_real ?_
    rintro ⟨x, m⟩ hp
    obtain ⟨hp1, hp2⟩ := mem_filter.1 hp
    obtain ⟨hx, hm⟩ := mem_product.1 hp1
    unfold Cd at hp2
    obtain ⟨y, hy⟩ := not_forall.1 hp2
    obtain ⟨hxy, hym⟩ := not_not.1 hy
    obtain ⟨hxX, hxo⟩ := mem_filter.1 (mem_inter.1 hx).1
    obtain ⟨hmY, hmo⟩ := mem_filter.1 (mem_inter.1 hm).1
    have hyV : y ∈ V := by
      rw [hVd]
      by_cases hyC : y ∈ Z ∪ X ∪ Y
      · refine mem_union_right _ ?_
        rcases mem_union.1 hyC with hyC | hyY
        · rcases mem_union.1 hyC with hyZ | hyX
          · exact absurd (h.lin _ _ hxy)
              (not_lt.2 (mem_cross.1 (h.cfg.hZX (mem_product.2 ⟨hyZ, hxX⟩))).1.le)
          · exact mem_union_left _ (mem_sdiff.2 ⟨hyX, fun k => (hxo y k).2 hxy⟩)
        · exact mem_union_right _ (mem_sdiff.2 ⟨hyY, fun k => (hmo y k).1 hym⟩)
      · exact mem_union_left _ (mem_compl.2 hyC)
    exact mem_biUnion.2 ⟨y, hyV, mem_product.2 ⟨mem_inter.2 ⟨mem_Dn.2 hxy, hxX⟩,
      mem_inter.2 ⟨mem_Up.2 hym, hmY⟩⟩⟩
  · rw [disjoint_left]
    rintro ⟨a, b⟩ hab hq
    obtain ⟨y, -, hy⟩ := mem_biUnion.1 hq
    obtain ⟨h1, h2⟩ := mem_product.1 hy
    exact Rout_V hab (mem_Dn.1 (mem_inter.1 h1).1) (mem_Up.1 (mem_inter.1 h2).1)

end
end QGCF
