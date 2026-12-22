import QGCFStep1

/-! # Block (f), Step 5: conditions (e) and (f) -/

namespace QGCF
open Finset Filter
open scoped Classical
noncomputable section

variable {n : ℕ}

variable {K : ℕ} (hK : 1 ≤ K) (hn : 1 ≤ n) {σ : Equiv.Perm (Fin n)} {A Z X Y : Finset (Fin n)}
  {r : Rel n} {E : Finset (Fin n)} (h : Nice K σ A Z X Y r)

include hK hn h in
theorem step5e (hF : Fair K r E) : (((X1 K A X Y r E ×ˢ Y1 K A X Y r E).filter fun p =>
    ¬Ce (sT K n) r (E0 K r E) p.2).card : ℝ) ≤ be K * (n : ℝ) ^ 2 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ht : 0 < be K * n := mul_pos (be_pos hK) (by linarith)
  have hb : be K * n * 10 ^ 13 ≤ (n : ℝ) := by nlinarith [be_le hK]
  have h8 : om K * n = 400 * (be K * n) := by unfold om; ring
  have h9 : sT K n = 18 * (be K * n) := by unfold sT ta; ring
  have hE : Bp K r ∩ E ⊆ (E0 K r E ∩ X) ∪ (Bp K r \ X) := by
    intro z hz
    obtain ⟨hz1, hz2⟩ := mem_inter.1 hz
    by_cases hX : z ∈ X
    · refine mem_union_left _ (mem_inter.2 ⟨mem_compl.2 fun k => ?_, hX⟩)
      rcases mem_union.1 k with k | k
      · exact (mem_sdiff.1 k).2 hz2
      · exact (mem_sdiff.1 k).2 hz2
    · exact mem_union_right _ (mem_sdiff.2 ⟨hz1, hX⟩)
  have h1 := card_le_add hE
  have h2 : ((Bp K r).card : ℝ) ≤ 4 * (Bp K r ∩ E).card := by exact_mod_cast hF.b1
  have h3 := size_Bp hK h
  have h4 := h.c4.a
  have h5 : (n : ℝ) / 25 ≤ (E0 K r E ∩ X).card := by linarith
  have h6 := reg_dn ht h.reg (S := E0 K r E ∩ X) (T := Y)
    ((product_subset_product inter_subset_right le_rfl).trans h.cfg.hXY) (by linarith)
  have h7 := count_cols (F := (X1 K A X Y r E ×ˢ Y1 K A X Y r E).filter fun p =>
    ¬Ce (sT K n) r (E0 K r E) p.2) (Y \ richDn (Rout A r) (E0 K r E ∩ X) Y) (fun _ => ∅)
    (b := 0) (fun x m hp hm => ?_) (fun _ _ => by simp) le_rfl h6.le
  · nlinarith
  · exfalso
    obtain ⟨hp1, hp2⟩ := mem_filter.1 hp
    have hmY : m ∈ Y := (mem_filter.1 (mem_inter.1 (mem_product.1 hp1).2).1).1
    have hmr : m ∈ richDn (Rout A r) (E0 K r E ∩ X) Y := by
      by_contra k; exact hm (mem_sdiff.2 ⟨hmY, k⟩)
    have k1 : ((E0 K r E ∩ X).card : ℝ) ≤ 4 * (nDn (Rout A r) m (E0 K r E ∩ X)).card := by
      exact_mod_cast (mem_filter.1 hmr).2
    have k2 : ((nDn (Rout A r) m (E0 K r E ∩ X)).card : ℝ) ≤ (Dn r m ∩ E0 K r E).card :=
      card_mono_real fun z hz => by
        obtain ⟨z1, z2⟩ := mem_nDn.1 hz
        exact mem_inter.2 ⟨mem_Dn.2 (Rout_r z2), (mem_inter.1 z1).1⟩
    exact hp2 (show sT K n < ((Dn r m ∩ E0 K r E).card : ℝ) by linarith)

include hK hn h in
theorem step5f (hF : Fair K r E) : (((X1 K A X Y r E ×ˢ Y1 K A X Y r E).filter fun p =>
    ¬Cf (sT K n) r (E0 K r E) p.1).card : ℝ) ≤ be K * (n : ℝ) ^ 2 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ht : 0 < be K * n := mul_pos (be_pos hK) (by linarith)
  have hb : be K * n * 10 ^ 13 ≤ (n : ℝ) := by nlinarith [be_le hK]
  have h8 : om K * n = 400 * (be K * n) := by unfold om; ring
  have h9 : sT K n = 18 * (be K * n) := by unfold sT ta; ring
  have hE : Top (sT K n) r ∩ E ⊆ (E0 K r E ∩ Y) ∪ (Top (sT K n) r \ Y) := by
    intro z hz
    obtain ⟨hz1, hz2⟩ := mem_inter.1 hz
    by_cases hX : z ∈ Y
    · refine mem_union_left _ (mem_inter.2 ⟨mem_compl.2 fun k => ?_, hX⟩)
      rcases mem_union.1 k with k | k
      · exact (mem_sdiff.1 k).2 hz2
      · exact (mem_sdiff.1 k).2 hz2
    · exact mem_union_right _ (mem_sdiff.2 ⟨hz1, hX⟩)
  have h1 := card_le_add hE
  have h2 : ((Top (sT K n) r).card : ℝ) ≤ 4 * (Top (sT K n) r ∩ E).card := by
    exact_mod_cast hF.t1
  have h3 := size_Top hK h
  have h4 := h.c3.a
  have h10 : (0 : ℝ) ≤ (((Z ∪ X ∪ Y)ᶜ.card : ℕ) : ℝ) := Nat.cast_nonneg _
  have h11 : (0 : ℝ) ≤ ((Y \ Top (sT K n) r).card : ℝ) := Nat.cast_nonneg _
  have h5 : (n : ℝ) / 25 ≤ (E0 K r E ∩ Y).card := by linarith
  have h6 := reg_up ht h.reg (S := X) (T := E0 K r E ∩ Y)
    ((product_subset_product le_rfl inter_subset_right).trans h.cfg.hXY) (by linarith)
  have h7 := count_rows (F := (X1 K A X Y r E ×ˢ Y1 K A X Y r E).filter fun p =>
    ¬Cf (sT K n) r (E0 K r E) p.1) (X \ richUp (Rout A r) X (E0 K r E ∩ Y)) (fun _ => ∅)
    (b := 0) (fun x m hp hx => ?_) (fun _ _ => by simp) le_rfl h6.le
  · nlinarith
  · exfalso
    obtain ⟨hp1, hp2⟩ := mem_filter.1 hp
    have hxX : x ∈ X := (mem_filter.1 (mem_inter.1 (mem_product.1 hp1).1).1).1
    have hxr : x ∈ richUp (Rout A r) X (E0 K r E ∩ Y) := by
      by_contra k; exact hx (mem_sdiff.2 ⟨hxX, k⟩)
    have k1 : ((E0 K r E ∩ Y).card : ℝ) ≤ 4 * (nUp (Rout A r) x (E0 K r E ∩ Y)).card := by
      exact_mod_cast (mem_filter.1 hxr).2
    have k2 : ((nUp (Rout A r) x (E0 K r E ∩ Y)).card : ℝ) ≤ (Up r x ∩ E0 K r E).card :=
      card_mono_real fun z hz => by
        obtain ⟨z1, z2⟩ := mem_nUp.1 hz
        exact mem_inter.2 ⟨mem_Up.2 (Rout_r z2), (mem_inter.1 z1).1⟩
    exact hp2 (show sT K n < ((Up r x ∩ E0 K r E).card : ℝ) by linarith)

end
end QGCF
