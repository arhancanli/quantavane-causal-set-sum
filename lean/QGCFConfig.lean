import QGCFLayers

/-! # Block (c), second part: the configuration `Z, X, Y` (Lemma 8) -/

namespace QGCF
open Finset Filter
open scoped Classical
noncomputable section

variable {n : ℕ}

section
variable {K : ℕ} (hK : 1 ≤ K) (hn : 1 ≤ n) {σ : Equiv.Perm (Fin n)} {A L1 M L3 : Finset (Fin n)}
  {r : Rel n} (hL : Layers K σ A L1 M L3) (hr : IsOrd r) (hl : LinExt σ r)
  (hreg : Regular (be K * n) (cross σ A) (Rout A r))
include hK hn hL hr hl hreg

/-- (1), (1'), (2) of the proof of Lemma 8. -/
theorem layers_rich : ((L3 \ Top (sT K n) r).card : ℝ) ≤ be K * n ∧
    ((L1 \ Btm (sT K n) r).card : ℝ) ≤ be K * n ∧
    ((L1 ∩ Top (sT K n) r).card : ℝ) ≤ be K * n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ht : 0 < be K * n := mul_pos (be_pos hK) (by linarith)
  have hb : be K * n * 10 ^ 13 ≤ (n : ℝ) := by nlinarith [be_le hK]
  have h9 : sT K n = 18 * (be K * n) := by unfold sT ta; ring
  have hcM := hL.cM
  have hW := hL.rest
  have hM : 100 * (be K * n) ≤ (M.card : ℝ) := by linarith
  have r3 := reg_dn ht hreg hL.hM3 (by linarith)
  have r1 := reg_up ht hreg hL.h1M (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · refine (card_mono_real fun a ha => ?_).trans r3.le
    obtain ⟨a1, a2⟩ := mem_sdiff.1 ha
    refine mem_sdiff.2 ⟨a1, fun k => a2 (mem_Top.2 ?_)⟩
    have c1 : (M.card : ℝ) ≤ 4 * (nDn (Rout A r) a M).card := by
      exact_mod_cast (mem_filter.1 k).2
    have c2 : ((Up r a ∩ L3).card : ℝ) < be K * n := by
      rcases reg_empty ht hreg (S := nDn (Rout A r) a M) (T := Up r a ∩ L3)
        ((product_subset_product (filter_subset _ _) inter_subset_right).trans hL.hM3)
        (fun y hy a' ha' hR => Rout_V hR (Rout_r (mem_nDn.1 hy).2)
          (mem_Up.1 (mem_inter.1 ha').1)) with h | h
      · exfalso; linarith
      · exact h
    have c3 : Up r a ⊆ (Up r a ∩ L3) ∪ (L1 ∪ M ∪ L3)ᶜ := by
      intro w hw
      have hw' := hl _ _ (mem_Up.1 hw)
      by_cases hC : w ∈ L1 ∪ M ∪ L3
      · rcases mem_union.1 hC with hC | h3
        · rcases mem_union.1 hC with h1 | hm
          · exact absurd hw' (not_lt.2 (hL.h13 w h1 a a1).le)
          · exact absurd hw' (not_lt.2 (mem_cross.1 (hL.hM3 (mem_product.2 ⟨hm, a1⟩))).1.le)
        · exact mem_union_left _ (mem_inter.2 ⟨hw, h3⟩)
      · exact mem_union_right _ (mem_compl.2 hC)
    have c4 := card_le_add c3
    linarith
  · refine (card_mono_real fun a ha => ?_).trans r1.le
    obtain ⟨a1, a2⟩ := mem_sdiff.1 ha
    refine mem_sdiff.2 ⟨a1, fun k => a2 (mem_Btm.2 ?_)⟩
    have c1 : (M.card : ℝ) ≤ 4 * (nUp (Rout A r) a M).card := by
      exact_mod_cast (mem_filter.1 k).2
    have c2 : ((Dn r a ∩ L1).card : ℝ) < be K * n := by
      rcases reg_empty ht hreg (S := Dn r a ∩ L1) (T := nUp (Rout A r) a M)
        ((product_subset_product inter_subset_right (filter_subset _ _)).trans hL.h1M)
        (fun a' ha' y hy hR => Rout_V hR (mem_Dn.1 (mem_inter.1 ha').1)
          (Rout_r (mem_nUp.1 hy).2)) with h | h
      · exact h
      · exfalso; linarith
    have c3 : Dn r a ⊆ (Dn r a ∩ L1) ∪ (L1 ∪ M ∪ L3)ᶜ := by
      intro w hw
      have hw' := hl _ _ (mem_Dn.1 hw)
      by_cases hC : w ∈ L1 ∪ M ∪ L3
      · rcases mem_union.1 hC with hC | h3
        · rcases mem_union.1 hC with h1 | hm
          · exact mem_union_left _ (mem_inter.2 ⟨hw, h1⟩)
          · exact absurd hw' (not_lt.2 (mem_cross.1 (hL.h1M (mem_product.2 ⟨a1, hm⟩))).1.le)
        · exact absurd hw' (not_lt.2 (hL.h13 a a1 w h3).le)
      · exact mem_union_right _ (mem_compl.2 hC)
    have c4 := card_le_add c3
    linarith
  · refine (card_mono_real fun a ha => ?_).trans r1.le
    obtain ⟨a1, a2⟩ := mem_inter.1 ha
    refine mem_sdiff.2 ⟨a1, fun k => ?_⟩
    have c1 : (M.card : ℝ) ≤ 4 * (nUp (Rout A r) a M).card := by
      exact_mod_cast (mem_filter.1 k).2
    have c2 : ((nUp (Rout A r) a M).card : ℝ) ≤ (Up r a).card :=
      card_mono_real fun z hz => mem_Up.2 (Rout_r (mem_nUp.1 hz).2)
    have c3 := mem_Top.1 a2
    linarith

/-- Case I. -/
theorem config_I (hbt : (Btm (sT K n) r).card ≤ (Top (sT K n) r).card)
    (h3 : 72 * be K * n < L3.card) : Config σ A L1 M L3 ∧ C3 K r L1 M L3 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ht : 0 < be K * n := mul_pos (be_pos hK) (by linarith)
  have hb : be K * n * 10 ^ 13 ≤ (n : ℝ) := by nlinarith [be_le hK]
  have h9 : sT K n = 18 * (be K * n) := by unfold sT ta; ring
  obtain ⟨a1, a2, a3⟩ := layers_rich hK hn hL hr hl hreg
  have hcM := hL.cM
  have hW := hL.rest
  have h13 := hL.c13
  have b1 : ((M ∩ Top (sT K n) r).card : ℝ) ≤ be K * n := by
    refine (card_mono_real fun x hx => ?_).trans (reg_up ht hreg hL.hM3 (by linarith)).le
    obtain ⟨x1, x2⟩ := mem_inter.1 hx
    refine mem_sdiff.2 ⟨x1, fun k => ?_⟩
    have c1 : (L3.card : ℝ) ≤ 4 * (nUp (Rout A r) x L3).card := by
      exact_mod_cast (mem_filter.1 k).2
    have c2 : ((nUp (Rout A r) x L3).card : ℝ) ≤ (Up r x).card :=
      card_mono_real fun z hz => mem_Up.2 (Rout_r (mem_nUp.1 hz).2)
    have c3 := mem_Top.1 x2
    linarith
  have b2 : Top (sT K n) r \ L3 ⊆ (L1 ∩ Top (sT K n) r) ∪ ((M ∩ Top (sT K n) r) ∪
      (L1 ∪ M ∪ L3)ᶜ) := by
    intro v hv
    obtain ⟨v1, v2⟩ := mem_sdiff.1 hv
    by_cases h1 : v ∈ L1
    · exact mem_union_left _ (mem_inter.2 ⟨h1, v1⟩)
    · by_cases h2 : v ∈ M
      · exact mem_union_right _ (mem_union_left _ (mem_inter.2 ⟨h2, v1⟩))
      · refine mem_union_right _ (mem_union_right _ (mem_compl.2 ?_))
        rw [mem_union, mem_union]; tauto
  have b3 := card_le_add3 b2
  have b4 := card_split (Top (sT K n) r) L3
  have b5 : ((Top (sT K n) r ∩ L3).card : ℝ) ≤ L3.card := card_mono_real inter_subset_right
  have b6 := card_split L1 (Btm (sT K n) r)
  have b7 : ((L1 ∩ Btm (sT K n) r).card : ℝ) ≤ (Btm (sT K n) r).card :=
    card_mono_real inter_subset_right
  have b8 : ((Btm (sT K n) r).card : ℝ) ≤ (Top (sT K n) r).card := by exact_mod_cast hbt
  exact ⟨⟨hL.h1M, hL.hM3, hL.h13, by linarith, by linarith⟩, ⟨by linarith, b1⟩⟩

/-- Case II. -/
theorem config_II (hbt : (Btm (sT K n) r).card ≤ (Top (sT K n) r).card)
    (h3 : (L3.card : ℝ) ≤ 72 * be K * n) : Config σ A ∅ L1 M ∧ C3 K r ∅ L1 M := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ht : 0 < be K * n := mul_pos (be_pos hK) (by linarith)
  have hb : be K * n * 10 ^ 13 ≤ (n : ℝ) := by nlinarith [be_le hK]
  obtain ⟨a1, a2, a3⟩ := layers_rich hK hn hL hr hl hreg
  have hcM := hL.cM
  have hcM' := hL.cM'
  have hW := hL.rest
  have h13 := hL.c13
  have b2 : Top (sT K n) r \ M ⊆ (L1 ∩ Top (sT K n) r) ∪ (L3 ∪ (L1 ∪ M ∪ L3)ᶜ) := by
    intro v hv
    obtain ⟨v1, v2⟩ := mem_sdiff.1 hv
    by_cases h1 : v ∈ L1
    · exact mem_union_left _ (mem_inter.2 ⟨h1, v1⟩)
    · by_cases h2 : v ∈ L3
      · exact mem_union_right _ (mem_union_left _ h2)
      · refine mem_union_right _ (mem_union_right _ (mem_compl.2 ?_))
        rw [mem_union, mem_union]; tauto
  have b3 := card_le_add3 b2
  have b4 := card_split (Top (sT K n) r) M
  have b5 := card_split M (Top (sT K n) r)
  rw [inter_comm] at b5
  have b6 := card_split L1 (Btm (sT K n) r)
  have b7 : ((L1 ∩ Btm (sT K n) r).card : ℝ) ≤ (Btm (sT K n) r).card :=
    card_mono_real inter_subset_right
  have b8 : ((Btm (sT K n) r).card : ℝ) ≤ (Top (sT K n) r).card := by exact_mod_cast hbt
  have b9 : (∅ ∪ L1 ∪ M : Finset (Fin n))ᶜ ⊆ (L1 ∪ M ∪ L3)ᶜ ∪ L3 := by
    intro v hv
    have hv := mem_compl.1 hv
    rw [mem_union, mem_union] at hv
    by_cases h2 : v ∈ L3
    · exact mem_union_right _ h2
    · refine mem_union_left _ (mem_compl.2 ?_)
      rw [mem_union, mem_union]; tauto
  have b10 := card_le_add b9
  refine ⟨⟨by rw [empty_product]; exact empty_subset _, hL.h1M,
    fun z hz => absurd hz (notMem_empty z), by linarith, by linarith⟩, ⟨by linarith, a3⟩⟩
end

/-- (C4). -/
theorem config_C4 {K : ℕ} (hK : 1 ≤ K) (hn : 1 ≤ n) {σ : Equiv.Perm (Fin n)}
    {A Z X Y : Finset (Fin n)} {r : Rel n} (hr : IsOrd r) (hl : LinExt σ r)
    (hreg : Regular (be K * n) (cross σ A) (Rout A r)) (hc : Config σ A Z X Y)
    (h3 : C3 K r Z X Y) : C4 K r X := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ht : 0 < be K * n := mul_pos (be_pos hK) (by linarith)
  have hb : be K * n * 10 ^ 13 ≤ (n : ℝ) := by nlinarith [be_le hK]
  have h8 : om K * n = 400 * (be K * n) := by unfold om; ring
  have hX := hc.cX
  have hY := hc.cY
  have q1 := h3.a
  have q5 := h3.b
  have q2 : (0 : ℝ) ≤ (((Z ∪ X ∪ Y)ᶜ.card : ℕ) : ℝ) := Nat.cast_nonneg _
  have q3 : (0 : ℝ) ≤ ((Top (sT K n) r \ Y).card : ℝ) := Nat.cast_nonneg _
  have q4 : (0 : ℝ) ≤ ((Y \ Top (sT K n) r).card : ℝ) := Nat.cast_nonneg _
  refine ⟨?_, ?_⟩
  · have s1 : Bp K r \ X ⊆ (Z ∪ X ∪ Y)ᶜ ∪ ((Y \ Top (sT K n) r) ∪
        (Z \ richUp (Rout A r) Z X)) := by
      intro z hz
      obtain ⟨z1, z2⟩ := mem_sdiff.1 hz
      obtain ⟨z3, z4⟩ := mem_filter.1 z1
      by_cases hzY : z ∈ Y
      · exact mem_union_right _ (mem_union_left _ (mem_sdiff.2 ⟨hzY, mem_compl.1 z3⟩))
      · by_cases hzZ : z ∈ Z
        · refine mem_union_right _ (mem_union_right _ (mem_sdiff.2 ⟨hzZ, fun k => ?_⟩))
          have c1 : (X.card : ℝ) ≤ 4 * (nUp (Rout A r) z X).card := by
            exact_mod_cast (mem_filter.1 k).2
          have c2 : nUp (Rout A r) z X ⊆ (Up r z ∩ Low (sT K n) r) ∪ (X ∩ Top (sT K n) r) := by
            intro w hw
            obtain ⟨w1, w2⟩ := mem_nUp.1 hw
            by_cases hT : w ∈ Top (sT K n) r
            · exact mem_union_right _ (mem_inter.2 ⟨w1, hT⟩)
            · exact mem_union_left _ (mem_inter.2 ⟨mem_Up.2 (Rout_r w2), mem_compl.2 hT⟩)
          have c3 := card_le_add c2
          linarith
        · refine mem_union_left _ (mem_compl.2 ?_)
          rw [mem_union, mem_union]; tauto
    have s2 := card_le_add3 s1
    have s3 := reg_up ht hreg hc.hZX (by linarith)
    linarith
  · have s1 : X \ Bp K r ⊆ (X ∩ Top (sT K n) r) ∪ (X \ richUp (Rout A r) X Y) := by
      intro x hx
      obtain ⟨x1, x2⟩ := mem_sdiff.1 hx
      by_cases hT : x ∈ Top (sT K n) r
      · exact mem_union_left _ (mem_inter.2 ⟨x1, hT⟩)
      · refine mem_union_right _ (mem_sdiff.2 ⟨x1, fun k => x2 ?_⟩)
        refine mem_filter.2 ⟨mem_compl.2 hT, ?_⟩
        have c1 : (Y.card : ℝ) ≤ 4 * (nUp (Rout A r) x Y).card := by
          exact_mod_cast (mem_filter.1 k).2
        have c2 : ((Up r x ∩ X).card : ℝ) < be K * n := by
          rcases reg_empty ht hreg (S := Up r x ∩ X) (T := nUp (Rout A r) x Y)
            ((product_subset_product inter_subset_right (filter_subset _ _)).trans hc.hXY)
            (fun x' hx' y hy hR => Rout_V (mem_nUp.1 hy).2 (mem_Up.1 (mem_inter.1 hx').1)
              (Rout_r hR)) with h | h
          · exact h
          · exfalso; linarith
        have c3 : Up r x ∩ Low (sT K n) r ⊆ (Up r x ∩ X) ∪ ((Z ∪ X ∪ Y)ᶜ ∪
            (Y \ Top (sT K n) r)) := by
          intro w hw
          obtain ⟨w1, w2⟩ := mem_inter.1 hw
          by_cases hwX : w ∈ X
          · exact mem_union_left _ (mem_inter.2 ⟨w1, hwX⟩)
          · by_cases hwY : w ∈ Y
            · exact mem_union_right _ (mem_union_right _ (mem_sdiff.2 ⟨hwY, mem_compl.1 w2⟩))
            · have hwZ : w ∉ Z := fun k => absurd (hl _ _ (mem_Up.1 w1))
                (not_lt.2 (mem_cross.1 (hc.hZX (mem_product.2 ⟨k, x1⟩))).1.le)
              refine mem_union_right _ (mem_union_left _ (mem_compl.2 ?_))
              rw [mem_union, mem_union]; tauto
        have c4 := card_le_add3 c3
        linarith
    have s2 := card_le_add s1
    have s3 := reg_up ht hreg hc.hXY (by linarith)
    linarith

/-- **Lemmas 7 and 8.** `Z, X, Y` depend on `σ`, `A` only. -/
theorem exists_config {K : ℕ} (hK : 1 ≤ K) : ∀ᶠ n : ℕ in atTop,
    ∀ (σ : Equiv.Perm (Fin n)) (A : Finset (Fin n)), (1 / 2 - be K) * n ≤ A.card →
      (1 / 2 - be K) * n ≤ (Aᶜ).card → ∃ Z X Y : Finset (Fin n), ∀ r : Rel n, IsOrd r →
        LinExt σ r → Regular (be K * n) (cross σ A) (Rout A r) →
        (Btm (sT K n) r).card ≤ (Top (sT K n) r).card →
        Config σ A Z X Y ∧ C3 K r Z X Y ∧ C4 K r X := by
  filter_upwards [layers_of_no_four hK, eventually_ge_atTop 1] with n hL hn σ A h1 h2
  by_cases hex : ∃ r : Rel n, IsOrd r ∧ LinExt σ r ∧ Regular (be K * n) (cross σ A) (Rout A r)
  · obtain ⟨r0, o0, -, g0⟩ := hex
    obtain ⟨L1, M, L3, hl⟩ := hL σ A h1 h2
      fun _ _ _ _ a1 a2 a3 a4 a5 a6 a7 a8 => no_four hK hn o0 g0 a1 a2 a3 a4 a5 a6 a7 a8
    by_cases h : 72 * be K * n < (L3.card : ℝ)
    · refine ⟨L1, M, L3, fun r hr hs hreg hbt => ?_⟩
      obtain ⟨c1, c2⟩ := config_I hK hn hl hr hs hreg hbt h
      exact ⟨c1, c2, config_C4 hK hn hr hs hreg c1 c2⟩
    · refine ⟨∅, L1, M, fun r hr hs hreg hbt => ?_⟩
      obtain ⟨c1, c2⟩ := config_II hK hn hl hr hs hreg hbt (not_lt.1 h)
      exact ⟨c1, c2, config_C4 hK hn hr hs hreg c1 c2⟩
  · exact ⟨∅, ∅, ∅, fun r hr hs hreg _ => absurd ⟨r, hr, hs, hreg⟩ hex⟩

end
end QGCF
