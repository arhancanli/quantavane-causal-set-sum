import QGCFTools

/-! # Block (f), Step 1: layers are almost antichains; sizes of `X₁`, `Y₁` -/

namespace QGCF
open Finset Filter
open scoped Classical
noncomputable section

variable {n : ℕ}

variable {K : ℕ} (hK : 1 ≤ K) (hn : 1 ≤ n) {σ : Equiv.Perm (Fin n)} {A Z X Y : Finset (Fin n)}
  {r : Rel n} {E : Finset (Fin n)} (h : Nice K σ A Z X Y r)

include hK h in
theorem size_Bp : (n : ℝ) / 5 - om K * n ≤ (Bp K r).card := by
  have h1 := card_split X (Bp K r)
  have h2 : ((X ∩ Bp K r).card : ℝ) ≤ (Bp K r).card := by
    exact_mod_cast card_le_card inter_subset_right
  linarith [h.c4.b, h.cfg.cX]

include hK h in
theorem size_Top : (n : ℝ) / 5 - om K * n ≤ (Top (sT K n) r).card := by
  have h1 := card_split Y (Top (sT K n) r)
  have h2 : ((Y ∩ Top (sT K n) r).card : ℝ) ≤ (Top (sT K n) r).card := by
    exact_mod_cast card_le_card inter_subset_right
  have h3 := h.c3.a
  have h4 : (0 : ℝ) ≤ be K * n := mul_nonneg (be_pos hK).le (Nat.cast_nonneg n)
  have h5 : om K * n = 400 * (be K * n) := by unfold om; ring
  have h6 : (0 : ℝ) ≤ (((Z ∪ X ∪ Y)ᶜ.card : ℕ) : ℝ) := Nat.cast_nonneg _
  have h7 : (0 : ℝ) ≤ ((Top (sT K n) r \ Y).card : ℝ) := Nat.cast_nonneg _
  linarith [h.cfg.cY]

include hK hn h in
/-- The poor elements: fewer than `β n` in each of `X`, `Y`, `Z`. -/
theorem poor : ((X \ richUp (Rout A r) X Y).card : ℝ) ≤ be K * n ∧
    ((Y \ richDn (Rout A r) X Y).card : ℝ) ≤ be K * n ∧
    ((Z \ richUp (Rout A r) Z X).card : ℝ) ≤ be K * n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ht : 0 < be K * n := mul_pos (be_pos hK) (by linarith)
  have hb : be K * n ≤ (n : ℝ) / 5 := by nlinarith [be_le hK]
  exact ⟨(reg_up ht h.reg h.cfg.hXY (by linarith [h.cfg.cY])).le,
    (reg_dn ht h.reg h.cfg.hXY (by linarith [h.cfg.cX])).le,
    (reg_up ht h.reg h.cfg.hZX (by linarith [h.cfg.cX])).le⟩

include hK h in
/-- `|Y \ Y°| ≤ 2 β n`, from the failure of `ℬ₂`. -/
theorem step1_Y : ((Y \ Ao r Y (richDn (Rout A r) X Y)).card : ℝ) ≤ 2 * be K * n := by
  have key : ∀ m p, ((p, m) ∈ r ∨ (m, p) ∈ r) →
      Disjoint (nDn (Rout A r) m X) (nDn (Rout A r) p X) := by
    intro m p hc
    rw [disjoint_left]
    intro x h1 h2
    have a1 := (mem_nDn.1 h1).2
    have a2 := (mem_nDn.1 h2).2
    rcases hc with hc | hc
    · exact Rout_V a1 (Rout_r a2) hc
    · exact Rout_V a2 (Rout_r a1) hc
  have hlo : ((Y.filter fun m => ∃ p ∈ richDn (Rout A r) X Y, (p, m) ∈ r).card : ℝ) ≤ be K * n := by
    by_contra hc
    have ex : ∀ m, ∃ p, m ∈ (Y.filter fun m => ∃ p ∈ richDn (Rout A r) X Y, (p, m) ∈ r) →
        p ∈ richDn (Rout A r) X Y ∧ (p, m) ∈ r := fun m => by
      by_cases hm : m ∈ (Y.filter fun m => ∃ p ∈ richDn (Rout A r) X Y, (p, m) ∈ r)
      · obtain ⟨p, h1, h2⟩ := (mem_filter.1 hm).2
        exact ⟨p, fun _ => ⟨h1, h2⟩⟩
      · exact ⟨m, fun h => absurd h hm⟩
    choose p hp using ex
    exact h.nb (Or.inl ⟨_, filter_subset _ _, (not_le.1 hc).le, p,
      Or.inl fun m hm => h.lin _ _ (hp m hm).2, fun m hm =>
        ⟨(mem_filter.1 (hp m hm).1).1, (mem_filter.1 (hp m hm).1).2,
          key m _ (Or.inl (hp m hm).2)⟩⟩)
  have hhi : ((Y.filter fun m => ∃ p ∈ richDn (Rout A r) X Y, (m, p) ∈ r).card : ℝ) ≤ be K * n := by
    by_contra hc
    have ex : ∀ m, ∃ p, m ∈ (Y.filter fun m => ∃ p ∈ richDn (Rout A r) X Y, (m, p) ∈ r) →
        p ∈ richDn (Rout A r) X Y ∧ (m, p) ∈ r := fun m => by
      by_cases hm : m ∈ (Y.filter fun m => ∃ p ∈ richDn (Rout A r) X Y, (m, p) ∈ r)
      · obtain ⟨p, h1, h2⟩ := (mem_filter.1 hm).2
        exact ⟨p, fun _ => ⟨h1, h2⟩⟩
      · exact ⟨m, fun h => absurd h hm⟩
    choose p hp using ex
    exact h.nb (Or.inl ⟨_, filter_subset _ _, (not_le.1 hc).le, p,
      Or.inr fun m hm => h.lin _ _ (hp m hm).2, fun m hm =>
        ⟨(mem_filter.1 (hp m hm).1).1, (mem_filter.1 (hp m hm).1).2,
          key m _ (Or.inr (hp m hm).2)⟩⟩)
  have hsub : Y \ Ao r Y (richDn (Rout A r) X Y) ⊆
      (Y.filter fun m => ∃ p ∈ richDn (Rout A r) X Y, (p, m) ∈ r) ∪
      (Y.filter fun m => ∃ p ∈ richDn (Rout A r) X Y, (m, p) ∈ r) := by
    intro m hm
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hm
    by_contra hc
    rw [mem_union, not_or] at hc
    exact h2 (mem_filter.2 ⟨h1, fun p hp => ⟨fun k => hc.1 (mem_filter.2 ⟨h1, p, hp, k⟩),
      fun k => hc.2 (mem_filter.2 ⟨h1, p, hp, k⟩)⟩⟩)
  linarith [card_le_add hsub]

include hK h in
/-- `|X \ X°| ≤ 2 β n`, from the failure of `ℬ₂'`. -/
theorem step1_X : ((X \ Ao r X (richUp (Rout A r) X Y)).card : ℝ) ≤ 2 * be K * n := by
  have key : ∀ m p, ((p, m) ∈ r ∨ (m, p) ∈ r) →
      Disjoint (nUp (Rout A r) m Y) (nUp (Rout A r) p Y) := by
    intro m p hc
    rw [disjoint_left]
    intro x h1 h2
    have a1 := (mem_nUp.1 h1).2
    have a2 := (mem_nUp.1 h2).2
    rcases hc with hc | hc
    · exact Rout_V a2 hc (Rout_r a1)
    · exact Rout_V a1 hc (Rout_r a2)
  have hlo : ((X.filter fun m => ∃ p ∈ richUp (Rout A r) X Y, (p, m) ∈ r).card : ℝ) ≤ be K * n := by
    by_contra hc
    have ex : ∀ m, ∃ p, m ∈ (X.filter fun m => ∃ p ∈ richUp (Rout A r) X Y, (p, m) ∈ r) →
        p ∈ richUp (Rout A r) X Y ∧ (p, m) ∈ r := fun m => by
      by_cases hm : m ∈ (X.filter fun m => ∃ p ∈ richUp (Rout A r) X Y, (p, m) ∈ r)
      · obtain ⟨p, h1, h2⟩ := (mem_filter.1 hm).2
        exact ⟨p, fun _ => ⟨h1, h2⟩⟩
      · exact ⟨m, fun h => absurd h hm⟩
    choose p hp using ex
    exact h.nb (Or.inr (Or.inl ⟨_, filter_subset _ _, (not_le.1 hc).le, p,
      Or.inl fun m hm => h.lin _ _ (hp m hm).2, fun m hm =>
        ⟨(mem_filter.1 (hp m hm).1).1, (mem_filter.1 (hp m hm).1).2,
          key m _ (Or.inl (hp m hm).2)⟩⟩))
  have hhi : ((X.filter fun m => ∃ p ∈ richUp (Rout A r) X Y, (m, p) ∈ r).card : ℝ) ≤ be K * n := by
    by_contra hc
    have ex : ∀ m, ∃ p, m ∈ (X.filter fun m => ∃ p ∈ richUp (Rout A r) X Y, (m, p) ∈ r) →
        p ∈ richUp (Rout A r) X Y ∧ (m, p) ∈ r := fun m => by
      by_cases hm : m ∈ (X.filter fun m => ∃ p ∈ richUp (Rout A r) X Y, (m, p) ∈ r)
      · obtain ⟨p, h1, h2⟩ := (mem_filter.1 hm).2
        exact ⟨p, fun _ => ⟨h1, h2⟩⟩
      · exact ⟨m, fun h => absurd h hm⟩
    choose p hp using ex
    exact h.nb (Or.inr (Or.inl ⟨_, filter_subset _ _, (not_le.1 hc).le, p,
      Or.inr fun m hm => h.lin _ _ (hp m hm).2, fun m hm =>
        ⟨(mem_filter.1 (hp m hm).1).1, (mem_filter.1 (hp m hm).1).2,
          key m _ (Or.inr (hp m hm).2)⟩⟩))
  have hsub : X \ Ao r X (richUp (Rout A r) X Y) ⊆
      (X.filter fun m => ∃ p ∈ richUp (Rout A r) X Y, (p, m) ∈ r) ∪
      (X.filter fun m => ∃ p ∈ richUp (Rout A r) X Y, (m, p) ∈ r) := by
    intro m hm
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hm
    by_contra hc
    rw [mem_union, not_or] at hc
    exact h2 (mem_filter.2 ⟨h1, fun p hp => ⟨fun k => hc.1 (mem_filter.2 ⟨h1, p, hp, k⟩),
      fun k => hc.2 (mem_filter.2 ⟨h1, p, hp, k⟩)⟩⟩)
  linarith [card_le_add hsub]

include hK h in
theorem step1_cX (hF : Fair K r E) : (n : ℝ) / 20 - 13 / 10 * om K * n ≤ (X1 K A X Y r E).card := by
  have h1 := size_Bp hK h
  have h2 : ((Bp K r).card : ℝ) ≤ 4 * (Bp K r \ E).card := by exact_mod_cast hF.b2
  have h3 : Bp K r \ E ⊆ X1 K A X Y r E ∪ ((Bp K r \ X) ∪
      (X \ Ao r X (richUp (Rout A r) X Y))) := by
    intro x hx
    by_cases hX : x ∈ X
    · by_cases ho : x ∈ Ao r X (richUp (Rout A r) X Y)
      · exact mem_union_left _ (mem_inter.2 ⟨ho, hx⟩)
      · exact mem_union_right _ (mem_union_right _ (mem_sdiff.2 ⟨hX, ho⟩))
    · exact mem_union_right _ (mem_union_left _ (mem_sdiff.2 ⟨(mem_sdiff.1 hx).1, hX⟩))
  have h4 := card_le_add3 h3
  have h5 := h.c4.a
  have h6 := step1_X hK h
  have h7 : (0 : ℝ) ≤ be K * n := mul_nonneg (be_pos hK).le (Nat.cast_nonneg n)
  have h8 : om K * n = 400 * (be K * n) := by unfold om; ring
  linarith

include hK h in
theorem step1_cY (hF : Fair K r E) : (n : ℝ) / 20 - 13 / 10 * om K * n ≤ (Y1 K A X Y r E).card := by
  have h1 := size_Top hK h
  have h2 : ((Top (sT K n) r).card : ℝ) ≤ 4 * (Top (sT K n) r \ E).card := by
    exact_mod_cast hF.t2
  have h3 : Top (sT K n) r \ E ⊆ Y1 K A X Y r E ∪ ((Top (sT K n) r \ Y) ∪
      (Y \ Ao r Y (richDn (Rout A r) X Y))) := by
    intro x hx
    by_cases hX : x ∈ Y
    · by_cases ho : x ∈ Ao r Y (richDn (Rout A r) X Y)
      · exact mem_union_left _ (mem_inter.2 ⟨ho, hx⟩)
      · exact mem_union_right _ (mem_union_right _ (mem_sdiff.2 ⟨hX, ho⟩))
    · exact mem_union_right _ (mem_union_left _ (mem_sdiff.2 ⟨(mem_sdiff.1 hx).1, hX⟩))
  have h4 := card_le_add3 h3
  have h5 := h.c3.a
  have h6 := step1_Y hK h
  have h7 : (0 : ℝ) ≤ be K * n := mul_nonneg (be_pos hK).le (Nat.cast_nonneg n)
  have h8 : om K * n = 400 * (be K * n) := by unfold om; ring
  have h9 : (0 : ℝ) ≤ (((Z ∪ X ∪ Y)ᶜ.card : ℕ) : ℝ) := Nat.cast_nonneg _
  have h10 : (0 : ℝ) ≤ ((Y \ Top (sT K n) r).card : ℝ) := Nat.cast_nonneg _
  linarith

end
end QGCF
