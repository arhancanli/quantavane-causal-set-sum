import QGCFTools
import QGCFAsymp

/-! # Block (e): event `ℬ₃` (an empty union of few rectangles) -/

namespace QGCF
open Finset Filter
open scoped Classical
noncomputable section

variable {n : ℕ}

theorem bad3_count {K : ℕ} (hK : 1 ≤ K) : ∀ᶠ n : ℕ in atTop,
    ∀ (C : Rel n) (X Y : Finset (Fin n)), X ×ˢ Y ⊆ C → Disjoint X Y →
      ((C.powerset.filter (Bad3 K X Y)).card : ℝ) ≤ evB K C := by
  have hb := be_pos hK
  have hb1 := be_le hK
  have ha : 0 < om K - 2 * de K := by
    unfold om de; norm_num at hb1; nlinarith
  filter_upwards [ev_quad _ 3 ha] with n hn C X Y hXY hd
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (2 : ℝ) ^ ((C.card : ℝ) - 2 * om K * (n : ℝ) ^ 2) := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  -- the union of rectangles coded by `G ⊆ V × univ`
  let Q : Finset (Fin n) → Rel n → Rel n := fun V G =>
    V.biUnion fun y => (X.filter fun x => (y, x) ∈ G) ×ˢ (Y.filter fun z => (y, z) ∈ G)
  have hQ : ∀ V G, Q V G ⊆ C := by
    intro V G p hp
    obtain ⟨y, -, h2⟩ := mem_biUnion.1 hp
    exact hXY (product_subset_product (filter_subset _ _) (filter_subset _ _) h2)
  have h1 := union_bound (univ.filter fun V : Finset (Fin n) => (V.card : ℝ) ≤ om K * n)
    C.powerset (fun V R => ∃ G ∈ (V ×ˢ (univ : Finset (Fin n))).powerset,
      2 * om K * (n : ℝ) ^ 2 ≤ (Q V G).card ∧ Disjoint R (Q V G))
    ((2 : ℝ) ^ (om K * (n : ℝ) ^ 2) * M) (fun V hV => by
      refine (union_bound _ _ _ M fun G _ => ?_).trans (mul_le_mul_of_nonneg_right ?_ hM0)
      · by_cases hq : 2 * om K * (n : ℝ) ^ 2 ≤ (Q V G).card
        · refine (card_mono_real fun R hR => ?_).trans ((miss_count C (Q V G) (hQ V G)).trans ?_)
          · exact mem_filter.2 ⟨(mem_filter.1 hR).1, (mem_filter.1 hR).2.2⟩
          · rw [hM]
            exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
        · rw [filter_eq_empty_iff.2 fun E _ h => hq h.1, card_empty, Nat.cast_zero]
          exact hM0
      · rw [card_powerset, card_product, card_univ, Fintype.card_fin]
        push_cast
        rw [← Real.rpow_natCast]
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        push_cast
        have := mul_le_mul_of_nonneg_right (mem_filter.1 hV).2 hn0
        linarith)
  refine le_trans (card_mono_real fun R hR => ?_) (h1.trans ?_)
  · obtain ⟨hR1, V, hV, S, T, hST, hc, hdis⟩ := mem_filter.1 hR
    obtain ⟨G, hG⟩ : ∃ G : Rel n, G = (V ×ˢ (univ : Finset (Fin n))).filter
      fun p => p.2 ∈ S p.1 ∨ p.2 ∈ T p.1 := ⟨_, rfl⟩
    have hQe : Q V G = V.biUnion fun y => S y ×ˢ T y := by
      refine biUnion_congr rfl fun y hy => ?_
      obtain ⟨s1, s2⟩ := hST y hy
      congr 1
      · ext x
        rw [mem_filter, hG, mem_filter, mem_product]
        constructor
        · rintro ⟨x1, -, x2 | x2⟩
          · exact x2
          · exact absurd (s2 x2) (disjoint_left.1 hd x1)
        · exact fun x1 => ⟨s1 x1, ⟨hy, mem_univ _⟩, Or.inl x1⟩
      · ext x
        rw [mem_filter, hG, mem_filter, mem_product]
        constructor
        · rintro ⟨x1, -, x2 | x2⟩
          · exact absurd x1 (disjoint_left.1 hd (s1 x2))
          · exact x2
        · exact fun x1 => ⟨s2 x1, ⟨hy, mem_univ _⟩, Or.inr x1⟩
    refine mem_filter.2 ⟨hR1, V, mem_filter.2 ⟨mem_univ _, hV⟩, G, ?_, ?_⟩
    · rw [hG]; exact mem_powerset.2 (filter_subset _ _)
    · rw [hQe]; exact ⟨hc, hdis⟩
  · have h2 : ((univ.filter fun V : Finset (Fin n) => (V.card : ℝ) ≤ om K * n).card : ℝ) ≤
        (2 : ℝ) ^ (n : ℝ) := by
      refine (card_mono_real (filter_subset _ _)).trans ?_
      rw [card_univ, Fintype.card_finset, Fintype.card_fin, Real.rpow_natCast]
      push_cast; exact le_rfl
    refine (mul_le_mul_of_nonneg_right h2 (by positivity)).trans ?_
    rw [hM]
    unfold evB
    rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    nlinarith

end
end QGCF
