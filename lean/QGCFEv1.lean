import QGCFTools
import QGCFTail
import QGCFAsymp

/-! # Block (e): event `ℬ₁` (`R` not regular) -/

namespace QGCF
open Finset Filter
open scoped Classical
noncomputable section

variable {n : ℕ}

theorem bad1_count {K : ℕ} (hK : 1 ≤ K) : ∀ᶠ n : ℕ in atTop, ∀ C : Rel n,
    ((C.powerset.filter fun R => ¬Regular (be K * n) C R).card : ℝ) ≤ evB K C := by
  have hb := be_pos hK
  have ha : 0 < (3 / 16 - 1 / 10) * be K ^ 2 := by positivity
  filter_upwards [ev_quad _ 3 ha] with n hn C
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (2 : ℝ) ^ ((C.card : ℝ) - 3 / 16 * (be K * n) ^ 2) := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  have h1 := union_bound (univ : Finset (Finset (Fin n) × Finset (Fin n))) C.powerset
    (fun q R => (q.1 ×ˢ q.2 ⊆ C ∧ be K * n ≤ q.1.card ∧ be K * n ≤ q.2.card) ∧
      4 * (R ∩ q.1 ×ˢ q.2).card ≤ (q.1 ×ˢ q.2).card) M (fun q _ => by
    by_cases hq : q.1 ×ˢ q.2 ⊆ C ∧ be K * n ≤ q.1.card ∧ be K * n ≤ q.2.card
    · refine (card_mono_real fun R hR => ?_).trans ((tail_count C (q.1 ×ˢ q.2) hq.1).trans ?_)
      · exact mem_filter.2 ⟨(mem_filter.1 hR).1, (mem_filter.1 hR).2.2⟩
      · rw [hM]
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        rw [card_product]
        push_cast
        have := mul_le_mul hq.2.1 hq.2.2 (by positivity) (Nat.cast_nonneg _)
        linarith
    · rw [filter_eq_empty_iff.2 fun E _ h => hq h.1, card_empty, Nat.cast_zero]
      exact hM0)
  refine le_trans (card_mono_real fun R hR => ?_) (h1.trans ?_)
  · obtain ⟨hR1, hR2⟩ := mem_filter.1 hR
    refine mem_filter.2 ⟨hR1, ?_⟩
    unfold Regular at hR2
    simp only [not_forall, not_le] at hR2
    obtain ⟨S, T, a1, a2, a3, a4⟩ := hR2
    exact ⟨(S, T), mem_univ _, ⟨a1, a2, a3⟩, by rw [card_product]; exact a4.le⟩
  · rw [card_univ, Fintype.card_prod, Fintype.card_finset, Fintype.card_fin, hM]
    push_cast
    unfold evB de
    rw [← Real.rpow_natCast, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    nlinarith

end
end QGCF
