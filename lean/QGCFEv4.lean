import QGCFTools
import QGCFTail
import QGCFRows
import QGCFAsymp

/-! # Block (e): events `ℬ₄`, `ℬ₅` for fixed families `S` -/

namespace QGCF
open Finset Filter
open scoped Classical
noncomputable section

variable {n : ℕ}

/-- One row: the probability of the property (b4). -/
theorem pb4_count {K : ℕ} (hK : 1 ≤ K) (X E : Finset (Fin n)) (hE : E ⊆ X)
    (S : Fin n → Finset (Fin n)) :
    ((X.powerset.filter fun Nm => Pb4 K E S Nm).card : ℝ) ≤
      2 ^ X.card * (2 : ℝ) ^ (-(1 / 80) * (ze * n)) := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hz : (0 : ℝ) ≤ ze * n := mul_nonneg (by unfold ze; norm_num) hn0
  have hDp := DD_pos hK
  have hKD : (K : ℝ) * n / DD K ≤ 1 / 32 * (ze * n) := by
    have hK' : (0 : ℝ) < K := by exact_mod_cast hK
    have : (K : ℝ) * n / DD K = n / (2 * 10 ^ 7) := by unfold DD; field_simp
    rw [this]; unfold ze; rw [div_le_iff₀ (by norm_num)]; linarith
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (2 : ℝ) ^ ((X.card : ℝ) - 3 / 128 * (ze * n)) := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  have h1 := union_bound (univ.filter fun J : Finset (Fin n) => (J.card : ℝ) ≤ n / DD K)
    X.powerset (fun J Nm => ze * n / 8 ≤ (E ∩ J.biUnion S).card ∧
      ((Nm ∩ (E ∩ J.biUnion S)).card : ℝ) ≤ K * n / DD K) M (fun J _ => by
    by_cases hq : ze * n / 8 ≤ (E ∩ J.biUnion S).card
    · refine (card_mono_real fun R hR => ?_).trans ((tail_count X (E ∩ J.biUnion S)
        (inter_subset_left.trans hE)).trans ?_)
      · obtain ⟨h1, -, h2⟩ := mem_filter.1 hR
        refine mem_filter.2 ⟨h1, ?_⟩
        have : (4 : ℝ) * ((R ∩ (E ∩ J.biUnion S)).card : ℝ) ≤ (E ∩ J.biUnion S).card := by
          linarith
        exact_mod_cast this
      · rw [hM]
        exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    · rw [filter_eq_empty_iff.2 fun E _ h => hq h.1, card_empty, Nat.cast_zero]
      exact hM0)
  refine le_trans (card_mono_real fun R hR => ?_)
    (h1.trans ((mul_le_mul_of_nonneg_right (small_sets hK n) hM0).trans ?_))
  · obtain ⟨hR1, J, hJ, h2, h3⟩ := mem_filter.1 hR
    exact mem_filter.2 ⟨hR1, J, mem_filter.2 ⟨mem_univ _, hJ⟩, h2, h3⟩
  · rw [hM, ← Real.rpow_natCast, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)

/-- Arithmetic common to `ℬ₄` and `ℬ₅`. -/
theorem ev4_arith {K : ℕ} (hK : 1 ≤ K) : ∀ᶠ n : ℕ in atTop, ∀ (a b c : ℕ),
    be K * n ≤ (c : ℝ) →
      (2 : ℝ) ^ (a * b) * ((2 : ℝ) ^ (-(1 / 80) * (ze * n))) ^ c ≤
        (2 : ℝ) ^ (((a * b : ℕ) : ℝ) - 2 * de K * (n : ℝ) ^ 2 - 3 - 2 * n) := by
  have hb := be_pos hK
  have hb1 := be_le hK
  have ha : 0 < 1 / 80 * ze * be K - 2 * de K := by
    unfold ze de; norm_num at hb1; nlinarith
  filter_upwards [ev_quad _ 3 ha] with n hn a b c hc
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hz : (0 : ℝ) ≤ ze * n := mul_nonneg (by unfold ze; norm_num) hn0
  rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 80) * (ze * n))), ← Real.rpow_mul (by norm_num),
    ← Real.rpow_natCast, ← Real.rpow_add two_pos]
  refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
  have h1 := mul_le_mul_of_nonneg_left hc hz
  nlinarith

theorem bad4_fixed {K : ℕ} (hK : 1 ≤ K) : ∀ᶠ n : ℕ in atTop,
    ∀ (X Y : Finset (Fin n)) (S : Fin n → Finset (Fin n)),
      (((X ×ˢ Y).powerset.filter (Bad4 K X Y S)).card : ℝ) ≤ evB K (X ×ˢ Y) := by
  filter_upwards [ev4_arith hK] with n har X Y S
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (2 : ℝ) ^ (((X.card * Y.card : ℕ) : ℝ) -
    2 * de K * (n : ℝ) ^ 2 - 3 - 2 * n) := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  have h1 := union_bound (univ : Finset (Finset (Fin n) × Finset (Fin n))) (X ×ˢ Y).powerset
    (fun q R => (q.1 ⊆ X ∧ q.2 ⊆ Y ∧ be K * n ≤ q.2.card) ∧
      ∀ m ∈ q.2, Pb4 K q.1 S (nDn R m X)) M (fun q _ => by
    by_cases hq : q.1 ⊆ X ∧ q.2 ⊆ Y ∧ be K * n ≤ q.2.card
    · refine (rows_chain' X Y q.2 hq.2.1 (fun v => v.val)
        (fun a _ b _ e => Fin.ext e) (fun _ _ Nm => Pb4 K q.1 S Nm)
        ((2 : ℝ) ^ (-(1 / 80) * (ze * n))) (by positivity)
        (fun _ _ _ => pb4_count hK X q.1 hq.1 S) _ fun R hR =>
          ⟨mem_powerset.1 (mem_filter.1 hR).1, (mem_filter.1 hR).2.2⟩).trans ?_
      rw [hM]; exact har _ _ _ hq.2.2
    · rw [filter_eq_empty_iff.2 fun E _ h => hq h.1, card_empty, Nat.cast_zero]
      exact hM0)
  refine le_trans (card_mono_real fun R hR => ?_) (h1.trans (le_of_eq ?_))
  · obtain ⟨hR1, E, hE, Ys, hYs, hc, hm⟩ := mem_filter.1 hR
    exact mem_filter.2 ⟨hR1, (E, Ys), mem_univ _, ⟨hE, hYs, hc⟩, hm⟩
  · rw [card_univ, Fintype.card_prod, Fintype.card_finset, Fintype.card_fin, hM]
    push_cast
    unfold evB
    rw [← Real.rpow_natCast, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos, card_product]
    congr 1; push_cast; ring

theorem bad5_fixed {K : ℕ} (hK : 1 ≤ K) : ∀ᶠ n : ℕ in atTop,
    ∀ (X Y : Finset (Fin n)) (S : Fin n → Finset (Fin n)),
      (((X ×ˢ Y).powerset.filter (Bad5 K X Y S)).card : ℝ) ≤ evB K (X ×ˢ Y) := by
  filter_upwards [ev4_arith hK] with n har X Y S
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (2 : ℝ) ^ (((X.card * Y.card : ℕ) : ℝ) -
    2 * de K * (n : ℝ) ^ 2 - 3 - 2 * n) := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  have h1 := union_bound (univ : Finset (Finset (Fin n) × Finset (Fin n))) (X ×ˢ Y).powerset
    (fun q R => (q.1 ⊆ Y ∧ q.2 ⊆ X ∧ be K * n ≤ q.2.card) ∧
      ∀ x ∈ q.2, Pb4 K q.1 S (nUp R x Y)) M (fun q _ => by
    by_cases hq : q.1 ⊆ Y ∧ q.2 ⊆ X ∧ be K * n ≤ q.2.card
    · refine (cols_chain' X Y q.2 hq.2.1 (fun v => v.val)
        (fun a _ b _ e => Fin.ext e) (fun _ _ Nm => Pb4 K q.1 S Nm)
        ((2 : ℝ) ^ (-(1 / 80) * (ze * n))) (by positivity)
        (fun _ _ _ => pb4_count hK Y q.1 hq.1 S) _ fun R hR =>
          ⟨mem_powerset.1 (mem_filter.1 hR).1, (mem_filter.1 hR).2.2⟩).trans ?_
      rw [hM]; exact har _ _ _ hq.2.2
    · rw [filter_eq_empty_iff.2 fun E _ h => hq h.1, card_empty, Nat.cast_zero]
      exact hM0)
  refine le_trans (card_mono_real fun R hR => ?_) (h1.trans (le_of_eq ?_))
  · obtain ⟨hR1, E, hE, Ys, hYs, hc, hm⟩ := mem_filter.1 hR
    exact mem_filter.2 ⟨hR1, (E, Ys), mem_univ _, ⟨hE, hYs, hc⟩, hm⟩
  · rw [card_univ, Fintype.card_prod, Fintype.card_finset, Fintype.card_fin, hM]
    push_cast
    unfold evB
    rw [← Real.rpow_natCast, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos, card_product]
    congr 1; push_cast; ring

end
end QGCF
