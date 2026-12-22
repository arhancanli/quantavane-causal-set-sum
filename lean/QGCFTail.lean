import QGCausDefs
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Tail bounds: they replace Hoeffding's inequality and the entropy bound

`#{S ⊆ Ω : 4 |S ∩ W| ≤ |W|} ≤ 2 ^ (|Ω| - 3/16 |W|)`: weigh each `S` by `3 ^ (-|S ∩ W|)`.
Better than `e^{-N/8} = 2^{-0.1803 N}` of the text, so no constant gets worse. -/

namespace QGCF
open Finset
open scoped Classical
noncomputable section

variable {n : ℕ}

theorem sum_powerset_third {α : Type*} [DecidableEq α] (Ω W : Finset α) (hW : W ⊆ Ω) :
    ∑ S ∈ Ω.powerset, (1 / 3 : ℝ) ^ (S ∩ W).card = 2 ^ (Ω.card - W.card) * (4 / 3) ^ W.card := by
  have h1 : ∀ S : Finset α, (1 / 3 : ℝ) ^ (S ∩ W).card = ∏ i ∈ S, if i ∈ W then (1 / 3 : ℝ) else 1 := by
    intro S
    rw [prod_ite, prod_const_one, mul_one, prod_const, filter_mem_eq_inter]
  have h2 : ∀ i ∈ Ω, (1 + if i ∈ W then (1 / 3 : ℝ) else 1) = if i ∈ W then (4 / 3 : ℝ) else 2 := by
    intro i _; split_ifs <;> norm_num
  have h3 : Ω.filter (· ∈ W) = W := by
    rw [filter_mem_eq_inter]; exact inter_eq_right.2 hW
  have h4 : (Ω.filter fun i => i ∉ W).card = Ω.card - W.card := by
    rw [filter_notMem_eq_sdiff]; exact card_sdiff_of_subset hW
  rw [sum_congr rfl fun S _ => h1 S, ← prod_one_add, prod_congr rfl h2, prod_ite, prod_const,
    prod_const, h3, h4, mul_comm]

/-- Replaces Hoeffding's bound. -/
theorem tail_count {α : Type*} [DecidableEq α] (Ω W : Finset α) (hW : W ⊆ Ω) :
    ((Ω.powerset.filter fun S => 4 * (S ∩ W).card ≤ W.card).card : ℝ) ≤
      (2 : ℝ) ^ ((Ω.card : ℝ) - 3 / 16 * W.card) := by
  obtain ⟨q, hq0, hq1, hq4⟩ : ∃ q : ℝ, 0 < q ∧ q ≤ 1 ∧ q ^ 4 = 1 / 3 := by
    refine ⟨(1 / 3 : ℝ) ^ (1 / 4 : ℝ), by positivity,
      Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num), ?_⟩
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  obtain ⟨r, hr0, hr16, hr⟩ : ∃ r : ℝ, 0 < r ∧ r ^ 16 = 1 / 8 ∧ r = (2 : ℝ) ^ (-(3 / 16) : ℝ) := by
    refine ⟨(2 : ℝ) ^ (-(3 / 16) : ℝ), by positivity, ?_, rfl⟩
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show (-(3 / 16) : ℝ) * ((16 : ℕ) : ℝ) = -((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (by norm_num), Real.rpow_natCast]
    norm_num
  have h1 : ((Ω.powerset.filter fun S => 4 * (S ∩ W).card ≤ W.card).card : ℝ) * q ^ W.card ≤
      2 ^ (Ω.card - W.card) * (4 / 3) ^ W.card := by
    rw [← sum_powerset_third Ω W hW, ← nsmul_eq_mul, ← sum_const]
    refine (sum_le_sum fun S hS => ?_).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity)
    rw [← hq4, ← pow_mul]
    exact pow_le_pow_of_le_one hq0.le hq1 (mem_filter.1 hS).2
  have h2 : (4 / 3 : ℝ) ≤ 2 * r * q := by
    have h : (4 / 3 : ℝ) ^ 16 ≤ (2 * r * q) ^ 16 := by
      have e : (2 * r * q) ^ 16 = 2 ^ 16 * r ^ 16 * (q ^ 4) ^ 4 := by ring
      rw [e, hr16, hq4]; norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h
  have h3 : (4 / 3 : ℝ) ^ W.card ≤ (2 * r) ^ W.card * q ^ W.card := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by norm_num) h2 _
  have h4 := h1.trans (mul_le_mul_of_nonneg_left h3
    (by positivity : (0 : ℝ) ≤ 2 ^ (Ω.card - W.card)))
  rw [← mul_assoc] at h4
  have h5 := le_of_mul_le_mul_right h4 (by positivity)
  refine h5.trans (le_of_eq ?_)
  have hc := card_le_card hW
  have e : (2 : ℝ) ^ ((Ω.card : ℝ) - 3 / 16 * W.card) = 2 ^ Ω.card * r ^ W.card := by
    rw [sub_eq_add_neg, Real.rpow_add two_pos, Real.rpow_natCast, hr, ← Real.rpow_natCast
      ((2 : ℝ) ^ (-(3 / 16) : ℝ)), ← Real.rpow_mul (by norm_num)]
    congr 2; ring
  rw [e, mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hc]

/-- Number of sets `J` with `|J| ≤ n / D` (text: `2 ^ (H(1/D) n) ≤ 2 ^ (0.01 ζ n)`). Same weight trick
with `D ^ (-|J|)`, `D ≤ 2 ^ (26 K)`. -/
theorem small_sets {K : ℕ} (hK : 1 ≤ K) (n : ℕ) :
    ((univ.filter fun J : Finset (Fin n) => (J.card : ℝ) ≤ n / DD K).card : ℝ) ≤
      (2 : ℝ) ^ (1 / 100 * ze * n) := by
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hDe : DD K = 2 * 10 ^ 7 * K := rfl
  have hD : 0 < DD K := by rw [hDe]; positivity
  have hD1 : 1 ≤ DD K := by rw [hDe]; nlinarith
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (DD K)⁻¹ := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht]; positivity
  have ht1 : t ≤ 1 := by rw [ht]; exact inv_le_one_of_one_le₀ hD1
  -- weights
  have h1 : ((univ.filter fun J : Finset (Fin n) => (J.card : ℝ) ≤ n / DD K).card : ℝ) *
      t ^ ((n : ℝ) / DD K) ≤ (1 + t) ^ n := by
    have e1 : (1 + t) ^ n = ∑ J : Finset (Fin n), t ^ J.card := by
      have := prod_one_add (s := (univ : Finset (Fin n))) (f := fun _ => t)
      rw [prod_const, card_univ, Fintype.card_fin, powerset_univ] at this
      rw [this]
      exact sum_congr rfl fun J _ => by rw [prod_const]
    rw [e1, ← nsmul_eq_mul, ← sum_const]
    refine (sum_le_sum fun J hJ => ?_).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (mem_filter.1 hJ).2
  have h2 : (1 + t) ^ n ≤ (2 : ℝ) ^ (2 * (n : ℝ) / DD K) := by
    have a1 : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
    have a2 : Real.exp 1 ≤ (2 : ℝ) ^ (2 : ℝ) := by
      have := Real.exp_one_lt_three
      norm_num at this ⊢; linarith
    calc (1 + t) ^ n ≤ (Real.exp t) ^ n := pow_le_pow_left₀ (by linarith) a1 n
      _ = (Real.exp 1) ^ ((n : ℝ) / DD K) := by
          rw [← Real.exp_nat_mul, Real.exp_one_rpow, ht, div_eq_mul_inv]
      _ ≤ ((2 : ℝ) ^ (2 : ℝ)) ^ ((n : ℝ) / DD K) :=
          Real.rpow_le_rpow (Real.exp_pos 1).le a2 (by positivity)
      _ = _ := by rw [← Real.rpow_mul (by norm_num)]; congr 1; ring
  have h3 : DD K ≤ (2 : ℝ) ^ (26 * (K : ℝ)) := by
    have a1 : (K : ℝ) ≤ (2 : ℝ) ^ (K : ℝ) := by
      rw [Real.rpow_natCast]; exact_mod_cast Nat.lt_two_pow_self.le
    have a2 : (2 : ℝ) ^ (25 : ℝ) ≤ (2 : ℝ) ^ (25 * (K : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    have a3 : (2 : ℝ) * 10 ^ 7 ≤ (2 : ℝ) ^ (25 : ℝ) := by norm_num
    calc DD K = 2 * 10 ^ 7 * K := hDe
      _ ≤ (2 : ℝ) ^ (25 * (K : ℝ)) * (2 : ℝ) ^ (K : ℝ) :=
          mul_le_mul (a3.trans a2) a1 (by linarith) (by positivity)
      _ = _ := by rw [← Real.rpow_add two_pos]; congr 1; ring
  have h4 : 1 ≤ (2 : ℝ) ^ (26 * (K : ℝ) * (n / DD K)) * t ^ ((n : ℝ) / DD K) := by
    rw [Real.rpow_mul (by norm_num), ← Real.mul_rpow (by positivity) ht0.le]
    refine Real.one_le_rpow ?_ (by positivity)
    rw [ht]
    calc (1 : ℝ) = DD K * (DD K)⁻¹ := (mul_inv_cancel₀ hD.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_right h3 (by positivity)
  have h5 : (0 : ℝ) < t ^ ((n : ℝ) / DD K) := by positivity
  have h6 := (h1.trans h2).trans (le_mul_of_one_le_right (by positivity) h4)
  rw [← mul_assoc, ← Real.rpow_add two_pos] at h6
  refine (le_of_mul_le_mul_right h6 h5).trans
    (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
  have e : 2 * (n : ℝ) / DD K + 26 * (K : ℝ) * (n / DD K) = (2 + 26 * K) * (n / DD K) := by ring
  have e2 : (n : ℝ) / DD K * (2 * 10 ^ 7 * K) = n := by rw [← hDe]; field_simp
  have e3 : (0 : ℝ) ≤ n / DD K := by positivity
  have e4 : (n : ℝ) / DD K ≤ n / DD K * K := le_mul_of_one_le_right e3 hK'
  rw [e]
  unfold ze
  nlinarith

end
end QGCF
