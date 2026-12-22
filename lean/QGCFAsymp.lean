import QGCausDefs
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The asymptotic estimates: `2 ^ O(n)`, `n ^ n` and `n ^ (C n ^ (3/2))` are `2 ^ o(n²)` -/

namespace QGCF
open Filter

theorem ev_ge (c : ℝ) : ∀ᶠ n : ℕ in atTop, c ≤ (n : ℝ) :=
  tendsto_natCast_atTop_atTop.eventually_ge_atTop c

theorem ev_quad (a b : ℝ) (ha : 0 < a) : ∀ᶠ n : ℕ in atTop, b * (n : ℝ) + b ≤ a * (n : ℝ) ^ 2 := by
  filter_upwards [ev_ge (2 * |b| / a), eventually_ge_atTop 1] with n h1 h2
  have h3 : (1 : ℝ) ≤ n := by exact_mod_cast h2
  rw [div_le_iff₀ ha] at h1
  have h4 := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ n)
  have h5 := mul_le_mul_of_nonneg_right (le_abs_self b) (by linarith : (0 : ℝ) ≤ n)
  have h6 := mul_le_mul_of_nonneg_left h3 (abs_nonneg b)
  nlinarith [le_abs_self b]

theorem asymp (C a : ℝ) (hC : 0 ≤ C) (ha : 0 < a) : ∀ᶠ n : ℕ in atTop,
    (2 : ℝ) ^ (10 * (n : ℝ) + 10) * (n : ℝ) ^ n * (n : ℝ) ^ (C * (n : ℝ) ^ (3 / 2 : ℝ)) ≤
      (2 : ℝ) ^ (a * (n : ℝ) ^ 2) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = a * Real.log 2 / (2 * (C + 1)) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  have h1 := (isLittleO_log_rpow_atTop (r := 1 / 2) (by norm_num)).bound hη0
  have h2 := tendsto_natCast_atTop_atTop (R := ℝ) |>.eventually h1
  filter_upwards [h2, ev_quad (a / 2) 10 (by positivity), eventually_ge_atTop 1] with n h3 h4 h5
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast h5
  have hn0 : (0 : ℝ) < n := by linarith
  have hL0 : 0 ≤ Real.log n := Real.log_nonneg hn
  rw [Real.norm_of_nonneg hL0, Real.norm_of_nonneg (by positivity)] at h3
  -- both sides as exponentials
  have e1 : (n : ℝ) ^ n = Real.exp (Real.log n * n) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hn0]
  rw [e1, Real.rpow_def_of_pos two_pos, Real.rpow_def_of_pos hn0, Real.rpow_def_of_pos two_pos,
    ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  -- powers of `n`
  have p1 : (n : ℝ) ^ (1 / 2 : ℝ) ≤ n := by
    calc (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
      _ = n := Real.rpow_one _
  have p2 : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) ^ 2 := by
    rw [← Real.rpow_add hn0, ← Real.rpow_natCast]; norm_num
  have p3 : (0 : ℝ) ≤ (n : ℝ) ^ (3 / 2 : ℝ) := by positivity
  have t1 : Real.log n * n ≤ η * (n : ℝ) ^ 2 := by
    have := mul_le_mul_of_nonneg_right h3 hn0.le
    have := mul_le_mul_of_nonneg_left p1 (mul_pos hη0 hn0).le
    nlinarith
  have t2 : Real.log n * (C * (n : ℝ) ^ (3 / 2 : ℝ)) ≤ C * (η * (n : ℝ) ^ 2) := by
    have := mul_le_mul_of_nonneg_right h3 (mul_nonneg hC p3)
    calc _ ≤ η * (n : ℝ) ^ (1 / 2 : ℝ) * (C * (n : ℝ) ^ (3 / 2 : ℝ)) := this
      _ = C * (η * ((n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ))) := by ring
      _ = _ := by rw [p2]
  have t3 : (C + 1) * η = a * Real.log 2 / 2 := by
    rw [hη]; field_simp
  have t4 := mul_le_mul_of_nonneg_left h4 hl2.le
  have t5 : (C + 1) * η * (n : ℝ) ^ 2 = a * Real.log 2 / 2 * (n : ℝ) ^ 2 := by rw [t3]
  nlinarith

end QGCF
