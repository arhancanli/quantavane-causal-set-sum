import QGCFUnl
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # The second statement of Theorem 1: if `b c₀` is not a multiple of `2π`, the path sum is at most
`2 ^ (-c n²)` times the number of orders, `c = min {10⁻³⁰ / K², 10⁻³ log₂ (1 / |cos (b c₀ / 2)|)}` -/

namespace QGCF
open Finset Filter
open scoped Classical
noncomputable section

/-- The constant `c` of Theorem 1 (`θ = |cos (b c₀ / 2)|`; the second term is `+∞` if `θ = 0`). -/
def ccoef (K : ℕ) (θ : ℝ) : ℝ :=
  if θ = 0 then 1 / 10 ^ 30 / (K : ℝ) ^ 2
  else min (1 / 10 ^ 30 / (K : ℝ) ^ 2) (1 / 1000 * Real.logb 2 (1 / θ))

theorem ccoef_pos {K : ℕ} (hK : 1 ≤ K) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) : 0 < ccoef K θ := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  unfold ccoef
  split_ifs with h
  · positivity
  · have h2 : 0 < θ := lt_of_le_of_ne h0 (Ne.symm h)
    have h3 : 0 < Real.logb 2 (1 / θ) := Real.logb_pos one_lt_two ((one_lt_div h2).2 h1)
    exact lt_min (by positivity) (by positivity)

theorem small_coef {K : ℕ} (hK : 1 ≤ K) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) :
    ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ (-(9 / 10 ^ 30) * (n : ℝ) ^ 2 / (K : ℝ) ^ 2) +
      2 * θ ^ ((n : ℝ) ^ 2 / 800) ≤ (2 : ℝ) ^ (-(ccoef K θ) * (n : ℝ) ^ 2) := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 1 / 10 ^ 30 / (K : ℝ) ^ 2 := ⟨_, rfl⟩
  have hq0 : 0 < q := by rw [hq]; positivity
  have e1 : ∀ n : ℕ, -(9 / 10 ^ 30) * (n : ℝ) ^ 2 / (K : ℝ) ^ 2 = -(9 * (q * (n : ℝ) ^ 2)) := by
    intro n; rw [hq]; ring
  by_cases hθ : θ = 0
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    unfold ccoef
    rw [if_pos hθ, ← hq, e1, hθ, Real.zero_rpow (by positivity), mul_zero, add_zero]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    have : 0 ≤ q * (n : ℝ) ^ 2 := by positivity
    linarith
  · have h2 : 0 < θ := lt_of_le_of_ne h0 (Ne.symm hθ)
    obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.logb 2 (1 / θ) := ⟨_, rfl⟩
    have hL0 : 0 < L := by rw [hL]; exact Real.logb_pos one_lt_two ((one_lt_div h2).2 h1)
    have hθL : θ = (2 : ℝ) ^ (-L) := by
      rw [Real.rpow_neg (by norm_num), hL, Real.rpow_logb two_pos (by norm_num) (by positivity),
        one_div, inv_inv]
    have hc : ccoef K θ = min q (1 / 1000 * L) := by
      unfold ccoef; rw [if_neg hθ, ← hq, ← hL]
    have hc1 : ccoef K θ ≤ q := by rw [hc]; exact min_le_left _ _
    have hc2 : ccoef K θ ≤ 1 / 1000 * L := by rw [hc]; exact min_le_right _ _
    filter_upwards [ev_quad (8 * q) 1 (by positivity), ev_quad (L / 4000) 2 (by positivity)]
      with n h3 h4
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hs : (0 : ℝ) ≤ (n : ℝ) ^ 2 := sq_nonneg _
    have m1 := mul_le_mul_of_nonneg_right hc1 hs
    have m2 := mul_le_mul_of_nonneg_right hc2 hs
    have t1 : (2 : ℝ) ^ (-(9 / 10 ^ 30) * (n : ℝ) ^ 2 / (K : ℝ) ^ 2) ≤
        (2 : ℝ) ^ (-(ccoef K θ) * (n : ℝ) ^ 2 - 1) := by
      rw [e1]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    have t2 : 2 * θ ^ ((n : ℝ) ^ 2 / 800) ≤ (2 : ℝ) ^ (-(ccoef K θ) * (n : ℝ) ^ 2 - 1) := by
      have e2 : 2 * θ ^ ((n : ℝ) ^ 2 / 800) = (2 : ℝ) ^ (1 + -L * ((n : ℝ) ^ 2 / 800)) := by
        rw [Real.rpow_add two_pos, Real.rpow_one, Real.rpow_mul (by norm_num), ← hθL]
      rw [e2]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    have t3 : (2 : ℝ) ^ (-(ccoef K θ) * (n : ℝ) ^ 2 - 1) * 2 =
        (2 : ℝ) ^ (-(ccoef K θ) * (n : ℝ) ^ 2) := by
      rw [Real.rpow_sub two_pos, Real.rpow_one, div_mul_cancel₀ _ (by norm_num)]
    linarith

theorem abs_cos_lt {t : ℝ} (h : ∀ k : ℤ, t ≠ 2 * Real.pi * k) : |Real.cos (t / 2)| < 1 := by
  have h1 : Real.sin (t / 2) ≠ 0 := fun hs => by
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 hs
    exact h k (by linarith)
  have h2 := Real.sin_sq_add_cos_sq (t / 2)
  have h3 : 0 < Real.sin (t / 2) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 h1).symm
  exact (sq_lt_one_iff_abs_lt_one _).1 (by linarith)

/-- **Theorem 1, second statement**, for the three ensembles. `β₀ = b c₀` is fixed; the bound holds for
all large `n`, uniformly in the other coefficients. -/
theorem path_sum_small (hC : ContainerThm) {K : ℕ} (hK : 1 ≤ K) {β₀ : ℝ}
    (hβ : ∀ k : ℤ, β₀ ≠ 2 * Real.pi * k) : 0 < ccoef K |Real.cos (β₀ / 2)| ∧
    ∃ n0 : ℕ, ∀ n ≥ n0, ∀ (b cinf : ℝ) (c : ℕ → ℝ), b * c 0 = β₀ →
      ‖∑ r ∈ orders n, Complex.exp (Complex.I * b * act K c cinf r)‖ ≤
        (2 : ℝ) ^ (-(ccoef K |Real.cos (β₀ / 2)|) * (n : ℝ) ^ 2) * ((orders n).card : ℝ) ∧
      ‖∑ r ∈ nats n, Complex.exp (Complex.I * b * act K c cinf r)‖ ≤
        (2 : ℝ) ^ (-(ccoef K |Real.cos (β₀ / 2)|) * (n : ℝ) ^ 2) * ((nats n).card : ℝ) ∧
      ∀ rep : Finset (Rel n) → Rel n, (∀ q ∈ unl n, rep q ∈ q) →
        ‖∑ q ∈ unl n, Complex.exp (Complex.I * b * act K c cinf (rep q))‖ ≤
          (2 : ℝ) ^ (-(ccoef K |Real.cos (β₀ / 2)|) * (n : ℝ) ^ 2) * ((unl n).card : ℝ) := by
  have h1 := abs_cos_lt hβ
  refine ⟨ccoef_pos hK (abs_nonneg _) h1, ?_⟩
  obtain ⟨n1, hn1⟩ := path_sum_le hC hK
  obtain ⟨n2, hn2⟩ := path_sum_unl_le hC hK
  obtain ⟨n3, hn3⟩ := eventually_atTop.1 (small_coef hK (abs_nonneg _) h1)
  refine ⟨max n1 (max n2 n3), fun n hn b cinf c hb => ?_⟩
  have k1 := hn1 n (le_trans (le_max_left _ _) hn) b cinf c
  have k2 := hn2 n (le_trans ((le_max_left _ _).trans (le_max_right _ _)) hn) b cinf c
  have k3 := hn3 n (le_trans ((le_max_right _ _).trans (le_max_right _ _)) hn)
  rw [hb] at k1 k2
  exact ⟨k1.1.trans (mul_le_mul_of_nonneg_right k3 (Nat.cast_nonneg _)),
    k1.2.trans (mul_le_mul_of_nonneg_right k3 (Nat.cast_nonneg _)),
    fun rep hrep => (k2 rep hrep).trans (mul_le_mul_of_nonneg_right k3 (Nat.cast_nonneg _))⟩

end
end QGCF
#print axioms QGCF.path_sum_small
