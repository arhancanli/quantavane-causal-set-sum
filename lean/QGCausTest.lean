import QGCausCube
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Sanity check on four points: `T` is not always empty, and the bound is strict -/

namespace QGCaus
open Finset Complex

/-- A rule: `E1 = {x}` if `x` is in `Low`, `E2 = {m}` if `m` is in `Top`. -/
def pairRule {V : Type*} [Fintype V] [DecidableEq V] (x m : V) : SplitRule V where
  E1 t _ _ := {x} \ t
  E2 t _ _ := {m} ∩ t
  E1_low _ _ _ _ h := mem_compl.2 (mem_sdiff.1 h).2
  E2_top _ _ _ := inter_subset_right

/-- The two crossed links `0 < 3`, `1 < 2`. -/
def r4 : Finset (Fin 4 × Fin 4) := {(0, 3), (1, 2)}

theorem isOrd_r4 : IsOrd r4 := by unfold IsOrd; decide

/-- `(0, 2)` is switchable in `r4`, for `s = 0` and every `K`. -/
theorem mem_tset_r4 (K : ℕ) : ((0 : Fin 4), (2 : Fin 4)) ∈ tset (pairRule 0 2) 0 K r4 := by
  have u0 : (Up r4 0).card = 1 := by decide
  have u2 : (Up r4 2).card = 0 := by decide
  have h0 : (0 : Fin 4) ∉ topS 0 r4 := by rw [mem_topS, u0]; norm_num
  have h2 : (2 : Fin 4) ∈ topS 0 r4 := by rw [mem_topS, u2]; norm_num
  have hx : (0 : Fin 4) ∈ (pairRule 0 2).e1 0 r4 := mem_sdiff.2 ⟨mem_singleton_self 0, h0⟩
  have hm : (2 : Fin 4) ∈ (pairRule 0 2).e2 0 r4 := mem_inter.2 ⟨mem_singleton_self 2, h2⟩
  have he0 : ∀ y : Fin 4, y ≠ 0 → y ≠ 2 → y ∈ (pairRule 0 2).e0 0 r4 := fun y a b =>
    mem_e0.2 ⟨fun h => a (mem_singleton.1 (mem_sdiff.1 h).1),
      fun h => b (mem_singleton.1 (mem_inter.1 h).1)⟩
  have n1 : ∀ u : Fin 4, (u, (0 : Fin 4)) ∉ r4 := by decide
  have n2 : ∀ v : Fin 4, ((2 : Fin 4), v) ∉ r4 := by decide
  have n3 : ∀ y : Fin 4, ¬(((0 : Fin 4), y) ∈ r4 ∧ (y, (2 : Fin 4)) ∈ r4) := by decide
  have n4 : (1 : Fin 4) ∈ Dn r4 2 := by decide
  have n5 : (3 : Fin 4) ∈ Up r4 0 := by decide
  refine mem_tset.2 ⟨⟨hx, hm⟩, fun u hu => absurd hu (n1 u), fun v hv => absurd hv (n2 v), n3,
    ?_, ?_⟩
  · exact Nat.cast_pos.2 (card_pos.2 ⟨1, mem_inter.2 ⟨n4, he0 1 (by decide) (by decide)⟩⟩)
  · exact Nat.cast_pos.2 (card_pos.2 ⟨3, mem_inter.2 ⟨n5, he0 3 (by decide) (by decide)⟩⟩)

theorem abs_cos_lt_one {t : ℝ} (h : ∀ k : ℤ, t ≠ 2 * Real.pi * k) : |Real.cos (t / 2)| < 1 := by
  have h1 : Real.sin (t / 2) ≠ 0 := fun hs => by
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 hs
    exact h k (by linarith)
  have h2 := Real.sin_sq_add_cos_sq (t / 2)
  have h3 : 0 < Real.sin (t / 2) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 h1).symm
  exact (sq_lt_one_iff_abs_lt_one _).1 (by linarith)

/-- On four points the sum is strictly smaller than the number of orders, for every action whose link
phase `b c_0` is not a multiple of `2π`. -/
theorem fin4_strict {K : ℕ} (hK : 0 < K) (c : ℕ → ℝ) (ci b : ℝ)
    (h : ∀ k : ℤ, b * c 0 ≠ 2 * Real.pi * k) :
    ‖∑ P ∈ orders (Fin 4), cexp (I * b * act K c ci P)‖ < ((orders (Fin 4)).card : ℝ) := by
  refine (orders_bound_one (pairRule 0 2) 0 hK c ci b).trans_lt ?_
  have h1 := abs_cos_lt_one h
  rw [card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
  refine sum_lt_sum (fun P _ => pow_le_one₀ (abs_nonneg _) h1.le) ⟨r4, mem_orders.2 isOrd_r4, ?_⟩
  exact pow_lt_one₀ (abs_nonneg _) h1 (card_ne_zero.2 ⟨_, mem_tset_r4 K⟩)

end QGCaus
#print axioms QGCaus.mem_tset_r4
#print axioms QGCaus.fin4_strict
