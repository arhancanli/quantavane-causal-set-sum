import QGCausCube
import Mathlib.Order.Fin.Basic

/-! # The bound for naturally labelled orders -/

namespace QGCaus
open Finset Complex
open scoped symmDiff

/-- Naturally labelled orders on `{0, …, n-1}`: `x < y` in the order implies `x < y` as integers. -/
noncomputable def natOrders (n : ℕ) : Finset (Finset (Fin n × Fin n)) :=
  (orders (Fin n)).filter fun r => ∀ p ∈ r, p.1 < p.2

theorem rev_nat {n : ℕ} {σ : Fin n ≃ Fin n} (hσ : ∀ a b, σ.symm b < σ.symm a → a < b)
    {P : Finset (Fin n × Fin n)} (hP : P ∈ natOrders n) : rev σ P ∈ natOrders n := by
  obtain ⟨h1, h2⟩ := mem_filter.1 hP
  refine mem_filter.2 ⟨mem_orders.2 (isOrd_rev σ (mem_orders.1 h1)), ?_⟩
  rintro ⟨a, b⟩ h
  exact hσ a b (h2 _ (mem_rev.1 h))

/-- **Naturally labelled orders**: `A = {x < y as integers}`, `ρ` = reversal with `x ↦ n-1-x`. -/
theorem natOrders_bound {n : ℕ} (Q : SplitRule (Fin n)) (s : ℝ) {K : ℕ} (hK : 0 < K) (c : ℕ → ℝ)
    (ci b : ℝ) :
    ‖∑ P ∈ natOrders n, cexp (I * b * act K c ci P)‖ ≤
      2 * ∑ P ∈ (natOrders n).filter (fun P => (btmS s P).card ≤ (topS s P).card),
        |Real.cos (b * c 0 / 2)| ^
          (tset Q s K P ∩ univ.filter fun p : Fin n × Fin n => p.1 < p.2).card := by
  refine cube_bound_rev Q s hK c ci b _ (natOrders n)
    (fun P hP => mem_orders.1 (mem_filter.1 hP).1) (fun P hP F hF => ?_) Fin.revPerm
    (fun P hP => rev_nat (σ := Fin.revPerm) (fun a b h => by simpa using h) hP)
    fun P hP => rev_nat (σ := Fin.revPerm.symm) (fun a b h => by simpa using h) hP
  obtain ⟨h1, h2⟩ := mem_filter.1 hP
  refine mem_filter.2 ⟨orders_closed Q s hK P h1 F (hF.trans inter_subset_left), fun p hp => ?_⟩
  rcases mem_symmDiff.1 hp with h | h
  · exact h2 p h.1
  · exact (mem_filter.1 (mem_inter.1 (hF h.1)).2).2

end QGCaus
#print axioms QGCaus.natOrders_bound
