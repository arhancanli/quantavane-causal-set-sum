import QGCausDefs
import QGCausCube
import Mathlib.Order.Fin.Basic

/-! # Section 2: the cube bound, from the other lane (`../lean/QGCausSwitch.lean`, `../lean/QGCausCube.lean`):
`QGCaus.orders_bound`, `QGCaus.cube_bound_rev`, `QGCaus.switch_set` -/

namespace QGCF
open Finset Filter
open scoped Classical symmDiff
noncomputable section

variable {n : ℕ}

/-- A split rule given as a function of the order becomes a function of the triple. -/
def mkRule (s : ℝ) (E1 E2 : Rel n → Finset (Fin n)) (h1 : ∀ r, E1 r ⊆ Low s r)
    (h2 : ∀ r, E2 r ⊆ Top s r) : QGCaus.SplitRule (Fin n) where
  E1 t a b := if h : ∃ r : Rel n, Top s r = t ∧ res t r = a ∧ res tᶜ r = b then E1 h.choose else ∅
  E2 t a b := if h : ∃ r : Rel n, Top s r = t ∧ res t r = a ∧ res tᶜ r = b then E2 h.choose else ∅
  E1_low t a b := by
    split_ifs with h
    · refine (h1 _).trans (le_of_eq ?_)
      unfold Low; rw [h.choose_spec.1]
    · exact empty_subset _
  E2_top t a b := by
    split_ifs with h
    · exact (h2 _).trans (le_of_eq h.choose_spec.1)
    · exact empty_subset _

/-- All definitions agree with those of the other lane. -/
theorem bridge {K : ℕ} (s : ℝ) (E1 E2 : Rel n → Finset (Fin n))
    (h1 : ∀ r, E1 r ⊆ Low s r) (h2 : ∀ r, E2 r ⊆ Top s r)
    (hinv : ∀ r r' : Rel n, Top s r = Top s r' → res (Top s r) r = res (Top s r) r' →
      res (Low s r) r = res (Low s r) r' → E1 r = E1 r' ∧ E2 r = E2 r') (c : ℕ → ℝ) (cinf : ℝ) :
    (∀ r : Rel n, QGCaus.topS s r = Top s r) ∧ (∀ r : Rel n, QGCaus.btmS s r = Btm s r) ∧
    QGCaus.orders (Fin n) = orders n ∧
    (∀ r : Rel n, QGCaus.act K c cinf r = act K c cinf r) ∧
    ∀ r : Rel n, QGCaus.tset (mkRule s E1 E2 h1 h2) s K r = Tset K s r (E1 r) (E2 r) := by
  have hT : ∀ r : Rel n, QGCaus.topS s r = Top s r := fun r => by
    ext v; rw [QGCaus.mem_topS, mem_Top]; rfl
  have hB : ∀ r : Rel n, QGCaus.btmS s r = Btm s r := fun r => by
    ext v; rw [QGCaus.mem_btmS, mem_Btm]; rfl
  have hR : ∀ (t : Finset (Fin n)) (r : Rel n), QGCaus.restr r t = res t r := fun t r => by
    ext p; rw [QGCaus.mem_restr, res, mem_filter]
  have hO : QGCaus.orders (Fin n) = orders n := by
    ext r; rw [QGCaus.mem_orders, mem_orders]; rfl
  have hA : ∀ r : Rel n, QGCaus.act K c cinf r = act K c cinf r := fun r => rfl
  have he : ∀ r : Rel n, (mkRule s E1 E2 h1 h2).e1 s r = E1 r ∧
      (mkRule s E1 E2 h1 h2).e2 s r = E2 r := by
    intro r
    have hex : ∃ r' : Rel n, Top s r' = Top s r ∧ res (Top s r) r' = res (Top s r) r ∧
        res (Top s r)ᶜ r' = res (Top s r)ᶜ r := ⟨r, rfl, rfl, rfl⟩
    obtain ⟨a1, a2, a3⟩ := hex.choose_spec
    have a4 := hinv r hex.choose a1.symm a2.symm a3.symm
    unfold QGCaus.SplitRule.e1 QGCaus.SplitRule.e2
    rw [hT, hR, hR]
    unfold mkRule
    simp only [dif_pos hex]
    exact ⟨a4.1.symm, a4.2.symm⟩
  have hS : ∀ r : Rel n, QGCaus.tset (mkRule s E1 E2 h1 h2) s K r = Tset K s r (E1 r) (E2 r) := by
    rintro r
    ext ⟨x, m⟩
    rw [QGCaus.mem_tset]
    unfold Tset QGCaus.SplitRule.e0
    rw [(he r).1, (he r).2, mem_filter, mem_product]
    rfl
  exact ⟨hT, hB, hO, hA, hS⟩

/-- **Proposition 3** for all labelled orders and any split rule. -/
theorem cube_bound {K : ℕ} (hK : 1 ≤ K) (s : ℝ) (E1 E2 : Rel n → Finset (Fin n))
    (h1 : ∀ r, E1 r ⊆ Low s r) (h2 : ∀ r, E2 r ⊆ Top s r)
    (hinv : ∀ r r' : Rel n, Top s r = Top s r' → res (Top s r) r = res (Top s r) r' →
      res (Low s r) r = res (Low s r) r' → E1 r = E1 r' ∧ E2 r = E2 r')
    (c : ℕ → ℝ) (cinf b : ℝ) :
    ‖∑ r ∈ orders n, Complex.exp (Complex.I * b * act K c cinf r)‖ ≤
      2 * ∑ r ∈ (orders n).filter (fun r => (Btm s r).card ≤ (Top s r).card),
        |Real.cos (b * c 0 / 2)| ^ (Tset K s r (E1 r) (E2 r)).card := by
  obtain ⟨hT, hB, hO, hA, hS⟩ := bridge (K := K) s E1 E2 h1 h2 hinv c cinf
  have h := QGCaus.orders_bound (mkRule s E1 E2 h1 h2) s (Nat.lt_of_lt_of_le Nat.zero_lt_one hK)
    c cinf b
  rw [hO] at h
  simp only [hA, hT, hB, hS] at h
  exact h

/-- Reversal combined with an order-reversing relabelling keeps natural labellings. -/
theorem rev_nats {σ : Fin n ≃ Fin n} (hσ : ∀ a b, σ.symm b < σ.symm a → a < b) {P : Rel n}
    (hP : P ∈ nats n) : QGCaus.rev σ P ∈ nats n := by
  obtain ⟨h1, h2⟩ := mem_filter.1 hP
  exact mem_filter.2 ⟨mem_orders.2 (QGCaus.isOrd_rev σ (mem_orders.1 h1)), fun a b h =>
    hσ a b (h2 _ _ (QGCaus.mem_rev.1 h))⟩

/-- **Proposition 3** for naturally labelled orders: only pairs `x < m` (as integers) are switched. -/
theorem cube_bound_nat {K : ℕ} (hK : 1 ≤ K) (s : ℝ) (E1 E2 : Rel n → Finset (Fin n))
    (h1 : ∀ r, E1 r ⊆ Low s r) (h2 : ∀ r, E2 r ⊆ Top s r)
    (hinv : ∀ r r' : Rel n, Top s r = Top s r' → res (Top s r) r = res (Top s r) r' →
      res (Low s r) r = res (Low s r) r' → E1 r = E1 r' ∧ E2 r = E2 r')
    (c : ℕ → ℝ) (cinf b : ℝ) :
    ‖∑ r ∈ nats n, Complex.exp (Complex.I * b * act K c cinf r)‖ ≤
      2 * ∑ r ∈ (nats n).filter (fun r => (Btm s r).card ≤ (Top s r).card),
        |Real.cos (b * c 0 / 2)| ^
          ((Tset K s r (E1 r) (E2 r)).filter fun p => p.1 < p.2).card := by
  have hK0 : 0 < K := Nat.lt_of_lt_of_le Nat.zero_lt_one hK
  obtain ⟨hT, hB, -, hA, hS⟩ := bridge (K := K) s E1 E2 h1 h2 hinv c cinf
  have hcl : ∀ P ∈ nats n, ∀ F ⊆ QGCaus.tset (mkRule s E1 E2 h1 h2) s K P ∩
      (univ.filter fun p : Fin n × Fin n => p.1 < p.2), P ∆ F ∈ nats n := by
    intro P hP F hF
    obtain ⟨k1, k2⟩ := mem_filter.1 hP
    refine mem_filter.2 ⟨mem_orders.2 (QGCaus.switch_set (mkRule s E1 E2 h1 h2) s hK0
      (fun _ => 0) 0 (mem_orders.1 k1) (hF.trans inter_subset_left)).1, fun a b hab => ?_⟩
    rcases mem_symmDiff.1 hab with h | h
    · exact k2 a b h.1
    · exact (mem_filter.1 (mem_inter.1 (hF h.1)).2).2
  have h := QGCaus.cube_bound_rev (mkRule s E1 E2 h1 h2) s hK0 c cinf b
    (univ.filter fun p : Fin n × Fin n => p.1 < p.2) (nats n)
    (fun P hP => mem_orders.1 (mem_filter.1 hP).1) hcl Fin.revPerm
    (fun P hP => rev_nats (fun a b h => by simpa using h) hP)
    fun P hP => rev_nats (fun a b h => by simpa using h) hP
  simp only [hA, hT, hB, hS] at h
  have e : ∀ T : Rel n, (T ∩ univ.filter fun p : Fin n × Fin n => p.1 < p.2) =
      T.filter fun p => p.1 < p.2 := fun T => by
    ext p; simp only [mem_inter, mem_filter, mem_univ, true_and]
  simp only [e] at h
  exact h

end
end QGCF
