import QGCausDefs
import Mathlib.Algebra.Order.Chebyshev

/-! # Block (a): stability with few triangles (Lemma 5)

Simpler than the text: `x` is chosen uniformly, so Cauchy--Schwarz replaces Hölder. All counts are of
ordered pairs (`2 m`) and ordered triples (at most `27 q`, enough because `ε` is free). -/

namespace QGCF
open Finset
open scoped Classical
noncomputable section

variable {n : ℕ}

/-- Ordered adjacent pairs; the number is twice the number of edges. -/
def adjP (G : SimpleGraph (Fin n)) : Rel n := univ.filter fun p => G.Adj p.1 p.2

/-- Ordered triangles are at most 27 per 3-clique. -/
theorem card_triples_le (G : SimpleGraph (Fin n)) :
    ((univ : Finset (Fin n × Fin n × Fin n)).filter fun t =>
      G.Adj t.1 t.2.1 ∧ G.Adj t.1 t.2.2 ∧ G.Adj t.2.1 t.2.2).card ≤ 27 * (G.cliqueSet 3).ncard := by
  obtain ⟨F, hF⟩ : ∃ F : Finset (Fin n × Fin n × Fin n), F = univ.filter fun t =>
    G.Adj t.1 t.2.1 ∧ G.Adj t.1 t.2.2 ∧ G.Adj t.2.1 t.2.2 := ⟨_, rfl⟩
  rw [← hF]
  have hcl : ∀ s ∈ F.image (fun t => ({t.1, t.2.1, t.2.2} : Finset (Fin n))),
      G.IsNClique 3 s := by
    intro s hs
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hs
    rw [hF] at ht
    obtain ⟨-, h1, h2, h3⟩ := mem_filter.1 ht
    exact SimpleGraph.is3Clique_iff.2 ⟨_, _, _, h1, h2, h3, rfl⟩
  have h1 := card_le_mul_card_image (f := fun t : Fin n × Fin n × Fin n =>
    ({t.1, t.2.1, t.2.2} : Finset (Fin n))) F 27 fun s hs => by
      have h3 : s.card = 3 := (hcl s hs).card_eq
      have h4 : (F.filter fun t => ({t.1, t.2.1, t.2.2} : Finset (Fin n)) = s) ⊆
          s ×ˢ (s ×ˢ s) := by
        intro t ht
        have h5 := (mem_filter.1 ht).2
        rw [mem_product, mem_product, ← h5]
        simp
      refine (card_le_card h4).trans ?_
      rw [card_product, card_product, h3]
  refine h1.trans (Nat.mul_le_mul_left _ ?_)
  rw [← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard (fun s hs => (SimpleGraph.mem_cliqueSet_iff).2 (hcl s (mem_coe.1 hs)))
    (Set.toFinite _)

/-- **Lemma 5.** Ordered pairs inside a part: at most `n²/2 - 2m + 54 q / n`. -/
theorem stability (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) : ∃ A : Finset (Fin n),
    (((adjP G).filter fun p => (p.1 ∈ A ↔ p.2 ∈ A)).card : ℝ) ≤
      (n : ℝ) ^ 2 / 2 - (adjP G).card + 54 * ((G.cliqueSet 3).ncard : ℝ) / n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨f, hf⟩ : ∃ f : Fin n → Fin n → ℝ, f = fun u v => if G.Adj u v then 1 else 0 := ⟨_, rfl⟩
  have hsym : ∀ u v, f u v = f v u := by
    intro u v; rw [hf]; simp only [G.adj_comm]
  obtain ⟨d, hd⟩ : ∃ d : Fin n → ℝ, d = fun u => ∑ v, f u v := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = ((G.cliqueSet 3).ncard : ℝ) := ⟨_, rfl⟩
  -- the three counts
  have hM : ((adjP G).card : ℝ) = ∑ u, d u := by
    rw [adjP, card_filter]
    push_cast
    rw [Fintype.sum_prod_type, hd, hf]
  have hT : ∑ x, ∑ u, ∑ v, f u v * f x u * f x v ≤ 27 * q := by
    have h1 := card_triples_le G
    have h2 : (((univ : Finset (Fin n × Fin n × Fin n)).filter fun t =>
        G.Adj t.1 t.2.1 ∧ G.Adj t.1 t.2.2 ∧ G.Adj t.2.1 t.2.2).card : ℝ) =
        ∑ x, ∑ u, ∑ v, f u v * f x u * f x v := by
      rw [card_filter]
      push_cast
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun x _ => ?_
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
      rw [hf]
      by_cases a1 : G.Adj u v <;> by_cases a2 : G.Adj x u <;> by_cases a3 : G.Adj x v <;>
        simp [a1, a2, a3]
    rw [← h2, hq]
    exact_mod_cast h1
  have hin : ∀ x : Fin n, (((adjP G).filter fun p =>
      (p.1 ∈ (univ.filter fun v => G.Adj x v) ↔ p.2 ∈ (univ.filter fun v => G.Adj x v))).card : ℝ) =
      ∑ u, ∑ v, (f u v - f u v * f x u - f u v * f x v + 2 * (f u v * f x u * f x v)) := by
    intro x
    rw [adjP, filter_filter, card_filter]
    push_cast
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    rw [hf]
    by_cases a1 : G.Adj u v <;> by_cases a2 : G.Adj x u <;> by_cases a3 : G.Adj x v <;>
      simp [a1, a2, a3] <;> norm_num
  -- the sum over `x`
  have hcol : ∀ u, ∑ x, f x u = d u := by
    intro u; rw [hd]; exact sum_congr rfl fun x _ => hsym x u
  have s1 : ∑ _x : Fin n, ∑ u, ∑ v, f u v = n * ∑ u, d u := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hd]
  have s2 : ∑ x, ∑ u, ∑ v, f u v * f x u = ∑ u, d u ^ 2 := by
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    have : ∀ x, ∑ v, f u v * f x u = d u * f x u := fun x => by rw [hd, sum_mul]
    rw [sum_congr rfl fun x _ => this x, ← mul_sum, hcol, sq]
  have s3 : ∑ x, ∑ u, ∑ v, f u v * f x v = ∑ u, d u ^ 2 := by
    rw [← s2]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by rw [hsym v u]
  have hsum : ∑ x, ∑ u, ∑ v, (f u v - f u v * f x u - f u v * f x v +
      2 * (f u v * f x u * f x v)) =
      n * ∑ u, d u - ∑ u, d u ^ 2 - ∑ u, d u ^ 2 + 2 * ∑ x, ∑ u, ∑ v, f u v * f x u * f x v := by
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
    rw [s1, s2, s3]
  have hcs : (∑ u, d u) ^ 2 ≤ n * ∑ u, d u ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin n))) (f := d)
    rwa [card_univ, Fintype.card_fin] at this
  by_contra hno
  simp only [not_exists, not_le] at hno
  have hlt : ∑ _x : Fin n, ((n : ℝ) ^ 2 / 2 - (adjP G).card + 54 * q / n) <
      ∑ x, ∑ u, ∑ v, (f u v - f u v * f x u - f u v * f x v + 2 * (f u v * f x u * f x v)) := by
    refine sum_lt_sum_of_nonempty ⟨⟨0, hn⟩, mem_univ _⟩ fun x _ => ?_
    rw [← hin x, hq]
    exact hno (univ.filter fun v => G.Adj x v)
  rw [hsum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hM] at hlt
  have e1 : (n : ℝ) * ((n : ℝ) ^ 2 / 2 - ∑ u, d u + 54 * q / n) =
      (n : ℝ) ^ 3 / 2 - n * ∑ u, d u + 54 * q := by
    field_simp
  rw [e1] at hlt
  generalize ∑ u, d u = M at hlt hcs
  generalize ∑ u, d u ^ 2 = D2 at hlt hcs
  have h1 : 0 < 2 * n * M - 2 * D2 - (n : ℝ) ^ 3 / 2 := by linarith
  have h2 := mul_pos (by linarith : (0 : ℝ) < n) h1
  nlinarith [sq_nonneg (M - (n : ℝ) ^ 2 / 2)]

end
end QGCF
