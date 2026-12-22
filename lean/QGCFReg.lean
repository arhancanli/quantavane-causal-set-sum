import QGCFTools
import QGCFAsymp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal

/-! # A weak container theorem for triangle-free graphs, from Szemerédi's regularity lemma

`WeakContainer`: for every `ε > 0` and all large `n`, at most `2 ^ (ε n²)` graphs, each with fewer than
`ε n³` triangles, contain all triangle-free graphs on `Fin n` (Erdős, Frankl, Rödl). This is proved here
from Mathlib and replaces the hypothesis `ContainerThm`. -/

namespace QGCF
open Finset Filter
open scoped Classical
noncomputable section

variable {n : ℕ}

/-- The weak container statement. -/
def WeakContainer : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n0 : ℕ, ∀ n ≥ n0, ∃ 𝒢 : Finset (SimpleGraph (Fin n)),
    (𝒢.card : ℝ) ≤ (2 : ℝ) ^ (ε * (n : ℝ) ^ 2) ∧
    (∀ G ∈ 𝒢, ((G.cliqueSet 3).ncard : ℝ) < ε * (n : ℝ) ^ 3) ∧
    ∀ L : SimpleGraph (Fin n), L.CliqueFree 3 → ∃ G ∈ 𝒢, L ≤ G

/-- There are few sets of at most `2 η n²` pairs: weigh each set `E` by `2 ^ (-m |E|)`. -/
theorem few_sets {ε : ℝ} (hε : 0 < ε) : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ η ≤ ε / 4 ∧ ∀ n : ℕ,
    ((univ.filter fun E : Rel n => (E.card : ℝ) ≤ 2 * η * (n : ℝ) ^ 2).card : ℝ) ≤
      (2 : ℝ) ^ (ε / 4 * (n : ℝ) ^ 2) := by
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ε / 16)
    (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (1 / 2 : ℝ) ^ m := ⟨_, rfl⟩
  rw [← ht] at hm
  have ht0 : 0 < t := by rw [ht]; positivity
  have ht1 : t ≤ 1 := by rw [ht]; exact pow_le_one₀ (by norm_num) (by norm_num)
  have ht2 : t = (2 : ℝ) ^ (-(m : ℝ)) := by
    rw [ht, Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = min 1 (min (ε / 4) (ε / (16 * (m + 1)))) := ⟨_, rfl⟩
  have hη0 : 0 < η := by
    rw [hη]; exact lt_min one_pos (lt_min (by positivity) (by positivity))
  have hη1 : η ≤ 1 := by rw [hη]; exact min_le_left _ _
  have hη2 : η ≤ ε / 4 := by rw [hη]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hη3 : η ≤ ε / (16 * (m + 1)) := by
    rw [hη]; exact (min_le_right _ _).trans (min_le_right _ _)
  have hη4 : 2 * η * m ≤ ε / 8 := by
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 16 * (m + 1))).1 hη3
    nlinarith
  refine ⟨η, hη0, hη1, hη2, fun n => ?_⟩
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = (n : ℝ) ^ 2 := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := by rw [hN]; positivity
  rw [← hN]
  have h1 : ((univ.filter fun E : Rel n => (E.card : ℝ) ≤ 2 * η * N).card : ℝ) *
      t ^ (2 * η * N) ≤ (1 + t) ^ (n * n) := by
    have e1 : (1 + t) ^ (n * n) = ∑ J : Rel n, t ^ J.card := by
      have := prod_one_add (s := (univ : Finset (Fin n × Fin n))) (f := fun _ => t)
      rw [prod_const, card_univ, Fintype.card_prod, Fintype.card_fin, powerset_univ] at this
      rw [this]
      exact sum_congr rfl fun J _ => by rw [prod_const]
    rw [e1, ← nsmul_eq_mul, ← sum_const]
    refine (sum_le_sum fun J hJ => ?_).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (mem_filter.1 hJ).2
  have h2 : (1 + t) ^ (n * n) ≤ (2 : ℝ) ^ (2 * t * N) := by
    have a1 : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
    have a2 : Real.exp 1 ≤ (2 : ℝ) ^ (2 : ℝ) := by
      have := Real.exp_one_lt_three
      norm_num at this ⊢; linarith
    calc (1 + t) ^ (n * n) ≤ (Real.exp t) ^ (n * n) := pow_le_pow_left₀ (by linarith) a1 _
      _ = (Real.exp 1) ^ (t * N) := by
          rw [← Real.exp_nat_mul, Real.exp_one_rpow, hN]; congr 1; push_cast; ring
      _ ≤ ((2 : ℝ) ^ (2 : ℝ)) ^ (t * N) :=
          Real.rpow_le_rpow (Real.exp_pos 1).le a2 (by positivity)
      _ = _ := by rw [← Real.rpow_mul (by norm_num)]; congr 1; ring
  have h4 : (2 : ℝ) ^ (2 * η * m * N) * t ^ (2 * η * N) = 1 := by
    rw [ht2, ← Real.rpow_mul (by norm_num), ← Real.rpow_add two_pos]
    rw [show 2 * η * m * N + -(m : ℝ) * (2 * η * N) = 0 by ring, Real.rpow_zero]
  have h5 : (0 : ℝ) < t ^ (2 * η * N) := by positivity
  have h6 : ((univ.filter fun E : Rel n => (E.card : ℝ) ≤ 2 * η * N).card : ℝ) *
      t ^ (2 * η * N) ≤ (2 : ℝ) ^ (2 * t * N) * (2 : ℝ) ^ (2 * η * m * N) *
        t ^ (2 * η * N) := by
    rw [mul_assoc ((2 : ℝ) ^ (2 * t * N)), h4, mul_one]
    exact h1.trans h2
  have h7 := le_of_mul_le_mul_right h6 h5
  rw [← Real.rpow_add two_pos] at h7
  refine h7.trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
  have h8 := mul_le_mul_of_nonneg_right hη4 hN0
  have h9 := mul_le_mul_of_nonneg_right hm.le hN0
  nlinarith

/-- A container: the blow-up of a pattern `Q` along `f`, plus the pairs `E`. -/
def cont {B : ℕ} (f : Fin n → Fin B) (Q : Finset (Fin B × Fin B)) (E : Rel n) :
    SimpleGraph (Fin n) := SimpleGraph.fromRel fun a b => (f a, f b) ∈ Q ∨ (a, b) ∈ E

/-- Symmetric patterns without triangle. -/
def PatFree {B : ℕ} (Q : Finset (Fin B × Fin B)) : Prop :=
  (∀ i j, (i, j) ∈ Q → (j, i) ∈ Q) ∧ ∀ i j k, (i, j) ∈ Q → (j, k) ∈ Q → (i, k) ∈ Q → False

/-- Every triangle of a container uses a pair of `E`. -/
theorem cont_triangles {B : ℕ} (f : Fin n → Fin B) {Q : Finset (Fin B × Fin B)} (hQ : PatFree Q)
    (E : Rel n) : ((cont f Q E).cliqueSet 3).ncard ≤ E.card * n := by
  have hedge : ∀ a b, (cont f Q E).Adj a b → (f a, f b) ∈ Q ∨ (a, b) ∈ E ∨ (b, a) ∈ E := by
    intro a b h
    rw [cont, SimpleGraph.fromRel_adj] at h
    obtain ⟨-, (h | h) | (h | h)⟩ := h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inl (hQ.1 _ _ h)
    · exact Or.inr (Or.inr h)
  have hsub : (cont f Q E).cliqueSet 3 ⊆ (((E ×ˢ (univ : Finset (Fin n))).image fun q =>
      ({q.1.1, q.1.2, q.2} : Finset (Fin n)) : Finset (Finset (Fin n))) :
        Set (Finset (Fin n))) := by
    intro s hs
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ :=
      SimpleGraph.is3Clique_iff.1 (SimpleGraph.mem_cliqueSet_iff.1 hs)
    refine mem_coe.2 (mem_image.2 ?_)
    rcases hedge _ _ hab with h1 | h1 | h1
    · rcases hedge _ _ hbc with h2 | h2 | h2
      · rcases hedge _ _ hac with h3 | h3 | h3
        · exact (hQ.2 _ _ _ h1 h2 h3).elim
        · exact ⟨((a, c), b), mem_product.2 ⟨h3, mem_univ _⟩, by
            ext v; simp only [mem_insert, mem_singleton]; tauto⟩
        · exact ⟨((c, a), b), mem_product.2 ⟨h3, mem_univ _⟩, by
            ext v; simp only [mem_insert, mem_singleton]; tauto⟩
      · exact ⟨((b, c), a), mem_product.2 ⟨h2, mem_univ _⟩, by
          ext v; simp only [mem_insert, mem_singleton]; tauto⟩
      · exact ⟨((c, b), a), mem_product.2 ⟨h2, mem_univ _⟩, by
          ext v; simp only [mem_insert, mem_singleton]; tauto⟩
    · exact ⟨((a, b), c), mem_product.2 ⟨h1, mem_univ _⟩, rfl⟩
    · exact ⟨((b, a), c), mem_product.2 ⟨h1, mem_univ _⟩, by
        ext v; simp only [mem_insert, mem_singleton]; tauto⟩
  have h1 := Set.ncard_le_ncard hsub (finite_toSet _)
  rw [Set.ncard_coe_finset] at h1
  refine h1.trans (card_image_le.trans (le_of_eq ?_))
  rw [card_product, card_univ, Fintype.card_fin]

/-- Ordered pairs of adjacent vertices, any instance. -/
theorem two_edges (G : SimpleGraph (Fin n)) (inst : Fintype G.edgeSet) :
    2 * (@SimpleGraph.edgeFinset _ G inst).card =
      (univ.filter fun p : Fin n × Fin n => G.Adj p.1 p.2).card := by
  have h : ∀ inst' : Fintype G.edgeSet, (@SimpleGraph.edgeFinset _ G inst).card =
      (@SimpleGraph.edgeFinset _ G inst').card := fun inst' => by
    rw [Subsingleton.elim inst inst']
  rw [h _, SimpleGraph.two_mul_card_edgeFinset]

/-- **The covering**, from the regularity lemma and the triangle counting lemma. -/
theorem cover {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hn : 1 ≤ n) (hl : ⌈4 / η⌉₊ ≤ n)
    (L : SimpleGraph (Fin n)) (hL : L.CliqueFree 3) :
    ∃ (f : Fin n → Fin (SzemerediRegularity.bound (η / 8) ⌈4 / η⌉₊))
      (Q : Finset (Fin (SzemerediRegularity.bound (η / 8) ⌈4 / η⌉₊) ×
        Fin (SzemerediRegularity.bound (η / 8) ⌈4 / η⌉₊))) (E : Rel n),
      PatFree Q ∧ (E.card : ℝ) ≤ 2 * η * (n : ℝ) ^ 2 ∧ L ≤ cont f Q E := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨P, hP1, hP2, hP3, hP4⟩ := szemeredi_regularity L (by positivity : 0 < η / 8)
    (l := ⌈4 / η⌉₊) (by rw [Fintype.card_fin]; exact hl)
  have h4 : 4 / η ≤ (P.parts.card : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.2 hP2)
  have k := SimpleGraph.regularityReduced_edges_card_aux hη hP1 hP4 h4
  generalize SzemerediRegularity.bound (η / 8) ⌈4 / η⌉₊ = B at hP3 ⊢
  have hB : 0 < B := by
    have : (0 : ℝ) < P.parts.card := lt_of_lt_of_le (by positivity) h4
    exact lt_of_lt_of_le (by exact_mod_cast this) hP3
  -- an injective numbering of the parts
  obtain ⟨idx, hidx⟩ : ∃ idx : Finset (Fin n) → Fin B, ∀ U ∈ P.parts, ∀ V ∈ P.parts,
      idx U = idx V → U = V := by
    refine ⟨fun U => if h : U ∈ P.parts then Fin.castLE hP3 (P.parts.equivFin ⟨U, h⟩)
      else ⟨0, hB⟩, fun U hU V hV e => ?_⟩
    have e : (if h : U ∈ P.parts then Fin.castLE hP3 (P.parts.equivFin ⟨U, h⟩) else ⟨0, hB⟩) =
      (if h : V ∈ P.parts then Fin.castLE hP3 (P.parts.equivFin ⟨V, h⟩) else ⟨0, hB⟩) := e
    rw [dif_pos hU, dif_pos hV] at e
    exact congrArg Subtype.val (P.parts.equivFin.injective (Fin.castLE_injective hP3 e))
  obtain ⟨Q, hQ⟩ : ∃ Q : Finset (Fin B × Fin B), Q = univ.filter fun q =>
      ∃ U ∈ P.parts, ∃ V ∈ P.parts, idx U = q.1 ∧ idx V = q.2 ∧ U ≠ V ∧
        L.IsUniform (η / 8) U V ∧ η / 4 ≤ (L.edgeDensity U V : ℝ) := ⟨_, rfl⟩
  have hmem : ∀ i j, (i, j) ∈ Q ↔ ∃ U ∈ P.parts, ∃ V ∈ P.parts, idx U = i ∧ idx V = j ∧ U ≠ V ∧
        L.IsUniform (η / 8) U V ∧ η / 4 ≤ (L.edgeDensity U V : ℝ) := by
    intro i j; rw [hQ, mem_filter]; exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
  obtain ⟨E, hE⟩ : ∃ E : Rel n, E = (univ.filter fun p : Fin n × Fin n => L.Adj p.1 p.2).filter
    fun p => ¬(L.regularityReduced P (η / 8) (η / 4)).Adj p.1 p.2 := ⟨_, rfl⟩
  refine ⟨fun a => idx (P.part a), Q, E, ⟨?_, ?_⟩, ?_, ?_⟩
  · -- symmetric
    intro i j h
    obtain ⟨U, hU, V, hV, e1, e2, e3, e4, e5⟩ := (hmem _ _).1 h
    refine (hmem _ _).2 ⟨V, hV, U, hU, e2, e1, e3.symm, e4.symm, ?_⟩
    rw [SimpleGraph.edgeDensity_comm]; exact e5
  · -- no triangle
    intro i j l h1 h2 h3
    obtain ⟨U, hU, V, hV, e1, e2, e3, e4, e5⟩ := (hmem _ _).1 h1
    obtain ⟨V', hV', W, hW, f1, f2, f3, f4, f5⟩ := (hmem _ _).1 h2
    obtain ⟨U', hU', W', hW', g1, g2, g3, g4, g5⟩ := (hmem _ _).1 h3
    obtain rfl := hidx _ hV _ hV' (e2.trans f1.symm)
    obtain rfl := hidx _ hU _ hU' (e1.trans g1.symm)
    obtain rfl := hidx _ hW _ hW' (f2.trans g2.symm)
    have that : 2 * (η / 8) = η / 4 := by ring
    have t1 := SimpleGraph.triangle_counting L (ε := η / 8) (s := U) (t := V) (u := W)
      (by rwa [that]) e4 (P.disjoint hU hV e3) (by rwa [that]) g4 (P.disjoint hU hW g3)
      (by rwa [that]) f4 (P.disjoint hV hW f3)
    rw [(SimpleGraph.cliqueFinset_eq_empty_iff).2 hL, card_empty, Nat.cast_zero] at t1
    have p1 : (0 : ℝ) < U.card := by exact_mod_cast (P.nonempty_of_mem_parts hU).card_pos
    have p2 : (0 : ℝ) < V.card := by exact_mod_cast (P.nonempty_of_mem_parts hV).card_pos
    have p3 : (0 : ℝ) < W.card := by exact_mod_cast (P.nonempty_of_mem_parts hW).card_pos
    have p4 : (0 : ℝ) < 1 - 2 * (η / 8) := by linarith
    have p5 : 0 < (1 - 2 * (η / 8)) * (η / 8) ^ 3 * U.card * V.card * W.card := by positivity
    linarith
  · -- few lost pairs
    have a1 : ((univ.filter fun p : Fin n × Fin n => L.Adj p.1 p.2).filter
        fun p => (L.regularityReduced P (η / 8) (η / 4)).Adj p.1 p.2) =
        univ.filter fun p : Fin n × Fin n =>
          (L.regularityReduced P (η / 8) (η / 4)).Adj p.1 p.2 := by
      ext p
      rw [mem_filter, mem_filter, mem_filter]
      exact ⟨fun h => ⟨mem_univ _, h.2⟩, fun h =>
        ⟨⟨mem_univ _, SimpleGraph.regularityReduced_le h.2⟩, h.2⟩⟩
    have a2 := card_filter_add_card_filter_not
      (s := univ.filter fun p : Fin n × Fin n => L.Adj p.1 p.2)
      fun p => (L.regularityReduced P (η / 8) (η / 4)).Adj p.1 p.2
    rw [a1, ← hE] at a2
    have a3 := two_edges L inferInstance
    have a4 : 2 * (L.regularityReduced P (η / 8) (η / 4)).edgeFinset.card =
        (univ.filter fun p : Fin n × Fin n =>
          (L.regularityReduced P (η / 8) (η / 4)).Adj p.1 p.2).card := by
      convert two_edges (L.regularityReduced P (η / 8) (η / 4)) inferInstance
    rw [← a3, ← a4] at a2
    have a5 : (2 : ℝ) * ((L.regularityReduced P (η / 8) (η / 4)).edgeFinset.card : ℝ) + E.card =
        2 * (L.edgeFinset.card : ℝ) := by exact_mod_cast a2
    rw [Fintype.card_fin] at k
    push_cast at k
    linarith
  · -- covering
    intro a b hab
    rw [cont, SimpleGraph.fromRel_adj]
    refine ⟨hab.ne, Or.inl ?_⟩
    by_cases hr : (L.regularityReduced P (η / 8) (η / 4)).Adj a b
    · obtain ⟨-, U, hU, V, hV, haU, hbV, hUV, h1, h2⟩ := hr
      refine Or.inl ((hmem _ _).2 ⟨U, hU, V, hV, ?_, ?_, hUV, h1, h2⟩)
      · rw [P.part_eq_of_mem hU haU]
      · rw [P.part_eq_of_mem hV hbV]
    · refine Or.inr ?_
      rw [hE]
      exact mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, hab⟩, hr⟩

/-- **The weak container theorem**, without any hypothesis. -/
theorem weak_container : WeakContainer := by
  intro ε hε
  obtain ⟨η, hη0, hη1, hη2, hfew⟩ := few_sets hε
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = SzemerediRegularity.bound (η / 8) ⌈4 / η⌉₊ := ⟨_, rfl⟩
  refine eventually_atTop.1 ?_
  filter_upwards [ev_quad (ε / 2) ((B : ℝ) ^ 2 + B) (by positivity),
    eventually_ge_atTop ⌈4 / η⌉₊, eventually_ge_atTop 1] with n h1 h2 h3
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast h3
  refine ⟨(((univ : Finset ((Fin n → Fin B) × Finset (Fin B × Fin B))) ×ˢ
    (univ.filter fun E : Rel n => (E.card : ℝ) ≤ 2 * η * (n : ℝ) ^ 2)).filter
      fun q => PatFree q.1.2).image fun q => cont q.1.1 q.1.2 q.2, ?_, ?_, ?_⟩
  · have c1 := card_image_le (s := ((univ : Finset ((Fin n → Fin B) × Finset (Fin B × Fin B))) ×ˢ
      (univ.filter fun E : Rel n => (E.card : ℝ) ≤ 2 * η * (n : ℝ) ^ 2)).filter
        fun q => PatFree q.1.2) (f := fun q => cont q.1.1 q.1.2 q.2)
    have c2 := c1.trans (card_filter_le _ _)
    rw [card_product, card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_finset,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at c2
    refine (Nat.cast_le.2 c2).trans ?_
    push_cast
    have d1 : (B : ℝ) ^ n ≤ (2 : ℝ) ^ ((B : ℝ) * n) := by
      rw [Real.rpow_mul (by norm_num), Real.rpow_natCast, Real.rpow_natCast]
      exact pow_le_pow_left₀ (Nat.cast_nonneg B) (by exact_mod_cast Nat.lt_two_pow_self.le) n
    have d2 : (2 : ℝ) ^ (B * B) = (2 : ℝ) ^ ((B : ℝ) * B) := by
      rw [← Real.rpow_natCast]; push_cast; rfl
    calc (B : ℝ) ^ n * (2 : ℝ) ^ (B * B) *
          ((univ.filter fun E : Rel n => (E.card : ℝ) ≤ 2 * η * (n : ℝ) ^ 2).card : ℝ)
        ≤ (2 : ℝ) ^ ((B : ℝ) * n) * (2 : ℝ) ^ ((B : ℝ) * B) *
          (2 : ℝ) ^ (ε / 4 * (n : ℝ) ^ 2) := by
          rw [d2]
          exact mul_le_mul (mul_le_mul_of_nonneg_right d1 (by positivity)) (hfew n)
            (Nat.cast_nonneg _) (by positivity)
      _ = (2 : ℝ) ^ ((B : ℝ) * n + (B : ℝ) * B + ε / 4 * (n : ℝ) ^ 2) := by
          rw [Real.rpow_add two_pos, Real.rpow_add two_pos]
      _ ≤ _ := by
          refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
          have b0 : (0 : ℝ) ≤ B := Nat.cast_nonneg B
          have b1 : (0 : ℝ) ≤ (B : ℝ) ^ 2 * n := by positivity
          have b2 : (0 : ℝ) ≤ ε * (n : ℝ) ^ 2 := by positivity
          nlinarith
  · intro G hG
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hG
    obtain ⟨q1, q2⟩ := mem_filter.1 hq
    have q3 := (mem_filter.1 (mem_product.1 q1).2).2
    have q4 : (((cont q.1.1 q.1.2 q.2).cliqueSet 3).ncard : ℝ) ≤ q.2.card * n := by
      exact_mod_cast cont_triangles q.1.1 q2 q.2
    have q5 := mul_le_mul_of_nonneg_right q3 (by linarith : (0 : ℝ) ≤ n)
    have q6 : (0 : ℝ) < (n : ℝ) ^ 3 := by positivity
    have q7 := mul_le_mul_of_nonneg_right hη2 q6.le
    have q8 : 0 < ε * (n : ℝ) ^ 3 := by positivity
    nlinarith
  · intro L hL
    obtain ⟨f, Q, E, g1, g2, g3⟩ := cover hη0 hη1 h3 h2 L hL
    subst hB
    exact ⟨cont f Q E, mem_image.2 ⟨((f, Q), E), mem_filter.2 ⟨mem_product.2 ⟨mem_univ _,
      mem_filter.2 ⟨mem_univ _, g2⟩⟩, g1⟩, rfl⟩, g3⟩

end
end QGCF
#print axioms QGCF.weak_container
