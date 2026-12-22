import QGCFStruct
import QGCFReg

/-! # Proposition 6 without hypothesis (the frozen `QGCFStruct.struct` with `weak_container`)

The factor `n ^ (C n ^ (3/2))` becomes `2 ^ (δ n² / 1000)`; it is absorbed in the same `2 ^ (δ n² / 20)`,
so no constant changes. -/

namespace QGCF
open Finset Filter
open scoped Classical
noncomputable section

/-- **Proposition 6**, from the weak containers. `𝒮`: the triples `(σ, A, H)`; `𝒳`: the orders with a small container. -/
theorem struct' {K : ℕ} (hK : 1 ≤ K) : ∀ᶠ n : ℕ in atTop,
    ∃ (𝒮 : Finset (Equiv.Perm (Fin n) × Finset (Fin n) × Rel n)) (𝒳 : Finset (Rel n)),
      (𝒮.card : ℝ) ≤ (2 : ℝ) ^ (de K * (n : ℝ) ^ 2) ∧
      (𝒳.card : ℝ) ≤ (2 : ℝ) ^ ((1 / 4 - de K / 5) * (n : ℝ) ^ 2) ∧
      (∀ q ∈ 𝒮, (1 / 2 - be K) * n ≤ q.2.1.card ∧ (1 / 2 - be K) * n ≤ (q.2.1ᶜ).card) ∧
      ∀ r ∈ orders n, r ∉ 𝒳 → ∀ σ, LinExt σ r → ∃ A, (σ, A, Hin A r) ∈ 𝒮 := by
  have hb := be_pos hK
  have hde : 0 < de K := by unfold de; positivity
  obtain ⟨n1, hcont⟩ := weak_container (de K / 1000) (by positivity)
  filter_upwards [asymp 0 (de K / 40) le_rfl (by positivity), eventually_ge_atTop 1,
    eventually_ge_atTop n1] with n hA hn hn1
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  obtain ⟨𝒢, h𝒢c, h𝒢t, h𝒢⟩ := hcont n hn1
  choose A hAst using fun G : SimpleGraph (Fin n) => stability hn G
  -- `n! |𝒢|` is small
  have hidx : ∀ I ⊆ (univ : Finset (Equiv.Perm (Fin n))) ×ˢ 𝒢,
      (I.card : ℝ) ≤ (2 : ℝ) ^ (de K / 20 * (n : ℝ) ^ 2) := by
    intro I hI
    have h1 := card_mono_real hI
    rw [card_product, card_univ, Fintype.card_perm, Fintype.card_fin] at h1
    push_cast at h1
    have h2 : ((n.factorial : ℕ) : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
    have h3 : (1 : ℝ) ≤ (2 : ℝ) ^ (10 * (n : ℝ) + 10) := Real.one_le_rpow one_le_two (by linarith)
    rw [zero_mul, Real.rpow_zero, mul_one] at hA
    calc (I.card : ℝ) ≤ (n.factorial : ℝ) * 𝒢.card := h1
      _ ≤ (n : ℝ) ^ n * (2 : ℝ) ^ (de K / 1000 * (n : ℝ) ^ 2) :=
          mul_le_mul h2 h𝒢c (Nat.cast_nonneg _) (by positivity)
      _ ≤ (2 : ℝ) ^ (de K / 40 * (n : ℝ) ^ 2) * (2 : ℝ) ^ (de K / 1000 * (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right ((le_mul_of_one_le_left (by positivity) h3).trans hA)
            (by positivity)
      _ = (2 : ℝ) ^ (de K / 40 * (n : ℝ) ^ 2 + de K / 1000 * (n : ℝ) ^ 2) :=
          (Real.rpow_add two_pos _ _).symm
      _ ≤ _ := by
          refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
          have : 0 ≤ de K * (n : ℝ) ^ 2 := by positivity
          linarith
  -- a union over `(σ, G)`
  have hun : ∀ {β : Type} [DecidableEq β] (I : Finset (Equiv.Perm (Fin n) × SimpleGraph (Fin n)))
      (F : Equiv.Perm (Fin n) × SimpleGraph (Fin n) → Finset β) (e : ℝ),
      I ⊆ univ ×ˢ 𝒢 → (∀ q ∈ I, ((F q).card : ℝ) ≤ (2 : ℝ) ^ e) →
      ((I.biUnion F).card : ℝ) ≤ (2 : ℝ) ^ (de K / 20 * (n : ℝ) ^ 2 + e) := by
    intro β _ I F e hI hF
    calc ((I.biUnion F).card : ℝ) ≤ ((∑ q ∈ I, (F q).card : ℕ) : ℝ) := by
          exact_mod_cast card_biUnion_le
      _ = ∑ q ∈ I, ((F q).card : ℝ) := by push_cast; rfl
      _ ≤ ∑ _q ∈ I, (2 : ℝ) ^ e := sum_le_sum hF
      _ = I.card * (2 : ℝ) ^ e := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ (de K / 20 * (n : ℝ) ^ 2) * (2 : ℝ) ^ e :=
          mul_le_mul_of_nonneg_right (hidx I hI) (by positivity)
      _ = _ := (Real.rpow_add two_pos _ _).symm
  -- few triangles, so few inner pairs
  have hinner : ∀ (σ : Equiv.Perm (Fin n)), ∀ G ∈ 𝒢,
      (1 / 2 - de K / 2) * (n : ℝ) ^ 2 ≤ (adjP G).card →
      (((dirE σ G).filter fun p => (p.1 ∈ A G ↔ p.2 ∈ A G)).card : ℝ) ≤
        3 / 10 * de K * (n : ℝ) ^ 2 := by
    intro σ G hG hbig
    have h1 := hAst G
    have h2 : (2 : ℝ) * (((dirE σ G).filter fun p => (p.1 ∈ A G ↔ p.2 ∈ A G)).card : ℝ) =
        ((adjP G).filter fun p => (p.1 ∈ A G ↔ p.2 ∈ A G)).card := by
      exact_mod_cast (card_dirE σ G (A G)).2
    have h3 : 54 * ((G.cliqueSet 3).ncard : ℝ) / n ≤ 54 * (de K / 1000) * (n : ℝ) ^ 2 := by
      rw [div_le_iff₀ hn0]
      have := (h𝒢t G hG).le
      nlinarith
    have h4 : 0 ≤ de K * (n : ℝ) ^ 2 := by positivity
    linarith
  refine ⟨((univ : Finset (Equiv.Perm (Fin n))) ×ˢ 𝒢.filter fun G =>
      (1 / 2 - de K / 2) * (n : ℝ) ^ 2 ≤ (adjP G).card).biUnion fun q =>
        ((dirE q.1 q.2).filter fun p => (p.1 ∈ A q.2 ↔ p.2 ∈ A q.2)).powerset.image
          fun H => (q.1, A q.2, H),
    ((univ : Finset (Equiv.Perm (Fin n))) ×ˢ 𝒢.filter fun G =>
      ¬(1 / 2 - de K / 2) * (n : ℝ) ^ 2 ≤ (adjP G).card).biUnion fun q =>
        (orders n).filter fun r => links r ⊆ dirE q.1 q.2, ?_, ?_, ?_, ?_⟩
  · refine (hun _ _ (3 / 10 * de K * (n : ℝ) ^ 2)
      (product_subset_product le_rfl (filter_subset _ _)) fun q hq => ?_).trans
      (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
    · obtain ⟨h1, h2⟩ := mem_filter.1 (mem_product.1 hq).2
      refine (Nat.cast_le.2 card_image_le).trans ?_
      rw [card_powerset]
      push_cast
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (hinner q.1 q.2 h1 h2)
    · have h4 : 0 ≤ de K * (n : ℝ) ^ 2 := by positivity
      linarith
  · refine (hun _ _ ((1 / 4 - de K / 4) * (n : ℝ) ^ 2)
      (product_subset_product le_rfl (filter_subset _ _)) fun q hq => ?_).trans
      (Real.rpow_le_rpow_of_exponent_le one_le_two (le_of_eq (by ring)))
    obtain ⟨h1, h2⟩ := mem_filter.1 (mem_product.1 hq).2
    have h3 : ((orders n).filter fun r => links r ⊆ dirE q.1 q.2).card ≤
        (dirE q.1 q.2).powerset.card := by
      refine card_le_card_of_injOn links (fun r hr => ?_) fun r hr r' hr' e => ?_
      · exact mem_coe.2 (mem_powerset.2 (mem_filter.1 (mem_coe.1 hr)).2)
      · exact links_inj (mem_orders.1 (mem_filter.1 (mem_coe.1 hr)).1)
          (mem_orders.1 (mem_filter.1 (mem_coe.1 hr')).1) e
    refine (Nat.cast_le.2 h3).trans ?_
    rw [card_powerset]
    push_cast
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    have h4 : (2 : ℝ) * ((dirE q.1 q.2).card : ℝ) = (adjP q.2).card := by
      exact_mod_cast (card_dirE q.1 q.2 ∅).1
    have h5 := not_le.1 h2
    linarith
  · intro q hq
    obtain ⟨⟨σ, G⟩, h1, h2⟩ := mem_biUnion.1 hq
    obtain ⟨H, -, rfl⟩ := mem_image.1 h2
    obtain ⟨hG, hbig⟩ := mem_filter.1 (mem_product.1 h1).2
    have h3 := hinner σ G hG hbig
    have h4 : (2 : ℝ) * ((dirE σ G).card : ℝ) = (adjP G).card := by
      exact_mod_cast (card_dirE σ G ∅).1
    have h5 : (dirE σ G) ⊆ ((dirE σ G).filter fun p => (p.1 ∈ A G ↔ p.2 ∈ A G)) ∪
        cross σ (A G) := by
      rintro ⟨a, b⟩ hp
      by_cases hs : (a ∈ A G ↔ b ∈ A G)
      · exact mem_union_left _ (mem_filter.2 ⟨hp, hs⟩)
      · exact mem_union_right _ (mem_cross.2 ⟨(mem_dirE.1 hp).2, hs⟩)
    have h6 := card_le_add h5
    have h7 := card_cross_le σ (A G)
    have h8 := card_side (A G)
    show (1 / 2 - be K) * n ≤ ((A G).card : ℝ) ∧ (1 / 2 - be K) * n ≤ (((A G)ᶜ).card : ℝ)
    generalize ((A G).card : ℝ) = x at h7 h8 ⊢
    generalize (((A G)ᶜ).card : ℝ) = y at h7 h8 ⊢
    have h9 : (y - x) ^ 2 ≤ (2 * (be K * n)) ^ 2 := by
      have e1 : (y - x) ^ 2 = (n : ℝ) ^ 2 - 4 * (x * y) := by rw [← h8]; ring
      have e2 : (2 * (be K * n)) ^ 2 = 80 * (de K * (n : ℝ) ^ 2) := by unfold de; ring
      have e3 : 0 ≤ de K * (n : ℝ) ^ 2 := by positivity
      rw [e1, e2]
      linarith
    have h10 := abs_le.1 (abs_le_of_sq_le_sq h9 (by positivity))
    constructor <;> linarith [h10.1, h10.2]
  · intro r hr hrX σ hσ
    have ho := mem_orders.1 hr
    obtain ⟨G, hG, hle⟩ := h𝒢 (linkGraph r) (linkGraph_free ho)
    have hs := links_sub_dirE ho hσ hle
    have hbig : (1 / 2 - de K / 2) * (n : ℝ) ^ 2 ≤ (adjP G).card := by
      by_contra k
      exact hrX (mem_biUnion.2 ⟨(σ, G), mem_product.2 ⟨mem_univ _, mem_filter.2 ⟨hG, k⟩⟩,
        mem_filter.2 ⟨hr, hs⟩⟩)
    refine ⟨A G, mem_biUnion.2 ⟨(σ, G), mem_product.2 ⟨mem_univ _, mem_filter.2 ⟨hG, hbig⟩⟩,
      mem_image.2 ⟨Hin (A G) r, mem_powerset.2 ?_, rfl⟩⟩⟩
    exact filter_subset_filter _ hs

end
end QGCF
