import QGCFFinal

/-! # The unlabelled ensemble (isomorphism classes): Burnside's formula

`unl n`: the isomorphism classes, each as the finite set of its members. The sum over classes uses any
choice of representatives (the action is the same on a class). -/

namespace QGCF
open Finset Filter
open scoped Classical symmDiff
noncomputable section

variable {n : ℕ}

/-- Relabelling by `π`. -/
def relab (π : Equiv.Perm (Fin n)) (r : Rel n) : Rel n := r.image fun p => (π p.1, π p.2)

theorem mem_relab {π : Equiv.Perm (Fin n)} {r : Rel n} {a b : Fin n} :
    (a, b) ∈ relab π r ↔ (π.symm a, π.symm b) ∈ r := by
  unfold relab
  rw [mem_image]
  constructor
  · rintro ⟨⟨u, v⟩, h, e⟩
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    rw [← e1, ← e2, Equiv.symm_apply_apply, Equiv.symm_apply_apply]; exact h
  · intro h; exact ⟨(π.symm a, π.symm b), h, by simp⟩

theorem mem_relab' {π : Equiv.Perm (Fin n)} {r : Rel n} {a b : Fin n} :
    (π a, π b) ∈ relab π r ↔ (a, b) ∈ r := by
  rw [mem_relab, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

theorem relab_relab (π ρ : Equiv.Perm (Fin n)) (r : Rel n) :
    relab π (relab ρ r) = relab (π * ρ) r := by
  ext ⟨a, b⟩
  rw [mem_relab, mem_relab, mem_relab]; rfl

theorem relab_one (r : Rel n) : relab 1 r = r := by
  ext ⟨a, b⟩
  rw [mem_relab]; rfl

theorem isOrd_relab (π : Equiv.Perm (Fin n)) {r : Rel n} (h : IsOrd r) : IsOrd (relab π r) :=
  ⟨fun a ha => h.1 _ (mem_relab.1 ha), fun _ _ _ h1 h2 =>
    mem_relab.2 (h.2 _ _ _ (mem_relab.1 h1) (mem_relab.1 h2))⟩

theorem act_relab (K : ℕ) (c : ℕ → ℝ) (cinf : ℝ) (π : Equiv.Perm (Fin n)) (r : Rel n) :
    act K c cinf (relab π r) = act K c cinf r := by
  have h1 := QGCaus.act_rev π K c cinf (QGCaus.rev (Equiv.refl (Fin n)) r)
  have h2 := QGCaus.act_rev (Equiv.refl (Fin n)) K c cinf r
  have h3 : QGCaus.rev π (QGCaus.rev (Equiv.refl (Fin n)) r) = relab π r := by
    ext ⟨a, b⟩
    rw [QGCaus.mem_rev, QGCaus.mem_rev, mem_relab]; rfl
  rw [h3, h2] at h1
  exact h1

/-- The isomorphism class of `r`. -/
def cls (r : Rel n) : Finset (Rel n) := univ.image fun π : Equiv.Perm (Fin n) => relab π r
/-- `Ω_n^unl`: the isomorphism classes of partial orders on `n` points. -/
def unl (n : ℕ) : Finset (Finset (Rel n)) := (orders n).image cls
/-- The orders with automorphism `π`. -/
def fixO (π : Equiv.Perm (Fin n)) : Finset (Rel n) := (orders n).filter fun r => relab π r = r

theorem mem_cls {r q : Rel n} : q ∈ cls r ↔ ∃ π : Equiv.Perm (Fin n), relab π r = q := by
  simp [cls]

theorem self_mem_cls (r : Rel n) : r ∈ cls r := mem_cls.2 ⟨1, relab_one r⟩

theorem cls_relab (π : Equiv.Perm (Fin n)) (r : Rel n) : cls (relab π r) = cls r := by
  ext q
  rw [mem_cls, mem_cls]
  constructor
  · rintro ⟨ρ, h⟩; exact ⟨ρ * π, by rw [← relab_relab]; exact h⟩
  · rintro ⟨ρ, h⟩
    exact ⟨ρ * π⁻¹, by rw [relab_relab, inv_mul_cancel_right]; exact h⟩

/-- Orbit and stabiliser: the automorphism groups of the members of one class have `n!` elements in
total. -/
theorem sum_aut {q : Finset (Rel n)} (hq : q ∈ unl n) :
    ∑ r ∈ (orders n).filter (fun r => cls r = q),
      ((univ : Finset (Equiv.Perm (Fin n))).filter fun π => relab π r = r).card = n.factorial := by
  obtain ⟨r0, h0, rfl⟩ := mem_image.1 hq
  have h1 : ((univ : Finset (Equiv.Perm (Fin n)))).card = ∑ r ∈ (orders n).filter
      (fun r => cls r = cls r0), ((univ : Finset (Equiv.Perm (Fin n))).filter
        fun π => relab π r0 = r).card :=
    card_eq_sum_card_fiberwise fun π _ => mem_coe.2 (mem_filter.2
      ⟨mem_orders.2 (isOrd_relab π (mem_orders.1 h0)), cls_relab π r0⟩)
  rw [card_univ, Fintype.card_perm, Fintype.card_fin] at h1
  rw [h1]
  refine sum_congr rfl fun r hr => ?_
  have h2 := (mem_filter.1 hr).2
  obtain ⟨ρ, hρ⟩ := mem_cls.1 (h2 ▸ self_mem_cls r : r ∈ cls r0)
  refine card_nbij' (fun π => π * ρ) (fun π => π * ρ⁻¹) (fun π hπ => ?_) (fun π hπ => ?_)
    (fun π _ => mul_inv_cancel_right π ρ) (fun π _ => inv_mul_cancel_right π ρ)
  · have h3 := (mem_filter.1 (mem_coe.1 hπ)).2
    refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_⟩)
    show relab (π * ρ) r0 = r
    rw [← relab_relab, hρ, h3]
  · have h3 := (mem_filter.1 (mem_coe.1 hπ)).2
    refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_⟩)
    show relab (π * ρ⁻¹) r = r
    conv_lhs => rw [← hρ]
    rw [relab_relab, inv_mul_cancel_right]
    exact h3

/-- **Burnside's formula** with a class function `g`. -/
theorem burnside (g : Rel n → ℂ) (hg : ∀ (π : Equiv.Perm (Fin n)) r, g (relab π r) = g r)
    (rep : Finset (Rel n) → Rel n) (hrep : ∀ q ∈ unl n, rep q ∈ q) :
    ∑ π : Equiv.Perm (Fin n), ∑ r ∈ fixO π, g r = n.factorial * ∑ q ∈ unl n, g (rep q) := by
  have h1 : ∑ π : Equiv.Perm (Fin n), ∑ r ∈ fixO π, g r = ∑ r ∈ orders n,
      (((univ : Finset (Equiv.Perm (Fin n))).filter fun π => relab π r = r).card : ℂ) * g r := by
    unfold fixO
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun r _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  rw [h1, ← sum_fiberwise_of_maps_to (fun r hr => mem_image_of_mem cls hr :
    ∀ r ∈ orders n, cls r ∈ unl n), mul_sum]
  refine sum_congr rfl fun q hq => ?_
  have h2 : ∀ r ∈ (orders n).filter (fun r => cls r = q),
      (((univ : Finset (Equiv.Perm (Fin n))).filter fun π => relab π r = r).card : ℂ) * g r =
      (((univ : Finset (Equiv.Perm (Fin n))).filter fun π => relab π r = r).card : ℂ) *
        g (rep q) := by
    intro r hr
    have h3 : rep q ∈ cls r := (mem_filter.1 hr).2.symm ▸ hrep q hq
    obtain ⟨π, hπ⟩ := mem_cls.1 h3
    rw [← hπ, hg]
  rw [sum_congr rfl h2, ← sum_mul, ← sum_aut hq]
  push_cast; rfl

/-! ## Permutations with few moved points -/

/-- The moved points. -/
def mv (π : Equiv.Perm (Fin n)) : Finset (Fin n) := univ.filter fun v => π v ≠ v

theorem fix_bound {K : ℕ} (hK : 1 ≤ K) (π : Equiv.Perm (Fin n)) (c : ℕ → ℝ) (cinf b : ℝ) :
    ‖∑ r ∈ fixO π, Complex.exp (Complex.I * b * act K c cinf r)‖ ≤
      2 * ∑ r ∈ (fixO π).filter (fun r => (Btm (sT K n) r).card ≤ (Top (sT K n) r).card),
        |Real.cos (b * c 0 / 2)| ^ ((Tset K (sT K n) r (rE1 K r) (rE2 K r)).filter
          fun p => π p.1 = p.1 ∧ π p.2 = p.2).card := by
  have hK0 : 0 < K := Nat.lt_of_lt_of_le Nat.zero_lt_one hK
  obtain ⟨hT, hB, -, hA, hS⟩ := bridge (n := n) (K := K) (sT K n) (rE1 K) (rE2 K) (rE1_low K)
    (rE2_top K) (rule_inv K) c cinf
  have hmem : ∀ {P : Rel n}, P ∈ fixO π ↔ IsOrd P ∧ relab π P = P := by
    intro P; unfold fixO; rw [mem_filter, mem_orders]
  have hcl : ∀ P ∈ fixO π, ∀ F ⊆ QGCaus.tset (mkRule (sT K n) (rE1 K) (rE2 K) (rE1_low K)
      (rE2_top K)) (sT K n) K P ∩ (univ.filter fun p : Fin n × Fin n => π p.1 = p.1 ∧ π p.2 = p.2),
      P ∆ F ∈ fixO π := by
    intro P hP F hF
    obtain ⟨k1, k2⟩ := hmem.1 hP
    refine hmem.2 ⟨(QGCaus.switch_set (mkRule (sT K n) (rE1 K) (rE2 K) (rE1_low K) (rE2_top K))
      (sT K n) hK0 (fun _ => 0) 0 k1 (hF.trans inter_subset_left)).1, ?_⟩
    have hFix : ∀ u v, (u, v) ∈ F → π u = u ∧ π v = v := fun u v h =>
      (mem_filter.1 (mem_inter.1 (hF h)).2).2
    ext ⟨u, v⟩
    have e1 : (π.symm u, π.symm v) ∈ P ↔ (u, v) ∈ P := by
      rw [← mem_relab, k2]
    have e2 : (π.symm u, π.symm v) ∈ F ↔ (u, v) ∈ F := by
      constructor
      · intro h
        obtain ⟨h1, h2⟩ := hFix _ _ h
        rw [Equiv.apply_symm_apply] at h1 h2
        rw [← h1, ← h2] at h; exact h
      · intro h
        obtain ⟨h1, h2⟩ := hFix _ _ h
        rw [show π.symm u = u from (Equiv.symm_apply_eq π).2 h1.symm,
          show π.symm v = v from (Equiv.symm_apply_eq π).2 h2.symm]
        exact h
    rw [mem_relab, mem_symmDiff, mem_symmDiff, e1, e2]
  have hrev : ∀ P ∈ fixO π, QGCaus.rev (Equiv.refl (Fin n)) P ∈ fixO π := by
    intro P hP
    obtain ⟨k1, k2⟩ := hmem.1 hP
    refine hmem.2 ⟨QGCaus.isOrd_rev _ k1, ?_⟩
    ext ⟨u, v⟩
    rw [mem_relab, QGCaus.mem_rev, QGCaus.mem_rev]
    show (π.symm v, π.symm u) ∈ P ↔ (v, u) ∈ P
    rw [← mem_relab, k2]
  have h := QGCaus.cube_bound_rev (mkRule (sT K n) (rE1 K) (rE2 K) (rE1_low K) (rE2_top K))
    (sT K n) hK0 c cinf b (univ.filter fun p : Fin n × Fin n => π p.1 = p.1 ∧ π p.2 = p.2)
    (fixO π) (fun P hP => (hmem.1 hP).1) hcl (Equiv.refl _) hrev hrev
  simp only [hA, hT, hB, hS] at h
  have e : ∀ T : Rel n, (T ∩ univ.filter fun p : Fin n × Fin n => π p.1 = p.1 ∧ π p.2 = p.2) =
      T.filter fun p => π p.1 = p.1 ∧ π p.2 = p.2 := fun T => by
    ext p; simp only [mem_inter, mem_filter, mem_univ, true_and]
  simp only [e] at h
  exact h

/-- Pairs with a moved end. -/
theorem moved_pairs (π : Equiv.Perm (Fin n)) (T : Rel n) :
    (T.card : ℝ) ≤ (T.filter fun p => π p.1 = p.1 ∧ π p.2 = p.2).card +
      2 * ((mv π).card * n) := by
  have h : T ⊆ (T.filter fun p => π p.1 = p.1 ∧ π p.2 = p.2) ∪
      ((mv π ×ˢ univ) ∪ (univ ×ˢ mv π)) := by
    rintro ⟨a, b⟩ hp
    by_cases h1 : π a = a
    · by_cases h2 : π b = b
      · exact mem_union_left _ (mem_filter.2 ⟨hp, h1, h2⟩)
      · exact mem_union_right _ (mem_union_right _ (mem_product.2 ⟨mem_univ _,
          mem_filter.2 ⟨mem_univ _, h2⟩⟩))
    · exact mem_union_right _ (mem_union_left _ (mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, h1⟩,
        mem_univ _⟩))
  have h1 := card_le_add3 h
  rw [card_product, card_product, card_univ, Fintype.card_fin] at h1
  push_cast at h1
  linarith

theorem small_bound {K : ℕ} (hK : 1 ≤ K) {𝒳 : Finset (Rel n)}
    (hcnt : ∀ r ∈ orders n, r ∉ 𝒳 → (Btm (sT K n) r).card ≤ (Top (sT K n) r).card →
        ∀ σ, LinExt σ r → (n : ℝ) ^ 2 ≤ 700 * (((Tset K (sT K n) r (rE1 K r) (rE2 K r)).filter
          fun p => σ p.1 < σ p.2).card : ℝ))
    (π : Equiv.Perm (Fin n)) (hπ : ((mv π).card : ℝ) ≤ n / 12500) (c : ℕ → ℝ) (cinf b : ℝ) :
    ‖∑ r ∈ fixO π, Complex.exp (Complex.I * b * act K c cinf r)‖ ≤
      2 * 𝒳.card + 2 * |Real.cos (b * c 0 / 2)| ^ ((n : ℝ) ^ 2 / 800) * (fixO π).card := by
  refine (fix_bound hK π c cinf b).trans ?_
  have hθ0 : 0 ≤ |Real.cos (b * c 0 / 2)| := abs_nonneg _
  have hθ1 : |Real.cos (b * c 0 / 2)| ≤ 1 := Real.abs_cos_le_one _
  generalize |Real.cos (b * c 0 / 2)| = θ at hθ0 hθ1 ⊢
  have hp : 0 ≤ θ ^ ((n : ℝ) ^ 2 / 800) := Real.rpow_nonneg hθ0 _
  obtain ⟨t, ht⟩ : ∃ t : Rel n → ℕ, t = fun r => ((Tset K (sT K n) r (rE1 K r) (rE2 K r)).filter
    fun p => π p.1 = p.1 ∧ π p.2 = p.2).card := ⟨_, rfl⟩
  have hterm : ∀ r ∈ (fixO π).filter fun r => (Btm (sT K n) r).card ≤ (Top (sT K n) r).card,
      θ ^ t r ≤ (if r ∈ 𝒳 then (1 : ℝ) else 0) + θ ^ ((n : ℝ) ^ 2 / 800) := by
    intro r hr
    obtain ⟨h1, h2⟩ := mem_filter.1 hr
    have h1 := (mem_filter.1 h1).1
    split_ifs with hrX
    · have := pow_le_one₀ (n := t r) hθ0 hθ1
      linarith
    · rw [zero_add, ← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_ge' hθ0 hθ1 (by positivity) ?_
      obtain ⟨σ, hσ⟩ := exists_linExt (mem_orders.1 h1)
      have h4 := hcnt r h1 hrX h2 σ hσ
      have h5 := card_mono_real (filter_subset (fun p : Fin n × Fin n => σ p.1 < σ p.2)
        (Tset K (sT K n) r (rE1 K r) (rE2 K r)))
      have h6 := moved_pairs π (Tset K (sT K n) r (rE1 K r) (rE2 K r))
      have h7 := mul_le_mul_of_nonneg_right hπ (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
      have h8 : (t r : ℝ) = ((Tset K (sT K n) r (rE1 K r) (rE2 K r)).filter
        fun p => π p.1 = p.1 ∧ π p.2 = p.2).card := by rw [ht]
      rw [h8]
      nlinarith [sq_nonneg (n : ℝ)]
  have hsum : ∑ r ∈ (fixO π).filter (fun r => (Btm (sT K n) r).card ≤ (Top (sT K n) r).card),
      θ ^ t r ≤ 𝒳.card + (fixO π).card * θ ^ ((n : ℝ) ^ 2 / 800) := by
    refine (sum_le_sum hterm).trans ?_
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_boole]
    refine add_le_add ?_ (mul_le_mul_of_nonneg_right ?_ hp)
    · exact_mod_cast card_le_card fun r hr => (mem_filter.1 hr).2
    · exact_mod_cast card_le_card (filter_subset _ _)
  rw [ht] at hsum
  linarith

/-! ## Permutations with many moved points -/

/-- `π` on pairs. -/
def ph (π : Equiv.Perm (Fin n)) (p : Fin n × Fin n) : Fin n × Fin n := (π p.1, π p.2)

theorem links_inv {π : Equiv.Perm (Fin n)} {r : Rel n} (h : relab π r = r) (p : Fin n × Fin n) :
    ph π p ∈ links r ↔ p ∈ links r := by
  obtain ⟨a, b⟩ := p
  have k : ∀ u v, (π u, π v) ∈ r ↔ (u, v) ∈ r := fun u v => by
    conv_lhs => rw [← h]
    exact mem_relab'
  show (π a, π b) ∈ links r ↔ _
  rw [mem_links, mem_links, k]
  refine and_congr_right fun _ => ⟨fun h1 y hy => h1 (π y) ⟨(k _ _).2 hy.1, (k _ _).2 hy.2⟩,
    fun h1 y hy => h1 (π.symm y) ?_⟩
  obtain ⟨h2, h3⟩ := hy
  rw [← Equiv.apply_symm_apply π y] at h2 h3
  exact ⟨(k _ _).1 h2, (k _ _).1 h3⟩

/-- A third of the moved pairs is determined by the rest. -/
theorem exists_third (π : Equiv.Perm (Fin n)) (M : Rel n) (hM : ∀ p ∈ M, ph π p ≠ p) :
    ∃ D ⊆ M, (∀ p ∈ D, ph π p ∉ D) ∧ M.card ≤ 3 * D.card := by
  have hne : (M.powerset.filter fun D => ∀ p ∈ D, ph π p ∉ D).Nonempty :=
    ⟨∅, mem_filter.2 ⟨empty_mem_powerset _, fun p hp => absurd hp (notMem_empty p)⟩⟩
  obtain ⟨D, hD, hmax⟩ := exists_max_image _ (fun D => D.card) hne
  obtain ⟨h1, h2⟩ := mem_filter.1 hD
  have h1 := mem_powerset.1 h1
  have hinj : Function.Injective (ph π) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ e
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    have e1 : π a = π c := e1
    have e2 : π b = π d := e2
    rw [π.injective e1, π.injective e2]
  have hcov : M ⊆ D ∪ (D.image (ph π) ∪ M.filter fun p => ph π p ∈ D) := by
    intro p hp
    by_contra hc
    rw [mem_union, mem_union, not_or, not_or] at hc
    obtain ⟨c1, c2, c3⟩ := hc
    have hins : insert p D ∈ M.powerset.filter fun D => ∀ p ∈ D, ph π p ∉ D := by
      refine mem_filter.2 ⟨mem_powerset.2 (insert_subset hp h1), fun q hq hk => ?_⟩
      rcases mem_insert.1 hq with rfl | hq
      · rcases mem_insert.1 hk with hk | hk
        · exact hM _ hp hk
        · exact c3 (mem_filter.2 ⟨hp, hk⟩)
      · rcases mem_insert.1 hk with hk | hk
        · exact c2 (mem_image.2 ⟨q, hq, hk⟩)
        · exact h2 q hq hk
    have := hmax _ hins
    rw [card_insert_of_notMem c1] at this
    omega
  have h3 : (M.filter fun p => ph π p ∈ D).card ≤ D.card :=
    card_le_card_of_injOn (ph π) (fun p hp => mem_coe.2 (mem_filter.1 (mem_coe.1 hp)).2)
      hinj.injOn
  have h4 := (card_le_card hcov).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_union_le _ _) _))
  have h5 : (D.image (ph π)).card ≤ D.card := card_image_le
  exact ⟨D, h1, h2, by omega⟩

theorem inv_class (σ π : Equiv.Perm (Fin n)) (A : Finset (Fin n)) (H D : Rel n)
    (hD : D ⊆ cross σ A) (hD2 : ∀ p ∈ D, ph π p ∉ D) :
    (((Cls σ A H).filter fun r => relab π r = r).card : ℝ) ≤
      (2 : ℝ) ^ (((cross σ A).card : ℝ) - D.card) := by
  have key : ∀ r r' : Rel n, r ∈ Cls σ A H → r' ∈ Cls σ A H → relab π r = r → relab π r' = r' →
      Rout A r \ D = Rout A r' \ D → Rout A r ⊆ Rout A r' := by
    intro r r' hr hr' ir ir' e p hp
    by_cases hpD : p ∈ D
    · obtain ⟨-, l1, i1⟩ := mem_Cls.1 hr
      obtain ⟨-, -, i2⟩ := mem_Cls.1 hr'
      obtain ⟨p1, p2⟩ := mem_filter.1 hp
      have k1 := (links_inv ir p).2 p1
      have k2 : ph π p ∈ links r' := by
        by_cases hs : ((ph π p).1 ∈ A ↔ (ph π p).2 ∈ A)
        · have : ph π p ∈ Hin A r' := by
            rw [i2, ← i1]; exact mem_filter.2 ⟨k1, hs⟩
          exact (mem_filter.1 this).1
        · have : ph π p ∈ Rout A r' \ D := by
            rw [← e]; exact mem_sdiff.2 ⟨mem_filter.2 ⟨k1, hs⟩, hD2 p hpD⟩
          exact (mem_filter.1 (mem_sdiff.1 this).1).1
      exact mem_filter.2 ⟨(links_inv ir' p).1 k2, p2⟩
    · have : p ∈ Rout A r' \ D := by rw [← e]; exact mem_sdiff.2 ⟨hp, hpD⟩
      exact (mem_sdiff.1 this).1
  have h1 : ((Cls σ A H).filter fun r => relab π r = r).card ≤ (cross σ A \ D).powerset.card := by
    refine card_le_card_of_injOn (fun r => Rout A r \ D) (fun r hr => ?_) fun r hr r' hr' e => ?_
    · obtain ⟨h1, -⟩ := mem_filter.1 (mem_coe.1 hr)
      exact mem_coe.2 (mem_powerset.2 (sdiff_subset_sdiff (Rout_sub (mem_Cls.1 h1).2.1) le_rfl))
    · obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hr)
      obtain ⟨h3, h4⟩ := mem_filter.1 (mem_coe.1 hr')
      exact cls_inj σ A H (mem_coe.2 h1) (mem_coe.2 h3)
        (Subset.antisymm (key r r' h1 h3 h2 h4 e) (key r' r h3 h1 h4 h2 e.symm))
  rw [card_powerset, card_sdiff_of_subset hD] at h1
  rw [← Nat.cast_sub (card_le_card hD), Real.rpow_natCast]
  exact_mod_cast h1

/-- Pairs of `A × Aᶜ` with both ends in `S`. -/
theorem card_cross_in (σ : Equiv.Perm (Fin n)) (A S : Finset (Fin n)) :
    (((cross σ A).filter fun p => p.1 ∈ S ∧ p.2 ∈ S).card : ℝ) ≤
      (A ∩ S).card * (Aᶜ ∩ S).card := by
  have h1 : ((cross σ A).filter fun p => p.1 ∈ S ∧ p.2 ∈ S).card ≤
      ((A ∩ S) ×ˢ (Aᶜ ∩ S)).card := by
    refine card_le_card_of_injOn (fun p => if p.1 ∈ A then p else p.swap) ?_ ?_
    · rintro ⟨a, b⟩ hp
      obtain ⟨h0, h3, h4⟩ := mem_filter.1 (mem_coe.1 hp)
      obtain ⟨-, h2⟩ := mem_cross.1 h0
      have h3 : a ∈ S := h3
      have h4 : b ∈ S := h4
      by_cases ha : a ∈ A
      · have hb : b ∉ A := fun hb => h2 ⟨fun _ => hb, fun _ => ha⟩
        simp [ha, hb, h3, h4]
      · have hb : b ∈ A := by
          by_contra hb
          exact h2 ⟨fun h => absurd h ha, fun h => absurd h hb⟩
        simp [ha, hb, h3, h4]
    · rintro ⟨a, b⟩ hp ⟨a', b'⟩ hq e
      have h1 := (mem_cross.1 (mem_filter.1 (mem_coe.1 hp)).1).1
      have h2 := (mem_cross.1 (mem_filter.1 (mem_coe.1 hq)).1).1
      by_cases ha : a ∈ A <;> by_cases ha' : a' ∈ A <;>
        simp only [ha, ha', if_true, if_false, Prod.swap_prod_mk, Prod.mk.injEq] at e
      · rw [e.1, e.2]
      · rw [e.1, e.2] at h1; exact absurd h1 (not_lt.2 h2.le)
      · rw [← e.1, ← e.2] at h2; exact absurd h1 (not_lt.2 h2.le)
      · rw [e.1, e.2]
  rw [card_product] at h1; exact_mod_cast h1

/-- A class has few members with automorphism `π` if `π` moves many points. -/
theorem inv_class_count {K : ℕ} (hK : 1 ≤ K) (σ π : Equiv.Perm (Fin n)) (A : Finset (Fin n))
    (H : Rel n) (h1 : (1 / 2 - be K) * n ≤ A.card) (h2 : (1 / 2 - be K) * n ≤ (Aᶜ).card) :
    (((Cls σ A H).filter fun r => relab π r = r).card : ℝ) ≤
      (2 : ℝ) ^ ((n : ℝ) ^ 2 / 4 - (mv π).card * n / 15) := by
  obtain ⟨M, hM⟩ : ∃ M : Rel n, M = (cross σ A).filter fun p => ¬(p.1 ∈ (mv π)ᶜ ∧ p.2 ∈ (mv π)ᶜ) :=
    ⟨_, rfl⟩
  obtain ⟨D, hD1, hD2, hD3⟩ := exists_third π M (by
    rintro ⟨a, b⟩ hp e
    rw [hM] at hp
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    refine (mem_filter.1 hp).2 ⟨mem_compl.2 fun k => (mem_filter.1 k).2 e1,
      mem_compl.2 fun k => (mem_filter.1 k).2 e2⟩)
  have hMC : M ⊆ cross σ A := by rw [hM]; exact filter_subset _ _
  refine (inv_class σ π A H D (hD1.trans hMC) hD2).trans
    (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
  have c1 := card_cross_le σ A
  have c2 := card_cross_in σ A (mv π)ᶜ
  have c3 : ((cross σ A).card : ℝ) =
      ((cross σ A).filter fun p => p.1 ∈ (mv π)ᶜ ∧ p.2 ∈ (mv π)ᶜ).card + M.card := by
    rw [hM]
    exact_mod_cast (card_filter_add_card_filter_not (s := cross σ A)
      fun p => p.1 ∈ (mv π)ᶜ ∧ p.2 ∈ (mv π)ᶜ).symm
  have c4 : (M.card : ℝ) ≤ 3 * D.card := by exact_mod_cast hD3
  have c5 := card_side A
  have c6 := card_split A (mv π)ᶜ
  have c7 := card_split Aᶜ (mv π)ᶜ
  have c8 : ((mv π).card : ℝ) = (A \ (mv π)ᶜ).card + (Aᶜ \ (mv π)ᶜ).card := by
    have e : mv π = (A \ (mv π)ᶜ) ∪ (Aᶜ \ (mv π)ᶜ) := by
      ext v
      rw [mem_union]
      constructor
      · intro h
        by_cases hv : v ∈ A
        · exact Or.inl (mem_sdiff.2 ⟨hv, fun k => (mem_compl.1 k) h⟩)
        · exact Or.inr (mem_sdiff.2 ⟨mem_compl.2 hv, fun k => (mem_compl.1 k) h⟩)
      · rintro (h | h)
        · by_contra k; exact (mem_sdiff.1 h).2 (mem_compl.2 k)
        · by_contra k; exact (mem_sdiff.1 h).2 (mem_compl.2 k)
    have hd : Disjoint (A \ (mv π)ᶜ) (Aᶜ \ (mv π)ᶜ) :=
      disjoint_left.2 fun v hv hv' => (mem_compl.1 (mem_sdiff.1 hv').1) (mem_sdiff.1 hv).1
    have := congrArg card e
    rw [card_union_of_disjoint hd] at this
    exact_mod_cast this
  have p1 : (0 : ℝ) ≤ ((A ∩ (mv π)ᶜ).card : ℝ) := Nat.cast_nonneg _
  have p2 : (0 : ℝ) ≤ ((Aᶜ ∩ (mv π)ᶜ).card : ℝ) := Nat.cast_nonneg _
  have p3 : (0 : ℝ) ≤ ((A \ (mv π)ᶜ).card : ℝ) := Nat.cast_nonneg _
  have p4 : (0 : ℝ) ≤ ((Aᶜ \ (mv π)ᶜ).card : ℝ) := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hb := be_le hK
  have h1' : 2 / 5 * (n : ℝ) ≤ A.card := by
    have : (2 / 5 : ℝ) ≤ 1 / 2 - be K := by norm_num at hb ⊢; linarith
    exact (mul_le_mul_of_nonneg_right this hn0).trans h1
  have h2' : 2 / 5 * (n : ℝ) ≤ Aᶜ.card := by
    have : (2 / 5 : ℝ) ≤ 1 / 2 - be K := by norm_num at hb ⊢; linarith
    exact (mul_le_mul_of_nonneg_right this hn0).trans h2
  rw [c8]
  generalize ((A ∩ (mv π)ᶜ).card : ℝ) = x at *
  generalize ((Aᶜ ∩ (mv π)ᶜ).card : ℝ) = y at *
  generalize ((A \ (mv π)ᶜ).card : ℝ) = u at *
  generalize ((Aᶜ \ (mv π)ᶜ).card : ℝ) = v at *
  generalize (A.card : ℝ) = a at *
  generalize (Aᶜ.card : ℝ) = a' at *
  generalize ((cross σ A).card : ℝ) = C at *
  -- `C - |D| ≤ 2/3 C + 1/3 x y`, `a a' - x y = u a' + v a - u v ≥ (u a' + v a) / 2`
  have q1 : C - D.card ≤ 2 / 3 * (a * a') + 1 / 3 * (x * y) := by linarith
  have q2 : a * a' - x * y ≥ (u * a' + v * a) / 2 := by
    subst c6; subst c7
    nlinarith [mul_nonneg p3 p2, mul_nonneg p4 p1, mul_nonneg p3 p4]
  have q3 : u * (2 / 5 * n) ≤ u * a' := mul_le_mul_of_nonneg_left h2' p3
  have q4 : v * (2 / 5 * n) ≤ v * a := mul_le_mul_of_nonneg_left h1' p4
  have q5 : a * a' ≤ (n : ℝ) ^ 2 / 4 := by rw [← c5]; nlinarith [sq_nonneg (a - a')]
  nlinarith

theorem large_bound (hC : ContainerThm) {K : ℕ} (hK : 1 ≤ K) : ∀ᶠ n : ℕ in atTop,
    ∀ π : Equiv.Perm (Fin n), (n : ℝ) / 12500 < (mv π).card →
      ((fixO π).card : ℝ) ≤ 2 * (2 : ℝ) ^ ((1 / 4 - de K / 5) * (n : ℝ) ^ 2) := by
  filter_upwards [struct hC hK] with n hS π hπ
  obtain ⟨𝒮, 𝒳0, h𝒮, h𝒳0, hsz, hrep⟩ := hS
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hcov : fixO π ⊆ 𝒳0 ∪ 𝒮.biUnion fun q =>
      (Cls q.1 q.2.1 q.2.2).filter fun r => relab π r = r := by
    intro r hr
    obtain ⟨h1, h2⟩ := mem_filter.1 hr
    by_cases hX : r ∈ 𝒳0
    · exact mem_union_left _ hX
    · obtain ⟨σ, hσ⟩ := exists_linExt (mem_orders.1 h1)
      obtain ⟨A, hA⟩ := hrep r h1 hX σ hσ
      exact mem_union_right _ (mem_biUnion.2 ⟨_, hA, mem_filter.2
        ⟨mem_Cls.2 ⟨mem_orders.1 h1, hσ, rfl⟩, h2⟩⟩)
  have h1 : ((𝒮.biUnion fun q => (Cls q.1 q.2.1 q.2.2).filter fun r => relab π r = r).card : ℝ) ≤
      𝒮.card * (2 : ℝ) ^ ((n : ℝ) ^ 2 / 4 - (mv π).card * n / 15) := by
    calc _ ≤ ((∑ q ∈ 𝒮, ((Cls q.1 q.2.1 q.2.2).filter fun r => relab π r = r).card : ℕ) : ℝ) := by
          exact_mod_cast card_biUnion_le
      _ = ∑ q ∈ 𝒮, (((Cls q.1 q.2.1 q.2.2).filter fun r => relab π r = r).card : ℝ) := by
          push_cast; rfl
      _ ≤ ∑ _q ∈ 𝒮, (2 : ℝ) ^ ((n : ℝ) ^ 2 / 4 - (mv π).card * n / 15) := sum_le_sum fun q hq =>
          inv_class_count hK q.1 π q.2.1 q.2.2 (hsz q hq).1 (hsz q hq).2
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have h2 : (𝒮.card : ℝ) * (2 : ℝ) ^ ((n : ℝ) ^ 2 / 4 - (mv π).card * n / 15) ≤
      (2 : ℝ) ^ ((1 / 4 - de K / 5) * (n : ℝ) ^ 2) := by
    calc _ ≤ (2 : ℝ) ^ (de K * (n : ℝ) ^ 2) *
          (2 : ℝ) ^ ((n : ℝ) ^ 2 / 4 - (mv π).card * n / 15) :=
          mul_le_mul_of_nonneg_right h𝒮 (by positivity)
      _ = _ := (Real.rpow_add two_pos _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one_le_two (by
          have h3 := mul_le_mul_of_nonneg_right hπ.le hn0
          have h4 : de K ≤ 1 / 10 ^ 7 := by
            have h5 := be_le hK
            have h6 := be_pos hK
            unfold de; norm_num at h5 ⊢; nlinarith
          have h5 := mul_le_mul_of_nonneg_right h4 (sq_nonneg (n : ℝ))
          nlinarith [sq_nonneg (n : ℝ)])
  have h3 := card_le_add hcov
  linarith

/-- **Theorem 1 for unlabelled orders** (isomorphism classes, any choice of representatives). -/
theorem path_sum_unl_le (hC : ContainerThm) {K : ℕ} (hK : 1 ≤ K) :
    ∃ n0 : ℕ, ∀ n ≥ n0, ∀ (b cinf : ℝ) (c : ℕ → ℝ) (rep : Finset (Rel n) → Rel n),
      (∀ q ∈ unl n, rep q ∈ q) →
      ‖∑ q ∈ unl n, Complex.exp (Complex.I * b * act K c cinf (rep q))‖ ≤
        ((2 : ℝ) ^ (-(9 / 10 ^ 30) * (n : ℝ) ^ 2 / (K : ℝ) ^ 2) +
          2 * |Real.cos (b * c 0 / 2)| ^ ((n : ℝ) ^ 2 / 800)) * ((unl n).card : ℝ) := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have ha : (0 : ℝ) < 765625 / 10 ^ 36 / (K : ℝ) ^ 2 := by positivity
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 ((exceptional hC hK).and ((large_bound hC hK).and
    (asymp 0 _ le_rfl ha)))
  refine ⟨n0, fun n hn b cinf c rep hrep => ?_⟩
  obtain ⟨⟨𝒳, hX, hcnt⟩, hlarge, has⟩ := hn0 n hn
  rw [zero_mul, Real.rpow_zero, mul_one] at has
  have hf0 : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have hbur := burnside (n := n) (fun r => Complex.exp (Complex.I * b * act K c cinf r))
    (fun π r => by simp only [act_relab]) rep hrep
  have hone := burnside (n := n) (fun _ => 1) (fun _ _ => rfl) rep hrep
  have hone' : ∑ π : Equiv.Perm (Fin n), ((fixO π).card : ℝ) = n.factorial * (unl n).card := by
    simp only [sum_const, nsmul_eq_mul, mul_one] at hone
    exact_mod_cast hone
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = (2 : ℝ) ^ ((1 / 4 - de K / 5) * (n : ℝ) ^ 2) := ⟨_, rfl⟩
  have hB0 : 0 < B := by rw [hB]; positivity
  rw [← hB] at hX
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = |Real.cos (b * c 0 / 2)| ^ ((n : ℝ) ^ 2 / 800) := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := by rw [hT]; exact Real.rpow_nonneg (abs_nonneg _) _
  have hterm : ∀ π : Equiv.Perm (Fin n),
      ‖∑ r ∈ fixO π, Complex.exp (Complex.I * b * act K c cinf r)‖ ≤
        4 * B + 2 * T * (fixO π).card := by
    intro π
    rcases le_or_gt ((mv π).card : ℝ) (n / 12500) with h | h
    · have := small_bound hK hcnt π h c cinf b
      rw [← hT] at this
      linarith
    · have h1 := hlarge π h
      rw [← hB] at h1
      have h2 : ‖∑ r ∈ fixO π, Complex.exp (Complex.I * b * act K c cinf r)‖ ≤ (fixO π).card := by
        refine (norm_sum_le _ _).trans ?_
        rw [card_eq_sum_ones]
        push_cast
        refine sum_le_sum fun r _ => le_of_eq ?_
        rw [mul_assoc, ← Complex.ofReal_mul]
        exact Complex.norm_exp_I_mul_ofReal _
      have h3 : 0 ≤ 2 * T * (fixO π).card := by positivity
      linarith
  -- divide by `n!`
  have hZ : ‖∑ q ∈ unl n, Complex.exp (Complex.I * b * act K c cinf (rep q))‖ ≤
      4 * B + 2 * T * (unl n).card := by
    have h1 : (n.factorial : ℝ) * ‖∑ q ∈ unl n, Complex.exp (Complex.I * b * act K c cinf (rep q))‖
        ≤ n.factorial * (4 * B + 2 * T * (unl n).card) := by
      calc _ = ‖(n.factorial : ℂ) *
            ∑ q ∈ unl n, Complex.exp (Complex.I * b * act K c cinf (rep q))‖ := by
            rw [norm_mul, Complex.norm_natCast]
        _ = ‖∑ π : Equiv.Perm (Fin n), ∑ r ∈ fixO π,
              Complex.exp (Complex.I * b * act K c cinf r)‖ := by rw [hbur]
        _ ≤ ∑ π : Equiv.Perm (Fin n), (4 * B + 2 * T * (fixO π).card) :=
            (norm_sum_le _ _).trans (sum_le_sum fun π _ => hterm π)
        _ = n.factorial * (4 * B) + 2 * T * ∑ π : Equiv.Perm (Fin n), ((fixO π).card : ℝ) := by
            rw [sum_add_distrib, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin,
              nsmul_eq_mul, mul_sum]
        _ = _ := by rw [hone']; ring
    exact le_of_mul_le_mul_left h1 hf0
  -- the number of classes is at least `|Ω_n| / n!`
  have hord : ((orders n).card : ℝ) ≤ n.factorial * (unl n).card := by
    have h1 : (orders n).card ≤ (unl n).card * n.factorial := by
      refine (card_le_mul_card_image (f := cls) (orders n) n.factorial fun q hq => ?_).trans
        (le_of_eq (mul_comm _ _))
      rw [← sum_aut hq, card_eq_sum_ones]
      refine sum_le_sum fun r _ => ?_
      exact card_pos.2 ⟨1, mem_filter.2 ⟨mem_univ _, relab_one r⟩⟩
    have h2 : ((orders n).card : ℝ) ≤ (unl n).card * n.factorial := by exact_mod_cast h1
    linarith
  have hlow := (card_orders_ge n).trans hord
  have hfin : 4 * B ≤ (2 : ℝ) ^ (-(9 / 10 ^ 30) * (n : ℝ) ^ 2 / (K : ℝ) ^ 2) * (unl n).card := by
    obtain ⟨P, hP⟩ : ∃ P : ℝ, P = (2 : ℝ) ^ (-(9 / 10 ^ 30) * (n : ℝ) ^ 2 / (K : ℝ) ^ 2) :=
      ⟨_, rfl⟩
    have hP0 : 0 < P := by rw [hP]; positivity
    rw [← hP]
    -- `8 n! ≤ 2 ^ (gap n²)`
    have h1 : 8 * (n.factorial : ℝ) ≤ (2 : ℝ) ^ (765625 / 10 ^ 36 / (K : ℝ) ^ 2 * (n : ℝ) ^ 2) := by
      refine le_trans ?_ has
      have h2 : ((n.factorial : ℕ) : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
      have h3 : (8 : ℝ) ≤ (2 : ℝ) ^ (10 * (n : ℝ) + 10) := by
        calc (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by norm_num
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one_le_two (by
            have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
            linarith)
      exact mul_le_mul h3 h2 hf0.le (by positivity)
    have h4 : B * (2 : ℝ) ^ (765625 / 10 ^ 36 / (K : ℝ) ^ 2 * (n : ℝ) ^ 2) * 2⁻¹ =
        P * (2 : ℝ) ^ ((n : ℝ) ^ 2 / 4 - 1) := by
      rw [hB, hP, show (2 : ℝ)⁻¹ = (2 : ℝ) ^ (-1 : ℝ) by rw [Real.rpow_neg_one],
        ← Real.rpow_add two_pos, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
      congr 1
      have t1 : de K / 5 * (n : ℝ) ^ 2 = 9765625 / 10 ^ 36 * ((n : ℝ) ^ 2 / (K : ℝ) ^ 2) := by
        rw [de_eq hK]; ring
      rw [sub_mul, t1]
      ring
    have h5 := mul_le_mul_of_nonneg_left h1 hB0.le
    have h6 := mul_le_mul_of_nonneg_left hlow hP0.le
    rw [← h4] at h6
    have h7 : (n.factorial : ℝ) * (4 * B) ≤ n.factorial * (P * (unl n).card) := by linarith
    exact le_of_mul_le_mul_left h7 hf0
  rw [← hT]
  linarith

end
end QGCF
#print axioms QGCF.path_sum_unl_le
