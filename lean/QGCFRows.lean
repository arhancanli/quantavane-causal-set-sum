import QGCausDefs

/-! # Rows of a random bipartite relation: the chain rule (used for `ℬ₂`, `ℬ₄`, `ℬ₅`)

`R ⊆ X × Y`; the row of `m ∈ Y` is `{x ∈ X : (x, m) ∈ R}`. The rows are revealed in the order of `rk`;
the condition on row `m` may depend on the earlier rows. -/

namespace QGCF
open Finset
open scoped Classical
noncomputable section

variable {n : ℕ}

theorem rows_chain {α : Type*} [DecidableEq α] (X Y Ys : Finset α) (hYs : Ys ⊆ Y) (rk : α → ℕ)
    (hrk : Set.InjOn rk (Y : Set α)) (Bad : α → Finset (α × α) → Finset α → Prop)
    [∀ m Q S, Decidable (Bad m Q S)] (ρ : ℝ)
    (hρ : 0 ≤ ρ) (hB : ∀ m ∈ Ys, ∀ Q : Finset (α × α),
      ((X.powerset.filter fun S => Bad m Q S).card : ℝ) ≤ 2 ^ X.card * ρ) :
    (((X ×ˢ Y).powerset.filter fun R => ∀ m ∈ Ys,
      Bad m (R.filter fun p => rk p.2 < rk m) (X.filter fun x => (x, m) ∈ R)).card : ℝ) ≤
      2 ^ (X.card * Y.card) * ρ ^ Ys.card := by
  induction Y using Finset.induction_on_max_value rk generalizing Ys with
  | empty =>
    obtain rfl : Ys = ∅ := subset_empty.1 hYs
    have : ((X ×ˢ (∅ : Finset α)).powerset.filter fun R => ∀ m ∈ (∅ : Finset α),
        Bad m (R.filter fun p => rk p.2 < rk m) (X.filter fun x => (x, m) ∈ R)).card ≤ 1 := by
      refine (card_filter_le _ _).trans ?_
      rw [product_empty, powerset_empty, card_singleton]
    simpa using this
  | insert a Y haY hmax ih =>
    have hlt : ∀ y ∈ Y, rk y < rk a := by
      intro y hy
      refine lt_of_le_of_ne (hmax y hy) fun e => haY ?_
      have := hrk (mem_coe.2 (mem_insert_of_mem hy)) (mem_coe.2 (mem_insert_self a Y)) e
      rwa [← this]
    have hY' : Ys.erase a ⊆ Y := by
      intro y hy
      obtain ⟨h1, h2⟩ := mem_erase.1 hy
      exact (mem_insert.1 (hYs h2)).resolve_left h1
    have ih' := ih (Ys.erase a) hY' (fun x hx y hy e =>
      hrk (mem_coe.2 (mem_insert_of_mem (mem_coe.1 hx))) (mem_coe.2 (mem_insert_of_mem (mem_coe.1 hy)))
        e) fun m hm => hB m (mem_erase.1 hm).2
    obtain ⟨ρ', hρ'⟩ : ∃ ρ' : ℝ, ρ' = if a ∈ Ys then ρ else 1 := ⟨_, rfl⟩
    have hρ0 : 0 ≤ ρ' := by rw [hρ']; split_ifs <;> [exact hρ; norm_num]
    obtain ⟨G, hG⟩ : ∃ G : Finset (Finset (α × α)), G = (X ×ˢ Y).powerset.filter fun R =>
      ∀ m ∈ Ys.erase a, Bad m (R.filter fun p => rk p.2 < rk m)
        (X.filter fun x => (x, m) ∈ R) := ⟨_, rfl⟩
    rw [← hG] at ih'
    -- split `R` into the part over `Y` and the row of `a`
    have hinj : ((X ×ˢ insert a Y).powerset.filter fun R => ∀ m ∈ Ys,
        Bad m (R.filter fun p => rk p.2 < rk m) (X.filter fun x => (x, m) ∈ R)).card ≤
        (G.sigma fun Q => X.powerset.filter fun S => a ∈ Ys → Bad a Q S).card := by
      refine card_le_card_of_injOn (fun R => ⟨R ∩ X ×ˢ Y, X.filter fun x => (x, a) ∈ R⟩)
        (fun R hR => ?_) fun R hR R' hR' e => ?_
      · obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hR)
        have h1 := mem_powerset.1 h1
        have key : ∀ c : ℕ, c ≤ rk a → (R ∩ X ×ˢ Y).filter (fun p => rk p.2 < c) =
            R.filter fun p => rk p.2 < c := by
          intro c hc
          ext p
          rw [mem_filter, mem_filter, mem_inter, mem_product]
          constructor
          · rintro ⟨⟨h3, -⟩, h4⟩; exact ⟨h3, h4⟩
          · rintro ⟨h3, h4⟩
            obtain ⟨h5, h6⟩ := mem_product.1 (h1 h3)
            refine ⟨⟨h3, h5, (mem_insert.1 h6).resolve_left fun h7 => ?_⟩, h4⟩
            rw [h7] at h4; omega
        refine mem_coe.2 (mem_sigma.2 ⟨?_, ?_⟩)
        · rw [hG]
          refine mem_filter.2 ⟨mem_powerset.2 inter_subset_right, fun m hm => ?_⟩
          have hmY := hY' hm
          have e1 : (X.filter fun x => (x, m) ∈ R ∩ X ×ˢ Y) = X.filter fun x => (x, m) ∈ R :=
            filter_congr fun x hx => ⟨fun h => (mem_inter.1 h).1,
              fun h => mem_inter.2 ⟨h, mem_product.2 ⟨hx, hmY⟩⟩⟩
          show Bad m ((R ∩ X ×ˢ Y).filter fun p => rk p.2 < rk m)
            (X.filter fun x => (x, m) ∈ R ∩ X ×ˢ Y)
          rw [key _ (hlt m hmY).le, e1]
          exact h2 m (mem_erase.1 hm).2
        · refine mem_filter.2 ⟨mem_powerset.2 (filter_subset _ _), fun ha => ?_⟩
          have e2 : R.filter (fun p => rk p.2 < rk a) = R ∩ X ×ˢ Y := by
            rw [← key _ le_rfl]
            refine filter_true_of_mem fun p hp => ?_
            exact hlt _ (mem_product.1 (mem_inter.1 hp).2).2
          have := h2 a ha
          rw [e2] at this
          exact this
      · have h1 := mem_powerset.1 (mem_filter.1 (mem_coe.1 hR)).1
        have h2 := mem_powerset.1 (mem_filter.1 (mem_coe.1 hR')).1
        simp only [Sigma.mk.injEq, heq_eq_eq] at e
        obtain ⟨e1, e2⟩ := e
        have half : ∀ P P' : Finset (α × α), P ⊆ X ×ˢ insert a Y →
            P ∩ X ×ˢ Y = P' ∩ X ×ˢ Y →
            (X.filter fun x => (x, a) ∈ P) = (X.filter fun x => (x, a) ∈ P') → P ⊆ P' := by
          rintro P P' hP e1 e2 ⟨x, y⟩ hp
          obtain ⟨h5, h6⟩ := mem_product.1 (hP hp)
          rcases mem_insert.1 h6 with h7 | h7
          · have h7 : y = a := h7
            subst h7
            have : x ∈ X.filter fun x => (x, y) ∈ P := mem_filter.2 ⟨h5, hp⟩
            rw [e2] at this
            exact (mem_filter.1 this).2
          · have : (x, y) ∈ P ∩ X ×ˢ Y := mem_inter.2 ⟨hp, mem_product.2 ⟨h5, h7⟩⟩
            rw [e1] at this
            exact (mem_inter.1 this).1
        exact Subset.antisymm (half R R' h1 e1 e2) (half R' R h2 e1.symm e2.symm)
    have hrow : ∀ Q ∈ G, ((X.powerset.filter fun S => a ∈ Ys → Bad a Q S).card : ℝ) ≤
        2 ^ X.card * ρ' := by
      intro Q _
      by_cases ha : a ∈ Ys
      · rw [hρ', if_pos ha]
        simpa only [ha, true_imp_iff] using hB a ha Q
      · rw [hρ', if_neg ha, mul_one]
        have := card_filter_le X.powerset fun S => a ∈ Ys → Bad a Q S
        rw [card_powerset] at this
        exact_mod_cast this
    have hpow : ρ ^ (Ys.erase a).card * ρ' = ρ ^ Ys.card := by
      by_cases ha : a ∈ Ys
      · rw [hρ', if_pos ha, ← pow_succ, card_erase_add_one ha]
      · rw [hρ', if_neg ha, mul_one, erase_eq_of_notMem ha]
    calc _ ≤ ((G.sigma fun Q => X.powerset.filter fun S => a ∈ Ys → Bad a Q S).card : ℝ) :=
          Nat.cast_le.2 hinj
      _ = ∑ Q ∈ G, ((X.powerset.filter fun S => a ∈ Ys → Bad a Q S).card : ℝ) := by
          rw [card_sigma]; push_cast; rfl
      _ ≤ ∑ _Q ∈ G, 2 ^ X.card * ρ' := sum_le_sum hrow
      _ = G.card * (2 ^ X.card * ρ') := by rw [sum_const, nsmul_eq_mul]
      _ ≤ 2 ^ (X.card * Y.card) * ρ ^ (Ys.erase a).card * (2 ^ X.card * ρ') :=
          mul_le_mul_of_nonneg_right ih' (by positivity)
      _ = 2 ^ (X.card * (Y.card + 1)) * (ρ ^ (Ys.erase a).card * ρ') := by ring
      _ = 2 ^ (X.card * (insert a Y).card) * ρ ^ Ys.card := by
          rw [hpow, card_insert_of_notMem haY]

/-- The same for any family of sets with the property (no decidability instance in the statement). -/
theorem rows_chain' {α : Type*} [DecidableEq α] (X Y Ys : Finset α) (hYs : Ys ⊆ Y) (rk : α → ℕ)
    (hrk : Set.InjOn rk (Y : Set α)) (Bad : α → Finset (α × α) → Finset α → Prop)
    [∀ m Q S, Decidable (Bad m Q S)] (ρ : ℝ)
    (hρ : 0 ≤ ρ) (hB : ∀ m ∈ Ys, ∀ Q : Finset (α × α),
      ((X.powerset.filter fun S => Bad m Q S).card : ℝ) ≤ 2 ^ X.card * ρ)
    (G : Finset (Finset (α × α))) (hG : ∀ R ∈ G, R ⊆ X ×ˢ Y ∧ ∀ m ∈ Ys,
      Bad m (R.filter fun p => rk p.2 < rk m) (X.filter fun x => (x, m) ∈ R)) :
    (G.card : ℝ) ≤ 2 ^ (X.card * Y.card) * ρ ^ Ys.card :=
  (Nat.cast_le.2 (card_le_card fun R hR =>
    mem_filter.2 ⟨mem_powerset.2 (hG R hR).1, (hG R hR).2⟩)).trans
    (rows_chain X Y Ys hYs rk hrk Bad ρ hρ hB)

/-- The same with the two sides exchanged (apply `rows_chain` to `R.image Prod.swap`). -/
theorem cols_chain {α : Type*} [DecidableEq α] (X Y Xs : Finset α) (hXs : Xs ⊆ X) (rk : α → ℕ)
    (hrk : Set.InjOn rk (X : Set α)) (Bad : α → Finset (α × α) → Finset α → Prop)
    [∀ m Q S, Decidable (Bad m Q S)] (ρ : ℝ)
    (hρ : 0 ≤ ρ) (hB : ∀ x ∈ Xs, ∀ Q : Finset (α × α),
      ((Y.powerset.filter fun S => Bad x Q S).card : ℝ) ≤ 2 ^ Y.card * ρ) :
    (((X ×ˢ Y).powerset.filter fun R => ∀ x ∈ Xs,
      Bad x (R.filter fun p => rk p.1 < rk x) (Y.filter fun y => (x, y) ∈ R)).card : ℝ) ≤
      2 ^ (X.card * Y.card) * ρ ^ Xs.card := by
  have h := rows_chain Y X Xs hXs rk hrk (fun m Q S => Bad m (Q.image Prod.swap) S) ρ hρ
    fun x hx Q => hB x hx _
  rw [mul_comm X.card]
  refine le_trans (Nat.cast_le.2 (card_le_card_of_injOn (fun R => R.image Prod.swap)
    (fun R hR => ?_) (image_injective Prod.swap_injective).injOn)) h
  have hsw : ∀ (P : Finset (α × α)) (u v : α), (u, v) ∈ P.image Prod.swap ↔ (v, u) ∈ P := by
    intro P u v
    rw [mem_image]
    constructor
    · rintro ⟨⟨c, d⟩, h1, h2⟩
      simp only [Prod.swap_prod_mk, Prod.mk.injEq] at h2
      rw [← h2.1, ← h2.2]; exact h1
    · exact fun h1 => ⟨(v, u), h1, rfl⟩
  obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hR)
  refine mem_coe.2 (mem_filter.2 ⟨mem_powerset.2 ?_, fun x hx => ?_⟩)
  · rintro ⟨u, v⟩ hp
    obtain ⟨h3, h4⟩ := mem_product.1 (mem_powerset.1 h1 ((hsw _ _ _).1 hp))
    exact mem_product.2 ⟨h4, h3⟩
  · have e1 : ((R.image Prod.swap).filter fun p => rk p.2 < rk x).image Prod.swap =
        R.filter fun p => rk p.1 < rk x := by
      ext ⟨u, v⟩
      rw [hsw, mem_filter, hsw, mem_filter]
    have e2 : (Y.filter fun y => (y, x) ∈ R.image Prod.swap) = Y.filter fun y => (x, y) ∈ R :=
      filter_congr fun y _ => hsw _ _ _
    show Bad x (((R.image Prod.swap).filter fun p => rk p.2 < rk x).image Prod.swap)
      (Y.filter fun y => (y, x) ∈ R.image Prod.swap)
    rw [e1, e2]; exact h2 x hx

theorem cols_chain' {α : Type*} [DecidableEq α] (X Y Xs : Finset α) (hXs : Xs ⊆ X) (rk : α → ℕ)
    (hrk : Set.InjOn rk (X : Set α)) (Bad : α → Finset (α × α) → Finset α → Prop)
    [∀ m Q S, Decidable (Bad m Q S)] (ρ : ℝ)
    (hρ : 0 ≤ ρ) (hB : ∀ x ∈ Xs, ∀ Q : Finset (α × α),
      ((Y.powerset.filter fun S => Bad x Q S).card : ℝ) ≤ 2 ^ Y.card * ρ)
    (G : Finset (Finset (α × α))) (hG : ∀ R ∈ G, R ⊆ X ×ˢ Y ∧ ∀ x ∈ Xs,
      Bad x (R.filter fun p => rk p.1 < rk x) (Y.filter fun y => (x, y) ∈ R)) :
    (G.card : ℝ) ≤ 2 ^ (X.card * Y.card) * ρ ^ Xs.card :=
  (Nat.cast_le.2 (card_le_card fun R hR =>
    mem_filter.2 ⟨mem_powerset.2 (hG R hR).1, (hG R hR).2⟩)).trans
    (cols_chain X Y Xs hXs rk hrk Bad ρ hρ hB)

end
end QGCF
