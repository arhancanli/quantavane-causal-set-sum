import QGCausSwitch

/-! # The bound for a class of orders closed under switching, and the case of all orders -/

namespace QGCaus
open Finset Complex
open scoped symmDiff

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- One-sided bound for the members of `C` whose `Top` and `Btm` satisfy a condition `φ`. -/
theorem cube_sum (Q : SplitRule V) (s : ℝ) {K : ℕ} (hK : 0 < K) (c : ℕ → ℝ) (ci b : ℝ)
    (A : Finset (V × V)) (C : Finset (Finset (V × V))) (hC : ∀ P ∈ C, IsOrd P)
    (hA : ∀ P ∈ C, ∀ F ⊆ tset Q s K P ∩ A, P ∆ F ∈ C)
    (φ : Finset V → Finset V → Prop) [∀ t u, Decidable (φ t u)] :
    ‖∑ P ∈ C.filter (fun P => φ (topS s P) (btmS s P)), cexp (I * b * act K c ci P)‖ ≤
      ∑ P ∈ C.filter (fun P => φ (topS s P) (btmS s P)),
        |Real.cos (b * c 0 / 2)| ^ (tset Q s K P ∩ A).card := by
  refine norm_sum_exp_le (T := fun P => tset Q s K P ∩ A) (S := act K c ci) (c := c 0)
    (fun P hP e he => ?_) b
  obtain ⟨hP, hφ⟩ := mem_filter.1 hP
  obtain ⟨h1, h2, h3, -, -, h6, h7⟩ := switch Q s hK c ci (hC P hP) (mem_inter.1 he).1
  refine ⟨mem_filter.2 ⟨hA P hP {e} (singleton_subset_iff.2 he), ?_⟩, congrArg (· ∩ A) h6, h7⟩
  show φ (topS s (P ∆ {e})) (btmS s (P ∆ {e}))
  rw [h2, h3]; exact hφ

/-- **Proposition 3 of the paper.** `C` a class of orders closed under switching inside `A`, `ρ` a
bijection of `C` that keeps the action and exchanges the sizes of `Top` and `Btm`. -/
theorem cube_bound (Q : SplitRule V) (s : ℝ) {K : ℕ} (hK : 0 < K) (c : ℕ → ℝ) (ci b : ℝ)
    (A : Finset (V × V)) (C : Finset (Finset (V × V))) (hC : ∀ P ∈ C, IsOrd P)
    (hA : ∀ P ∈ C, ∀ F ⊆ tset Q s K P ∩ A, P ∆ F ∈ C)
    (ρ : Finset (V × V) → Finset (V × V)) (hρ : Set.BijOn ρ (C : Set (Finset (V × V))) C)
    (hS : ∀ P ∈ C, act K c ci (ρ P) = act K c ci P)
    (hT : ∀ P ∈ C, (topS s (ρ P)).card = (btmS s P).card)
    (hB : ∀ P ∈ C, (btmS s (ρ P)).card = (topS s P).card) :
    ‖∑ P ∈ C, cexp (I * b * act K c ci P)‖ ≤
      2 * ∑ P ∈ C.filter (fun P => (btmS s P).card ≤ (topS s P).card),
        |Real.cos (b * c 0 / 2)| ^ (tset Q s K P ∩ A).card := by
  have e1 := sum_filter_add_sum_filter_not C (fun P => (btmS s P).card ≤ (topS s P).card)
    fun P => cexp (I * b * act K c ci P)
  have e2 : ∑ P ∈ C.filter (fun P => ¬ (btmS s P).card ≤ (topS s P).card),
      cexp (I * b * act K c ci P) =
      ∑ P ∈ C.filter (fun P => (btmS s P).card < (topS s P).card),
        cexp (I * b * act K c ci P) := by
    refine sum_nbij ρ (fun P hP => ?_) (fun P hP P' hP' e => ?_) (fun P hP => ?_)
      (fun P hP => ?_)
    · obtain ⟨h1, h2⟩ := mem_filter.1 hP
      refine mem_filter.2 ⟨mem_coe.1 (hρ.mapsTo (mem_coe.2 h1)), ?_⟩
      rw [hT P h1, hB P h1]; exact not_le.1 h2
    · exact hρ.injOn (mem_coe.2 (mem_filter.1 (mem_coe.1 hP)).1)
        (mem_coe.2 (mem_filter.1 (mem_coe.1 hP')).1) e
    · obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hP)
      obtain ⟨P', h3, h4⟩ := hρ.surjOn (mem_coe.2 h1)
      have h3' := mem_coe.1 h3
      refine ⟨P', mem_coe.2 (mem_filter.2 ⟨h3', ?_⟩), h4⟩
      rw [← h4, hT P' h3', hB P' h3'] at h2
      exact not_le.2 h2
    · rw [hS P (mem_filter.1 hP).1]
  have b1 := cube_sum Q s hK c ci b A C hC hA (fun t u => u.card ≤ t.card)
  have b2 := cube_sum Q s hK c ci b A C hC hA (fun t u => u.card < t.card)
  have b3 : ∑ P ∈ C.filter (fun P => (btmS s P).card < (topS s P).card),
        |Real.cos (b * c 0 / 2)| ^ (tset Q s K P ∩ A).card ≤
      ∑ P ∈ C.filter (fun P => (btmS s P).card ≤ (topS s P).card),
        |Real.cos (b * c 0 / 2)| ^ (tset Q s K P ∩ A).card := by
    refine sum_le_sum_of_subset_of_nonneg (fun P hP => ?_) fun P _ _ => by positivity
    obtain ⟨h1, h2⟩ := mem_filter.1 hP
    exact mem_filter.2 ⟨h1, le_of_lt h2⟩
  rw [← e1, e2, two_mul]
  exact (norm_add_le _ _).trans (add_le_add b1 (b2.trans b3))

/-! ### Reversal, combined with a relabelling `σ` -/

/-- `a < b` in `rev σ r` iff `σ⁻¹ b < σ⁻¹ a` in `r`. -/
def rev (σ : V ≃ V) (r : Finset (V × V)) : Finset (V × V) := r.image fun p => (σ p.2, σ p.1)

theorem mem_rev {σ : V ≃ V} {r : Finset (V × V)} {a b : V} :
    (a, b) ∈ rev σ r ↔ (σ.symm b, σ.symm a) ∈ r := by
  unfold rev
  rw [mem_image]
  constructor
  · rintro ⟨⟨u, v⟩, h, e⟩
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    rw [← e1, ← e2, Equiv.symm_apply_apply, Equiv.symm_apply_apply]; exact h
  · intro h; exact ⟨(σ.symm b, σ.symm a), h, by simp⟩

theorem isOrd_rev (σ : V ≃ V) {r : Finset (V × V)} (h : IsOrd r) : IsOrd (rev σ r) :=
  ⟨fun a ha => h.1 _ (mem_rev.1 ha), fun _ _ _ h1 h2 =>
    mem_rev.2 (h.2 _ _ _ (mem_rev.1 h2) (mem_rev.1 h1))⟩

theorem rev_rev (σ : V ≃ V) (r : Finset (V × V)) : rev σ.symm (rev σ r) = r := by
  ext ⟨a, b⟩; rw [mem_rev, mem_rev]; simp

theorem card_Up_rev (σ : V ≃ V) (r : Finset (V × V)) (v : V) :
    (Up (rev σ r) v).card = (Dn r (σ.symm v)).card := by
  have : Up (rev σ r) v = (Dn r (σ.symm v)).map σ.toEmbedding := by
    ext z; rw [mem_Up, mem_rev, mem_map_equiv, mem_Dn]
  rw [this, card_map]

theorem card_Dn_rev (σ : V ≃ V) (r : Finset (V × V)) (v : V) :
    (Dn (rev σ r) v).card = (Up r (σ.symm v)).card := by
  have : Dn (rev σ r) v = (Up r (σ.symm v)).map σ.toEmbedding := by
    ext z; rw [mem_Dn, mem_rev, mem_map_equiv, mem_Up]
  rw [this, card_map]

theorem card_topS_rev (σ : V ≃ V) (s : ℝ) (r : Finset (V × V)) :
    (topS s (rev σ r)).card = (btmS s r).card := by
  have : topS s (rev σ r) = (btmS s r).map σ.toEmbedding := by
    ext v; rw [mem_topS, card_Up_rev, mem_map_equiv, mem_btmS]
  rw [this, card_map]

theorem card_btmS_rev (σ : V ≃ V) (s : ℝ) (r : Finset (V × V)) :
    (btmS s (rev σ r)).card = (topS s r).card := by
  have : btmS s (rev σ r) = (topS s r).map σ.toEmbedding := by
    ext v; rw [mem_btmS, card_Dn_rev, mem_map_equiv, mem_topS]
  rw [this, card_map]

theorem act_rev (σ : V ≃ V) (K : ℕ) (c : ℕ → ℝ) (ci : ℝ) (r : Finset (V × V)) :
    act K c ci (rev σ r) = act K c ci r := by
  have inj : Function.Injective fun p : V × V => (σ p.2, σ p.1) := fun p q e => by
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    exact Prod.ext (σ.injective e2) (σ.injective e1)
  rw [act_eq, act_eq]
  refine (sum_image (f := wt K c ci (rev σ r)) inj.injOn).trans (sum_congr rfl fun p _ => ?_)
  have : btw (rev σ r) (σ p.2) (σ p.1) = (btw r p.1 p.2).map σ.toEmbedding := by
    ext z
    rw [mem_btw, mem_rev, mem_rev, mem_map_equiv, mem_btw, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply]
    exact and_comm
  have h : (btw (rev σ r) (σ p.2) (σ p.1)).card = (btw r p.1 p.2).card := by rw [this, card_map]
  show (if (btw (rev σ r) (σ p.2) (σ p.1)).card < K
    then c (btw (rev σ r) (σ p.2) (σ p.1)).card else ci) = wt K c ci r p
  rw [h]; rfl

/-- `cube_bound` with `ρ` a reversal combined with a relabelling. -/
theorem cube_bound_rev (Q : SplitRule V) (s : ℝ) {K : ℕ} (hK : 0 < K) (c : ℕ → ℝ) (ci b : ℝ)
    (A : Finset (V × V)) (C : Finset (Finset (V × V))) (hC : ∀ P ∈ C, IsOrd P)
    (hA : ∀ P ∈ C, ∀ F ⊆ tset Q s K P ∩ A, P ∆ F ∈ C) (σ : V ≃ V)
    (h1 : ∀ P ∈ C, rev σ P ∈ C) (h2 : ∀ P ∈ C, rev σ.symm P ∈ C) :
    ‖∑ P ∈ C, cexp (I * b * act K c ci P)‖ ≤
      2 * ∑ P ∈ C.filter (fun P => (btmS s P).card ≤ (topS s P).card),
        |Real.cos (b * c 0 / 2)| ^ (tset Q s K P ∩ A).card := by
  refine cube_bound Q s hK c ci b A C hC hA (rev σ) ⟨fun P hP => ?_, fun P _ P' _ e => ?_,
    fun P hP => ?_⟩ (fun P _ => act_rev σ K c ci P) (fun P _ => card_topS_rev σ s P)
    fun P _ => card_btmS_rev σ s P
  · exact mem_coe.2 (h1 P (mem_coe.1 hP))
  · rw [← rev_rev σ P, ← rev_rev σ P']; exact congrArg _ e
  · exact ⟨rev σ.symm P, mem_coe.2 (h2 P (mem_coe.1 hP)), rev_rev σ.symm P⟩

/-! ### All orders -/

open Classical in
/-- All partial orders on `V`. -/
noncomputable def orders (V : Type*) [Fintype V] [DecidableEq V] : Finset (Finset (V × V)) :=
  univ.filter IsOrd

theorem mem_orders {r : Finset (V × V)} : r ∈ orders V ↔ IsOrd r := by simp [orders]

theorem orders_closed (Q : SplitRule V) (s : ℝ) {K : ℕ} (hK : 0 < K) (P : Finset (V × V))
    (hP : P ∈ orders V) (F : Finset (V × V)) (hF : F ⊆ tset Q s K P) : P ∆ F ∈ orders V :=
  mem_orders.2 (switch_set Q s hK (fun _ => 0) 0 (mem_orders.1 hP) hF).1

/-- **All labelled orders**, `A` = everything, `ρ` = order reversal. -/
theorem orders_bound (Q : SplitRule V) (s : ℝ) {K : ℕ} (hK : 0 < K) (c : ℕ → ℝ) (ci b : ℝ) :
    ‖∑ P ∈ orders V, cexp (I * b * act K c ci P)‖ ≤
      2 * ∑ P ∈ (orders V).filter (fun P => (btmS s P).card ≤ (topS s P).card),
        |Real.cos (b * c 0 / 2)| ^ (tset Q s K P).card := by
  have h := cube_bound_rev Q s hK c ci b univ (orders V) (fun P hP => mem_orders.1 hP)
    (fun P hP F hF => orders_closed Q s hK P hP F (hF.trans inter_subset_left)) (Equiv.refl V)
    (fun P hP => mem_orders.2 (isOrd_rev _ (mem_orders.1 hP)))
    fun P hP => mem_orders.2 (isOrd_rev _ (mem_orders.1 hP))
  simpa only [inter_univ] using h

/-- The one-sided form for all labelled orders: every order counted once, no factor 2. -/
theorem orders_bound_one (Q : SplitRule V) (s : ℝ) {K : ℕ} (hK : 0 < K) (c : ℕ → ℝ) (ci b : ℝ) :
    ‖∑ P ∈ orders V, cexp (I * b * act K c ci P)‖ ≤
      ∑ P ∈ orders V, |Real.cos (b * c 0 / 2)| ^ (tset Q s K P).card := by
  refine norm_sum_exp_le (T := tset Q s K) (S := act K c ci) (c := c 0) (fun P hP e he => ?_) b
  obtain ⟨h1, -, -, -, -, h6, h7⟩ := switch Q s hK c ci (mem_orders.1 hP) he
  exact ⟨mem_orders.2 h1, h6, h7⟩

end QGCaus
#print axioms QGCaus.cube_bound
#print axioms QGCaus.orders_bound
#print axioms QGCaus.orders_bound_one
