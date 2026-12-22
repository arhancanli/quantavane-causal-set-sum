import QGCausAvg

/-! # The Switching Lemma with a threshold `s`

An order on a finite type `V` is a finite set `r` of pairs; `(a, b) ∈ r` means `a < b`. -/

namespace QGCaus
open Finset
open scoped symmDiff

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Strict partial order: irreflexive and transitive. -/
def IsOrd (r : Finset (V × V)) : Prop :=
  (∀ a, (a, a) ∉ r) ∧ ∀ a b c, (a, b) ∈ r → (b, c) ∈ r → (a, c) ∈ r

/-- `U(v)`: the elements above `v`. -/
def Up (r : Finset (V × V)) (v : V) : Finset V := univ.filter fun z => (v, z) ∈ r
/-- `D(v)`: the elements below `v`. -/
def Dn (r : Finset (V × V)) (v : V) : Finset V := univ.filter fun z => (z, v) ∈ r
/-- `Top = {v : |U(v)| ≤ s}`; `Low` is its complement. -/
noncomputable def topS (s : ℝ) (r : Finset (V × V)) : Finset V :=
  univ.filter fun v => ((Up r v).card : ℝ) ≤ s
/-- `Btm = {v : |D(v)| ≤ s}`. -/
noncomputable def btmS (s : ℝ) (r : Finset (V × V)) : Finset V :=
  univ.filter fun v => ((Dn r v).card : ℝ) ≤ s
/-- The order restricted to a set `A`. -/
def restr (r : Finset (V × V)) (A : Finset V) : Finset (V × V) :=
  r.filter fun p => p.1 ∈ A ∧ p.2 ∈ A
/-- The elements strictly between `a` and `b`. -/
def btw (r : Finset (V × V)) (a b : V) : Finset V := univ.filter fun z => (a, z) ∈ r ∧ (z, b) ∈ r
/-- `N r j`: number of related pairs with exactly `j` elements strictly between. -/
def N (r : Finset (V × V)) (j : ℕ) : ℕ := (r.filter fun p => (btw r p.1 p.2).card = j).card
/-- The action `∑_{j<K} c_j N_j + c_∞ · #(related pairs with at least K elements between)`. -/
def act (K : ℕ) (c : ℕ → ℝ) (ci : ℝ) (r : Finset (V × V)) : ℝ :=
  ∑ j ∈ range K, c j * N r j + ci * (r.filter fun p => K ≤ (btw r p.1 p.2).card).card

/-- A split rule: a function of the triple `(Top, P|Top, P|Low)` with `E1 ⊆ Low`, `E2 ⊆ Top`. -/
structure SplitRule (V : Type*) [Fintype V] [DecidableEq V] where
  E1 : Finset V → Finset (V × V) → Finset (V × V) → Finset V
  E2 : Finset V → Finset (V × V) → Finset (V × V) → Finset V
  E1_low : ∀ t a b, E1 t a b ⊆ tᶜ
  E2_top : ∀ t a b, E2 t a b ⊆ t

/-- The set `E1` chosen by the rule for the order `r`. -/
noncomputable def SplitRule.e1 (Q : SplitRule V) (s : ℝ) (r : Finset (V × V)) : Finset V :=
  Q.E1 (topS s r) (restr r (topS s r)) (restr r (topS s r)ᶜ)
/-- The set `E2` chosen by the rule for the order `r`. -/
noncomputable def SplitRule.e2 (Q : SplitRule V) (s : ℝ) (r : Finset (V × V)) : Finset V :=
  Q.E2 (topS s r) (restr r (topS s r)) (restr r (topS s r)ᶜ)
/-- `E0`: everything else. -/
noncomputable def SplitRule.e0 (Q : SplitRule V) (s : ℝ) (r : Finset (V × V)) : Finset V :=
  (Q.e1 s r ∪ Q.e2 s r)ᶜ

/-- The switchable pairs `T(r)`: conditions (b1), (b2), (d), (e), (f). -/
noncomputable def tset (Q : SplitRule V) (s : ℝ) (K : ℕ) (r : Finset (V × V)) : Finset (V × V) :=
  (Q.e1 s r ×ˢ Q.e2 s r).filter fun p =>
    (∀ u, (u, p.1) ∈ r → K ≤ (btw r u p.2 ∩ Q.e0 s r).card) ∧
    (∀ v, (p.2, v) ∈ r → K ≤ (btw r p.1 v ∩ Q.e0 s r).card) ∧
    (∀ y, ¬((p.1, y) ∈ r ∧ (y, p.2) ∈ r)) ∧
    s < ((Dn r p.2 ∩ Q.e0 s r).card : ℝ) ∧ s < ((Up r p.1 ∩ Q.e0 s r).card : ℝ)

theorem mem_tset {Q : SplitRule V} {s : ℝ} {K : ℕ} {r : Finset (V × V)} {x m : V} :
    (x, m) ∈ tset Q s K r ↔ (x ∈ Q.e1 s r ∧ m ∈ Q.e2 s r) ∧
    (∀ u, (u, x) ∈ r → K ≤ (btw r u m ∩ Q.e0 s r).card) ∧
    (∀ v, (m, v) ∈ r → K ≤ (btw r x v ∩ Q.e0 s r).card) ∧
    (∀ y, ¬((x, y) ∈ r ∧ (y, m) ∈ r)) ∧
    s < ((Dn r m ∩ Q.e0 s r).card : ℝ) ∧ s < ((Up r x ∩ Q.e0 s r).card : ℝ) := by
  unfold tset; rw [mem_filter, mem_product]

theorem mem_Up {r : Finset (V × V)} {v z : V} : z ∈ Up r v ↔ (v, z) ∈ r := by simp [Up]
theorem mem_Dn {r : Finset (V × V)} {v z : V} : z ∈ Dn r v ↔ (z, v) ∈ r := by simp [Dn]
theorem mem_topS {s : ℝ} {r : Finset (V × V)} {v : V} :
    v ∈ topS s r ↔ ((Up r v).card : ℝ) ≤ s := by simp [topS]
theorem mem_btmS {s : ℝ} {r : Finset (V × V)} {v : V} :
    v ∈ btmS s r ↔ ((Dn r v).card : ℝ) ≤ s := by simp [btmS]
theorem mem_btw {r : Finset (V × V)} {a b z : V} : z ∈ btw r a b ↔ (a, z) ∈ r ∧ (z, b) ∈ r := by
  simp [btw]
theorem mem_restr {r : Finset (V × V)} {A : Finset V} {p : V × V} :
    p ∈ restr r A ↔ p ∈ r ∧ p.1 ∈ A ∧ p.2 ∈ A := by unfold restr; rw [mem_filter]
theorem mem_e0 {Q : SplitRule V} {s : ℝ} {r : Finset (V × V)} {y : V} :
    y ∈ Q.e0 s r ↔ y ∉ Q.e1 s r ∧ y ∉ Q.e2 s r := by
  unfold SplitRule.e0; rw [mem_compl, mem_union, not_or]
theorem e1_low {Q : SplitRule V} {s : ℝ} {r : Finset (V × V)} {x : V} (h : x ∈ Q.e1 s r) :
    x ∉ topS s r := mem_compl.1 (Q.E1_low _ _ _ h)
theorem e2_top {Q : SplitRule V} {s : ℝ} {r : Finset (V × V)} {x : V} (h : x ∈ Q.e2 s r) :
    x ∈ topS s r := Q.E2_top _ _ _ h

/-- (b1), (b2) with `K ≥ 1` give one element of `E0` in between. -/
theorem exists_mid {K : ℕ} (hK : 0 < K) {r : Finset (V × V)} {a b : V} {E : Finset V}
    (h : K ≤ (btw r a b ∩ E).card) : ∃ z, (a, z) ∈ r ∧ (z, b) ∈ r := by
  obtain ⟨z, hz⟩ := card_pos.1 (hK.trans_le h)
  exact ⟨z, mem_btw.1 (mem_inter.1 hz).1⟩

theorem not_small {s : ℝ} {A B : Finset V} (h : s < ((A ∩ B).card : ℝ)) : ¬ ((A.card : ℝ) ≤ s) :=
  not_le.2 (h.trans_le (Nat.cast_le.2 (card_le_card inter_subset_left)))

/-- `r'` agrees with the order `r` except possibly at one switchable pair `(x, m)`. -/
theorem switch_aux {Q : SplitRule V} {s : ℝ} {K : ℕ} (hK : 0 < K) {r r' : Finset (V × V)}
    (hr : IsOrd r) {x m : V} (hT : (x, m) ∈ tset Q s K r)
    (h : ∀ p, p ≠ (x, m) → (p ∈ r' ↔ p ∈ r)) :
    IsOrd r' ∧ topS s r' = topS s r ∧ btmS s r' = btmS s r ∧
      (∀ A : Finset V, ¬ (x ∈ A ∧ m ∈ A) → restr r' A = restr r A) ∧
      tset Q s K r ⊆ tset Q s K r' := by
  obtain ⟨⟨hx, hm⟩, hb1, hb2, hd, he, hf⟩ := mem_tset.1 hT
  have hxL := e1_low hx
  have hmT := e2_top hm
  have hxm : x ≠ m := fun e => hxL (by rw [e]; exact hmT)
  have hl : ∀ a b, a ≠ x → ((a, b) ∈ r' ↔ (a, b) ∈ r) := fun a b ha =>
    h _ fun e => ha (congrArg Prod.fst e)
  have hq : ∀ a b, b ≠ m → ((a, b) ∈ r' ↔ (a, b) ∈ r) := fun a b hb =>
    h _ fun e => hb (congrArg Prod.snd e)
  have hE1 : ∀ z ∈ Q.e0 s r, z ≠ x := fun z hz e => (mem_e0.1 hz).1 (by rw [e]; exact hx)
  have hE2 : ∀ z ∈ Q.e0 s r, z ≠ m := fun z hz e => (mem_e0.1 hz).2 (by rw [e]; exact hm)
  have hU : ∀ v, Up r' v ∩ Q.e0 s r = Up r v ∩ Q.e0 s r := fun v => by
    ext z; rw [mem_inter, mem_inter, mem_Up, mem_Up]
    exact and_congr_left fun hz => hq v z (hE2 z hz)
  have hD : ∀ v, Dn r' v ∩ Q.e0 s r = Dn r v ∩ Q.e0 s r := fun v => by
    ext z; rw [mem_inter, mem_inter, mem_Dn, mem_Dn]
    exact and_congr_left fun hz => hl z v (hE1 z hz)
  have hB : ∀ a b, btw r' a b ∩ Q.e0 s r = btw r a b ∩ Q.e0 s r := fun a b => by
    ext z; rw [mem_inter, mem_inter, mem_btw, mem_btw]
    exact and_congr_left fun hz => and_congr (hq a z (hE2 z hz)) (hl z b (hE1 z hz))
  have hord : IsOrd r' := by
    refine ⟨fun a ha => ?_, fun a b c hab hbc => ?_⟩
    · by_cases hax : a = x
      · exact hr.1 a ((hq a a fun e => hxm (hax.symm.trans e)).1 ha)
      · exact hr.1 a ((hl a a hax).1 ha)
    · by_cases h1 : (a, b) = (x, m)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
        have hbc' := (hl b c hxm.symm).1 hbc
        obtain ⟨z, hz1, hz2⟩ := exists_mid hK (hb2 c hbc')
        exact (hq a c fun e => hr.1 b (by rw [e] at hbc'; exact hbc')).2 (hr.2 _ _ _ hz1 hz2)
      · have hab' := (h _ h1).1 hab
        by_cases h2 : (b, c) = (x, m)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
          obtain ⟨z, hz1, hz2⟩ := exists_mid hK (hb1 a hab')
          exact (hl a c fun e => hr.1 b (by rw [e] at hab'; exact hab')).2 (hr.2 _ _ _ hz1 hz2)
        · have hbc' := (h _ h2).1 hbc
          refine (h _ fun h3 => ?_).2 (hr.2 _ _ _ hab' hbc')
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3
          exact hd b ⟨hab', hbc'⟩
  have htop : topS s r' = topS s r := by
    ext v
    rw [mem_topS, mem_topS]
    by_cases hv : v = x
    · rw [hv]
      have hf' := hf
      rw [← hU] at hf'
      exact ⟨fun k => absurd k (not_small hf'), fun k => absurd k (not_small hf)⟩
    · have : Up r' v = Up r v := by ext z; rw [mem_Up, mem_Up]; exact hl v z hv
      rw [this]
  have hbtm : btmS s r' = btmS s r := by
    ext v
    rw [mem_btmS, mem_btmS]
    by_cases hv : v = m
    · rw [hv]
      have he' := he
      rw [← hD] at he'
      exact ⟨fun k => absurd k (not_small he'), fun k => absurd k (not_small he)⟩
    · have : Dn r' v = Dn r v := by ext z; rw [mem_Dn, mem_Dn]; exact hq z v hv
      rw [this]
  have hres : ∀ A : Finset V, ¬ (x ∈ A ∧ m ∈ A) → restr r' A = restr r A := fun A hA => by
    ext p
    rw [mem_restr, mem_restr]
    by_cases hp : p = (x, m)
    · rw [hp]; exact ⟨fun k => absurd k.2 hA, fun k => absurd k.2 hA⟩
    · rw [h p hp]
  refine ⟨hord, htop, hbtm, hres, ?_⟩
  have h1 := hres (topS s r) fun k => hxL k.1
  have h2 := hres (topS s r)ᶜ fun k => mem_compl.1 k.2 hmT
  have g1 : Q.e1 s r' = Q.e1 s r := by unfold SplitRule.e1; rw [htop, h1, h2]
  have g2 : Q.e2 s r' = Q.e2 s r := by unfold SplitRule.e2; rw [htop, h1, h2]
  have g0 : Q.e0 s r' = Q.e0 s r := by unfold SplitRule.e0; rw [g1, g2]
  rintro ⟨x', m'⟩ hp
  obtain ⟨⟨hx', hm'⟩, hb1', hb2', hd', he', hf'⟩ := mem_tset.1 hp
  have hx'm : x' ≠ m := fun e => e1_low hx' (by rw [e]; exact hmT)
  have hm'x : m' ≠ x := fun e => hxL (by rw [← e]; exact e2_top hm')
  refine mem_tset.2 ?_
  rw [g1, g2, g0, hD, hU]
  refine ⟨⟨hx', hm'⟩, fun u hu => ?_, fun v hv => ?_, fun y hy => ?_, he', hf'⟩
  · rw [hB]; exact hb1' u ((hq u x' hx'm).1 hu)
  · rw [hB]; exact hb2' v ((hl m' v hm'x).1 hv)
  · obtain ⟨k1, k2⟩ := hy
    by_cases c1 : (x', y) = (x, m)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj c1
      obtain ⟨z, hz⟩ := exists_mid hK (hb2 m' ((hl y m' hxm.symm).1 k2))
      exact hd' z hz
    · have k1' := (h _ c1).1 k1
      by_cases c2 : (y, m') = (x, m)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj c2
        obtain ⟨z, hz⟩ := exists_mid hK (hb1 x' k1')
        exact hd' z hz
      · exact hd' y ⟨k1', (h _ c2).1 k2⟩

/-- The weight of one related pair in the action. -/
def wt (K : ℕ) (c : ℕ → ℝ) (ci : ℝ) (r : Finset (V × V)) (p : V × V) : ℝ :=
  if (btw r p.1 p.2).card < K then c (btw r p.1 p.2).card else ci

theorem act_eq (K : ℕ) (c : ℕ → ℝ) (ci : ℝ) (r : Finset (V × V)) :
    act K c ci r = ∑ p ∈ r, wt K c ci r p := by
  have A : ∑ j ∈ range K, c j * (N r j : ℝ) =
      ∑ p ∈ r, if (btw r p.1 p.2).card < K then c (btw r p.1 p.2).card else 0 := by
    simp only [N, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, mul_sum,
      mul_ite, mul_one, mul_zero]
    rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_ite_eq]
    by_cases hj : (btw r p.1 p.2).card < K <;> simp [hj]
  have B : ci * ((r.filter fun p => K ≤ (btw r p.1 p.2).card).card : ℝ) =
      ∑ p ∈ r, if K ≤ (btw r p.1 p.2).card then ci else 0 := by
    simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, mul_sum,
      mul_ite, mul_one, mul_zero]
  unfold act
  rw [A, B, ← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  unfold wt
  by_cases hj : (btw r p.1 p.2).card < K
  · rw [if_pos hj, if_pos hj, if_neg (not_le.2 hj), add_zero]
  · rw [if_neg hj, if_neg hj, if_pos (not_lt.1 hj), zero_add]

theorem act_split {K : ℕ} (hK : 0 < K) (c : ℕ → ℝ) (ci : ℝ) {r : Finset (V × V)} {x m : V}
    (hd : ∀ y, ¬((x, y) ∈ r ∧ (y, m) ∈ r)) :
    act K c ci r =
      ∑ p ∈ r.erase (x, m), wt K c ci r p + (if (x, m) ∈ r then c 0 else 0) := by
  have h0 : wt K c ci r (x, m) = c 0 := by
    have : btw r x m = ∅ := by
      ext z; rw [mem_btw]; exact ⟨fun k => absurd k (hd z), fun k => absurd k (notMem_empty z)⟩
    simp [wt, this, hK]
  rw [act_eq]
  split_ifs with hm
  · rw [← h0, sum_erase_add _ _ hm]
  · rw [erase_eq_of_notMem hm, add_zero]

theorem wt_big {K : ℕ} {c : ℕ → ℝ} {ci : ℝ} {r : Finset (V × V)} {a b : V} {E : Finset V}
    (h : K ≤ (btw r a b ∩ E).card) : wt K c ci r (a, b) = ci := by
  have h' : ¬ (btw r a b).card < K := not_lt.2 (h.trans (card_le_card inter_subset_left))
  unfold wt; exact if_neg h'

/-- **Switching Lemma, one pair.** -/
theorem switch (Q : SplitRule V) (s : ℝ) {K : ℕ} (hK : 0 < K) (c : ℕ → ℝ) (ci : ℝ)
    {r : Finset (V × V)} (hr : IsOrd r) {e : V × V} (he : e ∈ tset Q s K r) :
    IsOrd (r ∆ {e}) ∧ topS s (r ∆ {e}) = topS s r ∧ btmS s (r ∆ {e}) = btmS s r ∧
      restr (r ∆ {e}) (topS s r) = restr r (topS s r) ∧
      restr (r ∆ {e}) (topS s r)ᶜ = restr r (topS s r)ᶜ ∧
      tset Q s K (r ∆ {e}) = tset Q s K r ∧
      act K c ci (r ∆ {e}) = act K c ci r + (if e ∈ r then -c 0 else c 0) := by
  obtain ⟨x, m⟩ := e
  obtain ⟨r', hr'⟩ : ∃ r', r' = r ∆ {(x, m)} := ⟨_, rfl⟩
  rw [← hr']
  have h : ∀ p, p ≠ (x, m) → (p ∈ r' ↔ p ∈ r) := fun p hp => by simp [hr', mem_symmDiff, hp]
  have hflip : (x, m) ∈ r' ↔ (x, m) ∉ r := by simp [hr', mem_symmDiff]
  obtain ⟨h1, h2, h3, h4, h5⟩ := switch_aux hK hr he h
  have he' := h5 he
  have h6 := (switch_aux hK h1 he' fun p hp => (h p hp).symm).2.2.2.2
  obtain ⟨⟨hx, hm⟩, hb1, hb2, hd, -, -⟩ := mem_tset.1 he
  obtain ⟨-, hb1', hb2', hd', -, -⟩ := mem_tset.1 he'
  have hxL := e1_low hx
  have hmT := e2_top hm
  have hxm : x ≠ m := fun e => hxL (by rw [e]; exact hmT)
  refine ⟨h1, h2, h3, h4 _ fun k => hxL k.1, h4 _ fun k => mem_compl.1 k.2 hmT,
    h6.antisymm h5, ?_⟩
  have hux : ∀ u, (u, x) ∈ r' ↔ (u, x) ∈ r := fun u => h _ fun e => hxm (congrArg Prod.snd e)
  have hmv : ∀ v, (m, v) ∈ r' ↔ (m, v) ∈ r := fun v => h _ fun e => hxm (congrArg Prod.fst e).symm
  have herase : r'.erase (x, m) = r.erase (x, m) := by
    ext p; rw [mem_erase, mem_erase]; exact and_congr_right fun hp => h p hp
  have hsum : ∑ p ∈ r'.erase (x, m), wt K c ci r' p = ∑ p ∈ r.erase (x, m), wt K c ci r p := by
    rw [herase]
    refine sum_congr rfl fun p _ => ?_
    obtain ⟨u, v⟩ := p
    by_cases c1 : v = m ∧ (u, x) ∈ r
    · obtain ⟨hv, hu⟩ := c1
      rw [hv, wt_big (hb1 u hu), wt_big (hb1' u ((hux u).2 hu))]
    · by_cases c2 : u = x ∧ (m, v) ∈ r
      · obtain ⟨hu, hv⟩ := c2
        rw [hu, wt_big (hb2 v hv), wt_big (hb2' v ((hmv v).2 hv))]
      · have : btw r' u v = btw r u v := by
          ext z
          rw [mem_btw, mem_btw]
          by_cases d1 : (u, z) = (x, m)
          · obtain ⟨hu, hz⟩ := Prod.mk.inj d1
            rw [hz, hmv v]
            exact ⟨fun k => absurd ⟨hu, k.2⟩ c2, fun k => absurd ⟨hu, k.2⟩ c2⟩
          · rw [h _ d1]
            by_cases d2 : (z, v) = (x, m)
            · obtain ⟨hz, hv⟩ := Prod.mk.inj d2
              rw [hz]
              exact ⟨fun k => absurd ⟨hv, k.1⟩ c1, fun k => absurd ⟨hv, k.1⟩ c1⟩
            · rw [h _ d2]
        have e : ∀ q : Finset (V × V), wt K c ci q (u, v) =
          if (btw q u v).card < K then c (btw q u v).card else ci := fun _ => rfl
        rw [e, e, this]
  rw [act_split hK c ci hd, act_split hK c ci hd', hsum]
  by_cases hmem : (x, m) ∈ r
  · simp [hmem, hflip]
  · simp [hmem, hflip]

/-- **Switching Lemma (Lemma 2 of the paper).** `F` any subset of `T(P)`. -/
theorem switch_set (Q : SplitRule V) (s : ℝ) {K : ℕ} (hK : 0 < K) (c : ℕ → ℝ) (ci : ℝ)
    {r : Finset (V × V)} (hr : IsOrd r) {F : Finset (V × V)} (hF : F ⊆ tset Q s K r) :
    IsOrd (r ∆ F) ∧ topS s (r ∆ F) = topS s r ∧ btmS s (r ∆ F) = btmS s r ∧
      restr (r ∆ F) (topS s r) = restr r (topS s r) ∧
      restr (r ∆ F) (topS s r)ᶜ = restr r (topS s r)ᶜ ∧
      tset Q s K (r ∆ F) = tset Q s K r ∧
      act K c ci (r ∆ F) - act K c ci r = c 0 * (((F \ r).card : ℝ) - ((F ∩ r).card : ℝ)) := by
  classical
  have H : ∀ r' ∈ (univ : Finset (Finset (V × V))).filter (fun r' => IsOrd r' ∧
      topS s r' = topS s r ∧ btmS s r' = btmS s r ∧ restr r' (topS s r) = restr r (topS s r) ∧
      restr r' (topS s r)ᶜ = restr r (topS s r)ᶜ), ∀ e ∈ tset Q s K r',
      r' ∆ {e} ∈ (univ : Finset (Finset (V × V))).filter (fun r' => IsOrd r' ∧
        topS s r' = topS s r ∧ btmS s r' = btmS s r ∧ restr r' (topS s r) = restr r (topS s r) ∧
        restr r' (topS s r)ᶜ = restr r (topS s r)ᶜ) ∧
      tset Q s K (r' ∆ {e}) = tset Q s K r' ∧
      act K c ci (r' ∆ {e}) = act K c ci r' + (if e ∈ r' then -c 0 else c 0) := by
    intro r' hr' e he
    obtain ⟨-, g1, g2, g3, g4, g5⟩ := mem_filter.1 hr'
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := switch Q s hK c ci g1 he
    rw [g2] at h4 h5
    exact ⟨mem_filter.2 ⟨mem_univ _, h1, h2.trans g2, h3.trans g3, h4.trans g4, h5.trans g5⟩,
      h6, h7⟩
  obtain ⟨h1, h2, h3⟩ := cube (T := tset Q s K) (S := act K c ci) (c := c 0) H
    (mem_filter.2 ⟨mem_univ _, hr, rfl, rfl, rfl, rfl⟩) F hF
  obtain ⟨-, g1, g2, g3, g4, g5⟩ := mem_filter.1 h1
  refine ⟨g1, g2, g3, g4, g5, h2, ?_⟩
  have a1 : F.filter (· ∈ r) = F ∩ r := by ext e; rw [mem_filter, mem_inter]
  have a2 : F.filter (¬ · ∈ r) = F \ r := by ext e; rw [mem_filter, mem_sdiff]
  rw [h3, sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, a1, a2]
  ring

end QGCaus
#print axioms QGCaus.switch_set
