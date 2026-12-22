import QGCausDefs
import Mathlib.Data.Fin.Tuple.Sort

/-! # Links determine the order; linear extensions; the classes `Cls σ A H` -/

namespace QGCF
open Finset
open scoped Classical
noncomputable section

variable {n : ℕ}

/-- Induction along intervals: a relation of `r` with a hereditary property `P` lies in `r'` if every
link of `r` with property `P` does. -/
theorem ind_links {r r' : Rel n} (hr : IsOrd r) (hr' : IsOrd r') (P : Fin n → Fin n → Prop)
    (h1 : ∀ a b, P a b → (a, b) ∈ links r → (a, b) ∈ r')
    (h2 : ∀ a b c, P a b → (a, c) ∈ r → (c, b) ∈ r → P a c ∧ P c b) :
    ∀ a b, P a b → (a, b) ∈ r → (a, b) ∈ r' := by
  have key : ∀ k : ℕ, ∀ a b, (btw r a b).card = k → P a b → (a, b) ∈ r → (a, b) ∈ r' := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro a b hk hP hab
      by_cases he : btw r a b = ∅
      · exact h1 a b hP (mem_filter.2 ⟨hab, he⟩)
      · obtain ⟨c, hc⟩ := nonempty_iff_ne_empty.2 he
        obtain ⟨hac, hcb⟩ := mem_btw.1 hc
        obtain ⟨p1, p2⟩ := h2 a b c hP hac hcb
        have l1 : (btw r a c).card < k := hk ▸ card_lt_card
          ⟨fun z hz => mem_btw.2 ⟨(mem_btw.1 hz).1, hr.2 _ _ _ (mem_btw.1 hz).2 hcb⟩,
            fun hs => hr.1 c (mem_btw.1 (hs hc)).2⟩
        have l2 : (btw r c b).card < k := hk ▸ card_lt_card
          ⟨fun z hz => mem_btw.2 ⟨hr.2 _ _ _ hac (mem_btw.1 hz).1, (mem_btw.1 hz).2⟩,
            fun hs => hr.1 c (mem_btw.1 (hs hc)).1⟩
        exact hr'.2 _ _ _ (ih _ l1 a c rfl p1 hac) (ih _ l2 c b rfl p2 hcb)
  exact fun a b => key _ a b rfl

theorem links_inj {r r' : Rel n} (hr : IsOrd r) (hr' : IsOrd r') (h : links r = links r') :
    r = r' := by
  apply Subset.antisymm
  · rintro ⟨a, b⟩ hab
    exact ind_links hr hr' (fun _ _ => True) (fun a b _ hl => (mem_links.1 (h ▸ hl)).1)
      (fun _ _ _ _ _ _ => ⟨trivial, trivial⟩) a b trivial hab
  · rintro ⟨a, b⟩ hab
    exact ind_links hr' hr (fun _ _ => True) (fun a b _ hl => (mem_links.1 (h.symm ▸ hl)).1)
      (fun _ _ _ _ _ _ => ⟨trivial, trivial⟩) a b trivial hab

theorem exists_linExt {r : Rel n} (hr : IsOrd r) : ∃ σ, LinExt σ r := by
  refine ⟨(Tuple.sort fun v => (Dn r v).card).symm, fun a b hab => ?_⟩
  by_contra hc
  have h1 := Tuple.monotone_sort (fun v => (Dn r v).card) (not_lt.1 hc)
  simp only [Function.comp, Equiv.apply_symm_apply] at h1
  have h2 : (Dn r a).card < (Dn r b).card := card_lt_card
    ⟨fun z hz => mem_Dn.2 (hr.2 _ _ _ (mem_Dn.1 hz) hab),
      fun hs => hr.1 a (mem_Dn.1 (hs (mem_Dn.2 hab)))⟩
  omega

theorem linkGraph_free {r : Rel n} (hr : IsOrd r) : (linkGraph r).CliqueFree 3 := by
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, -⟩ := SimpleGraph.is3Clique_iff.1 hs
  simp only [linkGraph, SimpleGraph.fromRel_adj] at hab hac hbc
  have key : ∀ x y z, (x, y) ∈ links r → (y, z) ∈ links r → (x, z) ∈ links r → False :=
    fun x y z h1 h2 h3 => (mem_links.1 h3).2 y ⟨(mem_links.1 h1).1, (mem_links.1 h2).1⟩
  have cyc : ∀ x y z, (x, y) ∈ links r → (y, z) ∈ links r → (z, x) ∈ links r → False :=
    fun x y z h1 h2 h3 => hr.1 x (hr.2 _ _ _ (mem_links.1 h1).1
      (hr.2 _ _ _ (mem_links.1 h2).1 (mem_links.1 h3).1))
  obtain ⟨-, hab⟩ := hab
  obtain ⟨-, hac⟩ := hac
  obtain ⟨-, hbc⟩ := hbc
  rcases hab with h1 | h1 <;> rcases hbc with h2 | h2 <;> rcases hac with h3 | h3
  · exact key a b c h1 h2 h3
  · exact cyc a b c h1 h2 h3
  · exact key a c b h3 h2 h1
  · exact key c a b h3 h1 h2
  · exact key b a c h1 h3 h2
  · exact key b c a h2 h3 h1
  · exact cyc b a c h1 h3 h2
  · exact key c b a h2 h1 h3

/-- `|Ω_n^nat| ≥ 2 ^ ⌊n²/4⌋`: all subsets of (first half) × (second half) are orders. -/
theorem card_nats_ge (n : ℕ) : (2 : ℝ) ^ ((n : ℝ) ^ 2 / 4 - 1) ≤ ((nats n).card : ℝ) := by
  obtain ⟨A, hAd⟩ : ∃ A : Finset (Fin n), A = univ.filter fun v => v.val < n / 2 := ⟨_, rfl⟩
  have hA : A.card = n / 2 := by
    have : A.image Fin.val = range (n / 2) := by
      ext i
      rw [mem_image, mem_range, hAd]
      constructor
      · rintro ⟨v, hv, rfl⟩; exact (mem_filter.1 hv).2
      · exact fun h => ⟨⟨i, by omega⟩, mem_filter.2 ⟨mem_univ _, h⟩, rfl⟩
    rw [← card_image_of_injective A Fin.val_injective, this, card_range]
  have h1 : (A ×ˢ Aᶜ).powerset ⊆ nats n := by
    intro r hr
    have hs := mem_powerset.1 hr
    refine mem_filter.2 ⟨mem_orders.2 ⟨fun a ha => ?_, fun a b c h1 h2 => ?_⟩, fun a b hab => ?_⟩
    · obtain ⟨h1, h2⟩ := mem_product.1 (hs ha)
      exact (mem_compl.1 h2) h1
    · exact absurd (mem_product.1 (hs h2)).1 (mem_compl.1 (mem_product.1 (hs h1)).2)
    · obtain ⟨h1, h2⟩ := mem_product.1 (hs hab)
      have h2 := mem_compl.1 h2
      rw [hAd] at h1 h2
      have h3 := (mem_filter.1 h1).2
      have h4 : ¬b.val < n / 2 := fun h => h2 (mem_filter.2 ⟨mem_univ _, h⟩)
      have h3 : a.val < n / 2 := h3
      exact Fin.lt_def.2 (by omega)
  have h2 := card_le_card h1
  rw [card_powerset, card_product, card_compl, Fintype.card_fin, hA] at h2
  have h3 : ((n : ℝ) ^ 2 / 4 - 1) ≤ ((n / 2 * (n - n / 2) : ℕ) : ℝ) := by
    rcases Nat.even_or_odd' n with ⟨k, hk | hk⟩
    · have e1 : n / 2 = k := by omega
      have e2 : n - n / 2 = k := by omega
      rw [e2, e1, hk]; push_cast; nlinarith
    · have e1 : n / 2 = k := by omega
      have e2 : n - n / 2 = k + 1 := by omega
      rw [e2, e1, hk]; push_cast; nlinarith
  calc (2 : ℝ) ^ ((n : ℝ) ^ 2 / 4 - 1) ≤ (2 : ℝ) ^ (((n / 2 * (n - n / 2) : ℕ) : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) h3
    _ = ((2 ^ (n / 2 * (n - n / 2)) : ℕ) : ℝ) := by rw [Real.rpow_natCast]; push_cast; rfl
    _ ≤ _ := by exact_mod_cast h2

theorem card_orders_ge (n : ℕ) : (2 : ℝ) ^ ((n : ℝ) ^ 2 / 4 - 1) ≤ ((orders n).card : ℝ) :=
  (card_nats_ge n).trans (by exact_mod_cast card_le_card (filter_subset _ _))

theorem card_side (A : Finset (Fin n)) : (A.card : ℝ) + Aᶜ.card = n := by
  have := card_add_card_compl A
  rw [Fintype.card_fin] at this
  exact_mod_cast this

theorem card_cross_le (σ : Equiv.Perm (Fin n)) (A : Finset (Fin n)) :
    ((cross σ A).card : ℝ) ≤ A.card * Aᶜ.card := by
  have h1 : (cross σ A).card ≤ (A ×ˢ Aᶜ).card := by
    refine card_le_card_of_injOn (fun p => if p.1 ∈ A then p else p.swap) ?_ ?_
    · rintro ⟨a, b⟩ hp
      obtain ⟨-, h2⟩ := mem_cross.1 (mem_coe.1 hp)
      by_cases ha : a ∈ A
      · have hb : b ∉ A := fun hb => h2 ⟨fun _ => hb, fun _ => ha⟩
        simp [ha, hb]
      · have hb : b ∈ A := by
          by_contra hb
          exact h2 ⟨fun h => absurd h ha, fun h => absurd h hb⟩
        simp [ha, hb]
    · rintro ⟨a, b⟩ hp ⟨a', b'⟩ hq e
      have h1 := (mem_cross.1 (mem_coe.1 hp)).1
      have h2 := (mem_cross.1 (mem_coe.1 hq)).1
      by_cases ha : a ∈ A <;> by_cases ha' : a' ∈ A <;>
        simp only [ha, ha', if_true, if_false, Prod.swap_prod_mk, Prod.mk.injEq] at e
      · rw [e.1, e.2]
      · rw [e.1, e.2] at h1; exact absurd h1 (not_lt.2 h2.le)
      · rw [← e.1, ← e.2] at h2; exact absurd h1 (not_lt.2 h2.le)
      · rw [e.1, e.2]
  rw [card_product] at h1; exact_mod_cast h1

theorem card_cross (σ : Equiv.Perm (Fin n)) (A : Finset (Fin n)) :
    ((cross σ A).card : ℝ) ≤ (n : ℝ) ^ 2 / 4 := by
  have h2 := card_side A
  have h3 := card_cross_le σ A
  nlinarith [sq_nonneg ((A.card : ℝ) - Aᶜ.card)]

theorem mem_Cls {σ : Equiv.Perm (Fin n)} {A : Finset (Fin n)} {H r : Rel n} :
    r ∈ Cls σ A H ↔ IsOrd r ∧ LinExt σ r ∧ Hin A r = H := by
  unfold Cls; rw [mem_filter, mem_orders]

/-- In a class the set `R` determines the order. -/
theorem cls_inj (σ : Equiv.Perm (Fin n)) (A : Finset (Fin n)) (H : Rel n) :
    Set.InjOn (Rout A) (Cls σ A H : Set (Rel n)) := by
  intro r hr r' hr' e
  obtain ⟨h1, -, h2⟩ := mem_Cls.1 (mem_coe.1 hr)
  obtain ⟨h3, -, h4⟩ := mem_Cls.1 (mem_coe.1 hr')
  refine links_inj h1 h3 ?_
  have k : ∀ q : Rel n, links q = Hin A q ∪ Rout A q := fun q => by
    ext ⟨a, b⟩
    rw [mem_union, mem_Hin, mem_Rout]
    tauto
  rw [k r, k r', h2, h4, e]

/-- Events that depend on `R` only: count subsets of `A × Aᶜ`. -/
theorem cls_transfer (σ : Equiv.Perm (Fin n)) (A : Finset (Fin n)) (H : Rel n) (B : Rel n → Prop)
    [DecidablePred B] :
    ((Cls σ A H).filter fun r => B (Rout A r)).card ≤ ((cross σ A).powerset.filter B).card := by
  refine card_le_card_of_injOn (Rout A) (fun r hr => ?_) fun r hr r' hr' e => ?_
  · obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hr)
    exact mem_coe.2 (mem_filter.2 ⟨mem_powerset.2 (Rout_sub (mem_Cls.1 h1).2.1), h2⟩)
  · exact cls_inj σ A H (mem_coe.2 (mem_filter.1 (mem_coe.1 hr)).1)
      (mem_coe.2 (mem_filter.1 (mem_coe.1 hr')).1) e

/-- `S_u = U(u) ∩ X` is determined by `R \ (X × Y)`. -/
theorem Up_fib {σ : Equiv.Perm (Fin n)} {A X Y : Finset (Fin n)} {H r r' : Rel n}
    (hXY : X ×ˢ Y ⊆ cross σ A) (hr : r ∈ Cls σ A H) (hr' : r' ∈ Cls σ A H)
    (e : Rout A r \ X ×ˢ Y = Rout A r' \ X ×ˢ Y) (u : Fin n) : Up r u ∩ X = Up r' u ∩ X := by
  have key : ∀ q q' : Rel n, q ∈ Cls σ A H → q' ∈ Cls σ A H →
      Rout A q \ X ×ˢ Y = Rout A q' \ X ×ˢ Y → Up q u ∩ X ⊆ Up q' u ∩ X := by
    intro q q' hq hq' e x hx
    obtain ⟨h1, l1, i1⟩ := mem_Cls.1 hq
    obtain ⟨h2, -, i2⟩ := mem_Cls.1 hq'
    obtain ⟨hx1, hx2⟩ := mem_inter.1 hx
    refine mem_inter.2 ⟨mem_Up.2 ?_, hx2⟩
    refine ind_links h1 h2 (fun _ b => ∀ y ∈ Y, σ b < σ y) (fun a b hP hl => ?_)
      (fun a b c hP hac hcb => ⟨fun y hy => (l1 c b hcb).trans (hP y hy), hP⟩) u x
      (fun y hy => (mem_cross.1 (hXY (mem_product.2 ⟨hx2, hy⟩))).1) (mem_Up.1 hx1)
    by_cases hs : (a ∈ A ↔ b ∈ A)
    · have : (a, b) ∈ Hin A q' := by rw [i2, ← i1]; exact mem_Hin.2 ⟨hl, hs⟩
      exact (mem_links.1 (mem_Hin.1 this).1).1
    · have : (a, b) ∈ Rout A q' \ X ×ˢ Y := by
        rw [← e]
        exact mem_sdiff.2 ⟨mem_Rout.2 ⟨hl, hs⟩, fun h => lt_irrefl _ (hP b (mem_product.1 h).2)⟩
      exact Rout_r (mem_sdiff.1 this).1
  exact Subset.antisymm (key r r' hr hr' e) (key r' r hr' hr e.symm)

/-- `S'_v = D(v) ∩ Y` is determined by `R \ (X × Y)`. -/
theorem Dn_fib {σ : Equiv.Perm (Fin n)} {A X Y : Finset (Fin n)} {H r r' : Rel n}
    (hXY : X ×ˢ Y ⊆ cross σ A) (hr : r ∈ Cls σ A H) (hr' : r' ∈ Cls σ A H)
    (e : Rout A r \ X ×ˢ Y = Rout A r' \ X ×ˢ Y) (v : Fin n) : Dn r v ∩ Y = Dn r' v ∩ Y := by
  have key : ∀ q q' : Rel n, q ∈ Cls σ A H → q' ∈ Cls σ A H →
      Rout A q \ X ×ˢ Y = Rout A q' \ X ×ˢ Y → Dn q v ∩ Y ⊆ Dn q' v ∩ Y := by
    intro q q' hq hq' e y hy
    obtain ⟨h1, l1, i1⟩ := mem_Cls.1 hq
    obtain ⟨h2, -, i2⟩ := mem_Cls.1 hq'
    obtain ⟨hy1, hy2⟩ := mem_inter.1 hy
    refine mem_inter.2 ⟨mem_Dn.2 ?_, hy2⟩
    refine ind_links h1 h2 (fun a _ => ∀ x ∈ X, σ x < σ a) (fun a b hP hl => ?_)
      (fun a b c hP hac hcb => ⟨hP, fun x hx => (hP x hx).trans (l1 a c hac)⟩) y v
      (fun x hx => (mem_cross.1 (hXY (mem_product.2 ⟨hx, hy2⟩))).1) (mem_Dn.1 hy1)
    by_cases hs : (a ∈ A ↔ b ∈ A)
    · have : (a, b) ∈ Hin A q' := by rw [i2, ← i1]; exact mem_Hin.2 ⟨hl, hs⟩
      exact (mem_links.1 (mem_Hin.1 this).1).1
    · have : (a, b) ∈ Rout A q' \ X ×ˢ Y := by
        rw [← e]
        exact mem_sdiff.2 ⟨mem_Rout.2 ⟨hl, hs⟩, fun h => lt_irrefl _ (hP a (mem_product.1 h).1)⟩
      exact Rout_r (mem_sdiff.1 this).1
  exact Subset.antisymm (key r r' hr hr' e) (key r' r hr' hr e.symm)

end
end QGCF
