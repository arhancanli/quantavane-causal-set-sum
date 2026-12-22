import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic

/-! # Shared definitions (path sum over all partial orders on `Fin n`)

An order on `Fin n` is a finite set `r` of pairs, `(a, b) ∈ r` meaning `a < b` (same encoding as in
`../lean/QGCausSwitch.lean`). A quadruple of the text is a triple `(σ, A, H)`: `σ` a permutation
(position in a linear extension), `A` one side (the other side is `Aᶜ`), `H` the set of links inside a
side. All pairs are directed upwards. Every "event" is a predicate, its probability is a cardinality. -/

namespace QGCF
open Finset
open scoped Classical
noncomputable section

/-- A relation on `Fin n` as a finite set of ordered pairs. -/
abbrev Rel (n : ℕ) := Finset (Fin n × Fin n)

variable {n : ℕ}

/-! ## Orders, action -/

/-- Strict partial order. -/
def IsOrd (r : Rel n) : Prop :=
  (∀ a, (a, a) ∉ r) ∧ ∀ a b c, (a, b) ∈ r → (b, c) ∈ r → (a, c) ∈ r

/-- All strict partial orders on `Fin n` (labelled orders). -/
def orders (n : ℕ) : Finset (Rel n) := univ.filter IsOrd

/-- Naturally labelled orders: `x < y` in the order implies `x < y` as integers. -/
def nats (n : ℕ) : Finset (Rel n) := (orders n).filter fun r => ∀ a b, (a, b) ∈ r → a < b

/-- `U(v)`: the elements above `v`. -/
def Up (r : Rel n) (v : Fin n) : Finset (Fin n) := univ.filter fun w => (v, w) ∈ r
/-- `D(v)`: the elements below `v`. -/
def Dn (r : Rel n) (v : Fin n) : Finset (Fin n) := univ.filter fun w => (w, v) ∈ r
/-- `I(a,b)`: the elements strictly between. -/
def btw (r : Rel n) (a b : Fin n) : Finset (Fin n) := univ.filter fun z => (a, z) ∈ r ∧ (z, b) ∈ r
/-- `N_j`: related pairs with exactly `j` elements strictly between. -/
def Nj (r : Rel n) (j : ℕ) : ℕ := (r.filter fun p => (btw r p.1 p.2).card = j).card
/-- Related pairs with at least `K` elements strictly between (`∑_{j ≥ K} N_j`). -/
def Nge (r : Rel n) (K : ℕ) : ℕ := (r.filter fun p => K ≤ (btw r p.1 p.2).card).card
/-- The action (1) of the text. -/
def act (K : ℕ) (c : ℕ → ℝ) (cinf : ℝ) (r : Rel n) : ℝ :=
  ∑ j ∈ range K, c j * (Nj r j : ℝ) + cinf * (Nge r K : ℝ)

/-- Links (covering pairs). -/
def links (r : Rel n) : Rel n := r.filter fun p => btw r p.1 p.2 = ∅
/-- The link graph. -/
def linkGraph (r : Rel n) : SimpleGraph (Fin n) := SimpleGraph.fromRel fun a b => (a, b) ∈ links r

/-! ## Top, Low, Btm, switchable pairs -/

/-- `Top = {v : |U(v)| ≤ s}`. -/
def Top (s : ℝ) (r : Rel n) : Finset (Fin n) := univ.filter fun v => ((Up r v).card : ℝ) ≤ s
def Low (s : ℝ) (r : Rel n) : Finset (Fin n) := (Top s r)ᶜ
def Btm (s : ℝ) (r : Rel n) : Finset (Fin n) := univ.filter fun v => ((Dn r v).card : ℝ) ≤ s
/-- Restriction of `r` to a set. -/
def res (T : Finset (Fin n)) (r : Rel n) : Rel n := r.filter fun p => p.1 ∈ T ∧ p.2 ∈ T

/-- Condition (b1). -/
def Cb1 (K : ℕ) (r : Rel n) (E0 : Finset (Fin n)) (x m : Fin n) : Prop :=
  ∀ u, (u, x) ∈ r → K ≤ (btw r u m ∩ E0).card
/-- Condition (b2). -/
def Cb2 (K : ℕ) (r : Rel n) (E0 : Finset (Fin n)) (x m : Fin n) : Prop :=
  ∀ v, (m, v) ∈ r → K ≤ (btw r x v ∩ E0).card
/-- Condition (d). -/
def Cd (r : Rel n) (x m : Fin n) : Prop := ∀ y, ¬((x, y) ∈ r ∧ (y, m) ∈ r)
/-- Condition (e). -/
def Ce (s : ℝ) (r : Rel n) (E0 : Finset (Fin n)) (m : Fin n) : Prop := s < ((Dn r m ∩ E0).card : ℝ)
/-- Condition (f). -/
def Cf (s : ℝ) (r : Rel n) (E0 : Finset (Fin n)) (x : Fin n) : Prop := s < ((Up r x ∩ E0).card : ℝ)

/-- The switchable pairs `T(P)` for given `E1`, `E2` (`E0` is the rest). -/
def Tset (K : ℕ) (s : ℝ) (r : Rel n) (E1 E2 : Finset (Fin n)) : Rel n :=
  (E1 ×ˢ E2).filter fun p => Cb1 K r (E1 ∪ E2)ᶜ p.1 p.2 ∧ Cb2 K r (E1 ∪ E2)ᶜ p.1 p.2 ∧
    Cd r p.1 p.2 ∧ Ce s r (E1 ∪ E2)ᶜ p.2 ∧ Cf s r (E1 ∪ E2)ᶜ p.1

/-! ## The only outside result -/

/-- Balogh--Morris--Samotij, arXiv:1801.04584, Theorem 2.1 (containers for triangle-free graphs).
`n ≥ 1` is needed: for `n = 0` "fewer than `ε n ^ 3` triangles" would be false. -/
def ContainerThm : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∃ 𝒢 : Finset (SimpleGraph (Fin n)),
    (𝒢.card : ℝ) ≤ (n : ℝ) ^ (C * (n : ℝ) ^ (3 / 2 : ℝ)) ∧
    (∀ G ∈ 𝒢, ((G.cliqueSet 3).ncard : ℝ) < ε * (n : ℝ) ^ 3) ∧
    ∀ L : SimpleGraph (Fin n), L.CliqueFree 3 → ∃ G ∈ 𝒢, L ≤ G

/-! ## Constants (as in the text) -/

def ze : ℝ := 1 / 4000
def DD (K : ℕ) : ℝ := 2 * 10 ^ 7 * K
def be (K : ℕ) : ℝ := 1 / (32 * 10 ^ 12 * K)
def om (K : ℕ) : ℝ := 400 * be K
def ta (K : ℕ) : ℝ := 18 * be K
def de (K : ℕ) : ℝ := be K ^ 2 / 20
/-- The threshold `s = τ n`. -/
def sT (K n : ℕ) : ℝ := ta K * n

/-! ## Linear extension, sides, classes of orders -/

/-- `σ` gives the positions of a linear extension of `r`. -/
def LinExt (σ : Equiv.Perm (Fin n)) (r : Rel n) : Prop := ∀ a b, (a, b) ∈ r → σ a < σ b
/-- `A × Aᶜ`, each pair directed upwards along `σ`. -/
def cross (σ : Equiv.Perm (Fin n)) (A : Finset (Fin n)) : Rel n :=
  univ.filter fun p => σ p.1 < σ p.2 ∧ ¬(p.1 ∈ A ↔ p.2 ∈ A)
/-- `H`: links inside a side. -/
def Hin (A : Finset (Fin n)) (r : Rel n) : Rel n := (links r).filter fun p => (p.1 ∈ A ↔ p.2 ∈ A)
/-- `R`: links between the sides. -/
def Rout (A : Finset (Fin n)) (r : Rel n) : Rel n := (links r).filter fun p => ¬(p.1 ∈ A ↔ p.2 ∈ A)
/-- The orders represented by the quadruple `(σ, A, H)`. Replaces `P(𝔰, R)`: the map `r ↦ Rout A r`
is injective on this class (`QGCFLinks.cls_inj`), so no transitive closure is needed. -/
def Cls (σ : Equiv.Perm (Fin n)) (A : Finset (Fin n)) (H : Rel n) : Finset (Rel n) :=
  (orders n).filter fun r => LinExt σ r ∧ Hin A r = H

/-! ## Regular sets of pairs -/

/-- `R`-neighbours of `x` in `Q` above `x`. -/
def nUp (R : Rel n) (x : Fin n) (Q : Finset (Fin n)) : Finset (Fin n) := Q.filter fun y => (x, y) ∈ R
/-- `R`-neighbours of `y` in `Q` below `y`. -/
def nDn (R : Rel n) (y : Fin n) (Q : Finset (Fin n)) : Finset (Fin n) := Q.filter fun x => (x, y) ∈ R

/-- `R` is regular in `C` at scale `t`. Only rectangles `S × T ⊆ C` directed upwards are needed. -/
def Regular (t : ℝ) (C R : Rel n) : Prop :=
  ∀ S T : Finset (Fin n), S ×ˢ T ⊆ C → t ≤ S.card → t ≤ T.card →
    S.card * T.card ≤ 4 * (R ∩ S ×ˢ T).card

/-- Rich elements. -/
def richUp (R : Rel n) (S T : Finset (Fin n)) : Finset (Fin n) :=
  S.filter fun x => T.card ≤ 4 * (nUp R x T).card
def richDn (R : Rel n) (S T : Finset (Fin n)) : Finset (Fin n) :=
  T.filter fun y => S.card ≤ 4 * (nDn R y S).card

/-! ## Layers (Lemma 7) and configuration (Lemma 8) -/

structure Layers (K : ℕ) (σ : Equiv.Perm (Fin n)) (A L1 M L3 : Finset (Fin n)) : Prop where
  h1M : L1 ×ˢ M ⊆ cross σ A
  hM3 : M ×ˢ L3 ⊆ cross σ A
  h13 : ∀ a ∈ L1, ∀ b ∈ L3, σ a < σ b
  rest : (((L1 ∪ M ∪ L3)ᶜ.card : ℕ) : ℝ) ≤ 17 * be K * n
  cM : (1 / 2 - 14 * be K) * n ≤ M.card
  cM' : (M.card : ℝ) ≤ (1 / 2 + be K) * n
  c13 : (1 / 2 - 6 * be K) * n ≤ (L1.card : ℝ) + L3.card

/-- (C1), (C2): depends on `σ`, `A` only. -/
structure Config (σ : Equiv.Perm (Fin n)) (A Z X Y : Finset (Fin n)) : Prop where
  hZX : Z ×ˢ X ⊆ cross σ A
  hXY : X ×ˢ Y ⊆ cross σ A
  hZY : ∀ z ∈ Z, ∀ y ∈ Y, σ z < σ y
  cX : (n : ℝ) ≤ 5 * X.card
  cY : (n : ℝ) ≤ 5 * Y.card

/-- `B'` of (C4). -/
def Bp (K : ℕ) (r : Rel n) : Finset (Fin n) :=
  (Low (sT K n) r).filter fun v => ((Up r v ∩ Low (sT K n) r).card : ℝ) ≤ 351 * be K * n

/-- (C3). `W` is the complement of `Z ∪ X ∪ Y`. -/
structure C3 (K : ℕ) (r : Rel n) (Z X Y : Finset (Fin n)) : Prop where
  a : (((Z ∪ X ∪ Y)ᶜ.card : ℕ) : ℝ) + (Y \ Top (sT K n) r).card + (Top (sT K n) r \ Y).card
    ≤ 350 * be K * n
  b : ((X ∩ Top (sT K n) r).card : ℝ) ≤ be K * n
/-- (C4). -/
structure C4 (K : ℕ) (r : Rel n) (X : Finset (Fin n)) : Prop where
  a : ((Bp K r \ X).card : ℝ) ≤ om K * n
  b : ((X \ Bp K r).card : ℝ) ≤ om K * n

/-! ## Fair sets and the split rule (Section 4) -/

def WJ (K : ℕ) (r : Rel n) (J : Finset (Fin n)) : Finset (Fin n) := Bp K r ∩ J.biUnion (Up r)
def WJ' (K : ℕ) (r : Rel n) (J : Finset (Fin n)) : Finset (Fin n) :=
  Top (sT K n) r ∩ J.biUnion (Dn r)

structure Fair (K : ℕ) (r : Rel n) (E : Finset (Fin n)) : Prop where
  b1 : (Bp K r).card ≤ 4 * (Bp K r ∩ E).card
  b2 : (Bp K r).card ≤ 4 * (Bp K r \ E).card
  t1 : (Top (sT K n) r).card ≤ 4 * (Top (sT K n) r ∩ E).card
  t2 : (Top (sT K n) r).card ≤ 4 * (Top (sT K n) r \ E).card
  s1 : ∀ J ⊆ Low (sT K n) r, (J.card : ℝ) ≤ n / DD K → ze * n ≤ (WJ K r J).card →
    (WJ K r J).card ≤ 4 * (WJ K r J ∩ E).card
  s2 : ∀ J ⊆ Top (sT K n) r, (J.card : ℝ) ≤ n / DD K → ze * n ≤ (WJ' K r J).card →
    (WJ' K r J).card ≤ 4 * (WJ' K r J ∩ E).card

/-- "The first fair set in a fixed list": a choice that depends on the predicate `Fair K r` only. -/
def Ef (K : ℕ) (r : Rel n) : Finset (Fin n) := Classical.epsilon (Fair K r)
/-- The split rule. No case distinction is needed: `E1 ⊆ Low` and `E2 ⊆ Top` always. -/
def rE1 (K : ℕ) (r : Rel n) : Finset (Fin n) := Bp K r \ Ef K r
def rE2 (K : ℕ) (r : Rel n) : Finset (Fin n) := Top (sT K n) r \ Ef K r

/-! ## The exceptional events (Section 5) -/

/-- `ℬ₂` for the upper layer `Y`. -/
def Bad2 (K : ℕ) (σ : Equiv.Perm (Fin n)) (X Y : Finset (Fin n)) (R : Rel n) : Prop :=
  ∃ Ys ⊆ Y, be K * n ≤ Ys.card ∧ ∃ p : Fin n → Fin n,
    ((∀ m ∈ Ys, σ (p m) < σ m) ∨ (∀ m ∈ Ys, σ m < σ (p m))) ∧
    ∀ m ∈ Ys, p m ∈ Y ∧ X.card ≤ 4 * (nDn R (p m) X).card ∧ Disjoint (nDn R m X) (nDn R (p m) X)
/-- `ℬ₂` with `X` and `Y` exchanged. -/
def Bad2' (K : ℕ) (σ : Equiv.Perm (Fin n)) (X Y : Finset (Fin n)) (R : Rel n) : Prop :=
  ∃ Xs ⊆ X, be K * n ≤ Xs.card ∧ ∃ p : Fin n → Fin n,
    ((∀ x ∈ Xs, σ (p x) < σ x) ∨ (∀ x ∈ Xs, σ x < σ (p x))) ∧
    ∀ x ∈ Xs, p x ∈ X ∧ Y.card ≤ 4 * (nUp R (p x) Y).card ∧ Disjoint (nUp R x Y) (nUp R (p x) Y)
/-- `ℬ₃`. -/
def Bad3 (K : ℕ) (X Y : Finset (Fin n)) (R : Rel n) : Prop :=
  ∃ V : Finset (Fin n), (V.card : ℝ) ≤ om K * n ∧ ∃ S T : Fin n → Finset (Fin n),
    (∀ y ∈ V, S y ⊆ X ∧ T y ⊆ Y) ∧ 2 * om K * n ^ 2 ≤ (V.biUnion fun y => S y ×ˢ T y).card ∧
    Disjoint R (V.biUnion fun y => S y ×ˢ T y)
/-- The property (b4) of one element: `Nm` its neighbours, `S` the sets `S_u`. -/
def Pb4 (K : ℕ) (E : Finset (Fin n)) (S : Fin n → Finset (Fin n)) (Nm : Finset (Fin n)) : Prop :=
  ∃ J : Finset (Fin n), (J.card : ℝ) ≤ n / DD K ∧ ze * n / 8 ≤ (E ∩ J.biUnion S).card ∧
    ((Nm ∩ (E ∩ J.biUnion S)).card : ℝ) ≤ K * n / DD K
/-- `ℬ₄`, for given sets `S_u`. -/
def Bad4 (K : ℕ) (X Y : Finset (Fin n)) (S : Fin n → Finset (Fin n)) (R : Rel n) : Prop :=
  ∃ E ⊆ X, ∃ Ys ⊆ Y, be K * n ≤ Ys.card ∧ ∀ m ∈ Ys, Pb4 K E S (nDn R m X)
/-- `ℬ₅`, for given sets `S'_v`. -/
def Bad5 (K : ℕ) (X Y : Finset (Fin n)) (S : Fin n → Finset (Fin n)) (R : Rel n) : Prop :=
  ∃ E ⊆ Y, ∃ Xs ⊆ X, be K * n ≤ Xs.card ∧ ∀ x ∈ Xs, Pb4 K E S (nUp R x Y)

/-- `ℬ₂ ∪ ... ∪ ℬ₅` for an order `r`. -/
def BadEv (K : ℕ) (σ : Equiv.Perm (Fin n)) (A X Y : Finset (Fin n)) (r : Rel n) : Prop :=
  Bad2 K σ X Y (Rout A r) ∨ Bad2' K σ X Y (Rout A r) ∨ Bad3 K X Y (Rout A r) ∨
  Bad4 K X Y (fun u => Up r u ∩ X) (Rout A r) ∨ Bad5 K X Y (fun v => Dn r v ∩ Y) (Rout A r)
/-- `ℬ₁ ∪ ... ∪ ℬ₅`; the events 2 to 5 are used only if (C1), (C2) hold. -/
def BadAll (K : ℕ) (σ : Equiv.Perm (Fin n)) (A Z X Y : Finset (Fin n)) (r : Rel n) : Prop :=
  ¬Regular (be K * n) (cross σ A) (Rout A r) ∨ (Config σ A Z X Y ∧ BadEv K σ A X Y r)

/-- Everything known about an order outside the exceptional set (input of Section 6). -/
structure Nice (K : ℕ) (σ : Equiv.Perm (Fin n)) (A Z X Y : Finset (Fin n)) (r : Rel n) : Prop where
  ord : IsOrd r
  lin : LinExt σ r
  reg : Regular (be K * n) (cross σ A) (Rout A r)
  cfg : Config σ A Z X Y
  c3 : C3 K r Z X Y
  c4 : C4 K r X
  nb : ¬BadEv K σ A X Y r

/-- The bound `2 ^ (|C| - 2 δ n² - 3)` proved for each of the six events (`ℬ₂` counts twice). -/
def evB (K : ℕ) (C : Rel n) : ℝ := (2 : ℝ) ^ ((C.card : ℝ) - 2 * de K * (n : ℝ) ^ 2 - 3)

/-! ## The sets of Section 6 -/

/-- `Q°`: the elements of `Q` not comparable to any (other) element of `Qg`. -/
def Ao (r : Rel n) (Q Qg : Finset (Fin n)) : Finset (Fin n) :=
  Q.filter fun v => ∀ p ∈ Qg, (p, v) ∉ r ∧ (v, p) ∉ r
/-- `X₁ = X° ∩ E₁`. -/
def X1 (K : ℕ) (A X Y : Finset (Fin n)) (r : Rel n) (E : Finset (Fin n)) : Finset (Fin n) :=
  Ao r X (richUp (Rout A r) X Y) ∩ (Bp K r \ E)
/-- `Y₁ = Y° ∩ E₂`. -/
def Y1 (K : ℕ) (A X Y : Finset (Fin n)) (r : Rel n) (E : Finset (Fin n)) : Finset (Fin n) :=
  Ao r Y (richDn (Rout A r) X Y) ∩ (Top (sT K n) r \ E)
/-- `E₀`. -/
def E0 (K : ℕ) (r : Rel n) (E : Finset (Fin n)) : Finset (Fin n) :=
  ((Bp K r \ E) ∪ (Top (sT K n) r \ E))ᶜ

/-! ## Elementary facts -/

theorem card_split (S Q : Finset (Fin n)) : (S.card : ℝ) = (S \ Q).card + (S ∩ Q).card := by
  exact_mod_cast (card_sdiff_add_card_inter S Q).symm

theorem mem_Up {r : Rel n} {v w : Fin n} : w ∈ Up r v ↔ (v, w) ∈ r := by simp [Up]
theorem mem_Dn {r : Rel n} {v w : Fin n} : w ∈ Dn r v ↔ (w, v) ∈ r := by simp [Dn]
theorem mem_btw {r : Rel n} {a b z : Fin n} : z ∈ btw r a b ↔ (a, z) ∈ r ∧ (z, b) ∈ r := by
  simp [btw]
theorem mem_orders {r : Rel n} : r ∈ orders n ↔ IsOrd r := by simp [orders]
theorem mem_Top {s : ℝ} {r : Rel n} {v : Fin n} : v ∈ Top s r ↔ ((Up r v).card : ℝ) ≤ s := by
  simp [Top]
theorem mem_Low {s : ℝ} {r : Rel n} {v : Fin n} : v ∈ Low s r ↔ s < ((Up r v).card : ℝ) := by
  simp [Low, Top]
theorem mem_Btm {s : ℝ} {r : Rel n} {v : Fin n} : v ∈ Btm s r ↔ ((Dn r v).card : ℝ) ≤ s := by
  simp [Btm]
theorem mem_cross {σ : Equiv.Perm (Fin n)} {A : Finset (Fin n)} {a b : Fin n} :
    (a, b) ∈ cross σ A ↔ σ a < σ b ∧ ¬(a ∈ A ↔ b ∈ A) := by simp [cross]
theorem mem_links {r : Rel n} {a b : Fin n} :
    (a, b) ∈ links r ↔ (a, b) ∈ r ∧ ∀ y, ¬((a, y) ∈ r ∧ (y, b) ∈ r) := by
  simp only [links, mem_filter, eq_empty_iff_forall_notMem, mem_btw]
theorem mem_nUp {R : Rel n} {x y : Fin n} {Q : Finset (Fin n)} :
    y ∈ nUp R x Q ↔ y ∈ Q ∧ (x, y) ∈ R := by simp [nUp]
theorem mem_nDn {R : Rel n} {x y : Fin n} {Q : Finset (Fin n)} :
    x ∈ nDn R y Q ↔ x ∈ Q ∧ (x, y) ∈ R := by simp [nDn]
theorem mem_Rout {A : Finset (Fin n)} {r : Rel n} {a b : Fin n} :
    (a, b) ∈ Rout A r ↔ (a, b) ∈ links r ∧ ¬(a ∈ A ↔ b ∈ A) := by simp [Rout]
theorem mem_Hin {A : Finset (Fin n)} {r : Rel n} {a b : Fin n} :
    (a, b) ∈ Hin A r ↔ (a, b) ∈ links r ∧ (a ∈ A ↔ b ∈ A) := by simp [Hin]

/-- (V) of the text. -/
theorem Rout_V {A : Finset (Fin n)} {r : Rel n} {p q y : Fin n} (h : (p, q) ∈ Rout A r)
    (h1 : (p, y) ∈ r) (h2 : (y, q) ∈ r) : False := (mem_links.1 (mem_Rout.1 h).1).2 y ⟨h1, h2⟩
theorem Rout_r {A : Finset (Fin n)} {r : Rel n} {p q : Fin n} (h : (p, q) ∈ Rout A r) :
    (p, q) ∈ r := (mem_links.1 (mem_Rout.1 h).1).1
theorem Rout_sub {σ : Equiv.Perm (Fin n)} {A : Finset (Fin n)} {r : Rel n} (hl : LinExt σ r) :
    Rout A r ⊆ cross σ A := by
  rintro ⟨a, b⟩ h
  exact mem_cross.2 ⟨hl a b (Rout_r h), (mem_Rout.1 h).2⟩

theorem be_pos {K : ℕ} (hK : 1 ≤ K) : 0 < be K := by
  have : (1 : ℝ) ≤ K := by exact_mod_cast hK
  unfold be; positivity
theorem be_le {K : ℕ} (hK : 1 ≤ K) : be K ≤ 1 / (32 * 10 ^ 12) := by
  have : (1 : ℝ) ≤ K := by exact_mod_cast hK
  unfold be
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
/-- `ω D = ζ`. -/
theorem om_DD {K : ℕ} (hK : 1 ≤ K) : om K * DD K = ze := by
  have : (0 : ℝ) < K := by exact_mod_cast hK
  unfold om be DD ze; field_simp; norm_num
theorem DD_pos {K : ℕ} (hK : 1 ≤ K) : 0 < DD K := by
  have : (0 : ℝ) < K := by exact_mod_cast hK
  unfold DD; positivity
/-- `δ / 5 = (9.765625 * 10⁻³⁰) / K²`. -/
theorem de_eq {K : ℕ} (hK : 1 ≤ K) : de K / 5 = 9765625 / 10 ^ 36 / (K : ℝ) ^ 2 := by
  have : (0 : ℝ) < K := by exact_mod_cast hK
  unfold de be; field_simp; norm_num

end
end QGCF
