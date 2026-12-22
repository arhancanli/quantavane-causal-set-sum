import QGCFTools
import QGCFTail
import QGCFRows
import QGCFAsymp

/-! # Block (e): event `ℬ₂` (disjoint neighbourhoods of comparable elements), both layers -/

namespace QGCF
open Finset Filter
open scoped Classical
noncomputable section

variable {n : ℕ}

/-- One row: disjoint from a given set that has at least a quarter of `X`. -/
theorem b2_row {α : Type*} [DecidableEq α] (X T : Finset α) (hT : T ⊆ X) :
    ((X.powerset.filter fun S => X.card ≤ 4 * T.card ∧ Disjoint S T).card : ℝ) ≤
      2 ^ X.card * (2 : ℝ) ^ (-((X.card : ℝ) / 4)) := by
  by_cases h : X.card ≤ 4 * T.card
  · refine (card_mono_real fun S hS => ?_).trans ((miss_count X T hT).trans ?_)
    · exact mem_filter.2 ⟨(mem_filter.1 hS).1, (mem_filter.1 hS).2.2⟩
    · rw [← Real.rpow_natCast, ← Real.rpow_add two_pos]
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      have : (X.card : ℝ) ≤ 4 * T.card := by exact_mod_cast h
      linarith
  · rw [filter_eq_empty_iff.2 fun E _ k => h k.1, card_empty, Nat.cast_zero]
    positivity

theorem b2_mul {C : Rel n} {X Y Q : Finset (Fin n)} (hXY : X ×ˢ Y ⊆ C) (a : ℕ) :
    ((2 ^ (C.card - (X ×ˢ Y).card) : ℕ) : ℝ) *
      (2 ^ (X.card * Y.card) * ((2 : ℝ) ^ (-((Q.card : ℝ) / 4))) ^ a) =
      (2 : ℝ) ^ ((C.card : ℝ) - Q.card * a / 4) := by
  have h := card_le_card hXY
  rw [← card_product]
  push_cast
  rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel h, ← Real.rpow_natCast ((2 : ℝ) ^ _),
    ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast, ← Real.rpow_add two_pos]
  congr 1; ring

/-- `ℬ₂` for a fixed set `Ys` and a fixed map `p` that goes down in a rank `rk`. -/
theorem row_fixed {C : Rel n} {X Y Ys : Finset (Fin n)} (hXY : X ×ˢ Y ⊆ C) (hYs : Ys ⊆ Y)
    (p : Fin n → Fin n) (rk : Fin n → ℕ) (hrk : Function.Injective rk)
    (hp : ∀ m ∈ Ys, rk (p m) < rk m) :
    ((C.powerset.filter fun R => ∀ m ∈ Ys, p m ∈ Y ∧ X.card ≤ 4 * (nDn R (p m) X).card ∧
      Disjoint (nDn R m X) (nDn R (p m) X)).card : ℝ) ≤
      (2 : ℝ) ^ ((C.card : ℝ) - X.card * Ys.card / 4) := by
  by_cases hpY : ∀ m ∈ Ys, p m ∈ Y
  · have e : ∀ (R : Rel n), ∀ m ∈ Y, nDn (R ∩ X ×ˢ Y) m X = nDn R m X := by
      intro R m hm
      ext x
      rw [mem_nDn, mem_nDn]
      exact and_congr_right fun hx => ⟨fun k => (mem_inter.1 k).1,
        fun k => mem_inter.2 ⟨k, mem_product.2 ⟨hx, hm⟩⟩⟩
    have h1 : (C.powerset.filter fun R => ∀ m ∈ Ys, p m ∈ Y ∧ X.card ≤ 4 * (nDn R (p m) X).card ∧
        Disjoint (nDn R m X) (nDn R (p m) X)) ⊆ C.powerset.filter fun R =>
        (fun P : Rel n => ∀ m ∈ Ys, X.card ≤ 4 * (nDn P (p m) X).card ∧
          Disjoint (nDn P m X) (nDn P (p m) X)) (R ∩ X ×ˢ Y) := by
      intro R hR
      obtain ⟨h1, h2⟩ := mem_filter.1 hR
      refine mem_filter.2 ⟨h1, fun m hm => ?_⟩
      rw [e R _ (hYs hm), e R _ (hpY m hm)]
      exact (h2 m hm).2
    have h2 := powerset_restrict C (X ×ˢ Y) hXY
      (fun P : Rel n => ∀ m ∈ Ys, X.card ≤ 4 * (nDn P (p m) X).card ∧
          Disjoint (nDn P m X) (nDn P (p m) X))
    have h5 := (card_le_card h1).trans h2.le
    have h6 := rows_chain' X Y Ys hYs rk hrk.injOn
      (fun m Q S => X.card ≤ 4 * (nDn Q (p m) X).card ∧ Disjoint S (nDn Q (p m) X))
      ((2 : ℝ) ^ (-((X.card : ℝ) / 4))) (by positivity)
      (fun m _ Q => b2_row X (nDn Q (p m) X) (filter_subset _ _))
      ((X ×ˢ Y).powerset.filter fun P : Rel n => ∀ m ∈ Ys,
        X.card ≤ 4 * (nDn P (p m) X).card ∧ Disjoint (nDn P m X) (nDn P (p m) X)) (by
      intro R hR
      obtain ⟨h1, h2⟩ := mem_filter.1 hR
      refine ⟨mem_powerset.1 h1, fun m hm => ?_⟩
      have : nDn (R.filter fun q => rk q.2 < rk m) (p m) X = nDn R (p m) X := by
        ext x
        rw [mem_nDn, mem_nDn, mem_filter]
        exact and_congr_right fun _ => ⟨fun k => k.1, fun k => ⟨k, hp m hm⟩⟩
      show X.card ≤ 4 * (nDn (R.filter fun q => rk q.2 < rk m) (p m) X).card ∧
        Disjoint (nDn R m X) (nDn (R.filter fun q => rk q.2 < rk m) (p m) X)
      rw [this]
      exact h2 m hm)
    calc _ ≤ ((2 ^ (C.card - (X ×ˢ Y).card) * ((X ×ˢ Y).powerset.filter fun P : Rel n =>
          ∀ m ∈ Ys, X.card ≤ 4 * (nDn P (p m) X).card ∧
            Disjoint (nDn P m X) (nDn P (p m) X)).card : ℕ) : ℝ) := Nat.cast_le.2 h5
      _ ≤ ((2 ^ (C.card - (X ×ˢ Y).card) : ℕ) : ℝ) *
          (2 ^ (X.card * Y.card) * ((2 : ℝ) ^ (-((X.card : ℝ) / 4))) ^ Ys.card) := by
          rw [Nat.cast_mul]
          exact mul_le_mul_of_nonneg_left h6 (Nat.cast_nonneg _)
      _ = _ := b2_mul hXY _
  · obtain ⟨m, hm⟩ := not_forall.1 hpY
    obtain ⟨hm1, hm2⟩ := Classical.not_imp.1 hm
    rw [filter_eq_empty_iff.2 fun R _ k => hm2 (k m hm1).1, card_empty, Nat.cast_zero]
    positivity

/-- The same with the sides exchanged. -/
theorem col_fixed {C : Rel n} {X Y Xs : Finset (Fin n)} (hXY : X ×ˢ Y ⊆ C) (hXs : Xs ⊆ X)
    (p : Fin n → Fin n) (rk : Fin n → ℕ) (hrk : Function.Injective rk)
    (hp : ∀ m ∈ Xs, rk (p m) < rk m) :
    ((C.powerset.filter fun R => ∀ m ∈ Xs, p m ∈ X ∧ Y.card ≤ 4 * (nUp R (p m) Y).card ∧
      Disjoint (nUp R m Y) (nUp R (p m) Y)).card : ℝ) ≤
      (2 : ℝ) ^ ((C.card : ℝ) - Y.card * Xs.card / 4) := by
  by_cases hpY : ∀ m ∈ Xs, p m ∈ X
  · have e : ∀ (R : Rel n), ∀ m ∈ X, nUp (R ∩ X ×ˢ Y) m Y = nUp R m Y := by
      intro R m hm
      ext x
      rw [mem_nUp, mem_nUp]
      exact and_congr_right fun hx => ⟨fun k => (mem_inter.1 k).1,
        fun k => mem_inter.2 ⟨k, mem_product.2 ⟨hm, hx⟩⟩⟩
    have h1 : (C.powerset.filter fun R => ∀ m ∈ Xs, p m ∈ X ∧ Y.card ≤ 4 * (nUp R (p m) Y).card ∧
        Disjoint (nUp R m Y) (nUp R (p m) Y)) ⊆ C.powerset.filter fun R =>
        (fun P : Rel n => ∀ m ∈ Xs, Y.card ≤ 4 * (nUp P (p m) Y).card ∧
          Disjoint (nUp P m Y) (nUp P (p m) Y)) (R ∩ X ×ˢ Y) := by
      intro R hR
      obtain ⟨h1, h2⟩ := mem_filter.1 hR
      refine mem_filter.2 ⟨h1, fun m hm => ?_⟩
      rw [e R _ (hXs hm), e R _ (hpY m hm)]
      exact (h2 m hm).2
    have h2 := powerset_restrict C (X ×ˢ Y) hXY
      (fun P : Rel n => ∀ m ∈ Xs, Y.card ≤ 4 * (nUp P (p m) Y).card ∧
          Disjoint (nUp P m Y) (nUp P (p m) Y))
    have h5 := (card_le_card h1).trans h2.le
    have h6 := cols_chain' X Y Xs hXs rk hrk.injOn
      (fun m Q S => Y.card ≤ 4 * (nUp Q (p m) Y).card ∧ Disjoint S (nUp Q (p m) Y))
      ((2 : ℝ) ^ (-((Y.card : ℝ) / 4))) (by positivity)
      (fun m _ Q => b2_row Y (nUp Q (p m) Y) (filter_subset _ _))
      ((X ×ˢ Y).powerset.filter fun P : Rel n => ∀ m ∈ Xs,
        Y.card ≤ 4 * (nUp P (p m) Y).card ∧ Disjoint (nUp P m Y) (nUp P (p m) Y)) (by
      intro R hR
      obtain ⟨h1, h2⟩ := mem_filter.1 hR
      refine ⟨mem_powerset.1 h1, fun m hm => ?_⟩
      have : nUp (R.filter fun q => rk q.1 < rk m) (p m) Y = nUp R (p m) Y := by
        ext x
        rw [mem_nUp, mem_nUp, mem_filter]
        exact and_congr_right fun _ => ⟨fun k => k.1, fun k => ⟨k, hp m hm⟩⟩
      show Y.card ≤ 4 * (nUp (R.filter fun q => rk q.1 < rk m) (p m) Y).card ∧
        Disjoint (nUp R m Y) (nUp (R.filter fun q => rk q.1 < rk m) (p m) Y)
      rw [this]
      exact h2 m hm)
    calc _ ≤ ((2 ^ (C.card - (X ×ˢ Y).card) * ((X ×ˢ Y).powerset.filter fun P : Rel n =>
          ∀ m ∈ Xs, Y.card ≤ 4 * (nUp P (p m) Y).card ∧
            Disjoint (nUp P m Y) (nUp P (p m) Y)).card : ℕ) : ℝ) := Nat.cast_le.2 h5
      _ ≤ ((2 ^ (C.card - (X ×ˢ Y).card) : ℕ) : ℝ) *
          (2 ^ (X.card * Y.card) * ((2 : ℝ) ^ (-((Y.card : ℝ) / 4))) ^ Xs.card) := by
          rw [Nat.cast_mul]
          exact mul_le_mul_of_nonneg_left h6 (Nat.cast_nonneg _)
      _ = _ := b2_mul hXY _
  · obtain ⟨m, hm⟩ := not_forall.1 hpY
    obtain ⟨hm1, hm2⟩ := Classical.not_imp.1 hm
    rw [filter_eq_empty_iff.2 fun R _ k => hm2 (k m hm1).1, card_empty, Nat.cast_zero]
    positivity

/-- The union over `Ys`, `p` and the direction. -/
theorem ev2_arith {K : ℕ} (hK : 1 ≤ K) : ∀ᶠ n : ℕ in atTop, ∀ c : ℝ,
    (2 : ℝ) ^ n * ((n : ℝ) ^ n * 2) * (2 : ℝ) ^ (c - be K / 20 * (n : ℝ) ^ 2) ≤
      (2 : ℝ) ^ (c - 2 * de K * (n : ℝ) ^ 2 - 3) := by
  have hb := be_pos hK
  have hb1 := be_le hK
  have ha : 0 < be K / 20 - 2 * de K := by
    unfold de; norm_num at hb1; nlinarith
  filter_upwards [asymp 0 _ le_rfl ha] with n hn c
  rw [zero_mul, Real.rpow_zero, mul_one] at hn
  have h1 : (2 : ℝ) ^ n * 2 * 8 ≤ (2 : ℝ) ^ (10 * (n : ℝ) + 10) := by
    have : (2 : ℝ) ^ n * 2 * 8 = (2 : ℝ) ^ ((n : ℝ) + 4) := by
      rw [Real.rpow_add two_pos, Real.rpow_natCast]; norm_num; ring
    rw [this]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have h2 := (mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ n)).trans hn
  have h3 := mul_le_mul_of_nonneg_right h2
    (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (c - be K / 20 * (n : ℝ) ^ 2))
  rw [← Real.rpow_add two_pos] at h3
  have h4 : (2 : ℝ) ^ (c - 2 * de K * (n : ℝ) ^ 2 - 3) * 8 =
      (2 : ℝ) ^ ((be K / 20 - 2 * de K) * (n : ℝ) ^ 2 + (c - be K / 20 * (n : ℝ) ^ 2)) := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_add two_pos]
    congr 1; ring
  rw [← h4] at h3
  nlinarith

theorem rk_up_inj (σ : Equiv.Perm (Fin n)) : Function.Injective fun v => (σ v).val :=
  fun _ _ e => σ.injective (Fin.ext e)
theorem rk_dn_inj (σ : Equiv.Perm (Fin n)) : Function.Injective fun v => n - (σ v).val := by
  intro a b e
  have h1 := (σ a).isLt
  have h2 := (σ b).isLt
  have e : n - (σ a).val = n - (σ b).val := e
  exact σ.injective (Fin.ext (by omega))

theorem card_index (n : ℕ) :
    ((univ : Finset (Finset (Fin n) × (Fin n → Fin n) × Bool)).card : ℝ) =
      (2 : ℝ) ^ n * ((n : ℝ) ^ n * 2) := by
  rw [card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_finset, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_bool]
  push_cast; ring

theorem bad2_count {K : ℕ} (hK : 1 ≤ K) : ∀ᶠ n : ℕ in atTop,
    ∀ (σ : Equiv.Perm (Fin n)) (C : Rel n) (X Y : Finset (Fin n)), X ×ˢ Y ⊆ C →
      (n : ℝ) ≤ 5 * X.card → ((C.powerset.filter (Bad2 K σ X Y)).card : ℝ) ≤ evB K C := by
  filter_upwards [ev2_arith hK] with n har σ C X Y hXY hX
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hb0 : (0 : ℝ) ≤ be K * n := mul_nonneg (be_pos hK).le hn0
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (2 : ℝ) ^ ((C.card : ℝ) - be K / 20 * (n : ℝ) ^ 2) := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  have h1 := union_bound (univ : Finset (Finset (Fin n) × (Fin n → Fin n) × Bool)) C.powerset
    (fun q R => (q.1 ⊆ Y ∧ be K * n ≤ q.1.card ∧
        (if q.2.2 then ∀ m ∈ q.1, σ (q.2.1 m) < σ m else ∀ m ∈ q.1, σ m < σ (q.2.1 m))) ∧
      ∀ m ∈ q.1, q.2.1 m ∈ Y ∧ X.card ≤ 4 * (nDn R (q.2.1 m) X).card ∧
        Disjoint (nDn R m X) (nDn R (q.2.1 m) X)) M (by
    rintro ⟨Ys, p, d⟩ -
    by_cases hq : Ys ⊆ Y ∧ be K * n ≤ Ys.card ∧
        (if d then ∀ m ∈ Ys, σ (p m) < σ m else ∀ m ∈ Ys, σ m < σ (p m))
    · obtain ⟨q1, q2, q3⟩ := hq
      have hex : (2 : ℝ) ^ ((C.card : ℝ) - X.card * Ys.card / 4) ≤ M := by
        rw [hM]
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        have := mul_le_mul hX q2 hb0 (by positivity)
        nlinarith
      refine (card_mono_real (P := C.powerset.filter fun R => ∀ m ∈ Ys, p m ∈ Y ∧
        X.card ≤ 4 * (nDn R (p m) X).card ∧ Disjoint (nDn R m X) (nDn R (p m) X))
        fun R hR => ?_).trans (le_trans ?_ hex)
      · exact mem_filter.2 ⟨(mem_filter.1 hR).1, (mem_filter.1 hR).2.2⟩
      · cases d with
        | true =>
          exact row_fixed hXY q1 p _ (rk_up_inj σ) fun m hm => Fin.lt_def.1 (q3 m hm)
        | false =>
          refine row_fixed hXY q1 p _ (rk_dn_inj σ) fun m hm => ?_
          have h1 := Fin.lt_def.1 (q3 m hm)
          have h2 := (σ (p m)).isLt
          show n - (σ (p m)).val < n - (σ m).val
          omega
    · rw [filter_eq_empty_iff.2 fun E _ h => hq h.1, card_empty, Nat.cast_zero]
      exact hM0)
  refine le_trans (card_mono_real fun R hR => ?_) (h1.trans ?_)
  · obtain ⟨hR1, Ys, hYs, hc, p, hd, hm⟩ := mem_filter.1 hR
    rcases hd with hd | hd
    · exact mem_filter.2 ⟨hR1, (Ys, p, true), mem_univ _, ⟨hYs, hc, by simpa using hd⟩, hm⟩
    · exact mem_filter.2 ⟨hR1, (Ys, p, false), mem_univ _, ⟨hYs, hc, by simpa using hd⟩, hm⟩
  · rw [card_index, hM]; exact har _

theorem bad2'_count {K : ℕ} (hK : 1 ≤ K) : ∀ᶠ n : ℕ in atTop,
    ∀ (σ : Equiv.Perm (Fin n)) (C : Rel n) (X Y : Finset (Fin n)), X ×ˢ Y ⊆ C →
      (n : ℝ) ≤ 5 * Y.card → ((C.powerset.filter (Bad2' K σ X Y)).card : ℝ) ≤ evB K C := by
  filter_upwards [ev2_arith hK] with n har σ C X Y hXY hX
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hb0 : (0 : ℝ) ≤ be K * n := mul_nonneg (be_pos hK).le hn0
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (2 : ℝ) ^ ((C.card : ℝ) - be K / 20 * (n : ℝ) ^ 2) := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  have h1 := union_bound (univ : Finset (Finset (Fin n) × (Fin n → Fin n) × Bool)) C.powerset
    (fun q R => (q.1 ⊆ X ∧ be K * n ≤ q.1.card ∧
        (if q.2.2 then ∀ m ∈ q.1, σ (q.2.1 m) < σ m else ∀ m ∈ q.1, σ m < σ (q.2.1 m))) ∧
      ∀ m ∈ q.1, q.2.1 m ∈ X ∧ Y.card ≤ 4 * (nUp R (q.2.1 m) Y).card ∧
        Disjoint (nUp R m Y) (nUp R (q.2.1 m) Y)) M (by
    rintro ⟨Ys, p, d⟩ -
    by_cases hq : Ys ⊆ X ∧ be K * n ≤ Ys.card ∧
        (if d then ∀ m ∈ Ys, σ (p m) < σ m else ∀ m ∈ Ys, σ m < σ (p m))
    · obtain ⟨q1, q2, q3⟩ := hq
      have hex : (2 : ℝ) ^ ((C.card : ℝ) - Y.card * Ys.card / 4) ≤ M := by
        rw [hM]
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        have := mul_le_mul hX q2 hb0 (by positivity)
        nlinarith
      refine (card_mono_real (P := C.powerset.filter fun R => ∀ m ∈ Ys, p m ∈ X ∧
        Y.card ≤ 4 * (nUp R (p m) Y).card ∧ Disjoint (nUp R m Y) (nUp R (p m) Y))
        fun R hR => ?_).trans (le_trans ?_ hex)
      · exact mem_filter.2 ⟨(mem_filter.1 hR).1, (mem_filter.1 hR).2.2⟩
      · cases d with
        | true =>
          exact col_fixed hXY q1 p _ (rk_up_inj σ) fun m hm => Fin.lt_def.1 (q3 m hm)
        | false =>
          refine col_fixed hXY q1 p _ (rk_dn_inj σ) fun m hm => ?_
          have h1 := Fin.lt_def.1 (q3 m hm)
          have h2 := (σ (p m)).isLt
          show n - (σ (p m)).val < n - (σ m).val
          omega
    · rw [filter_eq_empty_iff.2 fun E _ h => hq h.1, card_empty, Nat.cast_zero]
      exact hM0)
  refine le_trans (card_mono_real fun R hR => ?_) (h1.trans ?_)
  · obtain ⟨hR1, Ys, hYs, hc, p, hd, hm⟩ := mem_filter.1 hR
    rcases hd with hd | hd
    · exact mem_filter.2 ⟨hR1, (Ys, p, true), mem_univ _, ⟨hYs, hc, by simpa using hd⟩, hm⟩
    · exact mem_filter.2 ⟨hR1, (Ys, p, false), mem_univ _, ⟨hYs, hc, by simpa using hd⟩, hm⟩
  · rw [card_index, hM]; exact har _

end
end QGCF
