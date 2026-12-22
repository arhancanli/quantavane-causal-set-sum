import QGCFStruct
import QGCFConfig
import QGCFFair
import QGCFEvents
import QGCFCount
import QGCFCube

/-! # Block (g): the theorem for labelled orders -/

namespace QGCF
open Finset Filter
open scoped Classical
noncomputable section

variable {n : ℕ}

/-- The exceptional set `𝒳_n`; outside it there are many switchable pairs. -/
theorem exceptional (hC : ContainerThm) {K : ℕ} (hK : 1 ≤ K) : ∀ᶠ n : ℕ in atTop,
    ∃ 𝒳 : Finset (Rel n), (𝒳.card : ℝ) ≤ 2 * (2 : ℝ) ^ ((1 / 4 - de K / 5) * (n : ℝ) ^ 2) ∧
      ∀ r ∈ orders n, r ∉ 𝒳 → (Btm (sT K n) r).card ≤ (Top (sT K n) r).card →
        ∀ σ, LinExt σ r → (n : ℝ) ^ 2 ≤ 700 * (((Tset K (sT K n) r (rE1 K r) (rE2 K r)).filter
          fun p => σ p.1 < σ p.2).card : ℝ) := by
  filter_upwards [struct hC hK, exists_config hK, bad_total hK, count_pairs hK, exists_fair hK,
    eventually_ge_atTop 1] with n hS hCfg hBad hCnt hFair hn
  obtain ⟨𝒮, 𝒳0, h𝒮, h𝒳0, hsz, hrep⟩ := hS
  choose! Z X Y hZXY using hCfg
  let Xs : Equiv.Perm (Fin n) × Finset (Fin n) × Rel n → Finset (Rel n) := fun q =>
    (Cls q.1 q.2.1 q.2.2).filter (BadAll K q.1 q.2.1 (Z q.1 q.2.1) (X q.1 q.2.1) (Y q.1 q.2.1))
  have hde : 0 ≤ de K * (n : ℝ) ^ 2 := by unfold de; positivity
  refine ⟨𝒳0 ∪ 𝒮.biUnion Xs, ?_, ?_⟩
  · have h1 : ∀ q ∈ 𝒮, ((Xs q).card : ℝ) ≤
        (2 : ℝ) ^ ((n : ℝ) ^ 2 / 4 - 2 * de K * (n : ℝ) ^ 2) := fun q _ =>
      (hBad _ _ _ _ _ _).trans (Real.rpow_le_rpow_of_exponent_le one_le_two
        (by linarith [card_cross q.1 q.2.1]))
    have h2 : ((𝒮.biUnion Xs).card : ℝ) ≤
        𝒮.card * (2 : ℝ) ^ ((n : ℝ) ^ 2 / 4 - 2 * de K * (n : ℝ) ^ 2) := by
      calc ((𝒮.biUnion Xs).card : ℝ) ≤ ((∑ q ∈ 𝒮, (Xs q).card : ℕ) : ℝ) := by
            exact_mod_cast card_biUnion_le
        _ = ∑ q ∈ 𝒮, ((Xs q).card : ℝ) := by push_cast; rfl
        _ ≤ ∑ _q ∈ 𝒮, (2 : ℝ) ^ ((n : ℝ) ^ 2 / 4 - 2 * de K * (n : ℝ) ^ 2) := sum_le_sum h1
        _ = _ := by rw [sum_const, nsmul_eq_mul]
    have h3 : 𝒮.card * (2 : ℝ) ^ ((n : ℝ) ^ 2 / 4 - 2 * de K * (n : ℝ) ^ 2) ≤
        (2 : ℝ) ^ ((1 / 4 - de K / 5) * (n : ℝ) ^ 2) := by
      calc 𝒮.card * (2 : ℝ) ^ ((n : ℝ) ^ 2 / 4 - 2 * de K * (n : ℝ) ^ 2)
          ≤ (2 : ℝ) ^ (de K * (n : ℝ) ^ 2) *
            (2 : ℝ) ^ ((n : ℝ) ^ 2 / 4 - 2 * de K * (n : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right h𝒮 (by positivity)
        _ = (2 : ℝ) ^ (de K * (n : ℝ) ^ 2 + ((n : ℝ) ^ 2 / 4 - 2 * de K * (n : ℝ) ^ 2)) :=
            (Real.rpow_add two_pos _ _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    have h4 : ((𝒳0 ∪ 𝒮.biUnion Xs).card : ℝ) ≤ 𝒳0.card + (𝒮.biUnion Xs).card := by
      exact_mod_cast card_union_le _ _
    linarith
  · intro r hr hrX hbt σ hσ
    rw [mem_union, not_or] at hrX
    have ho := mem_orders.1 hr
    obtain ⟨A, hA⟩ := hrep r hr hrX.1 σ hσ
    have hcls : r ∈ Cls σ A (Hin A r) := mem_Cls.2 ⟨ho, hσ, rfl⟩
    have hnb : ¬BadAll K σ A (Z σ A) (X σ A) (Y σ A) r := fun hb =>
      hrX.2 (mem_biUnion.2 ⟨(σ, A, Hin A r), hA, mem_filter.2 ⟨hcls, hb⟩⟩)
    unfold BadAll at hnb
    rw [not_or, not_not] at hnb
    obtain ⟨hreg, hnb⟩ := hnb
    obtain ⟨hs1, hs2⟩ := hsz _ hA
    obtain ⟨c1, c3, c4⟩ := hZXY σ A hs1 hs2 r ho hσ hreg hbt
    have hN : Nice K σ A (Z σ A) (X σ A) (Y σ A) r :=
      ⟨ho, hσ, hreg, c1, c3, c4, fun hb => hnb ⟨c1, hb⟩⟩
    have hz : ze * (n : ℝ) ≤ (n : ℝ) / 5 - om K * n := by
      have h1 := be_le hK
      have h2 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have h3 : ze ≤ 1 / 5 - om K := by unfold ze om; norm_num at h1 ⊢; linarith
      calc ze * (n : ℝ) ≤ (1 / 5 - om K) * n := mul_le_mul_of_nonneg_right h3 h2
        _ = _ := by ring
    have hF : Fair K r (Ef K r) := Classical.epsilon_spec
      (hFair r (hz.trans (size_Bp hK hN)) (hz.trans (size_Top hK hN)))
    exact hCnt σ A _ _ _ r _ hN hF

/-- The last step, for a family `𝒞` of orders with at least `2 ^ (n²/4 - 1)` members. -/
theorem assemble {K : ℕ} (hK : 1 ≤ K) {𝒳 𝒞 : Finset (Rel n)} {t : Rel n → ℕ} {Zn θ : ℝ}
    (hX : (𝒳.card : ℝ) ≤ 2 * (2 : ℝ) ^ ((1 / 4 - de K / 5) * (n : ℝ) ^ 2))
    (h3 : 3 * (n : ℝ) + 3 ≤ 765625 / 10 ^ 36 / (K : ℝ) ^ 2 * (n : ℝ) ^ 2)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hZ : Zn ≤ 2 * ∑ r ∈ 𝒞.filter (fun r => (Btm (sT K n) r).card ≤ (Top (sT K n) r).card),
      θ ^ t r)
    (hcnt : ∀ r ∈ 𝒞, r ∉ 𝒳 → (Btm (sT K n) r).card ≤ (Top (sT K n) r).card →
      (n : ℝ) ^ 2 ≤ 700 * (t r : ℝ))
    (hlow : (2 : ℝ) ^ ((n : ℝ) ^ 2 / 4 - 1) ≤ (𝒞.card : ℝ)) :
    Zn ≤ ((2 : ℝ) ^ (-(9 / 10 ^ 30) * (n : ℝ) ^ 2 / (K : ℝ) ^ 2) +
      2 * θ ^ ((n : ℝ) ^ 2 / 800)) * (𝒞.card : ℝ) := by
  refine hZ.trans ?_
  have hp : 0 ≤ θ ^ ((n : ℝ) ^ 2 / 800) := Real.rpow_nonneg hθ0 _
  have hterm : ∀ r ∈ 𝒞.filter fun r => (Btm (sT K n) r).card ≤ (Top (sT K n) r).card,
      θ ^ t r ≤ (if r ∈ 𝒳 then (1 : ℝ) else 0) + θ ^ ((n : ℝ) ^ 2 / 800) := by
    intro r hr
    obtain ⟨h1, h2⟩ := mem_filter.1 hr
    split_ifs with hrX
    · have := pow_le_one₀ (n := t r) hθ0 hθ1
      linarith
    · rw [zero_add, ← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_ge' hθ0 hθ1 (by positivity) ?_
      have h4 := hcnt r h1 hrX h2
      linarith [sq_nonneg (n : ℝ)]
  have hsum : ∑ r ∈ 𝒞.filter (fun r => (Btm (sT K n) r).card ≤ (Top (sT K n) r).card),
      θ ^ t r ≤ 𝒳.card + 𝒞.card * θ ^ ((n : ℝ) ^ 2 / 800) := by
    refine (sum_le_sum hterm).trans ?_
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_boole]
    refine add_le_add ?_ (mul_le_mul_of_nonneg_right ?_ hp)
    · exact_mod_cast card_le_card fun r hr => (mem_filter.1 hr).2
    · exact_mod_cast card_le_card (filter_subset _ _)
  have hpow : 2 * (𝒳.card : ℝ) ≤
      (2 : ℝ) ^ (-(9 / 10 ^ 30) * (n : ℝ) ^ 2 / (K : ℝ) ^ 2) * 𝒞.card := by
    have e1 : (4 : ℝ) * (2 : ℝ) ^ ((1 / 4 - de K / 5) * (n : ℝ) ^ 2) ≤
        (2 : ℝ) ^ (-(9 / 10 ^ 30) * (n : ℝ) ^ 2 / (K : ℝ) ^ 2) *
          (2 : ℝ) ^ ((n : ℝ) ^ 2 / 4 - 1) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_add two_pos,
        ← Real.rpow_add two_pos]
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      obtain ⟨w, hw⟩ : ∃ w : ℝ, w = (n : ℝ) ^ 2 / (K : ℝ) ^ 2 := ⟨_, rfl⟩
      have t1 : de K / 5 * (n : ℝ) ^ 2 = 9765625 / 10 ^ 36 * w := by
        rw [de_eq hK, hw]; ring
      have t2 : -(9 / 10 ^ 30) * (n : ℝ) ^ 2 / (K : ℝ) ^ 2 = -(9 / 10 ^ 30) * w := by
        rw [hw]; ring
      have t3 : 765625 / 10 ^ 36 / (K : ℝ) ^ 2 * (n : ℝ) ^ 2 = 765625 / 10 ^ 36 * w := by
        rw [hw]; ring
      have t4 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      rw [t3] at h3
      rw [t2, sub_mul, t1]
      norm_num at h3 ⊢
      linarith
    have e2 := mul_le_mul_of_nonneg_left hlow
      (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-(9 / 10 ^ 30) * (n : ℝ) ^ 2 / (K : ℝ) ^ 2))
    linarith
  linarith

/-- **Theorem 1 for labelled orders and for naturally labelled orders.** The path sum over all partial
orders on `n` points is at most `2 ^ (-9e-30 n²/K²) + 2 |cos (b c₀ / 2)| ^ (n²/800)` times the number of
orders, for all `n ≥ n₀(K)`, all `b`, `c`, `c_∞`; the same for the naturally labelled orders. The
container theorem is the only hypothesis. -/
theorem path_sum_le (hC : ContainerThm) {K : ℕ} (hK : 1 ≤ K) :
    ∃ n0 : ℕ, ∀ n ≥ n0, ∀ (b cinf : ℝ) (c : ℕ → ℝ),
      ‖∑ r ∈ orders n, Complex.exp (Complex.I * b * act K c cinf r)‖ ≤
        ((2 : ℝ) ^ (-(9 / 10 ^ 30) * (n : ℝ) ^ 2 / (K : ℝ) ^ 2) +
          2 * |Real.cos (b * c 0 / 2)| ^ ((n : ℝ) ^ 2 / 800)) * ((orders n).card : ℝ) ∧
      ‖∑ r ∈ nats n, Complex.exp (Complex.I * b * act K c cinf r)‖ ≤
        ((2 : ℝ) ^ (-(9 / 10 ^ 30) * (n : ℝ) ^ 2 / (K : ℝ) ^ 2) +
          2 * |Real.cos (b * c 0 / 2)| ^ ((n : ℝ) ^ 2 / 800)) * ((nats n).card : ℝ) := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have ha : (0 : ℝ) < 765625 / 10 ^ 36 / (K : ℝ) ^ 2 := by positivity
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 ((exceptional hC hK).and (ev_quad _ 3 ha))
  refine ⟨n0, fun n hn b cinf c => ?_⟩
  obtain ⟨⟨𝒳, hX, hcnt⟩, h3⟩ := hn0 n hn
  have hθ0 : 0 ≤ |Real.cos (b * c 0 / 2)| := abs_nonneg _
  have hθ1 : |Real.cos (b * c 0 / 2)| ≤ 1 := Real.abs_cos_le_one _
  constructor
  · refine assemble hK hX h3 hθ0 hθ1 (cube_bound (n := n) hK (sT K n) (rE1 K) (rE2 K) (rE1_low K)
      (rE2_top K) (rule_inv K) c cinf b) (fun r hr hrX hbt => ?_) (card_orders_ge n)
    obtain ⟨σ, hσ⟩ := exists_linExt (mem_orders.1 hr)
    have h4 := hcnt r hr hrX hbt σ hσ
    have h5 := card_mono_real (filter_subset (fun p : Fin n × Fin n => σ p.1 < σ p.2)
      (Tset K (sT K n) r (rE1 K r) (rE2 K r)))
    linarith
  · refine assemble hK hX h3 hθ0 hθ1 (cube_bound_nat (n := n) hK (sT K n) (rE1 K) (rE2 K)
      (rE1_low K) (rE2_top K) (rule_inv K) c cinf b) (fun r hr hrX hbt => ?_) (card_nats_ge n)
    obtain ⟨h1, h2⟩ := mem_filter.1 hr
    exact hcnt r h1 hrX hbt (Equiv.refl _) fun a b hab => h2 a b hab

end
end QGCF
#print axioms QGCF.path_sum_le
