import QGCFStructU
import QGCFCor

/-! # Theorem 1 without any hypothesis

The proofs are those of `QGCFFinal`, `QGCFUnl`, `QGCFCor` with `struct'` in place of `struct`. -/

namespace QGCF
open Finset Filter
open scoped Classical symmDiff
noncomputable section

variable {n : ℕ}

/-- The exceptional set `𝒳_n`; outside it there are many switchable pairs. -/
theorem exceptional' {K : ℕ} (hK : 1 ≤ K) : ∀ᶠ n : ℕ in atTop,
    ∃ 𝒳 : Finset (Rel n), (𝒳.card : ℝ) ≤ 2 * (2 : ℝ) ^ ((1 / 4 - de K / 5) * (n : ℝ) ^ 2) ∧
      ∀ r ∈ orders n, r ∉ 𝒳 → (Btm (sT K n) r).card ≤ (Top (sT K n) r).card →
        ∀ σ, LinExt σ r → (n : ℝ) ^ 2 ≤ 700 * (((Tset K (sT K n) r (rE1 K r) (rE2 K r)).filter
          fun p => σ p.1 < σ p.2).card : ℝ) := by
  filter_upwards [struct' hK, exists_config hK, bad_total hK, count_pairs hK, exists_fair hK,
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

/-- **Theorem 1 for labelled orders and for naturally labelled orders.** The path sum over all partial
orders on `n` points is at most `2 ^ (-9e-30 n²/K²) + 2 |cos (b c₀ / 2)| ^ (n²/800)` times the number of
orders, for all `n ≥ n₀(K)`, all `b`, `c`, `c_∞`; the same for the naturally labelled orders. No
hypothesis. -/
theorem path_sum_le' {K : ℕ} (hK : 1 ≤ K) :
    ∃ n0 : ℕ, ∀ n ≥ n0, ∀ (b cinf : ℝ) (c : ℕ → ℝ),
      ‖∑ r ∈ orders n, Complex.exp (Complex.I * b * act K c cinf r)‖ ≤
        ((2 : ℝ) ^ (-(9 / 10 ^ 30) * (n : ℝ) ^ 2 / (K : ℝ) ^ 2) +
          2 * |Real.cos (b * c 0 / 2)| ^ ((n : ℝ) ^ 2 / 800)) * ((orders n).card : ℝ) ∧
      ‖∑ r ∈ nats n, Complex.exp (Complex.I * b * act K c cinf r)‖ ≤
        ((2 : ℝ) ^ (-(9 / 10 ^ 30) * (n : ℝ) ^ 2 / (K : ℝ) ^ 2) +
          2 * |Real.cos (b * c 0 / 2)| ^ ((n : ℝ) ^ 2 / 800)) * ((nats n).card : ℝ) := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have ha : (0 : ℝ) < 765625 / 10 ^ 36 / (K : ℝ) ^ 2 := by positivity
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 ((exceptional' hK).and (ev_quad _ 3 ha))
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


theorem large_bound' {K : ℕ} (hK : 1 ≤ K) : ∀ᶠ n : ℕ in atTop,
    ∀ π : Equiv.Perm (Fin n), (n : ℝ) / 12500 < (mv π).card →
      ((fixO π).card : ℝ) ≤ 2 * (2 : ℝ) ^ ((1 / 4 - de K / 5) * (n : ℝ) ^ 2) := by
  filter_upwards [struct' hK] with n hS π hπ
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
theorem path_sum_unl_le' {K : ℕ} (hK : 1 ≤ K) :
    ∃ n0 : ℕ, ∀ n ≥ n0, ∀ (b cinf : ℝ) (c : ℕ → ℝ) (rep : Finset (Rel n) → Rel n),
      (∀ q ∈ unl n, rep q ∈ q) →
      ‖∑ q ∈ unl n, Complex.exp (Complex.I * b * act K c cinf (rep q))‖ ≤
        ((2 : ℝ) ^ (-(9 / 10 ^ 30) * (n : ℝ) ^ 2 / (K : ℝ) ^ 2) +
          2 * |Real.cos (b * c 0 / 2)| ^ ((n : ℝ) ^ 2 / 800)) * ((unl n).card : ℝ) := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have ha : (0 : ℝ) < 765625 / 10 ^ 36 / (K : ℝ) ^ 2 := by positivity
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 ((exceptional' hK).and ((large_bound' hK).and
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


/-- **Theorem 1, second statement**, for the three ensembles. `β₀ = b c₀` is fixed; the bound holds for
all large `n`, uniformly in the other coefficients. -/
theorem path_sum_small' {K : ℕ} (hK : 1 ≤ K) {β₀ : ℝ}
    (hβ : ∀ k : ℤ, β₀ ≠ 2 * Real.pi * k) : 0 < ccoef K |Real.cos (β₀ / 2)| ∧
    ∃ n0 : ℕ, ∀ n ≥ n0, ∀ (b cinf : ℝ) (c : ℕ → ℝ), b * c 0 = β₀ →
      ‖∑ r ∈ orders n, Complex.exp (Complex.I * b * act K c cinf r)‖ ≤
        (2 : ℝ) ^ (-(ccoef K |Real.cos (β₀ / 2)|) * (n : ℝ) ^ 2) * ((orders n).card : ℝ) ∧
      ‖∑ r ∈ nats n, Complex.exp (Complex.I * b * act K c cinf r)‖ ≤
        (2 : ℝ) ^ (-(ccoef K |Real.cos (β₀ / 2)|) * (n : ℝ) ^ 2) * ((nats n).card : ℝ) ∧
      ∀ rep : Finset (Rel n) → Rel n, (∀ q ∈ unl n, rep q ∈ q) →
        ‖∑ q ∈ unl n, Complex.exp (Complex.I * b * act K c cinf (rep q))‖ ≤
          (2 : ℝ) ^ (-(ccoef K |Real.cos (β₀ / 2)|) * (n : ℝ) ^ 2) * ((unl n).card : ℝ) := by
  have h1 := abs_cos_lt hβ
  refine ⟨ccoef_pos hK (abs_nonneg _) h1, ?_⟩
  obtain ⟨n1, hn1⟩ := path_sum_le' hK
  obtain ⟨n2, hn2⟩ := path_sum_unl_le' hK
  obtain ⟨n3, hn3⟩ := eventually_atTop.1 (small_coef hK (abs_nonneg _) h1)
  refine ⟨max n1 (max n2 n3), fun n hn b cinf c hb => ?_⟩
  have k1 := hn1 n (le_trans (le_max_left _ _) hn) b cinf c
  have k2 := hn2 n (le_trans ((le_max_left _ _).trans (le_max_right _ _)) hn) b cinf c
  have k3 := hn3 n (le_trans ((le_max_right _ _).trans (le_max_right _ _)) hn)
  rw [hb] at k1 k2
  exact ⟨k1.1.trans (mul_le_mul_of_nonneg_right k3 (Nat.cast_nonneg _)),
    k1.2.trans (mul_le_mul_of_nonneg_right k3 (Nat.cast_nonneg _)),
    fun rep hrep => (k2 rep hrep).trans (mul_le_mul_of_nonneg_right k3 (Nat.cast_nonneg _))⟩


end
end QGCF
#print axioms QGCF.path_sum_le'
#print axioms QGCF.path_sum_unl_le'
#print axioms QGCF.path_sum_small'
