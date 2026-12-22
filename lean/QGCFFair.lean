import QGCFTools
import QGCFTail
import QGCFAsymp

/-! # Block (d): fair sets exist, and the rule depends on `(Top, P|Top, P|Low)` only -/

namespace QGCF
open Finset Filter
open scoped Classical
noncomputable section

variable {n : ℕ}

/-- Failing sets `E` for one test set `W`. -/
theorem fail_count (W : Finset (Fin n)) {z : ℝ} (hz : z ≤ W.card) :
    (((univ : Finset (Finset (Fin n))).filter fun E => ¬W.card ≤ 4 * (W ∩ E).card).card : ℝ) ≤
      (2 : ℝ) ^ ((n : ℝ) - 3 / 16 * z) := by
  have h := tail_count (univ : Finset (Fin n)) W (subset_univ _)
  rw [powerset_univ, card_univ, Fintype.card_fin] at h
  refine (card_mono_real fun E hE => ?_).trans (h.trans
    (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)))
  refine mem_filter.2 ⟨mem_univ _, ?_⟩
  rw [inter_comm]
  exact (not_le.1 (mem_filter.1 hE).2).le

theorem fail_count' (W : Finset (Fin n)) {z : ℝ} (hz : z ≤ W.card) :
    (((univ : Finset (Finset (Fin n))).filter fun E => ¬W.card ≤ 4 * (W \ E).card).card : ℝ) ≤
      (2 : ℝ) ^ ((n : ℝ) - 3 / 16 * z) := by
  refine le_trans (Nat.cast_le.2 (card_le_card_of_injOn compl (fun E hE => ?_)
    compl_injective.injOn)) (fail_count W hz)
  refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_⟩)
  rw [← sdiff_eq_inter_compl]
  exact (mem_filter.1 (mem_coe.1 hE)).2

theorem exists_fair {K : ℕ} (hK : 1 ≤ K) : ∀ᶠ n : ℕ in atTop, ∀ r : Rel n,
    ze * n ≤ (Bp K r).card → ze * n ≤ (Top (sT K n) r).card → ∃ E, Fair K r E := by
  filter_upwards [ev_ge (3 / (1 / 10 * ze)), eventually_ge_atTop 1] with n hn hn1 r hB hT
  have hze : (0 : ℝ) < ze := by unfold ze; norm_num
  by_contra hno
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (2 : ℝ) ^ ((n : ℝ) - 3 / 16 * (ze * n)) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (2 : ℝ) ^ (1 / 100 * ze * n) := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  have hm1 : 1 ≤ m := by rw [hm]; exact Real.one_le_rpow one_le_two (by positivity)
  have hJs := small_sets hK n
  rw [← hm] at hJs
  -- the six ways to fail
  have f1 := fail_count (Bp K r) hB
  have f2 := fail_count' (Bp K r) hB
  have f3 := fail_count (Top (sT K n) r) hT
  have f4 := fail_count' (Top (sT K n) r) hT
  rw [← hM] at f1 f2 f3 f4
  have aux : ∀ W : Finset (Fin n) → Finset (Fin n),
      (((univ : Finset (Finset (Fin n))).filter fun E =>
        ∃ J ∈ univ.filter (fun J : Finset (Fin n) => (J.card : ℝ) ≤ n / DD K),
          ze * n ≤ (W J).card ∧ ¬(W J).card ≤ 4 * (W J ∩ E).card).card : ℝ) ≤ m * M := by
    intro W
    refine (union_bound' _ _ _ M fun J _ => ?_).trans (mul_le_mul_of_nonneg_right hJs hM0)
    by_cases hz : ze * n ≤ (W J).card
    · rw [hM]
      refine (card_mono_real fun E hE => ?_).trans (fail_count (W J) hz)
      exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hE).2.2⟩
    · rw [filter_eq_empty_iff.2 fun E _ h => hz h.1, card_empty, Nat.cast_zero]
      exact hM0
  have f5 := aux (WJ K r)
  have f6 := aux (WJ' K r)
  have hcov : (univ : Finset (Finset (Fin n))) ⊆
      ((univ : Finset (Finset (Fin n))).filter fun E => ¬(Bp K r).card ≤ 4 * (Bp K r ∩ E).card) ∪
      (((univ : Finset (Finset (Fin n))).filter fun E => ¬(Bp K r).card ≤ 4 * (Bp K r \ E).card) ∪
      (((univ : Finset (Finset (Fin n))).filter fun E =>
        ¬(Top (sT K n) r).card ≤ 4 * (Top (sT K n) r ∩ E).card) ∪
      (((univ : Finset (Finset (Fin n))).filter fun E =>
        ¬(Top (sT K n) r).card ≤ 4 * (Top (sT K n) r \ E).card) ∪
      (((univ : Finset (Finset (Fin n))).filter fun E =>
        ∃ J ∈ univ.filter (fun J : Finset (Fin n) => (J.card : ℝ) ≤ n / DD K),
          ze * n ≤ (WJ K r J).card ∧ ¬(WJ K r J).card ≤ 4 * (WJ K r J ∩ E).card) ∪
      ((univ : Finset (Finset (Fin n))).filter fun E =>
        ∃ J ∈ univ.filter (fun J : Finset (Fin n) => (J.card : ℝ) ≤ n / DD K),
          ze * n ≤ (WJ' K r J).card ∧ ¬(WJ' K r J).card ≤ 4 * (WJ' K r J ∩ E).card))))) := by
    intro E _
    by_contra hc
    simp only [mem_union, mem_filter, mem_univ, true_and, not_or, not_not, not_exists,
      not_and] at hc
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hc
    exact hno ⟨E, c1, c2, c3, c4, fun J _ hJ hz => c5 J hJ hz, fun J _ hJ hz => c6 J hJ hz⟩
  have hall := (card_le_card hcov).trans ((card_union_le _ _).trans (Nat.add_le_add_left
    ((card_union_le _ _).trans (Nat.add_le_add_left ((card_union_le _ _).trans
    (Nat.add_le_add_left ((card_union_le _ _).trans (Nat.add_le_add_left
    (card_union_le _ _) _)) _)) _)) _))
  rw [card_univ, Fintype.card_finset, Fintype.card_fin] at hall
  have hall' : (2 : ℝ) ^ n ≤ 4 * M + 2 * (m * M) := by
    have h : ((2 ^ n : ℕ) : ℝ) ≤ _ := Nat.cast_le.2 hall
    push_cast at h
    linarith
  have hlast : 8 * (m * M) ≤ (2 : ℝ) ^ n := by
    rw [hm, hM, ← Real.rpow_add two_pos, show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num,
      ← Real.rpow_add two_pos, ← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    have := (div_le_iff₀ (by positivity)).1 hn
    linarith
  have h7 : M ≤ m * M := le_mul_of_one_le_left hM0 hm1
  have h8 : 0 < m * M := by rw [hm, hM]; positivity
  linarith

theorem rE1_low (K : ℕ) (r : Rel n) : rE1 K r ⊆ Low (sT K n) r :=
  sdiff_subset.trans (filter_subset _ _)
theorem rE2_top (K : ℕ) (r : Rel n) : rE2 K r ⊆ Top (sT K n) r := sdiff_subset

/-- The rule is a split rule. -/
theorem rule_inv (K : ℕ) (r r' : Rel n) (h1 : Top (sT K n) r = Top (sT K n) r')
    (h2 : res (Top (sT K n) r) r = res (Top (sT K n) r) r')
    (h3 : res (Low (sT K n) r) r = res (Low (sT K n) r) r') :
    rE1 K r = rE1 K r' ∧ rE2 K r = rE2 K r' := by
  have hL : Low (sT K n) r = Low (sT K n) r' := by unfold Low; rw [h1]
  have kT : ∀ a ∈ Top (sT K n) r, ∀ b ∈ Top (sT K n) r, ((a, b) ∈ r ↔ (a, b) ∈ r') := by
    intro a ha b hb
    have := Finset.ext_iff.1 h2 (a, b)
    simpa only [res, mem_filter, ha, hb, and_self, and_true] using this
  have kL : ∀ a ∈ Low (sT K n) r, ∀ b ∈ Low (sT K n) r, ((a, b) ∈ r ↔ (a, b) ∈ r') := by
    intro a ha b hb
    have := Finset.ext_iff.1 h3 (a, b)
    simpa only [res, mem_filter, ha, hb, and_self, and_true] using this
  have hB : Bp K r = Bp K r' := by
    unfold Bp
    rw [← hL]
    refine filter_congr fun v hv => ?_
    have : Up r v ∩ Low (sT K n) r = Up r' v ∩ Low (sT K n) r := by
      ext w
      rw [mem_inter, mem_inter, mem_Up, mem_Up]
      exact and_congr_left fun hw => kL v hv w hw
    rw [this]
  have hBL : ∀ z ∈ Bp K r, z ∈ Low (sT K n) r := fun z hz => (mem_filter.1 hz).1
  have hW : ∀ J ⊆ Low (sT K n) r, WJ K r J = WJ K r' J := by
    intro J hJ
    ext z
    unfold WJ
    rw [← hB, mem_inter, mem_inter, mem_biUnion, mem_biUnion]
    refine and_congr_right fun hz => exists_congr fun u => and_congr_right fun hu => ?_
    rw [mem_Up, mem_Up]; exact kL u (hJ hu) z (hBL z hz)
  have hW' : ∀ J ⊆ Top (sT K n) r, WJ' K r J = WJ' K r' J := by
    intro J hJ
    ext z
    unfold WJ'
    rw [← h1, mem_inter, mem_inter, mem_biUnion, mem_biUnion]
    refine and_congr_right fun hz => exists_congr fun u => and_congr_right fun hu => ?_
    rw [mem_Dn, mem_Dn]; exact kT z hz u (hJ hu)
  have hF : Fair K r = Fair K r' := by
    funext E
    refine propext ⟨fun h => ⟨hB ▸ h.b1, hB ▸ h.b2, h1 ▸ h.t1, h1 ▸ h.t2, fun J hJ hc hz => ?_,
      fun J hJ hc hz => ?_⟩, fun h => ⟨hB ▸ h.b1, hB ▸ h.b2, h1 ▸ h.t1, h1 ▸ h.t2,
      fun J hJ hc hz => ?_, fun J hJ hc hz => ?_⟩⟩
    · rw [← hL] at hJ; rw [← hW J hJ] at hz ⊢; exact h.s1 J hJ hc hz
    · rw [← h1] at hJ; rw [← hW' J hJ] at hz ⊢; exact h.s2 J hJ hc hz
    · rw [hW J hJ] at hz ⊢; rw [hL] at hJ; exact h.s1 J hJ hc hz
    · rw [hW' J hJ] at hz ⊢; rw [h1] at hJ; exact h.s2 J hJ hc hz
  have hE : Ef K r = Ef K r' := by unfold Ef; rw [hF]
  exact ⟨by unfold rE1; rw [hB, hE], by unfold rE2; rw [h1, hE]⟩

end
end QGCF
