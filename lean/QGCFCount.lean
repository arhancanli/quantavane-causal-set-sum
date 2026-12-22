import QGCFStep2
import QGCFStep3
import QGCFStep4
import QGCFStep5
import QGCFAsymp

/-! # Block (f), assembly: Proposition 9 -/

namespace QGCF
open Finset Filter
open scoped Classical
noncomputable section

variable {n : ℕ}

/-- **Proposition 9.** At least `n² / 700` switchable pairs, all directed upwards along `σ`. -/
theorem count_pairs {K : ℕ} (hK : 1 ≤ K) : ∀ᶠ n : ℕ in atTop,
    ∀ (σ : Equiv.Perm (Fin n)) (A Z X Y : Finset (Fin n)) (r : Rel n) (E : Finset (Fin n)),
      Nice K σ A Z X Y r → Fair K r E →
        (n : ℝ) ^ 2 ≤ 700 * (((Tset K (sT K n) r (Bp K r \ E) (Top (sT K n) r \ E)).filter
          fun p => σ p.1 < σ p.2).card : ℝ) := by
  filter_upwards [eventually_ge_atTop 1, ev_ge (DD K)] with n hn hD σ A Z X Y r E h hF
  have c1 := step1_cX hK h hF
  have c2 := step1_cY hK h hF
  have s2 := step2 (E := E) hK hn h
  have s3 := step3 hK hn h hD hF
  have s4 := step4 hK hn h hD hF
  have s5 := step5e hK hn h hF
  have s6 := step5f hK hn h hF
  have hsub : X1 K A X Y r E ×ˢ Y1 K A X Y r E ⊆
      ((Tset K (sT K n) r (Bp K r \ E) (Top (sT K n) r \ E)).filter fun p => σ p.1 < σ p.2) ∪
      (((X1 K A X Y r E ×ˢ Y1 K A X Y r E).filter fun p => ¬Cd r p.1 p.2) ∪
      (((X1 K A X Y r E ×ˢ Y1 K A X Y r E).filter fun p => ¬Cb1 K r (E0 K r E) p.1 p.2) ∪
      (((X1 K A X Y r E ×ˢ Y1 K A X Y r E).filter fun p => ¬Cb2 K r (E0 K r E) p.1 p.2) ∪
      (((X1 K A X Y r E ×ˢ Y1 K A X Y r E).filter fun p => ¬Ce (sT K n) r (E0 K r E) p.2) ∪
      ((X1 K A X Y r E ×ˢ Y1 K A X Y r E).filter fun p => ¬Cf (sT K n) r (E0 K r E) p.1))))) := by
    intro p hp
    simp only [mem_union, mem_filter, hp, true_and]
    by_cases k1 : Cd r p.1 p.2
    · by_cases k2 : Cb1 K r (E0 K r E) p.1 p.2
      · by_cases k3 : Cb2 K r (E0 K r E) p.1 p.2
        · by_cases k4 : Ce (sT K n) r (E0 K r E) p.2
          · by_cases k5 : Cf (sT K n) r (E0 K r E) p.1
            · left
              obtain ⟨p1, p2⟩ := mem_product.1 hp
              refine ⟨mem_filter.2 ⟨mem_product.2 ⟨(mem_inter.1 p1).2,
                (mem_inter.1 p2).2⟩, k2, k3, k1, k4, k5⟩, ?_⟩
              exact (mem_cross.1 (h.cfg.hXY (mem_product.2 ⟨(mem_filter.1 (mem_inter.1 p1).1).1,
                (mem_filter.1 (mem_inter.1 p2).1).1⟩))).1
            · simp [k5]
          · simp [k4]
        · simp [k3]
      · simp [k2]
    · simp [k1]
  have hcard : (((X1 K A X Y r E).card * (Y1 K A X Y r E).card : ℕ) : ℝ) ≤
      (((Tset K (sT K n) r (Bp K r \ E) (Top (sT K n) r \ E)).filter
        fun p => σ p.1 < σ p.2).card : ℝ) +
      (((X1 K A X Y r E ×ˢ Y1 K A X Y r E).filter fun p => ¬Cd r p.1 p.2).card +
      (((X1 K A X Y r E ×ˢ Y1 K A X Y r E).filter fun p => ¬Cb1 K r (E0 K r E) p.1 p.2).card +
      (((X1 K A X Y r E ×ˢ Y1 K A X Y r E).filter fun p => ¬Cb2 K r (E0 K r E) p.1 p.2).card +
      (((X1 K A X Y r E ×ˢ Y1 K A X Y r E).filter fun p => ¬Ce (sT K n) r (E0 K r E) p.2).card +
      ((X1 K A X Y r E ×ˢ Y1 K A X Y r E).filter
        fun p => ¬Cf (sT K n) r (E0 K r E) p.1).card)))) := by
    rw [← card_product]
    have g := card_le_card hsub
    have g1 := g.trans ((card_union_le _ _).trans (Nat.add_le_add_left ((card_union_le _ _).trans
      (Nat.add_le_add_left ((card_union_le _ _).trans (Nat.add_le_add_left
      ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _)) _)) _)) _))
    exact_mod_cast g1
  have hb0 := be_pos hK
  have hb1 := be_le hK
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have ho : om K = 400 * be K := rfl
  have hz : ze = 1 / 4000 := rfl
  have hk : 0 ≤ 1 / 20 - 13 / 10 * om K := by rw [ho]; norm_num at hb1 ⊢; linarith
  have hprod : (1 / 20 - 13 / 10 * om K) ^ 2 * (n : ℝ) ^ 2 ≤
      ((X1 K A X Y r E).card : ℝ) * (Y1 K A X Y r E).card := by
    have g := mul_le_mul c1 c2 (by nlinarith) (Nat.cast_nonneg _)
    calc (1 / 20 - 13 / 10 * om K) ^ 2 * (n : ℝ) ^ 2 =
        ((n : ℝ) / 20 - 13 / 10 * om K * n) * ((n : ℝ) / 20 - 13 / 10 * om K * n) := by ring
      _ ≤ _ := g
  have hcoef : 1 / 700 + 2 * om K + 2 * (be K + 2 * ze + om K) + 2 * be K ≤
      (1 / 20 - 13 / 10 * om K) ^ 2 := by
    rw [hz, ho]; norm_num at hb1 ⊢; nlinarith [sq_nonneg (be K)]
  have hfin := mul_le_mul_of_nonneg_right hcoef (sq_nonneg (n : ℝ))
  push_cast at hcard
  nlinarith

end
end QGCF
