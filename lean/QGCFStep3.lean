import QGCFStep1

/-! # Block (f), Step 3: condition (b1), from (S1) and the failure of `ℬ₄` -/

namespace QGCF
open Finset Filter
open scoped Classical
noncomputable section

variable {n : ℕ}

variable {K : ℕ} (hK : 1 ≤ K) (hn : 1 ≤ n) {σ : Equiv.Perm (Fin n)} {A Z X Y : Finset (Fin n)}
  {r : Rel n} {E : Finset (Fin n)} (h : Nice K σ A Z X Y r)

/-- `Bad(m)`. -/
def badS (K : ℕ) (r : Rel n) (E : Finset (Fin n)) (m : Fin n) : Finset (Fin n) :=
  (Low (sT K n) r).filter fun u => (Up r u ∩ Dn r m ∩ E0 K r E).card < K

include hK hn h in
/-- (9) of the text, for one element `m` without the property (b4). -/
theorem step3_claim (hF : Fair K r E) {m : Fin n} (hm : m ∈ Y)
    (h4 : ¬Pb4 K (E0 K r E ∩ X) (fun u => Up r u ∩ X) (nDn (Rout A r) m X))
    {J : Finset (Fin n)} (hJ : J ⊆ badS K r E m) (hc : (J.card : ℝ) ≤ n / DD K) :
    ((J.biUnion fun u => Up r u ∩ X).card : ℝ) ≤ (ze + om K) * n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hDp := DD_pos hK
  have hJL : J ⊆ Low (sT K n) r := hJ.trans (filter_subset _ _)
  -- few neighbours of `m` in the union
  have a1 : ((nDn (Rout A r) m X ∩ (E0 K r E ∩ X ∩ J.biUnion fun u => Up r u ∩ X)).card : ℝ) ≤
      K * n / DD K := by
    have s1 : nDn (Rout A r) m X ∩ (E0 K r E ∩ X ∩ J.biUnion fun u => Up r u ∩ X) ⊆
        J.biUnion fun u => Up r u ∩ Dn r m ∩ E0 K r E := by
      intro z hz
      obtain ⟨z1, z2⟩ := mem_inter.1 hz
      obtain ⟨z3, z4⟩ := mem_inter.1 z2
      obtain ⟨u, hu, z5⟩ := mem_biUnion.1 z4
      exact mem_biUnion.2 ⟨u, hu, mem_inter.2 ⟨mem_inter.2 ⟨(mem_inter.1 z5).1,
        mem_Dn.2 (Rout_r (mem_nDn.1 z1).2)⟩, (mem_inter.1 z3).1⟩⟩
    have s2 : (J.biUnion fun u => Up r u ∩ Dn r m ∩ E0 K r E).card ≤ J.card * K :=
      card_biUnion_le_card_mul _ _ _ fun u hu => (mem_filter.1 (hJ hu)).2.le
    have s3 : ((J.card * K : ℕ) : ℝ) ≤ n / DD K * K := by
      push_cast; exact mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg K)
    calc _ ≤ ((J.card * K : ℕ) : ℝ) := Nat.cast_le.2 ((card_le_card s1).trans s2)
      _ ≤ n / DD K * K := s3
      _ = K * n / DD K := by ring
  have a2 : ((E0 K r E ∩ X ∩ J.biUnion fun u => Up r u ∩ X).card : ℝ) < ze * n / 8 := by
    by_contra k
    exact h4 ⟨J, hc, not_lt.1 k, a1⟩
  have hoz : om K ≤ ze / 8 := by
    have := be_le hK
    unfold om ze; norm_num at this ⊢; linarith
  have hoz' := mul_le_mul_of_nonneg_right hoz (by linarith : (0 : ℝ) ≤ n)
  have a3 : ((WJ K r J).card : ℝ) < ze * n := by
    by_contra k
    have k1 : ((WJ K r J).card : ℝ) ≤ 4 * (WJ K r J ∩ E).card := by
      exact_mod_cast hF.s1 J hJL hc (not_lt.1 k)
    have k2 : WJ K r J ∩ E ⊆ (E0 K r E ∩ X ∩ J.biUnion fun u => Up r u ∩ X) ∪ (Bp K r \ X) := by
      intro z hz
      obtain ⟨z1, z2⟩ := mem_inter.1 hz
      obtain ⟨z3, z4⟩ := mem_inter.1 z1
      by_cases hX : z ∈ X
      · obtain ⟨u, hu, z5⟩ := mem_biUnion.1 z4
        refine mem_union_left _ (mem_inter.2 ⟨mem_inter.2 ⟨mem_compl.2 fun k => ?_, hX⟩,
          mem_biUnion.2 ⟨u, hu, mem_inter.2 ⟨z5, hX⟩⟩⟩)
        rcases mem_union.1 k with k | k
        · exact (mem_sdiff.1 k).2 z2
        · exact (mem_sdiff.1 k).2 z2
      · exact mem_union_right _ (mem_sdiff.2 ⟨z3, hX⟩)
    have k3 := card_le_add k2
    have k4 := h.c4.a
    have k5 := not_lt.1 k
    linarith
  have a4 : (J.biUnion fun u => Up r u ∩ X) ⊆ WJ K r J ∪ (X \ Bp K r) := by
    intro z hz
    obtain ⟨u, hu, z1⟩ := mem_biUnion.1 hz
    obtain ⟨z2, z3⟩ := mem_inter.1 z1
    by_cases hB : z ∈ Bp K r
    · exact mem_union_left _ (mem_inter.2 ⟨hB, mem_biUnion.2 ⟨u, hu, z2⟩⟩)
    · exact mem_union_right _ (mem_sdiff.2 ⟨z3, hB⟩)
  have a5 := card_le_add a4
  have a6 := h.c4.b
  linarith

include hK hn h in
/-- For an element `m` without (b4) the union of the bad sets `S_u` is small. `L` is `Λ`. -/
theorem step3_col (hD : DD K ≤ n) (hF : Fair K r E) {L : Finset (Fin n)}
    (hLd : L = (Z ∪ X ∪ Y)ᶜ ∪ ((X \ richUp (Rout A r) X Y) ∪ (Z \ richUp (Rout A r) Z X)))
    (hL : (L.card : ℝ) ≤ om K * n) {m : Fin n} (hmY : m ∈ Y)
    (hm4 : ¬Pb4 K (E0 K r E ∩ X) (fun u => Up r u ∩ X) (nDn (Rout A r) m X)) :
    ((((badS K r E m) ∩ (Z ∪ L)).biUnion fun u => Up r u ∩ X).card : ℝ) ≤
      (2 * ze + om K) * n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hDp := DD_pos hK
  have hX5 := h.cfg.cX
  have hbig : (ze + om K) * n < (n : ℝ) / 20 := by
    have h1 := be_le hK
    have : ze + om K < 1 / 20 := by unfold ze om; norm_num at h1 ⊢; linarith
    calc (ze + om K) * n < 1 / 20 * n := mul_lt_mul_of_pos_right this (by linarith)
      _ = _ := by ring
  have hone : ((1 : ℕ) : ℝ) ≤ n / DD K := by
    rw [Nat.cast_one, le_div_iff₀ hDp]; linarith
  have hBL : badS K r E m ∩ (Z ∪ L) ⊆ L := by
    intro u hu
    obtain ⟨u1, u2⟩ := mem_inter.1 hu
    rcases mem_union.1 u2 with u2 | u2
    · by_contra huL
      have ur : u ∈ richUp (Rout A r) Z X := by
        by_contra k
        exact huL (by rw [hLd]; exact mem_union_right _ (mem_union_right _
          (mem_sdiff.2 ⟨u2, k⟩)))
      have c1 := step3_claim hK hn h hF hmY hm4 (J := {u}) (singleton_subset_iff.2 u1)
        (by rw [card_singleton]; exact hone)
      rw [singleton_biUnion] at c1
      have c2 : (X.card : ℝ) ≤ 4 * (nUp (Rout A r) u X).card := by
        exact_mod_cast (mem_filter.1 ur).2
      have c3 : ((nUp (Rout A r) u X).card : ℝ) ≤ (Up r u ∩ X).card :=
        card_mono_real fun z hz => mem_inter.2 ⟨mem_Up.2 (Rout_r (mem_nUp.1 hz).2),
          (mem_nUp.1 hz).1⟩
      linarith
    · exact u2
  have g := greedy_cover (fun u => Up r u ∩ X) (badS K r E m ∩ (Z ∪ L)) (DD K)
    ((ze + om K) * n) n hDp (card_le_n _) fun J hJ hc =>
      step3_claim hK hn h hF hmY hm4 (hJ.trans inter_subset_left) hc
  have g1 := card_mono_real hBL
  have g2 := mul_le_mul_of_nonneg_right (g1.trans hL) hDp.le
  have g3 : om K * n * DD K = ze * n := by rw [← om_DD hK]; ring
  linarith

include hK hn h in
set_option maxHeartbeats 1600000 in
theorem step3 (hD : DD K ≤ n) (hF : Fair K r E) :
    (((X1 K A X Y r E ×ˢ Y1 K A X Y r E).filter fun p =>
      ¬Cb1 K r (E0 K r E) p.1 p.2).card : ℝ) ≤ (be K + 2 * ze + om K) * (n : ℝ) ^ 2 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hDp := DD_pos hK
  have h7 : (0 : ℝ) ≤ be K * n := mul_nonneg (be_pos hK).le (Nat.cast_nonneg n)
  have h8 : om K * n = 400 * (be K * n) := by unfold om; ring
  have hz0 : (0 : ℝ) ≤ ze := by unfold ze; norm_num
  have ho0 : (0 : ℝ) ≤ om K := by unfold om; linarith [be_pos hK]
  obtain ⟨p1, -, p3⟩ := poor hK hn h
  -- the exceptional elements `Λ`
  obtain ⟨L, hLd⟩ : ∃ L : Finset (Fin n), L = (Z ∪ X ∪ Y)ᶜ ∪ ((X \ richUp (Rout A r) X Y) ∪
    (Z \ richUp (Rout A r) Z X)) := ⟨_, rfl⟩
  have hL : (L.card : ℝ) ≤ om K * n := by
    have a1 := card_le_add3 hLd.subset
    have p3 := h.c3.a
    have h9 : (0 : ℝ) ≤ ((Top (sT K n) r \ Y).card : ℝ) := Nat.cast_nonneg _
    have h10 : (0 : ℝ) ≤ ((Y \ Top (sT K n) r).card : ℝ) := Nat.cast_nonneg _
    linarith
  -- the special elements `m`
  obtain ⟨Sp, hSp⟩ : ∃ Sp : Finset (Fin n), Sp = Y.filter fun m =>
    Pb4 K (E0 K r E ∩ X) (fun u => Up r u ∩ X) (nDn (Rout A r) m X) := ⟨_, rfl⟩
  have hSpc : (Sp.card : ℝ) ≤ be K * n := by
    by_contra k
    refine h.nb (Or.inr (Or.inr (Or.inr (Or.inl ⟨E0 K r E ∩ X, inter_subset_right, Sp, ?_,
      (not_le.1 k).le, fun m hm => ?_⟩))))
    · rw [hSp]; exact filter_subset _ _
    · rw [hSp] at hm; exact (mem_filter.1 hm).2
  have hb0 : (0 : ℝ) ≤ (2 * ze + om K) * n :=
    mul_nonneg (by linarith) (by linarith)
  have hcol := count_cols (F := (X1 K A X Y r E ×ˢ Y1 K A X Y r E).filter fun p =>
      ¬Cb1 K r (E0 K r E) p.1 p.2) Sp
    (fun m => if m ∈ Y then ((badS K r E m) ∩ (Z ∪ L)).biUnion fun u => Up r u ∩ X else ∅)
    (a := be K * n) (b := (2 * ze + om K) * n) (fun x m hp hm => ?_) (fun m hm => ?_)
    hb0 hSpc
  · refine hcol.trans (le_of_eq ?_)
    ring
  · obtain ⟨hp1, hp2⟩ := mem_filter.1 hp
    obtain ⟨hx, hmY1⟩ := mem_product.1 hp1
    obtain ⟨hxo, hxB⟩ := mem_inter.1 hx
    obtain ⟨hxX, hxo⟩ := mem_filter.1 hxo
    have hmY : m ∈ Y := (mem_filter.1 (mem_inter.1 hmY1).1).1
    have hxL : x ∈ Low (sT K n) r := (mem_filter.1 (mem_sdiff.1 hxB).1).1
    rw [if_pos hmY]
    unfold Cb1 at hp2
    obtain ⟨u, hu⟩ := not_forall.1 hp2
    obtain ⟨hux, hu⟩ := Classical.not_imp.1 hu
    refine mem_biUnion.2 ⟨u, mem_inter.2 ⟨mem_filter.2 ⟨mem_Low.2 ?_, ?_⟩, ?_⟩,
      mem_inter.2 ⟨mem_Up.2 hux, hxX⟩⟩
    · exact (mem_Low.1 hxL).trans_le (card_mono_real fun z hz =>
        mem_Up.2 (h.ord.2 _ _ _ hux (mem_Up.1 hz)))
    · have : Up r u ∩ Dn r m = btw r u m := by
        ext z; rw [mem_inter, mem_Up, mem_Dn, mem_btw]
      rw [this]; exact not_le.1 hu
    · by_cases huC : u ∈ Z ∪ X ∪ Y
      · rcases mem_union.1 huC with huC | huY
        · rcases mem_union.1 huC with huZ | huX
          · exact mem_union_left _ huZ
          · refine mem_union_right _ ?_
            rw [hLd]
            exact mem_union_right _ (mem_union_left _
              (mem_sdiff.2 ⟨huX, fun k => (hxo u k).1 hux⟩))
        · exact absurd (h.lin _ _ hux)
            (not_lt.2 (mem_cross.1 (h.cfg.hXY (mem_product.2 ⟨hxX, huY⟩ : (x, u) ∈ X ×ˢ Y))).1.le)
      · refine mem_union_right _ ?_
        rw [hLd]
        exact mem_union_left _ (mem_compl.2 huC)
  · by_cases hmY : m ∈ Y
    · simp only [if_pos hmY]
      exact step3_col hK hn h hD hF hLd hL hmY fun k =>
        hm (by rw [hSp]; exact mem_filter.2 ⟨hmY, k⟩)
    · simp only [if_neg hmY, card_empty, Nat.cast_zero]
      exact hb0

end
end QGCF
