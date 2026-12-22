import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp

/-! # Averaging a phase over cubes (no orders here)

`s` is a finite family of finite sets, `T r` a set of switches of `r`. If one switch keeps `s` and `T`
and changes the action `S` by `± c`, then the sum of `exp (i b S)` over `s` is at most the sum of
`|cos (b c / 2)| ^ |T r|`. Proof: replace each term by its mean over the cube `{r ∆ F : F ⊆ T r}`. -/

namespace QGCaus
open Finset Complex
open scoped symmDiff

theorem norm_one_add_exp (t : ℝ) : ‖1 + cexp (I * t)‖ = 2 * |Real.cos (t / 2)| := by
  have h : 1 + cexp (I * t) = cexp ((t / 2 : ℝ) * I) * (2 * (Real.cos (t / 2) : ℂ)) := by
    rw [Complex.ofReal_cos, Complex.two_cos, mul_add, ← Complex.exp_add, ← Complex.exp_add,
      add_comm (1 : ℂ) _]
    congr 1
    · congr 1; push_cast; ring
    · rw [← Complex.exp_zero]; congr 1; ring
  rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs]
  simp

variable {α : Type*} [DecidableEq α]

/-- One switch at a time, hence any set of switches. -/
theorem cube {s : Finset (Finset α)} {T : Finset α → Finset α} {S : Finset α → ℝ} {c : ℝ}
    (h : ∀ r ∈ s, ∀ e ∈ T r, r ∆ {e} ∈ s ∧ T (r ∆ {e}) = T r ∧
      S (r ∆ {e}) = S r + (if e ∈ r then -c else c))
    {r : Finset α} (hr : r ∈ s) (F : Finset α) :
    F ⊆ T r → r ∆ F ∈ s ∧ T (r ∆ F) = T r ∧
      S (r ∆ F) = S r + ∑ e ∈ F, (if e ∈ r then -c else c) := by
  induction F using Finset.induction_on with
  | empty =>
    intro _
    have : r ∆ ∅ = r := by ext a; simp [mem_symmDiff]
    rw [this]; exact ⟨hr, rfl, by simp⟩
  | insert e F he ih =>
    intro hF
    obtain ⟨h1, h2, h3⟩ := ih ((subset_insert _ _).trans hF)
    have heT : e ∈ T (r ∆ F) := h2 ▸ hF (mem_insert_self _ _)
    have key : r ∆ insert e F = (r ∆ F) ∆ {e} := by
      ext a
      by_cases ha : a = e
      · subst ha; simp [mem_symmDiff, he]
      · simp [mem_symmDiff, ha]
    have hm : e ∈ r ∆ F ↔ e ∈ r := by simp [mem_symmDiff, he]
    obtain ⟨k1, k2, k3⟩ := h _ h1 e heT
    rw [key]
    refine ⟨k1, k2.trans h2, ?_⟩
    rw [k3, h3, sum_insert he]
    simp only [hm]
    ring

theorem norm_sum_exp_le {s : Finset (Finset α)} {T : Finset α → Finset α} {S : Finset α → ℝ}
    {c : ℝ} (h : ∀ r ∈ s, ∀ e ∈ T r, r ∆ {e} ∈ s ∧ T (r ∆ {e}) = T r ∧
      S (r ∆ {e}) = S r + (if e ∈ r then -c else c)) (b : ℝ) :
    ‖∑ r ∈ s, cexp (I * b * S r)‖ ≤ ∑ r ∈ s, |Real.cos (b * c / 2)| ^ (T r).card := by
  have H := fun r hr F => cube h (r := r) hr F
  have step : ∑ r ∈ s, cexp (I * b * S r) = ∑ r ∈ s, ∑ F ∈ (T r).powerset,
      ((2 : ℂ) ^ (T r).card)⁻¹ * cexp (I * b * S (r ∆ F)) := by
    calc ∑ r ∈ s, cexp (I * b * S r)
        = ∑ r ∈ s, ∑ F ∈ (T r).powerset, ((2 : ℂ) ^ (T r).card)⁻¹ * cexp (I * b * S r) := by
          refine sum_congr rfl fun r _ => ?_
          rw [sum_const, card_powerset, nsmul_eq_mul, ← mul_assoc, Nat.cast_pow, Nat.cast_ofNat,
            mul_inv_cancel₀ (pow_ne_zero _ two_ne_zero), one_mul]
      _ = _ := by
          rw [sum_sigma', sum_sigma']
          have hmem : ∀ p ∈ s.sigma fun r => (T r).powerset,
              (⟨p.1 ∆ p.2, p.2⟩ : Σ _ : Finset α, Finset α) ∈ s.sigma fun r => (T r).powerset := by
            rintro ⟨r, F⟩ hp
            simp only [mem_sigma, mem_powerset] at hp ⊢
            obtain ⟨h1, h2, -⟩ := H r hp.1 F hp.2
            exact ⟨h1, h2.symm ▸ hp.2⟩
          refine sum_nbij' (fun p => ⟨p.1 ∆ p.2, p.2⟩) (fun p => ⟨p.1 ∆ p.2, p.2⟩) hmem hmem
            ?_ ?_ ?_
          · rintro ⟨r, F⟩ _; simp only [symmDiff_symmDiff_cancel_right]
          · rintro ⟨r, F⟩ _; simp only [symmDiff_symmDiff_cancel_right]
          · rintro ⟨r, F⟩ hp
            simp only [mem_sigma, mem_powerset] at hp
            simp only [symmDiff_symmDiff_cancel_right, (H r hp.1 F hp.2).2.1]
  rw [step]
  refine (norm_sum_le _ _).trans (sum_le_sum fun r hr => ?_)
  have hF : ∀ F ∈ (T r).powerset, ((2 : ℂ) ^ (T r).card)⁻¹ * cexp (I * b * S (r ∆ F)) =
      ((2 : ℂ) ^ (T r).card)⁻¹ * cexp (I * b * S r) *
        ∏ e ∈ F, cexp (I * ((b * (if e ∈ r then -c else c) : ℝ) : ℂ)) := by
    intro F hF
    rw [mul_assoc ((2 : ℂ) ^ (T r).card)⁻¹, ← Complex.exp_sum, ← Complex.exp_add, (H r hr F (mem_powerset.1 hF)).2.2,
      Complex.ofReal_add, Complex.ofReal_sum, mul_add, mul_sum]
    congr 3
    refine sum_congr rfl fun e _ => ?_
    rw [Complex.ofReal_mul, mul_assoc]
  have h1 : ‖cexp (I * b * S r)‖ = 1 := by
    rw [mul_assoc, ← Complex.ofReal_mul]; exact Complex.norm_exp_I_mul_ofReal _
  have h2 : ∀ e ∈ T r, ‖1 + cexp (I * ((b * (if e ∈ r then -c else c) : ℝ) : ℂ))‖ =
      2 * |Real.cos (b * c / 2)| := by
    intro e _
    rw [norm_one_add_exp]
    split_ifs
    · rw [show b * -c / 2 = -(b * c / 2) by ring, Real.cos_neg]
    · rfl
  refine le_of_eq ?_
  rw [sum_congr rfl hF, ← mul_sum, ← prod_one_add, norm_mul, norm_mul, h1, norm_prod,
    prod_congr rfl h2, prod_const, mul_one, mul_pow, ← mul_assoc]
  have h3 : ‖((2 : ℂ) ^ (T r).card)⁻¹‖ = ((2 : ℝ) ^ (T r).card)⁻¹ := by simp
  rw [h3, inv_mul_cancel₀ (by positivity), one_mul]

end QGCaus
#print axioms QGCaus.norm_sum_exp_le
