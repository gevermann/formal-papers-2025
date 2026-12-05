module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amadou Sy, Masseye Gaye, "Récurrence ou
   non minimalité des adhérences des d'orbites irréguliéres du flot horocyclique de finesse
   infinie", arXiv:2512.13519, https://arxiv.org/abs/2512.13519. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_13519.WeakStableDensity

import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Affine
import TauCeti.Analysis.Complex.UpperHalfPlane.Rotation
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Dilation

/-!
# Matrix Identities and Non-Elementary Subgroups for Horocycle Density

Internal helper lemmas supporting `Papers.«arxiv-2512.13519».isDenseHorocycleOrbit_iff` (Section
2.4 of Amadou Sy and Masseye Gaye, `arXiv:2512.13519`): Bruhat-type `SL(2, ℝ)` conjugacy
identities, existence of non-elementary subgroup elements with four nonzero matrix entries, and
invariance of `∞ ∈ Λ_h(Γ)` under conjugation.

## Source correspondence

* `minimal-ou-recurrencearxiv---copie.tex`:
  - Section 2.4 (`lines 207–215`): supporting lemmas for `isDenseHorocycleOrbit_iff`.

## Formalization notes

None.
-/

public section

noncomputable section

open Bornology Filter Matrix MulAction OnePoint Set Topology UpperHalfPlane
open Matrix.ProjectiveSpecialLinearGroup (upperRightHom upperRightHom_smul_coe
  upperRightHom_smul_infty mk_smul_infty_eq_infty_iff mk_smul_infty_eq_coe_iff)
open Matrix.SpecialLinearGroup (dilation dilation_add)
open TauCeti.UpperHalfPlane (geodesicLine geodesicLine_zero upperRightHom_smul)
open scoped MatrixGroups OnePoint Pointwise Topology

namespace Papers.arxiv_2512_13519

/-- Bruhat-type `PSL(2, ℝ)` factorization for `A * S * u(c/d)` when `A 1 1 ≠ 0`. -/
theorem sl2_mul_S_mul_upperRightHom (A : SL(2, ℝ)) (hd : A 1 1 ≠ 0) :
    ((A : PSL(2, ℝ))) * TauCeti.pslS * upperRightHom (A 1 0 / A 1 1) =
      upperRightHom (A 0 1 / A 1 1) * TauCeti.pslS *
        ((dilation (2 * Real.log |A 1 1|) : SL(2, ℝ)) : PSL(2, ℝ)) := by
  apply eq_of_smul_eq_smul (α := ℍ)
  intro z
  apply UpperHalfPlane.coe_injective
  have habs_pos : 0 < |A 1 1| := abs_pos.mpr hd
  have hexp : Real.exp (2 * Real.log |A 1 1|) = A 1 1 ^ 2 := by
    have h1 : 2 * Real.log |A 1 1| = Real.log |A 1 1| + Real.log |A 1 1| := by ring
    rw [h1, Real.exp_add, Real.exp_log habs_pos, ← sq, sq_abs]
  have hA_act (w : ℍ) :
      ((((A : PSL(2, ℝ)) • w : ℍ) : ℂ)) =
        ((A 0 0 : ℂ) * (w : ℂ) + (A 0 1 : ℂ)) / ((A 1 0 : ℂ) * (w : ℂ) + (A 1 1 : ℂ)) := by
    rw [UpperHalfPlane.pslMk_smul, UpperHalfPlane.coe_specialLinearGroup_apply]
    simp
  rw [mul_smul, mul_smul, mul_smul, mul_smul, upperRightHom_smul, hA_act,
    TauCeti.UpperHalfPlane.pslS_smul, ModularGroup.coe_S_smul, UpperHalfPlane.coe_vadd,
    upperRightHom_smul, UpperHalfPlane.coe_vadd, TauCeti.UpperHalfPlane.pslS_smul,
    ModularGroup.coe_S_smul, UpperHalfPlane.pslMk_smul,
    TauCeti.UpperHalfPlane.coe_dilation_smul, hexp]
  have hdet := A.fin_two_mul_sub_mul_eq_one
  have hz_ne : (z : ℂ) ≠ 0 := z.ne_zero
  have hd_c : (A 1 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd
  have hden2 : (A 1 1 : ℂ) * (z : ℂ) + (A 1 0 : ℂ) ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    simp at him
    exact hd (him.resolve_right z.im_pos.ne')
  have hden_ne : (A 1 0 : ℂ) * ((z : ℂ) + (A 1 0 : ℂ) / (A 1 1 : ℂ)) + (A 1 1 : ℂ) ≠ 0 := by
    intro h0
    have hmul := congrArg (fun w : ℂ ↦ w * (A 1 1 : ℂ)) h0
    simp only [zero_mul] at hmul
    have halg : ((A 1 0 : ℂ) * ((z : ℂ) + (A 1 0 : ℂ) / (A 1 1 : ℂ)) + (A 1 1 : ℂ)) *
        (A 1 1 : ℂ) = (A 1 0 : ℂ) * (A 1 1 : ℂ) * (z : ℂ) +
        ((A 1 0 : ℂ) * (A 1 0 : ℂ) + (A 1 1 : ℂ) * (A 1 1 : ℂ)) := by
      field_simp [hd_c]
      ring
    rw [halg] at hmul
    have hre := congrArg Complex.re hmul
    have him := congrArg Complex.im hmul
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.zero_re, Complex.zero_im, Complex.mul_re, Complex.mul_im,
      mul_zero, sub_zero, add_zero, zero_mul] at hre him
    have hz_im : 0 < (z : ℂ).im := z.im_pos
    rcases eq_or_ne (A 1 0) 0 with hc0 | hcne
    · rw [hc0] at hre
      simp only [zero_mul, zero_add] at hre
      exact mul_self_ne_zero.mpr hd hre
    · have hcz0 : A 1 0 * A 1 1 = 0 := by
        rcases mul_eq_zero.mp him with h1 | h2
        · exact h1
        · linarith
      rcases mul_eq_zero.mp hcz0 with h1 | h2
      · exact hcne h1
      · exact hd h2
  push_cast
  have hden2' : (z : ℂ) * (A 1 1 : ℂ) + (A 1 0 : ℂ) ≠ 0 := by rwa [mul_comm]
  have hdet_c : (A 0 0 : ℂ) * (A 1 1 : ℂ) - (A 0 1 : ℂ) * (A 1 0 : ℂ) = 1 := by
    exact_mod_cast hdet
  have hfrac : (-1 : ℂ) / ((A 1 0 : ℂ) / (A 1 1 : ℂ) + (z : ℂ)) =
      -(A 1 1 : ℂ) / ((z : ℂ) * (A 1 1 : ℂ) + (A 1 0 : ℂ)) := by
    rw [div_add' _ _ _ hd_c, div_div_eq_mul_div, neg_one_mul, add_comm]
  rw [hfrac, ← mul_div_mul_right _ _ hden2']
  have hnum :
      ((A 0 0 : ℂ) * (-(A 1 1 : ℂ) / ((z : ℂ) * (A 1 1 : ℂ) + (A 1 0 : ℂ))) + (A 0 1 : ℂ)) *
        ((z : ℂ) * (A 1 1 : ℂ) + (A 1 0 : ℂ)) =
      (A 0 1 : ℂ) * (A 1 1 : ℂ) * (z : ℂ) - 1 := by
    rw [add_mul, mul_assoc, div_mul_cancel₀ _ hden2']
    linear_combination -hdet_c
  have hden :
      ((A 1 0 : ℂ) * (-(A 1 1 : ℂ) / ((z : ℂ) * (A 1 1 : ℂ) + (A 1 0 : ℂ))) + (A 1 1 : ℂ)) *
        ((z : ℂ) * (A 1 1 : ℂ) + (A 1 0 : ℂ)) =
      (A 1 1 : ℂ) ^ 2 * (z : ℂ) := by
    rw [add_mul, mul_assoc, div_mul_cancel₀ _ hden2']
    ring
  rw [hnum, hden]
  field_simp [hz_ne, hd_c]
  ring

/-- Any non-elementary conjugate subgroup `conjSubgroup σ Γ` containing `dilation ℓ` (`ℓ > 0`)
contains an element represented by an `SL(2, ℝ)` matrix with all four entries nonzero. -/
theorem exists_four_nonzero_entries_of_isNonElementary (Γ : Subgroup PSL(2, ℝ))
    [DiscreteTopology Γ] (hne : IsNonElementary Γ) (σ : PSL(2, ℝ)) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (hh : ((dilation ℓ : SL(2, ℝ)) : PSL(2, ℝ)) ∈ conjSubgroup σ Γ) :
    ∃ (η : conjSubgroup σ Γ) (A : SL(2, ℝ)),
      ((A : PSL(2, ℝ))) = (η : PSL(2, ℝ)) ∧
      A 0 0 ≠ 0 ∧ A 0 1 ≠ 0 ∧ A 1 0 ≠ 0 ∧ A 1 1 ≠ 0 := by
  have := continuousSMul_psl_onePoint
  have := discreteTopology_conjSubgroup σ Γ
  have hΓσ_ne : IsNonElementary (conjSubgroup σ Γ) := isNonElementary_conjSubgroup σ hne
  obtain ⟨ξ₁, hξ₁, ξ₂, hξ₂, ξ₃, hξ₃, h12, h13, h23⟩ := isNonElementary_conjSubgroup σ hne
  have hex_ξ : ∃ ξ ∈ limitSet (conjSubgroup σ Γ),
      ξ ≠ (∞ : OnePoint ℝ) ∧ ξ ≠ ((0 : ℝ) : OnePoint ℝ) := by
    by_cases h1_inf : ξ₁ = ∞
    · by_cases h2_0 : ξ₂ = ((0 : ℝ) : OnePoint ℝ)
      · exact ⟨ξ₃, hξ₃, h1_inf ▸ h13.symm, h2_0 ▸ h23.symm⟩
      · exact ⟨ξ₂, hξ₂, h1_inf ▸ h12.symm, h2_0⟩
    · by_cases h1_0 : ξ₁ = ((0 : ℝ) : OnePoint ℝ)
      · by_cases h2_inf : ξ₂ = ∞
        · exact ⟨ξ₃, hξ₃, h2_inf ▸ h23.symm, h1_0 ▸ h13.symm⟩
        · exact ⟨ξ₂, hξ₂, h2_inf, h1_0 ▸ h12.symm⟩
      · exact ⟨ξ₁, hξ₁, h1_inf, h1_0⟩
  obtain ⟨ξ, hξ_lim, hξ_ne_inf, hξ_ne_zero⟩ := hex_ξ
  obtain ⟨x₀, hx₀⟩ := OnePoint.ne_infty_iff_exists.mp hξ_ne_inf
  have hx₀_ne : x₀ ≠ 0 := by
    intro h0
    apply hξ_ne_zero
    rw [← hx₀, h0]
  obtain ⟨β, hβ_lim⟩ := exists_smul_infty_tendsto_of_mem_limitSet (conjSubgroup σ Γ) hΓσ_ne hξ_lim
  rw [← hx₀] at hβ_lim
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (hβ_lim.eventually (isOpen_ne.mem_nhds (OnePoint.coe_ne_infty x₀)))
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    (hβ_lim.eventually (isOpen_ne.mem_nhds (fun h ↦ hx₀_ne (OnePoint.coe_eq_coe.mp h))))
  let n₀ := max N₀ N₁
  let η₁ : conjSubgroup σ Γ := β n₀
  obtain ⟨A₁, hA₁⟩ := QuotientGroup.mk_surjective (η₁ : PSL(2, ℝ))
  have hη₁_ne_inf : (η₁ : PSL(2, ℝ)) • (∞ : OnePoint ℝ) ≠ ∞ := hN₀ n₀ (le_max_left N₀ N₁)
  have hη₁_ne_zero : (η₁ : PSL(2, ℝ)) • (∞ : OnePoint ℝ) ≠ ((0 : ℝ) : OnePoint ℝ) :=
    hN₁ n₀ (le_max_right N₀ N₁)
  have hc₁ : A₁ 1 0 ≠ 0 := by
    intro hc0
    apply hη₁_ne_inf
    rw [← hA₁]
    exact (mk_smul_infty_eq_infty_iff A₁).mpr hc0
  have ha₁ : A₁ 0 0 ≠ 0 := by
    intro ha0
    apply hη₁_ne_zero
    rw [← hA₁]
    have h1 := (mk_smul_infty_eq_coe_iff (A := A₁)).mpr ⟨hc₁, (div_mul_cancel₀ _ hc₁).symm⟩
    simpa [ha0] using h1
  by_cases hbd₁ : A₁ 0 1 ≠ 0 ∧ A₁ 1 1 ≠ 0
  · exact ⟨η₁, A₁, hA₁, ha₁, hbd₁.1, hc₁, hbd₁.2⟩
  · have hex_η₂ : ∃ η₂ : conjSubgroup σ Γ,
        (η₂ : PSL(2, ℝ)) • ((0 : ℝ) : OnePoint ℝ) ≠ ((0 : ℝ) : OnePoint ℝ) :=
      exists_not_smul_eq_self_of_isNonElementary (conjSubgroup σ Γ) hΓσ_ne ((0 : ℝ) : OnePoint ℝ)
    obtain ⟨η₂, hη₂⟩ := hex_η₂
    obtain ⟨A₂, hA₂⟩ := QuotientGroup.mk_surjective (η₂ : PSL(2, ℝ))
    have hb₂ : A₂ 0 1 ≠ 0 := by
      intro hb0
      apply hη₂
      rw [← hA₂]
      conv_lhs => rw [← TauCeti.UpperHalfPlane.pslS_smul_infty]
      rw [← mul_smul]
      let S_sl : SL(2, ℝ) := ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩
      have hS_sl : (TauCeti.pslS : PSL(2, ℝ)) = (S_sl : PSL(2, ℝ)) := by
        apply eq_of_smul_eq_smul (α := ℍ)
        intro z
        apply UpperHalfPlane.coe_injective
        rw [TauCeti.UpperHalfPlane.pslS_smul, ModularGroup.coe_S_smul, UpperHalfPlane.pslMk_smul,
          UpperHalfPlane.coe_specialLinearGroup_apply]
        simp [S_sl]
      rw [hS_sl, ← QuotientGroup.mk_mul]
      have hd₂ : A₂ 1 1 ≠ 0 := by
        intro hd0
        have hdet := A₂.fin_two_mul_sub_mul_eq_one
        rw [hb0, hd0] at hdet
        norm_num at hdet
      have hmul00 (X Y : SL(2, ℝ)) : (X * Y) 0 0 = X 0 0 * Y 0 0 + X 0 1 * Y 1 0 := by
        simp [Matrix.mul_apply, Fin.sum_univ_two]
      have hmul10 (X Y : SL(2, ℝ)) : (X * Y) 1 0 = X 1 0 * Y 0 0 + X 1 1 * Y 1 0 := by
        simp [Matrix.mul_apply, Fin.sum_univ_two]
      have h10_ne : (A₂ * S_sl) 1 0 ≠ 0 := by
        rw [hmul10]
        simpa [S_sl] using hd₂
      have h00_eq : (A₂ * S_sl) 0 0 = 0 * (A₂ * S_sl) 1 0 := by
        rw [hmul00]
        simp [S_sl, hb0]
      exact (mk_smul_infty_eq_coe_iff (A := A₂ * S_sl)).mpr ⟨h10_ne, h00_eq⟩
    have hex_M : ∃ (η_M : conjSubgroup σ Γ) (M : SL(2, ℝ)),
        ((M : PSL(2, ℝ))) = (η_M : PSL(2, ℝ)) ∧ M 0 0 ≠ 0 ∧ M 0 1 ≠ 0 := by
      by_cases hb₁ : A₁ 0 1 ≠ 0
      · exact ⟨η₁, A₁, hA₁, ha₁, hb₁⟩
      · push Not at hb₁
        have hd₁ : A₁ 1 1 ≠ 0 := by
          intro hd0
          have hdet := A₁.fin_two_mul_sub_mul_eq_one
          rw [hb₁, hd0] at hdet
          norm_num at hdet
        by_cases ha₂ : A₂ 0 0 ≠ 0
        · refine ⟨η₁ * η₂, A₁ * A₂, ?_, ?_, ?_⟩
          · simp only [Subgroup.coe_mul, ← hA₁, ← hA₂, QuotientGroup.mk_mul]
          · simp [Matrix.mul_apply, Fin.sum_univ_two, hb₁, ha₁, ha₂]
          · simp [Matrix.mul_apply, Fin.sum_univ_two, hb₁, ha₁, hb₂]
        · push Not at ha₂
          have hc₂ : A₂ 1 0 ≠ 0 := by
            intro hc0
            have hdet := A₂.fin_two_mul_sub_mul_eq_one
            rw [ha₂, hc0] at hdet
            norm_num at hdet
          refine ⟨η₁ * η₂ * η₁, A₁ * A₂ * A₁, ?_, ?_, ?_⟩
          · simp only [Subgroup.coe_mul, ← hA₁, ← hA₂, QuotientGroup.mk_mul]
          · simp [Matrix.mul_apply, Fin.sum_univ_two, hb₁, ha₂, ha₁, hb₂, hc₁]
          · simp [Matrix.mul_apply, Fin.sum_univ_two, hb₁, ha₂, ha₁, hb₂, hd₁]
    obtain ⟨η_M, M, hM, hM00, hM01⟩ := hex_M
    let d_el : conjSubgroup σ Γ := ⟨((dilation ℓ : SL(2, ℝ)) : PSL(2, ℝ)), hh⟩
    have hd_pow (n : ℕ) :
        ((d_el ^ n : conjSubgroup σ Γ) : PSL(2, ℝ)) =
          ((dilation ((n : ℝ) * ℓ) : SL(2, ℝ)) : PSL(2, ℝ)) := by
      simp only [Subgroup.coe_pow]
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, ih]
        dsimp [d_el]
        push_cast
        rw [add_mul, one_mul, dilation_add, QuotientGroup.mk_mul]
    let P : ℕ → SL(2, ℝ) := fun n ↦ A₁ * dilation ((n : ℝ) * ℓ) * M
    have hP_mk (n : ℕ) : ((P n : SL(2, ℝ)) : PSL(2, ℝ)) =
        ((η₁ * d_el ^ n * η_M : conjSubgroup σ Γ) : PSL(2, ℝ)) := by
      simp only [Subgroup.coe_mul, hd_pow, ← hA₁, ← hM, P, QuotientGroup.mk_mul]
    have hexp_top : Tendsto (fun n : ℕ ↦ Real.exp ((n : ℝ) * ℓ / 2)) atTop atTop := by
      refine Real.tendsto_exp_atTop.comp ?_
      have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) * (ℓ / 2)) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_mul_const (half_pos hℓ)
      refine h1.congr fun n ↦ by ring
    have hexp_neg : Tendsto (fun n : ℕ ↦ Real.exp (-((n : ℝ) * ℓ / 2))) atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ?_)
      have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) * (ℓ / 2)) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_mul_const (half_pos hℓ)
      refine h1.congr fun n ↦ by ring
    have h_entry_ne (a₁ a₂ b₁ b₂ : ℝ) (ha : a₁ * a₂ ≠ 0) :
        ∀ᶠ n : ℕ in atTop,
          a₁ * a₂ * Real.exp ((n : ℝ) * ℓ / 2) + b₁ * b₂ * Real.exp (-((n : ℝ) * ℓ / 2)) ≠ 0 := by
      have hlead := (hexp_top.const_mul_atTop (abs_pos.mpr ha)).eventually (eventually_gt_atTop 1)
      have hrem : Tendsto (fun n : ℕ ↦ |b₁ * b₂| * Real.exp (-((n : ℝ) * ℓ / 2))) atTop (𝓝 0) := by
        simpa only [mul_zero] using hexp_neg.const_mul |b₁ * b₂|
      filter_upwards [hlead, hrem.eventually (Iio_mem_nhds zero_lt_one)] with n h1 h2 h0
      have htri : |a₁ * a₂| * Real.exp ((n : ℝ) * ℓ / 2) -
          |b₁ * b₂| * Real.exp (-((n : ℝ) * ℓ / 2)) ≤
          |a₁ * a₂ * Real.exp ((n : ℝ) * ℓ / 2) + b₁ * b₂ * Real.exp (-((n : ℝ) * ℓ / 2))| := by
        have hsub := abs_sub_abs_le_abs_sub
          (a₁ * a₂ * Real.exp ((n : ℝ) * ℓ / 2)) (-(b₁ * b₂ * Real.exp (-((n : ℝ) * ℓ / 2))))
        simp only [sub_neg_eq_add, abs_neg, abs_mul, abs_of_pos (Real.exp_pos _)] at hsub
        simpa only [abs_mul] using hsub
      rw [h0, abs_zero] at htri
      linarith
    obtain ⟨n, hn⟩ := eventually_atTop.mp
      ((h_entry_ne (A₁ 0 0) (M 0 0) (A₁ 0 1) (M 1 0) (mul_ne_zero ha₁ hM00)).and
        ((h_entry_ne (A₁ 0 0) (M 0 1) (A₁ 0 1) (M 1 1) (mul_ne_zero ha₁ hM01)).and
          ((h_entry_ne (A₁ 1 0) (M 0 0) (A₁ 1 1) (M 1 0) (mul_ne_zero hc₁ hM00)).and
            (h_entry_ne (A₁ 1 0) (M 0 1) (A₁ 1 1) (M 1 1) (mul_ne_zero hc₁ hM01)))))
    obtain ⟨hn00, hn01, hn10, hn11⟩ := hn n le_rfl
    refine ⟨η₁ * d_el ^ n * η_M, P n, hP_mk n, ?_, ?_, ?_, ?_⟩
    · have h00 : P n 0 0 =
          A₁ 0 0 * M 0 0 * Real.exp ((n : ℝ) * ℓ / 2) +
            A₁ 0 1 * M 1 0 * Real.exp (-((n : ℝ) * ℓ / 2)) := by
        simp [P, Matrix.mul_apply, Fin.sum_univ_two]; ring
      rw [h00]; exact hn00
    · have h01 : P n 0 1 =
          A₁ 0 0 * M 0 1 * Real.exp ((n : ℝ) * ℓ / 2) +
            A₁ 0 1 * M 1 1 * Real.exp (-((n : ℝ) * ℓ / 2)) := by
        simp [P, Matrix.mul_apply, Fin.sum_univ_two]; ring
      rw [h01]; exact hn01
    · have h10 : P n 1 0 =
          A₁ 1 0 * M 0 0 * Real.exp ((n : ℝ) * ℓ / 2) +
            A₁ 1 1 * M 1 0 * Real.exp (-((n : ℝ) * ℓ / 2)) := by
        simp [P, Matrix.mul_apply, Fin.sum_univ_two]; ring
      rw [h10]; exact hn10
    · have h11 : P n 1 1 =
          A₁ 1 0 * M 0 1 * Real.exp ((n : ℝ) * ℓ / 2) +
            A₁ 1 1 * M 1 1 * Real.exp (-((n : ℝ) * ℓ / 2)) := by
        simp [P, Matrix.mul_apply, Fin.sum_univ_two]; ring
      rw [h11]; exact hn11

/-- Any non-elementary conjugate subgroup `conjSubgroup σ Γ` containing `dilation ℓ` (`ℓ > 0`)
contains an element represented by `A : SL(2, ℝ)` with `A 0 1 ≠ 0`, `A 1 0 ≠ 0`, `A 1 1 ≠ 0`,
and `1 < |A 0 1 * A 1 0|`. -/
theorem exists_good_conj_matrix_of_isNonElementary (Γ : Subgroup PSL(2, ℝ))
    [DiscreteTopology Γ] (hne : IsNonElementary Γ) (σ : PSL(2, ℝ)) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (hh : ((dilation ℓ : SL(2, ℝ)) : PSL(2, ℝ)) ∈ conjSubgroup σ Γ) :
    ∃ (η : conjSubgroup σ Γ) (A : SL(2, ℝ)),
      ((A : PSL(2, ℝ))) = (η : PSL(2, ℝ)) ∧
      A 0 1 ≠ 0 ∧ A 1 0 ≠ 0 ∧ A 1 1 ≠ 0 ∧ 1 < |A 0 1 * A 1 0| := by
  obtain ⟨η₀, A₀, hA₀, ha₀, hb₀, hc₀, hd₀⟩ :=
    exists_four_nonzero_entries_of_isNonElementary Γ hne σ ℓ hℓ hh
  let d_el : conjSubgroup σ Γ := ⟨((dilation ℓ : SL(2, ℝ)) : PSL(2, ℝ)), hh⟩
  have hd_pow (n : ℕ) :
      ((d_el ^ n : conjSubgroup σ Γ) : PSL(2, ℝ)) =
        ((dilation ((n : ℝ) * ℓ) : SL(2, ℝ)) : PSL(2, ℝ)) := by
    simp only [Subgroup.coe_pow]
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ih]
      dsimp [d_el]
      push_cast
      rw [add_mul, one_mul, dilation_add, QuotientGroup.mk_mul]
  let M : ℕ → SL(2, ℝ) := fun n ↦ A₀ * dilation ((n : ℝ) * ℓ) * A₀
  have hM_mk (n : ℕ) : ((M n : SL(2, ℝ)) : PSL(2, ℝ)) =
      ((η₀ * d_el ^ n * η₀ : conjSubgroup σ Γ) : PSL(2, ℝ)) := by
    simp only [Subgroup.coe_mul, hd_pow, ← hA₀, M, QuotientGroup.mk_mul]
  have hM01 (n : ℕ) : M n 0 1 =
      A₀ 0 0 * A₀ 0 1 * Real.exp ((n : ℝ) * ℓ / 2) +
        A₀ 0 1 * A₀ 1 1 * Real.exp (-((n : ℝ) * ℓ / 2)) := by
    simp [M, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have hM10 (n : ℕ) : M n 1 0 =
      A₀ 1 0 * A₀ 0 0 * Real.exp ((n : ℝ) * ℓ / 2) +
        A₀ 1 1 * A₀ 1 0 * Real.exp (-((n : ℝ) * ℓ / 2)) := by
    simp [M, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have hM11 (n : ℕ) : M n 1 1 =
      A₀ 1 0 * A₀ 0 1 * Real.exp ((n : ℝ) * ℓ / 2) +
        A₀ 1 1 ^ 2 * Real.exp (-((n : ℝ) * ℓ / 2)) := by
    simp [M, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have hexp_top : Tendsto (fun n : ℕ ↦ Real.exp ((n : ℝ) * ℓ / 2)) atTop atTop := by
    refine Real.tendsto_exp_atTop.comp ?_
    have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) * (ℓ / 2)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const (half_pos hℓ)
    refine h1.congr fun n ↦ by ring
  have hexp_neg_zero : Tendsto (fun n : ℕ ↦ Real.exp (-((n : ℝ) * ℓ / 2))) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ?_)
    have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) * (ℓ / 2)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const (half_pos hℓ)
    refine h1.congr fun n ↦ by ring
  have h01_abs_top : Tendsto (fun n : ℕ ↦ |M n 0 1|) atTop atTop := by
    have hlead : Tendsto (fun n : ℕ ↦ |A₀ 0 0 * A₀ 0 1| * Real.exp ((n : ℝ) * ℓ / 2)) atTop atTop :=
      hexp_top.const_mul_atTop (abs_pos.mpr (mul_ne_zero ha₀ hb₀))
    have hrem : Tendsto (fun n : ℕ ↦ |A₀ 0 1 * A₀ 1 1| * Real.exp (-((n : ℝ) * ℓ / 2)))
        atTop (𝓝 0) := by
      simpa using hexp_neg_zero.const_mul |A₀ 0 1 * A₀ 1 1|
    rw [tendsto_atTop] at hlead ⊢
    intro B
    filter_upwards [hlead (B + 1), hrem.eventually (Iio_mem_nhds zero_lt_one)] with n h1 h2
    have htri : |A₀ 0 0 * A₀ 0 1| * Real.exp ((n : ℝ) * ℓ / 2) -
        |A₀ 0 1 * A₀ 1 1| * Real.exp (-((n : ℝ) * ℓ / 2)) ≤ |M n 0 1| := by
      rw [hM01 n]
      have hsub := abs_sub_abs_le_abs_sub
        (A₀ 0 0 * A₀ 0 1 * Real.exp ((n : ℝ) * ℓ / 2))
        (-(A₀ 0 1 * A₀ 1 1 * Real.exp (-((n : ℝ) * ℓ / 2))))
      simp only [sub_neg_eq_add, abs_neg, abs_mul,
        abs_of_pos (Real.exp_pos _)] at hsub
      simpa only [abs_mul] using hsub
    linarith
  have h10_abs_top : Tendsto (fun n : ℕ ↦ |M n 1 0|) atTop atTop := by
    have hlead : Tendsto (fun n : ℕ ↦ |A₀ 1 0 * A₀ 0 0| * Real.exp ((n : ℝ) * ℓ / 2)) atTop atTop :=
      hexp_top.const_mul_atTop (abs_pos.mpr (mul_ne_zero hc₀ ha₀))
    have hrem : Tendsto (fun n : ℕ ↦ |A₀ 1 1 * A₀ 1 0| * Real.exp (-((n : ℝ) * ℓ / 2)))
        atTop (𝓝 0) := by
      simpa using hexp_neg_zero.const_mul |A₀ 1 1 * A₀ 1 0|
    rw [tendsto_atTop] at hlead ⊢
    intro B
    filter_upwards [hlead (B + 1), hrem.eventually (Iio_mem_nhds zero_lt_one)] with n h1 h2
    have htri : |A₀ 1 0 * A₀ 0 0| * Real.exp ((n : ℝ) * ℓ / 2) -
        |A₀ 1 1 * A₀ 1 0| * Real.exp (-((n : ℝ) * ℓ / 2)) ≤ |M n 1 0| := by
      rw [hM10 n]
      have hsub := abs_sub_abs_le_abs_sub
        (A₀ 1 0 * A₀ 0 0 * Real.exp ((n : ℝ) * ℓ / 2))
        (-(A₀ 1 1 * A₀ 1 0 * Real.exp (-((n : ℝ) * ℓ / 2))))
      simp only [sub_neg_eq_add, abs_neg, abs_mul,
        abs_of_pos (Real.exp_pos _)] at hsub
      simpa only [abs_mul] using hsub
    linarith
  have h11_abs_top : Tendsto (fun n : ℕ ↦ |M n 1 1|) atTop atTop := by
    have hlead : Tendsto (fun n : ℕ ↦ |A₀ 1 0 * A₀ 0 1| * Real.exp ((n : ℝ) * ℓ / 2)) atTop atTop :=
      hexp_top.const_mul_atTop (abs_pos.mpr (mul_ne_zero hc₀ hb₀))
    have hrem : Tendsto (fun n : ℕ ↦ |A₀ 1 1 ^ 2| * Real.exp (-((n : ℝ) * ℓ / 2)))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using hexp_neg_zero.const_mul |A₀ 1 1 ^ 2|
    rw [tendsto_atTop] at hlead ⊢
    intro B
    filter_upwards [hlead (B + 1), hrem.eventually (Iio_mem_nhds zero_lt_one)] with n h1 h2
    have htri : |A₀ 1 0 * A₀ 0 1| * Real.exp ((n : ℝ) * ℓ / 2) -
        |A₀ 1 1 ^ 2| * Real.exp (-((n : ℝ) * ℓ / 2)) ≤ |M n 1 1| := by
      rw [hM11 n]
      have hsub := abs_sub_abs_le_abs_sub
        (A₀ 1 0 * A₀ 0 1 * Real.exp ((n : ℝ) * ℓ / 2))
        (-(A₀ 1 1 ^ 2 * Real.exp (-((n : ℝ) * ℓ / 2))))
      simp only [sub_neg_eq_add, abs_neg, abs_mul,
        abs_of_pos (Real.exp_pos _)] at hsub
      simpa only [abs_mul] using hsub
    linarith
  obtain ⟨n, hn⟩ := eventually_atTop.mp
    ((h01_abs_top.eventually (eventually_gt_atTop 2)).and
      ((h10_abs_top.eventually (eventually_gt_atTop 2)).and
        (h11_abs_top.eventually (eventually_gt_atTop 1))))
  obtain ⟨hn01, hn10, hn11⟩ := hn n le_rfl
  refine ⟨η₀ * d_el ^ n * η₀, M n, hM_mk n, ?_, ?_, ?_, ?_⟩
  · exact abs_pos.mp (by linarith)
  · exact abs_pos.mp (by linarith)
  · exact abs_pos.mp (by linarith)
  · rw [abs_mul]
    nlinarith


/-- Invariance of horocyclic limit points under conjugation: `∞ ∈ Λ_h(g Γ g⁻¹) ↔ g • ∞ ∈ Λ_h(Γ)`. -/
theorem infty_mem_horocyclicLimitSet_conjSubgroup_iff {g : PSL(2, ℝ)}
    {Γ : Subgroup PSL(2, ℝ)} :
    (∞ : OnePoint ℝ) ∈ horocyclicLimitSet (conjSubgroup g Γ) ↔
      g • (∞ : OnePoint ℝ) ∈ horocyclicLimitSet Γ := by
  refine ⟨fun hh ↦ ?_, infty_mem_horocyclicLimitSet_conjSubgroup⟩
  have hlim : g • (∞ : OnePoint ℝ) ∈ limitSet Γ :=
    (mem_limitSet_conjSubgroup_iff g Γ ∞).mp hh.1
  by_contra hnot
  rw [mem_horocyclicLimitSet_iff] at hnot
  push Not at hnot
  obtain ⟨O, hO, hfin⟩ := hnot hlim
  have hO_inv : IsOpenHoroballAt (∞ : OnePoint ℝ) (g⁻¹ • O) := by
    have h1 := (isOpenHoroballAt_smul_iff g⁻¹ (g • (∞ : OnePoint ℝ)) O).mpr hO
    rwa [inv_smul_smul] at h1
  obtain ⟨R₀, hR₀, hO_eq⟩ := isOpenHoroballAt_infty_iff.mp hO_inv
  let F := O ∩ Set.range (fun γ : Γ ↦ (γ : PSL(2, ℝ)) • UpperHalfPlane.I)
  obtain ⟨B, hB⟩ := (hfin.image (fun w : ℍ ↦ (g⁻¹ • w).im)).bddAbove
  let M := max R₀ B + 1
  have hM : 0 < M := by linarith [le_max_left R₀ B]
  have hbound (γ : Γ) : (g⁻¹ • ((γ : PSL(2, ℝ)) • UpperHalfPlane.I)).im ≤ M := by
    by_cases hmem : (γ : PSL(2, ℝ)) • UpperHalfPlane.I ∈ O
    · have h1 := hB ⟨(γ : PSL(2, ℝ)) • UpperHalfPlane.I, ⟨hmem, ⟨γ, rfl⟩⟩, rfl⟩
      linarith [le_max_right R₀ B]
    · have hnot_hb : g⁻¹ • ((γ : PSL(2, ℝ)) • UpperHalfPlane.I) ∉ horoballAtInfty R₀ := by
        rw [← hO_eq, Set.mem_smul_set_iff_inv_smul_mem, inv_inv, smul_inv_smul]
        exact hmem
      rw [mem_horoballAtInfty_iff, not_lt] at hnot_hb
      linarith [le_max_left R₀ B]
  let D := Real.exp (dist (g • UpperHalfPlane.I) UpperHalfPlane.I)
  have hD : 0 < D := Real.exp_pos _
  let R := M * D + 1
  have hR : 0 < R := by positivity
  have hO' : IsOpenHoroballAt (∞ : OnePoint ℝ) (horoballAtInfty R) :=
    isOpenHoroballAt_infty_iff.mpr ⟨R, hR, rfl⟩
  obtain ⟨z, hzO, β, rfl⟩ := (hh.2 _ hO').nonempty
  rw [mem_horoballAtInfty_iff] at hzO
  let γ : Γ := ⟨g * (β : PSL(2, ℝ)) * g⁻¹, β.2⟩
  have h_direct : g⁻¹ • ((γ : PSL(2, ℝ)) • UpperHalfPlane.I) =
      (β : PSL(2, ℝ)) • (g⁻¹ • UpperHalfPlane.I) := by
    dsimp [γ]
    simp [mul_smul]
  have h_im_direct : ((β : PSL(2, ℝ)) • UpperHalfPlane.I).im ≤
      (g⁻¹ • ((γ : PSL(2, ℝ)) • UpperHalfPlane.I)).im * D := by
    rw [h_direct]
    have h6 := UpperHalfPlane.im_le_im_mul_exp_dist
      ((β : PSL(2, ℝ)) • UpperHalfPlane.I) ((β : PSL(2, ℝ)) • (g⁻¹ • UpperHalfPlane.I))
    have hd6 : dist ((β : PSL(2, ℝ)) • UpperHalfPlane.I)
        ((β : PSL(2, ℝ)) • (g⁻¹ • UpperHalfPlane.I)) =
        dist (g • UpperHalfPlane.I) UpperHalfPlane.I := by
      rw [dist_smul]
      have hd_g := dist_smul g UpperHalfPlane.I (g⁻¹ • UpperHalfPlane.I)
      rw [smul_inv_smul] at hd_g
      rw [← hd_g]
    rwa [hd6] at h6
  have h1 := mul_le_mul_of_nonneg_right (hbound γ) hD.le
  dsimp [R] at hzO
  linarith


end Papers.arxiv_2512_13519
