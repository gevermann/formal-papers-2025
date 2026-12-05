module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. V. Ivanov, "An etude on a
   renormalization", arXiv:2504.12818, https://arxiv.org/abs/2504.12818, DOI:
   https://doi.org/10.1142/S0219025725500092. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_12818.QuarticVanishing
public import Mathlib.Analysis.Analytic.OfScalars

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Regularization and Renormalization of the Quartic Partition Function

Section 2 (`34_eng.tex:360-434`, Theorem 2 and Remark 8) of A. V. Ivanov's *An etude on a
renormalization* (`arXiv:2504.12818`, DOI `10.1142/S0219025725500092`), under standard Lean axioms:
regularized limit (`34-27`), shifted integral (`34-28`–`34-29`), renormalized factorization
(`34-30`–`34-32`, `34-r-6`), limit removal (`34-22`), entire analyticity / a.e. non-vanishing
(`34-33`), and discrepancy witnesses (`34_eng.tex:377,379,381-382`); see
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2504_12818

open MeasureTheory Filter Topology Real Complex
open scoped NNReal ENNReal FourierTransform

/-! ## Regularized quartic partition function -/

private lemma regBeta_pos_of_pos {β : ℕ → ℝ} (hβ : ∀ j, 0 < β j) {ρ : ℝ → ℝ}
    (hpos : ∀ x : ℝ, 0 ≤ x → 0 < ρ x) (Λ : ℝ) (j : ℕ) : 0 < regBeta β ρ Λ j :=
  regBeta_pos (hβ j) (hpos _ (Real.sqrt_nonneg _))

private lemma phiFin_regBeta_eq_prod_cpow (n : ℕ) (s : ℝ) {β : ℕ → ℝ} (hβ : ∀ j, 0 < β j)
    {ρ : ℝ → ℝ} (hpos : ∀ x : ℝ, 0 ≤ x → 0 < ρ x) (Λ : ℝ) : phiFin n s (regBeta β ρ Λ) =
    ∏ j ∈ Finset.range n,
      (1 - Complex.I * (s : ℂ) * (invRegBeta β ρ Λ j : ℂ)) ^ (-(1 : ℂ) / 2) := by
  rw [phiFin_eq_prod_cpow n s (regBeta_pos_of_pos hβ hpos Λ)]
  exact Finset.prod_congr rfl fun _ _ ↦ by
    rw [div_eq_mul_inv, ← ofReal_inv, regBeta_inv_eq, mul_assoc]

private lemma continuous_phiFin (n : ℕ) {β : ℕ → ℝ} (hβ : ∀ j, 0 < β j) :
    Continuous (fun s : ℝ ↦ phiFin n s β) := by
  rw [show (fun s : ℝ ↦ phiFin n s β) = fun s : ℝ ↦ (fFin n s β : ℂ) *
    Complex.exp (Complex.I * (gFin n s β : ℂ) / 2) from
      funext fun s ↦ phiFin_eq_fFin_mul_cexp_gFin n s hβ]
  refine (Complex.continuous_ofReal.comp ?_).mul (Complex.continuous_exp.comp
    (((Complex.continuous_ofReal.comp ?_).const_mul Complex.I).div_const 2))
  · simp_rw [fFin_def]; exact continuous_finsetProd _ fun _ _ ↦
      Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inl (by positivity)
  · simp_rw [gFin_def]; exact continuous_finsetSum _ fun _ _ ↦
      Real.continuous_arctan.comp (by fun_prop)

private lemma norm_exp_neg_sq_div (lam s : ℝ) :
    ‖Complex.exp (-(s : ℂ) ^ 2 / (4 * (lam : ℂ)))‖ = Real.exp (-s ^ 2 / (4 * lam)) := by
  rw [Complex.norm_exp, show -(s : ℂ) ^ 2 / (4 * (lam : ℂ)) =
    ((-s ^ 2 / (4 * lam) : ℝ) : ℂ) by push_cast; ring, ofReal_re]

private lemma integrable_exp_neg_sq_div {lam : ℝ} (hlam : 0 < lam) :
    Integrable (fun s : ℝ ↦ Real.exp (-s ^ 2 / (4 * lam))) :=
  (integrable_exp_neg_mul_sq (inv_pos.mpr (by positivity : 0 < 4 * lam))).congr
    (Filter.Eventually.of_forall fun _ ↦ by dsimp only; congr 1; ring)

private lemma norm_cexp_neg_I_mul_div_two (x : ℝ) :
    ‖Complex.exp (-Complex.I * (x : ℂ) / 2)‖ = 1 := by
  rw [show -Complex.I * (x : ℂ) / 2 = Complex.I * ((-x / 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_exp_I_mul_ofReal]

private lemma tendsto_integral_exp_phiFin_regBeta {β : ℕ → ℝ} (hβ : InBClass 2 β)
    (R : RegularizingData β) {lam : ℝ} (hlam : 0 < lam) (hpos : ∀ x : ℝ, 0 ≤ x → 0 < R.ρ x)
    {Λ : ℝ} (hΛ : Summable (invRegBeta β R.ρ Λ)) (E : ℝ → ℂ) (hE_cont : Continuous E)
    (hE_norm : ∀ s : ℝ, ‖E s‖ ≤ 1) :
    Tendsto (fun n : ℕ ↦ (((4 * Real.pi * lam) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) * ∫ s : ℝ,
      Complex.exp (-(s : ℂ) ^ 2 / (4 * (lam : ℂ))) * phiFin n s (regBeta β R.ρ Λ) * E s)
      atTop (𝓝 ((((4 * Real.pi * lam) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) * ∫ s : ℝ,
        Complex.exp (-(s : ℂ) ^ 2 / (4 * (lam : ℂ))) *
          phiInvLim s (invRegBeta β R.ρ Λ) * E s)) :=
  tendsto_const_nhds.mul <| tendsto_integral_of_dominated_convergence
    (fun s : ℝ ↦ Real.exp (-s ^ 2 / (4 * lam)))
    (fun n ↦ have := continuous_phiFin n (regBeta_pos_of_pos hβ.pos hpos Λ); by fun_prop)
    (integrable_exp_neg_sq_div hlam) (fun n ↦ Filter.Eventually.of_forall fun s ↦ by
      rw [norm_mul, norm_mul, norm_exp_neg_sq_div, phiFin_regBeta_eq_prod_cpow n s hβ.pos hpos Λ]
      exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (Real.exp_pos _).le
        (norm_prod_cpow_invRegBeta_le_one R n s Λ)) (norm_nonneg _)).trans
        (mul_le_of_le_one_right (Real.exp_pos _).le (hE_norm s)))
    (Filter.Eventually.of_forall fun s ↦ (tendsto_const_nhds.mul (by
      simpa only [phiFin_regBeta_eq_prod_cpow _ s hβ.pos hpos Λ] using
        hasPhiInvLim_invRegBeta hβ R hΛ s)).mul tendsto_const_nhds)

/-- Convergence of `Z_n(λ, β(Λ))` for fixed `Λ` with summable `1 / β_j(Λ)` (`34-27`). -/
theorem tendsto_zFin_regBeta_of_summable {β : ℕ → ℝ} (hβ : InBClass 2 β)
    (R : RegularizingData β) {lam : ℝ} (hlam : 0 < lam) (hpos : ∀ x : ℝ, 0 ≤ x → 0 < R.ρ x)
    {Λ : ℝ} (hΛ : Summable (invRegBeta β R.ρ Λ)) :
    Tendsto (fun n : ℕ ↦ (zFin n lam (regBeta β R.ρ Λ) : ℂ)) atTop
      (𝓝 ((((4 * Real.pi * lam) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) * ∫ s : ℝ,
        Complex.exp (-(s : ℂ) ^ 2 / (4 * (lam : ℂ))) * phiInvLim s (invRegBeta β R.ρ Λ))) := by
  simp_rw [fun n ↦ zFin_eq_hubbard_stratonovich n hlam (regBeta_pos_of_pos hβ.pos hpos Λ)]
  simpa only [mul_one] using tendsto_integral_exp_phiFin_regBeta hβ R hlam hpos hΛ
    (fun _ ↦ 1) continuous_const (fun _ ↦ by norm_num)

/-- Eventually in `Λ`, `Z_n(λ, β(Λ))` converges to the regularized integral (`34-27`). -/
theorem tendsto_zFin_regBeta {β : ℕ → ℝ} (hβ : InBClass 2 β) (R : RegularizingData β)
    {lam : ℝ} (hlam : 0 < lam) (hpos : ∀ x : ℝ, 0 ≤ x → 0 < R.ρ x) :
    ∀ᶠ Λ in atTop, Tendsto (fun n : ℕ ↦ (zFin n lam (regBeta β R.ρ Λ) : ℂ)) atTop
      (𝓝 ((((4 * Real.pi * lam) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) * ∫ s : ℝ,
        Complex.exp (-(s : ℂ) ^ 2 / (4 * (lam : ℂ))) * phiInvLim s (invRegBeta β R.ρ Λ))) :=
  R.summable_invRegBeta.mono fun _ hΛ ↦ tendsto_zFin_regBeta_of_summable hβ R hlam hpos hΛ

/-- Regularized partition function identity `Z(λ, β(Λ))` (`34-27`). -/
theorem zLim_regBeta_eq_integral {β : ℕ → ℝ} (hβ : InBClass 2 β) (R : RegularizingData β)
    {lam : ℝ} (hlam : 0 < lam) (hpos : ∀ x : ℝ, 0 ≤ x → 0 < R.ρ x) :
    ∀ᶠ Λ in atTop, (zLim lam (regBeta β R.ρ Λ) : ℂ) =
      (((4 * Real.pi * lam) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) * ∫ s : ℝ,
        Complex.exp (-(s : ℂ) ^ 2 / (4 * (lam : ℂ))) * phiInvLim s (invRegBeta β R.ρ Λ) := by
  filter_upwards [tendsto_zFin_regBeta hβ R hlam hpos] with Λ hΛ
  have hre : Tendsto (fun n ↦ zFin n lam (regBeta β R.ρ Λ)) atTop (𝓝 _) :=
    Complex.continuous_re.continuousAt.tendsto.comp hΛ
  have him := tendsto_nhds_unique
    (Complex.continuous_im.continuousAt.tendsto.comp hΛ) tendsto_const_nhds
  rw [zLim_def, hre.limUnder_eq]; exact Complex.ext rfl him.symm

/-! ## Pre-limit renormalized integral and shifted quartic identity -/

/-- Pre-limit renormalized quartic partition function `Z_r(λ, β(Λ), θ)` (`34-28`). -/
noncomputable def zRenormPre (lam : ℝ) (β : ℕ → ℝ) (R : RegularizingData β) (θ Λ : ℝ) : ℂ :=
  (((4 * Real.pi * lam) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) * ∫ s : ℝ,
    Complex.exp (-(s : ℂ) ^ 2 / (4 * (lam : ℂ))) * phiInvLim s (invRegBeta β R.ρ Λ) *
      Complex.exp (-Complex.I * (s : ℂ) * ((R.r Λ : ℂ) + (θ : ℂ)) / 2)

lemma zRenormPre_def (lam : ℝ) (β : ℕ → ℝ) (R : RegularizingData β) (θ Λ : ℝ) :
    zRenormPre lam β R θ Λ = (((4 * Real.pi * lam) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) * ∫ s : ℝ,
      Complex.exp (-(s : ℂ) ^ 2 / (4 * (lam : ℂ))) * phiInvLim s (invRegBeta β R.ρ Λ) *
        Complex.exp (-Complex.I * (s : ℂ) * ((R.r Λ : ℂ) + (θ : ℂ)) / 2) := by rfl

/-- Finite-dimensional shifted quartic integral identity (`34-29`). -/
theorem shifted_quartic_fin_integral_eq (n : ℕ) {lam : ℝ} (hlam : 0 < lam)
    {β : ℕ → ℝ} (R : RegularizingData β) (hβ : ∀ j, 0 < β j)
    (hpos : ∀ x : ℝ, 0 ≤ x → 0 < R.ρ x) (θ Λ : ℝ) :
    ((∏ j ∈ Finset.range n, (Real.sqrt (Real.pi / regBeta β R.ρ Λ j))⁻¹ : ℝ) : ℂ) *
      ((∫ a : Fin n → ℝ, Real.exp (-∑ j : Fin n, regBeta β R.ρ Λ j.1 * (a j) ^ 2 -
        lam * ((∑ j : Fin n, (a j) ^ 2) - (R.r Λ + θ) / 2) ^ 2) : ℝ) : ℂ) =
      (((4 * Real.pi * lam) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) * ∫ s : ℝ,
        Complex.exp (-(s : ℂ) ^ 2 / (4 * (lam : ℂ))) * phiFin n s (regBeta β R.ρ Λ) *
          Complex.exp (-Complex.I * (s : ℂ) * ((R.r Λ : ℂ) + (θ : ℂ)) / 2) := by
  let b := regBeta β R.ρ Λ
  let K : ℝ → ℂ := fun s ↦ Complex.exp (-(s : ℂ) ^ 2 / (4 * (lam : ℂ)))
  let E : ℝ → ℂ := fun s ↦ Complex.exp (-Complex.I * (s : ℂ) * ((R.r Λ : ℂ) + (θ : ℂ)) / 2)
  let F : ℝ → (Fin n → ℝ) → ℂ := fun s a ↦ K s * (∏ j : Fin n, (((Real.sqrt (Real.pi /
    b j.1) : ℝ) : ℂ)⁻¹ * Complex.exp (-(b j.1 : ℂ) * (a j : ℂ) ^ 2 +
      Complex.I * (s : ℂ) * (a j : ℂ) ^ 2))) * E s
  have hG_int : Integrable (fun a : Fin n → ℝ ↦ ∏ j : Fin n,
      ((Real.sqrt (Real.pi / b j.1))⁻¹ * Real.exp (-b j.1 * (a j) ^ 2))) := by
    rw [volume_pi]; exact Integrable.fintype_prod fun (j : Fin n) ↦
      (integrable_exp_neg_mul_sq (regBeta_pos_of_pos hβ hpos Λ j.1)).const_mul _
  have hF_int : Integrable (Function.uncurry F) (volume.prod volume) :=
    ((integrable_exp_neg_sq_div hlam).mul_prod hG_int).mono'
      (by dsimp only [Function.uncurry, F, K, E]; fun_prop)
      (Filter.Eventually.of_forall fun ⟨s, a⟩ ↦ by
        dsimp only [Function.uncurry, F, K, E]
        rw [norm_mul, norm_mul, norm_exp_neg_sq_div, ← ofReal_add, mul_assoc (-Complex.I),
          ← ofReal_mul, norm_cexp_neg_I_mul_div_two, mul_one, norm_prod]
        exact le_of_eq <| congrArg _ <| Finset.prod_congr rfl fun j _ ↦ by
          rw [norm_mul, norm_inv, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
            Complex.norm_exp]; congr 2; simp [← ofReal_pow, Complex.add_re, Complex.mul_re])
  have hs_side : ∫ s : ℝ, K s * phiFin n s b * E s = ∫ s : ℝ, ∫ a : Fin n → ℝ, F s a :=
    integral_congr_ae (Filter.Eventually.of_forall fun s ↦ by
      dsimp only [F]; rw [phiFin_def, phiFinC_def, ← Fin.prod_univ_eq_prod_range,
        ← integral_fintype_prod_volume_eq_prod (fun (j : Fin n) (x : ℝ) ↦ ((Real.sqrt (Real.pi /
          b j.1) : ℝ) : ℂ)⁻¹ * Complex.exp (-(b j.1 : ℂ) * (x : ℂ) ^ 2 + Complex.I * (s : ℂ) *
            (x : ℂ) ^ 2)), integral_mul_const, integral_const_mul, mul_assoc])
  have ha_side (a : Fin n → ℝ) : ∫ s : ℝ, F s a = (((4 * Real.pi * lam) ^ ((1 : ℝ) / 2) : ℝ) :
      ℂ) * (((∏ j : Fin n, (Real.sqrt (Real.pi / b j.1))⁻¹) * Real.exp (-∑ j : Fin n,
        b j.1 * (a j) ^ 2 - lam * ((∑ j : Fin n, (a j) ^ 2) - (R.r Λ + θ) / 2) ^ 2) : ℝ) :
      ℂ) := by
    let u := (∑ j : Fin n, (a j) ^ 2) - (R.r Λ + θ) / 2
    let C : ℂ := (∏ j : Fin n, ((Real.sqrt (Real.pi / b j.1) : ℝ) : ℂ)⁻¹) *
      Complex.exp (-∑ j : Fin n, (b j.1 : ℂ) * (a j : ℂ) ^ 2)
    have hF_eq : (fun s : ℝ ↦ F s a) = fun s : ℝ ↦ C * (Complex.exp (Complex.I * (u : ℂ) *
        (s : ℂ)) * Complex.exp (-(((4 * lam)⁻¹ : ℝ) : ℂ) * (s : ℂ) ^ 2)) := funext fun s ↦ by
      dsimp only [F, K, E, C, u]
      rw [Finset.prod_mul_distrib, ← Complex.exp_sum, Finset.sum_add_distrib, Complex.exp_add]
      have hmul (x y z w t : ℂ) : x * (y * (z * w)) * t = (y * z) * (w * t * x) := by ring
      rw [hmul, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add (Complex.I * _ * _)]
      congr 1; · congr 2; simp only [neg_mul, Finset.sum_neg_distrib]
      · congr 1; push_cast; rw [← Finset.mul_sum]; field_simp [hlam.ne']; ring
    rw [hF_eq, integral_const_mul, fourierIntegral_gaussian (by rw [ofReal_re]; positivity) _,
      show ((Real.pi : ℂ) / (((4 * lam)⁻¹ : ℝ) : ℂ)) ^ ((1 : ℂ) / 2) =
        (((4 * Real.pi * lam) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) by rw [← ofReal_div, div_inv_eq_mul,
          show Real.pi * (4 * lam) = 4 * Real.pi * lam by ring,
          show (1 : ℂ) / 2 = ((1 / 2 : ℝ) : ℂ) by norm_num, ← ofReal_cpow (by positivity)],
      show Complex.exp (-(u : ℂ) ^ 2 / (4 * (((4 * lam)⁻¹ : ℝ) : ℂ))) =
        Complex.exp (-(lam : ℂ) * (u : ℂ) ^ 2) by congr 1; push_cast; field_simp [hlam.ne']]
    dsimp only [C, u]
    rw [mul_assoc (∏ j, _), mul_left_comm (Complex.exp _), ← mul_assoc (∏ j, _), ← Complex.exp_add,
      show -(∑ j : Fin n, (b j.1 : ℂ) * (a j : ℂ) ^ 2) + -(lam : ℂ) * (((∑ j : Fin n,
        (a j) ^ 2) - (R.r Λ + θ) / 2 : ℝ) : ℂ) ^ 2 = ((-∑ j : Fin n, b j.1 * (a j) ^ 2 - lam *
        ((∑ j : Fin n, (a j) ^ 2) - (R.r Λ + θ) / 2) ^ 2 : ℝ) : ℂ) by push_cast; ring,
      ← ofReal_exp]; simp_rw [← ofReal_inv, ← ofReal_prod, ← ofReal_mul]; congr 1; ring
  change _ = (((4 * Real.pi * lam) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) * ∫ s : ℝ, K s * phiFin n s b * E s
  rw [hs_side, integral_integral_swap hF_int]
  simp_rw [ha_side, integral_const_mul, ← mul_assoc, ← ofReal_mul,
    ← Real.rpow_add (by positivity : 0 < 4 * Real.pi * lam), neg_div, neg_add_cancel,
    Real.rpow_zero, ofReal_one, one_mul, integral_complex_ofReal, integral_const_mul, ofReal_mul]
  rw [← Fin.prod_univ_eq_prod_range]

/-- Convergence of the finite-dimensional shifted quartic integral `(34-29)` to
`zRenormPre lam β R θ Λ` (`34-28`). -/
theorem tendsto_shifted_quartic_fin_integral {β : ℕ → ℝ} (hβ : InBClass 2 β)
    (R : RegularizingData β) {lam : ℝ} (hlam : 0 < lam) (hpos : ∀ x : ℝ, 0 ≤ x → 0 < R.ρ x)
    (θ : ℝ) {Λ : ℝ} (hΛ : Summable (invRegBeta β R.ρ Λ)) :
    Tendsto (fun n : ℕ ↦
      ((∏ j ∈ Finset.range n, (Real.sqrt (Real.pi / regBeta β R.ρ Λ j))⁻¹ : ℝ) : ℂ) *
        ((∫ a : Fin n → ℝ, Real.exp (-∑ j : Fin n, regBeta β R.ρ Λ j.1 * (a j) ^ 2 -
          lam * ((∑ j : Fin n, (a j) ^ 2) - (R.r Λ + θ) / 2) ^ 2) : ℝ) : ℂ))
      atTop (𝓝 (zRenormPre lam β R θ Λ)) := by
  simp_rw [fun n ↦ shifted_quartic_fin_integral_eq n hlam R hβ.pos hpos θ Λ, zRenormPre_def]
  exact tendsto_integral_exp_phiFin_regBeta hβ R hlam hpos hΛ
    (fun s ↦ Complex.exp (-Complex.I * (s : ℂ) * ((R.r Λ : ℂ) + (θ : ℂ)) / 2)) (by fun_prop)
    fun s ↦ by rw [← ofReal_add, mul_assoc (-Complex.I), ← ofReal_mul, norm_cexp_neg_I_mul_div_two]

/-! ## Renormalized coupling, multiplier, and factorization -/

/-- Renormalized spectral sequence `β_r(Λ) = {β_j(Λ) - λ (r(Λ) + θ)}` (`34-30`, repaired). -/
noncomputable def betaRenorm (β : ℕ → ℝ) (R : RegularizingData β) (lam θ Λ : ℝ) (j : ℕ) : ℝ :=
  regBeta β R.ρ Λ j - lam * (R.r Λ + θ)

lemma betaRenorm_def (β : ℕ → ℝ) (R : RegularizingData β) (lam θ Λ : ℝ) (j : ℕ) :
    betaRenorm β R lam θ Λ j = regBeta β R.ρ Λ j - lam * (R.r Λ + θ) := by rfl

/-- Finite-dimensional renormalization multiplier `N_n(Λ)` (`34-31` truncated, repaired). -/
noncomputable def renormMultFin (n : ℕ) (lam : ℝ) (β : ℕ → ℝ) (R : RegularizingData β)
    (θ Λ : ℝ) : ℂ := Complex.exp (-(lam : ℂ) * ((R.r Λ : ℂ) + (θ : ℂ)) ^ 2 / 4) *
  ∏ j ∈ Finset.range n,
    ((regBeta β R.ρ Λ j : ℂ) / (betaRenorm β R lam θ Λ j : ℂ)) ^ ((1 : ℂ) / 2)

lemma renormMultFin_def (n : ℕ) (lam : ℝ) (β : ℕ → ℝ) (R : RegularizingData β) (θ Λ : ℝ) :
    renormMultFin n lam β R θ Λ = Complex.exp (-(lam : ℂ) * ((R.r Λ : ℂ) + (θ : ℂ)) ^ 2 / 4) *
      ∏ j ∈ Finset.range n,
        ((regBeta β R.ρ Λ j : ℂ) / (betaRenorm β R lam θ Λ j : ℂ)) ^ ((1 : ℂ) / 2) := by rfl

/-- Infinite renormalization multiplier `N(Λ)` (`34-31`, repaired). -/
noncomputable def renormMult (lam : ℝ) (β : ℕ → ℝ) (R : RegularizingData β) (θ Λ : ℝ) : ℂ :=
  Complex.exp (-(lam : ℂ) * ((R.r Λ : ℂ) + (θ : ℂ)) ^ 2 / 4) *
    ∏' j : ℕ, ((regBeta β R.ρ Λ j : ℂ) / (betaRenorm β R lam θ Λ j : ℂ)) ^ ((1 : ℂ) / 2)

lemma renormMult_def (lam : ℝ) (β : ℕ → ℝ) (R : RegularizingData β) (θ Λ : ℝ) :
    renormMult lam β R θ Λ = Complex.exp (-(lam : ℂ) * ((R.r Λ : ℂ) + (θ : ℂ)) ^ 2 / 4) *
      ∏' j : ℕ, ((regBeta β R.ρ Λ j : ℂ) /
        (betaRenorm β R lam θ Λ j : ℂ)) ^ ((1 : ℂ) / 2) := by rfl

/-- For fixed `Λ` with summable `1 / β_j(Λ)`, `betaRenorm` is eventually positive (`34-r-6`). -/
theorem betaRenorm_eventually_pos {β : ℕ → ℝ} (hβ : ∀ j, 0 < β j)
    (R : RegularizingData β) (lam θ : ℝ) {Λ : ℝ} (hpos : ∀ x : ℝ, 0 ≤ x → 0 < R.ρ x)
    (hΛ : Summable (invRegBeta β R.ρ Λ)) : ∀ᶠ j in atTop, 0 < betaRenorm β R lam θ Λ j := by
  have hreg : Tendsto (regBeta β R.ρ Λ) atTop atTop := by
    simpa only [Function.comp_def, ← regBeta_inv_eq, inv_inv] using
      tendsto_inv_nhdsGT_zero.comp <| tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        hΛ.tendsto_atTop_zero <| Filter.Eventually.of_forall fun j ↦ by
          rw [invRegBeta_def]; exact div_pos (hpos _ (Real.sqrt_nonneg _)) (hβ j)
  filter_upwards [hreg (Ioi_mem_atTop (lam * (R.r Λ + θ)))] with j hj
  rw [betaRenorm_def]; exact sub_pos.mpr hj

/-- Only finitely many modes of `betaRenorm` are nonpositive for fixed `Λ` (`34-r-6`). -/
theorem betaRenorm_nonpos_finite {β : ℕ → ℝ} (hβ : ∀ j, 0 < β j)
    (R : RegularizingData β) (lam θ : ℝ) {Λ : ℝ} (hpos : ∀ x : ℝ, 0 ≤ x → 0 < R.ρ x)
    (hΛ : Summable (invRegBeta β R.ρ Λ)) : {j : ℕ | betaRenorm β R lam θ Λ j ≤ 0}.Finite := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (betaRenorm_eventually_pos hβ R lam θ hpos hΛ)
  exact (Finset.finite_toSet (Finset.range N)).subset fun j hj ↦ by
    rw [Finset.mem_coe, Finset.mem_range]; by_contra! hge; exact (hN j hge).not_ge hj

/-- Every fixed mode `j` becomes strictly negative in `betaRenorm` for large `Λ` (`34-r-6`). -/
theorem betaRenorm_lt_zero_eventually {β : ℕ → ℝ} (hβ : ∀ j, 0 < β j)
    (R : RegularizingData β) {lam : ℝ} (hlam : 0 < lam) (θ : ℝ) (j : ℕ) :
    ∀ᶠ Λ in atTop, betaRenorm β R lam θ Λ j < 0 := by
  have hreg : Tendsto (fun Λ ↦ regBeta β R.ρ Λ j) atTop (𝓝 (β j)) := by
    simpa only [← regBeta_inv_eq, inv_inv] using
      (tendsto_invRegBeta_of_profile β R.continuousOn_ρ R.ρ_zero j).inv₀ (inv_ne_zero (hβ j).ne')
  filter_upwards [hreg.eventually (Iio_mem_nhds (lt_add_one (β j))),
    ((R.tendsto_r_atTop.atTop_add (tendsto_const_nhds (x := θ))).const_mul_atTop hlam)
      (Ioi_mem_atTop (β j + 1))] with Λ hΛ₁ hΛ₂
  rw [Set.mem_preimage, Set.mem_Ioi] at hΛ₂; rw [betaRenorm_def]; linarith

/-- Almost every shift `θ ∈ ℝ` avoids all resonant zeros of `betaRenorm` (`34-30`). -/
theorem ae_forall_betaRenorm_ne_zero {β : ℕ → ℝ} (R : RegularizingData β) {lam : ℝ}
    (hlam : lam ≠ 0) (Λ : ℝ) : ∀ᵐ θ : ℝ ∂volume, ∀ j : ℕ, betaRenorm β R lam θ Λ j ≠ 0 := by
  rw [ae_iff, show {θ : ℝ | ¬ ∀ j : ℕ, betaRenorm β R lam θ Λ j ≠ 0} =
      ⋃ j : ℕ, {regBeta β R.ρ Λ j / lam - R.r Λ} from by
    ext θ; simp only [Set.mem_ofPred_eq, not_forall, not_not, Set.mem_iUnion,
      Set.mem_singleton_iff, betaRenorm_def]
    exact exists_congr fun j ↦ ⟨fun h ↦ by field_simp [hlam]; linarith,
      fun h ↦ by rw [h]; field_simp [hlam]; ring⟩]
  exact (Set.countable_iUnion fun _ ↦ Set.countable_singleton _).measure_zero volume

private lemma cpow_neg_half_factor_cancel {b b' : ℝ} (hb : 0 < b) (hb' : b' ≠ 0) :
    (((Real.pi : ℂ) / (b' : ℂ)) ^ ((1 : ℂ) / 2))⁻¹ *
      ((b : ℂ) / (b' : ℂ)) ^ ((1 : ℂ) / 2) = ((Real.sqrt (Real.pi / b) : ℝ) : ℂ)⁻¹ := by
  have hpb : 0 < Real.pi / b := div_pos Real.pi_pos hb
  have hz : (b : ℂ) / (b' : ℂ) ≠ 0 := by simp [hb.ne', hb']
  rw [show ((Real.pi : ℂ) / b') ^ ((1 : ℂ) / 2) = ((Real.sqrt (Real.pi / b) : ℝ) : ℂ) *
      ((b : ℂ) / b') ^ ((1 : ℂ) / 2) by
      rw [show (Real.pi : ℂ) / b' = ((Real.pi / b : ℝ) : ℂ) * ((b : ℂ) / b') by
          push_cast; field_simp [hb.ne', hb'],
        cpow_def_of_ne_zero (mul_ne_zero (ofReal_ne_zero.mpr hpb.ne') hz), log_ofReal_mul hpb hz,
        ofReal_log hpb.le, add_mul, Complex.exp_add, ← cpow_def_of_ne_zero (ofReal_ne_zero.mpr
          hpb.ne'), ← cpow_def_of_ne_zero hz, Real.sqrt_eq_rpow, ofReal_cpow hpb.le]; norm_num,
    mul_inv, mul_assoc,
    inv_mul_cancel₀ (by rw [cpow_def_of_ne_zero hz]; exact Complex.exp_ne_zero _), mul_one]

private lemma renormMultFin_ne_zero {n : ℕ} {lam : ℝ} {β : ℕ → ℝ} (R : RegularizingData β)
    (hβ : ∀ j, 0 < β j) (hpos : ∀ x : ℝ, 0 ≤ x → 0 < R.ρ x) (θ Λ : ℝ)
    (hne : ∀ j, betaRenorm β R lam θ Λ j ≠ 0) : renormMultFin n lam β R θ Λ ≠ 0 := by
  rw [renormMultFin_def]; refine mul_ne_zero (Complex.exp_ne_zero _)
    (Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_)
  rw [cpow_def_of_ne_zero (by simp [(regBeta_pos_of_pos hβ hpos Λ j).ne', hne j])]
  exact Complex.exp_ne_zero _

/-- Exact finite-dimensional factorization `Z_n(λ, β_r(Λ)) * N_n(Λ)` equals the shifted
quartic integral `(34-29)` (`34-30`, `34-31`, `34-32`). -/
theorem zFinC_betaRenorm_mul_renormMultFin_eq (n : ℕ) (lam : ℝ)
    {β : ℕ → ℝ} (R : RegularizingData β) (hβ : ∀ j, 0 < β j)
    (hpos : ∀ x : ℝ, 0 ≤ x → 0 < R.ρ x) (θ Λ : ℝ) (hne : ∀ j, betaRenorm β R lam θ Λ j ≠ 0) :
    zFinC n lam (betaRenorm β R lam θ Λ) * renormMultFin n lam β R θ Λ =
      ((∏ j ∈ Finset.range n, (Real.sqrt (Real.pi / regBeta β R.ρ Λ j))⁻¹ : ℝ) : ℂ) *
        ((∫ a : Fin n → ℝ, Real.exp (-∑ j : Fin n, regBeta β R.ρ Λ j.1 * (a j) ^ 2 -
          lam * ((∑ j : Fin n, (a j) ^ 2) - (R.r Λ + θ) / 2) ^ 2) : ℝ) : ℂ) := by
  rw [zFinC_def, ← integral_mul_const]
  refine (integral_congr_ae (Filter.Eventually.of_forall fun a ↦ ?_)).trans
    (by rw [integral_const_mul, integral_complex_ofReal])
  rw [renormMultFin_def, ← Fin.prod_univ_eq_prod_range,
    mul_comm (Complex.exp (-(lam : ℂ) * ((R.r Λ : ℂ) + (θ : ℂ)) ^ 2 / 4)), mul_mul_mul_comm]
  congr 1
  · rw [← Finset.prod_mul_distrib]
    simp_rw [cpow_neg_half_factor_cancel (regBeta_pos_of_pos hβ hpos Λ _) (hne _),
      ← ofReal_inv, ← ofReal_prod, ← Fin.prod_univ_eq_prod_range]
  · rw [← Complex.exp_add, ofReal_exp]; congr 1
    simp_rw [betaRenorm_def, ofReal_sub, ofReal_mul, ofReal_add, sub_mul,
      Finset.sum_sub_distrib, ← Finset.mul_sum]; push_cast; ring

/-- Convergence of `renormMultFin n` to `renormMult` and non-vanishing of `renormMult` (`34-31`). -/
theorem tendsto_renormMultFin {β : ℕ → ℝ} (hβ : ∀ j, 0 < β j) (R : RegularizingData β)
    (lam θ : ℝ) {Λ : ℝ} (hpos : ∀ x : ℝ, 0 ≤ x → 0 < R.ρ x)
    (hΛ : Summable (invRegBeta β R.ρ Λ)) (hne : ∀ j, betaRenorm β R lam θ Λ j ≠ 0) :
    Tendsto (fun n : ℕ ↦ renormMultFin n lam β R θ Λ) atTop
      (𝓝 (renormMult lam β R θ Λ)) ∧ renormMult lam β R θ Λ ≠ 0 := by
  let c := lam * (R.r Λ + θ); let u := invRegBeta β R.ρ Λ
  let f : ℕ → ℂ := fun j ↦
    ((regBeta β R.ρ Λ j : ℂ) / (betaRenorm β R lam θ Λ j : ℂ)) ^ ((1 : ℂ) / 2)
  have hf_ne (j : ℕ) : f j ≠ 0 := by
    dsimp only [f]
    rw [cpow_def_of_ne_zero (by simp [(regBeta_pos_of_pos hβ hpos Λ j).ne', hne j])]
    exact Complex.exp_ne_zero _
  have hsmall : ∀ᶠ j in atTop, |c * u j| ≤ 1 / 2 :=
    (by simpa only [mul_zero, norm_zero] using (hΛ.tendsto_atTop_zero.const_mul c).norm :
      Tendsto (fun j ↦ ‖c * u j‖) atTop (𝓝 0)).eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)
  have hsum_log : Summable (fun j ↦ Complex.log (f j)) := by
    refine ((Complex.summable_ofReal.mpr (Real.summable_log_one_add_of_summable
      (hΛ.mul_left (-c)))).mul_left (-(1 : ℂ) / 2)).congr_cofinite <|
        Nat.cofinite_eq_atTop ▸ hsmall.mono fun j hj ↦ ?_
    have hpos1 : 0 < 1 - c * u j := by linarith [(abs_le.mp hj).2]
    have hreg := regBeta_pos_of_pos hβ hpos Λ j
    have hratio : (regBeta β R.ρ Λ j : ℂ) / (betaRenorm β R lam θ Λ j : ℂ) =
        (((1 - c * u j)⁻¹ : ℝ) : ℂ) := by
      rw [betaRenorm_def, show regBeta β R.ρ Λ j - c = regBeta β R.ρ Λ j * (1 - c * u j) by
        dsimp only [u]; rw [mul_sub, mul_one, mul_left_comm, ← regBeta_inv_eq,
          mul_inv_cancel₀ hreg.ne', mul_one],
        ofReal_mul, div_mul_cancel_left₀ (ofReal_ne_zero.mpr hreg.ne'), ofReal_inv]
    dsimp only [f]
    rw [hratio, show (1 : ℂ) / 2 = (((1 / 2 : ℝ) : ℝ) : ℂ) by norm_num,
      ← ofReal_cpow (inv_nonneg.mpr hpos1.le),
      ← Complex.ofReal_log (Real.rpow_pos_of_pos (inv_pos.mpr hpos1) _).le,
      Real.log_rpow (inv_pos.mpr hpos1), Real.log_inv]
    simp only [u]
    rw [show (1 : ℝ) + -c * invRegBeta β R.ρ Λ j = 1 - c * invRegBeta β R.ρ Λ j by ring]
    push_cast; ring
  have hprod := Complex.multipliable_of_summable_log hsum_log
  refine ⟨?_, ?_⟩
  · simp_rw [renormMultFin_def, renormMult_def]
    exact tendsto_const_nhds.mul hprod.hasProd.tendsto_prod_nat
  · rw [renormMult_def]
    refine mul_ne_zero (Complex.exp_ne_zero _) ?_
    rw [← Complex.cexp_tsum_eq_tprod hf_ne hsum_log]
    exact Complex.exp_ne_zero _

/-- Convergence `Z_n(λ, β_r(Λ)) N_n(Λ) → Z_r(λ, β(Λ), θ)` (`34-32`). -/
theorem tendsto_zFinC_betaRenorm_mul_renormMultFin {β : ℕ → ℝ} (hβ : InBClass 2 β)
    (R : RegularizingData β) {lam : ℝ} (hlam : 0 < lam) (θ : ℝ) {Λ : ℝ}
    (hpos : ∀ x : ℝ, 0 ≤ x → 0 < R.ρ x) (hΛ : Summable (invRegBeta β R.ρ Λ))
    (hne : ∀ j, betaRenorm β R lam θ Λ j ≠ 0) :
    Tendsto (fun n : ℕ ↦ zFinC n lam (betaRenorm β R lam θ Λ) * renormMultFin n lam β R θ Λ)
      atTop (𝓝 (zRenormPre lam β R θ Λ)) := by
  simp_rw [zFinC_betaRenorm_mul_renormMultFin_eq _ lam R hβ.pos hpos θ Λ hne]
  exact tendsto_shifted_quartic_fin_integral hβ R hlam hpos θ hΛ

/-- Convergence of `Z_n(λ, β_r(Λ))` to `Z_r(λ, β(Λ), θ) / N(Λ)` (`34-32`). -/
theorem tendsto_zFinC_betaRenorm {β : ℕ → ℝ} (hβ : InBClass 2 β) (R : RegularizingData β)
    {lam : ℝ} (hlam : 0 < lam) (θ : ℝ) {Λ : ℝ} (hpos : ∀ x : ℝ, 0 ≤ x → 0 < R.ρ x)
    (hΛ : Summable (invRegBeta β R.ρ Λ)) (hne : ∀ j, betaRenorm β R lam θ Λ j ≠ 0) :
    Tendsto (fun n : ℕ ↦ zFinC n lam (betaRenorm β R lam θ Λ)) atTop
      (𝓝 (zRenormPre lam β R θ Λ / renormMult lam β R θ Λ)) := by
  obtain ⟨hmult, hne_mult⟩ := tendsto_renormMultFin hβ.pos R lam θ hpos hΛ hne
  exact ((tendsto_zFinC_betaRenorm_mul_renormMultFin hβ R hlam θ hpos hΛ hne).div hmult
    hne_mult).congr fun n ↦ mul_div_cancel_right₀ _ (renormMultFin_ne_zero R hβ.pos hpos θ Λ hne)

/-- Renormalized factorization identity `Z(λ, β_r(Λ)) * N(Λ) = Z_r(λ, β(Λ), θ)` (`34-32`). -/
theorem zLimC_betaRenorm_mul_renormMult_eq {β : ℕ → ℝ} (hβ : InBClass 2 β)
    (R : RegularizingData β) {lam : ℝ} (hlam : 0 < lam) (θ : ℝ) {Λ : ℝ}
    (hpos : ∀ x : ℝ, 0 ≤ x → 0 < R.ρ x) (hΛ : Summable (invRegBeta β R.ρ Λ))
    (hne : ∀ j, betaRenorm β R lam θ Λ j ≠ 0) :
    zLimC lam (betaRenorm β R lam θ Λ) * renormMult lam β R θ Λ = zRenormPre lam β R θ Λ := by
  obtain ⟨_, hne_mult⟩ := tendsto_renormMultFin hβ.pos R lam θ hpos hΛ hne
  rw [zLimC_def, (tendsto_zFinC_betaRenorm hβ R hlam θ hpos hΛ hne).limUnder_eq]
  exact div_mul_cancel₀ _ hne_mult

/-! ## Removal of regularization (`34-22`) and analytic extension (`34-33`) -/

/-- Repaired renormalized quartic partition function `Z(λ, β, κ, θ)` (`34-22`). -/
noncomputable def zRenorm (lam : ℝ) (β : ℕ → ℝ) (κ θ : ℝ) : ℝ :=
  (4 * Real.pi * lam) ^ (-(1 : ℝ) / 2) * ∫ s : ℝ,
    Real.exp (-s ^ 2 / (4 * lam)) * fLim s β * Real.cos (s * θ / 2 + gRenorm s β κ / 2)

lemma zRenorm_def (lam : ℝ) (β : ℕ → ℝ) (κ θ : ℝ) :
    zRenorm lam β κ θ = (4 * Real.pi * lam) ^ (-(1 : ℝ) / 2) * ∫ s : ℝ,
      Real.exp (-s ^ 2 / (4 * lam)) * fLim s β *
        Real.cos (s * θ / 2 + gRenorm s β κ / 2) := by rfl

/-- Complex entire extension `Z(λ, β, κ, z)` of the renormalized quartic partition function. -/
noncomputable def zRenormC (lam : ℝ) (β : ℕ → ℝ) (κ : ℝ) (z : ℂ) : ℂ :=
  (((4 * Real.pi * lam) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) * ∫ s : ℝ,
    Complex.exp (-(s : ℂ) ^ 2 / (4 * (lam : ℂ))) * (fLim s β : ℂ) *
      Complex.exp (-Complex.I * ((s : ℂ) * z + (gRenorm s β κ : ℂ)) / 2)

lemma zRenormC_def (lam : ℝ) (β : ℕ → ℝ) (κ : ℝ) (z : ℂ) :
    zRenormC lam β κ z = (((4 * Real.pi * lam) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) * ∫ s : ℝ,
      Complex.exp (-(s : ℂ) ^ 2 / (4 * (lam : ℂ))) * (fLim s β : ℂ) *
        Complex.exp (-Complex.I * ((s : ℂ) * z + (gRenorm s β κ : ℂ)) / 2) := by rfl

private lemma continuous_fInvLim_of_summable_sq {u : ℕ → ℝ} (hu2 : Summable (fun j ↦ (u j) ^ 2)) :
    Continuous (fun s : ℝ ↦ fInvLim s u) := by
  rw [continuous_iff_continuousAt]; intro s₀; let M := |s₀| + 1
  have hlog (s : ℝ) (j : ℕ) :
      |Real.log ((1 + s ^ 2 * (u j) ^ 2) ^ (-(1 : ℝ) / 4))| ≤ s ^ 2 / 4 * (u j) ^ 2 := by
    have hp : 0 < 1 + s ^ 2 * (u j) ^ 2 := by positivity
    rw [Real.log_rpow hp, abs_mul, abs_of_nonpos (by norm_num),
      abs_of_nonneg (Real.log_nonneg (by linarith [sq_nonneg (s * u j)]))]
    linarith [Real.log_le_sub_one_of_pos hp]
  have hcont : ContinuousOn (fun s : ℝ ↦ ∑' j : ℕ, Real.log ((1 + s ^ 2 * (u j) ^ 2) ^
      (-(1 : ℝ) / 4))) (Set.Icc (-M) M) := continuousOn_tsum (fun j ↦ (Continuous.rpow_const
    (by fun_prop) fun t ↦ Or.inl (by positivity : (0 : ℝ) < 1 + t ^ 2 * (u j) ^ 2).ne'
      ).continuousOn.log fun t _ ↦ (rpow_pos_of_pos (by positivity) _).ne')
    (hu2.mul_left (M ^ 2 / 4)) fun j s hs ↦ (hlog s j).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (sq_le_sq.mpr (by
        rw [abs_of_pos (by positivity : 0 < M), abs_le]; exact hs)) (by norm_num)) (sq_nonneg _))
  exact ((Real.continuous_exp.comp_continuousOn hcont).congr fun s _ ↦ by
    simp only [Function.comp_apply, fInvLim_def]; rw [Real.rexp_tsum_eq_tprod
      (fun _ ↦ rpow_pos_of_pos (by positivity) _) (Summable.of_norm_bounded
        (hu2.mul_left (s ^ 2 / 4)) fun j ↦ (Real.norm_eq_abs _).symm ▸ hlog s j)]
    ).continuousAt (Icc_mem_nhds (by linarith [neg_abs_le s₀]) (by linarith [le_abs_self s₀]))

private lemma continuous_fLim {β : ℕ → ℝ} (hβ : InBClass 2 β) :
    Continuous (fun s : ℝ ↦ fLim s β) := by
  simpa only [fLim_eq_fInvLim] using continuous_fInvLim_of_summable_sq hβ.summable

private lemma continuous_gRenorm {β : ℕ → ℝ} (hβ : InBClass 2 β) (κ : ℝ) :
    Continuous (fun s : ℝ ↦ gRenorm s β κ) := by
  let B : ℕ → ℝ := fun j ↦ (specMin β)⁻¹ * (β j)⁻¹ ^ 2
  have hB : Summable B := hβ.summable.mul_left (specMin β)⁻¹
  let T : ℕ → ℝ → ℝ → ℝ := fun j s t ↦ t ^ 2 * (β j)⁻¹ ^ 3 / (1 + s ^ 2 * t ^ 2 / (β j) ^ 2)
  have hT_nn (j : ℕ) (s t : ℝ) : 0 ≤ T j s t := by dsimp only [T]; have := hβ.pos j; positivity
  have hT_le (j : ℕ) (s : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : T j s t ≤ B j := by
    have hbj := hβ.pos j
    refine (div_le_self (by positivity) (le_add_of_nonneg_right (by positivity))).trans
      ((mul_le_of_le_one_left (by positivity) (pow_le_one₀ ht.1 ht.2)).trans ?_)
    rw [show (β j)⁻¹ ^ 3 = (β j)⁻¹ * (β j)⁻¹ ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ (specMin_pos hβ) (specMin_le hβ j)) (by positivity)
  let G : ℝ → ℝ → ℝ := fun s t ↦ ∑' j : ℕ, T j s t
  have hGs (s : ℝ) : ContinuousOn (G s) (Set.Icc 0 1) := continuousOn_tsum (fun j ↦
    (Continuous.div (by fun_prop) (by fun_prop) fun t ↦ (by positivity : (0 : ℝ) < 1 + s ^ 2 *
      t ^ 2 / (β j) ^ 2).ne').continuousOn) hB fun j t ht ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hT_nn j s t)]; exact hT_le j s ht
  have hGt {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : Continuous (fun s ↦ G s t) :=
    continuousOn_univ.mp (continuousOn_tsum (fun j ↦ (Continuous.div (by fun_prop) (by fun_prop)
      fun s ↦ (by positivity : (0 : ℝ) < 1 + s ^ 2 * t ^ 2 / (β j) ^ 2).ne').continuousOn) hB
      fun j s _ ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hT_nn j s t)]; exact hT_le j s ht)
  have hint : Continuous (fun s : ℝ ↦ ∫ t in (0 : ℝ)..1, G s t) := by
    rw [continuous_iff_continuousAt]; intro s₀
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ ∑' j, B j)
      (Filter.Eventually.of_forall fun s ↦ ((hGs s).integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self).aestronglyMeasurable) (Filter.Eventually.of_forall fun s ↦ by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        have hle := fun j ↦ hT_le j s (Set.Ioc_subset_Icc_self ht)
        rw [Real.norm_eq_abs, abs_of_nonneg (tsum_nonneg (hT_nn · s t))]
        exact (Summable.of_nonneg_of_le (hT_nn · s t) hle hB).tsum_le_tsum hle hB)
      (integrableOn_const (by simp)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (hGt (Set.Ioc_subset_Icc_self ht)).continuousAt.tendsto
  rw [show (fun s : ℝ ↦ gRenorm s β κ) = fun s : ℝ ↦ -s * κ + s ^ 3 * ∫ t in (0 : ℝ)..1, G s t
    from funext fun s ↦ gRenorm_def s β κ]; fun_prop

private lemma continuous_gInvLim_of_summable {u : ℕ → ℝ} (hu_nn : ∀ j, 0 ≤ u j)
    (hu : Summable u) : Continuous (fun s : ℝ ↦ gInvLim s u) := by
  rw [continuous_iff_continuousAt]; intro s₀; let M := |s₀| + 1
  have hcont : ContinuousOn (fun s : ℝ ↦ ∑' j : ℕ, Real.arctan (s * u j)) (Set.Icc (-M) M) :=
    continuousOn_tsum (fun j ↦ (by fun_prop : Continuous fun s : ℝ ↦
      Real.arctan (s * u j)).continuousOn) (hu.mul_left M) fun j s hs ↦
        (Real.norm_eq_abs _).symm ▸ abs_arctan_le_abs.trans (by
          rw [abs_mul, abs_of_nonneg (hu_nn j)]
          exact mul_le_mul_of_nonneg_right (abs_le.mpr hs) (hu_nn j))
  exact (hcont.congr fun s _ ↦ gInvLim_def s u).continuousAt
    (Icc_mem_nhds (by linarith [neg_abs_le s₀]) (by linarith [le_abs_self s₀]))

/-- Equivalence of `zRenormC` at real arguments `θ : ℝ` with the real integral `zRenorm`
(`34-22`). -/
theorem zRenormC_ofReal {lam : ℝ} (hlam : 0 < lam) {β : ℕ → ℝ} (hβ : InBClass 2 β)
    (κ θ : ℝ) : zRenormC lam β κ (θ : ℂ) = (zRenorm lam β κ θ : ℂ) := by
  rw [zRenormC_def, zRenorm_def, ofReal_mul]; congr 1
  let F : (ℝ → ℝ) → ℝ → ℝ := fun g s ↦
    Real.exp (-s ^ 2 / (4 * lam)) * fLim s β * g (s * θ / 2 + gRenorm s β κ / 2)
  have hf_cont := continuous_fLim hβ; have hg_cont := continuous_gRenorm hβ κ
  have hbd (g : ℝ → ℝ) (hgc : Continuous g) (hg1 : ∀ x, |g x| ≤ 1) : Integrable (F g) :=
    (integrable_exp_neg_sq_div hlam).mono' (by dsimp only [F]; fun_prop)
      (Filter.Eventually.of_forall fun s ↦ by
        dsimp only [F]; rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
          abs_of_pos (fLim_pos s hβ), mul_assoc]
        exact mul_le_of_le_one_right (Real.exp_pos _).le
          ((mul_le_of_le_one_left (abs_nonneg _) (fLim_le_one s hβ)).trans (hg1 _)))
  have hsin_zero : ∫ s : ℝ, F Real.sin s = 0 := by
    have hneg := integral_neg_eq_self (F Real.sin) volume
    have hodd (s : ℝ) : F Real.sin (-s) = -F Real.sin s := by
      dsimp only [F]; rw [neg_sq, fLim_neg, gRenorm_neg, show -s * θ / 2 + -gRenorm s β κ / 2 =
        -(s * θ / 2 + gRenorm s β κ / 2) by ring, Real.sin_neg]; ring
    simp_rw [hodd, integral_neg] at hneg; linarith
  have heq : (fun s : ℝ ↦ Complex.exp (-(s : ℂ) ^ 2 / (4 * (lam : ℂ))) * (fLim s β : ℂ) *
      Complex.exp (-Complex.I * ((s : ℂ) * (θ : ℂ) + (gRenorm s β κ : ℂ)) / 2)) =
      fun s : ℝ ↦ (F Real.cos s : ℂ) - Complex.I * (F Real.sin s : ℂ) := funext fun s ↦ by
    rw [show -(s : ℂ) ^ 2 / (4 * (lam : ℂ)) = ((-s ^ 2 / (4 * lam) : ℝ) : ℂ) by push_cast; ring,
      ← ofReal_exp, show -Complex.I * ((s : ℂ) * (θ : ℂ) + (gRenorm s β κ : ℂ)) / 2 =
        ((-(s * θ / 2 + gRenorm s β κ / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]; dsimp only [F]; push_cast; ring
  rw [heq, integral_sub ((Complex.ofRealCLM.integrable_comp (hbd _ Real.continuous_cos
      Real.abs_cos_le_one)).congr (Filter.Eventually.of_forall fun _ ↦ Complex.ofRealCLM_apply _))
    (((Complex.ofRealCLM.integrable_comp (hbd _ Real.continuous_sin Real.abs_sin_le_one)).congr
      (Filter.Eventually.of_forall fun _ ↦ Complex.ofRealCLM_apply _)).const_mul Complex.I),
    integral_complex_ofReal, integral_const_mul, integral_complex_ofReal, hsin_zero, ofReal_zero,
    mul_zero, sub_zero]

/-- Representation of `zRenormC lam β κ (θ : ℂ)` via `phiRenorm s β κ θ`. -/
theorem zRenormC_ofReal_eq_integral_phiRenorm (lam : ℝ) (β : ℕ → ℝ) (κ θ : ℝ) :
    zRenormC lam β κ (θ : ℂ) = (((4 * Real.pi * lam) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
      ∫ s : ℝ, Complex.exp (-(s : ℂ) ^ 2 / (4 * (lam : ℂ))) * phiRenorm s β κ θ := by
  rw [zRenormC_def]; congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun s ↦ by
    dsimp only; rw [phiRenorm_def, mul_assoc])

/-- Removal of regularization: `zRenormPre lam β R θ Λ → zRenorm lam β R.κ θ` (`34-22`). -/
theorem tendsto_zRenormPre {β : ℕ → ℝ} (hβ : InBClass 2 β) (R : RegularizingData β)
    {lam : ℝ} (hlam : 0 < lam) (θ : ℝ) :
    Tendsto (fun Λ : ℝ ↦ zRenormPre lam β R θ Λ) atTop (𝓝 (zRenorm lam β R.κ θ : ℂ)) := by
  rw [← zRenormC_ofReal hlam hβ R.κ θ, zRenormC_ofReal_eq_integral_phiRenorm]
  simp_rw [zRenormPre_def]; refine tendsto_const_nhds.mul ?_
  have hmeas : ∀ᶠ Λ in atTop, AEStronglyMeasurable (fun s : ℝ ↦
      Complex.exp (-(s : ℂ) ^ 2 / (4 * (lam : ℂ))) * phiInvLim s (invRegBeta β R.ρ Λ) *
        Complex.exp (-Complex.I * (s : ℂ) * ((R.r Λ : ℂ) + (θ : ℂ)) / 2)) volume := by
    filter_upwards [R.summable_invRegBeta] with Λ hΛ
    have hf := continuous_fInvLim_of_summable_sq (Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
      (fun j ↦ pow_le_pow_left₀ (R.invRegBeta_nonneg hβ.pos Λ j)
        (R.invRegBeta_le hβ.pos Λ j) 2) hβ.summable)
    have hg := continuous_gInvLim_of_summable (R.invRegBeta_nonneg hβ.pos Λ) hΛ
    simp_rw [phiInvLim_def]; fun_prop
  refine tendsto_integral_filter_of_dominated_convergence
    (fun s : ℝ ↦ Real.exp (-s ^ 2 / (4 * lam))) hmeas
    (Filter.Eventually.of_forall fun Λ ↦ Filter.Eventually.of_forall fun s ↦ by
      rw [norm_mul, norm_mul, norm_exp_neg_sq_div, phiInvLim_def, norm_mul, norm_real,
        Real.norm_of_nonneg (fInvLim_invRegBeta_nonneg hβ R s Λ), show Complex.I * (gInvLim s
          (invRegBeta β R.ρ Λ) : ℂ) / 2 = Complex.I * ((gInvLim s (invRegBeta β R.ρ Λ) / 2 : ℝ) :
          ℂ) by push_cast; ring, Complex.norm_exp_I_mul_ofReal, mul_one, ← ofReal_add,
        mul_assoc (-Complex.I), ← ofReal_mul, norm_cexp_neg_I_mul_div_two, mul_one]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (fInvLim_invRegBeta_le_one hβ R s Λ))
    (integrable_exp_neg_sq_div hlam) (Filter.Eventually.of_forall fun s ↦ by
      simp_rw [mul_assoc (Complex.exp (-(s : ℂ) ^ 2 / (4 * (lam : ℂ))))]
      exact tendsto_const_nhds.mul (tendsto_phiInvLim_renorm hβ R s θ))

/-! ## Entire analyticity, Taylor series (`34-33`), non-triviality, and a.e. non-vanishing -/

/-- Taylor series coefficient `a_k` of `zRenormC lam β κ` at `0` (`34-33`). -/
noncomputable def zRenormCoeff (lam : ℝ) (β : ℕ → ℝ) (κ : ℝ) (k : ℕ) : ℂ :=
  (((4 * Real.pi * lam) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) * ∫ s : ℝ,
    Complex.exp (-(s : ℂ) ^ 2 / (4 * (lam : ℂ))) * (fLim s β : ℂ) *
      Complex.exp (-Complex.I * (gRenorm s β κ : ℂ) / 2) *
      ((-Complex.I * (s : ℂ) / 2) ^ k / (k.factorial : ℂ))

lemma zRenormCoeff_def (lam : ℝ) (β : ℕ → ℝ) (κ : ℝ) (k : ℕ) :
    zRenormCoeff lam β κ k = (((4 * Real.pi * lam) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) * ∫ s : ℝ,
      Complex.exp (-(s : ℂ) ^ 2 / (4 * (lam : ℂ))) * (fLim s β : ℂ) *
        Complex.exp (-Complex.I * (gRenorm s β κ : ℂ) / 2) *
        ((-Complex.I * (s : ℂ) / 2) ^ k / (k.factorial : ℂ)) := by rfl

private noncomputable def zRenormTerm (lam : ℝ) (β : ℕ → ℝ) (κ : ℝ) (z : ℂ) (k : ℕ)
    (s : ℝ) : ℂ := Complex.exp (-(s : ℂ) ^ 2 / (4 * (lam : ℂ))) * (fLim s β : ℂ) *
  Complex.exp (-Complex.I * (gRenorm s β κ : ℂ) / 2) *
  ((-Complex.I * (s : ℂ) / 2) ^ k / (k.factorial : ℂ)) * z ^ k

private lemma norm_zRenormTerm_le {lam : ℝ} {β : ℕ → ℝ} (hβ : InBClass 2 β) (κ : ℝ) (z : ℂ)
    (k : ℕ) (s : ℝ) : ‖zRenormTerm lam β κ z k s‖ ≤
      Real.exp (-s ^ 2 / (4 * lam)) * ((|s| * ‖z‖ / 2) ^ k / (k.factorial : ℝ)) := by
  simp only [zRenormTerm, norm_mul, norm_div, norm_pow, norm_neg, norm_I, one_mul, norm_real,
    Real.norm_eq_abs, Complex.norm_ofNat, Complex.norm_natCast, norm_exp_neg_sq_div,
    norm_cexp_neg_I_mul_div_two, mul_one, abs_of_pos (fLim_pos s hβ)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right
    (Real.exp_pos _).le (fLim_le_one s hβ)) (by positivity)) (by positivity)).trans_eq ?_
  simp only [div_pow, mul_pow]; ring

private lemma integrable_exp_neg_sq_add_abs_mul {lam r : ℝ} (hlam : 0 < lam) :
    Integrable (fun s : ℝ ↦ Real.exp (-s ^ 2 / (4 * lam) + |s| * r / 2)) := by
  have hshift (c : ℝ) : Integrable (fun s : ℝ ↦ Real.exp (-s ^ 2 / (4 * lam) + c * s)) :=
    (((integrable_exp_neg_sq_div hlam).comp_sub_right (2 * lam * c)).const_mul
      (Real.exp (lam * c ^ 2))).congr (Filter.Eventually.of_forall fun _ ↦ by
        dsimp only; rw [← Real.exp_add]; congr 1; field_simp [hlam.ne']; ring)
  refine ((hshift (r / 2)).add (hshift (-r / 2))).mono' (by fun_prop)
    (Filter.Eventually.of_forall fun s ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rcases le_or_gt 0 s with hs | hs
  · exact le_trans (le_of_eq <| congrArg Real.exp (by rw [abs_of_nonneg hs]; ring))
      (le_add_of_nonneg_right (Real.exp_pos _).le)
  · exact le_trans (le_of_eq <| congrArg Real.exp (by rw [abs_of_neg hs]; ring))
      (le_add_of_nonneg_left (Real.exp_pos _).le)

/-- Absolute convergence and Taylor series expansion (`34-33`) of `zRenormC lam β κ` on `ℂ`. -/
theorem zRenormC_hasSum_taylor {lam : ℝ} (hlam : 0 < lam) {β : ℕ → ℝ} (hβ : InBClass 2 β)
    (κ : ℝ) (z : ℂ) :
    Summable (fun k : ℕ ↦ ‖zRenormCoeff lam β κ k * z ^ k‖) ∧
      HasSum (fun k : ℕ ↦ zRenormCoeff lam β κ k * z ^ k) (zRenormC lam β κ z) := by
  have hf_cont := continuous_fLim hβ; have hg_cont := continuous_gRenorm hβ κ
  have hmeas (k : ℕ) : AEStronglyMeasurable (fun s ↦ zRenormTerm lam β κ z k s) volume :=
    by dsimp only [zRenormTerm]; fun_prop
  have hlt : ∑' k : ℕ, ∫⁻ s : ℝ, ‖zRenormTerm lam β κ z k s‖ₑ ∂volume ≠ ∞ := by
    rw [← lintegral_tsum fun k ↦ (hmeas k).eNorm]
    refine ne_top_of_le_ne_top (integrable_exp_neg_sq_add_abs_mul (r := ‖z‖)
      hlam).hasFiniteIntegral.ne (lintegral_mono fun s ↦ ?_)
    have hsum := (Real.exp_eq_exp_ℝ ▸ NormedSpace.expSeries_div_hasSum_exp
      (|s| * ‖z‖ / 2)).mul_left (Real.exp (-s ^ 2 / (4 * lam)))
    refine (tsum_le_tsum fun k ↦ ?_).trans_eq (by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum.summable, hsum.tsum_eq,
        ← Real.exp_add, Real.eNorm_eq_ofReal (Real.exp_pos _).le])
    rw [← eNorm_norm, Real.eNorm_eq_ofReal (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (norm_zRenormTerm_le hβ κ z k s)
  have hint_norm : Summable (fun k : ℕ ↦ ∫ s : ℝ, ‖zRenormTerm lam β κ z k s‖) :=
    (NNReal.summable_coe.mpr (ENNReal.summable_toNNReal_of_tsum_ne_top hlt)).congr fun k ↦ by
      simp [integral_norm_eq_lintegral_eNorm (hmeas k), ENNReal.coe_toNNReal_eq_toReal]
  have hcoeff_eq (k : ℕ) : zRenormCoeff lam β κ k * z ^ k =
      (((4 * Real.pi * lam) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) * ∫ s : ℝ, zRenormTerm lam β κ z k s := by
    rw [zRenormCoeff_def, mul_assoc]; congr 1; rw [← integral_mul_const]; rfl
  have hsumm_norm : Summable (fun k : ℕ ↦ ‖zRenormCoeff lam β κ k * z ^ k‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by
      rw [hcoeff_eq, norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (norm_nonneg _))
      (hint_norm.mul_left ‖(((4 * Real.pi * lam) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ)‖)
  have hswap := integral_tsum hmeas hlt
  have htsum_s (s : ℝ) : ∑' k : ℕ, zRenormTerm lam β κ z k s = Complex.exp (-(s : ℂ) ^ 2 /
      (4 * (lam : ℂ))) * (fLim s β : ℂ) *
      Complex.exp (-Complex.I * ((s : ℂ) * z + (gRenorm s β κ : ℂ)) / 2) := by
    have hpow := Complex.exp_eq_exp_ℂ ▸
      NormedSpace.expSeries_div_hasSum_exp (-Complex.I * (s : ℂ) / 2 * z)
    rw [show (fun k : ℕ ↦ zRenormTerm lam β κ z k s) = fun k : ℕ ↦ Complex.exp (-(s : ℂ) ^ 2 /
        (4 * (lam : ℂ))) * (fLim s β : ℂ) * Complex.exp (-Complex.I * (gRenorm s β κ : ℂ) / 2) *
        ((-Complex.I * (s : ℂ) / 2 * z) ^ k / (k.factorial : ℂ)) from funext fun k ↦ by
      dsimp only [zRenormTerm]; ring, (hpow.mul_left _).tsum_eq, mul_assoc, ← Complex.exp_add]
    congr 2; ring
  simp_rw [htsum_s] at hswap
  refine ⟨hsumm_norm, hsumm_norm.of_norm.hasSum_iff.mpr ?_⟩
  simp_rw [hcoeff_eq, tsum_mul_left, ← hswap, zRenormC_def]

/-- Global power series expansion of `zRenormC lam β κ` on `ℂ`. -/
theorem zRenormC_hasFPowerSeriesOnBall {lam : ℝ} (hlam : 0 < lam) {β : ℕ → ℝ}
    (hβ : InBClass 2 β) (κ : ℝ) : HasFPowerSeriesOnBall (zRenormC lam β κ)
      (FormalMultilinearSeries.ofScalars ℂ (zRenormCoeff lam β κ)) 0 ⊤ := by
  let p := FormalMultilinearSeries.ofScalars ℂ (zRenormCoeff lam β κ)
  refine ⟨le_of_eq (FormalMultilinearSeries.radius_eq_top_of_summable_norm p fun r ↦ by
    simpa only [p, FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow, norm_real,
      Real.norm_of_nonneg r.coe_nonneg] using (zRenormC_hasSum_taylor hlam hβ κ (r : ℂ)).1).symm,
    ENNReal.zero_lt_top, fun {y} _ ↦ ?_⟩
  rw [zero_add]; simpa only [p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] using
    (zRenormC_hasSum_taylor hlam hβ κ y).2

/-- `zRenormC lam β κ` is an entire holomorphic function on `ℂ` (`34-33`). -/
theorem analyticOnNhd_zRenormC {lam : ℝ} (hlam : 0 < lam) {β : ℕ → ℝ} (hβ : InBClass 2 β)
    (κ : ℝ) : AnalyticOnNhd ℂ (zRenormC lam β κ) Set.univ := by
  simpa only [Metric.eball_top] using (zRenormC_hasFPowerSeriesOnBall hlam hβ κ).analyticOnNhd

/-- `zRenormC lam β κ` is complex differentiable on `ℂ` (`34-33`). -/
theorem differentiable_zRenormC {lam : ℝ} (hlam : 0 < lam) {β : ℕ → ℝ} (hβ : InBClass 2 β)
    (κ : ℝ) : Differentiable ℂ (zRenormC lam β κ) :=
  differentiableOn_univ.mp (analyticOnNhd_zRenormC hlam hβ κ).differentiableOn

/-- Non-triviality of `zRenorm lam β κ` via Fourier inversion (`34-t-2`). -/
theorem exists_zRenorm_ne_zero {lam : ℝ} (hlam : 0 < lam) {β : ℕ → ℝ} (hβ : InBClass 2 β)
    (κ : ℝ) : ∃ θ : ℝ, zRenorm lam β κ θ ≠ 0 := by
  let ψ : ℝ → ℂ := fun s ↦ (((4 * Real.pi * lam) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
    Complex.exp (-(s : ℂ) ^ 2 / (4 * (lam : ℂ))) * (fLim s β : ℂ) *
    Complex.exp (-Complex.I * (gRenorm s β κ : ℂ) / 2)
  have hf_cont := continuous_fLim hβ; have hg_cont := continuous_gRenorm hβ κ
  have hψ_cont : Continuous ψ := by dsimp only [ψ]; fun_prop
  have hψ_int : Integrable ψ :=
    ((integrable_exp_neg_sq_div hlam).const_mul ((4 * Real.pi * lam) ^ (-(1 : ℝ) / 2))).mono'
      hψ_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun s ↦ by
        dsimp only [ψ]; rw [norm_mul, norm_mul, norm_mul, norm_real, Real.norm_of_nonneg
          (Real.rpow_nonneg (by positivity) _), norm_exp_neg_sq_div, norm_real, Real.norm_of_nonneg
          (fLim_pos s hβ).le, norm_cexp_neg_I_mul_div_two, mul_one]
        exact mul_le_of_le_one_right (mul_nonneg (Real.rpow_nonneg (by positivity) _)
          (Real.exp_pos _).le) (fLim_le_one s hβ))
  have hF_eq (θ : ℝ) : 𝓕 ψ (θ / (4 * Real.pi)) = zRenormC lam β κ (θ : ℂ) := by
    rw [Real.fourier_eq', zRenormC_def, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
    have hmul (a b c d e : ℂ) : a * (b * c * d * e) = b * (c * d * (e * a)) := by ring
    dsimp only [ψ]; rw [smul_eq_mul, RCLike.inner_apply, conj_trivial, mul_comm (θ / (4 * Real.pi)),
      hmul, ← Complex.exp_add]; congr 3; push_cast; field_simp [Real.pi_ne_zero]; ring
  by_contra! hall
  have hF_zero : 𝓕 ψ = 0 := funext fun w ↦ by
    have hθ := hF_eq (4 * Real.pi * w)
    rwa [show 4 * Real.pi * w / (4 * Real.pi) = w by field_simp [Real.pi_ne_zero],
      zRenormC_ofReal hlam hβ κ, hall _, ofReal_zero] at hθ
  have hinv := congrFun (hψ_cont.fourierInv_fourier_eq hψ_int (hF_zero ▸ integrable_zero _ _ _)) 0
  rw [hF_zero, Real.fourierInv_eq'] at hinv
  simp only [Pi.zero_apply, smul_zero, integral_zero] at hinv
  have hψ0 : ψ 0 = (((4 * Real.pi * lam) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) := by
    dsimp only [ψ]; simp [fLim_at_zero, gRenorm_zero]
  exact ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by positivity) _).ne' (hψ0 ▸ hinv.symm)

/-- On every compact interval `[-R, R]`, `zRenorm lam β κ` has finitely many zeros (`34-t-2`). -/
theorem zRenorm_zeroSet_inter_Icc_finite {lam : ℝ} (hlam : 0 < lam) {β : ℕ → ℝ}
    (hβ : InBClass 2 β) (κ R : ℝ) : (Set.Icc (-R) R ∩ {θ : ℝ | zRenorm lam β κ θ = 0}).Finite := by
  let Z : Set ℝ := {θ : ℝ | zRenorm lam β κ θ = 0}
  have hZ_closed : IsClosed Z := isClosed_singleton.preimage <| Complex.reCLM.continuous.comp <|
    ((analyticOnNhd_zRenormC hlam hβ κ).continuous.comp Complex.continuous_ofReal).congr fun θ ↦
      zRenormC_ofReal hlam hβ κ θ
  refine (isCompact_Icc.inter_right hZ_closed).finite ((IsDiscrete.of_nhdsWithin fun θ₀ _ ↦
    Filter.le_pure_iff.mpr ?_).mono Set.inter_subset_right)
  obtain ⟨θ₁, hθ₁⟩ := exists_zRenorm_ne_zero hlam hβ κ
  have hnot : ¬ ∃ᶠ z in 𝓝[≠] (θ₀ : ℂ), zRenormC lam β κ z = 0 := fun hf ↦ hθ₁ <|
    ofReal_eq_zero.mp <| (zRenormC_ofReal hlam hβ κ θ₁).symm.trans <|
      (analyticOnNhd_zRenormC hlam hβ κ).eqOn_zero_of_preconnected_of_frequently_eq_zero
        isPreconnected_univ (Set.mem_univ _) hf (Set.mem_univ (θ₁ : ℂ))
  have hEv : ∀ᶠ θ in 𝓝[≠] θ₀, θ ∉ Z :=
    ((tendsto_nhdsWithin_iff.mpr ⟨Complex.continuous_ofReal.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun _ hx ↦ mt ofReal_inj.mp hx⟩
      ).eventually (Filter.not_frequently.mp hnot)).mono fun θ hθ hZ ↦
        hθ (by rw [zRenormC_ofReal hlam hβ κ θ, hZ, ofReal_zero])
  exact Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
    (eventually_nhdsWithin_iff.mp hEv))) fun _ ⟨hZ, h⟩ ↦ by_contra fun hne ↦ h hne hZ

/-- The zero set `{θ : ℝ | zRenorm lam β κ θ = 0}` is countable (`34-t-2`). -/
theorem zRenorm_zeroSet_countable {lam : ℝ} (hlam : 0 < lam) {β : ℕ → ℝ} (hβ : InBClass 2 β)
    (κ : ℝ) : {θ : ℝ | zRenorm lam β κ θ = 0}.Countable := by
  rw [show {θ : ℝ | zRenorm lam β κ θ = 0} =
      ⋃ n : ℕ, Set.Icc (-(n : ℝ)) n ∩ {θ : ℝ | zRenorm lam β κ θ = 0} from by
    ext θ; simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_Icc, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ let ⟨n, hn⟩ := exists_nat_ge |θ|; ⟨n, abs_le.mp hn, h⟩, fun ⟨_, _, h⟩ ↦ h⟩]
  exact Set.countable_iUnion fun n ↦ (zRenorm_zeroSet_inter_Icc_finite hlam hβ κ n).countable

/-- For `λ > 0` and `β ∈ B_2`, `zRenorm lam β κ θ ≠ 0` for almost all `θ ∈ ℝ` (`34-t-2`). -/
theorem ae_zRenorm_ne_zero {lam : ℝ} (hlam : 0 < lam) {β : ℕ → ℝ} (hβ : InBClass 2 β) (κ : ℝ) :
    ∀ᵐ θ : ℝ ∂volume, zRenorm lam β κ θ ≠ 0 := by
  rw [ae_iff]
  simpa only [ne_eq, not_not] using (zRenorm_zeroSet_countable hlam hβ κ).measure_zero volume

/-! ## Case 1 source discrepancy witnesses for Theorem 2 -/

/-- Witness to the `λ` scaling typo in `34_eng.tex:379` (`betaRenorm`): for `λ ≠ 1` and
`r(Λ) + θ ≠ 0`, omitting `λ` yields a strictly different spectral shift. -/
theorem betaRenorm_ne_unscaled {β : ℕ → ℝ} (R : RegularizingData β) {lam θ Λ : ℝ}
    (hlam : lam ≠ 1) (hr : R.r Λ + θ ≠ 0) (j : ℕ) :
    betaRenorm β R lam θ Λ j ≠ regBeta β R.ρ Λ j - (R.r Λ + θ) := by
  rw [betaRenorm_def]; intro h; exact hlam (mul_right_cancel₀ hr (by linarith))

/-- Witness to the prefactor `1 / √(π λ)` typo in `34_eng.tex:381` (`34-22`): at a non-zero
point `θ`, the uncorrected integral equals `2 * zRenorm lam β κ θ ≠ zRenorm lam β κ θ`. -/
theorem zRenorm_ne_uncorrected_prefactor {lam : ℝ} (hlam : 0 < lam) {β : ℕ → ℝ}
    (hβ : InBClass 2 β) (κ : ℝ) : ∃ θ : ℝ, (Real.sqrt (Real.pi * lam))⁻¹ * ∫ s : ℝ,
      Real.exp (-s ^ 2 / (4 * lam)) * fLim s β * Real.cos (s * θ / 2 + gRenorm s β κ / 2) ≠
      zRenorm lam β κ θ := by
  obtain ⟨θ, hθ⟩ := exists_zRenorm_ne_zero hlam hβ κ
  refine ⟨θ, fun heq ↦ hθ ?_⟩
  have hpref : (Real.sqrt (Real.pi * lam))⁻¹ = 2 * (4 * Real.pi * lam) ^ (-(1 : ℝ) / 2) := by
    rw [show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring, Real.rpow_neg (by positivity),
      ← Real.sqrt_eq_rpow, mul_assoc 4, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < Real.pi * lam)).ne']
  rw [hpref, mul_assoc, ← zRenorm_def] at heq; linarith

end Papers.arxiv_2504_12818
