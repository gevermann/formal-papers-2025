module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Emma Caizergues, François Durand, Marc Noy,
Élie de Panafieu, and Vlady Ravelomanana, "Probability of a Condorcet Winner for Large
Electorates: An Analytic Combinatorics Approach", arXiv:2505.06028 (v1),
https://arxiv.org/abs/2505.06028. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.Analytic.Multivariate.CumulantDaffodil
public import PaperLib.Combinatorics.Analytic.Multivariate.CumulantSmoothness
public import PaperLib.Combinatorics.Analytic.Multivariate.DaffodilUniqueness
public import PaperLib.Combinatorics.Analytic.Multivariate.Defs
public import PaperLib.Combinatorics.Analytic.Multivariate.GaussianIntegrals
public import PaperLib.Combinatorics.Analytic.Multivariate.LaplaceMethod
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Papers.arxiv_2505_06028.BoundarySaddle

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Shrinking-Polydisc Contour Estimates and Orthant Positivity (`arXiv:2505.06028`, Appendix A.3)

Formalizes the positive-definite Gaussian orthant positivity, critical submatrix positive
definiteness, local cumulant log-Taylor expansion, and shrinking-polydisc contour bounds
for Appendix A.3 of Emma Caizergues,
François Durand, Marc Noy, Élie de Panafieu, and Vlady Ravelomanana, *Probability of a
Condorcet Winner for Large Electorates: An Analytic Combinatorics Approach*
(`arXiv:2505.06028v1`).

## Main declarations

- `gaussianOrthantIntegral_pos`: strict positivity of `MvPowerSeries.gaussianOrthantIntegral M`
  for any positive-definite real matrix $M$.
- `criticalInvSubmatrix_posDef`: positive definiteness of `MvPowerSeries.criticalInvSubmatrix H τ`
  when `H.PosDef`.
- `log_evalComplex_exp_taylor`, `exists_tail_norm_bound`: local third-order log-cumulant
  expansion and uniform outer-torus decay bound on the shrinking polydisc.

## Source correspondence

- `arxiv.tex`:
  - Appendix A.3 (`\label{sec_appendix-Elie-singularity}`, lines 2857–3100).

## Formalization notes

None.
-/
public section

namespace Papers.arxiv_2505_06028

open Asymptotics Filter MeasureTheory MvPowerSeries
open scoped Matrix Topology

/-! ### 1. Positivity of Positive-Definite Gaussian Orthant Integrals -/

/-- For any positive-definite real matrix $M$, the Gaussian integral over the positive orthant
`MvPowerSeries.gaussianOrthantIntegral M` is strictly positive. -/
theorem gaussianOrthantIntegral_pos {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    0 < MvPowerSeries.gaussianOrthantIntegral M := by
  classical
  rw [MvPowerSeries.gaussianOrthantIntegral_def]
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let M' : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℝ := M.submatrix e.symm e.symm
  let pe : (ι → ℝ) ≃ᵐ (Fin (Fintype.card ι) → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin (Fintype.card ι) ↦ ℝ) e
  have hpe : ∀ u : ι → ℝ, ∀ a : Fin (Fintype.card ι), pe u a = u (e.symm a) := fun u a ↦ by
    simp [pe, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  have hdot_eq : ∀ u : ι → ℝ,
      dotProduct u (M.mulVec u) = dotProduct (pe u) (M'.mulVec (pe u)) := fun u ↦ by
    simp only [dotProduct, Matrix.mulVec, M', Matrix.submatrix_apply, hpe]
    rw [← Equiv.sum_comp e.symm (fun i ↦ u i * ∑ j : ι, M i j * u j)]
    exact Finset.sum_congr rfl fun a _ ↦ congr_arg _
      (Equiv.sum_comp e.symm (fun j ↦ M (e.symm a) j * u j)).symm
  have hint_full : Integrable
      (fun u : ι → ℝ ↦ Real.exp (-(dotProduct u (M.mulVec u)) / 2)) := by
    rw [show (fun u : ι → ℝ ↦ Real.exp (-(dotProduct u (M.mulVec u)) / 2)) =
        fun u ↦ Real.exp (-(dotProduct (pe u) (M'.mulVec (pe u))) / 2) from
      funext fun u ↦ by rw [hdot_eq u]]
    exact ((volume_measurePreserving_piCongrLeft (fun _ : Fin (Fintype.card ι) ↦ ℝ)
      e).integrable_comp_emb pe.measurableEmbedding).mpr
      (hM.submatrix e.symm.injective).integrable_exp_neg_dotProduct_mulVec_div_two
  let orth : Set (ι → ℝ) := Set.pi Set.univ fun _ : ι ↦ Set.Ioi (0 : ℝ)
  let box : Set (ι → ℝ) := Set.pi Set.univ fun _ : ι ↦ Set.Ioc (0 : ℝ) 1
  have hvol_box : volume box = 1 := by simp [box, volume_pi, Measure.pi_pi, Real.volume_Ioc]
  let CM : ℝ := ∑ i : ι, ∑ j : ι, |M i j|
  have hlow : ∀ u ∈ box, Real.exp (-CM / 2) ≤ Real.exp (-(dotProduct u (M.mulVec u)) / 2) :=
    fun u hu ↦ Real.exp_le_exp.mpr <| by
      have hdot_le : dotProduct u (M.mulVec u) ≤ CM := by
        simp only [dotProduct, Matrix.mulVec, CM, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        have hi1 : |u i| ≤ 1 := abs_le.mpr ⟨by linarith [(hu i trivial).1], (hu i trivial).2⟩
        have hj1 : |u j| ≤ 1 := abs_le.mpr ⟨by linarith [(hu j trivial).1], (hu j trivial).2⟩
        calc u i * (M i j * u j) ≤ |u i * (M i j * u j)| := le_abs_self _
          _ = |u i| * (|M i j| * |u j|) := by rw [abs_mul, abs_mul]
          _ ≤ 1 * (|M i j| * 1) := mul_le_mul hi1
              (mul_le_mul_of_nonneg_left hj1 (abs_nonneg _)) (by positivity) zero_le_one
          _ = |M i j| := by ring
      linarith
  have hpos_box : 0 < ∫ u in box, Real.exp (-(dotProduct u (M.mulVec u)) / 2) := by
    have h1 := setIntegral_mono_on (integrableOn_const (by rw [hvol_box]; exact ENNReal.one_ne_top))
      hint_full.integrableOn (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc) hlow
    rw [setIntegral_const, Measure.real_def, hvol_box] at h1
    simp only [ENNReal.toReal_one, one_smul] at h1
    exact lt_of_lt_of_le (Real.exp_pos _) h1
  exact lt_of_lt_of_le hpos_box (setIntegral_mono_set hint_full.integrableOn
    (Eventually.of_forall fun u ↦ (Real.exp_pos _).le)
    (Eventually.of_forall fun _ hx i hi ↦ (hx i hi).1))

/-- If $H$ is positive definite, then
`MvPowerSeries.criticalInvSubmatrix H τ` is also positive definite. -/
theorem criticalInvSubmatrix_posDef {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef)
    (τ : Fin d → ℝ) : (MvPowerSeries.criticalInvSubmatrix H τ).PosDef := by
  rw [MvPowerSeries.criticalInvSubmatrix_def]
  exact hH.inv.submatrix Subtype.coe_injective

/-! ### 2. Analytic and Algebraic Helpers -/

/-- Shrinking-polydisc contour estimate `norm_sq_le_sum_sq'` for Appendix A.3. -/
lemma norm_sq_le_sum_sq' {d : ℕ} (x : Fin d → ℝ) : ‖x‖ ^ 2 ≤ ∑ j : Fin d, x j ^ 2 := by
  by_cases hd : d = 0
  · subst hd; rw [Subsingleton.elim x 0]; simp
  · have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hd))
    let img := Finset.univ.image (fun j : Fin d ↦ |x j|)
    obtain ⟨j₀, -, hj₀⟩ := Finset.mem_image.mp (Finset.max'_mem img (hne.image _))
    have hnorm : ‖x‖ ≤ |x j₀| := (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun j ↦ by
      rw [Real.norm_eq_abs, hj₀]
      exact Finset.le_max' img _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    exact (pow_le_pow_left₀ (norm_nonneg x) hnorm 2).trans ((sq_abs (x j₀)).trans_le
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg _) (Finset.mem_univ _)))

private lemma norm_tsum_le_of_nonneg_le {α : Type*} {f : α → ℂ} {g : α → ℝ}
    (hg : Summable g) (hle : ∀ a, ‖f a‖ ≤ g a) : ‖∑' a, f a‖ ≤ ∑' a, g a :=
  have hn : Summable fun a ↦ ‖f a‖ := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle hg
  (norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum hle hg)

/-- Shrinking-polydisc contour estimate `posDef_lower_bound` for Appendix A.3. -/
lemma posDef_lower_bound {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef) :
    ∃ c > 0, ∀ s : Fin d → ℝ, c * ∑ j : Fin d, s j ^ 2 ≤ dotProduct s (H.mulVec s) := by
  by_cases hd : d = 0
  · subst hd; exact ⟨1, zero_lt_one, fun _ ↦ by simp [dotProduct]⟩
  let U : Matrix (Fin d) (Fin d) ℝ := hH.isHermitian.eigenvectorUnitary
  let ev : Fin d → ℝ := hH.isHermitian.eigenvalues
  have hstarU : star U = Uᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hUtU : Uᵀ * U = 1 :=
    hstarU ▸ Matrix.mem_unitaryGroup_iff'.mp hH.isHermitian.eigenvectorUnitary.prop
  have hUUt : U * Uᵀ = 1 :=
    hstarU ▸ Matrix.mem_unitaryGroup_iff.mp hH.isHermitian.eigenvectorUnitary.prop
  have hdiag : Uᵀ * H * U = Matrix.diagonal ev := by
    have hs := hH.isHermitian.spectral_theorem
    change H = U * Matrix.diagonal ev * star U at hs; rw [hstarU] at hs
    calc Uᵀ * H * U = (Uᵀ * U) * Matrix.diagonal ev * (Uᵀ * U) := by
          rw [hs]; simp [Matrix.mul_assoc]
      _ = Matrix.diagonal ev := by rw [hUtU, Matrix.one_mul, Matrix.mul_one]
  have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hd))
  refine ⟨Finset.univ.inf' hne ev, (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hH.eigenvalues_pos i,
    fun s ↦ ?_⟩
  let y : Fin d → ℝ := Uᵀ.mulVec s
  have hsy : s = U.mulVec y := by rw [Matrix.mulVec_mulVec, hUUt, Matrix.one_mulVec]
  have hdot_left : ∀ (A : Matrix (Fin d) (Fin d) ℝ) (a b : Fin d → ℝ),
      dotProduct (A.mulVec a) b = dotProduct a (Aᵀ.mulVec b) := fun A a b ↦ by
    rw [Matrix.dotProduct_mulVec a Aᵀ b, ← Matrix.mulVec_transpose Aᵀ a,
      Matrix.transpose_transpose]
  have hnorm : ∑ j : Fin d, s j ^ 2 = ∑ i : Fin d, y i ^ 2 := by
    calc ∑ j : Fin d, s j ^ 2 = dotProduct (U.mulVec y) (U.mulVec y) := by
          rw [← hsy]; simp [dotProduct, sq]
      _ = dotProduct y ((Uᵀ * U).mulVec y) := by rw [hdot_left U y, Matrix.mulVec_mulVec]
      _ = ∑ i : Fin d, y i ^ 2 := by rw [hUtU, Matrix.one_mulVec]; simp [dotProduct, sq]
  have hquad :
      dotProduct (U.mulVec y) (H.mulVec (U.mulVec y)) = ∑ i : Fin d, ev i * y i ^ 2 := by
    rw [hdot_left U y, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hdiag, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.mulVec_diagonal]; ring
  rw [hnorm, hsy, hquad, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right (Finset.inf'_le ev (Finset.mem_univ i)) (sq_nonneg _)

private lemma one_sub_exp_neg_ge {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    (1 - Real.exp (-1)) * y ≤ 1 - Real.exp (-y) := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-1 : ℝ))
    (by linarith : 0 ≤ 1 - y) hy0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_neg, mul_one, Real.exp_zero] at hconv; linarith

private lemma norm_log_one_add_sub_le {u : ℂ} (hu : ‖u‖ ≤ 1 / 2) :
    ‖Complex.log (1 + u) - (u - u ^ 2 / 2)‖ ≤ 2 * ‖u‖ ^ 3 := by
  let h : ℝ → ℂ := fun t ↦ Complex.log (1 + (t : ℂ) * u) - ((t : ℂ) * u - ((t : ℂ) * u) ^ 2 / 2)
  let h' : ℝ → ℂ := fun t ↦ (t : ℂ) ^ 2 * u ^ 3 / (1 + (t : ℂ) * u)
  have htu_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖(t : ℂ) * u‖ ≤ 1 / 2 := fun t ht ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]; nlinarith [ht.2, norm_nonneg u]
  have hslit : ∀ t ∈ Set.Icc (0 : ℝ) 1, 1 + (t : ℂ) * u ∈ Complex.slitPlane := fun t ht ↦
    Complex.mem_slitPlane_iff.mpr <| Or.inl <| by
      have hre := (abs_le.mp ((Complex.abs_re_le_norm _).trans (htu_le t ht))).1
      simp only [Complex.add_re, Complex.one_re]; linarith
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt h (h' t) (Set.Icc (0 : ℝ) 1) t := fun t ht ↦ by
    have hlin2 : HasDerivAt (fun x : ℝ ↦ (x : ℂ) * u) u t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const u
    have hsq : HasDerivAt (fun x : ℝ ↦ ((x : ℂ) * u) ^ 2 / 2) ((t : ℂ) * u ^ 2) t :=
      ((hlin2.pow 2).div_const 2).congr_deriv (by simp only [Nat.cast_ofNat]; ring)
    refine (((hlin2.const_add 1).clog_real (hslit t ht)).sub
      (hlin2.sub hsq)).congr_deriv ?_ |>.hasDerivWithinAt
    have hne : 1 + (t : ℂ) * u ≠ 0 := Complex.slitPlane_ne_zero (hslit t ht)
    have hne' : 1 + u * (t : ℂ) ≠ 0 := mul_comm u (t : ℂ) ▸ hne
    dsimp [h']; field_simp [hne, hne']; ring
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖h' t‖ ≤ 2 * ‖u‖ ^ 3 := fun t ht ↦ by
    have htri := norm_sub_norm_le (1 : ℂ) (-((t : ℂ) * u))
    rw [sub_neg_eq_add, norm_one, norm_neg] at htri
    have hnorm_den : (1 / 2 : ℝ) ≤ ‖1 + (t : ℂ) * u‖ := by linarith [htu_le t ⟨ht.1, ht.2.le⟩]
    have hnorm_num : ‖(t : ℂ) ^ 2 * u ^ 3‖ ≤ ‖u‖ ^ 3 := by
      rw [norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.1]
      exact (mul_le_mul_of_nonneg_right (pow_le_one₀ ht.1 ht.2.le) (by positivity)).trans_eq
        (one_mul _)
    dsimp [h']; rw [norm_div]
    exact (div_le_div₀ (by positivity) hnorm_num (by positivity) hnorm_den).trans_eq (by ring)
  simpa [h] using norm_image_sub_le_of_norm_deriv_le_segment_01' hderiv hbound

private lemma evalComplex_closedPolydisc_term_le {d : ℕ} (A : MvPowerSeries (Fin d) ℝ)
    {ζ : Fin d → ℝ} (hζ : ∀ j, 0 ≤ ζ j) (hA : A.OnClosedPolydisc ζ) :
    Summable (fun m : Fin d →₀ ℕ ↦ |MvPowerSeries.coeff m A| * ∏ j : Fin d, ζ j ^ (m j)) ∧
    ∀ (m : Fin d →₀ ℕ) {z : Fin d → ℂ}, z ∈ Complex.closedPolydisc ζ →
      ‖((MvPowerSeries.coeff m A : ℝ) : ℂ) * ∏ j : Fin d, z j ^ (m j)‖ ≤
        |MvPowerSeries.coeff m A| * ∏ j : Fin d, ζ j ^ (m j) := by
  have hA' : Summable (fun m : Fin d →₀ ℕ ↦
      |MvPowerSeries.coeff m A| * ∏ j : Fin d, ζ j ^ (m j)) := by
    rw [onClosedPolydisc_def] at hA
    exact hA.congr fun m ↦ by simp [abs_of_nonneg (hζ _)]
  refine ⟨hA', fun m z hz ↦ ?_⟩
  rw [Complex.mem_closedPolydisc_iff] at hz
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_prod, norm_pow]
  exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
    (fun _ _ ↦ pow_nonneg (norm_nonneg _) _) fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hz j) _)
    (abs_nonneg _)

/-- Continuity of `A.evalComplex` on the closed polydisc `Complex.closedPolydisc ζ`. -/
lemma continuousOn_evalComplex_closedPolydisc {d : ℕ} {A : MvPowerSeries (Fin d) ℝ}
    {ζ : Fin d → ℝ} (hζ : ∀ j, 0 ≤ ζ j) (hA : A.OnClosedPolydisc ζ) :
    ContinuousOn A.evalComplex (Complex.closedPolydisc ζ) := by
  obtain ⟨hu, hle⟩ := evalComplex_closedPolydisc_term_le A hζ hA
  rw [show A.evalComplex = fun z ↦ ∑' m : Fin d →₀ ℕ,
      ((MvPowerSeries.coeff m A : ℝ) : ℂ) * ∏ j : Fin d, z j ^ (m j) from
    funext fun z ↦ evalComplex_def A z]
  exact continuousOn_tsum (fun m ↦ Continuous.continuousOn (by fun_prop)) hu fun m _ hz ↦ hle m hz

/-- Uniform closed-polydisc norm bound for `A.evalComplex z`. -/
lemma norm_evalComplex_le_tsum_closedPolydisc {d : ℕ} {A : MvPowerSeries (Fin d) ℝ}
    {ζ : Fin d → ℝ} (hζ : ∀ j, 0 ≤ ζ j) (hA : A.OnClosedPolydisc ζ)
    {z : Fin d → ℂ} (hz : z ∈ Complex.closedPolydisc ζ) :
    ‖A.evalComplex z‖ ≤
      ∑' m : Fin d →₀ ℕ, |MvPowerSeries.coeff m A| * ∏ j : Fin d, ζ j ^ (m j) := by
  obtain ⟨hu, hle⟩ := evalComplex_closedPolydisc_term_le A hζ hA
  rw [evalComplex_def]; exact norm_tsum_le_of_nonneg_le hu fun m ↦ hle m hz

/-- Shrinking-polydisc contour estimate `log_evalComplex_exp_taylor` for Appendix A.3. -/
lemma log_evalComplex_exp_taylor {d : ℕ} (hd : 1 ≤ d)
    {B : MvPowerSeries (Fin d) ℝ} [B.HasNonnegCoeffs] (hrank : B.HasFullRank)
    {lam τ : Fin d → ℝ} (hτ_mem : τ ∈ B.logConvDomain) (hτ_grad : B.cumulantGrad τ = lam) :
    ∃ δ₁ > 0, ∃ M₃ ≥ 0, ∀ w : Fin d → ℂ, ‖w‖ < δ₁ →
      let ζ := Real.expVec τ
      let H := B.cumulantHessian τ
      B.evalComplex (fun j ↦ (ζ j : ℂ) * Complex.exp (w j)) ≠ 0 ∧
      ‖Complex.log
          (B.evalComplex (fun j ↦ (ζ j : ℂ) * Complex.exp (w j)) / (B.evalReal ζ : ℂ)) -
        ((∑ j : Fin d, (lam j : ℂ) * w j) +
          (1 / 2 : ℂ) * ∑ j : Fin d, ∑ k : Fin d, (H j k : ℂ) * w j * w k)‖ ≤ M₃ * ‖w‖ ^ 3 := by
  have hB : B ≠ 0 := ne_zero_of_hasFullRank hd hrank
  let ζ := Real.expVec τ; let H := B.cumulantHessian τ; let Z := B.evalReal ζ
  have hζ_pos : ∀ j, 0 < ζ j := Real.expVec_pos τ
  have hζ_conv : B.OnClosedPolydisc ζ := (mem_logConvDomain_iff.mp hτ_mem).onClosedPolydisc
  have hZ_pos : 0 < Z := evalReal_expVec_pos_of_ne_zero hB hζ_conv
  have hτ_conv := mem_logConvDomain_iff.mp hτ_mem
  rw [convergesNear_def] at hτ_conv; obtain ⟨R, hR_lt, hR_conv⟩ := hτ_conv
  have hne_univ : (Finset.univ : Finset (Fin d)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hd)
  have hR_ratio : ∀ j : Fin d, 1 < R j / ζ j := fun j ↦
    (one_lt_div (hζ_pos j)).mpr (by simpa [ζ, abs_of_pos (hζ_pos j)] using hR_lt j)
  let δ_R : ℝ := (Finset.univ.inf' hne_univ fun j : Fin d ↦ Real.log (R j / ζ j)) / 2
  have hδR_pos : 0 < δ_R :=
    half_pos ((Finset.lt_inf'_iff hne_univ).mpr fun j _ ↦ Real.log_pos (hR_ratio j))
  have hτ'_mem : (fun j ↦ τ j + δ_R) ∈ B.logConvDomain := by
    rw [mem_logConvDomain_iff, convergesNear_def]; refine ⟨R, fun j ↦ ?_, hR_conv⟩
    have hlog_le : 2 * δ_R ≤ Real.log (R j / ζ j) := by
      dsimp [δ_R]; linarith [Finset.inf'_le
        (fun k : Fin d ↦ Real.log (R k / ζ k)) (Finset.mem_univ j)]
    have hexp_lt : Real.exp δ_R < R j / ζ j := by
      rw [← Real.log_lt_log_iff (Real.exp_pos _) (zero_lt_one.trans (hR_ratio j)), Real.log_exp]
      linarith
    rw [Real.expVec_apply, abs_of_pos (Real.exp_pos _), Real.exp_add]
    simpa [ζ] using (lt_div_iff₀' (hζ_pos j)).mp hexp_lt
  let S_norm : (Fin d →₀ ℕ) → ℝ := fun n ↦ ∑ j : Fin d, (n j : ℝ)
  let p : (Fin d →₀ ℕ) → ℝ := fun n ↦ B.boltzmannProb τ n
  have hp_nn : ∀ n, 0 ≤ p n := fun n ↦ boltzmannProb_nonneg τ n
  have hp_sum1 : (∑' n, p n) = 1 := tsum_boltzmannProb_eq_one hB hζ_conv
  have hs_exp_sum : ∀ m : ℕ, Summable (fun n : Fin d →₀ ℕ ↦
      p n * S_norm n ^ m * Real.exp (δ_R * S_norm n)) := fun m ↦
    ((B.summable_boltzmannWeight_mul_sum_pow hτ'_mem m).div_const Z).congr fun n ↦ by
      have hbw : B.boltzmannWeight (fun j ↦ τ j + δ_R) n =
          B.boltzmannWeight τ n * Real.exp (δ_R * S_norm n) := by
        rw [boltzmannWeight_def, boltzmannWeight_def, mul_assoc, ← Real.exp_add]
        congr 2; simp only [S_norm, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        exact congr_arg _ (Finset.sum_congr rfl fun j _ ↦ by ring)
      simp only [p, boltzmannProb_def, hbw, Z, S_norm]; ring
  have hs_sum : ∀ m : ℕ, Summable (fun n : Fin d →₀ ℕ ↦ p n * S_norm n ^ m) := fun m ↦
    ((B.summable_boltzmannWeight_mul_sum_pow hτ_mem m).div_const Z).congr fun n ↦ by
      simp [p, boltzmannProb_def, div_mul_eq_mul_div, Z, ζ, S_norm]
  let L : (Fin d →₀ ℕ) → (Fin d → ℂ) → ℂ := fun n w ↦ ∑ j : Fin d, (n j : ℂ) * w j
  have hL_norm : ∀ n w, ‖L n w‖ ≤ S_norm n * ‖w‖ := fun n w ↦ (norm_sum_le _ _).trans <| by
    dsimp only [S_norm]; rw [Finset.sum_mul]; refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [norm_mul, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm w j) (Nat.cast_nonneg _)
  let F : (Fin d → ℂ) → ℂ :=
    fun w ↦ B.evalComplex (fun j ↦ (ζ j : ℂ) * Complex.exp (w j)) / (Z : ℂ)
  have hF_eq : ∀ w : Fin d → ℂ, F w = ∑' n : Fin d →₀ ℕ, (p n : ℂ) * Complex.exp (L n w) :=
    fun w ↦ by
      simp only [F, evalComplex_def, div_eq_mul_inv, ← tsum_mul_right]
      refine tsum_congr fun n ↦ ?_
      have hprod : (∏ j : Fin d, ((ζ j : ℂ) * Complex.exp (w j)) ^ (n j)) =
          (∏ j : Fin d, (ζ j : ℂ) ^ (n j)) * Complex.exp (L n w) := by
        simp_rw [mul_pow, Finset.prod_mul_distrib, ← Complex.exp_nat_mul, ← Complex.exp_sum]; rfl
      have hp_c : (p n : ℂ) = ((MvPowerSeries.coeff n B : ℝ) : ℂ) *
          (∏ j : Fin d, (ζ j : ℂ) ^ (n j)) * (Z : ℂ)⁻¹ := by
        simp only [p, boltzmannProb_def, boltzmannWeight_eq_coeff_mul_prod_exp, ζ,
          Real.expVec_apply, div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_inv,
          Complex.ofReal_prod, Complex.ofReal_pow, Z]
      rw [hprod, hp_c]; ring
  have hL_exp_le : ∀ w : Fin d → ℂ, ‖w‖ ≤ δ_R → ∀ n : Fin d →₀ ℕ,
      Real.exp ‖L n w‖ ≤ Real.exp (δ_R * S_norm n) := fun w hw n ↦ Real.exp_le_exp.mpr <|
    (hL_norm n w).trans ((mul_le_mul_of_nonneg_left hw
      (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)).trans_eq (mul_comm _ _))
  have hF_sum : ∀ w : Fin d → ℂ, ‖w‖ ≤ δ_R →
      Summable (fun n : Fin d →₀ ℕ ↦ (p n : ℂ) * Complex.exp (L n w)) := fun w hw ↦
    Summable.of_norm_bounded (hs_exp_sum 0) fun n ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp_nn n), pow_zero, mul_one,
        Complex.norm_exp]
      exact mul_le_mul_of_nonneg_left
        ((Real.exp_le_exp.mpr (Complex.re_le_norm _)).trans (hL_exp_le w hw n)) (hp_nn n)
  let M₁ : ℝ := ∑' n : Fin d →₀ ℕ, p n * S_norm n * Real.exp (δ_R * S_norm n)
  have hM₁_nn : 0 ≤ M₁ := tsum_nonneg fun n ↦ mul_nonneg
    (mul_nonneg (hp_nn n) (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)) (Real.exp_pos _).le
  have hp_c_sum : Summable (fun n : Fin d →₀ ℕ ↦ (p n : ℂ)) :=
    Complex.ofRealCLM.summable (by simpa using hs_sum 0)
  have hp_c_tsum : (∑' n : Fin d →₀ ℕ, (p n : ℂ)) = 1 := by
    rw [← Complex.ofReal_tsum, hp_sum1, Complex.ofReal_one]
  have hF_sub1 : ∀ w : Fin d → ℂ, ‖w‖ ≤ δ_R → ‖F w - 1‖ ≤ M₁ * ‖w‖ := fun w hw ↦ by
    rw [hF_eq w]; nth_rw 1 [← hp_c_tsum]; rw [← (hF_sum w hw).tsum_sub hp_c_sum]
    have hmaj : Summable (fun n ↦ p n * S_norm n * Real.exp (δ_R * S_norm n) * ‖w‖) :=
      ((hs_exp_sum 1).congr fun n ↦ by simp).mul_right ‖w‖
    refine (norm_tsum_le_of_nonneg_le hmaj fun n ↦ ?_).trans_eq tsum_mul_right
    rw [show (p n : ℂ) * Complex.exp (L n w) - (p n : ℂ) =
        (p n : ℂ) * (Complex.exp (L n w) - 1) by ring,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp_nn n)]
    have hexp1 : ‖Complex.exp (L n w) - 1‖ ≤ ‖L n w‖ * Real.exp ‖L n w‖ := by
      simpa using Complex.norm_exp_sub_sum_le_norm_mul_exp (L n w) 1
    exact (mul_le_mul_of_nonneg_left (hexp1.trans (mul_le_mul (hL_norm n w) (hL_exp_le w hw n)
      (Real.exp_pos _).le (by positivity))) (hp_nn n)).trans_eq (by ring)
  have h1_sum : ∀ j : Fin d, Summable (fun n : Fin d →₀ ℕ ↦ p n * (n j : ℝ)) := fun j ↦
    Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (hp_nn n) (Nat.cast_nonneg _))
      (fun n ↦ mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ j)) (hp_nn n))
      ((hs_sum 1).congr fun n ↦ by simp [S_norm])
  have h2_sum : ∀ j k : Fin d, Summable (fun n : Fin d →₀ ℕ ↦ p n * (n j : ℝ) * (n k : ℝ)) :=
    fun j k ↦ Summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (mul_nonneg (hp_nn n) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
      (fun n ↦ by
        rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (hp_nn n); rw [sq]
        exact mul_le_mul (Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ j))
          (Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ k))
          (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _))
      (hs_sum 2)
  have hgrad_tsum : ∀ j : Fin d, (∑' n : Fin d →₀ ℕ, p n * (n j : ℝ)) = lam j := fun j ↦ by
    dsimp [p]; rw [← hτ_grad, MvPowerSeries.cumulantGrad_apply]
  have hhess_tsum : ∀ j k : Fin d,
      (∑' n : Fin d →₀ ℕ, p n * (n j : ℝ) * (n k : ℝ)) = H j k + lam j * lam k := fun j k ↦ by
    have hHjk : H j k = ∑' n : Fin d →₀ ℕ, p n * ((n j : ℝ) - lam j) * ((n k : ℝ) - lam k) := by
      simp only [H, p, MvPowerSeries.cumulantHessian_apply, hτ_grad]
    rw [hHjk]
    simp_rw [show ∀ n : Fin d →₀ ℕ, p n * ((n j : ℝ) - lam j) * ((n k : ℝ) - lam k) =
        p n * (n j : ℝ) * (n k : ℝ) - lam k * (p n * (n j : ℝ)) -
          lam j * (p n * (n k : ℝ)) + (lam j * lam k) * p n from fun n ↦ by ring]
    have h0 : Summable p := (hs_sum 0).congr fun n ↦ by simp
    rw [((h2_sum j k).sub ((h1_sum j).mul_left (lam k)) |>.sub
          ((h1_sum k).mul_left (lam j))).tsum_add (h0.mul_left (lam j * lam k)),
        ((h2_sum j k).sub ((h1_sum j).mul_left (lam k))).tsum_sub ((h1_sum k).mul_left (lam j)),
        (h2_sum j k).tsum_sub ((h1_sum j).mul_left (lam k)),
        tsum_mul_left, tsum_mul_left, tsum_mul_left, hgrad_tsum j, hgrad_tsum k, hp_sum1]
    ring
  let L₁ : (Fin d → ℂ) → ℂ := fun w ↦ ∑ j : Fin d, (lam j : ℂ) * w j
  let Q_H : (Fin d → ℂ) → ℂ := fun w ↦ ∑ j : Fin d, ∑ k : Fin d, (H j k : ℂ) * w j * w k
  let P₂ : (Fin d → ℂ) → ℂ := fun w ↦ (1 / 2 : ℂ) * (Q_H w + L₁ w ^ 2)
  have hL_sum : ∀ w, Summable (fun n : Fin d →₀ ℕ ↦ (p n : ℂ) * L n w) := fun w ↦
    Summable.of_norm_bounded ((hs_sum 1).mul_right ‖w‖) fun n ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp_nn n), pow_one, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hL_norm n w) (hp_nn n)
  have hL_tsum : ∀ w, (∑' n : Fin d →₀ ℕ, (p n : ℂ) * L n w) = L₁ w := fun w ↦ by
    have hf : ∀ j : Fin d, Summable (fun n : Fin d →₀ ℕ ↦ ((p n * (n j : ℝ) : ℝ) : ℂ) * w j) :=
      fun j ↦ (Complex.ofRealCLM.summable (h1_sum j)).mul_right (w j)
    have hsplit : ∀ n : Fin d →₀ ℕ,
        (p n : ℂ) * L n w = ∑ j : Fin d, ((p n * (n j : ℝ) : ℝ) : ℂ) * w j := fun n ↦ by
      simp only [L, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by push_cast; ring
    simp_rw [hsplit, Summable.tsum_finsetSum fun j _ ↦ hf j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [tsum_mul_right, ← Complex.ofReal_tsum, hgrad_tsum j]
  have hL2_sum : ∀ w, Summable (fun n : Fin d →₀ ℕ ↦ (p n : ℂ) * (L n w ^ 2 / 2)) := fun w ↦
    Summable.of_norm_bounded ((hs_sum 2).mul_right (‖w‖ ^ 2 / 2)) fun n ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp_nn n), norm_div, norm_pow,
        Complex.norm_ofNat]
      have hsq : ‖L n w‖ ^ 2 / 2 ≤ S_norm n ^ 2 * (‖w‖ ^ 2 / 2) := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) (hL_norm n w) 2; rw [mul_pow] at h1; linarith
      exact (mul_le_mul_of_nonneg_left hsq (hp_nn n)).trans_eq (by ring)
  have hL2_tsum : ∀ w, (∑' n : Fin d →₀ ℕ, (p n : ℂ) * (L n w ^ 2 / 2)) = P₂ w := fun w ↦ by
    let tm : Fin d → Fin d → (Fin d →₀ ℕ) → ℂ := fun j k n ↦
      (1 / 2 : ℂ) * (((p n * (n j : ℝ) * (n k : ℝ) : ℝ) : ℂ) * (w j * w k))
    have hfjk : ∀ j k : Fin d, Summable (tm j k) := fun j k ↦
      ((Complex.ofRealCLM.summable (h2_sum j k)).mul_right (w j * w k)).mul_left (1 / 2 : ℂ)
    have hexp_sq : ∀ n : Fin d →₀ ℕ,
        (p n : ℂ) * (L n w ^ 2 / 2) = ∑ j : Fin d, ∑ k : Fin d, tm j k n := fun n ↦ by
      simp only [tm, L, sq, Finset.sum_mul, Finset.mul_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by push_cast; ring
    have hinner : ∀ j : Fin d, (∑' n : Fin d →₀ ℕ, ∑ k : Fin d, tm j k n) =
        ∑ k : Fin d, (1 / 2 : ℂ) * ((H j k + lam j * lam k : ℝ) : ℂ) * (w j * w k) := fun j ↦ by
      rw [Summable.tsum_finsetSum fun k _ ↦ hfjk j k]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [tm, tsum_mul_left, tsum_mul_right, ← Complex.ofReal_tsum, hhess_tsum j k]; ring
    simp_rw [hexp_sq]
    rw [Summable.tsum_finsetSum fun j _ ↦ summable_sum fun k _ ↦ hfjk j k]
    simp_rw [hinner]; simp only [P₂, Q_H, L₁, sq]; rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by push_cast; ring
  let M_F : ℝ := ∑' n : Fin d →₀ ℕ, p n * S_norm n ^ 3 * Real.exp (δ_R * S_norm n)
  have hMF_nn : 0 ≤ M_F := tsum_nonneg fun n ↦ mul_nonneg (mul_nonneg (hp_nn n)
    (pow_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) 3)) (Real.exp_pos _).le
  have hF_tay : ∀ w : Fin d → ℂ, ‖w‖ ≤ δ_R → ‖F w - (1 + L₁ w + P₂ w)‖ ≤ M_F * ‖w‖ ^ 3 :=
    fun w hw ↦ by
      have hsum123 : Summable (fun n : Fin d →₀ ℕ ↦
          (p n : ℂ) + (p n : ℂ) * L n w + (p n : ℂ) * (L n w ^ 2 / 2)) :=
        (hp_c_sum.add (hL_sum w)).add (hL2_sum w)
      have hcomb : F w - (1 + L₁ w + P₂ w) = ∑' n : Fin d →₀ ℕ,
          (p n : ℂ) * (Complex.exp (L n w) - (1 + L n w + L n w ^ 2 / 2)) := by
        rw [hF_eq w]; nth_rw 1 [← hp_c_tsum]
        rw [← hL_tsum w, ← hL2_tsum w, ← hp_c_sum.tsum_add (hL_sum w),
          ← (hp_c_sum.add (hL_sum w)).tsum_add (hL2_sum w), ← (hF_sum w hw).tsum_sub hsum123]
        exact tsum_congr fun n ↦ by ring
      rw [hcomb]
      refine (norm_tsum_le_of_nonneg_le ((hs_exp_sum 3).mul_right (‖w‖ ^ 3)) fun n ↦ ?_).trans_eq
        tsum_mul_right
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp_nn n)]
      have hexp3 : ‖Complex.exp (L n w) - (1 + L n w + L n w ^ 2 / 2)‖ ≤
          ‖L n w‖ ^ 3 * Real.exp ‖L n w‖ := by
        simpa [Finset.sum_range_succ, Nat.factorial, pow_zero, pow_one, div_one,
          Nat.cast_ofNat, add_assoc] using Complex.norm_exp_sub_sum_le_norm_mul_exp (L n w) 3
      have hL3 : ‖L n w‖ ^ 3 ≤ S_norm n ^ 3 * ‖w‖ ^ 3 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hL_norm n w) 3
      exact (mul_le_mul_of_nonneg_left (hexp3.trans (mul_le_mul hL3 (hL_exp_le w hw n)
        (Real.exp_pos _).le (by positivity))) (hp_nn n)).trans_eq (by ring)
  let δ₁ : ℝ := min δ_R (min 1 (1 / (2 * (M₁ + 1))))
  let C₁ : ℝ := ∑ j : Fin d, |lam j|; let C₂ : ℝ := ∑ j : Fin d, ∑ k : Fin d, |H j k|
  let C_P : ℝ := (1 / 2 : ℝ) * (C₂ + C₁ ^ 2)
  let M₃ : ℝ := 2 * M₁ ^ 3 + M_F + C₁ * (C_P + M_F) + (1 / 2 : ℝ) * (C_P + M_F) ^ 2
  refine ⟨δ₁, lt_min hδR_pos (lt_min zero_lt_one (by positivity)), M₃, by positivity, fun w hw ↦ ?_⟩
  have hw_δR : ‖w‖ ≤ δ_R := hw.le.trans (min_le_left _ _)
  have hw_1 : ‖w‖ ≤ 1 := hw.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hw_M₁ : M₁ * ‖w‖ ≤ 1 / 2 := by
    have h1 : ‖w‖ ≤ 1 / (2 * (M₁ + 1)) := hw.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    calc M₁ * ‖w‖ ≤ (M₁ + 1) * (1 / (2 * (M₁ + 1))) :=
          mul_le_mul (by linarith) h1 (norm_nonneg _) (by positivity)
      _ = 1 / 2 := by field_simp [show M₁ + 1 ≠ 0 by positivity]
  have hu_le : ‖F w - 1‖ ≤ 1 / 2 := (hF_sub1 w hw_δR).trans hw_M₁
  have hF_ne : F w ≠ 0 := fun h0 ↦ by rw [h0, zero_sub, norm_neg, norm_one] at hu_le; linarith
  refine ⟨fun h0 ↦ hF_ne (by dsimp [F]; rw [show (fun j ↦ (ζ j : ℂ) * Complex.exp (w j)) =
    _ from rfl, h0, zero_div]), ?_⟩
  have hlog := norm_log_one_add_sub_le hu_le; rw [add_sub_cancel] at hlog
  have hL₁_le : ‖L₁ w‖ ≤ C₁ * ‖w‖ := (norm_sum_le _ _).trans <| by
    dsimp only [C₁]; rw [Finset.sum_mul]; refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm w j) (abs_nonneg _)
  have hQH_le : ‖Q_H w‖ ≤ C₂ * ‖w‖ ^ 2 := (norm_sum_le _ _).trans <|
    (Finset.sum_le_sum fun j _ ↦ norm_sum_le _ _).trans <| by
      dsimp only [C₂]; simp_rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, sq, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (norm_le_pi_norm w j) (norm_le_pi_norm w k)
        (norm_nonneg _) (norm_nonneg _)) (abs_nonneg _)
  have hP₂_le : ‖P₂ w‖ ≤ C_P * ‖w‖ ^ 2 := by
    have hL₁_sq : ‖L₁ w ^ 2‖ ≤ (C₁ * ‖w‖) ^ 2 := by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hL₁_le 2
    calc ‖P₂ w‖ = (1 / 2 : ℝ) * ‖Q_H w + L₁ w ^ 2‖ := by
          dsimp only [P₂]; rw [norm_mul, Complex.norm_div, norm_one, Complex.norm_ofNat]
      _ ≤ (1 / 2 : ℝ) * (C₂ * ‖w‖ ^ 2 + (C₁ * ‖w‖) ^ 2) := by
          gcongr; exact (norm_add_le _ _).trans (add_le_add hQH_le hL₁_sq)
      _ = C_P * ‖w‖ ^ 2 := by dsimp [C_P]; ring
  set u := F w - 1; set R₃ := F w - (1 + L₁ w + P₂ w)
  have hpow3 : ‖w‖ ^ 3 ≤ ‖w‖ ^ 2 := by
    rw [pow_succ]; exact mul_le_of_le_one_right (sq_nonneg _) hw_1
  have hPR_le : ‖P₂ w + R₃‖ ≤ (C_P + M_F) * ‖w‖ ^ 2 := (norm_add_le _ _).trans
    ((add_le_add hP₂_le ((hF_tay w hw_δR).trans
      (mul_le_mul_of_nonneg_left hpow3 hMF_nn))).trans_eq (by ring))
  have hpow4 : ‖w‖ ^ 4 ≤ ‖w‖ ^ 3 := by
    rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) 3) hw_1
  have h1 : ‖L₁ w * (P₂ w + R₃)‖ ≤ C₁ * (C_P + M_F) * ‖w‖ ^ 3 := by
    rw [norm_mul]
    exact (mul_le_mul hL₁_le hPR_le (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have h2 : ‖(1 / 2 : ℂ) * (P₂ w + R₃) ^ 2‖ ≤ (1 / 2 : ℝ) * (C_P + M_F) ^ 2 * ‖w‖ ^ 3 := by
    rw [norm_mul, Complex.norm_div, norm_one, Complex.norm_ofNat, norm_pow]
    calc (1 / 2 : ℝ) * ‖P₂ w + R₃‖ ^ 2
        ≤ (1 / 2 : ℝ) * ((C_P + M_F) * ‖w‖ ^ 2) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hPR_le 2) (by positivity)
      _ = (1 / 2 : ℝ) * (C_P + M_F) ^ 2 * ‖w‖ ^ 4 := by ring
      _ ≤ (1 / 2 : ℝ) * (C_P + M_F) ^ 2 * ‖w‖ ^ 3 := by gcongr
  have halg : u - u ^ 2 / 2 - (L₁ w + (1 / 2 : ℂ) * Q_H w) =
      R₃ - (L₁ w * (P₂ w + R₃) + (1 / 2 : ℂ) * (P₂ w + R₃) ^ 2) := by
    simp only [u, R₃, P₂]; ring
  have hdiff_le : ‖u - u ^ 2 / 2 - (L₁ w + (1 / 2 : ℂ) * Q_H w)‖ ≤
      (M_F + C₁ * (C_P + M_F) + (1 / 2 : ℝ) * (C_P + M_F) ^ 2) * ‖w‖ ^ 3 := by
    rw [halg]; exact ((norm_sub_le _ _).trans (add_le_add (hF_tay w hw_δR)
      ((norm_add_le _ _).trans (add_le_add h1 h2)))).trans_eq (by ring)
  have hu3 : 2 * ‖u‖ ^ 3 ≤ 2 * M₁ ^ 3 * ‖w‖ ^ 3 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg u) (hF_sub1 w hw_δR) 3)
      (by positivity)).trans_eq (by ring)
  change ‖Complex.log (F w) - (L₁ w + (1 / 2 : ℂ) * Q_H w)‖ ≤ M₃ * ‖w‖ ^ 3
  rw [show Complex.log (F w) - (L₁ w + (1 / 2 : ℂ) * Q_H w) =
    (Complex.log (F w) - (u - u ^ 2 / 2)) + (u - u ^ 2 / 2 - (L₁ w + (1 / 2 : ℂ) * Q_H w))
    by ring]
  exact (norm_add_le _ _).trans ((add_le_add (hlog.trans hu3) hdiff_le).trans_eq
    (by dsimp [M₃]; ring))

/-! ### 3. Shrinking-Polydisc Contour Asymptotics (Local and Tail Bounds) -/

/-- Shrinking-polydisc contour estimate `sqrt_pow_eq` for Appendix A.3. -/
lemma sqrt_pow_eq {x : ℝ} (hx : 0 ≤ x) (k : ℕ) : Real.sqrt (x ^ k) = Real.sqrt x ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg hx k), ih]

/-- Shrinking-polydisc contour estimate `shrinkingRadius_props` for Appendix A.3. -/
lemma shrinkingRadius_props {d : ℕ} {τ : Fin d → ℝ}
    (hζ_le : ∀ j : Fin d, Real.exp (τ j) ≤ 1) {y : ℝ} (hy_pos : 0 < y) :
    let ζ := Real.expVec τ; let C := MvPowerSeries.criticalSet τ
    let r : Fin d → ℝ := fun j ↦ if j ∈ C then Real.exp (-y) else ζ j
    (∀ j, 0 < r j) ∧ (∀ j, r j < 1) ∧ (∀ j, r j ≤ ζ j) := by
  intro ζ C r; refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩ <;> by_cases hj : j ∈ C <;>
    simp only [r, hj, ↓reduceIte, ζ, Real.expVec_apply]
  · exact Real.exp_pos _
  · exact Real.exp_pos _
  · rw [Real.exp_lt_one_iff]; linarith
  · exact lt_of_le_of_ne (hζ_le j) fun h ↦ hj (mem_criticalSet_iff.mpr h)
  · rw [mem_criticalSet_iff.mp hj, Real.exp_le_one_iff]; linarith
  · exact le_rfl

/-- Shrinking-polydisc contour estimate `kappa_uniform_bound` for Appendix A.3. -/
lemma kappa_uniform_bound {d : ℕ} (hd : 1 ≤ d) {lam : Fin d → ℝ} {δ : ℝ}
    {κ : ℕ → Fin d →₀ ℕ} (hκ : ∀ j : Fin d,
      (fun n : ℕ ↦ (κ n j : ℝ) - lam j * (n : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ δ)) :
    ∃ C_κ ≥ (0 : ℝ), ∃ N_κ : ℕ, 1 ≤ N_κ ∧ ∀ n : ℕ, N_κ ≤ n → ∀ j : Fin d,
      |(κ n j : ℝ) - lam j * (n : ℝ)| ≤ C_κ * (n : ℝ) ^ δ := by
  have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hd)
  have hκ_j : ∀ j : Fin d, ∃ Cj ≥ (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      |(κ n j : ℝ) - lam j * (n : ℝ)| ≤ Cj * (n : ℝ) ^ δ := fun j ↦ by
    obtain ⟨Cj, hCj⟩ := (hκ j).bound
    refine ⟨max Cj 0, le_max_right _ _, ?_⟩
    filter_upwards [hCj, eventually_ge_atTop 1] with n hn _
    have hn_pos : (0 : ℝ) ≤ (n : ℝ) ^ δ := Real.rpow_nonneg (Nat.cast_nonneg n) δ
    rw [Real.norm_eq_abs, Real.norm_of_nonneg hn_pos] at hn
    exact hn.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hn_pos)
  choose Cj hCj_nn hCj_ev using hκ_j
  let C_κ : ℝ := Finset.univ.sup' hne Cj
  have h_all : ∀ᶠ n : ℕ in atTop, ∀ j : Fin d,
      |(κ n j : ℝ) - lam j * (n : ℝ)| ≤ C_κ * (n : ℝ) ^ δ :=
    eventually_all.mpr fun j ↦ (hCj_ev j).mono fun n hn ↦ hn.trans
      (mul_le_mul_of_nonneg_right (Finset.le_sup' Cj (Finset.mem_univ j))
        (Real.rpow_nonneg (Nat.cast_nonneg n) δ))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp h_all; obtain ⟨j₀, hj₀⟩ := hne
  exact ⟨C_κ, (hCj_nn j₀).trans (Finset.le_sup' Cj hj₀), max N₀ 1, le_max_right _ _,
    fun n hn j ↦ hN₀ n ((le_max_left _ _).trans hn) j⟩

/-- Shrinking-polydisc contour estimate `continuous_torusPoint` for Appendix A.3. -/
lemma continuous_torusPoint {d : ℕ} (r : Fin d → ℝ) :
    Continuous (fun θ : Fin d → ℝ ↦ Complex.torusPoint r θ) := by
  refine continuous_pi fun j ↦ ?_; simp_rw [Complex.torusPoint_apply]
  exact continuous_const.mul (Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply j))))

/-- Shrinking-polydisc contour estimate `continuous_evalComplex_torusPoint` for Appendix A.3. -/
lemma continuous_evalComplex_torusPoint {d : ℕ} {A : MvPowerSeries (Fin d) ℝ}
    {ζ r : Fin d → ℝ} (hζ : ∀ j, 0 ≤ ζ j) (hA : A.OnClosedPolydisc ζ)
    (hr : ∀ j, 0 ≤ r j ∧ r j ≤ ζ j) :
    Continuous (fun θ : Fin d → ℝ ↦ A.evalComplex (Complex.torusPoint r θ)) := by
  refine (continuousOn_evalComplex_closedPolydisc hζ hA).comp_continuous (continuous_torusPoint r)
    fun θ ↦ Complex.mem_closedPolydisc_iff.mpr fun j ↦ ?_
  rw [Complex.norm_torusPoint_apply_of_nonneg (fun k ↦ (hr k).1)]; exact (hr j).2

/-- Shrinking-polydisc contour estimate `integral_smul_eq` for Appendix A.3. -/
lemma integral_smul_eq {d : ℕ} {y : ℝ} (hy : y ≠ 0) {s : Set (Fin d → ℝ)}
    (hs : MeasurableSet s) (g : (Fin d → ℝ) → ℂ) :
    ∫ x in (fun v : Fin d → ℝ ↦ y • v) '' s, g x =
      ((|y| ^ d : ℝ) : ℂ) * ∫ v in s, g (y • v) := by
  let A : Matrix (Fin d) (Fin d) ℝ := y • (1 : Matrix (Fin d) (Fin d) ℝ)
  let L : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) := (Matrix.toLin' A).toContinuousLinearMap
  have hL_eq : ∀ v : Fin d → ℝ, L v = y • v := fun v ↦ by simp [L, A]
  have hinj : Set.InjOn L s := fun x _ z _ hxz ↦ by
    rw [hL_eq, hL_eq] at hxz; exact smul_right_injective (Fin d → ℝ) hy hxz
  have hdet : L.det = y ^ d := by
    rw [show L.det = A.det from LinearMap.det_toLin' A]; simp [A, Matrix.det_one]
  rw [show (fun v : Fin d → ℝ ↦ y • v) '' s = L '' s from by ext x; simp [hL_eq],
    integral_image_eq_integral_abs_det_fderiv_smul volume hs
      (fun _ _ ↦ L.hasFDerivAt.hasFDerivWithinAt) hinj g, hdet, abs_pow]
  simp_rw [hL_eq, Complex.real_smul]; exact integral_const_mul _ _

/-- Shrinking-polydisc contour estimate `shrinking_inv_prod_one_sub_le` for Appendix A.3. -/
lemma shrinking_inv_prod_one_sub_le {d : ℕ} {τ : Fin d → ℝ}
    (hζ_le : ∀ j : Fin d, Real.exp (τ j) ≤ 1) {y : ℝ} (hy_pos : 0 < y) (hy_le1 : y ≤ 1)
    (θ : Fin d → ℝ) :
    let ζ := Real.expVec τ; let S := MvPowerSeries.subcriticalSet τ
    let C := MvPowerSeries.criticalSet τ
    let r : Fin d → ℝ := fun j ↦ if j ∈ C then Real.exp (-y) else ζ j
    ‖(∏ j : Fin d, (1 - Complex.torusPoint r θ j))⁻¹‖ ≤
      ((∏ j ∈ S, (1 - ζ j)⁻¹) * ((1 - Real.exp (-1))⁻¹) ^ C.card) * y⁻¹ ^ C.card := by
  intro ζ S C r; let z := Complex.torusPoint r θ
  have hSC_disj : Disjoint S C := disjoint_subcriticalSet_criticalSet τ
  have hSC_univ : S ∪ C = Finset.univ :=
    subcriticalSet_union_criticalSet_eq_univ fun j ↦ Real.exp_le_one_iff.mp (hζ_le j)
  have hS_lt : ∀ j ∈ S, ζ j < 1 := fun j hj ↦ by
    dsimp only [ζ]; rw [Real.expVec_apply]; exact mem_subcriticalSet_iff.mp hj
  obtain ⟨hr_pos, -, -⟩ := shrinkingRadius_props hζ_le hy_pos
  have hprod_split : (∏ j : Fin d, (1 - z j)) = (∏ j ∈ S, (1 - z j)) * (∏ j ∈ C, (1 - z j)) := by
    rw [← Finset.prod_union hSC_disj, hSC_univ]
  change ‖(∏ j : Fin d, (1 - z j))⁻¹‖ ≤ _
  rw [hprod_split, mul_inv, ← Finset.prod_inv_distrib, ← Finset.prod_inv_distrib,
    norm_mul, norm_prod, norm_prod]
  have hS_bd : (∏ j ∈ S, ‖(1 - z j)⁻¹‖) ≤ ∏ j ∈ S, (1 - ζ j)⁻¹ :=
    Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j hj ↦ by
      have hnz : ‖z j‖ = ζ j := by
        rw [Complex.norm_torusPoint_apply_of_nonneg (fun k ↦ (hr_pos k).le)]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.disjoint_left.mp hSC_disj hj)
      have htri := norm_sub_norm_le (1 : ℂ) (z j); rw [norm_one, hnz] at htri
      rw [norm_inv]; exact inv_anti₀ (sub_pos.mpr (hS_lt j hj)) htri
  have hC_bd : (∏ j ∈ C, ‖(1 - z j)⁻¹‖) ≤ ((1 - Real.exp (-1))⁻¹) ^ C.card * y⁻¹ ^ C.card := by
    have hterm : ∀ j ∈ C, ‖(1 - z j)⁻¹‖ ≤ (1 - Real.exp (-1))⁻¹ * y⁻¹ := fun j hj ↦ by
      have hnz : ‖z j‖ = Real.exp (-y) := by
        rw [Complex.norm_torusPoint_apply_of_nonneg (fun k ↦ (hr_pos k).le)]
        exact ite_eq_left_iff.mpr fun h ↦ absurd hj h
      have htri := norm_sub_norm_le (1 : ℂ) (z j); rw [norm_one, hnz] at htri
      have hc_pos : 0 < (1 - Real.exp (-1)) * y :=
        mul_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))) hy_pos
      rw [norm_inv]
      exact (inv_anti₀ hc_pos ((one_sub_exp_neg_ge hy_pos.le hy_le1).trans htri)).trans_eq
        (by rw [mul_inv, mul_comm])
    exact (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) hterm).trans_eq
      (by rw [Finset.prod_const, mul_pow])
  exact (mul_le_mul hS_bd hC_bd (by positivity) (Finset.prod_nonneg fun j hj ↦
    inv_nonneg.mpr (sub_nonneg.mpr (hS_lt j hj).le))).trans_eq (by ring)

/-- Shrinking-polydisc contour estimate `shrinking_y_div_prod_one_sub_le` for Appendix A.3. -/
lemma shrinking_y_div_prod_one_sub_le {d : ℕ} {τ : Fin d → ℝ}
    (hζ_le : ∀ j : Fin d, Real.exp (τ j) ≤ 1) {y : ℝ} (hy_pos : 0 < y) (hy_le1 : y ≤ 1)
    (θ : Fin d → ℝ) :
    let ζ := Real.expVec τ; let S := MvPowerSeries.subcriticalSet τ
    let C := MvPowerSeries.criticalSet τ
    let r : Fin d → ℝ := fun j ↦ if j ∈ C then Real.exp (-y) else ζ j
    ‖(y : ℂ) ^ C.card / ∏ j : Fin d, (1 - Complex.torusPoint r θ j)‖ ≤
      (∏ j ∈ S, (1 - ζ j)⁻¹) * ((1 - Real.exp (-1))⁻¹) ^ C.card := by
  intro ζ S C r
  rw [div_eq_mul_inv, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hy_pos.le]
  calc y ^ C.card * ‖(∏ j : Fin d, (1 - Complex.torusPoint r θ j))⁻¹‖
      ≤ y ^ C.card * (((∏ j ∈ S, (1 - ζ j)⁻¹) * ((1 - Real.exp (-1))⁻¹) ^ C.card) *
          y⁻¹ ^ C.card) :=
        mul_le_mul_of_nonneg_left (shrinking_inv_prod_one_sub_le hζ_le hy_pos hy_le1 θ)
          (by positivity)
    _ = ((∏ j ∈ S, (1 - ζ j)⁻¹) * ((1 - Real.exp (-1))⁻¹) ^ C.card) *
          (y ^ C.card * y⁻¹ ^ C.card) := by ring
    _ = _ := by rw [← mul_pow, mul_inv_cancel₀ hy_pos.ne', one_pow, mul_one]

/-- Shrinking-polydisc contour estimate `shrinking_torusPoint_eq_exp` for Appendix A.3. -/
lemma shrinking_torusPoint_eq_exp {d : ℕ} (τ : Fin d → ℝ) (y : ℝ) (s : Fin d → ℝ) :
    let ζ := Real.expVec τ; let C := MvPowerSeries.criticalSet τ
    let r : Fin d → ℝ := fun j ↦ if j ∈ C then Real.exp (-y) else ζ j
    ∀ j : Fin d, Complex.torusPoint r (y • s) j =
      (ζ j : ℂ) * Complex.exp (Complex.I * (y : ℂ) * Complex.poleShift C s j) := by
  intro ζ C r j
  simp only [Complex.torusPoint_apply, Pi.smul_apply, smul_eq_mul, Complex.poleShift_apply, r]
  by_cases hj : j ∈ C
  · have hζj : ζ j = 1 := (Real.expVec_apply τ j).trans (mem_criticalSet_iff.mp hj)
    split_ifs
    rw [hζj, Complex.ofReal_one, one_mul, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring_nf; rw [Complex.I_sq]; ring
  · split_ifs; simp [Complex.ofReal_mul, mul_assoc]

/-- Shrinking-polydisc contour estimate `shrinking_w_norm_le` for Appendix A.3. -/
lemma shrinking_w_norm_le {d : ℕ} (C : Finset (Fin d)) {y : ℝ} (hy : 0 ≤ y)
    (s : Fin d → ℝ) :
    let w : Fin d → ℂ := fun j ↦ Complex.I * (y : ℂ) * Complex.poleShift C s j
    (∀ j : Fin d, ‖w j‖ ≤ y * (|s j| + 1)) ∧ ‖w‖ ≤ y * (‖s‖ + 1) := by
  intro w
  have hc : ∀ j : Fin d, ‖w j‖ ≤ y * (|s j| + 1) := fun j ↦ by
    simp only [w, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hy]
    refine mul_le_mul_of_nonneg_left ?_ hy
    simp only [Complex.poleShift_apply]; split_ifs
    · exact (norm_add_le _ _).trans (by simp)
    · simp
  exact ⟨hc, (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j ↦ (hc j).trans
    (mul_le_mul_of_nonneg_left (add_le_add (by simpa [Real.norm_eq_abs] using norm_le_pi_norm s j)
      le_rfl) hy)⟩

/-- Shrinking-polydisc contour estimate `quadForm_poleShift_re` for Appendix A.3. -/
lemma quadForm_poleShift_re {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (C : Finset (Fin d))
    (s : Fin d → ℝ) :
    (-(1 / 2 : ℂ) * ∑ j : Fin d, ∑ k : Fin d,
        (H j k : ℂ) * Complex.poleShift C s j * Complex.poleShift C s k).re =
      (1 / 2 : ℝ) * dotProduct (fun j ↦ if j ∈ C then 1 else 0)
          (H.mulVec (fun j ↦ if j ∈ C then 1 else 0)) -
        (1 / 2 : ℝ) * dotProduct s (H.mulVec s) := by
  let ind : Fin d → ℝ := fun j ↦ if j ∈ C then 1 else 0
  have hps : ∀ j : Fin d, Complex.poleShift C s j = (s j : ℂ) + Complex.I * (ind j : ℂ) :=
    fun j ↦ by simp [Complex.poleShift_apply, ind]; split_ifs <;> simp
  have hterm_re : ∀ j k : Fin d,
      ((H j k : ℂ) * Complex.poleShift C s j * Complex.poleShift C s k).re =
        H j k * s j * s k - H j k * ind j * ind k := fun j k ↦ by
    rw [hps j, hps k]; simp [Complex.mul_re]
  rw [show (-(1 / 2 : ℂ) * ∑ j : Fin d, ∑ k : Fin d,
        (H j k : ℂ) * Complex.poleShift C s j * Complex.poleShift C s k) =
      ((-1 / 2 : ℝ) : ℂ) * ∑ j : Fin d, ∑ k : Fin d,
        (H j k : ℂ) * Complex.poleShift C s j * Complex.poleShift C s k by push_cast; ring,
    Complex.re_ofReal_mul, Complex.re_sum]
  simp_rw [Complex.re_sum, hterm_re]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by dsimp [ind]; ring

/-- Shrinking-polydisc contour estimate `shrinking_pow_mul_prod_eq` for Appendix A.3. -/
lemma shrinking_pow_mul_prod_eq {d : ℕ} {B : MvPowerSeries (Fin d) ℝ}
    {lam τ : Fin d → ℝ} {C : Finset (Fin d)} {H : Matrix (Fin d) (Fin d) ℝ}
    {n : ℕ} {y : ℝ} (hy_sq : (n : ℝ) * y ^ 2 = 1) {s : Fin d → ℝ} {z w : Fin d → ℂ}
    (k : Fin d →₀ ℕ) (hw : ∀ j, w j = Complex.I * (y : ℂ) * Complex.poleShift C s j)
    (hz_exp : ∀ j, z j = (Real.expVec τ j : ℂ) * Complex.exp (w j))
    (hBz_ne : B.evalComplex z ≠ 0) (hZ_ne : (B.evalReal (Real.expVec τ) : ℂ) ≠ 0) :
    (B.evalComplex z / (B.evalReal (Real.expVec τ) : ℂ)) ^ n *
        ∏ j : Fin d, ((Real.expVec τ j : ℂ) / z j) ^ (k j) =
      Complex.exp ((-(1 / 2 : ℂ) * ∑ j : Fin d, ∑ j' : Fin d,
          (H j j' : ℂ) * Complex.poleShift C s j * Complex.poleShift C s j') -
        (∑ j : Fin d, (((k j : ℝ) - lam j * (n : ℝ) : ℝ) : ℂ) * w j) +
        (n : ℂ) * (Complex.log (B.evalComplex z / (B.evalReal (Real.expVec τ) : ℂ)) -
          ((∑ j : Fin d, (lam j : ℂ) * w j) +
            (1 / 2 : ℂ) * ∑ j : Fin d, ∑ j' : Fin d, (H j j' : ℂ) * w j * w j'))) := by
  nth_rw 1 [← Complex.exp_log (div_ne_zero hBz_ne hZ_ne)]; rw [← Complex.exp_nat_mul]
  have hκ_exp : (∏ j : Fin d, ((Real.expVec τ j : ℂ) / z j) ^ (k j)) =
      Complex.exp (-∑ j : Fin d, (k j : ℂ) * w j) := by
    have hterm : ∀ j : Fin d, ((Real.expVec τ j : ℂ) / z j) ^ (k j) =
        Complex.exp (-(k j : ℂ) * w j) := fun j ↦ by
      have hζ_cne : (Real.expVec τ j : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.expVec_pos τ j).ne'
      rw [hz_exp j, div_mul_cancel_left₀ hζ_cne, ← Complex.exp_neg, ← Complex.exp_nat_mul]
      congr 1; ring
    simp_rw [hterm, ← Complex.exp_sum, neg_mul, Finset.sum_neg_distrib]
  rw [hκ_exp, ← Complex.exp_add]; congr 1
  have hny2 : (n : ℂ) * (y : ℂ) ^ 2 = 1 := by exact_mod_cast hy_sq
  have hterm_w : ∀ j j' : Fin d, (H j j' : ℂ) * w j * w j' =
      -((y : ℂ) ^ 2) * ((H j j' : ℂ) * Complex.poleShift C s j * Complex.poleShift C s j') :=
    fun j j' ↦ by rw [hw j, hw j']; ring_nf; rw [Complex.I_sq]; ring
  have hquad_w : (1 / 2 : ℂ) * (n : ℂ) * ∑ j : Fin d, ∑ j' : Fin d, (H j j' : ℂ) * w j * w j' =
      -(1 / 2 : ℂ) * ∑ j : Fin d, ∑ j' : Fin d,
        (H j j' : ℂ) * Complex.poleShift C s j * Complex.poleShift C s j' := by
    simp_rw [hterm_w, ← Finset.mul_sum]
    rw [show (1 / 2 : ℂ) * (n : ℂ) * (-((y : ℂ) ^ 2) * ∑ j, ∑ j',
          (H j j' : ℂ) * Complex.poleShift C s j * Complex.poleShift C s j') =
        -(1 / 2 : ℂ) * ((n : ℂ) * (y : ℂ) ^ 2) * ∑ j, ∑ j',
          (H j j' : ℂ) * Complex.poleShift C s j * Complex.poleShift C s j' by ring,
      hny2, mul_one]
  have hlam_sum : (n : ℂ) * ∑ j : Fin d, (lam j : ℂ) * w j =
      ∑ j : Fin d, (n : ℂ) * ((lam j : ℂ) * w j) :=
    Finset.mul_sum Finset.univ (fun j ↦ (lam j : ℂ) * w j) (n : ℂ)
  rw [mul_sub, mul_add, hlam_sum]
  have hlin : (∑ j : Fin d, (n : ℂ) * ((lam j : ℂ) * w j)) - ∑ j : Fin d, (k j : ℂ) * w j =
      -∑ j : Fin d, (((k j : ℝ) - lam j * (n : ℝ) : ℝ) : ℂ) * w j := by
    simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_natCast,
      ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  linear_combination hquad_w + hlin

/-- Shrinking-polydisc contour estimate `shrinking_lin_err_norm_le` for Appendix A.3. -/
lemma shrinking_lin_err_norm_le {d : ℕ} {lam : Fin d → ℝ} {C : Finset (Fin d)}
    {δ C_κ : ℝ} (hCκ_nn : 0 ≤ C_κ) {n : ℕ} (hn_pos : (0 : ℝ) < (n : ℝ)) {y : ℝ}
    (hy_eq : y = (Real.sqrt (n : ℝ))⁻¹) (s : Fin d → ℝ) (k : Fin d →₀ ℕ)
    (hk_bd : ∀ j : Fin d, |(k j : ℝ) - lam j * (n : ℝ)| ≤ C_κ * (n : ℝ) ^ δ) :
    let w : Fin d → ℂ := fun j ↦ Complex.I * (y : ℂ) * Complex.poleShift C s j
    ‖∑ j : Fin d, (((k j : ℝ) - lam j * (n : ℝ) : ℝ) : ℂ) * w j‖ ≤
      C_κ * (n : ℝ) ^ (δ - 1 / 2) * ∑ j : Fin d, (|s j| + 1) := by
  intro w
  have hw_c := (shrinking_w_norm_le C (hy_eq ▸ inv_nonneg.mpr (Real.sqrt_nonneg _)) s).1
  have hnr : (n : ℝ) ^ δ * y = (n : ℝ) ^ (δ - 1 / 2) := by
    rw [hy_eq, Real.sqrt_eq_rpow, ← Real.rpow_neg hn_pos.le, ← Real.rpow_add hn_pos, sub_eq_add_neg]
  calc ‖∑ j : Fin d, (((k j : ℝ) - lam j * (n : ℝ) : ℝ) : ℂ) * w j‖
      ≤ ∑ j : Fin d, ‖(((k j : ℝ) - lam j * (n : ℝ) : ℝ) : ℂ) * w j‖ := norm_sum_le _ _
    _ ≤ ∑ j : Fin d, (C_κ * (n : ℝ) ^ δ) * (y * (|s j| + 1)) := Finset.sum_le_sum fun j _ ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (hk_bd j) (hw_c j) (norm_nonneg _)
          (mul_nonneg hCκ_nn (Real.rpow_nonneg hn_pos.le δ))
    _ = C_κ * (n : ℝ) ^ (δ - 1 / 2) * ∑ j : Fin d, (|s j| + 1) := by
        rw [← hnr, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Shrinking-polydisc contour estimate `exists_tail_norm_bound` for Appendix A.3. -/
lemma exists_tail_norm_bound {d : ℕ} (hd : 1 ≤ d)
    {B : MvPowerSeries (Fin d) ℝ} [B.HasNonnegCoeffs]
    (hrank : B.HasFullRank) (haper : B.IsAperiodic)
    {τ : Fin d → ℝ} (hτ_mem : τ ∈ B.logConvDomain) {η : ℝ} (hη_pos : 0 < η) (hη_lt : η < Real.pi) :
    ∃ ρ₁ ∈ Set.Ico (0 : ℝ) 1, ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      ∀ θ ∈ (Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (-Real.pi) Real.pi) \
            (Set.pi Set.univ fun _ : Fin d ↦ Set.Ioo (-η) η),
        let C := MvPowerSeries.criticalSet τ; let y : ℝ := (Real.sqrt (n : ℝ))⁻¹
        let r : Fin d → ℝ := fun j ↦ if j ∈ C then Real.exp (-y) else Real.expVec τ j
        ‖B.evalComplex (Complex.torusPoint r θ)‖ ≤ ρ₁ * B.evalReal (Real.expVec τ) := by
  let ζ := Real.expVec τ; let C := MvPowerSeries.criticalSet τ
  have hB : B ≠ 0 := ne_zero_of_hasFullRank hd hrank
  have hζ_pos : ∀ j, 0 < ζ j := Real.expVec_pos τ
  have hζ_conv : B.OnClosedPolydisc ζ := (mem_logConvDomain_iff.mp hτ_mem).onClosedPolydisc
  have hZ_pos : 0 < B.evalReal ζ := evalReal_expVec_pos_of_ne_zero hB hζ_conv
  let T_cube : Set (Fin d → ℝ) := Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (-Real.pi) Real.pi
  let Q_open : Set (Fin d → ℝ) := Set.pi Set.univ fun _ : Fin d ↦ Set.Ioo (-η) η
  let T_η : Set (Fin d → ℝ) := T_cube \ Q_open
  have hT_compact : IsCompact T_η := (isCompact_univ_pi fun _ ↦ isCompact_Icc).diff
    (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo)
  have hT_ne : T_η.Nonempty := ⟨fun _ ↦ Real.pi, fun _ _ ↦ ⟨by linarith [Real.pi_pos], le_rfl⟩,
    fun hQ ↦ (hη_lt.not_ge (hQ ⟨0, hd⟩ (Set.mem_univ _)).2.le).elim⟩
  have hcont_ζ : Continuous (fun θ : Fin d → ℝ ↦ ‖B.evalComplex (Complex.torusPoint ζ θ)‖) :=
    (continuous_evalComplex_torusPoint (fun j ↦ (hζ_pos j).le) hζ_conv
      fun j ↦ ⟨(hζ_pos j).le, le_rfl⟩).norm
  obtain ⟨θmax, hθmax_mem, hθmax_isMax⟩ := hT_compact.exists_isMaxOn hT_ne hcont_ζ.continuousOn
  have htorus_ne : Complex.torusPoint ζ θmax ≠ fun j ↦ (ζ j : ℂ) := by
    intro hEq
    have hnotQ : ¬ ∀ j : Fin d, θmax j ∈ Set.Ioo (-η) η := fun hQ ↦ hθmax_mem.2 fun j _ ↦ hQ j
    push Not at hnotQ; obtain ⟨j₀, hj₀⟩ := hnotQ
    have hcoord := congr_fun hEq j₀; simp only [Complex.torusPoint_apply] at hcoord
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp (mul_left_cancel₀
      (Complex.ofReal_ne_zero.mpr (hζ_pos j₀).ne') (hcoord.trans (mul_one _).symm))
    have hθ_eq : θmax j₀ = (m : ℝ) * (2 * Real.pi) := by
      simpa [Complex.mul_im] using congr_arg Complex.im hm
    by_cases hm0 : m = 0
    · subst hm0; simp only [Int.cast_zero, zero_mul] at hθ_eq
      exact absurd ⟨by linarith, by linarith⟩ hj₀
    · have hm_abs : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
      have hθ_gt : Real.pi < |θmax j₀| := by
        rw [hθ_eq, abs_mul, abs_of_pos (mul_pos zero_lt_two Real.pi_pos)]; nlinarith [Real.pi_pos]
      linarith [abs_le.mpr (hθmax_mem.1 j₀ (Set.mem_univ j₀))]
  have hlt_max : ‖B.evalComplex (Complex.torusPoint ζ θmax)‖ < B.evalReal ζ := by
    have hmem : Complex.torusPoint ζ θmax ∈ Complex.closedPolydisc ζ :=
      Complex.polydiscTorus_subset_closedPolydisc ζ
        (Complex.torusPoint_mem_polydiscTorus (fun j ↦ (hζ_pos j).le) θmax)
    refine lt_of_le_of_ne (norm_evalComplex_le_of_mem_closedPolydisc (fun j ↦ (hζ_pos j).le)
      hζ_conv hmem) fun hEq ↦ htorus_ne ?_
    exact (eq_of_norm_evalComplex_eq_of_hasFullRank_of_isAperiodic hrank haper hζ_pos hζ_conv
      hmem).mp hEq
  let ρ₀ : ℝ := ‖B.evalComplex (Complex.torusPoint ζ θmax)‖ / B.evalReal ζ
  have hρ₀_nn : 0 ≤ ρ₀ := div_nonneg (norm_nonneg _) hZ_pos.le
  have hρ₀_lt : ρ₀ < 1 := (div_lt_one hZ_pos).mpr hlt_max
  let ρ₁ : ℝ := (ρ₀ + 1) / 2
  have hdiff_bound : ∀ r : Fin d → ℝ, (∀ j, 0 ≤ r j ∧ r j ≤ ζ j) → ∀ θ : Fin d → ℝ,
      ‖B.evalComplex (Complex.torusPoint r θ) - B.evalComplex (Complex.torusPoint ζ θ)‖ ≤
        B.evalReal ζ - B.evalReal r := fun r hr θ ↦ by
    have hr_conv : B.OnClosedPolydisc r := hζ_conv.mono fun j ↦ by
      rw [abs_of_nonneg (hr j).1, abs_of_pos (hζ_pos j)]; exact (hr j).2
    have hζ_abs := summable_evalReal_of_nonneg (fun j ↦ (hζ_pos j).le) hζ_conv
    have hr_abs := summable_evalReal_of_nonneg (fun j ↦ (hr j).1) hr_conv
    have hsum_x : ∀ x : Fin d → ℝ, (∀ j, 0 ≤ x j ∧ x j ≤ ζ j) → Summable (fun m : Fin d →₀ ℕ ↦
        ((MvPowerSeries.coeff m B : ℝ) : ℂ) * ∏ j : Fin d, Complex.torusPoint x θ j ^ (m j)) :=
      fun x hx ↦ Summable.of_norm_bounded hζ_abs fun m ↦ by
        rw [norm_coeff_mul_prod_pow]
        simp_rw [Complex.norm_torusPoint_apply_of_nonneg (fun j ↦ (hx j).1)]
        exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun j _ ↦ pow_nonneg (hx j).1 _)
          fun j _ ↦ pow_le_pow_left₀ (hx j).1 (hx j).2 _) (coeff_nonneg_of_hasNonnegCoeffs B m)
    rw [evalComplex_def, evalComplex_def,
      ← (hsum_x r hr).tsum_sub (hsum_x ζ fun j ↦ ⟨(hζ_pos j).le, le_rfl⟩),
      evalReal_def, evalReal_def, ← hζ_abs.tsum_sub hr_abs]
    refine norm_tsum_le_of_nonneg_le (hζ_abs.sub hr_abs) fun m ↦ ?_
    let u : ℂ := ∏ j : Fin d, Complex.exp (Complex.I * (θ j : ℂ)) ^ (m j)
    have hpr : ∀ x : Fin d → ℝ, (∏ j : Fin d, Complex.torusPoint x θ j ^ (m j)) =
        ((∏ j : Fin d, x j ^ (m j) : ℝ) : ℂ) * u := fun x ↦ by
      simp only [u, Complex.torusPoint_apply, mul_pow, Finset.prod_mul_distrib,
        Complex.ofReal_prod, Complex.ofReal_pow]
    have hprod_le : ∏ j : Fin d, r j ^ (m j) ≤ ∏ j : Fin d, ζ j ^ (m j) :=
      Finset.prod_le_prod₀ (fun j _ ↦ pow_nonneg (hr j).1 _)
        fun j _ ↦ pow_le_pow_left₀ (hr j).1 (hr j).2 _
    rw [show ((MvPowerSeries.coeff m B : ℝ) : ℂ) * ∏ j, Complex.torusPoint r θ j ^ (m j) -
        ((MvPowerSeries.coeff m B : ℝ) : ℂ) * ∏ j, Complex.torusPoint ζ θ j ^ (m j) =
        (((MvPowerSeries.coeff m B : ℝ) * (∏ j, r j ^ (m j) - ∏ j, ζ j ^ (m j)) : ℝ) : ℂ) *
          u by rw [hpr r, hpr ζ]; push_cast; ring,
      norm_mul, show ‖u‖ = 1 by simp [u, norm_prod], mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_mul, abs_of_nonneg (coeff_nonneg_of_hasNonnegCoeffs B m),
      abs_of_nonpos (sub_nonpos.mpr hprod_le)]
    ring_nf; exact le_rfl
  let y_fn : ℕ → ℝ := fun n ↦ (Real.sqrt (n : ℝ))⁻¹
  let t_fn : ℕ → Fin d → ℝ := fun n j ↦ τ j - if j ∈ C then y_fn n else 0
  have hy_zero : Tendsto y_fn atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have ht_lim : Tendsto t_fn atTop (𝓝 τ) := tendsto_pi_nhds.mpr fun j ↦ by
    by_cases hj : j ∈ C
    · simpa [t_fn, hj] using tendsto_const_nhds.sub hy_zero
    · simp [t_fn, hj]
  have heval_lim : Tendsto (fun n ↦ B.evalReal (Real.expVec (t_fn n))) atTop (𝓝 (B.evalReal ζ)) :=
    (B.contDiffOn_evalReal_expVec.continuousOn τ hτ_mem).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht_lim
        (ht_lim.eventually (B.isOpen_logConvDomain.mem_nhds hτ_mem)))
  have hdiff_lim : Tendsto (fun n ↦ B.evalReal ζ - B.evalReal (Real.expVec (t_fn n)))
      atTop (𝓝 0) := by simpa using (tendsto_const_nhds (x := B.evalReal ζ)).sub heval_lim
  have hev_diff : ∀ᶠ n : ℕ in atTop,
      B.evalReal ζ - B.evalReal (Real.expVec (t_fn n)) ≤ ((1 - ρ₀) / 2) * B.evalReal ζ :=
    hdiff_lim.eventually (ge_mem_nhds (mul_pos (by linarith) hZ_pos))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hev_diff.and (eventually_ge_atTop 1))
  refine ⟨ρ₁, ⟨by dsimp [ρ₁]; linarith, by dsimp [ρ₁]; linarith⟩,
    max N₀ 1, le_max_right N₀ 1, fun n hn θ hθ ↦ ?_⟩
  let r : Fin d → ℝ := fun j ↦ if j ∈ C then Real.exp (-y_fn n) else ζ j
  have hr_eq : Real.expVec (t_fn n) = r := by
    ext j; by_cases hj : j ∈ C
    · simp [t_fn, r, hj, (Real.exp_eq_one_iff (τ j)).mp (mem_criticalSet_iff.mp hj)]
    · simp [t_fn, r, hj, ζ]
  have hr_le : ∀ j, 0 ≤ r j ∧ r j ≤ ζ j := fun j ↦ by
    by_cases hj : j ∈ C
    · have hζj : ζ j = 1 := (Real.expVec_apply τ j).trans (mem_criticalSet_iff.mp hj)
      simp only [r, hj, ↓reduceIte, hζj]
      exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
        (by linarith [inv_nonneg.mpr (Real.sqrt_nonneg (n : ℝ))])⟩
    · simp only [r, hj, ↓reduceIte]; exact ⟨(hζ_pos j).le, le_rfl⟩
  have h1 := hdiff_bound r hr_le θ
  have h2 := (hN₀ n ((le_max_left N₀ 1).trans hn)).1
  rw [hr_eq] at h2
  have h3 : ‖B.evalComplex (Complex.torusPoint ζ θ)‖ ≤ ρ₀ * B.evalReal ζ := by
    have hmax : ‖B.evalComplex (Complex.torusPoint ζ θ)‖ ≤
        ‖B.evalComplex (Complex.torusPoint ζ θmax)‖ := hθmax_isMax hθ
    linarith [div_mul_cancel₀ ‖B.evalComplex (Complex.torusPoint ζ θmax)‖ hZ_pos.ne']
  have htri := norm_add_le (B.evalComplex (Complex.torusPoint ζ θ))
    (B.evalComplex (Complex.torusPoint r θ) - B.evalComplex (Complex.torusPoint ζ θ))
  rw [add_sub_cancel] at htri
  calc ‖B.evalComplex (Complex.torusPoint r θ)‖
      ≤ ρ₀ * B.evalReal ζ + ((1 - ρ₀) / 2) * B.evalReal ζ := by linarith
    _ = ρ₁ * B.evalReal ζ := by dsimp [ρ₁]; ring

end Papers.arxiv_2505_06028

end
