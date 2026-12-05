module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silvester G. A. Borsboom, Hessel B.
   Posthuma, "Global Gauge Symmetries and Spatial Asymptotic Boundary Conditions in Yang-Mills
   Theory", arXiv:2502.16151, https://arxiv.org/abs/2502.16151v4, DOI:
   https://doi.org/10.21468/SciPostPhys.20.6.185. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_16151.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import TauCeti.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Geometry.Manifold.Instances.ClosedBall.Basic
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Stereographic
import TauCeti.MeasureTheory.Constructions.UnitInterval

/-!
# Conformal Embeddings and Radial Compactification

Formalization of Sections 3.2 and 3.3 (`SciPostversion2__1_.tex:312-342`) of Borsboom and
Posthuma (`arXiv:2502.16151v4`):

* `penroseEmbed4D`, `penroseEmbed4D_conformal_metric`, `penroseConformalFactor_decay`:
  4D Minkowski-to-Einstein-cylinder conformal embedding.
* `stereoEmbed3`, `stereoEmbed3_conformal_metric`: `t = 0` spatial stereographic conformal
  embedding into `S³`.
* `radialCompactify`, `abs_pi_sub_two_arctan_sub_two_div_le`: smooth radial compactification
  `ℝ³ → D³` (`R = 2 arctan r`) and asymptotic Taylor bound `π - 2 arctan r = 2 / r + O(r⁻³)`.
-/

public section

noncomputable section

open Bundle Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace

namespace Papers.arxiv_2502_16151

/-! ### Conformal Embeddings, Radial Compactification, and Pullback Decay
(`SciPostversion2__1_.tex:312-350`) -/

section ConformalAnalysis

/-! #### 4D Minkowski-to-Einstein-Cylinder Penrose Conformal Embedding
(`SciPostversion2__1_.tex:312-322`) -/

/-- Squared Penrose denominator `((t + ‖x‖)² + 1)((t - ‖x‖)² + 1) = (1 + t² - ‖x‖²)² + 4 ‖x‖²`
(`SciPostversion2__1_.tex:318`), smooth everywhere on `ℝ × Space3` and bounded below by `1`. -/
def penroseDenomSq (p : ℝ × Space3) : ℝ := (1 + p.1 ^ 2 - ‖p.2‖ ^ 2) ^ 2 + 4 * ‖p.2‖ ^ 2

theorem penroseDenomSq_eq_mul (p : ℝ × Space3) :
    penroseDenomSq p = ((p.1 + ‖p.2‖) ^ 2 + 1) * ((p.1 - ‖p.2‖) ^ 2 + 1) := by
  simp only [penroseDenomSq]; ring

theorem one_le_penroseDenomSq (p : ℝ × Space3) : 1 ≤ penroseDenomSq p := by
  rw [penroseDenomSq_eq_mul]
  nlinarith [sq_nonneg (p.1 + ‖p.2‖), sq_nonneg (p.1 - ‖p.2‖),
    mul_nonneg (sq_nonneg (p.1 + ‖p.2‖)) (sq_nonneg (p.1 - ‖p.2‖))]

/-- Positive Penrose denominator `D(t, x) = √(penroseDenomSq (t, x))`
(`SciPostversion2__1_.tex:318`). -/
def penroseDenom (p : ℝ × Space3) : ℝ := Real.sqrt (penroseDenomSq p)

theorem one_le_penroseDenom (p : ℝ × Space3) : 1 ≤ penroseDenom p := by
  simpa [penroseDenom] using Real.sqrt_le_sqrt (one_le_penroseDenomSq p)

/-- Conformal time `τ(t, x) = arg((1 - t² + ‖x‖²) + 2 t i) = arctan(t + ‖x‖) + arctan(t - ‖x‖)`
(`SciPostversion2__1_.tex:316`), smooth across `‖x‖ = 0`. -/
def penroseTau (p : ℝ × Space3) : ℝ :=
  Complex.arg (((1 - p.1 ^ 2 + ‖p.2‖ ^ 2 : ℝ) : ℂ) + ((2 * p.1 : ℝ) : ℂ) * Complex.I)

private lemma penroseComplex_mem_slitPlane (p : ℝ × Space3) :
    (((1 - p.1 ^ 2 + ‖p.2‖ ^ 2 : ℝ) : ℂ) + ((2 * p.1 : ℝ) : ℂ) * Complex.I) ∈
      Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  have hre : (((1 - p.1 ^ 2 + ‖p.2‖ ^ 2 : ℝ) : ℂ) + ((2 * p.1 : ℝ) : ℂ) * Complex.I).re =
      1 - p.1 ^ 2 + ‖p.2‖ ^ 2 := by
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
  have him : (((1 - p.1 ^ 2 + ‖p.2‖ ^ 2 : ℝ) : ℂ) + ((2 * p.1 : ℝ) : ℂ) * Complex.I).im =
      2 * p.1 := by
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
  rw [hre, him]
  by_cases hp : p.1 = 0
  · left; rw [hp]; positivity
  · right; exact mul_ne_zero two_ne_zero hp

theorem penroseTau_eq_arctan_add (p : ℝ × Space3) :
    penroseTau p = Real.arctan (p.1 + ‖p.2‖) + Real.arctan (p.1 - ‖p.2‖) := by
  have harg (a : ℝ) : Complex.arg (1 + (a : ℂ) * Complex.I) = Real.arctan a ∧
      1 + (a : ℂ) * Complex.I ≠ 0 := by
    let z : ℂ := 1 + (a : ℂ) * Complex.I
    have hre : z.re = 1 := by simp [z]
    have him : z.im = a := by simp [z]
    have hne : z ≠ 0 := fun h ↦ by simp [h] at hre
    have hlt1 : z.arg < Real.pi / 2 := Complex.arg_lt_pi_div_two_iff.mpr (Or.inl (by linarith))
    have hlt2 : -(Real.pi / 2) < z.arg :=
      Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl (by linarith))
    have htan := Complex.tan_arg z; rw [hre, him, div_one] at htan
    exact ⟨by rw [← htan, Real.arctan_tan hlt2 hlt1, htan], hne⟩
  have hmul : (((1 - p.1 ^ 2 + ‖p.2‖ ^ 2 : ℝ) : ℂ) + ((2 * p.1 : ℝ) : ℂ) * Complex.I) =
      (1 + ((p.1 + ‖p.2‖ : ℝ) : ℂ) * Complex.I) *
        (1 + ((p.1 - ‖p.2‖ : ℝ) : ℂ) * Complex.I) := by
    push_cast
    calc (1 - (p.1 : ℂ) ^ 2 + (‖p.2‖ : ℂ) ^ 2) + 2 * (p.1 : ℂ) * Complex.I
        = 1 + (2 * (p.1 : ℂ)) * Complex.I +
            ((p.1 : ℂ) ^ 2 - (‖p.2‖ : ℂ) ^ 2) * (-1) := by ring
      _ = (1 + ((p.1 : ℂ) + ‖p.2‖) * Complex.I) * (1 + ((p.1 : ℂ) - ‖p.2‖) * Complex.I) := by
            rw [← Complex.I_sq]; ring
  rw [penroseTau, hmul, (Complex.arg_mul_eq_add_arg_iff (harg _).2 (harg _).2).mpr,
    (harg _).1, (harg _).1]
  rw [(harg _).1, (harg _).1, mem_Ioc]
  exact ⟨by linarith [Real.neg_pi_div_two_lt_arctan (p.1 + ‖p.2‖),
    Real.neg_pi_div_two_lt_arctan (p.1 - ‖p.2‖)],
    (add_lt_add (Real.arctan_lt_pi_div_two _) (Real.arctan_lt_pi_div_two _)).le.trans
      (by linarith)⟩

theorem contDiff_penroseTau : ContDiff ℝ ∞ penroseTau := by
  have hns : ContDiff ℝ ∞ (fun p : ℝ × Space3 ↦ ‖p.2‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp contDiff_snd
  have hmap : ContDiff ℝ ∞ (fun p : ℝ × Space3 ↦
      (((1 - p.1 ^ 2 + ‖p.2‖ ^ 2 : ℝ) : ℂ) + ((2 * p.1 : ℝ) : ℂ) * Complex.I)) :=
    (Complex.ofRealCLM.contDiff.comp ((contDiff_const.sub (contDiff_fst.pow 2)).add hns)).add
      ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_fst)).mul contDiff_const)
  exact contDiff_iff_contDiffAt.mpr fun p ↦
    (Complex.contDiffAt_arg (penroseComplex_mem_slitPlane p)).comp p hmap.contDiffAt

/-- Spatial `S³`-component `S(t, x) = D(t, x)⁻¹ • (2 x₀, 2 x₁, 2 x₂, 1 + t² - ‖x‖²)`
(`SciPostversion2__1_.tex:316`). -/
def penroseSphereVec (p : ℝ × Space3) : EuclideanSpace ℝ (Fin 4) :=
  (penroseDenom p)⁻¹ • (EuclideanSpace.equiv (Fin 4) ℝ).symm
    ![2 * p.2 0, 2 * p.2 1, 2 * p.2 2, 1 + p.1 ^ 2 - ‖p.2‖ ^ 2]

theorem norm_penroseSphereVec (p : ℝ × Space3) : ‖penroseSphereVec p‖ = 1 := by
  have hpos : 0 < penroseDenom p := lt_of_lt_of_le zero_lt_one (one_le_penroseDenom p)
  have hsq3 : (p.2 0) ^ 2 + (p.2 1) ^ 2 + (p.2 2) ^ 2 = ‖p.2‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp only [Real.norm_eq_abs, sq_abs]
  have hnorm_raw : ‖(EuclideanSpace.equiv (Fin 4) ℝ).symm
      ![2 * p.2 0, 2 * p.2 1, 2 * p.2 2, 1 + p.1 ^ 2 - ‖p.2‖ ^ 2]‖ = penroseDenom p := by
    rw [← sq_eq_sq₀ (norm_nonneg _) hpos.le, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four,
      penroseDenom, Real.sq_sqrt (zero_le_one.trans (one_le_penroseDenomSq p)), penroseDenomSq]
    simp only [Real.norm_eq_abs, sq_abs]
    change (2 * p.2 0) ^ 2 + (2 * p.2 1) ^ 2 + (2 * p.2 2) ^ 2 + (1 + p.1 ^ 2 - ‖p.2‖ ^ 2) ^ 2 = _
    linear_combination 4 * hsq3
  rw [penroseSphereVec, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), hnorm_raw,
    inv_mul_cancel₀ hpos.ne']

/-- **4D Penrose conformal embedding (`SciPostversion2__1_.tex:316`)** of Minkowski spacetime
`ℝ × Space3` into the Einstein cylinder `ℝ × S³`. -/
def penroseEmbed4D (p : ℝ × Space3) : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  (penroseTau p, ⟨penroseSphereVec p, by rw [mem_sphere_zero_iff_norm, norm_penroseSphereVec]⟩)

theorem contMDiff_penroseEmbed4D :
    ContMDiff 𝓘(ℝ, ℝ × Space3) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ penroseEmbed4D := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hns : ContDiff ℝ ∞ (fun p : ℝ × Space3 ↦ ‖p.2‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp contDiff_snd
  have hdsq : ContDiff ℝ ∞ penroseDenomSq :=
    (((contDiff_const.add (contDiff_fst.pow 2)).sub hns).pow 2).add (contDiff_const.mul hns)
  have hdenom : ContDiff ℝ ∞ penroseDenom := contDiff_iff_contDiffAt.mpr fun p ↦
    (Real.contDiffAt_sqrt (lt_of_lt_of_le zero_lt_one (one_le_penroseDenomSq p)).ne').comp p
      hdsq.contDiffAt
  let pr (j : Fin 3) : Space3 →L[ℝ] ℝ := EuclideanSpace.proj j
  have hraw : ContDiff ℝ ∞ (fun p : ℝ × Space3 ↦ (EuclideanSpace.equiv (Fin 4) ℝ).symm
      ![2 * p.2 0, 2 * p.2 1, 2 * p.2 2, 1 + p.1 ^ 2 - ‖p.2‖ ^ 2]) := by
    rw [contDiff_euclidean]; intro i; fin_cases i
    · exact contDiff_const.mul ((pr 0).contDiff.comp contDiff_snd)
    · exact contDiff_const.mul ((pr 1).contDiff.comp contDiff_snd)
    · exact contDiff_const.mul ((pr 2).contDiff.comp contDiff_snd)
    · exact (contDiff_const.add (contDiff_fst.pow 2)).sub hns
  have hsphereVec : ContDiff ℝ ∞ penroseSphereVec :=
    (hdenom.inv fun p ↦ (lt_of_lt_of_le zero_lt_one (one_le_penroseDenom p)).ne').smul hraw
  exact contDiff_penroseTau.contMDiff.prodMk (hsphereVec.contMDiff.codRestrict_sphere _)

private lemma hasFDerivAt_snd_norm_sq (p : ℝ × Space3) :
    HasFDerivAt (fun q : ℝ × Space3 ↦ ‖q.2‖ ^ 2)
      ((2 : ℝ) • (innerSL ℝ p.2).comp (ContinuousLinearMap.snd ℝ ℝ Space3)) p := by
  have hsnd : HasFDerivAt (Prod.snd : ℝ × Space3 → Space3)
      (ContinuousLinearMap.snd ℝ ℝ Space3) p := hasFDerivAt_snd
  refine hsnd.norm_sq.congr_fderiv ?_
  apply ContinuousLinearMap.ext; intro w; simp [two_smul]

private lemma fderiv_penroseTau_apply (p v : ℝ × Space3) :
    fderiv ℝ penroseTau p v =
      (2 / penroseDenomSq p) * ((1 + p.1 ^ 2 + ‖p.2‖ ^ 2) * v.1 - 2 * p.1 * ⟪p.2, v.2⟫_ℝ) := by
  let g : ℝ × Space3 → ℂ := fun q ↦
    (((1 - q.1 ^ 2 + ‖q.2‖ ^ 2 : ℝ) : ℂ) + ((2 * q.1 : ℝ) : ℂ) * Complex.I)
  have hfst : HasFDerivAt (Prod.fst : ℝ × Space3 → ℝ) (ContinuousLinearMap.fst ℝ ℝ Space3) p :=
    hasFDerivAt_fst
  have hre : HasFDerivAt (fun q : ℝ × Space3 ↦ 1 - q.1 ^ 2 + ‖q.2‖ ^ 2)
      (-((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ Space3) +
        (2 : ℝ) • (innerSL ℝ p.2).comp (ContinuousLinearMap.snd ℝ ℝ Space3)) p := by
    refine ((hfst.pow 2).const_sub 1 |>.congr_fderiv ?_).add (hasFDerivAt_snd_norm_sq p)
    apply ContinuousLinearMap.ext; intro w; simp [smul_eq_mul]
  have him : HasFDerivAt (fun q : ℝ × Space3 ↦ 2 * q.1)
      ((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ Space3) p := by simpa using hfst.const_mul (2 : ℝ)
  let mulICLM : ℂ →L[ℝ] ℂ :=
    (ContinuousLinearMap.toSpanSingleton ℂ Complex.I).restrictScalars ℝ
  have hgi : HasFDerivAt (fun q : ℝ × Space3 ↦ ((2 * q.1 : ℝ) : ℂ) * Complex.I)
      (mulICLM.comp (Complex.ofRealCLM.comp ((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ Space3))) p := by
    have : (fun q : ℝ × Space3 ↦ ((2 * q.1 : ℝ) : ℂ) * Complex.I) =
        mulICLM ∘ Complex.ofRealCLM ∘ fun q : ℝ × Space3 ↦ 2 * q.1 :=
      funext fun q ↦ by simp [mulICLM]
    rw [this]; exact mulICLM.hasFDerivAt.comp p (Complex.ofRealCLM.hasFDerivAt.comp p him)
  have hg : HasFDerivAt g _ p := (Complex.ofRealCLM.hasFDerivAt.comp p hre).add hgi
  have harg := (hasDerivAt_id (g p)).hasFDerivAt_arg (penroseComplex_mem_slitPlane p)
  have htau := DFunLike.congr_fun (harg.comp p hg).fderiv v
  have hre_g : (g p).re = 1 - p.1 ^ 2 + ‖p.2‖ ^ 2 := by
    simp only [g, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
  have him_g : (g p).im = 2 * p.1 := by
    simp only [g, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
  have hnormSq : Complex.normSq (g p) = penroseDenomSq p := by
    rw [Complex.normSq_apply, hre_g, him_g, penroseDenomSq]; ring
  change fderiv ℝ ((fun w ↦ (id w).arg) ∘ g) p v = _
  rw [htau]
  simp only [mulICLM, id_eq, ContinuousLinearMap.comp_apply, add_apply, neg_apply, smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', innerSL_apply_apply,
    Complex.ofRealCLM_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.toSpanSingleton_apply, Complex.imCLM_apply, smul_eq_mul, one_div,
    Complex.inv_def, hnormSq]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im, hre_g, him_g]
  have hd : penroseDenomSq p ≠ 0 := (lt_of_lt_of_le zero_lt_one (one_le_penroseDenomSq p)).ne'
  field_simp [hd]; ring

private lemma fderiv_penroseSphereVec_coord (p v : ℝ × Space3) :
    let d := penroseDenom p
    let s := penroseDenomSq p
    let L := 4 * p.1 * (1 + p.1 ^ 2 - ‖p.2‖ ^ 2) * v.1 +
      4 * (1 - p.1 ^ 2 + ‖p.2‖ ^ 2) * ⟪p.2, v.2⟫_ℝ
    fderiv ℝ penroseSphereVec p v = (EuclideanSpace.equiv (Fin 4) ℝ).symm
      ![2 * d⁻¹ * v.2 0 - (L / (2 * d * s)) * (2 * p.2 0),
        2 * d⁻¹ * v.2 1 - (L / (2 * d * s)) * (2 * p.2 1),
        2 * d⁻¹ * v.2 2 - (L / (2 * d * s)) * (2 * p.2 2),
        d⁻¹ * (2 * p.1 * v.1 - 2 * ⟪p.2, v.2⟫_ℝ) -
          (L / (2 * d * s)) * (1 + p.1 ^ 2 - ‖p.2‖ ^ 2)] := by
  intro d s L
  have hdpos : 0 < d := lt_of_lt_of_le zero_lt_one (one_le_penroseDenom p)
  have hdsq_pos : 0 < s := lt_of_lt_of_le zero_lt_one (one_le_penroseDenomSq p)
  have hfst : HasFDerivAt (Prod.fst : ℝ × Space3 → ℝ) (ContinuousLinearMap.fst ℝ ℝ Space3) p :=
    hasFDerivAt_fst
  have hsnd : HasFDerivAt (Prod.snd : ℝ × Space3 → Space3) (ContinuousLinearMap.snd ℝ ℝ Space3) p :=
    hasFDerivAt_snd
  have hns := hasFDerivAt_snd_norm_sq p
  have hu : HasFDerivAt (fun q : ℝ × Space3 ↦ 1 + q.1 ^ 2 - ‖q.2‖ ^ 2)
      ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ Space3 -
        (2 : ℝ) • (innerSL ℝ p.2).comp (ContinuousLinearMap.snd ℝ ℝ Space3)) p := by
    refine ((hfst.pow 2).const_add 1 |>.congr_fderiv ?_).sub hns
    apply ContinuousLinearMap.ext; intro w; simp [smul_eq_mul]
  have hdsq : HasFDerivAt penroseDenomSq
      ((2 * (1 + p.1 ^ 2 - ‖p.2‖ ^ 2)) •
        ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ Space3 -
          (2 : ℝ) • (innerSL ℝ p.2).comp (ContinuousLinearMap.snd ℝ ℝ Space3)) +
        (8 : ℝ) • (innerSL ℝ p.2).comp (ContinuousLinearMap.snd ℝ ℝ Space3)) p := by
    refine ((hu.pow 2).congr_fderiv ?_).add ((hns.const_mul (4 : ℝ)).congr_fderiv ?_)
    · apply ContinuousLinearMap.ext; intro w; simp [smul_eq_mul]
    · apply ContinuousLinearMap.ext; intro w; simp only [smul_apply, smul_eq_mul]; ring
  have hdinv : HasFDerivAt (fun q ↦ (penroseDenom q)⁻¹)
      ((-(1 / (2 * d * s))) •
        ((2 * (1 + p.1 ^ 2 - ‖p.2‖ ^ 2)) •
          ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ Space3 -
            (2 : ℝ) • (innerSL ℝ p.2).comp (ContinuousLinearMap.snd ℝ ℝ Space3)) +
          (8 : ℝ) • (innerSL ℝ p.2).comp (ContinuousLinearMap.snd ℝ ℝ Space3))) p := by
    have hsq : d ^ 2 = s := Real.sq_sqrt hdsq_pos.le
    have hinv : HasFDerivAt (fun q ↦ (penroseDenom q)⁻¹) _ p :=
      (hasDerivAt_inv hdpos.ne').comp_hasFDerivAt p
        ((Real.hasDerivAt_sqrt hdsq_pos.ne').comp_hasFDerivAt p hdsq)
    refine hinv.congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro w; simp only [smul_apply, smul_eq_mul]
    change -(penroseDenom p ^ 2)⁻¹ * (1 / (2 * d) * _) = _
    rw [show penroseDenom p ^ 2 = s from hsq]; field_simp [hdpos.ne', hdsq_pos.ne']
  let raw : ℝ × Space3 → EuclideanSpace ℝ (Fin 4) := fun q ↦
    (EuclideanSpace.equiv (Fin 4) ℝ).symm
      ![2 * q.2 0, 2 * q.2 1, 2 * q.2 2, 1 + q.1 ^ 2 - ‖q.2‖ ^ 2]
  let p0 : Space3 →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : Space3 →L[ℝ] ℝ := EuclideanSpace.proj 1
  let p2 : Space3 →L[ℝ] ℝ := EuclideanSpace.proj 2
  let e4 := (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hraw : HasFDerivAt raw (e4.comp (ContinuousLinearMap.pi
      ![(2 : ℝ) • p0.comp (ContinuousLinearMap.snd ℝ ℝ Space3),
        (2 : ℝ) • p1.comp (ContinuousLinearMap.snd ℝ ℝ Space3),
        (2 : ℝ) • p2.comp (ContinuousLinearMap.snd ℝ ℝ Space3),
        (2 * p.1) • ContinuousLinearMap.fst ℝ ℝ Space3 -
          (2 : ℝ) • (innerSL ℝ p.2).comp (ContinuousLinearMap.snd ℝ ℝ Space3)])) p := by
    refine e4.hasFDerivAt.comp p (hasFDerivAt_pi.mpr fun i ↦ ?_)
    fin_cases i
    · exact (p0.hasFDerivAt.comp p hsnd).const_mul (2 : ℝ)
    · exact (p1.hasFDerivAt.comp p hsnd).const_mul (2 : ℝ)
    · exact (p2.hasFDerivAt.comp p hsnd).const_mul (2 : ℝ)
    · exact hu
  have hS := DFunLike.congr_fun (hdinv.smul hraw).fderiv v
  change fderiv ℝ ((fun q ↦ (penroseDenom q)⁻¹) • raw) p v = _
  rw [hS]
  apply (EuclideanSpace.equiv (Fin 4) ℝ).injective
  ext i; fin_cases i <;>
    (simp [d, s, L, raw, e4, p0, p1, p2, smul_eq_mul]
     field_simp [hdpos.ne', hdsq_pos.ne']; ring)

private lemma inner_vec4 (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℝ) :
    ⟪(EuclideanSpace.equiv (Fin 4) ℝ).symm ![a₀, a₁, a₂, a₃],
      (EuclideanSpace.equiv (Fin 4) ℝ).symm ![b₀, b₁, b₂, b₃]⟫_ℝ =
      a₀ * b₀ + a₁ * b₁ + a₂ * b₂ + a₃ * b₃ := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four]; ring

/-- **Conformal pullback of the Einstein cylinder metric (`SciPostversion2__1_.tex:316-319`)**:
the 4D Penrose embedding pulls back `-dτ² + g_{S³}` to `K(t, x)² (-dt² + dx²)` with conformal
factor squared `K(t, x)² = 4 / (((t + ‖x‖)² + 1)((t - ‖x‖)² + 1))`. -/
theorem penroseEmbed4D_conformal_metric (p v w : ℝ × Space3) :
    ⟪fderiv ℝ penroseSphereVec p v, fderiv ℝ penroseSphereVec p w⟫_ℝ -
      (fderiv ℝ penroseTau p v) * (fderiv ℝ penroseTau p w) =
      (4 / (((p.1 + ‖p.2‖) ^ 2 + 1) * ((p.1 - ‖p.2‖) ^ 2 + 1))) *
        (⟪v.2, w.2⟫_ℝ - v.1 * w.1) := by
  rw [← penroseDenomSq_eq_mul, fderiv_penroseTau_apply p v, fderiv_penroseTau_apply p w,
    fderiv_penroseSphereVec_coord p v, fderiv_penroseSphereVec_coord p w, inner_vec4]
  have hdpos : 0 < penroseDenom p := lt_of_lt_of_le zero_lt_one (one_le_penroseDenom p)
  have hdsq_pos : 0 < penroseDenomSq p := lt_of_lt_of_le zero_lt_one (one_le_penroseDenomSq p)
  have hden_sq : penroseDenom p ^ 2 = penroseDenomSq p := Real.sq_sqrt hdsq_pos.le
  have hsq3 : (p.2 0) ^ 2 + (p.2 1) ^ 2 + (p.2 2) ^ 2 = ‖p.2‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp only [Real.norm_eq_abs, sq_abs]
  have hvw : ⟪v.2, w.2⟫_ℝ = v.2 0 * w.2 0 + v.2 1 * w.2 1 + v.2 2 * w.2 2 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]; simp; ring
  have hpv : ⟪p.2, v.2⟫_ℝ = p.2 0 * v.2 0 + p.2 1 * v.2 1 + p.2 2 * v.2 2 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]; simp; ring
  have hpw : ⟪p.2, w.2⟫_ℝ = p.2 0 * w.2 0 + p.2 1 * w.2 1 + p.2 2 * w.2 2 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]; simp; ring
  simp only [hvw, hpv, hpw]
  field_simp [hdpos.ne', hdsq_pos.ne']
  rw [hden_sq]; simp only [penroseDenomSq]; rw [← hsq3]; ring

/-- **Fixed-time `O(r⁻²)` decay of the Penrose conformal factor (`SciPostversion2__1_.tex:320`)**:
at fixed `t`, for `2 * |t| ≤ ‖x‖` and `0 < ‖x‖`, `2 / penroseDenom(t, x) ≤ 8 * ‖x‖ ^ (-2 : ℝ)`. -/
theorem penroseConformalFactor_decay (t : ℝ) {x : Space3} (hx0 : 0 < ‖x‖) (ht : 2 * |t| ≤ ‖x‖) :
    2 / penroseDenom (t, x) ≤ 8 * ‖x‖ ^ (-2 : ℝ) := by
  have habs := abs_le.mp (show |2 * t| ≤ ‖x‖ by rwa [abs_mul, abs_of_pos zero_lt_two])
  have h1 : (1 / 4 : ℝ) * ‖x‖ ^ 2 ≤ (t + ‖x‖) ^ 2 + 1 := by
    have : ‖x‖ / 2 ≤ t + ‖x‖ := by linarith
    nlinarith [sq_nonneg (t + ‖x‖ - ‖x‖ / 2)]
  have h2 : (1 / 4 : ℝ) * ‖x‖ ^ 2 ≤ (t - ‖x‖) ^ 2 + 1 := by
    have : t - ‖x‖ ≤ -‖x‖ / 2 := by linarith
    nlinarith [sq_nonneg (t - ‖x‖ + ‖x‖ / 2)]
  have hden : (1 / 4 : ℝ) * ‖x‖ ^ 2 ≤ penroseDenom (t, x) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ (1 / 4 : ℝ) * ‖x‖ ^ 2)]
    refine Real.sqrt_le_sqrt ?_
    rw [penroseDenomSq_eq_mul, sq]; dsimp
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have hpow : ‖x‖ ^ (-2 : ℝ) = (‖x‖ ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg]; rfl
  rw [hpow, div_le_iff₀ (lt_of_lt_of_le zero_lt_one (one_le_penroseDenom _))]
  calc (2 : ℝ) = 8 * (‖x‖ ^ 2)⁻¹ * ((1 / 4 : ℝ) * ‖x‖ ^ 2) := by
        field_simp [hx0.ne']; ring
    _ ≤ 8 * (‖x‖ ^ 2)⁻¹ * penroseDenom (t, x) :=
        mul_le_mul_of_nonneg_left hden (by positivity)

/-! #### `t = 0` Stereographic Conformal Embedding & Radial Compactification
(`SciPostversion2__1_.tex:322-342`) -/

/-- Canonical isometric inclusion `Space3 →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)` orthogonal to `e₃`. -/
def space3Incl4 : Space3 →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) where
  toFun x := (EuclideanSpace.equiv (Fin 4) ℝ).symm ![x 0, x 1, x 2, 0]
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' c x := by ext i; fin_cases i <;> simp
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_three]; simp

private lemma space3Incl4_orth (x : Space3) :
    space3Incl4 x ∈ (ℝ ∙ (EuclideanSpace.single 3 (1 : ℝ) : EuclideanSpace ℝ (Fin 4)))ᗮ := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_left, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, Fin.sum_univ_four]; simp [space3Incl4]

/-- **`t = 0` stereographic conformal map (`SciPostversion2__1_.tex:322`)** sending
`x ∈ Space3` to `((2 / (1 + ‖x‖²)) x, (‖x‖² - 1) / (1 + ‖x‖²)) ∈ S³`. -/
def stereoEmbed3 (x : Space3) : EuclideanSpace ℝ (Fin 4) :=
  stereoInvFunAux (EuclideanSpace.single 3 (1 : ℝ)) ((2 : ℝ) • space3Incl4 x)

theorem stereoEmbed3_mem_sphere (x : Space3) :
    stereoEmbed3 x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  stereoInvFunAux_mem (by simp [PiLp.norm_single])
    (Submodule.smul_mem _ (2 : ℝ) (space3Incl4_orth x))

/-- **Conformal pullback of `g_{S³}` at `t = 0` (`SciPostversion2__1_.tex:322`)**:
`stereoEmbed3` pulls back the round `S³` metric to `(2 / (1 + ‖x‖²))² g_{ℝ³}`. -/
theorem stereoEmbed3_conformal_metric (x v w : Space3) :
    ⟪fderiv ℝ stereoEmbed3 x v, fderiv ℝ stereoEmbed3 x w⟫_ℝ =
      (2 / (1 + ‖x‖ ^ 2)) ^ 2 * ⟪v, w⟫_ℝ :=
  TauCeti.inner_fderiv_stereoInvFunAux_two_smul (by simp [PiLp.norm_single]) space3Incl4
    space3Incl4_orth x v w

/-- Smooth radial compactification scale `(2 / π) ∫_0^1 (1 + u² ‖x‖²)⁻¹ du`
(`SciPostversion2__1_.tex:322`), smooth across `x = 0` and equal to `2 arctan ‖x‖ / (π ‖x‖)`
for `x ≠ 0`. -/
def radialCompactifyScale (x : Space3) : ℝ :=
  (2 / Real.pi) * ∫ u in (0 : ℝ)..1, (1 + u ^ 2 * ‖x‖ ^ 2)⁻¹

theorem radialCompactifyScale_eq_arctan {x : Space3} (hx : x ≠ 0) :
    radialCompactifyScale x = 2 * Real.arctan ‖x‖ / (Real.pi * ‖x‖) := by
  have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ ‖x‖⁻¹ * Real.arctan (t * ‖x‖)) ((1 + u ^ 2 * ‖x‖ ^ 2)⁻¹) u := by
    intro u _
    refine (((Real.hasDerivAt_arctan (u * ‖x‖)).comp u
      ((hasDerivAt_id u).mul_const ‖x‖)).const_mul ‖x‖⁻¹).congr_deriv ?_
    field_simp [hr]
  have hint : IntervalIntegrable (fun u : ℝ ↦ (1 + u ^ 2 * ‖x‖ ^ 2)⁻¹) volume 0 1 :=
    (Continuous.inv₀ (by fun_prop) fun u ↦ by positivity).intervalIntegrable 0 1
  rw [radialCompactifyScale, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [one_mul, zero_mul, Real.arctan_zero, mul_zero, sub_zero]
  field_simp [Real.pi_ne_zero]

theorem contDiff_radialCompactifyScale : ContDiff ℝ ∞ radialCompactifyScale := by
  let F : ℝ × ℝ → ℝ := fun q ↦ (1 + q.2 ^ 2 * q.1)⁻¹
  have hpar : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun r : ℝ ↦ ∫ t : ↑unitInterval, (1 : ℝ) • F (r, (t : ℝ))) {r : ℝ | -1 < r} := by
    refine TauCeti.contDiffOn_integral_smul_of_contDiffOn (G := ℝ)
      (integrable_const (1 : ℝ) : Integrable (fun _ : ↑unitInterval ↦ (1 : ℝ)) volume)
      continuous_subtype_val (W := {q : ℝ × ℝ | 0 < 1 + q.2 ^ 2 * q.1}) ?_ ?_
      (U := {r | -1 < r}) ?_
    · exact isOpen_lt continuous_const
        (continuous_const.add ((continuous_snd.pow 2).mul continuous_fst))
    · exact ContDiffOn.inv (contDiffOn_const.add ((contDiffOn_snd.pow 2).mul contDiffOn_fst))
        fun q hq ↦ ne_of_gt hq
    · intro r hr t
      have ht2 : (t : ℝ) ^ 2 ≤ 1 := by nlinarith [t.2.1, t.2.2]
      have hr' : -1 < r := hr
      change 0 < 1 + (t : ℝ) ^ 2 * r
      by_cases h0 : 0 ≤ r
      · positivity
      · nlinarith [sq_nonneg (t : ℝ)]
  have hint_smooth :
      ContDiff ℝ ∞ (fun x : Space3 ↦ ∫ u in (0 : ℝ)..1, (1 + u ^ 2 * ‖x‖ ^ 2)⁻¹) := by
    have hfun : (fun x : Space3 ↦ ∫ u in (0 : ℝ)..1, (1 + u ^ 2 * ‖x‖ ^ 2)⁻¹) =
        (fun r : ℝ ↦ ∫ t : ↑unitInterval, (1 : ℝ) • F (r, (t : ℝ))) ∘
          fun x : Space3 ↦ ‖x‖ ^ 2 := by
      funext x; simp [F, TauCeti.intervalIntegral_eq_integral_unitInterval]
    rw [hfun]; exact contDiff_iff_contDiffAt.mpr fun x ↦
      (hpar.contDiffAt (IsOpen.mem_nhds (isOpen_lt continuous_const continuous_id)
        (by linarith [sq_nonneg ‖x‖] : -1 < ‖x‖ ^ 2))).comp x (contDiff_norm_sq ℝ).contDiffAt
  exact contDiff_const.mul hint_smooth

theorem norm_radialCompactifyScale_smul_lt_one (x : Space3) :
    ‖radialCompactifyScale x • x‖ < 1 := by
  by_cases hx : x = 0
  · simp [hx]
  · have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hpos : 0 ≤ 2 * Real.arctan ‖x‖ / (Real.pi * ‖x‖) :=
      div_nonneg (mul_nonneg zero_le_two (Real.arctan_pos.mpr hr).le)
        (mul_nonneg Real.pi_pos.le hr.le)
    rw [norm_smul, radialCompactifyScale_eq_arctan hx, Real.norm_of_nonneg hpos]
    have hsimp : 2 * Real.arctan ‖x‖ / (Real.pi * ‖x‖) * ‖x‖ = 2 * Real.arctan ‖x‖ / Real.pi := by
      field_simp [Real.pi_ne_zero, hr.ne']
    rw [hsimp, div_lt_one Real.pi_pos]; linarith [Real.arctan_lt_pi_div_two ‖x‖]

/-- **Smooth radial compactification (`SciPostversion2__1_.tex:322`)**
`x ↦ (2 arctan ‖x‖ / π) (x / ‖x‖)` mapping `Space3` smoothly into the interior of
`CompactSpace3 = D³`. -/
def radialCompactify (x : Space3) : CompactSpace3 :=
  ⟨radialCompactifyScale x • x, by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_radialCompactifyScale_smul_lt_one x).le⟩

@[simp]
theorem radialCompactify_coe (x : Space3) :
    (radialCompactify x : Space3) = radialCompactifyScale x • x := (rfl)

/-- Smoothness of the ambient `Space3`-valued map `x ↦ (radialCompactify x : Space3)`. -/
theorem contDiff_radialCompactify_coe :
    ContDiff ℝ ∞ (fun z : Space3 ↦ (radialCompactify z : Space3)) :=
  contDiff_radialCompactifyScale.smul contDiff_id

theorem contMDiff_radialCompactify : ContMDiff 𝓘(ℝ, Space3) (𝓡∂ 3) ∞ radialCompactify := by
  have : Fact (Module.finrank ℝ Space3 = 3) := ⟨finrank_euclideanSpace_fin⟩
  rw [TauCeti.contMDiff_iff_comp_subtypeVal_closedBall]
  exact (contDiff_radialCompactifyScale.smul contDiff_id).contMDiff

theorem isInteriorPoint_radialCompactify (x : Space3) :
    (𝓡∂ 3).IsInteriorPoint (radialCompactify x) := by
  have : Fact (Module.finrank ℝ Space3 = 3) := ⟨finrank_euclideanSpace_fin⟩
  exact TauCeti.isInteriorPoint_closedBall_iff.mpr (norm_radialCompactifyScale_smul_lt_one x)

/-- **Asymptotic Taylor bound `π - 2 arctan r = 2 / r + O(r⁻³)`
(`SciPostversion2__1_.tex:340`)**: for every `0 < r`,
`|(π - 2 arctan r) - 2 / r| ≤ 2 / (3 * r ^ 3)`. -/
theorem abs_pi_sub_two_arctan_sub_two_div_le {r : ℝ} (hr : 0 < r) :
    |(Real.pi - 2 * Real.arctan r) - 2 / r| ≤ 2 / (3 * r ^ 3) := by
  have hinv : Real.pi - 2 * Real.arctan r = 2 * Real.arctan r⁻¹ := by
    linarith [Real.arctan_inv_of_pos hr]
  rw [hinv]; set u := r⁻¹; have hu : 0 < u := inv_pos.mpr hr
  have hi_inv : IntervalIntegrable (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) volume 0 u :=
    (Continuous.inv₀ (by fun_prop) fun t ↦ by positivity).intervalIntegrable 0 u
  have hi_poly : IntervalIntegrable (fun t : ℝ ↦ 1 - t ^ 2) volume 0 u :=
    (by fun_prop : Continuous fun t : ℝ ↦ 1 - t ^ 2).intervalIntegrable 0 u
  have hint_arctan : ∫ t in (0 : ℝ)..u, (1 + t ^ 2)⁻¹ = Real.arctan u := by
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) u, HasDerivAt Real.arctan ((1 + t ^ 2)⁻¹) t := fun t _ ↦ by
      simpa [one_div] using Real.hasDerivAt_arctan t
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi_inv, Real.arctan_zero, sub_zero]
  have hint_one : ∫ _t in (0 : ℝ)..u, (1 : ℝ) = u := by simp
  have hint_poly : ∫ t in (0 : ℝ)..u, (1 - t ^ 2) = u - u ^ 3 / 3 := by
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) u, HasDerivAt (fun s : ℝ ↦ s - s ^ 3 / 3) (1 - t ^ 2) t :=
      fun t _ ↦ ((hasDerivAt_id t).sub (((hasDerivAt_id t).pow 3).div_const 3)).congr_deriv
        (by simp)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi_poly]; simp
  have h_up : Real.arctan u ≤ u := by
    rw [← hint_arctan]; nth_rw 2 [← hint_one]
    exact intervalIntegral.integral_mono_on hu.le hi_inv intervalIntegrable_const fun t _ ↦
      inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg t])
  have h_lo : u - u ^ 3 / 3 ≤ Real.arctan u := by
    rw [← hint_poly, ← hint_arctan]
    refine intervalIntegral.integral_mono_on hu.le hi_poly hi_inv fun t _ ↦ ?_
    rw [← sub_nonneg]
    have : (1 + t ^ 2)⁻¹ - (1 - t ^ 2) = t ^ 4 / (1 + t ^ 2) := by field_simp; ring
    rw [this]; positivity
  have h2u : 2 / r = 2 * u := by simp [u, div_eq_mul_inv]
  have h2u3 : 2 / (3 * r ^ 3) = 2 * u ^ 3 / 3 := by simp only [u]; field_simp [hr.ne']
  rw [h2u, h2u3, abs_le]; exact ⟨by linarith, by linarith⟩

end ConformalAnalysis

end Papers.arxiv_2502_16151
