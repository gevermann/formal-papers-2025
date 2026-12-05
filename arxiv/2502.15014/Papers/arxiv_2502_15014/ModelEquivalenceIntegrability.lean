module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Geadah, Juncal Arbelaiz, Harrison
   Ritz, Nathaniel D. Daw, Jonathan D. Cohen, Jonathan W. Pillow, "Inferring System and Optimal
   Control Parameters of Closed-Loop Systems from Partial Observations", arXiv:2502.15014,
   https://arxiv.org/abs/2502.15014. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_15014.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Regularity, Normalization, and Cross-Entropy Integrability of LG-SSM Densities

This module establishes the measure-theoretic properties of linear Gaussian state-space model
(LG-SSM) densities needed for Proposition 4 of Geadah et al. (`arXiv:2502.15014`):

- **Continuity, positivity, and normalization**:
  `continuous_lgssmJointDensityReal_uncurry`, `lgssmMarginalDensityReal_pos`,
  `integrable_lgssmMarginalDensityReal`, and `integral_lgssmMarginalDensityReal_eq_one`.
- **Two-sided quadratic log-density bounds and finite second moments**:
  upper and lower Gaussian-tail bounds on `lgssmMarginalDensityReal`, together with finite
  second moments of the latent and marginal trajectory densities, yielding
  `integrable_mul_log_lgssmMarginalDensityReal`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2502_15014

open Matrix MeasureTheory
open scoped Matrix BigOperators ENNReal RealInnerProductSpace

section DensityProperties

variable {n d : Type*} [Fintype n] [Fintype d] [DecidableEq n] [DecidableEq d]

private lemma lintegral_multivariateGaussianPDFReal_eq_one {ι : Type*} [Fintype ι]
    [DecidableEq ι] {S : Matrix ι ι ℝ} (hS : S.PosDef) (m : EuclideanSpace ℝ ι) :
    ∫⁻ x : EuclideanSpace ℝ ι,
      ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal m S x) = 1 := by
  have hμ := TauCeti.Probability.multivariateGaussian_eq_withDensity hS m
  have h1 : (ProbabilityTheory.multivariateGaussian m S) Set.univ = 1 := measure_univ
  rw [hμ, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at h1
  simpa [TauCeti.Probability.multivariateGaussianPDF_def] using h1

private lemma multivariateGaussianPDFReal_le_const {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (m x : EuclideanSpace ℝ ι) :
    TauCeti.Probability.multivariateGaussianPDFReal m S x ≤
      (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) := by
  have hdef := congr_fun (TauCeti.Probability.multivariateGaussianPDFReal_def m S) x
  rw [hdef]
  have hC : 0 ≤ (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) := by
    have hdet : 0 < S.det := hS.det_pos
    positivity
  have hquad : 0 ≤ ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ := by
    have hinv : S⁻¹.PosDef := hS.inv
    have hpsd := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hinv.posSemidef).2 (x - m).ofLp
    have hinner :
        ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ = (x - m).ofLp ⬝ᵥ (S⁻¹ *ᵥ (x - m).ofLp) := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, dotProduct_comm]
    rw [hinner]
    simpa [star_trivial] using hpsd
  have hexp : Real.exp (-⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ / 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    linarith
  calc
    (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
        Real.exp (-⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ / 2)
      ≤ (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) * 1 :=
        mul_le_mul_of_nonneg_left hexp hC
    _ = (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) := mul_one _

private lemma continuous_finset_prod_real {ι X : Type*} [TopologicalSpace X]
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hfun : (fun x ↦ ∏ i ∈ insert a s, f i x) = fun x ↦ f a x * ∏ i ∈ s, f i x := by
      ext x; exact Finset.prod_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_finset_sum_real {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_multivariateGaussianPDFReal_uncurry {ι : Type*} [Fintype ι]
    [DecidableEq ι] (S : Matrix ι ι ℝ) :
    Continuous (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      TauCeti.Probability.multivariateGaussianPDFReal p.1 S p.2) := by
  have hfun : (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      TauCeti.Probability.multivariateGaussianPDFReal p.1 S p.2) =
      fun p ↦ (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
        Real.exp (-⟪p.2 - p.1, S⁻¹.toEuclideanLin (p.2 - p.1)⟫ / 2) := by
    ext p
    exact congr_fun (TauCeti.Probability.multivariateGaussianPDFReal_def p.1 S) p.2
  rw [hfun]
  have hlin : Continuous (fun v : EuclideanSpace ℝ ι ↦ S⁻¹.toEuclideanLin v) :=
    S⁻¹.toEuclideanLin.continuous_of_finiteDimensional
  have hsub : Continuous (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ p.2 - p.1) :=
    continuous_snd.sub continuous_fst
  have hinner : Continuous (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      ⟪p.2 - p.1, S⁻¹.toEuclideanLin (p.2 - p.1)⟫) :=
    hsub.inner (hlin.comp hsub)
  exact continuous_const.mul (Real.continuous_exp.comp ((hinner.neg).div_const 2))

private lemma lgssmLatentDensityReal_nonneg (φ : LGSSMParams n d) (T : ℕ)
    (x : Fin (T + 1) → EuclideanSpace ℝ n) :
    0 ≤ lgssmLatentDensityReal φ T x := by
  rw [lgssmLatentDensityReal_def]
  exact mul_nonneg (TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _)
    (Finset.prod_nonneg fun _ _ ↦ TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _)

private lemma lgssmLatentDensityReal_pos (φ : LGSSMParams n d) (T : ℕ)
    (x : Fin (T + 1) → EuclideanSpace ℝ n) :
    0 < lgssmLatentDensityReal φ T x := by
  rw [lgssmLatentDensityReal_def]
  exact mul_pos (TauCeti.Probability.multivariateGaussianPDFReal_pos φ.hW₀.det_pos _ _)
    (Finset.prod_pos fun _ _ ↦
      TauCeti.Probability.multivariateGaussianPDFReal_pos φ.hW.det_pos _ _)

private lemma lgssmObsCondDensityReal_nonneg (φ : LGSSMParams n d) (T : ℕ)
    (x : Fin (T + 1) → EuclideanSpace ℝ n) (y : Fin (T + 1) → EuclideanSpace ℝ d) :
    0 ≤ lgssmObsCondDensityReal φ T x y := by
  rw [lgssmObsCondDensityReal_def]
  exact Finset.prod_nonneg fun _ _ ↦ TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _

private lemma lgssmObsCondDensityReal_pos (φ : LGSSMParams n d) (T : ℕ)
    (x : Fin (T + 1) → EuclideanSpace ℝ n) (y : Fin (T + 1) → EuclideanSpace ℝ d) :
    0 < lgssmObsCondDensityReal φ T x y := by
  rw [lgssmObsCondDensityReal_def]
  exact Finset.prod_pos fun _ _ ↦
    TauCeti.Probability.multivariateGaussianPDFReal_pos φ.hV.det_pos _ _

private lemma lgssmJointDensityReal_nonneg (φ : LGSSMParams n d) (T : ℕ)
    (x : Fin (T + 1) → EuclideanSpace ℝ n) (y : Fin (T + 1) → EuclideanSpace ℝ d) :
    0 ≤ lgssmJointDensityReal φ T x y := by
  rw [lgssmJointDensityReal_def]
  exact mul_nonneg (lgssmObsCondDensityReal_nonneg φ T x y) (lgssmLatentDensityReal_nonneg φ T x)

private lemma lgssmJointDensityReal_pos (φ : LGSSMParams n d) (T : ℕ)
    (x : Fin (T + 1) → EuclideanSpace ℝ n) (y : Fin (T + 1) → EuclideanSpace ℝ d) :
    0 < lgssmJointDensityReal φ T x y := by
  rw [lgssmJointDensityReal_def]
  exact mul_pos (lgssmObsCondDensityReal_pos φ T x y) (lgssmLatentDensityReal_pos φ T x)

private lemma continuous_lgssmLatentDensityReal (φ : LGSSMParams n d) (T : ℕ) :
    Continuous (lgssmLatentDensityReal φ T) := by
  have hfun : lgssmLatentDensityReal φ T = fun x ↦
      TauCeti.Probability.multivariateGaussianPDFReal 0 φ.W₀ (x 0) *
        ∏ t : Fin T,
          TauCeti.Probability.multivariateGaussianPDFReal
            (φ.F.toEuclideanLin (x t.castSucc)) φ.W (x t.succ) := by
    ext x
    exact lgssmLatentDensityReal_def φ T x
  rw [hfun]
  have h0 : Continuous (fun x : Fin (T + 1) → EuclideanSpace ℝ n ↦
      TauCeti.Probability.multivariateGaussianPDFReal 0 φ.W₀ (x 0)) :=
    (continuous_multivariateGaussianPDFReal_uncurry φ.W₀).comp
      (continuous_const.prodMk (continuous_apply 0))
  have hF : Continuous (fun v : EuclideanSpace ℝ n ↦ φ.F.toEuclideanLin v) :=
    φ.F.toEuclideanLin.continuous_of_finiteDimensional
  have hprod : Continuous (fun x : Fin (T + 1) → EuclideanSpace ℝ n ↦
      ∏ t : Fin T,
        TauCeti.Probability.multivariateGaussianPDFReal
          (φ.F.toEuclideanLin (x t.castSucc)) φ.W (x t.succ)) :=
    continuous_finset_prod_real _ fun t _ ↦
      (continuous_multivariateGaussianPDFReal_uncurry φ.W).comp
        ((hF.comp (continuous_apply t.castSucc)).prodMk (continuous_apply t.succ))
  exact h0.mul hprod

private lemma continuous_lgssmObsCondDensityReal_uncurry (φ : LGSSMParams n d) (T : ℕ) :
    Continuous (Function.uncurry (lgssmObsCondDensityReal φ T)) := by
  have hfun : Function.uncurry (lgssmObsCondDensityReal φ T) =
      fun p : (Fin (T + 1) → EuclideanSpace ℝ n) × (Fin (T + 1) → EuclideanSpace ℝ d) ↦
        ∏ t : Fin (T + 1),
          TauCeti.Probability.multivariateGaussianPDFReal
            (φ.C.toEuclideanLin (p.1 t)) φ.V (p.2 t) := by
    ext ⟨x, y⟩
    exact lgssmObsCondDensityReal_def φ T x y
  rw [hfun]
  have hC : Continuous (fun v : EuclideanSpace ℝ n ↦ φ.C.toEuclideanLin v) :=
    φ.C.toEuclideanLin.continuous_of_finiteDimensional
  exact continuous_finset_prod_real _ fun t _ ↦
    (continuous_multivariateGaussianPDFReal_uncurry φ.V).comp
      ((hC.comp ((continuous_apply t).comp continuous_fst)).prodMk
        ((continuous_apply t).comp continuous_snd))

/-- The joint density `q_φ(x_{0:T}, y_{0:T})` of any LG-SSM is jointly continuous. -/
theorem continuous_lgssmJointDensityReal_uncurry (φ : LGSSMParams n d) (T : ℕ) :
    Continuous (Function.uncurry (lgssmJointDensityReal φ T)) := by
  have hfun : Function.uncurry (lgssmJointDensityReal φ T) =
      fun p : (Fin (T + 1) → EuclideanSpace ℝ n) × (Fin (T + 1) → EuclideanSpace ℝ d) ↦
        lgssmObsCondDensityReal φ T p.1 p.2 * lgssmLatentDensityReal φ T p.1 := by
    ext ⟨x, y⟩
    exact lgssmJointDensityReal_def φ T x y
  rw [hfun]
  exact (continuous_lgssmObsCondDensityReal_uncurry φ T).mul
    ((continuous_lgssmLatentDensityReal φ T).comp continuous_fst)

private lemma lgssmLatentDensityReal_piFinSuccAbove (φ : LGSSMParams n d) (T : ℕ)
    (z : EuclideanSpace ℝ n) (x' : Fin (T + 1) → EuclideanSpace ℝ n) :
    lgssmLatentDensityReal φ (T + 1)
        ((MeasurableEquiv.piFinSuccAbove
          (fun _ : Fin (T + 2) ↦ EuclideanSpace ℝ n) (Fin.last (T + 1))).symm (z, x')) =
      lgssmLatentDensityReal φ T x' *
        TauCeti.Probability.multivariateGaussianPDFReal
          (φ.F.toEuclideanLin (x' (Fin.last T))) φ.W z := by
  let e := MeasurableEquiv.piFinSuccAbove
    (fun _ : Fin (T + 2) ↦ EuclideanSpace ℝ n) (Fin.last (T + 1))
  rw [lgssmLatentDensityReal_def, lgssmLatentDensityReal_def, Fin.prod_univ_castSucc]
  have h0 : e.symm (z, x') 0 = x' 0 := by simp [e]
  have hlast_succ : e.symm (z, x') (Fin.last T).succ = z := by simp [e]
  have hlast_cast : e.symm (z, x') (Fin.last T).castSucc = x' (Fin.last T) := by simp [e]
  have hprod : ∏ t : Fin T,
      TauCeti.Probability.multivariateGaussianPDFReal
        (φ.F.toEuclideanLin (e.symm (z, x') t.castSucc.castSucc)) φ.W
        (e.symm (z, x') t.castSucc.succ) =
      ∏ t : Fin T,
      TauCeti.Probability.multivariateGaussianPDFReal
        (φ.F.toEuclideanLin (x' t.castSucc)) φ.W (x' t.succ) := by
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    have h1 : e.symm (z, x') t.castSucc.castSucc = x' t.castSucc := by simp [e]
    have h2 : e.symm (z, x') t.castSucc.succ = x' t.succ := by
      have hs : t.castSucc.succ = (Fin.last (T + 1)).succAbove t.succ := by
        ext; simp [Fin.succAbove_last]
      rw [hs]
      simpa [e] using Fin.insertNth_apply_succAbove
        (α := fun _ ↦ EuclideanSpace ℝ n) (Fin.last (T + 1)) z x' t.succ
    rw [h1, h2]
  change TauCeti.Probability.multivariateGaussianPDFReal 0 φ.W₀ (e.symm (z, x') 0) * _ = _
  rw [h0, hlast_cast, hlast_succ, hprod, mul_assoc]

private lemma lintegral_lgssmLatentDensityReal_eq_one (φ : LGSSMParams n d) (T : ℕ) :
    ∫⁻ x : Fin (T + 1) → EuclideanSpace ℝ n,
      ENNReal.ofReal (lgssmLatentDensityReal φ T x) = 1 := by
  induction T with
  | zero =>
    have hmp := measurePreserving_funUnique (volume : Measure (EuclideanSpace ℝ n)) (Fin 1)
    have hvol : (volume : Measure (Fin 1 → EuclideanSpace ℝ n)) =
        Measure.pi (fun _ : Fin 1 ↦ (volume : Measure (EuclideanSpace ℝ n))) := rfl
    rw [hvol]
    have heq : (fun x : Fin 1 → EuclideanSpace ℝ n ↦
        ENNReal.ofReal (lgssmLatentDensityReal φ 0 x)) =
        fun x ↦ ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal 0 φ.W₀
          (MeasurableEquiv.funUnique (Fin 1) (EuclideanSpace ℝ n) x)) := by
      ext x
      rw [lgssmLatentDensityReal_def]
      simp [MeasurableEquiv.funUnique]
    rw [heq]
    have hlint := hmp.lintegral_comp
      (f := fun z ↦ ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal 0 φ.W₀ z))
      (ENNReal.measurable_ofReal.comp
        (TauCeti.Probability.measurable_multivariateGaussianPDFReal 0 φ.W₀))
    exact hlint.trans (lintegral_multivariateGaussianPDFReal_eq_one φ.hW₀ 0)
  | succ T ih =>
    let e := MeasurableEquiv.piFinSuccAbove
      (fun _ : Fin (T + 2) ↦ EuclideanSpace ℝ n) (Fin.last (T + 1))
    have hmp := (measurePreserving_piFinSuccAbove
      (fun _ : Fin (T + 2) ↦ (volume : Measure (EuclideanSpace ℝ n))) (Fin.last (T + 1))).symm
    have hvol : (volume : Measure (Fin (T + 2) → EuclideanSpace ℝ n)) =
        Measure.pi (fun _ : Fin (T + 2) ↦ (volume : Measure (EuclideanSpace ℝ n))) := rfl
    have hcomp := hmp.lintegral_comp
      (f := fun x ↦ ENNReal.ofReal (lgssmLatentDensityReal φ (T + 1) x))
      (ENNReal.measurable_ofReal.comp (continuous_lgssmLatentDensityReal φ (T + 1)).measurable)
    rw [hvol, ← hcomp]
    have hcomp_eq : (fun p : EuclideanSpace ℝ n × (Fin (T + 1) → EuclideanSpace ℝ n) ↦
        ENNReal.ofReal (lgssmLatentDensityReal φ (T + 1) (e.symm p))) =
        fun p ↦ ENNReal.ofReal (lgssmLatentDensityReal φ T p.2) *
          ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal
            (φ.F.toEuclideanLin (p.2 (Fin.last T))) φ.W p.1) := by
      ext ⟨z, x'⟩
      rw [← ENNReal.ofReal_mul (lgssmLatentDensityReal_nonneg φ T x'),
        lgssmLatentDensityReal_piFinSuccAbove]
    change ∫⁻ p, ENNReal.ofReal (lgssmLatentDensityReal φ (T + 1) (e.symm p))
      ∂(volume.prod (Measure.pi fun _ : Fin (T + 1) ↦ volume)) = 1
    rw [hcomp_eq]
    have hmeas : Measurable (fun p : EuclideanSpace ℝ n × (Fin (T + 1) → EuclideanSpace ℝ n) ↦
        ENNReal.ofReal (lgssmLatentDensityReal φ T p.2) *
          ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal
            (φ.F.toEuclideanLin (p.2 (Fin.last T))) φ.W p.1)) := by
      have hF : Continuous (fun v : EuclideanSpace ℝ n ↦ φ.F.toEuclideanLin v) :=
        φ.F.toEuclideanLin.continuous_of_finiteDimensional
      refine (ENNReal.measurable_ofReal.comp
        ((continuous_lgssmLatentDensityReal φ T).comp continuous_snd).measurable).mul ?_
      exact ENNReal.measurable_ofReal.comp
        ((continuous_multivariateGaussianPDFReal_uncurry φ.W).comp
          ((hF.comp ((continuous_apply (Fin.last T)).comp continuous_snd)).prodMk
            continuous_fst)).measurable
    rw [lintegral_prod_symm _ hmeas.aemeasurable]
    have hinner : ∀ x' : Fin (T + 1) → EuclideanSpace ℝ n,
        ∫⁻ z : EuclideanSpace ℝ n,
          ENNReal.ofReal (lgssmLatentDensityReal φ T x') *
            ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal
              (φ.F.toEuclideanLin (x' (Fin.last T))) φ.W z) =
          ENNReal.ofReal (lgssmLatentDensityReal φ T x') := by
      intro x'
      have hmeas_z : Measurable (fun z : EuclideanSpace ℝ n ↦
          ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal
            (φ.F.toEuclideanLin (x' (Fin.last T))) φ.W z)) :=
        ENNReal.measurable_ofReal.comp
          (TauCeti.Probability.measurable_multivariateGaussianPDFReal _ φ.W)
      rw [lintegral_const_mul _ hmeas_z,
        lintegral_multivariateGaussianPDFReal_eq_one φ.hW, mul_one]
    simp_rw [hinner]
    exact ih

private lemma lintegral_lgssmObsCondDensityReal_eq_one (φ : LGSSMParams n d) (T : ℕ)
    (x : Fin (T + 1) → EuclideanSpace ℝ n) :
    ∫⁻ y : Fin (T + 1) → EuclideanSpace ℝ d,
      ENNReal.ofReal (lgssmObsCondDensityReal φ T x y) = 1 := by
  have hvol : (volume : Measure (Fin (T + 1) → EuclideanSpace ℝ d)) =
      Measure.pi (fun _ : Fin (T + 1) ↦ (volume : Measure (EuclideanSpace ℝ d))) := rfl
  rw [hvol]
  have heq : (fun y : Fin (T + 1) → EuclideanSpace ℝ d ↦
      ENNReal.ofReal (lgssmObsCondDensityReal φ T x y)) =
      fun y ↦ ∏ t : Fin (T + 1), ENNReal.ofReal
        (TauCeti.Probability.multivariateGaussianPDFReal (φ.C.toEuclideanLin (x t)) φ.V (y t)) := by
    ext y
    rw [lgssmObsCondDensityReal_def]
    exact ENNReal.ofReal_prod_of_nonneg fun t _ ↦
      TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _
  rw [heq, TauCeti.lintegral_fintype_prod_eq_prod _
    (f := fun t z ↦ ENNReal.ofReal
      (TauCeti.Probability.multivariateGaussianPDFReal (φ.C.toEuclideanLin (x t)) φ.V z))
    fun t ↦ ENNReal.measurable_ofReal.comp
      (TauCeti.Probability.measurable_multivariateGaussianPDFReal _ φ.V)]
  simp_rw [lintegral_multivariateGaussianPDFReal_eq_one φ.hV]
  simp

private lemma lintegral_lgssmJointDensityReal_le (φ : LGSSMParams n d) (T : ℕ)
    (y : Fin (T + 1) → EuclideanSpace ℝ d) :
    ∫⁻ x, ENNReal.ofReal (lgssmJointDensityReal φ T x y) ≤
      ENNReal.ofReal (((2 * Real.pi) ^ (-(Fintype.card d : ℝ) / 2) *
        φ.V.det ^ (-(1 : ℝ) / 2)) ^ (T + 1)) := by
  set C : ℝ := ((2 * Real.pi) ^ (-(Fintype.card d : ℝ) / 2) * φ.V.det ^ (-(1 : ℝ) / 2)) ^ (T + 1)
  have hC0 : 0 ≤ (2 * Real.pi) ^ (-(Fintype.card d : ℝ) / 2) * φ.V.det ^ (-(1 : ℝ) / 2) := by
    have hdet : 0 < φ.V.det := φ.hV.det_pos
    positivity
  have hbound : ∀ x, ENNReal.ofReal (lgssmJointDensityReal φ T x y) ≤
      ENNReal.ofReal C * ENNReal.ofReal (lgssmLatentDensityReal φ T x) := by
    intro x
    rw [← ENNReal.ofReal_mul (pow_nonneg hC0 _)]
    apply ENNReal.ofReal_le_ofReal
    rw [lgssmJointDensityReal_def]
    refine mul_le_mul_of_nonneg_right ?_ (lgssmLatentDensityReal_nonneg φ T x)
    rw [lgssmObsCondDensityReal_def]
    calc
      ∏ t : Fin (T + 1),
          TauCeti.Probability.multivariateGaussianPDFReal (φ.C.toEuclideanLin (x t)) φ.V (y t)
        ≤ ∏ _t : Fin (T + 1),
          ((2 * Real.pi) ^ (-(Fintype.card d : ℝ) / 2) * φ.V.det ^ (-(1 : ℝ) / 2)) :=
          Finset.prod_le_prod₀ (fun _ _ ↦
            TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _)
            (fun t _ ↦ multivariateGaussianPDFReal_le_const φ.hV _ _)
      _ = C := by simp [C]
  calc
    ∫⁻ x, ENNReal.ofReal (lgssmJointDensityReal φ T x y)
      ≤ ∫⁻ x, ENNReal.ofReal C * ENNReal.ofReal (lgssmLatentDensityReal φ T x) :=
        lintegral_mono hbound
    _ = ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal (lgssmLatentDensityReal φ T x) :=
        lintegral_const_mul _ (ENNReal.measurable_ofReal.comp
          (continuous_lgssmLatentDensityReal φ T).measurable)
    _ = ENNReal.ofReal C := by rw [lintegral_lgssmLatentDensityReal_eq_one, mul_one]

private lemma integrable_lgssmJointDensityReal_left (φ : LGSSMParams n d) (T : ℕ)
    (y : Fin (T + 1) → EuclideanSpace ℝ d) :
    Integrable (fun x ↦ lgssmJointDensityReal φ T x y) volume := by
  have hcont : Continuous (fun x ↦ lgssmJointDensityReal φ T x y) :=
    (continuous_lgssmJointDensityReal_uncurry φ T).comp (continuous_id.prodMk continuous_const)
  refine ⟨hcont.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun x ↦
    lgssmJointDensityReal_nonneg φ T x y)]
  exact (lintegral_lgssmJointDensityReal_le φ T y).trans_lt ENNReal.ofReal_lt_top

/-- The marginal observation density `q_φ(y_{0:T})` of any LG-SSM is strictly positive
everywhere. -/
theorem lgssmMarginalDensityReal_pos (φ : LGSSMParams n d) (T : ℕ)
    (y : Fin (T + 1) → EuclideanSpace ℝ d) :
    0 < lgssmMarginalDensityReal φ T y := by
  rw [lgssmMarginalDensityReal_def]
  have hcont : Continuous (fun x ↦ lgssmJointDensityReal φ T x y) :=
    (continuous_lgssmJointDensityReal_uncurry φ T).comp (continuous_id.prodMk continuous_const)
  exact integral_pos_of_integrable_nonneg_ne_zero hcont
    (integrable_lgssmJointDensityReal_left φ T y)
    (fun x ↦ lgssmJointDensityReal_nonneg φ T x y)
    (lgssmJointDensityReal_pos φ T 0 y).ne'

private lemma ofReal_lgssmMarginalDensityReal (φ : LGSSMParams n d) (T : ℕ)
    (y : Fin (T + 1) → EuclideanSpace ℝ d) :
    ENNReal.ofReal (lgssmMarginalDensityReal φ T y) =
      ∫⁻ x, ENNReal.ofReal (lgssmJointDensityReal φ T x y) := by
  rw [lgssmMarginalDensityReal_def]
  exact ofReal_integral_eq_lintegral_ofReal (integrable_lgssmJointDensityReal_left φ T y)
    (Filter.Eventually.of_forall fun x ↦ lgssmJointDensityReal_nonneg φ T x y)

private lemma measurable_lgssmMarginalDensityReal (φ : LGSSMParams n d) (T : ℕ) :
    Measurable (lgssmMarginalDensityReal φ T) := by
  have heq : lgssmMarginalDensityReal φ T = fun y ↦
      (∫⁻ x, ENNReal.ofReal (lgssmJointDensityReal φ T x y)).toReal := by
    ext y
    rw [← ofReal_lgssmMarginalDensityReal,
      ENNReal.toReal_ofReal (lgssmMarginalDensityReal_pos φ T y).le]
  rw [heq]
  have hmeas : Measurable (fun p :
      (Fin (T + 1) → EuclideanSpace ℝ n) × (Fin (T + 1) → EuclideanSpace ℝ d) ↦
        ENNReal.ofReal (lgssmJointDensityReal φ T p.1 p.2)) :=
    ENNReal.measurable_ofReal.comp (continuous_lgssmJointDensityReal_uncurry φ T).measurable
  exact ENNReal.measurable_toReal.comp (Measurable.lintegral_prod_left hmeas)

private lemma lintegral_lgssmMarginalDensityReal_eq_one (φ : LGSSMParams n d) (T : ℕ) :
    ∫⁻ y : Fin (T + 1) → EuclideanSpace ℝ d,
      ENNReal.ofReal (lgssmMarginalDensityReal φ T y) = 1 := by
  simp_rw [ofReal_lgssmMarginalDensityReal]
  have hmeas : Measurable (fun p :
      (Fin (T + 1) → EuclideanSpace ℝ d) × (Fin (T + 1) → EuclideanSpace ℝ n) ↦
        ENNReal.ofReal (lgssmJointDensityReal φ T p.2 p.1)) :=
    ENNReal.measurable_ofReal.comp
      ((continuous_lgssmJointDensityReal_uncurry φ T).comp continuous_swap).measurable
  rw [lintegral_lintegral_swap hmeas.aemeasurable]
  have hinner : ∀ x : Fin (T + 1) → EuclideanSpace ℝ n,
      ∫⁻ y : Fin (T + 1) → EuclideanSpace ℝ d,
        ENNReal.ofReal (lgssmJointDensityReal φ T x y) =
        ENNReal.ofReal (lgssmLatentDensityReal φ T x) := by
    intro x
    have hsplit : (fun y ↦ ENNReal.ofReal (lgssmJointDensityReal φ T x y)) =
        fun y ↦ ENNReal.ofReal (lgssmLatentDensityReal φ T x) *
          ENNReal.ofReal (lgssmObsCondDensityReal φ T x y) := by
      ext y
      rw [lgssmJointDensityReal_def, mul_comm,
        ENNReal.ofReal_mul (lgssmLatentDensityReal_nonneg φ T x)]
    have hmeas_obs : Measurable (fun y : Fin (T + 1) → EuclideanSpace ℝ d ↦
        ENNReal.ofReal (lgssmObsCondDensityReal φ T x y)) :=
      ENNReal.measurable_ofReal.comp
        ((continuous_lgssmObsCondDensityReal_uncurry φ T).comp
          (continuous_const.prodMk continuous_id)).measurable
    rw [hsplit, lintegral_const_mul _ hmeas_obs,
      lintegral_lgssmObsCondDensityReal_eq_one, mul_one]
  simp_rw [hinner]
  exact lintegral_lgssmLatentDensityReal_eq_one φ T

/-- The marginal observation density `q_φ` of any LG-SSM is Lebesgue integrable. -/
theorem integrable_lgssmMarginalDensityReal (φ : LGSSMParams n d) (T : ℕ) :
    Integrable (lgssmMarginalDensityReal φ T) volume := by
  refine ⟨(measurable_lgssmMarginalDensityReal φ T).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun y ↦
    (lgssmMarginalDensityReal_pos φ T y).le), lintegral_lgssmMarginalDensityReal_eq_one]
  exact ENNReal.one_lt_top

/-- The marginal observation density `q_φ` of any LG-SSM integrates to `1`. -/
theorem integral_lgssmMarginalDensityReal_eq_one (φ : LGSSMParams n d) (T : ℕ) :
    ∫ y : Fin (T + 1) → EuclideanSpace ℝ d, lgssmMarginalDensityReal φ T y = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun y ↦ (lgssmMarginalDensityReal_pos φ T y).le)
    (measurable_lgssmMarginalDensityReal φ T).aestronglyMeasurable,
    lintegral_lgssmMarginalDensityReal_eq_one]
  simp

private lemma lgssmMarginalDensityReal_le (φ : LGSSMParams n d) (T : ℕ)
    (y : Fin (T + 1) → EuclideanSpace ℝ d) :
    lgssmMarginalDensityReal φ T y ≤
      ((2 * Real.pi) ^ (-(Fintype.card d : ℝ) / 2) * φ.V.det ^ (-(1 : ℝ) / 2)) ^ (T + 1) := by
  have hdet : 0 < φ.V.det := φ.hV.det_pos
  have hC0 : 0 ≤ ((2 * Real.pi) ^ (-(Fintype.card d : ℝ) / 2) *
      φ.V.det ^ (-(1 : ℝ) / 2)) ^ (T + 1) := by positivity
  rw [← ENNReal.ofReal_le_ofReal_iff hC0, ofReal_lgssmMarginalDensityReal]
  exact lintegral_lgssmJointDensityReal_le φ T y

private lemma exists_lower_bound_lgssmMarginalDensityReal (φ : LGSSMParams n d) (T : ℕ) :
    ∃ (c α : ℝ), 0 < c ∧ 0 ≤ α ∧ ∀ y : Fin (T + 1) → EuclideanSpace ℝ d,
      c * Real.exp (-α * ∑ t : Fin (T + 1), ‖y t‖ ^ 2) ≤ lgssmMarginalDensityReal φ T y := by
  let K : Set (Fin (T + 1) → EuclideanSpace ℝ n) :=
    Set.pi Set.univ fun _ ↦ Metric.closedBall (0 : EuclideanSpace ℝ n) 1
  have hK_compact : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 1
  have h0K : (0 : Fin (T + 1) → EuclideanSpace ℝ n) ∈ K := fun _ _ ↦ by simp
  obtain ⟨x₀, _, hx₀_min⟩ := hK_compact.exists_isMinOn ⟨0, h0K⟩
    (continuous_lgssmLatentDensityReal φ T).continuousOn
  set c_lat : ℝ := lgssmLatentDensityReal φ T x₀
  have hc_lat : 0 < c_lat := lgssmLatentDensityReal_pos φ T x₀
  set A_V : ℝ := ‖φ.V⁻¹.toEuclideanLin.toContinuousLinearMap‖
  set A_C : ℝ := ‖φ.C.toEuclideanLin.toContinuousLinearMap‖
  have hA_V : 0 ≤ A_V := norm_nonneg _
  have hA_C : 0 ≤ A_C := norm_nonneg _
  set c_V : ℝ := (2 * Real.pi) ^ (-(Fintype.card d : ℝ) / 2) * φ.V.det ^ (-(1 : ℝ) / 2)
  have hc_V : 0 < c_V := by
    have hdet : 0 < φ.V.det := φ.hV.det_pos
    positivity
  set c_obs : ℝ := (c_V * Real.exp (-(A_V * A_C ^ 2))) ^ (T + 1)
  have hc_obs : 0 < c_obs := by positivity
  have hvol_pi : (volume : Measure (Fin (T + 1) → EuclideanSpace ℝ n)) =
      Measure.pi (fun _ : Fin (T + 1) ↦ (volume : Measure (EuclideanSpace ℝ n))) := rfl
  have hvol_eq : (volume : Measure (Fin (T + 1) → EuclideanSpace ℝ n)) K =
      ∏ _t : Fin (T + 1),
        (volume : Measure (EuclideanSpace ℝ n)) (Metric.closedBall (0 : EuclideanSpace ℝ n) 1) := by
    rw [hvol_pi]
    exact Measure.pi_pi _ _
  have hball_pos :
      0 < (volume : Measure (EuclideanSpace ℝ n)) (Metric.closedBall (0 : EuclideanSpace ℝ n) 1) :=
    Metric.measure_closedBall_pos volume 0 zero_lt_one
  have hball_lt :
      (volume : Measure (EuclideanSpace ℝ n)) (Metric.closedBall (0 : EuclideanSpace ℝ n) 1) < ⊤ :=
    measure_closedBall_lt_top
  have hvol_ne_zero : (volume : Measure (Fin (T + 1) → EuclideanSpace ℝ n)) K ≠ 0 := by
    rw [hvol_eq]
    exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hball_pos.ne'
  have hvol_lt : (volume : Measure (Fin (T + 1) → EuclideanSpace ℝ n)) K < ⊤ := by
    rw [hvol_eq]
    exact ENNReal.prod_lt_top fun _ _ ↦ hball_lt
  set volK : ℝ := ((volume : Measure (Fin (T + 1) → EuclideanSpace ℝ n)) K).toReal
  have hvolK : 0 < volK := ENNReal.toReal_pos hvol_ne_zero hvol_lt.ne
  refine ⟨c_obs * c_lat * volK, A_V, by positivity, hA_V, fun y ↦ ?_⟩
  have hjoint_ge : ∀ x ∈ K,
      c_obs * c_lat * Real.exp (-A_V * ∑ t : Fin (T + 1), ‖y t‖ ^ 2) ≤
        lgssmJointDensityReal φ T x y := by
    intro x hx
    have hlat : c_lat ≤ lgssmLatentDensityReal φ T x := hx₀_min hx
    have hobs : c_obs * Real.exp (-A_V * ∑ t : Fin (T + 1), ‖y t‖ ^ 2) ≤
        lgssmObsCondDensityReal φ T x y := by
      rw [lgssmObsCondDensityReal_def, Finset.mul_sum, Real.exp_sum]
      have hfactor : ∀ t : Fin (T + 1),
          c_V * Real.exp (-(A_V * A_C ^ 2)) * Real.exp (-A_V * ‖y t‖ ^ 2) ≤
            TauCeti.Probability.multivariateGaussianPDFReal
              (φ.C.toEuclideanLin (x t)) φ.V (y t) := by
        intro t
        have hdef := congr_fun
          (TauCeti.Probability.multivariateGaussianPDFReal_def (φ.C.toEuclideanLin (x t)) φ.V)
          (y t)
        rw [hdef]
        set v : EuclideanSpace ℝ d := y t - φ.C.toEuclideanLin (x t)
        have hxt : ‖x t‖ ≤ 1 := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hx t (Set.mem_univ t)
        have hCx : ‖φ.C.toEuclideanLin (x t)‖ ≤ A_C := by
          calc
            ‖φ.C.toEuclideanLin (x t)‖
              = ‖φ.C.toEuclideanLin.toContinuousLinearMap (x t)‖ := rfl
            _ ≤ A_C * ‖x t‖ := φ.C.toEuclideanLin.toContinuousLinearMap.le_opNorm (x t)
            _ ≤ A_C * 1 := mul_le_mul_of_nonneg_left hxt hA_C
            _ = A_C := mul_one _
        have hv : ‖v‖ ≤ ‖y t‖ + A_C := by
          calc
            ‖v‖ = ‖y t - φ.C.toEuclideanLin (x t)‖ := rfl
            _ ≤ ‖y t‖ + ‖φ.C.toEuclideanLin (x t)‖ := norm_sub_le _ _
            _ ≤ ‖y t‖ + A_C := add_le_add le_rfl hCx
        have hv_sq : ‖v‖ ^ 2 ≤ 2 * ‖y t‖ ^ 2 + 2 * A_C ^ 2 := by
          nlinarith [sq_nonneg (‖y t‖ - A_C), norm_nonneg v, norm_nonneg (y t)]
        have hinner : ⟪v, φ.V⁻¹.toEuclideanLin v⟫ ≤ A_V * ‖v‖ ^ 2 := by
          calc
            ⟪v, φ.V⁻¹.toEuclideanLin v⟫
              ≤ ‖v‖ * ‖φ.V⁻¹.toEuclideanLin v‖ := real_inner_le_norm _ _
            _ = ‖v‖ * ‖φ.V⁻¹.toEuclideanLin.toContinuousLinearMap v‖ := rfl
            _ ≤ ‖v‖ * (A_V * ‖v‖) :=
              mul_le_mul_of_nonneg_left
                (φ.V⁻¹.toEuclideanLin.toContinuousLinearMap.le_opNorm v) (norm_nonneg v)
            _ = A_V * ‖v‖ ^ 2 := by ring
        have hexp_arg : -(A_V * A_C ^ 2) + (-A_V * ‖y t‖ ^ 2) ≤
            -⟪v, φ.V⁻¹.toEuclideanLin v⟫ / 2 := by
          nlinarith
        calc
          c_V * Real.exp (-(A_V * A_C ^ 2)) * Real.exp (-A_V * ‖y t‖ ^ 2)
            = c_V * Real.exp (-(A_V * A_C ^ 2) + (-A_V * ‖y t‖ ^ 2)) := by
              rw [mul_assoc, ← Real.exp_add]
          _ ≤ c_V * Real.exp (-⟪v, φ.V⁻¹.toEuclideanLin v⟫ / 2) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_arg) hc_V.le
      calc
        c_obs * ∏ t : Fin (T + 1), Real.exp (-A_V * ‖y t‖ ^ 2)
          = (∏ _t : Fin (T + 1), (c_V * Real.exp (-(A_V * A_C ^ 2)))) *
              ∏ t : Fin (T + 1), Real.exp (-A_V * ‖y t‖ ^ 2) := by
            simp [c_obs]
        _ = ∏ t : Fin (T + 1),
              (c_V * Real.exp (-(A_V * A_C ^ 2)) * Real.exp (-A_V * ‖y t‖ ^ 2)) := by
            rw [← Finset.prod_mul_distrib]
        _ ≤ ∏ t : Fin (T + 1),
              TauCeti.Probability.multivariateGaussianPDFReal
                (φ.C.toEuclideanLin (x t)) φ.V (y t) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) (fun t _ ↦ hfactor t)
    rw [lgssmJointDensityReal_def]
    calc
      c_obs * c_lat * Real.exp (-A_V * ∑ t : Fin (T + 1), ‖y t‖ ^ 2)
        = c_obs * Real.exp (-A_V * ∑ t : Fin (T + 1), ‖y t‖ ^ 2) * c_lat := by ring
      _ ≤ lgssmObsCondDensityReal φ T x y * lgssmLatentDensityReal φ T x :=
        mul_le_mul hobs hlat hc_lat.le (lgssmObsCondDensityReal_nonneg φ T x y)
  have hofReal :
      ENNReal.ofReal (c_obs * c_lat * volK * Real.exp (-A_V * ∑ t : Fin (T + 1), ‖y t‖ ^ 2)) ≤
        ENNReal.ofReal (lgssmMarginalDensityReal φ T y) := by
    rw [ofReal_lgssmMarginalDensityReal]
    have hmul :
        ENNReal.ofReal (c_obs * c_lat * volK * Real.exp (-A_V * ∑ t : Fin (T + 1), ‖y t‖ ^ 2)) =
          ENNReal.ofReal (c_obs * c_lat * Real.exp (-A_V * ∑ t : Fin (T + 1), ‖y t‖ ^ 2)) *
            (volume : Measure (Fin (T + 1) → EuclideanSpace ℝ n)) K := by
      have hre : c_obs * c_lat * volK * Real.exp (-A_V * ∑ t : Fin (T + 1), ‖y t‖ ^ 2) =
          (c_obs * c_lat * Real.exp (-A_V * ∑ t : Fin (T + 1), ‖y t‖ ^ 2)) * volK := by ring
      rw [hre, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hvol_lt.ne]
    calc
      ENNReal.ofReal (c_obs * c_lat * volK * Real.exp (-A_V * ∑ t : Fin (T + 1), ‖y t‖ ^ 2))
        = ∫⁻ _x in K,
            ENNReal.ofReal (c_obs * c_lat * Real.exp (-A_V * ∑ t : Fin (T + 1), ‖y t‖ ^ 2)) := by
          rw [hmul, setLIntegral_const]
      _ ≤ ∫⁻ x in K, ENNReal.ofReal (lgssmJointDensityReal φ T x y) :=
          setLIntegral_mono' hK_compact.measurableSet fun x hx ↦
            ENNReal.ofReal_le_ofReal (hjoint_ge x hx)
      _ ≤ ∫⁻ x, ENNReal.ofReal (lgssmJointDensityReal φ T x y) :=
          setLIntegral_le_lintegral K _
  exact (ENNReal.ofReal_le_ofReal_iff (lgssmMarginalDensityReal_pos φ T y).le).mp hofReal

private lemma exists_abs_log_lgssmMarginalDensityReal_le (φ : LGSSMParams n d) (T : ℕ) :
    ∃ (M₁ M₂ : ℝ), 0 ≤ M₁ ∧ 0 ≤ M₂ ∧ ∀ y : Fin (T + 1) → EuclideanSpace ℝ d,
      |Real.log (lgssmMarginalDensityReal φ T y)| ≤ M₁ + M₂ * ∑ t : Fin (T + 1), ‖y t‖ ^ 2 := by
  obtain ⟨c, α, hc, hα, hlo⟩ := exists_lower_bound_lgssmMarginalDensityReal φ T
  set C_V : ℝ := ((2 * Real.pi) ^ (-(Fintype.card d : ℝ) / 2) *
    φ.V.det ^ (-(1 : ℝ) / 2)) ^ (T + 1)
  refine ⟨|Real.log C_V| + |Real.log c|, α, by positivity, hα, fun y ↦ ?_⟩
  have hpos := lgssmMarginalDensityReal_pos φ T y
  have hhi_log : Real.log (lgssmMarginalDensityReal φ T y) ≤ Real.log C_V :=
    Real.log_le_log hpos (lgssmMarginalDensityReal_le φ T y)
  have hlo_log : Real.log c - α * ∑ t : Fin (T + 1), ‖y t‖ ^ 2 ≤
      Real.log (lgssmMarginalDensityReal φ T y) := by
    have h1 := Real.log_le_log (by positivity) (hlo y)
    rw [Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp] at h1
    linarith
  have hsum_nonneg : 0 ≤ α * ∑ t : Fin (T + 1), ‖y t‖ ^ 2 :=
    mul_nonneg hα (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [abs_le]
  constructor
  · linarith [neg_abs_le (Real.log c), abs_nonneg (Real.log C_V)]
  · linarith [le_abs_self (Real.log C_V), abs_nonneg (Real.log c)]

private lemma lintegral_sq_norm_mul_multivariateGaussianPDFReal_zero_lt_top {ι : Type*}
    [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    ∫⁻ w : EuclideanSpace ℝ ι,
      ENNReal.ofReal (‖w‖ ^ 2 * TauCeti.Probability.multivariateGaussianPDFReal 0 S w) < ⊤ := by
  have hmem : MemLp (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) 2
      (ProbabilityTheory.multivariateGaussian 0 S) :=
    ProbabilityTheory.IsGaussian.memLp_two_id
  have hint : Integrable (fun w : EuclideanSpace ℝ ι ↦ ‖w‖ ^ 2)
      (ProbabilityTheory.multivariateGaussian 0 S) :=
    hmem.norm.integrable_sq
  have hfin : ∫⁻ w : EuclideanSpace ℝ ι, ENNReal.ofReal (‖w‖ ^ 2)
      ∂(ProbabilityTheory.multivariateGaussian 0 S) < ⊤ := by
    have h := hint.hasFiniteIntegral
    rwa [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun w ↦ sq_nonneg ‖w‖)] at h
  have hmeas_sq : Measurable (fun w : EuclideanSpace ℝ ι ↦ ENNReal.ofReal (‖w‖ ^ 2)) :=
    ENNReal.measurable_ofReal.comp (continuous_norm.pow 2).measurable
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS 0,
    lintegral_withDensity_eq_lintegral_mul _
      (TauCeti.Probability.measurable_multivariateGaussianPDF 0 S) hmeas_sq] at hfin
  have heq : (fun w : EuclideanSpace ℝ ι ↦
      ENNReal.ofReal (‖w‖ ^ 2 * TauCeti.Probability.multivariateGaussianPDFReal 0 S w)) =
      fun w ↦ TauCeti.Probability.multivariateGaussianPDF 0 S w * ENNReal.ofReal (‖w‖ ^ 2) := by
    ext w
    rw [TauCeti.Probability.multivariateGaussianPDF_def, mul_comm,
      ENNReal.ofReal_mul (TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _)]
  rwa [heq]

private lemma lintegral_sq_norm_mul_multivariateGaussianPDFReal_le {ι : Type*}
    [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (m : EuclideanSpace ℝ ι) :
    ∫⁻ z : EuclideanSpace ℝ ι,
        ENNReal.ofReal (‖z‖ ^ 2 * TauCeti.Probability.multivariateGaussianPDFReal m S z) ≤
      ENNReal.ofReal (2 * ‖m‖ ^ 2) +
        2 * ∫⁻ w : EuclideanSpace ℝ ι,
          ENNReal.ofReal (‖w‖ ^ 2 * TauCeti.Probability.multivariateGaussianPDFReal 0 S w) := by
  have hshift := lintegral_add_right_eq_self
    (μ := (volume : Measure (EuclideanSpace ℝ ι)))
    (fun z : EuclideanSpace ℝ ι ↦
      ENNReal.ofReal (‖z‖ ^ 2 * TauCeti.Probability.multivariateGaussianPDFReal m S z)) m
  rw [← hshift]
  have hpdf : ∀ w : EuclideanSpace ℝ ι,
      TauCeti.Probability.multivariateGaussianPDFReal m S (w + m) =
        TauCeti.Probability.multivariateGaussianPDFReal 0 S w := by
    intro w
    have h1 := congr_fun (TauCeti.Probability.multivariateGaussianPDFReal_def m S) (w + m)
    have h2 := congr_fun (TauCeti.Probability.multivariateGaussianPDFReal_def 0 S) w
    rw [h1, h2]
    simp
  have hpw : ∀ w : EuclideanSpace ℝ ι,
      ENNReal.ofReal (‖w + m‖ ^ 2 * TauCeti.Probability.multivariateGaussianPDFReal m S (w + m)) ≤
        ENNReal.ofReal (2 * ‖m‖ ^ 2) *
          ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal 0 S w) +
        2 * ENNReal.ofReal (‖w‖ ^ 2 * TauCeti.Probability.multivariateGaussianPDFReal 0 S w) := by
    intro w
    have h0 := TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 S w
    have h2 : (2 : ℝ≥0∞) *
        ENNReal.ofReal (‖w‖ ^ 2 * TauCeti.Probability.multivariateGaussianPDFReal 0 S w) =
        ENNReal.ofReal (2 * (‖w‖ ^ 2 *
          TauCeti.Probability.multivariateGaussianPDFReal 0 S w)) := by
      rw [ENNReal.ofReal_mul (by norm_num)]; norm_num
    rw [hpdf w, ← ENNReal.ofReal_mul (by positivity), h2,
      ← ENNReal.ofReal_add (mul_nonneg (by positivity) h0)
        (mul_nonneg (by norm_num) (mul_nonneg (by positivity) h0))]
    apply ENNReal.ofReal_le_ofReal
    have hnorm : ‖w + m‖ ^ 2 ≤ 2 * ‖m‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
      nlinarith [norm_add_le w m, sq_nonneg (‖w‖ - ‖m‖), norm_nonneg (w + m)]
    nlinarith
  have hmeas0 : Measurable (fun w : EuclideanSpace ℝ ι ↦
      ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal 0 S w)) :=
    ENNReal.measurable_ofReal.comp
      (TauCeti.Probability.measurable_multivariateGaussianPDFReal 0 S)
  have hmeas1 : Measurable (fun w : EuclideanSpace ℝ ι ↦
      ENNReal.ofReal (2 * ‖m‖ ^ 2) *
        ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal 0 S w)) :=
    measurable_const.mul hmeas0
  have hmeas2 : Measurable (fun w : EuclideanSpace ℝ ι ↦
      ENNReal.ofReal (‖w‖ ^ 2 * TauCeti.Probability.multivariateGaussianPDFReal 0 S w)) :=
    ENNReal.measurable_ofReal.comp
      ((continuous_norm.pow 2).measurable.mul
        (TauCeti.Probability.measurable_multivariateGaussianPDFReal 0 S))
  calc
    ∫⁻ w, ENNReal.ofReal
        (‖w + m‖ ^ 2 * TauCeti.Probability.multivariateGaussianPDFReal m S (w + m))
      ≤ ∫⁻ w, (ENNReal.ofReal (2 * ‖m‖ ^ 2) *
          ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal 0 S w) +
          2 * ENNReal.ofReal (‖w‖ ^ 2 *
            TauCeti.Probability.multivariateGaussianPDFReal 0 S w)) :=
        lintegral_mono hpw
    _ = (∫⁻ w, ENNReal.ofReal (2 * ‖m‖ ^ 2) *
          ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal 0 S w)) +
        ∫⁻ w, 2 * ENNReal.ofReal (‖w‖ ^ 2 *
          TauCeti.Probability.multivariateGaussianPDFReal 0 S w) :=
        lintegral_add_left hmeas1 _
    _ = ENNReal.ofReal (2 * ‖m‖ ^ 2) * 1 +
        2 * ∫⁻ w, ENNReal.ofReal (‖w‖ ^ 2 *
          TauCeti.Probability.multivariateGaussianPDFReal 0 S w) := by
        rw [lintegral_const_mul _ hmeas0,
          lintegral_multivariateGaussianPDFReal_eq_one hS 0,
          lintegral_const_mul _ hmeas2]
    _ = ENNReal.ofReal (2 * ‖m‖ ^ 2) +
        2 * ∫⁻ w, ENNReal.ofReal (‖w‖ ^ 2 *
          TauCeti.Probability.multivariateGaussianPDFReal 0 S w) := by rw [mul_one]

private lemma lintegral_sq_norm_mul_lgssmLatentDensityReal_lt_top (φ : LGSSMParams n d) (T : ℕ) :
    ∀ t : Fin (T + 1),
      ∫⁻ x : Fin (T + 1) → EuclideanSpace ℝ n,
        ENNReal.ofReal (‖x t‖ ^ 2 * lgssmLatentDensityReal φ T x) < ⊤ := by
  induction T with
  | zero =>
    intro t
    have ht : t = 0 := Fin.eq_zero t
    subst ht
    have hmp := measurePreserving_funUnique (volume : Measure (EuclideanSpace ℝ n)) (Fin 1)
    have hvol : (volume : Measure (Fin 1 → EuclideanSpace ℝ n)) =
        Measure.pi (fun _ : Fin 1 ↦ (volume : Measure (EuclideanSpace ℝ n))) := rfl
    rw [hvol]
    have heq : (fun x : Fin 1 → EuclideanSpace ℝ n ↦
        ENNReal.ofReal (‖x 0‖ ^ 2 * lgssmLatentDensityReal φ 0 x)) =
        fun x ↦ ENNReal.ofReal
          (‖MeasurableEquiv.funUnique (Fin 1) (EuclideanSpace ℝ n) x‖ ^ 2 *
            TauCeti.Probability.multivariateGaussianPDFReal 0 φ.W₀
              (MeasurableEquiv.funUnique (Fin 1) (EuclideanSpace ℝ n) x)) := by
      ext x
      rw [lgssmLatentDensityReal_def]
      simp [MeasurableEquiv.funUnique]
    rw [heq]
    have hlint := hmp.lintegral_comp
      (f := fun z ↦ ENNReal.ofReal
        (‖z‖ ^ 2 * TauCeti.Probability.multivariateGaussianPDFReal 0 φ.W₀ z))
      (ENNReal.measurable_ofReal.comp ((continuous_norm.pow 2).measurable.mul
        (TauCeti.Probability.measurable_multivariateGaussianPDFReal 0 φ.W₀)))
    exact hlint.trans_lt (lintegral_sq_norm_mul_multivariateGaussianPDFReal_zero_lt_top φ.hW₀)
  | succ T ih =>
    intro t
    let e := MeasurableEquiv.piFinSuccAbove
      (fun _ : Fin (T + 2) ↦ EuclideanSpace ℝ n) (Fin.last (T + 1))
    have hmp := (measurePreserving_piFinSuccAbove
      (fun _ : Fin (T + 2) ↦ (volume : Measure (EuclideanSpace ℝ n))) (Fin.last (T + 1))).symm
    have hvol : (volume : Measure (Fin (T + 2) → EuclideanSpace ℝ n)) =
        Measure.pi (fun _ : Fin (T + 2) ↦ (volume : Measure (EuclideanSpace ℝ n))) := rfl
    have hcomp := hmp.lintegral_comp
      (f := fun x ↦ ENNReal.ofReal (‖x t‖ ^ 2 * lgssmLatentDensityReal φ (T + 1) x))
      (ENNReal.measurable_ofReal.comp
        (((continuous_norm.comp (continuous_apply t)).pow 2).mul
          (continuous_lgssmLatentDensityReal φ (T + 1))).measurable)
    rw [hvol, ← hcomp]
    change ∫⁻ p, ENNReal.ofReal (‖e.symm p t‖ ^ 2 * lgssmLatentDensityReal φ (T + 1) (e.symm p))
      ∂(volume.prod (Measure.pi fun _ : Fin (T + 1) ↦ volume)) < ⊤
    have hF : Continuous (fun v : EuclideanSpace ℝ n ↦ φ.F.toEuclideanLin v) :=
      φ.F.toEuclideanLin.continuous_of_finiteDimensional
    refine Fin.lastCases ?_ ?_ t
    · have hcomp_eq : (fun p : EuclideanSpace ℝ n × (Fin (T + 1) → EuclideanSpace ℝ n) ↦
          ENNReal.ofReal (‖e.symm p (Fin.last (T + 1))‖ ^ 2 *
            lgssmLatentDensityReal φ (T + 1) (e.symm p))) =
          fun p ↦ ENNReal.ofReal (lgssmLatentDensityReal φ T p.2) *
            ENNReal.ofReal (‖p.1‖ ^ 2 * TauCeti.Probability.multivariateGaussianPDFReal
              (φ.F.toEuclideanLin (p.2 (Fin.last T))) φ.W p.1) := by
        ext ⟨z, x'⟩
        rw [lgssmLatentDensityReal_piFinSuccAbove, ← ENNReal.ofReal_mul
          (lgssmLatentDensityReal_nonneg φ T x')]
        have hlast : e.symm (z, x') (Fin.last (T + 1)) = z := by simp [e]
        rw [hlast]
        congr 1
        ring
      rw [hcomp_eq]
      have hmeas : Measurable (fun p : EuclideanSpace ℝ n × (Fin (T + 1) → EuclideanSpace ℝ n) ↦
          ENNReal.ofReal (lgssmLatentDensityReal φ T p.2) *
            ENNReal.ofReal (‖p.1‖ ^ 2 * TauCeti.Probability.multivariateGaussianPDFReal
              (φ.F.toEuclideanLin (p.2 (Fin.last T))) φ.W p.1)) := by
        refine (ENNReal.measurable_ofReal.comp
          ((continuous_lgssmLatentDensityReal φ T).comp continuous_snd).measurable).mul ?_
        exact ENNReal.measurable_ofReal.comp
          (((continuous_norm.comp continuous_fst).pow 2).mul
            ((continuous_multivariateGaussianPDFReal_uncurry φ.W).comp
              ((hF.comp ((continuous_apply (Fin.last T)).comp continuous_snd)).prodMk
                continuous_fst))).measurable
      rw [lintegral_prod_symm _ hmeas.aemeasurable]
      set M_W : ℝ≥0∞ := ∫⁻ w : EuclideanSpace ℝ n,
        ENNReal.ofReal (‖w‖ ^ 2 * TauCeti.Probability.multivariateGaussianPDFReal 0 φ.W w)
      have hM_W : M_W < ⊤ := lintegral_sq_norm_mul_multivariateGaussianPDFReal_zero_lt_top φ.hW
      set A_F : ℝ := ‖φ.F.toEuclideanLin.toContinuousLinearMap‖
      have hinner : ∀ x' : Fin (T + 1) → EuclideanSpace ℝ n,
          (∫⁻ z : EuclideanSpace ℝ n,
            ENNReal.ofReal (lgssmLatentDensityReal φ T x') *
              ENNReal.ofReal (‖z‖ ^ 2 * TauCeti.Probability.multivariateGaussianPDFReal
                (φ.F.toEuclideanLin (x' (Fin.last T))) φ.W z)) ≤
          ENNReal.ofReal (2 * A_F ^ 2) *
            ENNReal.ofReal (‖x' (Fin.last T)‖ ^ 2 * lgssmLatentDensityReal φ T x') +
          (2 * M_W) * ENNReal.ofReal (lgssmLatentDensityReal φ T x') := by
        intro x'
        have hmeas_z : Measurable (fun z : EuclideanSpace ℝ n ↦
            ENNReal.ofReal (‖z‖ ^ 2 * TauCeti.Probability.multivariateGaussianPDFReal
              (φ.F.toEuclideanLin (x' (Fin.last T))) φ.W z)) :=
          ENNReal.measurable_ofReal.comp ((continuous_norm.pow 2).measurable.mul
            (TauCeti.Probability.measurable_multivariateGaussianPDFReal _ φ.W))
        rw [lintegral_const_mul _ hmeas_z]
        have hle := lintegral_sq_norm_mul_multivariateGaussianPDFReal_le φ.hW
          (φ.F.toEuclideanLin (x' (Fin.last T)))
        have hFn : 2 * ‖φ.F.toEuclideanLin (x' (Fin.last T))‖ ^ 2 ≤
            2 * A_F ^ 2 * ‖x' (Fin.last T)‖ ^ 2 := by
          have h1 : ‖φ.F.toEuclideanLin (x' (Fin.last T))‖ ≤ A_F * ‖x' (Fin.last T)‖ :=
            φ.F.toEuclideanLin.toContinuousLinearMap.le_opNorm _
          nlinarith [norm_nonneg (φ.F.toEuclideanLin (x' (Fin.last T))),
            mul_nonneg (norm_nonneg (φ.F.toEuclideanLin.toContinuousLinearMap))
              (norm_nonneg (x' (Fin.last T)))]
        calc
          ENNReal.ofReal (lgssmLatentDensityReal φ T x') *
              ∫⁻ z, ENNReal.ofReal (‖z‖ ^ 2 * TauCeti.Probability.multivariateGaussianPDFReal
                (φ.F.toEuclideanLin (x' (Fin.last T))) φ.W z)
            ≤ ENNReal.ofReal (lgssmLatentDensityReal φ T x') *
                (ENNReal.ofReal (2 * ‖φ.F.toEuclideanLin (x' (Fin.last T))‖ ^ 2) + 2 * M_W) := by
              gcongr
          _ ≤ ENNReal.ofReal (lgssmLatentDensityReal φ T x') *
                (ENNReal.ofReal (2 * A_F ^ 2 * ‖x' (Fin.last T)‖ ^ 2) + 2 * M_W) := by
              gcongr
          _ = ENNReal.ofReal (2 * A_F ^ 2) *
                ENNReal.ofReal (‖x' (Fin.last T)‖ ^ 2 * lgssmLatentDensityReal φ T x') +
              (2 * M_W) * ENNReal.ofReal (lgssmLatentDensityReal φ T x') := by
              rw [mul_add, ← ENNReal.ofReal_mul (lgssmLatentDensityReal_nonneg φ T x'),
                ← ENNReal.ofReal_mul (by positivity), mul_comm (ENNReal.ofReal _) (2 * M_W)]
              congr 2
              ring
      have hmeas_sq_lat : Measurable (fun x' : Fin (T + 1) → EuclideanSpace ℝ n ↦
          ENNReal.ofReal (‖x' (Fin.last T)‖ ^ 2 * lgssmLatentDensityReal φ T x')) :=
        ENNReal.measurable_ofReal.comp
          (((continuous_norm.comp (continuous_apply (Fin.last T))).pow 2).mul
            (continuous_lgssmLatentDensityReal φ T)).measurable
      have hmeas_a : Measurable (fun x' : Fin (T + 1) → EuclideanSpace ℝ n ↦
          ENNReal.ofReal (2 * A_F ^ 2) *
            ENNReal.ofReal (‖x' (Fin.last T)‖ ^ 2 * lgssmLatentDensityReal φ T x')) :=
        measurable_const.mul hmeas_sq_lat
      have hmeas_lat : Measurable (fun x' : Fin (T + 1) → EuclideanSpace ℝ n ↦
          ENNReal.ofReal (lgssmLatentDensityReal φ T x')) :=
        ENNReal.measurable_ofReal.comp (continuous_lgssmLatentDensityReal φ T).measurable
      calc
        ∫⁻ x', ∫⁻ z, ENNReal.ofReal (lgssmLatentDensityReal φ T x') *
            ENNReal.ofReal (‖z‖ ^ 2 * TauCeti.Probability.multivariateGaussianPDFReal
              (φ.F.toEuclideanLin (x' (Fin.last T))) φ.W z)
          ≤ ∫⁻ x', (ENNReal.ofReal (2 * A_F ^ 2) *
              ENNReal.ofReal (‖x' (Fin.last T)‖ ^ 2 * lgssmLatentDensityReal φ T x') +
              (2 * M_W) * ENNReal.ofReal (lgssmLatentDensityReal φ T x')) :=
            lintegral_mono hinner
        _ = (∫⁻ x', ENNReal.ofReal (2 * A_F ^ 2) *
              ENNReal.ofReal (‖x' (Fin.last T)‖ ^ 2 * lgssmLatentDensityReal φ T x')) +
            ∫⁻ x', (2 * M_W) * ENNReal.ofReal (lgssmLatentDensityReal φ T x') :=
            lintegral_add_left hmeas_a _
        _ = ENNReal.ofReal (2 * A_F ^ 2) *
              (∫⁻ x', ENNReal.ofReal (‖x' (Fin.last T)‖ ^ 2 * lgssmLatentDensityReal φ T x')) +
            (2 * M_W) * 1 := by
            rw [lintegral_const_mul _ hmeas_sq_lat, lintegral_const_mul _ hmeas_lat,
              lintegral_lgssmLatentDensityReal_eq_one φ T]
        _ < ⊤ := ENNReal.add_lt_top.mpr
            ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ih (Fin.last T)),
              by rw [mul_one]; exact ENNReal.mul_lt_top (by norm_num) hM_W⟩
    · intro t'
      have hcomp_eq : (fun p : EuclideanSpace ℝ n × (Fin (T + 1) → EuclideanSpace ℝ n) ↦
          ENNReal.ofReal (‖e.symm p t'.castSucc‖ ^ 2 *
            lgssmLatentDensityReal φ (T + 1) (e.symm p))) =
          fun p ↦ ENNReal.ofReal (‖p.2 t'‖ ^ 2 * lgssmLatentDensityReal φ T p.2) *
            ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal
              (φ.F.toEuclideanLin (p.2 (Fin.last T))) φ.W p.1) := by
        ext ⟨z, x'⟩
        rw [lgssmLatentDensityReal_piFinSuccAbove,
          ← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (lgssmLatentDensityReal_nonneg φ T x'))]
        have ht' : e.symm (z, x') t'.castSucc = x' t' := by simp [e]
        rw [ht', mul_assoc]
      rw [hcomp_eq]
      have hmeas : Measurable (fun p : EuclideanSpace ℝ n × (Fin (T + 1) → EuclideanSpace ℝ n) ↦
          ENNReal.ofReal (‖p.2 t'‖ ^ 2 * lgssmLatentDensityReal φ T p.2) *
            ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal
              (φ.F.toEuclideanLin (p.2 (Fin.last T))) φ.W p.1)) := by
        refine (ENNReal.measurable_ofReal.comp
          (((continuous_norm.comp ((continuous_apply t').comp continuous_snd)).pow 2).mul
            ((continuous_lgssmLatentDensityReal φ T).comp continuous_snd)).measurable).mul ?_
        exact ENNReal.measurable_ofReal.comp
          ((continuous_multivariateGaussianPDFReal_uncurry φ.W).comp
            ((hF.comp ((continuous_apply (Fin.last T)).comp continuous_snd)).prodMk
              continuous_fst)).measurable
      rw [lintegral_prod_symm _ hmeas.aemeasurable]
      have hinner : ∀ x' : Fin (T + 1) → EuclideanSpace ℝ n,
          ∫⁻ z : EuclideanSpace ℝ n,
            ENNReal.ofReal (‖x' t'‖ ^ 2 * lgssmLatentDensityReal φ T x') *
              ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal
                (φ.F.toEuclideanLin (x' (Fin.last T))) φ.W z) =
            ENNReal.ofReal (‖x' t'‖ ^ 2 * lgssmLatentDensityReal φ T x') := by
        intro x'
        have hmeas_z : Measurable (fun z : EuclideanSpace ℝ n ↦
            ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal
              (φ.F.toEuclideanLin (x' (Fin.last T))) φ.W z)) :=
          ENNReal.measurable_ofReal.comp
            (TauCeti.Probability.measurable_multivariateGaussianPDFReal _ φ.W)
        rw [lintegral_const_mul _ hmeas_z,
          lintegral_multivariateGaussianPDFReal_eq_one φ.hW, mul_one]
      simp_rw [hinner]
      exact ih t'

private lemma integrable_sq_norm_mul_lgssmMarginalDensityReal (φ : LGSSMParams n d) (T : ℕ)
    (t : Fin (T + 1)) :
    Integrable (fun y : Fin (T + 1) → EuclideanSpace ℝ d ↦
      ‖y t‖ ^ 2 * lgssmMarginalDensityReal φ T y) volume := by
  have hmeas_y : Measurable (fun y : Fin (T + 1) → EuclideanSpace ℝ d ↦
      ‖y t‖ ^ 2 * lgssmMarginalDensityReal φ T y) :=
    ((continuous_norm.comp (continuous_apply t)).pow 2).measurable.mul
      (measurable_lgssmMarginalDensityReal φ T)
  refine ⟨hmeas_y.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun y ↦
    mul_nonneg (sq_nonneg _) (lgssmMarginalDensityReal_pos φ T y).le)]
  have hstep1 : ∀ y : Fin (T + 1) → EuclideanSpace ℝ d,
      ENNReal.ofReal (‖y t‖ ^ 2 * lgssmMarginalDensityReal φ T y) =
        ∫⁻ x, ENNReal.ofReal (‖y t‖ ^ 2 * lgssmJointDensityReal φ T x y) := by
    intro y
    have hmeas_x : Measurable (fun x : Fin (T + 1) → EuclideanSpace ℝ n ↦
        ENNReal.ofReal (lgssmJointDensityReal φ T x y)) :=
      ENNReal.measurable_ofReal.comp
        ((continuous_lgssmJointDensityReal_uncurry φ T).comp
          (continuous_id.prodMk continuous_const)).measurable
    rw [ENNReal.ofReal_mul (sq_nonneg _), ofReal_lgssmMarginalDensityReal,
      ← lintegral_const_mul _ hmeas_x]
    congr 1
    ext x
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
  simp_rw [hstep1]
  have hmeas_swap : Measurable (fun p :
      (Fin (T + 1) → EuclideanSpace ℝ d) × (Fin (T + 1) → EuclideanSpace ℝ n) ↦
        ENNReal.ofReal (‖p.1 t‖ ^ 2 * lgssmJointDensityReal φ T p.2 p.1)) :=
    ENNReal.measurable_ofReal.comp
      (((continuous_norm.comp ((continuous_apply t).comp continuous_fst)).pow 2).mul
        ((continuous_lgssmJointDensityReal_uncurry φ T).comp continuous_swap)).measurable
  rw [lintegral_lintegral_swap hmeas_swap.aemeasurable]
  set M_V : ℝ≥0∞ := ∫⁻ w : EuclideanSpace ℝ d,
    ENNReal.ofReal (‖w‖ ^ 2 * TauCeti.Probability.multivariateGaussianPDFReal 0 φ.V w)
  have hM_V : M_V < ⊤ := lintegral_sq_norm_mul_multivariateGaussianPDFReal_zero_lt_top φ.hV
  set A_C : ℝ := ‖φ.C.toEuclideanLin.toContinuousLinearMap‖
  have hinner : ∀ x : Fin (T + 1) → EuclideanSpace ℝ n,
      (∫⁻ y : Fin (T + 1) → EuclideanSpace ℝ d,
        ENNReal.ofReal (‖y t‖ ^ 2 * lgssmJointDensityReal φ T x y)) ≤
      ENNReal.ofReal (2 * A_C ^ 2) *
        ENNReal.ofReal (‖x t‖ ^ 2 * lgssmLatentDensityReal φ T x) +
      (2 * M_V) * ENNReal.ofReal (lgssmLatentDensityReal φ T x) := by
    intro x
    let g : Fin (T + 1) → EuclideanSpace ℝ d → ℝ≥0∞ := fun s z ↦
      if s = t then
        ENNReal.ofReal (‖z‖ ^ 2 *
          TauCeti.Probability.multivariateGaussianPDFReal (φ.C.toEuclideanLin (x s)) φ.V z)
      else
        ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal
          (φ.C.toEuclideanLin (x s)) φ.V z)
    have hsplit : (fun y : Fin (T + 1) → EuclideanSpace ℝ d ↦
        ENNReal.ofReal (‖y t‖ ^ 2 * lgssmJointDensityReal φ T x y)) =
        fun y ↦ ENNReal.ofReal (lgssmLatentDensityReal φ T x) * ∏ s : Fin (T + 1), g s (y s) := by
      ext y
      rw [lgssmJointDensityReal_def, show ‖y t‖ ^ 2 * (lgssmObsCondDensityReal φ T x y *
          lgssmLatentDensityReal φ T x) =
          lgssmLatentDensityReal φ T x * (‖y t‖ ^ 2 * lgssmObsCondDensityReal φ T x y) by ring,
        ENNReal.ofReal_mul (lgssmLatentDensityReal_nonneg φ T x)]
      congr 1
      rw [lgssmObsCondDensityReal_def, ENNReal.ofReal_mul (sq_nonneg _),
        ENNReal.ofReal_prod_of_nonneg fun _ _ ↦
          TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _]
      have hprod_g : ∏ s : Fin (T + 1), g s (y s) =
          ENNReal.ofReal (‖y t‖ ^ 2) *
            ∏ s : Fin (T + 1), ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal
              (φ.C.toEuclideanLin (x s)) φ.V (y s)) := by
        rw [← Finset.mul_prod_erase Finset.univ (fun s ↦ g s (y s)) (Finset.mem_univ t),
          ← Finset.mul_prod_erase Finset.univ
            (fun s ↦ ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal
              (φ.C.toEuclideanLin (x s)) φ.V (y s))) (Finset.mem_univ t)]
        have hgt : g t (y t) = ENNReal.ofReal (‖y t‖ ^ 2) *
            ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal
              (φ.C.toEuclideanLin (x t)) φ.V (y t)) := by
          simp [g, ENNReal.ofReal_mul (sq_nonneg _)]
        have hrest : ∏ s ∈ Finset.univ.erase t, g s (y s) =
            ∏ s ∈ Finset.univ.erase t, ENNReal.ofReal
              (TauCeti.Probability.multivariateGaussianPDFReal
                (φ.C.toEuclideanLin (x s)) φ.V (y s)) := by
          refine Finset.prod_congr rfl fun s hs ↦ ?_
          have hne : s ≠ t := Finset.ne_of_mem_erase hs
          simp [g, hne]
        rw [hgt, hrest, mul_assoc]
      exact hprod_g.symm
    have hmeas_g : ∀ s : Fin (T + 1), Measurable (g s) := by
      intro s
      by_cases hst : s = t
      · simp only [g, hst, ↓reduceIte]
        exact ENNReal.measurable_ofReal.comp ((continuous_norm.pow 2).measurable.mul
          (TauCeti.Probability.measurable_multivariateGaussianPDFReal _ φ.V))
      · simp only [g, hst, ↓reduceIte]
        exact ENNReal.measurable_ofReal.comp
          (TauCeti.Probability.measurable_multivariateGaussianPDFReal _ φ.V)
    have hmeas_prod : Measurable (fun y : Fin (T + 1) → EuclideanSpace ℝ d ↦
        ∏ s : Fin (T + 1), g s (y s)) :=
      Finset.measurable_prod _ fun s _ ↦ (hmeas_g s).comp (measurable_pi_apply s)
    have hvol : (volume : Measure (Fin (T + 1) → EuclideanSpace ℝ d)) =
        Measure.pi (fun _ : Fin (T + 1) ↦ (volume : Measure (EuclideanSpace ℝ d))) := rfl
    rw [hsplit, lintegral_const_mul _ hmeas_prod, hvol,
      TauCeti.lintegral_fintype_prod_eq_prod _ hmeas_g]
    have hprod_int : ∏ s : Fin (T + 1), ∫⁻ z, g s z =
        ∫⁻ z, ENNReal.ofReal (‖z‖ ^ 2 *
          TauCeti.Probability.multivariateGaussianPDFReal (φ.C.toEuclideanLin (x t)) φ.V z) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun s ↦ ∫⁻ z, g s z) (Finset.mem_univ t)]
      have hgt : ∫⁻ z, g t z = ∫⁻ z, ENNReal.ofReal (‖z‖ ^ 2 *
          TauCeti.Probability.multivariateGaussianPDFReal (φ.C.toEuclideanLin (x t)) φ.V z) := by
        simp [g]
      have hrest : ∏ s ∈ Finset.univ.erase t, ∫⁻ z, g s z = 1 := by
        refine Finset.prod_eq_one fun s hs ↦ ?_
        have hne : s ≠ t := Finset.ne_of_mem_erase hs
        simp only [g, hne, ↓reduceIte]
        exact lintegral_multivariateGaussianPDFReal_eq_one φ.hV _
      rw [hgt, hrest, mul_one]
    rw [hprod_int]
    have hle := lintegral_sq_norm_mul_multivariateGaussianPDFReal_le φ.hV
      (φ.C.toEuclideanLin (x t))
    have hCn : 2 * ‖φ.C.toEuclideanLin (x t)‖ ^ 2 ≤ 2 * A_C ^ 2 * ‖x t‖ ^ 2 := by
      have h1 : ‖φ.C.toEuclideanLin (x t)‖ ≤ A_C * ‖x t‖ :=
        φ.C.toEuclideanLin.toContinuousLinearMap.le_opNorm _
      nlinarith [norm_nonneg (φ.C.toEuclideanLin (x t)),
        mul_nonneg (norm_nonneg (φ.C.toEuclideanLin.toContinuousLinearMap)) (norm_nonneg (x t))]
    calc
      ENNReal.ofReal (lgssmLatentDensityReal φ T x) *
          ∫⁻ z, ENNReal.ofReal (‖z‖ ^ 2 *
            TauCeti.Probability.multivariateGaussianPDFReal (φ.C.toEuclideanLin (x t)) φ.V z)
        ≤ ENNReal.ofReal (lgssmLatentDensityReal φ T x) *
            (ENNReal.ofReal (2 * ‖φ.C.toEuclideanLin (x t)‖ ^ 2) + 2 * M_V) := by
          gcongr
      _ ≤ ENNReal.ofReal (lgssmLatentDensityReal φ T x) *
            (ENNReal.ofReal (2 * A_C ^ 2 * ‖x t‖ ^ 2) + 2 * M_V) := by
          gcongr
      _ = ENNReal.ofReal (2 * A_C ^ 2) *
            ENNReal.ofReal (‖x t‖ ^ 2 * lgssmLatentDensityReal φ T x) +
          (2 * M_V) * ENNReal.ofReal (lgssmLatentDensityReal φ T x) := by
          rw [mul_add, ← ENNReal.ofReal_mul (lgssmLatentDensityReal_nonneg φ T x),
            ← ENNReal.ofReal_mul (by positivity), mul_comm (ENNReal.ofReal _) (2 * M_V)]
          congr 2
          ring
  have hmeas_sq_lat : Measurable (fun x : Fin (T + 1) → EuclideanSpace ℝ n ↦
      ENNReal.ofReal (‖x t‖ ^ 2 * lgssmLatentDensityReal φ T x)) :=
    ENNReal.measurable_ofReal.comp
      (((continuous_norm.comp (continuous_apply t)).pow 2).mul
        (continuous_lgssmLatentDensityReal φ T)).measurable
  have hmeas_a : Measurable (fun x : Fin (T + 1) → EuclideanSpace ℝ n ↦
      ENNReal.ofReal (2 * A_C ^ 2) * ENNReal.ofReal (‖x t‖ ^ 2 * lgssmLatentDensityReal φ T x)) :=
    measurable_const.mul hmeas_sq_lat
  have hmeas_lat : Measurable (fun x : Fin (T + 1) → EuclideanSpace ℝ n ↦
      ENNReal.ofReal (lgssmLatentDensityReal φ T x)) :=
    ENNReal.measurable_ofReal.comp (continuous_lgssmLatentDensityReal φ T).measurable
  calc
    ∫⁻ x, ∫⁻ y, ENNReal.ofReal (‖y t‖ ^ 2 * lgssmJointDensityReal φ T x y)
      ≤ ∫⁻ x, (ENNReal.ofReal (2 * A_C ^ 2) *
          ENNReal.ofReal (‖x t‖ ^ 2 * lgssmLatentDensityReal φ T x) +
          (2 * M_V) * ENNReal.ofReal (lgssmLatentDensityReal φ T x)) :=
        lintegral_mono hinner
    _ = (∫⁻ x, ENNReal.ofReal (2 * A_C ^ 2) *
          ENNReal.ofReal (‖x t‖ ^ 2 * lgssmLatentDensityReal φ T x)) +
        ∫⁻ x, (2 * M_V) * ENNReal.ofReal (lgssmLatentDensityReal φ T x) :=
        lintegral_add_left hmeas_a _
    _ = ENNReal.ofReal (2 * A_C ^ 2) *
          (∫⁻ x, ENNReal.ofReal (‖x t‖ ^ 2 * lgssmLatentDensityReal φ T x)) +
        (2 * M_V) * 1 := by
        rw [lintegral_const_mul _ hmeas_sq_lat, lintegral_const_mul _ hmeas_lat,
          lintegral_lgssmLatentDensityReal_eq_one φ T]
    _ < ⊤ := ENNReal.add_lt_top.mpr
        ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top
            (lintegral_sq_norm_mul_lgssmLatentDensityReal_lt_top φ T t),
          by rw [mul_one]; exact ENNReal.mul_lt_top (by norm_num) hM_V⟩

/-- For any two LG-SSM parameter tuples `φ_true` and `φ`, the cross-entropy integrand
`y ↦ q_{φ_true}(y) * log q_φ(y)` is Lebesgue integrable on observation trajectories. -/
theorem integrable_mul_log_lgssmMarginalDensityReal (φ_true φ : LGSSMParams n d) (T : ℕ) :
    Integrable (fun y : Fin (T + 1) → EuclideanSpace ℝ d ↦
      lgssmMarginalDensityReal φ_true T y * Real.log (lgssmMarginalDensityReal φ T y)) volume := by
  obtain ⟨M₁, M₂, _, _, hlog⟩ := exists_abs_log_lgssmMarginalDensityReal_le φ T
  have hdom : Integrable (fun y : Fin (T + 1) → EuclideanSpace ℝ d ↦
      M₁ * lgssmMarginalDensityReal φ_true T y +
        M₂ * ∑ t : Fin (T + 1), ‖y t‖ ^ 2 * lgssmMarginalDensityReal φ_true T y) volume :=
    ((integrable_lgssmMarginalDensityReal φ_true T).const_mul M₁).add
      ((integrable_finset_sum_real Finset.univ fun t _ ↦
        integrable_sq_norm_mul_lgssmMarginalDensityReal φ_true T t).const_mul M₂)
  have hmeas : AEStronglyMeasurable (fun y : Fin (T + 1) → EuclideanSpace ℝ d ↦
      lgssmMarginalDensityReal φ_true T y * Real.log (lgssmMarginalDensityReal φ T y)) volume :=
    ((measurable_lgssmMarginalDensityReal φ_true T).mul
      (Real.measurable_log.comp (measurable_lgssmMarginalDensityReal φ T))).aestronglyMeasurable
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun y ↦ ?_)
  have hpos := (lgssmMarginalDensityReal_pos φ_true T y).le
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpos]
  calc
    lgssmMarginalDensityReal φ_true T y * |Real.log (lgssmMarginalDensityReal φ T y)|
      ≤ lgssmMarginalDensityReal φ_true T y * (M₁ + M₂ * ∑ t : Fin (T + 1), ‖y t‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hlog y) hpos
    _ = M₁ * lgssmMarginalDensityReal φ_true T y +
          M₂ * ∑ t : Fin (T + 1), ‖y t‖ ^ 2 * lgssmMarginalDensityReal φ_true T y := by
        rw [mul_add, mul_comm (lgssmMarginalDensityReal φ_true T y) M₁,
          ← mul_assoc, mul_comm (lgssmMarginalDensityReal φ_true T y) M₂, mul_assoc,
          Finset.mul_sum]
        congr 1
        congr 1
        refine Finset.sum_congr rfl fun t _ ↦ by ring

end DensityProperties

end Papers.arxiv_2502_15014
