module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Cabaña, E. M. Cabaña, "Brownian sheet
   and uniformity tests on the hypercube", arXiv:2509.06134, https://arxiv.org/abs/2509.06134v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.BrownianSheet
public import PaperLib.Probability.BrownianMotion.KarhunenLoeveBridge
public import Papers.arxiv_2509_06134.RampDecomposition

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Covariance
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Independence.InfinitePi

/-!
# Brownian Ramps, Sheet Construction, and Karhunen–Loève Norm Laws

This module formalizes Sections 2.2 and 2.3 and the pinned Brownian sheet
tent invariance of Section 3.1 of A. Cabaña and E. M. Cabaña, *"Brownian sheet and uniformity
tests on the hypercube"* (`arXiv:2509.06134v1`).

## Main definitions and results

- **Brownian ramps (Definition 1)**: `brownianRampCov`, `IsBrownianRamp`,
  and `isBrownianRamp_rampOfTent`.
- **Construction of a $p$-Brownian sheet from independent tents/ramps (Theorem 2)**:
  `brownianSheetCov_eq_sum_brownianRampCov` and
  `isBrownianSheet_sum_rampOfTent`.
- **Orthogonal/independent decomposition and pinned sheet invariance (Corollary 1, Remark 1,
  Section 3.1)**: `covariance_tentOp_of_isBrownianSheet`,
  `isBrownianTent_tentOp_of_isBrownianSheet`, `isBrownianRamp_rampOp_of_isBrownianSheet`,
  `iIndepFun_tentOp_of_isBrownianSheet`, `iIndepFun_rampOp_of_isBrownianSheet`,
  `tentOp_coordProd_eq_zero`, and `tentOp_pinnedBrownianSheet_eq`.
- **Karhunen–Loève expansion and squared $L^2(C_H)$ norm law (Section 2.3, Eqs. (3)–(4))**:
  `tentEigenfun`, `tentEigenval`,
  `integral_tentEigenfun_mul_of_ne`, `integral_tentEigenfun_sq`,
  `hasSum_tentEigenval_mul_eigenfun`, `klTentSeries`, `tentSqNormSeries`,
  `brownianTentSqNormCdf`, `summable_tentEigenval`, `brownianTentSqNormCdf_lt_one`, and
  `continuous_brownianTentSqNormCdf`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory unitInterval

namespace Papers.arxiv_2509_06134

/-! ### 1. Brownian Ramps (Definition 1) -/

/-- Covariance kernel
$K_{\mathrm{ramp}, H}(\mathbf{s}, \mathbf{t}) = |\mathbf{s}_{J \setminus H}|
|\mathbf{t}_{J \setminus H}| \prod_{j \in H} (\min(s_j, t_j) - s_j t_j)$
of a Brownian $H$-ramp on `Cube01 p`. -/
def brownianRampCov {p : ℕ} (H : Finset (Fin p)) (s t : Cube01 p) : ℝ :=
  offFaceProd H s * offFaceProd H t * brownianTentCov H s t

/-- Definitional unfolding of `brownianRampCov`. -/
theorem brownianRampCov_def {p : ℕ} (H : Finset (Fin p)) (s t : Cube01 p) :
    brownianRampCov H s t =
      offFaceProd H s * offFaceProd H t * brownianTentCov H s t := by
  rfl

/-- Symmetry of `brownianRampCov H`. -/
theorem brownianRampCov_symm {p : ℕ} (H : Finset (Fin p)) (s t : Cube01 p) :
    brownianRampCov H s t = brownianRampCov H t s := by
  rw [brownianRampCov_def, brownianRampCov_def, brownianTentCov_symm]
  ring

/-- On `H = ∅`, `brownianRampCov ∅ s t` reduces to `coordProd s * coordProd t`. -/
@[simp]
theorem brownianRampCov_empty {p : ℕ} (s t : Cube01 p) :
    brownianRampCov (∅ : Finset (Fin p)) s t = coordProd s * coordProd t := by
  simp [brownianRampCov_def, offFaceProd_empty, brownianTentCov_empty]

/-- Nonnegativity of `brownianRampCov H` on `Cube01 p`. -/
theorem brownianRampCov_nonneg {p : ℕ} (H : Finset (Fin p)) (s t : Cube01 p) :
    0 ≤ brownianRampCov H s t := by
  rw [brownianRampCov_def]
  exact mul_nonneg (mul_nonneg (offFaceProd_nonneg H s) (offFaceProd_nonneg H t))
    (brownianTentCov_nonneg H s t)

private theorem brownianTentCov_faceProj {p : ℕ} (H : Finset (Fin p)) (s t : Cube01 p) :
    brownianTentCov H (faceProj H s) (faceProj H t) = brownianTentCov H s t := by
  rw [brownianTentCov_def, brownianTentCov_def]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  simp [faceProj_apply_of_mem hj]

/-- **Brownian $H$-ramp**: a centered Gaussian process `R : Cube01 p → Ω → ℝ` on `(Ω, P)` with
covariance kernel `brownianRampCov H`. -/
def IsBrownianRamp {Ω : Type*} [MeasurableSpace Ω] {p : ℕ} (H : Finset (Fin p))
    (R : Cube01 p → Ω → ℝ) (P : Measure Ω) : Prop :=
  IsGaussianProcess R P ∧ (∀ t, ∫ ω, R t ω ∂P = 0) ∧
    (∀ s t, cov[R s, R t; P] = brownianRampCov H s t)

/-- Definitional unfolding of `IsBrownianRamp`. -/
theorem isBrownianRamp_def {Ω : Type*} [MeasurableSpace Ω] {p : ℕ} (H : Finset (Fin p))
    (R : Cube01 p → Ω → ℝ) (P : Measure Ω) :
    IsBrownianRamp H R P =
      (IsGaussianProcess R P ∧ (∀ t, ∫ ω, R t ω ∂P = 0) ∧
        (∀ s t, cov[R s, R t; P] = brownianRampCov H s t)) := by
  rfl

/-- Equivalence characterization of `IsBrownianRamp`. -/
@[simp, grind =]
theorem isBrownianRamp_iff {Ω : Type*} [MeasurableSpace Ω] {p : ℕ} {H : Finset (Fin p)}
    {R : Cube01 p → Ω → ℝ} {P : Measure Ω} :
    IsBrownianRamp H R P ↔
      IsGaussianProcess R P ∧ (∀ t, ∫ ω, R t ω ∂P = 0) ∧
        (∀ s t, cov[R s, R t; P] = brownianRampCov H s t) :=
  Iff.rfl

namespace IsBrownianRamp

variable {Ω : Type*} [MeasurableSpace Ω] {p : ℕ} {H : Finset (Fin p)}
  {R : Cube01 p → Ω → ℝ} {P : Measure Ω}

/-- A Brownian $H$-ramp is a Gaussian process. -/
theorem isGaussianProcess (hR : IsBrownianRamp H R P) : IsGaussianProcess R P := hR.1

/-- Every evaluation `R t` of a Brownian $H$-ramp has mean zero. -/
theorem integral_eval (hR : IsBrownianRamp H R P) (t : Cube01 p) : ∫ ω, R t ω ∂P = 0 :=
  hR.2.1 t

/-- The covariance of `R s` and `R t` under a Brownian $H$-ramp equals `brownianRampCov H s t`. -/
theorem covariance_eval (hR : IsBrownianRamp H R P) (s t : Cube01 p) :
    cov[R s, R t; P] = brownianRampCov H s t :=
  hR.2.2 s t

/-- The ambient measure of a Brownian $H$-ramp is a probability measure. -/
theorem isProbabilityMeasure (hR : IsBrownianRamp H R P) : IsProbabilityMeasure P :=
  hR.isGaussianProcess.isProbabilityMeasure

end IsBrownianRamp

/-- The $H$-ramp `rampOfTent H (fun s ↦ T s ω)` associated to a Brownian $H$-tent `T` is a
Brownian $H$-ramp. -/
theorem isBrownianRamp_rampOfTent {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    {H : Finset (Fin p)} {T : Cube01 p → Ω → ℝ} {P : Measure Ω}
    (hT : IsBrownianTent H T P) :
    IsBrownianRamp H (fun t ω ↦ rampOfTent H (fun s ↦ T s ω) t) P := by
  have := hT.isProbabilityMeasure
  refine ⟨?_, ?_, ?_⟩
  · apply hT.isGaussianProcess.of_isGaussianProcess
    intro t
    classical
    exact ⟨{faceProj H t},
      { toFun x := offFaceProd H t * x ⟨faceProj H t, by simp⟩
        map_add' x y := by simp [mul_add]
        map_smul' c x := by simp; ring },
      fun ω ↦ by simp [rampOfTent_def]⟩
  · intro t
    have hfun : (fun ω ↦ rampOfTent H (fun s ↦ T s ω) t) =
        fun ω ↦ offFaceProd H t * T (faceProj H t) ω := by
      ext ω; exact rampOfTent_def H (fun s ↦ T s ω) t
    rw [hfun, integral_const_mul, hT.integral_eval, mul_zero]
  · intro s t
    have hs : (fun ω ↦ rampOfTent H (fun u ↦ T u ω) s) =
        fun ω ↦ offFaceProd H s * T (faceProj H s) ω := by
      ext ω; exact rampOfTent_def H (fun u ↦ T u ω) s
    have ht : (fun ω ↦ rampOfTent H (fun u ↦ T u ω) t) =
        fun ω ↦ offFaceProd H t * T (faceProj H t) ω := by
      ext ω; exact rampOfTent_def H (fun u ↦ T u ω) t
    change cov[fun ω ↦ rampOfTent H (fun u ↦ T u ω) s,
      fun ω ↦ rampOfTent H (fun u ↦ T u ω) t; P] = brownianRampCov H s t
    rw [hs, ht, covariance_const_mul_left, covariance_const_mul_right,
      hT.covariance_eval, brownianTentCov_faceProj, brownianRampCov_def]
    ring

/-! ### 2. Construction of a $p$-Brownian Sheet from Independent Tents/Ramps (Theorem 2) -/

/-- Decomposition of the $p$-Brownian sheet covariance kernel as the sum of the $2^p$ Brownian
ramp covariance kernels across all `H : Finset (Fin p)`. -/
theorem brownianSheetCov_eq_sum_brownianRampCov (p : ℕ) (s t : Cube01 p) :
    brownianSheetCov p s t = ∑ H : Finset (Fin p), brownianRampCov H s t := by
  have hprod : ∏ j ∈ (Finset.univ : Finset (Fin p)),
      ((min (s j : ℝ) (t j : ℝ) - (s j : ℝ) * (t j : ℝ)) + (s j : ℝ) * (t j : ℝ)) =
      ∑ H ∈ (Finset.univ : Finset (Fin p)).powerset,
        (∏ j ∈ H, (min (s j : ℝ) (t j : ℝ) - (s j : ℝ) * (t j : ℝ))) *
          (∏ j ∈ Finset.univ \ H, ((s j : ℝ) * (t j : ℝ))) :=
    Finset.prod_add
      (fun j : Fin p ↦ min (s j : ℝ) (t j : ℝ) - (s j : ℝ) * (t j : ℝ))
      (fun j : Fin p ↦ (s j : ℝ) * (t j : ℝ)) Finset.univ
  have hstep : ∀ j : Fin p,
      (min (s j : ℝ) (t j : ℝ) - (s j : ℝ) * (t j : ℝ)) + (s j : ℝ) * (t j : ℝ) =
        min (s j : ℝ) (t j : ℝ) := fun j ↦ by ring
  simp_rw [hstep] at hprod
  rw [brownianSheetCov_def, hprod, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun H _ ↦ ?_
  rw [brownianRampCov_def, offFaceProd_def, offFaceProd_def, brownianTentCov_def,
    ← Finset.prod_mul_distrib]
  ring

/-- **Theorem 2**: if `(T_H)_{H \subseteq J}` is an independent family of
Brownian $H$-tents, then the sum of their associated Brownian $H$-ramps
$W^*(\mathbf{t}) = \sum_{H \subseteq J} R_{T_H}(\mathbf{t})$ is a $p$-Brownian sheet. -/
theorem isBrownianSheet_sum_rampOfTent {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    {T : Finset (Fin p) → Cube01 p → Ω → ℝ} {P : Measure Ω}
    (hT : ∀ H, IsBrownianTent H (T H) P)
    (hT_meas : ∀ H t, Measurable (T H t))
    (hind : iIndepFun (fun H ω (t : Cube01 p) ↦ T H t ω) P) :
    IsBrownianSheet p
      (fun t ω ↦ ∑ H : Finset (Fin p), rampOfTent H (fun s ↦ T H s ω) t) P := by
  have := (hT ∅).isProbabilityMeasure
  let R : Finset (Fin p) → Cube01 p → Ω → ℝ :=
    fun H t ω ↦ rampOfTent H (fun s ↦ T H s ω) t
  have hR : ∀ H, IsBrownianRamp H (R H) P := fun H ↦ isBrownianRamp_rampOfTent (hT H)
  have hR_meas : ∀ H t, Measurable (R H t) := fun H t ↦ by
    have heq : R H t = fun ω ↦ offFaceProd H t * T H (faceProj H t) ω := by
      ext ω; exact rampOfTent_def H (fun s ↦ T H s ω) t
    rw [heq]; exact measurable_const.mul (hT_meas H (faceProj H t))
  have hindR : iIndepFun (fun H ω (t : Cube01 p) ↦ R H t ω) P := by
    have hReq : (fun H ω (t : Cube01 p) ↦ R H t ω) =
        fun H ω (t : Cube01 p) ↦ offFaceProd H t * T H (faceProj H t) ω := by
      ext H ω t; exact rampOfTent_def H (fun s ↦ T H s ω) t
    rw [hReq]
    refine hind.comp
      (fun H (f : Cube01 p → ℝ) (t : Cube01 p) ↦ offFaceProd H t * f (faceProj H t))
      (fun H ↦ Measurable.of_eval fun t ↦ ?_)
    exact measurable_const.mul (measurable_pi_apply (faceProj H t))
  rw [isBrownianSheet_iff]
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fun J ↦ ?_⟩
    have hcomp : ∀ H : Finset (Fin p), HasGaussianLaw (fun ω (t : J) ↦ R H t ω) P :=
      fun H ↦ (hR H).isGaussianProcess.hasGaussianLaw J
    have hindJ : iIndepFun (fun H ω (t : J) ↦ R H t ω) P :=
      hindR.comp (fun _ f (t : J) ↦ f t.1) (fun _ ↦ by fun_prop)
    let L : (Finset (Fin p) → J → ℝ) →L[ℝ] (J → ℝ) :=
      { toFun f t := ∑ H : Finset (Fin p), f H t
        map_add' f g := by ext t; simp [Finset.sum_add_distrib]
        map_smul' c f := by ext t; simp [Finset.mul_sum] }
    exact (hindJ.hasGaussianLaw hcomp).map L
  · intro t
    rw [integral_finsetSum _ fun H _ ↦
      ((hR H).isGaussianProcess.hasGaussianLaw_eval t).integrable]
    exact Finset.sum_eq_zero fun H _ ↦ (hR H).integral_eval t
  · intro s t
    have hL2 (H : Finset (Fin p)) (u : Cube01 p) : MemLp (R H u) 2 P :=
      ((hR H).isGaussianProcess.hasGaussianLaw_eval u).memLp_two
    have hsum_s : (fun ω ↦ ∑ H : Finset (Fin p), rampOfTent H (fun s ↦ T H s ω) s) =
        ∑ H : Finset (Fin p), R H s := by
      ext ω; simp only [Finset.sum_apply]; rfl
    have hsum_t : (fun ω ↦ ∑ H : Finset (Fin p), rampOfTent H (fun s ↦ T H s ω) t) =
        ∑ H : Finset (Fin p), R H t := by
      ext ω; simp only [Finset.sum_apply]; rfl
    rw [hsum_s, hsum_t,
      covariance_sum_sum (fun H ↦ hL2 H s) (fun H ↦ hL2 H t),
      brownianSheetCov_eq_sum_brownianRampCov]
    refine Finset.sum_congr rfl fun H _ ↦ ?_
    rw [Finset.sum_eq_single H]
    · exact (hR H).covariance_eval s t
    · intro H' _ hne
      have hind_eval : IndepFun (R H s) (R H' t) P :=
        (hindR.indepFun hne.symm).comp (measurable_pi_apply s) (measurable_pi_apply t)
      exact hind_eval.covariance_eq_zero (hL2 H s) (hL2 H' t)
    · intro hnot; exact False.elim (hnot (Finset.mem_univ H))

/-! ### 3. Orthogonal/Independent Decomposition and Pinned Sheet Invariance -/

private theorem sum_powerset_pair_prod_bool {p : ℕ} (U : Finset (Fin p))
    (w : Fin p → Bool → Bool → ℝ) :
    ∑ S ∈ U.powerset, ∑ S' ∈ U.powerset,
        ∏ j ∈ U, w j (decide (j ∈ S)) (decide (j ∈ S')) =
      ∏ j ∈ U,
        (w j true true + w j true false + w j false true + w j false false) := by
  classical
  induction U using Finset.induction_on with
  | empty => simp
  | @insert a U ha ih =>
    have hpow : (insert a U).powerset = U.powerset ∪ U.powerset.image (insert a) :=
      Finset.powerset_insert U a
    have hdisj : Disjoint U.powerset (U.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro S hS1 hS2
      rcases Finset.mem_image.mp hS2 with ⟨S', _, rfl⟩
      exact ha (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self a S'))
    have hinj : ∀ S₁ ∈ U.powerset, ∀ S₂ ∈ U.powerset,
        insert a S₁ = insert a S₂ → S₁ = S₂ := by
      intro S₁ hS₁ S₂ hS₂ heq
      have h1 : a ∉ S₁ := fun h ↦ ha (Finset.mem_powerset.mp hS₁ h)
      have h2 : a ∉ S₂ := fun h ↦ ha (Finset.mem_powerset.mp hS₂ h)
      simpa [h1, h2] using congrArg (fun V ↦ V.erase a) heq
    have hsplit (f : Finset (Fin p) → ℝ) :
        ∑ S ∈ (insert a U).powerset, f S = ∑ S ∈ U.powerset, (f (insert a S) + f S) := by
      rw [hpow, Finset.sum_union hdisj, Finset.sum_image hinj, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun S _ ↦ add_comm _ _
    rw [hsplit]
    simp_rw [hsplit, ← Finset.sum_add_distrib]
    have hterm : ∀ S ∈ U.powerset, ∀ S' ∈ U.powerset,
        (∏ j ∈ insert a U, w j (decide (j ∈ insert a S)) (decide (j ∈ insert a S'))) +
        (∏ j ∈ insert a U, w j (decide (j ∈ insert a S)) (decide (j ∈ S'))) +
        ((∏ j ∈ insert a U, w j (decide (j ∈ S)) (decide (j ∈ insert a S'))) +
        (∏ j ∈ insert a U, w j (decide (j ∈ S)) (decide (j ∈ S')))) =
        (w a true true + w a true false + w a false true + w a false false) *
          ∏ j ∈ U, w j (decide (j ∈ S)) (decide (j ∈ S')) := by
      intro S hS S' hS'
      have haS : a ∉ S := fun h ↦ ha (Finset.mem_powerset.mp hS h)
      have haS' : a ∉ S' := fun h ↦ ha (Finset.mem_powerset.mp hS' h)
      have hcong (b b' : Finset (Fin p)) (hb : ∀ j ∈ U, (j ∈ b) ↔ (j ∈ S))
          (hb' : ∀ j ∈ U, (j ∈ b') ↔ (j ∈ S')) :
          ∏ j ∈ U, w j (decide (j ∈ b)) (decide (j ∈ b')) =
            ∏ j ∈ U, w j (decide (j ∈ S)) (decide (j ∈ S')) :=
        Finset.prod_congr rfl fun j hj ↦ by
          rw [decide_eq_decide.mpr (hb j hj), decide_eq_decide.mpr (hb' j hj)]
      have h1 := hcong (insert a S) (insert a S')
        (fun j hj ↦ by simp [ne_of_mem_of_not_mem hj ha])
        (fun j hj ↦ by simp [ne_of_mem_of_not_mem hj ha])
      have h2 := hcong (insert a S) S'
        (fun j hj ↦ by simp [ne_of_mem_of_not_mem hj ha]) (fun _ _ ↦ Iff.rfl)
      have h3 := hcong S (insert a S')
        (fun _ _ ↦ Iff.rfl) (fun j hj ↦ by simp [ne_of_mem_of_not_mem hj ha])
      rw [Finset.prod_insert ha, Finset.prod_insert ha,
        Finset.prod_insert ha, Finset.prod_insert ha, h1, h2, h3]
      simp only [Finset.mem_insert_self, decide_true, haS, haS', decide_false]
      ring
    have hsum1 : ∑ S ∈ U.powerset, ∑ S' ∈ U.powerset,
        ((∏ j ∈ insert a U, w j (decide (j ∈ insert a S)) (decide (j ∈ insert a S'))) +
         (∏ j ∈ insert a U, w j (decide (j ∈ insert a S)) (decide (j ∈ S'))) +
         ((∏ j ∈ insert a U, w j (decide (j ∈ S)) (decide (j ∈ insert a S'))) +
          (∏ j ∈ insert a U, w j (decide (j ∈ S)) (decide (j ∈ S'))))) =
        ∑ S ∈ U.powerset, ∑ S' ∈ U.powerset,
          (w a true true + w a true false + w a false true + w a false false) *
            ∏ j ∈ U, w j (decide (j ∈ S)) (decide (j ∈ S')) :=
      Finset.sum_congr rfl fun S hS ↦ Finset.sum_congr rfl fun S' hS' ↦ hterm S hS S' hS'
    rw [hsum1]
    simp_rw [← Finset.mul_sum]
    rw [ih, Finset.prod_insert ha]

private theorem prod_univ_alt_factor {p : ℕ} {U H S : Finset (Fin p)}
    (hHU : H ⊆ U) (hSH : S ⊆ H) (x : Cube01 p) :
    ∏ j ∈ U, (if j ∈ H then (if decide (j ∈ S) then (1 : ℝ) else -(x j : ℝ))
      else (if decide (j ∈ S) then 0 else 1)) =
      (-1 : ℝ) ^ (H.card - S.card) * (∏ j ∈ H \ S, (x j : ℝ)) := by
  have hU : U = H ∪ (U \ H) := (Finset.union_sdiff_of_subset hHU).symm
  rw [hU, Finset.prod_union Finset.disjoint_sdiff]
  have hrest : ∏ j ∈ U \ H, (if j ∈ H then (if decide (j ∈ S) then (1 : ℝ) else -(x j : ℝ))
      else (if decide (j ∈ S) then 0 else 1)) = 1 :=
    Finset.prod_eq_one fun j hj ↦ by
      have hjH : j ∉ H := (Finset.mem_sdiff.mp hj).2
      have hjS : j ∉ S := fun h ↦ hjH (hSH h)
      simp [hjH, hjS]
  rw [hrest, mul_one]
  have hH : H = S ∪ (H \ S) := (Finset.union_sdiff_of_subset hSH).symm
  conv_lhs => arg 1; rw [hH]
  rw [Finset.prod_union Finset.disjoint_sdiff]
  have hS : ∏ j ∈ S, (if j ∈ H then (if decide (j ∈ S) then (1 : ℝ) else -(x j : ℝ))
      else (if decide (j ∈ S) then 0 else 1)) = 1 :=
    Finset.prod_eq_one fun j hj ↦ by simp [hSH hj, hj]
  rw [hS, one_mul]
  have hHs : ∏ j ∈ H \ S, (if j ∈ H then (if decide (j ∈ S) then (1 : ℝ) else -(x j : ℝ))
      else (if decide (j ∈ S) then 0 else 1)) =
      ∏ j ∈ H \ S, (-1 : ℝ) * (x j : ℝ) :=
    Finset.prod_congr rfl fun j hj ↦ by
      rcases Finset.mem_sdiff.mp hj with ⟨hjH, hjS⟩
      simp [hjH, hjS]
  rw [hHs, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_sdiff_of_subset hSH]

private theorem tentCov_double_sum {p : ℕ} (H H' : Finset (Fin p)) (s t : Cube01 p) :
    ∑ S ∈ H.powerset, ∑ S' ∈ H'.powerset,
        ((-1 : ℝ) ^ (H.card - S.card) * (∏ j ∈ H \ S, (s j : ℝ))) *
          ((-1 : ℝ) ^ (H'.card - S'.card) * (∏ j ∈ H' \ S', (t j : ℝ))) *
          brownianSheetCov p (faceProj S s) (faceProj S' t) =
      if H = H' then brownianTentCov H s t else 0 := by
  classical
  let U : Finset (Fin p) := H ∪ H'
  let w : Fin p → Bool → Bool → ℝ := fun j b b' ↦
    (if j ∈ H then (if b then 1 else -(s j : ℝ)) else (if b then 0 else 1)) *
    (if j ∈ H' then (if b' then 1 else -(t j : ℝ)) else (if b' then 0 else 1)) *
    min (if b then (s j : ℝ) else 1) (if b' then (t j : ℝ) else 1)
  have hprod_eq : ∀ S ∈ U.powerset, ∀ S' ∈ U.powerset,
      ∏ j ∈ U, w j (decide (j ∈ S)) (decide (j ∈ S')) =
        if S ⊆ H ∧ S' ⊆ H' then
          ((-1 : ℝ) ^ (H.card - S.card) * (∏ j ∈ H \ S, (s j : ℝ))) *
          ((-1 : ℝ) ^ (H'.card - S'.card) * (∏ j ∈ H' \ S', (t j : ℝ))) *
          brownianSheetCov p (faceProj S s) (faceProj S' t)
        else 0 := by
    intro S hSU S' hS'U
    by_cases hsub : S ⊆ H ∧ S' ⊆ H'
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hsub).elim]
      rcases hsub with ⟨hSH, hSH'⟩
      have h3 : ∏ j ∈ U, min (if decide (j ∈ S) then (s j : ℝ) else 1)
          (if decide (j ∈ S') then (t j : ℝ) else 1) =
          brownianSheetCov p (faceProj S s) (faceProj S' t) := by
        rw [brownianSheetCov_def]
        have huniv : (Finset.univ : Finset (Fin p)) = U ∪ (Finset.univ \ U) :=
          (Finset.union_sdiff_of_subset (Finset.subset_univ U)).symm
        rw [huniv, Finset.prod_union Finset.disjoint_sdiff]
        have hcomp : ∏ j ∈ Finset.univ \ U,
            min ((faceProj S s) j : ℝ) ((faceProj S' t) j : ℝ) = 1 :=
          Finset.prod_eq_one fun j hj ↦ by
            have hjU : j ∉ U := (Finset.mem_sdiff.mp hj).2
            have hjS : j ∉ S := fun h ↦ hjU (Finset.mem_union_left _ (hSH h))
            have hjS' : j ∉ S' := fun h ↦ hjU (Finset.mem_union_right _ (hSH' h))
            simp [hjS, hjS']
        rw [hcomp, mul_one]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        by_cases hjS : j ∈ S <;> by_cases hjS' : j ∈ S' <;> simp [hjS, hjS']
      dsimp only [w]
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
        prod_univ_alt_factor Finset.subset_union_left hSH s,
        prod_univ_alt_factor Finset.subset_union_right hSH' t, h3]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hsub h).elim]
      by_cases h1 : S ⊆ H
      · obtain ⟨j, hjS', hjH'⟩ := Finset.not_subset.mp fun h2 ↦ hsub ⟨h1, h2⟩
        refine Finset.prod_eq_zero (Finset.mem_powerset.mp hS'U hjS') ?_
        simp [w, hjS', hjH']
      · obtain ⟨j, hjS, hjH⟩ := Finset.not_subset.mp h1
        refine Finset.prod_eq_zero (Finset.mem_powerset.mp hSU hjS) ?_
        simp [w, hjS, hjH]
  have hcollapse :
      ∑ S ∈ U.powerset, ∑ S' ∈ U.powerset,
          ∏ j ∈ U, w j (decide (j ∈ S)) (decide (j ∈ S')) =
        ∑ S ∈ H.powerset, ∑ S' ∈ H'.powerset,
          ((-1 : ℝ) ^ (H.card - S.card) * (∏ j ∈ H \ S, (s j : ℝ))) *
          ((-1 : ℝ) ^ (H'.card - S'.card) * (∏ j ∈ H' \ S', (t j : ℝ))) *
          brownianSheetCov p (faceProj S s) (faceProj S' t) := by
    have hinner : ∀ S ∈ U.powerset,
        ∑ S' ∈ U.powerset, ∏ j ∈ U, w j (decide (j ∈ S)) (decide (j ∈ S')) =
          if S ⊆ H then
            ∑ S' ∈ H'.powerset,
              ((-1 : ℝ) ^ (H.card - S.card) * (∏ j ∈ H \ S, (s j : ℝ))) *
              ((-1 : ℝ) ^ (H'.card - S'.card) * (∏ j ∈ H' \ S', (t j : ℝ))) *
              brownianSheetCov p (faceProj S s) (faceProj S' t)
          else 0 := by
      intro S hSU
      by_cases hSH : S ⊆ H
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hSH).elim, ← Finset.sum_subset
          (Finset.powerset_mono.mpr (Finset.subset_union_right (s₁ := H) (s₂ := H')))]
        · refine Finset.sum_congr rfl fun S' hS' ↦ ?_
          have hS'H' : S' ⊆ H' := Finset.mem_powerset.mp hS'
          rw [hprod_eq S hSU S' (Finset.mem_powerset.mpr (hS'H'.trans Finset.subset_union_right)),
            ite_eq_left_iff.mpr fun h ↦ (h ⟨hSH, hS'H'⟩).elim]
        · intro S' hS'U hnot
          rw [hprod_eq S hSU S' hS'U,
            ite_eq_right_iff.mpr fun h ↦ (hnot (Finset.mem_powerset.mpr h.2)).elim]
      · rw [ite_eq_right_iff.mpr fun h ↦ (hSH h).elim]
        refine Finset.sum_eq_zero fun S' hS'U ↦ ?_
        rw [hprod_eq S hSU S' hS'U, ite_eq_right_iff.mpr fun h ↦ (hSH h.1).elim]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_subset
      (Finset.powerset_mono.mpr (Finset.subset_union_left (s₁ := H) (s₂ := H')))]
    · refine Finset.sum_congr rfl fun S hS ↦ ?_
      rw [ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_powerset.mp hS)).elim]
    · intro S _ hnot
      rw [ite_eq_right_iff.mpr fun h ↦ (hnot (Finset.mem_powerset.mpr h)).elim]
  rw [← hcollapse, sum_powerset_pair_prod_bool]
  by_cases hHH' : H = H'
  · subst hHH'
    rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, brownianTentCov_def]
    dsimp only [U]
    rw [Finset.union_self]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    simp only [w, hj, ite_true, ite_false, Bool.false_eq_true, min_self]
    rcases le_total (s j : ℝ) (t j : ℝ) with hst | hts
    · rw [min_eq_left hst, min_eq_left (s j).2.2, min_eq_right (t j).2.2]; ring
    · rw [min_eq_right hts, min_eq_left (s j).2.2, min_eq_right (t j).2.2]; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ (hHH' h).elim]
    have hex : ∃ j ∈ U, ¬ (j ∈ H ∧ j ∈ H') := by
      by_contra hall
      push Not at hall
      apply hHH'
      ext j
      exact ⟨fun hj ↦ (hall j (Finset.mem_union_left _ hj)).2,
        fun hj ↦ (hall j (Finset.mem_union_right _ hj)).1⟩
    obtain ⟨j, hjU, hnot⟩ := hex
    refine Finset.prod_eq_zero hjU ?_
    by_cases hjH : j ∈ H
    · have hjH' : j ∉ H' := fun h ↦ hnot ⟨hjH, h⟩
      simp only [w, hjH, hjH', ite_true, ite_false, Bool.false_eq_true,
        mul_zero, zero_mul, add_zero, zero_add, min_self]
      rw [min_eq_left (s j).2.2]
      ring
    · have hjH' : j ∈ H' := by
        rcases Finset.mem_union.mp hjU with h | h
        · exact False.elim (hjH h)
        · exact h
      simp only [w, hjH, hjH', ite_true, ite_false, Bool.false_eq_true,
        zero_mul, add_zero, zero_add, min_self]
      rw [min_eq_right (t j).2.2]
      ring

/-- Cross-covariance of the tent operators $\mathcal{T}_H(W)(\mathbf{s})$ and
$\mathcal{T}_{H'}(W)(\mathbf{t})$ of a $p$-Brownian sheet $W$: distinct faces are uncorrelated
and each face has covariance `brownianTentCov H s t`. -/
theorem covariance_tentOp_of_isBrownianSheet {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    {W : Cube01 p → Ω → ℝ} {P : Measure Ω} (hW : IsBrownianSheet p W P)
    (H H' : Finset (Fin p)) (s t : Cube01 p) :
    cov[fun ω ↦ tentOp H (fun u ↦ W u ω) s, fun ω ↦ tentOp H' (fun u ↦ W u ω) t; P] =
      if H = H' then brownianTentCov H s t else 0 := by
  have := hW.isProbabilityMeasure
  have hL2 (u : Cube01 p) : MemLp (W u) 2 P :=
    (hW.isGaussianProcess.hasGaussianLaw_eval u).memLp_two
  let c₁ : Finset (Fin p) → ℝ := fun S ↦
    (-1 : ℝ) ^ (H.card - S.card) * (∏ j ∈ H \ S, (s j : ℝ))
  let c₂ : Finset (Fin p) → ℝ := fun S' ↦
    (-1 : ℝ) ^ (H'.card - S'.card) * (∏ j ∈ H' \ S', (t j : ℝ))
  have hs_eq : (fun ω ↦ tentOp H (fun u ↦ W u ω) s) =
      ∑ S : H.powerset, fun ω ↦ c₁ S.1 * W (faceProj S.1 s) ω := by
    ext ω
    rw [Finset.sum_apply, Finset.univ_eq_attach,
      Finset.sum_attach H.powerset (fun S ↦ c₁ S * W (faceProj S s) ω)]
    exact tentOp_eq_altTent H (fun u ↦ W u ω) s
  have ht_eq : (fun ω ↦ tentOp H' (fun u ↦ W u ω) t) =
      ∑ S' : H'.powerset, fun ω ↦ c₂ S'.1 * W (faceProj S'.1 t) ω := by
    ext ω
    rw [Finset.sum_apply, Finset.univ_eq_attach,
      Finset.sum_attach H'.powerset (fun S' ↦ c₂ S' * W (faceProj S' t) ω)]
    exact tentOp_eq_altTent H' (fun u ↦ W u ω) t
  have hsum_back :
      ∑ S : H.powerset, ∑ S' : H'.powerset,
        cov[fun ω ↦ c₁ S.1 * W (faceProj S.1 s) ω, fun ω ↦ c₂ S'.1 * W (faceProj S'.1 t) ω; P] =
      ∑ S ∈ H.powerset, ∑ S' ∈ H'.powerset,
        cov[fun ω ↦ c₁ S * W (faceProj S s) ω, fun ω ↦ c₂ S' * W (faceProj S' t) ω; P] := by
    rw [Finset.univ_eq_attach]
    refine (Finset.sum_congr rfl fun S _ ↦ ?_).trans
      (Finset.sum_attach H.powerset (fun S ↦ ∑ S' ∈ H'.powerset,
        cov[fun ω ↦ c₁ S * W (faceProj S s) ω, fun ω ↦ c₂ S' * W (faceProj S' t) ω; P]))
    rw [Finset.univ_eq_attach]
    exact Finset.sum_attach H'.powerset (fun S' ↦
      cov[fun ω ↦ c₁ S.1 * W (faceProj S.1 s) ω, fun ω ↦ c₂ S' * W (faceProj S' t) ω; P])
  rw [hs_eq, ht_eq,
    covariance_sum_sum (fun S : H.powerset ↦ (hL2 (faceProj S.1 s)).const_mul (c₁ S.1))
      (fun S' : H'.powerset ↦ (hL2 (faceProj S'.1 t)).const_mul (c₂ S'.1)),
    hsum_back, ← tentCov_double_sum H H' s t]
  refine Finset.sum_congr rfl fun S _ ↦ Finset.sum_congr rfl fun S' _ ↦ ?_
  rw [covariance_const_mul_left, covariance_const_mul_right, hW.covariance_eval]
  dsimp only [c₁, c₂]; ring

/-- For every `H : Finset (Fin p)`, `tentOp H W` of a $p$-Brownian sheet $W$ is a Brownian
$H$-tent. -/
theorem isBrownianTent_tentOp_of_isBrownianSheet {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    {W : Cube01 p → Ω → ℝ} {P : Measure Ω} (hW : IsBrownianSheet p W P)
    (H : Finset (Fin p)) :
    IsBrownianTent H (fun t ω ↦ tentOp H (fun u ↦ W u ω) t) P := by
  have := hW.isProbabilityMeasure
  rw [isBrownianTent_iff]
  refine ⟨?_, ?_, ?_⟩
  · apply hW.isGaussianProcess.of_isGaussianProcess
    intro t
    classical
    let J : Finset (Cube01 p) := H.powerset.image (fun S ↦ faceProj S t)
    exact ⟨J,
      { toFun x := ∑ S ∈ H.powerset.attach,
          (-1 : ℝ) ^ (H.card - S.1.card) * (∏ j ∈ H \ S.1, (t j : ℝ)) *
            x ⟨faceProj S.1 t, Finset.mem_image_of_mem _ S.2⟩
        map_add' x y := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun S _ ↦ by simp only [Pi.add_apply]; ring
        map_smul' c x := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun S _ ↦ ?_
          simp only [Pi.smul_apply, smul_eq_mul]; change _ = c * _; ring },
      fun ω ↦ by rw [tentOp_eq_altTent, ← Finset.sum_attach]; rfl⟩
  · intro t
    have hfun : (fun ω ↦ tentOp H (fun u ↦ W u ω) t) =
        fun ω ↦ ∑ S ∈ H.powerset,
          (-1 : ℝ) ^ (H.card - S.card) * (∏ j ∈ H \ S, (t j : ℝ)) * W (faceProj S t) ω := by
      ext ω; exact tentOp_eq_altTent H (fun u ↦ W u ω) t
    rw [hfun, integral_finsetSum _ fun S _ ↦
      ((hW.isGaussianProcess.hasGaussianLaw_eval _).integrable.const_mul _)]
    refine Finset.sum_eq_zero fun S _ ↦ ?_
    rw [integral_const_mul, hW.integral_eval, mul_zero]
  · intro s t
    rw [covariance_tentOp_of_isBrownianSheet hW H H s t,
      ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]

/-- For every `H : Finset (Fin p)`, `rampOp H W` of a $p$-Brownian sheet $W$ is a Brownian
$H$-ramp. -/
theorem isBrownianRamp_rampOp_of_isBrownianSheet {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    {W : Cube01 p → Ω → ℝ} {P : Measure Ω} (hW : IsBrownianSheet p W P)
    (H : Finset (Fin p)) :
    IsBrownianRamp H (fun t ω ↦ rampOp H (fun u ↦ W u ω) t) P := by
  have heq : (fun t ω ↦ rampOp H (fun u ↦ W u ω) t) =
      fun t ω ↦ rampOfTent H (fun s ↦ tentOp H (fun u ↦ W u ω) s) t := by
    ext t ω; rw [rampOp_def]
  rw [heq]
  exact isBrownianRamp_rampOfTent (isBrownianTent_tentOp_of_isBrownianSheet hW H)

/-- **Corollary 1 (`\label{cor1}`, tent form)**: for a measurable $p$-Brownian sheet $W$, the
tent processes `H ↦ (fun ω t ↦ tentOp H (fun u ↦ W u ω) t)` are mutually independent across
`H : Finset (Fin p)`. -/
theorem iIndepFun_tentOp_of_isBrownianSheet {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    {W : Cube01 p → Ω → ℝ} {P : Measure Ω} (hW : IsBrownianSheet p W P)
    (hW_meas : ∀ t, Measurable (W t)) :
    iIndepFun (fun (H : Finset (Fin p)) ω (t : Cube01 p) ↦ tentOp H (fun u ↦ W u ω) t) P := by
  have hjoint : IsGaussianProcess
      (fun (q : (_ : Finset (Fin p)) × Cube01 p) ω ↦ tentOp q.1 (fun u ↦ W u ω) q.2) P := by
    apply hW.isGaussianProcess.of_isGaussianProcess
    rintro ⟨H, t⟩
    classical
    let J : Finset (Cube01 p) := H.powerset.image (fun S ↦ faceProj S t)
    exact ⟨J,
      { toFun x := ∑ S ∈ H.powerset.attach,
          (-1 : ℝ) ^ (H.card - S.1.card) * (∏ j ∈ H \ S.1, (t j : ℝ)) *
            x ⟨faceProj S.1 t, Finset.mem_image_of_mem _ S.2⟩
        map_add' x y := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun S _ ↦ by simp only [Pi.add_apply]; ring
        map_smul' c x := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun S _ ↦ ?_
          simp only [Pi.smul_apply, smul_eq_mul]; change _ = c * _; ring },
      fun ω ↦ by rw [tentOp_eq_altTent, ← Finset.sum_attach]; rfl⟩
  have hmeas : ∀ (H : Finset (Fin p)) (t : Cube01 p),
      AEMeasurable (fun ω ↦ tentOp H (fun u ↦ W u ω) t) P := by
    intro H t
    have heq : (fun ω ↦ tentOp H (fun u ↦ W u ω) t) =
        fun ω ↦ ∑ S ∈ H.powerset,
          (-1 : ℝ) ^ (H.card - S.card) * (∏ j ∈ H \ S, (t j : ℝ)) * W (faceProj S t) ω := by
      ext ω; exact tentOp_eq_altTent H (fun u ↦ W u ω) t
    rw [heq]
    exact (Finset.measurable_sum _ fun S _ ↦
      measurable_const.mul (hW_meas (faceProj S t))).aemeasurable
  refine hjoint.iIndepFun_of_covariance_eq_zero hmeas fun H H' hne s t ↦ ?_
  rw [covariance_tentOp_of_isBrownianSheet hW H H' s t,
    ite_eq_right_iff.mpr fun h ↦ (hne h).elim]

/-- **Corollary 1 (`\label{cor1}`, ramp form)**: for a measurable $p$-Brownian sheet $W$, the
$2^p$ Brownian ramps `H ↦ (fun ω t ↦ rampOp H (fun u ↦ W u ω) t)` in the decomposition of $W$
are mutually independent across `H : Finset (Fin p)`. -/
theorem iIndepFun_rampOp_of_isBrownianSheet {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    {W : Cube01 p → Ω → ℝ} {P : Measure Ω} (hW : IsBrownianSheet p W P)
    (hW_meas : ∀ t, Measurable (W t)) :
    iIndepFun (fun (H : Finset (Fin p)) ω (t : Cube01 p) ↦ rampOp H (fun u ↦ W u ω) t) P := by
  have hramp : (fun (H : Finset (Fin p)) ω (t : Cube01 p) ↦ rampOp H (fun u ↦ W u ω) t) =
      fun H ω t ↦ offFaceProd H t * tentOp H (fun u ↦ W u ω) (faceProj H t) := by
    ext H ω t; rw [rampOp_def, rampOfTent_def]
  rw [hramp]
  refine (iIndepFun_tentOp_of_isBrownianSheet hW hW_meas).comp
    (fun H (f : Cube01 p → ℝ) (t : Cube01 p) ↦ offFaceProd H t * f (faceProj H t))
    (fun H ↦ Measurable.of_eval fun t ↦ ?_)
  exact measurable_const.mul (measurable_pi_apply (faceProj H t))

private theorem sum_powerset_neg_one_pow_sub_of_nonempty {p : ℕ} {H : Finset (Fin p)}
    (hH : H.Nonempty) :
    ∑ S ∈ H.powerset, (-1 : ℝ) ^ (H.card - S.card) = 0 := by
  classical
  obtain ⟨a, haH⟩ := hH
  have hHeq : insert a (H.erase a) = H := Finset.insert_erase haH
  have ha_not : a ∉ H.erase a := Finset.notMem_erase a H
  rw [← hHeq, Finset.powerset_insert, Finset.sum_union,
    Finset.sum_image (fun S₁ h₁ S₂ h₂ heq ↦ by
      have h1 : a ∉ S₁ := fun h ↦ ha_not (Finset.mem_powerset.mp h₁ h)
      have h2 : a ∉ S₂ := fun h ↦ ha_not (Finset.mem_powerset.mp h₂ h)
      simpa [h1, h2] using congrArg (fun V ↦ V.erase a) heq),
    ← Finset.sum_add_distrib]
  · refine Finset.sum_eq_zero fun S hS ↦ ?_
    have haS : a ∉ S := fun h ↦ ha_not (Finset.mem_powerset.mp hS h)
    have hle : S.card ≤ (H.erase a).card :=
      Finset.card_le_card (Finset.mem_powerset.mp hS)
    have hsub : (insert a (H.erase a)).card - S.card =
        ((insert a (H.erase a)).card - (insert a S).card) + 1 := by
      rw [Finset.card_insert_of_notMem ha_not, Finset.card_insert_of_notMem haS]
      omega
    rw [hsub, pow_succ]
    ring
  · rw [Finset.disjoint_left]
    intro S hS1 hS2
    rcases Finset.mem_image.mp hS2 with ⟨S', _, rfl⟩
    exact ha_not (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self a S'))

/-- For every nonempty `H : Finset (Fin p)`, `tentOp H coordProd = 0` (the coordinate product
$|\mathbf{t}| = \prod_{j=1}^p t_j$ is a pure $\emptyset$-ramp). -/
theorem tentOp_coordProd_eq_zero {p : ℕ} {H : Finset (Fin p)} (hH : H.Nonempty) :
    tentOp H coordProd = 0 := by
  ext t
  rw [tentOp_eq_altTent, Pi.zero_apply]
  have hterm : ∀ S ∈ H.powerset,
      (-1 : ℝ) ^ (H.card - S.card) * (∏ j ∈ H \ S, (t j : ℝ)) *
        coordProd (faceProj S t) =
      (-1 : ℝ) ^ (H.card - S.card) * (∏ j ∈ H, (t j : ℝ)) := by
    intro S hS
    have hSH : S ⊆ H := Finset.mem_powerset.mp hS
    have hcp : coordProd (faceProj S t) = ∏ j ∈ S, (t j : ℝ) := by
      rw [coordProd_def]
      have huniv : (Finset.univ : Finset (Fin p)) = S ∪ (Finset.univ \ S) :=
        (Finset.union_sdiff_of_subset (Finset.subset_univ S)).symm
      rw [huniv, Finset.prod_union Finset.disjoint_sdiff]
      have hrest : ∏ j ∈ Finset.univ \ S, ((faceProj S t) j : ℝ) = 1 :=
        Finset.prod_eq_one fun j hj ↦ by
          simp [faceProj_apply_of_notMem (Finset.mem_sdiff.mp hj).2]
      rw [hrest, mul_one]
      exact Finset.prod_congr rfl fun j hj ↦ by simp [faceProj_apply_of_mem hj]
    rw [hcp, mul_assoc]
    have hprod : (∏ j ∈ H \ S, (t j : ℝ)) * (∏ j ∈ S, (t j : ℝ)) = ∏ j ∈ H, (t j : ℝ) := by
      rw [← Finset.prod_union Finset.disjoint_sdiff.symm, Finset.sdiff_union_of_subset hSH]
    rw [hprod]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul,
    sum_powerset_neg_one_pow_sub_of_nonempty hH, zero_mul]

/-- **Section 3.1 invariance under terminal-chord pinning**: for every nonempty
`H : Finset (Fin p)`, the $H$-tent of the pinned Brownian sheet
$W_0(\mathbf{t}) = W(\mathbf{t}) - |\mathbf{t}| W(\mathbf{1})$ coincides pathwise with
the $H$-tent of $W$. -/
theorem tentOp_pinnedBrownianSheet_eq {Ω : Type*} {p : ℕ} {H : Finset (Fin p)}
    (hH : H.Nonempty) (W : Cube01 p → Ω → ℝ) (ω : Ω) (t : Cube01 p) :
    tentOp H (fun u ↦ pinnedBrownianSheet p W u ω) t =
      tentOp H (fun u ↦ W u ω) t := by
  have hfun : (fun u ↦ pinnedBrownianSheet p W u ω) =
      (fun u ↦ W u ω) + (-W 1 ω) • coordProd := by
    ext u
    simp [pinnedBrownianSheet_apply, coordProd_def]
    ring
  rw [hfun, tentOp_add, tentOp_smul, tentOp_coordProd_eq_zero hH]
  simp

/-- For every nonempty `H : Finset (Fin p)`, the $H$-tent of `pinnedBrownianSheet p W` is a
Brownian $H$-tent. -/
theorem isBrownianTent_tentOp_pinnedBrownianSheet_of_isBrownianSheet
    {Ω : Type*} [MeasurableSpace Ω] {p : ℕ} {W : Cube01 p → Ω → ℝ} {P : Measure Ω}
    (hW : IsBrownianSheet p W P) {H : Finset (Fin p)} (hH : H.Nonempty) :
    IsBrownianTent H (fun t ω ↦ tentOp H (fun u ↦ pinnedBrownianSheet p W u ω) t) P := by
  have heq : (fun t ω ↦ tentOp H (fun u ↦ pinnedBrownianSheet p W u ω) t) =
      fun t ω ↦ tentOp H (fun u ↦ W u ω) t := by
    ext t ω; exact tentOp_pinnedBrownianSheet_eq hH W ω t
  rw [heq]
  exact isBrownianTent_tentOp_of_isBrownianSheet hW H

/-- The $2^p - 1$ nonempty $H$-tents of a measurable pinned Brownian sheet are mutually
independent Brownian tents. -/
theorem iIndepFun_tentOp_pinnedBrownianSheet_of_isBrownianSheet
    {Ω : Type*} [MeasurableSpace Ω] {p : ℕ} {W : Cube01 p → Ω → ℝ} {P : Measure Ω}
    (hW : IsBrownianSheet p W P) (hW_meas : ∀ t, Measurable (W t)) :
    iIndepFun (fun (H : {H : Finset (Fin p) // H.Nonempty}) ω (t : Cube01 p) ↦
      tentOp H.1 (fun u ↦ pinnedBrownianSheet p W u ω) t) P := by
  have heq : (fun (H : {H : Finset (Fin p) // H.Nonempty}) ω (t : Cube01 p) ↦
      tentOp H.1 (fun u ↦ pinnedBrownianSheet p W u ω) t) =
      fun (H : {H : Finset (Fin p) // H.Nonempty}) ω (t : Cube01 p) ↦
        tentOp H.1 (fun u ↦ W u ω) t := by
    ext H ω t; exact tentOp_pinnedBrownianSheet_eq H.2 W ω t
  rw [heq]
  exact (iIndepFun_tentOp_of_isBrownianSheet hW hW_meas).precomp Subtype.val_injective

/-! ### 4. Karhunen–Loève Expansion and Squared $L^2(C_H)$ Norm Law (Section 2.3) -/

/-- Multivariate sine eigenfunction
$\psi_{\boldsymbol{\nu}}(\mathbf{t}) = \prod_{j \in H} (\sqrt{2} \sin((\nu_j + 1)\pi t_j))$
of the Brownian $H$-tent covariance operator on $C_H$. -/
def tentEigenfun {p : ℕ} (H : Finset (Fin p)) (ν : H → ℕ) (t : Cube01 p) : ℝ :=
  ∏ j : H, (√2 * Real.sin (((ν j : ℝ) + 1) * Real.pi * (t j.1 : ℝ)))

/-- Definitional unfolding of `tentEigenfun`. -/
theorem tentEigenfun_def {p : ℕ} (H : Finset (Fin p)) (ν : H → ℕ) (t : Cube01 p) :
    tentEigenfun H ν t =
      ∏ j : H, (√2 * Real.sin (((ν j : ℝ) + 1) * Real.pi * (t j.1 : ℝ))) := by
  rfl

/-- Multivariate eigenvalue
$\lambda_{\boldsymbol{\nu}} = \prod_{j \in H} \frac{1}{((\nu_j + 1)\pi)^2}$
of the Brownian $H$-tent covariance operator. -/
def tentEigenval {p : ℕ} (H : Finset (Fin p)) (ν : H → ℕ) : ℝ :=
  ∏ j : H, (1 / ((((ν j : ℝ) + 1) * Real.pi) ^ 2))

/-- Definitional unfolding of `tentEigenval`. -/
theorem tentEigenval_def {p : ℕ} (H : Finset (Fin p)) (ν : H → ℕ) :
    tentEigenval H ν = ∏ j : H, (1 / ((((ν j : ℝ) + 1) * Real.pi) ^ 2)) := by
  rfl

/-- Nonnegativity of `tentEigenval H ν`. -/
theorem tentEigenval_nonneg {p : ℕ} (H : Finset (Fin p)) (ν : H → ℕ) :
    0 ≤ tentEigenval H ν := by
  rw [tentEigenval_def]
  exact Finset.prod_nonneg fun j _ ↦ by positivity

/-- Strict positivity of `tentEigenval H ν`. -/
theorem tentEigenval_pos {p : ℕ} (H : Finset (Fin p)) (ν : H → ℕ) :
    0 < tentEigenval H ν := by
  rw [tentEigenval_def]
  exact Finset.prod_pos fun j _ ↦ by
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity

private theorem integral_unitInterval_sin_klMode (a b : ℕ) :
    ∫ x : unitInterval,
        (√2 * Real.sin (((a : ℝ) + 1) * Real.pi * (x : ℝ))) *
          (√2 * Real.sin (((b : ℝ) + 1) * Real.pi * (x : ℝ))) =
      if a = b then 1 else 0 := by
  have hmp : MeasurePreserving ((↑) : unitInterval → ℝ) volume (volume.restrict unitInterval) :=
    unitInterval.measurePreserving_coe
  have hcomp :
      ∫ x in unitInterval,
          (√2 * Real.sin (((a : ℝ) + 1) * Real.pi * x)) *
            (√2 * Real.sin (((b : ℝ) + 1) * Real.pi * x)) =
        ∫ x : unitInterval,
          (√2 * Real.sin (((a : ℝ) + 1) * Real.pi * (x : ℝ))) *
            (√2 * Real.sin (((b : ℝ) + 1) * Real.pi * (x : ℝ))) := by
    rw [← hmp.map_eq, unitInterval.measurableEmbedding_coe.integral_map]
  rw [← hcomp, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  have hmul : ∀ x : ℝ,
      (√2 * Real.sin (((a : ℝ) + 1) * Real.pi * x)) *
        (√2 * Real.sin (((b : ℝ) + 1) * Real.pi * x)) =
      2 * (Real.sin (((a : ℝ) + 1) * Real.pi * x / 1) *
        Real.sin (((b : ℝ) + 1) * Real.pi * x / 1)) := by
    intro x
    calc (√2 * Real.sin (((a : ℝ) + 1) * Real.pi * x)) *
          (√2 * Real.sin (((b : ℝ) + 1) * Real.pi * x))
        = (√2 * √2) * (Real.sin (((a : ℝ) + 1) * Real.pi * x) *
            Real.sin (((b : ℝ) + 1) * Real.pi * x)) := by ring
      _ = 2 * (Real.sin (((a : ℝ) + 1) * Real.pi * x / 1) *
            Real.sin (((b : ℝ) + 1) * Real.pi * x / 1)) := by
          rw [Real.mul_self_sqrt (by norm_num)]; simp [div_one]
  simp_rw [hmul, intervalIntegral.integral_const_mul]
  have h1 : (1 : ℝ) ≠ 0 := one_ne_zero
  by_cases hab : a = b
  · subst hab
    rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
    have hsq : ∀ x : ℝ,
        Real.sin (((a : ℝ) + 1) * Real.pi * x / 1) *
          Real.sin (((a : ℝ) + 1) * Real.pi * x / 1) =
        Real.sin (((a : ℝ) + 1) * Real.pi * x / 1) ^ 2 := fun x ↦ (sq _).symm
    simp_rw [hsq]
    rw [integral_sin_klMode_sq h1 a]
    norm_num
  · rw [ite_eq_right_iff.mpr fun h ↦ (hab h).elim,
      integral_sin_klMode_mul_sin_klMode_of_ne h1 hab, mul_zero]

private theorem integral_tentEigenfun_mul {p : ℕ} (H : Finset (Fin p)) (ν₁ ν₂ : H → ℕ) :
    ∫ u : H → unitInterval,
        tentEigenfun H ν₁ (fun j ↦ if hj : j ∈ H then u ⟨j, hj⟩ else 1) *
          tentEigenfun H ν₂ (fun j ↦ if hj : j ∈ H then u ⟨j, hj⟩ else 1) =
      if ν₁ = ν₂ then 1 else 0 := by
  have hprod : ∀ u : H → unitInterval,
      tentEigenfun H ν₁ (fun j ↦ if hj : j ∈ H then u ⟨j, hj⟩ else 1) *
        tentEigenfun H ν₂ (fun j ↦ if hj : j ∈ H then u ⟨j, hj⟩ else 1) =
      ∏ j : H,
        (√2 * Real.sin (((ν₁ j : ℝ) + 1) * Real.pi * (u j : ℝ))) *
          (√2 * Real.sin (((ν₂ j : ℝ) + 1) * Real.pi * (u j : ℝ))) := by
    intro u
    rw [tentEigenfun_def, tentEigenfun_def, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [j.2, ↓reduceDIte]
  simp_rw [hprod]
  change ∫ u : H → unitInterval,
      ∏ j : H,
        (√2 * Real.sin (((ν₁ j : ℝ) + 1) * Real.pi * (u j : ℝ))) *
          (√2 * Real.sin (((ν₂ j : ℝ) + 1) * Real.pi * (u j : ℝ)))
      ∂(Measure.pi fun _ : H ↦ (volume : Measure unitInterval)) =
    if ν₁ = ν₂ then 1 else 0
  rw [MeasureTheory.integral_fintype_prod_eq_prod
      (fun j : H ↦ fun x : unitInterval ↦
        (√2 * Real.sin (((ν₁ j : ℝ) + 1) * Real.pi * (x : ℝ))) *
          (√2 * Real.sin (((ν₂ j : ℝ) + 1) * Real.pi * (x : ℝ))))]
  simp_rw [integral_unitInterval_sin_klMode]
  by_cases hν : ν₁ = ν₂
  · subst hν; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ (hν h).elim]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hν
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

/-- $L^2(C_H)$ orthogonality of distinct multivariate sine eigenfunctions `tentEigenfun H ν₁`
and `tentEigenfun H ν₂`. -/
theorem integral_tentEigenfun_mul_of_ne {p : ℕ} (H : Finset (Fin p)) {ν₁ ν₂ : H → ℕ}
    (hν : ν₁ ≠ ν₂) :
    ∫ u : H → unitInterval,
        tentEigenfun H ν₁ (fun j ↦ if hj : j ∈ H then u ⟨j, hj⟩ else 1) *
          tentEigenfun H ν₂ (fun j ↦ if hj : j ∈ H then u ⟨j, hj⟩ else 1) = 0 := by
  rw [integral_tentEigenfun_mul, ite_eq_right_iff.mpr fun h ↦ (hν h).elim]

/-- $L^2(C_H)$ unit normalization of each multivariate sine eigenfunction `tentEigenfun H ν`. -/
theorem integral_tentEigenfun_sq {p : ℕ} (H : Finset (Fin p)) (ν : H → ℕ) :
    ∫ u : H → unitInterval,
        (tentEigenfun H ν (fun j ↦ if hj : j ∈ H then u ⟨j, hj⟩ else 1)) ^ 2 = 1 := by
  simp_rw [sq]
  rw [integral_tentEigenfun_mul, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]

private theorem hasSum_fintype_prod_real {κ : Type*} [Fintype κ]
    {f : κ → ℕ → ℝ} {a : κ → ℝ}
    (hf : ∀ i, Summable (fun n ↦ |f i n|)) (hsum : ∀ i, HasSum (f i) (a i)) :
    HasSum (fun ν : κ → ℕ ↦ ∏ i : κ, f i (ν i)) (∏ i : κ, a i) := by
  classical
  have haux : ∀ (S : Finset κ),
      Summable (fun ν : S → ℕ ↦ ∏ i : S, |f i.1 (ν i)|) ∧
        HasSum (fun ν : S → ℕ ↦ ∏ i : S, f i.1 (ν i)) (∏ i ∈ S, a i) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨(hasSum_fintype (fun ν : ↥(∅ : Finset κ) → ℕ ↦
          ∏ i : ↥(∅ : Finset κ), |f i.1 (ν i)|)).summable, ?_⟩
      have h1 : (∑ ν : ↥(∅ : Finset κ) → ℕ, ∏ i : ↥(∅ : Finset κ), f i.1 (ν i)) =
          ∏ i ∈ (∅ : Finset κ), a i := by simp
      rw [← h1]
      exact hasSum_fintype (fun ν : ↥(∅ : Finset κ) → ℕ ↦
        ∏ i : ↥(∅ : Finset κ), f i.1 (ν i))
    | @insert i S hi ih =>
      let e : (↥(insert i S) → ℕ) ≃ ℕ × (↥S → ℕ) :=
        { toFun ν := (ν ⟨i, Finset.mem_insert_self i S⟩,
            fun j : ↥S ↦ ν ⟨j.1, Finset.mem_insert_of_mem j.2⟩)
          invFun p (j : ↥(insert i S)) :=
            if hj : j.1 = i then p.1
            else p.2 ⟨j.1, Finset.mem_of_mem_insert_of_ne j.2 hj⟩
          left_inv ν := by
            ext ⟨j, hj⟩
            by_cases hji : j = i
            · subst hji; simp
            · simp [hji]
          right_inv p := by
            rcases p with ⟨n, ν'⟩
            ext
            · simp
            · rename_i j
              have hji : j.1 ≠ i := ne_of_mem_of_not_mem j.2 hi
              simp [hji] }
      have hfactor : ∀ (g : κ → ℕ → ℝ) (p : ℕ × (↥S → ℕ)),
          (∏ j : ↥(insert i S), g j.1 (e.symm p j)) = g i p.1 * ∏ j : ↥S, g j.1 (p.2 j) := by
        intro g ⟨n, ν'⟩
        have h1 : (∏ j : ↥(insert i S), g j.1 (e.symm (n, ν') j)) =
            ∏ x ∈ insert i S,
              if hx : x ∈ insert i S then g x (e.symm (n, ν') ⟨x, hx⟩) else 0 := by
          rw [← Finset.prod_coe_sort (insert i S)]
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          simp [j.2]
        have h2 : (∏ j : ↥S, g j.1 (ν' j)) =
            ∏ x ∈ S,
              if hx : x ∈ insert i S then g x (e.symm (n, ν') ⟨x, hx⟩) else 0 := by
          rw [← Finset.prod_coe_sort S]
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          have hx : j.1 ∈ insert i S := Finset.mem_insert_of_mem j.2
          have hji : j.1 ≠ i := ne_of_mem_of_not_mem j.2 hi
          simp [e, hx, hji]
        rw [h1, Finset.prod_insert hi, h2]
        simp [e]
      have habs_prod : Summable (fun p : ℕ × (↥S → ℕ) ↦
          |f i p.1| * ∏ j : ↥S, |f j.1 (p.2 j)|) :=
        Summable.mul_of_nonneg (hf i) ih.1 (fun _ ↦ abs_nonneg _)
          (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
      have hprod_sum : Summable (fun p : ℕ × (↥S → ℕ) ↦
          f i p.1 * ∏ j : ↥S, f j.1 (p.2 j)) := by
        refine habs_prod.of_norm_bounded fun p ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
      refine ⟨?_, ?_⟩
      · rw [← e.symm.summable_iff]
        exact habs_prod.congr fun p ↦ (hfactor (fun j n ↦ |f j n|) p).symm
      · rw [Finset.prod_insert hi, ← e.symm.hasSum_iff]
        exact ((hsum i).mul ih.2 hprod_sum).congr_fun fun p ↦ hfactor f p
  let eUniv : (κ → ℕ) ≃ (↥(Finset.univ : Finset κ) → ℕ) :=
    { toFun ν i := ν i.1
      invFun ν i := ν ⟨i, Finset.mem_univ i⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [← eUniv.symm.hasSum_iff]
  exact (haux Finset.univ).2.congr_fun fun ν ↦
    (Finset.prod_coe_sort Finset.univ fun i ↦ f i (ν ⟨i, Finset.mem_univ i⟩)).symm

private theorem one_div_succ_mul_pi_sq_mul_sin (k : ℕ) (x y : ℝ) :
    ((1 : ℝ) / ((((k : ℝ) + 1) * Real.pi) ^ 2)) *
        (√2 * Real.sin (((k : ℝ) + 1) * Real.pi * x)) *
        (√2 * Real.sin (((k : ℝ) + 1) * Real.pi * y)) =
      klKernelTerm 1 x y k := by
  rw [klKernelTerm_def, div_one, div_one]
  calc ((1 : ℝ) / ((((k : ℝ) + 1) * Real.pi) ^ 2)) *
        (√2 * Real.sin (((k : ℝ) + 1) * Real.pi * x)) *
        (√2 * Real.sin (((k : ℝ) + 1) * Real.pi * y))
      = (√2 ^ 2 * 1 * (Real.pi ^ 2)⁻¹) *
          (Real.sin (((k : ℝ) + 1) * Real.pi * x) *
            Real.sin (((k : ℝ) + 1) * Real.pi * y) * (((k : ℝ) + 1) ^ 2)⁻¹) := by
          simp only [div_eq_mul_inv, mul_pow, mul_inv]; ring
    _ = (2 * 1 / Real.pi ^ 2) *
          (Real.sin (((k : ℝ) + 1) * Real.pi * x) *
            Real.sin (((k : ℝ) + 1) * Real.pi * y) / ((k : ℝ) + 1) ^ 2) := by
          rw [Real.sq_sqrt (by norm_num)]; simp only [div_eq_mul_inv]

private theorem tentEigenval_mul_eigenfun_eq_prod {p : ℕ} (H : Finset (Fin p)) (ν : H → ℕ)
    (s t : Cube01 p) :
    tentEigenval H ν * tentEigenfun H ν s * tentEigenfun H ν t =
      ∏ j : H, klKernelTerm 1 (s j.1 : ℝ) (t j.1 : ℝ) (ν j) := by
  rw [tentEigenval_def, tentEigenfun_def, tentEigenfun_def,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ ↦
    one_div_succ_mul_pi_sq_mul_sin (ν j) (s j.1 : ℝ) (t j.1 : ℝ)

/-- **Mercer kernel expansion** of the Brownian $H$-tent covariance kernel in terms of
`tentEigenval H ν` and `tentEigenfun H ν`. -/
theorem hasSum_tentEigenval_mul_eigenfun {p : ℕ} (H : Finset (Fin p)) (s t : Cube01 p) :
    HasSum (fun ν : H → ℕ ↦ tentEigenval H ν * tentEigenfun H ν s * tentEigenfun H ν t)
      (brownianTentCov H s t) := by
  simp_rw [tentEigenval_mul_eigenfun_eq_prod]
  have heq : brownianTentCov H s t =
      ∏ j : H, (min (s j.1 : ℝ) (t j.1 : ℝ) - (s j.1 : ℝ) * (t j.1 : ℝ) / 1) := by
    rw [brownianTentCov_def, ← Finset.prod_coe_sort H]
    refine Finset.prod_congr rfl fun j _ ↦ by ring
  rw [heq]
  exact hasSum_fintype_prod_real
    (fun j ↦ (summable_klKernelTerm 1 (s j.1 : ℝ) (t j.1 : ℝ)).abs)
    (fun j ↦ hasSum_klKernelTerm zero_lt_one (s j.1).2.1 (s j.1).2.2 (t j.1).2.1 (t j.1).2.2)

/-- `tsum` form of the Mercer kernel expansion of `brownianTentCov H s t`. -/
theorem tsum_tentEigenval_mul_eigenfun {p : ℕ} (H : Finset (Fin p)) (s t : Cube01 p) :
    (∑' ν : H → ℕ, tentEigenval H ν * tentEigenfun H ν s * tentEigenfun H ν t) =
      brownianTentCov H s t :=
  (hasSum_tentEigenval_mul_eigenfun H s t).tsum_eq

private theorem hasSum_one_div_succ_mul_pi_sq :
    HasSum (fun k : ℕ ↦ (1 : ℝ) / ((((k : ℝ) + 1) * Real.pi) ^ 2)) (1 / 6) := by
  have hk1 : (1 : ℕ) ≠ 0 := one_ne_zero
  have hcos := hasSum_one_div_nat_pow_mul_cos (k := 1) hk1 (x := 0) ⟨le_rfl, zero_le_one⟩
  have hb2 : (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli (2 * 1))).eval 0 = 6⁻¹ := by
    change bernoulliFun (2 * 1) 0 = 6⁻¹
    rw [show (2 * 1 : ℕ) = 2 by rfl, bernoulliFun_two 0]
    ring
  rw [hb2] at hcos
  have hshift := (hasSum_nat_add_iff' (f := fun n : ℕ ↦
      (1 : ℝ) / (n : ℝ) ^ (2 * 1) * Real.cos (2 * Real.pi * (n : ℝ) * 0)) 1).mpr hcos
  simp only [Finset.sum_range_one, Nat.cast_zero, mul_zero, Real.cos_zero, mul_one,
    zero_pow (by decide : 2 ≠ 0), div_zero, sub_zero] at hshift
  have hmul := hshift.mul_left ((1 : ℝ) / Real.pi ^ 2)
  have hval : ((1 : ℝ) / Real.pi ^ 2) *
      ((-1 : ℝ) ^ (1 + 1) * (2 * Real.pi) ^ (2 * 1) / 2 / (Nat.factorial (2 * 1) : ℝ) * 6⁻¹) =
      1 / 6 := by
    have hfac : (Nat.factorial (2 * 1) : ℝ) = 2 := by norm_num [Nat.factorial]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    rw [hfac]
    calc ((1 : ℝ) / Real.pi ^ 2) * ((-1 : ℝ) ^ 2 * (2 * Real.pi) ^ 2 / 2 / 2 * 6⁻¹)
        = (Real.pi ^ 2 * (Real.pi ^ 2)⁻¹) * (1 / 6) := by
            simp only [div_eq_mul_inv]; ring
      _ = 1 / 6 := by rw [mul_inv_cancel₀ (pow_ne_zero 2 hpi), one_mul]
  rw [hval] at hmul
  refine hmul.congr_fun fun k ↦ ?_
  push_cast
  simp only [div_eq_mul_inv, mul_pow, mul_inv]
  ring

private theorem summable_abs_one_div_succ_mul_pi_sq :
    Summable (fun k : ℕ ↦ |(1 : ℝ) / ((((k : ℝ) + 1) * Real.pi) ^ 2)|) :=
  hasSum_one_div_succ_mul_pi_sq.summable.abs

/-- `HasSum` identity for the eigenvalues of the Brownian $H$-tent covariance operator:
$\sum_{\boldsymbol{\nu} \in \mathbb{N}^{\#H}} \lambda_{\boldsymbol{\nu}} = 6^{-\#H}$. -/
theorem hasSum_tentEigenval {p : ℕ} (H : Finset (Fin p)) :
    HasSum (tentEigenval H) ((1 / 6 : ℝ) ^ H.card) := by
  have heq : ((1 / 6 : ℝ) ^ H.card) = ∏ _j : H, (1 / 6 : ℝ) := by simp
  rw [heq]
  exact hasSum_fintype_prod_real
    (f := fun (_ : H) (k : ℕ) ↦ (1 : ℝ) / ((((k : ℝ) + 1) * Real.pi) ^ 2))
    (a := fun _ : H ↦ (1 / 6 : ℝ))
    (fun _ ↦ summable_abs_one_div_succ_mul_pi_sq)
    (fun _ ↦ hasSum_one_div_succ_mul_pi_sq)

/-- Summability of the eigenvalues `tentEigenval H ν` across `ν : H → ℕ`. -/
theorem summable_tentEigenval {p : ℕ} (H : Finset (Fin p)) :
    Summable (tentEigenval H) :=
  (hasSum_tentEigenval H).summable

/-- Trace formula $\sum_{\boldsymbol{\nu} \in \mathbb{N}^{\#H}} \lambda_{\boldsymbol{\nu}} =
6^{-\#H}$ for the Brownian $H$-tent covariance operator. -/
theorem tsum_tentEigenval {p : ℕ} (H : Finset (Fin p)) :
    ∑' ν : H → ℕ, tentEigenval H ν = (1 / 6 : ℝ) ^ H.card :=
  (hasSum_tentEigenval H).tsum_eq

/-- Karhunen–Loève series expansion (Eq. (3))
$\sum_{\boldsymbol{\nu} \in \mathbb{N}^{\#H}} \sqrt{\lambda_{\boldsymbol{\nu}}}
Z_{\boldsymbol{\nu}} \psi_{\boldsymbol{\nu}}(\mathbf{t})$ of a Brownian $H$-tent. -/
def klTentSeries {p : ℕ} (H : Finset (Fin p)) (Z : (H → ℕ) → ℝ) (t : Cube01 p) : ℝ :=
  ∑' ν : H → ℕ, √(tentEigenval H ν) * Z ν * tentEigenfun H ν t

/-- Definitional unfolding of `klTentSeries`. -/
theorem klTentSeries_def {p : ℕ} (H : Finset (Fin p)) (Z : (H → ℕ) → ℝ) (t : Cube01 p) :
    klTentSeries H Z t =
      ∑' ν : H → ℕ, √(tentEigenval H ν) * Z ν * tentEigenfun H ν t := by
  rfl

/-- Squared $L^2(C_H)$ norm series (Eq. (4))
$\|T_H\|_{L^2(C_H)}^2 = \sum_{\boldsymbol{\nu} \in \mathbb{N}^{\#H}}
\lambda_{\boldsymbol{\nu}} Z_{\boldsymbol{\nu}}^2$ of a Brownian $H$-tent. -/
def tentSqNormSeries {p : ℕ} (H : Finset (Fin p)) (Z : (H → ℕ) → ℝ) : ℝ :=
  ∑' ν : H → ℕ, tentEigenval H ν * (Z ν) ^ 2

/-- Definitional unfolding of `tentSqNormSeries`. -/
theorem tentSqNormSeries_def {p : ℕ} (H : Finset (Fin p)) (Z : (H → ℕ) → ℝ) :
    tentSqNormSeries H Z = ∑' ν : H → ℕ, tentEigenval H ν * (Z ν) ^ 2 := by
  rfl

/-- Nonnegativity of `tentSqNormSeries H Z`. -/
theorem tentSqNormSeries_nonneg {p : ℕ} (H : Finset (Fin p)) (Z : (H → ℕ) → ℝ) :
    0 ≤ tentSqNormSeries H Z := by
  rw [tentSqNormSeries_def]
  exact tsum_nonneg fun ν ↦ mul_nonneg (tentEigenval_nonneg H ν) (sq_nonneg _)

/-- Cumulative distribution function
$P_H(x) = \mathbf{P}\{\|T_H\|_{L^2(C_H)}^2 \le x\}$
of the squared $L^2(C_H)$ norm of a Brownian $H$-tent under i.i.d. standard normal
Karhunen–Loève coefficients. -/
def brownianTentSqNormCdf {p : ℕ} (H : Finset (Fin p)) (x : ℝ) : ℝ :=
  (Measure.infinitePi (fun _ : H → ℕ ↦ gaussianReal 0 1)).real
    {z | tentSqNormSeries H z ≤ x}

/-- Definitional unfolding of `brownianTentSqNormCdf`. -/
theorem brownianTentSqNormCdf_def {p : ℕ} (H : Finset (Fin p)) (x : ℝ) :
    brownianTentSqNormCdf H x =
      (Measure.infinitePi (fun _ : H → ℕ ↦ gaussianReal 0 1)).real
        {z | tentSqNormSeries H z ≤ x} := by
  rfl

/-- Monotonicity of `brownianTentSqNormCdf H`. -/
theorem monotone_brownianTentSqNormCdf {p : ℕ} (H : Finset (Fin p)) :
    Monotone (brownianTentSqNormCdf H) := by
  intro x y hxy
  rw [brownianTentSqNormCdf_def, brownianTentSqNormCdf_def]
  exact measureReal_mono (fun z hz ↦ le_trans hz hxy)

/-- Nonnegativity of `brownianTentSqNormCdf H x`. -/
theorem brownianTentSqNormCdf_nonneg {p : ℕ} (H : Finset (Fin p)) (x : ℝ) :
    0 ≤ brownianTentSqNormCdf H x :=
  measureReal_nonneg

/-- Upper bound `brownianTentSqNormCdf H x ≤ 1`. -/
theorem brownianTentSqNormCdf_le_one {p : ℕ} (H : Finset (Fin p)) (x : ℝ) :
    brownianTentSqNormCdf H x ≤ 1 := by
  rw [brownianTentSqNormCdf_def, measureReal_def]
  exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one

private theorem ae_summable_tentSqNormSeries {p : ℕ} (H : Finset (Fin p)) :
    ∀ᵐ z ∂(Measure.infinitePi (fun _ : H → ℕ ↦ gaussianReal 0 1)),
      Summable (fun ν : H → ℕ ↦ tentEigenval H ν * (z ν) ^ 2) := by
  let μ := Measure.infinitePi (fun _ : H → ℕ ↦ gaussianReal 0 1)
  have hmeas : ∀ ν : H → ℕ,
      Measurable (fun z : (H → ℕ) → ℝ ↦ ENNReal.ofReal (tentEigenval H ν * (z ν) ^ 2)) :=
    fun ν ↦ ENNReal.measurable_ofReal.comp
      (measurable_const.mul ((measurable_pi_apply ν).pow_const 2))
  have hterm : ∀ ν : H → ℕ,
      ∫⁻ z, ENNReal.ofReal (tentEigenval H ν * (z ν) ^ 2) ∂μ =
        ENNReal.ofReal (tentEigenval H ν) := by
    intro ν
    have hlaw : HasLaw (fun z : (H → ℕ) → ℝ ↦ z ν) (gaussianReal 0 1) μ :=
      ⟨(measurable_pi_apply ν).aemeasurable, Measure.infinitePi_map_eval _ ν⟩
    have hint : Integrable (fun z : (H → ℕ) → ℝ ↦ tentEigenval H ν * (z ν) ^ 2) μ :=
      (hlaw.hasGaussianLaw.memLp_two.integrable_sq).const_mul (tentEigenval H ν)
    rw [← ofReal_integral_eq_lintegral_ofReal hint
        (Filter.Eventually.of_forall fun z ↦
          mul_nonneg (tentEigenval_nonneg H ν) (sq_nonneg _)),
      integral_const_mul]
    have hsq_eq : (fun z : (H → ℕ) → ℝ ↦ (z ν) ^ 2) =
        (fun x : ℝ ↦ x ^ 2) ∘ fun z ↦ z ν := rfl
    rw [hsq_eq, hlaw.integral_comp (by fun_prop), TauCeti.Probability.integral_sq_gaussianReal]
    norm_num
  have hlt : ∫⁻ z, ∑' ν : H → ℕ, ENNReal.ofReal (tentEigenval H ν * (z ν) ^ 2) ∂μ < ⊤ := by
    rw [lintegral_tsum fun ν ↦ (hmeas ν).aemeasurable]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun ν ↦ tentEigenval_nonneg H ν) (summable_tentEigenval H),
      tsum_tentEigenval]
    exact ENNReal.ofReal_lt_top
  filter_upwards [ae_lt_top' (Measurable.tsum hmeas).aemeasurable hlt.ne] with z hz
  have hsum_real := ENNReal.summable_toReal hz.ne
  refine hsum_real.congr fun ν ↦ ?_
  exact ENNReal.toReal_ofReal (mul_nonneg (tentEigenval_nonneg H ν) (sq_nonneg _))

private theorem gaussianReal_std_real_Ioi_pos (M : ℝ) :
    0 < (gaussianReal 0 1).real (Set.Ioi M) := by
  have hv : (1 : ℝ≥0) ≠ 0 := one_ne_zero
  rw [measureReal_def, gaussianReal_apply_eq_integral 0 hv (Set.Ioi M),
    ENNReal.toReal_ofReal (integral_nonneg fun x ↦ gaussianPDFReal_nonneg 0 1 x),
    integral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall fun x ↦ gaussianPDFReal_nonneg 0 1 x)
      (integrable_gaussianPDFReal 0 1).restrict]
  have hsupp : Function.support (gaussianPDFReal 0 1) = Set.univ := by
    ext x; simp [(gaussianPDFReal_pos 0 1 x hv).ne']
  rw [hsupp, Measure.restrict_apply_univ, Real.volume_Ioi]
  simp

private theorem continuous_gaussianReal_std_real_Iic :
    Continuous (fun r : ℝ ↦ (gaussianReal 0 1).real (Set.Iic r)) := by
  have hv : (1 : ℝ≥0) ≠ 0 := one_ne_zero
  rw [continuous_iff_continuousAt]
  intro (r₀ : ℝ)
  have heq : (fun r : ℝ ↦ (gaussianReal 0 1).real (Set.Iic r)) =
      fun r : ℝ ↦ ∫ x, (Set.Iic r).indicator (gaussianPDFReal 0 1) x := by
    ext r
    rw [measureReal_def, gaussianReal_apply_eq_integral 0 hv (Set.Iic r),
      ENNReal.toReal_ofReal (integral_nonneg fun x ↦ gaussianPDFReal_nonneg 0 1 x),
      integral_indicator measurableSet_Iic]
  rw [heq]
  refine MeasureTheory.continuousAt_of_dominated
    (F := fun r x ↦ (Set.Iic r).indicator (gaussianPDFReal 0 1) x)
    (bound := gaussianPDFReal 0 1)
    (Filter.Eventually.of_forall fun r ↦
      ((integrable_gaussianPDFReal 0 1).indicator measurableSet_Iic).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun r ↦ Filter.Eventually.of_forall fun x ↦ ?_)
    (integrable_gaussianPDFReal 0 1)
    ?_
  · rw [Real.norm_eq_abs, abs_of_nonneg
      (Set.indicator_nonneg (fun y _ ↦ gaussianPDFReal_nonneg 0 1 y) x)]
    by_cases hx : x ∈ Set.Iic r
    · simp [hx]
    · simp [hx, gaussianPDFReal_nonneg 0 1 x]
  · have hne : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ r₀ := by rw [ae_iff]; simp
    filter_upwards [hne] with x hxr
    rcases lt_or_gt_of_ne hxr with hlt | hgt
    · refine (continuousAt_const (y := gaussianPDFReal 0 1 x)).congr ?_
      filter_upwards [eventually_gt_nhds hlt] with r hr
      simp [Set.indicator_of_mem (Set.mem_Iic.mpr (le_of_lt hr))]
    · refine (continuousAt_const (y := 0)).congr ?_
      filter_upwards [eventually_lt_nhds hgt] with r hr
      simp [Set.indicator_of_notMem (fun h : x ∈ Set.Iic r ↦ not_le_of_gt hr (Set.mem_Iic.mp h))]

/-- Strict tail positivity (`P_H(x) < 1` for every `x : ℝ`) whenever `H.Nonempty`. -/
theorem brownianTentSqNormCdf_lt_one {p : ℕ} {H : Finset (Fin p)} (hH : H.Nonempty) (x : ℝ) :
    brownianTentSqNormCdf H x < 1 := by
  let μ := Measure.infinitePi (fun _ : H → ℕ ↦ gaussianReal 0 1)
  have : Nonempty H := ⟨⟨hH.choose, hH.choose_spec⟩⟩
  let ν₀ : H → ℕ := fun _ ↦ 0
  let lam0 : ℝ := tentEigenval H ν₀
  have hlam0 : 0 < lam0 := tentEigenval_pos H ν₀
  let M : ℝ := Real.sqrt (max 0 x / lam0) + 1
  have hM_pos : 0 < M := by positivity
  have hM_sq : x < lam0 * M ^ 2 := by
    have h1 : Real.sqrt (max 0 x / lam0) < M := by dsimp [M]; linarith
    have h2 : max 0 x / lam0 < M ^ 2 := by
      calc max 0 x / lam0 = Real.sqrt (max 0 x / lam0) ^ 2 :=
            (Real.sq_sqrt (div_nonneg (le_max_left 0 x) hlam0.le)).symm
        _ < M ^ 2 := sq_lt_sq.mpr (by
            rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos hM_pos]; exact h1)
    have h3 : max 0 x < lam0 * M ^ 2 := by
      rw [mul_comm]; exact (div_lt_iff₀ hlam0).mp h2
    exact lt_of_le_of_lt (le_max_right 0 x) h3
  have hsub : {z : (H → ℕ) → ℝ | tentSqNormSeries H z ≤ x} ⊆
      {z | z ν₀ ≤ M} ∪
        {z | ¬ Summable (fun ν : H → ℕ ↦ tentEigenval H ν * (z ν) ^ 2)} := by
    intro z hz
    change tentSqNormSeries H z ≤ x at hz
    by_cases hsum : Summable (fun ν : H → ℕ ↦ tentEigenval H ν * (z ν) ^ 2)
    · refine Or.inl ?_
      by_contra hgt
      have hgt' : M < z ν₀ := not_le.mp hgt
      have hz_sq : M ^ 2 < (z ν₀) ^ 2 :=
        sq_lt_sq.mpr (by rw [abs_of_pos hM_pos, abs_of_pos (hM_pos.trans hgt')]; exact hgt')
      have hle : lam0 * (z ν₀) ^ 2 ≤ tentSqNormSeries H z :=
        hsum.le_tsum ν₀ fun ν _ ↦ mul_nonneg (tentEigenval_nonneg H ν) (sq_nonneg _)
      linarith [hM_sq.trans (mul_lt_mul_of_pos_left hz_sq hlam0)]
    · exact Or.inr hsum
  have hnull : μ {z | ¬ Summable (fun ν : H → ℕ ↦ tentEigenval H ν * (z ν) ^ 2)} = 0 :=
    ae_iff.mp (ae_summable_tentSqNormSeries H)
  have hmeas_Iic : MeasurableSet {z : (H → ℕ) → ℝ | z ν₀ ≤ M} :=
    measurableSet_le (measurable_pi_apply ν₀) measurable_const
  have hle_union : brownianTentSqNormCdf H x ≤ μ.real {z : (H → ℕ) → ℝ | z ν₀ ≤ M} := by
    rw [brownianTentSqNormCdf_def]
    calc μ.real {z | tentSqNormSeries H z ≤ x}
        ≤ μ.real ({z : (H → ℕ) → ℝ | z ν₀ ≤ M} ∪
            {z | ¬ Summable (fun ν : H → ℕ ↦ tentEigenval H ν * (z ν) ^ 2)}) :=
          measureReal_mono hsub
      _ ≤ μ.real {z : (H → ℕ) → ℝ | z ν₀ ≤ M} +
            μ.real {z | ¬ Summable (fun ν : H → ℕ ↦ tentEigenval H ν * (z ν) ^ 2)} :=
          measureReal_union_le _ _
      _ = μ.real {z : (H → ℕ) → ℝ | z ν₀ ≤ M} := by simp [measureReal_def, hnull]
  have hcompl : μ.real {z : (H → ℕ) → ℝ | z ν₀ ≤ M} =
      1 - (gaussianReal 0 1).real (Set.Ioi M) := by
    have hlaw : μ.map (fun z : (H → ℕ) → ℝ ↦ z ν₀) = gaussianReal 0 1 :=
      Measure.infinitePi_map_eval _ ν₀
    have h1 : μ.real {z : (H → ℕ) → ℝ | z ν₀ ≤ M} =
        (gaussianReal 0 1).real (Set.Iic M) := by
      have hpre : {z : (H → ℕ) → ℝ | z ν₀ ≤ M} =
          (fun z : (H → ℕ) → ℝ ↦ z ν₀) ⁻¹' Set.Iic M := rfl
      rw [hpre, measureReal_def, ← Measure.map_apply (measurable_pi_apply ν₀) measurableSet_Iic,
        hlaw, measureReal_def]
    rw [h1, ← Set.compl_Iic, measureReal_def (s := (Set.Iic M)ᶜ),
      measure_compl measurableSet_Iic (measure_ne_top (gaussianReal 0 1) _),
      measure_univ, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top,
      ENNReal.toReal_one, measureReal_def]
    ring
  linarith [gaussianReal_std_real_Ioi_pos M]

/-- Continuity of the cumulative distribution function `brownianTentSqNormCdf H` on `ℝ` whenever
`H.Nonempty`. -/
theorem continuous_brownianTentSqNormCdf {p : ℕ} {H : Finset (Fin p)} (hH : H.Nonempty) :
    Continuous (brownianTentSqNormCdf H) := by
  let μ := Measure.infinitePi (fun _ : H → ℕ ↦ gaussianReal 0 1)
  have : Nonempty H := ⟨⟨hH.choose, hH.choose_spec⟩⟩
  let ν₀ : H → ℕ := fun _ ↦ 0
  let lam0 : ℝ := tentEigenval H ν₀
  have hlam0 : 0 < lam0 := tentEigenval_pos H ν₀
  let T₀ : Set (H → ℕ) := {ν₀}ᶜ
  let μ_rest : Measure (T₀ → ℝ) := Measure.infinitePi (fun _ : T₀ ↦ gaussianReal 0 1)
  let Y : (T₀ → ℝ) → ℝ := fun w ↦ ∑' τ : T₀, tentEigenval H τ.1 * (w τ) ^ 2
  have hY_meas : Measurable Y := by
    have heq : Y = fun w ↦
        (∑' τ : T₀, ENNReal.ofReal (tentEigenval H τ.1 * (w τ) ^ 2)).toReal := by
      ext w
      rw [ENNReal.tsum_toReal_eq (fun _ ↦ ENNReal.ofReal_ne_top)]
      refine tsum_congr fun τ ↦ ?_
      exact (ENNReal.toReal_ofReal (mul_nonneg (tentEigenval_nonneg H τ.1) (sq_nonneg _))).symm
    rw [heq]
    exact (Measurable.tsum fun τ : T₀ ↦ ENNReal.measurable_ofReal.comp
      (measurable_const.mul ((measurable_pi_apply τ).pow_const 2))).ennreal_toReal
  have hae_split : ∀ᵐ z ∂μ,
      tentSqNormSeries H z = lam0 * (z ν₀) ^ 2 + Y (T₀.domRestrict z) := by
    filter_upwards [ae_summable_tentSqNormSeries H] with z hsum
    rw [tentSqNormSeries_def]
    have hsplit := ((hsum.subtype (· ∈ ({ν₀} : Set (H → ℕ)))).tsum_add_tsum_compl
      (hsum.subtype (· ∈ ({ν₀} : Set (H → ℕ))ᶜ))).symm
    have hsingle : ∑' ν : ({ν₀} : Set (H → ℕ)), tentEigenval H ν.1 * (z ν.1) ^ 2 =
        lam0 * (z ν₀) ^ 2 := by
      rw [tsum_eq_single ⟨ν₀, rfl⟩]
      rintro ⟨ν, hν⟩ hne
      exact False.elim (hne (Subtype.ext (Set.mem_singleton_iff.mp hν)))
    rw [hsplit, hsingle]
    rfl
  have hmap_pair : μ.map (fun z : (H → ℕ) → ℝ ↦ (z ν₀, T₀.domRestrict z)) =
      (gaussianReal 0 1).prod μ_rest := by
    have hdisj : Disjoint ({ν₀} : Set (H → ℕ)) T₀ :=
      disjoint_singleton_left.mpr (Set.notMem_compl_iff.mpr rfl)
    have hpi := TauCeti.Probability.infinitePi_map_pair_domRestrict
      (fun _ : H → ℕ ↦ gaussianReal 0 1) hdisj
    let eS : (({ν₀} : Set (H → ℕ)) → ℝ) ≃ᵐ ℝ :=
      { toFun f := f ⟨ν₀, rfl⟩
        invFun u _ := u
        left_inv f := by
          ext ⟨ν, hν⟩
          obtain rfl := Set.mem_singleton_iff.mp hν
          rfl
        right_inv _ := rfl
        measurable_toFun := measurable_pi_apply _
        measurable_invFun := Measurable.of_eval fun _ ↦ measurable_id }
    let eProd := eS.prodCongr (MeasurableEquiv.refl (T₀ → ℝ))
    have hcomp : (fun z : (H → ℕ) → ℝ ↦ (z ν₀, T₀.domRestrict z)) =
        eProd ∘
          (fun z : (H → ℕ) → ℝ ↦ (({ν₀} : Set (H → ℕ)).domRestrict z, T₀.domRestrict z)) := rfl
    have hcoe : (eProd : (({ν₀} : Set (H → ℕ)) → ℝ) × (T₀ → ℝ) → ℝ × (T₀ → ℝ)) =
        Prod.map eS id := rfl
    have hmap_prod :
        Measure.map (Prod.map eS id)
          ((Measure.infinitePi (fun _ : ({ν₀} : Set (H → ℕ)) ↦ gaussianReal 0 1)).prod
            (Measure.infinitePi (fun _ : T₀ ↦ gaussianReal 0 1))) =
          (Measure.map eS
              (Measure.infinitePi (fun _ : ({ν₀} : Set (H → ℕ)) ↦ gaussianReal 0 1))).prod
            (Measure.map id (Measure.infinitePi (fun _ : T₀ ↦ gaussianReal 0 1))) :=
      (Measure.map_prod_map _ _ eS.measurable measurable_id).symm
    rw [hcomp, ← Measure.map_map eProd.measurable
      ((Set.measurable_restrict _).prodMk (Set.measurable_restrict _)), hpi,
      hcoe, hmap_prod, Measure.map_id]
    congr 1
    have heS_eq : (eS : (({ν₀} : Set (H → ℕ)) → ℝ) → ℝ) = fun f ↦ f ⟨ν₀, rfl⟩ := rfl
    rw [heS_eq, Measure.infinitePi_map_eval]
  let r : ℝ → (T₀ → ℝ) → ℝ := fun x w ↦ Real.sqrt (max 0 (x - Y w) / lam0)
  let F : ℝ → (T₀ → ℝ) → ℝ := fun x w ↦
    if x < Y w then 0
    else (gaussianReal 0 1).real (Set.Iic (r x w)) -
      (gaussianReal 0 1).real (Set.Iic (-r x w))
  have hcdf_eq : ∀ x : ℝ, brownianTentSqNormCdf H x = ∫ w, F x w ∂μ_rest := by
    intro x
    rw [brownianTentSqNormCdf_def]
    have hae_set :
        {z : (H → ℕ) → ℝ | tentSqNormSeries H z ≤ x} =ᵐ[μ]
          {z : (H → ℕ) → ℝ | lam0 * (z ν₀) ^ 2 + Y (T₀.domRestrict z) ≤ x} := by
      filter_upwards [hae_split] with z hz; simp [hz]
    rw [measureReal_congr hae_set]
    let S : Set (ℝ × (T₀ → ℝ)) := {p | lam0 * p.1 ^ 2 + Y p.2 ≤ x}
    have hS_meas : MeasurableSet S :=
      measurableSet_le
        ((measurable_const.mul (measurable_fst.pow_const 2)).add (hY_meas.comp measurable_snd))
        measurable_const
    rw [show {z : (H → ℕ) → ℝ | lam0 * (z ν₀) ^ 2 + Y (T₀.domRestrict z) ≤ x} =
        (fun z : (H → ℕ) → ℝ ↦ (z ν₀, T₀.domRestrict z)) ⁻¹' S from rfl,
      measureReal_def,
      ← Measure.map_apply
        ((measurable_pi_apply ν₀).prodMk (Set.measurable_restrict T₀)) hS_meas,
      hmap_pair, Measure.prod_apply_symm hS_meas]
    have hint : Integrable (fun w : T₀ → ℝ ↦
        ((gaussianReal 0 1) ((fun u : ℝ ↦ (u, w)) ⁻¹' S)).toReal) μ_rest := by
      refine Integrable.of_bound
        ((measurable_measure_prodMk_right hS_meas).ennreal_toReal.aestronglyMeasurable) 1
        (Filter.Eventually.of_forall fun w ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
    have htoReal : (∫⁻ w, (gaussianReal 0 1) ((fun u : ℝ ↦ (u, w)) ⁻¹' S) ∂μ_rest).toReal =
        ∫ w, ((gaussianReal 0 1) ((fun u : ℝ ↦ (u, w)) ⁻¹' S)).toReal ∂μ_rest := by
      rw [integral_eq_lintegral_of_nonneg_ae
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) hint.aestronglyMeasurable]
      congr 1
      exact lintegral_congr fun w ↦
        (ENNReal.ofReal_toReal (measure_lt_top (gaussianReal 0 1) _).ne).symm
    rw [htoReal]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
    have hslice : ((fun u : ℝ ↦ (u, w)) ⁻¹' S) =
        if x < Y w then ∅ else Set.Icc (-r x w) (r x w) := by
      ext u
      simp only [S, Set.mem_preimage]
      change lam0 * u ^ 2 + Y w ≤ x ↔ u ∈ if x < Y w then ∅ else Set.Icc (-r x w) (r x w)
      by_cases hlt : x < Y w
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hlt).elim]
        have hnonneg : 0 ≤ lam0 * u ^ 2 := mul_nonneg hlam0.le (sq_nonneg u)
        simp only [Set.mem_empty_iff_false, iff_false, not_le]
        linarith
      · rw [ite_eq_right_iff.mpr fun h ↦ (hlt h).elim]
        have hle : Y w ≤ x := not_lt.mp hlt
        simp only [Set.mem_Icc, r, max_eq_right (sub_nonneg.mpr hle)]
        constructor
        · intro hu
          exact abs_le.mp (Real.abs_le_sqrt ((le_div_iff₀' hlam0).mpr (by linarith)))
        · rintro ⟨hu1, hu2⟩
          have habs : |u| ≤ Real.sqrt ((x - Y w) / lam0) := abs_le.mpr ⟨hu1, hu2⟩
          have hsq : u ^ 2 ≤ (x - Y w) / lam0 := by
            calc u ^ 2 = |u| ^ 2 := (sq_abs u).symm
              _ ≤ Real.sqrt ((x - Y w) / lam0) ^ 2 :=
                  sq_le_sq.mpr (by
                    rw [abs_of_nonneg (abs_nonneg u), abs_of_nonneg (Real.sqrt_nonneg _)]
                    exact habs)
              _ = (x - Y w) / lam0 := Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hle) hlam0.le)
          have hmul : lam0 * u ^ 2 ≤ x - Y w := (le_div_iff₀' hlam0).mp hsq
          linarith
    dsimp only
    rw [← measureReal_def, hslice]
    by_cases hlt : x < Y w
    · simp only [F, ite_eq_left_iff.mpr fun h ↦ (h hlt).elim, measureReal_def, measure_empty,
        ENNReal.toReal_zero]
    · simp only [F, hlt, ↓reduceIte]
      have hIcc : Set.Icc (-r x w) (r x w) = Set.Iic (r x w) \ Set.Iio (-r x w) := by
        ext u
        simp only [Set.mem_Icc, Set.mem_sdiff, Set.mem_Iic, Set.mem_Iio, not_lt]
        exact and_comm
      have hsub_set : Set.Iio (-r x w) ⊆ Set.Iic (r x w) :=
        fun u hu ↦ le_trans (le_of_lt hu)
          (by linarith [Real.sqrt_nonneg (max 0 (x - Y w) / lam0)])
      have : NullSingletonClass (gaussianReal 0 1) :=
        nullSingletonClass_gaussianReal one_ne_zero
      have hIio_eq : (gaussianReal 0 1) (Set.Iio (-r x w)) =
          (gaussianReal 0 1) (Set.Iic (-r x w)) := by
        rw [← Set.Iio_union_right,
          measure_union (Set.disjoint_singleton_right.mpr (Set.notMem_Iio.mpr le_rfl))
            (measurableSet_singleton _),
          measure_singleton, add_zero]
      rw [hIcc,
        measureReal_sdiff (μ := gaussianReal 0 1) hsub_set measurableSet_Iio,
        measureReal_def (s := Set.Iio (-r x w)), hIio_eq, ← measureReal_def]
  have hfun : brownianTentSqNormCdf H = fun x ↦ ∫ w, F x w ∂μ_rest := funext hcdf_eq
  rw [hfun]
  refine MeasureTheory.continuous_of_dominated (bound := fun _ : T₀ → ℝ ↦ (1 : ℝ)) ?_ ?_
    (integrable_const 1) ?_
  · intro x
    have hr_meas : Measurable (r x) :=
      Real.continuous_sqrt.measurable.comp
        ((measurable_const.max (measurable_const.sub hY_meas)).div_const lam0)
    exact (Measurable.ite (measurableSet_lt measurable_const hY_meas) measurable_const
      ((continuous_gaussianReal_std_real_Iic.measurable.comp hr_meas).sub
        (continuous_gaussianReal_std_real_Iic.measurable.comp hr_meas.neg))).aestronglyMeasurable
  · intro x
    refine Filter.Eventually.of_forall fun w ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg]
    · by_cases hlt : x < Y w
      · simp [F, hlt]
      · simp only [F, hlt, ↓reduceIte]
        have h1 : (gaussianReal 0 1).real (Set.Iic (r x w)) ≤ 1 :=
          (measureReal_mono (Set.subset_univ _)).trans_eq (by simp [measureReal_def])
        have h2 : 0 ≤ (gaussianReal 0 1).real (Set.Iic (-r x w)) := measureReal_nonneg
        linarith
    · by_cases hlt : x < Y w
      · simp [F, hlt]
      · simp only [F, hlt, ↓reduceIte]
        refine sub_nonneg.mpr (measureReal_mono fun u (hu : u ∈ Set.Iic (-r x w)) ↦ ?_)
        exact Set.mem_Iic.mpr ((Set.mem_Iic.mp hu).trans
          (by linarith [Real.sqrt_nonneg (max 0 (x - Y w) / lam0)]))
  · refine Filter.Eventually.of_forall fun w ↦ ?_
    have hr_cont : Continuous (fun x : ℝ ↦ r x w) :=
      Real.continuous_sqrt.comp
        ((continuous_const.max (continuous_id.sub continuous_const)).div_const lam0)
    have hFeq : (fun x : ℝ ↦ F x w) =
        fun x : ℝ ↦ (gaussianReal 0 1).real (Set.Iic (r x w)) -
          (gaussianReal 0 1).real (Set.Iic (-r x w)) := by
      ext x
      by_cases hlt : x < Y w
      · simp only [F, hlt, ↓reduceIte, r, max_eq_left (sub_nonpos.mpr hlt.le), zero_div,
          Real.sqrt_zero, neg_zero, sub_self]
      · simp [F, hlt]
    rw [hFeq]
    exact (continuous_gaussianReal_std_real_Iic.comp hr_cont).sub
      (continuous_gaussianReal_std_real_Iic.comp hr_cont.neg)

end Papers.arxiv_2509_06134
