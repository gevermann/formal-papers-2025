module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yanyan Dong and Zhibing Zhang, "Some remarks on
Liouville type theorems for the 3D steady tropical climate model", arXiv:2504.17285 (v1),
https://arxiv.org/abs/2504.17285. Original paper copyright (c) 2025 Yanyan Dong and Zhibing Zhang,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.StokesOseenExterior.DomainGeometry
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Sobolev.W1p.Zero

import PaperLib.Analysis.StokesOseenExterior.BogovskiiKernel
import PaperLib.Analysis.StokesOseenExterior.BogovskiiRaw
import PaperLib.Analysis.StokesOseenExterior.SpatialOperators
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Normed.Lp.SmoothApprox
import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Star-Shaped $L^q_0 \to W^{1,q}_0$ Bogovskii Operator ($1 < q < \infty$)

This module builds the $W^{1,q}_0(\Omega; \mathbb{R}^3)$ Sobolev framework ($1 \le q < \infty$)
and proves the bounded linear Bogovskii divergence right inverse on star-shaped domains in
$\mathbb{R}^3$ for every $1 < q < \infty$ (supporting Lemma 2.1 of `arXiv:2504.17285v1`):

1. **Vector Sobolev spaces and operators (`1 ≤ p`)**: `W1pVec`, `W1p0Vec`, `w1p0VecInclL`,
   `w1pPartialDerivLpL`, `sobolevDivW1pL`, `sobolevDivW1p0L`, `sobolevGradLpL`,
   `lpSetIntegralSubsetL`, and the closed zero-mean subspace `lpZeroMeanSubmodule`.
2. **Zero-mean test-function density in $L^q_0(\Omega)$**: proved via inner compact exhaustion
   and `MeasureTheory.MemLp.exist_contDiff_tsupport_subset_eLpNorm_sub_le`.
3. **Star-shaped Bogovskii right inverse (`1 < q < ∞`)**: `exists_bogovskii_starShaped_lq`, proved
   by passing the real part of the non-singular operator `TauCeti.PDE.bogovskiiRaw` through its
   Calderón–Zygmund $L^q$ gradient bounds (`exists_eLpNorm_partialDeriv_bogovskiiRawCoord_le`) and
   extending by density on $L^q_0(U)$.

## Main declarations

* `Papers.«arxiv-2504.17285».W1pVec`, `Papers.«arxiv-2504.17285».W1p0Vec`: $W^{1,p}$ and $W_0^{1,p}$
  vector fields on open sets in $\mathbb{R}^3$.
* `Papers.«arxiv-2504.17285».sobolevDivW1pL`, `Papers.«arxiv-2504.17285».sobolevDivW1p0L`,
  `Papers.«arxiv-2504.17285».sobolevGradLpL`: continuous weak divergence and Jacobian gradient.
* `Papers.«arxiv-2504.17285».lpZeroMeanSubmodule`: closed zero-mean subspace $L_0^p(\Omega)$.
* `Papers.«arxiv-2504.17285».exists_bogovskii_starShaped_lq`: bounded linear Bogovskii right
  inverse on star-shaped domains for all $1 < q < \infty$.

## Source correspondence

* `main.tex` (`arXiv:2504.17285v1`), Lemma 2.1 (`\label{Lem2.1}`,
  lines 356–367).
-/

public section

noncomputable section

namespace Papers.arxiv_2504_17285

open Filter Function MeasureTheory Metric Set TopologicalSpace TauCeti TauCeti.PDE
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal RealInnerProductSpace
open scoped Topology

private abbrev Euc3 := EuclideanSpace ℝ (Fin 3)

/-! ## Section 1: Vector Sobolev Spaces $W^{1,p}$, $W^{1,p}_0$, and $L^p_0$ -/

section VectorSobolevLq

private def piLpMap3L {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (T : X →L[ℝ] Y) :
    PiLp 2 (fun _ : Fin 3 ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin 3 ↦ Y) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ WithLp.toLp 2 (fun i ↦ T (u i))
      map_add' := fun u v ↦ PiLp.ext fun i ↦ map_add T (u i) (v i)
      map_smul' := fun c u ↦ PiLp.ext fun i ↦ map_smul T c (u i) }
    ‖T‖ fun u ↦ le_of_sq_le_sq (by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦
        (pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm (u i)) 2).trans_eq (mul_pow _ _ 2))
      (mul_nonneg (norm_nonneg T) (norm_nonneg u))

/-- Vector-valued Sobolev space $W^{1,p}(\Omega; \mathbb{R}^3)$ for $1 \le p \le \infty$. -/
abbrev W1pVec (Ω : Opens (EuclideanSpace ℝ (Fin 3))) (p : ℝ≥0∞) [Fact (1 ≤ p)] :=
  PiLp 2 (fun _ : Fin 3 ↦ W1p volume Ω p)

/-- Zero-boundary vector-valued Sobolev space $W^{1,p}_0(\Omega; \mathbb{R}^3)$. -/
abbrev W1p0Vec (Ω : Opens (EuclideanSpace ℝ (Fin 3))) (p : ℝ≥0∞) [Fact (1 ≤ p)] :=
  PiLp 2 (fun _ : Fin 3 ↦ W1p0 volume Ω p)

/-- Continuous linear integral functional `g ↦ ∫ x in M, g x` on `Lp ℝ p (volume.restrict Ω)`
for any measurable `M ⊆ Ω` of finite Lebesgue measure. -/
def lpSetIntegralSubsetL (Ω : Opens (EuclideanSpace ℝ (Fin 3))) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {M : Set (EuclideanSpace ℝ (Fin 3))} (hM_meas : MeasurableSet M)
    (hM_sub : M ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 3)))) (hM_fin : volume M < ⊤) :
    Lp ℝ p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))) →L[ℝ] ℝ :=
  let q' := ENNReal.conjExponent p
  let _ : p.HolderConjugate q' := ENNReal.HolderConjugate.conjExponent Fact.out
  let μΩ : Measure Euc3 := volume.restrict (Ω : Set Euc3)
  let χ : Euc3 → ℝ := M.indicator fun _ ↦ (1 : ℝ)
  have hχ : MemLp χ q' μΩ := by
    rw [memLp_indicator_iff_restrict hM_meas.nullMeasurableSet]
    have : IsFiniteMeasure (μΩ.restrict M) :=
      ⟨by simpa [μΩ, Measure.restrict_restrict_of_subset hM_sub] using hM_fin⟩
    exact memLp_const (1 : ℝ)
  have hint (g : Lp ℝ p μΩ) : Integrable (fun x ↦ g x * χ x) μΩ := (Lp.memLp g).integrable_mul hχ
  have heq_int (g : Lp ℝ p μΩ) : (∫ x in M, (g : Euc3 → ℝ) x) = ∫ x, g x * χ x ∂μΩ := by
    have hmul : (fun x ↦ (g : Euc3 → ℝ) x * χ x) = M.indicator (g : Euc3 → ℝ) := by
      ext x; by_cases hx : x ∈ M <;> simp [χ, hx]
    rw [hmul, integral_indicator hM_meas, Measure.restrict_restrict_of_subset hM_sub]
  LinearMap.mkContinuous
    { toFun := fun g ↦ ∫ x in M, (g : Euc3 → ℝ) x
      map_add' := fun f g ↦ by
        rw [heq_int (f + g), heq_int f, heq_int g, ← integral_add (hint f) (hint g)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add f g] with x hx
        rw [hx, Pi.add_apply, add_mul]
      map_smul' := fun c g ↦ by
        rw [heq_int (c • g), heq_int g, RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c g] with x hx
        rw [hx, Pi.smul_apply, smul_eq_mul]; ring }
    (eLpNorm χ q' μΩ).toReal fun g ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [heq_int g]
      have he : ‖∫ x, g x * χ x ∂μΩ‖ₑ ≤ ‖g‖ₑ * eLpNorm χ q' μΩ :=
        (TauCeti.enorm_integral_mul_le (μ := μΩ) (u := g) (v := χ)).trans_eq
          (by rw [Lp.eNorm_def])
      have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top eNorm_ne_top hχ.eLpNorm_ne_top) he
      rwa [ENNReal.toReal_mul, toReal_eNorm, mul_comm] at htr

@[simp]
theorem lpSetIntegralSubsetL_apply (Ω : Opens (EuclideanSpace ℝ (Fin 3))) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] {M : Set (EuclideanSpace ℝ (Fin 3))} (hM_meas : MeasurableSet M)
    (hM_sub : M ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 3)))) (hM_fin : volume M < ⊤)
    (g : Lp ℝ p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))))) :
    lpSetIntegralSubsetL Ω p hM_meas hM_sub hM_fin g =
      ∫ x in M, (g : EuclideanSpace ℝ (Fin 3) → ℝ) x := by
  rfl

/-- Zero-mean subspace $L^p_0(\Omega) \subseteq L^p(\Omega)$ of integrable functions on $\Omega$
with vanishing integral over $\Omega$. -/
def lpZeroMeanSubmodule (Ω : Opens (EuclideanSpace ℝ (Fin 3))) (p : ℝ≥0∞) :
    Submodule ℝ (Lp ℝ p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))))) where
  carrier := {g | Integrable (g : Euc3 → ℝ) (volume.restrict (Ω : Set Euc3)) ∧
    ∫ x in (Ω : Set Euc3), (g : Euc3 → ℝ) x = 0}
  add_mem' := fun {f g} ⟨hfI, hf0⟩ ⟨hgI, hg0⟩ ↦
    ⟨(hfI.add hgI).congr (Lp.coeFn_add f g).symm,
      (integral_congr_ae (Lp.coeFn_add f g)).trans <|
        (integral_add hfI hgI).trans (by rw [hf0, hg0, add_zero])⟩
  zero_mem' :=
    ⟨(integrable_zero _ _ _).congr (Lp.coeFn_zero ℝ p (volume.restrict (Ω : Set Euc3))).symm,
      (integral_congr_ae (Lp.coeFn_zero ℝ p _)).trans (by simp)⟩
  smul_mem' := fun c {g} ⟨hgI, hg0⟩ ↦
    ⟨(hgI.smul c).congr (Lp.coeFn_smul c g).symm,
      (integral_congr_ae (Lp.coeFn_smul c g)).trans <|
        (integral_const_mul c _).trans (by rw [hg0, mul_zero])⟩

variable {Ω : Opens (EuclideanSpace ℝ (Fin 3))} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Canonical isometric inclusion $W^{1,p}_0(\Omega; \mathbb{R}^3) \to W^{1,p}(\Omega;
\mathbb{R}^3)$. -/
def w1p0VecInclL : W1p0Vec Ω p →L[ℝ] W1pVec Ω p :=
  piLpMap3L (w1p0Submodule volume Ω p).toSubmodule.subtypeL

@[simp]
theorem w1p0VecInclL_apply (u : W1p0Vec Ω p) (i : Fin 3) :
    w1p0VecInclL u i = (u i : W1p volume Ω p) := by
  rfl

/-- The inclusion `w1p0VecInclL` preserves norms. -/
theorem norm_w1p0VecInclL (u : W1p0Vec Ω p) : ‖w1p0VecInclL u‖ = ‖u‖ := by
  have hsq : ‖w1p0VecInclL u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun _ _ ↦ rfl
  exact le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg u))
    (le_of_sq_le_sq hsq.ge (norm_nonneg (w1p0VecInclL u)))

/-- Weak $i$-th partial derivative $\partial_i : W^{1,p}(\Omega) \to L^p(\Omega)$. -/
def w1pPartialDerivLpL (i : Fin 3) :
    W1p volume Ω p →L[ℝ] Lp ℝ p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))) :=
  ((innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).compLpL p
    (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))))).comp W1p.gradientL

/-- Definitional unfolding of `w1pPartialDerivLpL`. -/
theorem w1pPartialDerivLpL_def (i : Fin 3) :
    w1pPartialDerivLpL (Ω := Ω) (p := p) i =
      ((innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).compLpL p
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))))).comp W1p.gradientL := by
  rfl

/-- Almost everywhere on $\Omega$, `w1pPartialDerivLpL i u` agrees with
$\langle \nabla u(x), e_i \rangle$. -/
theorem w1pPartialDerivLpL_apply_ae (i : Fin 3) (u : W1p volume Ω p) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))),
      w1pPartialDerivLpL i u x = ⟪W1p.gradient u x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ := by
  rw [w1pPartialDerivLpL_def, ContinuousLinearMap.comp_apply, W1p.gradientL_apply]
  filter_upwards [(innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).coeFn_compLpL (W1p.gradient u)]
    with x hx
  rw [hx, innerSL_apply_apply, real_inner_comm]

/-- Almost everywhere on $\Omega$, `w1pPartialDerivLpL i u x` equals `(W1p.gradient u x) i`. -/
theorem w1pPartialDerivLpL_apply_ae_coord (i : Fin 3) (u : W1p volume Ω p) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))),
      w1pPartialDerivLpL i u x = W1p.gradient u x i := by
  filter_upwards [w1pPartialDerivLpL_apply_ae i u] with x hx
  simp [hx, EuclideanSpace.inner_single_right]

/-- Weak divergence operator $\mathrm{div} : W^{1,p}(\Omega; \mathbb{R}^3) \to L^p(\Omega)$. -/
def sobolevDivW1pL :
    W1pVec Ω p →L[ℝ] Lp ℝ p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))) :=
  ∑ i : Fin 3, (w1pPartialDerivLpL i).comp (PiLp.proj 2 (fun _ : Fin 3 ↦ W1p volume Ω p) i)

@[simp]
theorem sobolevDivW1pL_apply (u : W1pVec Ω p) :
    sobolevDivW1pL u = ∑ i : Fin 3, w1pPartialDerivLpL i (u i) := by
  simp [sobolevDivW1pL]

/-- Weak divergence operator restricted to $W^{1,p}_0(\Omega; \mathbb{R}^3) \to L^p(\Omega)$. -/
def sobolevDivW1p0L :
    W1p0Vec Ω p →L[ℝ] Lp ℝ p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))) :=
  sobolevDivW1pL.comp w1p0VecInclL

@[simp]
theorem sobolevDivW1p0L_apply (u : W1p0Vec Ω p) :
    sobolevDivW1p0L u = sobolevDivW1pL (w1p0VecInclL u) := by
  rfl

private def singleGrad3L (j : Fin 3) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] PiLp 2 (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 3)) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ WithLp.toLp 2 (fun i : Fin 3 ↦ if i = j then v else 0)
      map_add' := fun u v ↦ PiLp.ext fun i ↦ by by_cases hi : i = j <;> simp [hi]
      map_smul' := fun c v ↦ PiLp.ext fun i ↦ by by_cases hi : i = j <;> simp [hi] }
    1 fun v ↦ by
      rw [one_mul]; refine le_of_sq_le_sq ?_ (norm_nonneg v)
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [PiLp.norm_sq_eq_of_L2]
      have hsum : (∑ i : Fin 3, ‖if i = j then v else (0 : Euc3)‖ ^ 2) =
          ∑ i : Fin 3, if i = j then ‖v‖ ^ 2 else 0 :=
        Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
      rw [hsum, Finset.sum_ite_eq' Finset.univ j]; simp

/-- Weak Jacobian gradient operator $W^{1,p}(\Omega; \mathbb{R}^3) \to L^p(\Omega;
(\mathbb{R}^3)^3)$ with fiberwise Frobenius norm. -/
def sobolevGradLpL :
    W1pVec Ω p →L[ℝ]
      Lp (PiLp 2 (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 3))) p
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))) :=
  ∑ j : Fin 3,
    ((singleGrad3L j).compLpL p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))))).comp
      (W1p.gradientL.comp (PiLp.proj 2 (fun _ : Fin 3 ↦ W1p volume Ω p) j))

/-- Almost everywhere on $\Omega$, `sobolevGradLpL u x j` equals `W1p.gradient (u j) x`. -/
theorem sobolevGradLpL_apply_ae (u : W1pVec Ω p) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))),
      sobolevGradLpL u x = WithLp.toLp 2 (fun j : Fin 3 ↦ W1p.gradient (u j) x) := by
  have hsum : sobolevGradLpL u =
      ∑ j : Fin 3,
        (singleGrad3L j).compLpL p (volume.restrict (Ω : Set Euc3)) (W1p.gradient (u j)) := by
    simp [sobolevGradLpL]
  rw [hsum]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
      (fun j : Fin 3 ↦
        (singleGrad3L j).compLpL p (volume.restrict (Ω : Set Euc3)) (W1p.gradient (u j))),
    ae_all_iff.mpr fun j : Fin 3 ↦
      (singleGrad3L j).coeFn_compLpL (W1p.gradient (u j))] with x h1 h2
  rw [h1]
  refine PiLp.ext fun i ↦ ?_
  have hcomp : ∀ s : Finset (Fin 3),
      (∑ j ∈ s, singleGrad3L j (W1p.gradient (u j) x)) i =
        ∑ j ∈ s, if i = j then W1p.gradient (u j) x else 0 := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, PiLp.add_apply, ih, Finset.sum_insert ha]; rfl
  simp_rw [h2]
  rw [hcomp Finset.univ, Finset.sum_ite_eq Finset.univ i]
  simp

omit [Fact (1 ≤ p)] in
private lemma lp_coeFn_finset_sum_euc3 {ι : Type*} (s : Finset ι) {μ : Measure Euc3}
    (f : ι → Lp ℝ p μ) :
    ((∑ i ∈ s, f i : Lp ℝ p μ) : Euc3 → ℝ) =ᵐ[μ] fun x ↦ ∑ i ∈ s, (f i : Euc3 → ℝ) x := by
  classical
  induction s using Finset.induction with
  | empty => exact (Lp.coeFn_zero ℝ p μ).mono fun x hx ↦ by simpa using hx
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x h1 h2
    rw [h1, Pi.add_apply, h2, Finset.sum_insert ha]

/-- Almost everywhere on $\Omega$, `sobolevDivW1pL u x` equals the sum of component partial
derivatives. -/
theorem sobolevDivW1pL_coeFn_ae (u : W1pVec Ω p) :
    (sobolevDivW1pL u : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))]
      fun x ↦ ∑ i : Fin 3, (w1pPartialDerivLpL i (u i) : EuclideanSpace ℝ (Fin 3) → ℝ) x := by
  rw [sobolevDivW1pL_apply]
  exact lp_coeFn_finset_sum_euc3 Finset.univ (fun i : Fin 3 ↦ w1pPartialDerivLpL i (u i))


omit [Fact (1 ≤ p)] in
@[simp]
theorem mem_lpZeroMeanSubmodule_iff
    (g : Lp ℝ p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))))) :
    g ∈ lpZeroMeanSubmodule Ω p ↔
      Integrable (g : EuclideanSpace ℝ (Fin 3) → ℝ)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))) ∧
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 3))), (g : EuclideanSpace ℝ (Fin 3) → ℝ) x = 0 :=
  Iff.rfl

/-- On a domain of finite measure, `g ∈ lpZeroMeanSubmodule Ω p` iff `∫ x in Ω, g x = 0`. -/
theorem mem_lpZeroMeanSubmodule_iff_of_measure_lt_top
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin 3))) < ⊤)
    (g : Lp ℝ p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))))) :
    g ∈ lpZeroMeanSubmodule Ω p ↔
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 3))), (g : EuclideanSpace ℝ (Fin 3) → ℝ) x = 0 := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set Euc3)) := ⟨by simpa using hfin⟩
  rw [mem_lpZeroMeanSubmodule_iff]
  exact and_iff_right ((Lp.memLp g).integrable Fact.out)

/-- On a domain of finite measure, `lpZeroMeanSubmodule Ω p` is a closed subspace of `L^p(Ω)`. -/
theorem isClosed_lpZeroMeanSubmodule (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin 3))) < ⊤) :
    IsClosed (lpZeroMeanSubmodule Ω p :
      Set (Lp ℝ p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))))) := by
  let L := lpSetIntegralSubsetL Ω p Ω.isOpen.measurableSet Subset.rfl hfin
  have heq : (lpZeroMeanSubmodule Ω p : Set (Lp ℝ p (volume.restrict (Ω : Set Euc3)))) =
      L ⁻¹' {0} := by
    ext g
    simp only [SetLike.mem_coe, mem_lpZeroMeanSubmodule_iff_of_measure_lt_top hfin,
      Set.mem_preimage, Set.mem_singleton_iff, L, lpSetIntegralSubsetL_apply]
  rw [heq]
  exact isClosed_singleton.preimage L.continuous

/-- On a domain of finite measure, `lpZeroMeanSubmodule Ω p` is complete. -/
theorem completeSpace_lpZeroMeanSubmodule
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin 3))) < ⊤) :
    CompleteSpace (lpZeroMeanSubmodule Ω p) :=
  (isClosed_lpZeroMeanSubmodule (p := p) hfin).completeSpace_coe

/-- The weak divergence of every `u ∈ W^{1,p}_0(Ω; ℝ³)` on a bounded open set `Ω` has integral
zero over `Ω`. -/
theorem integral_sobolevDivW1p0L_eq_zero
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 3)))) (u : W1p0Vec Ω p) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 3))),
      (sobolevDivW1p0L u : EuclideanSpace ℝ (Fin 3) → ℝ) x = 0 := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set Euc3)) := ⟨by simpa using hΩ.measure_lt_top⟩
  let u1 := w1p0VecInclL u
  have hint : ∀ i : Fin 3,
      Integrable (w1pPartialDerivLpL i (u1 i) : Euc3 → ℝ)
        (volume.restrict (Ω : Set Euc3)) :=
    fun i ↦ (Lp.memLp _).integrable Fact.out
  rw [sobolevDivW1p0L_apply, integral_congr_ae (sobolevDivW1pL_coeFn_ae u1),
    integral_finsetSum Finset.univ (fun i _ ↦ hint i)]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hu1 : u1 i = (u i : W1p volume Ω p) := w1p0VecInclL_apply u i
  rw [hu1, integral_congr_ae (w1pPartialDerivLpL_apply_ae i (u i : W1p volume Ω p))]
  exact W1p0.setIntegral_inner_gradient_eq_zero hΩ (u i) (EuclideanSpace.single i (1 : ℝ))

/-- On a bounded open set `Ω ⊆ ℝ³`, `sobolevDivW1p0L u` lies in `lpZeroMeanSubmodule Ω p`. -/
theorem sobolevDivW1p0L_mem_lpZeroMeanSubmodule
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 3)))) (u : W1p0Vec Ω p) :
    sobolevDivW1p0L u ∈ lpZeroMeanSubmodule Ω p := by
  rw [mem_lpZeroMeanSubmodule_iff_of_measure_lt_top hΩ.measure_lt_top]
  exact integral_sobolevDivW1p0L_eq_zero hΩ u

end VectorSobolevLq

/-! ## Section 2: Zero-Mean Test-Function Density in $L^q_0(\Omega)$ and Smooth Extension -/

section TestFunctionDensityLq

private def testFunctionIntL (Ω : Opens Euc3) : 𝓓(Ω, ℝ) →ₗ[ℝ] ℝ where
  toFun φ := ∫ x : Euc3, (φ : Euc3 → ℝ) x
  map_add' φ ψ := integral_add
    (φ.contDiff.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport)
    (ψ.contDiff.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport)
  map_smul' c φ := by simpa using integral_smul c (φ : Euc3 → ℝ)

private def zeroMeanTestInclL {Ω : Opens Euc3} (hΩ_bdd : Bornology.IsBounded (Ω : Set Euc3))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    LinearMap.ker (testFunctionIntL Ω) →ₗ[ℝ] lpZeroMeanSubmodule Ω p :=
  ((testFunctionLpₗ (mu := volume) (Omega := Ω) p).comp
      (LinearMap.ker (testFunctionIntL Ω)).subtype).codRestrict
    (lpZeroMeanSubmodule Ω p) fun φ ↦ by
      rw [LinearMap.comp_apply, Submodule.coe_subtype, testFunctionLpₗ_apply,
        mem_lpZeroMeanSubmodule_iff_of_measure_lt_top hΩ_bdd.measure_lt_top,
        integral_congr_ae (testFunctionLp_apply_ae (mu := volume) (Omega := Ω) p φ.1)]
      have h1 : ∫ x in (Ω : Set Euc3), (φ.1 : Euc3 → ℝ) x =
          ∫ x : Euc3, (φ.1 : Euc3 → ℝ) x := by
        rw [← integral_indicator Ω.isOpen.measurableSet,
          Set.indicator_eq_self.mpr ((subset_tsupport _).trans φ.1.tsupport_subset)]
      rw [h1]
      exact φ.2

private lemma coe_zeroMeanTestInclL {Ω : Opens Euc3}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set Euc3)) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (φ : LinearMap.ker (testFunctionIntL Ω)) :
    (zeroMeanTestInclL hΩ_bdd p φ : Lp ℝ p (volume.restrict (Ω : Set Euc3))) =
      testFunctionLp (mu := volume) (Omega := Ω) p φ.1 := by
  change testFunctionLpₗ (mu := volume) (Omega := Ω) p φ.1 = _
  exact testFunctionLpₗ_apply p φ.1

private lemma denseRange_zeroMean_testFunctions_lq {Ω : Opens Euc3}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set Euc3)) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (w_test : 𝓓(Ω, ℝ)) (hw_int : ∫ x : Euc3, (w_test : Euc3 → ℝ) x = 1) :
    DenseRange (zeroMeanTestInclL hΩ_bdd p) := by
  have hp1 : 1 ≤ p := Fact.out
  have hp_pos : 0 < p.toReal :=
    lt_of_lt_of_le zero_lt_one (by simpa using ENNReal.toReal_mono hp hp1)
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hΩ_fin : volume (Ω : Set Euc3) < ⊤ := hΩ_bdd.measure_lt_top
  have : IsFiniteMeasure (volume.restrict (Ω : Set Euc3)) := ⟨by simpa using hΩ_fin⟩
  let q' : ℝ≥0∞ := ENNReal.conjExponent p
  have _ : p.HolderConjugate q' := ENNReal.HolderConjugate.conjExponent hp1
  rw [denseRange_iff_closure_range, eq_univ_iff_forall]
  intro f
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨R_b, hR_b⟩ := hΩ_bdd.subset_ball (0 : Euc3)
  let z_out : Euc3 := EuclideanSpace.single 0 (max R_b 1)
  have hz_out : z_out ∈ (Ω : Set Euc3)ᶜ := by
    intro hm
    have hlt := hR_b hm
    rw [mem_ball_zero_iff] at hlt
    have hnorm : ‖z_out‖ = max R_b 1 := by
      simp [z_out, PiLp.norm_single, Real.norm_of_nonneg (by positivity : 0 ≤ max R_b 1)]
    linarith [le_max_left R_b 1]
  let K : ℕ → Set Euc3 := fun m ↦
    closure (Ω : Set Euc3) ∩ {x | 1 / ((m : ℝ) + 1) ≤ Metric.infDist x (Ω : Set Euc3)ᶜ}
  have hK_closed (m : ℕ) : IsClosed (K m) :=
    isClosed_closure.inter (isClosed_le continuous_const (Metric.continuous_infDist_pt _))
  have hK_sub (m : ℕ) : K m ⊆ (Ω : Set Euc3) := by
    rintro x ⟨_, hx⟩
    have hpos : 0 < Metric.infDist x (Ω : Set Euc3)ᶜ := lt_of_lt_of_le (by positivity) hx
    by_contra hnot
    have h0 := Metric.infDist_zero_of_mem (s := (Ω : Set Euc3)ᶜ) hnot
    linarith
  have hK_nhds (m : ℕ) : (Ω : Set Euc3) ∈ 𝓝ˢ (K m) :=
    Ω.isOpen.mem_nhdsSet.mpr (hK_sub m)
  let F_ext : Euc3 → ℝ := (Ω : Set Euc3).indicator (f.1 : Euc3 → ℝ)
  have hF_ext_memLp : MemLp F_ext p volume :=
    (memLp_indicator_iff_restrict Ω.isOpen.measurableSet.nullMeasurableSet).mpr (Lp.memLp f.1)
  have hF_fin : ∫⁻ x : Euc3, ‖F_ext x‖ₑ ^ p.toReal ≠ ⊤ := by
    have hlt := hF_ext_memLp.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hF_ext_memLp.aestronglyMeasurable] at hlt
    exact fun heq ↦ (by
      rw [heq, ENNReal.top_rpow_of_pos (div_pos zero_lt_one hp_pos)] at hlt
      exact lt_irrefl ⊤ hlt)
  have hG_tend :
      Tendsto (fun m ↦ ∫⁻ x : Euc3, ‖F_ext x - (K m).indicator F_ext x‖ₑ ^ p.toReal)
        atTop (𝓝 0) := by
    have h0 : ∫⁻ _ : Euc3, (0 : ℝ≥0∞) = 0 := by simp
    rw [← h0]
    refine tendsto_lintegral_of_dominated_convergence'
      (fun x ↦ ‖F_ext x‖ₑ ^ p.toReal) (fun m ↦ ?_) (fun m ↦ ?_) hF_fin ?_
    · exact (hF_ext_memLp.aestronglyMeasurable.sub
        (hF_ext_memLp.aestronglyMeasurable.indicator
          (hK_closed m).measurableSet)).eNorm.pow_const p.toReal
    · refine Eventually.of_forall fun x ↦ ?_
      by_cases hx : x ∈ K m <;> simp [hx, ENNReal.zero_rpow_of_pos hp_pos]
    · refine Eventually.of_forall fun x ↦ ?_
      by_cases hxΩ : x ∈ (Ω : Set Euc3)
      · have hdist_pos : 0 < Metric.infDist x (Ω : Set Euc3)ᶜ :=
          ((isClosed_compl_iff.mpr Ω.isOpen).notMem_iff_infDist_pos ⟨z_out, hz_out⟩).mp
            (by simpa using hxΩ)
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hdist_pos
        have hev : ∀ᶠ m in atTop, ‖F_ext x - (K m).indicator F_ext x‖ₑ ^ p.toReal = 0 :=
          eventually_atTop.mpr ⟨N, fun m hm ↦ by
            have hle : 1 / ((m : ℝ) + 1) ≤ Metric.infDist x (Ω : Set Euc3)ᶜ :=
              (one_div_le_one_div_of_le (by positivity)
                (add_le_add (Nat.cast_le.mpr hm) le_rfl)).trans hN.le
            have hxKm : x ∈ K m := ⟨subset_closure hxΩ, hle⟩
            simp [hxKm, ENNReal.zero_rpow_of_pos hp_pos]⟩
        exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
      · have hxK (n : ℕ) : x ∉ K n := fun h ↦ hxΩ (hK_sub n h)
        have hconst : (fun n : ℕ ↦ ‖F_ext x - (K n).indicator F_ext x‖ₑ ^ p.toReal) = fun _ ↦ 0 :=
          funext fun n ↦ by simp [F_ext, hxΩ, hxK n, ENNReal.zero_rpow_of_pos hp_pos]
        rw [hconst]
        exact tendsto_const_nhds
  let C_w : ℝ := (eLpNorm (fun _ : Euc3 ↦ (1 : ℝ)) q' (volume.restrict (Ω : Set Euc3))).toReal *
    ‖testFunctionLp (mu := volume) (Omega := Ω) p w_test‖ + 1
  have hC_w : 0 < C_w := by positivity
  let δ : ℝ := ε / (3 * C_w)
  have hδ : 0 < δ := by positivity
  have hd_pos : 0 < (ENNReal.ofReal δ) ^ p.toReal :=
    ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hδ) ENNReal.ofReal_ne_top
  obtain ⟨m, hm⟩ := eventually_atTop.mp (hG_tend.eventually (Iio_mem_nhds hd_pos))
  have hm_e : eLpNorm (F_ext - (K m).indicator F_ext) p volume < ENNReal.ofReal δ := by
    have hmeas : AEStronglyMeasurable (F_ext - (K m).indicator F_ext) volume :=
      hF_ext_memLp.aestronglyMeasurable.sub
        (hF_ext_memLp.aestronglyMeasurable.indicator (hK_closed m).measurableSet)
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hmeas]
    calc (∫⁻ x : Euc3, ‖F_ext x - (K m).indicator F_ext x‖ₑ ^ p.toReal) ^ (1 / p.toReal)
        < ((ENNReal.ofReal δ) ^ p.toReal) ^ (1 / p.toReal) :=
          ENNReal.rpow_lt_rpow (hm m le_rfl) (div_pos zero_lt_one hp_pos)
      _ = ENNReal.ofReal δ := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]
  have hKm_memLp : MemLp ((K m).indicator F_ext) p volume :=
    hF_ext_memLp.indicator (hK_closed m).measurableSet.nullMeasurableSet
  obtain ⟨g, hg_cs, hg_cd, hg_supp, hg_err⟩ :=
    hKm_memLp.exist_contDiff_tsupport_subset_eLpNorm_sub_le
      hp hp1 (hK_closed m) (hK_nhds m)
      (Eventually.of_forall fun _ hy ↦ Set.indicator_of_notMem hy _) hδ
  have hFg_err : eLpNorm (F_ext - g) p volume ≤ ENNReal.ofReal (2 * δ) := by
    rw [show F_ext - g = (F_ext - (K m).indicator F_ext) + ((K m).indicator F_ext - g) from
      (sub_add_sub_cancel F_ext ((K m).indicator F_ext) g).symm]
    calc eLpNorm ((F_ext - (K m).indicator F_ext) + ((K m).indicator F_ext - g)) p volume
        ≤ eLpNorm (F_ext - (K m).indicator F_ext) p volume +
            eLpNorm ((K m).indicator F_ext - g) p volume := eLpNorm_add_le hp1
      _ ≤ ENNReal.ofReal δ + ENNReal.ofReal δ := add_le_add hm_e.le hg_err
      _ = ENNReal.ofReal (2 * δ) := by rw [← ENNReal.ofReal_add hδ.le hδ.le, two_mul]
  let ψ : 𝓓(Ω, ℝ) := ⟨g, hg_cd, hg_cs, hg_supp⟩
  let a : ℝ := ∫ x : Euc3, g x
  let φ : 𝓓(Ω, ℝ) := ψ - a • w_test
  have hφ_mem : φ ∈ LinearMap.ker (testFunctionIntL Ω) := by
    rw [LinearMap.mem_ker]
    change testFunctionIntL Ω (ψ - a • w_test) = 0
    rw [map_sub, map_smul, smul_eq_mul, show testFunctionIntL Ω w_test = 1 from hw_int, mul_one]
    exact sub_self a
  refine ⟨zeroMeanTestInclL hΩ_bdd p ⟨φ, hφ_mem⟩, ⟨⟨φ, hφ_mem⟩, rfl⟩, ?_⟩
  rw [dist_eq_norm, ← Submodule.norm_coe, Submodule.coe_sub, coe_zeroMeanTestInclL]
  change ‖f.1 - testFunctionLp (mu := volume) (Omega := Ω) p (ψ - a • w_test)‖ < ε
  rw [← testFunctionLpₗ_apply (mu := volume) (Omega := Ω) p (ψ - a • w_test),
    map_sub, testFunctionLpₗ_apply, testFunctionLpₗ_apply, testFunctionLp_smul]
  have hf_diff : ‖f.1 - testFunctionLp (mu := volume) (Omega := Ω) p ψ‖ ≤ 2 * δ := by
    rw [Lp.norm_def, ← ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * δ)]
    refine ENNReal.toReal_mono ENNReal.ofReal_ne_top ?_
    have hnorm_eq : eLpNorm ((f.1 - testFunctionLp (mu := volume) (Omega := Ω) p ψ :
          Lp ℝ p (volume.restrict (Ω : Set Euc3))) : Euc3 → ℝ) p
          (volume.restrict (Ω : Set Euc3)) =
        eLpNorm (fun x ↦ F_ext x - g x) p (volume.restrict (Ω : Set Euc3)) := by
      refine eLpNorm_congr_ae ?_
      filter_upwards [Lp.coeFn_sub f.1 (testFunctionLp (mu := volume) (Omega := Ω) p ψ),
        testFunctionLp_apply_ae (mu := volume) (Omega := Ω) p ψ,
        indicator_ae_eq_restrict (μ := volume) Ω.isOpen.measurableSet.nullMeasurableSet
          (f := (f.1 : Euc3 → ℝ))] with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2, ← h3]; rfl
    rw [hnorm_eq]
    exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans hFg_err
  have ha_le : |a| ≤
      (eLpNorm (fun _ : Euc3 ↦ (1 : ℝ)) q' (volume.restrict (Ω : Set Euc3))).toReal * (2 * δ) := by
    have ha_eq : a = ∫ x in (Ω : Set Euc3), (g x - f.1 x) * (1 : ℝ) := by
      have hg_int : (∫ x : Euc3, g x) = ∫ x in (Ω : Set Euc3), g x := by
        rw [← integral_indicator Ω.isOpen.measurableSet,
          Set.indicator_eq_self.mpr ((subset_tsupport _).trans hg_supp)]
      have hf0 : ∫ x in (Ω : Set Euc3), (f.1 : Euc3 → ℝ) x = 0 :=
        (mem_lpZeroMeanSubmodule_iff_of_measure_lt_top hΩ_fin f.1).mp f.2
      have hgi : Integrable g (volume.restrict (Ω : Set Euc3)) :=
        (hg_cd.continuous.integrable_of_hasCompactSupport hg_cs).integrableOn
      have hfi : Integrable (f.1 : Euc3 → ℝ) (volume.restrict (Ω : Set Euc3)) :=
        (Lp.memLp f.1).integrable hp1
      simp only [mul_one, integral_sub hgi hfi, hf0, sub_zero]
      exact hg_int
    have h1_memLp : MemLp (fun _ : Euc3 ↦ (1 : ℝ)) q' (volume.restrict (Ω : Set Euc3)) :=
      memLp_const (1 : ℝ)
    have hen : ‖a‖ₑ ≤
        eLpNorm (fun x : Euc3 ↦ g x - f.1 x) p (volume.restrict (Ω : Set Euc3)) *
          eLpNorm (fun _ : Euc3 ↦ (1 : ℝ)) q' (volume.restrict (Ω : Set Euc3)) := by
      rw [ha_eq]
      exact TauCeti.enorm_integral_mul_le (μ := volume.restrict (Ω : Set Euc3))
        (u := fun x ↦ g x - f.1 x) (v := fun _ ↦ (1 : ℝ))
    have hgf_le : eLpNorm (fun x : Euc3 ↦ g x - f.1 x) p (volume.restrict (Ω : Set Euc3)) ≤
        ENNReal.ofReal (2 * δ) := by
      have hneg : eLpNorm (fun x : Euc3 ↦ g x - f.1 x) p (volume.restrict (Ω : Set Euc3)) =
          eLpNorm (fun x : Euc3 ↦ F_ext x - g x) p (volume.restrict (Ω : Set Euc3)) := by
        refine eLpNorm_congr_norm_ae ?_ ?_ ?_
        · exact (hg_cd.continuous.aestronglyMeasurable.restrict).sub
            (Lp.aestronglyMeasurable f.1)
        · exact hF_ext_memLp.aestronglyMeasurable.restrict.sub
            hg_cd.continuous.aestronglyMeasurable.restrict
        · filter_upwards [indicator_ae_eq_restrict (μ := volume)
              Ω.isOpen.measurableSet.nullMeasurableSet (f := (f.1 : Euc3 → ℝ))] with x hx
          rw [← hx, Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm]
      rw [hneg]
      exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans hFg_err
    have htr := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h1_memLp.eLpNorm_ne_top)
      (hen.trans (mul_le_mul_left hgf_le _))
    rw [toReal_eNorm, Real.norm_eq_abs, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * δ), mul_comm] at htr
    exact htr
  calc ‖f.1 - (testFunctionLp (mu := volume) (Omega := Ω) p ψ -
          a • testFunctionLp (mu := volume) (Omega := Ω) p w_test)‖
      = ‖(f.1 - testFunctionLp (mu := volume) (Omega := Ω) p ψ) +
          a • testFunctionLp (mu := volume) (Omega := Ω) p w_test‖ := by
        congr 1; abel
    _ ≤ ‖f.1 - testFunctionLp (mu := volume) (Omega := Ω) p ψ‖ +
          ‖a • testFunctionLp (mu := volume) (Omega := Ω) p w_test‖ := norm_add_le _ _
    _ = ‖f.1 - testFunctionLp (mu := volume) (Omega := Ω) p ψ‖ +
          |a| * ‖testFunctionLp (mu := volume) (Omega := Ω) p w_test‖ := by
        rw [norm_smul, Real.norm_eq_abs]
    _ ≤ 2 * δ + ((eLpNorm (fun _ : Euc3 ↦ (1 : ℝ)) q'
          (volume.restrict (Ω : Set Euc3))).toReal * (2 * δ)) *
          ‖testFunctionLp (mu := volume) (Omega := Ω) p w_test‖ := by
        gcongr
    _ ≤ 2 * δ * C_w := by
        have hnn : 0 ≤ 2 * δ := by positivity
        nlinarith [norm_nonneg (testFunctionLp (mu := volume) (Omega := Ω) p w_test),
          ENNReal.toReal_nonneg (a := eLpNorm (fun _ : Euc3 ↦ (1 : ℝ)) q'
            (volume.restrict (Ω : Set Euc3)))]
    _ < ε := by
        dsimp only [δ]
        have heq : 2 * (ε / (3 * C_w)) * C_w = (2 / 3 : ℝ) * ε := by field_simp [hC_w.ne']
        rw [heq]; linarith

end TestFunctionDensityLq

/-! ## Section 3: Star-Shaped Bogovskii Right Inverse for $1 < q < \infty$ -/

section StarShapedBogovskiiLq

private lemma exists_normed_weight_in_innerBall {x₀ : Euc3} {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ w : Euc3 → ℝ, ContDiff ℝ (⊤ : ℕ∞) w ∧ HasCompactSupport w ∧
      tsupport w ⊆ closedBall x₀ (r₀ / 2) ∧ ∫ x, w x = 1 := by
  let b : ContDiffBump x₀ := ⟨r₀ / 4, r₀ / 2, by linarith, by linarith⟩
  refine ⟨b.normed volume, b.contDiff_normed, b.hasCompactSupport_normed, ?_, b.integral_normed⟩
  rw [b.tsupport_normed_eq]

private lemma isStarShapedWRT_closedBall_of_isStarShapedBall {U : Set Euc3} {x₀ : Euc3}
    {r₀ R₁ : ℝ} (hU : IsStarShapedBall U x₀ r₀ R₁) :
    IsStarShapedWRT U (closedBall x₀ (r₀ / 2)) := by
  intro x hx y hy t ht
  have hr₀ := (isStarShapedBall_iff.mp hU).2.1
  have hy_ball : y ∈ ball x₀ r₀ := closedBall_subset_ball (by linarith) hy
  have h1t : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, sub_le_self 1 ht.1⟩
  have hseg := (isStarShapedBall_iff.mp hU).2.2.2.2.2 y hy_ball x hx (1 - t) h1t
  rwa [sub_sub_cancel, add_comm] at hseg

private def bogovskiiRealCoord (η φ : Euc3 → ℝ) (j : Fin 3) (x : Euc3) : ℝ :=
  (bogovskiiRawCoord η (fun y ↦ (φ y : ℂ)) j x).re

private lemma bogovskiiRealCoord_add_left {η : Euc3 → ℝ} (hηc : Continuous η)
    (hηs : HasCompactSupport η) {φ₁ φ₂ : Euc3 → ℝ} (h1c : Continuous φ₁)
    (h1s : HasCompactSupport φ₁) (h2c : Continuous φ₂) (h2s : HasCompactSupport φ₂)
    (j : Fin 3) :
    bogovskiiRealCoord η (φ₁ + φ₂) j =
      bogovskiiRealCoord η φ₁ j + bogovskiiRealCoord η φ₂ j := by
  ext x
  have hadd := bogovskiiRawCoord_add_left hηc hηs
    (Complex.continuous_ofReal.comp h1c) (h1s.comp_left Complex.ofReal_zero)
    (Complex.continuous_ofReal.comp h2c) (h2s.comp_left Complex.ofReal_zero) j
  have hfun : (fun y : Euc3 ↦ ((φ₁ + φ₂) y : ℂ)) =
      (Complex.ofReal ∘ φ₁) + (Complex.ofReal ∘ φ₂) := by
    ext y; simp
  change (bogovskiiRawCoord η (fun y : Euc3 ↦ ((φ₁ + φ₂) y : ℂ)) j x).re = _
  rw [hfun, hadd]
  rfl

private lemma bogovskiiRealCoord_smul_left (η : Euc3 → ℝ) (c : ℝ) (φ : Euc3 → ℝ) (j : Fin 3) :
    bogovskiiRealCoord η (c • φ) j = c • bogovskiiRealCoord η φ j := by
  ext x
  have hsm := bogovskiiRawCoord_smul_left η (c : ℂ) (fun y : Euc3 ↦ (φ y : ℂ)) j
  have hfun : (fun y : Euc3 ↦ ((c • φ) y : ℂ)) = (c : ℂ) • fun y : Euc3 ↦ (φ y : ℂ) := by
    ext y; simp
  change (bogovskiiRawCoord η (fun y : Euc3 ↦ ((c • φ) y : ℂ)) j x).re = _
  rw [hfun, hsm, Pi.smul_apply, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  rfl

private def bogovskiiRealCompTest {Ω : Opens Euc3} {x₀ : Euc3} {r₀ R₁ : ℝ}
    (hU : IsStarShapedBall (Ω : Set Euc3) x₀ r₀ R₁) {η : Euc3 → ℝ}
    (hη_cd : ContDiff ℝ ∞ η) (hη_cs : HasCompactSupport η)
    (hη_closedBall : tsupport η ⊆ closedBall x₀ (r₀ / 2)) (j : Fin 3) (φ : 𝓓(Ω, ℝ)) :
    𝓓(Ω, ℝ) :=
  let hC : Euc3 → ℂ := fun y ↦ ((φ : Euc3 → ℝ) y : ℂ)
  have hC_cd : ContDiff ℝ ∞ hC := Complex.ofRealCLM.contDiff.comp φ.contDiff
  have hC_cs : HasCompactSupport hC := φ.hasCompactSupport.comp_left Complex.ofReal_zero
  have hC_supp : tsupport hC ⊆ (Ω : Set Euc3) :=
    (tsupport_comp_subset Complex.ofReal_zero _).trans φ.tsupport_subset
  have hraw := hasCompactSupport_and_tsupport_subset_bogovskiiRawCoord
    (isStarShapedWRT_closedBall_of_isStarShapedBall hU) hη_cs hη_closedBall hC_cs hC_supp j
  ⟨bogovskiiRealCoord η (φ : Euc3 → ℝ) j,
    Complex.reCLM.contDiff.comp (contDiff_bogovskiiRawCoord hη_cd hη_cs hC_cd hC_cs j),
    hraw.1.comp_left Complex.zero_re,
    (tsupport_comp_subset Complex.zero_re _).trans hraw.2⟩

private lemma bogovskiiRealCompTest_coe {Ω : Opens Euc3} {x₀ : Euc3} {r₀ R₁ : ℝ}
    (hU : IsStarShapedBall (Ω : Set Euc3) x₀ r₀ R₁) {η : Euc3 → ℝ}
    (hη_cd : ContDiff ℝ ∞ η) (hη_cs : HasCompactSupport η)
    (hη_closedBall : tsupport η ⊆ closedBall x₀ (r₀ / 2)) (j : Fin 3) (φ : 𝓓(Ω, ℝ)) :
    (bogovskiiRealCompTest hU hη_cd hη_cs hη_closedBall j φ : Euc3 → ℝ) =
      bogovskiiRealCoord η (φ : Euc3 → ℝ) j :=
  rfl

private def bogovskiiRealTestCompMap {Ω : Opens Euc3} {x₀ : Euc3} {r₀ R₁ : ℝ}
    (hU : IsStarShapedBall (Ω : Set Euc3) x₀ r₀ R₁) {η : Euc3 → ℝ}
    (hη_cd : ContDiff ℝ ∞ η) (hη_cs : HasCompactSupport η)
    (hη_closedBall : tsupport η ⊆ closedBall x₀ (r₀ / 2))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (j : Fin 3) :
    LinearMap.ker (testFunctionIntL Ω) →ₗ[ℝ] W1p volume Ω p where
  toFun φ := W1p.ofTestFunctionₗ volume Ω p
    (bogovskiiRealCompTest hU hη_cd hη_cs hη_closedBall j φ.1)
  map_add' φ ψ := by
    have heq : bogovskiiRealCompTest hU hη_cd hη_cs hη_closedBall j (φ + ψ).1 =
        bogovskiiRealCompTest hU hη_cd hη_cs hη_closedBall j φ.1 +
          bogovskiiRealCompTest hU hη_cd hη_cs hη_closedBall j ψ.1 := by
      ext x
      exact congrFun (bogovskiiRealCoord_add_left hη_cd.continuous hη_cs φ.1.contDiff.continuous
        φ.1.hasCompactSupport ψ.1.contDiff.continuous ψ.1.hasCompactSupport j) x
    rw [heq, map_add]
  map_smul' c φ := by
    have heq : bogovskiiRealCompTest hU hη_cd hη_cs hη_closedBall j (c • φ).1 =
        c • bogovskiiRealCompTest hU hη_cd hη_cs hη_closedBall j φ.1 := by
      ext x
      exact congrFun (bogovskiiRealCoord_smul_left η c (φ.1 : Euc3 → ℝ) j) x
    rw [heq, map_smul]; rfl

private lemma partialDerivReal_re_eq_re_partialDerivComplex {F : Euc3 → ℂ} {x : Euc3}
    (hF : DifferentiableAt ℝ F x) (k : Fin 3) :
    partialDerivReal k (fun y ↦ (F y).re) x = (partialDerivComplex k F x).re := by
  rw [partialDerivReal_apply, partialDerivComplex_apply]
  have hc := (Complex.reCLM.hasFDerivAt.comp x hF.hasFDerivAt).fderiv
  change fderiv ℝ (Complex.reCLM ∘ F) x (EuclideanSpace.single k 1) = _
  rw [hc]; rfl

private lemma bogovskiiRealTestCompMap_div_eq {Ω : Opens Euc3} {x₀ : Euc3} {r₀ R₁ : ℝ}
    (hU : IsStarShapedBall (Ω : Set Euc3) x₀ r₀ R₁) {η : Euc3 → ℝ}
    (hη_cd : ContDiff ℝ ∞ η) (hη_cs : HasCompactSupport η)
    (hη_closedBall : tsupport η ⊆ closedBall x₀ (r₀ / 2))
    (hη_int : ∫ y : Euc3, η y = 1) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (φ : LinearMap.ker (testFunctionIntL Ω)) :
    ∑ j : Fin 3,
        w1pPartialDerivLpL j (bogovskiiRealTestCompMap hU hη_cd hη_cs hη_closedBall p j φ) =
      testFunctionLp (mu := volume) (Omega := Ω) p φ.1 := by
  apply Lp.ext
  filter_upwards [lp_coeFn_finset_sum_euc3 Finset.univ (fun j : Fin 3 ↦
      w1pPartialDerivLpL j (bogovskiiRealTestCompMap hU hη_cd hη_cs hη_closedBall p j φ)),
    ae_all_iff.mpr fun j : Fin 3 ↦ w1pPartialDerivLpL_apply_ae j
      (W1p.ofTestFunctionₗ volume Ω p
        (bogovskiiRealCompTest hU hη_cd hη_cs hη_closedBall j φ.1)),
    ae_all_iff.mpr fun j : Fin 3 ↦ gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Ω) p
      (bogovskiiRealCompTest hU hη_cd hη_cs hη_closedBall j φ.1),
    testFunctionLp_apply_ae (mu := volume) (Omega := Ω) p φ.1] with x hsum hpart hgrad hval
  rw [hsum, hval]
  let hC : Euc3 → ℂ := fun y ↦ ((φ.1 : Euc3 → ℝ) y : ℂ)
  have hC_cd : ContDiff ℝ ∞ hC := Complex.ofRealCLM.contDiff.comp φ.1.contDiff
  have hC_cs : HasCompactSupport hC := φ.1.hasCompactSupport.comp_left Complex.ofReal_zero
  have hraw_cd (j : Fin 3) : ContDiff ℝ ∞ (bogovskiiRawCoord η hC j) :=
    contDiff_bogovskiiRawCoord hη_cd hη_cs hC_cd hC_cs j
  have hterm (j : Fin 3) :
      (w1pPartialDerivLpL j
          (bogovskiiRealTestCompMap hU hη_cd hη_cs hη_closedBall p j φ) : Euc3 → ℝ) x =
        (classicalGradVec3C (bogovskiiRaw η hC) x (j, j)).re := by
    change (w1pPartialDerivLpL j
      (W1p.ofTestFunctionₗ volume Ω p
        (bogovskiiRealCompTest hU hη_cd hη_cs hη_closedBall j φ.1)) : Euc3 → ℝ) x = _
    rw [hpart j, W1p.gradient_ofTestFunctionₗ, hgrad j,
      ← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ), toDual_gradient,
      ← partialDerivReal_apply j _ x, bogovskiiRealCompTest_coe, classicalGradVec3C_apply]
    simp only [bogovskiiRaw_apply, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, zero_mul, sub_zero, Complex.ofReal_im, mul_zero, add_zero]
    rfl
  simp_rw [hterm]
  have hdiv := congrArg Complex.re (divOfGrad_classicalGrad_bogovskiiRaw hη_cd hη_cs hC_cd hC_cs x)
  rw [divOfGrad_def, Fin.sum_univ_three, Complex.add_re, Complex.add_re] at hdiv
  have hC_int : ∫ y : Euc3, hC y = 0 := by
    change ∫ y : Euc3, Complex.ofRealCLM ((φ.1 : Euc3 → ℝ) y) = 0
    have hφ_int : Integrable (φ.1 : Euc3 → ℝ) volume :=
      φ.1.contDiff.continuous.integrable_of_hasCompactSupport φ.1.hasCompactSupport
    have hφ0 : ∫ y : Euc3, (φ.1 : Euc3 → ℝ) y = 0 := φ.2
    rw [Complex.ofRealCLM.integral_comp_comm hφ_int, hφ0, map_zero]
  rw [hη_int, Complex.ofReal_one, one_mul, hC_int, zero_mul, sub_zero] at hdiv
  simpa [Fin.sum_univ_three, hC] using hdiv

private lemma norm_bogovskiiRealTestCompMap_le {Ω : Opens Euc3} {x₀ : Euc3} {r₀ R₁ : ℝ}
    (hU : IsStarShapedBall (Ω : Set Euc3) x₀ r₀ R₁) (hΩ_bdd : Bornology.IsBounded (Ω : Set Euc3))
    {η : Euc3 → ℝ} (hη_cd : ContDiff ℝ ∞ η) (hη_cs : HasCompactSupport η)
    (hη_closedBall : tsupport η ⊆ closedBall x₀ (r₀ / 2)) {q : ℝ} (hq : 1 < q) (j : Fin 3) :
    let p := ENNReal.ofReal q
    let _ : Fact (1 ≤ p) := ⟨ENNReal.one_le_ofReal.mpr hq.le⟩
    ∃ C : ℝ, ∀ φ : LinearMap.ker (testFunctionIntL Ω),
      ‖bogovskiiRealTestCompMap hU hη_cd hη_cs hη_closedBall p j φ‖ ≤
        C * ‖zeroMeanTestInclL hΩ_bdd p φ‖ := by
  dsimp only
  have hp1 : 1 ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.mpr hq.le
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨hp1⟩
  let R₀ : ℝ := ‖x₀‖ + R₁ + 1
  have hr₀ : 0 < r₀ := (isStarShapedBall_iff.mp hU).2.1
  have hlt : r₀ < R₁ := (isStarShapedBall_iff.mp hU).2.2.1
  have hR₁ : 0 < R₁ := hr₀.trans hlt
  have hin : ball x₀ r₀ ⊆ (Ω : Set Euc3) := (isStarShapedBall_iff.mp hU).2.2.2.1
  have hout : (Ω : Set Euc3) ⊆ ball x₀ R₁ := (isStarShapedBall_iff.mp hU).2.2.2.2.1
  have hR₀ : 0 < R₀ := by positivity
  have hU_sub : (Ω : Set Euc3) ⊆ ball 0 R₀ := fun x hx ↦ by
    have hx1 : ‖x - x₀‖ < R₁ := mem_ball.mp (hout hx)
    rw [mem_ball_zero_iff]
    calc ‖x‖ = ‖(x - x₀) + x₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖x - x₀‖ + ‖x₀‖ := norm_add_le _ _
      _ < R₁ + ‖x₀‖ := by linarith
      _ < R₀ := by dsimp [R₀]; linarith
  have hηR : tsupport η ⊆ ball 0 R₀ :=
    hη_closedBall.trans (((closedBall_subset_ball (by linarith)).trans hin).trans hU_sub)
  obtain ⟨C_val, hC_val⟩ := exists_eLpNorm_bogovskiiRawCoord_le hη_cd.continuous hR₀ hηR hq.le
  obtain ⟨C_grad, hC_grad⟩ := exists_eLpNorm_partialDeriv_bogovskiiRawCoord_le hη_cd hR₀ hηR hq
  refine ⟨(C_val : ℝ) + 3 * (C_grad : ℝ), fun φ ↦ ?_⟩
  let u := bogovskiiRealTestCompMap hU hη_cd hη_cs hη_closedBall (ENNReal.ofReal q) j φ
  let cT := bogovskiiRealCompTest hU hη_cd hη_cs hη_closedBall j φ.1
  let hC : Euc3 → ℂ := fun y ↦ ((φ.1 : Euc3 → ℝ) y : ℂ)
  have hC_cd : ContDiff ℝ ∞ hC := Complex.ofRealCLM.contDiff.comp φ.1.contDiff
  have hC_cs : HasCompactSupport hC := φ.1.hasCompactSupport.comp_left Complex.ofReal_zero
  have hC_supp : tsupport hC ⊆ ball 0 R₀ :=
    ((tsupport_comp_subset Complex.ofReal_zero _).trans φ.1.tsupport_subset).trans hU_sub
  have heLp_hC : eLpNorm hC (ENNReal.ofReal q) volume =
      eLpNorm (φ.1 : Euc3 → ℝ) (ENNReal.ofReal q) volume :=
    eLpNorm_congr_norm_ae hC_cd.continuous.aestronglyMeasurable
      φ.1.contDiff.continuous.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by simp [hC, Complex.norm_real])
  have hφ_fin : eLpNorm (φ.1 : Euc3 → ℝ) (ENNReal.ofReal q) volume ≠ ⊤ :=
    (φ.1.contDiff.continuous.memLp_of_hasCompactSupport φ.1.hasCompactSupport).eLpNorm_ne_top
  have hnorm_e : ‖zeroMeanTestInclL hΩ_bdd (ENNReal.ofReal q) φ‖ =
      (eLpNorm (φ.1 : Euc3 → ℝ) (ENNReal.ofReal q) volume).toReal := by
    rw [← Submodule.norm_coe, coe_zeroMeanTestInclL, ← toReal_eNorm,
      enorm_testFunctionLp_eq_eLpNorm]
  have hval : ‖W1p.value u‖ ≤ (C_val : ℝ) * ‖zeroMeanTestInclL hΩ_bdd (ENNReal.ofReal q) φ‖ := by
    have huv : W1p.value u = testFunctionLp (ENNReal.ofReal q) cT := by
      dsimp only [u, bogovskiiRealTestCompMap]; exact W1p.value_ofTestFunctionₗ cT
    rw [hnorm_e, huv, ← toReal_eNorm, enorm_testFunctionLp_eq_eLpNorm]
    have hre_le : eLpNorm (cT : Euc3 → ℝ) (ENNReal.ofReal q) volume ≤
        eLpNorm (bogovskiiRawCoord η hC j) (ENNReal.ofReal q) volume :=
      eLpNorm_mono_ae cT.contDiff.continuous.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ Complex.abs_re_le_norm _)
    have hle := hre_le.trans (hC_val j hC hC_cd.continuous hC_supp)
    rw [heLp_hC] at hle
    have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hφ_fin) hle
    rwa [ENNReal.toReal_mul, ENNReal.coe_toReal] at htr
  have hgrad : ‖W1p.gradient u‖ ≤
      (3 * (C_grad : ℝ)) * ‖zeroMeanTestInclL hΩ_bdd (ENNReal.ofReal q) φ‖ := by
    have hug : W1p.gradient u = gradientTestFunctionLp (ENNReal.ofReal q) cT := by
      dsimp only [u, bogovskiiRealTestCompMap]; exact W1p.gradient_ofTestFunctionₗ cT
    rw [hnorm_e, hug, ← toReal_eNorm, enorm_gradientTestFunctionLp_eq_eLpNorm_fderiv]
    have hpt : ∀ x : Euc3, ‖fderiv ℝ (cT : Euc3 → ℝ) x‖ ≤
        ∑ k : Fin 3, ‖partialDerivComplex k (bogovskiiRawCoord η hC j) x‖ := by
      intro x
      have hcT_diff : DifferentiableAt ℝ (cT : Euc3 → ℝ) x := cT.contDiff.differentiable (by simp) x
      have hraw_diff : DifferentiableAt ℝ (bogovskiiRawCoord η hC j) x :=
        (contDiff_bogovskiiRawCoord hη_cd hη_cs hC_cd hC_cs j).differentiable (by simp) x
      refine ContinuousLinearMap.opNorm_le_bound _
        (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) fun z ↦ ?_
      have hz_sum : z = ∑ k : Fin 3, z k • EuclideanSpace.single k (1 : ℝ) := by
        ext i; fin_cases i <;> simp [Fin.sum_univ_three, EuclideanSpace.single]
      have hzk (k : Fin 3) : |z k| ≤ ‖z‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p := 2) z k
      have hpd_le (k : Fin 3) : |fderiv ℝ (cT : Euc3 → ℝ) x (EuclideanSpace.single k 1)| ≤
          ‖partialDerivComplex k (bogovskiiRawCoord η hC j) x‖ := by
        have heq : fderiv ℝ (cT : Euc3 → ℝ) x (EuclideanSpace.single k 1) =
            partialDerivReal k (fun y ↦ (bogovskiiRawCoord η hC j y).re) x := by
          rw [partialDerivReal_apply]; rfl
        rw [heq, partialDerivReal_re_eq_re_partialDerivComplex hraw_diff k]
        exact Complex.abs_re_le_norm _
      calc |fderiv ℝ (cT : Euc3 → ℝ) x z|
          = |∑ k : Fin 3, z k * fderiv ℝ (cT : Euc3 → ℝ) x (EuclideanSpace.single k 1)| := by
            conv_lhs => rw [hz_sum, map_sum]
            simp [smul_eq_mul]
        _ ≤ ∑ k : Fin 3, |z k| * |fderiv ℝ (cT : Euc3 → ℝ) x (EuclideanSpace.single k 1)| :=
            (Finset.abs_sum_le_sum_abs _ _).trans_eq
              (Finset.sum_congr rfl fun k _ ↦ abs_mul _ _)
        _ ≤ ∑ k : Fin 3, ‖z‖ * ‖partialDerivComplex k (bogovskiiRawCoord η hC j) x‖ :=
            Finset.sum_le_sum fun k _ ↦
              mul_le_mul (hzk k) (hpd_le k) (abs_nonneg _) (norm_nonneg _)
        _ = (∑ k : Fin 3, ‖partialDerivComplex k (bogovskiiRawCoord η hC j) x‖) * ‖z‖ := by
            rw [← Finset.mul_sum, mul_comm]
    have he_fderiv : eLpNorm (fderiv ℝ (cT : Euc3 → ℝ)) (ENNReal.ofReal q) volume ≤
        ENNReal.ofReal (3 * (C_grad : ℝ)) *
          eLpNorm (φ.1 : Euc3 → ℝ) (ENNReal.ofReal q) volume := by
      have hf_cd : AEStronglyMeasurable (fderiv ℝ (cT : Euc3 → ℝ)) volume :=
        (cT.contDiff.continuous_fderiv (by simp)).aestronglyMeasurable
      calc eLpNorm (fderiv ℝ (cT : Euc3 → ℝ)) (ENNReal.ofReal q) volume
          ≤ eLpNorm (∑ k : Fin 3, fun y ↦ ‖partialDerivComplex k (bogovskiiRawCoord η hC j) y‖)
              (ENNReal.ofReal q) volume := by
            refine eLpNorm_mono_ae hf_cd (Eventually.of_forall fun x ↦ ?_)
            rw [Finset.sum_apply, Real.norm_eq_abs]
            exact (hpt x).trans (le_abs_self _)
        _ ≤ ∑ k : Fin 3,
              eLpNorm (fun y ↦ ‖partialDerivComplex k (bogovskiiRawCoord η hC j) y‖)
                (ENNReal.ofReal q) volume := eLpNorm_sum_le hp1
        _ = ∑ k : Fin 3,
              eLpNorm (partialDerivComplex k (bogovskiiRawCoord η hC j))
                (ENNReal.ofReal q) volume := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have hcd_k := contDiff_partialDerivComplex k
              (contDiff_bogovskiiRawCoord hη_cd hη_cs hC_cd hC_cs j)
            exact eLpNorm_norm _ hcd_k.continuous.aestronglyMeasurable
        _ ≤ ∑ _k : Fin 3, (C_grad : ℝ≥0∞) * eLpNorm hC (ENNReal.ofReal q) volume :=
            Finset.sum_le_sum fun k _ ↦ hC_grad j k hC hC_cd hC_supp
        _ = ENNReal.ofReal (3 * (C_grad : ℝ)) *
              eLpNorm (φ.1 : Euc3 → ℝ) (ENNReal.ofReal q) volume := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, heLp_hC,
              ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3), ENNReal.ofReal_coe_nnreal]
            norm_num [mul_assoc]
    have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hφ_fin) he_fderiv
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at htr
  calc ‖u‖ ≤ ‖W1p.value u‖ + ‖W1p.gradient u‖ := W1p.norm_le_norm_value_add_norm_gradient u
    _ ≤ (C_val : ℝ) * ‖zeroMeanTestInclL hΩ_bdd (ENNReal.ofReal q) φ‖ +
          (3 * (C_grad : ℝ)) * ‖zeroMeanTestInclL hΩ_bdd (ENNReal.ofReal q) φ‖ :=
        add_le_add hval hgrad
    _ = ((C_val : ℝ) + 3 * (C_grad : ℝ)) * ‖zeroMeanTestInclL hΩ_bdd (ENNReal.ofReal q) φ‖ := by
        ring

private lemma exists_clm_extend_dense {D E F : Type*} [AddCommGroup D] [Module ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (e : D →ₗ[ℝ] E) (f : D →ₗ[ℝ] F) (hdense : DenseRange e)
    (hnorm : ∃ C, ∀ d, ‖f d‖ ≤ C * ‖e d‖) {S : Submodule ℝ F} (hS : IsClosed (S : Set F))
    (hmem : ∀ d, f d ∈ S) :
    ∃ B : E →L[ℝ] F, (∀ d, B (e d) = f d) ∧ (∀ u, B u ∈ S) := by
  obtain ⟨C₀, hC₀⟩ := hnorm
  set C : ℝ := max C₀ 0
  have hbound : ∀ d, ‖f d‖ ≤ C * ‖e d‖ := fun d ↦
    (hC₀ d).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hlip : ∀ d₁ d₂, ‖f d₁ - f d₂‖ ≤ C * ‖e d₁ - e d₂‖ := fun d₁ d₂ ↦ by
    rw [← map_sub, ← map_sub]; exact hbound (d₁ - d₂)
  have hlim_ex : ∀ u : E, ∃ y : F, ∃ seq : ℕ → D,
      Tendsto (fun n ↦ e (seq n)) atTop (𝓝 u) ∧ Tendsto (fun n ↦ f (seq n)) atTop (𝓝 y) := by
    intro u
    have hu_cl := Metric.mem_closure_range_iff.mp (hdense u)
    choose seq hseq using fun n : ℕ ↦ hu_cl (1 / ((n : ℝ) + 1)) (by positivity)
    have he_tend : Tendsto (fun n ↦ e (seq n)) atTop (𝓝 u) :=
      Metric.tendsto_atTop.mpr fun ε hε ↦ by
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
        refine ⟨N, fun n hn ↦ ?_⟩
        rw [dist_comm]
        have hle_N : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := add_le_add (Nat.cast_le.mpr hn) le_rfl
        have hpos_N : (0 : ℝ) < (N : ℝ) + 1 := by positivity
        exact lt_trans (hseq n) ((one_div_le_one_div_of_le hpos_N hle_N).trans_lt hN)
    have hf_cauchy : CauchySeq (fun n ↦ f (seq n)) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have hC1_pos : (0 : ℝ) < C + 1 := by have : 0 ≤ C := le_max_right _ _; linarith
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp he_tend.cauchySeq (ε / (C + 1))
        (div_pos hε hC1_pos)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      rw [dist_eq_norm]
      have hd := hN m hm n hn
      rw [dist_eq_norm] at hd
      calc ‖f (seq m) - f (seq n)‖ ≤ C * ‖e (seq m) - e (seq n)‖ := hlip _ _
        _ ≤ (C + 1) * ‖e (seq m) - e (seq n)‖ := by gcongr; linarith
        _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hd hC1_pos
        _ = ε := mul_div_cancel₀ ε hC1_pos.ne'
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hf_cauchy
    exact ⟨y, seq, he_tend, hy⟩
  choose g seq hseq_e hseq_f using hlim_ex
  have hlim_unique : ∀ (u : E) (s : ℕ → D) (y : F),
      Tendsto (fun n ↦ e (s n)) atTop (𝓝 u) → Tendsto (fun n ↦ f (s n)) atTop (𝓝 y) →
      y = g u := fun u s y hs_e hs_f ↦ by
    have hdiff_e : Tendsto (fun n ↦ ‖e (s n) - e (seq u n)‖) atTop (𝓝 0) := by
      simpa using (hs_e.sub (hseq_e u)).norm
    have hdiff_f : Tendsto (fun n ↦ ‖f (s n) - f (seq u n)‖) atTop (𝓝 ‖y - g u‖) :=
      (hs_f.sub (hseq_f u)).norm
    have hle : ‖y - g u‖ ≤ C * 0 := le_of_tendsto_of_tendsto hdiff_f (hdiff_e.const_mul C)
      (Eventually.of_forall fun n ↦ hlip (s n) (seq u n))
    rw [mul_zero] at hle
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)
  have hadd : ∀ u v, g (u + v) = g u + g v := fun u v ↦
    (hlim_unique (u + v) (fun n ↦ seq u n + seq v n) (g u + g v)
      (by simpa only [map_add] using (hseq_e u).add (hseq_e v))
      (by simpa only [map_add] using (hseq_f u).add (hseq_f v))).symm
  have hsmul : ∀ (c : ℝ) u, g (c • u) = c • g u := fun c u ↦
    (hlim_unique (c • u) (fun n ↦ c • seq u n) (c • g u)
      (by simpa only [map_smul] using (hseq_e u).const_smul c)
      (by simpa only [map_smul] using (hseq_f u).const_smul c)).symm
  have hnorm_g : ∀ u, ‖g u‖ ≤ C * ‖u‖ := fun u ↦
    le_of_tendsto_of_tendsto (hseq_f u).norm ((hseq_e u).norm.const_mul C)
      (Eventually.of_forall fun n ↦ hbound (seq u n))
  let B : E →L[ℝ] F :=
    LinearMap.mkContinuous { toFun := g, map_add' := hadd, map_smul' := hsmul } C hnorm_g
  refine ⟨B, fun d ↦ ?_, fun u ↦ ?_⟩
  · exact (hlim_unique (e d) (fun _ ↦ d) (f d) tendsto_const_nhds tendsto_const_nhds).symm
  · exact hS.mem_of_tendsto (hseq_f u) (Eventually.of_forall fun n ↦ hmem (seq u n))

private def mkW1p0VecFromComp {Ω : Opens Euc3} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (Bcomp : Fin 3 → lpZeroMeanSubmodule Ω p →L[ℝ] W1p volume Ω p)
    (hBmem : ∀ j (f : lpZeroMeanSubmodule Ω p), Bcomp j f ∈ w1p0Submodule volume Ω p) :
    lpZeroMeanSubmodule Ω p →L[ℝ] W1p0Vec Ω p :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ WithLp.toLp 2 (fun j : Fin 3 ↦ (⟨Bcomp j f, hBmem j f⟩ : W1p0 volume Ω p))
      map_add' := fun f g ↦ PiLp.ext fun j ↦ Subtype.ext ((Bcomp j).map_add f g)
      map_smul' := fun c f ↦ PiLp.ext fun j ↦ Subtype.ext ((Bcomp j).map_smul c f) }
    (Real.sqrt (∑ j : Fin 3, ‖Bcomp j‖ ^ 2)) fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg f))
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (by positivity), Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      change ‖Bcomp j f‖ ^ 2 ≤ ‖Bcomp j‖ ^ 2 * ‖f‖ ^ 2
      exact (pow_le_pow_left₀ (norm_nonneg _) ((Bcomp j).le_opNorm f) 2).trans_eq (mul_pow _ _ 2)

private lemma mkW1p0VecFromComp_apply {Ω : Opens Euc3} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (Bcomp : Fin 3 → lpZeroMeanSubmodule Ω p →L[ℝ] W1p volume Ω p)
    (hBmem : ∀ j (f : lpZeroMeanSubmodule Ω p), Bcomp j f ∈ w1p0Submodule volume Ω p)
    (f : lpZeroMeanSubmodule Ω p) (j : Fin 3) :
    ((mkW1p0VecFromComp Bcomp hBmem f j : W1p0 volume Ω p) : W1p volume Ω p) = Bcomp j f :=
  rfl

private lemma mem_closure_range_coe_zeroMeanTest_lq {Ω : Opens Euc3}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set Euc3)) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hdense : DenseRange (zeroMeanTestInclL hΩ_bdd p)) (f : lpZeroMeanSubmodule Ω p) :
    (f : Lp ℝ p (volume.restrict (Ω : Set Euc3))) ∈
      closure (Set.range fun φ : LinearMap.ker (testFunctionIntL Ω) ↦
        (zeroMeanTestInclL hΩ_bdd p φ : Lp ℝ p (volume.restrict (Ω : Set Euc3)))) := by
  have h1 : (f : Lp ℝ p (volume.restrict (Ω : Set Euc3))) ∈
      closure ((Subtype.val : lpZeroMeanSubmodule Ω p →
        Lp ℝ p (volume.restrict (Ω : Set Euc3))) ''
        Set.range (zeroMeanTestInclL hΩ_bdd p)) :=
    image_closure_subset_closure_image continuous_subtype_val ⟨f, hdense f, rfl⟩
  rwa [← Set.range_comp] at h1

private lemma bogovskii_div_eq_of_dense_lq {Ω : Opens Euc3}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set Euc3)) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hdense : DenseRange (zeroMeanTestInclL hΩ_bdd p))
    (T : Fin 3 → lpZeroMeanSubmodule Ω p →L[ℝ] Lp ℝ p (volume.restrict (Ω : Set Euc3)))
    (hdiv_test : ∀ φ : LinearMap.ker (testFunctionIntL Ω),
      ∑ j : Fin 3, T j (zeroMeanTestInclL hΩ_bdd p φ) =
        (zeroMeanTestInclL hΩ_bdd p φ : Lp ℝ p (volume.restrict (Ω : Set Euc3))))
    (f : lpZeroMeanSubmodule Ω p) :
    ∑ j : Fin 3, T j f = (f : Lp ℝ p (volume.restrict (Ω : Set Euc3))) := by
  set M : ℝ := (∑ j : Fin 3, ‖T j‖) + 1
  have hM_pos : 0 < M := by
    have hsum_nn : 0 ≤ ∑ j : Fin 3, ‖T j‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith
  have hnorm_zero :
      ‖(∑ j : Fin 3, T j f) - (f : Lp ℝ p (volume.restrict (Ω : Set Euc3)))‖ ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    have hf_cl := Metric.mem_closure_range_iff.mp
      (mem_closure_range_coe_zeroMeanTest_lq hΩ_bdd hdense f) (ε / M) (div_pos hε hM_pos)
    obtain ⟨φ, hφ⟩ := hf_cl
    rw [dist_eq_norm] at hφ
    let eφ := zeroMeanTestInclL hΩ_bdd p φ
    have hrewrite :
        (∑ j : Fin 3, T j f) - (f : Lp ℝ p (volume.restrict (Ω : Set Euc3))) =
          (∑ j : Fin 3, T j (f - eφ)) +
            ((eφ : Lp ℝ p (volume.restrict (Ω : Set Euc3))) -
              (f : Lp ℝ p (volume.restrict (Ω : Set Euc3)))) := by
      have hsub : ∑ j : Fin 3, T j (f - eφ) =
          (∑ j : Fin 3, T j f) - (eφ : Lp ℝ p (volume.restrict (Ω : Set Euc3))) := by
        simp_rw [(T _).map_sub, Finset.sum_sub_distrib]
        congr 1; exact hdiv_test φ
      rw [hsub]; abel
    rw [hrewrite]
    have h1 : ‖∑ j : Fin 3, T j (f - eφ)‖ ≤ (∑ j : Fin 3, ‖T j‖) * ‖f - eφ‖ := by
      rw [Finset.sum_mul]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ (T j).le_opNorm (f - eφ))
    have h2 : ‖(eφ : Lp ℝ p (volume.restrict (Ω : Set Euc3))) -
        (f : Lp ℝ p (volume.restrict (Ω : Set Euc3)))‖ = ‖f - eφ‖ := by
      rw [norm_sub_rev]; rfl
    have hφ' : ‖f - eφ‖ < ε / M := hφ
    calc ‖(∑ j : Fin 3, T j (f - eφ)) +
            ((eφ : Lp ℝ p (volume.restrict (Ω : Set Euc3))) -
              (f : Lp ℝ p (volume.restrict (Ω : Set Euc3))))‖
        ≤ ‖∑ j : Fin 3, T j (f - eφ)‖ +
            ‖(eφ : Lp ℝ p (volume.restrict (Ω : Set Euc3))) -
              (f : Lp ℝ p (volume.restrict (Ω : Set Euc3)))‖ := norm_add_le _ _
      _ ≤ (∑ j : Fin 3, ‖T j‖) * ‖f - eφ‖ + ‖f - eφ‖ := add_le_add h1 h2.le
      _ = M * ‖f - eφ‖ := by simp only [M]; ring
      _ ≤ M * (ε / M) := mul_le_mul_of_nonneg_left hφ'.le hM_pos.le
      _ = ε := mul_div_cancel₀ ε hM_pos.ne'
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hnorm_zero)

/-- **Star-shaped Bogovskii right inverse in $W^{1,q}_0(U; \mathbb{R}^3)$ for $1 < q < \infty$:**
on any open set $U \subset \mathbb{R}^3$ star-shaped with respect to an inner ball
$B(x_0, r_0) \subseteq U \subseteq B(x_0, R_1)$, there exists a bounded linear operator
$\mathrm{Bog} : L^q_0(U) \to W^{1,q}_0(U; \mathbb{R}^3)$ satisfying $\mathrm{div}(\mathrm{Bog}\,f)
= f$ for every $f \in L^q_0(U)$. -/
theorem exists_bogovskii_starShaped_lq {U : Set (EuclideanSpace ℝ (Fin 3))}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {r₀ R₁ q : ℝ}
    (hU : IsStarShapedBall U x₀ r₀ R₁) (hq : 1 < q) :
    let Ω : Opens (EuclideanSpace ℝ (Fin 3)) := ⟨U, (isStarShapedBall_iff.mp hU).1⟩
    let _ : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.mpr hq.le⟩
    ∃ B : lpZeroMeanSubmodule Ω (ENNReal.ofReal q) →L[ℝ] W1p0Vec Ω (ENNReal.ofReal q),
      ∀ f : lpZeroMeanSubmodule Ω (ENNReal.ofReal q),
        sobolevDivW1p0L (B f) = (f : Lp ℝ (ENNReal.ofReal q) (volume.restrict U)) := by
  intro Ω
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.mpr hq.le⟩
  have hr₀ : 0 < r₀ := (isStarShapedBall_iff.mp hU).2.1
  have hin : ball x₀ r₀ ⊆ (Ω : Set Euc3) := (isStarShapedBall_iff.mp hU).2.2.2.1
  have hout : (Ω : Set Euc3) ⊆ ball x₀ R₁ := (isStarShapedBall_iff.mp hU).2.2.2.2.1
  have hΩ_bdd : Bornology.IsBounded (Ω : Set Euc3) := isBounded_ball.subset hout
  obtain ⟨η, hη_cd, hη_cs, hη_closedBall, hη_int⟩ := exists_normed_weight_in_innerBall hr₀
  have hlt : r₀ < R₁ := (isStarShapedBall_iff.mp hU).2.2.1
  have hη_sub_U : tsupport η ⊆ (Ω : Set Euc3) :=
    hη_closedBall.trans ((closedBall_subset_ball (by linarith)).trans hin)
  let η_test : 𝓓(Ω, ℝ) := ⟨η, hη_cd, hη_cs, hη_sub_U⟩
  have hdense : DenseRange (zeroMeanTestInclL hΩ_bdd (ENNReal.ofReal q)) :=
    denseRange_zeroMean_testFunctions_lq hΩ_bdd ENNReal.ofReal_ne_top η_test hη_int
  have hcomp_ex : ∀ j : Fin 3,
      ∃ B : lpZeroMeanSubmodule Ω (ENNReal.ofReal q) →L[ℝ]
          W1p volume Ω (ENNReal.ofReal q),
        (∀ φ, B (zeroMeanTestInclL hΩ_bdd (ENNReal.ofReal q) φ) =
          bogovskiiRealTestCompMap hU hη_cd hη_cs hη_closedBall (ENNReal.ofReal q) j φ) ∧
        (∀ f, B f ∈ w1p0Submodule volume Ω (ENNReal.ofReal q)) := fun j ↦
    exists_clm_extend_dense (zeroMeanTestInclL hΩ_bdd (ENNReal.ofReal q))
      (bogovskiiRealTestCompMap hU hη_cd hη_cs hη_closedBall (ENNReal.ofReal q) j) hdense
      (norm_bogovskiiRealTestCompMap_le hU hΩ_bdd hη_cd hη_cs hη_closedBall hq j)
      (w1p0Submodule volume Ω (ENNReal.ofReal q)).isClosed
      (fun _ ↦ W1p.ofTestFunctionₗ_mem_w1p0Submodule _)
  choose Bcomp hBcomp_eq hBmem using hcomp_ex
  let T : Fin 3 → lpZeroMeanSubmodule Ω (ENNReal.ofReal q) →L[ℝ]
      Lp ℝ (ENNReal.ofReal q) (volume.restrict (Ω : Set Euc3)) :=
    fun j ↦ (w1pPartialDerivLpL (Ω := Ω) (p := ENNReal.ofReal q) j).comp (Bcomp j)
  have hdiv_test : ∀ φ : LinearMap.ker (testFunctionIntL Ω),
      ∑ j : Fin 3, T j (zeroMeanTestInclL hΩ_bdd (ENNReal.ofReal q) φ) =
        (zeroMeanTestInclL hΩ_bdd (ENNReal.ofReal q) φ :
          Lp ℝ (ENNReal.ofReal q) (volume.restrict (Ω : Set Euc3))) := fun φ ↦ by
    simp_rw [T, ContinuousLinearMap.comp_apply, hBcomp_eq, coe_zeroMeanTestInclL]
    exact bogovskiiRealTestCompMap_div_eq hU hη_cd hη_cs hη_closedBall hη_int (ENNReal.ofReal q) φ
  refine ⟨mkW1p0VecFromComp Bcomp hBmem, fun f ↦ ?_⟩
  rw [sobolevDivW1p0L_apply, sobolevDivW1pL_apply]
  simp_rw [w1p0VecInclL_apply, mkW1p0VecFromComp_apply]
  simpa only [T, ContinuousLinearMap.comp_apply] using
    bogovskii_div_eq_of_dense_lq hΩ_bdd hdense T hdiv_test f

end StarShapedBogovskiiLq

end Papers.arxiv_2504_17285

end
end
