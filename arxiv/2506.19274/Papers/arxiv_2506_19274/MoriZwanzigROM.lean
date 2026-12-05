module
/- Source paper attribution (adapted work):
   Authors: Saad Qadeer, Panos Stinis, and Hui Wan.
   Title: "Stabilizing PDE--ML coupled systems", arXiv:2506.19274 (2025-10-23),
   https://arxiv.org/abs/2506.19274. Copyright (c) 2025 Saad Qadeer, Panos Stinis, Hui Wan.
   Source licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode; provided without warranties per
   Section 5). Adapted into an AI-generated Lean 4 formalization; no author endorsement is
   implied. -/

public import Papers.arxiv_2506_19274.HermiteMemory
public import Papers.arxiv_2506_19274.MoriZwanzig

import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Group.Measure

/-!
# Closed-Loop Mori--Zwanzig Volterra Bridge, Integro-Differential ROMs, and Split-Mode Chain Rules

Closed-loop Mori--Zwanzig memory-kernel bridge, reduced-order integro-differential models, Hermite
Liouville/Koopman benchmark formulas, non-vacuous damped oscillator memory-kernel witness, and split
$2M$-mode coordinate and Liouville chain-rule utilities from Sections 3 and 4 of Saad Qadeer, Panos
Stinis, and Hui Wan, *"Stabilizing PDE--ML coupled systems"* (`arXiv:2506.19274`, `2025-10-23`).

## Main declarations

- `liouvilleOp_finsetSum`, `mzFlowMemoryForcing`, `mzFlowMemoryMatrix`, `mzFlowMemoryKernel`,
  `mzFlowMemoryKernel_eq_of_expansion`, `zwanzigP_liouvilleOp_orthogonal_eq_forcing_sub_integral`,
  `isMemoryKernelSolutionOn_of_orthogonal_expansion`, `contDiff_scaledHermiteBasis`,
  `continuous_koopmanOp_liouvilleOp_scaledHermiteBasis`,
  `isMemoryKernelSolutionOn_scaledHermiteBasis`.
- `IsMoriZwanzigROMSolution`, `IsMoriZwanzigROMSolutionOn`,
  `IsMoriZwanzigROMSolution.isMoriZwanzigROMSolutionOn`, `isMoriZwanzigROMSolution_zero_iff`,
  `isMoriZwanzigROMSolutionOn_zero_iff`, `isMoriZwanzigROMSolution_of_orthogonal_expansion`,
  `isMoriZwanzigROMSolutionOn_of_orthogonal_expansion`.
- `normHermiteDeriv`, `scaledHermiteBasis_one_eq_normHermite`,
  `hasDerivAt_normHermite`, `hasDerivAt_scaled_normHermite`, `nlExample_liouvilleOp_normHermite`,
  `nlExample_koopmanOp_liouvilleOp_normHermite`, `nlExample_liouvilleOp_normHermite_quadratureInit`.
- `dampedOscillatorField`, `dampedOscillatorFlow`, `dampedOscillatorOrthSol`,
  `dampedOscillatorBasis`, `dampedOscillatorKernel`, `dampedOscillatorFlow_isSmoothODEFlow`,
  `dampedOscillatorOrthSol_isOrthogonalDynamicsSol`, `dampedOscillatorKernel_one_zero_ne_zero`,
  `dampedOscillator_orthogonal_expansion`, `dampedOscillator_isMemoryKernelSolutionOn`,
  `dampedOscillator_isMoriZwanzigROMSolution`.
- `splitPhiIdx`, `splitPsiIdx`, `sum_fin_two_mul_eq_add`, `splitModeEquiv`,
  `isMoriZwanzigROMSolution_splitMode_iff`, `isMoriZwanzigROMSolutionOn_splitMode_iff`,
  `liouvilleOp_splitMode_comp`, `liouvilleOp_splitMode_standardized`,
  `liouvilleOp_splitMode_standardized_at_scaled`, `liouvilleOp_splitMode_extra_inv_sigma_ne`.

## Source correspondence

- `\label{PLeta}`, `\label{fgdefs}` (lines 270--292):
  `mzFlowMemoryForcing`, `mzFlowMemoryMatrix`, `mzFlowMemoryKernel`,
  `mzFlowMemoryKernel_eq_of_expansion`, `zwanzigP_liouvilleOp_orthogonal_eq_forcing_sub_integral`,
  `isMemoryKernelSolutionOn_of_orthogonal_expansion`,
  `isMemoryKernelSolutionOn_scaledHermiteBasis`.
- `\label{MemKernels2}` (lines 300--304): `IsMoriZwanzigROMSolution`, `IsMoriZwanzigROMSolutionOn`,
  `isMoriZwanzigROMSolution_zero_iff`, `isMoriZwanzigROMSolutionOn_zero_iff`,
  `isMoriZwanzigROMSolution_of_orthogonal_expansion`,
  `isMoriZwanzigROMSolutionOn_of_orthogonal_expansion`,
  `dampedOscillator_isMemoryKernelSolutionOn`, `dampedOscillator_isMoriZwanzigROMSolution`.
- `\label{NLExg}` (lines 318--322): `ProbabilityTheory.normHermite`, `normHermiteDeriv`,
  `scaledHermiteBasis_one_eq_normHermite`, `hasDerivAt_normHermite`,
  `nlExample_liouvilleOp_normHermite`, `nlExample_koopmanOp_liouvilleOp_normHermite`,
  `nlExample_liouvilleOp_normHermite_quadratureInit`.
- `\label{VBROMs}`, `\label{LiovH_j}` (lines 422--438): `splitPhiIdx`, `splitPsiIdx`,
  `splitModeEquiv`, `isMoriZwanzigROMSolution_splitMode_iff`,
  `isMoriZwanzigROMSolutionOn_splitMode_iff`, `liouvilleOp_splitMode_comp`,
  `liouvilleOp_splitMode_standardized`, `liouvilleOp_splitMode_standardized_at_scaled`,
  `liouvilleOp_splitMode_extra_inv_sigma_ne`.

## Formalization Notes

- **Prefactor and argument notation in `\eqref{LiovH_j}` (`arXiv:2506.19274`, dated `2025-10-23`,
  Section 4, line 436)**: In `\eqref{VBROMs}` (lines 424--425), $h_j(\widehat{x}, \widehat{y})$ is
  the rescaled Hermite basis function on physical resolved coordinates with standard deviations
  $\sigma_k$. Differentiating $h_j$ with respect to physical coordinates gives
  $(\mathcal{L} h_j)(\vec{x}, \vec{y}) = \sum_{k=1}^M (\partial_{x_k} h_j)(\widehat{x}, \widehat{y})
  T_k(\vec{x}, \vec{y}) + \sum_{l=1}^M (\partial_{y_l} h_j)(\widehat{x}, \widehat{y})
  S_l(\vec{x}, \vec{y})$ without extra $1 / \sigma_k$ factors (`liouvilleOp_splitMode_comp`), while
  expressing $h_j(\widehat{x}, \widehat{y}) = H_{\mathrm{std}}(\widehat{x}/\sigma,
  \widehat{y}/\sigma)$ in the standardized basis $H_{\mathrm{std}}$ produces the $1 / \sigma_k$ and
  $1 / \sigma_l$ factors (`liouvilleOp_splitMode_standardized`, matching `\eqref{NLExg}`).
  Multiplying the physical partial derivative $\partial_{x_k} h_j$ by an additional $1 / \sigma_k$
  differs whenever $\sigma_k \ne 0$, $|\sigma_k| \ne 1$, and $T_k(\vec{x}, \vec{y}) \ne 0$
  (`liouvilleOp_splitMode_extra_inv_sigma_ne`), and $\mathcal{L} h_j$ depends on the full state
  $(\vec{x}, \vec{y})$ through $T_k$ and $S_l$.
-/

public section
noncomputable section
namespace Papers.arxiv_2506_19274
open MeasureTheory ProbabilityTheory Polynomial Finset
open scoped Topology

/-! ### 1. Closed-loop Mori--Zwanzig Volterra memory-kernel bridge -/
section VolterraMemoryBridge
variable {J n m : ℕ}
/-- Linearity of `liouvilleOp R` over finite sums of observables differentiable at $x$. -/
theorem liouvilleOp_finsetSum {ι : Type*}
    (R : (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ)) (s : Finset ι)
    {g : ι → (Fin n → ℝ) × (Fin m → ℝ) → ℝ} {x : (Fin n → ℝ) × (Fin m → ℝ)}
    (hg : ∀ i ∈ s, DifferentiableAt ℝ (g i) x) :
    liouvilleOp R (fun y ↦ ∑ i ∈ s, g i y) x = ∑ i ∈ s, liouvilleOp R (g i) x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hs_diff : DifferentiableAt ℝ (fun y ↦ ∑ i ∈ s, g i y) x :=
      DifferentiableAt.fun_sum fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    rw [show (fun y ↦ ∑ i ∈ insert a s, g i y) = fun y ↦ g a y + ∑ i ∈ s, g i y from
        funext fun _ ↦ Finset.sum_insert ha,
      liouvilleOp_add R (hg a (Finset.mem_insert_self a s)) hs_diff,
      ih (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

section FlowMatrices
variable (R : (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ))
  (Φ : ℝ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ))
  (μ σ : Fin n → ℝ) (h : Fin J → (Fin n → ℝ) → ℝ)
/-- Flow-coupled Mori--Zwanzig memory forcing
$f_{lk}(t) = \langle h_l, e^{t\mathcal{L}} \mathcal{L} Q \mathcal{L} x_k \rangle$. -/
def mzFlowMemoryForcing (t : ℝ) : Matrix (Fin J) (Fin n) ℝ :=
  mzMemoryForcing m μ σ h (fun τ k ↦
    Dynamics.Semigroup.koopmanOp Φ τ (liouvilleOp R (zwanzigQ (liouvilleOp R (resCoord k))))) t
theorem mzFlowMemoryForcing_def (t : ℝ) : mzFlowMemoryForcing R Φ μ σ h t =
    mzMemoryForcing m μ σ h (fun τ k ↦ Dynamics.Semigroup.koopmanOp Φ τ
      (liouvilleOp R (zwanzigQ (liouvilleOp R (resCoord k))))) t := by rfl
@[simp, grind =] theorem mzFlowMemoryForcing_apply (t : ℝ) (l : Fin J) (k : Fin n) :
    mzFlowMemoryForcing R Φ μ σ h t l k = mzInner m μ σ (fun x ↦ h l x.1)
      (Dynamics.Semigroup.koopmanOp Φ t (liouvilleOp R (zwanzigQ (liouvilleOp R (resCoord k))))) :=
  mzMemoryForcing_apply _ _ _ _ _ _ _ _
/-- Flow-coupled Mori--Zwanzig convolution matrix
$g_{lj}(\tau) = \langle h_l, e^{\tau\mathcal{L}} \mathcal{L} h_j \rangle$. -/
def mzFlowMemoryMatrix (τ : ℝ) : Matrix (Fin J) (Fin J) ℝ :=
  mzMemoryMatrix m μ σ h
    (fun s j ↦ Dynamics.Semigroup.koopmanOp Φ s (liouvilleOp R (fun x ↦ h j x.1))) τ
theorem mzFlowMemoryMatrix_def (τ : ℝ) : mzFlowMemoryMatrix R Φ μ σ h τ =
    mzMemoryMatrix m μ σ h
      (fun s j ↦ Dynamics.Semigroup.koopmanOp Φ s (liouvilleOp R (fun x ↦ h j x.1))) τ := by rfl
@[simp, grind =] theorem mzFlowMemoryMatrix_apply (τ : ℝ) (l j : Fin J) :
    mzFlowMemoryMatrix R Φ μ σ h τ l j = mzInner m μ σ (fun x ↦ h l x.1)
      (Dynamics.Semigroup.koopmanOp Φ τ (liouvilleOp R (fun x ↦ h j x.1))) :=
  mzMemoryMatrix_apply _ _ _ _ _ _ _ _
end FlowMatrices

/-- Orthogonal-dynamics memory-kernel matrix $K_{jk}(t) = \langle h_j, \mathcal{L} A_k(t) \rangle$.
-/
def mzFlowMemoryKernel (R : (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ))
    (A : Fin n → ℝ → (Fin n → ℝ) × (Fin m → ℝ) → ℝ)
    (μ σ : Fin n → ℝ) (h : Fin J → (Fin n → ℝ) → ℝ) (t : ℝ) : Matrix (Fin J) (Fin n) ℝ :=
  mzMemoryKernel m μ σ h (fun s k ↦ liouvilleOp R (A k s)) t
theorem mzFlowMemoryKernel_def (R : (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ))
    (A : Fin n → ℝ → (Fin n → ℝ) × (Fin m → ℝ) → ℝ)
    (μ σ : Fin n → ℝ) (h : Fin J → (Fin n → ℝ) → ℝ) (t : ℝ) :
    mzFlowMemoryKernel R A μ σ h t =
      mzMemoryKernel m μ σ h (fun s k ↦ liouvilleOp R (A k s)) t := by rfl
@[simp, grind =] theorem mzFlowMemoryKernel_apply
    (R : (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ))
    (A : Fin n → ℝ → (Fin n → ℝ) × (Fin m → ℝ) → ℝ)
    (μ σ : Fin n → ℝ) (h : Fin J → (Fin n → ℝ) → ℝ) (t : ℝ) (j : Fin J) (k : Fin n) :
    mzFlowMemoryKernel R A μ σ h t j k =
      mzInner m μ σ (fun x ↦ h j x.1) (liouvilleOp R (A k t)) :=
  mzMemoryKernel_apply _ _ _ _ _ _ _ _

section BridgeTheorems
variable {R : (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ)}
  {Φ : ℝ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ)}
  {A : Fin n → ℝ → (Fin n → ℝ) × (Fin m → ℝ) → ℝ}
/-- Orthonormal coefficient identification `mzFlowMemoryKernel R A μ σ h t = K t` when
$P \mathcal{L} A_k(t)$ expands in $h$ with matrix coefficients $K(t)$. -/
theorem mzFlowMemoryKernel_eq_of_expansion {μ σ : Fin n → ℝ} {h : Fin J → (Fin n → ℝ) → ℝ}
    (hL2 : ∀ j, MemLp (h j) 2 (mzResolvedMeasure μ σ))
    (horth : ∀ l j : Fin J,
      (∫ xhat, h l xhat * h j xhat ∂(mzResolvedMeasure μ σ)) = if l = j then 1 else 0)
    {K : ℝ → Matrix (Fin J) (Fin n) ℝ} {t : ℝ}
    (hexp : ∀ k : Fin n, ∀ xhat : Fin n → ℝ,
      zwanzigP (liouvilleOp R (A k t)) (xhat, 0) = ∑ j : Fin J, K t j k * h j xhat) :
    mzFlowMemoryKernel R A μ σ h t = K t := by
  ext l k; rw [mzFlowMemoryKernel_def]
  exact mzMemoryKernel_eq_of_expansion m μ σ hL2 horth
    (fun xhat ↦ by simpa only [zwanzigP_apply] using hexp k xhat) l
/-- Projected Dyson--Liouville operator expansion on $[0, T]$ from $C^2$ flow/orthogonal solutions
and finite-basis closure of $P \mathcal{L} A_k(s)$. -/
theorem zwanzigP_liouvilleOp_orthogonal_eq_forcing_sub_integral
    {h : Fin J → (Fin n → ℝ) → ℝ} {K : ℝ → Matrix (Fin J) (Fin n) ℝ} {T : ℝ}
    (hΦ : IsSmoothODEFlow R Φ) (hΦ₂ : ContDiff ℝ 2 (Function.uncurry Φ))
    (hA : ∀ k, IsOrthogonalDynamicsSol R (A k) (zwanzigQ (liouvilleOp R (resCoord k))))
    (hA₂ : ∀ k, ContDiff ℝ 2 (Function.uncurry (A k))) (hh_diff : ∀ j, Differentiable ℝ (h j))
    (hexp : ∀ s ∈ Set.Icc 0 T, ∀ k : Fin n, ∀ xhat : Fin n → ℝ,
      zwanzigP (liouvilleOp R (A k s)) (xhat, 0) = ∑ j : Fin J, K s j k * h j xhat)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (k : Fin n) (xhat : Fin n → ℝ) :
    zwanzigP (liouvilleOp R (A k t)) (xhat, 0) =
      Dynamics.Semigroup.koopmanOp Φ t
          (liouvilleOp R (zwanzigQ (liouvilleOp R (resCoord k)))) (xhat, 0) -
        ∫ s in (0 : ℝ)..t, ∑ j : Fin J, Dynamics.Semigroup.koopmanOp Φ (t - s)
          (liouvilleOp R (fun x ↦ h j x.1)) (xhat, 0) * K s j k := by
  rw [zwanzigP_liouvilleOp_orthogonal_eq hΦ (hA k) hΦ₂ (hA₂ k) t (xhat, 0), zwanzigP_apply,
    zwanzigP_apply, hΦ.liouvilleOp_koopmanOp_comm t ((hA k).differentiable_init (Φ t (xhat, 0)))]
  congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le ht.1] at hs
  have hfun : Dynamics.Semigroup.koopmanOp Φ (t - s) (zwanzigP (liouvilleOp R (A k s))) =
      fun z ↦ ∑ j : Fin J, K s j k *
        Dynamics.Semigroup.koopmanOp Φ (t - s) (fun y ↦ h j y.1) z := by
    ext z; have hexp_z := hexp s ⟨hs.1, hs.2.trans ht.2⟩ k (Φ (t - s) z).1
    rw [zwanzigP_apply] at hexp_z; rw [Dynamics.Semigroup.koopmanOp_apply, zwanzigP_apply, hexp_z]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Dynamics.Semigroup.koopmanOp_apply]
  have hdiff_base : ∀ j : Fin J,
      DifferentiableAt ℝ (Dynamics.Semigroup.koopmanOp Φ (t - s) (fun y ↦ h j y.1)) (xhat, 0) :=
    fun j ↦ by
      rw [show Dynamics.Semigroup.koopmanOp Φ (t - s)
            (fun y : (Fin n → ℝ) × (Fin m → ℝ) ↦ h j y.1) =
          (fun y : (Fin n → ℝ) × (Fin m → ℝ) ↦ h j y.1) ∘ Φ (t - s) from
        funext fun z ↦ Dynamics.Semigroup.koopmanOp_apply _ _ _ z]
      exact ((hh_diff j _).comp _ differentiableAt_fst).comp (xhat, 0)
        (hΦ.differentiable_flow (t - s) (xhat, 0))
  rw [hfun, liouvilleOp_finsetSum R Finset.univ fun j _ ↦ (hdiff_base j).const_mul (K s j k)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hg_at : DifferentiableAt ℝ (fun y : (Fin n → ℝ) × (Fin m → ℝ) ↦ h j y.1)
      (Φ (t - s) (xhat, 0)) := (hh_diff j _).comp _ differentiableAt_fst
  rw [liouvilleOp_const_mul R (K s j k) (hdiff_base j),
    hΦ.liouvilleOp_koopmanOp_comm (t - s) hg_at, mul_comm]

private lemma integrable_conv_of_integrable_prod {ν : Measure (Fin n → ℝ)} [SigmaFinite ν]
    {T t : ℝ} (ht : t ∈ Set.Icc 0 T) {F : ℝ × (Fin n → ℝ) → ℝ}
    (hF : Integrable F ((volume.restrict (Set.Icc 0 T)).prod ν))
    {κ_fn : ℝ → ℝ} (hκ : ContinuousOn κ_fn (Set.Icc 0 T)) :
    Integrable (fun p : ℝ × (Fin n → ℝ) ↦ F (t - p.1, p.2) * κ_fn p.1)
      ((volume.restrict (Set.uIoc 0 t)).prod ν) := by
  rw [Set.uIoc_of_le ht.1]
  have hsub : Set.Ico 0 t ⊆ Set.Icc 0 T := fun _ hu ↦ ⟨hu.1, hu.2.le.trans ht.2⟩
  have hF_Ico := hF.mono_measure (Measure.prod_mono (Measure.restrict_mono hsub le_rfl) le_rfl)
  let e₁ : ℝ ≃ᵐ ℝ := (Homeomorph.subLeft t).toMeasurableEquiv
  have hmp₁ : MeasurePreserving e₁ (volume.restrict (Set.Ioc 0 t))
      (volume.restrict (Set.Ico 0 t)) := by
    refine ⟨e₁.measurable, Measure.ext fun s hs ↦ ?_⟩
    rw [Measure.map_apply e₁.measurable hs, Measure.restrict_apply (e₁.measurable hs),
      Measure.restrict_apply hs, ← (volume.measurePreserving_sub_left t).measure_preimage
        (hs.inter measurableSet_Ico).nullMeasurableSet]
    congr 1; ext u; change t - u ∈ s ∧ 0 < u ∧ u ≤ t ↔ t - u ∈ s ∧ 0 ≤ t - u ∧ t - u < t
    exact and_congr_right fun _ ↦ ⟨fun hu ↦ ⟨by linarith, by linarith⟩,
      fun hu ↦ ⟨by linarith, by linarith⟩⟩
  have hF_pull : Integrable (fun p : ℝ × (Fin n → ℝ) ↦ F (t - p.1, p.2))
      ((volume.restrict (Set.Ioc 0 t)).prod ν) :=
    ((hmp₁.prod (MeasurePreserving.id ν)).integrable_comp_emb
      (e₁.prodCongr (MeasurableEquiv.refl _)).measurableEmbedding).mpr hF_Ico
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hκ.mono (Set.Icc_subset_Icc_right ht.2))
  have hκ_meas : AEStronglyMeasurable (fun p : ℝ × (Fin n → ℝ) ↦ κ_fn p.1)
      ((volume.restrict (Set.Ioc 0 t)).prod ν) :=
    ((hκ.mono (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right ht.2))).aestronglyMeasurable
      measurableSet_Ioc).comp_fst
  have hae_s : ∀ᵐ s ∂(volume.restrict (Set.Ioc 0 t)), ‖κ_fn s‖ ≤ C := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs; exact hC s ⟨hs.1.le, hs.2⟩
  exact Integrable.mul_bdd hF_pull hκ_meas
    (Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually hae_s)

/-- **Closed-loop Mori--Zwanzig operator-to-Volterra bridge**: under $C^2$ regularity of $\Phi$ and
$A_k$, if $P \mathcal{L} A_k(s)$ expands on $[0, T]$ in an orthonormal differentiable $L^2$ family
$h$ with continuous coefficients $K$, then $K$ solves `IsMemoryKernelSolutionOn` on $[0, T]$. -/
theorem isMemoryKernelSolutionOn_of_orthogonal_expansion
    {μ σ : Fin n → ℝ} {h : Fin J → (Fin n → ℝ) → ℝ} {K : ℝ → Matrix (Fin J) (Fin n) ℝ} {T : ℝ}
    (hΦ : IsSmoothODEFlow R Φ) (hΦ₂ : ContDiff ℝ 2 (Function.uncurry Φ))
    (hA : ∀ k, IsOrthogonalDynamicsSol R (A k) (zwanzigQ (liouvilleOp R (resCoord k))))
    (hA₂ : ∀ k, ContDiff ℝ 2 (Function.uncurry (A k)))
    (hL2 : ∀ j, MemLp (h j) 2 (mzResolvedMeasure μ σ))
    (horth : ∀ l j : Fin J,
      (∫ xhat, h l xhat * h j xhat ∂(mzResolvedMeasure μ σ)) = if l = j then 1 else 0)
    (hh_diff : ∀ j, Differentiable ℝ (h j)) (hK_cont : ContinuousOn K (Set.Icc 0 T))
    (hexp : ∀ s ∈ Set.Icc 0 T, ∀ k : Fin n, ∀ xhat : Fin n → ℝ,
      zwanzigP (liouvilleOp R (A k s)) (xhat, 0) = ∑ j : Fin J, K s j k * h j xhat)
    (hcont_g : ∀ xhat : Fin n → ℝ, ∀ j : Fin J,
      ContinuousOn (fun τ ↦ Dynamics.Semigroup.koopmanOp Φ τ
        (liouvilleOp R (fun x ↦ h j x.1)) (xhat, 0)) (Set.Icc 0 T))
    (hint_f : ∀ t ∈ Set.Icc 0 T, ∀ l : Fin J, ∀ k : Fin n,
      Integrable (fun xhat ↦ h l xhat * Dynamics.Semigroup.koopmanOp Φ t
        (liouvilleOp R (zwanzigQ (liouvilleOp R (resCoord k)))) (xhat, 0))
        (mzResolvedMeasure μ σ))
    (hint_g : ∀ l j : Fin J,
      Integrable (Function.uncurry fun τ (xhat : Fin n → ℝ) ↦ h l xhat *
        Dynamics.Semigroup.koopmanOp Φ τ (liouvilleOp R (fun x ↦ h j x.1)) (xhat, 0))
        ((volume.restrict (Set.Icc 0 T)).prod (mzResolvedMeasure μ σ))) :
    IsMemoryKernelSolutionOn (mzFlowMemoryForcing R Φ μ σ h)
      (mzFlowMemoryMatrix R Φ μ σ h) K T := by
  rw [isMemoryKernelSolutionOn_iff]; refine ⟨hK_cont, fun t ht l k ↦ ?_⟩
  have hcont_s : ∀ xhat : Fin n → ℝ, ∀ j : Fin J,
      IntervalIntegrable (fun s ↦ Dynamics.Semigroup.koopmanOp Φ (t - s)
        (liouvilleOp R (fun x ↦ h j x.1)) (xhat, 0) * K s j k) volume 0 t := fun xhat j ↦
    ContinuousOn.intervalIntegrable_of_Icc ht.1 (ContinuousOn.mul
      ((hcont_g xhat j).comp (continuousOn_const.sub continuousOn_id) fun s hs ↦
        ⟨sub_nonneg.mpr hs.2, (sub_le_self t hs.1).trans ht.2⟩)
      (((continuous_apply_apply j k).comp_continuousOn hK_cont).mono
        (Set.Icc_subset_Icc_right ht.2)))
  have hint_g_t : ∀ j : Fin J, Integrable (Function.uncurry fun s (xhat : Fin n → ℝ) ↦ h l xhat *
      (Dynamics.Semigroup.koopmanOp Φ (t - s) (liouvilleOp R (fun x ↦ h j x.1)) (xhat, 0) *
        K s j k)) ((volume.restrict (Set.uIoc 0 t)).prod (mzResolvedMeasure μ σ)) := fun j ↦ by
    have hK_jk : ContinuousOn (fun s ↦ K s j k) (Set.Icc 0 T) :=
      (continuous_apply_apply j k).comp_continuousOn hK_cont
    exact (integrable_conv_of_integrable_prod ht (hint_g l j) hK_jk).congr
      (Filter.Eventually.of_forall fun ⟨_, _⟩ ↦ by dsimp only [Function.uncurry]; ring)
  rw [mzFlowMemoryForcing_def]
  simpa only [mzFlowMemoryMatrix_def] using
    memoryKernel_eq_forcing_sub_sum_integral m μ σ hL2 horth
      (LA := fun s r ↦ zwanzigP (liouvilleOp R (A r s))) (hexp t ht k)
      (zwanzigP_liouvilleOp_orthogonal_eq_forcing_sub_integral hΦ hΦ₂ hA hA₂ hh_diff hexp ht k)
      hcont_s (hint_f t ht l k) hint_g_t
/-- Every rescaled multivariate probabilist Hermite basis function is $C^\infty$. -/
theorem contDiff_scaledHermiteBasis (μ σ : Fin n → ℝ) (α : Fin n → ℕ) :
    ContDiff ℝ ⊤ (scaledHermiteBasis μ σ α) := by
  rw [funext (scaledHermiteBasis_def μ σ α)]; refine contDiff_prod fun i _ ↦ ?_
  simp_rw [normHermite_def]
  exact (((hermite (α i)).contDiff_aeval ⊤).comp
    ((((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).contDiff).sub
      contDiff_const).div_const (σ i))).div_const _
/-- Joint continuity of $(\tau, \widehat{x}) \mapsto (e^{\tau\mathcal{L}} \mathcal{L} h_\alpha)
(\widehat{x}, 0)$ for a smooth ODE flow $\Phi$ and `scaledHermiteBasis`. -/
theorem continuous_koopmanOp_liouvilleOp_scaledHermiteBasis
    (hΦ : IsSmoothODEFlow R Φ) (μ σ : Fin n → ℝ) (α : Fin n → ℕ) :
    Continuous (fun p : ℝ × (Fin n → ℝ) ↦ Dynamics.Semigroup.koopmanOp Φ p.1
      (liouvilleOp R (fun x ↦ scaledHermiteBasis μ σ α x.1)) (p.2, 0)) := by
  let g : (Fin n → ℝ) × (Fin m → ℝ) → ℝ := fun x ↦ scaledHermiteBasis μ σ α x.1
  have hg : ContDiff ℝ 1 g := ((contDiff_scaledHermiteBasis μ σ α).of_le le_top).comp contDiff_fst
  have hLg : Continuous (liouvilleOp R g) := by
    rw [liouvilleOp_def]; exact (hg.continuous_fderiv one_ne_zero).clm_apply hΦ.continuous_field
  exact hLg.comp
    (hΦ.contDiff.continuous.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)))
/-- **Rescaled Hermite Mori--Zwanzig Volterra memory-kernel bridge** for `∀ i, 0 < σ i` and
injective multi-index family `α`. -/
theorem isMemoryKernelSolutionOn_scaledHermiteBasis
    {μ σ : Fin n → ℝ} (hσ : ∀ i, 0 < σ i) {α : Fin J → Fin n → ℕ} (hα : Function.Injective α)
    {K : ℝ → Matrix (Fin J) (Fin n) ℝ} {T : ℝ}
    (hΦ : IsSmoothODEFlow R Φ) (hΦ₂ : ContDiff ℝ 2 (Function.uncurry Φ))
    (hA : ∀ k, IsOrthogonalDynamicsSol R (A k) (zwanzigQ (liouvilleOp R (resCoord k))))
    (hA₂ : ∀ k, ContDiff ℝ 2 (Function.uncurry (A k))) (hK_cont : ContinuousOn K (Set.Icc 0 T))
    (hexp : ∀ s ∈ Set.Icc 0 T, ∀ k : Fin n, ∀ xhat : Fin n → ℝ,
      zwanzigP (liouvilleOp R (A k s)) (xhat, 0) =
        ∑ j : Fin J, K s j k * scaledHermiteBasis μ σ (α j) xhat)
    (hint_f : ∀ t ∈ Set.Icc 0 T, ∀ l : Fin J, ∀ k : Fin n,
      Integrable (fun xhat ↦ scaledHermiteBasis μ σ (α l) xhat * Dynamics.Semigroup.koopmanOp Φ t
        (liouvilleOp R (zwanzigQ (liouvilleOp R (resCoord k)))) (xhat, 0))
        (mzResolvedMeasure μ σ))
    (hint_g : ∀ l j : Fin J,
      Integrable (Function.uncurry fun τ (xhat : Fin n → ℝ) ↦
        scaledHermiteBasis μ σ (α l) xhat * Dynamics.Semigroup.koopmanOp Φ τ
          (liouvilleOp R (fun x ↦ scaledHermiteBasis μ σ (α j) x.1)) (xhat, 0))
        ((volume.restrict (Set.Icc 0 T)).prod (mzResolvedMeasure μ σ))) :
    IsMemoryKernelSolutionOn
      (mzFlowMemoryForcing R Φ μ σ (fun j ↦ scaledHermiteBasis μ σ (α j)))
      (mzFlowMemoryMatrix R Φ μ σ (fun j ↦ scaledHermiteBasis μ σ (α j))) K T :=
  isMemoryKernelSolutionOn_of_orthogonal_expansion hΦ hΦ₂ hA hA₂
    (fun j ↦ memLp_scaledHermiteBasis μ σ (α j))
    (fun l j ↦ by simp [integral_scaledHermiteBasis_mul_scaledHermiteBasis hσ, hα.eq_iff])
    (fun j ↦ ((contDiff_scaledHermiteBasis μ σ (α j)).of_le le_top).differentiable one_ne_zero)
    hK_cont hexp
    (fun _ j ↦ ((continuous_koopmanOp_liouvilleOp_scaledHermiteBasis hΦ μ σ (α j)).comp
      (continuous_id.prodMk continuous_const)).continuousOn)
    hint_f hint_g
end BridgeTheorems
end VolterraMemoryBridge

/-! ### 2. Reduced-order integro-differential model -/
section ReducedOrderModel
variable {J n m : ℕ}
section ROMDefs
variable (R : (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ))
  (h : Fin J → (Fin n → ℝ) → ℝ)
/-- Global classical solution predicate on $\mathbb{R}$ for the Mori--Zwanzig integro-differential
reduced-order model $\widehat{\phi}'_k(t) = \widecheck{R}_k(\widehat{\phi}(t)) + \sum_j \int_0^t
h_j(\widehat{\phi}(s)) K_{jk}(t - s)\,ds$. -/
def IsMoriZwanzigROMSolution (K : ℝ → Matrix (Fin J) (Fin n) ℝ)
    (xhat : Fin n → ℝ) (φhat : ℝ → Fin n → ℝ) : Prop :=
  φhat 0 = xhat ∧ ∀ t : ℝ, ∀ k : Fin n, HasDerivAt (fun τ ↦ φhat τ k)
    (markovField R (φhat t) k + ∑ j : Fin J, ∫ s in (0 : ℝ)..t, h j (φhat s) * K (t - s) j k) t
theorem isMoriZwanzigROMSolution_def (K : ℝ → Matrix (Fin J) (Fin n) ℝ)
    (xhat : Fin n → ℝ) (φhat : ℝ → Fin n → ℝ) :
    IsMoriZwanzigROMSolution R h K xhat φhat = (φhat 0 = xhat ∧ ∀ t : ℝ, ∀ k : Fin n,
      HasDerivAt (fun τ ↦ φhat τ k) (markovField R (φhat t) k +
        ∑ j : Fin J, ∫ s in (0 : ℝ)..t, h j (φhat s) * K (t - s) j k) t) := by rfl
/-- Compact-interval classical solution predicate on $[0, T]$ for the Mori--Zwanzig
integro-differential reduced-order model. -/
def IsMoriZwanzigROMSolutionOn (K : ℝ → Matrix (Fin J) (Fin n) ℝ)
    (xhat : Fin n → ℝ) (T : ℝ) (φhat : ℝ → Fin n → ℝ) : Prop :=
  ContinuousOn φhat (Set.Icc 0 T) ∧ φhat 0 = xhat ∧ ∀ t ∈ Set.Icc 0 T, ∀ k : Fin n,
    HasDerivWithinAt (fun τ ↦ φhat τ k)
      (markovField R (φhat t) k + ∑ j : Fin J, ∫ s in (0 : ℝ)..t, h j (φhat s) * K (t - s) j k)
      (Set.Icc 0 T) t
theorem isMoriZwanzigROMSolutionOn_def (K : ℝ → Matrix (Fin J) (Fin n) ℝ)
    (xhat : Fin n → ℝ) (T : ℝ) (φhat : ℝ → Fin n → ℝ) :
    IsMoriZwanzigROMSolutionOn R h K xhat T φhat =
      (ContinuousOn φhat (Set.Icc 0 T) ∧ φhat 0 = xhat ∧ ∀ t ∈ Set.Icc 0 T, ∀ k : Fin n,
        HasDerivWithinAt (fun τ ↦ φhat τ k) (markovField R (φhat t) k +
          ∑ j : Fin J, ∫ s in (0 : ℝ)..t, h j (φhat s) * K (t - s) j k) (Set.Icc 0 T) t) := by rfl
/-- Zero-memory reduction on $\mathbb{R}$ ($K = 0$) to the pure Markovian ODE. -/
theorem isMoriZwanzigROMSolution_zero_iff (xhat : Fin n → ℝ) (φhat : ℝ → Fin n → ℝ) :
    IsMoriZwanzigROMSolution R h 0 xhat φhat ↔ φhat 0 = xhat ∧ ∀ t : ℝ, ∀ k : Fin n,
      HasDerivAt (fun τ ↦ φhat τ k) (markovField R (φhat t) k) t := by
  simp [isMoriZwanzigROMSolution_def]
/-- Zero-memory reduction on $[0, T]$ ($K = 0$) to the pure Markovian ODE. -/
theorem isMoriZwanzigROMSolutionOn_zero_iff (xhat : Fin n → ℝ) (T : ℝ) (φhat : ℝ → Fin n → ℝ) :
    IsMoriZwanzigROMSolutionOn R h 0 xhat T φhat ↔
      ContinuousOn φhat (Set.Icc 0 T) ∧ φhat 0 = xhat ∧ ∀ t ∈ Set.Icc 0 T, ∀ k : Fin n,
        HasDerivWithinAt (fun τ ↦ φhat τ k) (markovField R (φhat t) k) (Set.Icc 0 T) t := by
  simp [isMoriZwanzigROMSolutionOn_def]
end ROMDefs

section ROMProperties
variable {R : (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ)}
  {h : Fin J → (Fin n → ℝ) → ℝ} {K : ℝ → Matrix (Fin J) (Fin n) ℝ}
@[simp, grind =] theorem isMoriZwanzigROMSolution_iff {xhat : Fin n → ℝ} {φhat : ℝ → Fin n → ℝ} :
    IsMoriZwanzigROMSolution R h K xhat φhat ↔ φhat 0 = xhat ∧ ∀ t : ℝ, ∀ k : Fin n,
      HasDerivAt (fun τ ↦ φhat τ k) (markovField R (φhat t) k +
        ∑ j : Fin J, ∫ s in (0 : ℝ)..t, h j (φhat s) * K (t - s) j k) t := by rfl
@[simp, grind =] theorem isMoriZwanzigROMSolutionOn_iff
    {xhat : Fin n → ℝ} {T : ℝ} {φhat : ℝ → Fin n → ℝ} :
    IsMoriZwanzigROMSolutionOn R h K xhat T φhat ↔
      ContinuousOn φhat (Set.Icc 0 T) ∧ φhat 0 = xhat ∧ ∀ t ∈ Set.Icc 0 T, ∀ k : Fin n,
        HasDerivWithinAt (fun τ ↦ φhat τ k) (markovField R (φhat t) k +
          ∑ j : Fin J, ∫ s in (0 : ℝ)..t, h j (φhat s) * K (t - s) j k) (Set.Icc 0 T) t := by rfl
/-- Every global solution of `IsMoriZwanzigROMSolution` is continuous on $\mathbb{R}$. -/
theorem IsMoriZwanzigROMSolution.continuous {xhat : Fin n → ℝ} {φhat : ℝ → Fin n → ℝ}
    (hsol : IsMoriZwanzigROMSolution R h K xhat φhat) : Continuous φhat :=
  continuous_pi fun k ↦ continuous_iff_continuousAt.mpr fun t ↦ (hsol.2 t k).continuousAt
/-- Restriction of `IsMoriZwanzigROMSolution` to $[0, T]$. -/
theorem IsMoriZwanzigROMSolution.isMoriZwanzigROMSolutionOn
    {xhat : Fin n → ℝ} {φhat : ℝ → Fin n → ℝ}
    (hsol : IsMoriZwanzigROMSolution R h K xhat φhat) (T : ℝ) :
    IsMoriZwanzigROMSolutionOn R h K xhat T φhat :=
  ⟨hsol.continuous.continuousOn, hsol.1, fun t _ k ↦ (hsol.2 t k).hasDerivWithinAt⟩
private lemma hasDerivAt_resolved_flow_rom
    {Φ : ℝ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ)}
    {A : Fin n → ℝ → (Fin n → ℝ) × (Fin m → ℝ) → ℝ} (hΦ : IsSmoothODEFlow R Φ)
    (hA : ∀ k, IsOrthogonalDynamicsSol R (A k) (zwanzigQ (liouvilleOp R (resCoord k))))
    (hh : ∀ j, Continuous (h j)) {t : ℝ} (hK : ContinuousOn K (Set.uIcc 0 t))
    (hexp : ∀ s ∈ Set.uIcc 0 t, ∀ k : Fin n, ∀ y : Fin n → ℝ,
      zwanzigP (liouvilleOp R (A k s)) (y, 0) = ∑ j : Fin J, K s j k * h j y)
    (xhat : Fin n → ℝ) (k : Fin n) :
    HasDerivAt (fun τ ↦ (Φ τ (xhat, 0)).1 k) (markovField R (Φ t (xhat, 0)).1 k +
      ∑ j : Fin J, ∫ s in (0 : ℝ)..t, h j (Φ s (xhat, 0)).1 * K (t - s) j k) t := by
  let φhat : ℝ → Fin n → ℝ := fun τ ↦ (Φ τ (xhat, 0)).1
  have hφ_cont : Continuous φhat :=
    (hΦ.contDiff.continuous.comp (continuous_id.prodMk continuous_const)).fst
  have hdiff : DifferentiableAt ℝ (fun τ ↦ φhat τ k) t := by
    simpa only [Dynamics.Semigroup.koopmanOp_apply, resCoord_apply] using
      (hΦ.hasDerivAt_koopmanOp (differentiable_resCoord k) t (xhat, 0)).differentiableAt
  have hderiv := projected_mori_zwanzig_identity hΦ (hA k) t xhat
  have hcongr : ∫ s in (0 : ℝ)..t, zwanzigP (Dynamics.Semigroup.koopmanOp Φ (t - s)
        (zwanzigP (liouvilleOp R (A k s)))) (xhat, 0) =
      ∫ s in (0 : ℝ)..t, ∑ j : Fin J, h j (φhat (t - s)) * K s j k :=
    intervalIntegral.integral_congr fun s hs ↦ by
      have hexp_s := hexp s hs k (φhat (t - s)); rw [zwanzigP_apply] at hexp_s
      simp only [zwanzigP_apply, Dynamics.Semigroup.koopmanOp_apply]
      rw [hexp_s]; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hint : ∀ j : Fin J,
      IntervalIntegrable (fun s ↦ h j (φhat (t - s)) * K s j k) volume 0 t := fun j ↦
    ContinuousOn.intervalIntegrable
      ((((hh j).comp (hφ_cont.comp (continuous_const.sub continuous_id))).continuousOn).mul
        ((continuous_apply_apply j k).comp_continuousOn hK))
  rw [hcongr, intervalIntegral.integral_finsetSum fun j _ ↦ hint j,
    sum_integral_memory_time_reversal] at hderiv
  exact hderiv ▸ hdiff.hasDerivAt
/-- **Global Mori--Zwanzig ROM exactness**: when $P \mathcal{L} A_k(s)$ expands globally in
continuous basis functions $h_j$ with continuous kernel $K$,
$t \mapsto \widehat{\Phi}_t(\widehat{x}, 0)$ solves `IsMoriZwanzigROMSolution`. -/
theorem isMoriZwanzigROMSolution_of_orthogonal_expansion
    {Φ : ℝ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ)}
    {A : Fin n → ℝ → (Fin n → ℝ) × (Fin m → ℝ) → ℝ} (hΦ : IsSmoothODEFlow R Φ)
    (hA : ∀ k, IsOrthogonalDynamicsSol R (A k) (zwanzigQ (liouvilleOp R (resCoord k))))
    (hh : ∀ j, Continuous (h j)) (hK : Continuous K)
    (hexp : ∀ s : ℝ, ∀ k : Fin n, ∀ y : Fin n → ℝ,
      zwanzigP (liouvilleOp R (A k s)) (y, 0) = ∑ j : Fin J, K s j k * h j y)
    (xhat : Fin n → ℝ) :
    IsMoriZwanzigROMSolution R h K xhat (fun t ↦ (Φ t (xhat, 0)).1) :=
  ⟨by simp [hΦ.map_zero], fun t k ↦
    hasDerivAt_resolved_flow_rom hΦ hA hh hK.continuousOn (fun s _ ↦ hexp s) xhat k⟩
/-- **Compact-interval Mori--Zwanzig ROM exactness** on $[0, T]$ under continuity of $K$ and
basis expansion of $P \mathcal{L} A_k(s)$ on $[0, T]$. -/
theorem isMoriZwanzigROMSolutionOn_of_orthogonal_expansion
    {Φ : ℝ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ)}
    {A : Fin n → ℝ → (Fin n → ℝ) × (Fin m → ℝ) → ℝ} {T : ℝ} (hΦ : IsSmoothODEFlow R Φ)
    (hA : ∀ k, IsOrthogonalDynamicsSol R (A k) (zwanzigQ (liouvilleOp R (resCoord k))))
    (hh : ∀ j, Continuous (h j)) (hK : ContinuousOn K (Set.Icc 0 T))
    (hexp : ∀ s ∈ Set.Icc 0 T, ∀ k : Fin n, ∀ y : Fin n → ℝ,
      zwanzigP (liouvilleOp R (A k s)) (y, 0) = ∑ j : Fin J, K s j k * h j y)
    (xhat : Fin n → ℝ) :
    IsMoriZwanzigROMSolutionOn R h K xhat T (fun t ↦ (Φ t (xhat, 0)).1) := by
  refine ⟨((hΦ.contDiff.continuous.comp (continuous_id.prodMk continuous_const)).fst).continuousOn,
    by simp [hΦ.map_zero], fun t ht k ↦ ?_⟩
  have hsub : Set.uIcc 0 t ⊆ Set.Icc 0 T := by
    rw [Set.uIcc_of_le ht.1]; exact Set.Icc_subset_Icc_right ht.2
  exact (hasDerivAt_resolved_flow_rom hΦ hA hh (hK.mono hsub)
    (fun s hs ↦ hexp s (hsub hs)) xhat k).hasDerivWithinAt
end ROMProperties
end ReducedOrderModel

/-! ### 3. Two-dimensional nonlinear benchmark Hermite Liouville and Koopman formulas -/
section NonlinearHermiteBenchmark
/-- Derivative $H_j'(z) = \mathrm{He}_j'(z) / \sqrt{j!}$ of `ProbabilityTheory.normHermite j`. -/
def normHermiteDeriv (j : ℕ) (z : ℝ) : ℝ :=
  aeval z (Polynomial.derivative (hermite j)) / Real.sqrt (j.factorial : ℝ)
theorem normHermiteDeriv_def (j : ℕ) (z : ℝ) : normHermiteDeriv j z =
    aeval z (Polynomial.derivative (hermite j)) / Real.sqrt (j.factorial : ℝ) := by rfl
@[simp, grind =] theorem normHermiteDeriv_zero (z : ℝ) : normHermiteDeriv 0 z = 0 := by
  simp [normHermiteDeriv_def]
@[simp, grind =] theorem normHermiteDeriv_one (z : ℝ) : normHermiteDeriv 1 z = 1 := by
  simp [normHermiteDeriv_def]
/-- Agreement between `scaledHermiteBasis` ($n = 1$) and `ProbabilityTheory.normHermite`. -/
theorem scaledHermiteBasis_one_eq_normHermite (μ σ : Fin 1 → ℝ) (α : Fin 1 → ℕ)
    (xhat : Fin 1 → ℝ) :
    scaledHermiteBasis μ σ α xhat = normHermite (α 0) ((xhat 0 - μ 0) / σ 0) := by
  rw [scaledHermiteBasis_def, Fin.prod_univ_one]
/-- Exact derivative `HasDerivAt (normHermite j) (normHermiteDeriv j z) z`. -/
theorem hasDerivAt_normHermite (j : ℕ) (z : ℝ) :
    HasDerivAt (normHermite j) (normHermiteDeriv j z) z := by
  rw [show normHermite j = fun x ↦ aeval x (hermite j) / Real.sqrt (j.factorial : ℝ) from
      funext (normHermite_def j), normHermiteDeriv_def]
  exact ((hermite j).hasDerivAt_aeval z).div_const (Real.sqrt (j.factorial : ℝ))
/-- Chain-rule derivative of $x_1 \mapsto H_j((x_1 - \mu) / \sigma)$ for $\sigma \ne 0$. -/
theorem hasDerivAt_scaled_normHermite (μ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (j : ℕ) (x₁ : ℝ) :
    HasDerivAt (fun x : ℝ ↦ normHermite j ((x - μ) / σ))
      ((1 / σ) * normHermiteDeriv j ((x₁ - μ) / σ)) x₁ := by
  simpa [normHermite_def, normHermiteDeriv_def, mul_div_assoc] using
    (hasDerivAt_aeval_scaled_hermite μ hσ j x₁).div_const (Real.sqrt (j.factorial : ℝ))
/-- Liouville action of `nlExampleField` on $h_j(x_1) = H_j((x_1 - \mu) / \sigma)$ for
$\sigma \ne 0$. -/
theorem nlExample_liouvilleOp_normHermite (μ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (j : ℕ) (x₁ x₂ : ℝ) :
    liouvilleOp nlExampleField (fun x ↦ normHermite j ((x.1 0 - μ) / σ))
        (fun _ ↦ x₁, fun _ ↦ x₂) =
      (1 / σ) * normHermiteDeriv j ((x₁ - μ) / σ) * (-x₁ ^ 2 + 8 * x₁ * x₂) := by
  let h₁ : (Fin 1 → ℝ) → ℝ := fun y ↦ normHermite j ((y 0 - μ) / σ)
  have hh₁ : DifferentiableAt ℝ h₁ (fun _ : Fin 1 ↦ x₁) :=
    (hasDerivAt_scaled_normHermite μ hσ j x₁).differentiableAt.comp (fun _ : Fin 1 ↦ x₁)
      ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).differentiableAt)
  change liouvilleOp nlExampleField (fun x ↦ h₁ x.1) (fun _ ↦ x₁, fun _ ↦ x₂) = _
  rw [liouvilleOp_comp_fst nlExampleField hh₁, Fin.sum_univ_one]
  have hupd : (fun s : ℝ ↦ h₁ (Function.update (fun _ : Fin 1 ↦ x₁) 0 s)) =
      fun s ↦ normHermite j ((s - μ) / σ) := by ext s; simp [h₁]
  rw [hupd, (hasDerivAt_scaled_normHermite μ hσ j x₁).deriv, nlExampleField_fst_apply]; ring
/-- Koopman evolution of $\mathcal{L}(x \mapsto H_j((x_1 - \mu) / \sigma))$ along any flow $\Phi$
of `nlExampleField` for $\sigma \ne 0$. -/
theorem nlExample_koopmanOp_liouvilleOp_normHermite
    (Φ : ℝ → (Fin 1 → ℝ) × (Fin 1 → ℝ) → (Fin 1 → ℝ) × (Fin 1 → ℝ))
    (μ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (j : ℕ) (t x₁ x₂ : ℝ) :
    let y := Φ t (fun _ ↦ x₁, fun _ ↦ x₂)
    Dynamics.Semigroup.koopmanOp Φ t
        (liouvilleOp nlExampleField (fun x ↦ normHermite j ((x.1 0 - μ) / σ)))
        (fun _ ↦ x₁, fun _ ↦ x₂) =
      (1 / σ) * normHermiteDeriv j ((y.1 0 - μ) / σ) * (-(y.1 0) ^ 2 + 8 * y.1 0 * y.2 0) := by
  intro y; have hy : y = (fun _ ↦ y.1 0, fun _ ↦ y.2 0) := by ext i <;> rw [Subsingleton.elim i 0]
  rw [Dynamics.Semigroup.koopmanOp_apply]; change liouvilleOp nlExampleField _ y = _
  conv_lhs => rw [hy]; exact nlExample_liouvilleOp_normHermite μ hσ j (y.1 0) (y.2 0)
/-- Evaluation of `nlExample_liouvilleOp_normHermite` at the quadrature initial state
$(\mu + \sigma z, 0)$ for $\sigma \ne 0$. -/
theorem nlExample_liouvilleOp_normHermite_quadratureInit (μ : ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (j : ℕ) (z : ℝ) :
    liouvilleOp nlExampleField (fun x ↦ normHermite j ((x.1 0 - μ) / σ))
        (fun _ ↦ μ + σ * z, fun _ ↦ 0) =
      -(1 / σ) * normHermiteDeriv j z * (μ + σ * z) ^ 2 := by
  rw [nlExample_liouvilleOp_normHermite μ hσ, add_sub_cancel_left, mul_div_cancel_left₀ z hσ]; ring
end NonlinearHermiteBenchmark

/-! ### 4. Non-vacuous damped coupled oscillator benchmark -/
section DampedOscillatorBenchmark
/-- Linear damped coupled oscillator vector field
$R_{\beta, \kappa}(x_1, x_2) = (-\beta x_1 + \kappa x_2,\, -\kappa x_1 - \beta x_2)$. -/
def dampedOscillatorField (β κ : ℝ) (x : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    (Fin 1 → ℝ) × (Fin 1 → ℝ) :=
  (fun _ ↦ -β * x.1 0 + κ * x.2 0, fun _ ↦ -κ * x.1 0 - β * x.2 0)
theorem dampedOscillatorField_def (β κ : ℝ) : dampedOscillatorField β κ =
    fun x : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦
      (fun _ ↦ -β * x.1 0 + κ * x.2 0, fun _ ↦ -κ * x.1 0 - β * x.2 0) := by rfl
@[simp, grind =] theorem dampedOscillatorField_fst_apply (β κ : ℝ)
    (x : (Fin 1 → ℝ) × (Fin 1 → ℝ)) (i : Fin 1) :
    (dampedOscillatorField β κ x).1 i = -β * x.1 0 + κ * x.2 0 := by rfl
@[simp, grind =] theorem dampedOscillatorField_snd_apply (β κ : ℝ)
    (x : (Fin 1 → ℝ) × (Fin 1 → ℝ)) (j : Fin 1) :
    (dampedOscillatorField β κ x).2 j = -κ * x.1 0 - β * x.2 0 := by rfl
/-- Pure Markovian drift $\widecheck{R}_1(x_1) = -\beta x_1$ of `dampedOscillatorField`. -/
theorem markovField_dampedOscillatorField (β κ : ℝ) (xhat : Fin 1 → ℝ) :
    markovField (dampedOscillatorField β κ) xhat 0 = -β * xhat 0 := by simp
/-- Global smooth flow $\Phi_t(x_1, x_2)$ of `dampedOscillatorField`. -/
def dampedOscillatorFlow (β κ t : ℝ) (x : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    (Fin 1 → ℝ) × (Fin 1 → ℝ) :=
  (fun _ ↦ Real.exp (-β * t) * (x.1 0 * Real.cos (κ * t) + x.2 0 * Real.sin (κ * t)),
   fun _ ↦ Real.exp (-β * t) * (-x.1 0 * Real.sin (κ * t) + x.2 0 * Real.cos (κ * t)))
theorem dampedOscillatorFlow_def (β κ t : ℝ) (x : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    dampedOscillatorFlow β κ t x =
      (fun _ ↦ Real.exp (-β * t) * (x.1 0 * Real.cos (κ * t) + x.2 0 * Real.sin (κ * t)),
       fun _ ↦ Real.exp (-β * t) * (-x.1 0 * Real.sin (κ * t) + x.2 0 * Real.cos (κ * t))) := by rfl
@[simp, grind =] theorem dampedOscillatorFlow_fst_apply (β κ t : ℝ)
    (x : (Fin 1 → ℝ) × (Fin 1 → ℝ)) (i : Fin 1) : (dampedOscillatorFlow β κ t x).1 i =
    Real.exp (-β * t) * (x.1 0 * Real.cos (κ * t) + x.2 0 * Real.sin (κ * t)) := by rfl
@[simp, grind =] theorem dampedOscillatorFlow_snd_apply (β κ t : ℝ)
    (x : (Fin 1 → ℝ) × (Fin 1 → ℝ)) (j : Fin 1) : (dampedOscillatorFlow β κ t x).2 j =
    Real.exp (-β * t) * (-x.1 0 * Real.sin (κ * t) + x.2 0 * Real.cos (κ * t)) := by rfl
/-- Exact orthogonal dynamics PDE solution $A_1(t, x_1, x_2) = \kappa e^{-\beta t} x_2$. -/
def dampedOscillatorOrthSol (β κ t : ℝ) (x : (Fin 1 → ℝ) × (Fin 1 → ℝ)) : ℝ :=
  κ * Real.exp (-β * t) * x.2 0
theorem dampedOscillatorOrthSol_def (β κ t : ℝ) (x : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    dampedOscillatorOrthSol β κ t x = κ * Real.exp (-β * t) * x.2 0 := by rfl
@[simp, grind =] theorem dampedOscillatorOrthSol_apply (β κ t : ℝ)
    (x : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    dampedOscillatorOrthSol β κ t x = κ * Real.exp (-β * t) * x.2 0 := by rfl

private def sndZeroCLM : (Fin 1 → ℝ) × (Fin 1 → ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (0 : Fin 1)).comp (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (Fin 1 → ℝ))
/-- Uncurried $C^\infty$ regularity of `dampedOscillatorFlow`. -/
theorem contDiff_dampedOscillatorFlow (β κ : ℝ) :
    ContDiff ℝ ⊤ (Function.uncurry (dampedOscillatorFlow β κ)) := by
  unfold dampedOscillatorFlow Function.uncurry; fun_prop
/-- `dampedOscillatorFlow β κ` is a global smooth ODE flow of `dampedOscillatorField β κ`. -/
theorem dampedOscillatorFlow_isSmoothODEFlow (β κ : ℝ) :
    IsSmoothODEFlow (dampedOscillatorField β κ) (dampedOscillatorFlow β κ) := by
  rw [isSmoothODEFlow_iff]
  refine ⟨fun x ↦ ?_, fun s t x ↦ ?_, (contDiff_dampedOscillatorFlow β κ).of_le le_top,
    fun t x ↦ ?_⟩
  · ext i <;> · rw [Subsingleton.elim i 0]; simp
  · ext i <;>
    · simp only [dampedOscillatorFlow_fst_apply, dampedOscillatorFlow_snd_apply]
      rw [show -β * (s + t) = -β * s + -β * t by ring,
        show κ * (s + t) = κ * s + κ * t by ring, Real.exp_add, Real.cos_add, Real.sin_add]; ring
  · have hb : HasDerivAt (fun τ : ℝ ↦ -β * τ) (-β) t := by
      simpa [mul_one] using (hasDerivAt_id' t).const_mul (-β)
    have hk : HasDerivAt (fun τ : ℝ ↦ κ * τ) κ t := by
      simpa [mul_one] using (hasDerivAt_id' t).const_mul κ
    have hd₁ : ∀ i : Fin 1, HasDerivAt (fun τ ↦ (dampedOscillatorFlow β κ τ x).1 i)
        ((dampedOscillatorField β κ (dampedOscillatorFlow β κ t x)).1 i) t := fun _ ↦
      (hb.exp.mul ((hk.cos.const_mul (x.1 0)).add (hk.sin.const_mul (x.2 0)))).congr_deriv
        (by simp only [dampedOscillatorField_fst_apply, dampedOscillatorFlow_fst_apply,
              dampedOscillatorFlow_snd_apply, Pi.add_apply]; ring)
    have hd₂ : ∀ j : Fin 1, HasDerivAt (fun τ ↦ (dampedOscillatorFlow β κ τ x).2 j)
        ((dampedOscillatorField β κ (dampedOscillatorFlow β κ t x)).2 j) t := fun _ ↦
      (hb.exp.mul ((hk.sin.const_mul (-x.1 0)).add (hk.cos.const_mul (x.2 0)))).congr_deriv
        (by simp only [dampedOscillatorField_snd_apply, dampedOscillatorFlow_fst_apply,
              dampedOscillatorFlow_snd_apply, Pi.add_apply]; ring)
    exact HasDerivAt.prodMk (hasDerivAt_pi.mpr hd₁) (hasDerivAt_pi.mpr hd₂)
/-- Uncurried $C^\infty$ regularity of `dampedOscillatorOrthSol`. -/
theorem contDiff_dampedOscillatorOrthSol (β κ : ℝ) :
    ContDiff ℝ ⊤ (Function.uncurry (dampedOscillatorOrthSol β κ)) := by
  unfold dampedOscillatorOrthSol Function.uncurry; fun_prop
private lemma liouvilleOp_dampedOscillator_snd_zero (β κ : ℝ) (x : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    liouvilleOp (dampedOscillatorField β κ) (fun y ↦ y.2 0) x = -κ * x.1 0 - β * x.2 0 := by
  rw [liouvilleOp_apply,
    show fderiv ℝ (fun y : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ y.2 0) x = sndZeroCLM from
      sndZeroCLM.hasFDerivAt.fderiv]; rfl
private lemma liouvilleOp_dampedOscillatorOrthSol (β κ t : ℝ) (x : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    liouvilleOp (dampedOscillatorField β κ) (dampedOscillatorOrthSol β κ t) x =
      κ * Real.exp (-β * t) * (-κ * x.1 0 - β * x.2 0) := by
  have hsnd : DifferentiableAt ℝ (fun y : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ y.2 0) x :=
    sndZeroCLM.differentiable x
  rw [show dampedOscillatorOrthSol β κ t = fun y ↦ (κ * Real.exp (-β * t)) * y.2 0 from rfl,
    liouvilleOp_const_mul (dampedOscillatorField β κ) (κ * Real.exp (-β * t)) hsnd,
    liouvilleOp_dampedOscillator_snd_zero]
/-- `dampedOscillatorOrthSol β κ` solves `IsOrthogonalDynamicsSol` with initial data
$Q \mathcal{L} x_1$. -/
theorem dampedOscillatorOrthSol_isOrthogonalDynamicsSol (β κ : ℝ) :
    IsOrthogonalDynamicsSol (dampedOscillatorField β κ) (dampedOscillatorOrthSol β κ)
      (zwanzigQ (liouvilleOp (dampedOscillatorField β κ) (resCoord 0))) := by
  rw [isOrthogonalDynamicsSol_iff]
  refine ⟨(contDiff_dampedOscillatorOrthSol β κ).of_le le_top, fun x ↦ ?_, fun t x ↦ ?_⟩
  · rw [dampedOscillatorOrthSol_apply, zwanzigQ_liouvilleOp_resCoord]; simp
  · rw [zwanzigQ_apply, liouvilleOp_dampedOscillatorOrthSol, liouvilleOp_dampedOscillatorOrthSol]
    simp only [Pi.zero_apply, mul_zero, sub_zero]
    have hlin : HasDerivAt (fun τ : ℝ ↦ -β * τ) (-β) t := by
      simpa [mul_one] using (hasDerivAt_id' t).const_mul (-β)
    exact ((hlin.exp.const_mul κ).mul_const (x.2 0)).congr_deriv (by ring)
/-- Two-element rescaled linear Hermite basis $\{1, \widehat{x}_1 / \sigma\}$ for the damped
oscillator benchmark. -/
def dampedOscillatorBasis (σ : ℝ) (j : Fin 2) : (Fin 1 → ℝ) → ℝ :=
  scaledHermiteBasis 0 (fun _ ↦ σ) (fun _ ↦ j.1)
theorem dampedOscillatorBasis_def (σ : ℝ) (j : Fin 2) :
    dampedOscillatorBasis σ j = scaledHermiteBasis 0 (fun _ ↦ σ) (fun _ ↦ j.1) := by rfl
@[simp, grind =] theorem dampedOscillatorBasis_zero (σ : ℝ) (xhat : Fin 1 → ℝ) :
    dampedOscillatorBasis σ 0 xhat = 1 := by
  rw [dampedOscillatorBasis_def, show (fun _ : Fin 1 ↦ (0 : Fin 2).1) = 0 from rfl,
    scaledHermiteBasis_zero]
theorem dampedOscillatorBasis_one {σ : ℝ} (hσ : σ ≠ 0) (xhat : Fin 1 → ℝ) :
    σ * dampedOscillatorBasis σ 1 xhat = xhat 0 := by
  simp only [dampedOscillatorBasis_def, scaledHermiteBasis_one_eq_normHermite, Fin.val_one,
    normHermite_one, Pi.zero_apply, sub_zero]
  exact mul_div_cancel₀ _ hσ
/-- Closed-form memory-kernel matrix $K(t) = (0,\, -\kappa^2 \sigma e^{-\beta t})^\top$ for
`dampedOscillatorField`. -/
def dampedOscillatorKernel (β κ σ t : ℝ) : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun j _ ↦ if j = 0 then 0 else -κ ^ 2 * σ * Real.exp (-β * t)
theorem dampedOscillatorKernel_def (β κ σ t : ℝ) : dampedOscillatorKernel β κ σ t =
    Matrix.of fun j _ ↦ if j = 0 then 0 else -κ ^ 2 * σ * Real.exp (-β * t) := by rfl
@[simp, grind =] theorem dampedOscillatorKernel_zero_zero (β κ σ t : ℝ) :
    dampedOscillatorKernel β κ σ t 0 0 = 0 := by rfl
@[simp, grind =] theorem dampedOscillatorKernel_one_zero (β κ σ t : ℝ) :
    dampedOscillatorKernel β κ σ t 1 0 = -κ ^ 2 * σ * Real.exp (-β * t) := by rfl
private lemma continuous_dampedOscillatorKernel (β κ σ : ℝ) :
    Continuous (dampedOscillatorKernel β κ σ) := by
  refine continuous_id.matrixOf.comp (continuous_pi fun i ↦ continuous_pi fun _ ↦ ?_)
  fin_cases i
  · exact continuous_const
  · exact continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
/-- Non-vanishing of `dampedOscillatorKernel β κ σ t 1 0` whenever $\kappa \ne 0$ and $\sigma > 0$.
-/
theorem dampedOscillatorKernel_one_zero_ne_zero (β : ℝ) {κ σ : ℝ} (hκ : κ ≠ 0) (hσ : 0 < σ)
    (t : ℝ) : dampedOscillatorKernel β κ σ t 1 0 ≠ 0 := by
  rw [dampedOscillatorKernel_one_zero]
  linarith [mul_pos (mul_pos (sq_pos_of_ne_zero hκ) hσ) (Real.exp_pos (-β * t))]
/-- Exact finite-subspace expansion of $P \mathcal{L} A_1(s)$ in `dampedOscillatorBasis σ`. -/
theorem dampedOscillator_orthogonal_expansion (β κ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (s : ℝ) (xhat : Fin 1 → ℝ) :
    zwanzigP (liouvilleOp (dampedOscillatorField β κ) (dampedOscillatorOrthSol β κ s)) (xhat, 0) =
      ∑ j : Fin 2, dampedOscillatorKernel β κ σ s j 0 * dampedOscillatorBasis σ j xhat := by
  rw [zwanzigP_apply, liouvilleOp_dampedOscillatorOrthSol, Fin.sum_univ_two]
  simp only [Pi.zero_apply, mul_zero, sub_zero, dampedOscillatorKernel_zero_zero,
    dampedOscillatorKernel_one_zero, dampedOscillatorBasis_zero, zero_mul, zero_add]
  rw [show -κ ^ 2 * σ * Real.exp (-β * s) * dampedOscillatorBasis σ 1 xhat =
      -κ ^ 2 * Real.exp (-β * s) * (σ * dampedOscillatorBasis σ 1 xhat) by ring,
    dampedOscillatorBasis_one hσ.ne']; ring
/-- **Non-vacuous closed-loop Volterra witness**: for $\sigma > 0$, `dampedOscillatorKernel β κ σ`
solves `IsMemoryKernelSolutionOn` on $[0, T]$. -/
theorem dampedOscillator_isMemoryKernelSolutionOn (β κ : ℝ) {σ : ℝ} (hσ : 0 < σ) (T : ℝ) :
    IsMemoryKernelSolutionOn
      (mzFlowMemoryForcing (dampedOscillatorField β κ) (dampedOscillatorFlow β κ)
        0 (fun _ ↦ σ) (dampedOscillatorBasis σ))
      (mzFlowMemoryMatrix (dampedOscillatorField β κ) (dampedOscillatorFlow β κ)
        0 (fun _ ↦ σ) (dampedOscillatorBasis σ))
      (dampedOscillatorKernel β κ σ) T := by
  let α : Fin 2 → Fin 1 → ℕ := fun j _ ↦ j.1
  have hα : Function.Injective α := fun i j hij ↦ Fin.ext (congrFun hij 0)
  have hint_coord : ∀ l : Fin 2, Integrable (fun xhat : Fin 1 → ℝ ↦
      scaledHermiteBasis 0 (fun _ ↦ σ) (α l) xhat * xhat 0)
      (mzResolvedMeasure 0 (fun _ ↦ σ)) := fun l ↦ by
    have hmul : (fun xhat : Fin 1 → ℝ ↦ scaledHermiteBasis 0 (fun _ ↦ σ) (α l) xhat * xhat 0) =
        fun xhat ↦ σ * (scaledHermiteBasis 0 (fun _ ↦ σ) (α l) xhat *
          scaledHermiteBasis 0 (fun _ ↦ σ) (α 1) xhat) := by
      ext xhat; change _ = σ * (_ * dampedOscillatorBasis σ 1 xhat)
      rw [mul_left_comm, dampedOscillatorBasis_one hσ.ne']
    rw [hmul]; exact ((memLp_scaledHermiteBasis 0 (fun _ ↦ σ) (α l)).integrable_mul
      (memLp_scaledHermiteBasis 0 (fun _ ↦ σ) (α 1))).const_mul σ
  let G (l j : Fin 2) := Function.uncurry fun τ (xhat : Fin 1 → ℝ) ↦
    scaledHermiteBasis 0 (fun _ ↦ σ) (α l) xhat * Dynamics.Semigroup.koopmanOp
      (dampedOscillatorFlow β κ) τ (liouvilleOp (dampedOscillatorField β κ)
        (fun x ↦ scaledHermiteBasis 0 (fun _ ↦ σ) (α j) x.1)) (xhat, 0)
  have hint_G : ∀ l j : Fin 2,
      Integrable (G l j) ((volume.restrict (Set.Icc 0 T)).prod (mzResolvedMeasure 0 (fun _ ↦ σ))) :=
    fun l j ↦ by
      fin_cases j
      · have hconst : (fun x : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦
            scaledHermiteBasis 0 (fun _ ↦ σ) (α 0) x.1) = fun _ ↦ 1 :=
          funext fun x ↦ dampedOscillatorBasis_zero σ x.1
        rw [show G l ⟨0, by omega⟩ = 0 by ext ⟨_, _⟩; simp [G, hconst]]
        exact integrable_zero _ _ _
      · have hlin : (fun x : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦
            scaledHermiteBasis 0 (fun _ ↦ σ) (α 1) x.1) = fun x ↦ (1 / σ) * resCoord 0 x := by
          ext x; change dampedOscillatorBasis σ 1 x.1 = _
          rw [resCoord_apply, ← dampedOscillatorBasis_one hσ.ne' x.1, one_div,
            inv_mul_cancel_left₀ hσ.ne']
        let c : ℝ → ℝ := fun τ ↦
          (1 / σ) * Real.exp (-β * τ) * (-β * Real.cos (κ * τ) - κ * Real.sin (κ * τ))
        have hc : Continuous c := by unfold c; fun_prop
        have hrew : G l ⟨1, by omega⟩ = fun p : ℝ × (Fin 1 → ℝ) ↦
            c p.1 * (scaledHermiteBasis 0 (fun _ ↦ σ) (α l) p.2 * p.2 0) := by
          ext ⟨τ, xhat⟩; change G l 1 (τ, xhat) = _; dsimp only [G, Function.uncurry, c]
          rw [Dynamics.Semigroup.koopmanOp_apply, hlin,
            liouvilleOp_const_mul (dampedOscillatorField β κ) (1 / σ) (differentiable_resCoord 0 _),
            liouvilleOp_resCoord]
          simp only [dampedOscillatorField_fst_apply, dampedOscillatorFlow_fst_apply,
            dampedOscillatorFlow_snd_apply, Pi.zero_apply]; ring
        rw [hrew]; exact Integrable.smul_prod (R := ℝ) hc.continuousOn.integrableOn_Icc
          (hint_coord l)
  refine isMemoryKernelSolutionOn_scaledHermiteBasis (fun _ ↦ hσ) hα
    (dampedOscillatorFlow_isSmoothODEFlow β κ) ((contDiff_dampedOscillatorFlow β κ).of_le le_top)
    (fun k ↦ by
      rw [Subsingleton.elim k 0]; exact dampedOscillatorOrthSol_isOrthogonalDynamicsSol β κ)
    (fun _ ↦ (contDiff_dampedOscillatorOrthSol β κ).of_le le_top)
    (continuous_dampedOscillatorKernel β κ σ).continuousOn
    (fun s _ k xhat ↦ by
      rw [Subsingleton.elim k 0]; exact dampedOscillator_orthogonal_expansion β κ hσ s xhat)
    (fun t _ l k ↦ ?_) hint_G
  rw [Subsingleton.elim k 0]
  have hA0 : zwanzigQ (liouvilleOp (dampedOscillatorField β κ) (resCoord 0)) =
      fun y ↦ κ * y.2 0 := by ext y; rw [zwanzigQ_liouvilleOp_resCoord]; simp
  have hrew : (fun xhat : Fin 1 → ℝ ↦ scaledHermiteBasis 0 (fun _ ↦ σ) (α l) xhat *
      Dynamics.Semigroup.koopmanOp (dampedOscillatorFlow β κ) t
        (liouvilleOp (dampedOscillatorField β κ)
          (zwanzigQ (liouvilleOp (dampedOscillatorField β κ) (resCoord 0)))) (xhat, 0)) =
      fun xhat ↦ (κ * Real.exp (-β * t) * (-κ * Real.cos (κ * t) + β * Real.sin (κ * t))) *
        (scaledHermiteBasis 0 (fun _ ↦ σ) (α l) xhat * xhat 0) := by
    ext xhat
    have hsnd : DifferentiableAt ℝ (fun y : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ y.2 0)
        (dampedOscillatorFlow β κ t (xhat, 0)) := sndZeroCLM.differentiable _
    rw [Dynamics.Semigroup.koopmanOp_apply, hA0,
      liouvilleOp_const_mul (dampedOscillatorField β κ) κ hsnd,
      liouvilleOp_dampedOscillator_snd_zero]
    simp only [dampedOscillatorFlow_fst_apply, dampedOscillatorFlow_snd_apply, Pi.zero_apply]; ring
  rw [hrew]; exact (hint_coord l).const_mul _
/-- **Non-vacuous global ROM solution witness** for `dampedOscillatorField` ($\sigma > 0$). -/
theorem dampedOscillator_isMoriZwanzigROMSolution (β κ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (xhat : Fin 1 → ℝ) :
    IsMoriZwanzigROMSolution (dampedOscillatorField β κ) (dampedOscillatorBasis σ)
      (dampedOscillatorKernel β κ σ) xhat (fun t ↦ (dampedOscillatorFlow β κ t (xhat, 0)).1) :=
  isMoriZwanzigROMSolution_of_orthogonal_expansion
    (A := fun _ ↦ dampedOscillatorOrthSol β κ) (dampedOscillatorFlow_isSmoothODEFlow β κ)
    (fun k ↦ by
      rw [Subsingleton.elim k 0]; exact dampedOscillatorOrthSol_isOrthogonalDynamicsSol β κ)
    (fun j ↦ (contDiff_scaledHermiteBasis 0 (fun _ ↦ σ) (fun _ ↦ j.1)).continuous)
    (continuous_dampedOscillatorKernel β κ σ)
    (fun s k y ↦ by
      rw [Subsingleton.elim k 0]; exact dampedOscillator_orthogonal_expansion β κ hσ s y)
    xhat
end DampedOscillatorBenchmark

/-! ### 5. Split $2M$-mode coordinate equivalence, coupled ROMs, and Liouville chain rules -/
section SplitModeChainRule
section SplitIndices
variable (M : ℕ)
/-- First-half index `splitPhiIdx M k : Fin (2 * M)` (value `k.1`) for real-part modes $\phi_k$. -/
def splitPhiIdx (k : Fin M) : Fin (2 * M) := ⟨k.1, by omega⟩
theorem splitPhiIdx_def (k : Fin M) : splitPhiIdx M k = ⟨k.1, by omega⟩ := by rfl
@[simp, grind =] theorem val_splitPhiIdx (k : Fin M) : (splitPhiIdx M k).1 = k.1 := by rfl
/-- Injectivity of `splitPhiIdx M`. -/
theorem injective_splitPhiIdx : Function.Injective (splitPhiIdx M) := by
  intro _ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
@[simp, grind =] theorem splitPhiIdx_inj {k k' : Fin M} :
    splitPhiIdx M k = splitPhiIdx M k' ↔ k = k' := (injective_splitPhiIdx M).eq_iff
/-- Second-half index `splitPsiIdx M l : Fin (2 * M)` (value `M + l.1`) for imaginary-part modes
$\psi_l$. -/
def splitPsiIdx (l : Fin M) : Fin (2 * M) := ⟨M + l.1, by omega⟩
theorem splitPsiIdx_def (l : Fin M) : splitPsiIdx M l = ⟨M + l.1, by omega⟩ := by rfl
@[simp, grind =] theorem val_splitPsiIdx (l : Fin M) : (splitPsiIdx M l).1 = M + l.1 := by rfl
/-- Injectivity of `splitPsiIdx M`. -/
theorem injective_splitPsiIdx : Function.Injective (splitPsiIdx M) := by
  intro _ _ h; have hv := congrArg Fin.val h; simp only [val_splitPsiIdx] at hv
  exact Fin.ext (by omega)
@[simp, grind =] theorem splitPsiIdx_inj {l l' : Fin M} :
    splitPsiIdx M l = splitPsiIdx M l' ↔ l = l' := (injective_splitPsiIdx M).eq_iff
/-- Disjointness of `splitPhiIdx M` and `splitPsiIdx M`. -/
@[simp] theorem splitPhiIdx_ne_splitPsiIdx (k l : Fin M) :
    splitPhiIdx M k ≠ splitPsiIdx M l := by
  intro h; have hv := congrArg Fin.val h; simp only [val_splitPhiIdx, val_splitPsiIdx] at hv; omega
@[simp] theorem splitPsiIdx_ne_splitPhiIdx (l k : Fin M) :
    splitPsiIdx M l ≠ splitPhiIdx M k := (splitPhiIdx_ne_splitPsiIdx M k l).symm
/-- Partition of a sum over `Fin (2 * M)` into sums over `splitPhiIdx M` and `splitPsiIdx M`. -/
theorem sum_fin_two_mul_eq_add {α : Type*} [AddCommMonoid α] (f : Fin (2 * M) → α) :
    (∑ i : Fin (2 * M), f i) =
      (∑ k : Fin M, f (splitPhiIdx M k)) + ∑ l : Fin M, f (splitPsiIdx M l) := by
  let s₁ : Finset (Fin (2 * M)) := Finset.univ.image (splitPhiIdx M)
  let s₂ : Finset (Fin (2 * M)) := Finset.univ.image (splitPsiIdx M)
  have hdisj : Disjoint s₁ s₂ := Finset.disjoint_left.mpr fun _ hi₁ hi₂ ↦ by
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hi₁; obtain ⟨l, -, hkl⟩ := Finset.mem_image.mp hi₂
    exact splitPhiIdx_ne_splitPsiIdx M k l hkl.symm
  have huniv : (Finset.univ : Finset (Fin (2 * M))) = s₁ ∪ s₂ := by
    ext i; simp only [Finset.mem_univ, Finset.mem_union, s₁, s₂, Finset.mem_image, true_iff]
    by_cases hi : i.1 < M
    · exact Or.inl ⟨⟨i.1, hi⟩, trivial, Fin.ext rfl⟩
    · exact Or.inr ⟨⟨i.1 - M, by omega⟩, trivial, Fin.ext (by simp [splitPsiIdx]; omega)⟩
  rw [huniv, Finset.sum_union hdisj,
    Finset.sum_image fun _ _ _ _ h ↦ injective_splitPhiIdx M h,
    Finset.sum_image fun _ _ _ _ h ↦ injective_splitPsiIdx M h]
/-- Continuous $\mathbb{R}$-linear equivalence between $(\mathrm{Fin}\,M \to \mathbb{R}) \times
(\mathrm{Fin}\,M \to \mathbb{R})$ and $\mathrm{Fin}\,(2M) \to \mathbb{R}$. -/
def splitModeEquiv : ((Fin M → ℝ) × (Fin M → ℝ)) ≃L[ℝ] (Fin (2 * M) → ℝ) where
  toFun p i := if h : i.1 < M then p.1 ⟨i.1, h⟩ else p.2 ⟨i.1 - M, by omega⟩
  map_add' p q := by ext i; by_cases h : i.1 < M <;> simp [h]
  map_smul' c p := by ext i; by_cases h : i.1 < M <;> simp [h]
  invFun z := (fun k ↦ z (splitPhiIdx M k), fun l ↦ z (splitPsiIdx M l))
  left_inv p := by
    ext k
    · simp only [val_splitPhiIdx, k.2, ↓reduceDIte]
    · have hlt : ¬ M + k.1 < M := by omega
      simp only [val_splitPsiIdx, hlt, ↓reduceDIte, Nat.add_sub_cancel_left]
  right_inv z := by
    ext i; by_cases h : i.1 < M
    · simp only [h, ↓reduceDIte]; rfl
    · simp only [h, ↓reduceDIte]; exact congrArg z (Fin.ext (by simp only [val_splitPsiIdx]; omega))
  continuous_toFun := continuous_pi fun i ↦ by
    by_cases h : i.1 < M <;> simp only [h, ↓reduceDIte] <;> fun_prop
  continuous_invFun := by fun_prop
theorem splitModeEquiv_def (p : (Fin M → ℝ) × (Fin M → ℝ)) (i : Fin (2 * M)) :
    splitModeEquiv M p i = if h : i.1 < M then p.1 ⟨i.1, h⟩ else p.2 ⟨i.1 - M, by omega⟩ := by rfl
@[simp, grind =] theorem splitModeEquiv_apply_phiIdx (p : (Fin M → ℝ) × (Fin M → ℝ)) (k : Fin M) :
    splitModeEquiv M p (splitPhiIdx M k) = p.1 k := by
  rw [splitModeEquiv_def]; simp only [val_splitPhiIdx, k.2, ↓reduceDIte]
@[simp, grind =] theorem splitModeEquiv_apply_psiIdx (p : (Fin M → ℝ) × (Fin M → ℝ)) (l : Fin M) :
    splitModeEquiv M p (splitPsiIdx M l) = p.2 l := by
  rw [splitModeEquiv_def]; have hlt : ¬ M + l.1 < M := by omega
  simp only [val_splitPsiIdx, hlt, ↓reduceDIte, Nat.add_sub_cancel_left]
@[simp, grind =] theorem splitModeEquiv_symm_fst (z : Fin (2 * M) → ℝ) :
    ((splitModeEquiv M).symm z).1 = fun k ↦ z (splitPhiIdx M k) := by rfl
@[simp, grind =] theorem splitModeEquiv_symm_snd (z : Fin (2 * M) → ℝ) :
    ((splitModeEquiv M).symm z).2 = fun l ↦ z (splitPsiIdx M l) := by rfl
theorem splitModeEquiv_symm_apply (z : Fin (2 * M) → ℝ) :
    (splitModeEquiv M).symm z =
      (fun k ↦ z (splitPhiIdx M k), fun l ↦ z (splitPsiIdx M l)) := by rfl
end SplitIndices

section SplitROMSandLiouville
variable {J M m : ℕ} (R : (Fin (2 * M) → ℝ) × (Fin m → ℝ) → (Fin (2 * M) → ℝ) × (Fin m → ℝ))
private lemma forall_fin_two_mul_iff {P : Fin (2 * M) → Prop} :
    (∀ i : Fin (2 * M), P i) ↔
      (∀ k : Fin M, P (splitPhiIdx M k)) ∧ (∀ l : Fin M, P (splitPsiIdx M l)) :=
  ⟨fun h ↦ ⟨fun k ↦ h _, fun l ↦ h _⟩, fun ⟨h₁, h₂⟩ i ↦ by
    by_cases hi : i.1 < M
    · exact Fin.ext (rfl : i.1 = (splitPhiIdx M ⟨i.1, hi⟩).1) ▸ h₁ ⟨i.1, hi⟩
    · exact Fin.ext (by simp only [val_splitPsiIdx]; omega :
        i.1 = (splitPsiIdx M ⟨i.1 - M, by omega⟩).1) ▸ h₂ ⟨i.1 - M, by omega⟩⟩
/-- **Coupled $(\phi, \psi)$ Mori--Zwanzig ROM equivalence on $\mathbb{R}$**. -/
theorem isMoriZwanzigROMSolution_splitMode_iff
    (H : Fin J → ((Fin M → ℝ) × (Fin M → ℝ)) → ℝ) (K : ℝ → Matrix (Fin J) (Fin (2 * M)) ℝ)
    (xhat₀ yhat₀ : Fin M → ℝ) (φhat ψhat : ℝ → Fin M → ℝ) :
    IsMoriZwanzigROMSolution R (fun j z ↦ H j ((splitModeEquiv M).symm z)) K
        (splitModeEquiv M (xhat₀, yhat₀)) (fun t ↦ splitModeEquiv M (φhat t, ψhat t)) ↔
      (φhat 0 = xhat₀ ∧ ψhat 0 = yhat₀) ∧
        (∀ t : ℝ, ∀ k : Fin M, HasDerivAt (fun τ ↦ φhat τ k)
          (markovField R (splitModeEquiv M (φhat t, ψhat t)) (splitPhiIdx M k) +
            ∑ j : Fin J, ∫ s in (0 : ℝ)..t, K (t - s) j (splitPhiIdx M k) *
              H j (φhat s, ψhat s)) t) ∧
        (∀ t : ℝ, ∀ l : Fin M, HasDerivAt (fun τ ↦ ψhat τ l)
          (markovField R (splitModeEquiv M (φhat t, ψhat t)) (splitPsiIdx M l) +
            ∑ j : Fin J, ∫ s in (0 : ℝ)..t, K (t - s) j (splitPsiIdx M l) *
              H j (φhat s, ψhat s)) t) := by
  rw [isMoriZwanzigROMSolution_iff, (splitModeEquiv M).injective.eq_iff, Prod.mk.injEq]
  refine and_congr_right fun _ ↦ ?_
  simp only [forall_fin_two_mul_iff, forall_and, splitModeEquiv_apply_phiIdx,
    splitModeEquiv_apply_psiIdx, ContinuousLinearEquiv.symm_apply_apply, mul_comm (H _ _)]
/-- **Coupled $(\phi, \psi)$ Mori--Zwanzig ROM equivalence on $[0, T]$**. -/
theorem isMoriZwanzigROMSolutionOn_splitMode_iff
    (H : Fin J → ((Fin M → ℝ) × (Fin M → ℝ)) → ℝ) (K : ℝ → Matrix (Fin J) (Fin (2 * M)) ℝ)
    (xhat₀ yhat₀ : Fin M → ℝ) (T : ℝ) (φhat ψhat : ℝ → Fin M → ℝ) :
    IsMoriZwanzigROMSolutionOn R (fun j z ↦ H j ((splitModeEquiv M).symm z)) K
        (splitModeEquiv M (xhat₀, yhat₀)) T (fun t ↦ splitModeEquiv M (φhat t, ψhat t)) ↔
      (ContinuousOn φhat (Set.Icc 0 T) ∧ ContinuousOn ψhat (Set.Icc 0 T)) ∧
        (φhat 0 = xhat₀ ∧ ψhat 0 = yhat₀) ∧
        (∀ t ∈ Set.Icc 0 T, ∀ k : Fin M, HasDerivWithinAt (fun τ ↦ φhat τ k)
          (markovField R (splitModeEquiv M (φhat t, ψhat t)) (splitPhiIdx M k) +
            ∑ j : Fin J, ∫ s in (0 : ℝ)..t, K (t - s) j (splitPhiIdx M k) *
              H j (φhat s, ψhat s)) (Set.Icc 0 T) t) ∧
        (∀ t ∈ Set.Icc 0 T, ∀ l : Fin M, HasDerivWithinAt (fun τ ↦ ψhat τ l)
          (markovField R (splitModeEquiv M (φhat t, ψhat t)) (splitPsiIdx M l) +
            ∑ j : Fin J, ∫ s in (0 : ℝ)..t, K (t - s) j (splitPsiIdx M l) *
              H j (φhat s, ψhat s)) (Set.Icc 0 T) t) := by
  rw [isMoriZwanzigROMSolutionOn_iff, (splitModeEquiv M).injective.eq_iff, Prod.mk.injEq]
  have hcont_iff : ContinuousOn (fun t ↦ splitModeEquiv M (φhat t, ψhat t)) (Set.Icc 0 T) ↔
      ContinuousOn φhat (Set.Icc 0 T) ∧ ContinuousOn ψhat (Set.Icc 0 T) := by
    refine ⟨fun hc ↦ ?_, fun ⟨hc₁, hc₂⟩ ↦
      (splitModeEquiv M).continuous.comp_continuousOn (hc₁.prodMk hc₂)⟩
    have hpair : ContinuousOn (fun t ↦ (φhat t, ψhat t)) (Set.Icc 0 T) :=
      ((splitModeEquiv M).symm.continuous.comp_continuousOn hc).congr fun _ _ ↦ by simp
    exact ⟨continuous_fst.comp_continuousOn hpair, continuous_snd.comp_continuousOn hpair⟩
  rw [hcont_iff]; refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  simp only [forall_fin_two_mul_iff, forall_and, splitModeEquiv_apply_phiIdx,
    splitModeEquiv_apply_psiIdx, ContinuousLinearEquiv.symm_apply_apply, mul_comm (H _ _)]

private lemma splitModeEquiv_symm_update_phiIdx (z : Fin (2 * M) → ℝ) (k : Fin M) (s : ℝ) :
    (splitModeEquiv M).symm (Function.update z (splitPhiIdx M k) s) =
      (Function.update ((splitModeEquiv M).symm z).1 k s, ((splitModeEquiv M).symm z).2) := by
  ext i
  · simp only [splitModeEquiv_symm_fst]
    by_cases hik : i = k
    · subst hik; simp
    · rw [Function.update_of_ne ((injective_splitPhiIdx M).ne hik) s z,
        (Function.update_of_ne hik s (fun j ↦ z (splitPhiIdx M j))).symm]
  · simp only [splitModeEquiv_symm_snd]
    exact Function.update_of_ne (splitPsiIdx_ne_splitPhiIdx M i k) s z
private lemma splitModeEquiv_symm_update_psiIdx (z : Fin (2 * M) → ℝ) (l : Fin M) (s : ℝ) :
    (splitModeEquiv M).symm (Function.update z (splitPsiIdx M l) s) =
      (((splitModeEquiv M).symm z).1, Function.update ((splitModeEquiv M).symm z).2 l s) := by
  ext i
  · simp only [splitModeEquiv_symm_fst]
    exact Function.update_of_ne (splitPhiIdx_ne_splitPsiIdx M i l) s z
  · simp only [splitModeEquiv_symm_snd]
    by_cases hil : i = l
    · subst hil; simp
    · rw [Function.update_of_ne ((injective_splitPsiIdx M).ne hil) s z,
        (Function.update_of_ne hil s (fun j ↦ z (splitPsiIdx M j))).symm]

/-- **Exact physical-coordinate split-$2M$ Liouville identity** (no extra $1 / \sigma$ prefactors).
-/
theorem liouvilleOp_splitMode_comp {H : ((Fin M → ℝ) × (Fin M → ℝ)) → ℝ}
    {x : (Fin (2 * M) → ℝ) × (Fin m → ℝ)}
    (hH : DifferentiableAt ℝ H ((splitModeEquiv M).symm x.1)) :
    liouvilleOp R (fun z ↦ H ((splitModeEquiv M).symm z.1)) x =
      (∑ k : Fin M, deriv (fun s ↦ H (Function.update ((splitModeEquiv M).symm x.1).1 k s,
          ((splitModeEquiv M).symm x.1).2)) (((splitModeEquiv M).symm x.1).1 k) *
        (R x).1 (splitPhiIdx M k)) +
      (∑ l : Fin M, deriv (fun s ↦ H (((splitModeEquiv M).symm x.1).1,
          Function.update ((splitModeEquiv M).symm x.1).2 l s))
          (((splitModeEquiv M).symm x.1).2 l) *
        (R x).1 (splitPsiIdx M l)) := by
  have hcomp : DifferentiableAt ℝ (fun z : Fin (2 * M) → ℝ ↦ H ((splitModeEquiv M).symm z)) x.1 :=
    hH.comp x.1 (splitModeEquiv M).symm.differentiableAt
  rw [liouvilleOp_comp_fst R hcomp, sum_fin_two_mul_eq_add]; congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [splitModeEquiv_symm_update_phiIdx]
    rw [show x.1 (splitPhiIdx M k) = ((splitModeEquiv M).symm x.1).1 k by simp, mul_comm]
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [splitModeEquiv_symm_update_psiIdx]
    rw [show x.1 (splitPsiIdx M l) = ((splitModeEquiv M).symm x.1).2 l by simp, mul_comm]

private lemma deriv_comp_div_const {g : ℝ → ℝ} {a c : ℝ} (hc : c ≠ 0)
    (hg : DifferentiableAt ℝ g (a / c)) :
    deriv (fun s ↦ g (s / c)) a = (1 / c) * deriv g (a / c) := by
  have hlin : HasDerivAt (fun s : ℝ ↦ s / c) (1 / c) a :=
    ((hasDerivAt_id a).div (hasDerivAt_const a c) hc).congr_deriv (by field_simp [hc]; simp)
  change deriv (g ∘ fun s ↦ s / c) a = _; rw [(hg.hasDerivAt.comp a hlin).deriv, mul_comm]

/-- **Standardized-coordinate chain-rule split-$2M$ Liouville identity**: $1 / \sigma_k$ and
$1 / \sigma_l$ multiply the partial derivatives of $H_{\mathrm{std}}$ at $(\widehat{x} / \sigma,
\widehat{y} / \sigma)$ for $\forall k, \sigma_k \ne 0$. -/
theorem liouvilleOp_splitMode_standardized (σ : Fin M → ℝ) (hσ : ∀ k, σ k ≠ 0)
    {H H_std : ((Fin M → ℝ) × (Fin M → ℝ)) → ℝ}
    (hH : ∀ p : (Fin M → ℝ) × (Fin M → ℝ),
      H p = H_std (fun k ↦ p.1 k / σ k, fun l ↦ p.2 l / σ l))
    {x : (Fin (2 * M) → ℝ) × (Fin m → ℝ)}
    (hH_std : DifferentiableAt ℝ H_std
      (fun k ↦ ((splitModeEquiv M).symm x.1).1 k / σ k,
       fun l ↦ ((splitModeEquiv M).symm x.1).2 l / σ l)) :
    let zhat : Fin M → ℝ := fun k ↦ ((splitModeEquiv M).symm x.1).1 k / σ k
    let what : Fin M → ℝ := fun l ↦ ((splitModeEquiv M).symm x.1).2 l / σ l
    liouvilleOp R (fun z ↦ H ((splitModeEquiv M).symm z.1)) x =
      (∑ k : Fin M, (1 / σ k) * deriv (fun u ↦ H_std (Function.update zhat k u, what)) (zhat k) *
        (R x).1 (splitPhiIdx M k)) +
      (∑ l : Fin M, (1 / σ l) * deriv (fun u ↦ H_std (zhat, Function.update what l u)) (what l) *
        (R x).1 (splitPsiIdx M l)) := by
  intro zhat what
  let scaleMap : ((Fin M → ℝ) × (Fin M → ℝ)) → ((Fin M → ℝ) × (Fin M → ℝ)) :=
    fun p ↦ (fun k ↦ p.1 k * (σ k)⁻¹, fun l ↦ p.2 l * (σ l)⁻¹)
  have hscale_diff : Differentiable ℝ scaleMap := by unfold scaleMap; fun_prop
  have hH_diff : DifferentiableAt ℝ H ((splitModeEquiv M).symm x.1) := by
    rw [show H = H_std ∘ scaleMap by ext p; simp [scaleMap, hH, div_eq_mul_inv]]
    exact DifferentiableAt.comp ((splitModeEquiv M).symm x.1) hH_std (hscale_diff _)
  rw [liouvilleOp_splitMode_comp R hH_diff]; congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hupd : (fun s : ℝ ↦ H (Function.update ((splitModeEquiv M).symm x.1).1 k s,
          ((splitModeEquiv M).symm x.1).2)) =
        fun s ↦ H_std (Function.update zhat k (s / σ k), what) := by
      ext s; rw [hH]; congr 2; ext i; by_cases hik : i = k <;> simp [hik, zhat]
    have hbase : DifferentiableAt ℝ H_std (Function.update zhat k (zhat k), what) := by
      rwa [Function.update_eq_self]
    have hprod := (hasDerivAt_update zhat k (zhat k)).differentiableAt.prodMk
      (differentiableAt_const what)
    rw [hupd, deriv_comp_div_const (hσ k) (g := fun u ↦ H_std (Function.update zhat k u, what))
      (hbase.comp (zhat k) hprod)]
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hupd : (fun s : ℝ ↦ H (((splitModeEquiv M).symm x.1).1,
          Function.update ((splitModeEquiv M).symm x.1).2 l s)) =
        fun s ↦ H_std (zhat, Function.update what l (s / σ l)) := by
      ext s; rw [hH]; congr 2; ext j; by_cases hjl : j = l <;> simp [hjl, what]
    have hbase : DifferentiableAt ℝ H_std (zhat, Function.update what l (what l)) := by
      rwa [Function.update_eq_self]
    have hprod := (differentiableAt_const zhat).prodMk
      (hasDerivAt_update what l (what l)).differentiableAt
    rw [hupd, deriv_comp_div_const (hσ l) (g := fun u ↦ H_std (zhat, Function.update what l u))
      (hbase.comp (what l) hprod)]

/-- Evaluation of `liouvilleOp_splitMode_standardized` at rescaled quadrature coordinates
$\widehat{x}_k = \sigma_k r_k$, $\widehat{y}_l = \sigma_l q_l$ for $\forall k, \sigma_k \ne 0$. -/
theorem liouvilleOp_splitMode_standardized_at_scaled {σ : Fin M → ℝ} (hσ : ∀ k, σ k ≠ 0)
    {H H_std : ((Fin M → ℝ) × (Fin M → ℝ)) → ℝ}
    (hH : ∀ p : (Fin M → ℝ) × (Fin M → ℝ),
      H p = H_std (fun k ↦ p.1 k / σ k, fun l ↦ p.2 l / σ l))
    (r q : Fin M → ℝ) (xtilde : Fin m → ℝ) (hH_std : DifferentiableAt ℝ H_std (r, q)) :
    let x : (Fin (2 * M) → ℝ) × (Fin m → ℝ) :=
      (splitModeEquiv M (fun k ↦ σ k * r k, fun l ↦ σ l * q l), xtilde)
    liouvilleOp R (fun z ↦ H ((splitModeEquiv M).symm z.1)) x =
      (∑ k : Fin M, (1 / σ k) * deriv (fun u ↦ H_std (Function.update r k u, q)) (r k) *
        (R x).1 (splitPhiIdx M k)) +
      (∑ l : Fin M, (1 / σ l) * deriv (fun u ↦ H_std (r, Function.update q l u)) (q l) *
        (R x).1 (splitPsiIdx M l)) := by
  intro x
  have hr_pt : ∀ k, ((splitModeEquiv M).symm x.1).1 k / σ k = r k := fun k ↦ by
    simp [x, mul_div_cancel_left₀ (r k) (hσ k)]
  have hq_pt : ∀ l, ((splitModeEquiv M).symm x.1).2 l / σ l = q l := fun l ↦ by
    simp [x, mul_div_cancel_left₀ (q l) (hσ l)]
  have hr : (fun k ↦ ((splitModeEquiv M).symm x.1).1 k / σ k) = r := funext hr_pt
  have hq : (fun l ↦ ((splitModeEquiv M).symm x.1).2 l / σ l) = q := funext hq_pt
  have hstd' : DifferentiableAt ℝ H_std
      (fun k ↦ ((splitModeEquiv M).symm x.1).1 k / σ k,
       fun l ↦ ((splitModeEquiv M).symm x.1).2 l / σ l) := by rwa [hr, hq]
  have hmain := liouvilleOp_splitMode_standardized R σ hσ hH (x := x) hstd'
  dsimp only at hmain; simp_rw [hr, hq, hr_pt, hq_pt] at hmain; exact hmain

/-- **Prefactor disequality** on $H(\widehat{x}, \widehat{y}) = \widehat{x}_{k_0} / \sigma_{k_0}$:
when $\sigma_{k_0} \ne 0$, $|\sigma_{k_0}| \ne 1$, and $(R x)_1(\mathrm{splitPhiIdx}\,M\,k_0) \ne
0$, multiplying the physical partial derivative by an additional $1 / \sigma_{k_0}$ differs from
$\mathcal{L}(H \circ \mathrm{splitModeEquiv}^{-1})(x)$. -/
theorem liouvilleOp_splitMode_extra_inv_sigma_ne (σ : Fin M → ℝ) (k₀ : Fin M)
    (x : (Fin (2 * M) → ℝ) × (Fin m → ℝ)) (hσ₀ : σ k₀ ≠ 0) (hσ_abs : |σ k₀| ≠ 1)
    (hR : (R x).1 (splitPhiIdx M k₀) ≠ 0) :
    let H : ((Fin M → ℝ) × (Fin M → ℝ)) → ℝ := fun p ↦ p.1 k₀ / σ k₀
    (∑ k : Fin M, (1 / σ k) * deriv (fun s ↦ H (Function.update ((splitModeEquiv M).symm x.1).1 k s,
        ((splitModeEquiv M).symm x.1).2)) (((splitModeEquiv M).symm x.1).1 k) *
      (R x).1 (splitPhiIdx M k)) +
    (∑ l : Fin M, (1 / σ l) * deriv (fun s ↦ H (((splitModeEquiv M).symm x.1).1,
        Function.update ((splitModeEquiv M).symm x.1).2 l s)) (((splitModeEquiv M).symm x.1).2 l) *
      (R x).1 (splitPsiIdx M l)) ≠
    liouvilleOp R (fun z ↦ H ((splitModeEquiv M).symm z.1)) x := by
  intro H
  have hH_diff : Differentiable ℝ H := by simp_rw [H, div_eq_mul_inv]; fun_prop
  rw [liouvilleOp_splitMode_comp R (hH_diff _)]
  have hderiv_phi : ∀ k : Fin M,
      deriv (fun s ↦ H (Function.update ((splitModeEquiv M).symm x.1).1 k s,
        ((splitModeEquiv M).symm x.1).2)) (((splitModeEquiv M).symm x.1).1 k) =
        if k = k₀ then 1 / σ k₀ else 0 := fun k ↦ by
    by_cases hkk : k = k₀
    · subst hkk
      have hfn : (fun s : ℝ ↦ H (Function.update ((splitModeEquiv M).symm x.1).1 k s,
            ((splitModeEquiv M).symm x.1).2)) = fun s ↦ s / σ k := by ext s; simp [H]
      rw [ite_eq_left rfl, hfn]
      simpa only [id_eq] using ((hasDerivAt_id (((splitModeEquiv M).symm x.1).1 k)).div_const
        (σ k)).deriv
    · have hfn : (fun s : ℝ ↦ H (Function.update ((splitModeEquiv M).symm x.1).1 k s,
            ((splitModeEquiv M).symm x.1).2)) =
          fun _ ↦ ((splitModeEquiv M).symm x.1).1 k₀ / σ k₀ := by ext s; simp [H, Ne.symm hkk]
      rw [ite_eq_right hkk, hfn, deriv_const]
  have hderiv_psi : ∀ l : Fin M,
      deriv (fun s ↦ H (((splitModeEquiv M).symm x.1).1,
        Function.update ((splitModeEquiv M).symm x.1).2 l s)) (((splitModeEquiv M).symm x.1).2 l) =
        0 := fun l ↦ by
    rw [show (fun s : ℝ ↦ H (((splitModeEquiv M).symm x.1).1,
        Function.update ((splitModeEquiv M).symm x.1).2 l s)) =
      fun _ ↦ ((splitModeEquiv M).symm x.1).1 k₀ / σ k₀ by ext s; simp [H], deriv_const]
  simp_rw [hderiv_phi, hderiv_psi, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  rw [Finset.sum_eq_single k₀ (fun k _ hk ↦ by simp [hk]) (fun h ↦ absurd (Finset.mem_univ k₀) h),
    Finset.sum_eq_single k₀ (fun k _ hk ↦ by simp [hk]) (fun h ↦ absurd (Finset.mem_univ k₀) h)]
  simp only [↓reduceIte]; intro heq
  have hcancel := mul_right_cancel₀ hR heq
  have hσ1 : σ k₀ = 1 := by
    have hmul := congrArg (fun u ↦ (σ k₀) ^ 2 * u) hcancel; field_simp [hσ₀] at hmul; linarith
  exact hσ_abs (by rw [hσ1, abs_one])
end SplitROMSandLiouville
end SplitModeChainRule
end Papers.arxiv_2506_19274
end
