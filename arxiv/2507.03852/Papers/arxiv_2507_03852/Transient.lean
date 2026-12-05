module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martina Alutto, Leonardo Cianfanelli,
   Giacomo Como, Fabio Fagnani, "Network Behavioral-Feedback SIR Epidemic Model",
   arXiv:2507.03852, https://arxiv.org/abs/2507.03852. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.PerronReducible
public import Mathlib.Analysis.Convex.Function
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2507_03852.Model

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Positive

/-!
# Network Behavioral-Feedback SIR Epidemic Model: Transient Dynamics

This module formalizes the transient dynamics of the local rank-1 Network Behavioral-Feedback
SIR (NBF-SIR) epidemic model under standard Lean axioms, together with verified counterexamples,
sharpness witnesses, a domain-wide disproof of the $c = 4/5$ multimodal rank-1 claim, and a
repaired multimodal rank-1 witness for $c = 8$.

## Main declarations

* `aggInfected`, `forceOfInfection`, `nbfField_localRankOne_fst_apply`,
  `nbfField_localRankOne_snd_apply`, `localRankOne_perronRoot`, `localRankOne_perronRoot_eq_trace`,
  `localRankOne_leftEigenvector`: aggregate infection curve, force of infection, rank-1 ODE
  coordinates, Perron root trace formula, and left eigenvector identity.
* `hasDerivWithinAt_aggInfected`, `derivWithin_aggInfected`,
  `aggInfected_lt_of_derivWithin_nonpos`, `nbf_aggInfected_strictAntiOn_of_deriv_nonpos`,
  `nbf_aggInfected_unimodal_of_deriv_pos`, `nbf_aggInfected_tendsto_zero`: derivative formula for
  $\bar{y}$, tangent-line concavity comparison lemma, unimodality theorem under $C^1$ regularity
  without second-derivative or positive-derivative assumptions, and convergence to $0$.
* `feedbackMatrix_satisfies_theoBary`, `constRankOne_satisfies_theoBary`: verification of the
  unimodality hypotheses for behavioral-feedback matrices $g_i(x_i) / (1 + \alpha y_j)$ and
  positive constant rank-1 matrices $a b^{\mathsf{T}}$.
* `theoBary_monotoneOn_counterexample`, `theoBary_zero_deriv_smooth_witness`,
  `theoBary_strictMono_sharpness`, `ex_no_uni_disproof`, `ex_no_uni_repaired_multimodal`:
  verified errata disproofs, sharpness examples, and repaired multimodal witness.

## Source correspondence

* Section `\label{sec:transient}`, Equations `\label{eq:example1}`, `\label{bary}`:
  `aggInfected`, `nbfField_localRankOne_fst_apply`, `nbfField_localRankOne_snd_apply`,
  `localRankOne_perronRoot`, `localRankOne_perronRoot_eq_trace`, `localRankOne_leftEigenvector`.
* Theorem `\label{theo:bary}`:
  - Part (i): `nbf_aggInfected_strictAntiOn_of_deriv_nonpos`.
  - Part (ii): `nbf_aggInfected_unimodal_of_deriv_pos`, `nbf_aggInfected_tendsto_zero`.
* Remarks following Theorem `\label{theo:bary}`:
  `forceOfInfection`, `feedbackMatrix_satisfies_theoBary`, `constRankOne_satisfies_theoBary`.
* Example `\label{ex:no_uni}`: `ex_no_uni_disproof`, `ex_no_uni_repaired_multimodal`.

## Formalization Notes

* Proof of Theorem `\label{theo:bary}` and monotonicity interpretation:
  The source proof invokes $\ddot{\bar y}$ and claims strictly positive first derivatives
  $f_j' y_j + f_j > 0$ and $g_j' x_j + g_j > 0$ from monotonicity alone. In fact,
  `theoBary_zero_deriv_smooth_witness` exhibits a $C^\infty$ positive $g$ with
  `StrictMonoOn (fun x ↦ x * g x) (Icc 0 1)` whose derivative vanishes at $3/4$, and
  `theoBary_monotoneOn_counterexample` shows that non-strict `MonotoneOn` allows a flat initial
  segment of $\bar{y}$ even when $\dot{\bar y}(0) \le 0$. `theoBary_strictMono_sharpness` shows
  that `StrictMonoOn` of $x \mapsto x g(x)$ cannot be omitted. The proof here avoids second
  derivatives altogether via a first-order concave tangent-line comparison $L(t)$.
* Example `\label{ex:no_uni}`:
  The paper states that the $5$-node rank-1 model with $A(x,y) = 0.8(\mathbf{1}-x)y^{\mathsf{T}}$
  and $\gamma = 1$ exhibits multimodal $\bar{y}$. In fact, `ex_no_uni_disproof` proves that for
  every feasible initial state in $\mathcal{S}$, $\dot{\bar y}(t) \le -(22/27)\bar{y}(t) \le 0$ for
  all $t \ge 0$, so $\bar{y}$ is strictly decreasing whenever $y(0) \neq \mathbf{0}$.
  `ex_no_uni_repaired_multimodal` constructs a genuine non-unimodal rank-1 trajectory when the
  scale factor $0.8$ is increased to $8$.
-/

public section

open Filter Set
open scoped Matrix Matrix.Norms.Elementwise Topology

namespace Papers.arxiv_2507_03852

/-! ## 1. Rank-1 System, Spectral Identity, and Aggregate Infection Curve -/

section RankOne

/-- The weighted aggregate infection level `∑ j, f j (y j) * y j`. -/
@[expose] def aggInfected {ι : Type*} [Fintype ι] (f : ι → ℝ → ℝ) (y : ι → ℝ) : ℝ :=
  ∑ j, f j (y j) * y j

/-- Defining equality for `aggInfected`. -/
theorem aggInfected_def {ι : Type*} [Fintype ι] (f : ι → ℝ → ℝ) (y : ι → ℝ) :
    aggInfected f y = ∑ j, f j (y j) * y j :=
  rfl

/-- `aggInfected` vanishes at `y = 0`. -/
@[simp, grind =]
theorem aggInfected_zero {ι : Type*} [Fintype ι] (f : ι → ℝ → ℝ) :
    aggInfected f 0 = 0 := by
  simp [aggInfected_def]

/-- Nonnegativity of `aggInfected f y` when `0 ≤ f j (y j)` and `0 ≤ y j` for all `j`. -/
theorem aggInfected_nonneg {ι : Type*} [Fintype ι] {f : ι → ℝ → ℝ} {y : ι → ℝ}
    (hf : ∀ j, 0 ≤ f j (y j)) (hy : ∀ j, 0 ≤ y j) :
    0 ≤ aggInfected f y :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (hf j) (hy j)

/-- Strict positivity of `aggInfected f y` when `0 < f j (y j)`, `0 ≤ y j`, and `y ≠ 0`. -/
theorem aggInfected_pos_of_pos {ι : Type*} [Fintype ι] {f : ι → ℝ → ℝ} {y : ι → ℝ}
    (hf : ∀ j, 0 < f j (y j)) (hy : ∀ j, 0 ≤ y j) (hy_ne : y ≠ 0) :
    0 < aggInfected f y := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hy_ne
  have hyk : 0 < y k := lt_of_le_of_ne (hy k) hk.symm
  rw [aggInfected_def]
  exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (hf j).le (hy j))
    ⟨k, Finset.mem_univ k, mul_pos (hf k) hyk⟩

/-- Force of infection `x * g i x * (f j y * y)` from subpopulation `j` to subpopulation `i`. -/
@[expose] def forceOfInfection {ι : Type*} (g f : ι → ℝ → ℝ) (i j : ι) (x y : ℝ) : ℝ :=
  x * g i x * (f j y * y)

/-- Defining equality for `forceOfInfection`. -/
theorem forceOfInfection_def {ι : Type*} (g f : ι → ℝ → ℝ) (i j : ι) (x y : ℝ) :
    forceOfInfection g f i j x y = x * g i x * (f j y * y) :=
  rfl

/-- First (`ẋ_i`) component of the local rank-1 NBF-SIR vector field written with
`aggInfected`. -/
theorem nbfField_localRankOne_fst_apply {ι : Type*} [Fintype ι]
    (g f : ι → ℝ → ℝ) (γ : ℝ) (z : (ι → ℝ) × (ι → ℝ)) (i : ι) :
    (nbfField (localRankOneMatrix g f) γ z).1 i =
      -(z.1 i * g i (z.1 i) * aggInfected f z.2) := by
  rw [nbfField_fst_apply, aggInfected_def, Finset.mul_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [localRankOneMatrix_apply]
  ring

/-- Second (`ẏ_i`) component of the local rank-1 NBF-SIR vector field written with
`aggInfected`. -/
theorem nbfField_localRankOne_snd_apply {ι : Type*} [Fintype ι]
    (g f : ι → ℝ → ℝ) (γ : ℝ) (z : (ι → ℝ) × (ι → ℝ)) (i : ι) :
    (nbfField (localRankOneMatrix g f) γ z).2 i =
      z.1 i * g i (z.1 i) * aggInfected f z.2 - γ * z.2 i := by
  rw [nbfField_snd_apply, aggInfected_def, Finset.mul_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [localRankOneMatrix_apply]
  ring

/-- The vector `j ↦ f j (z.2 j)` is a left eigenvector of `localRankOneMatrix g f z` with
eigenvalue `∑ i, g i (z.1 i) * f i (z.2 i)`. -/
theorem localRankOne_leftEigenvector {ι : Type*} [Fintype ι]
    (g f : ι → ℝ → ℝ) (z : (ι → ℝ) × (ι → ℝ)) :
    (localRankOneMatrix g f z)ᵀ *ᵥ (fun j ↦ f j (z.2 j)) =
      (∑ i, g i (z.1 i) * f i (z.2 i)) • (fun j ↦ f j (z.2 j)) := by
  ext j
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, localRankOneMatrix_apply,
    Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- When `g` and `f` are nonnegative on `[0, 1]` and `z ∈ unitCube ι`, the Perron root of
`localRankOneMatrix g f z` equals `∑ i, g i (z.1 i) * f i (z.2 i)`. -/
theorem localRankOne_perronRoot {ι : Type*} [Fintype ι] {g f : ι → ℝ → ℝ}
    {z : (ι → ℝ) × (ι → ℝ)} (hz : z ∈ unitCube ι)
    (hg : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ g i s)
    (hf : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ f j s) :
    Matrix.perronRoot (localRankOneMatrix g f z) = ∑ i, g i (z.1 i) * f i (z.2 i) := by
  classical
  set A := localRankOneMatrix g f z
  set u : ι → ℝ := fun i ↦ g i (z.1 i)
  set v : ι → ℝ := fun j ↦ f j (z.2 j)
  set r : ℝ := ∑ i, u i * v i
  have hr : 0 ≤ r := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hg i _ (hz.1 i)) (hf i _ (hz.2 i))
  rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
  · have hA0 : spectralRadius ℂ (A.map Complex.ofReal) = 0 := by
      have hempty : spectrum ℂ (A.map Complex.ofReal) = ∅ := by
        ext μ; simp only [spectrum.mem_iff, Set.mem_empty_iff_false, iff_false, not_not]
        exact Subsingleton.elim (algebraMap ℂ (Matrix ι ι ℂ) μ - A.map Complex.ofReal) 1 ▸
          isUnit_one
      simp [spectralRadius]
    rw [Matrix.perronRoot_def, hA0, ENNReal.toReal_zero]
    exact (Finset.sum_eq_zero fun i _ ↦ (hEmpty.false i).elim).symm
  · have hspec : spectralRadius ℂ (A.map Complex.ofReal) = ENNReal.ofReal r := by
      by_cases hu : u = 0
      · have hA_zero : A = 0 := by
          ext i j; simp [A, localRankOneMatrix_apply, show g i (z.1 i) = 0 from congrFun hu i]
        rw [show r = 0 by simp [r, hu]]
        refine Matrix.spectralRadius_eq_of_mulVec_eq_smul_of_forall_norm_le
          (v := fun _ : ι ↦ 1) (Function.ne_iff.mpr ⟨Classical.arbitrary ι, one_ne_zero⟩)
          (by rw [hA_zero, Matrix.zero_mulVec, zero_smul]) fun μ w hw hAw ↦ ?_
        have hAw0 : (0 : Matrix ι ι ℂ) *ᵥ w = μ • w := by simpa [hA_zero, Matrix.map_zero] using hAw
        rw [Matrix.zero_mulVec] at hAw0
        obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
        simp [(mul_eq_zero.mp (congrFun hAw0 i).symm).resolve_right hi]
      · refine Matrix.spectralRadius_eq_of_mulVec_eq_smul_of_forall_norm_le hu ?_ ?_
        · ext i
          simp only [Matrix.mulVec, dotProduct, A, localRankOneMatrix_apply, Pi.smul_apply,
            smul_eq_mul, r, u, v]
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
        · intro μ w hw hAw
          set S : ℂ := ∑ j, (v j : ℂ) * w j
          have hrow : ∀ i : ι, (u i : ℂ) * S = μ * w i := fun i ↦ by
            have h := congrFun hAw i
            simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, A, localRankOneMatrix_apply,
              Complex.ofReal_mul, Pi.smul_apply, smul_eq_mul] at h
            calc (u i : ℂ) * S = ∑ j, (u i : ℂ) * ((v j : ℂ) * w j) := Finset.mul_sum _ _ _
              _ = ∑ j, (u i : ℂ) * (v j : ℂ) * w j := Finset.sum_congr rfl fun j _ ↦ by ring
              _ = μ * w i := h
          by_cases hS : S = 0
          · obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
            have h0 := hrow i; rw [hS, mul_zero] at h0
            simp [(mul_eq_zero.mp h0.symm).resolve_right hi, hr]
          · have h1 : ∑ i, (v i : ℂ) * ((u i : ℂ) * S) = ∑ i, (v i : ℂ) * (μ * w i) :=
              Finset.sum_congr rfl fun i _ ↦ congrArg ((v i : ℂ) * ·) (hrow i)
            have hL : ∑ i, (v i : ℂ) * ((u i : ℂ) * S) = (r : ℂ) * S := by
              simp only [r, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
              exact Finset.sum_congr rfl fun i _ ↦ by ring
            have hR : ∑ i, (v i : ℂ) * (μ * w i) = μ * S := by
              simp only [S, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
            have hμ : μ = (r : ℂ) := (mul_right_cancel₀ hS (hL.symm.trans (h1.trans hR))).symm
            rw [hμ, Complex.norm_real, Real.norm_of_nonneg hr]
    rw [Matrix.perronRoot_def, hspec, ENNReal.toReal_ofReal hr]

/-- Under nonnegativity on `[0, 1]`, the Perron root of `localRankOneMatrix g f z` equals its
trace. -/
theorem localRankOne_perronRoot_eq_trace {ι : Type*} [Fintype ι] {g f : ι → ℝ → ℝ}
    {z : (ι → ℝ) × (ι → ℝ)} (hz : z ∈ unitCube ι)
    (hg : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ g i s)
    (hf : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ f j s) :
    Matrix.perronRoot (localRankOneMatrix g f z) = Matrix.trace (localRankOneMatrix g f z) := by
  rw [localRankOne_perronRoot hz hg hf]
  simp [Matrix.trace, localRankOneMatrix_apply]

end RankOne

/-! ## 2. Differentiability, Concavity Comparison, and Unimodality Theorem -/

section Unimodality

private lemma derivWithin_Icc_nonneg_of_strictMonoOn {ψ : ℝ → ℝ}
    (hψmono : StrictMonoOn ψ (Icc 0 1)) (hψdiff : DifferentiableOn ℝ ψ (Icc 0 1))
    {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    0 ≤ derivWithin ψ (Icc 0 1) v := by
  have hd : HasDerivWithinAt ψ (derivWithin ψ (Icc 0 1) v) (Icc 0 1) v :=
    (hψdiff v hv).hasDerivWithinAt
  have hsl := hasDerivWithinAt_iff_tendsto_slope.mp hd
  have hslope_pos : ∀ s ∈ Icc (0 : ℝ) 1 \ {v}, 0 ≤ slope ψ v s := fun s hs ↦ by
    rcases lt_or_gt_of_ne hs.2 with hsv | hvs
    · rw [slope_def_field]
      exact div_nonneg_of_nonpos (sub_nonpos.mpr (hψmono.monotoneOn hs.1 hv hsv.le))
        (sub_nonpos.mpr hsv.le)
    · rw [slope_def_field]
      exact div_nonneg (sub_nonneg.mpr (hψmono.monotoneOn hv hs.1 hvs.le))
        (sub_nonneg.mpr hvs.le)
  rcases eq_or_lt_of_le hv.2 with rfl | hv1
  · have hsub : Ico (0 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 \ {1} := fun s hs ↦ ⟨⟨hs.1, hs.2.le⟩, hs.2.ne⟩
    have hsl' := hsl.mono_left (nhdsWithin_mono 1 hsub)
    have hnb : (𝓝[Ico (0 : ℝ) 1] 1).NeBot := by
      rw [nhdsWithin_Ico_eq_nhdsLT zero_lt_one]; infer_instance
    exact ge_of_tendsto hsl' (eventually_nhdsWithin_of_forall fun s hs ↦ hslope_pos s (hsub hs))
  · have hsub : Ioc v 1 ⊆ Icc (0 : ℝ) 1 \ {v} :=
      fun s hs ↦ ⟨⟨hv.1.trans hs.1.le, hs.2⟩, hs.1.ne'⟩
    have hsl' := hsl.mono_left (nhdsWithin_mono v hsub)
    have hnb : (𝓝[Ioc v 1] v).NeBot := by
      rw [nhdsWithin_Ioc_eq_nhdsGT hv1]; infer_instance
    exact ge_of_tendsto hsl' (eventually_nhdsWithin_of_forall fun s hs ↦ hslope_pos s (hsub hs))

private lemma hasDerivWithinAt_proj_fst {ι : Type*} [Finite ι]
    {z : ℝ → (ι → ℝ) × (ι → ℝ)} {z' : (ι → ℝ) × (ι → ℝ)} {S : Set ℝ} {t : ℝ}
    (hz : HasDerivWithinAt z z' S t) (i : ι) :
    HasDerivWithinAt (fun s ↦ (z s).1 i) (z'.1 i) S t := by
  have := Fintype.ofFinite ι
  exact ((ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).comp
    (ContinuousLinearMap.fst ℝ (ι → ℝ) (ι → ℝ))).hasFDerivAt.comp_hasDerivWithinAt t hz

private lemma hasDerivWithinAt_proj_snd {ι : Type*} [Finite ι]
    {z : ℝ → (ι → ℝ) × (ι → ℝ)} {z' : (ι → ℝ) × (ι → ℝ)} {S : Set ℝ} {t : ℝ}
    (hz : HasDerivWithinAt z z' S t) (j : ι) :
    HasDerivWithinAt (fun s ↦ (z s).2 j) (z'.2 j) S t := by
  have := Fintype.ofFinite ι
  exact ((ContinuousLinearMap.proj j : (ι → ℝ) →L[ℝ] ℝ).comp
    (ContinuousLinearMap.snd ℝ (ι → ℝ) (ι → ℝ))).hasFDerivAt.comp_hasDerivWithinAt t hz

private lemma contOn_proj_fst {ι : Type*}
    {z : ℝ → (ι → ℝ) × (ι → ℝ)} {S : Set ℝ} (hz : ContinuousOn z S) (i : ι) :
    ContinuousOn (fun t ↦ (z t).1 i) S :=
  (continuousOn_pi.mp (continuous_fst.comp_continuousOn hz)) i

private lemma contOn_proj_snd {ι : Type*}
    {z : ℝ → (ι → ℝ) × (ι → ℝ)} {S : Set ℝ} (hz : ContinuousOn z S) (j : ι) :
    ContinuousOn (fun t ↦ (z t).2 j) S :=
  (continuousOn_pi.mp (continuous_snd.comp_continuousOn hz)) j

/-- Right-hand / `[0, ∞)`-within derivative of the aggregate infection curve
`t ↦ aggInfected f (z t).2` along the global forward rank-1 NBF-SIR solution. -/
theorem hasDerivWithinAt_aggInfected {ι : Type*} [Fintype ι]
    {g f : ι → ℝ → ℝ} {γ : ℝ} {z₀ : (ι → ℝ) × (ι → ℝ)}
    (hgc1 : ∀ i, ContDiffOn ℝ 1 (g i) (Icc 0 1))
    (hfc1 : ∀ j, ContDiffOn ℝ 1 (f j) (Icc 0 1))
    (hg : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ g i s)
    (hf : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ f j s)
    (hγ : 0 < γ) (hz₀ : z₀ ∈ feasibleSet ι) {τ : ℝ} (hτ : 0 ≤ τ) :
    let z := nbfSolution (localRankOneMatrix g f) γ z₀
    HasDerivWithinAt (fun t ↦ aggInfected f (z t).2)
      (∑ j, derivWithin (fun s ↦ s * f j s) (Icc 0 1) ((z τ).2 j) *
        (nbfField (localRankOneMatrix g f) γ (z τ)).2 j)
      (Ici 0) τ := by
  intro z
  have hAc1 := contDiffOn_localRankOneMatrix hgc1 hfc1
  have hAnn := localRankOneMatrix_nonneg hg hf
  have hz_sol := nbfSolution_spec hAc1 hAnn hγ hz₀
  have hterm : ∀ j : ι, HasDerivWithinAt (fun t ↦ (z t).2 j * f j ((z t).2 j))
      (derivWithin (fun s ↦ s * f j s) (Icc 0 1) ((z τ).2 j) *
        (nbfField (localRankOneMatrix g f) γ (z τ)).2 j) (Ici 0) τ := fun j ↦ by
    have hψ : ContDiffOn ℝ 1 (fun s ↦ s * f j s) (Icc 0 1) := contDiffOn_id.mul (hfc1 j)
    have hy_mem : (z τ).2 j ∈ Icc (0 : ℝ) 1 :=
      (feasibleSet_subset_unitCube ι (hz_sol.mem_domain hτ)).2 j
    have hψd : HasDerivWithinAt (fun s ↦ s * f j s)
        (derivWithin (fun s ↦ s * f j s) (Icc 0 1) ((z τ).2 j)) (Icc 0 1) ((z τ).2 j) :=
      (hψ.differentiableOn one_ne_zero _ hy_mem).hasDerivWithinAt
    have hyd := hasDerivWithinAt_proj_snd (hz_sol.hasDerivWithinAt hτ) j
    have hmaps : MapsTo (fun t ↦ (z t).2 j) (Ici 0) (Icc 0 1) :=
      fun t ht ↦ (feasibleSet_subset_unitCube ι (hz_sol.mem_domain ht)).2 j
    simpa [Function.comp_def, smul_eq_mul, mul_comm] using hψd.scomp τ hyd hmaps
  have hsum : HasDerivWithinAt (fun t ↦ ∑ j : ι, (z t).2 j * f j ((z t).2 j))
      (∑ j : ι, derivWithin (fun s ↦ s * f j s) (Icc 0 1) ((z τ).2 j) *
        (nbfField (localRankOneMatrix g f) γ (z τ)).2 j) (Ici 0) τ :=
    HasDerivWithinAt.fun_sum fun j _ ↦ hterm j
  refine hsum.congr (fun t _ ↦ ?_) ?_
  · rw [aggInfected_def]; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  · rw [aggInfected_def]; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Exact `derivWithin` formula for `t ↦ aggInfected f (z t).2` on `[0, ∞)`. -/
theorem derivWithin_aggInfected {ι : Type*} [Fintype ι]
    {g f : ι → ℝ → ℝ} {γ : ℝ} {z₀ : (ι → ℝ) × (ι → ℝ)}
    (hgc1 : ∀ i, ContDiffOn ℝ 1 (g i) (Icc 0 1))
    (hfc1 : ∀ j, ContDiffOn ℝ 1 (f j) (Icc 0 1))
    (hg : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ g i s)
    (hf : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ f j s)
    (hγ : 0 < γ) (hz₀ : z₀ ∈ feasibleSet ι) {τ : ℝ} (hτ : 0 ≤ τ) :
    let z := nbfSolution (localRankOneMatrix g f) γ z₀
    derivWithin (fun t ↦ aggInfected f (z t).2) (Ici 0) τ =
      ∑ j, derivWithin (fun s ↦ s * f j s) (Icc 0 1) ((z τ).2 j) *
        (nbfField (localRankOneMatrix g f) γ (z τ)).2 j :=
  (hasDerivWithinAt_aggInfected hgc1 hfc1 hg hf hγ hz₀ hτ).derivWithin
    (uniqueDiffOn_Ici 0 τ hτ)

private lemma continuousOn_aggInfectedDeriv {ι : Type*} [Fintype ι]
    {g f : ι → ℝ → ℝ} {γ : ℝ} {z₀ : (ι → ℝ) × (ι → ℝ)}
    (hgc1 : ∀ i, ContDiffOn ℝ 1 (g i) (Icc 0 1))
    (hfc1 : ∀ j, ContDiffOn ℝ 1 (f j) (Icc 0 1))
    (hg : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ g i s)
    (hf : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ f j s)
    (hγ : 0 < γ) (hz₀ : z₀ ∈ feasibleSet ι) :
    let z := nbfSolution (localRankOneMatrix g f) γ z₀
    ContinuousOn
      (fun t ↦ ∑ j, derivWithin (fun s ↦ s * f j s) (Icc 0 1) ((z t).2 j) *
        (nbfField (localRankOneMatrix g f) γ (z t)).2 j) (Ici 0) := by
  intro z
  have hAc1 := contDiffOn_localRankOneMatrix hgc1 hfc1
  have hAnn := localRankOneMatrix_nonneg hg hf
  have hz_sol := nbfSolution_spec hAc1 hAnn hγ hz₀
  have hcomp_field : ContinuousOn (fun t ↦ nbfField (localRankOneMatrix g f) γ (z t)) (Ici 0) :=
    (contDiffOn_nbfField hAc1).continuousOn.comp hz_sol.continuousOn
      fun t ht ↦ feasibleSet_subset_unitCube ι (hz_sol.mem_domain ht)
  refine continuousOn_finsetSum Finset.univ fun j _ ↦ ?_
  have hψ : ContDiffOn ℝ 1 (fun s ↦ s * f j s) (Icc 0 1) := contDiffOn_id.mul (hfc1 j)
  have hψ'_cont : ContinuousOn (derivWithin (fun s ↦ s * f j s) (Icc 0 1)) (Icc 0 1) :=
    ((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc zero_lt_one)).mp hψ).2
  exact (hψ'_cont.comp (contOn_proj_snd hz_sol.continuousOn j)
    fun t ht ↦ (feasibleSet_subset_unitCube ι (hz_sol.mem_domain ht)).2 j).mul
    (contOn_proj_snd hcomp_field j)

/-- **Concavity-comparison key lemma**: under the `C^1`, positivity, strict monotonicity, and
concavity hypotheses on `[0, 1]`, if the derivative of `ybar` within `[0, ∞)` at `τ ≥ 0` is
nonpositive, then `ybar t < ybar τ` for every `t > τ`. -/
theorem aggInfected_lt_of_derivWithin_nonpos {ι : Type*} [Fintype ι]
    {g f : ι → ℝ → ℝ} {γ : ℝ} {z₀ : (ι → ℝ) × (ι → ℝ)}
    (hgc1 : ∀ i, ContDiffOn ℝ 1 (g i) (Icc 0 1))
    (hfc1 : ∀ j, ContDiffOn ℝ 1 (f j) (Icc 0 1))
    (hgpos : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, 0 < g i s)
    (hfpos : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, 0 < f j s)
    (hgmono : ∀ i, StrictMonoOn (fun s ↦ s * g i s) (Icc 0 1))
    (hfmono : ∀ j, StrictMonoOn (fun s ↦ s * f j s) (Icc 0 1))
    (hfconc : ∀ j, ConcaveOn ℝ (Icc 0 1) (fun s ↦ s * f j s))
    (hγ : 0 < γ) (hz₀ : z₀ ∈ feasibleSet ι) (hx₀_ne : z₀.1 ≠ 0) (hy₀_ne : z₀.2 ≠ 0)
    {τ : ℝ} (hτ : 0 ≤ τ)
    (hderiv : derivWithin (fun t ↦ aggInfected f
      (nbfSolution (localRankOneMatrix g f) γ z₀ t).2) (Ici 0) τ ≤ 0) :
    ∀ t > τ, aggInfected f (nbfSolution (localRankOneMatrix g f) γ z₀ t).2 <
      aggInfected f (nbfSolution (localRankOneMatrix g f) γ z₀ τ).2 := by
  intro t ht
  set A := localRankOneMatrix g f
  set z := nbfSolution A γ z₀
  set ybar : ℝ → ℝ := fun s ↦ aggInfected f (z s).2
  set ψ : ι → ℝ → ℝ := fun j s ↦ s * f j s
  set φ : ι → ℝ → ℝ := fun i s ↦ s * g i s
  set c : ι → ℝ := fun j ↦ derivWithin (ψ j) (Icc 0 1) ((z τ).2 j)
  have hgnn : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ g i s := fun i s hs ↦ (hgpos i s hs).le
  have hfnn : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ f j s := fun j s hs ↦ (hfpos j s hs).le
  have hAc1 := contDiffOn_localRankOneMatrix hgc1 hfc1
  have hAnn := localRankOneMatrix_nonneg hgnn hfnn
  have hz_sol := nbfSolution_spec hAc1 hAnn hγ hz₀
  have hmem : ∀ s ≥ 0, z s ∈ feasibleSet ι := fun s hs ↦ hz_sol.mem_domain hs
  have hy_mem : ∀ j (s : ℝ), 0 ≤ s → (z s).2 j ∈ Icc (0 : ℝ) 1 :=
    fun j s hs ↦ (feasibleSet_subset_unitCube ι (hmem s hs)).2 j
  have hx_mem : ∀ i (s : ℝ), 0 ≤ s → (z s).1 i ∈ Icc (0 : ℝ) 1 :=
    fun i s hs ↦ (feasibleSet_subset_unitCube ι (hmem s hs)).1 i
  have hψ_diff : ∀ j, DifferentiableOn ℝ (ψ j) (Icc 0 1) :=
    fun j ↦ (contDiffOn_id.mul (hfc1 j)).differentiableOn one_ne_zero
  have hybar_pos : ∀ s ≥ 0, 0 < ybar s := fun s hs ↦ by
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hy₀_ne
    have hy0_pos : 0 < z₀.2 j₀ := lt_of_le_of_ne (feasibleSet_subset_unitCube ι hz₀ |>.2 j₀).1
      hj₀.symm
    have hys_pos : 0 < (z s).2 j₀ := nbf_y_pos_of_pos hAnn hz_sol hy0_pos hs
    exact aggInfected_pos_of_pos (fun j ↦ hfpos j _ (hy_mem j s hs))
      (fun j ↦ (hy_mem j s hs).1) (Function.ne_iff.mpr ⟨j₀, hys_pos.ne'⟩)
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hx₀_ne
  have hxk0_pos : 0 < z₀.1 k := lt_of_le_of_ne (feasibleSet_subset_unitCube ι hz₀ |>.1 k).1 hk.symm
  have hxk_pos : ∀ s ≥ 0, 0 < (z s).1 k :=
    fun s hs ↦ (nbf_x_pos_iff hAc1.continuousOn hz_sol k hs).mpr hxk0_pos
  have hyτk_lt : (z τ).2 k < 1 := by linarith [(hmem τ hτ).2 k, hxk_pos τ hτ]
  have hck_pos : 0 < c k := by
    have hslope := (hfconc k).slope_le_derivWithin (hy_mem k τ hτ) ⟨zero_le_one, le_rfl⟩
      hyτk_lt (hψ_diff k _ (hy_mem k τ hτ))
    have hlt_ψ : ψ k ((z τ).2 k) < ψ k 1 :=
      hfmono k (hy_mem k τ hτ) ⟨zero_le_one, le_rfl⟩ hyτk_lt
    have hsl_pos : 0 < slope (ψ k) ((z τ).2 k) 1 := by
      rw [slope_def_field]; exact div_pos (sub_pos.mpr hlt_ψ) (sub_pos.mpr hyτk_lt)
    exact hsl_pos.trans_le hslope
  have hc_nonneg : ∀ j, 0 ≤ c j := fun j ↦
    derivWithin_Icc_nonneg_of_strictMonoOn (hfmono j) (hψ_diff j) (hy_mem j τ hτ)
  have hxk_strictAnti : StrictAntiOn (fun s ↦ (z s).1 k) (Ici 0) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg
      (f' := fun s ↦ -((z s).1 k * g k ((z s).1 k) * ybar s))
      (convex_Ici 0) (contOn_proj_fst hz_sol.continuousOn k) ?_ ?_
    · intro s hs
      rw [interior_Ici] at hs
      have hd := (hasDerivWithinAt_proj_fst (hz_sol.hasDerivWithinAt hs.le) k).mono interior_subset
      rwa [nbfField_localRankOne_fst_apply] at hd
    · intro s hs
      rw [interior_Ici] at hs
      have hmul : 0 < (z s).1 k * g k ((z s).1 k) * ybar s :=
        mul_pos (mul_pos (hxk_pos s hs.le) (hgpos k _ (hx_mem k s hs.le))) (hybar_pos s hs.le)
      linarith
  have hconc_cmp : ∀ j, ∀ s ≥ 0, ψ j ((z s).2 j) - ψ j ((z τ).2 j) ≤
      c j * ((z s).2 j - (z τ).2 j) := fun j s hs ↦ by
    rcases lt_trichotomy ((z s).2 j) ((z τ).2 j) with hlt | heq | hgt
    · have hle := (hfconc j).derivWithin_le_slope (hy_mem j s hs) (hy_mem j τ hτ) hlt
        (hψ_diff j _ (hy_mem j τ hτ))
      rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hlt)] at hle; linarith
    · simp [heq]
    · have hle := (hfconc j).slope_le_derivWithin (hy_mem j τ hτ) (hy_mem j s hs) hgt
        (hψ_diff j _ (hy_mem j τ hτ))
      rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hgt)] at hle; linarith
  let L : ℝ → ℝ := fun s ↦ ∑ j, c j * ((z s).2 j - (z τ).2 j)
  have hybar_le_L : ∀ s ≥ 0, ybar s - ybar τ ≤ L s := fun s hs ↦ by
    have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hconc_cmp j s hs
    simpa [ybar, aggInfected_def, ψ, L, mul_comm, Finset.sum_sub_distrib] using hsum
  let M : ℝ := ∑ j, c j * φ j ((z τ).1 j)
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun j _ ↦
    mul_nonneg (hc_nonneg j) (mul_nonneg (hx_mem j τ hτ).1 (hgnn j _ (hx_mem j τ hτ)))
  have hL'_split : ∀ s, ∑ j, c j * (nbfField A γ (z s)).2 j =
      (∑ j, c j * φ j ((z s).1 j)) * ybar s - γ * ∑ j, c j * (z s).2 j := fun s ↦ by
    simp only [nbfField_localRankOne_snd_apply, A, ybar, φ, mul_sub, Finset.sum_sub_distrib]
    have h1 : ∑ j, c j * ((z s).1 j * g j ((z s).1 j) * aggInfected f (z s).2) =
        (∑ j, c j * ((z s).1 j * g j ((z s).1 j))) * aggInfected f (z s).2 := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    have h2 : ∑ j, c j * (γ * (z s).2 j) = γ * ∑ j, c j * (z s).2 j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h1, h2]
  have hderiv_τ : M * ybar τ - γ * ∑ j, c j * (z τ).2 j ≤ 0 := by
    have heq := derivWithin_aggInfected hgc1 hfc1 hgnn hfnn hγ hz₀ hτ
    have hcalc := hL'_split τ
    change ∑ j, c j * (nbfField A γ (z τ)).2 j = M * ybar τ - γ * ∑ j, c j * (z τ).2 j at hcalc
    linarith [hderiv, heq, hcalc]
  let W : ℝ → ℝ := fun s ↦ L s * Real.exp (-(M - γ) * s)
  have hL_cont : ContinuousOn L (Ici τ) :=
    continuousOn_finsetSum Finset.univ fun j _ ↦
      continuousOn_const.mul
        (((contOn_proj_snd hz_sol.continuousOn j).mono (Ici_subset_Ici.mpr hτ)).sub
          continuousOn_const)
  have hW_cont : ContinuousOn W (Ici τ) :=
    hL_cont.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hW_strictAnti : StrictAntiOn W (Ici τ) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg
      (f' := fun s ↦ (∑ j, c j * (nbfField A γ (z s)).2 j - (M - γ) * L s) *
        Real.exp (-(M - γ) * s)) (convex_Ici τ) hW_cont ?_ ?_
    · intro s hs
      rw [interior_Ici] at hs
      have hs0 : 0 ≤ s := hτ.trans hs.le
      have hLd : HasDerivWithinAt L (∑ j, c j * (nbfField A γ (z s)).2 j) (Ici 0) s :=
        HasDerivWithinAt.fun_sum fun j _ ↦
          ((hasDerivWithinAt_proj_snd (hz_sol.hasDerivWithinAt hs0) j).sub_const _).const_mul _
      have hexp : HasDerivAt (fun r ↦ Real.exp (-(M - γ) * r))
          (-(M - γ) * Real.exp (-(M - γ) * s)) s := by
        simpa [mul_comm] using ((hasDerivAt_id' s).const_mul (-(M - γ))).exp
      exact (((hLd.mono (Ici_subset_Ici.mpr hτ)).mul hexp.hasDerivWithinAt).mono
        interior_subset).congr_deriv (by ring)
    · intro s hs
      rw [interior_Ici] at hs
      have hs0 : 0 ≤ s := hτ.trans hs.le
      have hφ_le : ∀ j, c j * φ j ((z s).1 j) ≤ c j * φ j ((z τ).1 j) := fun j ↦
        mul_le_mul_of_nonneg_left ((hgmono j).monotoneOn (hx_mem j s hs0) (hx_mem j τ hτ)
          (nbf_x_antitoneOn hAnn hz_sol j hτ hs0 hs.le)) (hc_nonneg j)
      have hφ_lt_k : c k * φ k ((z s).1 k) < c k * φ k ((z τ).1 k) :=
        mul_lt_mul_of_pos_left
          (hgmono k (hx_mem k s hs0) (hx_mem k τ hτ) (hxk_strictAnti hτ hs0 hs)) hck_pos
      have hsum_lt : ∑ j, c j * φ j ((z s).1 j) < M :=
        Finset.sum_lt_sum (fun j _ ↦ hφ_le j) ⟨k, Finset.mem_univ k, hφ_lt_k⟩
      have hterm1 : (∑ j, c j * φ j ((z s).1 j)) * ybar s < M * ybar s :=
        mul_lt_mul_of_pos_right hsum_lt (hybar_pos s hs0)
      have hterm2 : M * ybar s ≤ M * (ybar τ + L s) :=
        mul_le_mul_of_nonneg_left (by linarith [hybar_le_L s hs0]) hM_nonneg
      have hL_eq : ∑ j, c j * (z s).2 j = ∑ j, c j * (z τ).2 j + L s := by
        simp only [L, mul_sub, Finset.sum_sub_distrib]; ring
      have hL'_lt : ∑ j, c j * (nbfField A γ (z s)).2 j < (M - γ) * L s := by
        rw [hL'_split s, hL_eq]; linarith
      exact mul_neg_of_neg_of_pos (sub_neg.mpr hL'_lt) (Real.exp_pos _)
  have hWt_lt : W t < W τ := hW_strictAnti le_rfl ht.le ht
  have hWτ : W τ = 0 := by simp [W, L]
  rw [hWτ] at hWt_lt
  have hLt_neg : L t < 0 := by
    by_contra hnot
    linarith [mul_nonneg (not_lt.mp hnot) (Real.exp_pos (-(M - γ) * t)).le]
  linarith [hybar_le_L t (hτ.trans ht.le)]

private lemma aggInfected_strictAntiOn_of_derivWithin_nonpos_at {ι : Type*} [Fintype ι]
    {g f : ι → ℝ → ℝ} {γ : ℝ} {z₀ : (ι → ℝ) × (ι → ℝ)}
    (hgc1 : ∀ i, ContDiffOn ℝ 1 (g i) (Icc 0 1))
    (hfc1 : ∀ j, ContDiffOn ℝ 1 (f j) (Icc 0 1))
    (hgpos : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, 0 < g i s)
    (hfpos : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, 0 < f j s)
    (hgmono : ∀ i, StrictMonoOn (fun s ↦ s * g i s) (Icc 0 1))
    (hfmono : ∀ j, StrictMonoOn (fun s ↦ s * f j s) (Icc 0 1))
    (hfconc : ∀ j, ConcaveOn ℝ (Icc 0 1) (fun s ↦ s * f j s))
    (hγ : 0 < γ) (hz₀ : z₀ ∈ feasibleSet ι) (hx₀_ne : z₀.1 ≠ 0) (hy₀_ne : z₀.2 ≠ 0)
    {τ₀ : ℝ} (hτ₀ : 0 ≤ τ₀)
    (hderiv : derivWithin (fun t ↦ aggInfected f
      (nbfSolution (localRankOneMatrix g f) γ z₀ t).2) (Ici 0) τ₀ ≤ 0) :
    StrictAntiOn (fun t ↦ aggInfected f (nbfSolution (localRankOneMatrix g f) γ z₀ t).2)
      (Ici τ₀) := by
  set z := nbfSolution (localRankOneMatrix g f) γ z₀
  set ybar : ℝ → ℝ := fun t ↦ aggInfected f (z t).2
  set ybar' : ℝ → ℝ := fun t ↦
    ∑ j, derivWithin (fun s ↦ s * f j s) (Icc 0 1) ((z t).2 j) *
      (nbfField (localRankOneMatrix g f) γ (z t)).2 j
  have hgnn : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ g i s := fun i s hs ↦ (hgpos i s hs).le
  have hfnn : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ f j s := fun j s hs ↦ (hfpos j s hs).le
  have hybar'_eq : ∀ t ≥ 0, derivWithin ybar (Ici 0) t = ybar' t :=
    fun t ht ↦ derivWithin_aggInfected hgc1 hfc1 hgnn hfnn hγ hz₀ ht
  have hybar'_cont : ContinuousOn ybar' (Ici 0) :=
    continuousOn_aggInfectedDeriv hgc1 hfc1 hgnn hfnn hγ hz₀
  have hnonpos_all : ∀ a ≥ τ₀, derivWithin ybar (Ici 0) a ≤ 0 := by
    intro a ha
    by_contra hpos; push Not at hpos
    have ha0 : 0 ≤ a := hτ₀.trans ha
    rw [hybar'_eq a ha0] at hpos
    let S : Set ℝ := {s ∈ Icc τ₀ a | ybar' s ≤ 0}
    have hS_sub : S ⊆ Icc τ₀ a := sep_subset _ _
    have hS_closed : IsClosed S :=
      (hybar'_cont.mono (fun _ (hs : _ ∈ Icc τ₀ a) ↦ hτ₀.trans hs.1)).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Iic
    have hτ₀_mem : τ₀ ∈ S := ⟨⟨le_rfl, ha⟩, by rw [← hybar'_eq τ₀ hτ₀]; exact hderiv⟩
    have hτ_mem : sSup S ∈ S := hS_closed.csSup_mem ⟨τ₀, hτ₀_mem⟩ (bddAbove_Icc.mono hS_sub)
    set τ := sSup S
    have hτ_lt : τ < a := lt_of_le_of_ne hτ_mem.1.2 fun heq ↦ by linarith [heq ▸ hτ_mem.2]
    have hτ0 : 0 ≤ τ := hτ₀.trans hτ_mem.1.1
    have hlt_ybar : ybar a < ybar τ :=
      aggInfected_lt_of_derivWithin_nonpos hgc1 hfc1 hgpos hfpos hgmono hfmono hfconc
        hγ hz₀ hx₀_ne hy₀_ne hτ0 (by rw [hybar'_eq τ hτ0]; exact hτ_mem.2) a hτ_lt
    have hIcc_ge0 : Icc τ a ⊆ Ici 0 := fun _ (hr : _ ∈ Icc τ a) ↦ hτ0.trans hr.1
    have hybar_mono : MonotoneOn ybar (Icc τ a) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := ybar') (convex_Icc τ a) ?_ ?_ ?_
      · exact fun s hs ↦ (hasDerivWithinAt_aggInfected hgc1 hfc1 hgnn hfnn hγ hz₀
          (hIcc_ge0 hs)).continuousWithinAt.mono hIcc_ge0
      · intro s hs; rw [interior_Icc] at hs
        exact (hasDerivWithinAt_aggInfected hgc1 hfc1 hgnn hfnn hγ hz₀
          (hτ0.trans hs.1.le)).mono (interior_subset.trans hIcc_ge0)
      · intro s hs; rw [interior_Icc] at hs
        by_contra hs_le; push Not at hs_le
        have hs_mem : s ∈ S := ⟨⟨hτ_mem.1.1.trans hs.1.le, hs.2.le⟩, hs_le.le⟩
        linarith [le_csSup (bddAbove_Icc.mono hS_sub) hs_mem, hs.1]
    linarith [hybar_mono ⟨le_rfl, hτ_lt.le⟩ ⟨hτ_lt.le, le_rfl⟩ hτ_lt.le]
  intro a ha b _ hab
  exact aggInfected_lt_of_derivWithin_nonpos hgc1 hfc1 hgpos hfpos hgmono hfmono hfconc
    hγ hz₀ hx₀_ne hy₀_ne (hτ₀.trans ha) (hnonpos_all a ha) b hab

/-- **Theorem (Unimodality, Part (i))**: for a local rank-1 `C^1` NBF-SIR system with positive
`g, f` on `[0, 1]`, `StrictMonoOn` of `s ↦ s * g_i(s)` and `s ↦ s * f_j(s)`, `ConcaveOn` of
`s ↦ s * f_j(s)`, `γ > 0`, feasible nonzero initial state `(x₀, y₀)`, if the initial derivative of
`ybar` is nonpositive, then `ybar` is strictly decreasing on `[0, ∞)`. -/
theorem nbf_aggInfected_strictAntiOn_of_deriv_nonpos {ι : Type*} [Fintype ι]
    {g f : ι → ℝ → ℝ} {γ : ℝ} {z₀ : (ι → ℝ) × (ι → ℝ)}
    (hgc1 : ∀ i, ContDiffOn ℝ 1 (g i) (Icc 0 1))
    (hfc1 : ∀ j, ContDiffOn ℝ 1 (f j) (Icc 0 1))
    (hgpos : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, 0 < g i s)
    (hfpos : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, 0 < f j s)
    (hgmono : ∀ i, StrictMonoOn (fun s ↦ s * g i s) (Icc 0 1))
    (hfmono : ∀ j, StrictMonoOn (fun s ↦ s * f j s) (Icc 0 1))
    (hfconc : ∀ j, ConcaveOn ℝ (Icc 0 1) (fun s ↦ s * f j s))
    (hγ : 0 < γ) (hz₀ : z₀ ∈ feasibleSet ι) (hx₀_ne : z₀.1 ≠ 0) (hy₀_ne : z₀.2 ≠ 0)
    (hderiv : derivWithin (fun t ↦ aggInfected f
      (nbfSolution (localRankOneMatrix g f) γ z₀ t).2) (Ici 0) 0 ≤ 0) :
    StrictAntiOn (fun t ↦ aggInfected f (nbfSolution (localRankOneMatrix g f) γ z₀ t).2)
      (Ici 0) :=
  aggInfected_strictAntiOn_of_derivWithin_nonpos_at hgc1 hfc1 hgpos hfpos hgmono hfmono hfconc
    hγ hz₀ hx₀_ne hy₀_ne le_rfl hderiv

/-- **Asymptotic extinction of the aggregate infection curve**: along any global forward solution
of a `C^1` local rank-1 NBF-SIR system with nonnegative `g, f` on `[0, 1]` and `γ > 0`,
`aggInfected f (z t).2 → 0` as `t → +∞`. -/
theorem nbf_aggInfected_tendsto_zero {ι : Type*} [Fintype ι]
    {g f : ι → ℝ → ℝ} {γ : ℝ} {z₀ : (ι → ℝ) × (ι → ℝ)}
    (hgc1 : ∀ i, ContDiffOn ℝ 1 (g i) (Icc 0 1))
    (hfc1 : ∀ j, ContDiffOn ℝ 1 (f j) (Icc 0 1))
    (hg : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ g i s)
    (hf : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ f j s)
    (hγ : 0 < γ) (hz₀ : z₀ ∈ feasibleSet ι) :
    Tendsto (fun t ↦ aggInfected f (nbfSolution (localRankOneMatrix g f) γ z₀ t).2)
      atTop (𝓝 0) := by
  set z := nbfSolution (localRankOneMatrix g f) γ z₀
  have hAc1 := contDiffOn_localRankOneMatrix hgc1 hfc1
  have hAnn := localRankOneMatrix_nonneg hg hf
  have hz_sol := nbfSolution_spec hAc1 hAnn hγ hz₀
  have hy_lim : Tendsto (fun t ↦ (z t).2) atTop (𝓝 0) := nbf_tendsto_zero_snd hAnn hγ hz_sol
  have hterm : ∀ j : ι, Tendsto (fun t ↦ f j ((z t).2 j) * (z t).2 j) atTop (𝓝 0) := fun j ↦ by
    have hyj : Tendsto (fun t ↦ (z t).2 j) atTop (𝓝 0) := (tendsto_pi_nhds.mp hy_lim) j
    have hyj_in : Tendsto (fun t ↦ (z t).2 j) atTop (𝓝[Icc 0 1] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hyj
        (eventually_atTop.mpr ⟨0, fun t ht ↦
          (feasibleSet_subset_unitCube ι (hz_sol.mem_domain ht)).2 j⟩)
    have hfj : Tendsto (fun t ↦ f j ((z t).2 j)) atTop (𝓝 (f j 0)) :=
      ((hfc1 j).continuousOn 0 ⟨le_rfl, zero_le_one⟩).tendsto.comp hyj_in
    simpa only [mul_zero] using hfj.mul hyj
  simpa only [aggInfected_def, Finset.sum_const_zero] using
    tendsto_finsetSum Finset.univ fun j _ ↦ hterm j

/-- **Theorem (Unimodality, Part (ii))**: under the hypotheses of Part (i), if the initial
derivative of `ybar` at `0` is strictly positive, then there exists a unique peak time `tHat > 0`
such that `ybar` is strictly increasing on `[0, tHat]` and strictly decreasing on `[tHat, ∞)`. -/
theorem nbf_aggInfected_unimodal_of_deriv_pos {ι : Type*} [Fintype ι]
    {g f : ι → ℝ → ℝ} {γ : ℝ} {z₀ : (ι → ℝ) × (ι → ℝ)}
    (hgc1 : ∀ i, ContDiffOn ℝ 1 (g i) (Icc 0 1))
    (hfc1 : ∀ j, ContDiffOn ℝ 1 (f j) (Icc 0 1))
    (hgpos : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, 0 < g i s)
    (hfpos : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, 0 < f j s)
    (hgmono : ∀ i, StrictMonoOn (fun s ↦ s * g i s) (Icc 0 1))
    (hfmono : ∀ j, StrictMonoOn (fun s ↦ s * f j s) (Icc 0 1))
    (hfconc : ∀ j, ConcaveOn ℝ (Icc 0 1) (fun s ↦ s * f j s))
    (hγ : 0 < γ) (hz₀ : z₀ ∈ feasibleSet ι) (hx₀_ne : z₀.1 ≠ 0) (hy₀_ne : z₀.2 ≠ 0)
    (hderiv : 0 < derivWithin (fun t ↦ aggInfected f
      (nbfSolution (localRankOneMatrix g f) γ z₀ t).2) (Ici 0) 0) :
    ∃ tHat > 0,
      StrictMonoOn (fun t ↦ aggInfected f (nbfSolution (localRankOneMatrix g f) γ z₀ t).2)
        (Icc 0 tHat) ∧
      StrictAntiOn (fun t ↦ aggInfected f (nbfSolution (localRankOneMatrix g f) γ z₀ t).2)
        (Ici tHat) := by
  set z := nbfSolution (localRankOneMatrix g f) γ z₀
  set ybar : ℝ → ℝ := fun t ↦ aggInfected f (z t).2
  set ybar' : ℝ → ℝ := fun t ↦
    ∑ j, derivWithin (fun s ↦ s * f j s) (Icc 0 1) ((z t).2 j) *
      (nbfField (localRankOneMatrix g f) γ (z t)).2 j
  have hgnn : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ g i s := fun i s hs ↦ (hgpos i s hs).le
  have hfnn : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ f j s := fun j s hs ↦ (hfpos j s hs).le
  have hAc1 := contDiffOn_localRankOneMatrix hgc1 hfc1
  have hAnn := localRankOneMatrix_nonneg hgnn hfnn
  have hz_sol := nbfSolution_spec hAc1 hAnn hγ hz₀
  have hybar'_eq : ∀ t ≥ 0, derivWithin ybar (Ici 0) t = ybar' t :=
    fun t ht ↦ derivWithin_aggInfected hgc1 hfc1 hgnn hfnn hγ hz₀ ht
  have hybar'_cont : ContinuousOn ybar' (Ici 0) :=
    continuousOn_aggInfectedDeriv hgc1 hfc1 hgnn hfnn hγ hz₀
  have hybar0_pos : 0 < ybar 0 := by
    have hz0' : z 0 = z₀ := hz_sol.apply_zero
    rw [show ybar 0 = aggInfected f z₀.2 by simp [ybar, hz0']]
    exact aggInfected_pos_of_pos (fun j ↦ hfpos j _ (feasibleSet_subset_unitCube ι hz₀ |>.2 j))
      (fun j ↦ (feasibleSet_subset_unitCube ι hz₀ |>.2 j).1) hy₀_ne
  have hex_T : ∃ T ≥ 0, ybar' T ≤ 0 := by
    by_contra hno; push Not at hno
    have hmono : MonotoneOn ybar (Ici 0) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := ybar') (convex_Ici 0)
        (fun t ht ↦ (hasDerivWithinAt_aggInfected hgc1 hfc1 hgnn hfnn hγ hz₀ ht).continuousWithinAt)
        (fun t ht ↦ ((hasDerivWithinAt_aggInfected hgc1 hfc1 hgnn hfnn hγ hz₀
          (by rwa [interior_Ici] at ht : (0 : ℝ) < t).le).mono interior_subset))
        (fun t ht ↦ (hno t (by rwa [interior_Ici] at ht : (0 : ℝ) < t).le).le)
    have hlim := nbf_aggInfected_tendsto_zero hgc1 hfc1 hgnn hfnn hγ hz₀
    obtain ⟨T, hT⟩ := (hlim.eventually (gt_mem_nhds hybar0_pos)).exists_forall_of_atTop
    linarith [hT (max T 0) (le_max_left T 0), hmono le_rfl (le_max_right T 0) (le_max_right T 0)]
  obtain ⟨T, hT0, hYT⟩ := hex_T
  let S : Set ℝ := {t ∈ Icc 0 T | ybar' t ≤ 0}
  have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1.1⟩
  have htHat_mem : sInf S ∈ S :=
    ((hybar'_cont.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_Iic).csInf_mem ⟨T, ⟨hT0, le_rfl⟩, hYT⟩ hS_bdd
  set tHat := sInf S
  have htHat_pos : 0 < tHat := lt_of_le_of_ne htHat_mem.1.1 fun heq ↦ by
    have h0 : ybar' 0 ≤ 0 := heq ▸ htHat_mem.2
    rw [← hybar'_eq 0 le_rfl] at h0; linarith
  have hIcc_ge0 : Icc 0 tHat ⊆ Ici 0 := fun _ hs ↦ hs.1
  have hmono : StrictMonoOn ybar (Icc 0 tHat) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (f' := ybar') (convex_Icc 0 tHat)
      (fun t ht ↦ (hasDerivWithinAt_aggInfected hgc1 hfc1 hgnn hfnn hγ hz₀
        (hIcc_ge0 ht)).continuousWithinAt.mono hIcc_ge0) ?_ ?_
    · intro t ht; rw [interior_Icc] at ht
      exact (hasDerivWithinAt_aggInfected hgc1 hfc1 hgnn hfnn hγ hz₀ ht.1.le).mono
        (interior_subset.trans hIcc_ge0)
    · intro t ht; rw [interior_Icc] at ht
      by_contra hnot; push Not at hnot
      linarith [csInf_le hS_bdd ⟨⟨ht.1.le, ht.2.le.trans htHat_mem.1.2⟩, hnot⟩, ht.2]
  have hanti : StrictAntiOn ybar (Ici tHat) :=
    aggInfected_strictAntiOn_of_derivWithin_nonpos_at hgc1 hfc1 hgpos hfpos hgmono hfmono hfconc
      hγ hz₀ hx₀_ne hy₀_ne htHat_pos.le (by rw [hybar'_eq tHat htHat_pos.le]; exact htHat_mem.2)
  exact ⟨tHat, htHat_pos, hmono, hanti⟩

end Unimodality

/-! ## 3. Verification of Behavioral-Feedback and Constant Rank-1 Remarks -/

section Remarks

/-- The behavioral-feedback matrix `feedbackMatrix g α` with `f_j(y) = (1 + α y)⁻¹` (`α ≥ 0`)
and positive nondecreasing `C^1` functions `g_i` on `[0, 1]` satisfies all hypotheses of the
unimodality theorem, yields a force of infection monotone in `x, y` and concave in `y` on `[0, 1]`,
and reduces `aggInfected` to the unweighted sum `∑ j, y j` when `α = 0`. -/
theorem feedbackMatrix_satisfies_theoBary {ι : Type*} [Fintype ι]
    {g : ι → ℝ → ℝ} {α : ℝ}
    (hgc1 : ∀ i, ContDiffOn ℝ 1 (g i) (Icc 0 1))
    (hgpos : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, 0 < g i s)
    (hgmono : ∀ i, MonotoneOn (g i) (Icc 0 1))
    (hα : 0 ≤ α) :
    let f : ι → ℝ → ℝ := fun _ y ↦ (1 + α * y)⁻¹
    (∀ z, feedbackMatrix g α z = localRankOneMatrix g f z) ∧
    (∀ i, ContDiffOn ℝ 1 (g i) (Icc 0 1)) ∧
    (∀ j, ContDiffOn ℝ 1 (f j) (Icc 0 1)) ∧
    (∀ i, ∀ s ∈ Icc (0 : ℝ) 1, 0 < g i s) ∧
    (∀ j, ∀ s ∈ Icc (0 : ℝ) 1, 0 < f j s) ∧
    (∀ i, StrictMonoOn (fun s ↦ s * g i s) (Icc 0 1)) ∧
    (∀ j, StrictMonoOn (fun s ↦ s * f j s) (Icc 0 1)) ∧
    (∀ j, ConcaveOn ℝ (Icc 0 1) (fun s ↦ s * f j s)) ∧
    (∀ i j, ∀ y ∈ Icc (0 : ℝ) 1, MonotoneOn (fun x ↦ forceOfInfection g f i j x y) (Icc 0 1)) ∧
    (∀ i j, ∀ x ∈ Icc (0 : ℝ) 1, MonotoneOn (fun y ↦ forceOfInfection g f i j x y) (Icc 0 1)) ∧
    (∀ i j, ∀ x ∈ Icc (0 : ℝ) 1,
      ConcaveOn ℝ (Icc 0 1) (fun y ↦ forceOfInfection g f i j x y)) ∧
    (α = 0 → ∀ y, aggInfected f y = ∑ j, y j) := by
  intro f
  have hf_den : ∀ y ∈ Icc (0 : ℝ) 1, 0 < 1 + α * y := fun y hy ↦ by linarith [mul_nonneg hα hy.1]
  have hfc1 : ∀ j, ContDiffOn ℝ 1 (f j) (Icc 0 1) := fun _ ↦
    (contDiffOn_const.add (contDiffOn_const.mul contDiffOn_id)).inv
      fun y hy ↦ (hf_den y hy).ne'
  have hfpos : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, 0 < f j s := fun _ s hs ↦ inv_pos.mpr (hf_den s hs)
  have hxg_mono : ∀ i, StrictMonoOn (fun s ↦ s * g i s) (Icc 0 1) := fun i s₁ hs₁ s₂ hs₂ h12 ↦
    calc s₁ * g i s₁ < s₂ * g i s₁ := mul_lt_mul_of_pos_right h12 (hgpos i s₁ hs₁)
      _ ≤ s₂ * g i s₂ := mul_le_mul_of_nonneg_left (hgmono i hs₁ hs₂ h12.le) hs₂.1
  have hyf_mono : ∀ j, StrictMonoOn (fun s ↦ s * f j s) (Icc 0 1) :=
    fun _ s₁ hs₁ s₂ hs₂ h12 ↦ by
      change s₁ * (1 + α * s₁)⁻¹ < s₂ * (1 + α * s₂)⁻¹
      rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_lt_div_iff₀ (hf_den s₁ hs₁) (hf_den s₂ hs₂)]
      linarith
  have hyf_conc : ∀ j, ConcaveOn ℝ (Icc 0 1) (fun s ↦ s * f j s) := fun j ↦ by
    let ψ : ℝ → ℝ := fun s ↦ s * (1 + α * s)⁻¹
    have hψ_deriv : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt ψ ((1 + α * s) ^ 2)⁻¹ s := fun s hs ↦ by
      have hden : 1 + α * s ≠ 0 := (hf_den s (Ioo_subset_Icc_self hs)).ne'
      have hd2 : HasDerivAt (fun r : ℝ ↦ 1 + α * r) α s := by
        simpa using ((hasDerivAt_id' s).const_mul α).const_add 1
      have hdiv : HasDerivAt (fun r : ℝ ↦ r / (1 + α * r))
          ((1 * (1 + α * s) - s * α) / (1 + α * s) ^ 2) s := (hasDerivAt_id' s).div hd2 hden
      have hfun : (fun r ↦ r / (1 + α * r)) = ψ := by ext r; simp [ψ, div_eq_mul_inv]
      rw [hfun] at hdiv; refine hdiv.congr_deriv ?_; field_simp [hden]; ring
    refine AntitoneOn.concaveOn_of_deriv (convex_Icc 0 1)
      (continuousOn_id.mul (hfc1 j).continuousOn)
      (by rw [interior_Icc]
          exact fun s hs ↦ (hψ_deriv s hs).differentiableAt.differentiableWithinAt) ?_
    rw [interior_Icc]; intro s₁ hs₁ s₂ hs₂ h12
    rw [(hψ_deriv s₁ hs₁).deriv, (hψ_deriv s₂ hs₂).deriv]
    have hd₁ := hf_den s₁ (Ioo_subset_Icc_self hs₁)
    have hd₂ := hf_den s₂ (Ioo_subset_Icc_self hs₂)
    exact inv_anti₀ (sq_pos_of_pos hd₁) (sq_le_sq' (by linarith) (by nlinarith))
  refine ⟨fun z ↦ feedbackMatrix_eq_localRankOneMatrix g α z, hgc1, hfc1, hgpos, hfpos, hxg_mono,
    hyf_mono, hyf_conc, ?_, ?_, ?_, ?_⟩
  · intro i j y hy x₁ hx₁ x₂ hx₂ h12
    exact mul_le_mul_of_nonneg_right ((hxg_mono i).monotoneOn hx₁ hx₂ h12)
      (mul_nonneg (hfpos j y hy).le hy.1)
  · intro i j x hx y₁ hy₁ y₂ hy₂ h12
    simpa [forceOfInfection_def, mul_comm (f j _)] using mul_le_mul_of_nonneg_left
      ((hyf_mono j).monotoneOn hy₁ hy₂ h12) (mul_nonneg hx.1 (hgpos i x hx).le)
  · intro i j x hx
    have hsmul : ConcaveOn ℝ (Icc 0 1) (fun y ↦ (x * g i x) * (y * f j y)) := by
      simpa only [smul_eq_mul] using (hyf_conc j).smul (mul_nonneg hx.1 (hgpos i x hx).le)
    exact hsmul.congr fun y _ ↦ by simp [forceOfInfection_def, mul_comm (f j y) y]
  · intro hα0 y; subst hα0; simp [aggInfected_def, f]

/-- Constant positive rank-1 matrix `a bᵀ` (`g i _ = a i > 0`, `f j _ = b j > 0`) satisfies
all hypotheses of the unimodality theorem. -/
theorem constRankOne_satisfies_theoBary {ι : Type*}
    {a b : ι → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) :
    let g : ι → ℝ → ℝ := fun i _ ↦ a i
    let f : ι → ℝ → ℝ := fun j _ ↦ b j
    (∀ i, ContDiffOn ℝ 1 (g i) (Icc 0 1)) ∧
    (∀ j, ContDiffOn ℝ 1 (f j) (Icc 0 1)) ∧
    (∀ i, ∀ s ∈ Icc (0 : ℝ) 1, 0 < g i s) ∧
    (∀ j, ∀ s ∈ Icc (0 : ℝ) 1, 0 < f j s) ∧
    (∀ i, StrictMonoOn (fun s ↦ s * g i s) (Icc 0 1)) ∧
    (∀ j, StrictMonoOn (fun s ↦ s * f j s) (Icc 0 1)) ∧
    (∀ j, ConcaveOn ℝ (Icc 0 1) (fun s ↦ s * f j s)) := by
  refine ⟨fun _ ↦ contDiffOn_const, fun _ ↦ contDiffOn_const, fun i _ _ ↦ ha i,
    fun j _ _ ↦ hb j, fun i s₁ _ s₂ _ h12 ↦ mul_lt_mul_of_pos_right h12 (ha i),
    fun j s₁ _ s₂ _ h12 ↦ mul_lt_mul_of_pos_right h12 (hb j),
    fun j ↦ ⟨convex_Icc 0 1, fun x _ y _ a₁ a₂ _ _ _ ↦ by simp only [smul_eq_mul]; linarith⟩⟩

end Remarks

/-! ## 4. Source Discrepancy Disproofs, Sharpness, and Repaired Witnesses -/

section ErrataAndSharpness

private lemma antitoneOn_derivWithin_nonpos {f : ℝ → ℝ} {a x : ℝ}
    (hanti : AntitoneOn f (Ici a)) (hax : a ≤ x) (hx0 : 0 ≤ x)
    (hf : DifferentiableWithinAt ℝ f (Ici 0) x) :
    derivWithin f (Ici 0) x ≤ 0 := by
  have hd : HasDerivWithinAt f (derivWithin f (Ici 0) x) (Ioi x) x :=
    hf.hasDerivWithinAt.mono fun _ ht ↦ hx0.trans (le_of_lt ht)
  have hsl := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hd
  refine le_of_tendsto hsl (eventually_nhdsWithin_of_forall fun t (ht : x < t) ↦ ?_)
  rw [slope_def_field]
  exact div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (hanti hax (hax.trans ht.le) ht.le)) (sub_nonneg.mpr ht.le)

private lemma monotoneOn_Icc_derivWithin_nonneg_zero {f : ℝ → ℝ} {b : ℝ}
    (hmono : MonotoneOn f (Icc 0 b)) (hb : 0 < b)
    (hf : DifferentiableWithinAt ℝ f (Ici 0) 0) :
    0 ≤ derivWithin f (Ici 0) 0 := by
  have hd : HasDerivWithinAt f (derivWithin f (Ici 0) 0) (Ioo 0 b) 0 :=
    hf.hasDerivWithinAt.mono fun _ ht ↦ ht.1.le
  have hsl : Tendsto (slope f 0) (𝓝[Ioo 0 b] 0) (𝓝 (derivWithin f (Ici 0) 0)) := by
    have heq : Ioo 0 b \ {0} = Ioo 0 b := by ext t; simp
    simpa [heq] using (hasDerivWithinAt_iff_tendsto_slope).mp hd
  have hnb : (𝓝[Ioo (0 : ℝ) b] 0).NeBot := by
    rw [nhdsWithin_Ioo_eq_nhdsGT hb]; infer_instance
  refine ge_of_tendsto hsl (eventually_nhdsWithin_of_forall fun t ht ↦ ?_)
  rw [slope_def_field]
  exact div_nonneg (sub_nonneg.mpr (hmono ⟨le_rfl, hb.le⟩ ⟨ht.1.le, ht.2.le⟩ ht.1.le))
    (sub_nonneg.mpr ht.1.le)

private lemma mvt_le_of_deriv_le {u u' : ℝ → ℝ} {a b : ℝ} (C : ℝ) (hab : a ≤ b)
    (hu : ∀ t ∈ Icc a b, HasDerivWithinAt u (u' t) (Ici a) t)
    (hle : ∀ s ∈ Ioo a b, u' s ≤ C) :
    u b - u a ≤ C * (b - a) := by
  have hcont : ContinuousOn u (Icc a b) :=
    fun t ht ↦ (hu t ht).continuousWithinAt.mono Icc_subset_Ici_self
  have hdiff : DifferentiableOn ℝ u (interior (Icc a b)) := fun t ht ↦ by
    rw [interior_Icc] at ht
    exact (hu t ⟨ht.1.le, ht.2.le⟩).differentiableWithinAt.mono
      (interior_subset.trans Icc_subset_Ici_self)
  have hderiv : ∀ s ∈ interior (Icc a b), deriv u s ≤ C := fun s hs ↦ by
    rw [interior_Icc] at hs
    rw [(hu s ⟨hs.1.le, hs.2.le⟩).hasDerivAt (Ici_mem_nhds hs.1) |>.deriv]
    exact hle s hs
  exact (convex_Icc a b).image_sub_le_mul_sub_of_deriv_le hcont hdiff hderiv
    a ⟨le_rfl, hab⟩ b ⟨hab, le_rfl⟩ hab

private lemma mvt_ge_of_le_deriv {u u' : ℝ → ℝ} {a b : ℝ} (C : ℝ) (hab : a ≤ b)
    (hu : ∀ t ∈ Icc a b, HasDerivWithinAt u (u' t) (Ici a) t)
    (hge : ∀ s ∈ Ioo a b, C ≤ u' s) :
    C * (b - a) ≤ u b - u a := by
  have hle := mvt_le_of_deriv_le (-C) hab (u := fun t ↦ -u t) (u' := fun t ↦ -u' t)
    (fun t ht ↦ (hu t ht).neg) (fun s hs ↦ neg_le_neg (hge s hs))
  linarith

/-- **Non-strict monotonicity counterexample**: with `ι = Fin 1`, `γ = 1`, `f _ _ = 1`,
`g _ x = if x ≤ 1 / 2 then 4 - 4 * x else 1 / x`, and `z₀ = (fun _ ↦ 3 / 4, fun _ ↦ 1 / 4)`,
`g` is `C^1` and strictly positive on `[0, 1]`, `s ↦ s * g 0 s` is `MonotoneOn` (not strictly
increasing) on `[0, 1]`, `f` satisfies all unimodality hypotheses, `z₀` is feasible and nonzero in
both components, and `derivWithin ybar (Ici 0) 0 = 0 ≤ 0`, yet `ybar t = 1 / 4` for all
`t ∈ [0, 1 / 2]`, so `ybar` is not strictly decreasing on `[0, ∞)`. -/
theorem theoBary_monotoneOn_counterexample :
    let g : Fin 1 → ℝ → ℝ := fun _ x ↦ if x ≤ 1 / 2 then 4 - 4 * x else 1 / x
    let f : Fin 1 → ℝ → ℝ := fun _ _ ↦ 1
    let z₀ : (Fin 1 → ℝ) × (Fin 1 → ℝ) := (fun _ ↦ 3 / 4, fun _ ↦ 1 / 4)
    let z := nbfSolution (localRankOneMatrix g f) 1 z₀
    let ybar := fun t ↦ aggInfected f (z t).2
    (∀ i, ContDiffOn ℝ 1 (g i) (Icc 0 1)) ∧
    (∀ i, ∀ s ∈ Icc (0 : ℝ) 1, 0 < g i s) ∧
    (∀ i, MonotoneOn (fun s ↦ s * g i s) (Icc 0 1)) ∧
    (∀ j, ContDiffOn ℝ 1 (f j) (Icc 0 1)) ∧
    (∀ j, ∀ s ∈ Icc (0 : ℝ) 1, 0 < f j s) ∧
    (∀ j, StrictMonoOn (fun s ↦ s * f j s) (Icc 0 1)) ∧
    (∀ j, ConcaveOn ℝ (Icc 0 1) (fun s ↦ s * f j s)) ∧
    z₀ ∈ feasibleSet (Fin 1) ∧ z₀.1 ≠ 0 ∧ z₀.2 ≠ 0 ∧
    derivWithin ybar (Ici 0) 0 = 0 ∧
    (∀ t ∈ Icc (0 : ℝ) (1 / 2), ybar t = 1 / 4) ∧
    ¬ StrictAntiOn ybar (Ici 0) := by
  intro g f z₀ z ybar
  have hgpos : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, 0 < g i s := fun _ s hs ↦ by
    dsimp [g]; split_ifs with h
    · linarith
    · exact one_div_pos.mpr (by linarith [not_le.mp h])
  have hgc1 : ∀ i, ContDiffOn ℝ 1 (g i) (Icc 0 1) := fun _ ↦ by
    let g' : ℝ → ℝ := fun x ↦ if x ≤ 1 / 2 then -4 else -(x ^ 2)⁻¹
    have hd_all : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt (g 0) (g' x) x := fun x hx ↦ by
      rcases lt_trichotomy x (1 / 2) with hlt | rfl | hgt
      · have hev : g 0 =ᶠ[𝓝 x] fun r ↦ 4 - 4 * r := by
          filter_upwards [Iio_mem_nhds hlt] with r (hr : r < 1 / 2)
          dsimp only [g]; rw [ite_eq_left hr.le]
        have hd : HasDerivAt (fun r : ℝ ↦ 4 - 4 * r) (-4) x := by
          simpa using ((hasDerivAt_id' x).const_mul 4).const_sub 4
        have hg' : g' x = -4 := by dsimp only [g']; rw [ite_eq_left hlt.le]
        rw [hg']; exact hd.congr_of_eventuallyEq hev
      · have hleft : HasDerivWithinAt (g 0) (-4) (Iic (1 / 2)) (1 / 2) := by
          have hd : HasDerivAt (fun r : ℝ ↦ 4 - 4 * r) (-4) (1 / 2) := by
            simpa using ((hasDerivAt_id' (1 / 2 : ℝ)).const_mul 4).const_sub 4
          exact hd.hasDerivWithinAt.congr
            (fun r (hr : r ≤ 1 / 2) ↦ by dsimp only [g]; rw [ite_eq_left hr])
            (by dsimp only [g]; rw [ite_eq_left le_rfl])
        have hright : HasDerivWithinAt (g 0) (-4) (Ici (1 / 2)) (1 / 2) := by
          have hd' : HasDerivAt (fun r : ℝ ↦ r⁻¹) (-4) (1 / 2) := by
            convert hasDerivAt_inv (by norm_num : (1 / 2 : ℝ) ≠ 0) using 1; norm_num
          refine hd'.hasDerivWithinAt.congr (fun r (hr : 1 / 2 ≤ r) ↦ ?_)
            (by dsimp only [g]; rw [ite_eq_left le_rfl]; norm_num)
          rcases eq_or_lt_of_le hr with rfl | hgt
          · dsimp only [g]; rw [ite_eq_left le_rfl]; norm_num
          · dsimp only [g]; rw [ite_eq_right (not_le.mpr hgt), one_div]
        have h_univ : HasDerivWithinAt (g 0) (-4) univ (1 / 2) := by
          simpa only [Iic_union_Ici] using hleft.union hright
        have hg' : g' (1 / 2) = -4 := by dsimp only [g']; rw [ite_eq_left le_rfl]
        rw [hg']; exact hasDerivWithinAt_univ.mp h_univ
      · have hev : g 0 =ᶠ[𝓝 x] fun r ↦ r⁻¹ := by
          filter_upwards [Ioi_mem_nhds hgt] with r (hr : 1 / 2 < r)
          dsimp only [g]; rw [ite_eq_right (not_le.mpr hr), one_div]
        have hd := (hasDerivAt_inv (by linarith : x ≠ 0)).congr_of_eventuallyEq hev
        have hg' : g' x = -(x ^ 2)⁻¹ := by dsimp only [g']; rw [ite_eq_right (not_le.mpr hgt)]
        rw [hg']; exact hd
    have hg'_cont : ContinuousOn g' (Icc 0 1) := by
      have h1 : ContinuousOn g' (Icc 0 (1 / 2)) :=
        continuousOn_const.congr fun x hx ↦ by dsimp only [g']; rw [ite_eq_left hx.2]
      have h2 : ContinuousOn g' (Icc (1 / 2) 1) := by
        have hc : ContinuousOn (fun x : ℝ ↦ -(x ^ 2)⁻¹) (Icc (1 / 2) 1) :=
          ((continuousOn_pow 2).inv₀ fun x hx ↦ by positivity [hx.1]).neg
        refine hc.congr fun x hx ↦ ?_
        rcases eq_or_lt_of_le hx.1 with rfl | hgt
        · dsimp only [g']; rw [ite_eq_left le_rfl]; norm_num
        · dsimp only [g']; rw [ite_eq_right (not_le.mpr hgt)]
      have hU := h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
      rwa [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)] at hU
    rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc zero_lt_one)]
    exact ⟨fun x hx ↦ (hd_all x hx).differentiableAt.differentiableWithinAt,
      hg'_cont.congr fun x hx ↦
        (hd_all x hx).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)⟩
  have hgmono : ∀ i, MonotoneOn (fun s ↦ s * g i s) (Icc 0 1) := fun i s₁ _ s₂ _ h12 ↦ by
    fin_cases i
    have hval : ∀ s, s ≤ 1 / 2 → s * g 0 s = 1 - (2 * s - 1) ^ 2 := fun s hs ↦ by
      dsimp only [g]; rw [ite_eq_left hs]; ring
    have hval' : ∀ s, 1 / 2 < s → s * g 0 s = 1 := fun s hs ↦ by
      have hs0 : s ≠ 0 := by linarith
      dsimp only [g]; rw [ite_eq_right (not_le.mpr hs), mul_one_div_cancel hs0]
    by_cases h1 : s₁ ≤ 1 / 2 <;> by_cases h2 : s₂ ≤ 1 / 2
    · dsimp only; rw [hval s₁ h1, hval s₂ h2]; nlinarith
    · dsimp only; rw [hval s₁ h1, hval' s₂ (not_le.mp h2)]; nlinarith [sq_nonneg (2 * s₁ - 1)]
    · linarith
    · dsimp only; rw [hval' s₁ (not_le.mp h1), hval' s₂ (not_le.mp h2)]
  have hfc1 : ∀ j, ContDiffOn ℝ 1 (f j) (Icc 0 1) := fun _ ↦ contDiffOn_const
  have hfpos : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, 0 < f j s := fun _ _ _ ↦ zero_lt_one
  have hfmono : ∀ j, StrictMonoOn (fun s ↦ s * f j s) (Icc 0 1) :=
    fun _ s₁ _ s₂ _ h12 ↦ by simpa [f] using h12
  have hfconc : ∀ j, ConcaveOn ℝ (Icc 0 1) (fun s ↦ s * f j s) := fun _ ↦
    ⟨convex_Icc 0 1, fun x _ y _ a b _ _ _ ↦ by simp only [f, smul_eq_mul]; linarith⟩
  have hz₀ : z₀ ∈ feasibleSet (Fin 1) :=
    ⟨⟨fun _ ↦ ⟨by norm_num, by norm_num⟩, fun _ ↦ ⟨by norm_num, by norm_num⟩⟩,
     fun _ ↦ by norm_num⟩
  have hAc1 := contDiffOn_localRankOneMatrix hgc1 hfc1
  have hAnn := localRankOneMatrix_nonneg (fun i s hs ↦ (hgpos i s hs).le)
    (fun j s hs ↦ (hfpos j s hs).le)
  have hz_sol := nbfSolution_spec hAc1 hAnn zero_lt_one hz₀
  let w : ℝ → (Fin 1 → ℝ) × (Fin 1 → ℝ) := fun t ↦ (fun _ ↦ 3 / 4 - t / 4, fun _ ↦ 1 / 4)
  have hw_sol : ODE.IsLocalForwardODESol (nbfField (localRankOneMatrix g f) 1)
      (feasibleSet (Fin 1)) z₀ (1 / 2) w := by
    refine ⟨by norm_num, by ext i <;> simp [w, z₀], fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · refine ⟨⟨fun _ ↦ ?_, fun _ ↦ ⟨by norm_num, by norm_num⟩⟩, fun _ ↦ ?_⟩
      · dsimp [w]; constructor <;> linarith [ht.1, ht.2]
      · dsimp [w]; linarith [ht.1, ht.2]
    · have hxt : 1 / 2 < 3 / 4 - t / 4 := by linarith [ht.2]
      have hx0' : 3 / 4 - t / 4 ≠ 0 := by linarith
      have hx_g : (3 / 4 - t / 4) * g 0 (3 / 4 - t / 4) = 1 := by
        dsimp only [g]; rw [ite_eq_right (not_le.mpr hxt), mul_one_div_cancel hx0']
      have hfield : nbfField (localRankOneMatrix g f) 1 (w t) =
          (fun _ ↦ -(1 / 4 : ℝ), fun _ ↦ 0) := by
        ext i
        · fin_cases i; rw [nbfField_localRankOne_fst_apply]; simp [w, aggInfected_def, f, hx_g]
        · fin_cases i; rw [nbfField_localRankOne_snd_apply]; simp [w, aggInfected_def, f, hx_g]
      rw [hfield]
      have hd := (((hasDerivAt_id' t).smul_const ((fun _ : Fin 1 ↦ -(1 / 4 : ℝ)),
        (fun _ : Fin 1 ↦ (0 : ℝ)))).const_add ((fun _ : Fin 1 ↦ (3 / 4 : ℝ)),
        (fun _ : Fin 1 ↦ (1 / 4 : ℝ)))).hasDerivWithinAt (s := Icc 0 (1 / 2))
      refine (hd.congr_deriv ?_).congr (fun s _ ↦ ?_) ?_
      · ext i <;> simp
      · ext i <;> simp [w, sub_eq_add_neg]; ring
      · ext i <;> simp [w, sub_eq_add_neg]; ring
  obtain ⟨K, hK⟩ := lipschitzOnWith_nbfField (γ := (1 : ℝ)) hAc1
  have hloc : LocallyLipschitzOn (feasibleSet (Fin 1)) (nbfField (localRankOneMatrix g f) 1) :=
    fun _ _ ↦ ⟨K, unitCube (Fin 1),
      nhdsWithin_mono _ (feasibleSet_subset_unitCube (Fin 1)) self_mem_nhdsWithin, hK⟩
  have heq_w : EqOn z w (Icc 0 (1 / 2)) :=
    ODE.eqOn_Icc_of_locallyLipschitzOn hloc (hz_sol.restrict_Icc (by norm_num)) hw_sol
  have hybar_eq : ∀ t ∈ Icc (0 : ℝ) (1 / 2), ybar t = 1 / 4 := fun t ht ↦ by
    simp [ybar, aggInfected_def, f, heq_w ht, w]
  have hderiv0 : derivWithin ybar (Ici 0) 0 = 0 := by
    have hconst : HasDerivWithinAt (fun _ : ℝ ↦ (1 / 4 : ℝ)) 0 (Ici 0) 0 :=
      (hasDerivAt_const (0 : ℝ) (1 / 4 : ℝ)).hasDerivWithinAt
    have hsub : Icc (0 : ℝ) (1 / 2) ∈ 𝓝[Ici (0 : ℝ)] 0 :=
      mem_of_superset (inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
        fun _ hs ↦ ⟨hs.1, hs.2.le⟩
    have hev : (fun _ : ℝ ↦ (1 / 4 : ℝ)) =ᶠ[𝓝[Ici 0] 0] ybar :=
      Eventually.mono hsub fun t ht ↦ (hybar_eq t ht).symm
    exact (hconst.congr_of_eventuallyEq hev.symm (hybar_eq 0 ⟨le_rfl, by norm_num⟩)).derivWithin
      (uniqueDiffOn_Ici 0 0 le_rfl)
  have hnot_anti : ¬ StrictAntiOn ybar (Ici 0) := fun hanti ↦ by
    have hlt := hanti (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2)
    rw [hybar_eq 0 ⟨le_rfl, by norm_num⟩, hybar_eq (1 / 2) ⟨by norm_num, le_rfl⟩] at hlt
    exact lt_irrefl _ hlt
  exact ⟨hgc1, hgpos, hgmono, hfc1, hfpos, hfmono, hfconc, hz₀,
    Function.ne_iff.mpr ⟨0, by norm_num [z₀]⟩, Function.ne_iff.mpr ⟨0, by norm_num [z₀]⟩,
    hderiv0, hybar_eq, hnot_anti⟩

/-- Smooth witness showing that `StrictMonoOn (fun x ↦ x * g x) (Icc 0 1)` with `g > 0` and
`ContDiffOn ℝ ⊤ g (Icc 0 1)` does not imply `0 < deriv (fun x ↦ x * g x) x` everywhere on `[0, 1]`:
for `g x = (64 / 27) * (x ^ 2 - (9 / 4) * x + 27 / 16)`, the derivative of `x * g x` vanishes
at `x = 3 / 4`. -/
theorem theoBary_zero_deriv_smooth_witness :
    let g : ℝ → ℝ := fun x ↦ (64 / 27) * (x ^ 2 - (9 / 4) * x + 27 / 16)
    ContDiffOn ℝ ⊤ g (Icc 0 1) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, 0 < g x) ∧
    StrictMonoOn (fun x ↦ x * g x) (Icc 0 1) ∧
    deriv (fun x ↦ x * g x) (3 / 4) = 0 := by
  intro g
  have hpoly : ContDiff ℝ ⊤ g :=
    contDiff_const.mul (((contDiff_id.pow 2).sub (contDiff_const.mul contDiff_id)).add
      contDiff_const)
  have hpos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < g x := fun x _ ↦ by
    have hid : g x = (64 / 27) * ((x - 9 / 8) ^ 2 + 27 / 64) := by dsimp [g]; ring
    rw [hid]; nlinarith [sq_nonneg (x - 9 / 8)]
  have hid_mul : (fun x : ℝ ↦ x * g x) = fun x : ℝ ↦ (64 / 27) * (x - 3 / 4) ^ 3 + 1 := by
    ext x; dsimp [g]; ring
  have hmono : StrictMonoOn (fun x ↦ x * g x) (Icc 0 1) := by
    rw [hid_mul]; intro x _ y _ hxy
    have hpow := (by decide : Odd 3).strictMono_pow (by linarith : x - 3 / 4 < y - 3 / 4)
    linarith
  have hderiv : deriv (fun x ↦ x * g x) (3 / 4) = 0 := by
    rw [hid_mul]
    have hd : HasDerivAt (fun x : ℝ ↦ (64 / 27) * (x - 3 / 4) ^ 3 + 1)
        ((64 / 27) * (3 * (3 / 4 - 3 / 4) ^ 2 * 1)) (3 / 4) := by
      have hp := (((hasDerivAt_id' (3 / 4 : ℝ)).sub_const (3 / 4)).pow 3).const_mul (64 / 27 : ℝ)
      simpa using hp.add_const 1
    simp [hd.deriv]
  exact ⟨hpoly.contDiffOn, hpos, hmono, hderiv⟩

/-- Sharpness of the `StrictMonoOn` hypothesis: with `ι = Fin 1`, `γ = 1`, `f _ _ = 1`,
`g _ x = 11 / 2 - 5 * x` (strictly positive and `C^∞` on `[0, 1]`, but `x * g 0 x` fails to be
monotone), starting at `z₀ = (fun _ ↦ 88 / 100, fun _ ↦ 12 / 100)` yields
`derivWithin ybar (Ici 0) 0 < 0` and `0 < derivWithin ybar (Ici 0) (1 / 2)`, so
`¬ StrictAntiOn ybar (Ici 0)`. -/
theorem theoBary_strictMono_sharpness :
    let g : Fin 1 → ℝ → ℝ := fun _ x ↦ 11 / 2 - 5 * x
    let f : Fin 1 → ℝ → ℝ := fun _ _ ↦ 1
    let z₀ : (Fin 1 → ℝ) × (Fin 1 → ℝ) := (fun _ ↦ 88 / 100, fun _ ↦ 12 / 100)
    let z := nbfSolution (localRankOneMatrix g f) 1 z₀
    let ybar := fun t ↦ aggInfected f (z t).2
    (∀ i, ContDiffOn ℝ 1 (g i) (Icc 0 1)) ∧
    (∀ i, ∀ s ∈ Icc (0 : ℝ) 1, 0 < g i s) ∧
    z₀ ∈ feasibleSet (Fin 1) ∧
    derivWithin ybar (Ici 0) 0 < 0 ∧
    0 < derivWithin ybar (Ici 0) (1 / 2) ∧
    ¬ StrictAntiOn ybar (Ici 0) := by
  intro g f z₀ z ybar
  have hgc1 : ∀ i, ContDiffOn ℝ 1 (g i) (Icc 0 1) :=
    fun _ ↦ contDiffOn_const.sub (contDiffOn_const.mul contDiffOn_id)
  have hfc1 : ∀ j, ContDiffOn ℝ 1 (f j) (Icc 0 1) := fun _ ↦ contDiffOn_const
  have hgpos : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, 0 < g i s := fun _ s hs ↦ by dsimp [g]; linarith [hs.2]
  have hfpos : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, 0 < f j s := fun _ _ _ ↦ zero_lt_one
  have hgnn : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ g i s := fun i s hs ↦ (hgpos i s hs).le
  have hfnn : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ f j s := fun j s hs ↦ (hfpos j s hs).le
  have hz₀ : z₀ ∈ feasibleSet (Fin 1) :=
    ⟨⟨fun _ ↦ ⟨by norm_num, by norm_num⟩, fun _ ↦ ⟨by norm_num, by norm_num⟩⟩,
     fun _ ↦ by norm_num⟩
  have hAc1 := contDiffOn_localRankOneMatrix hgc1 hfc1
  have hAnn := localRankOneMatrix_nonneg hgnn hfnn
  have hz_sol := nbfSolution_spec hAc1 hAnn zero_lt_one hz₀
  let x : ℝ → ℝ := fun t ↦ (z t).1 0
  let y : ℝ → ℝ := fun t ↦ (z t).2 0
  have hybar_eq : ∀ t, ybar t = y t := fun t ↦ by simp [ybar, aggInfected_def, f, y]
  have hx_deriv : ∀ t ≥ 0, HasDerivWithinAt x (-(x t * (11 / 2 - 5 * x t) * y t)) (Ici 0) t :=
    fun t ht ↦ by
      have hd := hasDerivWithinAt_proj_fst (hz_sol.hasDerivWithinAt ht) 0
      rw [nbfField_localRankOne_fst_apply] at hd; simpa [x, y, g, aggInfected_def, f] using hd
  have hy_deriv : ∀ t ≥ 0, HasDerivWithinAt y (x t * (11 / 2 - 5 * x t) * y t - y t) (Ici 0) t :=
    fun t ht ↦ by
      have hd := hasDerivWithinAt_proj_snd (hz_sol.hasDerivWithinAt ht) 0
      rw [nbfField_localRankOne_snd_apply] at hd; simpa [x, y, g, aggInfected_def, f] using hd
  have hy0 : y 0 = 12 / 100 := by simp [y, z, hz_sol.apply_zero, z₀]
  have hx0 : x 0 = 88 / 100 := by simp [x, z, hz_sol.apply_zero, z₀]
  have hderiv0 : derivWithin ybar (Ici 0) 0 < 0 := by
    have hd : HasDerivWithinAt ybar (x 0 * (11 / 2 - 5 * x 0) * y 0 - y 0) (Ici 0) 0 :=
      (hy_deriv 0 le_rfl).congr (fun t _ ↦ hybar_eq t) (hybar_eq 0)
    rw [hd.derivWithin (uniqueDiffOn_Ici 0 0 le_rfl), hx0, hy0]; norm_num
  have hexp_half : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have hy_low : ∀ t ∈ Icc (0 : ℝ) (1 / 2), 6 / 100 ≤ y t := fun t ht ↦ by
    have hge := nbf_y_ge_mul_exp_neg hAnn hz_sol 0 ht.1
    rw [show z₀.2 0 = 12 / 100 by simp [z₀], neg_one_mul] at hge
    have hexp_t := hexp_half.trans (Real.exp_le_exp.mpr (neg_le_neg ht.2))
    have hmul := mul_le_mul_of_nonneg_left hexp_t (by norm_num : (0 : ℝ) ≤ 12 / 100)
    change 6 / 100 ≤ y t; linarith
  have hx_half_lt : x (1 / 2) < 86 / 100 := by
    by_contra hnot; push Not at hnot
    have hx_anti : AntitoneOn x (Ici 0) := nbf_x_antitoneOn hAnn hz_sol 0
    have hmvt := mvt_le_of_deriv_le (-(968 / 1000 : ℝ) * (6 / 100)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (fun t ht ↦ hx_deriv t ht.1) fun t ht ↦ by
        have hlo : 86 / 100 ≤ x t := hnot.trans (hx_anti ht.1.le (by norm_num) ht.2.le)
        have hhi : x t ≤ 88 / 100 := by simpa [hx0] using hx_anti le_rfl ht.1.le ht.1.le
        have hpoly : (968 / 1000 : ℝ) ≤ x t * (11 / 2 - 5 * x t) := by nlinarith
        have hyt := hy_low t ⟨ht.1.le, ht.2.le⟩
        nlinarith
    linarith [hmvt, hx0]
  have hy_up : ∀ t ∈ Icc (0 : ℝ) (1 / 2), y t ≤ 24 / 100 := fun t ht ↦ by
    have hIcc : Icc (0 : ℝ) (1 / 2) ⊆ Ici 0 := fun _ hr ↦ hr.1
    have hgr := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (V := y)
      (V' := fun s ↦ x s * (11 / 2 - 5 * x s) * y s - y s) (a := 0) (b := 1 / 2)
      (lam := -(41 / 80))
      (fun s hs ↦ (hy_deriv s hs.1).continuousWithinAt.mono hIcc)
      (fun s hs ↦ (hy_deriv s hs.1).mono (Ici_subset_Ici.mpr hs.1))
      (fun s hs ↦ by
        have hys : 0 ≤ y s :=
          (feasibleSet_subset_unitCube (Fin 1) (hz_sol.mem_domain hs.1)).2 0 |>.1
        have hbd : x s * (11 / 2 - 5 * x s) ≤ 121 / 80 := by nlinarith [sq_nonneg (x s - 11 / 20)]
        linarith [mul_le_mul_of_nonneg_right hbd hys]) ht
    have hexp_half_up : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hprod : Real.exp (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ)) = 1 := by
        rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hexp_le : Real.exp (-(-(41 / 80 : ℝ) * (t - 0))) ≤ 2 :=
      (Real.exp_le_exp.mpr (by linarith [ht.1, ht.2])).trans hexp_half_up
    have hmul : y 0 * Real.exp (-(-(41 / 80 : ℝ) * (t - 0))) ≤ (12 / 100 : ℝ) * 2 := by
      rw [hy0]; exact mul_le_mul_of_nonneg_left hexp_le (by norm_num)
    linarith
  have hx_half_gt : (1 / 2 : ℝ) < x (1 / 2) := by
    have hmvt := mvt_ge_of_le_deriv (-(121 / 80 : ℝ) * (24 / 100)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (fun t ht ↦ hx_deriv t ht.1) fun t ht ↦ by
        have hys : 0 ≤ y t :=
          (feasibleSet_subset_unitCube (Fin 1) (hz_sol.mem_domain ht.1.le)).2 0 |>.1
        have hbd : x t * (11 / 2 - 5 * x t) ≤ 121 / 80 := by nlinarith [sq_nonneg (x t - 11 / 20)]
        have h1 := mul_le_mul_of_nonneg_right hbd hys
        have hyt := hy_up t ⟨ht.1.le, ht.2.le⟩
        linarith
    linarith [hmvt, hx0]
  have hderiv_half : 0 < derivWithin ybar (Ici 0) (1 / 2) := by
    have hd : HasDerivWithinAt ybar (x (1 / 2) * (11 / 2 - 5 * x (1 / 2)) * y (1 / 2) - y (1 / 2))
        (Ici 0) (1 / 2) :=
      (hy_deriv (1 / 2) (by norm_num)).congr (fun t _ ↦ hybar_eq t) (hybar_eq (1 / 2))
    rw [hd.derivWithin (uniqueDiffOn_Ici 0 (1 / 2) (by norm_num))]
    have hpoly : (1 : ℝ) < x (1 / 2) * (11 / 2 - 5 * x (1 / 2)) := by
      have hprod := mul_pos (sub_pos.mpr hx_half_gt) (sub_pos.mpr hx_half_lt); linarith
    have hy_half_pos : 0 < y (1 / 2) := by linarith [hy_low (1 / 2) ⟨by norm_num, le_rfl⟩]
    nlinarith
  have hnot_anti : ¬ StrictAntiOn ybar (Ici 0) := fun hanti ↦ by
    have hd_ybar : DifferentiableWithinAt ℝ ybar (Ici 0) (1 / 2) :=
      ((hy_deriv (1 / 2) (by norm_num)).congr (fun t _ ↦ hybar_eq t)
        (hybar_eq (1 / 2))).differentiableWithinAt
    linarith [antitoneOn_derivWithin_nonpos hanti.antitoneOn (by norm_num) (by norm_num) hd_ybar]
  exact ⟨hgc1, hgpos, hz₀, hderiv0, hderiv_half, hnot_anti⟩

/-- **Domain-wide disproof of the $c = 4/5$ rank-1 multimodality claim**: for `ι = Fin 5`, `γ = 1`,
`g _ x = (4 / 5) * (1 - x)`, and `f _ y = y`, every `z₀ ∈ feasibleSet (Fin 5)` satisfies
`derivWithin ybar (Ici 0) t ≤ -(22 / 27) * ybar t ≤ 0` for all `t ≥ 0`, and whenever
`z₀.2 ≠ 0`, `ybar` is strictly decreasing on `[0, ∞)`. -/
theorem ex_no_uni_disproof :
    let g : Fin 5 → ℝ → ℝ := fun _ x ↦ (4 / 5) * (1 - x)
    let f : Fin 5 → ℝ → ℝ := fun _ y ↦ y
    ∀ z₀ ∈ feasibleSet (Fin 5),
      let z := nbfSolution (localRankOneMatrix g f) 1 z₀
      let ybar := fun t ↦ aggInfected f (z t).2
      (∀ t ≥ 0, derivWithin ybar (Ici 0) t ≤ -(22 / 27) * ybar t ∧
        derivWithin ybar (Ici 0) t ≤ 0) ∧
      (z₀.2 ≠ 0 → StrictAntiOn ybar (Ici 0)) := by
  intro g f z₀ hz₀ z ybar
  have hgc1 : ∀ i, ContDiffOn ℝ 1 (g i) (Icc 0 1) :=
    fun _ ↦ contDiffOn_const.mul (contDiffOn_const.sub contDiffOn_id)
  have hfc1 : ∀ j, ContDiffOn ℝ 1 (f j) (Icc 0 1) := fun _ ↦ contDiffOn_id
  have hg : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ g i s := fun _ s hs ↦ by dsimp [g]; linarith [hs.2]
  have hf : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ f j s := fun _ s hs ↦ hs.1
  have hAc1 := contDiffOn_localRankOneMatrix hgc1 hfc1
  have hAnn := localRankOneMatrix_nonneg hg hf
  have hz_sol := nbfSolution_spec hAc1 hAnn zero_lt_one hz₀
  have hderiv_eq : ∀ t ≥ 0, derivWithin ybar (Ici 0) t =
      (2 * ((4 / 5) * ∑ j : Fin 5, (z t).2 j * (z t).1 j * (1 - (z t).1 j)) - 2) * ybar t :=
    fun t ht ↦ by
      rw [derivWithin_aggInfected hgc1 hfc1 hg hf zero_lt_one hz₀ ht]
      have hpsi : ∀ j : Fin 5,
          derivWithin (fun s ↦ s * f j s) (Icc 0 1) ((z t).2 j) = 2 * (z t).2 j := fun j ↦ by
        have hd : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * (z t).2 j) ((z t).2 j) := by
          simpa using hasDerivAt_pow 2 ((z t).2 j)
        rw [show (fun s : ℝ ↦ s * f j s) = fun s : ℝ ↦ s ^ 2 by ext s; simp [f, sq]]
        exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one _
          ((feasibleSet_subset_unitCube (Fin 5) (hz_sol.mem_domain ht)).2 j))
      have hterm : ∀ j : Fin 5, derivWithin (fun s ↦ s * f j s) (Icc 0 1) ((z t).2 j) *
            (nbfField (localRankOneMatrix g f) 1 (z t)).2 j =
          2 * (z t).2 j * ((z t).1 j * ((4 / 5) * (1 - (z t).1 j)) * ybar t - (z t).2 j) :=
        fun j ↦ by rw [hpsi j, nbfField_localRankOne_snd_apply]; simp [g, ybar]
      rw [Finset.sum_congr rfl fun j _ ↦ hterm j]
      have hybar_sq : ybar t = ∑ j : Fin 5, (z t).2 j * (z t).2 j := by
        simp [ybar, aggInfected_def, f]
      have h1 : ∑ j : Fin 5, 2 * (z t).2 j *
          ((z t).1 j * ((4 / 5) * (1 - (z t).1 j)) * ybar t) =
          (2 * ((4 / 5) * ∑ j : Fin 5, (z t).2 j * (z t).1 j * (1 - (z t).1 j))) * ybar t := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      have h2 : ∑ j : Fin 5, 2 * (z t).2 j * (z t).2 j = 2 * ybar t := by
        rw [hybar_sq, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      have hsplit : ∑ j : Fin 5, 2 * (z t).2 j *
          ((z t).1 j * ((4 / 5) * (1 - (z t).1 j)) * ybar t - (z t).2 j) =
          ∑ j : Fin 5, 2 * (z t).2 j * ((z t).1 j * ((4 / 5) * (1 - (z t).1 j)) * ybar t) -
          ∑ j : Fin 5, 2 * (z t).2 j * (z t).2 j := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsplit, h1, h2]; ring
  have hcubic : ∀ x : ℝ, x ≤ 1 → x * (1 - x) ^ 2 ≤ 4 / 27 := fun x hx ↦ by
    have hnn : 0 ≤ (3 * x - 1) ^ 2 * (4 - 3 * x) := mul_nonneg (sq_nonneg _) (by linarith); linarith
  have hbound : ∀ t ≥ 0, derivWithin ybar (Ici 0) t ≤ -(22 / 27) * ybar t ∧
      derivWithin ybar (Ici 0) t ≤ 0 := fun t ht ↦ by
    have hmem := hz_sol.mem_domain ht
    have hsum_le : ∑ j : Fin 5, (z t).2 j * (z t).1 j * (1 - (z t).1 j) ≤ 20 / 27 := by
      have hterm : ∀ j : Fin 5, (z t).2 j * (z t).1 j * (1 - (z t).1 j) ≤ 4 / 27 := fun j ↦ by
        have hxj := (feasibleSet_subset_unitCube _ hmem).1 j
        have h1 := mul_le_mul_of_nonneg_right (by linarith [hmem.2 j] : (z t).2 j ≤ 1 - (z t).1 j)
          (mul_nonneg hxj.1 (sub_nonneg.mpr hxj.2))
        have h2 : (1 - (z t).1 j) * ((z t).1 j * (1 - (z t).1 j)) =
            (z t).1 j * (1 - (z t).1 j) ^ 2 := by ring
        exact le_trans (by linarith [h1, h2]) (hcubic ((z t).1 j) hxj.2)
      calc ∑ j : Fin 5, (z t).2 j * (z t).1 j * (1 - (z t).1 j)
          ≤ ∑ _ : Fin 5, (4 / 27 : ℝ) := Finset.sum_le_sum fun j _ ↦ hterm j
        _ = 20 / 27 := by norm_num
    have hybar_nn : 0 ≤ ybar t := aggInfected_nonneg
      (fun j ↦ hf j _ (feasibleSet_subset_unitCube _ hmem |>.2 j))
      (fun j ↦ (feasibleSet_subset_unitCube _ hmem |>.2 j).1)
    have hrate : 2 * ((4 / 5) * ∑ j : Fin 5, (z t).2 j * (z t).1 j * (1 - (z t).1 j)) - 2 ≤
        -(22 / 27) := by linarith
    have hle1 : derivWithin ybar (Ici 0) t ≤ -(22 / 27) * ybar t := by
      rw [hderiv_eq t ht]; exact mul_le_mul_of_nonneg_right hrate hybar_nn
    exact ⟨hle1, hle1.trans (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hybar_nn)⟩
  refine ⟨hbound, fun hy₀_ne ↦ ?_⟩
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hy₀_ne
  have hyj₀ : 0 < z₀.2 j₀ := lt_of_le_of_ne (feasibleSet_subset_unitCube _ hz₀ |>.2 j₀).1 hj₀.symm
  refine strictAntiOn_of_hasDerivWithinAt_neg (f' := fun t ↦ derivWithin ybar (Ici 0) t)
    (convex_Ici 0)
    (fun t ht ↦ (hasDerivWithinAt_aggInfected hgc1 hfc1 hg hf zero_lt_one hz₀
      ht).continuousWithinAt) ?_ ?_
  · intro t ht; rw [interior_Ici] at ht
    exact (hasDerivWithinAt_aggInfected hgc1 hfc1 hg hf zero_lt_one hz₀ ht.le).mono
      interior_subset |>.congr_deriv
        (derivWithin_aggInfected hgc1 hfc1 hg hf zero_lt_one hz₀ ht.le).symm
  · intro t ht; rw [interior_Ici] at ht
    have hyt_pos : 0 < (z t).2 j₀ := nbf_y_pos_of_pos hAnn hz_sol hyj₀ ht.le
    have hy_mem := feasibleSet_subset_unitCube _ (hz_sol.mem_domain ht.le) |>.2
    have hybar_pos : 0 < ybar t := by
      rw [show ybar t = aggInfected f (z t).2 from rfl, aggInfected_def]
      exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (hf j _ (hy_mem j)) (hy_mem j).1)
        ⟨j₀, Finset.mem_univ j₀, mul_pos hyt_pos hyt_pos⟩
    linarith [(hbound t ht.le).1]

/-- **Repaired multimodal rank-1 witness**: for `ι = Fin 5`, `γ = 1`, `g _ x = 8 * (1 - x)`,
`f _ y = y`, and `z₀ = (fun _ ↦ 827 / 1000, fun _ ↦ 173 / 1000)`, `ybar` initially decreases
(`derivWithin ybar (Ici 0) 0 < 0`), later increases (`0 < derivWithin ybar (Ici 0) (1 / 20)`),
converges to `0` at `+∞`, and fails to be unimodal. -/
theorem ex_no_uni_repaired_multimodal :
    let g : Fin 5 → ℝ → ℝ := fun _ x ↦ 8 * (1 - x)
    let f : Fin 5 → ℝ → ℝ := fun _ y ↦ y
    let z₀ : (Fin 5 → ℝ) × (Fin 5 → ℝ) := (fun _ ↦ 827 / 1000, fun _ ↦ 173 / 1000)
    let z := nbfSolution (localRankOneMatrix g f) 1 z₀
    let ybar := fun t ↦ aggInfected f (z t).2
    z₀ ∈ feasibleSet (Fin 5) ∧
    derivWithin ybar (Ici 0) 0 < 0 ∧
    0 < derivWithin ybar (Ici 0) (1 / 20) ∧
    Tendsto ybar atTop (𝓝 0) ∧
    ¬ ∃ tHat ≥ 0, MonotoneOn ybar (Icc 0 tHat) ∧ AntitoneOn ybar (Ici tHat) := by
  intro g f z₀ z ybar
  have hz₀ : z₀ ∈ feasibleSet (Fin 5) :=
    ⟨⟨fun _ ↦ ⟨by norm_num, by norm_num⟩, fun _ ↦ ⟨by norm_num, by norm_num⟩⟩,
     fun _ ↦ by norm_num⟩
  have hgc1 : ∀ i, ContDiffOn ℝ 1 (g i) (Icc 0 1) :=
    fun _ ↦ contDiffOn_const.mul (contDiffOn_const.sub contDiffOn_id)
  have hfc1 : ∀ j, ContDiffOn ℝ 1 (f j) (Icc 0 1) := fun _ ↦ contDiffOn_id
  have hg : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ g i s := fun _ s hs ↦ by dsimp [g]; linarith [hs.2]
  have hf : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ f j s := fun _ s hs ↦ hs.1
  have hAc1 := contDiffOn_localRankOneMatrix hgc1 hfc1
  have hAnn := localRankOneMatrix_nonneg hg hf
  have hz_sol := nbfSolution_spec hAc1 hAnn zero_lt_one hz₀
  have hsymm : ∀ t ≥ 0, ∀ i : Fin 5, (z t).1 i = (z t).1 0 ∧ (z t).2 i = (z t).2 0 :=
    fun t ht i ↦ by
      let σ : Equiv.Perm (Fin 5) := Equiv.swap 0 i
      let Lσ : (Fin 5 → ℝ) × (Fin 5 → ℝ) →L[ℝ] (Fin 5 → ℝ) × (Fin 5 → ℝ) :=
        { toFun := fun w ↦ (w.1 ∘ σ, w.2 ∘ σ)
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl
          cont := (continuous_pi fun j ↦ continuous_apply (σ j)).comp continuous_fst |>.prodMk
            ((continuous_pi fun j ↦ continuous_apply (σ j)).comp continuous_snd) }
      let zσ : ℝ → (Fin 5 → ℝ) × (Fin 5 → ℝ) := fun s ↦ Lσ (z s)
      have hzσ_sol : ODE.IsGlobalForwardODESol (nbfField (localRankOneMatrix g f) 1)
          (feasibleSet (Fin 5)) z₀ zσ := by
        refine ⟨?_, ?_, ?_⟩
        · change ((nbfSolution (localRankOneMatrix g f) 1 z₀ 0).1 ∘ σ,
            (nbfSolution (localRankOneMatrix g f) 1 z₀ 0).2 ∘ σ) = z₀
          rw [hz_sol.apply_zero]; ext j <;> simp [z₀]
        · intro s hs
          have hmem := hz_sol.mem_domain hs
          exact ⟨⟨fun j ↦ (feasibleSet_subset_unitCube _ hmem).1 (σ j),
            fun j ↦ (feasibleSet_subset_unitCube _ hmem).2 (σ j)⟩, fun j ↦ hmem.2 (σ j)⟩
        · intro s hs
          have hcomp := Lσ.hasFDerivAt.comp_hasDerivWithinAt s (hz_sol.hasDerivWithinAt hs)
          have hagg : aggInfected f ((z s).2 ∘ σ) = aggInfected f (z s).2 := by
            simp only [aggInfected_def, Function.comp_apply]
            exact Equiv.sum_comp σ fun j ↦ f 0 ((z s).2 j) * (z s).2 j
          have hLfield : Lσ (nbfField (localRankOneMatrix g f) 1 (z s)) =
              nbfField (localRankOneMatrix g f) 1 (zσ s) := by
            ext j
            · simp only [zσ, Lσ, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
                Function.comp_apply, nbfField_localRankOne_fst_apply, g]; rw [hagg]
            · simp only [zσ, Lσ, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
                Function.comp_apply, nbfField_localRankOne_snd_apply, g]; rw [hagg]
          rw [← hLfield]; exact hcomp
      have heq := nbfSolution_eqOn_Ici hAc1 hzσ_sol ht
      have h1 := congrFun (congrArg Prod.fst heq) 0
      have h2 := congrFun (congrArg Prod.snd heq) 0
      simp only [zσ, Lσ, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
        Function.comp_apply, σ, Equiv.swap_apply_left] at h1 h2
      exact ⟨h1, h2⟩
  let x : ℝ → ℝ := fun t ↦ (z t).1 0
  let y : ℝ → ℝ := fun t ↦ (z t).2 0
  have hx0 : x 0 = 827 / 1000 := by simp [x, z, hz_sol.apply_zero, z₀]
  have hy0 : y 0 = 173 / 1000 := by simp [y, z, hz_sol.apply_zero, z₀]
  have hybar_sym : ∀ t ≥ 0, ybar t = 5 * y t ^ 2 := fun t ht ↦ by
    have hsum : ∑ j : Fin 5, f j ((z t).2 j) * (z t).2 j = ∑ _ : Fin 5, y t ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ by rw [(hsymm t ht j).2]; simp [f, y, sq]
    simp only [ybar, aggInfected_def, hsum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    norm_num
  have hderiv_sym : ∀ t ≥ 0, derivWithin ybar (Ici 0) t =
      (80 * y t * x t * (1 - x t) - 2) * (5 * y t ^ 2) := fun t ht ↦ by
    rw [derivWithin_aggInfected hgc1 hfc1 hg hf zero_lt_one hz₀ ht]
    have hpsi : ∀ j : Fin 5,
        derivWithin (fun s ↦ s * f j s) (Icc 0 1) ((z t).2 j) = 2 * y t := fun j ↦ by
      have hd : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * (z t).2 j) ((z t).2 j) := by
        simpa using hasDerivAt_pow 2 ((z t).2 j)
      have hsq : (fun s : ℝ ↦ s * f j s) = fun s : ℝ ↦ s ^ 2 := by ext s; simp [f, sq]
      rw [hsq, hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one _
        ((feasibleSet_subset_unitCube (Fin 5) (hz_sol.mem_domain ht)).2 j)), (hsymm t ht j).2]
    have hterm : ∀ j : Fin 5,
        derivWithin (fun s ↦ s * f j s) (Icc 0 1) ((z t).2 j) *
          (nbfField (localRankOneMatrix g f) 1 (z t)).2 j =
        2 * y t * (x t * (8 * (1 - x t)) * (5 * y t ^ 2) - y t) := fun j ↦ by
      rw [hpsi j, nbfField_localRankOne_snd_apply, (hsymm t ht j).1, (hsymm t ht j).2]
      simp only [g, one_mul]; rw [show aggInfected f (z t).2 = ybar t from rfl, hybar_sym t ht]
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    ring
  have hx_deriv : ∀ t ≥ 0, HasDerivWithinAt x (-40 * x t * (1 - x t) * y t ^ 2) (Ici 0) t :=
    fun t ht ↦ by
      have hd := hasDerivWithinAt_proj_fst (hz_sol.hasDerivWithinAt ht) 0
      rw [nbfField_localRankOne_fst_apply, show aggInfected f (z t).2 = ybar t from rfl,
        hybar_sym t ht] at hd
      exact hd.congr_deriv (by dsimp [x, y, g]; ring)
  have hy_deriv : ∀ t ≥ 0, HasDerivWithinAt y (40 * x t * (1 - x t) * y t ^ 2 - y t) (Ici 0) t :=
    fun t ht ↦ by
      have hd := hasDerivWithinAt_proj_snd (hz_sol.hasDerivWithinAt ht) 0
      rw [nbfField_localRankOne_snd_apply, show aggInfected f (z t).2 = ybar t from rfl,
        hybar_sym t ht] at hd
      exact hd.congr_deriv (by dsimp [x, y, g]; ring)
  have hderiv0 : derivWithin ybar (Ici 0) 0 < 0 := by rw [hderiv_sym 0 le_rfl, hx0, hy0]; norm_num
  have hy_low0 : ∀ t ∈ Icc (0 : ℝ) (1 / 20), 164 / 1000 ≤ y t := fun t ht ↦ by
    have hge := nbf_y_ge_mul_exp_neg hAnn hz_sol 0 ht.1
    have hexp_t : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
    have hmul := mul_le_mul_of_nonneg_left (by linarith [ht.2] : (19 / 20 : ℝ) ≤ Real.exp (-t))
      (by norm_num : (0 : ℝ) ≤ 173 / 1000)
    change 164 / 1000 ≤ y t
    rw [show z₀.2 0 = 173 / 1000 by simp [z₀], neg_one_mul] at hge; linarith
  have hy_up0 : ∀ t ∈ Icc (0 : ℝ) (1 / 20), y t < 19 / 100 := fun t ht ↦ by
    by_contra hnot; push Not at hnot
    let S : Set ℝ := {s ∈ Icc (0 : ℝ) (1 / 20) | 19 / 100 ≤ y s}
    have hS_sub : S ⊆ Icc 0 (1 / 20) := sep_subset _ _
    have hy_cont : ContinuousOn y (Icc 0 (1 / 20)) := fun s (hs : s ∈ Icc 0 (1 / 20)) ↦
      (hy_deriv s hs.1).continuousWithinAt.mono fun _ (hr : _ ∈ Icc 0 (1 / 20)) ↦ hr.1
    have hS_closed : IsClosed S := hy_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have htstar_mem : sInf S ∈ S := hS_closed.csInf_mem ⟨t, ht, hnot⟩ (bddBelow_Icc.mono hS_sub)
    set tstar := sInf S
    have htstar_pos : 0 < tstar := lt_of_le_of_ne htstar_mem.1.1 fun heq ↦ by
      linarith [heq ▸ htstar_mem.2, hy0]
    have hmvt := mvt_le_of_deriv_le (197 / 1000 : ℝ) htstar_pos.le
      (fun s hs ↦ hy_deriv s hs.1) fun s hs ↦ by
        have hs_Icc : s ∈ Icc (0 : ℝ) (1 / 20) := ⟨hs.1.le, hs.2.le.trans htstar_mem.1.2⟩
        have hys_lt : y s < 19 / 100 := by
          by_contra hs_ge
          linarith [csInf_le (bddBelow_Icc.mono hS_sub) ⟨hs_Icc, not_lt.mp hs_ge⟩, hs.2]
        have hys_nn : 0 ≤ y s :=
          (feasibleSet_subset_unitCube (Fin 5) (hz_sol.mem_domain hs.1.le)).2 0 |>.1
        have hxs_bd : x s * (1 - x s) ≤ 1 / 4 := by nlinarith [sq_nonneg (x s - 1 / 2)]
        have hquad : 40 * x s * (1 - x s) * (y s) ^ 2 ≤ 10 * (19 / 100 : ℝ) ^ 2 := by
          nlinarith [sq_nonneg (y s)]
        linarith [hy_low0 s hs_Icc]
    have htstar_le : tstar ≤ 1 / 20 := htstar_mem.1.2
    linarith [hmvt, hy0, htstar_mem.2]
  have hx_low0 : ∀ t ∈ Icc (0 : ℝ) (1 / 20), 4 / 5 ≤ x t := fun t ht ↦ by
    have hmvt := mvt_ge_of_le_deriv (-(361 / 1000 : ℝ)) ht.1
      (fun s hs ↦ hx_deriv s hs.1) fun s hs ↦ by
        have hs_Icc : s ∈ Icc (0 : ℝ) (1 / 20) := ⟨hs.1.le, hs.2.le.trans ht.2⟩
        have hys_nn : 0 ≤ y s :=
          (feasibleSet_subset_unitCube (Fin 5) (hz_sol.mem_domain hs.1.le)).2 0 |>.1
        have hys_up := (hy_up0 s hs_Icc).le
        have hxs_bd : x s * (1 - x s) ≤ 1 / 4 := by nlinarith [sq_nonneg (x s - 1 / 2)]
        have hquad : 40 * x s * (1 - x s) * (y s) ^ 2 ≤ 10 * (19 / 100 : ℝ) ^ 2 := by
          nlinarith [sq_nonneg (y s)]
        linarith
    nlinarith [hmvt, hx0, ht.2]
  have hx_band : ∀ t ∈ Icc (0 : ℝ) (1 / 20),
      57 / 10 ≤ 40 * x t * (1 - x t) ∧ 40 * x t * (1 - x t) ≤ 64 / 10 := fun t ht ↦ by
    have hlo : 4 / 5 ≤ x t := hx_low0 t ht
    have hhi : x t ≤ 827 / 1000 := by
      have ha := nbf_x_antitoneOn hAnn hz_sol 0 le_rfl ht.1 ht.1
      change x t ≤ x 0 at ha; linarith [hx0]
    have h1 := mul_nonneg (by linarith : 0 ≤ x t - 173 / 1000) (by linarith : 0 ≤ 827 / 1000 - x t)
    have h2 := mul_nonneg (by linarith : 0 ≤ x t - 1 / 5) (by linarith : 0 ≤ x t - 4 / 5)
    constructor <;> nlinarith
  have hy_low1 : ∀ t ∈ Icc (0 : ℝ) (1 / 20), 171 / 1000 ≤ y t := fun t ht ↦ by
    have hmvt := mvt_ge_of_le_deriv (-(37 / 1000 : ℝ)) ht.1
      (fun s hs ↦ hy_deriv s hs.1) fun s hs ↦ by
        have hs_Icc : s ∈ Icc (0 : ℝ) (1 / 20) := ⟨hs.1.le, hs.2.le.trans ht.2⟩
        have hys_lo := hy_low0 s hs_Icc
        have hys_up := (hy_up0 s hs_Icc).le
        have hsq_bd : (164 / 1000 : ℝ) ^ 2 ≤ (y s) ^ 2 := by nlinarith
        have hquad := mul_le_mul (hx_band s hs_Icc).1 hsq_bd (by norm_num)
          (by linarith [(hx_band s hs_Icc).1])
        linarith
    nlinarith [hmvt, hy0, ht.2]
  have hx_half_hi : x (1 / 20) ≤ 819 / 1000 := by
    have hmvt := mvt_le_of_deriv_le (-(166 / 1000 : ℝ)) (by norm_num : (0 : ℝ) ≤ 1 / 20)
      (fun s hs ↦ hx_deriv s hs.1) fun s hs ↦ by
        have hs_Icc : s ∈ Icc (0 : ℝ) (1 / 20) := ⟨hs.1.le, hs.2.le⟩
        have hys_lo := hy_low1 s hs_Icc
        have hsq_bd : (171 / 1000 : ℝ) ^ 2 ≤ (y s) ^ 2 := by nlinarith
        have hquad := mul_le_mul (hx_band s hs_Icc).1 hsq_bd (by norm_num)
          (by linarith [(hx_band s hs_Icc).1])
        linarith
    linarith [hmvt, hx0]
  have hderiv_half : 0 < derivWithin ybar (Ici 0) (1 / 20) := by
    rw [hderiv_sym (1 / 20) (by norm_num)]
    have hy_half := hy_low1 (1 / 20) ⟨by norm_num, le_rfl⟩
    have hx_lo := hx_low0 (1 / 20) ⟨by norm_num, le_rfl⟩
    have hprod_x : (819 / 1000 : ℝ) * (1 - 819 / 1000) ≤ x (1 / 20) * (1 - x (1 / 20)) := by
      have hfac := mul_nonneg (by linarith : 0 ≤ 819 / 1000 - x (1 / 20))
        (by linarith : 0 ≤ x (1 / 20) - 181 / 1000)
      linarith
    have hmul := mul_le_mul (by linarith : 80 * (171 / 1000 : ℝ) ≤ 80 * y (1 / 20))
      hprod_x (by norm_num) (by linarith)
    have hgt2 : 2 < 80 * y (1 / 20) * x (1 / 20) * (1 - x (1 / 20)) := by linarith
    have hsq_pos : 0 < 5 * y (1 / 20) ^ 2 := by nlinarith
    exact mul_pos (sub_pos.mpr hgt2) hsq_pos
  have htend : Tendsto ybar atTop (𝓝 0) :=
    nbf_aggInfected_tendsto_zero hgc1 hfc1 hg hf zero_lt_one hz₀
  have hnot_uni : ¬ ∃ tHat ≥ 0, MonotoneOn ybar (Icc 0 tHat) ∧ AntitoneOn ybar (Ici tHat) := by
    rintro ⟨tHat, _, hmono, hanti⟩
    rcases le_or_gt tHat (1 / 20) with hle | hgt
    · have hd_half := (hasDerivWithinAt_aggInfected hgc1 hfc1 hg hf zero_lt_one hz₀
        (by norm_num : (0 : ℝ) ≤ 1 / 20)).differentiableWithinAt
      linarith [antitoneOn_derivWithin_nonpos hanti hle (by norm_num) hd_half]
    · have hd_0 := (hasDerivWithinAt_aggInfected hgc1 hfc1 hg hf zero_lt_one hz₀
        le_rfl).differentiableWithinAt
      linarith [monotoneOn_Icc_derivWithin_nonneg_zero hmono (lt_trans (by norm_num) hgt) hd_0]
  exact ⟨hz₀, hderiv0, hderiv_half, htend, hnot_uni⟩

end ErrataAndSharpness

end Papers.arxiv_2507_03852
