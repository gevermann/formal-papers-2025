module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lubashan Pathirana, Jeffrey Schenker,
   "Asymptotic Behavior of Random Time-Inhomogeneous Markovian Quantum Dynamics",
   arXiv:2509.08924 (v1), https://arxiv.org/abs/2509.08924. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Papers.arxiv_2509_08924.ContractionDecay

import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-!
# Perron–Frobenius Eigenmatrices of Strictly Positive and Random Super-Operators

Formalizes the deterministic Perron–Frobenius right and left eigenmatrices $R(\psi), L(\psi) \in
\mathbb{S}_D^\circ$ and spectral-radius eigenvalue $\lambda(\psi) > 0$ of strictly positive
super-operators via projective Birkhoff contraction, proves Borel measurability on
$\mathcal{L}(\mathbb{M}_D)$, and constructs the random propagator eigenmatrices
$R_{s,t}(\omega), L_{s,t}(\omega)$ and spectral radius $\Lambda_{s,t}(\omega)$ with their
almost-sure asymptotic strict-contraction threshold properties.

## Main declarations

* `Papers.«arxiv-2509.08924».SuperOp.pow`: iterated composition $\psi^k$ of a super-operator.
* `Papers.«arxiv-2509.08924».perronRightState`, `perronLeftState`, `perronEigenvalue`: normalized
  right and left Perron–Frobenius eigenmatrices and positive eigenvalue of a super-operator,
  together with Borel measurability, uniqueness, and identification with `spectralRadius`.
* `Papers.«arxiv-2509.08924».DynamicalPropagator.rightEigenstate`, `leftEigenstate`,
  `perronSpectralRadius`: random Perron–Frobenius eigenmatrices $R_{s,t}(\omega), L_{s,t}(\omega)$
  and spectral radius $\Lambda_{s,t}(\omega)$ of a random dynamical propagator.
* `Papers.«arxiv-2509.08924».DynamicalPropagator.ae_contractionCoeff_lt_one_and_eigenmatrices`,
  `ae_eventually_eigenmatrices`: almost-sure strict contraction and Perron–Frobenius eigenmatrix
  equations beyond the random threshold.

## Source correspondence

Corresponds to `Sections/3_basic_results.tex`, Subsection 3.2:
* Deterministic Perron–Frobenius eigenmatrices (`3_basic_results.tex`, lines 220–223):
  `perronRightState`, `perronLeftState`, `perronEigenvalue`,
  `IsStrictlyPositiveSuperOp.apply_perronRightState`,
  `IsStrictlyPositiveSuperOp.apply_perronLeftState`,
  `IsStrictlyPositiveSuperOp.eq_perronRightState_of_apply_eq_smul`,
  `IsStrictlyPositiveSuperOp.eq_perronLeftState_of_apply_eq_smul`,
  `IsStrictlyPositiveSuperOp.spectralRadius_eq_perronEigenvalue`.
* `\label{eq:L_and_R}` (`3_basic_results.tex`, lines 224–244):
  `DynamicalPropagator.rightEigenstate`, `DynamicalPropagator.leftEigenstate`,
  `DynamicalPropagator.perronSpectralRadius`,
  `DynamicalPropagator.apply_rightEigenstate_of_contractionCoeff_lt_one`,
  `DynamicalPropagator.apply_leftEigenstate_of_contractionCoeff_lt_one`.
* `\label{lemma:L_and_R}` (`3_basic_results.tex`, lines 246–256):
  `DynamicalPropagator.ae_contractionCoeff_lt_one_and_eigenmatrices`,
  `DynamicalPropagator.ae_eventually_eigenmatrices`.

-/

public section

open Filter Function MeasureTheory Metric Set Topology Matrix
open scoped ComplexOrder ENNReal NNReal

namespace Papers.arxiv_2509_08924

/-! ### 1. Super-operator powers and continuity -/

/-- Iterated composition $\psi^k$ of a super-operator $\psi \in \mathcal{L}(\mathbb{M}_D)$. -/
def SuperOp.pow {D : ℕ} (ψ : SuperOp D) : ℕ → SuperOp D
  | 0 => SuperOp.id D
  | k + 1 => ψ.comp (SuperOp.pow ψ k)

@[simp]
lemma SuperOp.pow_zero {D : ℕ} (ψ : SuperOp D) :
    SuperOp.pow ψ 0 = SuperOp.id D := by rfl

@[simp]
lemma SuperOp.pow_succ {D : ℕ} (ψ : SuperOp D) (k : ℕ) :
    SuperOp.pow ψ (k + 1) = ψ.comp (SuperOp.pow ψ k) := by rfl

lemma SuperOp.pow_toLinearMap {D : ℕ} (ψ : SuperOp D) (k : ℕ) :
    (SuperOp.pow ψ k).toLinearMap = ψ.toLinearMap ^ k := by
  induction k with
  | zero =>
    refine LinearMap.ext fun X ↦ ?_
    rw [SuperOp.toLinearMap_apply, SuperOp.pow_zero, SuperOp.id_apply, _root_.pow_zero,
      one_apply_eq_self]
  | succ m ih =>
    refine LinearMap.ext fun X ↦ ?_
    rw [SuperOp.toLinearMap_apply, SuperOp.pow_succ, SuperOp.comp_apply, pow_succ',
      mul_apply_eq_comp]
    change ψ.toLinearMap ((ψ.pow m).toLinearMap X) = ψ.toLinearMap ((ψ.toLinearMap ^ m) X)
    rw [ih]

/-- Joint continuity of super-operator composition $(\varphi, \psi) \mapsto \varphi \circ \psi$ on
$\mathcal{L}(\mathbb{M}_D) \times \mathcal{L}(\mathbb{M}_D)$. -/
@[continuity]
lemma continuous_superOp_comp (D : ℕ) :
    Continuous (fun p : SuperOp D × SuperOp D ↦ p.1.comp p.2) := by
  have hbilin : IsBoundedBilinearMap ℝ (fun p : SuperOp D × SuperOp D ↦ p.1.comp p.2) :=
    { add_left := fun φ₁ φ₂ ψ ↦ SuperOp.ext fun X ↦ by simp
      smul_left := fun r φ ψ ↦ SuperOp.ext fun X ↦ by simp
      add_right := fun φ ψ₁ ψ₂ ↦ SuperOp.ext fun X ↦ by simp [φ.map_add]
      smul_right := fun r φ ψ ↦ SuperOp.ext fun X ↦ by simp
      bound := ⟨1, zero_lt_one, fun φ ψ ↦ by simpa only [one_mul] using SuperOp.norm_comp_le φ ψ⟩ }
  exact hbilin.continuous

/-- Continuity of the $k$-fold composition map $\psi \mapsto \psi^k$ on
$\mathcal{L}(\mathbb{M}_D)$. -/
@[continuity]
lemma continuous_superOp_pow {D : ℕ} (k : ℕ) :
    Continuous (fun ψ : SuperOp D ↦ SuperOp.pow ψ k) := by
  induction k with
  | zero => exact continuous_const
  | succ m ih => exact (continuous_superOp_comp D).comp (continuous_id.prodMk ih)

lemma IsPositiveSuperOp.pow {D : ℕ} {ψ : SuperOp D} (hψ : IsPositiveSuperOp ψ) (k : ℕ) :
    IsPositiveSuperOp (SuperOp.pow ψ k) := by
  induction k with
  | zero =>
    rw [SuperOp.pow_zero, isPositiveSuperOp_def]
    intro X hX
    simpa using hX
  | succ m ih => exact hψ.comp ih

lemma inPosFaithfulCone_id (D : ℕ) : InPosFaithfulCone (SuperOp.id D) := by
  rw [inPosFaithfulCone_iff, isPositiveSuperOp_def, isFaithfulOnStates_def]
  refine ⟨fun _ hX ↦ by simpa using hX, fun ρ h0 ↦ ?_⟩
  have htr := ρ.trace_eq_one
  rw [SuperOp.id_apply] at h0
  rw [h0, Matrix.trace_zero] at htr
  exact zero_ne_one htr

lemma InPosFaithfulCone.pow {D : ℕ} {ψ : SuperOp D} (hψ : InPosFaithfulCone ψ) (k : ℕ) :
    InPosFaithfulCone (SuperOp.pow ψ k) := by
  induction k with
  | zero => exact inPosFaithfulCone_id D
  | succ m ih => exact hψ.comp ih

@[simp]
lemma projectiveAction_id {D : ℕ} (ρ : DensityMatrix D) :
    projectiveAction (SuperOp.id D) ρ = ρ := by
  ext1
  rw [(inPosFaithfulCone_id D).projectiveAction_mat ρ, SuperOp.id_apply, ρ.trace_eq_one,
    inv_one, one_smul]

lemma InPosFaithfulCone.projectiveAction_pow {D : ℕ} {ψ : SuperOp D}
    (hψ : InPosFaithfulCone ψ) (k : ℕ) (ρ : DensityMatrix D) :
    projectiveAction (SuperOp.pow ψ k) ρ = (projectiveAction ψ)^[k] ρ := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [SuperOp.pow_succ, hψ.projectiveAction_comp (hψ.pow m) ρ, ih,
      Function.iterate_succ_apply']

private lemma projectiveDist_iterate_projectiveAction_le {D : ℕ} {ψ : SuperOp D}
    (hψ : InPosFaithfulCone ψ) (k : ℕ) (A B : DensityMatrix D) :
    projectiveDist ((projectiveAction ψ)^[k] A) ((projectiveAction ψ)^[k] B) ≤
      (contractionCoeff ψ) ^ k * projectiveDist A B := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ', mul_assoc]
    exact (projectiveDist_projectiveAction_le hψ _ _).trans
      (mul_le_mul_of_nonneg_left ih (contractionCoeff_nonneg ψ))

/-! ### 2. Deterministic Perron–Frobenius eigenmatrices and spectral radius -/

private noncomputable def pfApprox {D : ℕ} [NeZero D] (k : ℕ) (ψ : SuperOp D) :
    DensityMatrix D := by
  classical
  exact if IsStrictlyPositiveSuperOp ψ then
    projectiveAction (SuperOp.pow ψ (k + 1)) (maximallyMixedState D)
  else maximallyMixedState D

private lemma measurable_pfApprox {D : ℕ} [NeZero D] (k : ℕ) :
    Measurable (pfApprox (D := D) k) := by
  classical
  exact Measurable.ite (measurableSet_isStrictlyPositiveSuperOp D)
    ((measurable_projectiveAction_left (maximallyMixedState D)).comp
      (continuous_superOp_pow (k + 1)).measurable)
    measurable_const

private lemma cauchySeq_pfApprox {D : ℕ} [NeZero D] (ψ : SuperOp D) :
    CauchySeq (fun k ↦ pfApprox k ψ) := by
  classical
  by_cases hψ : IsStrictlyPositiveSuperOp ψ
  · have hc0 : 0 ≤ contractionCoeff ψ := contractionCoeff_nonneg ψ
    have hc1 : contractionCoeff ψ < 1 := hψ.contractionCoeff_lt_one
    have hpow0 : Tendsto (fun n : ℕ ↦ 2 * (contractionCoeff ψ) ^ (n + 1)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul
        ((tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1).comp (tendsto_add_atTop_nat 1))
    refine Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hpow0.eventually (Iio_mem_nhds hε))
    refine ⟨N, fun k hk m hm ↦ ?_⟩
    have hbound : ∀ a b : ℕ, a ≤ b → dist (pfApprox a ψ) (pfApprox b ψ) ≤
        2 * (contractionCoeff ψ) ^ (a + 1) := fun a b hab ↦ by
      dsimp [pfApprox]
      rw [ite_eq_left hψ, ite_eq_left hψ, hψ.inPosFaithfulCone.projectiveAction_pow,
        hψ.inPosFaithfulCone.projectiveAction_pow]
      have hiter : (projectiveAction ψ)^[b + 1] (maximallyMixedState D) =
          (projectiveAction ψ)^[a + 1]
            ((projectiveAction ψ)^[b - a] (maximallyMixedState D)) := by
        have hb_eq : b + 1 = (a + 1) + (b - a) := by omega
        rw [hb_eq, Function.iterate_add_apply]
      rw [hiter]
      have hp := projectiveDist_iterate_projectiveAction_le hψ.inPosFaithfulCone (a + 1)
        (maximallyMixedState D) ((projectiveAction ψ)^[b - a] (maximallyMixedState D))
      have hp' : projectiveDist ((projectiveAction ψ)^[a + 1] (maximallyMixedState D))
          ((projectiveAction ψ)^[a + 1]
            ((projectiveAction ψ)^[b - a] (maximallyMixedState D))) ≤
          (contractionCoeff ψ) ^ (a + 1) :=
        hp.trans (mul_le_of_le_one_right (pow_nonneg hc0 _) (projectiveDist_le_one _ _))
      exact (dist_le_two_mul_projectiveDist _ _).trans
        (mul_le_mul_of_nonneg_left hp' zero_le_two)
    rcases le_total k m with hkm | hmk
    · exact (hbound k m hkm).trans_lt (hN k hk)
    · rw [dist_comm]; exact (hbound m k hmk).trans_lt (hN m hm)
  · have hconst : (fun k ↦ pfApprox k ψ) = fun _ ↦ maximallyMixedState D := by
      ext k; dsimp [pfApprox]; rw [ite_eq_right hψ]
    rw [hconst]; exact cauchySeq_const (maximallyMixedState D)

/-- Normalized right Perron–Frobenius eigenmatrix $R(\psi) \in \mathbb{S}_D$ of a super-operator
$\psi$, equal to $\lim_{k \to \infty} \psi^{k+1} \cdot (\frac{1}{D} \mathbb{I}_D)$ when $\psi$ is
strictly positive and $\frac{1}{D} \mathbb{I}_D$ otherwise. -/
noncomputable def perronRightState {D : ℕ} [NeZero D] (ψ : SuperOp D) : DensityMatrix D :=
  limUnder atTop (fun k ↦ pfApprox k ψ)

/-- Normalized left Perron–Frobenius eigenmatrix $L(\psi) = R(\psi^\dagger) \in \mathbb{S}_D$ of a
super-operator $\psi$. -/
noncomputable def perronLeftState {D : ℕ} [NeZero D] (ψ : SuperOp D) : DensityMatrix D :=
  perronRightState (superOpAdjoint ψ)

/-- Perron–Frobenius eigenvalue $\lambda(\psi) = \mathrm{Re}\,\mathrm{Tr}(\psi(R(\psi)))$ of a
super-operator $\psi$. -/
noncomputable def perronEigenvalue {D : ℕ} [NeZero D] (ψ : SuperOp D) : ℝ :=
  Complex.re (ψ (perronRightState ψ).mat).trace

lemma perronLeftState_def {D : ℕ} [NeZero D] (ψ : SuperOp D) :
    perronLeftState ψ = perronRightState (superOpAdjoint ψ) := by rfl

lemma perronEigenvalue_def {D : ℕ} [NeZero D] (ψ : SuperOp D) :
    perronEigenvalue ψ = Complex.re (ψ (perronRightState ψ).mat).trace := by rfl

private lemma tendsto_pfApprox {D : ℕ} [NeZero D] (ψ : SuperOp D) :
    Tendsto (fun k ↦ pfApprox k ψ) atTop (𝓝 (perronRightState ψ)) := by
  obtain ⟨R, hR⟩ := cauchySeq_tendsto_of_complete (cauchySeq_pfApprox ψ)
  have heq : perronRightState ψ = R := hR.limUnder_eq
  rwa [heq]

/-- Borel measurability of the right Perron–Frobenius eigenmatrix map
$\psi \mapsto R(\psi)$ on $\mathcal{L}(\mathbb{M}_D)$. -/
@[fun_prop]
theorem measurable_perronRightState (D : ℕ) [NeZero D] :
    Measurable (perronRightState (D := D)) :=
  measurable_of_tendsto_metrizable measurable_pfApprox
    (tendsto_pi_nhds.mpr tendsto_pfApprox)

/-- Borel measurability of the left Perron–Frobenius eigenmatrix map
$\psi \mapsto L(\psi)$ on $\mathcal{L}(\mathbb{M}_D)$. -/
@[fun_prop]
theorem measurable_perronLeftState (D : ℕ) [NeZero D] :
    Measurable (perronLeftState (D := D)) :=
  (measurable_perronRightState D).comp (continuous_superOpAdjoint D).measurable

/-- Borel measurability of $\psi \mapsto \lambda(\psi)$ on $\mathcal{L}(\mathbb{M}_D)$. -/
@[fun_prop]
theorem measurable_perronEigenvalue (D : ℕ) [NeZero D] :
    Measurable (perronEigenvalue (D := D)) := by
  have hexp : perronEigenvalue (D := D) = fun ψ : SuperOp D ↦
      Complex.re (∑ i : Fin D, ∑ j : Fin D,
        (perronRightState ψ).mat i j * (ψ (Matrix.single i j 1)).trace) := funext fun ψ ↦ by
    rw [perronEigenvalue_def]
    congr 1
    conv_lhs => rw [matrix_eq_sum_single (perronRightState ψ).mat]
    rw [ψ.map_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ψ.map_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ψ.map_smul, Matrix.trace_smul, smul_eq_mul]
  rw [hexp]
  refine Complex.continuous_re.measurable.comp ?_
  refine Finset.measurable_sum Finset.univ fun i _ ↦ Finset.measurable_sum Finset.univ fun j _ ↦ ?_
  exact (((continuous_densityMatrix_entry D i j).measurable.comp
    (measurable_perronRightState D)).mul
    (continuous_superOp_trace_apply (Matrix.single i j 1)).measurable)

lemma perronRightState_of_not_isStrictlyPositiveSuperOp {D : ℕ} [NeZero D] {ψ : SuperOp D}
    (hnot : ¬ IsStrictlyPositiveSuperOp ψ) :
    perronRightState ψ = maximallyMixedState D := by
  classical
  have hconst : (fun k ↦ pfApprox k ψ) = fun _ ↦ maximallyMixedState D := by
    ext k; dsimp [pfApprox]; rw [ite_eq_right hnot]
  exact tendsto_nhds_unique (tendsto_pfApprox ψ) (hconst ▸ tendsto_const_nhds)

lemma perronLeftState_of_not_isStrictlyPositiveSuperOp {D : ℕ} [NeZero D] {ψ : SuperOp D}
    (hnot : ¬ IsStrictlyPositiveSuperOp ψ) :
    perronLeftState ψ = maximallyMixedState D :=
  perronRightState_of_not_isStrictlyPositiveSuperOp
    (mt (isStrictlyPositiveSuperOp_adjoint_iff ψ).mp hnot)

/-- On the set $\{c(\psi) = 1\}$, the right eigenmatrix defaults to $\frac{1}{D}\mathbb{I}_D$. -/
lemma perronRightState_of_contractionCoeff_eq_one {D : ℕ} [NeZero D] {ψ : SuperOp D}
    (hc : contractionCoeff ψ = 1) :
    perronRightState ψ = maximallyMixedState D :=
  perronRightState_of_not_isStrictlyPositiveSuperOp fun hsp ↦
    (hsp.contractionCoeff_lt_one.ne hc)

/-- On the set $\{c(\psi) = 1\}$, the left eigenmatrix defaults to $\frac{1}{D}\mathbb{I}_D$. -/
lemma perronLeftState_of_contractionCoeff_eq_one {D : ℕ} [NeZero D] {ψ : SuperOp D}
    (hc : contractionCoeff ψ = 1) :
    perronLeftState ψ = maximallyMixedState D :=
  perronLeftState_of_not_isStrictlyPositiveSuperOp fun hsp ↦
    (hsp.contractionCoeff_lt_one.ne hc)

/-- For strictly positive $\psi$, $R(\psi)$ is a projective fixed point $\psi \cdot R(\psi) =
R(\psi)$. -/
theorem IsStrictlyPositiveSuperOp.projectiveAction_perronRightState {D : ℕ} [NeZero D]
    {ψ : SuperOp D} (hψ : IsStrictlyPositiveSuperOp ψ) :
    projectiveAction ψ (perronRightState ψ) = perronRightState ψ := by
  have hlim := tendsto_pfApprox ψ
  have hlim_act : Tendsto (fun k ↦ projectiveAction ψ (pfApprox k ψ)) atTop
      (𝓝 (projectiveAction ψ (perronRightState ψ))) :=
    (hψ.inPosFaithfulCone.continuous_projectiveAction.tendsto _).comp hlim
  have hshift : (fun k ↦ projectiveAction ψ (pfApprox k ψ)) = fun k ↦ pfApprox (k + 1) ψ := by
    ext k; classical
    dsimp [pfApprox]
    rw [ite_eq_left hψ, ite_eq_left hψ, ← hψ.inPosFaithfulCone.projectiveAction_comp
      (hψ.inPosFaithfulCone.pow (k + 1)) (maximallyMixedState D), ← SuperOp.pow_succ]
  rw [hshift] at hlim_act
  exact tendsto_nhds_unique hlim_act (hlim.comp (tendsto_add_atTop_nat 1))

/-- For strictly positive $\psi$, $L(\psi)$ is a projective fixed point of $\psi^\dagger$. -/
theorem IsStrictlyPositiveSuperOp.projectiveAction_perronLeftState {D : ℕ} [NeZero D]
    {ψ : SuperOp D} (hψ : IsStrictlyPositiveSuperOp ψ) :
    projectiveAction (superOpAdjoint ψ) (perronLeftState ψ) = perronLeftState ψ :=
  ((isStrictlyPositiveSuperOp_adjoint_iff ψ).mpr hψ).projectiveAction_perronRightState

/-- For strictly positive $\psi$, the right eigenmatrix $R(\psi)$ lies in the interior
$\mathbb{S}_D^\circ$. -/
theorem IsStrictlyPositiveSuperOp.isInteriorState_perronRightState {D : ℕ} [NeZero D]
    {ψ : SuperOp D} (hψ : IsStrictlyPositiveSuperOp ψ) :
    IsInteriorState (perronRightState ψ) := by
  rw [← hψ.projectiveAction_perronRightState]
  exact hψ.isInteriorState_projectiveAction (perronRightState ψ)

/-- For strictly positive $\psi$, the left eigenmatrix $L(\psi)$ lies in the interior
$\mathbb{S}_D^\circ$. -/
theorem IsStrictlyPositiveSuperOp.isInteriorState_perronLeftState {D : ℕ} [NeZero D]
    {ψ : SuperOp D} (hψ : IsStrictlyPositiveSuperOp ψ) :
    IsInteriorState (perronLeftState ψ) :=
  ((isStrictlyPositiveSuperOp_adjoint_iff ψ).mpr hψ).isInteriorState_perronRightState

/-- Strict positivity of the Perron–Frobenius eigenvalue $\lambda(\psi) > 0$. -/
theorem IsStrictlyPositiveSuperOp.perronEigenvalue_pos {D : ℕ} [NeZero D] {ψ : SuperOp D}
    (hψ : IsStrictlyPositiveSuperOp ψ) :
    0 < perronEigenvalue ψ :=
  hψ.inPosFaithfulCone.re_trace_pos (perronRightState ψ)

/-- Right Perron–Frobenius eigenvalue equation $\psi(R(\psi)) = \lambda(\psi) R(\psi)$. -/
theorem IsStrictlyPositiveSuperOp.apply_perronRightState {D : ℕ} [NeZero D] {ψ : SuperOp D}
    (hψ : IsStrictlyPositiveSuperOp ψ) :
    ψ (perronRightState ψ).mat = (perronEigenvalue ψ : ℂ) • (perronRightState ψ).mat := by
  have h1 := hψ.inPosFaithfulCone.trace_smul_projectiveAction_mat (perronRightState ψ)
  rw [hψ.projectiveAction_perronRightState,
    hψ.inPosFaithfulCone.trace_eq_ofReal_re (perronRightState ψ), ← perronEigenvalue_def] at h1
  exact h1.symm

/-- Equality of Perron–Frobenius eigenvalues of $\psi^\dagger$ and $\psi$. -/
theorem IsStrictlyPositiveSuperOp.perronEigenvalue_adjoint {D : ℕ} [NeZero D] {ψ : SuperOp D}
    (hψ : IsStrictlyPositiveSuperOp ψ) :
    perronEigenvalue (superOpAdjoint ψ) = perronEigenvalue ψ := by
  have hψ_adj : IsStrictlyPositiveSuperOp (superOpAdjoint ψ) :=
    (isStrictlyPositiveSuperOp_adjoint_iff ψ).mpr hψ
  let R := perronRightState ψ
  let L := perronLeftState ψ
  have hR_ne : R.mat ≠ 0 := fun h0 ↦ by
    have htr := R.trace_eq_one; rw [h0, Matrix.trace_zero] at htr; exact zero_ne_one htr
  have hpair_pos : 0 < Complex.re (hsInner R.mat L.mat) :=
    re_hsInner_pos_of_posSemidef_of_posDef R.posSemidef hR_ne
      ((isInteriorState_iff L).mp hψ.isInteriorState_perronLeftState)
  have hlhs : Complex.re (hsInner (ψ R.mat) L.mat) =
      perronEigenvalue ψ * Complex.re (hsInner R.mat L.mat) := by
    rw [hψ.apply_perronRightState, hsInner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul]
  have hrhs : Complex.re (hsInner R.mat (superOpAdjoint ψ L.mat)) =
      perronEigenvalue (superOpAdjoint ψ) * Complex.re (hsInner R.mat L.mat) := by
    change Complex.re (hsInner R.mat (superOpAdjoint ψ (perronLeftState ψ).mat)) =
      perronEigenvalue (superOpAdjoint ψ) * Complex.re (hsInner R.mat (perronLeftState ψ).mat)
    rw [perronLeftState_def, hψ_adj.apply_perronRightState, hsInner_smul_right,
      Complex.re_ofReal_mul]
  have heq := congrArg Complex.re (hsInner_superOp_apply ψ R.mat L.mat)
  rw [hlhs, hrhs] at heq
  exact mul_right_cancel₀ hpair_pos.ne' heq.symm

/-- Left Perron–Frobenius eigenvalue equation $\psi^\dagger(L(\psi)) = \lambda(\psi) L(\psi)$. -/
theorem IsStrictlyPositiveSuperOp.apply_perronLeftState {D : ℕ} [NeZero D] {ψ : SuperOp D}
    (hψ : IsStrictlyPositiveSuperOp ψ) :
    superOpAdjoint ψ (perronLeftState ψ).mat =
      (perronEigenvalue ψ : ℂ) • (perronLeftState ψ).mat := by
  rw [perronLeftState_def]
  have h := ((isStrictlyPositiveSuperOp_adjoint_iff ψ).mpr hψ).apply_perronRightState
  rwa [hψ.perronEigenvalue_adjoint] at h

/-- Uniqueness of the normalized right Perron–Frobenius eigenmatrix in $\mathbb{S}_D$. -/
theorem IsStrictlyPositiveSuperOp.eq_perronRightState_of_apply_eq_smul {D : ℕ} [NeZero D]
    {ψ : SuperOp D} (hψ : IsStrictlyPositiveSuperOp ψ) {R : DensityMatrix D} {μ : ℂ}
    (hR : ψ R.mat = μ • R.mat) :
    R = perronRightState ψ ∧ μ = (perronEigenvalue ψ : ℂ) := by
  have htr : (ψ R.mat).trace = μ := by
    rw [hR, Matrix.trace_smul, R.trace_eq_one, smul_eq_mul, mul_one]
  have hfix : projectiveAction ψ R = R := by
    ext1
    rw [hψ.inPosFaithfulCone.projectiveAction_mat R, htr, hR, smul_smul,
      inv_mul_cancel₀ (htr ▸ hψ.inPosFaithfulCone.trace_ne_zero R), one_smul]
  have hdist_le : projectiveDist R (perronRightState ψ) ≤
      contractionCoeff ψ * projectiveDist R (perronRightState ψ) := by
    conv_lhs => rw [← hfix, ← hψ.projectiveAction_perronRightState]
    exact projectiveDist_projectiveAction_le hψ.inPosFaithfulCone R (perronRightState ψ)
  have hd0 : projectiveDist R (perronRightState ψ) = 0 :=
    le_antisymm (by nlinarith [hψ.contractionCoeff_lt_one,
      projectiveDist_nonneg R (perronRightState ψ)])
      (projectiveDist_nonneg R (perronRightState ψ))
  have hReq : R = perronRightState ψ := (projectiveDist_eq_zero_iff _ _).mp hd0
  refine ⟨hReq, ?_⟩
  subst hReq
  rw [← htr, hψ.inPosFaithfulCone.trace_eq_ofReal_re, perronEigenvalue_def]

/-- Uniqueness of the normalized left Perron–Frobenius eigenmatrix in $\mathbb{S}_D$. -/
theorem IsStrictlyPositiveSuperOp.eq_perronLeftState_of_apply_eq_smul {D : ℕ} [NeZero D]
    {ψ : SuperOp D} (hψ : IsStrictlyPositiveSuperOp ψ) {L : DensityMatrix D} {μ : ℂ}
    (hL : superOpAdjoint ψ L.mat = μ • L.mat) :
    L = perronLeftState ψ ∧ μ = (perronEigenvalue ψ : ℂ) := by
  obtain ⟨hLeq, hμ⟩ :=
    ((isStrictlyPositiveSuperOp_adjoint_iff ψ).mpr hψ).eq_perronRightState_of_apply_eq_smul hL
  rw [hψ.perronEigenvalue_adjoint] at hμ
  rw [← perronLeftState_def] at hLeq
  exact ⟨hLeq, hμ⟩

private lemma pow_apply_perronRightState {D : ℕ} [NeZero D] {ψ : SuperOp D}
    (hψ : IsStrictlyPositiveSuperOp ψ) (n : ℕ) :
    SuperOp.pow ψ n (perronRightState ψ).mat =
      (((perronEigenvalue ψ ^ n : ℝ) : ℂ)) • (perronRightState ψ).mat := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [SuperOp.pow_succ, SuperOp.comp_apply, ih, ψ.map_smul, hψ.apply_perronRightState,
      smul_smul, pow_succ, Complex.ofReal_mul, mul_comm]

private lemma one_add_mul_le_pow_nat {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ) :
    1 + (n : ℝ) * δ ≤ (1 + δ) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ]
    have hmul : (1 + (k : ℝ) * δ) * (1 + δ) ≤ (1 + δ) ^ k * (1 + δ) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sq_nonneg δ)]

/-- For strictly positive $\psi$, the Perron–Frobenius eigenvalue $\lambda(\psi)$ equals the
spectral radius of $\psi$ on $\mathbb{M}_D$. -/
theorem IsStrictlyPositiveSuperOp.spectralRadius_eq_perronEigenvalue {D : ℕ} [NeZero D]
    {ψ : SuperOp D} (hψ : IsStrictlyPositiveSuperOp ψ) :
    spectralRadius ℂ ψ.toLinearMap = ENNReal.ofReal (perronEigenvalue ψ) := by
  let R := perronRightState ψ
  let r := perronEigenvalue ψ
  have hr_pos : 0 < r := hψ.perronEigenvalue_pos
  have hR_ne : R.mat ≠ 0 := fun h0 ↦ by
    have htr := R.trace_eq_one; rw [h0, Matrix.trace_zero] at htr; exact zero_ne_one htr
  rw [spectralRadius_eq_of_unital]
  refine le_antisymm (iSup₂_le fun μ hμ ↦ ?_) ?_
  · have h_ev : ψ.toLinearMap.HasEigenvalue μ :=
      Module.End.HasEigenvalue.of_mem_spectrum hμ
    obtain ⟨X, hX⟩ := h_ev.exists_hasEigenvector
    have hX_ne : X ≠ 0 := hX.2
    have hX_tn_pos : 0 < X.traceNorm :=
      lt_of_le_of_ne (Matrix.traceNorm_nonneg X)
        (Ne.symm (mt Matrix.traceNorm_eq_zero_iff.mp hX_ne))
    set η : ℝ := smallestEigenvalue R
    have hη_pos : 0 < η := (smallestEigenvalue_pos_iff R).mpr hψ.isInteriorState_perronRightState
    have hdom_state : ∀ (n : ℕ) (ρ : DensityMatrix D),
        (SuperOp.pow ψ n ρ.mat).traceNorm ≤ η⁻¹ * r ^ n := fun n ρ ↦ by
      have hdom0 : (((η⁻¹ : ℝ) : ℂ) • R.mat - ρ.mat).PosSemidef := by
        have h1 : (((η⁻¹ : ℝ) : ℂ) •
            (R.mat - (η : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ))).PosSemidef :=
          (smallestEigenvalue_smul_one_le R).smul
            (RCLike.ofReal_nonneg.mpr (inv_nonneg.mpr hη_pos.le))
        have hid : ((η⁻¹ : ℝ) : ℂ) • R.mat - ρ.mat =
            ((η⁻¹ : ℝ) : ℂ) • (R.mat - (η : ℂ) • 1) + (1 - ρ.mat) := by
          have hηc : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη_pos.ne'
          ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
            Complex.ofReal_inv]; field_simp [hηc]; ring
        rw [hid]; exact h1.add ρ.one_sub_posSemidef
      have hpos_n := hψ.inPosFaithfulCone.isPositive.pow n
      have hpsd_diff : (((η⁻¹ * r ^ n : ℝ) : ℂ) • R.mat - SuperOp.pow ψ n ρ.mat).PosSemidef := by
        have h := hpos_n.apply hdom0
        rwa [(SuperOp.pow ψ n).map_sub, (SuperOp.pow ψ n).map_smul, pow_apply_perronRightState hψ n,
          smul_smul, ← Complex.ofReal_mul] at h
      have hpsd_img : (SuperOp.pow ψ n ρ.mat).PosSemidef := hpos_n.apply ρ.posSemidef
      rw [hpsd_img.traceNorm_eq_re_trace, RCLike.re_eq_complex_re]
      have htr_nonneg := re_hsInner_nonneg_of_posSemidef Matrix.PosSemidef.one hpsd_diff
      rw [hsInner_one_left, Matrix.trace_sub, Matrix.trace_smul, R.trace_eq_one, smul_eq_mul,
        mul_one, Complex.sub_re, Complex.ofReal_re] at htr_nonneg
      linarith
    have hpow_norm : ∀ n : ℕ, ‖SuperOp.pow ψ n‖ ≤ 2 * (η⁻¹ * r ^ n) := fun n ↦
      SuperOp.norm_le_two_mul_of_forall_state (SuperOp.pow ψ n)
        (mul_nonneg (inv_nonneg.mpr hη_pos.le) (pow_nonneg hr_pos.le n)) (hdom_state n)
    have hμ_le : ‖μ‖ ≤ r := by
      by_contra! hgt
      set q : ℝ := ‖μ‖ / r
      have hq1 : 1 < q := (one_lt_div hr_pos).mpr hgt
      set δ : ℝ := q - 1
      have hδ_pos : 0 < δ := sub_pos.mpr hq1
      let N : ℕ := Nat.ceil ((2 * η⁻¹) / δ) + 1
      have hN_gt : 2 * η⁻¹ < q ^ N := by
        have h1 : 2 * η⁻¹ < 1 + (N : ℝ) * δ := by
          have hc : (2 * η⁻¹) / δ ≤ (Nat.ceil ((2 * η⁻¹) / δ) : ℝ) := Nat.le_ceil _
          have hc' : 2 * η⁻¹ ≤ (Nat.ceil ((2 * η⁻¹) / δ) : ℝ) * δ := (div_le_iff₀ hδ_pos).mp hc
          dsimp [N]; push_cast; linarith
        have h2 : 1 + (N : ℝ) * δ ≤ (1 + δ) ^ N := one_add_mul_le_pow_nat hδ_pos.le N
        have hq_eq : 1 + δ = q := by dsimp [δ]; ring
        rw [hq_eq] at h2
        exact h1.trans_le h2
      have hact : SuperOp.pow ψ N X = (μ ^ N) • X := by
        change (SuperOp.pow ψ N).toLinearMap X = (μ ^ N) • X
        rw [SuperOp.pow_toLinearMap]
        exact hX.pow_apply N
      have htn_eq : (SuperOp.pow ψ N X).traceNorm = ‖μ‖ ^ N * X.traceNorm := by
        rw [hact, Matrix.traceNorm_smul, norm_pow]
      have htn_le : (SuperOp.pow ψ N X).traceNorm ≤ (2 * (η⁻¹ * r ^ N)) * X.traceNorm :=
        ((SuperOp.pow ψ N).traceNorm_apply_le X).trans
          (mul_le_mul_of_nonneg_right (hpow_norm N) hX_tn_pos.le)
      rw [htn_eq] at htn_le
      have hcancel : ‖μ‖ ^ N ≤ 2 * η⁻¹ * r ^ N := by
        have h := le_of_mul_le_mul_right htn_le hX_tn_pos
        linarith
      have hdiv : q ^ N ≤ 2 * η⁻¹ := by
        dsimp [q]
        rw [div_pow, div_le_iff₀ (pow_pos hr_pos N)]
        exact hcancel
      exact not_lt_of_ge hdiv hN_gt
    calc (‖μ‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖μ‖ := (ENNReal.ofReal_eq_coe_nnreal (norm_nonneg μ)).symm
      _ ≤ ENNReal.ofReal r := ENNReal.ofReal_le_ofReal hμ_le
  · have hmem : (r : ℂ) ∈ spectrum ℂ ψ.toLinearMap := by
      have hev : ψ.toLinearMap.HasEigenvector (r : ℂ) R.mat :=
        ⟨Module.End.mem_eigenspace_iff.mpr hψ.apply_perronRightState, hR_ne⟩
      exact (Module.End.hasEigenvalue_of_hasEigenvector hev).mem_spectrum
    have hnorm_eq : ENNReal.ofReal r = (‖(r : ℂ)‖₊ : ℝ≥0∞) := by
      calc ENNReal.ofReal r
          = ENNReal.ofReal ‖(r : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
        _ = (‖(r : ℂ)‖₊ : ℝ≥0∞) := ENNReal.ofReal_eq_coe_nnreal (norm_nonneg (r : ℂ))
    rw [hnorm_eq]
    exact le_iSup₂ (f := fun (k : ℂ) (_ : k ∈ spectrum ℂ ψ.toLinearMap) ↦ (‖k‖₊ : ℝ≥0∞))
      (r : ℂ) hmem

/-- Real-valued form of `spectralRadius_eq_perronEigenvalue`. -/
theorem IsStrictlyPositiveSuperOp.spectralRadius_toReal_eq_perronEigenvalue {D : ℕ} [NeZero D]
    {ψ : SuperOp D} (hψ : IsStrictlyPositiveSuperOp ψ) :
    (spectralRadius ℂ ψ.toLinearMap).toReal = perronEigenvalue ψ := by
  rw [hψ.spectralRadius_eq_perronEigenvalue, ENNReal.toReal_ofReal hψ.perronEigenvalue_pos.le]

/-! ### 3. Random Perron–Frobenius eigenmatrices of a dynamical propagator -/

section RandomEigenmatrices

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {env : StationaryEnvironment Ω} {D : ℕ} [NeZero D]

/-- Random right Perron–Frobenius eigenmatrix $R_{s,t}(\omega) \in \mathbb{S}_D$ of a dynamical
propagator $\varphi_{s,t}^\omega$, equal to the unique normalized right eigenmatrix on
$\{c(\varphi_{s,t}) < 1\}$ and $\frac{1}{D}\mathbb{I}_D$ on $\{c(\varphi_{s,t}) = 1\}$. -/
noncomputable def DynamicalPropagator.rightEigenstate (prop : DynamicalPropagator env D)
    (s t : ℝ) (ω : Ω) : DensityMatrix D :=
  perronRightState (prop.φ s t ω)

/-- Random left Perron–Frobenius eigenmatrix $L_{s,t}(\omega) \in \mathbb{S}_D$ of a dynamical
propagator $\varphi_{s,t}^\omega$, equal to the unique normalized left eigenmatrix on
$\{c(\varphi_{s,t}) < 1\}$ and $\frac{1}{D}\mathbb{I}_D$ on $\{c(\varphi_{s,t}) = 1\}$. -/
noncomputable def DynamicalPropagator.leftEigenstate (prop : DynamicalPropagator env D)
    (s t : ℝ) (ω : Ω) : DensityMatrix D :=
  perronLeftState (prop.φ s t ω)

omit [NeZero D] in
/-- Real-valued spectral radius $\Lambda_{s,t}(\omega)$ of $\varphi_{s,t}^\omega$. -/
noncomputable def DynamicalPropagator.perronSpectralRadius (prop : DynamicalPropagator env D)
    (s t : ℝ) (ω : Ω) : ℝ :=
  (spectralRadius ℂ (prop.φ s t ω).toLinearMap).toReal

lemma DynamicalPropagator.rightEigenstate_def (prop : DynamicalPropagator env D)
    (s t : ℝ) (ω : Ω) :
    prop.rightEigenstate s t ω = perronRightState (prop.φ s t ω) := by rfl

lemma DynamicalPropagator.leftEigenstate_def (prop : DynamicalPropagator env D)
    (s t : ℝ) (ω : Ω) :
    prop.leftEigenstate s t ω = perronLeftState (prop.φ s t ω) := by rfl

omit [NeZero D] in
lemma DynamicalPropagator.perronSpectralRadius_def (prop : DynamicalPropagator env D)
    (s t : ℝ) (ω : Ω) :
    prop.perronSpectralRadius s t ω = (spectralRadius ℂ (prop.φ s t ω).toLinearMap).toReal := by
  rfl

/-- Borel measurability of $\omega \mapsto R_{s,t}(\omega)$ for $s \le t$. -/
lemma DynamicalPropagator.measurable_rightEigenstate (prop : DynamicalPropagator env D)
    {s t : ℝ} (hst : s ≤ t) :
    Measurable (prop.rightEigenstate s t) :=
  (measurable_perronRightState D).comp (prop.measurable_φ hst)

/-- Borel measurability of $\omega \mapsto L_{s,t}(\omega)$ for $s \le t$. -/
lemma DynamicalPropagator.measurable_leftEigenstate (prop : DynamicalPropagator env D)
    {s t : ℝ} (hst : s ≤ t) :
    Measurable (prop.leftEigenstate s t) :=
  (measurable_perronLeftState D).comp (prop.measurable_φ hst)

/-- On the event $\{c(\varphi_{s,t}^\omega) = 1\}$, $R_{s,t}(\omega) = \frac{1}{D}\mathbb{I}_D$. -/
lemma DynamicalPropagator.rightEigenstate_of_contractionCoeff_eq_one
    (prop : DynamicalPropagator env D) {s t : ℝ} {ω : Ω}
    (hc : contractionCoeff (prop.φ s t ω) = 1) :
    prop.rightEigenstate s t ω = maximallyMixedState D :=
  perronRightState_of_contractionCoeff_eq_one hc

/-- On the event $\{c(\varphi_{s,t}^\omega) = 1\}$, $L_{s,t}(\omega) = \frac{1}{D}\mathbb{I}_D$. -/
lemma DynamicalPropagator.leftEigenstate_of_contractionCoeff_eq_one
    (prop : DynamicalPropagator env D) {s t : ℝ} {ω : Ω}
    (hc : contractionCoeff (prop.φ s t ω) = 1) :
    prop.leftEigenstate s t ω = maximallyMixedState D :=
  perronLeftState_of_contractionCoeff_eq_one hc

omit [NeZero D] in
private lemma isStrictlyPositive_of_bothCone_of_lt_one {ψ : SuperOp D}
    (hcone : ψ ∈ BothPosFaithfulCone D) (hc : contractionCoeff ψ < 1) :
    IsStrictlyPositiveSuperOp ψ := by
  obtain ⟨h1, h2⟩ := (mem_bothPosFaithfulCone_iff ψ).mp hcone
  exact (contractionCoeff_lt_one_iff_isStrictlyPositiveSuperOp h1 h2).mp hc

/-- Projective fixed-point identity $\varphi_{s,t}^\omega \cdot R_{s,t}(\omega) = R_{s,t}(\omega)$
whenever $\varphi_{s,t}^\omega \in \mathcal{P}(\mathbb{M}_D) \cap \mathcal{P}^\dagger$ and
$c(\varphi_{s,t}^\omega) < 1$. -/
theorem DynamicalPropagator.projectiveAction_rightEigenstate_of_contractionCoeff_lt_one
    (prop : DynamicalPropagator env D) {s t : ℝ} {ω : Ω}
    (hcone : prop.φ s t ω ∈ BothPosFaithfulCone D) (hc : contractionCoeff (prop.φ s t ω) < 1) :
    projectiveAction (prop.φ s t ω) (prop.rightEigenstate s t ω) = prop.rightEigenstate s t ω :=
  (isStrictlyPositive_of_bothCone_of_lt_one hcone hc).projectiveAction_perronRightState

/-- Projective fixed-point identity $(\varphi_{s,t}^\omega)^\dagger \cdot L_{s,t}(\omega) =
L_{s,t}(\omega)$ whenever $\varphi_{s,t}^\omega \in \mathcal{P}(\mathbb{M}_D) \cap
\mathcal{P}^\dagger$ and $c(\varphi_{s,t}^\omega) < 1$. -/
theorem DynamicalPropagator.projectiveAction_leftEigenstate_of_contractionCoeff_lt_one
    (prop : DynamicalPropagator env D) {s t : ℝ} {ω : Ω}
    (hcone : prop.φ s t ω ∈ BothPosFaithfulCone D) (hc : contractionCoeff (prop.φ s t ω) < 1) :
    projectiveAction (superOpAdjoint (prop.φ s t ω)) (prop.leftEigenstate s t ω) =
      prop.leftEigenstate s t ω :=
  (isStrictlyPositive_of_bothCone_of_lt_one hcone hc).projectiveAction_perronLeftState

/-- Interior-state membership $R_{s,t}(\omega) \in \mathbb{S}_D^\circ$ on
$\{c(\varphi_{s,t}^\omega) < 1\}$ inside the faithful positive cone. -/
theorem DynamicalPropagator.isInteriorState_rightEigenstate_of_contractionCoeff_lt_one
    (prop : DynamicalPropagator env D) {s t : ℝ} {ω : Ω}
    (hcone : prop.φ s t ω ∈ BothPosFaithfulCone D) (hc : contractionCoeff (prop.φ s t ω) < 1) :
    IsInteriorState (prop.rightEigenstate s t ω) :=
  (isStrictlyPositive_of_bothCone_of_lt_one hcone hc).isInteriorState_perronRightState

/-- Interior-state membership $L_{s,t}(\omega) \in \mathbb{S}_D^\circ$ on
$\{c(\varphi_{s,t}^\omega) < 1\}$ inside the faithful positive cone. -/
theorem DynamicalPropagator.isInteriorState_leftEigenstate_of_contractionCoeff_lt_one
    (prop : DynamicalPropagator env D) {s t : ℝ} {ω : Ω}
    (hcone : prop.φ s t ω ∈ BothPosFaithfulCone D) (hc : contractionCoeff (prop.φ s t ω) < 1) :
    IsInteriorState (prop.leftEigenstate s t ω) :=
  (isStrictlyPositive_of_bothCone_of_lt_one hcone hc).isInteriorState_perronLeftState

/-- Strict positivity $\Lambda_{s,t}(\omega) > 0$ of the spectral radius on
$\{c(\varphi_{s,t}^\omega) < 1\}$ inside the faithful positive cone. -/
theorem DynamicalPropagator.perronSpectralRadius_pos_of_contractionCoeff_lt_one
    (prop : DynamicalPropagator env D) {s t : ℝ} {ω : Ω}
    (hcone : prop.φ s t ω ∈ BothPosFaithfulCone D) (hc : contractionCoeff (prop.φ s t ω) < 1) :
    0 < prop.perronSpectralRadius s t ω := by
  have hsp := isStrictlyPositive_of_bothCone_of_lt_one hcone hc
  rw [perronSpectralRadius_def, hsp.spectralRadius_toReal_eq_perronEigenvalue]
  exact hsp.perronEigenvalue_pos

/-- Right Perron–Frobenius eigenmatrix equation
$\varphi_{s,t}^\omega(R_{s,t}(\omega)) = \Lambda_{s,t}(\omega) R_{s,t}(\omega)$ on
$\{c(\varphi_{s,t}^\omega) < 1\}$ inside the faithful positive cone. -/
theorem DynamicalPropagator.apply_rightEigenstate_of_contractionCoeff_lt_one
    (prop : DynamicalPropagator env D) {s t : ℝ} {ω : Ω}
    (hcone : prop.φ s t ω ∈ BothPosFaithfulCone D) (hc : contractionCoeff (prop.φ s t ω) < 1) :
    prop.φ s t ω (prop.rightEigenstate s t ω).mat =
      (prop.perronSpectralRadius s t ω : ℂ) • (prop.rightEigenstate s t ω).mat := by
  have hsp := isStrictlyPositive_of_bothCone_of_lt_one hcone hc
  rw [perronSpectralRadius_def, hsp.spectralRadius_toReal_eq_perronEigenvalue]
  exact hsp.apply_perronRightState

/-- Left Perron–Frobenius eigenmatrix equation
$(\varphi_{s,t}^\omega)^\dagger(L_{s,t}(\omega)) = \Lambda_{s,t}(\omega) L_{s,t}(\omega)$ on
$\{c(\varphi_{s,t}^\omega) < 1\}$ inside the faithful positive cone. -/
theorem DynamicalPropagator.apply_leftEigenstate_of_contractionCoeff_lt_one
    (prop : DynamicalPropagator env D) {s t : ℝ} {ω : Ω}
    (hcone : prop.φ s t ω ∈ BothPosFaithfulCone D) (hc : contractionCoeff (prop.φ s t ω) < 1) :
    superOpAdjoint (prop.φ s t ω) (prop.leftEigenstate s t ω).mat =
      (prop.perronSpectralRadius s t ω : ℂ) • (prop.leftEigenstate s t ω).mat := by
  have hsp := isStrictlyPositive_of_bothCone_of_lt_one hcone hc
  rw [perronSpectralRadius_def, hsp.spectralRadius_toReal_eq_perronEigenvalue]
  exact hsp.apply_perronLeftState

/-- Uniqueness of $R_{s,t}(\omega)$ and $\Lambda_{s,t}(\omega)$ on $\{c(\varphi_{s,t}^\omega) < 1\}$
inside the faithful positive cone. -/
theorem DynamicalPropagator.eq_rightEigenstate_of_apply_eq_smul
    (prop : DynamicalPropagator env D) {s t : ℝ} {ω : Ω}
    (hcone : prop.φ s t ω ∈ BothPosFaithfulCone D) (hc : contractionCoeff (prop.φ s t ω) < 1)
    {R : DensityMatrix D} {μ : ℂ} (hR : prop.φ s t ω R.mat = μ • R.mat) :
    R = prop.rightEigenstate s t ω ∧ μ = (prop.perronSpectralRadius s t ω : ℂ) := by
  have hsp := isStrictlyPositive_of_bothCone_of_lt_one hcone hc
  rw [perronSpectralRadius_def, hsp.spectralRadius_toReal_eq_perronEigenvalue]
  exact hsp.eq_perronRightState_of_apply_eq_smul hR

/-- Uniqueness of $L_{s,t}(\omega)$ and $\Lambda_{s,t}(\omega)$ on $\{c(\varphi_{s,t}^\omega) < 1\}$
inside the faithful positive cone. -/
theorem DynamicalPropagator.eq_leftEigenstate_of_apply_eq_smul
    (prop : DynamicalPropagator env D) {s t : ℝ} {ω : Ω}
    (hcone : prop.φ s t ω ∈ BothPosFaithfulCone D) (hc : contractionCoeff (prop.φ s t ω) < 1)
    {L : DensityMatrix D} {μ : ℂ} (hL : superOpAdjoint (prop.φ s t ω) L.mat = μ • L.mat) :
    L = prop.leftEigenstate s t ω ∧ μ = (prop.perronSpectralRadius s t ω : ℂ) := by
  have hsp := isStrictlyPositive_of_bothCone_of_lt_one hcone hc
  rw [perronSpectralRadius_def, hsp.spectralRadius_toReal_eq_perronEigenvalue]
  exact hsp.eq_perronLeftState_of_apply_eq_smul hL

/-- For any $\lambda \in (0, 1)$, almost surely for all $r > 0$, $|s| \le r$, and
$t \ge T_{\lambda, r}(\omega)$, both $c(\varphi_{s,s+t}^\omega) < 1$ and
$c(\varphi_{s-t,s}^\omega) < 1$ hold together with the right and left Perron–Frobenius eigenmatrix
identities. -/
theorem DynamicalPropagator.ae_contractionCoeff_lt_one_and_eigenmatrices
    (prop : DynamicalPropagator env D) (h1 : prop.SatisfiesAssumption1)
    (h2 : prop.SatisfiesAssumption2) {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    ∀ᵐ ω ∂env.ℙ, ∀ r : ℝ, 0 < r → ∀ s : ℝ, |s| ≤ r →
      ∀ t : ℝ, (thresholdT prop lam r ω : ℝ) ≤ t →
        (contractionCoeff (prop.φ s (s + t) ω) < 1 ∧
          prop.φ s (s + t) ω (prop.rightEigenstate s (s + t) ω).mat =
            (prop.perronSpectralRadius s (s + t) ω : ℂ) •
              (prop.rightEigenstate s (s + t) ω).mat ∧
          superOpAdjoint (prop.φ s (s + t) ω) (prop.leftEigenstate s (s + t) ω).mat =
            (prop.perronSpectralRadius s (s + t) ω : ℂ) •
              (prop.leftEigenstate s (s + t) ω).mat) ∧
        (contractionCoeff (prop.φ (s - t) s ω) < 1 ∧
          prop.φ (s - t) s ω (prop.rightEigenstate (s - t) s ω).mat =
            (prop.perronSpectralRadius (s - t) s ω : ℂ) •
              (prop.rightEigenstate (s - t) s ω).mat ∧
          superOpAdjoint (prop.φ (s - t) s ω) (prop.leftEigenstate (s - t) s ω).mat =
            (prop.perronSpectralRadius (s - t) s ω : ℂ) •
              (prop.leftEigenstate (s - t) s ω).mat) := by
  filter_upwards [h1, muRate_lt_one_ae prop h1 h2 hlam0,
    prop.ae_iSup_contractionCoeff_le_muRate_floor h1 h2 hlam0 hlam1] with
    ω hcone hμ_lt hdecay r hr s hs t ht
  have hs_mem : s ∈ Set.Icc (-r) r := abs_le.mp hs
  have ht2 : 2 ≤ t :=
    (by exact_mod_cast two_le_thresholdT prop lam r ω : (2 : ℝ) ≤ _).trans ht
  have hf2 : 2 ≤ Nat.floor t := Nat.le_floor (by norm_num; exact ht2)
  have hμ_pos : 0 < muRate prop lam ω := muRate_pos prop hlam0.le hlam1 ω
  have hrpow_lt : (muRate prop lam ω) ^ (Nat.floor t - 1) < 1 :=
    pow_lt_one₀ hμ_pos.le hμ_lt (by omega)
  have hbdd : BddAbove (Set.range fun u : ℝ ↦ ⨆ (_ : u ∈ Set.Icc (-r) r),
      max (contractionCoeff (prop.φ u (u + t) ω)) (contractionCoeff (prop.φ (u - t) u ω))) :=
    ⟨1, by
      rintro _ ⟨u, rfl⟩; dsimp only
      by_cases hu : u ∈ Set.Icc (-r) r
      · simp only [hu, ciSup_pos]
        exact max_le (contractionCoeff_le_one _) (contractionCoeff_le_one _)
      · have : IsEmpty (u ∈ Set.Icc (-r) r) := ⟨hu⟩
        rw [Real.iSup_of_isEmpty]; exact zero_le_one⟩
  have hmax_le : max (contractionCoeff (prop.φ s (s + t) ω))
      (contractionCoeff (prop.φ (s - t) s ω)) ≤ (muRate prop lam ω) ^ (Nat.floor t - 1) := by
    refine (le_trans ?_ (le_ciSup hbdd s)).trans (hdecay r hr.le t ht)
    simp only [hs_mem, ciSup_pos, le_rfl]
  have hc_pos : contractionCoeff (prop.φ s (s + t) ω) < 1 :=
    ((le_max_left _ _).trans hmax_le).trans_lt hrpow_lt
  have hc_neg : contractionCoeff (prop.φ (s - t) s ω) < 1 :=
    ((le_max_right _ _).trans hmax_le).trans_lt hrpow_lt
  have hcone_pos : prop.φ s (s + t) ω ∈ BothPosFaithfulCone D := hcone (by linarith)
  have hcone_neg : prop.φ (s - t) s ω ∈ BothPosFaithfulCone D := hcone (by linarith)
  exact ⟨⟨hc_pos, prop.apply_rightEigenstate_of_contractionCoeff_lt_one hcone_pos hc_pos,
      prop.apply_leftEigenstate_of_contractionCoeff_lt_one hcone_pos hc_pos⟩,
    ⟨hc_neg, prop.apply_rightEigenstate_of_contractionCoeff_lt_one hcone_neg hc_neg,
      prop.apply_leftEigenstate_of_contractionCoeff_lt_one hcone_neg hc_neg⟩⟩

/-- Almost surely, for every fixed $t \in \mathbb{R}$ eventually as $s \to -\infty$, and for every
fixed $s \in \mathbb{R}$ eventually as $t \to \infty$, $\varphi_{s,t}^\omega$ is strictly
contractive ($c(\varphi_{s,t}^\omega) < 1$) and satisfies the right and left Perron–Frobenius
eigenmatrix equations. -/
theorem DynamicalPropagator.ae_eventually_eigenmatrices
    (prop : DynamicalPropagator env D) (h1 : prop.SatisfiesAssumption1)
    (h2 : prop.SatisfiesAssumption2) :
    ∀ᵐ ω ∂env.ℙ,
      (∀ t : ℝ, ∀ᶠ s : ℝ in atBot,
        contractionCoeff (prop.φ s t ω) < 1 ∧
        prop.φ s t ω (prop.rightEigenstate s t ω).mat =
          (prop.perronSpectralRadius s t ω : ℂ) • (prop.rightEigenstate s t ω).mat ∧
        superOpAdjoint (prop.φ s t ω) (prop.leftEigenstate s t ω).mat =
          (prop.perronSpectralRadius s t ω : ℂ) • (prop.leftEigenstate s t ω).mat) ∧
      (∀ s : ℝ, ∀ᶠ t : ℝ in atTop,
        contractionCoeff (prop.φ s t ω) < 1 ∧
        prop.φ s t ω (prop.rightEigenstate s t ω).mat =
          (prop.perronSpectralRadius s t ω : ℂ) • (prop.rightEigenstate s t ω).mat ∧
        superOpAdjoint (prop.φ s t ω) (prop.leftEigenstate s t ω).mat =
          (prop.perronSpectralRadius s t ω : ℂ) • (prop.leftEigenstate s t ω).mat) := by
  filter_upwards [prop.ae_contractionCoeff_lt_one_and_eigenmatrices h1 h2
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)] with ω hω
  refine ⟨fun t ↦ ?_, fun s ↦ ?_⟩
  · let r : ℝ := |t| + 1
    filter_upwards [eventually_le_atBot (t - ((thresholdT prop (1 / 2) r ω : ℝ) + 1))] with s hs
    have hd := (hω r (by positivity) t (by dsimp [r]; linarith) (t - s) (by linarith)).2
    simpa only [sub_sub_cancel] using hd
  · let r : ℝ := |s| + 1
    filter_upwards [eventually_ge_atTop (s + ((thresholdT prop (1 / 2) r ω : ℝ) + 1))] with t ht
    have hd := (hω r (by positivity) s (by dsimp [r]; linarith) (t - s) (by linarith)).1
    simpa only [add_sub_cancel] using hd

end RandomEigenmatrices

end Papers.arxiv_2509_08924
