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

public import Papers.arxiv_2509_08924.AsymptoticStates

/-!
# Rank-One Convergence of Trace-Normalized Quantum Propagators

Constructs the rank-one limit super-operators $\Xi_{s,t}^\omega(X) = \mathrm{Tr}(Z'_s(\omega) X)
Z_t(\omega)$ and proves uniform contraction-coefficient bounds for the trace-normalized
propagators $\widetilde{\varphi}_{s,t}^\omega = \varphi_{s,t}^\omega /
\mathrm{Tr}((\varphi_{s,t}^\omega)^\dagger(\mathbb{I}))$, deriving the $1 \to 1$ operator-norm
exponential convergence and asymptotic limits from Section 1.2 and Section 3.4 of Pathirana and
Schenker (`arXiv:2509.08924v1`).

## Main declarations

* `Papers.«arxiv-2509.08924».DynamicalPropagator.rankOneLimitOp`: rank-one limit super-operator
  $\Xi_{s,t}^\omega(X) = \mathrm{Tr}(Z'_s(\omega) X) Z_t(\omega)$ with Borel measurability of
  both $\Xi_{s,t}$ and $\widetilde{\varphi}_{s,t}$.
* `Papers.«arxiv-2509.08924».DynamicalPropagator.ae_iSup_traceNorm_normalized_sub_rankOneLimitOp_le`
  : almost-sure uniform state bound
  $\sup_{\rho \in \mathbb{S}_D} \|\widetilde{\varphi}_{s,t}^\omega(\rho) -
  \Xi_{s,t}^\omega(\rho)\|_1 \le 4 \, c(\varphi_{s,t}^\omega)$ for all $s < t$.
* `DynamicalPropagator.ae_norm_normalizedSuperOp_sub_rankOneLimitOp_le_eight_mul`,
  `ae_norm_normalizedSuperOp_sub_rankOneLimitOp_le`: $1 \to 1$ operator-norm bound
  $\|\widetilde{\varphi}_{s,t}^\omega - \Xi_{s,t}^\omega\|_{1 \to 1} \le 8 \,
  c(\varphi_{s,t}^\omega)$ for all $s < t$, and exponential convergence on bounded intervals.
* `ae_tendsto_norm_normalizedSuperOp_sub_rankOneLimitOp`: almost-sure limits in $1 \to 1$ trace
  operator norm as $s \to -\infty$ and $t \to \infty$.

## Source correspondence

Corresponds to `Sections/1_intro.tex` and
`Sections/3_basic_results.tex`, Subsection 3.4:
* `1_intro.tex` lines 290–305 (`\label{eq:sup_op}`): `rankOneLimitOp`.
* `\label{lemma:sup_op_c_bounds}` (`3_basic_results.tex`, lines 362–428):
  `ae_iSup_traceNorm_normalized_sub_rankOneLimitOp_le`.
* `\label{thm:super-op-convergence}` (`1_intro.tex`, lines 309–329; `3_basic_results.tex`,
  lines 430–441): `ae_norm_normalizedSuperOp_sub_rankOneLimitOp_le_eight_mul`,
  `ae_norm_normalizedSuperOp_sub_rankOneLimitOp_le`.
* `1_intro.tex` lines 331–350 (Corollary following `\label{thm:super-op-convergence}`):
  `ae_tendsto_norm_normalizedSuperOp_sub_rankOneLimitOp`.

-/

public section

open Filter Function MeasureTheory Metric Set Topology Matrix
open scoped ComplexOrder ENNReal NNReal

namespace Papers.arxiv_2509_08924

section RankOneConvergence

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {env : StationaryEnvironment Ω} {D : ℕ} [NeZero D]

/-! ### 1. Rank-one limit super-operator and Borel measurability -/

/-- Rank-one limit super-operator
$\Xi_{s,t}^\omega(X) = \mathrm{Tr}(Z'_s(\omega) X) Z_t(\omega)$. -/
noncomputable def DynamicalPropagator.rankOneLimitOp (prop : DynamicalPropagator env D)
    (s t : ℝ) (ω : Ω) : SuperOp D :=
  rankOneSuperOp (prop.limitStateZDual s ω).mat (prop.limitStateZ t ω).mat

lemma DynamicalPropagator.rankOneLimitOp_def (prop : DynamicalPropagator env D)
    (s t : ℝ) (ω : Ω) :
    prop.rankOneLimitOp s t ω =
      rankOneSuperOp (prop.limitStateZDual s ω).mat (prop.limitStateZ t ω).mat := by
  rfl

@[simp]
lemma DynamicalPropagator.rankOneLimitOp_apply (prop : DynamicalPropagator env D)
    (s t : ℝ) (ω : Ω) (X : Matrix (Fin D) (Fin D) ℂ) :
    prop.rankOneLimitOp s t ω X =
      ((prop.limitStateZDual s ω).mat * X).trace • (prop.limitStateZ t ω).mat := by
  rw [DynamicalPropagator.rankOneLimitOp_def, rankOneSuperOp_apply]

omit [NeZero D] in
private lemma continuous_sum_superOp {X : Type*} [TopologicalSpace X] {ι : Type*}
    (s : Finset ι) (f : ι → X → SuperOp D) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous fun _ : X ↦ (0 : SuperOp D))
  | @insert a s has ih =>
    simp_rw [Finset.sum_insert has]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

omit [NeZero D] in
private lemma continuous_rankOneSuperOp_pair :
    Continuous (fun p : Matrix (Fin D) (Fin D) ℂ × Matrix (Fin D) (Fin D) ℂ ↦
      rankOneSuperOp p.1 p.2) := by
  have hsum : (fun p : Matrix (Fin D) (Fin D) ℂ × Matrix (Fin D) (Fin D) ℂ ↦
      rankOneSuperOp p.1 p.2) =
      fun p ↦ ∑ i : Fin D, ∑ j : Fin D, ∑ k : Fin D, ∑ l : Fin D,
        (p.1 i j * p.2 k l) •
          rankOneSuperOp (Matrix.single i j (1 : ℂ)) (Matrix.single k l (1 : ℂ)) := by
    funext p
    refine SuperOp.ext fun Y ↦ ?_
    have hsum_apply : ∀ (f : Fin D → SuperOp D) (M : Matrix (Fin D) (Fin D) ℂ),
        (∑ x : Fin D, f x) M = ∑ x : Fin D, f x M := by
      intro f M
      have aux : ∀ (s : Finset (Fin D)), (∑ x ∈ s, f x) M = ∑ x ∈ s, f x M := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty => simp [SuperOp.zero_apply]
        | @insert x s hxs ih => simp [Finset.sum_insert hxs, SuperOp.add_apply, ih]
      exact aux Finset.univ
    have htr_single : ∀ (i j : Fin D) (M : Matrix (Fin D) (Fin D) ℂ),
        (Matrix.single i j (1 : ℂ) * M).trace = M j i := fun i j M ↦ by
      rw [Matrix.trace]
      simp only [Matrix.diag_apply, Matrix.mul_apply]
      rw [Fintype.sum_eq_single i]
      · rw [Fintype.sum_eq_single j]
        · simp [Matrix.single]
        · intro v hv
          have h0 : Matrix.single i j (1 : ℂ) i v = 0 := by simp [Matrix.single, hv.symm]
          rw [h0, zero_mul]
      · intro u hu
        refine Finset.sum_eq_zero fun v _ ↦ ?_
        have h0 : Matrix.single i j (1 : ℂ) u v = 0 := by simp [Matrix.single, hu.symm]
        rw [h0, zero_mul]
    change rankOneSuperOp p.1 p.2 Y =
      (∑ i : Fin D, ∑ j : Fin D, ∑ k : Fin D, ∑ l : Fin D,
        (p.1 i j * p.2 k l) •
          rankOneSuperOp (Matrix.single i j (1 : ℂ)) (Matrix.single k l (1 : ℂ))) Y
    rw [hsum_apply]
    simp_rw [hsum_apply]
    simp only [SuperOp.smul_apply, rankOneSuperOp_apply, htr_single]
    ext a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fintype.sum_eq_single a]
    · rw [Fintype.sum_eq_single b]
      · simp only [Matrix.single_apply, and_self, ↓reduceIte, mul_one]
        ring
      · intro l hl
        have h0 : Matrix.single a l (1 : ℂ) a b = 0 := by simp [Matrix.single, hl]
        rw [h0, mul_zero, mul_zero]
    · intro k hk
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      have h0 : Matrix.single k l (1 : ℂ) a b = 0 := by simp [Matrix.single, hk]
      rw [h0, mul_zero, mul_zero]
  rw [hsum]
  refine continuous_sum_superOp Finset.univ _ fun i _ ↦
    continuous_sum_superOp Finset.univ _ fun j _ ↦
    continuous_sum_superOp Finset.univ _ fun k _ ↦
    continuous_sum_superOp Finset.univ _ fun l _ ↦ ?_
  have hc1 : Continuous (fun p : Matrix (Fin D) (Fin D) ℂ × Matrix (Fin D) (Fin D) ℂ ↦
      p.1 i j * p.2 k l) :=
    (Continuous.matrix_elem continuous_fst i j).mul
      (Continuous.matrix_elem continuous_snd k l)
  exact hc1.smul continuous_const

omit [NeZero D] in
private lemma continuous_rankOneSuperOp_coord :
    Continuous (fun p : DensityMatrix D × DensityMatrix D ↦
      rankOneSuperOp p.1.mat p.2.mat) :=
  continuous_rankOneSuperOp_pair.comp
    ((continuous_densityMatrix_mat D).prodMap (continuous_densityMatrix_mat D))

/-- Borel measurability of $\omega \mapsto \Xi_{s,t}^\omega$ for all $s, t \in \mathbb{R}$. -/
@[fun_prop]
lemma DynamicalPropagator.measurable_rankOneLimitOp (prop : DynamicalPropagator env D)
    (s t : ℝ) :
    Measurable (prop.rankOneLimitOp s t) := by
  change Measurable fun ω ↦
    rankOneSuperOp (prop.limitStateZDual s ω).mat (prop.limitStateZ t ω).mat
  exact continuous_rankOneSuperOp_coord.measurable.comp
    ((prop.measurable_limitStateZDual s).prodMk (prop.measurable_limitStateZ t))

omit [NeZero D] in
/-- Borel measurability of $\omega \mapsto \widetilde{\varphi}_{s,t}^\omega$ whenever $s \le t$. -/
@[fun_prop]
lemma DynamicalPropagator.measurable_normalizedSuperOp_φ (prop : DynamicalPropagator env D)
    {s t : ℝ} (hst : s ≤ t) :
    Measurable (fun ω : Ω ↦ normalizedSuperOp (prop.φ s t ω)) := by
  have hnorm : Measurable (normalizedSuperOp : SuperOp D → SuperOp D) := by
    have hinv : Measurable (fun ψ : SuperOp D ↦ ((superOpAdjoint ψ 1).trace)⁻¹) :=
      measurable_inv.comp ((continuous_superOp_trace_apply 1).comp
        (continuous_superOpAdjoint D)).measurable
    have heq : (normalizedSuperOp : SuperOp D → SuperOp D) =
        fun ψ ↦ ((superOpAdjoint ψ 1).trace)⁻¹ • ψ := by
      funext ψ; ext X
      rw [normalizedSuperOp_apply, SuperOp.smul_apply]
    rw [heq]
    exact hinv.smul measurable_id
  exact hnorm.comp (prop.measurable_φ hst)

/-! ### 2. Lemma 3.8 and the `8 * c` operator-norm bound -/

omit [NeZero D] in
private lemma bothCone_left' {φ : SuperOp D} (h : φ ∈ BothPosFaithfulCone D) :
    InPosFaithfulCone φ := ((mem_bothPosFaithfulCone_iff φ).mp h).1

omit [NeZero D] in
private lemma bothCone_right' {φ : SuperOp D} (h : φ ∈ BothPosFaithfulCone D) :
    InPosFaithfulCone (superOpAdjoint φ) := ((mem_bothPosFaithfulCone_iff φ).mp h).2

private lemma traceNorm_normalized_sub_rankOne_le {ψ : SuperOp D}
    (hψ : ψ ∈ BothPosFaithfulCone D) (Z Z' : DensityMatrix D)
    (hZ : ∀ ρ : DensityMatrix D, dist (projectiveAction ψ ρ) Z ≤ 2 * contractionCoeff ψ)
    (hZ' : dist (projectiveAction (superOpAdjoint ψ) (maximallyMixedState D)) Z' ≤
      2 * contractionCoeff ψ) (ρ : DensityMatrix D) :
    (normalizedSuperOp ψ ρ.mat - rankOneSuperOp Z'.mat Z.mat ρ.mat).traceNorm ≤
      4 * contractionCoeff ψ := by
  have hcone := bothCone_left' hψ
  have hadj_cone := bothCone_right' hψ
  have hadj_tr_pos : 0 < Complex.re (superOpAdjoint ψ 1).trace := hadj_cone.re_trace_one_pos
  have hadj_tr_eq : (superOpAdjoint ψ 1).trace = (Complex.re (superOpAdjoint ψ 1).trace : ℂ) :=
    hadj_cone.trace_one_eq_ofReal_re
  have hψ_tr_pos : 0 < Complex.re (ψ ρ.mat).trace := hcone.re_trace_pos ρ
  have hψ_tr_eq : (ψ ρ.mat).trace = (Complex.re (ψ ρ.mat).trace : ℂ) := hcone.trace_eq_ofReal_re ρ
  have hre_le : Complex.re (ψ ρ.mat).trace ≤ Complex.re (superOpAdjoint ψ 1).trace := by
    have hnn := re_hsInner_nonneg_of_posSemidef
      (hadj_cone.posSemidef_apply Matrix.PosSemidef.one) ρ.one_sub_posSemidef
    have hhs : hsInner (superOpAdjoint ψ 1) ((1 : Matrix (Fin D) (Fin D) ℂ) - ρ.mat) =
        (superOpAdjoint ψ 1).trace - (ψ ρ.mat).trace := by
      rw [hsInner_def, Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub,
        (hadj_cone.posSemidef_apply Matrix.PosSemidef.one).isHermitian.eq,
        hcone.isPositive.trace_apply_eq_trace_adjoint_one_mul ρ.mat]
    rw [hhs, Complex.sub_re] at hnn
    linarith
  let α : ℝ := Complex.re (ψ ρ.mat).trace / Complex.re (superOpAdjoint ψ 1).trace
  have hα0 : 0 ≤ α := div_nonneg hψ_tr_pos.le hadj_tr_pos.le
  have hα1 : α ≤ 1 := (div_le_one hadj_tr_pos).mpr hre_le
  have hα_complex : (ψ ρ.mat).trace / (superOpAdjoint ψ 1).trace = (α : ℂ) := by
    rw [hψ_tr_eq, hadj_tr_eq, Complex.ofReal_div]
  have hnorm_eq : normalizedSuperOp ψ ρ.mat =
      ((ψ ρ.mat).trace / (superOpAdjoint ψ 1).trace) • (projectiveAction ψ ρ).mat := by
    conv_lhs => rw [normalizedSuperOp_apply, ← hcone.trace_smul_projectiveAction_mat ρ]
    rw [smul_smul, div_eq_inv_mul]
  have hscalar_diff :
      ‖(ψ ρ.mat).trace / (superOpAdjoint ψ 1).trace - (Z'.mat * ρ.mat).trace‖ ≤
        2 * contractionCoeff ψ := by
    have htr_id : (ψ ρ.mat).trace / (superOpAdjoint ψ 1).trace =
        ((projectiveAction (superOpAdjoint ψ) (maximallyMixedState D)).mat * ρ.mat).trace := by
      rw [hadj_cone.projectiveAction_maximallyMixedState_mat, Matrix.smul_mul, Matrix.trace_smul,
        smul_eq_mul, ← hcone.isPositive.trace_apply_eq_trace_adjoint_one_mul ρ.mat, div_eq_inv_mul]
    rw [htr_id, ← Matrix.trace_sub, ← Matrix.sub_mul]
    have hnorm := norm_trace_mul_le_traceNorm_of_isHermitian_of_posSemidef
      ((projectiveAction (superOpAdjoint ψ) (maximallyMixedState D)).posSemidef.isHermitian.sub
        Z'.posSemidef.isHermitian)
      ρ.posSemidef ρ.trace_eq_one
    rw [← DensityMatrix.dist_eq] at hnorm
    exact hnorm.trans hZ'
  have hdecomp : normalizedSuperOp ψ ρ.mat - rankOneSuperOp Z'.mat Z.mat ρ.mat =
      (α : ℂ) • ((projectiveAction ψ ρ).mat - Z.mat) +
        ((ψ ρ.mat).trace / (superOpAdjoint ψ 1).trace - (Z'.mat * ρ.mat).trace) • Z.mat := by
    rw [hnorm_eq, rankOneSuperOp_apply, hα_complex]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hdecomp]
  calc ((α : ℂ) • ((projectiveAction ψ ρ).mat - Z.mat) +
        ((ψ ρ.mat).trace / (superOpAdjoint ψ 1).trace - (Z'.mat * ρ.mat).trace) • Z.mat).traceNorm
      ≤ ((α : ℂ) • ((projectiveAction ψ ρ).mat - Z.mat)).traceNorm +
          (((ψ ρ.mat).trace / (superOpAdjoint ψ 1).trace -
            (Z'.mat * ρ.mat).trace) • Z.mat).traceNorm := Matrix.traceNorm_add_le _ _
    _ = α * dist (projectiveAction ψ ρ) Z +
          ‖(ψ ρ.mat).trace / (superOpAdjoint ψ 1).trace - (Z'.mat * ρ.mat).trace‖ * 1 := by
        rw [Matrix.traceNorm_smul, Matrix.traceNorm_smul, Complex.norm_real,
          Real.norm_of_nonneg hα0, ← DensityMatrix.dist_eq, Z.traceNorm_eq_one]
    _ ≤ α * (2 * contractionCoeff ψ) + (2 * contractionCoeff ψ) := by
        nlinarith [hZ ρ, hscalar_diff, contractionCoeff_nonneg ψ]
    _ ≤ 1 * (2 * contractionCoeff ψ) + (2 * contractionCoeff ψ) := by
        nlinarith [contractionCoeff_nonneg ψ]
    _ = 4 * contractionCoeff ψ := by ring

/-- Almost-sure uniform state bound between normalized propagators and rank-one limit operators:
$\sup_{\rho \in \mathbb{S}_D} \|\widetilde{\varphi}_{s,t}^\omega(\rho) - \Xi_{s,t}^\omega(\rho)\|_1
\le 4 \, c(\varphi_{s,t}^\omega)$ simultaneously for all $s < t$. -/
theorem DynamicalPropagator.ae_iSup_traceNorm_normalized_sub_rankOneLimitOp_le
    (prop : DynamicalPropagator env D) (h1 : prop.SatisfiesAssumption1)
    (h2 : prop.SatisfiesAssumption2) :
    ∀ᵐ ω ∂env.ℙ, ∀ ⦃s t : ℝ⦄, s < t →
      (⨆ ρ : DensityMatrix D,
        (normalizedSuperOp (prop.φ s t ω) ρ.mat - prop.rankOneLimitOp s t ω ρ.mat).traceNorm) ≤
        4 * contractionCoeff (prop.φ s t ω) := by
  filter_upwards [h1,
    prop.ae_dist_projectiveAction_limitStateZ_le_two_mul_contractionCoeff h1 h2,
    prop.ae_dist_projectiveAction_adjoint_limitStateZDual_le_two_mul_contractionCoeff h1 h2] with
    ω hcone hbdZ hbdZ' s t hst
  refine ciSup_le fun ρ ↦ ?_
  exact traceNorm_normalized_sub_rankOne_le (hcone hst.le) (prop.limitStateZ t ω)
    (prop.limitStateZDual s ω) (fun σ ↦ hbdZ hst.le σ)
    (hbdZ' hst.le (maximallyMixedState D)) ρ

/-- Almost-sure $1 \to 1$ trace operator-norm bound
$\|\widetilde{\varphi}_{s,t}^\omega - \Xi_{s,t}^\omega\|_{1 \to 1} \le 8 \,
c(\varphi_{s,t}^\omega)$ simultaneously for all $s < t$. -/
theorem DynamicalPropagator.ae_norm_normalizedSuperOp_sub_rankOneLimitOp_le_eight_mul
    (prop : DynamicalPropagator env D) (h1 : prop.SatisfiesAssumption1)
    (h2 : prop.SatisfiesAssumption2) :
    ∀ᵐ ω ∂env.ℙ, ∀ ⦃s t : ℝ⦄, s < t →
      ‖normalizedSuperOp (prop.φ s t ω) - prop.rankOneLimitOp s t ω‖ ≤
        8 * contractionCoeff (prop.φ s t ω) := by
  filter_upwards [h1,
    prop.ae_dist_projectiveAction_limitStateZ_le_two_mul_contractionCoeff h1 h2,
    prop.ae_dist_projectiveAction_adjoint_limitStateZDual_le_two_mul_contractionCoeff h1 h2] with
    ω hcone hbdZ hbdZ' s t hst
  have hle4 : ∀ ρ : DensityMatrix D,
      ((normalizedSuperOp (prop.φ s t ω) - prop.rankOneLimitOp s t ω) ρ.mat).traceNorm ≤
        4 * contractionCoeff (prop.φ s t ω) := fun ρ ↦ by
    rw [SuperOp.sub_apply]
    exact traceNorm_normalized_sub_rankOne_le (hcone hst.le) (prop.limitStateZ t ω)
      (prop.limitStateZDual s ω) (fun σ ↦ hbdZ hst.le σ)
      (hbdZ' hst.le (maximallyMixedState D)) ρ
  have h8 :=
    (normalizedSuperOp (prop.φ s t ω) - prop.rankOneLimitOp s t ω).norm_le_two_mul_of_forall_state
      (mul_nonneg (by norm_num) (contractionCoeff_nonneg _)) hle4
  linarith

/-! ### 3. Theorem 3 and Corollary 4: exponential `1 → 1` convergence and limits -/

/-- Uniform exponential convergence in $1 \to 1$ trace operator norm of normalized propagators
$\widetilde{\varphi}_{s,t}^\omega$ to the rank-one operators $\Xi_{s,t}^\omega$ on bounded
intervals $|t| \le r$ and $|s| \le r$. -/
theorem DynamicalPropagator.ae_norm_normalizedSuperOp_sub_rankOneLimitOp_le
    (prop : DynamicalPropagator env D) (h1 : prop.SatisfiesAssumption1)
    (h2 : prop.SatisfiesAssumption2) :
    ∀ᵐ ω ∂env.ℙ, ∀ r : ℝ, 0 ≤ r →
      (∀ s t : ℝ, |t| ≤ r → s < -((thresholdT prop (1 / 2) r ω : ℝ) + r) →
        ‖normalizedSuperOp (prop.φ s t ω) - prop.rankOneLimitOp s t ω‖ ≤
          8 * (prop.asymptoticRateMu ω) ^ (-r - s - 2)) ∧
      (∀ s t : ℝ, |s| ≤ r → (thresholdT prop (1 / 2) r ω : ℝ) + r < t →
        ‖normalizedSuperOp (prop.φ s t ω) - prop.rankOneLimitOp s t ω‖ ≤
          8 * (prop.asymptoticRateMu ω) ^ (t - r - 2)) := by
  have hlam0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hlam1 : (1 / 2 : ℝ) < 1 := by norm_num
  filter_upwards [prop.ae_norm_normalizedSuperOp_sub_rankOneLimitOp_le_eight_mul h1 h2,
    prop.ae_iSup_contractionCoeff_le_muRate_rpow h1 h2 hlam0 hlam1,
    prop.asymptoticRateMu_ae_eq_muRate h1 h2] with ω h8 hdecay hμ_eq r hr
  have hμ0 : 0 < prop.asymptoticRateMu ω := prop.asymptoticRateMu_pos ω
  have hμ1 : prop.asymptoticRateMu ω < 1 := prop.asymptoticRateMu_lt_one ω
  have hbdd : ∀ (t : ℝ), BddAbove (Set.range fun u : ℝ ↦ ⨆ (_ : u ∈ Set.Icc (-r) r),
      max (contractionCoeff (prop.φ u (u + t) ω)) (contractionCoeff (prop.φ (u - t) u ω))) :=
    fun t ↦ ⟨1, by
      rintro _ ⟨u, rfl⟩; dsimp only
      by_cases hu : u ∈ Set.Icc (-r) r
      · simp only [hu, ciSup_pos]
        exact max_le (contractionCoeff_le_one _) (contractionCoeff_le_one _)
      · have : IsEmpty (u ∈ Set.Icc (-r) r) := ⟨hu⟩
        rw [Real.iSup_of_isEmpty]; exact zero_le_one⟩
  refine ⟨fun s t ht hs ↦ ?_, fun s t hs ht ↦ ?_⟩
  · have ht_mem : t ∈ Set.Icc (-r) r := abs_le.mp ht
    have hT2 : (2 : ℝ) ≤ (thresholdT prop (1 / 2) r ω : ℝ) := by
      exact_mod_cast two_le_thresholdT prop (1 / 2) r ω
    have hts_ge : (thresholdT prop (1 / 2) r ω : ℝ) ≤ t - s := by linarith [ht_mem.1]
    have hst : s < t := by linarith
    have hc_le : contractionCoeff (prop.φ s t ω) ≤ (prop.asymptoticRateMu ω) ^ (t - s - 2) := by
      have hsup1 : max (contractionCoeff (prop.φ t (t + (t - s)) ω))
          (contractionCoeff (prop.φ (t - (t - s)) t ω)) ≤
          ⨆ (_ : t ∈ Set.Icc (-r) r),
            max (contractionCoeff (prop.φ t (t + (t - s)) ω))
              (contractionCoeff (prop.φ (t - (t - s)) t ω)) := by
        simp only [ht_mem, ciSup_pos, le_rfl]
      have hsup := (hsup1.trans (le_ciSup (hbdd (t - s)) t)).trans (hdecay r hr (t - s) hts_ge)
      have hle := (le_max_right _ _).trans hsup
      simp only [sub_sub_cancel] at hle
      rwa [show prop.asymptoticRateMu ω = muRate prop (1 / 2) ω from hμ_eq]
    have hexp_le : -r - s - 2 ≤ t - s - 2 := by linarith [ht_mem.1]
    have hrpow : (prop.asymptoticRateMu ω) ^ (t - s - 2) ≤
        (prop.asymptoticRateMu ω) ^ (-r - s - 2) :=
      Real.rpow_le_rpow_of_exponent_ge hμ0 hμ1.le hexp_le
    exact (h8 hst).trans (mul_le_mul_of_nonneg_left (hc_le.trans hrpow) (by norm_num))
  · have hs_mem : s ∈ Set.Icc (-r) r := abs_le.mp hs
    have hT2 : (2 : ℝ) ≤ (thresholdT prop (1 / 2) r ω : ℝ) := by
      exact_mod_cast two_le_thresholdT prop (1 / 2) r ω
    have hts_ge : (thresholdT prop (1 / 2) r ω : ℝ) ≤ t - s := by linarith [hs_mem.2]
    have hst : s < t := by linarith
    have hc_le : contractionCoeff (prop.φ s t ω) ≤ (prop.asymptoticRateMu ω) ^ (t - s - 2) := by
      have hsup1 : max (contractionCoeff (prop.φ s (s + (t - s)) ω))
          (contractionCoeff (prop.φ (s - (t - s)) s ω)) ≤
          ⨆ (_ : s ∈ Set.Icc (-r) r),
            max (contractionCoeff (prop.φ s (s + (t - s)) ω))
              (contractionCoeff (prop.φ (s - (t - s)) s ω)) := by
        simp only [hs_mem, ciSup_pos, le_rfl]
      have hsup := (hsup1.trans (le_ciSup (hbdd (t - s)) s)).trans (hdecay r hr (t - s) hts_ge)
      have hle := (le_max_left _ _).trans hsup
      simp only [add_sub_cancel] at hle
      rwa [show prop.asymptoticRateMu ω = muRate prop (1 / 2) ω from hμ_eq]
    have hexp_le : t - r - 2 ≤ t - s - 2 := by linarith [hs_mem.2]
    have hrpow : (prop.asymptoticRateMu ω) ^ (t - s - 2) ≤
        (prop.asymptoticRateMu ω) ^ (t - r - 2) :=
      Real.rpow_le_rpow_of_exponent_ge hμ0 hμ1.le hexp_le
    exact (h8 hst).trans (mul_le_mul_of_nonneg_left (hc_le.trans hrpow) (by norm_num))

/-- Almost-sure convergence in $1 \to 1$ trace operator norm of $\widetilde{\varphi}_{s,t}^\omega$
to $\Xi_{s,t}^\omega$ as $s \to -\infty$ for fixed $t$ and as $t \to \infty$ for fixed $s$. -/
theorem DynamicalPropagator.ae_tendsto_norm_normalizedSuperOp_sub_rankOneLimitOp
    (prop : DynamicalPropagator env D) (h1 : prop.SatisfiesAssumption1)
    (h2 : prop.SatisfiesAssumption2) :
    ∀ᵐ ω ∂env.ℙ,
      (∀ t : ℝ, Tendsto (fun s : ℝ ↦ ‖normalizedSuperOp (prop.φ s t ω) -
        prop.rankOneLimitOp s t ω‖) atBot (𝓝 0)) ∧
      (∀ s : ℝ, Tendsto (fun t : ℝ ↦ ‖normalizedSuperOp (prop.φ s t ω) -
        prop.rankOneLimitOp s t ω‖) atTop (𝓝 0)) := by
  filter_upwards [prop.ae_norm_normalizedSuperOp_sub_rankOneLimitOp_le h1 h2] with ω hω
  have hμ0 : 0 < prop.asymptoticRateMu ω := prop.asymptoticRateMu_pos ω
  have hμ1 : prop.asymptoticRateMu ω < 1 := prop.asymptoticRateMu_lt_one ω
  refine ⟨fun t ↦ ?_, fun s ↦ ?_⟩
  · have hexp : Tendsto (fun s : ℝ ↦ -|t| - s - 2) atBot atTop :=
      tendsto_atTop_add_const_right atBot (-2 : ℝ)
        (tendsto_atTop_add_const_left atBot (-|t|) tendsto_neg_atBot_atTop)
    have hlim : Tendsto (fun s : ℝ ↦ 8 * (prop.asymptoticRateMu ω) ^ (-|t| - s - 2))
        atBot (𝓝 0) := by
      have h1 : Tendsto (fun s : ℝ ↦ (prop.asymptoticRateMu ω) ^ (-|t| - s - 2)) atBot (𝓝 0) :=
        (tendsto_rpow_atTop_of_base_lt_one _ (by linarith) hμ1).comp hexp
      simpa only [mul_zero] using (tendsto_const_nhds (x := (8 : ℝ))).mul h1
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
    filter_upwards [eventually_lt_atBot
      (-((thresholdT prop (1 / 2) |t| ω : ℝ) + |t|))] with s hs
    exact (hω |t| (abs_nonneg t)).1 s t (le_rfl) hs
  · have hexp : Tendsto (fun t : ℝ ↦ t - |s| - 2) atTop atTop :=
      tendsto_atTop_add_const_right atTop (-2 : ℝ)
        (tendsto_atTop_add_const_right atTop (-|s|) tendsto_id)
    have hlim : Tendsto (fun t : ℝ ↦ 8 * (prop.asymptoticRateMu ω) ^ (t - |s| - 2))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ ↦ (prop.asymptoticRateMu ω) ^ (t - |s| - 2)) atTop (𝓝 0) :=
        (tendsto_rpow_atTop_of_base_lt_one _ (by linarith) hμ1).comp hexp
      simpa only [mul_zero] using (tendsto_const_nhds (x := (8 : ℝ))).mul h1
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
    filter_upwards [eventually_gt_atTop
      ((thresholdT prop (1 / 2) |s| ω : ℝ) + |s|)] with t ht
    exact (hω |s| (abs_nonneg s)).2 s t (le_rfl) ht

end RankOneConvergence

end Papers.arxiv_2509_08924
