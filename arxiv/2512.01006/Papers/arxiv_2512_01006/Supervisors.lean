module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Wilten Nicola, "The Coupling Strength Is a Scale
Parameter in Threshold Power-Law Reservoirs and Does Not Influence Training Accuracy",
arXiv:2512.01006 (v1), https://arxiv.org/abs/2512.01006. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See Papers/arxiv_2512_01006/README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.ODE.ExistUnique

/-!
# Target Supervisors and Recursive Least Squares Updates

This module formalizes the target supervisor dynamical systems and online Recursive Least Squares
(RLS) training update rules used to benchmark threshold power-law recurrent neural networks in
Wilten Nicola, *The Coupling Strength Is a Scale Parameter in Threshold Power-Law Reservoirs and
Does Not Influence Training Accuracy* (`arXiv:2512.01006v1`).

Specifically, we formalize:
1. Multi-frequency oscillatory target supervisors $x(t) = \sum_{j=1}^{n_o} a_j \cos(2\pi t f_j)$,
   their smoothness and uniform amplitude bounds, and exact $120$-periodicity for the three-mode
   paper frequency vector $(1/6, 1/8, 1/10)$.
2. The three-dimensional Rössler system, smoothness of its polynomial vector field, local existence
   of forward trajectories on compact intervals $[0, T]$ from any initial state, trajectory
   uniqueness on $[0, T]$, and coordinatewise $z$-score normalization with sample mean zero and
   sample unit variance on $[0, T]$.
3. The online Recursive Least Squares (RLS) denominator, rank-one covariance update, and decoder
   update in FORCE learning, including strict positivity of the denominator for positive
   semidefinite covariance matrices, preservation of symmetry and positive semidefiniteness, the
   Sherman–Morrison inverse identity, exact rescaling equivariance when the covariance matrix scales
   as $\alpha^{-2} P$, and the strict update mismatch that arises when the covariance matrix is left
   unscaled.

## Main declarations

* `Papers.arxiv_2512_01006.oscillatorSupervisor`: multi-frequency cosine supervisor
  $t \mapsto \sum_j a_j \cos(2\pi t f_j)$.
* `Papers.arxiv_2512_01006.contDiff_oscillatorSupervisor`,
  `Papers.arxiv_2512_01006.abs_oscillatorSupervisor_le`: smoothness and $\ell^1$ amplitude bound
  for `Papers.arxiv_2512_01006.oscillatorSupervisor`.
* `Papers.arxiv_2512_01006.paperOscillatorFreqs`,
  `Papers.arxiv_2512_01006.periodic_oscillatorSupervisor_paperOscillatorFreqs`: the paper
  frequency triple `![1 / 6, 1 / 8, 1 / 10]` and $120$-periodicity of the resulting supervisor.
* `Papers.arxiv_2512_01006.rosslerVecField`, `Papers.arxiv_2512_01006.paperRosslerVecField`:
  the Rössler vector field and its concrete chaotic parameter specialization
  $(a, b, c) = (1/5, 1/5, 57/10)$.
* `Papers.arxiv_2512_01006.IsRosslerSolOn`, `Papers.arxiv_2512_01006.IsRosslerSol`: local and
  global integral curves of the Rössler vector field.
* `Papers.arxiv_2512_01006.contDiff_rosslerVecField`,
  `Papers.arxiv_2512_01006.exists_pos_isRosslerSolOn_Icc`,
  `Papers.arxiv_2512_01006.isRosslerSolOn_eqOn_Icc`: $C^\infty$ regularity, local existence on
  `[0, T]`, and uniqueness on `[0, T]` for the Rössler system.
* `Papers.arxiv_2512_01006.zScoreSupervisor`,
  `Papers.arxiv_2512_01006.integral_zScoreSupervisor_eq_zero`,
  `Papers.arxiv_2512_01006.intervalIntegral_zScoreSupervisor_eq_zero`,
  `Papers.arxiv_2512_01006.intervalIntegral_sq_zScoreSupervisor_eq_one`: coordinatewise
  $z$-score supervisor normalization and sample mean-zero and unit-variance identities on `[0, T]`.
* `Papers.arxiv_2512_01006.rlsDenom`, `Papers.arxiv_2512_01006.rlsCovUpdate`,
  `Papers.arxiv_2512_01006.rlsDecoderUpdate`: Recursive Least Squares denominator, rank-one
  covariance update, and rank-one decoder update.
* `Papers.arxiv_2512_01006.rlsDenom_pos_of_posSemidef`,
  `Papers.arxiv_2512_01006.IsSymm.rlsCovUpdate`,
  `Papers.arxiv_2512_01006.PosSemidef.rlsCovUpdate`: denominator positivity, symmetry
  preservation, and positive-semidefiniteness preservation.
* `Papers.arxiv_2512_01006.mul_rlsCovUpdate_eq_one`,
  `Papers.arxiv_2512_01006.rlsCovUpdate_mul_eq_one`,
  `Papers.arxiv_2512_01006.sherman_morrison_rlsCovUpdate`: Sherman–Morrison inverse identities
  for the RLS covariance update.
* `Papers.arxiv_2512_01006.rlsDenom_smul_inv_sq`,
  `Papers.arxiv_2512_01006.rlsCovUpdate_smul_inv_sq`,
  `Papers.arxiv_2512_01006.rlsDecoderUpdate_smul_inv_sq`: exact RLS rescaling equivariance under
  $(P, \phi, r) \mapsto (\alpha^{-2} P, \alpha^{-1}\phi, \alpha r)$.
* `Papers.arxiv_2512_01006.rlsDecoderUpdate_unscaled_sub`,
  `Papers.arxiv_2512_01006.rlsDecoderUpdate_unscaled_ne_of_nonneg`,
  `Papers.arxiv_2512_01006.rlsDecoderUpdate_unscaled_ne`,
  `Papers.arxiv_2512_01006.rlsDecoderUpdate_unscaled_ne_of_posSemidef`: closed-form discrepancy
  and strict non-equivariance of the RLS decoder step when $P$ is not rescaled.

## Source correspondence

* Multi-frequency oscillatory supervisors: `openwork.tex`, Results (line 163) and Materials and
  Methods, *Supervisors* (lines 206–210).
* Rössler system supervisor and $z$-score normalization: `openwork.tex`, Results (lines 167–168)
  and Materials and Methods, *Supervisors* (lines 210–216).
* Recursive Least Squares covariance and decoder updates (formalized in the dimensionally
  conformable outer-product form of FORCE RLS) and coupling-scale sensitivity of online learning
  without covariance rescaling: `openwork.tex`, Discussion (line 178) and Materials and Methods,
  *FORCE Training* (lines 200–204).

## Formalization Notes

* In *Materials and Methods* (*FORCE Training*, `openwork.tex`, lines 197, 199, and 201–202 of
  `arXiv:2512.01006v1`), the trained reservoir low-rank term is written $\bm{\eta}\bm{\phi}$ on
  line 197 (rather than $\bm{\eta}\bm{\phi}^T$ as in Equations `(6)` and `(13)`), the encoder
  $\bm{\eta}$ is described as $N \times k$ on line 199 (rather than $N \times m$ for an
  $m$-dimensional supervisor as on line 86), and the Recursive Least Squares numerators on lines
  201–202 are written $\bm{r}_n^T \bm{P}_n^T \bm{P}_n \bm{r}_n$ and $\bm{P}_n \bm{e}_n^T$. Here
  `Papers.arxiv_2512_01006.rlsCovUpdate` and `Papers.arxiv_2512_01006.rlsDecoderUpdate`
  formalize the standard dimensionally conformable FORCE RLS outer-product updates
  $(\bm{P}\bm{r})(\bm{P}^T\bm{r})^T$ and $(\bm{P}\bm{r})\bm{e}^T$, preserving covariance symmetry,
  positive semidefiniteness, and the Sherman–Morrison inverse identity.
-/

@[expose] public section

open scoped Matrix Topology

namespace Papers.arxiv_2512_01006

/-! ### Multi-frequency oscillatory supervisors -/

/-- Multi-frequency oscillatory target supervisor
$x(t) = \sum_{j \in \mathrm{Fin}\,n_o} a_j \cos(2\pi t f_j)$ with amplitudes `a` and frequencies
`freq`. -/
noncomputable def oscillatorSupervisor {n_o : ℕ} (a freq : Fin n_o → ℝ) (t : ℝ) : ℝ :=
  ∑ j : Fin n_o, a j * Real.cos (2 * Real.pi * t * freq j)

/-- Definitional expansion of `oscillatorSupervisor`. -/
theorem oscillatorSupervisor_def {n_o : ℕ} (a freq : Fin n_o → ℝ) (t : ℝ) :
    oscillatorSupervisor a freq t =
      ∑ j : Fin n_o, a j * Real.cos (2 * Real.pi * t * freq j) :=
  rfl

@[simp, grind =]
theorem oscillatorSupervisor_zero {n_o : ℕ} (a freq : Fin n_o → ℝ) :
    oscillatorSupervisor a freq 0 = ∑ j : Fin n_o, a j := by
  simp [oscillatorSupervisor]

/-- Every multi-frequency cosine supervisor is smooth ($C^\infty$) on $\mathbb{R}$. -/
theorem contDiff_oscillatorSupervisor {n_o : ℕ} (a freq : Fin n_o → ℝ) :
    ContDiff ℝ ⊤ (oscillatorSupervisor a freq) := by
  unfold oscillatorSupervisor
  fun_prop

/-- Every multi-frequency cosine supervisor is continuous on $\mathbb{R}$. -/
theorem continuous_oscillatorSupervisor {n_o : ℕ} (a freq : Fin n_o → ℝ) :
    Continuous (oscillatorSupervisor a freq) :=
  (contDiff_oscillatorSupervisor a freq).continuous

/-- Pointwise $\ell^1$ amplitude bound $|x(t)| \le \sum_j |a_j|$ for `oscillatorSupervisor`. -/
theorem abs_oscillatorSupervisor_le {n_o : ℕ} (a freq : Fin n_o → ℝ) (t : ℝ) :
    |oscillatorSupervisor a freq t| ≤ ∑ j : Fin n_o, |a j| := by
  calc |oscillatorSupervisor a freq t|
    _ ≤ ∑ j : Fin n_o, |a j * Real.cos (2 * Real.pi * t * freq j)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin n_o, |a j| := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

/-- If `T * freq j` is an integer for every oscillator mode `j`, then `oscillatorSupervisor a freq`
is periodic with period `T`. -/
theorem periodic_oscillatorSupervisor_of_forall_exists_int {n_o : ℕ} (a : Fin n_o → ℝ)
    {freq : Fin n_o → ℝ} {T : ℝ} (hT : ∀ j : Fin n_o, ∃ k : ℤ, T * freq j = k) :
    Function.Periodic (oscillatorSupervisor a freq) T := by
  intro t
  simp only [oscillatorSupervisor]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  obtain ⟨k, hk⟩ := hT j
  have harg : 2 * Real.pi * (t + T) * freq j =
      2 * Real.pi * t * freq j + k * (2 * Real.pi) := by
    calc 2 * Real.pi * (t + T) * freq j
      _ = 2 * Real.pi * t * freq j + (T * freq j) * (2 * Real.pi) := by ring
      _ = 2 * Real.pi * t * freq j + k * (2 * Real.pi) := by rw [hk]
  rw [harg, Real.cos_add_int_mul_two_pi]

/-- The three fixed oscillator frequencies $(1/6, 1/8, 1/10)$ used in the numerical supervisor
benchmarks. -/
noncomputable def paperOscillatorFreqs : Fin 3 → ℝ :=
  ![1 / 6, 1 / 8, 1 / 10]

/-- Definitional expansion of `paperOscillatorFreqs`. -/
theorem paperOscillatorFreqs_def :
    paperOscillatorFreqs = ![1 / 6, 1 / 8, 1 / 10] :=
  rfl

@[simp, grind =]
theorem paperOscillatorFreqs_zero : paperOscillatorFreqs 0 = 1 / 6 :=
  rfl

@[simp, grind =]
theorem paperOscillatorFreqs_one : paperOscillatorFreqs 1 = 1 / 8 :=
  rfl

@[simp, grind =]
theorem paperOscillatorFreqs_two : paperOscillatorFreqs 2 = 1 / 10 :=
  rfl

/-- For any amplitude triple `a`, the three-frequency supervisor with frequencies
`paperOscillatorFreqs = ![1 / 6, 1 / 8, 1 / 10]` is periodic with period $120 = \mathrm{lcm}(6, 8,
10)$. -/
theorem periodic_oscillatorSupervisor_paperOscillatorFreqs (a : Fin 3 → ℝ) :
    Function.Periodic (oscillatorSupervisor a paperOscillatorFreqs) 120 := by
  refine periodic_oscillatorSupervisor_of_forall_exists_int a fun j ↦ ?_
  fin_cases j
  · exact ⟨20, by norm_num [paperOscillatorFreqs]⟩
  · exact ⟨15, by norm_num [paperOscillatorFreqs]⟩
  · exact ⟨12, by norm_num [paperOscillatorFreqs]⟩

/-! ### Rössler dynamical system -/

/-- Autonomous polynomial vector field of the three-dimensional Rössler system
$\dot{x}_1 = -x_2 - x_3$, $\dot{x}_2 = x_1 + a x_2$, $\dot{x}_3 = b + x_3 (x_1 - c)$. -/
noncomputable def rosslerVecField (a b c : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-x 1 - x 2, x 0 + a * x 1, b + x 2 * (x 0 - c)]

/-- Concrete Rössler vector field at the chaotic parameter triple $(a, b, c) = (1/5, 1/5, 57/10)$.
-/
noncomputable def paperRosslerVecField : (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
  rosslerVecField (1 / 5) (1 / 5) (57 / 10)

/-- Definitional expansion of `rosslerVecField`. -/
theorem rosslerVecField_def (a b c : ℝ) (x : Fin 3 → ℝ) :
    rosslerVecField a b c x = ![-x 1 - x 2, x 0 + a * x 1, b + x 2 * (x 0 - c)] :=
  rfl

/-- Definitional expansion of `paperRosslerVecField`. -/
theorem paperRosslerVecField_def :
    paperRosslerVecField = rosslerVecField (1 / 5) (1 / 5) (57 / 10) :=
  rfl

@[simp, grind =]
theorem rosslerVecField_apply_zero (a b c : ℝ) (x : Fin 3 → ℝ) :
    rosslerVecField a b c x 0 = -x 1 - x 2 :=
  rfl

@[simp, grind =]
theorem rosslerVecField_apply_one (a b c : ℝ) (x : Fin 3 → ℝ) :
    rosslerVecField a b c x 1 = x 0 + a * x 1 :=
  rfl

@[simp, grind =]
theorem rosslerVecField_apply_two (a b c : ℝ) (x : Fin 3 → ℝ) :
    rosslerVecField a b c x 2 = b + x 2 * (x 0 - c) :=
  rfl

/-- `IsRosslerSolOn a b c x s` states that `x : ℝ → Fin 3 → ℝ` is an integral curve of the
autonomous Rössler vector field with parameters `(a, b, c)` on `s : Set ℝ`. -/
def IsRosslerSolOn (a b c : ℝ) (x : ℝ → Fin 3 → ℝ) (s : Set ℝ) : Prop :=
  IsIntegralCurveOn x (fun _ ↦ rosslerVecField a b c) s

/-- `IsRosslerSol a b c x` states that `x : ℝ → Fin 3 → ℝ` is a global integral curve of the
autonomous Rössler vector field with parameters `(a, b, c)`. -/
def IsRosslerSol (a b c : ℝ) (x : ℝ → Fin 3 → ℝ) : Prop :=
  IsIntegralCurve x (fun _ ↦ rosslerVecField a b c)

/-- Definitional expansion of `IsRosslerSolOn`. -/
theorem isRosslerSolOn_def (a b c : ℝ) (x : ℝ → Fin 3 → ℝ) (s : Set ℝ) :
    IsRosslerSolOn a b c x s = IsIntegralCurveOn x (fun _ ↦ rosslerVecField a b c) s :=
  rfl

/-- Definitional expansion of `IsRosslerSol`. -/
theorem isRosslerSol_def (a b c : ℝ) (x : ℝ → Fin 3 → ℝ) :
    IsRosslerSol a b c x = IsIntegralCurve x (fun _ ↦ rosslerVecField a b c) :=
  rfl

@[simp, grind =]
theorem isRosslerSolOn_iff {a b c : ℝ} {x : ℝ → Fin 3 → ℝ} {s : Set ℝ} :
    IsRosslerSolOn a b c x s ↔
      ∀ t ∈ s, HasDerivWithinAt x (rosslerVecField a b c (x t)) s t :=
  Iff.rfl

@[simp, grind =]
theorem isRosslerSol_iff {a b c : ℝ} {x : ℝ → Fin 3 → ℝ} :
    IsRosslerSol a b c x ↔ ∀ t : ℝ, HasDerivAt x (rosslerVecField a b c (x t)) t :=
  Iff.rfl

/-- Any Rössler solution on `s` is continuous on `s`. -/
theorem IsRosslerSolOn.continuousOn {a b c : ℝ} {x : ℝ → Fin 3 → ℝ} {s : Set ℝ}
    (hx : IsRosslerSolOn a b c x s) : ContinuousOn x s :=
  IsIntegralCurveOn.continuousOn hx

/-- Any global Rössler solution is continuous on $\mathbb{R}$. -/
theorem IsRosslerSol.continuous {a b c : ℝ} {x : ℝ → Fin 3 → ℝ}
    (hx : IsRosslerSol a b c x) : Continuous x :=
  IsIntegralCurve.continuous hx

/-- Any global Rössler solution restricts to a solution on every subset `s : Set ℝ`. -/
theorem IsRosslerSol.isRosslerSolOn {a b c : ℝ} {x : ℝ → Fin 3 → ℝ}
    (hx : IsRosslerSol a b c x) (s : Set ℝ) : IsRosslerSolOn a b c x s :=
  IsIntegralCurve.isIntegralCurveOn hx s

/-- The Rössler vector field is $C^\infty$ smooth for all parameters `(a, b, c)`. -/
theorem contDiff_rosslerVecField (a b c : ℝ) :
    ContDiff ℝ ⊤ (rosslerVecField a b c) := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · simp only [Fin.zero_eta, rosslerVecField_apply_zero]
    fun_prop
  · simp only [Fin.mk_one, rosslerVecField_apply_one]
    fun_prop
  · simp only [Fin.reduceFinMk, rosslerVecField_apply_two]
    fun_prop

/-- Local forward existence for the Rössler system: from every initial state `x₀ : Fin 3 → ℝ` and
parameter triple `(a, b, c)`, there exist `T > 0` and a trajectory `x` on `[0, T]` with
`x 0 = x₀`. -/
theorem exists_pos_isRosslerSolOn_Icc (a b c : ℝ) (x₀ : Fin 3 → ℝ) :
    ∃ T > (0 : ℝ), ∃ x : ℝ → Fin 3 → ℝ,
      x 0 = x₀ ∧ IsRosslerSolOn a b c x (Set.Icc 0 T) := by
  have hf : ContDiffAt ℝ 1 (rosslerVecField a b c) x₀ :=
    ((contDiff_rosslerVecField a b c).of_le le_top).contDiffAt
  obtain ⟨x, hx0, ε, hε, hx⟩ :=
    hf.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  refine ⟨ε / 2, half_pos hε, x, hx0, isRosslerSolOn_iff.mpr fun t ht ↦ ?_⟩
  exact (hx t ⟨by linarith [ht.1], by linarith [ht.2]⟩).hasDerivWithinAt

/-- Uniqueness of Rössler trajectories on `[0, T]`: any two solutions on `[0, T]` sharing the same
initial state at `t = 0` coincide throughout `[0, T]`. -/
theorem isRosslerSolOn_eqOn_Icc {a b c T : ℝ} {x y : ℝ → Fin 3 → ℝ}
    (hx : IsRosslerSolOn a b c x (Set.Icc 0 T))
    (hy : IsRosslerSolOn a b c y (Set.Icc 0 T))
    (h0 : x 0 = y 0) : Set.EqOn x y (Set.Icc 0 T) := by
  let S : Set (Fin 3 → ℝ) := x '' Set.Icc 0 T ∪ y '' Set.Icc 0 T
  have hS_compact : IsCompact S :=
    (isCompact_Icc.image_of_continuousOn hx.continuousOn).union
      (isCompact_Icc.image_of_continuousOn hy.continuousOn)
  have hloc : LocallyLipschitzOn S (rosslerVecField a b c) :=
    ((contDiff_rosslerVecField a b c).of_le le_top).locallyLipschitz.locallyLipschitzOn
  obtain ⟨K, hK⟩ := hloc.exists_lipschitzOnWith_of_compact hS_compact
  have hnhds : ∀ t ∈ Set.Ico 0 T, Set.Icc 0 T ∈ 𝓝[Set.Ici t] t := fun t ht ↦
    Filter.mem_of_superset
      (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iic_mem_nhds ht.2)))
      fun u hu ↦ ⟨ht.1.trans hu.1, hu.2⟩
  exact ODE_solution_unique_of_mem_Icc_right (s := fun _ ↦ S)
    (fun _ _ ↦ hK)
    hx.continuousOn
    (fun t ht ↦ (hx t (Set.Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (hnhds t ht))
    (fun t ht ↦ Or.inl (Set.mem_image_of_mem x (Set.Ico_subset_Icc_self ht)))
    hy.continuousOn
    (fun t ht ↦ (hy t (Set.Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (hnhds t ht))
    (fun t ht ↦ Or.inr (Set.mem_image_of_mem y (Set.Ico_subset_Icc_self ht)))
    h0

/-! ### Coordinatewise $z$-score normalization of supervisors -/

/-- Coordinatewise $z$-score normalization $\tilde{x}_l(t) = (x_l(t) - \mu_l) / \sigma_l$ of an
$m$-dimensional supervisor trajectory `x` with component means `μ` and standard deviations `σ`. -/
noncomputable def zScoreSupervisor {m : ℕ} (μ σ : Fin m → ℝ) (x : ℝ → Fin m → ℝ) (t : ℝ)
    (l : Fin m) : ℝ :=
  (x t l - μ l) / σ l

/-- Definitional expansion of `zScoreSupervisor`. -/
theorem zScoreSupervisor_def {m : ℕ} (μ σ : Fin m → ℝ) (x : ℝ → Fin m → ℝ) (t : ℝ) :
    zScoreSupervisor μ σ x t = fun l ↦ (x t l - μ l) / σ l :=
  rfl

@[simp, grind =]
theorem zScoreSupervisor_apply {m : ℕ} (μ σ : Fin m → ℝ) (x : ℝ → Fin m → ℝ) (t : ℝ)
    (l : Fin m) :
    zScoreSupervisor μ σ x t l = (x t l - μ l) / σ l :=
  rfl

/-- If `x` is continuous on `s : Set ℝ`, then its $z$-transformed supervisor
`zScoreSupervisor μ σ x` is also continuous on `s`. -/
theorem continuousOn_zScoreSupervisor {m : ℕ} (μ σ : Fin m → ℝ) {x : ℝ → Fin m → ℝ} {s : Set ℝ}
    (hx : ContinuousOn x s) :
    ContinuousOn (zScoreSupervisor μ σ x) s := by
  refine continuousOn_pi.mpr fun l ↦ ?_
  exact (((continuous_apply l).comp_continuousOn hx).sub continuousOn_const).div_const (σ l)

/-- Affine reconstruction of the unnormalized supervisor coordinate from its $z$-score when
`σ l ≠ 0`: `μ l + σ l * zScoreSupervisor μ σ x t l = x t l`. -/
theorem zScoreSupervisor_inv_apply {m : ℕ} (μ σ : Fin m → ℝ) (x : ℝ → Fin m → ℝ) (t : ℝ)
    {l : Fin m} (hσ : σ l ≠ 0) :
    μ l + σ l * zScoreSupervisor μ σ x t l = x t l := by
  rw [zScoreSupervisor_apply, mul_div_cancel₀ _ hσ, add_sub_cancel]

/-- On `[0, T]` with `0 < T`, if `μ l` equals the sample mean
`T⁻¹ * ∫ t in (0 : ℝ)..T, x t l` and `t ↦ x t l` is interval-integrable on `[0, T]`, then
the integral of `zScoreSupervisor μ σ x t l` over `[0, T]` vanishes. -/
theorem integral_zScoreSupervisor_eq_zero {m : ℕ} (μ σ : Fin m → ℝ) {x : ℝ → Fin m → ℝ}
    {T : ℝ} (hT : 0 < T) (l : Fin m)
    (hx : IntervalIntegrable (fun t ↦ x t l) MeasureTheory.volume 0 T)
    (hμ : μ l = T⁻¹ * ∫ t in (0 : ℝ)..T, x t l) :
    ∫ t in (0 : ℝ)..T, zScoreSupervisor μ σ x t l = 0 := by
  simp_rw [zScoreSupervisor_apply]
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_sub hx intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, hμ]
  have hcancel : T * (T⁻¹ * ∫ t in (0 : ℝ)..T, x t l) = ∫ t in (0 : ℝ)..T, x t l := by
    field_simp [hT.ne']
  rw [hcancel, sub_self, zero_div]

/-- Sample mean-zero property of `zScoreSupervisor` on `[0, T]`: when `0 < T`, `t ↦ x t l` is
interval-integrable on `[0, T]`, and `μ l = T⁻¹ * ∫ t in (0 : ℝ)..T, x t l`, the sample mean of
`zScoreSupervisor μ σ x · l` over `[0, T]` equals `0`. -/
theorem intervalIntegral_zScoreSupervisor_eq_zero {m : ℕ} (μ σ : Fin m → ℝ) {x : ℝ → Fin m → ℝ}
    {T : ℝ} (hT : 0 < T) (l : Fin m)
    (hx : IntervalIntegrable (fun t ↦ x t l) MeasureTheory.volume 0 T)
    (hμ : μ l = T⁻¹ * ∫ t in (0 : ℝ)..T, x t l) :
    T⁻¹ * ∫ t in (0 : ℝ)..T, zScoreSupervisor μ σ x t l = 0 := by
  rw [integral_zScoreSupervisor_eq_zero μ σ hT l hx hμ, mul_zero]

/-- Sample unit-variance property of `zScoreSupervisor` on `[0, T]`: when `σ l ≠ 0` and
`σ l ^ 2 = T⁻¹ * ∫ t in (0 : ℝ)..T, (x t l - μ l) ^ 2`, the sample second moment (variance) of
`zScoreSupervisor μ σ x · l` over `[0, T]` equals `1`. -/
theorem intervalIntegral_sq_zScoreSupervisor_eq_one {m : ℕ} (μ σ : Fin m → ℝ)
    {x : ℝ → Fin m → ℝ} {T : ℝ} {l : Fin m} (hσ : σ l ≠ 0)
    (hvar : σ l ^ 2 = T⁻¹ * ∫ t in (0 : ℝ)..T, (x t l - μ l) ^ 2) :
    T⁻¹ * ∫ t in (0 : ℝ)..T, (zScoreSupervisor μ σ x t l) ^ 2 = 1 := by
  have hsq : (fun t ↦ (zScoreSupervisor μ σ x t l) ^ 2) =
      fun t ↦ (x t l - μ l) ^ 2 / σ l ^ 2 := by
    ext t
    rw [zScoreSupervisor_apply, div_pow]
  rw [hsq, intervalIntegral.integral_div, ← mul_div_assoc, ← hvar, div_self (pow_ne_zero 2 hσ)]

/-! ### Recursive Least Squares (RLS) covariance and decoder updates -/

/-- Recursive Least Squares scalar denominator $1 + r^T P r$. -/
noncomputable def rlsDenom {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) (r : Fin N → ℝ) : ℝ :=
  1 + dotProduct r (P *ᵥ r)

/-- Recursive Least Squares rank-one covariance update
$P - (1 + r^T P r)^{-1} (P r)(P^T r)^T$. -/
noncomputable def rlsCovUpdate {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) (r : Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  P - (rlsDenom P r)⁻¹ • Matrix.vecMulVec (P *ᵥ r) (P.transpose *ᵥ r)

/-- Recursive Least Squares rank-one decoder update
$\phi - (1 + r^T P r)^{-1} (P r) e^T$. -/
noncomputable def rlsDecoderUpdate {N m : ℕ} (P : Matrix (Fin N) (Fin N) ℝ)
    (ϕ : Matrix (Fin N) (Fin m) ℝ) (r : Fin N → ℝ) (e : Fin m → ℝ) :
    Matrix (Fin N) (Fin m) ℝ :=
  ϕ - (rlsDenom P r)⁻¹ • Matrix.vecMulVec (P *ᵥ r) e

/-- Definitional expansion of `rlsDenom`. -/
theorem rlsDenom_def {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) (r : Fin N → ℝ) :
    rlsDenom P r = 1 + dotProduct r (P *ᵥ r) :=
  rfl

/-- Definitional expansion of `rlsCovUpdate`. -/
theorem rlsCovUpdate_def {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) (r : Fin N → ℝ) :
    rlsCovUpdate P r =
      P - (rlsDenom P r)⁻¹ • Matrix.vecMulVec (P *ᵥ r) (P.transpose *ᵥ r) :=
  rfl

/-- Definitional expansion of `rlsDecoderUpdate`. -/
theorem rlsDecoderUpdate_def {N m : ℕ} (P : Matrix (Fin N) (Fin N) ℝ)
    (ϕ : Matrix (Fin N) (Fin m) ℝ) (r : Fin N → ℝ) (e : Fin m → ℝ) :
    rlsDecoderUpdate P ϕ r e = ϕ - (rlsDenom P r)⁻¹ • Matrix.vecMulVec (P *ᵥ r) e :=
  rfl

@[simp, grind =]
theorem rlsDenom_zero_right {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) :
    rlsDenom P 0 = 1 := by
  simp [rlsDenom]

@[simp, grind =]
theorem rlsDenom_zero_left {N : ℕ} (r : Fin N → ℝ) :
    rlsDenom (0 : Matrix (Fin N) (Fin N) ℝ) r = 1 := by
  simp [rlsDenom]

@[simp, grind =]
theorem rlsCovUpdate_apply {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) (r : Fin N → ℝ)
    (i j : Fin N) :
    rlsCovUpdate P r i j =
      P i j - (rlsDenom P r)⁻¹ * ((P *ᵥ r) i * (P.transpose *ᵥ r) j) := by
  simp [rlsCovUpdate, Matrix.vecMulVec_apply]

@[simp, grind =]
theorem rlsDecoderUpdate_apply {N m : ℕ} (P : Matrix (Fin N) (Fin N) ℝ)
    (ϕ : Matrix (Fin N) (Fin m) ℝ) (r : Fin N → ℝ) (e : Fin m → ℝ)
    (i : Fin N) (j : Fin m) :
    rlsDecoderUpdate P ϕ r e i j = ϕ i j - (rlsDenom P r)⁻¹ * ((P *ᵥ r) i * e j) := by
  simp [rlsDecoderUpdate, Matrix.vecMulVec_apply]

/-- If `P` is positive semidefinite, then `rlsDenom P r = 1 + r^T P r` is strictly positive for
every firing-rate vector `r`, ensuring division in RLS is non-singular. -/
theorem rlsDenom_pos_of_posSemidef {N : ℕ} {P : Matrix (Fin N) (Fin N) ℝ}
    (hP : P.PosSemidef) (r : Fin N → ℝ) : 0 < rlsDenom P r := by
  have hnonneg : 0 ≤ dotProduct r (P *ᵥ r) := by
    simpa using hP.dotProduct_mulVec_nonneg r
  linarith [rlsDenom_def P r]

/-- If `P` is positive semidefinite, then `rlsDenom P r` is nonzero for every `r`. -/
theorem rlsDenom_ne_zero_of_posSemidef {N : ℕ} {P : Matrix (Fin N) (Fin N) ℝ}
    (hP : P.PosSemidef) (r : Fin N → ℝ) : rlsDenom P r ≠ 0 :=
  (rlsDenom_pos_of_posSemidef hP r).ne'

/-- Symmetry of the covariance matrix is preserved by `rlsCovUpdate`. -/
theorem IsSymm.rlsCovUpdate {N : ℕ} {P : Matrix (Fin N) (Fin N) ℝ}
    (hP : P.IsSymm) (r : Fin N → ℝ) :
    (Papers.arxiv_2512_01006.rlsCovUpdate P r).IsSymm := by
  rw [rlsCovUpdate_def, hP.eq]
  refine hP.sub (Matrix.IsSymm.smul ?_ _)
  rw [Matrix.IsSymm, Matrix.transpose_vecMulVec]

/-- Positive semidefiniteness of the covariance matrix is preserved by `rlsCovUpdate`, so the
positivity guard `0 < rlsDenom` remains valid across iterated RLS updates. -/
theorem PosSemidef.rlsCovUpdate {N : ℕ} {P : Matrix (Fin N) (Fin N) ℝ}
    (hP : P.PosSemidef) (r : Fin N → ℝ) :
    (Papers.arxiv_2512_01006.rlsCovUpdate P r).PosSemidef := by
  have hPsym : P.IsSymm := by simpa [Matrix.isHermitian_iff_isSymm] using hP.isHermitian
  have hsym : (Papers.arxiv_2512_01006.rlsCovUpdate P r).IsHermitian := by
    simpa [Matrix.isHermitian_iff_isSymm] using IsSymm.rlsCovUpdate hPsym r
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsym fun x ↦ ?_
  simp only [star_trivial]
  set a : ℝ := dotProduct r (P *ᵥ r)
  set b : ℝ := dotProduct x (P *ᵥ r)
  set c : ℝ := dotProduct x (P *ᵥ x)
  have ha : 0 ≤ a := by simpa [a] using hP.dotProduct_mulVec_nonneg r
  have hc : 0 ≤ c := by simpa [c] using hP.dotProduct_mulVec_nonneg x
  have hd : 0 < 1 + a := by linarith
  have hcomm : dotProduct (P *ᵥ r) x = b := dotProduct_comm (P *ᵥ r) x
  have hquad :
      dotProduct x (Papers.arxiv_2512_01006.rlsCovUpdate P r *ᵥ x) =
        c - (1 + a)⁻¹ * b ^ 2 := by
    rw [rlsCovUpdate_def, hPsym.eq, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.vecMulVec_mulVec, dotProduct_sub, dotProduct_smul, dotProduct_smul, hcomm]
    simp [rlsDenom_def, a, b, c, sq, smul_eq_mul]
  have hquad_t (t : ℝ) : 0 ≤ c + 2 * t * b + t ^ 2 * a := by
    have h0 : 0 ≤ dotProduct (x + t • r) (P *ᵥ (x + t • r)) := by
      simpa using hP.dotProduct_mulVec_nonneg (x + t • r)
    have hrx : dotProduct r (P *ᵥ x) = b := by
      simpa [b] using hPsym.dotProduct_mulVec_comm (x := r) (y := x)
    have hexp : dotProduct (x + t • r) (P *ᵥ (x + t • r)) = c + 2 * t * b + t ^ 2 * a := by
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
        smul_dotProduct, dotProduct_smul, smul_eq_mul, a, b, c, hrx]
      ring
    linarith
  have hcs : b ^ 2 ≤ a * c := by
    rcases ha.eq_or_lt with ha0 | hapos
    · by_cases hb0 : b = 0
      · simp [hb0, ← ha0]
      · exfalso
        have ht := hquad_t (-(c + 1) / (2 * b))
        rw [← ha0, mul_zero, add_zero] at ht
        have hcancel : 2 * (-(c + 1) / (2 * b)) * b = -(c + 1) := by
          field_simp [hb0]
        linarith
    · have hmul : 0 ≤ a * (c + 2 * (-b / a) * b + (-b / a) ^ 2 * a) :=
        mul_nonneg hapos.le (hquad_t (-b / a))
      have hid : a * (c + 2 * (-b / a) * b + (-b / a) ^ 2 * a) = a * c - b ^ 2 := by
        field_simp [hapos.ne']
        ring
      linarith
  rw [hquad]
  have hnum : 0 ≤ c * (1 + a) - b ^ 2 := by linarith
  have hdiv : 0 ≤ (c * (1 + a) - b ^ 2) / (1 + a) := div_nonneg hnum hd.le
  have heq : (c * (1 + a) - b ^ 2) / (1 + a) = c - (1 + a)⁻¹ * b ^ 2 := by
    field_simp [hd.ne']
  linarith

/-- Left Sherman–Morrison inverse identity: if `A * P = 1` and `rlsDenom P r ≠ 0`, then
`rlsCovUpdate P r` is a right inverse of the rank-one precision update `A + vecMulVec r r`. -/
theorem mul_rlsCovUpdate_eq_one {N : ℕ} {A P : Matrix (Fin N) (Fin N) ℝ} {r : Fin N → ℝ}
    (hAP : A * P = 1) (hd : rlsDenom P r ≠ 0) :
    (A + Matrix.vecMulVec r r) * rlsCovUpdate P r = 1 := by
  have hAPr : A *ᵥ (P *ᵥ r) = r := by
    rw [Matrix.mulVec_mulVec, hAP, Matrix.one_mulVec]
  have hrP : r ᵥ* P = P.transpose *ᵥ r := (Matrix.mulVec_transpose P r).symm
  rw [rlsCovUpdate_def, Matrix.mul_sub, Matrix.add_mul, Matrix.add_mul, hAP, Matrix.mul_smul,
    Matrix.mul_smul, Matrix.mul_vecMulVec, hAPr, Matrix.vecMulVec_mul, hrP,
    Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_smul]
  calc 1 + Matrix.vecMulVec r (P.transpose *ᵥ r) -
        ((rlsDenom P r)⁻¹ • Matrix.vecMulVec r (P.transpose *ᵥ r) +
          (rlsDenom P r)⁻¹ • dotProduct r (P *ᵥ r) • Matrix.vecMulVec r (P.transpose *ᵥ r))
    _ = 1 + Matrix.vecMulVec r (P.transpose *ᵥ r) -
        ((rlsDenom P r)⁻¹ * rlsDenom P r) • Matrix.vecMulVec r (P.transpose *ᵥ r) := by
      rw [smul_smul, ← add_smul, rlsDenom_def, mul_add, mul_one]
    _ = 1 := by simp [inv_mul_cancel₀ hd]

/-- Right Sherman–Morrison inverse identity: if `P * A = 1` and `rlsDenom P r ≠ 0`, then
`rlsCovUpdate P r` is a left inverse of the rank-one precision update `A + vecMulVec r r`. -/
theorem rlsCovUpdate_mul_eq_one {N : ℕ} {A P : Matrix (Fin N) (Fin N) ℝ} {r : Fin N → ℝ}
    (hPA : P * A = 1) (hd : rlsDenom P r ≠ 0) :
    rlsCovUpdate P r * (A + Matrix.vecMulVec r r) = 1 := by
  set u : Fin N → ℝ := P *ᵥ r
  have hvA : (P.transpose *ᵥ r) ᵥ* A = r := by
    rw [Matrix.mulVec_transpose, Matrix.vecMul_vecMul, hPA, Matrix.vecMul_one]
  have hdot : dotProduct (P.transpose *ᵥ r) r = dotProduct r u := by
    rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
  rw [rlsCovUpdate_def, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, hPA, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, hvA,
    Matrix.vecMulVec_mul_vecMulVec, hdot, Matrix.vecMulVec_smul]
  calc 1 + Matrix.vecMulVec u r -
        ((rlsDenom P r)⁻¹ • Matrix.vecMulVec u r +
          (rlsDenom P r)⁻¹ • dotProduct r u • Matrix.vecMulVec u r)
    _ = 1 + Matrix.vecMulVec u r -
        ((rlsDenom P r)⁻¹ * rlsDenom P r) • Matrix.vecMulVec u r := by
      rw [smul_smul, ← add_smul, rlsDenom_def, mul_add, mul_one]
    _ = 1 := by simp [inv_mul_cancel₀ hd]

/-- Two-sided Sherman–Morrison inverse identity for `rlsCovUpdate`: if `A` and `P` are mutual
inverses and `rlsDenom P r ≠ 0`, then `rlsCovUpdate P r` is the two-sided inverse of
`A + Matrix.vecMulVec r r`. -/
theorem sherman_morrison_rlsCovUpdate {N : ℕ} {A P : Matrix (Fin N) (Fin N) ℝ} {r : Fin N → ℝ}
    (hAP : A * P = 1) (hPA : P * A = 1) (hd : rlsDenom P r ≠ 0) :
    (A + Matrix.vecMulVec r r) * rlsCovUpdate P r = 1 ∧
      rlsCovUpdate P r * (A + Matrix.vecMulVec r r) = 1 :=
  ⟨mul_rlsCovUpdate_eq_one hAP hd, rlsCovUpdate_mul_eq_one hPA hd⟩

/-! ### RLS scaling equivariance versus unscaled covariance mismatch -/

/-- When the covariance matrix is scaled by `(α ^ 2)⁻¹` for `α ≠ 0` and the firing-rate vector is
scaled by `α`, the RLS denominator is invariant. -/
theorem rlsDenom_smul_inv_sq {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) (r : Fin N → ℝ)
    {α : ℝ} (hα : α ≠ 0) :
    rlsDenom ((α ^ 2)⁻¹ • P) (α • r) = rlsDenom P r := by
  simp only [rlsDenom_def, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_dotProduct,
    dotProduct_smul, smul_eq_mul]
  congr 1
  field_simp [hα]

/-- When `P` is scaled by `(α ^ 2)⁻¹` (`α ≠ 0`) and `r` is scaled by `α`, the RLS covariance update
is equivariant: it scales by `(α ^ 2)⁻¹`. -/
theorem rlsCovUpdate_smul_inv_sq {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) (r : Fin N → ℝ)
    {α : ℝ} (hα : α ≠ 0) :
    rlsCovUpdate ((α ^ 2)⁻¹ • P) (α • r) = (α ^ 2)⁻¹ • rlsCovUpdate P r := by
  have hscalar : (α ^ 2)⁻¹ * α = α⁻¹ := by
    field_simp [hα]
  have hcoeff : (rlsDenom P r)⁻¹ * α⁻¹ * α⁻¹ = (α ^ 2)⁻¹ * (rlsDenom P r)⁻¹ := by
    field_simp [hα]
  rw [rlsCovUpdate_def, rlsDenom_smul_inv_sq P r hα, Matrix.transpose_smul, Matrix.smul_mulVec,
    Matrix.mulVec_smul, smul_smul, hscalar, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul,
    hscalar, Matrix.smul_vecMulVec, Matrix.vecMulVec_smul, smul_smul, smul_smul, hcoeff,
    rlsCovUpdate_def, smul_sub, smul_smul]

/-- When `P` is scaled by `(α ^ 2)⁻¹`, `ϕ` is scaled by `α⁻¹`, and `r` is scaled by `α` (`α ≠ 0`)
at fixed prediction error `e`, the RLS decoder update is equivariant: it scales by `α⁻¹`. -/
theorem rlsDecoderUpdate_smul_inv_sq {N m : ℕ} (P : Matrix (Fin N) (Fin N) ℝ)
    (ϕ : Matrix (Fin N) (Fin m) ℝ) (r : Fin N → ℝ) (e : Fin m → ℝ)
    {α : ℝ} (hα : α ≠ 0) :
    rlsDecoderUpdate ((α ^ 2)⁻¹ • P) (α⁻¹ • ϕ) (α • r) e =
      α⁻¹ • rlsDecoderUpdate P ϕ r e := by
  have hscalar : (α ^ 2)⁻¹ * α = α⁻¹ := by
    field_simp [hα]
  rw [rlsDecoderUpdate_def, rlsDenom_smul_inv_sq P r hα, Matrix.smul_mulVec, Matrix.mulVec_smul,
    smul_smul, hscalar, Matrix.smul_vecMulVec, rlsDecoderUpdate_def, smul_sub, smul_comm]

/-- Exact discrepancy formula when the covariance matrix `P` is left unscaled while `(ϕ, r)` is
rescaled to `(α⁻¹ • ϕ, α • r)`: the RLS decoder step differs from the target rescaled update
`α⁻¹ • rlsDecoderUpdate P ϕ r e` by a scalar multiple proportional to `1 - α ^ 2` of the rank-one
matrix `vecMulVec (P *ᵥ r) e`. -/
theorem rlsDecoderUpdate_unscaled_sub {N m : ℕ} (P : Matrix (Fin N) (Fin N) ℝ)
    (ϕ : Matrix (Fin N) (Fin m) ℝ) (r : Fin N → ℝ) (e : Fin m → ℝ)
    {α : ℝ} (hα : α ≠ 0) (hdα : rlsDenom P (α • r) ≠ 0) (hd : rlsDenom P r ≠ 0) :
    rlsDecoderUpdate P (α⁻¹ • ϕ) (α • r) e - α⁻¹ • rlsDecoderUpdate P ϕ r e =
      ((1 - α ^ 2) / (α * rlsDenom P (α • r) * rlsDenom P r)) •
        Matrix.vecMulVec (P *ᵥ r) e := by
  have hda_eq : rlsDenom P (α • r) = 1 + α ^ 2 * dotProduct r (P *ᵥ r) := by
    simp only [rlsDenom_def, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  rw [rlsDecoderUpdate_def, rlsDecoderUpdate_def, Matrix.mulVec_smul, Matrix.smul_vecMulVec,
    smul_sub, sub_sub_sub_cancel_left, smul_smul, smul_smul, ← sub_smul]
  congr 1
  have hcoeff :
      α⁻¹ * (rlsDenom P r)⁻¹ - (rlsDenom P (α • r))⁻¹ * α =
        (1 - α ^ 2) / (α * rlsDenom P (α • r) * rlsDenom P r) := by
    field_simp [hα, hdα, hd]
    rw [hda_eq, rlsDenom_def]
    ring
  exact hcoeff

/-- Unscaled covariance mismatch: if `0 < α`, `α ≠ 1`, `0 ≤ dotProduct r (P *ᵥ r)`,
`P *ᵥ r ≠ 0`, and `e ≠ 0`, then running the RLS decoder update with an unscaled covariance matrix
`P` on `(α⁻¹ • ϕ, α • r)` strictly disagrees with the rescaled update
`α⁻¹ • rlsDecoderUpdate P ϕ r e`. -/
theorem rlsDecoderUpdate_unscaled_ne_of_nonneg {N m : ℕ} {P : Matrix (Fin N) (Fin N) ℝ}
    (ϕ : Matrix (Fin N) (Fin m) ℝ) {r : Fin N → ℝ} {e : Fin m → ℝ} {α : ℝ}
    (hα_pos : 0 < α) (hα_ne : α ≠ 1) (hq : 0 ≤ dotProduct r (P *ᵥ r))
    (hPr : P *ᵥ r ≠ 0) (he : e ≠ 0) :
    rlsDecoderUpdate P (α⁻¹ • ϕ) (α • r) e ≠ α⁻¹ • rlsDecoderUpdate P ϕ r e := by
  have hd_pos : 0 < rlsDenom P r := by linarith [rlsDenom_def P r]
  have hdα_pos : 0 < rlsDenom P (α • r) := by
    have hnonneg : 0 ≤ dotProduct (α • r) (P *ᵥ (α • r)) := by
      simp only [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      have hsq_eq : α * (α * dotProduct r (P *ᵥ r)) = α ^ 2 * dotProduct r (P *ᵥ r) := by ring
      rw [hsq_eq]
      positivity
    linarith [rlsDenom_def P (α • r)]
  intro heq
  have hdiff := rlsDecoderUpdate_unscaled_sub P ϕ r e hα_pos.ne' hdα_pos.ne' hd_pos.ne'
  rw [sub_eq_zero.mpr heq, eq_comm, smul_eq_zero] at hdiff
  rcases hdiff with hscalar | hmat
  · have hnum : 1 - α ^ 2 = 0 :=
      (div_eq_zero_iff.mp hscalar).resolve_right (by positivity)
    have hsq : α ^ 2 = 1 := by linarith
    rcases sq_eq_one_iff.mp hsq with h1 | hm1
    · exact hα_ne h1
    · linarith
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hPr
    obtain ⟨j, hj⟩ := Function.ne_iff.mp he
    exact mul_ne_zero hi hj (by simpa [Matrix.vecMulVec_apply] using congr_fun₂ hmat i j)

/-- Unscaled covariance mismatch under strict quadratic positivity: if `0 < α`, `α ≠ 1`,
`0 < dotProduct r (P *ᵥ r)`, and `e ≠ 0`, then the unscaled RLS decoder step on `(α⁻¹ • ϕ, α • r)`
strictly disagrees with `α⁻¹ • rlsDecoderUpdate P ϕ r e`. -/
theorem rlsDecoderUpdate_unscaled_ne {N m : ℕ} {P : Matrix (Fin N) (Fin N) ℝ}
    (ϕ : Matrix (Fin N) (Fin m) ℝ) {r : Fin N → ℝ} {e : Fin m → ℝ} {α : ℝ}
    (hα_pos : 0 < α) (hα_ne : α ≠ 1) (hq : 0 < dotProduct r (P *ᵥ r)) (he : e ≠ 0) :
    rlsDecoderUpdate P (α⁻¹ • ϕ) (α • r) e ≠ α⁻¹ • rlsDecoderUpdate P ϕ r e := by
  have hPr : P *ᵥ r ≠ 0 := by
    intro h0
    simp [h0] at hq
  exact rlsDecoderUpdate_unscaled_ne_of_nonneg ϕ hα_pos hα_ne hq.le hPr he

/-- Unscaled covariance mismatch for positive semidefinite `P`: if `P.PosSemidef`, `0 < α`,
`α ≠ 1`, `P *ᵥ r ≠ 0`, and `e ≠ 0`, then the unscaled RLS decoder step on `(α⁻¹ • ϕ, α • r)`
strictly disagrees with `α⁻¹ • rlsDecoderUpdate P ϕ r e`. -/
theorem rlsDecoderUpdate_unscaled_ne_of_posSemidef {N m : ℕ} {P : Matrix (Fin N) (Fin N) ℝ}
    (hP : P.PosSemidef) (ϕ : Matrix (Fin N) (Fin m) ℝ) {r : Fin N → ℝ} {e : Fin m → ℝ} {α : ℝ}
    (hα_pos : 0 < α) (hα_ne : α ≠ 1) (hPr : P *ᵥ r ≠ 0) (he : e ≠ 0) :
    rlsDecoderUpdate P (α⁻¹ • ϕ) (α • r) e ≠ α⁻¹ • rlsDecoderUpdate P ϕ r e := by
  have hq : 0 ≤ dotProduct r (P *ᵥ r) := by
    simpa using hP.dotProduct_mulVec_nonneg r
  exact rlsDecoderUpdate_unscaled_ne_of_nonneg ϕ hα_pos hα_ne hq hPr he

end Papers.arxiv_2512_01006
