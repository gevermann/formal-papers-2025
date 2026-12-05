

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchao He, Mengda Wu, Yonghui Xia, Meirong
   Zhang, "A novel and application-oriented inverse nodal problem for Sturm-Liouville
   operators", arXiv:2505.19129, https://arxiv.org/abs/2505.19129. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.SturmLiouvilleNodal.Spectral
public import PaperLib.Analysis.PlanarHamiltonian.DirichletHalfWave
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Problem `(INP)`, Characteristic Nodal Integrals, Spectral Window, and Mismatch Function

Foundational problem formulation and characteristic integral bridge APIs for the inverse nodal
optimization problem of Y. He, M. Wu, Y. Xia, and M. Zhang, *A novel and application-oriented
inverse nodal problem for Sturm-Liouville operators* (`arXiv:2505.19129`, `INP20250626.tex`),
modeled on the canonical Lebesgue space `Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))`:

1. **Feasible nodal and spectral constraint sets, Problem `(INP)` optimality, and minimal
   distance**:
   - `nodalConstraintSet`, `IsOptimalNodalPotential`, and `optimalNodalDist` (`R_{T_*}` defined via
     `sInf ((fun q ↦ ‖q - q₀‖) '' nodalConstraintSet p i m T_star)`), together with nonemptiness on
     `Ioo 0 1`, emptiness outside `Ioo 0 1`, additive constant-potential shift invariance and shift
     covariance, trivial target-node characterization (`q_hat = q₀` when `T_{i,m}(q₀) = T_*`,
     including almost-everywhere constant targets at `T_* = i / m`), and strictly positive optimal
     norm gap when `T_{i,m}(q₀) ≠ T_*`.
   - Spectral optimization counterpart (`spectralConstraintSet`, `IsOptimalSpectralPotential`) with
     nonemptiness for `1 ≤ m` and trivial target-eigenvalue characterization.
2. **Paper characteristic integrals, inverse time maps, sharp spectral window, and mismatch `G`**:
   - Verbatim `[0, 1]` integral definitions `lowerNodalT`, `upperNodalT`, `lowerNodalV`,
     `upperNodalV`, `lowerNodalU`, and `upperNodalU`, plus inverse maps `lowerNodalTInv` and
     `upperNodalTInv`, bridged directly to `ODE.halfWaveMoment`, `ODE.halfWavePowerMoment`,
     `ODE.halfWaveMomentInv`, and `ODE.halfWaveScaledV`.
   - Exact range and left/right inverse characterizations of `lowerNodalT` and `upperNodalT` on
     `(0, π / 2)` and `(π / 2, ∞)` across both sign regimes `ε = -1` and `ε = 1`.
   - Sharp constant-target spectral window `nodalSpectralWindow` with explicit `Ioo` reductions for
     `0 < T_* < i / m` and `i / m < T_* < 1`, strict positivity, nonemptiness for `T_* ≠ i / m`,
     equivalence with the admissible parameter domains `(0, ∞) × (0, 1)` and `(0, 1) × (0, ∞)`, and
     the unified sign-independent rewrite of `nodalMismatchG` in terms of `ODE.halfWaveScaledV` and
     `ODE.halfWaveMomentInv`.
3. **Domain-authentic `[Nontrivial]` witnesses**: positive and negative optimality witnesses on
   `Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))` for both `IsOptimalNodalPotential` and
   `IsOptimalSpectralPotential`.

## Main declarations

* `nodalConstraintSet`, `nodalConstraintSet_def`, `mem_nodalConstraintSet_iff`,
  `nodalConstraintSet_nonempty`, `mem_Ioo_of_mem_nodalConstraintSet`,
  `nodalConstraintSet_eq_empty_of_notMem_Ioo`, `slDirichletNode_add_of_ae_eq_const`,
  `mem_nodalConstraintSet_add_iff_of_ae_eq_const`, `slDirichletNode_add_const_lp`,
  `mem_nodalConstraintSet_add_const_iff`.
* `IsOptimalNodalPotential`, `isOptimalNodalPotential_def`, `isOptimalNodalPotential_iff`,
  `IsOptimalNodalPotential.mem_nodalConstraintSet`, `IsOptimalNodalPotential.isMinOn`,
  `IsOptimalNodalPotential.node_eq`, `IsOptimalNodalPotential.norm_sub_le`.
* `optimalNodalDist`, `optimalNodalDist_def`, `bddBelow_image_norm_sub_nodalConstraintSet`,
  `optimalNodalDist_nonneg`, `le_norm_sub_of_mem_nodalConstraintSet`,
  `IsOptimalNodalPotential.norm_sub_eq_optimalNodalDist`,
  `isOptimalNodalPotential_iff_mem_and_norm_sub_eq`.
* `isOptimalNodalPotential_self`, `optimalNodalDist_eq_zero_of_node_eq`,
  `isOptimalNodalPotential_iff_eq_of_node_eq`, `IsOptimalNodalPotential.ne_of_node_ne`,
  `IsOptimalNodalPotential.norm_sub_pos_of_node_ne`, `slDirichletNode_eq_div_of_ae_eq_const`,
  `slDirichletNode_const_lp`, `slDirichletNode_zero_lp`,
  `isOptimalNodalPotential_div_iff_eq_of_ae_eq_const`,
  `isOptimalNodalPotential_div_const_lp_iff`, `isOptimalNodalPotential_div_zero_iff`,
  `isOptimalNodalPotential_add_const_iff`, `optimalNodalDist_add_const`.
* `spectralConstraintSet`, `spectralConstraintSet_def`, `mem_spectralConstraintSet_iff`,
  `spectralConstraintSet_nonempty`, `IsOptimalSpectralPotential`,
  `isOptimalSpectralPotential_def`, `isOptimalSpectralPotential_iff`,
  `IsOptimalSpectralPotential.eigenvalue_eq`, `IsOptimalSpectralPotential.norm_sub_le`,
  `isOptimalSpectralPotential_self`, `isOptimalSpectralPotential_iff_eq_of_eigenvalue_eq`.
* `lowerNodalT`, `upperNodalT`, `lowerNodalTInv`, `upperNodalTInv`, `lowerNodalV`, `upperNodalV`,
  `lowerNodalU`, `upperNodalU`, and their bridges to `ODE.halfWaveMoment`,
  `ODE.halfWavePowerMoment`, `ODE.halfWaveMomentInv`, and `ODE.halfWaveScaledV`.
* `nodalSpectralWindow`, `nodalSpectralWindow_eq_Ioo_of_lt_div`,
  `nodalSpectralWindow_eq_Ioo_of_div_lt`, `nodalSpectralWindow_div_eq_empty`,
  `pos_of_mem_nodalSpectralWindow`, `ne_div_of_mem_nodalSpectralWindow`,
  `nodalSpectralWindow_nonempty_of_ne_div`, `mem_nodalSpectralWindow_iff_of_lt_div`,
  `mem_nodalSpectralWindow_iff_of_div_lt`, `nodalMismatchG`, `nodalMismatchG_eq_halfWaveScaledV`.
* `isOptimalNodalPotential_two_one_two_half_zero`,
  `not_isOptimalNodalPotential_two_one_two_quarter_zero`,
  `isOptimalSpectralPotential_two_one_pi_sq_zero`,
  `not_isOptimalSpectralPotential_two_one_zero_zero`.

## Source correspondence

Corresponds to `INP20250626.tex` (arXiv v2):
* Section 1 (Problem `(INP)`): `IsOptimalNodalPotential`.
* Section 2.1 (Theorem 2.2): `nodalConstraintSet` (`S_{T_*}`), `optimalNodalDist` (`R_{T_*}`),
  `slDirichletNode_add_const_lp`, `spectralConstraintSet`, `IsOptimalSpectralPotential`.
* Section 2.2 & Section 3.2 (Remark 3.3): `isOptimalNodalPotential_iff_eq_of_node_eq`,
  `IsOptimalNodalPotential.ne_of_node_ne`, `IsOptimalNodalPotential.norm_sub_pos_of_node_ne`,
  `isOptimalNodalPotential_div_iff_eq_of_ae_eq_const`, `isOptimalNodalPotential_div_zero_iff`.
* Sections 3.2–3.4 (Theorem 3.2, Theorem 3.5, Theorem 3.7, Remark 3.8): `lowerNodalT`,
  `upperNodalT`, `lowerNodalTInv`, `upperNodalTInv`, `lowerNodalV`, `upperNodalV`, `lowerNodalU`,
  `upperNodalU`, `nodalSpectralWindow`, `nodalMismatchG`.
-/

@[expose] public section

open Filter Function MeasureTheory ODE Set
open scoped ENNReal Topology

namespace Papers.«arxiv_2505_19129»

/-! ### 1. Feasible Nodal Constraint Set, Problem `(P)`, and Minimal Distance `R_{T_*}` -/

section NodalOptimization

/-- The feasible nodal constraint set `S_{T_*}` of potentials in
`Lp ℝ p (volume.restrict (Icc 0 1))` whose `(i, m)`-th Dirichlet interior node on `[0, 1]` equals
`T_star`. -/
noncomputable def nodalConstraintSet (p : ℝ≥0∞) (i m : ℕ) (T_star : ℝ) :
    Set (Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))) :=
  {q | slDirichletNode q 0 1 i m = T_star}

/-- Definitional unfolding of `ODE.nodalConstraintSet`. -/
theorem nodalConstraintSet_def (p : ℝ≥0∞) (i m : ℕ) (T_star : ℝ) :
    nodalConstraintSet p i m T_star =
      {q : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1)) | slDirichletNode q 0 1 i m = T_star} := rfl

@[simp, grind =]
theorem mem_nodalConstraintSet_iff {p : ℝ≥0∞} {i m : ℕ} {T_star : ℝ}
    {q : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))} :
    q ∈ nodalConstraintSet p i m T_star ↔ slDirichletNode q 0 1 i m = T_star := Iff.rfl

/-- Nonemptiness of `ODE.nodalConstraintSet p i m T_star` for every `p : ℝ≥0∞`, `1 ≤ i < m`, and
`T_star ∈ Ioo 0 1`. -/
theorem nodalConstraintSet_nonempty (p : ℝ≥0∞) {i m : ℕ} {T_star : ℝ}
    (hi : 1 ≤ i) (him : i < m) (hT : T_star ∈ Ioo (0 : ℝ) 1) :
    (nodalConstraintSet p i m T_star).Nonempty :=
  exists_lp_slDirichletNode_eq p zero_lt_one hi him hT

private lemma integrableOn_Icc_of_lp {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (q : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))) :
    IntegrableOn q (Icc (0 : ℝ) 1) :=
  (Lp.memLp q).integrable Fact.out

/-- Any feasible potential in `ODE.nodalConstraintSet p i m T_star` (`1 ≤ p`, `1 ≤ i < m`) forces
`T_star ∈ Ioo 0 1`. -/
theorem mem_Ioo_of_mem_nodalConstraintSet {p : ℝ≥0∞} [Fact (1 ≤ p)] {i m : ℕ} {T_star : ℝ}
    {q : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))} (hi : 1 ≤ i) (him : i < m)
    (hq : q ∈ nodalConstraintSet p i m T_star) :
    T_star ∈ Ioo (0 : ℝ) 1 := by
  rw [← mem_nodalConstraintSet_iff.mp hq]
  exact slDirichletNode_mem_Ioo zero_lt_one (integrableOn_Icc_of_lp q) hi him

/-- When `1 ≤ p`, `1 ≤ i < m`, and `T_star ∉ Ioo 0 1`, the feasible set
`ODE.nodalConstraintSet p i m T_star` is empty. -/
theorem nodalConstraintSet_eq_empty_of_notMem_Ioo (p : ℝ≥0∞) [Fact (1 ≤ p)] {i m : ℕ} {T_star : ℝ}
    (hi : 1 ≤ i) (him : i < m) (hT : T_star ∉ Ioo (0 : ℝ) 1) :
    nodalConstraintSet p i m T_star = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun _ hq ↦ hT (mem_Ioo_of_mem_nodalConstraintSet hi him hq)

/-- Shift invariance of `ODE.slDirichletNode` on `[0, 1]` under adding an `Lp` element almost
everywhere equal to a constant `c`. -/
theorem slDirichletNode_add_of_ae_eq_const {p : ℝ≥0∞} [Fact (1 ≤ p)] {i m : ℕ} {c : ℝ}
    (hi : 1 ≤ i) (him : i < m) (q q_c : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1)))
    (hq_c : q_c =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun _ ↦ c) :
    slDirichletNode (⇑(q + q_c)) 0 1 i m = slDirichletNode q 0 1 i m := by
  have hae : ⇑(q + q_c) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun x ↦ q x + c := by
    filter_upwards [Lp.coeFn_add q q_c, hq_c] with x hadd hc
    rw [hadd, Pi.add_apply, hc]
  rw [slDirichletNode_congr_ae hae]
  exact slDirichletNode_add_const zero_lt_one (integrableOn_Icc_of_lp q) hi him c

/-- Membership in `ODE.nodalConstraintSet` is invariant under adding an `Lp` potential almost
everywhere equal to a constant. -/
theorem mem_nodalConstraintSet_add_iff_of_ae_eq_const {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {i m : ℕ} {T_star c : ℝ} (hi : 1 ≤ i) (him : i < m)
    (q q_c : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1)))
    (hq_c : q_c =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun _ ↦ c) :
    q + q_c ∈ nodalConstraintSet p i m T_star ↔ q ∈ nodalConstraintSet p i m T_star := by
  simp only [mem_nodalConstraintSet_iff, slDirichletNode_add_of_ae_eq_const hi him q q_c hq_c]

/-- Shift invariance of `ODE.slDirichletNode` on `[0, 1]` under adding `Lp.const` in `Lp`. -/
theorem slDirichletNode_add_const_lp {p : ℝ≥0∞} [Fact (1 ≤ p)] {i m : ℕ}
    (hi : 1 ≤ i) (him : i < m) (q : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))) (c : ℝ) :
    slDirichletNode (⇑(q + Lp.const p (volume.restrict (Icc (0 : ℝ) 1)) c)) 0 1 i m =
      slDirichletNode q 0 1 i m :=
  slDirichletNode_add_of_ae_eq_const hi him q _ (Lp.coeFn_const p _ c)

/-- Shift invariance of `ODE.nodalConstraintSet` under adding `Lp.const` in `Lp`. -/
theorem mem_nodalConstraintSet_add_const_iff {p : ℝ≥0∞} [Fact (1 ≤ p)] {i m : ℕ} {T_star : ℝ}
    (hi : 1 ≤ i) (him : i < m) (q : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))) (c : ℝ) :
    q + Lp.const p (volume.restrict (Icc (0 : ℝ) 1)) c ∈ nodalConstraintSet p i m T_star ↔
      q ∈ nodalConstraintSet p i m T_star :=
  mem_nodalConstraintSet_add_iff_of_ae_eq_const hi him q _ (Lp.coeFn_const p _ c)

/-- Optimality predicate for the inverse nodal approximation problem: `q_hat` has `(i, m)`-th
Dirichlet node `T_star` on `[0, 1]` and minimizes the `Lᵖ` distance `‖q - q₀‖` over all potentials
`q` with `slDirichletNode q 0 1 i m = T_star`. -/
def IsOptimalNodalPotential (p : ℝ≥0∞) (i m : ℕ) (T_star : ℝ)
    (q₀ q_hat : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))) : Prop :=
  q_hat ∈ nodalConstraintSet p i m T_star ∧
    IsMinOn (fun q ↦ ‖q - q₀‖) (nodalConstraintSet p i m T_star) q_hat

/-- Definitional unfolding of `ODE.IsOptimalNodalPotential`. -/
theorem isOptimalNodalPotential_def (p : ℝ≥0∞) (i m : ℕ) (T_star : ℝ)
    (q₀ q_hat : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))) :
    IsOptimalNodalPotential p i m T_star q₀ q_hat =
      (q_hat ∈ nodalConstraintSet p i m T_star ∧
        IsMinOn (fun q ↦ ‖q - q₀‖) (nodalConstraintSet p i m T_star) q_hat) := rfl

@[simp, grind =]
theorem isOptimalNodalPotential_iff {p : ℝ≥0∞} {i m : ℕ} {T_star : ℝ}
    {q₀ q_hat : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))} :
    IsOptimalNodalPotential p i m T_star q₀ q_hat ↔
      slDirichletNode q_hat 0 1 i m = T_star ∧
        ∀ q : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1)),
          slDirichletNode q 0 1 i m = T_star → ‖q_hat - q₀‖ ≤ ‖q - q₀‖ := by
  rw [isOptimalNodalPotential_def, mem_nodalConstraintSet_iff, isMinOn_iff]
  simp only [mem_nodalConstraintSet_iff]

/-- Membership of an optimal nodal potential in `ODE.nodalConstraintSet`. -/
theorem IsOptimalNodalPotential.mem_nodalConstraintSet {p : ℝ≥0∞} {i m : ℕ} {T_star : ℝ}
    {q₀ q_hat : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))}
    (h : IsOptimalNodalPotential p i m T_star q₀ q_hat) :
    q_hat ∈ nodalConstraintSet p i m T_star := h.1

/-- `IsMinOn` projection of `ODE.IsOptimalNodalPotential`. -/
theorem IsOptimalNodalPotential.isMinOn {p : ℝ≥0∞} {i m : ℕ} {T_star : ℝ}
    {q₀ q_hat : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))}
    (h : IsOptimalNodalPotential p i m T_star q₀ q_hat) :
    IsMinOn (fun q ↦ ‖q - q₀‖) (nodalConstraintSet p i m T_star) q_hat := h.2

/-- Exact nodal constraint `slDirichletNode q_hat 0 1 i m = T_star` for an optimal potential. -/
theorem IsOptimalNodalPotential.node_eq {p : ℝ≥0∞} {i m : ℕ} {T_star : ℝ}
    {q₀ q_hat : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))}
    (h : IsOptimalNodalPotential p i m T_star q₀ q_hat) :
    slDirichletNode q_hat 0 1 i m = T_star := h.1

/-- Norm-minimization inequality `‖q_hat - q₀‖ ≤ ‖q - q₀‖` against any feasible potential `q`. -/
theorem IsOptimalNodalPotential.norm_sub_le {p : ℝ≥0∞} {i m : ℕ} {T_star : ℝ}
    {q₀ q_hat q : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))}
    (h : IsOptimalNodalPotential p i m T_star q₀ q_hat)
    (hq : slDirichletNode q 0 1 i m = T_star) :
    ‖q_hat - q₀‖ ≤ ‖q - q₀‖ := h.2 hq

/-- Minimal `Lᵖ` distance `R_{T_*} = inf {‖q - q₀‖ | q ∈ S_{T_*}}` from `q₀` to the feasible nodal
constraint set `ODE.nodalConstraintSet p i m T_star`. -/
noncomputable def optimalNodalDist (p : ℝ≥0∞) (i m : ℕ) (T_star : ℝ)
    (q₀ : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))) : ℝ :=
  sInf ((fun q ↦ ‖q - q₀‖) '' nodalConstraintSet p i m T_star)

/-- Definitional unfolding of `ODE.optimalNodalDist`. -/
theorem optimalNodalDist_def (p : ℝ≥0∞) (i m : ℕ) (T_star : ℝ)
    (q₀ : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))) :
    optimalNodalDist p i m T_star q₀ =
      sInf ((fun q ↦ ‖q - q₀‖) '' nodalConstraintSet p i m T_star) := rfl

private lemma lp_norm_nonneg {p : ℝ≥0∞} {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : Lp ℝ p μ) : 0 ≤ ‖f‖ := by
  rw [Lp.norm_def]
  exact ENNReal.toReal_nonneg

/-- The set of shifted `Lᵖ` norms over `ODE.nodalConstraintSet` is bounded below by `0`. -/
theorem bddBelow_image_norm_sub_nodalConstraintSet (p : ℝ≥0∞) (i m : ℕ) (T_star : ℝ)
    (q₀ : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))) :
    BddBelow ((fun q ↦ ‖q - q₀‖) '' nodalConstraintSet p i m T_star) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨q, -, rfl⟩
  exact lp_norm_nonneg (q - q₀)

/-- Nonnegativity of `ODE.optimalNodalDist` when `1 ≤ i < m` and `T_star ∈ Ioo 0 1`. -/
theorem optimalNodalDist_nonneg (p : ℝ≥0∞) {i m : ℕ} {T_star : ℝ}
    (hi : 1 ≤ i) (him : i < m) (hT : T_star ∈ Ioo (0 : ℝ) 1)
    (q₀ : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))) :
    0 ≤ optimalNodalDist p i m T_star q₀ := by
  rw [optimalNodalDist_def]
  refine le_csInf ((nodalConstraintSet_nonempty p hi him hT).image _) ?_
  rintro _ ⟨q, -, rfl⟩
  exact lp_norm_nonneg (q - q₀)

/-- Lower bound `optimalNodalDist p i m T_star q₀ ≤ ‖q - q₀‖` for every feasible `q`. -/
theorem le_norm_sub_of_mem_nodalConstraintSet {p : ℝ≥0∞} {i m : ℕ} {T_star : ℝ}
    {q₀ q : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))}
    (hq : q ∈ nodalConstraintSet p i m T_star) :
    optimalNodalDist p i m T_star q₀ ≤ ‖q - q₀‖ :=
  csInf_le (bddBelow_image_norm_sub_nodalConstraintSet p i m T_star q₀) ⟨q, hq, rfl⟩

/-- Every optimal nodal potential attains the infimal distance `ODE.optimalNodalDist`. -/
theorem IsOptimalNodalPotential.norm_sub_eq_optimalNodalDist {p : ℝ≥0∞} {i m : ℕ} {T_star : ℝ}
    {q₀ q_hat : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))}
    (h : IsOptimalNodalPotential p i m T_star q₀ q_hat) :
    ‖q_hat - q₀‖ = optimalNodalDist p i m T_star q₀ := by
  refine le_antisymm ?_ (le_norm_sub_of_mem_nodalConstraintSet h.1)
  rw [optimalNodalDist_def]
  refine le_csInf ⟨‖q_hat - q₀‖, q_hat, h.1, rfl⟩ ?_
  rintro _ ⟨q, hq, rfl⟩
  exact h.2 hq

/-- Characterization of `ODE.IsOptimalNodalPotential` via feasibility and attainment of
`ODE.optimalNodalDist`. -/
theorem isOptimalNodalPotential_iff_mem_and_norm_sub_eq {p : ℝ≥0∞} {i m : ℕ} {T_star : ℝ}
    {q₀ q_hat : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))} :
    IsOptimalNodalPotential p i m T_star q₀ q_hat ↔
      q_hat ∈ nodalConstraintSet p i m T_star ∧
        ‖q_hat - q₀‖ = optimalNodalDist p i m T_star q₀ := by
  refine ⟨fun h ↦ ⟨h.1, h.norm_sub_eq_optimalNodalDist⟩, fun ⟨hq_hat, hnorm⟩ ↦ ⟨hq_hat, ?_⟩⟩
  intro q hq
  dsimp only
  rw [hnorm]
  exact le_norm_sub_of_mem_nodalConstraintSet hq

/-- When `q₀` already satisfies `slDirichletNode q₀ 0 1 i m = T_star`, `q₀` itself is an optimal
nodal potential. -/
theorem isOptimalNodalPotential_self {p : ℝ≥0∞} {i m : ℕ} {T_star : ℝ}
    {q₀ : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))}
    (hnode : slDirichletNode q₀ 0 1 i m = T_star) :
    IsOptimalNodalPotential p i m T_star q₀ q₀ := by
  rw [isOptimalNodalPotential_iff]
  refine ⟨hnode, fun q _ ↦ ?_⟩
  rw [sub_self, Lp.norm_zero]
  exact lp_norm_nonneg (q - q₀)

/-- When `slDirichletNode q₀ 0 1 i m = T_star`, the minimal nodal distance `R_{T_*}` vanishes. -/
theorem optimalNodalDist_eq_zero_of_node_eq {p : ℝ≥0∞} {i m : ℕ} {T_star : ℝ}
    {q₀ : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))}
    (hnode : slDirichletNode q₀ 0 1 i m = T_star) :
    optimalNodalDist p i m T_star q₀ = 0 := by
  simpa using (isOptimalNodalPotential_self (p := p) hnode).norm_sub_eq_optimalNodalDist.symm

/-- For `1 ≤ p`, if `slDirichletNode q₀ 0 1 i m = T_star`, then `q_hat` is optimal if and only if
`q_hat = q₀`. -/
theorem isOptimalNodalPotential_iff_eq_of_node_eq {p : ℝ≥0∞} [Fact (1 ≤ p)] {i m : ℕ} {T_star : ℝ}
    {q₀ q_hat : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))}
    (hnode : slDirichletNode q₀ 0 1 i m = T_star) :
    IsOptimalNodalPotential p i m T_star q₀ q_hat ↔ q_hat = q₀ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hle : ‖q_hat - q₀‖ ≤ 0 := by
      simpa only [sub_self, norm_zero] using h.norm_sub_le hnode
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))
  · rintro rfl
    exact isOptimalNodalPotential_self hnode

/-- If `slDirichletNode q₀ 0 1 i m ≠ T_star`, any optimal nodal potential `q_hat` satisfies
`q_hat ≠ q₀`. -/
theorem IsOptimalNodalPotential.ne_of_node_ne {p : ℝ≥0∞} {i m : ℕ} {T_star : ℝ}
    {q₀ q_hat : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))}
    (h : IsOptimalNodalPotential p i m T_star q₀ q_hat)
    (hne : slDirichletNode q₀ 0 1 i m ≠ T_star) :
    q_hat ≠ q₀ := by
  rintro rfl
  exact hne h.node_eq

/-- For `1 ≤ p` and `slDirichletNode q₀ 0 1 i m ≠ T_star`, any optimal nodal potential `q_hat` has
strictly positive `Lᵖ` distance `0 < ‖q_hat - q₀‖`. -/
theorem IsOptimalNodalPotential.norm_sub_pos_of_node_ne {p : ℝ≥0∞} [Fact (1 ≤ p)] {i m : ℕ}
    {T_star : ℝ} {q₀ q_hat : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))}
    (h : IsOptimalNodalPotential p i m T_star q₀ q_hat)
    (hne : slDirichletNode q₀ 0 1 i m ≠ T_star) :
    0 < ‖q_hat - q₀‖ :=
  norm_sub_pos_iff.mpr (h.ne_of_node_ne hne)

/-- For `1 ≤ i < m`, any potential `q₀ ∈ Lp` almost everywhere equal on `[0, 1]` to a constant `c₀`
has `(i, m)`-th Dirichlet node `i / m`. -/
theorem slDirichletNode_eq_div_of_ae_eq_const {p : ℝ≥0∞} {i m : ℕ} {c₀ : ℝ}
    {q₀ : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))} (hi : 1 ≤ i) (him : i < m)
    (hq₀ : q₀ =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun _ ↦ c₀) :
    slDirichletNode q₀ 0 1 i m = (i : ℝ) / (m : ℝ) := by
  rw [slDirichletNode_congr_ae hq₀, slDirichletNode_const zero_lt_one hi him c₀]
  ring

/-- Interior node evaluation `slDirichletNode (Lp.const p _ c₀) 0 1 i m = i / m` (`1 ≤ i < m`). -/
theorem slDirichletNode_const_lp (p : ℝ≥0∞) {i m : ℕ} (hi : 1 ≤ i) (him : i < m) (c₀ : ℝ) :
    slDirichletNode (Lp.const p (volume.restrict (Icc (0 : ℝ) 1)) c₀) 0 1 i m =
      (i : ℝ) / (m : ℝ) :=
  slDirichletNode_eq_div_of_ae_eq_const hi him (Lp.coeFn_const p _ c₀)

/-- Interior node evaluation `slDirichletNode (0 : Lp ...) 0 1 i m = i / m` (`1 ≤ i < m`). -/
theorem slDirichletNode_zero_lp (p : ℝ≥0∞) {i m : ℕ} (hi : 1 ≤ i) (him : i < m) :
    slDirichletNode (0 : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))) 0 1 i m =
      (i : ℝ) / (m : ℝ) :=
  slDirichletNode_eq_div_of_ae_eq_const hi him (Lp.coeFn_zero ℝ p _)

/-- For `1 ≤ p`, `1 ≤ i < m`, and an almost-everywhere constant target `q₀ =ᵐ c₀`, the unique
optimal potential at the unperturbed node `T_* = i / m` is `q₀` itself. -/
theorem isOptimalNodalPotential_div_iff_eq_of_ae_eq_const {p : ℝ≥0∞} [Fact (1 ≤ p)] {i m : ℕ}
    {c₀ : ℝ} {q₀ q_hat : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))}
    (hi : 1 ≤ i) (him : i < m) (hq₀ : q₀ =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun _ ↦ c₀) :
    IsOptimalNodalPotential p i m ((i : ℝ) / (m : ℝ)) q₀ q_hat ↔ q_hat = q₀ :=
  isOptimalNodalPotential_iff_eq_of_node_eq (slDirichletNode_eq_div_of_ae_eq_const hi him hq₀)

/-- Specialization of `ODE.isOptimalNodalPotential_div_iff_eq_of_ae_eq_const` to `Lp.const`. -/
theorem isOptimalNodalPotential_div_const_lp_iff {p : ℝ≥0∞} [Fact (1 ≤ p)] {i m : ℕ}
    (hi : 1 ≤ i) (him : i < m) (c₀ : ℝ)
    {q_hat : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))} :
    IsOptimalNodalPotential p i m ((i : ℝ) / (m : ℝ))
        (Lp.const p (volume.restrict (Icc (0 : ℝ) 1)) c₀) q_hat ↔
      q_hat = Lp.const p (volume.restrict (Icc (0 : ℝ) 1)) c₀ :=
  isOptimalNodalPotential_iff_eq_of_node_eq (slDirichletNode_const_lp p hi him c₀)

/-- Zero-target specialization at `T_* = i / m`: `q_hat` is optimal for `q₀ = 0` iff `q_hat = 0`. -/
theorem isOptimalNodalPotential_div_zero_iff {p : ℝ≥0∞} [Fact (1 ≤ p)] {i m : ℕ}
    (hi : 1 ≤ i) (him : i < m) {q_hat : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))} :
    IsOptimalNodalPotential p i m ((i : ℝ) / (m : ℝ)) 0 q_hat ↔ q_hat = 0 :=
  isOptimalNodalPotential_iff_eq_of_node_eq (slDirichletNode_zero_lp p hi him)

/-- Shift covariance of `ODE.IsOptimalNodalPotential` under simultaneously translating `q₀` and
`q_hat` by `Lp.const p _ c`. -/
theorem isOptimalNodalPotential_add_const_iff {p : ℝ≥0∞} [Fact (1 ≤ p)] {i m : ℕ} {T_star : ℝ}
    (hi : 1 ≤ i) (him : i < m) (q₀ q_hat : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))) (c : ℝ) :
    IsOptimalNodalPotential p i m T_star
        (q₀ + Lp.const p (volume.restrict (Icc (0 : ℝ) 1)) c)
        (q_hat + Lp.const p (volume.restrict (Icc (0 : ℝ) 1)) c) ↔
      IsOptimalNodalPotential p i m T_star q₀ q_hat := by
  set c_lp := Lp.const p (volume.restrict (Icc (0 : ℝ) 1)) c
  rw [isOptimalNodalPotential_def, isOptimalNodalPotential_def, isMinOn_iff, isMinOn_iff,
    mem_nodalConstraintSet_add_const_iff hi him q_hat c]
  refine and_congr_right fun _ ↦ ⟨fun hmin q hq ↦ ?_, fun hmin q hq ↦ ?_⟩
  · have hq_shift : q + c_lp ∈ nodalConstraintSet p i m T_star :=
      (mem_nodalConstraintSet_add_const_iff hi him q c).mpr hq
    simpa only [add_sub_add_right_eq_sub] using hmin (q + c_lp) hq_shift
  · have hq_unshift : q - c_lp ∈ nodalConstraintSet p i m T_star := by
      have heq : q - c_lp = q + Lp.const p (volume.restrict (Icc (0 : ℝ) 1)) (-c) := by
        rw [map_neg, sub_eq_add_neg]
      rw [heq]
      exact (mem_nodalConstraintSet_add_const_iff hi him q (-c)).mpr hq
    have hle := hmin (q - c_lp) hq_unshift
    have hsub : q - (q₀ + c_lp) = q - c_lp - q₀ := by abel
    rwa [add_sub_add_right_eq_sub, hsub]

/-- Shift invariance of `ODE.optimalNodalDist` under translating `q₀` by `Lp.const p _ c`. -/
theorem optimalNodalDist_add_const {p : ℝ≥0∞} [Fact (1 ≤ p)] {i m : ℕ} {T_star : ℝ}
    (hi : 1 ≤ i) (him : i < m) (q₀ : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))) (c : ℝ) :
    optimalNodalDist p i m T_star (q₀ + Lp.const p (volume.restrict (Icc (0 : ℝ) 1)) c) =
      optimalNodalDist p i m T_star q₀ := by
  set c_lp := Lp.const p (volume.restrict (Icc (0 : ℝ) 1)) c
  rw [optimalNodalDist_def, optimalNodalDist_def]
  congr 1
  ext r
  simp only [mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨q, hq, rfl⟩
    refine ⟨q - c_lp, ?_, ?_⟩
    · have heq : q - c_lp = q + Lp.const p (volume.restrict (Icc (0 : ℝ) 1)) (-c) := by
        rw [map_neg, sub_eq_add_neg]
      rw [heq]
      exact (mem_nodalConstraintSet_add_const_iff hi him q (-c)).mpr hq
    · rw [← sub_add_eq_sub_sub, add_comm c_lp q₀]
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q + c_lp, (mem_nodalConstraintSet_add_const_iff hi him q c).mpr hq,
      by rw [add_sub_add_right_eq_sub]⟩

end NodalOptimization

/-! ### 2. Spectral Optimization Counterpart -/

section SpectralOptimization

/-- The feasible spectral constraint set `S_{λ_*}` of potentials in
`Lp ℝ p (volume.restrict (Icc 0 1))` whose `m`-th Dirichlet eigenvalue on `[0, 1]` equals
`lam_star`. -/
noncomputable def spectralConstraintSet (p : ℝ≥0∞) (m : ℕ) (lam_star : ℝ) :
    Set (Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))) :=
  {q | slDirichletEigenvalue q 0 1 m = lam_star}

/-- Definitional unfolding of `ODE.spectralConstraintSet`. -/
theorem spectralConstraintSet_def (p : ℝ≥0∞) (m : ℕ) (lam_star : ℝ) :
    spectralConstraintSet p m lam_star =
      {q : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1)) |
        slDirichletEigenvalue q 0 1 m = lam_star} := rfl

@[simp, grind =]
theorem mem_spectralConstraintSet_iff {p : ℝ≥0∞} {m : ℕ} {lam_star : ℝ}
    {q : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))} :
    q ∈ spectralConstraintSet p m lam_star ↔ slDirichletEigenvalue q 0 1 m = lam_star := Iff.rfl

/-- Nonemptiness of `ODE.spectralConstraintSet p m lam_star` for every `p : ℝ≥0∞`, `1 ≤ m`, and
`lam_star : ℝ`. -/
theorem spectralConstraintSet_nonempty (p : ℝ≥0∞) {m : ℕ} (hm : 1 ≤ m) (lam_star : ℝ) :
    (spectralConstraintSet p m lam_star).Nonempty := by
  let c : ℝ := lam_star - ((m : ℝ) * Real.pi) ^ 2
  refine ⟨Lp.const p (volume.restrict (Icc (0 : ℝ) 1)) c, ?_⟩
  rw [mem_spectralConstraintSet_iff, slDirichletEigenvalue_congr_ae (Lp.coeFn_const p _ c)]
  change slDirichletEigenvalue (fun _ ↦ c) 0 1 m = lam_star
  rw [slDirichletEigenvalue_const zero_lt_one hm c]
  dsimp only [c]
  ring

/-- Spectral approximation optimality predicate: `q_hat` has `m`-th Dirichlet eigenvalue `lam_star`
on `[0, 1]` and minimizes `‖q - q₀‖` over `ODE.spectralConstraintSet p m lam_star`. -/
def IsOptimalSpectralPotential (p : ℝ≥0∞) (m : ℕ) (lam_star : ℝ)
    (q₀ q_hat : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))) : Prop :=
  q_hat ∈ spectralConstraintSet p m lam_star ∧
    IsMinOn (fun q ↦ ‖q - q₀‖) (spectralConstraintSet p m lam_star) q_hat

/-- Definitional unfolding of `ODE.IsOptimalSpectralPotential`. -/
theorem isOptimalSpectralPotential_def (p : ℝ≥0∞) (m : ℕ) (lam_star : ℝ)
    (q₀ q_hat : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))) :
    IsOptimalSpectralPotential p m lam_star q₀ q_hat =
      (q_hat ∈ spectralConstraintSet p m lam_star ∧
        IsMinOn (fun q ↦ ‖q - q₀‖) (spectralConstraintSet p m lam_star) q_hat) := rfl

@[simp, grind =]
theorem isOptimalSpectralPotential_iff {p : ℝ≥0∞} {m : ℕ} {lam_star : ℝ}
    {q₀ q_hat : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))} :
    IsOptimalSpectralPotential p m lam_star q₀ q_hat ↔
      slDirichletEigenvalue q_hat 0 1 m = lam_star ∧
        ∀ q : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1)),
          slDirichletEigenvalue q 0 1 m = lam_star → ‖q_hat - q₀‖ ≤ ‖q - q₀‖ := by
  rw [isOptimalSpectralPotential_def, mem_spectralConstraintSet_iff, isMinOn_iff]
  simp only [mem_spectralConstraintSet_iff]

/-- Eigenvalue equality projection of `ODE.IsOptimalSpectralPotential`. -/
theorem IsOptimalSpectralPotential.eigenvalue_eq {p : ℝ≥0∞} {m : ℕ} {lam_star : ℝ}
    {q₀ q_hat : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))}
    (h : IsOptimalSpectralPotential p m lam_star q₀ q_hat) :
    slDirichletEigenvalue q_hat 0 1 m = lam_star := h.1

/-- Norm-minimization inequality projection of `ODE.IsOptimalSpectralPotential`. -/
theorem IsOptimalSpectralPotential.norm_sub_le {p : ℝ≥0∞} {m : ℕ} {lam_star : ℝ}
    {q₀ q_hat q : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))}
    (h : IsOptimalSpectralPotential p m lam_star q₀ q_hat)
    (hq : slDirichletEigenvalue q 0 1 m = lam_star) :
    ‖q_hat - q₀‖ ≤ ‖q - q₀‖ := h.2 hq

/-- Trivial self-optimality when `slDirichletEigenvalue q₀ 0 1 m = lam_star`. -/
theorem isOptimalSpectralPotential_self {p : ℝ≥0∞} {m : ℕ} {lam_star : ℝ}
    {q₀ : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))}
    (hlam : slDirichletEigenvalue q₀ 0 1 m = lam_star) :
    IsOptimalSpectralPotential p m lam_star q₀ q₀ := by
  rw [isOptimalSpectralPotential_iff]
  refine ⟨hlam, fun q _ ↦ ?_⟩
  rw [sub_self, Lp.norm_zero]
  exact lp_norm_nonneg (q - q₀)

/-- For `1 ≤ p`, if `slDirichletEigenvalue q₀ 0 1 m = lam_star`, then `q_hat` is spectrally optimal
if and only if `q_hat = q₀`. -/
theorem isOptimalSpectralPotential_iff_eq_of_eigenvalue_eq {p : ℝ≥0∞} [Fact (1 ≤ p)] {m : ℕ}
    {lam_star : ℝ} {q₀ q_hat : Lp ℝ p (volume.restrict (Icc (0 : ℝ) 1))}
    (hlam : slDirichletEigenvalue q₀ 0 1 m = lam_star) :
    IsOptimalSpectralPotential p m lam_star q₀ q_hat ↔ q_hat = q₀ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hle : ‖q_hat - q₀‖ ≤ 0 := by
      simpa only [sub_self, norm_zero] using h.norm_sub_le hlam
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))
  · rintro rfl
    exact isOptimalSpectralPotential_self hlam

end SpectralOptimization

/-! ### 3. Characteristic Nodal Integrals `T`, `V`, `U` and Inverse Maps -/

section CharacteristicIntegrals

/-- Left-subinterval dimensionless quarter-period integral
`∫ t in 0..1, 1 / √(1 - t² - ε * (α / p^*) * (1 - t^{2 p^*}))` (`p^* = p.conjExponent`). -/
noncomputable def lowerNodalT (p ε α : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1,
    1 / Real.sqrt (1 - t ^ 2 - ε * (α / p.conjExponent) * (1 - t ^ (2 * p.conjExponent)))

/-- Function-level unfolding of `ODE.lowerNodalT`. -/
theorem lowerNodalT_def (p ε : ℝ) :
    lowerNodalT p ε = fun α ↦
      ∫ t in (0 : ℝ)..1,
        1 / Real.sqrt (1 - t ^ 2 - ε * (α / p.conjExponent) * (1 - t ^ (2 * p.conjExponent))) :=
  rfl

@[simp, grind =]
theorem lowerNodalT_apply (p ε α : ℝ) :
    lowerNodalT p ε α =
      ∫ t in (0 : ℝ)..1,
        1 / Real.sqrt (1 - t ^ 2 - ε * (α / p.conjExponent) * (1 - t ^ (2 * p.conjExponent))) :=
  rfl

/-- Exact bridge from `ODE.lowerNodalT` to `ODE.halfWaveMoment 0`. -/
theorem lowerNodalT_eq_halfWaveMoment (p ε α : ℝ) :
    lowerNodalT p ε α = halfWaveMoment 0 p (-ε * α) := by
  rw [lowerNodalT_apply, halfWaveMoment_apply]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [pow_zero, halfWaveKernel_apply]
  congr 2
  ring

/-- Right-subinterval dimensionless quarter-period integral
`∫ t in 0..1, 1 / √(1 - t² + ε * (β / p^*) * (1 - t^{2 p^*}))` (`p^* = p.conjExponent`). -/
noncomputable def upperNodalT (p ε β : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1,
    1 / Real.sqrt (1 - t ^ 2 + ε * (β / p.conjExponent) * (1 - t ^ (2 * p.conjExponent)))

/-- Function-level unfolding of `ODE.upperNodalT`. -/
theorem upperNodalT_def (p ε : ℝ) :
    upperNodalT p ε = fun β ↦
      ∫ t in (0 : ℝ)..1,
        1 / Real.sqrt (1 - t ^ 2 + ε * (β / p.conjExponent) * (1 - t ^ (2 * p.conjExponent))) :=
  rfl

@[simp, grind =]
theorem upperNodalT_apply (p ε β : ℝ) :
    upperNodalT p ε β =
      ∫ t in (0 : ℝ)..1,
        1 / Real.sqrt (1 - t ^ 2 + ε * (β / p.conjExponent) * (1 - t ^ (2 * p.conjExponent))) :=
  rfl

/-- Exact bridge from `ODE.upperNodalT` to `ODE.halfWaveMoment 0`. -/
theorem upperNodalT_eq_halfWaveMoment (p ε β : ℝ) :
    upperNodalT p ε β = halfWaveMoment 0 p (ε * β) := by
  rw [upperNodalT_apply, halfWaveMoment_apply]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [pow_zero, halfWaveKernel_apply]
  congr 2
  ring

/-- Inverse map `-ε * halfWaveMomentInv p y` of `ODE.lowerNodalT p ε` (`ε ∈ {-1, 1}`). -/
noncomputable def lowerNodalTInv (p ε y : ℝ) : ℝ :=
  -ε * halfWaveMomentInv p y

/-- Function-level unfolding of `ODE.lowerNodalTInv`. -/
theorem lowerNodalTInv_def (p ε : ℝ) :
    lowerNodalTInv p ε = fun y ↦ -ε * halfWaveMomentInv p y := rfl

@[simp, grind =]
theorem lowerNodalTInv_apply (p ε y : ℝ) :
    lowerNodalTInv p ε y = -ε * halfWaveMomentInv p y := rfl

/-- Inverse map `ε * halfWaveMomentInv p y` of `ODE.upperNodalT p ε` (`ε ∈ {-1, 1}`). -/
noncomputable def upperNodalTInv (p ε y : ℝ) : ℝ :=
  ε * halfWaveMomentInv p y

/-- Function-level unfolding of `ODE.upperNodalTInv`. -/
theorem upperNodalTInv_def (p ε : ℝ) :
    upperNodalTInv p ε = fun y ↦ ε * halfWaveMomentInv p y := rfl

@[simp, grind =]
theorem upperNodalTInv_apply (p ε y : ℝ) :
    upperNodalTInv p ε y = ε * halfWaveMomentInv p y := rfl

private lemma sign_sq_eq_one {ε : ℝ} (hε : ε = -1 ∨ ε = 1) : ε * ε = 1 := by
  rcases hε with rfl | rfl <;> norm_num

/-- Right-inverse identity `lowerNodalT p ε (lowerNodalTInv p ε y) = y` for `ε ∈ {-1, 1}`, `1 < p`,
and `0 < y`. -/
theorem lowerNodalT_lowerNodalTInv {p ε y : ℝ} (hε : ε = -1 ∨ ε = 1) (hp : 1 < p) (hy : 0 < y) :
    lowerNodalT p ε (lowerNodalTInv p ε y) = y := by
  rw [lowerNodalT_eq_halfWaveMoment, lowerNodalTInv_apply,
    show -ε * (-ε * halfWaveMomentInv p y) = (ε * ε) * halfWaveMomentInv p y by ring,
    sign_sq_eq_one hε, one_mul, halfWaveMoment_halfWaveMomentInv hp hy]

/-- Right-inverse identity `upperNodalT p ε (upperNodalTInv p ε y) = y` for `ε ∈ {-1, 1}`, `1 < p`,
and `0 < y`. -/
theorem upperNodalT_upperNodalTInv {p ε y : ℝ} (hε : ε = -1 ∨ ε = 1) (hp : 1 < p) (hy : 0 < y) :
    upperNodalT p ε (upperNodalTInv p ε y) = y := by
  rw [upperNodalT_eq_halfWaveMoment, upperNodalTInv_apply,
    show ε * (ε * halfWaveMomentInv p y) = (ε * ε) * halfWaveMomentInv p y by ring,
    sign_sq_eq_one hε, one_mul, halfWaveMoment_halfWaveMomentInv hp hy]

/-- Left-inverse identity for `ODE.lowerNodalT` at `ε = -1` on `(-1, ∞)` (`1 < p`). -/
theorem lowerNodalTInv_neg_one_lowerNodalT {p α : ℝ} (hp : 1 < p) (hα : -1 < α) :
    lowerNodalTInv p (-1) (lowerNodalT p (-1) α) = α := by
  rw [lowerNodalT_eq_halfWaveMoment, lowerNodalTInv_apply]
  have h1 : -(-1 : ℝ) * α = α := by ring
  rw [h1, halfWaveMomentInv_halfWaveMoment hp hα]
  ring

/-- Left-inverse identity for `ODE.upperNodalT` at `ε = -1` on `(-∞, 1)` (`1 < p`). -/
theorem upperNodalTInv_neg_one_upperNodalT {p β : ℝ} (hp : 1 < p) (hβ : β < 1) :
    upperNodalTInv p (-1) (upperNodalT p (-1) β) = β := by
  rw [upperNodalT_eq_halfWaveMoment, upperNodalTInv_apply]
  have h1 : (-1 : ℝ) * β = -β := by ring
  rw [h1, halfWaveMomentInv_halfWaveMoment hp (by linarith)]
  ring

/-- Left-inverse identity for `ODE.lowerNodalT` at `ε = 1` on `(-∞, 1)` (`1 < p`). -/
theorem lowerNodalTInv_one_lowerNodalT {p α : ℝ} (hp : 1 < p) (hα : α < 1) :
    lowerNodalTInv p 1 (lowerNodalT p 1 α) = α := by
  rw [lowerNodalT_eq_halfWaveMoment, lowerNodalTInv_apply]
  have h1 : -(1 : ℝ) * α = -α := by ring
  rw [h1, halfWaveMomentInv_halfWaveMoment hp (by linarith)]
  ring

/-- Left-inverse identity for `ODE.upperNodalT` at `ε = 1` on `(-1, ∞)` (`1 < p`). -/
theorem upperNodalTInv_one_upperNodalT {p β : ℝ} (hp : 1 < p) (hβ : -1 < β) :
    upperNodalTInv p 1 (upperNodalT p 1 β) = β := by
  rw [upperNodalT_eq_halfWaveMoment, upperNodalTInv_apply, one_mul, one_mul,
    halfWaveMomentInv_halfWaveMoment hp hβ]

/-- Range membership `lowerNodalT p (-1) α ∈ Ioo 0 (π / 2)` for `1 < p` and `0 < α`. -/
theorem lowerNodalT_neg_one_mem_Ioo {p α : ℝ} (hp : 1 < p) (hα : 0 < α) :
    lowerNodalT p (-1) α ∈ Ioo 0 (Real.pi / 2) := by
  rw [lowerNodalT_eq_halfWaveMoment, show -(-1 : ℝ) * α = α by ring,
    ← image_halfWaveMoment_zero_Ioi_zero hp]
  exact ⟨α, hα, rfl⟩

/-- Range membership `upperNodalT p (-1) β ∈ Ioi (π / 2)` for `1 < p` and `β ∈ Ioo 0 1`. -/
theorem upperNodalT_neg_one_mem_Ioi {p β : ℝ} (hp : 1 < p) (hβ : β ∈ Ioo 0 1) :
    upperNodalT p (-1) β ∈ Ioi (Real.pi / 2) := by
  rw [upperNodalT_eq_halfWaveMoment, show (-1 : ℝ) * β = -β by ring,
    ← image_halfWaveMoment_zero_Ioo_neg_one_zero hp]
  exact ⟨-β, ⟨by linarith [hβ.2], by linarith [hβ.1]⟩, rfl⟩

/-- Range membership `lowerNodalT p 1 α ∈ Ioi (π / 2)` for `1 < p` and `α ∈ Ioo 0 1`. -/
theorem lowerNodalT_one_mem_Ioi {p α : ℝ} (hp : 1 < p) (hα : α ∈ Ioo 0 1) :
    lowerNodalT p 1 α ∈ Ioi (Real.pi / 2) := by
  rw [lowerNodalT_eq_halfWaveMoment, show -(1 : ℝ) * α = -α by ring,
    ← image_halfWaveMoment_zero_Ioo_neg_one_zero hp]
  exact ⟨-α, ⟨by linarith [hα.2], by linarith [hα.1]⟩, rfl⟩

/-- Range membership `upperNodalT p 1 β ∈ Ioo 0 (π / 2)` for `1 < p` and `0 < β`. -/
theorem upperNodalT_one_mem_Ioo {p β : ℝ} (hp : 1 < p) (hβ : 0 < β) :
    upperNodalT p 1 β ∈ Ioo 0 (Real.pi / 2) := by
  rw [upperNodalT_eq_halfWaveMoment, one_mul, ← image_halfWaveMoment_zero_Ioi_zero hp]
  exact ⟨β, hβ, rfl⟩

/-- For `1 < p` and `0 < y`, `0 < lowerNodalTInv p (-1) y ↔ y < π / 2`. -/
theorem lowerNodalTInv_neg_one_pos_iff {p y : ℝ} (hp : 1 < p) (hy : 0 < y) :
    0 < lowerNodalTInv p (-1) y ↔ y < Real.pi / 2 := by
  rw [lowerNodalTInv_apply, show -(-1 : ℝ) * halfWaveMomentInv p y = halfWaveMomentInv p y by ring]
  exact halfWaveMomentInv_pos_iff hp hy

/-- For `1 < p` and `0 < y`, `upperNodalTInv p (-1) y ∈ Ioo 0 1 ↔ π / 2 < y`. -/
theorem upperNodalTInv_neg_one_mem_Ioo_iff {p y : ℝ} (hp : 1 < p) (hy : 0 < y) :
    upperNodalTInv p (-1) y ∈ Ioo 0 1 ↔ Real.pi / 2 < y := by
  rw [upperNodalTInv_apply, show (-1 : ℝ) * halfWaveMomentInv p y = -halfWaveMomentInv p y by ring,
    mem_Ioo]
  have hlt1 : -halfWaveMomentInv p y < 1 := by linarith [halfWaveMomentInv_mem_Ioi hp hy]
  rw [and_iff_left hlt1, neg_pos]
  exact halfWaveMomentInv_neg_iff hp hy

/-- For `1 < p` and `0 < y`, `lowerNodalTInv p 1 y ∈ Ioo 0 1 ↔ π / 2 < y`. -/
theorem lowerNodalTInv_one_mem_Ioo_iff {p y : ℝ} (hp : 1 < p) (hy : 0 < y) :
    lowerNodalTInv p 1 y ∈ Ioo 0 1 ↔ Real.pi / 2 < y := by
  rw [lowerNodalTInv_apply, show -(1 : ℝ) * halfWaveMomentInv p y = -halfWaveMomentInv p y by ring,
    mem_Ioo]
  have hlt1 : -halfWaveMomentInv p y < 1 := by linarith [halfWaveMomentInv_mem_Ioi hp hy]
  rw [and_iff_left hlt1, neg_pos]
  exact halfWaveMomentInv_neg_iff hp hy

/-- For `1 < p` and `0 < y`, `0 < upperNodalTInv p 1 y ↔ y < π / 2`. -/
theorem upperNodalTInv_one_pos_iff {p y : ℝ} (hp : 1 < p) (hy : 0 < y) :
    0 < upperNodalTInv p 1 y ↔ y < Real.pi / 2 := by
  rw [upperNodalTInv_apply, one_mul]
  exact halfWaveMomentInv_pos_iff hp hy

/-- For `1 < p` and `y ∈ Ioo 0 (π / 2)`, `0 < lowerNodalTInv p (-1) y`. -/
theorem lowerNodalTInv_neg_one_pos {p y : ℝ} (hp : 1 < p) (hy : y ∈ Ioo 0 (Real.pi / 2)) :
    0 < lowerNodalTInv p (-1) y :=
  (lowerNodalTInv_neg_one_pos_iff hp hy.1).mpr hy.2

/-- For `1 < p` and `y ∈ Ioi (π / 2)`, `upperNodalTInv p (-1) y ∈ Ioo 0 1`. -/
theorem upperNodalTInv_neg_one_mem_Ioo {p y : ℝ} (hp : 1 < p) (hy : y ∈ Ioi (Real.pi / 2)) :
    upperNodalTInv p (-1) y ∈ Ioo 0 1 :=
  (upperNodalTInv_neg_one_mem_Ioo_iff hp (Real.pi_div_two_pos.trans hy)).mpr hy

/-- For `1 < p` and `y ∈ Ioi (π / 2)`, `lowerNodalTInv p 1 y ∈ Ioo 0 1`. -/
theorem lowerNodalTInv_one_mem_Ioo {p y : ℝ} (hp : 1 < p) (hy : y ∈ Ioi (Real.pi / 2)) :
    lowerNodalTInv p 1 y ∈ Ioo 0 1 :=
  (lowerNodalTInv_one_mem_Ioo_iff hp (Real.pi_div_two_pos.trans hy)).mpr hy

/-- For `1 < p` and `y ∈ Ioo 0 (π / 2)`, `0 < upperNodalTInv p 1 y`. -/
theorem upperNodalTInv_one_pos {p y : ℝ} (hp : 1 < p) (hy : y ∈ Ioo 0 (Real.pi / 2)) :
    0 < upperNodalTInv p 1 y :=
  (upperNodalTInv_one_pos_iff hp hy.1).mpr hy.2

/-- Left-subinterval scaled second-moment integral
`α ^ (p - 1) * ∫ t in 0..1, t² / √(1 - t² - ε * (α / p^*) * (1 - t^{2 p^*}))`. -/
noncomputable def lowerNodalV (p ε α : ℝ) : ℝ :=
  α ^ (p - 1) * ∫ t in (0 : ℝ)..1,
    t ^ 2 / Real.sqrt (1 - t ^ 2 - ε * (α / p.conjExponent) * (1 - t ^ (2 * p.conjExponent)))

/-- Function-level unfolding of `ODE.lowerNodalV`. -/
theorem lowerNodalV_def (p ε : ℝ) :
    lowerNodalV p ε = fun α ↦ α ^ (p - 1) * ∫ t in (0 : ℝ)..1,
      t ^ 2 / Real.sqrt (1 - t ^ 2 - ε * (α / p.conjExponent) * (1 - t ^ (2 * p.conjExponent))) :=
  rfl

@[simp, grind =]
theorem lowerNodalV_apply (p ε α : ℝ) :
    lowerNodalV p ε α = α ^ (p - 1) * ∫ t in (0 : ℝ)..1,
      t ^ 2 / Real.sqrt (1 - t ^ 2 - ε * (α / p.conjExponent) * (1 - t ^ (2 * p.conjExponent))) :=
  rfl

/-- Unconditional product representation of `ODE.lowerNodalV` via `ODE.halfWaveMoment 2`. -/
theorem lowerNodalV_eq_mul_halfWaveMoment (p ε α : ℝ) :
    lowerNodalV p ε α = α ^ (p - 1) * halfWaveMoment 2 p (-ε * α) := by
  rw [lowerNodalV_apply, halfWaveMoment_apply]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [halfWaveKernel_apply]
  congr 2
  ring

/-- Bridge from `ODE.lowerNodalV` to `ODE.halfWaveScaledV` for `ε ∈ {-1, 1}` and `0 ≤ α`. -/
theorem lowerNodalV_eq_halfWaveScaledV {p ε α : ℝ} (hε : ε = -1 ∨ ε = 1) (hα : 0 ≤ α) :
    lowerNodalV p ε α = halfWaveScaledV p (-ε * α) := by
  rw [lowerNodalV_eq_mul_halfWaveMoment, halfWaveScaledV_apply]
  have habs : |-ε * α| = α := by
    rcases hε with rfl | rfl <;> simp [abs_of_nonneg hα]
  rw [habs]

/-- Right-subinterval scaled second-moment integral
`β ^ (p - 1) * ∫ t in 0..1, t² / √(1 - t² + ε * (β / p^*) * (1 - t^{2 p^*}))`. -/
noncomputable def upperNodalV (p ε β : ℝ) : ℝ :=
  β ^ (p - 1) * ∫ t in (0 : ℝ)..1,
    t ^ 2 / Real.sqrt (1 - t ^ 2 + ε * (β / p.conjExponent) * (1 - t ^ (2 * p.conjExponent)))

/-- Function-level unfolding of `ODE.upperNodalV`. -/
theorem upperNodalV_def (p ε : ℝ) :
    upperNodalV p ε = fun β ↦ β ^ (p - 1) * ∫ t in (0 : ℝ)..1,
      t ^ 2 / Real.sqrt (1 - t ^ 2 + ε * (β / p.conjExponent) * (1 - t ^ (2 * p.conjExponent))) :=
  rfl

@[simp, grind =]
theorem upperNodalV_apply (p ε β : ℝ) :
    upperNodalV p ε β = β ^ (p - 1) * ∫ t in (0 : ℝ)..1,
      t ^ 2 / Real.sqrt (1 - t ^ 2 + ε * (β / p.conjExponent) * (1 - t ^ (2 * p.conjExponent))) :=
  rfl

/-- Unconditional product representation of `ODE.upperNodalV` via `ODE.halfWaveMoment 2`. -/
theorem upperNodalV_eq_mul_halfWaveMoment (p ε β : ℝ) :
    upperNodalV p ε β = β ^ (p - 1) * halfWaveMoment 2 p (ε * β) := by
  rw [upperNodalV_apply, halfWaveMoment_apply]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [halfWaveKernel_apply]
  congr 2
  ring

/-- Bridge from `ODE.upperNodalV` to `ODE.halfWaveScaledV` for `ε ∈ {-1, 1}` and `0 ≤ β`. -/
theorem upperNodalV_eq_halfWaveScaledV {p ε β : ℝ} (hε : ε = -1 ∨ ε = 1) (hβ : 0 ≤ β) :
    upperNodalV p ε β = halfWaveScaledV p (ε * β) := by
  rw [upperNodalV_eq_mul_halfWaveMoment, halfWaveScaledV_apply]
  have habs : |ε * β| = β := by
    rcases hε with rfl | rfl <;> simp [abs_of_nonneg hβ]
  rw [habs]

/-- Left-subinterval `2 p^*`-moment integral
`∫ t in 0..1, t ^ (2 * p^*) / √(1 - t² - ε * (α / p^*) * (1 - t^{2 p^*}))`. -/
noncomputable def lowerNodalU (p ε α : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1,
    t ^ (2 * p.conjExponent) /
      Real.sqrt (1 - t ^ 2 - ε * (α / p.conjExponent) * (1 - t ^ (2 * p.conjExponent)))

/-- Function-level unfolding of `ODE.lowerNodalU`. -/
theorem lowerNodalU_def (p ε : ℝ) :
    lowerNodalU p ε = fun α ↦ ∫ t in (0 : ℝ)..1,
      t ^ (2 * p.conjExponent) /
        Real.sqrt (1 - t ^ 2 - ε * (α / p.conjExponent) * (1 - t ^ (2 * p.conjExponent))) :=
  rfl

@[simp, grind =]
theorem lowerNodalU_apply (p ε α : ℝ) :
    lowerNodalU p ε α = ∫ t in (0 : ℝ)..1,
      t ^ (2 * p.conjExponent) /
        Real.sqrt (1 - t ^ 2 - ε * (α / p.conjExponent) * (1 - t ^ (2 * p.conjExponent))) :=
  rfl

/-- Exact bridge from `ODE.lowerNodalU` to `ODE.halfWavePowerMoment (2 * p.conjExponent) p`. -/
theorem lowerNodalU_eq_halfWavePowerMoment (p ε α : ℝ) :
    lowerNodalU p ε α = halfWavePowerMoment (2 * p.conjExponent) p (-ε * α) := by
  rw [lowerNodalU_apply, halfWavePowerMoment_apply]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [halfWaveKernel_apply]
  congr 2
  ring

/-- Specialization of `ODE.lowerNodalU` at `p = 2` to `ODE.halfWaveMoment 4 2`. -/
theorem lowerNodalU_two_eq_halfWaveMoment (ε α : ℝ) :
    lowerNodalU 2 ε α = halfWaveMoment 4 2 (-ε * α) := by
  rw [lowerNodalU_eq_halfWavePowerMoment, Real.HolderConjugate.two_two.conjExponent_eq,
    show (2 : ℝ) * 2 = (4 : ℕ) by norm_num, ← halfWaveMoment_eq_halfWavePowerMoment]

/-- Right-subinterval `2 p^*`-moment integral
`∫ t in 0..1, t ^ (2 * p^*) / √(1 - t² + ε * (β / p^*) * (1 - t^{2 p^*}))`. -/
noncomputable def upperNodalU (p ε β : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1,
    t ^ (2 * p.conjExponent) /
      Real.sqrt (1 - t ^ 2 + ε * (β / p.conjExponent) * (1 - t ^ (2 * p.conjExponent)))

/-- Function-level unfolding of `ODE.upperNodalU`. -/
theorem upperNodalU_def (p ε : ℝ) :
    upperNodalU p ε = fun β ↦ ∫ t in (0 : ℝ)..1,
      t ^ (2 * p.conjExponent) /
        Real.sqrt (1 - t ^ 2 + ε * (β / p.conjExponent) * (1 - t ^ (2 * p.conjExponent))) :=
  rfl

@[simp, grind =]
theorem upperNodalU_apply (p ε β : ℝ) :
    upperNodalU p ε β = ∫ t in (0 : ℝ)..1,
      t ^ (2 * p.conjExponent) /
        Real.sqrt (1 - t ^ 2 + ε * (β / p.conjExponent) * (1 - t ^ (2 * p.conjExponent))) :=
  rfl

/-- Exact bridge from `ODE.upperNodalU` to `ODE.halfWavePowerMoment (2 * p.conjExponent) p`. -/
theorem upperNodalU_eq_halfWavePowerMoment (p ε β : ℝ) :
    upperNodalU p ε β = halfWavePowerMoment (2 * p.conjExponent) p (ε * β) := by
  rw [upperNodalU_apply, halfWavePowerMoment_apply]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [halfWaveKernel_apply]
  congr 2
  ring

/-- Specialization of `ODE.upperNodalU` at `p = 2` to `ODE.halfWaveMoment 4 2`. -/
theorem upperNodalU_two_eq_halfWaveMoment (ε β : ℝ) :
    upperNodalU 2 ε β = halfWaveMoment 4 2 (ε * β) := by
  rw [upperNodalU_eq_halfWavePowerMoment, Real.HolderConjugate.two_two.conjExponent_eq,
    show (2 : ℝ) * 2 = (4 : ℕ) by norm_num, ← halfWaveMoment_eq_halfWavePowerMoment]

end CharacteristicIntegrals

/-! ### 4. Sharp Constant-Target Spectral Window and Mismatch Function `G` -/

section SpectralWindowAndMismatch

/-- The sharp open spectral window of shifted eigenvalues `μ = λ_m - c₀` between the left and right
unperturbed subinterval Dirichlet frequencies `(i * π / T_*)²` and `((m - i) * π / (1 - T_*))²`. -/
noncomputable def nodalSpectralWindow (i m : ℕ) (T_star : ℝ) : Set ℝ :=
  Ioo (min ((i : ℝ) * Real.pi / T_star) (((m - i : ℕ) : ℝ) * Real.pi / (1 - T_star)) ^ 2)
    (max ((i : ℝ) * Real.pi / T_star) (((m - i : ℕ) : ℝ) * Real.pi / (1 - T_star)) ^ 2)

/-- Definitional unfolding of `ODE.nodalSpectralWindow`. -/
theorem nodalSpectralWindow_def (i m : ℕ) (T_star : ℝ) :
    nodalSpectralWindow i m T_star =
      Ioo (min ((i : ℝ) * Real.pi / T_star) (((m - i : ℕ) : ℝ) * Real.pi / (1 - T_star)) ^ 2)
        (max ((i : ℝ) * Real.pi / T_star) (((m - i : ℕ) : ℝ) * Real.pi / (1 - T_star)) ^ 2) := rfl

@[simp, grind =]
theorem mem_nodalSpectralWindow_iff {i m : ℕ} {T_star μ : ℝ} :
    μ ∈ nodalSpectralWindow i m T_star ↔
      min ((i : ℝ) * Real.pi / T_star) (((m - i : ℕ) : ℝ) * Real.pi / (1 - T_star)) ^ 2 < μ ∧
        μ < max ((i : ℝ) * Real.pi / T_star) (((m - i : ℕ) : ℝ) * Real.pi / (1 - T_star)) ^ 2 :=
  Iff.rfl

/-- Every spectral parameter `μ ∈ nodalSpectralWindow i m T_star` is strictly positive. -/
theorem pos_of_mem_nodalSpectralWindow {i m : ℕ} {T_star μ : ℝ}
    (hμ : μ ∈ nodalSpectralWindow i m T_star) : 0 < μ :=
  (sq_nonneg _).trans_lt hμ.1

private lemma right_freq_lt_left_freq_of_lt_div {i m : ℕ} {T_star : ℝ}
    (hi : 1 ≤ i) (him : i < m) (hT₀ : 0 < T_star) (hTim : T_star < (i : ℝ) / (m : ℝ)) :
    ((m - i : ℕ) : ℝ) * Real.pi / (1 - T_star) < (i : ℝ) * Real.pi / T_star := by
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hT₁ : T_star < 1 := hTim.trans ((div_lt_one hm_pos).mpr (Nat.cast_lt.mpr him))
  have h1T : 0 < 1 - T_star := sub_pos.mpr hT₁
  rw [div_lt_div_iff₀ h1T hT₀, Nat.cast_sub him.le]
  have hmT : T_star * (m : ℝ) < (i : ℝ) := (lt_div_iff₀ hm_pos).mp hTim
  nlinarith [Real.pi_pos, hmT]

private lemma left_freq_lt_right_freq_of_div_lt {i m : ℕ} {T_star : ℝ}
    (hi : 1 ≤ i) (him : i < m) (hTim : (i : ℝ) / (m : ℝ) < T_star) (hT₁ : T_star < 1) :
    (i : ℝ) * Real.pi / T_star < ((m - i : ℕ) : ℝ) * Real.pi / (1 - T_star) := by
  have hi_pos : 0 < (i : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hT₀ : 0 < T_star := (div_pos hi_pos hm_pos).trans hTim
  have h1T : 0 < 1 - T_star := sub_pos.mpr hT₁
  rw [div_lt_div_iff₀ hT₀ h1T, Nat.cast_sub him.le]
  have hmT : (i : ℝ) < T_star * (m : ℝ) := (div_lt_iff₀ hm_pos).mp hTim
  nlinarith [Real.pi_pos, hmT]

/-- For `1 ≤ i < m` and `0 < T_star < i / m`, `ODE.nodalSpectralWindow` simplifies to
`Ioo (((m - i) * π / (1 - T_*))²) ((i * π / T_*)²)`. -/
theorem nodalSpectralWindow_eq_Ioo_of_lt_div {i m : ℕ} {T_star : ℝ}
    (hi : 1 ≤ i) (him : i < m) (hT₀ : 0 < T_star) (hTim : T_star < (i : ℝ) / (m : ℝ)) :
    nodalSpectralWindow i m T_star =
      Ioo ((((m - i : ℕ) : ℝ) * Real.pi / (1 - T_star)) ^ 2)
        (((i : ℝ) * Real.pi / T_star) ^ 2) := by
  have hlt := right_freq_lt_left_freq_of_lt_div hi him hT₀ hTim
  rw [nodalSpectralWindow_def, min_eq_right hlt.le, max_eq_left hlt.le]

/-- For `1 ≤ i < m` and `i / m < T_star < 1`, `ODE.nodalSpectralWindow` simplifies to
`Ioo ((i * π / T_*)²) (((m - i) * π / (1 - T_*))²)`. -/
theorem nodalSpectralWindow_eq_Ioo_of_div_lt {i m : ℕ} {T_star : ℝ}
    (hi : 1 ≤ i) (him : i < m) (hTim : (i : ℝ) / (m : ℝ) < T_star) (hT₁ : T_star < 1) :
    nodalSpectralWindow i m T_star =
      Ioo (((i : ℝ) * Real.pi / T_star) ^ 2)
        ((((m - i : ℕ) : ℝ) * Real.pi / (1 - T_star)) ^ 2) := by
  have hlt := left_freq_lt_right_freq_of_div_lt hi him hTim hT₁
  rw [nodalSpectralWindow_def, min_eq_left hlt.le, max_eq_right hlt.le]

/-- At the unperturbed node `T_star = i / m` (`1 ≤ i < m`), `ODE.nodalSpectralWindow` is empty. -/
theorem nodalSpectralWindow_div_eq_empty {i m : ℕ} (hi : 1 ≤ i) (him : i < m) :
    nodalSpectralWindow i m ((i : ℝ) / (m : ℝ)) = ∅ := by
  have hi_ne : (i : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
  have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
  have hsub_ne : (m : ℝ) - (i : ℝ) ≠ 0 := sub_ne_zero.mpr (Nat.cast_lt.mpr him).ne'
  have heq : (i : ℝ) * Real.pi / ((i : ℝ) / (m : ℝ)) =
      ((m - i : ℕ) : ℝ) * Real.pi / (1 - (i : ℝ) / (m : ℝ)) := by
    rw [Nat.cast_sub him.le]
    field_simp [hi_ne, hm_ne, hsub_ne]
  rw [nodalSpectralWindow_def, heq, min_self, max_self, Ioo_self]

/-- Membership `μ ∈ nodalSpectralWindow i m T_star` (`1 ≤ i < m`) implies `T_star ≠ i / m`. -/
theorem ne_div_of_mem_nodalSpectralWindow {i m : ℕ} {T_star μ : ℝ}
    (hi : 1 ≤ i) (him : i < m) (hμ : μ ∈ nodalSpectralWindow i m T_star) :
    T_star ≠ (i : ℝ) / (m : ℝ) := by
  rintro rfl
  rw [nodalSpectralWindow_div_eq_empty hi him] at hμ
  exact notMem_empty μ hμ

/-- Nonemptiness of `ODE.nodalSpectralWindow` whenever `1 ≤ i < m`, `T_star ∈ Ioo 0 1`, and
`T_star ≠ i / m`. -/
theorem nodalSpectralWindow_nonempty_of_ne_div {i m : ℕ} {T_star : ℝ}
    (hi : 1 ≤ i) (him : i < m) (hT : T_star ∈ Ioo (0 : ℝ) 1) (hne : T_star ≠ (i : ℝ) / (m : ℝ)) :
    (nodalSpectralWindow i m T_star).Nonempty := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [nodalSpectralWindow_eq_Ioo_of_lt_div hi him hT.1 hlt, nonempty_Ioo]
    have hω₂_pos : 0 < ((m - i : ℕ) : ℝ) * Real.pi / (1 - T_star) :=
      div_pos (mul_pos (Nat.cast_pos.mpr (by omega)) Real.pi_pos) (sub_pos.mpr hT.2)
    have hfreq := right_freq_lt_left_freq_of_lt_div hi him hT.1 hlt
    exact pow_lt_pow_left₀ hfreq hω₂_pos.le two_ne_zero
  · rw [nodalSpectralWindow_eq_Ioo_of_div_lt hi him hgt hT.2, nonempty_Ioo]
    have hω₁_pos : 0 < (i : ℝ) * Real.pi / T_star :=
      div_pos (mul_pos (Nat.cast_pos.mpr (by omega)) Real.pi_pos) hT.1
    have hfreq := left_freq_lt_right_freq_of_div_lt hi him hgt hT.2
    exact pow_lt_pow_left₀ hfreq hω₁_pos.le two_ne_zero

private lemma half_arg_lt_pi_div_two_iff {μ L : ℝ} {k : ℕ} (hL : 0 < L) (hk : 1 ≤ k) :
    Real.sqrt μ * L / (2 * (k : ℝ)) < Real.pi / 2 ↔ μ < ((k : ℝ) * Real.pi / L) ^ 2 := by
  have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2k : 0 < 2 * (k : ℝ) := by positivity
  have hω_pos : 0 < (k : ℝ) * Real.pi / L := div_pos (mul_pos hk_pos Real.pi_pos) hL
  rw [div_lt_div_iff₀ h2k two_pos, show Real.sqrt μ * L * 2 = 2 * (Real.sqrt μ * L) by ring,
    show Real.pi * (2 * (k : ℝ)) = 2 * ((k : ℝ) * Real.pi) by ring,
    mul_lt_mul_iff_right₀ two_pos, ← lt_div_iff₀ hL, Real.sqrt_lt' hω_pos]

private lemma pi_div_two_lt_half_arg_iff {μ L : ℝ} {k : ℕ} (hL : 0 < L) (hk : 1 ≤ k) :
    Real.pi / 2 < Real.sqrt μ * L / (2 * (k : ℝ)) ↔ ((k : ℝ) * Real.pi / L) ^ 2 < μ := by
  have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2k : 0 < 2 * (k : ℝ) := by positivity
  have hω_pos : 0 < (k : ℝ) * Real.pi / L := div_pos (mul_pos hk_pos Real.pi_pos) hL
  rw [div_lt_div_iff₀ two_pos h2k, show Real.pi * (2 * (k : ℝ)) = 2 * ((k : ℝ) * Real.pi) by ring,
    show Real.sqrt μ * L * 2 = 2 * (Real.sqrt μ * L) by ring,
    mul_lt_mul_iff_right₀ two_pos, ← div_lt_iff₀ hL, Real.lt_sqrt hω_pos.le]

/-- Exact characterization of `ODE.nodalSpectralWindow` for `0 < T_star < i / m` (`ε = -1`):
`μ` lies in the spectral window iff `0 < μ` and `(lowerNodalTInv, upperNodalTInv)` maps into the
admissible parameter product `Ioi 0 × Ioo 0 1`. -/
theorem mem_nodalSpectralWindow_iff_of_lt_div {p : ℝ} {i m : ℕ} {T_star μ : ℝ}
    (hp : 1 < p) (hi : 1 ≤ i) (him : i < m) (hT₀ : 0 < T_star)
    (hTim : T_star < (i : ℝ) / (m : ℝ)) :
    μ ∈ nodalSpectralWindow i m T_star ↔
      0 < μ ∧
        lowerNodalTInv p (-1) (Real.sqrt μ * T_star / (2 * (i : ℝ))) ∈ Ioi 0 ∧
        upperNodalTInv p (-1) (Real.sqrt μ * (1 - T_star) / (2 * ((m - i : ℕ) : ℝ))) ∈ Ioo 0 1 := by
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hT₁ : T_star < 1 := hTim.trans ((div_lt_one hm_pos).mpr (Nat.cast_lt.mpr him))
  have h1T : 0 < 1 - T_star := sub_pos.mpr hT₁
  have hmi : 1 ≤ m - i := by omega
  have hi_pos : 0 < (i : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmi_pos : 0 < ((m - i : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨fun hμ ↦ ?_, fun ⟨hμ_pos, hlo, hhi⟩ ↦ ?_⟩
  · have hμ_pos : 0 < μ := pos_of_mem_nodalSpectralWindow hμ
    rw [nodalSpectralWindow_eq_Ioo_of_lt_div hi him hT₀ hTim, mem_Ioo] at hμ
    have hy₁_pos : 0 < Real.sqrt μ * T_star / (2 * (i : ℝ)) :=
      div_pos (mul_pos (Real.sqrt_pos.mpr hμ_pos) hT₀) (by positivity)
    have hy₂_pos : 0 < Real.sqrt μ * (1 - T_star) / (2 * ((m - i : ℕ) : ℝ)) :=
      div_pos (mul_pos (Real.sqrt_pos.mpr hμ_pos) h1T) (by positivity)
    refine ⟨hμ_pos, ?_, ?_⟩
    · rw [mem_Ioi, lowerNodalTInv_neg_one_pos_iff hp hy₁_pos, half_arg_lt_pi_div_two_iff hT₀ hi]
      exact hμ.2
    · rw [upperNodalTInv_neg_one_mem_Ioo_iff hp hy₂_pos, pi_div_two_lt_half_arg_iff h1T hmi]
      exact hμ.1
  · have hy₁_pos : 0 < Real.sqrt μ * T_star / (2 * (i : ℝ)) :=
      div_pos (mul_pos (Real.sqrt_pos.mpr hμ_pos) hT₀) (by positivity)
    have hy₂_pos : 0 < Real.sqrt μ * (1 - T_star) / (2 * ((m - i : ℕ) : ℝ)) :=
      div_pos (mul_pos (Real.sqrt_pos.mpr hμ_pos) h1T) (by positivity)
    rw [mem_Ioi, lowerNodalTInv_neg_one_pos_iff hp hy₁_pos,
      half_arg_lt_pi_div_two_iff hT₀ hi] at hlo
    rw [upperNodalTInv_neg_one_mem_Ioo_iff hp hy₂_pos,
      pi_div_two_lt_half_arg_iff h1T hmi] at hhi
    rw [nodalSpectralWindow_eq_Ioo_of_lt_div hi him hT₀ hTim, mem_Ioo]
    exact ⟨hhi, hlo⟩

/-- Exact characterization of `ODE.nodalSpectralWindow` for `i / m < T_star < 1` (`ε = 1`):
`μ` lies in the spectral window iff `0 < μ` and `(lowerNodalTInv, upperNodalTInv)` maps into the
admissible parameter product `Ioo 0 1 × Ioi 0`. -/
theorem mem_nodalSpectralWindow_iff_of_div_lt {p : ℝ} {i m : ℕ} {T_star μ : ℝ}
    (hp : 1 < p) (hi : 1 ≤ i) (him : i < m) (hTim : (i : ℝ) / (m : ℝ) < T_star)
    (hT₁ : T_star < 1) :
    μ ∈ nodalSpectralWindow i m T_star ↔
      0 < μ ∧
        lowerNodalTInv p 1 (Real.sqrt μ * T_star / (2 * (i : ℝ))) ∈ Ioo 0 1 ∧
        upperNodalTInv p 1 (Real.sqrt μ * (1 - T_star) / (2 * ((m - i : ℕ) : ℝ))) ∈ Ioi 0 := by
  have hi_pos : 0 < (i : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hT₀ : 0 < T_star := (div_pos hi_pos hm_pos).trans hTim
  have h1T : 0 < 1 - T_star := sub_pos.mpr hT₁
  have hmi : 1 ≤ m - i := by omega
  have hmi_pos : 0 < ((m - i : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨fun hμ ↦ ?_, fun ⟨hμ_pos, hlo, hhi⟩ ↦ ?_⟩
  · have hμ_pos : 0 < μ := pos_of_mem_nodalSpectralWindow hμ
    rw [nodalSpectralWindow_eq_Ioo_of_div_lt hi him hTim hT₁, mem_Ioo] at hμ
    have hy₁_pos : 0 < Real.sqrt μ * T_star / (2 * (i : ℝ)) :=
      div_pos (mul_pos (Real.sqrt_pos.mpr hμ_pos) hT₀) (by positivity)
    have hy₂_pos : 0 < Real.sqrt μ * (1 - T_star) / (2 * ((m - i : ℕ) : ℝ)) :=
      div_pos (mul_pos (Real.sqrt_pos.mpr hμ_pos) h1T) (by positivity)
    refine ⟨hμ_pos, ?_, ?_⟩
    · rw [lowerNodalTInv_one_mem_Ioo_iff hp hy₁_pos, pi_div_two_lt_half_arg_iff hT₀ hi]
      exact hμ.1
    · rw [mem_Ioi, upperNodalTInv_one_pos_iff hp hy₂_pos, half_arg_lt_pi_div_two_iff h1T hmi]
      exact hμ.2
  · have hy₁_pos : 0 < Real.sqrt μ * T_star / (2 * (i : ℝ)) :=
      div_pos (mul_pos (Real.sqrt_pos.mpr hμ_pos) hT₀) (by positivity)
    have hy₂_pos : 0 < Real.sqrt μ * (1 - T_star) / (2 * ((m - i : ℕ) : ℝ)) :=
      div_pos (mul_pos (Real.sqrt_pos.mpr hμ_pos) h1T) (by positivity)
    rw [lowerNodalTInv_one_mem_Ioo_iff hp hy₁_pos, pi_div_two_lt_half_arg_iff hT₀ hi] at hlo
    rw [mem_Ioi, upperNodalTInv_one_pos_iff hp hy₂_pos, half_arg_lt_pi_div_two_iff h1T hmi] at hhi
    rw [nodalSpectralWindow_eq_Ioo_of_div_lt hi him hTim hT₁, mem_Ioo]
    exact ⟨hlo, hhi⟩

/-- The nodal mass-balance mismatch function `G(μ)` comparing left and right scaled second moments
across the interior node `T_star`. -/
noncomputable def nodalMismatchG (p : ℝ) (i m : ℕ) (T_star μ : ℝ) : ℝ :=
  let ε : ℝ := if T_star < (i : ℝ) / m then -1 else 1
  (i : ℝ) * lowerNodalV p ε (lowerNodalTInv p ε (Real.sqrt μ * T_star / (2 * i))) -
    ((m - i : ℕ) : ℝ) *
      upperNodalV p ε (upperNodalTInv p ε (Real.sqrt μ * (1 - T_star) / (2 * (m - i : ℕ))))

/-- Function-level unfolding of `ODE.nodalMismatchG`. -/
theorem nodalMismatchG_def (p : ℝ) (i m : ℕ) (T_star : ℝ) :
    nodalMismatchG p i m T_star = fun μ ↦
      let ε : ℝ := if T_star < (i : ℝ) / m then -1 else 1
      (i : ℝ) * lowerNodalV p ε (lowerNodalTInv p ε (Real.sqrt μ * T_star / (2 * i))) -
        ((m - i : ℕ) : ℝ) *
          upperNodalV p ε (upperNodalTInv p ε (Real.sqrt μ * (1 - T_star) / (2 * (m - i : ℕ)))) :=
  rfl

@[simp, grind =]
theorem nodalMismatchG_apply (p : ℝ) (i m : ℕ) (T_star μ : ℝ) :
    nodalMismatchG p i m T_star μ =
      let ε : ℝ := if T_star < (i : ℝ) / m then -1 else 1
      (i : ℝ) * lowerNodalV p ε (lowerNodalTInv p ε (Real.sqrt μ * T_star / (2 * i))) -
        ((m - i : ℕ) : ℝ) *
          upperNodalV p ε (upperNodalTInv p ε (Real.sqrt μ * (1 - T_star) / (2 * (m - i : ℕ)))) :=
  rfl

/-- Sign-independent representation of `ODE.nodalMismatchG` on `ODE.nodalSpectralWindow`: for
`1 < p`, `1 ≤ i < m`, `T_star ∈ Ioo 0 1`, and `μ ∈ nodalSpectralWindow i m T_star`, both sign
branches `T_star < i / m` and `i / m < T_star` collapse to the unified `ODE.halfWaveScaledV`
formula. -/
theorem nodalMismatchG_eq_halfWaveScaledV {p : ℝ} {i m : ℕ} {T_star μ : ℝ}
    (hp : 1 < p) (hi : 1 ≤ i) (him : i < m) (hT : T_star ∈ Ioo (0 : ℝ) 1)
    (hμ : μ ∈ nodalSpectralWindow i m T_star) :
    nodalMismatchG p i m T_star μ =
      (i : ℝ) * halfWaveScaledV p (halfWaveMomentInv p (Real.sqrt μ * T_star / (2 * i))) -
        ((m - i : ℕ) : ℝ) * halfWaveScaledV p
          (halfWaveMomentInv p (Real.sqrt μ * (1 - T_star) / (2 * (m - i : ℕ)))) := by
  have hne : T_star ≠ (i : ℝ) / (m : ℝ) := ne_div_of_mem_nodalSpectralWindow hi him hμ
  set y₁ := Real.sqrt μ * T_star / (2 * (i : ℝ))
  set y₂ := Real.sqrt μ * (1 - T_star) / (2 * ((m - i : ℕ) : ℝ))
  rw [nodalMismatchG_apply]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨-, hα, hβ⟩ := (mem_nodalSpectralWindow_iff_of_lt_div hp hi him hT.1 hlt).mp hμ
    simp only [ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
    rw [lowerNodalV_eq_halfWaveScaledV (Or.inl rfl) (mem_Ioi.mp hα).le,
      upperNodalV_eq_halfWaveScaledV (Or.inl rfl) hβ.1.le,
      lowerNodalTInv_apply, upperNodalTInv_apply]
    congr 3 <;> ring
  · obtain ⟨-, hα, hβ⟩ := (mem_nodalSpectralWindow_iff_of_div_lt hp hi him hgt hT.2).mp hμ
    simp only [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hgt.le)]
    rw [lowerNodalV_eq_halfWaveScaledV (Or.inr rfl) hα.1.le,
      upperNodalV_eq_halfWaveScaledV (Or.inr rfl) (mem_Ioi.mp hβ).le,
      lowerNodalTInv_apply, upperNodalTInv_apply]
    congr 3 <;> ring

end SpectralWindowAndMismatch

/-! ### 5. Domain-Authentic `[Nontrivial]` Positive and Negative Witnesses -/

section Witnesses

/-- Positive witness on the nontrivial space `Lp ℝ 2 (volume.restrict (Icc 0 1))`: the zero
potential `0` is an optimal nodal potential for `p = 2, i = 1, m = 2, T_* = 1 / 2, q₀ = 0`. -/
theorem isOptimalNodalPotential_two_one_two_half_zero :
    IsOptimalNodalPotential 2 1 2 (1 / 2) 0 0 := by
  refine isOptimalNodalPotential_self ?_
  simpa using slDirichletNode_zero_lp 2 le_rfl one_lt_two

/-- Negative witness on `Lp ℝ 2 (volume.restrict (Icc 0 1))`: the zero potential `0` is not an
optimal nodal potential for `p = 2, i = 1, m = 2, T_* = 1 / 4, q₀ = 0`. -/
theorem not_isOptimalNodalPotential_two_one_two_quarter_zero :
    ¬ IsOptimalNodalPotential 2 1 2 (1 / 4) 0 0 := by
  intro h
  have hnode := h.node_eq
  have hzero : slDirichletNode (0 : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) 0 1 1 2 = 1 / 2 := by
    simpa using slDirichletNode_zero_lp 2 le_rfl one_lt_two
  linarith

/-- Positive spectral witness on `Lp ℝ 2 (volume.restrict (Icc 0 1))`: `0` is an optimal spectral
potential for `p = 2, m = 1, λ_* = π², q₀ = 0`. -/
theorem isOptimalSpectralPotential_two_one_pi_sq_zero :
    IsOptimalSpectralPotential 2 1 (Real.pi ^ 2) 0 0 := by
  refine isOptimalSpectralPotential_self ?_
  rw [slDirichletEigenvalue_congr_ae (Lp.coeFn_zero ℝ 2 _), slDirichletEigenvalue_zero_unit_one]

/-- Negative spectral witness on `Lp ℝ 2 (volume.restrict (Icc 0 1))`: `0` is not an optimal
spectral potential for `p = 2, m = 1, λ_* = 0, q₀ = 0`. -/
theorem not_isOptimalSpectralPotential_two_one_zero_zero :
    ¬ IsOptimalSpectralPotential 2 1 0 0 0 := by
  intro h
  have hlam := h.eigenvalue_eq
  rw [slDirichletEigenvalue_congr_ae (Lp.coeFn_zero ℝ 2 _),
    slDirichletEigenvalue_zero_unit_one] at hlam
  exact pow_ne_zero 2 Real.pi_ne_zero hlam

end Witnesses

end Papers.«arxiv_2505_19129»
