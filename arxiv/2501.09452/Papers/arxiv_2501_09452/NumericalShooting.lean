/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Bayon, P. Fortuny Ayuso, P. J.
   Garcia-Nieto, J. A. Otero, P. M. Suarez, C. Tasis, "Mid-term bio-economic optimization of
   multi-species fisheries", arXiv:2501.09452, https://arxiv.org/abs/2501.09452v1, DOI:
   https://doi.org/10.1016/j.apm.2018.09.032. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ExactLineSearch
public import Papers.arxiv_2501_09452.EulerDiscretization

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Time Grid, Coordination Uniqueness, Shooting Method, and Carrying-Capacity Bounds

Formalizes Sections 3.3–3.4 and Section 4 (Tables I, III, IV) of L. Bayón, P. Fortuny Ayuso,
P. J. García-Nieto, J. A. Otero, P. M. Suárez, and C. Tasis, *Mid-term bio-economic optimization
of multi-species fisheries* (`arXiv:2501.09452`, *Applied Mathematical Modelling* 66 (2019),
548–561), under standard Lean axioms:

- **Uniform time-grid node count**: step `d = T / N` gives `timeGridNode 0 T N (N - 1) < T` and
  `timeGridNode 0 T N N = T`, requiring `N + 1` nodes `t₀, ..., t_N`.
- **Coordination uniqueness, boundary forcing, and coupled shooting monotonicity**:
  `marginalHarvestRevenue` (bridged to `speciesRevenue`), strict antitoneity on `[0, ∞)`,
  uniqueness of unconstrained roots, `Set.projIcc` clamping matching `\eqref{T1}`–`\eqref{T3}`,
  coupled Euler feedback rollout `eulerFeedbackRollout1D`, domain-restricted monotonicity of the
  state-coupled shooting map `φ(K)` under fixed stepwise multiplier/integral weights `(μ k, I₀ k)`
  (`shootingMap_mono_of_coordination`, `shootingMap_mono_of_coordinationKKT`), and concrete
  Table I–II Species 1 non-vacuity witnesses (`table1_species1_shootingMap_mono_witness`,
  `table1_species1_coordination_interior_mono_witness`).
- **Shooting method & `\label{eq:secant}` secant discrepancy**: `shootingResidual`,
  `repairedSecantStep`, `repairedSecantIter`, `literalSecantStep`, affine exactness via
  `Optimization.secantStep`, and an explicit fishery counterexample.
- **Biological carrying-capacity invariance (Section 4.2, Table IV)**:
  `stock_le_carryingCapacity_of_nonneg`, `isAdmissibleFisheryProcess_le_carryingCapacity`, and
  `table4_species1_le_carryingCapacity`.

## Main declarations

- `Papers.arxiv_2501_09452.timeGridNode_pred_lt`,
  `Papers.arxiv_2501_09452.card_gridNodesFinset_eq_succ`.
- `Papers.arxiv_2501_09452.marginalHarvestRevenue`,
  `Papers.arxiv_2501_09452.hasDerivAt_speciesRevenue_marginalHarvestRevenue`,
  `Papers.arxiv_2501_09452.strictAntiOn_marginalHarvestRevenue`,
  `Papers.arxiv_2501_09452.eq_of_coordinationEq_eq`,
  `Papers.arxiv_2501_09452.coordination_clamped_left_le`,
  `Papers.arxiv_2501_09452.coordination_clamped_right_ge`,
  `Papers.arxiv_2501_09452.coordination_clamped_interior_eq`,
  `Papers.arxiv_2501_09452.coordination_clamped_trichotomy`,
  `Papers.arxiv_2501_09452.coordination_antitone_of_eq`,
  `Papers.arxiv_2501_09452.antitoneOn_clamped_coordination`,
  `Papers.arxiv_2501_09452.eulerFeedbackRollout1D`,
  `Papers.arxiv_2501_09452.eulerFeedbackRollout1D_mono_on`,
  `Papers.arxiv_2501_09452.shootingMap_mono_of_coordination`,
  `Papers.arxiv_2501_09452.shootingMap_mono_of_coordinationKKT`,
  `Papers.arxiv_2501_09452.coordinationControl`,
  `Papers.arxiv_2501_09452.coordinationControl_eq_projIcc_of_root`,
  `Papers.arxiv_2501_09452.table1_species1_shootingMap_mono_witness`,
  `Papers.arxiv_2501_09452.table1_species1_coordination_interior_mono_witness`.
- `Papers.arxiv_2501_09452.shootingResidual`,
  `Papers.arxiv_2501_09452.repairedSecantStep`,
  `Papers.arxiv_2501_09452.repairedSecantIter`,
  `Papers.arxiv_2501_09452.literalSecantStep`,
  `Papers.arxiv_2501_09452.repairedSecantStep_root_right`,
  `Papers.arxiv_2501_09452.repairedSecantIter_eq_of_root_right`,
  `Papers.arxiv_2501_09452.repairedSecantStep_affine`,
  `Papers.arxiv_2501_09452.shootingResidual_repairedSecantStep_eq_zero_of_affine`,
  `Papers.arxiv_2501_09452.literalSecantStep_ne_repaired_fishery_witness`.
- `Papers.arxiv_2501_09452.speciesCoupling_nonneg_of_isPureCompetition`,
  `Papers.arxiv_2501_09452.stock_le_carryingCapacity_of_deriv_le`,
  `Papers.arxiv_2501_09452.stock_le_carryingCapacity_of_nonneg`,
  `Papers.arxiv_2501_09452.isAdmissibleFisheryProcess_le_carryingCapacity`,
  `Papers.arxiv_2501_09452.table4_species1_le_carryingCapacity`.

## Source correspondence

- `20180904-AMM-pesca.tex` (`arXiv:2501.09452`):
  - Section 3.3 (`\label{EQ-COOR-K}`, `\eqref{T2}`–`\eqref{T3}`): `timeGridNode_pred_lt`,
    `marginalHarvestRevenue`, `strictAntiOn_marginalHarvestRevenue`,
    `coordination_clamped_trichotomy`, `eulerFeedbackRollout1D`.
  - Section 3.4:
    `shootingResidual`, `repairedSecantStep`, `repairedSecantIter`, `literalSecantStep`.
  - Section 4 (Example 1 `x_{1T} = 500`, Table I, Table III, and Section 4.2 Table IV carrying
    capacity invariance): `shootingMap_mono_of_coordination`,
    `shootingMap_mono_of_coordinationKKT`, `table1_species1_shootingMap_mono_witness`,
    `literalSecantStep_ne_repaired_fishery_witness`,
    `table1_species1_marginalHarvestRevenue_strictAntiOn`,
    `stock_le_carryingCapacity_of_nonneg`, `table4_species1_le_carryingCapacity`.

## Formalization notes

- Section 3.3 (lines 1007–1010, 1039): states `N` nodes `t₀ < ... < t_{N-1}` with `t_{N-1} = T`
  alongside `d = T / N`, whereas `timeGridNode 0 T N (N - 1) < T` and `timeGridNode 0 T N N = T`
  (`N + 1` nodes `t₀, ..., t_N`); see `timeGridNode_pred_lt`.
- Section 3.4: writes `φ(K_j)` instead of `φ(K_j) - x_{iT}`, targeting
  `φ(K) = 0` rather than `φ(K) = x_{iT}`; see `literalSecantStep_ne_repaired_fishery_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2501_09452

open Dynamics MeasureTheory Set

/-! ### Uniform time-grid node count (Section 3.3) -/

section TimeGridNodeCount

/-- For `0 < T` and `0 < N`, `timeGridNode 0 T N (N - 1) < T` while `timeGridNode 0 T N N = T`:
step `d = T / N` reaches `T` at node `N`, requiring `N + 1` nodes `t₀, ..., t_N`. -/
theorem timeGridNode_pred_lt {T : ℝ} {N : ℕ} (hT : 0 < T) (hN : 0 < N) :
    timeGridNode 0 T N (N - 1) < T ∧ timeGridNode 0 T N N = T := by
  have hright : timeGridNode 0 T N N = T := timeGridNode_eq_right 0 T hN.ne'
  have hlt : timeGridNode 0 T N (N - 1) < timeGridNode 0 T N N :=
    strictMono_timeGridNode hT hN (Nat.sub_lt hN zero_lt_one)
  exact ⟨hlt.trans_eq hright, hright⟩

/-- For `0 < T` and `0 < N`, `gridNodesFinset 0 T N` has cardinality `N + 1`. -/
theorem card_gridNodesFinset_eq_succ {T : ℝ} {N : ℕ} (hT : 0 < T) (hN : 0 < N) :
    (gridNodesFinset 0 T N).card = N + 1 := by
  rw [gridNodesFinset_def,
    Finset.card_image_of_injective _ (strictMono_timeGridNode hT hN).injective,
    Finset.card_range]

end TimeGridNodeCount

/-! ### Coordination equation uniqueness, boundary forcing, and shooting monotonicity -/

section CoordinationEquation

/-- Marginal instantaneous harvest revenue `∂π/∂h(x, h) = p₀ - 2 * p₁ * h - c * α * h ^ (α - 1) / x`
associated with `Dynamics.speciesRevenue`. -/
noncomputable def marginalHarvestRevenue (p₀ p₁ c α x h : ℝ) : ℝ :=
  p₀ - 2 * p₁ * h - c * α * h ^ (α - 1) / x

lemma marginalHarvestRevenue_def (p₀ p₁ c α x : ℝ) : marginalHarvestRevenue p₀ p₁ c α x =
    fun h ↦ p₀ - 2 * p₁ * h - c * α * h ^ (α - 1) / x := rfl

@[simp, grind =] lemma marginalHarvestRevenue_apply (p₀ p₁ c α x h : ℝ) :
    marginalHarvestRevenue p₀ p₁ c α x h = p₀ - 2 * p₁ * h - c * α * h ^ (α - 1) / x := rfl

/-- `marginalHarvestRevenue p₀ p₁ c α x h` equals the partial derivative of `speciesRevenue` with
respect to harvest `h` (`h ≠ 0 ∨ 1 ≤ α`). -/
theorem hasDerivAt_speciesRevenue_marginalHarvestRevenue (p₀ p₁ c α x h : ℝ)
    (hh : h ≠ 0 ∨ 1 ≤ α) :
    HasDerivAt (fun v ↦ speciesRevenue p₀ p₁ c α x v) (marginalHarvestRevenue p₀ p₁ c α x h) h :=
  hasDerivAt_speciesRevenue_harvest p₀ p₁ c α x h hh

/-- For `0 < p₁`, `0 ≤ c`, `1 ≤ α`, and `0 < x`, `marginalHarvestRevenue p₀ p₁ c α x` is
strictly antitone on `[0, ∞)`. -/
theorem strictAntiOn_marginalHarvestRevenue (p₀ : ℝ) {p₁ c α x : ℝ}
    (hp₁ : 0 < p₁) (hc : 0 ≤ c) (hα : 1 ≤ α) (hx : 0 < x) :
    StrictAntiOn (marginalHarvestRevenue p₀ p₁ c α x) (Ici (0 : ℝ)) := by
  intro h₁ hh₁ h₂ _ hlt
  simp only [marginalHarvestRevenue_apply]
  have hpow := Real.rpow_le_rpow hh₁ hlt.le (sub_nonneg.mpr hα)
  have hcoeff : 0 ≤ c * α / x := div_nonneg (mul_nonneg hc (by linarith)) hx.le
  have hterm : c * α * h₁ ^ (α - 1) / x ≤ c * α * h₂ ^ (α - 1) / x := by
    calc c * α * h₁ ^ (α - 1) / x = (c * α / x) * h₁ ^ (α - 1) := by ring
      _ ≤ (c * α / x) * h₂ ^ (α - 1) := mul_le_mul_of_nonneg_left hpow hcoeff
      _ = c * α * h₂ ^ (α - 1) / x := by ring
  nlinarith

/-- Uniqueness of the unconstrained harvest rate `h ∈ [0, ∞)` solving the coordination equation
`marginalHarvestRevenue p₀ p₁ c α x h * μ + I₀ = K` (`0 < p₁`, `0 ≤ c`, `1 ≤ α`, `0 < x`,
`0 < μ`). -/
theorem eq_of_coordinationEq_eq {p₀ p₁ c α x μ I₀ K h₁ h₂ : ℝ}
    (hp₁ : 0 < p₁) (hc : 0 ≤ c) (hα : 1 ≤ α) (hx : 0 < x) (hμ : 0 < μ)
    (hh₁ : 0 ≤ h₁) (hh₂ : 0 ≤ h₂)
    (heq₁ : marginalHarvestRevenue p₀ p₁ c α x h₁ * μ + I₀ = K)
    (heq₂ : marginalHarvestRevenue p₀ p₁ c α x h₂ * μ + I₀ = K) : h₁ = h₂ :=
  (strictAntiOn_marginalHarvestRevenue p₀ hp₁ hc hα hx).injOn hh₁ hh₂ (by nlinarith)

/-- Lower-boundary clamping of an unconstrained coordination root `u_free ≤ hMin`: clamping via
`Set.projIcc hMin hMax hMinMax u_free` gives `hMin` and satisfies condition `\eqref{T2}`
(`marginalHarvestRevenue ... hMin * μ + I₀ ≤ K`). -/
theorem coordination_clamped_left_le {p₀ p₁ c α x μ I₀ K hMin hMax u_free : ℝ}
    (hp₁ : 0 < p₁) (hc : 0 ≤ c) (hα : 1 ≤ α) (hx : 0 < x) (hμ : 0 < μ)
    (hMinMax : hMin ≤ hMax) (hu_free : 0 ≤ u_free)
    (heq : marginalHarvestRevenue p₀ p₁ c α x u_free * μ + I₀ = K) (hle : u_free ≤ hMin) :
    (Set.projIcc hMin hMax hMinMax u_free : ℝ) = hMin ∧
      marginalHarvestRevenue p₀ p₁ c α x (Set.projIcc hMin hMax hMinMax u_free) * μ + I₀ ≤ K := by
  have hcoe : (Set.projIcc hMin hMax hMinMax u_free : ℝ) = hMin :=
    Set.projIcc_of_le_left hMinMax hle ▸ rfl
  refine ⟨hcoe, ?_⟩; rw [hcoe, ← heq]
  nlinarith [(strictAntiOn_marginalHarvestRevenue p₀ hp₁ hc hα hx).antitoneOn
    hu_free (hu_free.trans hle) hle]

/-- Upper-boundary clamping of an unconstrained coordination root `hMax ≤ u_free`: clamping via
`Set.projIcc hMin hMax hMinMax u_free` gives `hMax` and satisfies condition `\eqref{T3}`
(`K ≤ marginalHarvestRevenue ... hMax * μ + I₀`). -/
theorem coordination_clamped_right_ge {p₀ p₁ c α x μ I₀ K hMin hMax u_free : ℝ}
    (hp₁ : 0 < p₁) (hc : 0 ≤ c) (hα : 1 ≤ α) (hx : 0 < x) (hμ : 0 < μ)
    (hhMin : 0 ≤ hMin) (hMinMax : hMin ≤ hMax)
    (heq : marginalHarvestRevenue p₀ p₁ c α x u_free * μ + I₀ = K) (hge : hMax ≤ u_free) :
    (Set.projIcc hMin hMax hMinMax u_free : ℝ) = hMax ∧
      K ≤ marginalHarvestRevenue p₀ p₁ c α x (Set.projIcc hMin hMax hMinMax u_free) * μ + I₀ := by
  have hcoe : (Set.projIcc hMin hMax hMinMax u_free : ℝ) = hMax :=
    Set.projIcc_of_right_le hMinMax hge ▸ rfl
  refine ⟨hcoe, ?_⟩; rw [hcoe, ← heq]
  nlinarith [(strictAntiOn_marginalHarvestRevenue p₀ hp₁ hc hα hx).antitoneOn
    (hhMin.trans hMinMax) ((hhMin.trans hMinMax).trans hge) hge]

/-- Interior preservation of an unconstrained coordination root `u_free ∈ [hMin, hMax]`: clamping
via `Set.projIcc` returns `u_free` and preserves `marginalHarvestRevenue ... * μ + I₀ = K`. -/
theorem coordination_clamped_interior_eq {p₀ p₁ c α x μ I₀ K hMin hMax u_free : ℝ}
    (hMinMax : hMin ≤ hMax) (heq : marginalHarvestRevenue p₀ p₁ c α x u_free * μ + I₀ = K)
    (hmem : u_free ∈ Icc hMin hMax) :
    (Set.projIcc hMin hMax hMinMax u_free : ℝ) = u_free ∧
      marginalHarvestRevenue p₀ p₁ c α x (Set.projIcc hMin hMax hMinMax u_free) * μ + I₀ = K :=
  have hcoe : (Set.projIcc hMin hMax hMinMax u_free : ℝ) = u_free :=
    Set.projIcc_of_mem hMinMax hmem ▸ rfl
  ⟨hcoe, by rw [hcoe, heq]⟩

/-- Full three-case optimality trichotomy (`\eqref{T1}`–`\eqref{T3}`) for the clamped control
`u_c := Set.projIcc hMin hMax hMinMax u_free` when `0 ≤ hMin < hMax` and `0 ≤ u_free`. -/
theorem coordination_clamped_trichotomy {p₀ p₁ c α x μ I₀ K hMin hMax u_free : ℝ}
    (hp₁ : 0 < p₁) (hc : 0 ≤ c) (hα : 1 ≤ α) (hx : 0 < x) (hμ : 0 < μ)
    (hhMin : 0 ≤ hMin) (hMinMax : hMin < hMax) (hu_free : 0 ≤ u_free)
    (heq : marginalHarvestRevenue p₀ p₁ c α x u_free * μ + I₀ = K) :
    let u_c : ℝ := Set.projIcc hMin hMax hMinMax.le u_free
    u_c ∈ Icc hMin hMax ∧
      ((hMin < u_c ∧ u_c < hMax) → marginalHarvestRevenue p₀ p₁ c α x u_c * μ + I₀ = K) ∧
      (u_c = hMin → marginalHarvestRevenue p₀ p₁ c α x u_c * μ + I₀ ≤ K) ∧
      (u_c = hMax → K ≤ marginalHarvestRevenue p₀ p₁ c α x u_c * μ + I₀) := by
  intro u_c
  refine ⟨(Set.projIcc hMin hMax hMinMax.le u_free).2, ?_,
    fun h ↦ (coordination_clamped_left_le hp₁ hc hα hx hμ hMinMax.le hu_free heq
      ((Set.projIcc_eq_left hMinMax).mp (Subtype.ext h))).2,
    fun h ↦ (coordination_clamped_right_ge hp₁ hc hα hx hμ hhMin hMinMax.le heq
      ((Set.projIcc_eq_right hMinMax).mp (Subtype.ext h))).2⟩
  rintro ⟨hlo, hhi⟩
  have hcoe : max hMin (min hMax u_free) = u_c :=
    (Set.coe_projIcc hMin hMax hMinMax.le u_free).symm
  rw [← hcoe] at hlo hhi
  have h1 : hMin < min hMax u_free := by
    by_contra hle; push Not at hle; rw [max_eq_left hle] at hlo; exact lt_irrefl _ hlo
  have h2 : min hMax u_free < hMax := (le_max_right hMin _).trans_lt hhi
  have h3 : u_free < hMax := by
    by_contra hle; push Not at hle; rw [min_eq_left hle] at h2; exact lt_irrefl _ h2
  exact (coordination_clamped_interior_eq hMinMax.le heq
    ⟨(h1.trans_le (min_le_right _ _)).le, h3.le⟩).2

/-- Unconstrained coordination roots are antitone in `K`: if `K₁ ≤ K₂`, then `u₂ ≤ u₁`. -/
theorem coordination_antitone_of_eq {p₀ p₁ c α x μ I₀ K₁ K₂ u₁ u₂ : ℝ}
    (hp₁ : 0 < p₁) (hc : 0 ≤ c) (hα : 1 ≤ α) (hx : 0 < x) (hμ : 0 < μ)
    (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂) (hK : K₁ ≤ K₂)
    (heq₁ : marginalHarvestRevenue p₀ p₁ c α x u₁ * μ + I₀ = K₁)
    (heq₂ : marginalHarvestRevenue p₀ p₁ c α x u₂ * μ + I₀ = K₂) : u₂ ≤ u₁ := by
  have hm : marginalHarvestRevenue p₀ p₁ c α x u₁ ≤ marginalHarvestRevenue p₀ p₁ c α x u₂ := by
    nlinarith
  exact ((strictAntiOn_marginalHarvestRevenue p₀ hp₁ hc hα hx).le_iff_ge hu₁ hu₂).mp hm

/-- Both unconstrained coordination solutions `u_free` and their `Set.projIcc`-clamped controls
are antitone in `K` on any set `S_K` where `u_free K ∈ [0, ∞)` solves the coordination equation.
-/
theorem antitoneOn_clamped_coordination {p₀ p₁ c α x μ I₀ hMin hMax : ℝ}
    {S_K : Set ℝ} {u_free : ℝ → ℝ}
    (hp₁ : 0 < p₁) (hc : 0 ≤ c) (hα : 1 ≤ α) (hx : 0 < x) (hμ : 0 < μ)
    (hMinMax : hMin ≤ hMax)
    (h_sol : ∀ K ∈ S_K, 0 ≤ u_free K ∧
      marginalHarvestRevenue p₀ p₁ c α x (u_free K) * μ + I₀ = K) :
    AntitoneOn u_free S_K ∧
      AntitoneOn (fun K ↦ (Set.projIcc hMin hMax hMinMax (u_free K) : ℝ)) S_K := by
  have hanti : AntitoneOn u_free S_K := fun K₁ hK₁ K₂ hK₂ hle ↦
    coordination_antitone_of_eq hp₁ hc hα hx hμ (h_sol K₁ hK₁).1 (h_sol K₂ hK₂).1 hle
      (h_sol K₁ hK₁).2 (h_sol K₂ hK₂).2
  exact ⟨hanti, fun K₁ hK₁ K₂ hK₂ hle ↦ Set.monotone_projIcc hMinMax (hanti hK₁ hK₂ hle)⟩

/-- State-coupled Forward Euler rollout on `[0, T]` with `N` uniform steps from `z 0 = x₀`
driven by a state-feedback control law `u_fb : ℕ → ℝ → ℝ`:
`z (k + 1) = z k + timeGridStep 0 T N * (drift (timeGridNode 0 T N k) (z k) - u_fb k (z k))`. -/
noncomputable def eulerFeedbackRollout1D (drift : ℝ → ℝ → ℝ) (T x₀ : ℝ) (N : ℕ)
    (u_fb : ℕ → ℝ → ℝ) : ℕ → ℝ
  | 0 => x₀
  | k + 1 =>
    let z_k := eulerFeedbackRollout1D drift T x₀ N u_fb k
    z_k + timeGridStep 0 T N * (drift (timeGridNode 0 T N k) z_k - u_fb k z_k)

lemma eulerFeedbackRollout1D_def (drift : ℝ → ℝ → ℝ) (T x₀ : ℝ) (N : ℕ)
    (u_fb : ℕ → ℝ → ℝ) :
    eulerFeedbackRollout1D drift T x₀ N u_fb = fun k ↦
      Nat.rec x₀ (fun j acc ↦
        acc + timeGridStep 0 T N * (drift (timeGridNode 0 T N j) acc - u_fb j acc)) k := by
  ext k; induction k <;> simp [eulerFeedbackRollout1D, *]

@[simp, grind =] lemma eulerFeedbackRollout1D_zero (drift : ℝ → ℝ → ℝ) (T x₀ : ℝ) (N : ℕ)
    (u_fb : ℕ → ℝ → ℝ) : eulerFeedbackRollout1D drift T x₀ N u_fb 0 = x₀ := rfl

@[simp, grind =] lemma eulerFeedbackRollout1D_succ (drift : ℝ → ℝ → ℝ) (T x₀ : ℝ) (N : ℕ)
    (u_fb : ℕ → ℝ → ℝ) (k : ℕ) :
    eulerFeedbackRollout1D drift T x₀ N u_fb (k + 1) =
      eulerFeedbackRollout1D drift T x₀ N u_fb k +
        timeGridStep 0 T N * (drift (timeGridNode 0 T N k)
          (eulerFeedbackRollout1D drift T x₀ N u_fb k) -
          u_fb k (eulerFeedbackRollout1D drift T x₀ N u_fb k)) :=
  rfl

/-- Bridge expressing `eulerFeedbackRollout1D` as `eulerStateRollout1D` driven by the
trajectory-coupled open-loop control `k ↦ u_fb k (z k)`. -/
theorem eulerFeedbackRollout1D_eq_eulerStateRollout1D (drift : ℝ → ℝ → ℝ) (T x₀ : ℝ) (N : ℕ)
    (u_fb : ℕ → ℝ → ℝ) :
    let z := eulerFeedbackRollout1D drift T x₀ N u_fb
    z = eulerStateRollout1D (fun t y v ↦ drift t y - v) T x₀ N (fun k ↦ u_fb k (z k)) := by
  ext k; induction k <;> simp [*]

/-- Domain-restricted comparison theorem for state-coupled Euler rollouts: on `S : Set ℝ`, if
both rollouts stay in `S`, `drift` has lower slope `L_x k` on `S`, `u_fb₁ k` has upper slope
`L_u k` on `S`, `0 ≤ 1 + timeGridStep 0 T N * (L_x k - L_u k)`, and `u_fb₂ k y ≤ u_fb₁ k y`
for `y ∈ S`, then `z₁ k ≤ z₂ k` for all `k ≤ N`. -/
theorem eulerFeedbackRollout1D_mono_on
    {drift : ℝ → ℝ → ℝ} {S : Set ℝ} {T x₁₀ x₂₀ : ℝ} {L_x L_u : ℕ → ℝ} {N : ℕ}
    {u_fb₁ u_fb₂ : ℕ → ℝ → ℝ} (hx : x₁₀ ≤ x₂₀) (hT : 0 ≤ T)
    (hz₁ : ∀ k < N, eulerFeedbackRollout1D drift T x₁₀ N u_fb₁ k ∈ S)
    (hz₂ : ∀ k < N, eulerFeedbackRollout1D drift T x₂₀ N u_fb₂ k ∈ S)
    (h_slope : ∀ k < N, ∀ y₁ ∈ S, ∀ y₂ ∈ S, y₁ ≤ y₂ →
      L_x k * (y₂ - y₁) ≤ drift (timeGridNode 0 T N k) y₂ - drift (timeGridNode 0 T N k) y₁)
    (h_u_lip : ∀ k < N, ∀ y₁ ∈ S, ∀ y₂ ∈ S, y₁ ≤ y₂ →
      u_fb₁ k y₂ - u_fb₁ k y₁ ≤ L_u k * (y₂ - y₁))
    (h_stab : ∀ k < N, 0 ≤ 1 + timeGridStep 0 T N * (L_x k - L_u k))
    (hu : ∀ k < N, ∀ y ∈ S, u_fb₂ k y ≤ u_fb₁ k y) :
    ∀ k ≤ N, eulerFeedbackRollout1D drift T x₁₀ N u_fb₁ k ≤
      eulerFeedbackRollout1D drift T x₂₀ N u_fb₂ k := by
  have hh : 0 ≤ timeGridStep 0 T N := timeGridStep_nonneg hT N
  intro k hk
  induction k with
  | zero => simpa only [eulerFeedbackRollout1D_zero] using hx
  | succ m ih =>
    have hm : m < N := Nat.lt_of_succ_le hk
    have ih_m := ih hm.le
    have hdrift_mul := mul_le_mul_of_nonneg_left
      (h_slope m hm _ (hz₁ m hm) _ (hz₂ m hm) ih_m) hh
    have hulip_mul := mul_le_mul_of_nonneg_left
      (h_u_lip m hm _ (hz₁ m hm) _ (hz₂ m hm) ih_m) hh
    have hstab_m := mul_nonneg (h_stab m hm) (sub_nonneg.mpr ih_m)
    have hu_mul := mul_le_mul_of_nonneg_left (sub_nonneg.mpr (hu m hm _ (hz₂ m hm))) hh
    simp only [eulerFeedbackRollout1D_succ]; linarith

private lemma coordinationKKT_state_upper_slope {p₀ p₁ c α μ I₀ hMin hMax K c_lo x₁ x₂ u₁ u₂ : ℝ}
    (hp₁ : 0 < p₁) (hc : 0 ≤ c) (hα : 1 ≤ α) (hμ : 0 < μ)
    (hhMin : 0 ≤ hMin) (hc_lo : 0 < c_lo) (hx₁_lo : c_lo ≤ x₁) (hx : x₁ ≤ x₂)
    (hu₁ : u₁ ∈ Icc hMin hMax) (hu₂ : u₂ ∈ Icc hMin hMax)
    (h₁ : u₁ < hMax → marginalHarvestRevenue p₀ p₁ c α x₁ u₁ * μ + I₀ ≤ K)
    (h₂ : hMin < u₂ → K ≤ marginalHarvestRevenue p₀ p₁ c α x₂ u₂ * μ + I₀) :
    u₂ - u₁ ≤ (c * α * hMax ^ (α - 1) / (2 * p₁ * c_lo ^ 2)) * (x₂ - x₁) := by
  have hx₁ : 0 < x₁ := hc_lo.trans_le hx₁_lo
  have hx₂ : 0 < x₂ := hx₁.trans_le hx
  have hcoeff_nn : 0 ≤ c * α * hMax ^ (α - 1) / (2 * p₁ * c_lo ^ 2) := by
    have hhMax : 0 ≤ hMax := hhMin.trans (hu₁.1.trans hu₁.2)
    exact div_nonneg (mul_nonneg (mul_nonneg hc (by linarith)) (Real.rpow_nonneg hhMax _))
      (mul_nonneg (by linarith) (sq_nonneg c_lo))
  rcases le_or_gt u₂ u₁ with hle | hlt
  · exact (sub_nonpos.mpr hle).trans (mul_nonneg hcoeff_nn (sub_nonneg.mpr hx))
  · have hmhr : marginalHarvestRevenue p₀ p₁ c α x₁ u₁ ≤
        marginalHarvestRevenue p₀ p₁ c α x₂ u₂ := by
      have h1' := h₁ (lt_of_lt_of_le hlt hu₂.2)
      have h2' := h₂ (lt_of_le_of_lt hu₁.1 hlt)
      nlinarith
    simp only [marginalHarvestRevenue_apply] at hmhr
    have hpow_le : u₁ ^ (α - 1) ≤ u₂ ^ (α - 1) :=
      Real.rpow_le_rpow (hhMin.trans hu₁.1) hlt.le (sub_nonneg.mpr hα)
    have hpow_max : u₁ ^ (α - 1) ≤ hMax ^ (α - 1) :=
      Real.rpow_le_rpow (hhMin.trans hu₁.1) hu₁.2 (sub_nonneg.mpr hα)
    have hterm_pow : 0 ≤ c * α * (u₂ ^ (α - 1) - u₁ ^ (α - 1)) / x₂ :=
      div_nonneg (mul_nonneg (mul_nonneg hc (by linarith)) (sub_nonneg.mpr hpow_le)) hx₂.le
    have h_inv_eq : 1 / x₁ - 1 / x₂ = (x₂ - x₁) / (x₁ * x₂) := by
      field_simp [hx₁.ne', hx₂.ne']
    have hinv_diff : 1 / x₁ - 1 / x₂ ≤ (x₂ - x₁) / c_lo ^ 2 := by
      rw [h_inv_eq]
      exact div_le_div_of_nonneg_left (sub_nonneg.mpr hx) (sq_pos_of_pos hc_lo) (by nlinarith)
    have h_step : 2 * p₁ * (u₂ - u₁) ≤ c * α * u₁ ^ (α - 1) * (1 / x₁ - 1 / x₂) := by
      have h_id : c * α * u₁ ^ (α - 1) / x₁ - c * α * u₂ ^ (α - 1) / x₂ =
          c * α * u₁ ^ (α - 1) * (1 / x₁ - 1 / x₂) -
            c * α * (u₂ ^ (α - 1) - u₁ ^ (α - 1)) / x₂ := by
        field_simp [hx₁.ne', hx₂.ne']; ring
      linarith
    have h_upper : c * α * u₁ ^ (α - 1) * (1 / x₁ - 1 / x₂) ≤
        c * α * hMax ^ (α - 1) * ((x₂ - x₁) / c_lo ^ 2) := by
      have h_ca : 0 ≤ c * α := mul_nonneg hc (by linarith)
      have h_inv_nn : 0 ≤ 1 / x₁ - 1 / x₂ := by
        rw [h_inv_eq]; exact div_nonneg (sub_nonneg.mpr hx) (mul_pos hx₁ hx₂).le
      exact mul_le_mul (mul_le_mul_of_nonneg_left hpow_max h_ca) hinv_diff h_inv_nn
        (mul_nonneg h_ca (Real.rpow_nonneg (hhMin.trans (hu₁.1.trans hu₁.2)) _))
    have h_comb : 2 * p₁ * (u₂ - u₁) ≤ (c * α * hMax ^ (α - 1) / c_lo ^ 2) * (x₂ - x₁) := by
      linarith [(show c * α * hMax ^ (α - 1) * ((x₂ - x₁) / c_lo ^ 2) =
        (c * α * hMax ^ (α - 1) / c_lo ^ 2) * (x₂ - x₁) by ring)]
    calc
      u₂ - u₁ = (2 * p₁ * (u₂ - u₁)) / (2 * p₁) := by field_simp [hp₁.ne']
      _ ≤ ((c * α * hMax ^ (α - 1) / c_lo ^ 2) * (x₂ - x₁)) / (2 * p₁) :=
          div_le_div_of_nonneg_right h_comb (by linarith)
      _ = (c * α * hMax ^ (α - 1) / (2 * p₁ * c_lo ^ 2)) * (x₂ - x₁) := by ring

/-- **Domain-restricted monotonicity of the state-coupled Euler shooting map `φ(K)`** (matching
Step 3 `\label{EQ-COOR-K}` & Table III): at each node `k < N`, the clamped coordination control
`u_clamped K k y` is evaluated at the coupled Euler rollout stock `z K k ∈ S` (with fixed
per-step weights `μ k, I₀ k`). On any bounded stock set `S ⊆ [c_lo, ∞)` (`c_lo > 0`) containing
all rollouts `z K k`, lower-slope monotonicity of `drift` on `S` together with the coupled
CFL/step-size stability bound `0 ≤ 1 + h * (L_x - c k * α k * hMax k ^ (α k - 1) /
(2 * p₁ k * c_lo ^ 2))` ensures `MonotoneOn φ S_K`. -/
theorem shootingMap_mono_of_coordination
    {drift : ℝ → ℝ → ℝ} {S : Set ℝ} {T x₀ c_lo L_x : ℝ} {N : ℕ}
    {p₀ p₁ c α μ I₀ hMin hMax : ℕ → ℝ} (hMinMax : ∀ k, hMin k ≤ hMax k)
    {S_K : Set ℝ} {u_free : ℝ → ℕ → ℝ → ℝ} (hT : 0 ≤ T) (hc_lo : 0 < c_lo)
    (hS_lo : ∀ y ∈ S, c_lo ≤ y)
    (hz_mem : ∀ K ∈ S_K, ∀ k < N,
      eulerFeedbackRollout1D drift T x₀ N
        (fun k y ↦ (Set.projIcc (hMin k) (hMax k) (hMinMax k) (u_free K k y) : ℝ)) k ∈ S)
    (h_slope : ∀ k < N, ∀ y₁ ∈ S, ∀ y₂ ∈ S, y₁ ≤ y₂ →
      L_x * (y₂ - y₁) ≤ drift (timeGridNode 0 T N k) y₂ - drift (timeGridNode 0 T N k) y₁)
    (h_param : ∀ k < N, 0 ≤ hMin k ∧ 0 < p₁ k ∧ 0 ≤ c k ∧ 1 ≤ α k ∧ 0 < μ k)
    (h_stab : ∀ k < N,
      0 ≤ 1 + timeGridStep 0 T N *
        (L_x - c k * α k * (hMax k) ^ (α k - 1) / (2 * p₁ k * c_lo ^ 2)))
    (h_sol : ∀ K ∈ S_K, ∀ k < N, ∀ y ∈ S, 0 ≤ u_free K k y ∧
      marginalHarvestRevenue (p₀ k) (p₁ k) (c k) (α k) y (u_free K k y) * μ k + I₀ k = K) :
    let u_clamped : ℝ → ℕ → ℝ → ℝ :=
      fun K k y ↦ (Set.projIcc (hMin k) (hMax k) (hMinMax k) (u_free K k y) : ℝ)
    let φ : ℝ → ℝ := fun K ↦ eulerFeedbackRollout1D drift T x₀ N (u_clamped K) N
    MonotoneOn φ S_K := by
  intro u_clamped φ K₁ hK₁ K₂ hK₂ hK
  refine eulerFeedbackRollout1D_mono_on (S := S) (L_x := fun _ ↦ L_x)
    (L_u := fun k ↦ c k * α k * (hMax k) ^ (α k - 1) / (2 * p₁ k * c_lo ^ 2))
    le_rfl hT (hz_mem K₁ hK₁) (hz_mem K₂ hK₂) h_slope (fun k hk y₁ hy₁ y₂ hy₂ hy ↦ ?_)
    h_stab (fun k hk y hy ↦ ?_) N le_rfl
  · obtain ⟨hhMin, hp₁, hc, hα, hμ⟩ := h_param k hk
    have hy₁_pos : 0 < y₁ := hc_lo.trans_le (hS_lo y₁ hy₁)
    have hy₂_pos : 0 < y₂ := hc_lo.trans_le (hS_lo y₂ hy₂)
    have h1_lt : u_clamped K₁ k y₁ < hMax k →
        marginalHarvestRevenue (p₀ k) (p₁ k) (c k) (α k) y₁ (u_clamped K₁ k y₁) * μ k +
          I₀ k ≤ K₁ := fun hlt ↦ by
      have hfree_lt : u_free K₁ k y₁ < hMax k := by
        by_contra hge; push Not at hge
        have h_eq : u_clamped K₁ k y₁ = hMax k :=
          congrArg Subtype.val (Set.projIcc_of_right_le (hMinMax k) hge)
        linarith
      have hle_c : u_free K₁ k y₁ ≤ u_clamped K₁ k y₁ := by
        dsimp only [u_clamped]
        rw [Set.coe_projIcc, min_eq_right hfree_lt.le]; exact le_max_right _ _
      have hanti := (strictAntiOn_marginalHarvestRevenue (p₀ k) hp₁ hc hα hy₁_pos).antitoneOn
        (h_sol K₁ hK₁ k hk y₁ hy₁).1 ((h_sol K₁ hK₁ k hk y₁ hy₁).1.trans hle_c) hle_c
      nlinarith [(h_sol K₁ hK₁ k hk y₁ hy₁).2]
    have h2_gt : hMin k < u_clamped K₁ k y₂ →
        K₁ ≤ marginalHarvestRevenue (p₀ k) (p₁ k) (c k) (α k) y₂ (u_clamped K₁ k y₂) * μ k +
          I₀ k := fun hgt ↦ by
      have hfree_gt : hMin k < u_free K₁ k y₂ := by
        by_contra hle; push Not at hle
        have h_eq : u_clamped K₁ k y₂ = hMin k :=
          congrArg Subtype.val (Set.projIcc_of_le_left (hMinMax k) hle)
        linarith
      have h_ge_c : u_clamped K₁ k y₂ ≤ u_free K₁ k y₂ := by
        dsimp only [u_clamped]
        rw [Set.coe_projIcc]
        exact max_le hfree_gt.le (min_le_right _ _)
      have hmem_c : u_clamped K₁ k y₂ ∈ Icc (hMin k) (hMax k) :=
        (Set.projIcc (hMin k) (hMax k) (hMinMax k) (u_free K₁ k y₂)).2
      have hanti := (strictAntiOn_marginalHarvestRevenue (p₀ k) hp₁ hc hα hy₂_pos).antitoneOn
        (hhMin.trans hmem_c.1) (hhMin.trans (hmem_c.1.trans h_ge_c)) h_ge_c
      nlinarith [(h_sol K₁ hK₁ k hk y₂ hy₂).2]
    exact coordinationKKT_state_upper_slope hp₁ hc hα hμ hhMin hc_lo (hS_lo y₁ hy₁) hy
      (Set.projIcc (hMin k) (hMax k) (hMinMax k) (u_free K₁ k y₁)).2
      (Set.projIcc (hMin k) (hMax k) (hMinMax k) (u_free K₁ k y₂)).2 h1_lt h2_gt
  · obtain ⟨_, hp₁, hc, hα, hμ⟩ := h_param k hk
    have hy_pos : 0 < y := hc_lo.trans_le (hS_lo y hy)
    exact (antitoneOn_clamped_coordination hp₁ hc hα hy_pos hμ (hMinMax k)
      (fun K hKS ↦ h_sol K hKS k hk y hy)).2 hK₁ hK₂ hK

/-- **Domain-restricted variational KKT monotonicity of the state-coupled Euler shooting map
`φ(K)`** across all `K : ℝ`: when a state-feedback control law `u_ctrl : ℝ → ℕ → ℝ → ℝ`
satisfies conditions `(43)`–`(45)` (`\eqref{T1}`–`\eqref{T3}`) on `[hMin, hMax]` at every stock
`y ∈ S ⊆ [c_lo, ∞)` (`c_lo > 0`, fixed per-step weights `μ k, I₀ k`), the coupled Euler
rollouts remain in `S`, `drift` has lower slope `L_x` on `S`, and the coupled stability bound
`0 ≤ 1 + h * (L_x - c k * α k * hMax k ^ (α k - 1) / (2 * p₁ k * c_lo ^ 2))` holds, the
shooting function `φ(K) = eulerFeedbackRollout1D drift T x₀ N (u_ctrl K) N` is globally monotone
in `K`. -/
theorem shootingMap_mono_of_coordinationKKT
    {drift : ℝ → ℝ → ℝ} {S : Set ℝ} {T x₀ c_lo L_x : ℝ} {N : ℕ}
    {p₀ p₁ c α μ I₀ hMin hMax : ℕ → ℝ} {u_ctrl : ℝ → ℕ → ℝ → ℝ} (hT : 0 ≤ T) (hc_lo : 0 < c_lo)
    (hS_lo : ∀ y ∈ S, c_lo ≤ y)
    (hz_mem : ∀ K : ℝ, ∀ k < N, eulerFeedbackRollout1D drift T x₀ N (u_ctrl K) k ∈ S)
    (h_slope : ∀ k < N, ∀ y₁ ∈ S, ∀ y₂ ∈ S, y₁ ≤ y₂ →
      L_x * (y₂ - y₁) ≤ drift (timeGridNode 0 T N k) y₂ - drift (timeGridNode 0 T N k) y₁)
    (h_param : ∀ k < N, 0 ≤ hMin k ∧ hMin k ≤ hMax k ∧
      0 < p₁ k ∧ 0 ≤ c k ∧ 1 ≤ α k ∧ 0 < μ k)
    (h_stab : ∀ k < N,
      0 ≤ 1 + timeGridStep 0 T N *
        (L_x - c k * α k * (hMax k) ^ (α k - 1) / (2 * p₁ k * c_lo ^ 2)))
    (h_kkt : ∀ K : ℝ, ∀ k < N, ∀ y ∈ S, u_ctrl K k y ∈ Icc (hMin k) (hMax k) ∧
      (u_ctrl K k y < hMax k →
        marginalHarvestRevenue (p₀ k) (p₁ k) (c k) (α k) y (u_ctrl K k y) * μ k +
          I₀ k ≤ K) ∧
      (hMin k < u_ctrl K k y →
        K ≤ marginalHarvestRevenue (p₀ k) (p₁ k) (c k) (α k) y (u_ctrl K k y) * μ k +
          I₀ k)) :
    let φ : ℝ → ℝ := fun K ↦ eulerFeedbackRollout1D drift T x₀ N (u_ctrl K) N
    Monotone φ := by
  intro φ K₁ K₂ hK
  refine eulerFeedbackRollout1D_mono_on (S := S) (L_x := fun _ ↦ L_x)
    (L_u := fun k ↦ c k * α k * (hMax k) ^ (α k - 1) / (2 * p₁ k * c_lo ^ 2))
    le_rfl hT (hz_mem K₁) (hz_mem K₂) h_slope (fun k hk y₁ hy₁ y₂ hy₂ hy ↦ ?_)
    h_stab (fun k hk y hy ↦ ?_) N le_rfl
  · obtain ⟨hhMin, _, hp₁, hc, hα, hμ⟩ := h_param k hk
    obtain ⟨hmem₁, hle₁, _⟩ := h_kkt K₁ k hk y₁ hy₁
    obtain ⟨hmem₂, _, hge₂⟩ := h_kkt K₁ k hk y₂ hy₂
    exact coordinationKKT_state_upper_slope hp₁ hc hα hμ hhMin hc_lo (hS_lo y₁ hy₁) hy
      hmem₁ hmem₂ hle₁ hge₂
  · obtain ⟨hhMin, _, hp₁, hc, hα, hμ⟩ := h_param k hk
    obtain ⟨hmem₁, hle₁, _⟩ := h_kkt K₁ k hk y hy
    obtain ⟨hmem₂, _, hge₂⟩ := h_kkt K₂ k hk y hy
    by_contra hlt; push Not at hlt
    have h1 := hle₁ (lt_of_lt_of_le hlt hmem₂.2)
    have h2 := hge₂ (lt_of_le_of_lt hmem₁.1 hlt)
    exact (strictAntiOn_marginalHarvestRevenue (p₀ k) hp₁ hc hα (hc_lo.trans_le (hS_lo y hy))
      (hhMin.trans hmem₁.1) (hhMin.trans hmem₂.1) hlt).not_ge (by nlinarith)

/-- Existence of an interior coordination root on `[hMin, hMax]` via intermediate value theorem. -/
lemma exists_coordination_root_Icc (p₀ p₁ c α μ I₀ hMin hMax y K : ℝ)
    (hMinMax : hMin ≤ hMax) (hα : 1 ≤ α)
    (hlo : marginalHarvestRevenue p₀ p₁ c α y hMax * μ + I₀ ≤ K)
    (hhi : K ≤ marginalHarvestRevenue p₀ p₁ c α y hMin * μ + I₀) :
    ∃ u ∈ Icc hMin hMax, marginalHarvestRevenue p₀ p₁ c α y u * μ + I₀ = K := by
  have hcont : ContinuousOn (fun u ↦ marginalHarvestRevenue p₀ p₁ c α y u * μ + I₀)
      (Icc hMin hMax) := by
    refine Continuous.continuousOn ?_
    simp only [marginalHarvestRevenue_def]
    exact (((continuous_const.sub (continuous_const.mul continuous_id)).sub
      (((continuous_const.mul (Real.continuous_rpow_const
        (sub_nonneg.mpr hα)))).div_const y)).mul_const μ).add continuous_const
  exact intermediate_value_Icc' hMinMax hcont ⟨hlo, hhi⟩

/-- KKT-optimal clamped control on `[hMin, hMax]` solving `marginalHarvestRevenue ... u * μ +
I₀ = K` in the interior and clamping to `hMin` / `hMax` at boundaries (`hMin ≤ hMax`, `1 ≤ α`).
-/
noncomputable def coordinationControl (p₀ p₁ c α μ I₀ hMin hMax K y : ℝ) : ℝ :=
  if h : hMin ≤ hMax ∧ 1 ≤ α then
    if h1 : marginalHarvestRevenue p₀ p₁ c α y hMin * μ + I₀ ≤ K then hMin
    else if h2 : K ≤ marginalHarvestRevenue p₀ p₁ c α y hMax * μ + I₀ then hMax
    else
      Classical.choose (exists_coordination_root_Icc p₀ p₁ c α μ I₀ hMin hMax y K h.1 h.2
        (lt_of_not_ge h2).le (lt_of_not_ge h1).le)
  else hMin

/-- `coordinationControl` always lands inside `Icc hMin hMax` when `hMin ≤ hMax` and `1 ≤ α`. -/
theorem coordinationControl_mem_Icc (p₀ p₁ c α μ I₀ hMin hMax K y : ℝ)
    (hMinMax : hMin ≤ hMax) (hα : 1 ≤ α) :
    coordinationControl p₀ p₁ c α μ I₀ hMin hMax K y ∈ Icc hMin hMax := by
  unfold coordinationControl
  simp only [hMinMax, hα, and_self, ↓reduceDIte]
  split_ifs
  · exact left_mem_Icc.mpr hMinMax
  · exact right_mem_Icc.mpr hMinMax
  · exact (Classical.choose_spec (exists_coordination_root_Icc p₀ p₁ c α μ I₀ hMin hMax y K
      hMinMax hα (lt_of_not_ge ‹_›).le (lt_of_not_ge ‹_›).le)).1

/-- `coordinationControl` satisfies the full KKT trichotomy `\eqref{T1}`–`\eqref{T3}` on
`Icc hMin hMax` whenever `hMin ≤ hMax` and `1 ≤ α`. -/
theorem coordinationControl_kkt (p₀ p₁ c α μ I₀ hMin hMax K y : ℝ)
    (hMinMax : hMin ≤ hMax) (hα : 1 ≤ α) :
    let u := coordinationControl p₀ p₁ c α μ I₀ hMin hMax K y
    u ∈ Icc hMin hMax ∧
      (u < hMax → marginalHarvestRevenue p₀ p₁ c α y u * μ + I₀ ≤ K) ∧
      (hMin < u → K ≤ marginalHarvestRevenue p₀ p₁ c α y u * μ + I₀) := by
  refine ⟨coordinationControl_mem_Icc p₀ p₁ c α μ I₀ hMin hMax K y hMinMax hα, ?_, ?_⟩
  · unfold coordinationControl; simp only [hMinMax, hα, and_self, ↓reduceDIte]
    split_ifs with h1 h2
    · exact fun _ ↦ h1
    · exact fun hlt ↦ absurd hlt (lt_irrefl _)
    · exact fun _ ↦ (Classical.choose_spec (exists_coordination_root_Icc p₀ p₁ c α μ I₀
        hMin hMax y K hMinMax hα (lt_of_not_ge h2).le (lt_of_not_ge h1).le)).2.le
  · unfold coordinationControl; simp only [hMinMax, hα, and_self, ↓reduceDIte]
    split_ifs with h1 h2
    · exact fun hlt ↦ absurd hlt (lt_irrefl _)
    · exact fun _ ↦ h2
    · exact fun _ ↦ (Classical.choose_spec (exists_coordination_root_Icc p₀ p₁ c α μ I₀
        hMin hMax y K hMinMax hα (lt_of_not_ge h2).le (lt_of_not_ge h1).le)).2.ge

/-- Whenever an unconstrained coordination root `u_free ≥ 0` exists (`0 < p₁`, `0 ≤ c`, `1 ≤ α`,
`0 < x`, `0 < μ`, `0 ≤ hMin ≤ hMax`), `coordinationControl` coincides identically with the
`Set.projIcc`-clamped control `(Set.projIcc hMin hMax hMinMax u_free : ℝ)`. -/
theorem coordinationControl_eq_projIcc_of_root
    {p₀ p₁ c α x μ I₀ K hMin hMax u_free : ℝ}
    (hp₁ : 0 < p₁) (hc : 0 ≤ c) (hα : 1 ≤ α) (hx : 0 < x) (hμ : 0 < μ)
    (hhMin : 0 ≤ hMin) (hMinMax : hMin ≤ hMax) (hu_free : 0 ≤ u_free)
    (heq : marginalHarvestRevenue p₀ p₁ c α x u_free * μ + I₀ = K) :
    coordinationControl p₀ p₁ c α μ I₀ hMin hMax K x =
      (Set.projIcc hMin hMax hMinMax u_free : ℝ) := by
  unfold coordinationControl
  simp only [hMinMax, hα, and_self, ↓reduceDIte]
  rcases le_or_gt u_free hMin with hle | hlt_min
  · have hproj : (Set.projIcc hMin hMax hMinMax u_free : ℝ) = hMin :=
      Set.projIcc_of_le_left hMinMax hle ▸ rfl
    have hle_mhr : marginalHarvestRevenue p₀ p₁ c α x hMin * μ + I₀ ≤ K := by
      have hanti := (strictAntiOn_marginalHarvestRevenue p₀ hp₁ hc hα hx).antitoneOn
        hu_free hhMin hle
      nlinarith
    rw [hproj]
    split_ifs
    rfl
  · have hlt_mhr : K < marginalHarvestRevenue p₀ p₁ c α x hMin * μ + I₀ := by
      have hstrict := strictAntiOn_marginalHarvestRevenue p₀ hp₁ hc hα hx hhMin hu_free hlt_min
      nlinarith
    rcases le_or_gt hMax u_free with hge | hlt_max
    · have hproj : (Set.projIcc hMin hMax hMinMax u_free : ℝ) = hMax :=
        Set.projIcc_of_right_le hMinMax hge ▸ rfl
      have hge_mhr : K ≤ marginalHarvestRevenue p₀ p₁ c α x hMax * μ + I₀ := by
        have hanti := (strictAntiOn_marginalHarvestRevenue p₀ hp₁ hc hα hx).antitoneOn
          (hhMin.trans hMinMax) hu_free hge
        nlinarith
      rw [hproj]
      split_ifs with h1
      · exact absurd h1 hlt_mhr.not_ge
      · rfl
    · have hproj : (Set.projIcc hMin hMax hMinMax u_free : ℝ) = u_free :=
        Set.projIcc_of_mem hMinMax ⟨hlt_min.le, hlt_max.le⟩ ▸ rfl
      have hgt_mhr : marginalHarvestRevenue p₀ p₁ c α x hMax * μ + I₀ < K := by
        have hstrict := strictAntiOn_marginalHarvestRevenue p₀ hp₁ hc hα hx
          hu_free (hhMin.trans hMinMax) hlt_max
        nlinarith
      rw [hproj]
      split_ifs with h1 h2
      · exact absurd h1 hlt_mhr.not_ge
      · exact absurd h2 hgt_mhr.not_ge
      · have hspec := Classical.choose_spec (exists_coordination_root_Icc p₀ p₁ c α μ I₀
          hMin hMax x K hMinMax hα (lt_of_not_ge h2).le (lt_of_not_ge h1).le)
        exact eq_of_coordinationEq_eq hp₁ hc hα hx hμ (hhMin.trans hspec.1.1) hu_free
          hspec.2 heq

private lemma rpow_25_zero_point_one_le : (25 : ℝ) ^ ((1.1 : ℝ) - 1) ≤ 2 := by
  have h1 : (25 : ℝ) ^ ((1.1 : ℝ) - 1) ≤ (1024 : ℝ) ^ ((1.1 : ℝ) - 1) :=
    Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
  have h2 : (1024 : ℝ) ^ ((1.1 : ℝ) - 1) = 2 := by
    rw [show (1024 : ℝ) = (2 : ℝ) ^ (10 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 10,
      ← Real.rpow_mul (by norm_num),
      show ((10 : ℕ) : ℝ) * ((1.1 : ℝ) - 1) = 1 by norm_num, Real.rpow_one]
  exact h1.trans_eq h2

/-- **Concrete Table I–II Species 1 witness for `shootingMap_mono_of_coordinationKKT`:**
for `r = 0.5`, `k = 1000`, `p₀ = 0.9`, `p₁ = 0.01`, `c = 75`, `α = 1.1`, `hMin = 0`, `hMax = 25`,
`x₀ = 150`, `T = 10`, `N = 20`, and coupled KKT feedback control `coordinationControl` (at fixed
weights `μ = 1, I₀ = 0`), the Euler rollout stays in `[100, 1000]` and the shooting function `φ(K)`
is globally monotone across all `K : ℝ`. -/
theorem table1_species1_shootingMap_mono_witness :
    let u_ctrl : ℝ → ℕ → ℝ → ℝ :=
      fun K _ y ↦ coordinationControl 0.9 0.01 75 1.1 1 0 0 25 K y
    let φ : ℝ → ℝ :=
      fun K ↦ eulerFeedbackRollout1D (fun _ y ↦ logisticGrowth 0.5 1000 y) 10 150 20 (u_ctrl K) 20
    Monotone φ := by
  intro u_ctrl φ
  have hh_val : timeGridStep 0 10 20 = 0.5 := by simp [timeGridStep_apply]; norm_num
  have hh0 : 0 ≤ timeGridStep 0 10 20 := by rw [hh_val]; norm_num
  have hpow_le := rpow_25_zero_point_one_le
  refine shootingMap_mono_of_coordinationKKT
    (drift := fun _ y ↦ logisticGrowth 0.5 1000 y) (S := Icc 100 1000)
    (T := 10) (x₀ := 150) (c_lo := 100) (L_x := -0.5) (N := 20)
    (p₀ := fun _ ↦ 0.9) (p₁ := fun _ ↦ 0.01) (c := fun _ ↦ 75) (α := fun _ ↦ 1.1)
    (μ := fun _ ↦ 1) (I₀ := fun _ ↦ 0) (hMin := fun _ ↦ 0) (hMax := fun _ ↦ 25)
    (by norm_num) (by norm_num) (fun y hy ↦ hy.1) ?_ ?_ ?_ ?_ ?_
  · intro K k hk
    induction k with
    | zero => simp only [eulerFeedbackRollout1D_zero, mem_Icc]; norm_num
    | succ m ih =>
      have ih_m := ih (Nat.lt_of_succ_lt hk)
      have hum := coordinationControl_mem_Icc 0.9 0.01 75 1.1 1 0 0 25 K
        (eulerFeedbackRollout1D (fun _ y ↦ logisticGrowth 0.5 1000 y) 10 150 20 (u_ctrl K) m)
        (by norm_num) (by norm_num)
      simp only [eulerFeedbackRollout1D_succ]
      exact singleSpecies_euler_step_mem_Icc (by norm_num) (by norm_num) hh0
        (by rw [hh_val]; norm_num) (by norm_num) hum.1 ih_m
        (table1_species1_euler_step_lower hh0 (by rw [hh_val]; norm_num) ih_m hum.2)
  · intro _ _ y₁ hy₁ y₂ hy₂ hy
    exact logisticGrowth_lower_slope_on_Icc (by norm_num) (by norm_num)
      ⟨by linarith [hy₁.1], hy₁.2⟩ ⟨by linarith [hy₂.1], hy₂.2⟩ hy
  · intro _ _; norm_num
  · intro _ _
    rw [hh_val]
    have hdiv : 75 * 1.1 * (25 : ℝ) ^ ((1.1 : ℝ) - 1) / (2 * 0.01 * 100 ^ 2) ≤ 0.825 := by
      have hmul : 75 * 1.1 * (25 : ℝ) ^ ((1.1 : ℝ) - 1) ≤ 75 * 1.1 * 2 := by nlinarith
      linarith [div_le_div_of_nonneg_right hmul (by norm_num : (0 : ℝ) ≤ 2 * 0.01 * 100 ^ 2)]
    linarith
  · intro K _ _ y _
    exact coordinationControl_kkt 0.9 0.01 75 1.1 1 0 0 25 K y (by norm_num) (by norm_num)

/-- **Concrete Table I–II Species 1 interior-root witness for `shootingMap_mono_of_coordination`:**
on `S_K = Icc 0.4 0.9`, every `(K, y)` with `y ∈ Icc 100 1000` solves the unconstrained
coordination equation inside `[0, 25]`, and the coupled shooting map `φ` is monotone on
`Icc 0.4 0.9`. -/
theorem table1_species1_coordination_interior_mono_witness :
    let u_free : ℝ → ℕ → ℝ → ℝ :=
      fun K _ y ↦ coordinationControl 0.9 0.01 75 1.1 1 0 0 25 K y
    let u_clamped : ℝ → ℕ → ℝ → ℝ :=
      fun K k y ↦ (Set.projIcc (0 : ℝ) 25 (by norm_num) (u_free K k y) : ℝ)
    let φ : ℝ → ℝ := fun K ↦
      eulerFeedbackRollout1D (fun _ y ↦ logisticGrowth 0.5 1000 y) 10 150 20 (u_clamped K) 20
    MonotoneOn φ (Icc 0.4 0.9) := by
  intro u_free u_clamped φ
  have hmem_eq : ∀ K ∈ Icc (0.4 : ℝ) 0.9, ∀ k : ℕ, ∀ y ∈ Icc (100 : ℝ) 1000,
      u_free K k y ∈ Icc (0 : ℝ) 25 ∧
        marginalHarvestRevenue 0.9 0.01 75 1.1 y (u_free K k y) * 1 + 0 = K := by
    intro K hK k y hy
    have hmem := coordinationControl_mem_Icc 0.9 0.01 75 1.1 1 0 0 25 K y
      (by norm_num) (by norm_num)
    refine ⟨hmem, ?_⟩
    have hmhr0 : marginalHarvestRevenue 0.9 0.01 75 1.1 y 0 * 1 + 0 = 0.9 := by
      simp [marginalHarvestRevenue_apply, Real.zero_rpow (by norm_num : (1.1 : ℝ) - 1 ≠ 0)]
    have hmhr25 : marginalHarvestRevenue 0.9 0.01 75 1.1 y 25 * 1 + 0 < 0.4 := by
      simp only [marginalHarvestRevenue_apply, mul_one, add_zero]
      have hpos : 0 < 75 * 1.1 * (25 : ℝ) ^ ((1.1 : ℝ) - 1) / y :=
        div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _))
          (by linarith [hy.1])
      linarith
    have hkkt := coordinationControl_kkt 0.9 0.01 75 1.1 1 0 0 25 K y
      (by norm_num) (by norm_num)
    rcases eq_or_lt_of_le hmem.1 with h0 | hpos
    · have h_val : u_free K k y = 0 := h0.symm
      rw [h_val]
      rcases eq_or_lt_of_le hK.2 with rfl | hK_lt
      · exact hmhr0
      · have h1 := hkkt.2.1 (by linarith [hmem.1, h0])
        rw [← h0] at h1
        linarith [hmhr0, hK_lt]
    · refine le_antisymm (hkkt.2.1 ?_) (hkkt.2.2 hpos)
      by_contra! hle
      have h25 : coordinationControl 0.9 0.01 75 1.1 1 0 0 25 K y = 25 :=
        le_antisymm hmem.2 hle
      have hle' := hkkt.2.2 hpos
      rw [h25] at hle'
      linarith [hK.1, hmhr25]
  have hh_val : timeGridStep 0 10 20 = 0.5 := by simp [timeGridStep_apply]; norm_num
  have hh0 : 0 ≤ timeGridStep 0 10 20 := by rw [hh_val]; norm_num
  have hpow_le := rpow_25_zero_point_one_le
  refine shootingMap_mono_of_coordination (drift := fun _ y ↦ logisticGrowth 0.5 1000 y)
    (S := Icc 100 1000) (T := 10) (x₀ := 150) (c_lo := 100) (L_x := -0.5) (N := 20)
    (p₀ := fun _ ↦ 0.9) (p₁ := fun _ ↦ 0.01) (c := fun _ ↦ 75) (α := fun _ ↦ 1.1)
    (μ := fun _ ↦ 1) (I₀ := fun _ ↦ 0) (hMin := fun _ ↦ 0) (hMax := fun _ ↦ 25)
    (fun _ ↦ by norm_num) (S_K := Icc 0.4 0.9) (u_free := u_free)
    (by norm_num) (by norm_num) (fun y hy ↦ hy.1) ?_ ?_ ?_ ?_ ?_
  · intro K _ k hk
    induction k with
    | zero => simp only [eulerFeedbackRollout1D_zero, mem_Icc]; norm_num
    | succ m ih =>
      have ih_m := ih (Nat.lt_of_succ_lt hk)
      let z_m := eulerFeedbackRollout1D (fun _ y ↦ logisticGrowth 0.5 1000 y) 10 150 20
        (fun k y ↦ (Set.projIcc (0 : ℝ) 25 (by norm_num) (u_free K k y) : ℝ)) m
      have hum := (Set.projIcc (0 : ℝ) 25 (by norm_num) (u_free K m z_m)).2
      simp only [eulerFeedbackRollout1D_succ]
      exact singleSpecies_euler_step_mem_Icc (by norm_num) (by norm_num) hh0
        (by rw [hh_val]; norm_num) (by norm_num) hum.1 ih_m
        (table1_species1_euler_step_lower hh0 (by rw [hh_val]; norm_num) ih_m hum.2)
  · intro _ _ y₁ hy₁ y₂ hy₂ hy
    exact logisticGrowth_lower_slope_on_Icc (by norm_num) (by norm_num)
      ⟨by linarith [hy₁.1], hy₁.2⟩ ⟨by linarith [hy₂.1], hy₂.2⟩ hy
  · intro _ _; norm_num
  · intro _ _
    rw [hh_val]
    have hdiv : 75 * 1.1 * (25 : ℝ) ^ ((1.1 : ℝ) - 1) / (2 * 0.01 * 100 ^ 2) ≤ 0.825 := by
      have hmul : 75 * 1.1 * (25 : ℝ) ^ ((1.1 : ℝ) - 1) ≤ 75 * 1.1 * 2 := by nlinarith
      linarith [div_le_div_of_nonneg_right hmul (by norm_num : (0 : ℝ) ≤ 2 * 0.01 * 100 ^ 2)]
    linarith
  · intro K hK k _ y hy
    have hsol := hmem_eq K hK k y hy
    exact ⟨hsol.1.1, hsol.2⟩

end CoordinationEquation

/-! ### Shooting method and Eq. (61) secant discrepancy (Section 3.4) -/

section ShootingSecant

/-- Shooting residual `φ(K) - x_T` measuring terminal-condition error. -/
def shootingResidual (φ : ℝ → ℝ) (xT K : ℝ) : ℝ := φ K - xT

lemma shootingResidual_def (φ : ℝ → ℝ) (xT : ℝ) : shootingResidual φ xT = fun K ↦ φ K - xT := rfl

@[simp, grind =] lemma shootingResidual_apply (φ : ℝ → ℝ) (xT K : ℝ) :
    shootingResidual φ xT K = φ K - xT := rfl

/-- Exact terminal-condition equivalence `shootingResidual φ xT K = 0 ↔ φ K = xT`. -/
theorem shootingResidual_eq_zero_iff (φ : ℝ → ℝ) (xT K : ℝ) :
    shootingResidual φ xT K = 0 ↔ φ K = xT := by simp [shootingResidual_apply, sub_eq_zero]

/-- Shooting stopping criterion `|shootingResidual φ xT K| ≤ tol ↔ |φ K - xT| ≤ tol`. -/
theorem abs_shootingResidual_le_iff (φ : ℝ → ℝ) (xT K tol : ℝ) :
    |shootingResidual φ xT K| ≤ tol ↔ |φ K - xT| ≤ tol := by simp [shootingResidual_apply]

/-- Repaired secant update solving `φ(K) - x_T = 0` via `Optimization.secantStep`. -/
noncomputable def repairedSecantStep (φ : ℝ → ℝ) (xT K₀ K₁ : ℝ) : ℝ :=
  Optimization.secantStep (shootingResidual φ xT) K₀ K₁

lemma repairedSecantStep_def (φ : ℝ → ℝ) (xT K₀ K₁ : ℝ) :
    repairedSecantStep φ xT K₀ K₁ = Optimization.secantStep (shootingResidual φ xT) K₀ K₁ := rfl

@[simp, grind =] lemma repairedSecantStep_apply (φ : ℝ → ℝ) (xT K₀ K₁ : ℝ) :
    repairedSecantStep φ xT K₀ K₁ = Optimization.secantStep (shootingResidual φ xT) K₀ K₁ := rfl

/-- Repaired secant iteration solving `φ(K) - x_T = 0` from `(K₀, K₁)`. -/
noncomputable def repairedSecantIter (φ : ℝ → ℝ) (xT K₀ K₁ : ℝ) : ℕ → ℝ :=
  Optimization.secantIter (shootingResidual φ xT) K₀ K₁

lemma repairedSecantIter_def (φ : ℝ → ℝ) (xT K₀ K₁ : ℝ) :
    repairedSecantIter φ xT K₀ K₁ = Optimization.secantIter (shootingResidual φ xT) K₀ K₁ := rfl

@[simp, grind =] lemma repairedSecantIter_zero (φ : ℝ → ℝ) (xT K₀ K₁ : ℝ) :
    repairedSecantIter φ xT K₀ K₁ 0 = K₀ := Optimization.secantIter_zero ..

@[simp, grind =] lemma repairedSecantIter_one (φ : ℝ → ℝ) (xT K₀ K₁ : ℝ) :
    repairedSecantIter φ xT K₀ K₁ 1 = K₁ := Optimization.secantIter_one ..

@[simp, grind =] lemma repairedSecantIter_add_two (φ : ℝ → ℝ) (xT K₀ K₁ : ℝ) (n : ℕ) :
    repairedSecantIter φ xT K₀ K₁ (n + 2) = repairedSecantStep φ xT
      (repairedSecantIter φ xT K₀ K₁ n) (repairedSecantIter φ xT K₀ K₁ (n + 1)) :=
  Optimization.secantIter_add_two ..

/-- Literal Eq. `(61)` applying `Optimization.secantStep` directly to `φ`
without subtracting the terminal target `x_T`. -/
noncomputable def literalSecantStep (φ : ℝ → ℝ) (K₀ K₁ : ℝ) : ℝ :=
  Optimization.secantStep φ K₀ K₁

lemma literalSecantStep_def (φ : ℝ → ℝ) (K₀ K₁ : ℝ) :
    literalSecantStep φ K₀ K₁ = Optimization.secantStep φ K₀ K₁ := rfl

@[simp, grind =] lemma literalSecantStep_apply (φ : ℝ → ℝ) (K₀ K₁ : ℝ) :
    literalSecantStep φ K₀ K₁ = Optimization.secantStep φ K₀ K₁ := rfl

/-- Literal Eq. `(61)` agrees with `repairedSecantStep` only when the target is `xT = 0`. -/
theorem literalSecantStep_eq_repairedSecantStep_zero (φ : ℝ → ℝ) (K₀ K₁ : ℝ) :
    literalSecantStep φ K₀ K₁ = repairedSecantStep φ 0 K₀ K₁ := by
  simp [literalSecantStep_apply, repairedSecantStep_apply, shootingResidual_def]

/-- If `φ K₁ = xT`, `repairedSecantStep φ xT K₀ K₁` remains fixed at `K₁`. -/
theorem repairedSecantStep_root_right {φ : ℝ → ℝ} {xT K₀ K₁ : ℝ} (h₁ : φ K₁ = xT) :
    repairedSecantStep φ xT K₀ K₁ = K₁ :=
  Optimization.secantStep_root_right ((shootingResidual_eq_zero_iff φ xT K₁).mpr h₁)

/-- If `φ K₁ = xT`, all subsequent repaired secant iterates remain at `K₁`. -/
theorem repairedSecantIter_eq_of_root_right {φ : ℝ → ℝ} {xT K₀ K₁ : ℝ} (h₁ : φ K₁ = xT) :
    ∀ n : ℕ, repairedSecantIter φ xT K₀ K₁ (n + 1) = K₁ :=
  Optimization.secantIter_eq_of_root_right ((shootingResidual_eq_zero_iff φ xT K₁).mpr h₁)

/-- Exact one-step convergence of `repairedSecantStep` for an affine shooting function
`K ↦ a * K + b` (`a ≠ 0`) from distinct initial guesses `K₁ ≠ K₀`. -/
theorem repairedSecantStep_affine {a b xT K₀ K₁ : ℝ} (ha : a ≠ 0) (hK : K₁ ≠ K₀) :
    repairedSecantStep (fun K ↦ a * K + b) xT K₀ K₁ = (xT - b) / a := by
  have hres : shootingResidual (fun K ↦ a * K + b) xT = fun K ↦ a * K + (b - xT) := by
    ext K; simp [shootingResidual_apply]; ring
  rw [repairedSecantStep_apply, hres, Optimization.secantStep_affine ha hK]; ring

/-- For an affine shooting function `K ↦ a * K + b` (`a ≠ 0`, `K₁ ≠ K₀`), the shooting residual
vanishes after a single `repairedSecantStep`. -/
theorem shootingResidual_repairedSecantStep_eq_zero_of_affine
    {a b xT K₀ K₁ : ℝ} (ha : a ≠ 0) (hK : K₁ ≠ K₀) :
    shootingResidual (fun K ↦ a * K + b) xT
        (repairedSecantStep (fun K ↦ a * K + b) xT K₀ K₁) = 0 := by
  rw [repairedSecantStep_affine ha hK, shootingResidual_apply]; field_simp [ha]; ring

/-- **Compiled statement-discrepancy counterexample for `\label{eq:secant}` (Eq. `(61)`).**
For the linear-harvest Euler/ODE shooting problem `x'(t) = 1 - (-K) = 1 + K` on `[0, 1]` from
`x₀ = 0` with target `x_T = 500` (matching Example 1's `x_{1T} = 500`), `φ(K) = K + 1` has exact
root `K* = 499`. The repaired secant iteration hits `499` in one step and stays fixed at `499`,
whereas literal Eq. `(61)` jumps away from `499` to `-1` (`φ(-1) = 0 ≠ 500`). -/
theorem literalSecantStep_ne_repaired_fishery_witness :
    let z : ℝ → ℕ → ℝ :=
      fun K ↦ eulerStateRollout1D (fun _ _ v ↦ 1 - v) 1 0 1 (fun _ ↦ -K)
    let φ : ℝ → ℝ := fun K ↦ z K 1
    (∀ K : ℝ, φ K = 1 * K + 1) ∧
    (∀ K : ℝ, IsPiecewiseAdmissibleProcess (fun (_ : ℝ) (_ v : ℝ) ↦ 1 - v) (fun _ _ _ ↦ 0)
      univ 0 1 0 (piecewiseLinearCurve 0 1 1 (z K))
      (clampedPiecewiseConstFun 0 1 1 (fun _ ↦ -K))) ∧
    repairedSecantIter φ 500 0 1 2 = 499 ∧ φ 499 = 500 ∧
    repairedSecantStep φ 500 0 499 = 499 ∧ literalSecantStep φ 0 499 = -1 ∧
    literalSecantStep φ 0 499 ≠ 499 ∧ φ (-1) = 0 ∧ φ (-1) ≠ 500 := by
  intro z φ
  have hφ : ∀ K : ℝ, φ K = 1 * K + 1 := fun K ↦ by
    simp only [φ, z, eulerStateRollout1D_succ, eulerStateRollout1D_zero, timeGridStep_apply]; ring
  have hfun : φ = fun K ↦ 1 * K + 1 := funext hφ
  have hadm : ∀ K : ℝ, IsPiecewiseAdmissibleProcess (fun (_ : ℝ) (_ v : ℝ) ↦ 1 - v)
      (fun _ _ _ ↦ 0) univ 0 1 0 (piecewiseLinearCurve 0 1 1 (z K))
      (clampedPiecewiseConstFun 0 1 1 (fun _ ↦ -K)) := fun K ↦
    isPiecewiseAdmissibleProcess_iff.mpr
      ⟨by rw [piecewiseLinearCurve_left (by norm_num) (by norm_num)]; rfl,
      continuousOn_piecewiseLinearCurve (by norm_num) (by norm_num) _,
      fun _ _ ↦ mem_univ _,
      intervalIntegrable_comp_clampedPiecewiseConstFun 0 1 1 (fun _ ↦ -K) (fun v ↦ 1 - v),
      intervalIntegrable_const, gridNodesFinset 0 1 1, fun t ht ↦ by
        simpa only using hasDerivAt_piecewiseLinearCurve_eulerStateRollout1D
          (fun (_ _ v : ℝ) ↦ 1 - v) (by norm_num) 0 (by norm_num) (fun _ ↦ -K) ht⟩
  have hiter2 : repairedSecantIter φ 500 0 1 2 = 499 := by
    rw [repairedSecantIter_add_two, repairedSecantIter_zero, repairedSecantIter_one, hfun,
      repairedSecantStep_affine one_ne_zero (by norm_num)]; norm_num
  have hroot : φ 499 = 500 := by rw [hφ 499]; norm_num
  have hlit : literalSecantStep φ 0 499 = -1 := by
    rw [literalSecantStep_apply, hfun, Optimization.secantStep_affine one_ne_zero (by norm_num)]
    norm_num
  have hval_neg1 : φ (-1) = 0 := by rw [hφ (-1)]; norm_num
  exact ⟨hφ, hadm, hiter2, hroot, repairedSecantStep_root_right hroot, hlit,
    by rw [hlit]; norm_num, hval_neg1, by rw [hval_neg1]; norm_num⟩

/-- Non-vacuity benchmark on Table I Species 1 (`p₀ = 0.9`, `p₁ = 0.01`, `c = 75`, `α = 1.1`):
`marginalHarvestRevenue` is strictly antitone on `[0, ∞)` at positive stock `x = 150`. -/
theorem table1_species1_marginalHarvestRevenue_strictAntiOn :
    StrictAntiOn (marginalHarvestRevenue 0.9 0.01 75 1.1 150) (Ici (0 : ℝ)) :=
  strictAntiOn_marginalHarvestRevenue 0.9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end ShootingSecant

/-! ### Biological carrying-capacity upper bound (Section 4.2, Table IV) -/

section CarryingCapacityBound

private lemma ae_notMem_finset_shooting (F : Finset ℝ) :
    ∀ᵐ t ∂volume, t ∉ (F : Set ℝ) := by
  rw [ae_iff]; simpa only [not_not, ofPred_mem_eq] using F.finite_toSet.measure_zero volume

/-- Pure competition guarantees nonnegative multi-species coupling `0 ≤ speciesCoupling M x i`
whenever all stock coordinates are nonnegative (`0 ≤ x j`). -/
theorem speciesCoupling_nonneg_of_isPureCompetition {n : ℕ} {M : MultiSpeciesParams n}
    (hcomp : M.IsPureCompetition) {x : Fin n → ℝ} (hx : ∀ j : Fin n, 0 ≤ x j) (i : Fin n) :
    0 ≤ speciesCoupling M x i := by
  rw [speciesCoupling_apply]
  refine add_nonneg (Finset.sum_nonneg fun j hj ↦ ?_) (Finset.sum_nonneg fun j _ ↦
    Finset.sum_nonneg fun k hk ↦ ?_)
  · exact mul_nonneg (mul_nonneg (hcomp.1 i j (Finset.mem_filter.mp hj).2)
      (Real.rpow_nonneg (hx i) _)) (Real.rpow_nonneg (hx j) _)
  · obtain ⟨hjk, hji, hki⟩ := (Finset.mem_filter.mp hk).2
    exact mul_nonneg (mul_nonneg (mul_nonneg (hcomp.2 i j k hjk hji hki)
      (Real.rpow_nonneg (hx i) _)) (Real.rpow_nonneg (hx j) _)) (Real.rpow_nonneg (hx k) _)

/-- **Carrying-capacity upper bound (general FTC form).** If `z` is continuous on `[0, T]`
(`0 ≤ T`) with `z 0 ≤ k`, `HasDerivAt z (g t) t` off a finite set `F` on `(0, T)` for an
interval-integrable derivative profile `g`, and `g t ≤ 0` whenever `k < z t` on `(0, T) \ F`,
then `z t ≤ k` for every `t ∈ Icc 0 T`. -/
theorem stock_le_carryingCapacity_of_deriv_le {k T : ℝ} {z g : ℝ → ℝ} {F : Finset ℝ}
    (hT : 0 ≤ T) (hz_cont : ContinuousOn z (Icc 0 T)) (hz0 : z 0 ≤ k)
    (hg_int : IntervalIntegrable g volume 0 T)
    (hderiv : ∀ t ∈ Ioo 0 T \ (F : Set ℝ), HasDerivAt z (g t) t ∧ (k < z t → g t ≤ 0)) :
    ∀ t ∈ Icc 0 T, z t ≤ k := by
  intro t ht
  by_contra! hgt
  let S : Set ℝ := {τ ∈ Icc 0 t | z τ ≤ k}
  have hS_ne : S.Nonempty := ⟨0, ⟨le_rfl, ht.1⟩, hz0⟩
  have hS_bdd : BddAbove S := ⟨t, fun _ hτ ↦ hτ.1.2⟩
  let τ₀ : ℝ := sSup S
  have hτ₀_0 : 0 ≤ τ₀ := le_csSup hS_bdd hS_ne.some_mem |>.trans' hS_ne.some_mem.1.1
  have hτ₀_t : τ₀ ≤ t := csSup_le hS_ne fun _ hτ ↦ hτ.1.2
  have hzτ₀ : z τ₀ ≤ k := by
    rcases eq_or_lt_of_le hτ₀_0 with hzero | hpos
    · simpa [← hzero] using hz0
    · by_contra! hk_lt
      have hz_ct : ContinuousOn z (Icc 0 t) := hz_cont.mono (Icc_subset_Icc_right ht.2)
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp
        ((hz_ct.continuousWithinAt ⟨hτ₀_0, hτ₀_t⟩).eventually (Ioi_mem_nhds hk_lt))
      obtain ⟨τ, hτ_mem, hτ_gt⟩ := (lt_csSup_iff hS_bdd hS_ne).mp
        (show τ₀ - min r τ₀ / 2 < τ₀ by linarith [lt_min hr hpos])
      have hτ_le : τ ≤ τ₀ := le_csSup hS_bdd hτ_mem
      have hτ_dist : dist τ τ₀ < r := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [min_le_left r τ₀], by linarith⟩
      exact absurd (hball ⟨hτ_dist, hτ_mem.1⟩) (not_lt_of_ge hτ_mem.2)
  have hτ₀_lt : τ₀ < t := lt_of_le_of_ne hτ₀_t fun h_eq ↦ by linarith [h_eq ▸ hzτ₀]
  have h_gt_Ioc : ∀ τ ∈ Ioo τ₀ t, k < z τ := fun τ hτ ↦ by
    by_contra! hle
    exact absurd (le_csSup hS_bdd ⟨⟨hτ₀_0.trans hτ.1.le, hτ.2.le⟩, hle⟩) hτ.1.not_ge
  have hsub : uIcc τ₀ t ⊆ uIcc 0 T := by
    rw [uIcc_of_le hτ₀_lt.le, uIcc_of_le hT]
    exact Icc_subset_Icc hτ₀_0 ht.2
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset
    (hz_cont.mono (uIcc_of_le hτ₀_lt.le ▸ Icc_subset_Icc hτ₀_0 ht.2))
    (fun τ hτ ↦ by
      rw [min_eq_left hτ₀_lt.le, max_eq_right hτ₀_lt.le] at hτ
      exact (hderiv τ ⟨⟨hτ₀_0.trans_lt hτ.1.1, hτ.1.2.trans_le ht.2⟩, hτ.2⟩).1)
    (hg_int.mono_set hsub)
  have hint_le : ∫ τ in τ₀..t, g τ ≤ 0 := by
    have hnn : 0 ≤ ∫ τ in τ₀..t, -g τ := by
      refine intervalIntegral.integral_nonneg_of_ae_restrict hτ₀_lt.le
        ((ae_restrict_iff' measurableSet_Icc).mpr ?_)
      filter_upwards [ae_notMem_finset_shooting (insert τ₀ (insert t F))] with τ hτ hτ_Icc
      have hτ_oo : τ ∈ Ioo τ₀ t :=
        ⟨hτ_Icc.1.lt_of_ne' fun h ↦ hτ (by simp [h]),
          hτ_Icc.2.lt_of_ne fun h ↦ hτ (by simp [h])⟩
      have hτ_T : τ ∈ Ioo 0 T \ (F : Set ℝ) :=
        ⟨⟨hτ₀_0.trans_lt hτ_oo.1, hτ_oo.2.trans_le ht.2⟩, fun h ↦ hτ (by simp [h])⟩
      exact neg_nonneg.mpr ((hderiv τ hτ_T).2 (h_gt_Ioc τ hτ_oo))
    rw [intervalIntegral.integral_neg] at hnn
    linarith
  linarith

/-- **Biological carrying-capacity invariance (`Section 4.2`, Table IV):** any logistic stock
trajectory `z` with `0 ≤ r`, `0 < k`, `z 0 ≤ k`, nonnegative coupling `0 ≤ g t`, and nonnegative
harvest `0 ≤ h t` satisfies `z t ≤ k` for all `t ∈ Icc 0 T`. -/
theorem stock_le_carryingCapacity_of_nonneg {r k T : ℝ} {z g h : ℝ → ℝ} {F : Finset ℝ}
    (hr : 0 ≤ r) (hk : 0 < k) (hT : 0 ≤ T) (hz_cont : ContinuousOn z (Icc 0 T)) (hz0 : z 0 ≤ k)
    (hrhs_int : IntervalIntegrable (fun t ↦ logisticGrowth r k (z t) - g t - h t) volume 0 T)
    (hderiv : ∀ t ∈ Ioo 0 T \ (F : Set ℝ),
      HasDerivAt z (logisticGrowth r k (z t) - g t - h t) t ∧ 0 ≤ g t ∧ 0 ≤ h t) :
    ∀ t ∈ Icc 0 T, z t ≤ k := by
  refine stock_le_carryingCapacity_of_deriv_le (F := F) hT hz_cont hz0 hrhs_int fun t ht ↦ ?_
  obtain ⟨hd, hg, hh⟩ := hderiv t ht
  refine ⟨hd, fun hgt ↦ ?_⟩
  have h1 : 1 - z t / k < 0 := sub_neg.mpr ((one_lt_div hk).mpr hgt)
  have hlog : logisticGrowth r k (z t) ≤ 0 := by
    rw [logisticGrowth_apply]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hr (hk.trans hgt).le) h1.le
  linarith

/-- For any `IsAdmissibleFisheryProcess P x u` of a well-posed pure-competition fishery with
nonnegative harvest lower bound `0 ≤ P.hMin i`, nonnegative stocks on `[0, P.horizon]`, and
initial stock `x 0 i ≤ P.bio.k i`, the stock of species `i` never exceeds its carrying capacity
`P.bio.k i` on `[0, P.horizon]`. -/
theorem isAdmissibleFisheryProcess_le_carryingCapacity {n : ℕ} {P : FisheryProblem n}
    (hT : 0 ≤ P.horizon) (hbio : P.bio.IsPositive) (hcomp : P.bio.IsPureCompetition)
    {i : Fin n} (hhMin : 0 ≤ P.hMin i) {x u : ℝ → EuclideanSpace ℝ (Fin n)}
    (hadm : IsAdmissibleFisheryProcess P x u)
    (hx_nn : ∀ t ∈ Icc 0 P.horizon, ∀ j : Fin n, 0 ≤ x t j) (hx0 : x 0 i ≤ P.bio.k i) :
    ∀ t ∈ Icc 0 P.horizon, x t i ≤ P.bio.k i := by
  rw [isAdmissibleFisheryProcess_iff, isPiecewiseAdmissibleProcess_iff] at hadm
  obtain ⟨⟨-, hx_cont, hu_mem, hf_int, -, F, hdx⟩, -⟩ := hadm
  let proj := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin n ↦ ℝ) i
  refine stock_le_carryingCapacity_of_nonneg
    (g := fun t ↦ speciesCoupling P.bio (x t).ofLp i) (h := fun t ↦ u t i) (F := F)
    (hbio i).1.le (hbio i).2 hT (proj.continuous.comp_continuousOn hx_cont) hx0 ?_ fun t ht ↦ ?_
  · have hcomp_int : IntegrableOn
        (fun t ↦ logisticGrowth (P.bio.r i) (P.bio.k i) (x t i) -
          speciesCoupling P.bio (x t).ofLp i - u t i) (Ioc 0 P.horizon) volume :=
      show Integrable _ (volume.restrict (Ioc 0 P.horizon)) from by
        simpa only [proj, Function.comp_apply, PiLp.proj_apply, speciesGrowthRHS_apply] using
          proj.integrable_comp ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp hf_int)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr hcomp_int
  · have ht_Icc := Ioo_subset_Icc_self ht.1
    have hdrv : HasDerivAt (fun τ ↦ x τ i)
        (logisticGrowth (P.bio.r i) (P.bio.k i) (x t i) -
          speciesCoupling P.bio (x t).ofLp i - u t i) t :=
      (proj.hasFDerivAt.comp_hasDerivAt t (hdx t ht)).congr_deriv
        (by simp [proj, speciesGrowthRHS_apply])
    exact ⟨hdrv, speciesCoupling_nonneg_of_isPureCompetition hcomp (fun j ↦ hx_nn t ht_Icc j) i,
      hhMin.trans ((mem_controlBox_iff.mp (hu_mem t ht_Icc)) i).1⟩

/-- **Section 4.2 (`Table IV`, Example 2) carrying-capacity invariant:** for the Table I–II
base-case biological model over any horizon `T > 0` (`x₁(0) = 150`), any nonnegative admissible
process with `0 ≤ h₁(t)` obeys the biological upper bound `x₁(t) ≤ k₁ = 1000` uniformly in `T`.
-/
theorem table4_species1_le_carryingCapacity {T : ℝ} (hT : 0 < T)
    {x₀ xT hMin hMax : EuclideanSpace ℝ (Fin 3)}
    (hx₀0 : x₀ 0 = 150) (hhMin0 : 0 ≤ hMin 0)
    {x u : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hadm : IsAdmissibleFisheryProcess
      { bio := baseCaseParams, econ := baseCaseEconomics, horizon := T, δ := 0.05,
        x₀ := x₀, xT := xT, hMin := hMin, hMax := hMax } x u)
    (hx_nn : ∀ t ∈ Icc 0 T, ∀ j : Fin 3, 0 ≤ x t j) :
    ∀ t ∈ Icc 0 T, x t 0 ≤ 1000 := by
  have hbio : baseCaseParams.IsPositive := fun i ↦ baseCaseProblem_isWellPosed.2.2.1 i
  have hk0 : baseCaseParams.k 0 = 1000 := rfl
  have hx_init0 : x 0 0 = 150 := by
    have hx_eq := (isAdmissibleFisheryProcess_iff.mp hadm).1
    have hx_init := (isPiecewiseAdmissibleProcess_iff.mp hx_eq).1
    simpa [hx₀0] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hx_init
  rw [← hk0]
  exact isAdmissibleFisheryProcess_le_carryingCapacity hT.le hbio baseCaseParams_isPureCompetition
    hhMin0 hadm hx_nn (by rw [hx_init0, hk0]; norm_num)

end CarryingCapacityBound

end Papers.arxiv_2501_09452
