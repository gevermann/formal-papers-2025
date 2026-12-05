module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Manh Tuan Hoang and Matthias Ehrhardt,
"A Generalized Second-Order Positivity-Preserving Numerical Method for Non-Autonomous Dynamical
Systems with Applications", arXiv:2510.03420 (v1), https://arxiv.org/abs/2510.03420.
Original paper copyright (c) 2025 Manh Tuan Hoang and Matthias Ehrhardt, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.ODE.Compartmental
public import PaperLib.NumericalAnalysis.TimeIntegration.NonstandardFiniteDifference

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Taylor
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Foundations for Positivity-Preserving Nonstandard Finite Difference Methods

This module formalizes the continuous and discrete foundations from Sections 1–3 of Manh Tuan Hoang
and Matthias Ehrhardt, *A Generalized Second-Order Positivity-Preserving Numerical Method for
Non-Autonomous Dynamical Systems with Applications* (`arXiv:2510.03420v1`):

1. **Positive orthant interior**: coordinatewise characterization of
   `interior (ODE.nonnegOrthant (Fin n))` as `{y | ∀ i, 0 < y i}`, together with openness,
   convexity, and inclusion in `ODE.nonnegOrthant (Fin n)`.
2. **Non-autonomous ODE positivity and boundary coordinate dichotomies**: the inward-pointing
   boundary condition `Papers.arxiv_2510_03420.IsBoundaryInward`, its sufficiency and necessity
   for forward invariance of `ODE.nonnegOrthant (Fin n)`, the equivalence characterization for
   continuous globally spatially Lipschitz vector fields, the four boundary/interior coordinate
   behaviors on `[0, T]` (zero coordinate persistence, strict coordinate positivity, positive
   invariance of `interior (ODE.nonnegOrthant (Fin n))`, and immediate entry into strict positivity
   under a strictly positive boundary derivative), and discrete trajectories
   `Papers.arxiv_2510_03420.nsfdTrajectory` with unconditional positivity preservation
   `Papers.arxiv_2510_03420.IsPositivityPreserving`.
3. **Production–destruction representations**:
   `Papers.arxiv_2510_03420.ProductionDestructionSystem`, its right-hand side
   `ProductionDestructionSystem.rhs`, the general Cresson–Szafrańska decomposition
   `ProductionDestructionSystem.ofVectorField` on `interior (ODE.nonnegOrthant (Fin n))`, and the
   constant-denominator decomposition `ProductionDestructionSystem.ofLinearLowerBound` under linear
   lower bounds `0 ≤ F t y i + α i * y i`.
4. **Denominator functions, Taylor expansions, trajectory jets, and nonnegative decompositions**:
   Mickens denominator functions `Papers.arxiv_2510_03420.IsDenominatorFun`, scalar second- and
   third-order Taylor remainder helpers (`sub_id_isBigO_sq_nhdsWithin_iff` and
   `isBigO_pow_three_sub_taylor_two`), spatial coordinate partial derivatives
   `Papers.arxiv_2510_03420.coordPartial`, the non-autonomous second-derivative jet
   `Papers.arxiv_2510_03420.trajectoryJet` with chain rule `hasDerivAt_rhs_coord_along_sol` and
   third-order trajectory Taylor expansion `ode_coord_taylor_order_three`, and the set
   `Papers.arxiv_2510_03420.NonnegDecomposition` with explicit witnesses `absNonnegDecomp`,
   `quadNonnegDecomp`, and `expNonnegDecomp`.

## Main declarations

- `Papers.arxiv_2510_03420.interior_nonnegOrthant_eq`,
  `Papers.arxiv_2510_03420.mem_interior_nonnegOrthant_iff`,
  `Papers.arxiv_2510_03420.interior_nonnegOrthant_subset_nonnegOrthant`,
  `Papers.arxiv_2510_03420.isOpen_interior_nonnegOrthant`,
  `Papers.arxiv_2510_03420.convex_interior_nonnegOrthant`.
- `Papers.arxiv_2510_03420.IsBoundaryInward`,
  `Papers.arxiv_2510_03420.mem_nonnegOrthant_of_isBoundaryInward`,
  `Papers.arxiv_2510_03420.isBoundaryInward_of_nonnegOrthant_invariant`,
  `Papers.arxiv_2510_03420.nonnegOrthant_invariant_iff_isBoundaryInward`,
  `Papers.arxiv_2510_03420.coord_eq_zero_of_boundary_zero`,
  `Papers.arxiv_2510_03420.coord_pos_of_isBoundaryInward`,
  `Papers.arxiv_2510_03420.mem_interior_nonnegOrthant_of_isBoundaryInward`,
  `Papers.arxiv_2510_03420.coord_pos_on_Ioc_of_boundary_pos`,
  `Papers.arxiv_2510_03420.exists_coord_pos_of_boundary_pos`.
- `Papers.arxiv_2510_03420.nsfdTrajectory`, `Papers.arxiv_2510_03420.IsPositivityPreserving`,
  `Papers.arxiv_2510_03420.nsfdTrajectory_mem_interior_nonnegOrthant`,
  `Papers.arxiv_2510_03420.isPositivityPreserving_of_step_mem`.
- `Papers.arxiv_2510_03420.ProductionDestructionSystem`,
  `Papers.arxiv_2510_03420.ProductionDestructionSystem.rhs`,
  `Papers.arxiv_2510_03420.ProductionDestructionSystem.ofVectorField`,
  `Papers.arxiv_2510_03420.exists_productionDestructionSystem`,
  `Papers.arxiv_2510_03420.ProductionDestructionSystem.ofLinearLowerBound`.
- `Papers.arxiv_2510_03420.IsDenominatorFun`,
  `Papers.arxiv_2510_03420.sub_id_isBigO_sq_nhdsWithin_iff`,
  `Papers.arxiv_2510_03420.isBigO_pow_two_sub_taylor_one`,
  `Papers.arxiv_2510_03420.isBigO_pow_three_sub_taylor_two`,
  `Papers.arxiv_2510_03420.isBigO_pow_three_sub_taylor_two_nhdsGT`.
- `Papers.arxiv_2510_03420.coordPartial`, `Papers.arxiv_2510_03420.trajectoryJet`,
  `Papers.arxiv_2510_03420.hasDerivAt_rhs_coord_along_sol`,
  `Papers.arxiv_2510_03420.ode_coord_taylor_order_three`,
  `Papers.arxiv_2510_03420.ode_coord_taylor_order_three_nhdsGT`.
- `Papers.arxiv_2510_03420.NonnegDecomposition`,
  `Papers.arxiv_2510_03420.nonnegDecomposition_nonempty`,
  `Papers.arxiv_2510_03420.absNonnegDecomp`, `Papers.arxiv_2510_03420.quadNonnegDecomp`,
  `Papers.arxiv_2510_03420.expNonnegDecomp`.

## Source correspondence

- Source preprint: `arXiv:2510.03420v1`, Sections 1–3:
  - `\eqref{eq:1}`–`\eqref{eq:2}`: `IsBoundaryInward`,
    `mem_nonnegOrthant_of_isBoundaryInward`, `isBoundaryInward_of_nonnegOrthant_invariant`,
    `nonnegOrthant_invariant_iff_isBoundaryInward`.
  - Section 1 coordinate dichotomies and `\eqref{eq:3}`:
    `coord_eq_zero_of_boundary_zero`, `coord_pos_of_isBoundaryInward`,
    `mem_interior_nonnegOrthant_of_isBoundaryInward`, `coord_pos_on_Ioc_of_boundary_pos`,
    `exists_coord_pos_of_boundary_pos`.
  - `\eqref{eq:4}`: `nsfdTrajectory`, `IsPositivityPreserving`,
    `nsfdTrajectory_mem_interior_nonnegOrthant`, `isPositivityPreserving_of_step_mem`.
  - `\eqref{eq:5}`, `\eqref{eq:P1}`–`\eqref{eq:P2}`: `ProductionDestructionSystem`,
    `ProductionDestructionSystem.ofVectorField`, `exists_productionDestructionSystem`,
    `ProductionDestructionSystem.ofLinearLowerBound`.
  - `\eqref{eq:6}`: `IsDenominatorFun`, `sub_id_isBigO_sq_nhdsWithin_iff`,
    `IsDenominatorFun.apply_zero`, `IsDenominatorFun.deriv_zero`.
  - `\eqref{eq:9}`, `\eqref{eq:12}`: `coordPartial`, `trajectoryJet`,
    `hasDerivAt_rhs_coord_along_sol`, `ode_coord_taylor_order_three`.
  - Section 3 nonnegative function decompositions `\mathcal{D}(u)`: `NonnegDecomposition`,
    `nonnegDecomposition_nonempty`, `absNonnegDecomp`, `quadNonnegDecomp`, `expNonnegDecomp`.

## Formalization notes

- In Section 3 (`arXiv:2510.03420v1`, p. 6), the set $\mathcal{D}(u)$ is initially introduced for
  functions $u$ taking values in $\mathbb{R}_+$ alongside the three decompositions
  $((u + |u|)/2, -(u - |u|)/2)$, $(u^2 + 1 + u, u^2 + 1)$, and $(e^u + u, e^u)$, and is then
  applied in Theorem 3.2 and Section 4 to signed real-valued functions such as $v_i / (2 \kappa_i)$,
  $b'$, and $c'$. Here `NonnegDecomposition S u` is defined for general real-valued `u : Ω → ℝ`:
  `absNonnegDecomp u` and `quadNonnegDecomp u` belong to `NonnegDecomposition S u` unconditionally
  for every `u : Ω → ℝ`, whereas `expNonnegDecomp u` belongs to `NonnegDecomposition S u` under
  `∀ x ∈ S, 0 ≤ u x` (and fails when `u x = -1`, as recorded in
  `expNonnegDecomp_neg_one_notMem`).
-/

@[expose] public section

open Filter Function Metric Real Set
open scoped Asymptotics ContDiff Nat NNReal Topology

namespace Papers.arxiv_2510_03420

/-! ## 1. Interior of the Nonnegative Orthant -/

section NonnegOrthantInterior

/-- The topological interior of the nonnegative orthant `ODE.nonnegOrthant (Fin n)` in
`EuclideanSpace ℝ (Fin n)` is the open positive orthant `{y | ∀ i, 0 < y i}`. -/
theorem interior_nonnegOrthant_eq (n : ℕ) :
    interior (ODE.nonnegOrthant (Fin n)) = {y : EuclideanSpace ℝ (Fin n) | ∀ i, 0 < y i} := by
  apply Subset.antisymm
  · intro y hy i
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy)
    let z : EuclideanSpace ℝ (Fin n) := y - (ε / 2) • EuclideanSpace.single i 1
    have hz_mem : z ∈ Metric.ball y ε := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hdiff : z - y = -(ε / 2) • EuclideanSpace.single i (1 : ℝ) := by
        simp [z, sub_eq_add_neg, add_comm]
      rw [hdiff, norm_smul, PiLp.norm_single, Real.norm_eq_abs, norm_one, mul_one,
        abs_neg, abs_of_pos (half_pos hε)]
      linarith
    have hzi : 0 ≤ z i := ODE.mem_nonnegOrthant_iff.mp (hball hz_mem) i
    have hzi_eq : z i = y i - ε / 2 := by
      simp [z]
    linarith
  · have hopen : IsOpen {y : EuclideanSpace ℝ (Fin n) | ∀ i, 0 < y i} := by
      have heq : {y : EuclideanSpace ℝ (Fin n) | ∀ i, 0 < y i} =
          ⋂ i : Fin n, (EuclideanSpace.proj i) ⁻¹' Ioi (0 : ℝ) := by
        ext y; simp
      rw [heq]
      exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioi.preimage (EuclideanSpace.proj i).continuous
    exact interior_maximal (fun y hy i ↦ (hy i).le) hopen

/-- Coordinatewise characterization of membership in `interior (ODE.nonnegOrthant (Fin n))`. -/
@[simp, grind =]
theorem mem_interior_nonnegOrthant_iff {n : ℕ} {y : EuclideanSpace ℝ (Fin n)} :
    y ∈ interior (ODE.nonnegOrthant (Fin n)) ↔ ∀ i, 0 < y i := by
  rw [interior_nonnegOrthant_eq]; rfl

/-- Every point of `interior (ODE.nonnegOrthant (Fin n))` belongs to `ODE.nonnegOrthant (Fin n)`. -/
theorem interior_nonnegOrthant_subset_nonnegOrthant (n : ℕ) :
    interior (ODE.nonnegOrthant (Fin n)) ⊆ ODE.nonnegOrthant (Fin n) :=
  interior_subset

/-- The positive orthant `interior (ODE.nonnegOrthant (Fin n))` is open. -/
theorem isOpen_interior_nonnegOrthant (n : ℕ) :
    IsOpen (interior (ODE.nonnegOrthant (Fin n))) :=
  isOpen_interior

/-- The positive orthant `interior (ODE.nonnegOrthant (Fin n))` is convex. -/
theorem convex_interior_nonnegOrthant (n : ℕ) :
    Convex ℝ (interior (ODE.nonnegOrthant (Fin n))) := by
  intro x hx y hy a b ha hb hab
  rw [mem_interior_nonnegOrthant_iff] at hx hy ⊢
  intro i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [zero_add] at hab
    subst hab
    simpa using hy i
  · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (hx i)) (mul_nonneg hb (hy i).le)

end NonnegOrthantInterior

/-! ## 2. Non-Autonomous ODE Positivity, Boundary Dichotomies, and Discrete Positivity -/

section ODEPositivity

/-- A non-autonomous vector field `F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)`
is **boundary-inward** on the nonnegative orthant if `0 ≤ F t y i` whenever `t ≥ 0`,
`y ∈ ODE.nonnegOrthant (Fin n)`, and `y i = 0`. -/
def IsBoundaryInward {n : ℕ}
    (F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ t ≥ 0, ∀ y ∈ ODE.nonnegOrthant (Fin n), ∀ i : Fin n, y i = 0 → 0 ≤ F t y i

/-- Defining equality for `Papers.arxiv_2510_03420.IsBoundaryInward`. -/
theorem isBoundaryInward_def {n : ℕ}
    (F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsBoundaryInward F =
      (∀ t ≥ 0, ∀ y ∈ ODE.nonnegOrthant (Fin n), ∀ i : Fin n, y i = 0 → 0 ≤ F t y i) := rfl

@[simp, grind =]
theorem isBoundaryInward_iff {n : ℕ}
    {F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    IsBoundaryInward F ↔
      ∀ t ≥ 0, ∀ y ∈ ODE.nonnegOrthant (Fin n), ∀ i : Fin n, y i = 0 → 0 ≤ F t y i := Iff.rfl

/-- **Sufficiency of the boundary-inward condition**: for any spatially Lipschitz vector field `F`
satisfying `IsBoundaryInward F` and any continuous curve `y` on `Icc t₀ T` (`0 ≤ t₀`) solving
`y'(t) = F(t, y(t))` on `Ioo t₀ T` with `y t₀ ∈ ODE.nonnegOrthant (Fin n)`, the trajectory stays
in `ODE.nonnegOrthant (Fin n)` on `Icc t₀ T`. -/
theorem mem_nonnegOrthant_of_isBoundaryInward {n : ℕ}
    {F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {L : ℝ≥0} {t₀ T : ℝ} {y : ℝ → EuclideanSpace ℝ (Fin n)}
    (ht₀ : 0 ≤ t₀)
    (hy_cont : ContinuousOn y (Icc t₀ T))
    (hy_deriv : ∀ t ∈ Ioo t₀ T, HasDerivAt y (F t (y t)) t)
    (hy₀ : y t₀ ∈ ODE.nonnegOrthant (Fin n))
    (hLip : ∀ t ∈ Ioo t₀ T, LipschitzWith L (F t))
    (hInward : IsBoundaryInward F) :
    ∀ t ∈ Icc t₀ T, y t ∈ ODE.nonnegOrthant (Fin n) :=
  ODE.mem_nonnegOrthant_of_inward hy_cont hy_deriv hy₀
    (fun t ht u z ↦ (hLip t ht).norm_sub_le u z)
    (fun t ht z hz i hzi ↦ hInward t (ht₀.trans_lt ht.1).le z hz i hzi)

/-- **Necessity of the boundary-inward condition**: if from every initial pair `(t₀, y₀)` with
`t₀ ≥ 0` and `y₀ ∈ ODE.nonnegOrthant (Fin n)` there emanates a local curve `y` on `[t₀, t₀ + δ]`
(`δ > 0`) with right derivative `F t₀ y₀` at `t₀` remaining in `ODE.nonnegOrthant (Fin n)`, then
`IsBoundaryInward F` holds. -/
theorem isBoundaryInward_of_nonnegOrthant_invariant {n : ℕ}
    {F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hInv : ∀ t₀ ≥ 0, ∀ y₀ ∈ ODE.nonnegOrthant (Fin n),
      ∃ δ > 0, ∃ y : ℝ → EuclideanSpace ℝ (Fin n),
        y t₀ = y₀ ∧ HasDerivWithinAt y (F t₀ y₀) (Ici t₀) t₀ ∧
        ∀ t ∈ Icc t₀ (t₀ + δ), y t ∈ ODE.nonnegOrthant (Fin n)) :
    IsBoundaryInward F := by
  intro t₀ ht₀ y₀ hy₀ i hy₀i
  obtain ⟨δ, hδ, y, hy_init, hy_deriv, hy_mem⟩ := hInv t₀ ht₀ y₀ hy₀
  have hd_i : HasDerivWithinAt (fun t ↦ y t i) (F t₀ y₀ i) (Ici t₀) t₀ := by
    change HasDerivWithinAt (EuclideanSpace.proj i ∘ y) (EuclideanSpace.proj i (F t₀ y₀))
      (Ici t₀) t₀
    exact (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivWithinAt t₀ hy_deriv
  have htend : Tendsto (slope (fun t ↦ y t i) t₀) (𝓝[>] t₀) (𝓝 (F t₀ y₀ i)) := by
    have hs := hasDerivWithinAt_iff_tendsto_slope.mp hd_i
    have hdiff : Ici t₀ \ {t₀} = Ioi t₀ := by ext x; simp [lt_iff_le_and_ne]
    rwa [hdiff] at hs
  have hev : ∀ᶠ t in 𝓝[>] t₀, 0 ≤ slope (fun s ↦ y s i) t₀ t := by
    filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right t₀ hδ)] with t ht
    rw [slope_def_field, hy_init, hy₀i, sub_zero]
    exact div_nonneg (ODE.mem_nonnegOrthant_iff.mp (hy_mem t ⟨ht.1.le, ht.2.le⟩) i)
      (sub_nonneg.mpr ht.1.le)
  exact ge_of_tendsto htend hev

/-- **Necessary and sufficient condition for forward invariance of `ODE.nonnegOrthant (Fin n)`**:
for a vector field `F` that is continuous in time and uniformly globally Lipschitz in space for
`t ≥ 0`, every solution on `[t₀, T]` (`0 ≤ t₀ ≤ T`) starting in `ODE.nonnegOrthant (Fin n)` remains
in `ODE.nonnegOrthant (Fin n)` if and only if `IsBoundaryInward F`. -/
theorem nonnegOrthant_invariant_iff_isBoundaryInward {n : ℕ}
    {F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hCont : ∀ x, Continuous (fun t ↦ F t x))
    (hLip : ∃ L : ℝ≥0, ∀ t ≥ 0, LipschitzWith L (F t)) :
    (∀ t₀ T : ℝ, 0 ≤ t₀ → t₀ ≤ T → ∀ y : ℝ → EuclideanSpace ℝ (Fin n),
      ContinuousOn y (Icc t₀ T) → y t₀ ∈ ODE.nonnegOrthant (Fin n) →
      (∀ t ∈ Ioo t₀ T, HasDerivAt y (F t (y t)) t) →
      ∀ t ∈ Icc t₀ T, y t ∈ ODE.nonnegOrthant (Fin n)) ↔ IsBoundaryInward F := by
  obtain ⟨L, hL⟩ := hLip
  refine ⟨fun hInv ↦ isBoundaryInward_of_nonnegOrthant_invariant fun t₀ ht₀ y₀ hy₀ ↦ ?_,
    fun hInward t₀ T ht₀ _ y hy_cont hy₀ hy_deriv ↦
      mem_nonnegOrthant_of_isBoundaryInward ht₀ hy_cont hy_deriv hy₀
        (fun t ht ↦ hL t (ht₀.trans_lt ht.1).le) hInward⟩
  have hab : t₀ ≤ t₀ + 1 := by linarith
  obtain ⟨y, hy_cont, hy_t₀, hy_dIcc, hy_dIoo, -, -⟩ :=
    ODE.existsUnique_sol_on_Icc_of_lipschitz hab (fun x ↦ (hCont x).continuousOn)
      (fun t ht ↦ hL t (ht₀.trans ht.1)) y₀
  have hy_dIci : HasDerivWithinAt y (F t₀ y₀) (Ici t₀) t₀ := by
    have hd0 : HasDerivWithinAt y (F t₀ y₀) (Icc t₀ (t₀ + 1)) t₀ := by
      simpa only [hy_t₀] using hy_dIcc t₀ ⟨le_rfl, hab⟩
    exact hd0.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE (lt_add_one t₀))
  exact ⟨1, zero_lt_one, y, hy_t₀, hy_dIci,
    hInv t₀ (t₀ + 1) ht₀ hab y hy_cont (hy_t₀.symm ▸ hy₀) hy_dIoo⟩

/-- Clamping the `i`-th coordinate of a vector in `ODE.nonnegOrthant (Fin n)` to `0` by subtracting
`(w i) • EuclideanSpace.single i 1` stays in `ODE.nonnegOrthant (Fin n)`, vanishes at `i`, and lies
at Euclidean distance `|w i|` from `w`. -/
private theorem sub_single_mem_nonnegOrthant {n : ℕ} {w : EuclideanSpace ℝ (Fin n)}
    (hw : w ∈ ODE.nonnegOrthant (Fin n)) (i : Fin n) :
    w - (w i) • EuclideanSpace.single i (1 : ℝ) ∈ ODE.nonnegOrthant (Fin n) ∧
      (w - (w i) • EuclideanSpace.single i (1 : ℝ)) i = 0 ∧
      ‖w - (w - (w i) • EuclideanSpace.single i (1 : ℝ))‖ = |w i| := by
  refine ⟨fun j ↦ ?_, by simp, ?_⟩
  · by_cases hji : j = i
    · subst hji; simp
    · simp [hji, ODE.mem_nonnegOrthant_iff.mp hw j]
  · rw [sub_sub_cancel, norm_smul, PiLp.norm_single, Real.norm_eq_abs, norm_one, mul_one]

/-- **Zero coordinate persistence**: if `y` is a nonnegative solution of `y'(t) = F(t, y(t))` on
`[0, T]` with spatially Lipschitz `F`, `F t z i = 0` whenever `z ∈ ODE.nonnegOrthant (Fin n)` has
`z i = 0`, and `y 0 i = 0`, then `y t i = 0` for all `t ∈ Icc 0 T`. -/
theorem coord_eq_zero_of_boundary_zero {n : ℕ}
    {F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {L : ℝ≥0} {T : ℝ} {y : ℝ → EuclideanSpace ℝ (Fin n)} {i : Fin n}
    (hy_cont : ContinuousOn y (Icc 0 T))
    (hy_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt y (F t (y t)) t)
    (hy_nonneg : ∀ t ∈ Icc 0 T, y t ∈ ODE.nonnegOrthant (Fin n))
    (hLip : ∀ t ∈ Ioo 0 T, LipschitzWith L (F t))
    (hF0 : ∀ t ∈ Ioo 0 T, ∀ z ∈ ODE.nonnegOrthant (Fin n), z i = 0 → F t z i = 0)
    (hy0 : y 0 i = 0) :
    ∀ t ∈ Icc 0 T, y t i = 0 := by
  let E : ℝ → ℝ := fun t ↦ (y t i) ^ 2
  have hcoord : ContinuousOn (fun t ↦ y t i) (Icc 0 T) :=
    (EuclideanSpace.proj i).continuous.comp_continuousOn hy_cont
  have hE_cont : ContinuousOn E (Icc 0 T) := hcoord.pow 2
  have hE_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt E (2 * y t i * F t (y t) i) t := fun t ht ↦ by
    have hyi : HasDerivAt (fun s ↦ y s i) (F t (y t) i) t := by
      change HasDerivAt (EuclideanSpace.proj i ∘ y) (EuclideanSpace.proj i (F t (y t))) t
      exact (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt t (hy_deriv t ht)
    convert hyi.mul hyi using 1
    · ext s; simp [E, sq]
    · ring
  have hE0 : E 0 = 0 := by simp [E, hy0]
  have hE_ineq : ∀ t ∈ Ioo 0 T, deriv E t ≤ (2 * (L : ℝ)) * E t := fun t ht ↦ by
    rw [(hE_deriv t ht).deriv]
    obtain ⟨hz_mem, hzi, hnorm⟩ :=
      sub_single_mem_nonnegOrthant (hy_nonneg t (Ioo_subset_Icc_self ht)) i
    set z := y t - (y t i) • EuclideanSpace.single i (1 : ℝ)
    have hFi_le : |F t (y t) i| ≤ (L : ℝ) * |y t i| := calc
      |F t (y t) i| = |(F t (y t) - F t z) i| := by
        rw [PiLp.sub_apply, hF0 t ht z hz_mem hzi, sub_zero]
      _ = ‖(F t (y t) - F t z) i‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖F t (y t) - F t z‖ := PiLp.norm_apply_le (F t (y t) - F t z) i
      _ ≤ (L : ℝ) * ‖y t - z‖ := (hLip t ht).norm_sub_le (y t) z
      _ = (L : ℝ) * |y t i| := by rw [hnorm]
    calc 2 * y t i * F t (y t) i
      _ ≤ 2 * |y t i| * |F t (y t) i| := by
          have hprod : y t i * F t (y t) i ≤ |y t i| * |F t (y t) i| := by
            rw [← abs_mul]; exact le_abs_self _
          linarith
      _ ≤ 2 * |y t i| * ((L : ℝ) * |y t i|) :=
          mul_le_mul_of_nonneg_left hFi_le (mul_nonneg zero_le_two (abs_nonneg _))
      _ = (2 * (L : ℝ)) * E t := by
          have hsq : |y t i| * |y t i| = E t := by dsimp only [E]; rw [← sq, sq_abs]
          calc 2 * |y t i| * ((L : ℝ) * |y t i|)
            _ = (2 * (L : ℝ)) * (|y t i| * |y t i|) := by ring
            _ = (2 * (L : ℝ)) * E t := by rw [hsq]
  have hE_zero := TauCeti.eq_zero_on_interval_of_deriv_le_mul hE_cont
    (fun t ht ↦ (hE_deriv t ht).differentiableAt) hE0 (fun _ _ ↦ sq_nonneg _) hE_ineq
  exact fun t ht ↦ sq_eq_zero_iff.mp (hE_zero ht)

/-- Helper proving strict positivity of `y t i` on `[t₀, T]` (`0 ≤ t₀`) from `0 < y t₀ i`. -/
private theorem coord_pos_on_Icc_of_isBoundaryInward {n : ℕ}
    {F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {L : ℝ≥0} {t₀ T : ℝ} {y : ℝ → EuclideanSpace ℝ (Fin n)} {i : Fin n}
    (ht₀ : 0 ≤ t₀)
    (hy_cont : ContinuousOn y (Icc t₀ T))
    (hy_deriv : ∀ t ∈ Ioo t₀ T, HasDerivAt y (F t (y t)) t)
    (hy₀ : y t₀ ∈ ODE.nonnegOrthant (Fin n))
    (hInward : IsBoundaryInward F)
    (hLip : ∀ t ∈ Ioo t₀ T, LipschitzWith L (F t))
    (hy₀i : 0 < y t₀ i) :
    ∀ t ∈ Icc t₀ T, 0 < y t i := by
  have hy_nonneg : ∀ t ∈ Icc t₀ T, y t ∈ ODE.nonnegOrthant (Fin n) :=
    mem_nonnegOrthant_of_isBoundaryInward ht₀ hy_cont hy_deriv hy₀ hLip hInward
  let g : ℝ → ℝ := fun t ↦ Real.exp ((L : ℝ) * t) * y t i
  have hcoord : ContinuousOn (fun t ↦ y t i) (Icc t₀ T) :=
    (EuclideanSpace.proj i).continuous.comp_continuousOn hy_cont
  have hg_cont : ContinuousOn g (Icc t₀ T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hcoord
  have hg_deriv : ∀ t ∈ Ioo t₀ T,
      HasDerivAt g (Real.exp ((L : ℝ) * t) * (F t (y t) i + (L : ℝ) * y t i)) t := fun t ht ↦ by
    have hexp : HasDerivAt (fun s ↦ Real.exp ((L : ℝ) * s))
        (Real.exp ((L : ℝ) * t) * (L : ℝ)) t := by
      simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (L : ℝ)).exp
    have hyi : HasDerivAt (fun s ↦ y s i) (F t (y t) i) t := by
      change HasDerivAt (EuclideanSpace.proj i ∘ y) (EuclideanSpace.proj i (F t (y t))) t
      exact (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt t (hy_deriv t ht)
    convert hexp.mul hyi using 1
    ring
  have hg_nonneg_deriv : ∀ t ∈ interior (Icc t₀ T),
      0 ≤ Real.exp ((L : ℝ) * t) * (F t (y t) i + (L : ℝ) * y t i) := by
    intro t ht
    rw [interior_Icc] at ht
    obtain ⟨hz_mem, hzi, hnorm⟩ :=
      sub_single_mem_nonnegOrthant (hy_nonneg t (Ioo_subset_Icc_self ht)) i
    set z := y t - (y t i) • EuclideanSpace.single i (1 : ℝ)
    have hFz_nonneg : 0 ≤ F t z i := hInward t (ht₀.trans_lt ht.1).le z hz_mem i hzi
    have hyti_nonneg : 0 ≤ y t i :=
      ODE.mem_nonnegOrthant_iff.mp (hy_nonneg t (Ioo_subset_Icc_self ht)) i
    have hdiff_le : F t z i - F t (y t) i ≤ (L : ℝ) * y t i := calc
      F t z i - F t (y t) i ≤ |F t z i - F t (y t) i| := le_abs_self _
      _ = |(F t z - F t (y t)) i| := by rw [PiLp.sub_apply]
      _ = ‖(F t z - F t (y t)) i‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖F t z - F t (y t)‖ := PiLp.norm_apply_le _ i
      _ ≤ (L : ℝ) * ‖z - y t‖ := (hLip t ht).norm_sub_le z (y t)
      _ = (L : ℝ) * y t i := by rw [norm_sub_rev, hnorm, abs_of_nonneg hyti_nonneg]
    exact mul_nonneg (Real.exp_pos _).le (by linarith)
  have hmono : MonotoneOn g (Icc t₀ T) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc t₀ T) hg_cont
      (fun t ht ↦ (hg_deriv t (by simpa only [interior_Icc] using ht)).hasDerivWithinAt)
      hg_nonneg_deriv
  intro t ht
  have hg0_pos : 0 < g t₀ := mul_pos (Real.exp_pos _) hy₀i
  have hgt_pos : 0 < g t := hg0_pos.trans_le (hmono ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1)
  exact pos_of_mul_pos_right hgt_pos (Real.exp_pos _).le

/-- **Strict coordinate positivity**: if `y` is continuous on `Icc 0 T`, solves
`y'(t) = F(t, y(t))` on `Ioo 0 T` with `y 0 ∈ ODE.nonnegOrthant (Fin n)`, `IsBoundaryInward F`,
and spatially Lipschitz `F`, then `0 < y 0 i` implies `0 < y t i` for all `t ∈ Icc 0 T`. -/
theorem coord_pos_of_isBoundaryInward {n : ℕ}
    {F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {L : ℝ≥0} {T : ℝ} {y : ℝ → EuclideanSpace ℝ (Fin n)} {i : Fin n}
    (hy_cont : ContinuousOn y (Icc 0 T))
    (hy_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt y (F t (y t)) t)
    (hy₀ : y 0 ∈ ODE.nonnegOrthant (Fin n))
    (hInward : IsBoundaryInward F)
    (hLip : ∀ t ∈ Ioo 0 T, LipschitzWith L (F t))
    (hy₀i : 0 < y 0 i) :
    ∀ t ∈ Icc 0 T, 0 < y t i :=
  coord_pos_on_Icc_of_isBoundaryInward le_rfl hy_cont hy_deriv hy₀ hInward hLip hy₀i

/-- **Positive invariance of `interior (ODE.nonnegOrthant (Fin n))`**: if `y` solves
`y'(t) = F(t, y(t))` on `[0, T]` with `IsBoundaryInward F` and spatially Lipschitz `F`, then
`y 0 ∈ interior (ODE.nonnegOrthant (Fin n))` implies `y t ∈ interior (ODE.nonnegOrthant (Fin n))`
for all `t ∈ Icc 0 T`. -/
theorem mem_interior_nonnegOrthant_of_isBoundaryInward {n : ℕ}
    {F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {L : ℝ≥0} {T : ℝ} {y : ℝ → EuclideanSpace ℝ (Fin n)}
    (hy_cont : ContinuousOn y (Icc 0 T))
    (hy_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt y (F t (y t)) t)
    (hy₀ : y 0 ∈ interior (ODE.nonnegOrthant (Fin n)))
    (hInward : IsBoundaryInward F)
    (hLip : ∀ t ∈ Ioo 0 T, LipschitzWith L (F t)) :
    ∀ t ∈ Icc 0 T, y t ∈ interior (ODE.nonnegOrthant (Fin n)) := fun t ht ↦
  mem_interior_nonnegOrthant_iff.mpr fun i ↦
    coord_pos_of_isBoundaryInward hy_cont hy_deriv
      (interior_nonnegOrthant_subset_nonnegOrthant n hy₀) hInward hLip
      (mem_interior_nonnegOrthant_iff.mp hy₀ i) t ht

/-- **Immediate entry into strict coordinate positivity on `(0, T]`**: if `y 0 ∈ ODE.nonnegOrthant`
has `y 0 i = 0` and strictly positive boundary derivative `0 < F 0 (y 0) i`, then under
`IsBoundaryInward F` and spatial Lipschitzness, `0 < y t i` holds for every `t ∈ Ioc 0 T`. -/
theorem coord_pos_on_Ioc_of_boundary_pos {n : ℕ}
    {F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {L : ℝ≥0} {T : ℝ} {y : ℝ → EuclideanSpace ℝ (Fin n)} {i : Fin n}
    (hy_cont : ContinuousOn y (Icc 0 T))
    (hy_d0 : HasDerivWithinAt y (F 0 (y 0)) (Ici 0) 0)
    (hy_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt y (F t (y t)) t)
    (hy₀ : y 0 ∈ ODE.nonnegOrthant (Fin n))
    (hy₀i : y 0 i = 0)
    (hF0i : 0 < F 0 (y 0) i)
    (hInward : IsBoundaryInward F)
    (hLip : ∀ t ∈ Ioo 0 T, LipschitzWith L (F t)) :
    ∀ t ∈ Ioc 0 T, 0 < y t i := by
  have hy_nonneg : ∀ t ∈ Icc 0 T, y t ∈ ODE.nonnegOrthant (Fin n) :=
    mem_nonnegOrthant_of_isBoundaryInward le_rfl hy_cont hy_deriv hy₀ hLip hInward
  have hd0_i : HasDerivWithinAt (fun t ↦ y t i) (F 0 (y 0) i) (Ici 0) 0 := by
    change HasDerivWithinAt (EuclideanSpace.proj i ∘ y) (EuclideanSpace.proj i (F 0 (y 0)))
      (Ici 0) 0
    exact (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivWithinAt 0 hy_d0
  have htend : Tendsto (slope (fun t ↦ y t i) 0) (𝓝[>] 0) (𝓝 (F 0 (y 0) i)) := by
    have hs := hasDerivWithinAt_iff_tendsto_slope.mp hd0_i
    have hdiff : Ici (0 : ℝ) \ {0} = Ioi 0 := by ext x; simp [lt_iff_le_and_ne]
    rwa [hdiff] at hs
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < slope (fun t ↦ y t i) 0 s :=
    htend.eventually (Ioi_mem_nhds hF0i)
  obtain ⟨U, hU_nhds, hU_sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hev
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hU_nhds
  intro t ht
  let s : ℝ := min (t / 2) (δ / 2)
  have hs_pos : 0 < s := lt_min (half_pos ht.1) (half_pos hδ)
  have hs_lt_t : s < t := (min_le_left _ _).trans_lt (half_lt_self ht.1)
  have hs_mem_ball : s ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs_pos]
    exact (min_le_right _ _).trans_lt (half_lt_self hδ)
  have hslope_s : 0 < slope (fun r ↦ y r i) 0 s := hU_sub ⟨hball hs_mem_ball, hs_pos⟩
  rw [slope_def_field, sub_zero, hy₀i, sub_zero] at hslope_s
  have hysi : 0 < y s i := by
    have hm := mul_pos hslope_s hs_pos
    rwa [div_mul_cancel₀ _ hs_pos.ne'] at hm
  exact coord_pos_on_Icc_of_isBoundaryInward hs_pos.le
    (hy_cont.mono (Icc_subset_Icc hs_pos.le le_rfl))
    (fun r hr ↦ hy_deriv r ⟨hs_pos.trans hr.1, hr.2⟩)
    (hy_nonneg s ⟨hs_pos.le, hs_lt_t.le.trans ht.2⟩)
    hInward (fun r hr ↦ hLip r ⟨hs_pos.trans hr.1, hr.2⟩) hysi t ⟨hs_lt_t.le, ht.2⟩

/-- **Immediate entry into positivity**: under `0 < T`, `IsBoundaryInward F`, `y 0 i = 0`, and
`0 < F 0 (y 0) i`, there exists `t₀ ∈ Ioo 0 T` such that `0 < y t i` for all `t ∈ Icc t₀ T`. -/
theorem exists_coord_pos_of_boundary_pos {n : ℕ}
    {F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {L : ℝ≥0} {T : ℝ} {y : ℝ → EuclideanSpace ℝ (Fin n)} {i : Fin n} (hT : 0 < T)
    (hy_cont : ContinuousOn y (Icc 0 T))
    (hy_d0 : HasDerivWithinAt y (F 0 (y 0)) (Ici 0) 0)
    (hy_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt y (F t (y t)) t)
    (hy₀ : y 0 ∈ ODE.nonnegOrthant (Fin n))
    (hy₀i : y 0 i = 0)
    (hF0i : 0 < F 0 (y 0) i)
    (hInward : IsBoundaryInward F)
    (hLip : ∀ t ∈ Ioo 0 T, LipschitzWith L (F t)) :
    ∃ t₀ ∈ Ioo 0 T, ∀ t ∈ Icc t₀ T, 0 < y t i :=
  ⟨T / 2, ⟨half_pos hT, half_lt_self hT⟩, fun t ht ↦
    coord_pos_on_Ioc_of_boundary_pos hy_cont hy_d0 hy_deriv hy₀ hy₀i hF0i hInward hLip t
      ⟨(half_pos hT).trans_le ht.1, ht.2⟩⟩

/-! ### Discrete One-Step Trajectories and Unconditional Positivity Preservation -/

/-- The discrete trajectory `y^k` generated by a non-autonomous one-step scheme
`step : ℝ → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)` with step size `h`, initial
state `y₀`, and grid times `t^k = k * h`: `y^0 = y₀` and `y^{k+1} = step h (k * h) y^k`. -/
def nsfdTrajectory {n : ℕ}
    (step : ℝ → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : ℝ) (y₀ : EuclideanSpace ℝ (Fin n)) : ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => y₀
  | k + 1 => step h ((k : ℝ) * h) (nsfdTrajectory step h y₀ k)

/-- Defining recursion formula for `Papers.arxiv_2510_03420.nsfdTrajectory`. -/
theorem nsfdTrajectory_def {n : ℕ}
    (step : ℝ → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : ℝ) (y₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    nsfdTrajectory step h y₀ k =
      Nat.rec y₀ (fun m ym ↦ step h ((m : ℝ) * h) ym) k := by
  induction k with
  | zero => rfl
  | succ m ih => exact congrArg (step h ((m : ℝ) * h)) ih

@[simp, grind =]
theorem nsfdTrajectory_zero {n : ℕ}
    (step : ℝ → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : ℝ) (y₀ : EuclideanSpace ℝ (Fin n)) :
    nsfdTrajectory step h y₀ 0 = y₀ := rfl

@[simp, grind =]
theorem nsfdTrajectory_succ {n : ℕ}
    (step : ℝ → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : ℝ) (y₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    nsfdTrajectory step h y₀ (k + 1) = step h ((k : ℝ) * h) (nsfdTrajectory step h y₀ k) := rfl

/-- A one-step numerical scheme `step` is **positivity-preserving** (unconditionally positive) if
for every initial state `y₀ ∈ interior (ODE.nonnegOrthant (Fin n))`, every step size `h > 0`, and
every step index `k ≥ 1`, the iterate `nsfdTrajectory step h y₀ k` lies in
`interior (ODE.nonnegOrthant (Fin n))`. -/
def IsPositivityPreserving {n : ℕ}
    (step : ℝ → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ y₀ ∈ interior (ODE.nonnegOrthant (Fin n)), ∀ h > 0, ∀ k ≥ 1,
    nsfdTrajectory step h y₀ k ∈ interior (ODE.nonnegOrthant (Fin n))

/-- Defining equality for `Papers.arxiv_2510_03420.IsPositivityPreserving`. -/
theorem isPositivityPreserving_def {n : ℕ}
    (step : ℝ → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsPositivityPreserving step =
      (∀ y₀ ∈ interior (ODE.nonnegOrthant (Fin n)), ∀ h > 0, ∀ k ≥ 1,
        nsfdTrajectory step h y₀ k ∈ interior (ODE.nonnegOrthant (Fin n))) := rfl

@[simp, grind =]
theorem isPositivityPreserving_iff {n : ℕ}
    {step : ℝ → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    IsPositivityPreserving step ↔
      ∀ y₀ ∈ interior (ODE.nonnegOrthant (Fin n)), ∀ h > 0, ∀ k ≥ 1,
        nsfdTrajectory step h y₀ k ∈ interior (ODE.nonnegOrthant (Fin n)) := Iff.rfl

/-- Single-step invariance of `interior (ODE.nonnegOrthant (Fin n))` for `h > 0` and `t ≥ 0`
implies that `nsfdTrajectory step h y₀ k` stays in `interior (ODE.nonnegOrthant (Fin n))` for
every `k : ℕ`. -/
theorem nsfdTrajectory_mem_interior_nonnegOrthant {n : ℕ}
    {step : ℝ → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hstep : ∀ h > 0, ∀ t ≥ 0, ∀ y ∈ interior (ODE.nonnegOrthant (Fin n)),
      step h t y ∈ interior (ODE.nonnegOrthant (Fin n)))
    {y₀ : EuclideanSpace ℝ (Fin n)} (hy₀ : y₀ ∈ interior (ODE.nonnegOrthant (Fin n)))
    {h : ℝ} (hh : 0 < h) (k : ℕ) :
    nsfdTrajectory step h y₀ k ∈ interior (ODE.nonnegOrthant (Fin n)) := by
  induction k with
  | zero => exact hy₀
  | succ m ih => exact hstep h hh ((m : ℝ) * h) (mul_nonneg m.cast_nonneg hh.le) _ ih

/-- Single-step forward invariance of `interior (ODE.nonnegOrthant (Fin n))` for `h > 0` and
`t ≥ 0` implies `IsPositivityPreserving step`. -/
theorem isPositivityPreserving_of_step_mem {n : ℕ}
    {step : ℝ → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hstep : ∀ h > 0, ∀ t ≥ 0, ∀ y ∈ interior (ODE.nonnegOrthant (Fin n)),
      step h t y ∈ interior (ODE.nonnegOrthant (Fin n))) :
    IsPositivityPreserving step :=
  fun _ hy₀ _ hh k _ ↦ nsfdTrajectory_mem_interior_nonnegOrthant hstep hy₀ hh k

end ODEPositivity

/-! ## 3. Production–Destruction Systems -/

section ProductionDestruction

/-- An `n`-dimensional non-autonomous **production–destruction system**
`y_i'(t) = f_i(t, y) - y_i * g_i(t, y)` whose production rates `f i` and per-capita destruction
rates `g i` are nonnegative on `[0, ∞) × interior (ODE.nonnegOrthant (Fin n))`. -/
@[ext]
structure ProductionDestructionSystem (n : ℕ) where
  /-- Production term `f_i(t, y)` for coordinate `i`. -/
  f : Fin n → ℝ → EuclideanSpace ℝ (Fin n) → ℝ
  /-- Per-capita destruction factor `g_i(t, y)` multiplying `y_i` for coordinate `i`. -/
  g : Fin n → ℝ → EuclideanSpace ℝ (Fin n) → ℝ
  /-- Nonnegativity of `f_i(t, y)` for `t ≥ 0` and `y ∈ interior (ODE.nonnegOrthant (Fin n))`. -/
  f_nonneg : ∀ i, ∀ t ≥ 0, ∀ y ∈ interior (ODE.nonnegOrthant (Fin n)), 0 ≤ f i t y
  /-- Nonnegativity of `g_i(t, y)` for `t ≥ 0` and `y ∈ interior (ODE.nonnegOrthant (Fin n))`. -/
  g_nonneg : ∀ i, ∀ t ≥ 0, ∀ y ∈ interior (ODE.nonnegOrthant (Fin n)), 0 ≤ g i t y

namespace ProductionDestructionSystem

/-- The right-hand side vector field `y ↦ (f_i(t, y) - y_i * g_i(t, y))_i` of a
production–destruction system `S`. -/
def rhs {n : ℕ} (S : ProductionDestructionSystem n)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ S.f i t y - y i * S.g i t y)

/-- Defining equality for `ProductionDestructionSystem.rhs`. -/
theorem rhs_def {n : ℕ} (S : ProductionDestructionSystem n)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    S.rhs t y = WithLp.toLp 2 (fun i ↦ S.f i t y - y i * S.g i t y) := rfl

@[simp, grind =]
theorem rhs_apply {n : ℕ} (S : ProductionDestructionSystem n)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    S.rhs t y i = S.f i t y - y i * S.g i t y := rfl

/-- **Cresson–Szafrańska production–destruction decomposition** of an arbitrary non-autonomous
vector field `F` on `interior (ODE.nonnegOrthant (Fin n))`, setting
`f i t y = max (F t y i) 0` and `g i t y = max (-F t y i) 0 / y i`. -/
noncomputable def ofVectorField {n : ℕ}
    (F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    ProductionDestructionSystem n where
  f i t y := max (F t y i) 0
  g i t y := max (-F t y i) 0 / y i
  f_nonneg _ _ _ _ _ := le_max_right _ _
  g_nonneg i _ _ _ hy :=
    div_nonneg (le_max_right _ _) (mem_interior_nonnegOrthant_iff.mp hy i).le

/-- Defining equality for `ProductionDestructionSystem.ofVectorField`. -/
theorem ofVectorField_def {n : ℕ}
    (F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    ofVectorField F =
      { f := fun i t y ↦ max (F t y i) 0
        g := fun i t y ↦ max (-F t y i) 0 / y i
        f_nonneg := fun _ _ _ _ _ ↦ le_max_right _ _
        g_nonneg := fun i _ _ _ hy ↦
          div_nonneg (le_max_right _ _) (mem_interior_nonnegOrthant_iff.mp hy i).le } := rfl

@[simp, grind =]
theorem ofVectorField_f {n : ℕ}
    (F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (i : Fin n) (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    (ofVectorField F).f i t y = max (F t y i) 0 := rfl

@[simp, grind =]
theorem ofVectorField_g {n : ℕ}
    (F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (i : Fin n) (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    (ofVectorField F).g i t y = max (-F t y i) 0 / y i := rfl

/-- On `interior (ODE.nonnegOrthant (Fin n))`, the Cresson–Szafrańska production–destruction system
`ofVectorField F` reproduces `F` identically. -/
theorem rhs_ofVectorField_eq {n : ℕ}
    (F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (t : ℝ) {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ interior (ODE.nonnegOrthant (Fin n))) :
    (ofVectorField F).rhs t y = F t y := by
  ext i
  have hyi : 0 < y i := mem_interior_nonnegOrthant_iff.mp hy i
  rw [rhs_apply, ofVectorField_f, ofVectorField_g, mul_div_cancel₀ _ hyi.ne']
  rcases le_total 0 (F t y i) with hpos | hneg
  · rw [max_eq_left hpos, max_eq_right (neg_nonpos.mpr hpos), sub_zero]
  · rw [max_eq_right hneg, max_eq_left (neg_nonneg.mpr hneg), zero_sub, neg_neg]

/-- **Constant-destruction decomposition** under a linear lower bound
`0 ≤ F t y i + α i * y i`, setting `f i t y = F t y i + α i * y i` and constant `g i t y = α i`. -/
def ofLinearLowerBound {n : ℕ}
    (F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (α : Fin n → ℝ) (hα : ∀ i, 0 ≤ α i)
    (hF : ∀ i, ∀ t ≥ 0, ∀ y ∈ interior (ODE.nonnegOrthant (Fin n)),
      0 ≤ F t y i + α i * y i) :
    ProductionDestructionSystem n where
  f i t y := F t y i + α i * y i
  g i _ _ := α i
  f_nonneg := hF
  g_nonneg i _ _ _ _ := hα i

/-- Defining equality for `ProductionDestructionSystem.ofLinearLowerBound`. -/
theorem ofLinearLowerBound_def {n : ℕ}
    (F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (α : Fin n → ℝ) (hα : ∀ i, 0 ≤ α i)
    (hF : ∀ i, ∀ t ≥ 0, ∀ y ∈ interior (ODE.nonnegOrthant (Fin n)),
      0 ≤ F t y i + α i * y i) :
    ofLinearLowerBound F α hα hF =
      { f := fun i t y ↦ F t y i + α i * y i
        g := fun i _ _ ↦ α i
        f_nonneg := hF
        g_nonneg := fun i _ _ _ _ ↦ hα i } := rfl

@[simp, grind =]
theorem ofLinearLowerBound_f {n : ℕ}
    (F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (α : Fin n → ℝ) (hα : ∀ i, 0 ≤ α i)
    (hF : ∀ i, ∀ t ≥ 0, ∀ y ∈ interior (ODE.nonnegOrthant (Fin n)),
      0 ≤ F t y i + α i * y i)
    (i : Fin n) (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    (ofLinearLowerBound F α hα hF).f i t y = F t y i + α i * y i := rfl

@[simp, grind =]
theorem ofLinearLowerBound_g {n : ℕ}
    (F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (α : Fin n → ℝ) (hα : ∀ i, 0 ≤ α i)
    (hF : ∀ i, ∀ t ≥ 0, ∀ y ∈ interior (ODE.nonnegOrthant (Fin n)),
      0 ≤ F t y i + α i * y i)
    (i : Fin n) (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    (ofLinearLowerBound F α hα hF).g i t y = α i := rfl

/-- The constant-destruction system `ofLinearLowerBound F α hα hF` has right-hand side equal to `F`
everywhere on `ℝ × EuclideanSpace ℝ (Fin n)`. -/
theorem rhs_ofLinearLowerBound_eq {n : ℕ}
    (F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (α : Fin n → ℝ) (hα : ∀ i, 0 ≤ α i)
    (hF : ∀ i, ∀ t ≥ 0, ∀ y ∈ interior (ODE.nonnegOrthant (Fin n)),
      0 ≤ F t y i + α i * y i)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    (ofLinearLowerBound F α hα hF).rhs t y = F t y := by
  ext i; simp only [rhs_apply, ofLinearLowerBound_f, ofLinearLowerBound_g]; ring

end ProductionDestructionSystem

/-- **Existence of a production–destruction representation**: every non-autonomous vector field
`F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)` admits a
`ProductionDestructionSystem n` whose right-hand side agrees with `F` on
`ℝ × interior (ODE.nonnegOrthant (Fin n))`. -/
theorem exists_productionDestructionSystem {n : ℕ}
    (F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    ∃ S : ProductionDestructionSystem n,
      ∀ t : ℝ, ∀ y ∈ interior (ODE.nonnegOrthant (Fin n)), S.rhs t y = F t y :=
  ⟨ProductionDestructionSystem.ofVectorField F, ProductionDestructionSystem.rhs_ofVectorField_eq F⟩

end ProductionDestruction

/-! ## 4. Denominator Functions, Scalar Taylor Helpers, Trajectory Jets, and Decompositions -/

section TaylorAndDenominator

/-- General Lagrange-remainder `IsBigO` bound at `0` for `C^(m + 1)` scalar functions:
`ψ(h) - taylorWithinEval ψ m (uIcc 0 h) 0 h` — which equals
`∑ k ∈ Finset.range (m + 1), ((k ! : ℝ)⁻¹ * h ^ k) * iteratedDeriv k ψ 0` near `0` — is
`=O[𝓝 0] (fun h ↦ h ^ (m + 1))`. -/
private theorem isBigO_pow_succ_sub_taylor_sum {m : ℕ} {ψ : ℝ → ℝ}
    (hψ : ContDiffAt ℝ (m + 1 : ℕ) ψ 0) :
    (fun h ↦ ψ h -
        ∑ k ∈ Finset.range (m + 1), ((k ! : ℝ)⁻¹ * h ^ k) * iteratedDeriv k ψ 0)
      =O[𝓝 0] (fun h ↦ h ^ (m + 1)) := by
  obtain ⟨u, hu_nhds, hu_cd⟩ := hψ.contDiffOn le_rfl (by simp)
  obtain ⟨r, hr, hball_sub⟩ := Metric.mem_nhds_iff.mp hu_nhds
  let δ : ℝ := r / 2
  have hδ : 0 < δ := half_pos hr
  have hIcc_ball : Icc (-δ) δ ⊆ Metric.ball (0 : ℝ) r := fun z hz ↦ by
    dsimp only [δ] at hz
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hIcc_cd : ContDiffOn ℝ (m + 1 : ℕ) ψ (Icc (-δ) δ) :=
    hu_cd.mono (hIcc_ball.trans hball_sub)
  have hcd_at : ∀ z ∈ Icc (-δ) δ, ContDiffAt ℝ (m + 1 : ℕ) ψ z := fun z hz ↦
    (hu_cd.mono hball_sub).contDiffAt (Metric.isOpen_ball.mem_nhds (hIcc_ball hz))
  have hu_diff : UniqueDiffOn ℝ (Icc (-δ) δ) := uniqueDiffOn_Icc (by linarith)
  have hcont_iter : ContinuousOn (iteratedDeriv (m + 1) ψ) (Icc (-δ) δ) :=
    (hIcc_cd.continuousOn_iteratedDerivWithin le_rfl hu_diff).congr fun z hz ↦
      (iteratedDerivWithin_eq_iteratedDeriv hu_diff (hcd_at z hz) hz).symm
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_iter
  rw [Asymptotics.isBigO_iff]
  refine ⟨max M 0 / (m + 1)!, ?_⟩
  filter_upwards [Icc_mem_nhds (neg_lt_zero.mpr hδ) hδ] with h hh
  rcases eq_or_ne h 0 with rfl | hh_ne
  · rw [Finset.sum_range_succ', Finset.sum_eq_zero (fun k _ ↦ by simp)]
    simp [zero_pow (Nat.succ_ne_zero m)]
  · have huIcc_sub : uIcc 0 h ⊆ Icc (-δ) δ := uIcc_subset_Icc ⟨by linarith, by linarith⟩ hh
    obtain ⟨ξ, hξ, hlag⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hh_ne.symm
      (hIcc_cd.mono huIcc_sub)
    have htay_eq : taylorWithinEval ψ m (uIcc 0 h) 0 h =
        ∑ k ∈ Finset.range (m + 1), ((k ! : ℝ)⁻¹ * h ^ k) * iteratedDeriv k ψ 0 := by
      rw [taylor_within_apply]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : (k : ℕ∞ω) ≤ (m + 1 : ℕ) := by
        exact_mod_cast (Finset.mem_range.mp hk).le
      rw [sub_zero, smul_eq_mul,
        iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hh_ne.symm)
          (hψ.of_le hk_le) left_mem_uIcc]
    rw [← htay_eq, hlag, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_mul,
      Nat.abs_cast]
    have hξ_mem : ξ ∈ Icc (-δ) δ := huIcc_sub (Ioo_subset_Icc_self hξ)
    have hM_ξ : |iteratedDeriv (m + 1) ψ ξ| ≤ max M 0 :=
      (Real.norm_eq_abs _ ▸ hM ξ hξ_mem).trans (le_max_left M 0)
    calc |iteratedDeriv (m + 1) ψ ξ| * |h ^ (m + 1)| / ((m + 1)! : ℝ)
      _ ≤ max M 0 * |h ^ (m + 1)| / ((m + 1)! : ℝ) := by gcongr
      _ = max M 0 / ((m + 1)! : ℝ) * |h ^ (m + 1)| := div_mul_eq_mul_div₀ _ _ _ |>.symm

/-- **Second-order scalar Taylor bound at `0`**: if `ContDiffAt ℝ 2 ψ 0`, then
`ψ(h) - (ψ(0) + ψ'(0) * h) = O(h^2)` as `h → 0`. -/
theorem isBigO_pow_two_sub_taylor_one {ψ : ℝ → ℝ} (hψ : ContDiffAt ℝ 2 ψ 0) :
    (fun h ↦ ψ h - (ψ 0 + deriv ψ 0 * h)) =O[𝓝 0] (fun h ↦ h ^ 2) := by
  have h := isBigO_pow_succ_sub_taylor_sum (m := 1) hψ
  refine h.congr' ?_ EventuallyEq.rfl
  refine Eventually.of_forall fun h ↦ ?_
  simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, Nat.factorial_zero,
    Nat.cast_one, inv_one, pow_zero, one_mul, iteratedDeriv_zero, Nat.factorial_one, pow_one,
    iteratedDeriv_one]
  ring

/-- **Third-order scalar Taylor bound at `0`**: if `ContDiffAt ℝ 3 ψ 0`, then
`ψ(h) - (ψ(0) + ψ'(0) * h + (ψ''(0) / 2) * h^2) = O(h^3)` as `h → 0`. -/
theorem isBigO_pow_three_sub_taylor_two {ψ : ℝ → ℝ} (hψ : ContDiffAt ℝ 3 ψ 0) :
    (fun h ↦ ψ h - (ψ 0 + deriv ψ 0 * h + (iteratedDeriv 2 ψ 0 / 2) * h ^ 2))
      =O[𝓝 0] (fun h ↦ h ^ 3) := by
  have h := isBigO_pow_succ_sub_taylor_sum (m := 2) hψ
  refine h.congr' ?_ EventuallyEq.rfl
  refine Eventually.of_forall fun h ↦ ?_
  simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, Nat.factorial_zero,
    Nat.cast_one, inv_one, pow_zero, one_mul, iteratedDeriv_zero, Nat.factorial_one, pow_one,
    iteratedDeriv_one, Nat.factorial_two, Nat.cast_ofNat]
  ring

/-- **Right-hand third-order scalar Taylor bound at `0⁺`**: if `ContDiffAt ℝ 3 ψ 0`, then
`ψ(h) - (ψ(0) + ψ'(0) * h + (ψ''(0) / 2) * h^2) = O(h^3)` along `𝓝[>] 0`. -/
theorem isBigO_pow_three_sub_taylor_two_nhdsGT {ψ : ℝ → ℝ} (hψ : ContDiffAt ℝ 3 ψ 0) :
    (fun h ↦ ψ h - (ψ 0 + deriv ψ 0 * h + (iteratedDeriv 2 ψ 0 / 2) * h ^ 2))
      =O[𝓝[>] 0] (fun h ↦ h ^ 3) :=
  (isBigO_pow_three_sub_taylor_two hψ).mono nhdsWithin_le_nhds

/-- For a `C^2` function `ψ : ℝ → ℝ` at `0`, the right-hand asymptotic condition
`ψ(h) - h = O(h^2)` on `𝓝[>] 0` holds if and only if `ψ(0) = 0` and `deriv ψ 0 = 1`. -/
theorem sub_id_isBigO_sq_nhdsWithin_iff {ψ : ℝ → ℝ} (hψ : ContDiffAt ℝ 2 ψ 0) :
    ((fun h ↦ ψ h - h) =O[𝓝[>] 0] (fun h ↦ h ^ 2)) ↔ ψ 0 = 0 ∧ deriv ψ 0 = 1 := by
  have htay : (fun h ↦ ψ h - (ψ 0 + deriv ψ 0 * h)) =O[𝓝[>] 0] (fun h ↦ h ^ 2) :=
    (isBigO_pow_two_sub_taylor_one hψ).mono nhdsWithin_le_nhds
  constructor
  · intro hO
    have hlin : (fun h ↦ ψ 0 + (deriv ψ 0 - 1) * h) =O[𝓝[>] 0] (fun h ↦ h ^ 2) := by
      refine (hO.sub htay).congr' ?_ EventuallyEq.rfl
      exact Eventually.of_forall fun h ↦ by ring
    have hsq0 : Tendsto (fun h : ℝ ↦ h ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun h : ℝ ↦ h ^ 2) 0 := (continuous_pow 2).continuousAt
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have htend0 : Tendsto (fun h : ℝ ↦ ψ 0 + (deriv ψ 0 - 1) * h) (𝓝[>] 0) (𝓝 0) :=
      hlin.trans_tendsto hsq0
    have htend_val : Tendsto (fun h : ℝ ↦ ψ 0 + (deriv ψ 0 - 1) * h) (𝓝[>] 0) (𝓝 (ψ 0)) := by
      have hc : ContinuousAt (fun h : ℝ ↦ ψ 0 + (deriv ψ 0 - 1) * h) 0 := by fun_prop
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hψ0 : ψ 0 = 0 := tendsto_nhds_unique htend_val htend0
    refine ⟨hψ0, ?_⟩
    have hmul : (fun h ↦ (deriv ψ 0 - 1) * h) =O[𝓝[>] 0] (fun h ↦ h ^ 2) := by
      simpa only [hψ0, zero_add] using hlin
    obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hmul
    have hconst_tend : Tendsto (fun _ : ℝ ↦ |deriv ψ 0 - 1|) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun h : ℝ ↦ |C| * h) ?_ ?_
      · filter_upwards [hC, self_mem_nhdsWithin] with h hh (hh_pos : 0 < h)
        rw [Real.norm_eq_abs, abs_abs]
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hh_pos, sq] at hh
        have hleC : C * (h * h) ≤ |C| * (h * h) :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (mul_nonneg hh_pos.le hh_pos.le)
        have hmul_le : |deriv ψ 0 - 1| * h ≤ (|C| * h) * h := by linarith
        exact le_of_mul_le_mul_right hmul_le hh_pos
      · have hc : ContinuousAt (fun h : ℝ ↦ |C| * h) 0 := by fun_prop
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have habs0 : |deriv ψ 0 - 1| = 0 := tendsto_nhds_unique tendsto_const_nhds hconst_tend
    linarith [abs_eq_zero.mp habs0]
  · rintro ⟨hψ0, hd0⟩
    simpa [hψ0, hd0] using htay

/-- A function `ϕ : ℝ → ℝ → EuclideanSpace ℝ (Fin n) → ℝ` is a **denominator function** on
`[0, ∞) × interior (ODE.nonnegOrthant (Fin n))` if `ϕ h t y > 0` for all `h > 0` and
`ϕ h t y - h = O(h^2)` as `h → 0⁺`. -/
def IsDenominatorFun {n : ℕ} (ϕ : ℝ → ℝ → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  (∀ h > 0, ∀ t ≥ 0, ∀ y ∈ interior (ODE.nonnegOrthant (Fin n)), 0 < ϕ h t y) ∧
    (∀ t ≥ 0, ∀ y ∈ interior (ODE.nonnegOrthant (Fin n)),
      (fun h ↦ ϕ h t y - h) =O[𝓝[>] 0] (fun h ↦ h ^ 2))

/-- Defining equality for `Papers.arxiv_2510_03420.IsDenominatorFun`. -/
theorem isDenominatorFun_def {n : ℕ} (ϕ : ℝ → ℝ → EuclideanSpace ℝ (Fin n) → ℝ) :
    IsDenominatorFun ϕ =
      ((∀ h > 0, ∀ t ≥ 0, ∀ y ∈ interior (ODE.nonnegOrthant (Fin n)), 0 < ϕ h t y) ∧
        (∀ t ≥ 0, ∀ y ∈ interior (ODE.nonnegOrthant (Fin n)),
          (fun h ↦ ϕ h t y - h) =O[𝓝[>] 0] (fun h ↦ h ^ 2))) := rfl

@[simp, grind =]
theorem isDenominatorFun_iff {n : ℕ} {ϕ : ℝ → ℝ → EuclideanSpace ℝ (Fin n) → ℝ} :
    IsDenominatorFun ϕ ↔
      (∀ h > 0, ∀ t ≥ 0, ∀ y ∈ interior (ODE.nonnegOrthant (Fin n)), 0 < ϕ h t y) ∧
        (∀ t ≥ 0, ∀ y ∈ interior (ODE.nonnegOrthant (Fin n)),
          (fun h ↦ ϕ h t y - h) =O[𝓝[>] 0] (fun h ↦ h ^ 2)) := Iff.rfl

/-- Strict positivity `0 < ϕ h t y` of a denominator function for `h > 0`, `t ≥ 0`, and
`y ∈ interior (ODE.nonnegOrthant (Fin n))`. -/
theorem IsDenominatorFun.pos {n : ℕ} {ϕ : ℝ → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hϕ : IsDenominatorFun ϕ) {h t : ℝ} {y : EuclideanSpace ℝ (Fin n)}
    (hh : 0 < h) (ht : 0 ≤ t) (hy : y ∈ interior (ODE.nonnegOrthant (Fin n))) :
    0 < ϕ h t y :=
  hϕ.1 h hh t ht y hy

/-- Nonnegativity `0 ≤ ϕ h t y` of a denominator function for `h > 0`, `t ≥ 0`, and
`y ∈ interior (ODE.nonnegOrthant (Fin n))`. -/
theorem IsDenominatorFun.nonneg {n : ℕ} {ϕ : ℝ → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hϕ : IsDenominatorFun ϕ) {h t : ℝ} {y : EuclideanSpace ℝ (Fin n)}
    (hh : 0 < h) (ht : 0 ≤ t) (hy : y ∈ interior (ODE.nonnegOrthant (Fin n))) :
    0 ≤ ϕ h t y :=
  (hϕ.pos hh ht hy).le

/-- Asymptotic consistency `(fun h ↦ ϕ h t y - h) =O[𝓝[>] 0] (fun h ↦ h ^ 2)` of a denominator
function. -/
theorem IsDenominatorFun.sub_id_isBigO {n : ℕ} {ϕ : ℝ → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hϕ : IsDenominatorFun ϕ) {t : ℝ} {y : EuclideanSpace ℝ (Fin n)}
    (ht : 0 ≤ t) (hy : y ∈ interior (ODE.nonnegOrthant (Fin n))) :
    (fun h ↦ ϕ h t y - h) =O[𝓝[>] 0] (fun h ↦ h ^ 2) :=
  hϕ.2 t ht y hy

/-- Every denominator function `ϕ` that is `C^2` in `h` at `0` vanishes at `h = 0`. -/
theorem IsDenominatorFun.apply_zero {n : ℕ} {ϕ : ℝ → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hϕ : IsDenominatorFun ϕ) {t : ℝ} {y : EuclideanSpace ℝ (Fin n)}
    (ht : 0 ≤ t) (hy : y ∈ interior (ODE.nonnegOrthant (Fin n)))
    (hcd : ContDiffAt ℝ 2 (fun h ↦ ϕ h t y) 0) :
    ϕ 0 t y = 0 :=
  ((sub_id_isBigO_sq_nhdsWithin_iff hcd).mp (hϕ.sub_id_isBigO ht hy)).1

/-- Every denominator function `ϕ` that is `C^2` in `h` at `0` has unit step-size derivative
`deriv (fun h ↦ ϕ h t y) 0 = 1` at `h = 0`. -/
theorem IsDenominatorFun.deriv_zero {n : ℕ} {ϕ : ℝ → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hϕ : IsDenominatorFun ϕ) {t : ℝ} {y : EuclideanSpace ℝ (Fin n)}
    (ht : 0 ≤ t) (hy : y ∈ interior (ODE.nonnegOrthant (Fin n)))
    (hcd : ContDiffAt ℝ 2 (fun h ↦ ϕ h t y) 0) :
    deriv (fun h ↦ ϕ h t y) 0 = 1 :=
  ((sub_id_isBigO_sq_nhdsWithin_iff hcd).mp (hϕ.sub_id_isBigO ht hy)).2

/-- `HasDerivAt` form of `IsDenominatorFun.deriv_zero` at `h = 0`. -/
theorem IsDenominatorFun.hasDerivAt_zero {n : ℕ} {ϕ : ℝ → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hϕ : IsDenominatorFun ϕ) {t : ℝ} {y : EuclideanSpace ℝ (Fin n)}
    (ht : 0 ≤ t) (hy : y ∈ interior (ODE.nonnegOrthant (Fin n)))
    (hcd : ContDiffAt ℝ 2 (fun h ↦ ϕ h t y) 0) :
    HasDerivAt (fun h ↦ ϕ h t y) 1 0 := by
  have hd : DifferentiableAt ℝ (fun h ↦ ϕ h t y) 0 :=
    hcd.differentiableAt (by norm_num)
  exact hϕ.deriv_zero ht hy hcd ▸ hd.hasDerivAt

/-- Equivalence between `IsDenominatorFun ϕ` and pointwise `NumericalAnalysis.IsNsfdDenominator`
on `[0, ∞) × interior (ODE.nonnegOrthant (Fin n))`. -/
theorem isDenominatorFun_iff_forall_isNsfdDenominator {n : ℕ}
    {ϕ : ℝ → ℝ → EuclideanSpace ℝ (Fin n) → ℝ} :
    IsDenominatorFun ϕ ↔
      ∀ t ≥ 0, ∀ y ∈ interior (ODE.nonnegOrthant (Fin n)),
        NumericalAnalysis.IsNsfdDenominator (fun h ↦ ϕ h t y) := by
  rw [isDenominatorFun_iff]
  exact ⟨fun ⟨hpos, hO⟩ t ht y hy ↦ ⟨fun h hh ↦ hpos h hh t ht y hy, hO t ht y hy⟩,
    fun h ↦ ⟨fun h' hh t ht y hy ↦ (h t ht y hy).1 h' hh, fun t ht y hy ↦ (h t ht y hy).2⟩⟩

end TaylorAndDenominator

/-! ### Coordinate Partial Derivatives and Second-Derivative Trajectory Jet -/

section TrajectoryJet

/-- Spatial directional partial derivative `(∂G / ∂y_j)(y)` of `G : EuclideanSpace ℝ (Fin n) → ℝ`
along the `j`-th standard basis vector `EuclideanSpace.single j 1`. -/
noncomputable def coordPartial {n : ℕ} (G : EuclideanSpace ℝ (Fin n) → ℝ) (j : Fin n)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  deriv (fun s : ℝ ↦ G (y + s • EuclideanSpace.single j (1 : ℝ))) 0

/-- Defining equality for `Papers.arxiv_2510_03420.coordPartial`. -/
theorem coordPartial_def {n : ℕ} (G : EuclideanSpace ℝ (Fin n) → ℝ) (j : Fin n)
    (y : EuclideanSpace ℝ (Fin n)) :
    coordPartial G j y =
      deriv (fun s : ℝ ↦ G (y + s • EuclideanSpace.single j (1 : ℝ))) 0 := rfl

/-- Evaluation of `coordPartial G j y` from a directional `HasDerivAt` certificate at `s = 0`. -/
theorem HasDerivAt.coordPartial_eq {n : ℕ} {G : EuclideanSpace ℝ (Fin n) → ℝ} {j : Fin n}
    {y : EuclideanSpace ℝ (Fin n)} {d : ℝ}
    (h : HasDerivAt (fun s : ℝ ↦ G (y + s • EuclideanSpace.single j (1 : ℝ))) d 0) :
    coordPartial G j y = d :=
  h.deriv

/-- When `G` is Fréchet differentiable at `y`, `coordPartial G j y` agrees with
`fderiv ℝ G y (EuclideanSpace.single j 1)`. -/
theorem coordPartial_eq_fderiv {n : ℕ} {G : EuclideanSpace ℝ (Fin n) → ℝ}
    {y : EuclideanSpace ℝ (Fin n)} (hG : DifferentiableAt ℝ G y) (j : Fin n) :
    coordPartial G j y = fderiv ℝ G y (EuclideanSpace.single j (1 : ℝ)) := by
  have hray : HasDerivAt (fun s : ℝ ↦ y + s • EuclideanSpace.single j (1 : ℝ))
      (EuclideanSpace.single j (1 : ℝ)) 0 := by
    simpa only [one_smul] using
      ((hasDerivAt_id' (0 : ℝ)).smul_const (EuclideanSpace.single j (1 : ℝ))).const_add y
  have hG0 : HasFDerivAt G (fderiv ℝ G y)
      (y + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ)) := by
    simpa only [zero_smul, add_zero] using hG.hasFDerivAt
  exact (hG0.comp_hasDerivAt 0 hray).deriv

@[simp, grind =]
theorem coordPartial_zero {n : ℕ} (j : Fin n) (y : EuclideanSpace ℝ (Fin n)) :
    coordPartial (0 : EuclideanSpace ℝ (Fin n) → ℝ) j y = 0 := by
  simp [coordPartial_def]

/-- Coordinate partial derivative of a constant scalar function vanishes. -/
theorem coordPartial_const {n : ℕ} (c : ℝ) (j : Fin n) (y : EuclideanSpace ℝ (Fin n)) :
    coordPartial (fun _ ↦ c) j y = 0 := by
  simp [coordPartial_def]

/-- Coordinate partial derivative of a coordinate projection `z ↦ z i`. -/
theorem coordPartial_proj {n : ℕ} (i j : Fin n) (y : EuclideanSpace ℝ (Fin n)) :
    coordPartial (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) j y = if i = j then 1 else 0 := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj i
  change coordPartial L j y = if i = j then 1 else 0
  rw [coordPartial_eq_fderiv L.differentiableAt, L.fderiv]
  simp [L]

/-- Expansion of `fderiv ℝ G y w` in the standard coordinate basis of `EuclideanSpace ℝ (Fin n)`
when `G` is differentiable at `y`. -/
theorem fderiv_apply_eq_sum_coordPartial {n : ℕ} {G : EuclideanSpace ℝ (Fin n) → ℝ}
    {y : EuclideanSpace ℝ (Fin n)} (hG : DifferentiableAt ℝ G y)
    (w : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ G y w = ∑ j : Fin n, coordPartial G j y * w j := by
  have hw : w = ∑ j : Fin n, w j • EuclideanSpace.single j (1 : ℝ) := by
    ext k; simp [Pi.single_apply]
  conv_lhs => rw [hw]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, smul_eq_mul, coordPartial_eq_fderiv hG j, mul_comm]

/-- The **trajectory second-derivative jet**
`v_i(t, y) = (∂F_i / ∂t)(t, y) + ∑_j (∂F_i / ∂y_j)(t, y) * F_j(t, y)` giving `y_i''(t)` along
solutions of `y'(t) = F(t, y(t))`. -/
noncomputable def trajectoryJet {n : ℕ}
    (F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (i : Fin n) (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  deriv (fun s ↦ F s y i) t + ∑ j : Fin n, coordPartial (fun z ↦ F t z i) j y * F t y j

/-- Defining equality for `Papers.arxiv_2510_03420.trajectoryJet`. -/
theorem trajectoryJet_def {n : ℕ}
    (F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    trajectoryJet F i = fun t y ↦
      deriv (fun s ↦ F s y i) t + ∑ j : Fin n, coordPartial (fun z ↦ F t z i) j y * F t y j := rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2510_03420.trajectoryJet`. -/
theorem trajectoryJet_apply {n : ℕ}
    (F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (i : Fin n) (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    trajectoryJet F i t y =
      deriv (fun s ↦ F s y i) t + ∑ j : Fin n, coordPartial (fun z ↦ F t z i) j y * F t y j := rfl

/-- **Chain rule along an ODE solution**: if `(s, z) ↦ F s z i` is Fréchet differentiable at
`(t, y t)` and `HasDerivAt y (F t (y t)) t`, then `s ↦ F s (y s) i` has derivative
`trajectoryJet F i t (y t)` at `t`. -/
theorem hasDerivAt_rhs_coord_along_sol {n : ℕ}
    {F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {y : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ} {i : Fin n}
    (hF : DifferentiableAt ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ F p.1 p.2 i) (t, y t))
    (hy : HasDerivAt y (F t (y t)) t) :
    HasDerivAt (fun s ↦ F s (y s) i) (trajectoryJet F i t (y t)) t := by
  let Φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun p ↦ F p.1 p.2 i
  let L := fderiv ℝ Φ (t, y t)
  have hΦ : HasFDerivAt Φ L (t, y t) := hF.hasFDerivAt
  have hcurve : HasDerivAt (fun s ↦ Φ (s, y s)) (L (1, F t (y t))) t := by
    change HasDerivAt (Φ ∘ fun s ↦ (s, y s)) (L (1, F t (y t))) t
    exact hΦ.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk hy)
  have ht_part : deriv (fun s ↦ F s (y t) i) t = L (1, 0) := by
    have hd : HasDerivAt (Φ ∘ fun s ↦ (s, y t)) (L (1, 0)) t :=
      hΦ.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (y t)))
    exact hd.deriv
  have hy_part : ∀ j : Fin n,
      coordPartial (fun z ↦ F t z i) j (y t) = L (0, EuclideanSpace.single j (1 : ℝ)) :=
    fun j ↦ by
      have hray : HasDerivAt (fun r : ℝ ↦ (t, y t + r • EuclideanSpace.single j (1 : ℝ)))
          (0, EuclideanSpace.single j (1 : ℝ)) 0 := by
        refine (hasDerivAt_const (0 : ℝ) t).prodMk ?_
        simpa only [one_smul] using
          ((hasDerivAt_id' (0 : ℝ)).smul_const (EuclideanSpace.single j (1 : ℝ))).const_add (y t)
      have hΦ0 : HasFDerivAt Φ L (t, y t + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ)) := by
        simpa only [zero_smul, add_zero] using hΦ
      exact (hΦ0.comp_hasDerivAt 0 hray).deriv
  have hdecomp : (1, F t (y t)) =
      ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin n))) +
        ∑ j : Fin n, F t (y t) j • ((0 : ℝ), EuclideanSpace.single j (1 : ℝ)) := by
    ext
    · simp [Prod.fst_sum]
    · simp [Prod.snd_sum, Pi.single_apply]
  have hL_eq : L (1, F t (y t)) = trajectoryJet F i t (y t) := by
    rw [hdecomp, map_add, map_sum, trajectoryJet_apply, ht_part]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul, hy_part j, mul_comm]
  exact hL_eq ▸ hcurve

/-- **Third-order coordinate Taylor expansion along an ODE solution**: if `s ↦ y s i` is `C^3` at
`t`, `y` solves `y'(s) = F(s, y(s))` in a neighborhood of `t`, and `(s, z) ↦ F s z i` is
differentiable at `(t, y t)`, then
`y(t + h)_i - (y(t)_i + F_i(t, y(t)) h + (v_i(t, y(t)) / 2) h^2) = O(h^3)` as `h → 0`. -/
theorem ode_coord_taylor_order_three {n : ℕ}
    {F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {y : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ} {i : Fin n}
    (hy_cd : ContDiffAt ℝ 3 (fun s ↦ y s i) t)
    (hy_sol : ∀ᶠ s in 𝓝 t, HasDerivAt y (F s (y s)) s)
    (hF_diff : DifferentiableAt ℝ
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ F p.1 p.2 i) (t, y t)) :
    (fun h ↦ y (t + h) i -
        (y t i + F t (y t) i * h + (trajectoryJet F i t (y t) / 2) * h ^ 2))
      =O[𝓝 0] (fun h ↦ h ^ 3) := by
  let ψ : ℝ → ℝ := fun h ↦ y (t + h) i
  have hshift_cd : ContDiffAt ℝ 3 (fun h : ℝ ↦ t + h) 0 :=
    (contDiff_const.add contDiff_id).contDiffAt
  have hψ_cd : ContDiffAt ℝ 3 ψ 0 := by
    have ht0 : t + (0 : ℝ) = t := add_zero t
    exact (ht0 ▸ hy_cd).comp 0 hshift_cd
  have hshift_tend : Tendsto (fun h : ℝ ↦ t + h) (𝓝 0) (𝓝 t) := by
    have hc : Continuous (fun h : ℝ ↦ t + h) := continuous_const.add continuous_id
    simpa only [add_zero] using (hc.continuousAt (x := (0 : ℝ))).tendsto
  have hψ_deriv_ev : ∀ᶠ h in 𝓝 0, HasDerivAt ψ (F (t + h) (y (t + h)) i) h := by
    filter_upwards [hshift_tend.eventually hy_sol] with h hh
    have hhi : HasDerivAt (fun s ↦ y s i) (F (t + h) (y (t + h)) i) (t + h) := by
      change HasDerivAt (EuclideanSpace.proj i ∘ y)
        (EuclideanSpace.proj i (F (t + h) (y (t + h)))) (t + h)
      exact (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt (t + h) hh
    have hsh : HasDerivAt (fun r : ℝ ↦ t + r) 1 h := (hasDerivAt_id' h).const_add t
    simpa only [Function.comp_def, mul_one] using hhi.comp h hsh
  have hd1 : deriv ψ 0 = F t (y t) i := by
    simpa only [add_zero] using (hψ_deriv_ev.self_of_nhds).deriv
  have hd_eq : deriv ψ =ᶠ[𝓝 0] fun h ↦ F (t + h) (y (t + h)) i :=
    hψ_deriv_ev.mono fun _ hh ↦ hh.deriv
  have hd2 : iteratedDeriv 2 ψ 0 = trajectoryJet F i t (y t) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hd_eq.deriv_eq]
    have hjet : HasDerivAt (fun s ↦ F s (y s) i) (trajectoryJet F i t (y t)) (t + (0 : ℝ)) := by
      simpa only [add_zero] using hasDerivAt_rhs_coord_along_sol hF_diff hy_sol.self_of_nhds
    have hsh0 : HasDerivAt (fun h : ℝ ↦ t + h) 1 0 := (hasDerivAt_id' (0 : ℝ)).const_add t
    have hcomp : HasDerivAt (fun h : ℝ ↦ F (t + h) (y (t + h)) i)
        (trajectoryJet F i t (y t)) 0 := by
      simpa only [Function.comp_def, add_zero, mul_one] using hjet.comp 0 hsh0
    exact hcomp.deriv
  have hψ0 : ψ 0 = y t i := by simp [ψ]
  simpa only [ψ, hψ0, hd1, hd2] using isBigO_pow_three_sub_taylor_two hψ_cd

/-- Right-hand (`𝓝[>] 0`) specialization of `ode_coord_taylor_order_three`. -/
theorem ode_coord_taylor_order_three_nhdsGT {n : ℕ}
    {F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {y : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ} {i : Fin n}
    (hy_cd : ContDiffAt ℝ 3 (fun s ↦ y s i) t)
    (hy_sol : ∀ᶠ s in 𝓝 t, HasDerivAt y (F s (y s)) s)
    (hF_diff : DifferentiableAt ℝ
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ F p.1 p.2 i) (t, y t)) :
    (fun h ↦ y (t + h) i -
        (y t i + F t (y t) i * h + (trajectoryJet F i t (y t) / 2) * h ^ 2))
      =O[𝓝[>] 0] (fun h ↦ h ^ 3) :=
  (ode_coord_taylor_order_three hy_cd hy_sol hF_diff).mono nhdsWithin_le_nhds

end TrajectoryJet

/-! ### Nonnegative Function Decompositions `\mathcal{D}(u)` -/

section NonnegDecomposition

/-- The set `\mathcal{D}(u)` of **nonnegative decompositions** of `u : Ω → ℝ` on a domain
`S : Set Ω`, consisting of pairs `(u₊, u₋)` of functions `Ω → ℝ` that are nonnegative on `S` and
satisfy `u₊ x - u₋ x = u x` for all `x ∈ S`. -/
def NonnegDecomposition {Ω : Type*} (S : Set Ω) (u : Ω → ℝ) : Set ((Ω → ℝ) × (Ω → ℝ)) :=
  {p | (∀ x ∈ S, 0 ≤ p.1 x) ∧ (∀ x ∈ S, 0 ≤ p.2 x) ∧ (∀ x ∈ S, p.1 x - p.2 x = u x)}

/-- Defining equality for `Papers.arxiv_2510_03420.NonnegDecomposition`. -/
theorem nonnegDecomposition_def {Ω : Type*} (S : Set Ω) (u : Ω → ℝ) :
    NonnegDecomposition S u =
      {p | (∀ x ∈ S, 0 ≤ p.1 x) ∧ (∀ x ∈ S, 0 ≤ p.2 x) ∧ (∀ x ∈ S, p.1 x - p.2 x = u x)} := rfl

@[simp, grind =]
theorem mem_nonnegDecomposition_iff {Ω : Type*} {S : Set Ω} {u : Ω → ℝ}
    {p : (Ω → ℝ) × (Ω → ℝ)} :
    p ∈ NonnegDecomposition S u ↔
      (∀ x ∈ S, 0 ≤ p.1 x) ∧ (∀ x ∈ S, 0 ≤ p.2 x) ∧ (∀ x ∈ S, p.1 x - p.2 x = u x) := Iff.rfl

/-- Canonical absolute-value nonnegative decomposition `((u + |u|) / 2, -(u - |u|) / 2)`. -/
noncomputable def absNonnegDecomp {Ω : Type*} (u : Ω → ℝ) : (Ω → ℝ) × (Ω → ℝ) :=
  (fun x ↦ (u x + |u x|) / 2, fun x ↦ -(u x - |u x|) / 2)

/-- Defining equality for `Papers.arxiv_2510_03420.absNonnegDecomp`. -/
theorem absNonnegDecomp_def {Ω : Type*} (u : Ω → ℝ) :
    absNonnegDecomp u = (fun x ↦ (u x + |u x|) / 2, fun x ↦ -(u x - |u x|) / 2) := rfl

@[simp, grind =]
theorem absNonnegDecomp_fst_apply {Ω : Type*} (u : Ω → ℝ) (x : Ω) :
    (absNonnegDecomp u).1 x = (u x + |u x|) / 2 := rfl

@[simp, grind =]
theorem absNonnegDecomp_snd_apply {Ω : Type*} (u : Ω → ℝ) (x : Ω) :
    (absNonnegDecomp u).2 x = -(u x - |u x|) / 2 := rfl

/-- `absNonnegDecomp u` belongs to `NonnegDecomposition S u` for every `S` and every real-valued
function `u : Ω → ℝ`. -/
theorem absNonnegDecomp_mem_nonnegDecomposition {Ω : Type*} (S : Set Ω) (u : Ω → ℝ) :
    absNonnegDecomp u ∈ NonnegDecomposition S u :=
  ⟨fun x _ ↦ by rw [absNonnegDecomp_fst_apply]; linarith [neg_abs_le (u x)],
    fun x _ ↦ by rw [absNonnegDecomp_snd_apply]; linarith [le_abs_self (u x)],
    fun x _ ↦ by simp only [absNonnegDecomp_fst_apply, absNonnegDecomp_snd_apply]; ring⟩

/-- Smooth quadratic nonnegative decomposition `(u^2 + 1 + u, u^2 + 1)`. -/
def quadNonnegDecomp {Ω : Type*} (u : Ω → ℝ) : (Ω → ℝ) × (Ω → ℝ) :=
  (fun x ↦ u x ^ 2 + 1 + u x, fun x ↦ u x ^ 2 + 1)

/-- Defining equality for `Papers.arxiv_2510_03420.quadNonnegDecomp`. -/
theorem quadNonnegDecomp_def {Ω : Type*} (u : Ω → ℝ) :
    quadNonnegDecomp u = (fun x ↦ u x ^ 2 + 1 + u x, fun x ↦ u x ^ 2 + 1) := rfl

@[simp, grind =]
theorem quadNonnegDecomp_fst_apply {Ω : Type*} (u : Ω → ℝ) (x : Ω) :
    (quadNonnegDecomp u).1 x = u x ^ 2 + 1 + u x := rfl

@[simp, grind =]
theorem quadNonnegDecomp_snd_apply {Ω : Type*} (u : Ω → ℝ) (x : Ω) :
    (quadNonnegDecomp u).2 x = u x ^ 2 + 1 := rfl

/-- `quadNonnegDecomp u` belongs to `NonnegDecomposition S u` for every `S` and every real-valued
function `u : Ω → ℝ`, since `u(x)^2 + 1 + u(x) = (u(x) + 1/2)^2 + 3/4 > 0`. -/
theorem quadNonnegDecomp_mem_nonnegDecomposition {Ω : Type*} (S : Set Ω) (u : Ω → ℝ) :
    quadNonnegDecomp u ∈ NonnegDecomposition S u :=
  ⟨fun x _ ↦ by dsimp [quadNonnegDecomp]; nlinarith [sq_nonneg (u x + 1 / 2)],
    fun x _ ↦ by dsimp [quadNonnegDecomp]; positivity,
    fun x _ ↦ by simp only [quadNonnegDecomp_fst_apply, quadNonnegDecomp_snd_apply]; ring⟩

/-- Exponential nonnegative decomposition `(e^u + u, e^u)` for functions nonnegative on `S`. -/
noncomputable def expNonnegDecomp {Ω : Type*} (u : Ω → ℝ) : (Ω → ℝ) × (Ω → ℝ) :=
  (fun x ↦ Real.exp (u x) + u x, fun x ↦ Real.exp (u x))

/-- Defining equality for `Papers.arxiv_2510_03420.expNonnegDecomp`. -/
theorem expNonnegDecomp_def {Ω : Type*} (u : Ω → ℝ) :
    expNonnegDecomp u = (fun x ↦ Real.exp (u x) + u x, fun x ↦ Real.exp (u x)) := rfl

@[simp, grind =]
theorem expNonnegDecomp_fst_apply {Ω : Type*} (u : Ω → ℝ) (x : Ω) :
    (expNonnegDecomp u).1 x = Real.exp (u x) + u x := rfl

@[simp, grind =]
theorem expNonnegDecomp_snd_apply {Ω : Type*} (u : Ω → ℝ) (x : Ω) :
    (expNonnegDecomp u).2 x = Real.exp (u x) := rfl

/-- Whenever `0 ≤ u x` for all `x ∈ S`, `expNonnegDecomp u` belongs to `NonnegDecomposition S u`. -/
theorem expNonnegDecomp_mem_nonnegDecomposition {Ω : Type*} {S : Set Ω} {u : Ω → ℝ}
    (hu : ∀ x ∈ S, 0 ≤ u x) :
    expNonnegDecomp u ∈ NonnegDecomposition S u :=
  ⟨fun x hx ↦ add_nonneg (Real.exp_pos _).le (hu x hx),
    fun _ _ ↦ (Real.exp_pos _).le,
    fun x _ ↦ by simp only [expNonnegDecomp_fst_apply, expNonnegDecomp_snd_apply]; ring⟩

/-- The constant function `u ≡ -1` shows that `expNonnegDecomp u` does not belong to
`NonnegDecomposition S u` without a lower bound on `u` (since `e^{-1} - 1 < 0`). -/
theorem expNonnegDecomp_neg_one_notMem :
    expNonnegDecomp (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (-1 : ℝ)) ∉
      NonnegDecomposition (interior (ODE.nonnegOrthant (Fin 2)))
        (fun _ ↦ (-1 : ℝ)) := by
  intro hmem
  let y₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  have hy₀ : y₀ ∈ interior (ODE.nonnegOrthant (Fin 2)) :=
    mem_interior_nonnegOrthant_iff.mpr fun _ ↦ zero_lt_one
  have h1 : 0 ≤ Real.exp (-1 : ℝ) + (-1 : ℝ) :=
    (mem_nonnegDecomposition_iff.mp hmem).1 y₀ hy₀
  have hexp_lt : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  linarith

/-- For every domain `S : Set Ω` and every real-valued function `u : Ω → ℝ`, the set
`NonnegDecomposition S u` is nonempty. -/
theorem nonnegDecomposition_nonempty {Ω : Type*} (S : Set Ω) (u : Ω → ℝ) :
    (NonnegDecomposition S u).Nonempty :=
  ⟨absNonnegDecomp u, absNonnegDecomp_mem_nonnegDecomposition S u⟩

end NonnegDecomposition

end Papers.arxiv_2510_03420
