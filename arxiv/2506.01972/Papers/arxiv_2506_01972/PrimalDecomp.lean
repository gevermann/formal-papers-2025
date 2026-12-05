module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziye Jia, Can Cui, Chao Dong, Qihui Wu,
   Zhuang Ling, Dusit Niyato, Zhu Han, "Distributionally Robust Optimization for Aerial
   Multi-access Edge Computing via Cooperation of UAVs and HAPs", arXiv:2506.01972 (v1),
   https://arxiv.org/abs/2506.01972v1, DOI: https://doi.org/10.1109/TMC.2025.3571023. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_01972.TaylorMisocp

/-!
# Primal Decomposition of Problem P2 into Subproblems P3 and P4

Formalization of Section IV-C of `arXiv:2506.01972v1`:
- Primal decomposition of the MISOCP problem **P2** into the continuous resource allocation SOCP
  subproblem **P3** (`IsP3Feasible`) and the binary offloading master problem **P4**
  (`IsP4Feasible`, `IsOffloadingStructureFeasible`), proving exact joint feasibility equivalence;
- Guarded infimum decomposition `p2OptimalValue_eq_sInf_p3OptimalValue` (quantifying over
  structurally admissible matrices `lam` that admit a **P3**-feasible allocation, preventing
  totalized `sInf ∅ = 0` artifacts) and lower-boundedness `bddBelow_p2OptimalSet`;
- Joint convexity of the **P3** SOCP feasible set (`convex_setOf_isP3Feasible`) via sublevel sets
  of quadratic energy bounds, affine constraints, and linear preimages of
  `ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 3))`, together with convexity of the **P3**
  objective (`convexOn_totalSystemEnergy_freq`, `convexOn_totalSystemEnergy_p3`) and monotone
  alternating descent (`alternating_p3_p4_energy_nonincreasing`).

## Main declarations

- `Papers.arxiv_2506_01972.IsOffloadingStructureFeasible`,
  `Papers.arxiv_2506_01972.IsP3Feasible`, `Papers.arxiv_2506_01972.IsP4Feasible`,
  `Papers.arxiv_2506_01972.isP2Feasible_iff_isOffloadingStructureFeasible_and_isP3Feasible`,
  `Papers.arxiv_2506_01972.isP2Feasible_iff_isP3Feasible_and_isP4Feasible`: feasibility
  decomposition of **P2** into **P3** and **P4**.
- `Papers.arxiv_2506_01972.p2OptimalValue`, `Papers.arxiv_2506_01972.p3OptimalValue`,
  `Papers.arxiv_2506_01972.bddBelow_p2OptimalSet`,
  `Papers.arxiv_2506_01972.p2OptimalValue_eq_sInf_p3OptimalValue`,
  `Papers.arxiv_2506_01972.p3OptimalValue_le_totalSystemEnergy`,
  `Papers.arxiv_2506_01972.alternating_p3_p4_energy_nonincreasing`: infimum decomposition and
  alternating descent.
- `Papers.arxiv_2506_01972.convexOn_uavProjectedEnergy_freq`,
  `Papers.arxiv_2506_01972.convexOn_hapTotalEnergy_freq`,
  `Papers.arxiv_2506_01972.convexOn_totalSystemEnergy_freq`,
  `Papers.arxiv_2506_01972.convex_setOf_isP3Feasible`,
  `Papers.arxiv_2506_01972.convexOn_totalSystemEnergy_p3`: joint SOCP convexity of **P3**.

## Source correspondence

- `final.tex`, Section IV-C, Problems
  **P3** and **P4**.

## Formalization Notes

None in Section IV-C.
-/

public section

namespace Papers.arxiv_2506_01972

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal

section PrimalDecomposition

variable {M N : ℕ}

/-- Structural feasibility constraints depending solely on the offloading matrix `lam` in the
primal decomposition of **P2**: flow conservation, binary integrality, and HAP capacity `H`. -/
def IsOffloadingStructureFeasible (δ lam : Fin M → Fin N → ℝ) (H : ℝ) : Prop :=
  IsFlowConserved δ lam ∧ IsBinaryMatrix lam ∧ IsHapCapacityFeasible lam H

/-- Definitional unfolding of `IsOffloadingStructureFeasible`. -/
theorem isOffloadingStructureFeasible_def (δ lam : Fin M → Fin N → ℝ) (H : ℝ) :
    IsOffloadingStructureFeasible δ lam H ↔
      IsFlowConserved δ lam ∧ IsBinaryMatrix lam ∧ IsHapCapacityFeasible lam H := Iff.rfl

@[simp, grind =]
theorem isOffloadingStructureFeasible_iff {δ lam : Fin M → Fin N → ℝ} {H : ℝ} :
    IsOffloadingStructureFeasible δ lam H ↔
      IsFlowConserved δ lam ∧ IsBinaryMatrix lam ∧ IsHapCapacityFeasible lam H := Iff.rfl

/-- Feasibility predicate for continuous resource-allocation SOCP Subproblem **P3** over
`(f, β, e, q, z, s)` when the offloading decision `lam` is fixed. -/
def IsP3Feasible (B_u p_u n_0 p_h ε_h F_max_h E_max_h : ℝ)
    (gBar_u : Fin M → ℝ) (r_h ε_uav F_max_uav E_max_uav : Fin N → ℝ)
    (c L T_max α μ σ : Fin M → ℝ)
    (δ lam : Fin M → Fin N → ℝ) (f β e q z s : Fin M → ℝ) : Prop :=
  (∀ n, uavProjectedEnergy p_h δ lam ε_uav r_h c L f n ≤ E_max_uav n) ∧
  hapTotalEnergy lam ε_h c L f ≤ E_max_h ∧
  (∀ m, 0 ≤ f m) ∧
  IsUavFreqFeasible δ lam f F_max_uav ∧
  IsHapFreqFeasible lam f F_max_h ∧
  (∀ m, IsMisocpDelayFeasible B_u p_u n_0 gBar_u lam r_h c L f T_max α μ σ β e q z s m)

/-- Definitional unfolding of `IsP3Feasible`. -/
theorem isP3Feasible_def (B_u p_u n_0 p_h ε_h F_max_h E_max_h : ℝ)
    (gBar_u : Fin M → ℝ) (r_h ε_uav F_max_uav E_max_uav : Fin N → ℝ)
    (c L T_max α μ σ : Fin M → ℝ)
    (δ lam : Fin M → Fin N → ℝ) (f β e q z s : Fin M → ℝ) :
    IsP3Feasible B_u p_u n_0 p_h ε_h F_max_h E_max_h gBar_u r_h ε_uav F_max_uav E_max_uav
        c L T_max α μ σ δ lam f β e q z s ↔
      (∀ n, uavProjectedEnergy p_h δ lam ε_uav r_h c L f n ≤ E_max_uav n) ∧
      hapTotalEnergy lam ε_h c L f ≤ E_max_h ∧
      (∀ m, 0 ≤ f m) ∧
      IsUavFreqFeasible δ lam f F_max_uav ∧
      IsHapFreqFeasible lam f F_max_h ∧
      (∀ m, IsMisocpDelayFeasible B_u p_u n_0 gBar_u lam r_h c L f T_max α μ σ β e q z s m) :=
  Iff.rfl

/-- Feasibility predicate for binary offloading Subproblem **P4** over `lam` when the continuous
variables `(f, β, e, q, z, s)` are fixed. -/
def IsP4Feasible (B_u p_u n_0 p_h ε_h F_max_h E_max_h H : ℝ)
    (gBar_u : Fin M → ℝ) (r_h ε_uav F_max_uav E_max_uav : Fin N → ℝ)
    (c L T_max α μ σ : Fin M → ℝ)
    (δ lam : Fin M → Fin N → ℝ) (f β e q z s : Fin M → ℝ) : Prop :=
  IsFlowConserved δ lam ∧
  (∀ n, uavProjectedEnergy p_h δ lam ε_uav r_h c L f n ≤ E_max_uav n) ∧
  hapTotalEnergy lam ε_h c L f ≤ E_max_h ∧
  IsBinaryMatrix lam ∧
  IsHapCapacityFeasible lam H ∧
  IsUavFreqFeasible δ lam f F_max_uav ∧
  IsHapFreqFeasible lam f F_max_h ∧
  (∀ m, IsMisocpDelayFeasible B_u p_u n_0 gBar_u lam r_h c L f T_max α μ σ β e q z s m)

/-- Definitional unfolding of `IsP4Feasible`. -/
theorem isP4Feasible_def (B_u p_u n_0 p_h ε_h F_max_h E_max_h H : ℝ)
    (gBar_u : Fin M → ℝ) (r_h ε_uav F_max_uav E_max_uav : Fin N → ℝ)
    (c L T_max α μ σ : Fin M → ℝ)
    (δ lam : Fin M → Fin N → ℝ) (f β e q z s : Fin M → ℝ) :
    IsP4Feasible B_u p_u n_0 p_h ε_h F_max_h E_max_h H gBar_u r_h ε_uav F_max_uav E_max_uav
        c L T_max α μ σ δ lam f β e q z s ↔
      IsFlowConserved δ lam ∧
      (∀ n, uavProjectedEnergy p_h δ lam ε_uav r_h c L f n ≤ E_max_uav n) ∧
      hapTotalEnergy lam ε_h c L f ≤ E_max_h ∧
      IsBinaryMatrix lam ∧
      IsHapCapacityFeasible lam H ∧
      IsUavFreqFeasible δ lam f F_max_uav ∧
      IsHapFreqFeasible lam f F_max_h ∧
      (∀ m, IsMisocpDelayFeasible B_u p_u n_0 gBar_u lam r_h c L f T_max α μ σ β e q z s m) :=
  Iff.rfl

/-- Primal decomposition of **P2** into structural offloading feasibility (`lam`) and continuous
subproblem **P3** feasibility `(f, β, e, q, z, s)`. -/
theorem isP2Feasible_iff_isOffloadingStructureFeasible_and_isP3Feasible
    (B_u p_u n_0 p_h ε_h F_max_h E_max_h H : ℝ)
    (gBar_u : Fin M → ℝ) (r_h ε_uav F_max_uav E_max_uav : Fin N → ℝ)
    (c L T_max α μ σ : Fin M → ℝ)
    (δ lam : Fin M → Fin N → ℝ) (f β e q z s : Fin M → ℝ) :
    IsP2Feasible B_u p_u n_0 p_h ε_h F_max_h E_max_h H gBar_u r_h ε_uav F_max_uav E_max_uav
        c L T_max α μ σ δ lam f β e q z s ↔
      IsOffloadingStructureFeasible δ lam H ∧
      IsP3Feasible B_u p_u n_0 p_h ε_h F_max_h E_max_h gBar_u r_h ε_uav F_max_uav E_max_uav
        c L T_max α μ σ δ lam f β e q z s := by
  simp only [isP2Feasible_def, isOffloadingStructureFeasible_def, isP3Feasible_def]
  tauto

/-- Exact primal decomposition equivalence between Problem **P2** and Subproblems **P3** and
**P4**: a joint tuple `(lam, f, β, e, q, z, s)` is feasible for **P2** if and only if
`(f, β, e, q, z, s)` is feasible for **P3** at `lam` and `lam` is feasible for **P4** at
`(f, β, e, q, z, s)`. -/
theorem isP2Feasible_iff_isP3Feasible_and_isP4Feasible
    (B_u p_u n_0 p_h ε_h F_max_h E_max_h H : ℝ)
    (gBar_u : Fin M → ℝ) (r_h ε_uav F_max_uav E_max_uav : Fin N → ℝ)
    (c L T_max α μ σ : Fin M → ℝ)
    (δ lam : Fin M → Fin N → ℝ) (f β e q z s : Fin M → ℝ) :
    IsP2Feasible B_u p_u n_0 p_h ε_h F_max_h E_max_h H gBar_u r_h ε_uav F_max_uav E_max_uav
        c L T_max α μ σ δ lam f β e q z s ↔
      IsP3Feasible B_u p_u n_0 p_h ε_h F_max_h E_max_h gBar_u r_h ε_uav F_max_uav E_max_uav
        c L T_max α μ σ δ lam f β e q z s ∧
      IsP4Feasible B_u p_u n_0 p_h ε_h F_max_h E_max_h H gBar_u r_h ε_uav F_max_uav E_max_uav
        c L T_max α μ σ δ lam f β e q z s := by
  simp only [isP2Feasible_def, isP3Feasible_def, isP4Feasible_def]
  tauto

/-- Optimal value (infimum) of Problem **P2**. -/
noncomputable def p2OptimalValue (B_u p_u n_0 p_h ε_h F_max_h E_max_h H : ℝ)
    (gBar_u : Fin M → ℝ) (r_h ε_uav F_max_uav E_max_uav : Fin N → ℝ)
    (c L T_max α μ σ : Fin M → ℝ) (δ : Fin M → Fin N → ℝ) : ℝ :=
  sInf {val : ℝ | ∃ (lam : Fin M → Fin N → ℝ) (f β e q z s : Fin M → ℝ),
    IsP2Feasible B_u p_u n_0 p_h ε_h F_max_h E_max_h H gBar_u r_h ε_uav F_max_uav E_max_uav
      c L T_max α μ σ δ lam f β e q z s ∧
    val = totalSystemEnergy p_h δ lam ε_uav ε_h r_h c L f}

/-- Definitional unfolding of `p2OptimalValue`. -/
theorem p2OptimalValue_def (B_u p_u n_0 p_h ε_h F_max_h E_max_h H : ℝ)
    (gBar_u : Fin M → ℝ) (r_h ε_uav F_max_uav E_max_uav : Fin N → ℝ)
    (c L T_max α μ σ : Fin M → ℝ) (δ : Fin M → Fin N → ℝ) :
    p2OptimalValue B_u p_u n_0 p_h ε_h F_max_h E_max_h H gBar_u r_h ε_uav F_max_uav E_max_uav
        c L T_max α μ σ δ =
      sInf {val : ℝ | ∃ (lam : Fin M → Fin N → ℝ) (f β e q z s : Fin M → ℝ),
        IsP2Feasible B_u p_u n_0 p_h ε_h F_max_h E_max_h H gBar_u r_h ε_uav F_max_uav E_max_uav
          c L T_max α μ σ δ lam f β e q z s ∧
        val = totalSystemEnergy p_h δ lam ε_uav ε_h r_h c L f} := by
  rw [p2OptimalValue]

/-- Optimal value (infimum) of Subproblem **P3** for a fixed offloading matrix `lam`. -/
noncomputable def p3OptimalValue (B_u p_u n_0 p_h ε_h F_max_h E_max_h : ℝ)
    (gBar_u : Fin M → ℝ) (r_h ε_uav F_max_uav E_max_uav : Fin N → ℝ)
    (c L T_max α μ σ : Fin M → ℝ) (δ lam : Fin M → Fin N → ℝ) : ℝ :=
  sInf {val : ℝ | ∃ f β e q z s : Fin M → ℝ,
    IsP3Feasible B_u p_u n_0 p_h ε_h F_max_h E_max_h gBar_u r_h ε_uav F_max_uav E_max_uav
      c L T_max α μ σ δ lam f β e q z s ∧
    val = totalSystemEnergy p_h δ lam ε_uav ε_h r_h c L f}

/-- Definitional unfolding of `p3OptimalValue`. -/
theorem p3OptimalValue_def (B_u p_u n_0 p_h ε_h F_max_h E_max_h : ℝ)
    (gBar_u : Fin M → ℝ) (r_h ε_uav F_max_uav E_max_uav : Fin N → ℝ)
    (c L T_max α μ σ : Fin M → ℝ) (δ lam : Fin M → Fin N → ℝ) :
    p3OptimalValue B_u p_u n_0 p_h ε_h F_max_h E_max_h gBar_u r_h ε_uav F_max_uav E_max_uav
        c L T_max α μ σ δ lam =
      sInf {val : ℝ | ∃ f β e q z s : Fin M → ℝ,
        IsP3Feasible B_u p_u n_0 p_h ε_h F_max_h E_max_h gBar_u r_h ε_uav F_max_uav E_max_uav
          c L T_max α μ σ δ lam f β e q z s ∧
        val = totalSystemEnergy p_h δ lam ε_uav ε_h r_h c L f} := by
  rw [p3OptimalValue]

/-- Under nonnegative physical parameters, the feasible objective set of Problem **P2** is
bounded below by `0`. -/
theorem bddBelow_p2OptimalSet {B_u p_u n_0 p_h ε_h F_max_h E_max_h H : ℝ}
    (hp : 0 ≤ p_h) (hε_h : 0 ≤ ε_h)
    {gBar_u : Fin M → ℝ} {r_h ε_uav F_max_uav E_max_uav : Fin N → ℝ}
    (hrh : ∀ n, 0 ≤ r_h n) (hε_uav : ∀ n, 0 ≤ ε_uav n)
    {c L T_max α μ σ : Fin M → ℝ} (hc : ∀ m, 0 ≤ c m) (hL : ∀ m, 0 ≤ L m)
    (δ : Fin M → Fin N → ℝ) :
    BddBelow {val : ℝ | ∃ (lam : Fin M → Fin N → ℝ) (f β e q z s : Fin M → ℝ),
      IsP2Feasible B_u p_u n_0 p_h ε_h F_max_h E_max_h H gBar_u r_h ε_uav F_max_uav E_max_uav
        c L T_max α μ σ δ lam f β e q z s ∧
      val = totalSystemEnergy p_h δ lam ε_uav ε_h r_h c L f} := by
  refine ⟨0, ?_⟩
  rintro _ ⟨lam, f, β, e, q, z, s, hP2, rfl⟩
  rw [isP2Feasible_def] at hP2
  rcases hP2 with ⟨hflow, _, _, _, _, _, hlam_bin, _, _⟩
  exact totalSystemEnergy_nonneg hp hflow hlam_bin.nonneg hε_uav hε_h hrh hc hL f

/-- Guarded primal decomposition theorem for optimal values: when Problem **P2** is feasible and
its objective set is bounded below, `p2OptimalValue` equals the infimum of `p3OptimalValue lam`
over all structurally admissible offloading matrices `lam` that admit a **P3**-feasible allocation
(guarding against totalized `sInf ∅ = 0` on **P3**-infeasible `lam`). -/
theorem p2OptimalValue_eq_sInf_p3OptimalValue
    {B_u p_u n_0 p_h ε_h F_max_h E_max_h H : ℝ}
    {gBar_u : Fin M → ℝ} {r_h ε_uav F_max_uav E_max_uav : Fin N → ℝ}
    {c L T_max α μ σ : Fin M → ℝ} {δ : Fin M → Fin N → ℝ}
    (hne : ({val : ℝ | ∃ (lam : Fin M → Fin N → ℝ) (f β e q z s : Fin M → ℝ),
      IsP2Feasible B_u p_u n_0 p_h ε_h F_max_h E_max_h H gBar_u r_h ε_uav F_max_uav E_max_uav
        c L T_max α μ σ δ lam f β e q z s ∧
      val = totalSystemEnergy p_h δ lam ε_uav ε_h r_h c L f}).Nonempty)
    (hbdd : BddBelow {val : ℝ | ∃ (lam : Fin M → Fin N → ℝ) (f β e q z s : Fin M → ℝ),
      IsP2Feasible B_u p_u n_0 p_h ε_h F_max_h E_max_h H gBar_u r_h ε_uav F_max_uav E_max_uav
        c L T_max α μ σ δ lam f β e q z s ∧
      val = totalSystemEnergy p_h δ lam ε_uav ε_h r_h c L f}) :
    p2OptimalValue B_u p_u n_0 p_h ε_h F_max_h E_max_h H gBar_u r_h ε_uav F_max_uav E_max_uav
        c L T_max α μ σ δ =
      sInf ((fun lam ↦ p3OptimalValue B_u p_u n_0 p_h ε_h F_max_h E_max_h gBar_u r_h ε_uav
        F_max_uav E_max_uav c L T_max α μ σ δ lam) ''
        {lam : Fin M → Fin N → ℝ | IsOffloadingStructureFeasible δ lam H ∧
          ∃ f β e q z s : Fin M → ℝ,
            IsP3Feasible B_u p_u n_0 p_h ε_h F_max_h E_max_h gBar_u r_h ε_uav F_max_uav E_max_uav
              c L T_max α μ σ δ lam f β e q z s}) := by
  let S2 := {val : ℝ | ∃ (lam : Fin M → Fin N → ℝ) (f β e q z s : Fin M → ℝ),
    IsP2Feasible B_u p_u n_0 p_h ε_h F_max_h E_max_h H gBar_u r_h ε_uav F_max_uav E_max_uav
      c L T_max α μ σ δ lam f β e q z s ∧
    val = totalSystemEnergy p_h δ lam ε_uav ε_h r_h c L f}
  let Lfeas := {lam : Fin M → Fin N → ℝ | IsOffloadingStructureFeasible δ lam H ∧
    ∃ f β e q z s : Fin M → ℝ,
      IsP3Feasible B_u p_u n_0 p_h ε_h F_max_h E_max_h gBar_u r_h ε_uav F_max_uav E_max_uav
        c L T_max α μ σ δ lam f β e q z s}
  let S3 (lam : Fin M → Fin N → ℝ) := {val : ℝ | ∃ f β e q z s : Fin M → ℝ,
    IsP3Feasible B_u p_u n_0 p_h ε_h F_max_h E_max_h gBar_u r_h ε_uav F_max_uav E_max_uav
      c L T_max α μ σ δ lam f β e q z s ∧
    val = totalSystemEnergy p_h δ lam ε_uav ε_h r_h c L f}
  have hS3_sub : ∀ lam ∈ Lfeas, S3 lam ⊆ S2 := by
    rintro lam ⟨hstruct, _⟩ _ ⟨f, β, e, q, z, s, hP3, rfl⟩
    refine ⟨lam, f, β, e, q, z, s, ?_, rfl⟩
    exact (isP2Feasible_iff_isOffloadingStructureFeasible_and_isP3Feasible
      B_u p_u n_0 p_h ε_h F_max_h E_max_h H gBar_u r_h ε_uav F_max_uav E_max_uav
      c L T_max α μ σ δ lam f β e q z s).mpr ⟨hstruct, hP3⟩
  have hLne : Lfeas.Nonempty := by
    rcases hne with ⟨_, lam, f, β, e, q, z, s, hP2, rfl⟩
    rcases (isP2Feasible_iff_isOffloadingStructureFeasible_and_isP3Feasible
      B_u p_u n_0 p_h ε_h F_max_h E_max_h H gBar_u r_h ε_uav F_max_uav E_max_uav
      c L T_max α μ σ δ lam f β e q z s).mp hP2 with ⟨hstruct, hP3⟩
    exact ⟨lam, hstruct, f, β, e, q, z, s, hP3⟩
  rw [p2OptimalValue_def]
  change sInf S2 = sInf ((fun lam ↦ p3OptimalValue B_u p_u n_0 p_h ε_h F_max_h E_max_h gBar_u r_h
    ε_uav F_max_uav E_max_uav c L T_max α μ σ δ lam) '' Lfeas)
  refine le_antisymm ?_ ?_
  · refine le_csInf (hLne.image _) ?_
    rintro _ ⟨lam, hlam, rfl⟩
    dsimp only
    rw [p3OptimalValue_def]
    rcases hlam.2 with ⟨f, β, e, q, z, s, hP3⟩
    have hS3ne : (S3 lam).Nonempty := ⟨_, f, β, e, q, z, s, hP3, rfl⟩
    exact le_csInf hS3ne fun v hv ↦ csInf_le hbdd (hS3_sub lam hlam hv)
  · obtain ⟨lb, hlb⟩ := hbdd
    have hL_bdd : BddBelow ((fun lam ↦ p3OptimalValue B_u p_u n_0 p_h ε_h F_max_h E_max_h
        gBar_u r_h ε_uav F_max_uav E_max_uav c L T_max α μ σ δ lam) '' Lfeas) := by
      refine ⟨lb, ?_⟩
      rintro _ ⟨lam, hlam, rfl⟩
      dsimp only
      rw [p3OptimalValue_def]
      rcases hlam.2 with ⟨f, β, e, q, z, s, hP3⟩
      exact le_csInf ⟨_, f, β, e, q, z, s, hP3, rfl⟩ fun v hv ↦ hlb (hS3_sub lam hlam hv)
    refine le_csInf hne ?_
    rintro _ ⟨lam, f, β, e, q, z, s, hP2, rfl⟩
    rcases (isP2Feasible_iff_isOffloadingStructureFeasible_and_isP3Feasible
      B_u p_u n_0 p_h ε_h F_max_h E_max_h H gBar_u r_h ε_uav F_max_uav E_max_uav
      c L T_max α μ σ δ lam f β e q z s).mp hP2 with ⟨hstruct, hP3⟩
    have hlam : lam ∈ Lfeas := ⟨hstruct, f, β, e, q, z, s, hP3⟩
    have hS3_bdd : BddBelow (S3 lam) := ⟨lb, fun v hv ↦ hlb (hS3_sub lam hlam hv)⟩
    have hp3_le : p3OptimalValue B_u p_u n_0 p_h ε_h F_max_h E_max_h gBar_u r_h ε_uav
        F_max_uav E_max_uav c L T_max α μ σ δ lam ≤
        totalSystemEnergy p_h δ lam ε_uav ε_h r_h c L f := by
      rw [p3OptimalValue_def]
      exact csInf_le hS3_bdd ⟨f, β, e, q, z, s, hP3, rfl⟩
    exact (csInf_le hL_bdd ⟨lam, hlam, rfl⟩).trans hp3_le

/-- Any feasible solution `(lam, f, β, e, q, z, s)` of **P2** has objective bounded below by the
Subproblem **P3** optimal value at `lam` (whenever the **P3** objective values at `lam` are bounded
below). -/
theorem p3OptimalValue_le_totalSystemEnergy {B_u p_u n_0 p_h ε_h F_max_h E_max_h H : ℝ}
    {gBar_u : Fin M → ℝ} {r_h ε_uav F_max_uav E_max_uav : Fin N → ℝ}
    {c L T_max α μ σ : Fin M → ℝ} {δ lam : Fin M → Fin N → ℝ}
    {f β e q z s : Fin M → ℝ}
    (hbdd : BddBelow {val : ℝ | ∃ f' β' e' q' z' s' : Fin M → ℝ,
      IsP3Feasible B_u p_u n_0 p_h ε_h F_max_h E_max_h gBar_u r_h ε_uav F_max_uav E_max_uav
        c L T_max α μ σ δ lam f' β' e' q' z' s' ∧
      val = totalSystemEnergy p_h δ lam ε_uav ε_h r_h c L f'})
    (hP2 : IsP2Feasible B_u p_u n_0 p_h ε_h F_max_h E_max_h H gBar_u r_h ε_uav F_max_uav E_max_uav
      c L T_max α μ σ δ lam f β e q z s) :
    p3OptimalValue B_u p_u n_0 p_h ε_h F_max_h E_max_h gBar_u r_h ε_uav F_max_uav E_max_uav
      c L T_max α μ σ δ lam ≤ totalSystemEnergy p_h δ lam ε_uav ε_h r_h c L f := by
  have hP3 := (isP2Feasible_iff_isP3Feasible_and_isP4Feasible B_u p_u n_0 p_h ε_h F_max_h E_max_h H
    gBar_u r_h ε_uav F_max_uav E_max_uav c L T_max α μ σ δ lam f β e q z s).mp hP2 |>.1
  rw [p3OptimalValue_def]
  exact csInf_le hbdd ⟨f, β, e, q, z, s, hP3, rfl⟩

/-- Monotone energy descent of alternating **P3**–**P4** primal decomposition: if step 1 updates
`(f, β, e, q, z, s)` to `(f', β', e', q', z', s')` without increasing energy at fixed `lam`, and
step 2 updates `lam` to `lam'` without increasing energy at fixed `f'`, then the total system
energy is non-increasing across the full alternating iteration. -/
theorem alternating_p3_p4_energy_nonincreasing (p_h : ℝ) (δ lam lam' : Fin M → Fin N → ℝ)
    (ε_uav : Fin N → ℝ) (ε_h : ℝ) (r_h : Fin N → ℝ) (c L f f' : Fin M → ℝ)
    (hP3_step : totalSystemEnergy p_h δ lam ε_uav ε_h r_h c L f' ≤
      totalSystemEnergy p_h δ lam ε_uav ε_h r_h c L f)
    (hP4_step : totalSystemEnergy p_h δ lam' ε_uav ε_h r_h c L f' ≤
      totalSystemEnergy p_h δ lam ε_uav ε_h r_h c L f') :
    totalSystemEnergy p_h δ lam' ε_uav ε_h r_h c L f' ≤
      totalSystemEnergy p_h δ lam ε_uav ε_h r_h c L f :=
  hP4_step.trans hP3_step

private theorem convexOn_nonneg_quad_sum {ι : Type*} [Fintype ι] (a : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (b : ℝ) :
    ConvexOn ℝ Set.univ (fun f : ι → ℝ ↦ b + ∑ i : ι, a i * f i ^ 2) := by
  refine ⟨convex_univ, fun f₁ _ f₂ _ t s ht hs hts ↦ ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hterm : ∀ i : ι,
      a i * (t * f₁ i + s * f₂ i) ^ 2 ≤ t * (a i * f₁ i ^ 2) + s * (a i * f₂ i ^ 2) := fun i ↦ by
    have hdiff : t * f₁ i ^ 2 + s * f₂ i ^ 2 - (t * f₁ i + s * f₂ i) ^ 2 =
        t * s * (f₁ i - f₂ i) ^ 2 + (1 - (t + s)) * (t * f₁ i ^ 2 + s * f₂ i ^ 2) := by ring
    rw [hts, sub_self, zero_mul, add_zero] at hdiff
    have hsq : (t * f₁ i + s * f₂ i) ^ 2 ≤ t * f₁ i ^ 2 + s * f₂ i ^ 2 := by
      have hnn : 0 ≤ t * s * (f₁ i - f₂ i) ^ 2 := mul_nonneg (mul_nonneg ht hs) (sq_nonneg _)
      linarith
    calc
      a i * (t * f₁ i + s * f₂ i) ^ 2 ≤ a i * (t * f₁ i ^ 2 + s * f₂ i ^ 2) :=
        mul_le_mul_of_nonneg_left hsq (ha i)
      _ = t * (a i * f₁ i ^ 2) + s * (a i * f₂ i ^ 2) := by ring
  have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_le
  have hb : b = t * b + s * b := by rw [← add_mul, hts, one_mul]
  linarith

/-- For nonnegative physical parameters and flow-conserved nonnegative decisions
`0 ≤ λ_m^n ≤ δ_m^n`, `uavProjectedEnergy` at UAV `n` is a convex function of the CPU frequencies
`f : Fin M → ℝ`. -/
theorem convexOn_uavProjectedEnergy_freq (p_h : ℝ) {δ lam : Fin M → Fin N → ℝ}
    (hflow : IsFlowConserved δ lam) {ε_uav : Fin N → ℝ} (hε_uav : ∀ n, 0 ≤ ε_uav n)
    (r_h : Fin N → ℝ) {c L : Fin M → ℝ} (hc : ∀ m, 0 ≤ c m) (hL : ∀ m, 0 ≤ L m) (n : Fin N) :
    ConvexOn ℝ Set.univ (fun f : Fin M → ℝ ↦ uavProjectedEnergy p_h δ lam ε_uav r_h c L f n) := by
  let b : ℝ := ∑ m : Fin M, u2hEnergy p_h lam L r_h m n
  let a : Fin M → ℝ := fun m ↦
    (δ m n - lam m n) * ∑ k : Fin N, (δ m k - lam m k) * ε_uav k * c m * L m
  have ha : ∀ m, 0 ≤ a m := fun m ↦
    mul_nonneg (sub_nonneg.mpr (isFlowConserved_iff.mp hflow m n))
      (Finset.sum_nonneg fun k _ ↦ mul_nonneg (mul_nonneg (mul_nonneg
        (sub_nonneg.mpr (isFlowConserved_iff.mp hflow m k)) (hε_uav k)) (hc m)) (hL m))
  have heq : (fun f : Fin M → ℝ ↦ uavProjectedEnergy p_h δ lam ε_uav r_h c L f n) =
      fun f : Fin M → ℝ ↦ b + ∑ m : Fin M, a m * f m ^ 2 := by
    ext f
    simp only [uavProjectedEnergy_def, uavTaskCompEnergy_def, b, a]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hpull : (∑ x : Fin N, (δ m x - lam m x) * ε_uav x * c m * L m * f m ^ 2) =
        (∑ x : Fin N, (δ m x - lam m x) * ε_uav x * c m * L m) * f m ^ 2 := by
      rw [Finset.sum_mul]
    rw [hpull]
    ring
  rw [heq]
  exact convexOn_nonneg_quad_sum a ha b

/-- For nonnegative physical parameters and `0 ≤ λ_m^n`, `hapTotalEnergy` is a convex function of
the CPU frequencies `f : Fin M → ℝ`. -/
theorem convexOn_hapTotalEnergy_freq {lam : Fin M → Fin N → ℝ} (hlam : ∀ m n, 0 ≤ lam m n)
    {ε_h : ℝ} (hε_h : 0 ≤ ε_h) {c L : Fin M → ℝ} (hc : ∀ m, 0 ≤ c m) (hL : ∀ m, 0 ≤ L m) :
    ConvexOn ℝ Set.univ (fun f : Fin M → ℝ ↦ hapTotalEnergy lam ε_h c L f) := by
  let a : Fin M → ℝ := fun m ↦ ∑ n : Fin N, lam m n * ε_h * c m * L m
  have ha : ∀ m, 0 ≤ a m := fun m ↦
    Finset.sum_nonneg fun n _ ↦ mul_nonneg (mul_nonneg (mul_nonneg (hlam m n) hε_h) (hc m)) (hL m)
  have heq : (fun f : Fin M → ℝ ↦ hapTotalEnergy lam ε_h c L f) =
      fun f : Fin M → ℝ ↦ 0 + ∑ m : Fin M, a m * f m ^ 2 := by
    ext f
    simp only [hapTotalEnergy_def, hapTaskCompEnergy_def, zero_add, a]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ by ring
  rw [heq]
  exact convexOn_nonneg_quad_sum a ha 0

private theorem convexOn_finset_sum {ι E : Type*} [AddCommMonoid E] [Module ℝ E]
    (t : Finset ι) {g : ι → E → ℝ} (hg : ∀ i ∈ t, ConvexOn ℝ Set.univ (g i)) :
    ConvexOn ℝ Set.univ (fun x ↦ ∑ i ∈ t, g i x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using convexOn_const (0 : ℝ) convex_univ
  | insert i s his ih =>
      have heq : (fun x ↦ ∑ j ∈ insert i s, g j x) = fun x ↦ g i x + ∑ j ∈ s, g j x := by
        ext x; exact Finset.sum_insert his
      rw [heq]
      exact (hg i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

/-- For nonnegative physical parameters and flow-conserved nonnegative decisions
`0 ≤ λ_m^n ≤ δ_m^n`, the total system energy `totalSystemEnergy` is a nonnegative quadratic plus
constant function of the CPU frequencies `f : Fin M → ℝ`, and is therefore convex on `Set.univ`. -/
theorem convexOn_totalSystemEnergy_freq (p_h : ℝ) {δ lam : Fin M → Fin N → ℝ}
    (hflow : IsFlowConserved δ lam) (hlam : ∀ m n, 0 ≤ lam m n)
    {ε_uav : Fin N → ℝ} (hε_uav : ∀ n, 0 ≤ ε_uav n)
    {ε_h : ℝ} (hε_h : 0 ≤ ε_h) (r_h : Fin N → ℝ)
    {c L : Fin M → ℝ} (hc : ∀ m, 0 ≤ c m) (hL : ∀ m, 0 ≤ L m) :
    ConvexOn ℝ Set.univ
      (fun f : Fin M → ℝ ↦ totalSystemEnergy p_h δ lam ε_uav ε_h r_h c L f) := by
  have heq : (fun f : Fin M → ℝ ↦ totalSystemEnergy p_h δ lam ε_uav ε_h r_h c L f) =
      fun f : Fin M → ℝ ↦
        (∑ n : Fin N, uavProjectedEnergy p_h δ lam ε_uav r_h c L f n) +
          hapTotalEnergy lam ε_h c L f := by
    ext f; rw [totalSystemEnergy_def]
  rw [heq]
  exact (convexOn_finset_sum Finset.univ fun n _ ↦
      convexOn_uavProjectedEnergy_freq p_h hflow hε_uav r_h hc hL n).add
    (convexOn_hapTotalEnergy_freq hlam hε_h hc hL)

/-- Joint convexity of the continuous **P3** SOCP feasible set in the decision vector
`(f, β, e, q, z, s) : (Fin M → ℝ) × (Fin M → ℝ) × (Fin M → ℝ) × (Fin M → ℝ) × (Fin M → ℝ) ×
(Fin M → ℝ)`, proved via sublevel sets of quadratic energy bounds, affine constraints, and linear
preimages of `ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 3))`. -/
theorem convex_setOf_isP3Feasible (B_u p_u n_0 p_h ε_h F_max_h E_max_h : ℝ)
    (gBar_u : Fin M → ℝ) (r_h ε_uav F_max_uav E_max_uav : Fin N → ℝ)
    (c L T_max α μ σ : Fin M → ℝ) (δ lam : Fin M → Fin N → ℝ)
    (hflow : IsFlowConserved δ lam) (hlam : ∀ m n, 0 ≤ lam m n)
    (hε_uav : ∀ n, 0 ≤ ε_uav n) (hε_h : 0 ≤ ε_h) (hc : ∀ m, 0 ≤ c m) (hL : ∀ m, 0 ≤ L m) :
    Convex ℝ {x : (Fin M → ℝ) × (Fin M → ℝ) × (Fin M → ℝ) × (Fin M → ℝ) × (Fin M → ℝ) ×
        (Fin M → ℝ) |
      IsP3Feasible B_u p_u n_0 p_h ε_h F_max_h E_max_h gBar_u r_h ε_uav F_max_uav E_max_uav
        c L T_max α μ σ δ lam x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2} := by
  let X := (Fin M → ℝ) × (Fin M → ℝ) × (Fin M → ℝ) × (Fin M → ℝ) × (Fin M → ℝ) × (Fin M → ℝ)
  let π₁ : X →ₗ[ℝ] (Fin M → ℝ) := LinearMap.fst ℝ (Fin M → ℝ) _
  have h1 : Convex ℝ {x : X | ∀ n, uavProjectedEnergy p_h δ lam ε_uav r_h c L x.1 n ≤
      E_max_uav n} := by
    have h1set :
        {x : X | ∀ n, uavProjectedEnergy p_h δ lam ε_uav r_h c L x.1 n ≤ E_max_uav n} =
          ⋂ n : Fin N, π₁ ⁻¹' {f | f ∈ Set.univ ∧
            uavProjectedEnergy p_h δ lam ε_uav r_h c L f n ≤ E_max_uav n} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_univ, true_and]
      rfl
    rw [h1set]
    exact convex_iInter fun n ↦
      ((convexOn_uavProjectedEnergy_freq p_h hflow hε_uav r_h hc hL n).convex_le
        (E_max_uav n)).linear_preimage π₁
  have h2 : Convex ℝ {x : X | hapTotalEnergy lam ε_h c L x.1 ≤ E_max_h} := by
    have h2set : {x : X | hapTotalEnergy lam ε_h c L x.1 ≤ E_max_h} =
        π₁ ⁻¹' {f | f ∈ Set.univ ∧ hapTotalEnergy lam ε_h c L f ≤ E_max_h} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ, true_and]
      rfl
    rw [h2set]
    exact ((convexOn_hapTotalEnergy_freq hlam hε_h hc hL).convex_le E_max_h).linear_preimage π₁
  have h3 : Convex ℝ {x : X | ∀ m, 0 ≤ x.1 m} := by
    have h3set : {x : X | ∀ m, 0 ≤ x.1 m} =
        ⋂ m : Fin M, (LinearMap.proj m ∘ₗ π₁) ⁻¹' Set.Ici (0 : ℝ) := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_Ici]
      rfl
    rw [h3set]
    exact convex_iInter fun m ↦ (convex_Ici (0 : ℝ)).linear_preimage (LinearMap.proj m ∘ₗ π₁)
  have h4 : Convex ℝ {x : X | IsUavFreqFeasible δ lam x.1 F_max_uav} := by
    let φ : Fin N → X →ₗ[ℝ] ℝ := fun n ↦
      { toFun := fun x ↦ ∑ m : Fin M, (δ m n - lam m n) * x.1 m
        map_add' := fun x y ↦ by
          change (∑ m : Fin M, (δ m n - lam m n) * (x.1 m + y.1 m)) =
            (∑ m : Fin M, (δ m n - lam m n) * x.1 m) +
              ∑ m : Fin M, (δ m n - lam m n) * y.1 m
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun m _ ↦ by ring
        map_smul' := fun r x ↦ by
          change (∑ m : Fin M, (δ m n - lam m n) * (r * x.1 m)) =
            r * ∑ m : Fin M, (δ m n - lam m n) * x.1 m
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ by ring }
    have h4set : {x : X | IsUavFreqFeasible δ lam x.1 F_max_uav} =
        ⋂ n : Fin N, (φ n) ⁻¹' Set.Iic (F_max_uav n) := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_Iic,
        isUavFreqFeasible_iff]
      rfl
    rw [h4set]
    exact convex_iInter fun n ↦ (convex_Iic (F_max_uav n)).linear_preimage (φ n)
  have h5 : Convex ℝ {x : X | IsHapFreqFeasible lam x.1 F_max_h} := by
    let φ : X →ₗ[ℝ] ℝ :=
      { toFun := fun x ↦ ∑ m : Fin M, ∑ n : Fin N, lam m n * x.1 m
        map_add' := fun x y ↦ by
          change (∑ m : Fin M, ∑ n : Fin N, lam m n * (x.1 m + y.1 m)) =
            (∑ m : Fin M, ∑ n : Fin N, lam m n * x.1 m) +
              ∑ m : Fin M, ∑ n : Fin N, lam m n * y.1 m
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun n _ ↦ by ring
        map_smul' := fun r x ↦ by
          change (∑ m : Fin M, ∑ n : Fin N, lam m n * (r * x.1 m)) =
            r * ∑ m : Fin M, ∑ n : Fin N, lam m n * x.1 m
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ ↦ by ring }
    have h5set : {x : X | IsHapFreqFeasible lam x.1 F_max_h} = φ ⁻¹' Set.Iic F_max_h := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iic, isHapFreqFeasible_iff]
      rfl
    rw [h5set]
    exact (convex_Iic F_max_h).linear_preimage φ
  have h6 : Convex ℝ {x : X | ∀ m, IsMisocpDelayFeasible B_u p_u n_0 gBar_u lam r_h c L x.1
      T_max α μ σ x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 m} := by
    have h6set : {x : X | ∀ m, IsMisocpDelayFeasible B_u p_u n_0 gBar_u lam r_h c L x.1
        T_max α μ σ x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 m} =
        ⋂ m : Fin M, ({x : X | cvarSocpObj (α m) (x.2.1 m) (x.2.2.1 m) (x.2.2.2.2.2 m) ≤ 0} ∩
          {x : X | 0 < x.2.2.1 m - lossThetaZero B_u p_u n_0 gBar_u lam r_h c L x.1 T_max m +
            x.2.1 m + x.2.2.2.1 m - lossTheta B_u p_u n_0 gBar_u L x.1 m * μ m -
            x.2.2.2.2.1 m} ∩
          {x : X | 0 ≤ x.2.2.1 m} ∩ {x : X | 0 < x.2.2.2.2.1 m} ∩
          {x : X | cvarSocVector (x.2.2.2.1 m) (lossTheta B_u p_u n_0 gBar_u L x.1 m) (σ m)
            (x.2.2.2.2.1 m) (x.2.2.2.2.2 m) ∈
            ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 3))}) := by
      ext x
      rw [Set.mem_iInter]
      refine forall_congr' fun m ↦ ?_
      rw [isMisocpDelayFeasible_def, isCvarSocpFeasible_def]
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      tauto
    rw [h6set]
    refine convex_iInter fun m ↦ ?_
    let θ_slope : ℝ := -(L m * Real.log 2 / B_u) *
      (p_u / ((n_0 * B_u + p_u * gBar_u m) * Real.log (1 + p_u * gBar_u m / (n_0 * B_u)) ^ 2))
    let θ_lin : ℝ := L m / (B_u * Real.logb 2 (1 + p_u * gBar_u m / (n_0 * B_u))) +
      (∑ n : Fin N, lam m n * L m / r_h n) - T_max m
    have hθ_eq : ∀ f : Fin M → ℝ, lossTheta B_u p_u n_0 gBar_u L f m = θ_slope * f m := fun f ↦ by
      rw [lossTheta_def]; dsimp [θ_slope]; ring
    have hθ0_eq : ∀ f : Fin M → ℝ,
        lossThetaZero B_u p_u n_0 gBar_u lam r_h c L f T_max m = θ_lin * f m + c m * L m :=
      fun f ↦ by
        rw [lossThetaZero_def]; dsimp [θ_lin]
        have hsum : (∑ n : Fin N, lam m n * L m * f m / r_h n) =
            (∑ n : Fin N, lam m n * L m / r_h n) * f m := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hsum]; ring
    let L_obj : X →ₗ[ℝ] ℝ :=
      { toFun := fun x ↦ x.2.1 m + 1 / (1 - α m) * (x.2.2.1 m + x.2.2.2.2.2 m)
        map_add' := fun x y ↦ by
          change (x.2.1 m + y.2.1 m) +
            1 / (1 - α m) * ((x.2.2.1 m + y.2.2.1 m) + (x.2.2.2.2.2 m + y.2.2.2.2.2 m)) =
            (x.2.1 m + 1 / (1 - α m) * (x.2.2.1 m + x.2.2.2.2.2 m)) +
            (y.2.1 m + 1 / (1 - α m) * (y.2.2.1 m + y.2.2.2.2.2 m))
          ring
        map_smul' := fun r x ↦ by
          change (r * x.2.1 m) + 1 / (1 - α m) * (r * x.2.2.1 m + r * x.2.2.2.2.2 m) =
            r * (x.2.1 m + 1 / (1 - α m) * (x.2.2.1 m + x.2.2.2.2.2 m))
          ring }
    have hc_obj :
        Convex ℝ {x : X | cvarSocpObj (α m) (x.2.1 m) (x.2.2.1 m) (x.2.2.2.2.2 m) ≤ 0} := by
      have heq_obj :
          {x : X | cvarSocpObj (α m) (x.2.1 m) (x.2.2.1 m) (x.2.2.2.2.2 m) ≤ 0} =
            L_obj ⁻¹' Set.Iic 0 := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iic, cvarSocpObj_def, L_obj,
          LinearMap.coe_mk, AddHom.coe_mk]
      rw [heq_obj]
      exact (convex_Iic (0 : ℝ)).linear_preimage L_obj
    let L_aff : X →ₗ[ℝ] ℝ :=
      { toFun := fun x ↦ x.2.2.1 m - θ_lin * x.1 m + x.2.1 m + x.2.2.2.1 m -
          θ_slope * x.1 m * μ m - x.2.2.2.2.1 m
        map_add' := fun x y ↦ by
          change (x.2.2.1 m + y.2.2.1 m) - θ_lin * (x.1 m + y.1 m) + (x.2.1 m + y.2.1 m) +
            (x.2.2.2.1 m + y.2.2.2.1 m) - θ_slope * (x.1 m + y.1 m) * μ m -
            (x.2.2.2.2.1 m + y.2.2.2.2.1 m) =
            (x.2.2.1 m - θ_lin * x.1 m + x.2.1 m + x.2.2.2.1 m - θ_slope * x.1 m * μ m -
              x.2.2.2.2.1 m) +
            (y.2.2.1 m - θ_lin * y.1 m + y.2.1 m + y.2.2.2.1 m - θ_slope * y.1 m * μ m -
              y.2.2.2.2.1 m)
          ring
        map_smul' := fun r x ↦ by
          change r * x.2.2.1 m - θ_lin * (r * x.1 m) + r * x.2.1 m + r * x.2.2.2.1 m -
            θ_slope * (r * x.1 m) * μ m - r * x.2.2.2.2.1 m =
            r * (x.2.2.1 m - θ_lin * x.1 m + x.2.1 m + x.2.2.2.1 m - θ_slope * x.1 m * μ m -
              x.2.2.2.2.1 m)
          ring }
    have hc_aff : Convex ℝ {x : X | 0 < x.2.2.1 m -
        lossThetaZero B_u p_u n_0 gBar_u lam r_h c L x.1 T_max m + x.2.1 m + x.2.2.2.1 m -
        lossTheta B_u p_u n_0 gBar_u L x.1 m * μ m - x.2.2.2.2.1 m} := by
      have heq_set : {x : X | 0 < x.2.2.1 m -
          lossThetaZero B_u p_u n_0 gBar_u lam r_h c L x.1 T_max m + x.2.1 m + x.2.2.2.1 m -
          lossTheta B_u p_u n_0 gBar_u L x.1 m * μ m - x.2.2.2.2.1 m} =
          L_aff ⁻¹' Set.Ioi (c m * L m) := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi, hθ_eq, hθ0_eq, L_aff,
          LinearMap.coe_mk, AddHom.coe_mk]
        constructor <;> intro h <;> linarith
      rw [heq_set]
      exact (convex_Ioi (c m * L m)).linear_preimage L_aff
    let L_e : X →ₗ[ℝ] ℝ :=
      { toFun := fun x ↦ x.2.2.1 m
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hc_e : Convex ℝ {x : X | 0 ≤ x.2.2.1 m} := (convex_Ici (0 : ℝ)).linear_preimage L_e
    let L_z : X →ₗ[ℝ] ℝ :=
      { toFun := fun x ↦ x.2.2.2.2.1 m
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hc_z : Convex ℝ {x : X | 0 < x.2.2.2.2.1 m} := (convex_Ioi (0 : ℝ)).linear_preimage L_z
    let L_soc : X →ₗ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 3)) :=
      { toFun := fun x ↦ WithLp.toLp 2 (x.2.2.2.2.1 m + x.2.2.2.2.2 m,
          !₂[x.2.2.2.1 m, (θ_slope * x.1 m) * σ m, x.2.2.2.2.1 m - x.2.2.2.2.2 m])
        map_add' := fun x y ↦ by
          rw [← WithLp.toLp_add]
          congr 1
          apply Prod.ext
          · change (x.2.2.2.2.1 m + y.2.2.2.2.1 m) + (x.2.2.2.2.2 m + y.2.2.2.2.2 m) =
              (x.2.2.2.2.1 m + x.2.2.2.2.2 m) + (y.2.2.2.2.1 m + y.2.2.2.2.2 m)
            ring
          · ext i; fin_cases i
            · change x.2.2.2.1 m + y.2.2.2.1 m = x.2.2.2.1 m + y.2.2.2.1 m; rfl
            · change θ_slope * (x.1 m + y.1 m) * σ m =
                θ_slope * x.1 m * σ m + θ_slope * y.1 m * σ m
              ring
            · change (x.2.2.2.2.1 m + y.2.2.2.2.1 m) - (x.2.2.2.2.2 m + y.2.2.2.2.2 m) =
                (x.2.2.2.2.1 m - x.2.2.2.2.2 m) + (y.2.2.2.2.1 m - y.2.2.2.2.2 m)
              ring
        map_smul' := fun r x ↦ by
          rw [← WithLp.toLp_smul]
          congr 1
          apply Prod.ext
          · change r * x.2.2.2.2.1 m + r * x.2.2.2.2.2 m = r * (x.2.2.2.2.1 m + x.2.2.2.2.2 m)
            ring
          · ext i; fin_cases i
            · change r * x.2.2.2.1 m = r * x.2.2.2.1 m; rfl
            · change θ_slope * (r * x.1 m) * σ m = r * (θ_slope * x.1 m * σ m); ring
            · change r * x.2.2.2.2.1 m - r * x.2.2.2.2.2 m = r * (x.2.2.2.2.1 m - x.2.2.2.2.2 m)
              ring }
    have hc_soc : Convex ℝ {x : X | cvarSocVector (x.2.2.2.1 m)
        (lossTheta B_u p_u n_0 gBar_u L x.1 m) (σ m) (x.2.2.2.2.1 m) (x.2.2.2.2.2 m) ∈
        ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 3))} := by
      have heq_set : {x : X | cvarSocVector (x.2.2.2.1 m)
          (lossTheta B_u p_u n_0 gBar_u L x.1 m) (σ m) (x.2.2.2.2.1 m) (x.2.2.2.2.2 m) ∈
          ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 3))} =
          L_soc ⁻¹' (ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 3)) : Set _) := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe, cvarSocVector_def,
          hθ_eq, L_soc, LinearMap.coe_mk, AddHom.coe_mk]
      rw [heq_set]
      exact (ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 3))).convex.linear_preimage L_soc
    exact (((hc_obj.inter hc_aff).inter hc_e).inter hc_z).inter hc_soc
  have hfull : {x : X | IsP3Feasible B_u p_u n_0 p_h ε_h F_max_h E_max_h gBar_u r_h ε_uav
      F_max_uav E_max_uav c L T_max α μ σ δ lam x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1
      x.2.2.2.2.2} =
      {x : X | ∀ n, uavProjectedEnergy p_h δ lam ε_uav r_h c L x.1 n ≤ E_max_uav n} ∩
      {x : X | hapTotalEnergy lam ε_h c L x.1 ≤ E_max_h} ∩
      {x : X | ∀ m, 0 ≤ x.1 m} ∩
      {x : X | IsUavFreqFeasible δ lam x.1 F_max_uav} ∩
      {x : X | IsHapFreqFeasible lam x.1 F_max_h} ∩
      {x : X | ∀ m, IsMisocpDelayFeasible B_u p_u n_0 gBar_u lam r_h c L x.1 T_max α μ σ
        x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 m} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, isP3Feasible_def]; tauto
  rw [hfull]
  exact ((((h1.inter h2).inter h3).inter h4).inter h5).inter h6

/-- Joint convexity of the Subproblem **P3** total system energy objective in
`(f, β, e, q, z, s)` on `Set.univ` (and hence on the convex **P3** feasible set). -/
theorem convexOn_totalSystemEnergy_p3 (p_h : ℝ) {δ lam : Fin M → Fin N → ℝ}
    (hflow : IsFlowConserved δ lam) (hlam : ∀ m n, 0 ≤ lam m n)
    {ε_uav : Fin N → ℝ} (hε_uav : ∀ n, 0 ≤ ε_uav n)
    {ε_h : ℝ} (hε_h : 0 ≤ ε_h) (r_h : Fin N → ℝ)
    {c L : Fin M → ℝ} (hc : ∀ m, 0 ≤ c m) (hL : ∀ m, 0 ≤ L m) :
    ConvexOn ℝ Set.univ
      (fun x : (Fin M → ℝ) × (Fin M → ℝ) × (Fin M → ℝ) × (Fin M → ℝ) × (Fin M → ℝ) ×
          (Fin M → ℝ) ↦
        totalSystemEnergy p_h δ lam ε_uav ε_h r_h c L x.1) := by
  let π₁ : (Fin M → ℝ) × (Fin M → ℝ) × (Fin M → ℝ) × (Fin M → ℝ) × (Fin M → ℝ) × (Fin M → ℝ) →ₗ[ℝ]
      (Fin M → ℝ) := LinearMap.fst ℝ (Fin M → ℝ) _
  exact (convexOn_totalSystemEnergy_freq p_h hflow hlam hε_uav hε_h r_h hc hL).comp_linearMap π₁

end PrimalDecomposition

end Papers.arxiv_2506_01972
