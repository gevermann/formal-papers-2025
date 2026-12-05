module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gonzalo E. Constante-Flores, Can Li, "A
   Quadratically-Constrained Convex Approximation for the AC Optimal Power Flow",
   arXiv:2501.05623, https://arxiv.org/abs/2501.05623. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_05623.ORPFCore
public import PaperLib.Optimization.IntegerProgramming.BilinearDiscretization.BinaryExpansion

/-!
# Williams–McCormick Linearization, Convex QCAC-ORPF, and Three-Step ORPF Procedure

This module completes the formalization of Section IV.A (Optimal Reactive Power Flow with Discrete
Controllers) of Constante-Flores and Li (2026) on top of `Papers.«arxiv-2501.05623».ORPFCore` and
`PaperLib.Optimization.IntegerProgramming.BilinearDiscretization.BinaryExpansion`, under
standard Lean axioms:

1. **Exact Williams–McCormick bilinear linearization, QCAC-ORPF, and SOC-ORPF**: unary step
   indicator families `ORPFStepVec`, bounded squared-voltage McCormick envelopes
   `IsShuntMcCormickEnvelope` bridged equivalently to `IsMcCormickBinaryProduct` and
   `IsSOS1GridRep`, exactness equivalences
   `shunt_nonlinear_iff_exists_williams_mccormick` and
   `isORPFFeasible_iff_exists_williams_mccormick` under `IsVoltageMagBounded`, and joint
   convexity and closedness of fixed-step fibers and `[0, 1]` continuous relaxations for both
   mixed-integer convex `QCAC-ORPF` and `SOC-ORPF`.
2. **Three-step solution procedure reduction and valid upper bound**: fixed-step network
   `ORPFGrid.fixedStepsGrid`, canonical lift `ORPFGrid.liftFixedStepsState`, objective-preserving
   bijection `fixedStepsACFeasibleEquiv` between `acFeasibleSet (grid.fixedStepsGrid steps)` and
   fixed-step slices of `orpfFeasibleSet grid`, valid upper-bound certificates for Step 3 under
   either fixed discrete steps (`orpfObjective_le_of_step3_fixedControllers`) or fixed shunt
   variables (`orpfObjective_le_of_step3_fixedShuntVariables`), and the combined two-sided Step 1 /
   Step 3 sandwich `orpfObjective_contRelax_le_optimal_le_step3`.
3. **Concrete two-bus ORPF cost-savings witness**: resistive-inductive two-bus network
   `orpfTwoBusGrid` where baseline AC-OPF (`step = 0`) incurs strictly larger reactive current and
   active branch losses than switched shunt compensation (`step = 1`), yielding unconditional
   existence of globally optimal ORPF and baseline AC-OPF dispatches with strict generation cost
   savings `orpfObjective orpfTwoBusGrid yStar < acObjective orpfTwoBusGrid.baseGrid xStar`.

## Main declarations

- `Papers.«arxiv-2501.05623».ORPFStepVec`, `Papers.«arxiv-2501.05623».IsShuntMcCormickEnvelope`,
  `Papers.«arxiv-2501.05623».isShuntMcCormickEnvelope_iff_isMcCormickBinaryProduct`,
  `Papers.«arxiv-2501.05623».IsBinaryStepVec`, `Papers.«arxiv-2501.05623».IsRelaxedStepVec`,
  `Papers.«arxiv-2501.05623».IsShuntLinearCore`,
  `Papers.«arxiv-2501.05623».shunt_nonlinear_iff_exists_williams_mccormick`,
  `Papers.«arxiv-2501.05623».isORPFFeasible_iff_exists_williams_mccormick`,
  `Papers.«arxiv-2501.05623».convex_shuntLinearCore`,
  `Papers.«arxiv-2501.05623».isClosed_shuntLinearCore`.
- `Papers.«arxiv-2501.05623».orpfQCACObjective`, `Papers.«arxiv-2501.05623».IsQCACORPFCore`,
  `Papers.«arxiv-2501.05623».IsQCACORPFFeasible`,
  `Papers.«arxiv-2501.05623».qcacORPFFeasibleSet`,
  `Papers.«arxiv-2501.05623».qcacORPFFixedStepSet`,
  `Papers.«arxiv-2501.05623».qcacORPFContRelaxFeasibleSet`,
  `Papers.«arxiv-2501.05623».convex_qcacORPFFixedStepSet`,
  `Papers.«arxiv-2501.05623».isClosed_qcacORPFFixedStepSet`,
  `Papers.«arxiv-2501.05623».convex_qcacORPFContRelaxFeasibleSet`,
  `Papers.«arxiv-2501.05623».isClosed_qcacORPFContRelaxFeasibleSet`,
  `Papers.«arxiv-2501.05623».exists_mem_qcacORPFFeasibleSet_of_mem_orpfFeasibleSet`,
  `Papers.«arxiv-2501.05623».mem_orpfFeasibleSet_of_zeroSlack_qcacORPFFeasible`,
  `Papers.«arxiv-2501.05623».convexOn_orpfQCACObjective`.
- `Papers.«arxiv-2501.05623».IsSOCORPFCore`, `Papers.«arxiv-2501.05623».IsSOCORPFFeasible`,
  `Papers.«arxiv-2501.05623».socORPFFixedStepSet`,
  `Papers.«arxiv-2501.05623».socORPFContRelaxFeasibleSet`,
  `Papers.«arxiv-2501.05623».convex_socORPFFixedStepSet`,
  `Papers.«arxiv-2501.05623».convex_socORPFContRelaxFeasibleSet`,
  `Papers.«arxiv-2501.05623».isClosed_socORPFContRelaxFeasibleSet`,
  `Papers.«arxiv-2501.05623».exists_isSOCORPFFeasible_of_mem_orpfFeasibleSet`.
- `Papers.«arxiv-2501.05623».ORPFGrid.fixedStepsGrid`,
  `Papers.«arxiv-2501.05623».ORPFGrid.liftFixedStepsState`,
  `Papers.«arxiv-2501.05623».mem_acFeasibleSet_fixedStepsGrid_iff`,
  `Papers.«arxiv-2501.05623».fixedStepsACFeasibleEquiv`,
  `Papers.«arxiv-2501.05623».orpfObjective_le_of_step3_fixedControllers`,
  `Papers.«arxiv-2501.05623».orpfObjective_le_of_step3_fixedShuntVariables`,
  `Papers.«arxiv-2501.05623».orpfObjective_contRelax_le_optimal_le_step3`.
- `Papers.«arxiv-2501.05623».orpfTwoBusGrid`, `Papers.«arxiv-2501.05623».orpfTwoBusBaseState`,
  `Papers.«arxiv-2501.05623».orpfTwoBusSwitchState`,
  `Papers.«arxiv-2501.05623».acObjective_orpfTwoBusGrid_ge_of_mem_acFeasibleSet`,
  `Papers.«arxiv-2501.05623».orpfTwoBus_strict_cost_savings`,
  `Papers.«arxiv-2501.05623».exists_optimal_orpfTwoBus_strict_savings`.

## Source correspondence

Formalizes the exact bilinear linearization, mixed-integer convex approximations, three-step
solution procedure, and reactive-compensation cost savings of Section IV.A (lines 541–578) of
`main.tex`:
- Exact Williams–McCormick linearization of `\label{eq:orpd_c}`–`\label{eq:orpd_e}`
  (`\cite[\S~9.2]{Williams2013}`, line 541): `IsShuntMcCormickEnvelope`, `IsShuntLinearCore`,
  `shunt_nonlinear_iff_exists_williams_mccormick`, `isORPFFeasible_iff_exists_williams_mccormick`.
- Mixed-integer convex `QCAC-ORPF` and `SOC-ORPF` formulations and their `[0, 1]` continuous
  relaxations (lines 543–545, 556–558, Table II `\label{tab:orpd_results}`):
  `orpfQCACObjective`, `IsQCACORPFFeasible`, `qcacORPFFixedStepSet`, `qcacORPFContRelaxFeasibleSet`,
  `convex_qcacORPFFixedStepSet`, `convex_qcacORPFContRelaxFeasibleSet`, `IsSOCORPFFeasible`,
  `socORPFContRelaxFeasibleSet`, `convex_socORPFContRelaxFeasibleSet`.
- Three-step solution procedure 1)–3) and valid Step 3 upper bound (lines 547–556, Table II
  footnote `‡`): `ORPFGrid.fixedStepsGrid`, `ORPFGrid.liftFixedStepsState`,
  `mem_acFeasibleSet_fixedStepsGrid_iff`, `fixedStepsACFeasibleEquiv`,
  `orpfObjective_le_of_step3_fixedControllers`, `orpfObjective_le_of_step3_fixedShuntVariables`,
  `orpfObjective_contRelax_le_optimal_le_step3`.
- Reactive shunt compensation loss reduction and cost savings (lines 515–518, 560–578):
  `orpfTwoBusGrid`, `orpfTwoBus_strict_cost_savings`, `exists_optimal_orpfTwoBus_strict_savings`.
-/

@[expose] public section

namespace Papers.arxiv_2501_05623

/-! ### 1. Exact Williams–McCormick Linearization, QCAC-ORPF, and SOC-ORPF -/

section WilliamsMcCormickAndConvexORPF

variable {N G E : Type*}

/-- Buswise step-indexed auxiliary vector family `∀ i : N, Fin (grid.nShMax i + 1) → ℝ` hosting
unary step indicators `z` and McCormick product auxiliaries `w`. -/
abbrev ORPFStepVec (grid : ORPFGrid N G E) : Type _ :=
  ∀ i : N, Fin (grid.nShMax i + 1) → ℝ

/-- Bounded four-inequality McCormick envelope linearizing `w = c * z` for continuous squared
voltage `c ∈ [vMinSq, vMaxSq]` and binary selector `z ∈ {0, 1}`. -/
def IsShuntMcCormickEnvelope (vMinSq vMaxSq c z w : ℝ) : Prop :=
  vMinSq * z ≤ w ∧ w ≤ vMaxSq * z ∧
    vMinSq * (1 - z) ≤ c - w ∧ c - w ≤ vMaxSq * (1 - z)
lemma isShuntMcCormickEnvelope_def (vMinSq vMaxSq c z w : ℝ) :
    IsShuntMcCormickEnvelope vMinSq vMaxSq c z w =
      (vMinSq * z ≤ w ∧ w ≤ vMaxSq * z ∧
        vMinSq * (1 - z) ≤ c - w ∧ c - w ≤ vMaxSq * (1 - z)) := rfl
@[simp, grind =] lemma isShuntMcCormickEnvelope_iff {vMinSq vMaxSq c z w : ℝ} :
    IsShuntMcCormickEnvelope vMinSq vMaxSq c z w ↔
      vMinSq * z ≤ w ∧ w ≤ vMaxSq * z ∧
        vMinSq * (1 - z) ≤ c - w ∧ c - w ≤ vMaxSq * (1 - z) := Iff.rfl

/-- Standard four-inequality McCormick envelope `0 ≤ w ∧ w ≤ u * z ∧ 0 ≤ x - w ∧ x - w ≤ u * (1
- z)`
for a binary-continuous product `w = x * z` with `x ∈ [0, u]` and `z ∈ {0, 1}`. -/
def IsMcCormickBinaryProduct (u x z w : ℝ) : Prop :=
  0 ≤ w ∧ w ≤ u * z ∧ 0 ≤ x - w ∧ x - w ≤ u * (1 - z)

/-- **Exact equivalence with `IsMcCormickBinaryProduct`**: shifting `c` and `w` by the
lower voltage bound `vMinSq` reduces `IsShuntMcCormickEnvelope` identically to
`IsMcCormickBinaryProduct (vMaxSq - vMinSq) (c - vMinSq) z (w - vMinSq * z)`. -/
theorem isShuntMcCormickEnvelope_iff_isMcCormickBinaryProduct {vMinSq vMaxSq c z w : ℝ} :
    IsShuntMcCormickEnvelope vMinSq vMaxSq c z w ↔
      IsMcCormickBinaryProduct (vMaxSq - vMinSq) (c - vMinSq) z
        (w - vMinSq * z) := by
  rw [isShuntMcCormickEnvelope_iff, IsMcCormickBinaryProduct]
  simp only [mul_sub, sub_mul, mul_one]
  constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;>
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Binary soundness: if `IsShuntMcCormickEnvelope vMinSq vMaxSq c z w` and
`Optimization.IsBinary z` hold, then `w = c * z`. -/
theorem IsShuntMcCormickEnvelope.eq_mul {vMinSq vMaxSq c z w : ℝ}
    (h : IsShuntMcCormickEnvelope vMinSq vMaxSq c z w) (hz : Optimization.IsBinary z) :
    w = c * z := by
  rcases Optimization.isBinaryVec_iff.mp (fun _ : Unit ↦ hz) () with rfl | rfl
  · obtain ⟨h1, h2, _, _⟩ := h
    linarith
  · obtain ⟨_, _, h3, h4⟩ := h
    linarith

/-- On the box `vMinSq ≤ c ≤ vMaxSq` and `0 ≤ z ≤ 1`, the exact product `w = c * z` satisfies
`IsShuntMcCormickEnvelope`. -/
theorem isShuntMcCormickEnvelope_mul_self {vMinSq vMaxSq c z : ℝ}
    (hc0 : vMinSq ≤ c) (hc1 : c ≤ vMaxSq) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    IsShuntMcCormickEnvelope vMinSq vMaxSq c z (c * z) := by
  refine ⟨mul_le_mul_of_nonneg_right hc0 hz0, mul_le_mul_of_nonneg_right hc1 hz0, ?_, ?_⟩
  · rw [show c - c * z = c * (1 - z) by ring]
    exact mul_le_mul_of_nonneg_right hc0 (sub_nonneg.mpr hz1)
  · rw [show c - c * z = c * (1 - z) by ring]
    exact mul_le_mul_of_nonneg_right hc1 (sub_nonneg.mpr hz1)

/-- Exactness of `IsShuntMcCormickEnvelope` on `vMinSq ≤ c ≤ vMaxSq` for binary `z`. -/
theorem isShuntMcCormickEnvelope_iff_eq_mul {vMinSq vMaxSq c z w : ℝ}
    (hc0 : vMinSq ≤ c) (hc1 : c ≤ vMaxSq) (hz : Optimization.IsBinary z) :
    IsShuntMcCormickEnvelope vMinSq vMaxSq c z w ↔ w = c * z :=
  ⟨fun h ↦ h.eq_mul hz, fun hw ↦ hw ▸ isShuntMcCormickEnvelope_mul_self hc0 hc1 hz.nonneg hz.le_one⟩

/-- Binary integrality predicate `∀ i m, Optimization.IsBinary (z i m)` on `ORPFStepVec grid`. -/
def IsBinaryStepVec (grid : ORPFGrid N G E) (z : ORPFStepVec grid) : Prop :=
  ∀ i : N, Optimization.IsBinaryVec (z i)
lemma isBinaryStepVec_def (grid : ORPFGrid N G E) :
    IsBinaryStepVec grid = fun z : ORPFStepVec grid ↦
      ∀ i : N, Optimization.IsBinaryVec (z i) := rfl
@[simp, grind =] lemma isBinaryStepVec_iff (grid : ORPFGrid N G E) (z : ORPFStepVec grid) :
    IsBinaryStepVec grid z ↔ ∀ i : N, Optimization.IsBinaryVec (z i) := Iff.rfl

/-- Unit-interval box relaxation `∀ i m, 0 ≤ z i m ∧ z i m ≤ 1` on `ORPFStepVec grid`. -/
def IsRelaxedStepVec (grid : ORPFGrid N G E) (z : ORPFStepVec grid) : Prop :=
  ∀ i : N, Optimization.IsUnitIntervalVec (z i)
lemma isRelaxedStepVec_def (grid : ORPFGrid N G E) :
    IsRelaxedStepVec grid = fun z : ORPFStepVec grid ↦
      ∀ i : N, Optimization.IsUnitIntervalVec (z i) := rfl
@[simp, grind =] lemma isRelaxedStepVec_iff (grid : ORPFGrid N G E) (z : ORPFStepVec grid) :
    IsRelaxedStepVec grid z ↔ ∀ i : N, Optimization.IsUnitIntervalVec (z i) := Iff.rfl

/-- Every binary step selector satisfies the unit-interval `[0, 1]` relaxation. -/
theorem IsBinaryStepVec.isRelaxedStepVec {grid : ORPFGrid N G E} {z : ORPFStepVec grid}
    (hz : IsBinaryStepVec grid z) : IsRelaxedStepVec grid z :=
  fun i ↦ (hz i).isUnitIntervalVec

/-- Closedness of the `[0, 1]` relaxed step hypercube `{z | IsRelaxedStepVec grid z}`. -/
theorem isClosed_relaxedStepVec (grid : ORPFGrid N G E) :
    IsClosed {z : ORPFStepVec grid | IsRelaxedStepVec grid z} := by
  have hset : {z : ORPFStepVec grid | IsRelaxedStepVec grid z} =
      ⋂ i : N, ⋂ m : Fin (grid.nShMax i + 1),
        (fun z : ORPFStepVec grid ↦ z i m) ⁻¹' Set.Icc (0 : ℝ) 1 := by
    ext z; simp
  rw [hset]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun m ↦
    isClosed_Icc.preimage ((continuous_apply m).comp (continuous_apply i))

/-- Linear Williams–McCormick shunt discretization system coupling `(y, z, w)` via simplex
normalization, bounded McCormick envelopes, and linear reconstructions of `(nSh, bShVar, qSh)`. -/
def IsShuntLinearCore (grid : ORPFGrid N G E) (y : ORPFState N G E)
    (z w : ORPFStepVec grid) : Prop :=
  (∀ i : N, ∑ m : Fin (grid.nShMax i + 1), z i m = 1) ∧
  (∀ i : N, ∀ m : Fin (grid.nShMax i + 1),
    IsShuntMcCormickEnvelope (grid.baseGrid.vMin i ^ 2) (grid.baseGrid.vMax i ^ 2)
      (y.ac.cDiag i) (z i m) (w i m)) ∧
  (∀ i : N, y.nSh i = ∑ m : Fin (grid.nShMax i + 1), (m.1 : ℝ) * z i m) ∧
  (∀ i : N, y.bShVar i =
    ∑ m : Fin (grid.nShMax i + 1), shuntStepSusceptance grid i (m.1 : ℝ) * z i m) ∧
  (∀ i : N, y.qSh i =
    ∑ m : Fin (grid.nShMax i + 1), shuntStepSusceptance grid i (m.1 : ℝ) * w i m)
lemma isShuntLinearCore_def (grid : ORPFGrid N G E) :
    IsShuntLinearCore grid = fun y z w ↦
      (∀ i : N, ∑ m : Fin (grid.nShMax i + 1), z i m = 1) ∧
      (∀ i : N, ∀ m : Fin (grid.nShMax i + 1),
        IsShuntMcCormickEnvelope (grid.baseGrid.vMin i ^ 2) (grid.baseGrid.vMax i ^ 2)
          (y.ac.cDiag i) (z i m) (w i m)) ∧
      (∀ i : N, y.nSh i = ∑ m : Fin (grid.nShMax i + 1), (m.1 : ℝ) * z i m) ∧
      (∀ i : N, y.bShVar i =
        ∑ m : Fin (grid.nShMax i + 1), shuntStepSusceptance grid i (m.1 : ℝ) * z i m) ∧
      (∀ i : N, y.qSh i =
        ∑ m : Fin (grid.nShMax i + 1), shuntStepSusceptance grid i (m.1 : ℝ) * w i m) := rfl
@[simp, grind =] lemma isShuntLinearCore_iff (grid : ORPFGrid N G E) (y : ORPFState N G E)
    (z w : ORPFStepVec grid) :
    IsShuntLinearCore grid y z w ↔
      (∀ i : N, ∑ m : Fin (grid.nShMax i + 1), z i m = 1) ∧
      (∀ i : N, ∀ m : Fin (grid.nShMax i + 1),
        IsShuntMcCormickEnvelope (grid.baseGrid.vMin i ^ 2) (grid.baseGrid.vMax i ^ 2)
          (y.ac.cDiag i) (z i m) (w i m)) ∧
      (∀ i : N, y.nSh i = ∑ m : Fin (grid.nShMax i + 1), (m.1 : ℝ) * z i m) ∧
      (∀ i : N, y.bShVar i =
        ∑ m : Fin (grid.nShMax i + 1), shuntStepSusceptance grid i (m.1 : ℝ) * z i m) ∧
      (∀ i : N, y.qSh i =
        ∑ m : Fin (grid.nShMax i + 1), shuntStepSusceptance grid i (m.1 : ℝ) * w i m) := Iff.rfl

/-- SOS1 grid representation: `z` is a binary selector vector summing to `1` such that
`val = ∑ m, gridVals m * z m`. -/
def IsSOS1GridRep {ι : Type*} [Fintype ι] (gridVals z : ι → ℝ) (val : ℝ) : Prop :=
  Optimization.IsBinaryVec z ∧ (∑ m : ι, z m = 1) ∧ val = ∑ m : ι, gridVals m * z m

/-- Under `IsBinaryStepVec` and `IsShuntLinearCore`, each bus's selector `z i` forms an SOS1 grid
representation `IsSOS1GridRep` of `y.nSh i` and `y.bShVar i`. -/
theorem isSOS1GridRep_of_isShuntLinearCore {grid : ORPFGrid N G E} {y : ORPFState N G E}
    {z w : ORPFStepVec grid} (hz : IsBinaryStepVec grid z) (hlin : IsShuntLinearCore grid y z w)
    (i : N) :
    IsSOS1GridRep (fun m : Fin (grid.nShMax i + 1) ↦ (m.1 : ℝ)) (z i) (y.nSh i) ∧
      IsSOS1GridRep
        (fun m : Fin (grid.nShMax i + 1) ↦ shuntStepSusceptance grid i (m.1 : ℝ))
        (z i) (y.bShVar i) :=
  ⟨⟨hz i, hlin.1 i, hlin.2.2.1 i⟩, ⟨hz i, hlin.1 i, hlin.2.2.2.1 i⟩⟩

private lemma exists_unique_eq_one_of_isBinaryVec_sum_eq_one {ι : Type*} [Fintype ι]
    {z : ι → ℝ} (hz : Optimization.IsBinaryVec z) (hsum : ∑ m : ι, z m = 1) :
    ∃ m₀ : ι, z m₀ = 1 ∧ ∀ m : ι, m ≠ m₀ → z m = 0 := by
  classical
  have hbin : ∀ m : ι, z m = 0 ∨ z m = 1 := fun m ↦
    Optimization.isBinaryVec_iff.mp hz m
  have hex : ∃ m₀ : ι, z m₀ = 1 := by
    by_contra hnone
    push Not at hnone
    have hall0 : ∀ m : ι, z m = 0 := fun m ↦ (hbin m).resolve_right (hnone m)
    simp [hall0] at hsum
  obtain ⟨m₀, hm₀⟩ := hex
  refine ⟨m₀, hm₀, fun m hm ↦ ?_⟩
  have hnn : ∀ k : ι, 0 ≤ z k := fun k ↦ (Optimization.isBinaryVec_iff.mp hz k).nonneg
  have hle : z m₀ + z m ≤ ∑ k : ι, z k := by
    have hsub : ({m₀, m} : Finset ι) ⊆ Finset.univ := Finset.subset_univ _
    have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ hnn k
    simpa [Finset.sum_pair hm.symm] using hsum_le
  linarith [hnn m]

/-- **Williams–McCormick Exactness Theorem**: under `IsVoltageMagBounded grid.baseGrid y.ac`, an
ORPF state `y` satisfies the bilinear shunt injection, affine step susceptance, and discrete integer
step constraints if and only if there exist binary selectors `z` and McCormick products `w`
satisfying the linear system `IsShuntLinearCore grid y z w`. -/
theorem shunt_nonlinear_iff_exists_williams_mccormick {grid : ORPFGrid N G E} {y : ORPFState N G E}
    (hvmag : IsVoltageMagBounded grid.baseGrid y.ac) :
    (IsShuntReactiveInjection y ∧ IsShuntStepSusceptance grid y ∧ IsDiscreteShuntStep grid y) ↔
      ∃ z w : ORPFStepVec grid, IsBinaryStepVec grid z ∧ IsShuntLinearCore grid y z w := by
  constructor
  · rintro ⟨hqsh, hbsh, hdisc⟩
    let kIdx : ∀ i : N, Fin (grid.nShMax i + 1) :=
      fun i ↦ ⟨(hdisc i).choose, Nat.lt_succ_iff.mpr (hdisc i).choose_spec.1⟩
    have hk_eq : ∀ i : N, y.nSh i = ((kIdx i).1 : ℝ) := fun i ↦ (hdisc i).choose_spec.2
    let z : ORPFStepVec grid := fun i m ↦ if m = kIdx i then 1 else 0
    let w : ORPFStepVec grid := fun i m ↦ y.ac.cDiag i * z i m
    refine ⟨z, w, fun i ↦ Optimization.isBinaryVec_iff.mpr fun m ↦
      Optimization.isBinary_ite (m = kIdx i), ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      dsimp only [z]
      simp
    · intro i m
      have hbin : Optimization.IsBinary (z i m) := Optimization.isBinary_ite (m = kIdx i)
      exact isShuntMcCormickEnvelope_mul_self (hvmag i).1 (hvmag i).2 hbin.nonneg hbin.le_one
    · intro i
      dsimp only [z]
      simp [mul_ite, hk_eq i]
    · intro i
      dsimp only [z]
      simp [mul_ite, hbsh i, hk_eq i]
    · intro i
      have hsum : ∑ m : Fin (grid.nShMax i + 1),
          shuntStepSusceptance grid i (m.1 : ℝ) * w i m =
          (∑ m : Fin (grid.nShMax i + 1),
            shuntStepSusceptance grid i (m.1 : ℝ) * z i m) * y.ac.cDiag i := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        dsimp only [w]; ring
      rw [hsum]
      dsimp only [z]
      simp [mul_ite, hqsh i, hbsh i, hk_eq i]
  · rintro ⟨z, w, hz, hsum1, hmcc, hnsh, hbsh, hqsh⟩
    have hw_eq : ∀ i : N, ∀ m : Fin (grid.nShMax i + 1), w i m = y.ac.cDiag i * z i m :=
      fun i m ↦ (hmcc i m).eq_mul (Optimization.isBinaryVec_iff.mp (hz i) m)
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · rw [hqsh i, hbsh i, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [hw_eq i m]; ring
    · obtain ⟨m, hm1, hm0⟩ := exists_unique_eq_one_of_isBinaryVec_sum_eq_one (hz i) (hsum1 i)
      have hyn : y.nSh i = (m.1 : ℝ) := by
        rw [hnsh i, Finset.sum_eq_single m (fun k _ hk ↦ by rw [hm0 k hk, mul_zero])
          (fun h ↦ absurd (Finset.mem_univ m) h), hm1, mul_one]
      have hyb : y.bShVar i = shuntStepSusceptance grid i (m.1 : ℝ) := by
        rw [hbsh i, Finset.sum_eq_single m (fun k _ hk ↦ by rw [hm0 k hk, mul_zero])
          (fun h ↦ absurd (Finset.mem_univ m) h), hm1, mul_one]
      rw [hyb, hyn]
    · obtain ⟨m, hm1, hm0⟩ := exists_unique_eq_one_of_isBinaryVec_sum_eq_one (hz i) (hsum1 i)
      have hyn : y.nSh i = (m.1 : ℝ) := by
        rw [hnsh i, Finset.sum_eq_single m (fun k _ hk ↦ by rw [hm0 k hk, mul_zero])
          (fun h ↦ absurd (Finset.mem_univ m) h), hm1, mul_one]
      exact ⟨m.1, Nat.lt_succ_iff.mp m.2, hyn⟩

/-- Full mixed-integer ORPF equivalence via the Williams–McCormick linearization. -/
theorem isORPFFeasible_iff_exists_williams_mccormick [Fintype G] [Fintype E]
    (grid : ORPFGrid N G E) (y : ORPFState N G E) :
    IsORPFFeasible grid y ↔
      IsActiveOperationalCore grid.baseGrid y.ac ∧ IsExactVoltageLift grid.baseGrid y.ac ∧
        IsORPFReactiveBalance grid y ∧
        ∃ z w : ORPFStepVec grid, IsBinaryStepVec grid z ∧ IsShuntLinearCore grid y z w := by
  rw [isORPFFeasible_iff]
  refine and_congr_right fun hact ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  exact shunt_nonlinear_iff_exists_williams_mccormick hact.2.2.2.1

/-- Joint convexity of the affine Williams–McCormick shunt constraint set in `(y, z, w)`. -/
theorem convex_shuntLinearCore (grid : ORPFGrid N G E) :
    Convex ℝ {t : ORPFState N G E × ORPFStepVec grid × ORPFStepVec grid |
      IsShuntLinearCore grid t.1 t.2.1 t.2.2} := by
  rintro ⟨y₁, z₁, w₁⟩ ⟨hz1, hm1, hn1, hb1, hq1⟩ ⟨y₂, z₂, w₂⟩ ⟨hz2, hm2, hn2, hb2, hq2⟩
    a b ha hb hab
  refine ⟨fun i ↦ ?_, fun i m ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · simp only [Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hz1 i, hz2 i]
    linarith
  · obtain ⟨h1a, h1b, h1c, h1d⟩ := hm1 i m
    obtain ⟨h2a, h2b, h2c, h2d⟩ := hm2 i m
    simp only [isShuntMcCormickEnvelope_iff, Prod.fst_add, Prod.smul_fst, Prod.snd_add,
      Prod.smul_snd, ORPFState.add_ac, ORPFState.smul_ac, ACState.add_cDiag, ACState.smul_cDiag,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1a' := mul_le_mul_of_nonneg_left h1a ha
    have h2a' := mul_le_mul_of_nonneg_left h2a hb
    have h1b' := mul_le_mul_of_nonneg_left h1b ha
    have h2b' := mul_le_mul_of_nonneg_left h2b hb
    have h1c' := mul_le_mul_of_nonneg_left h1c ha
    have h2c' := mul_le_mul_of_nonneg_left h2c hb
    have h1d' := mul_le_mul_of_nonneg_left h1d ha
    have h2d' := mul_le_mul_of_nonneg_left h2d hb
    have hc1 : grid.baseGrid.vMin i ^ 2 * (1 - (a * z₁ i m + b * z₂ i m)) =
        a * (grid.baseGrid.vMin i ^ 2 * (1 - z₁ i m)) +
          b * (grid.baseGrid.vMin i ^ 2 * (1 - z₂ i m)) := by
      calc grid.baseGrid.vMin i ^ 2 * (1 - (a * z₁ i m + b * z₂ i m))
          = grid.baseGrid.vMin i ^ 2 * ((a + b) - (a * z₁ i m + b * z₂ i m)) := by rw [hab]
        _ = _ := by ring
    have hc2 : grid.baseGrid.vMax i ^ 2 * (1 - (a * z₁ i m + b * z₂ i m)) =
        a * (grid.baseGrid.vMax i ^ 2 * (1 - z₁ i m)) +
          b * (grid.baseGrid.vMax i ^ 2 * (1 - z₂ i m)) := by
      calc grid.baseGrid.vMax i ^ 2 * (1 - (a * z₁ i m + b * z₂ i m))
          = grid.baseGrid.vMax i ^ 2 * ((a + b) - (a * z₁ i m + b * z₂ i m)) := by rw [hab]
        _ = _ := by ring
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, ORPFState.add_nSh,
      ORPFState.smul_nSh, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hn1 i, hn2 i, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  · simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, ORPFState.add_bShVar,
      ORPFState.smul_bShVar, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hb1 i, hb2 i, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  · simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, ORPFState.add_qSh,
      ORPFState.smul_qSh, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hq1 i, hq2 i, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by ring

private lemma continuous_step_z (grid : ORPFGrid N G E) (i : N) (m : Fin (grid.nShMax i + 1)) :
    Continuous (fun t : ORPFState N G E × ORPFStepVec grid × ORPFStepVec grid ↦ t.2.1 i m) :=
  (continuous_apply m).comp ((continuous_apply i).comp (continuous_fst.comp continuous_snd))

private lemma continuous_step_w (grid : ORPFGrid N G E) (i : N) (m : Fin (grid.nShMax i + 1)) :
    Continuous (fun t : ORPFState N G E × ORPFStepVec grid × ORPFStepVec grid ↦ t.2.2 i m) :=
  (continuous_apply m).comp ((continuous_apply i).comp (continuous_snd.comp continuous_snd))

private lemma continuous_step_cDiag (grid : ORPFGrid N G E) (i : N) :
    Continuous (fun t : ORPFState N G E × ORPFStepVec grid × ORPFStepVec grid ↦ t.1.ac.cDiag i) :=
  (ACState.continuous_cDiag_apply i).comp (ORPFState.continuous_ac.comp continuous_fst)

/-- Closedness of the affine Williams–McCormick shunt constraint set in `(y, z, w)`. -/
theorem isClosed_shuntLinearCore (grid : ORPFGrid N G E) :
    IsClosed {t : ORPFState N G E × ORPFStepVec grid × ORPFStepVec grid |
      IsShuntLinearCore grid t.1 t.2.1 t.2.2} := by
  have hset : {t : ORPFState N G E × ORPFStepVec grid × ORPFStepVec grid |
      IsShuntLinearCore grid t.1 t.2.1 t.2.2} =
      (⋂ i : N, {t | ∑ m : Fin (grid.nShMax i + 1), t.2.1 i m = 1}) ∩
      ((⋂ i : N, ⋂ m : Fin (grid.nShMax i + 1),
        {t | IsShuntMcCormickEnvelope (grid.baseGrid.vMin i ^ 2) (grid.baseGrid.vMax i ^ 2)
          (t.1.ac.cDiag i) (t.2.1 i m) (t.2.2 i m)}) ∩
      ((⋂ i : N, {t | t.1.nSh i = ∑ m : Fin (grid.nShMax i + 1), (m.1 : ℝ) * t.2.1 i m}) ∩
      ((⋂ i : N, {t | t.1.bShVar i =
        ∑ m : Fin (grid.nShMax i + 1), shuntStepSusceptance grid i (m.1 : ℝ) * t.2.1 i m}) ∩
      (⋂ i : N, {t | t.1.qSh i =
        ∑ m : Fin (grid.nShMax i + 1), shuntStepSusceptance grid i (m.1 : ℝ) * t.2.2 i m})))) := by
    ext t
    simp only [Set.mem_ofPred_eq, isShuntLinearCore_iff, Set.mem_inter_iff, Set.mem_iInter]
  rw [hset]
  refine (isClosed_iInter fun i ↦ isClosed_eq
      (continuous_finsetSum _ fun m _ ↦ continuous_step_z grid i m) continuous_const).inter
    ((isClosed_iInter fun i ↦ isClosed_iInter fun m ↦ ?_).inter
      ((isClosed_iInter fun i ↦ isClosed_eq
          ((ORPFState.continuous_nSh_apply i).comp continuous_fst)
          (continuous_finsetSum _ fun m _ ↦ continuous_const.mul
            (continuous_step_z grid i m))).inter
        ((isClosed_iInter fun i ↦ isClosed_eq
            ((ORPFState.continuous_bShVar_apply i).comp continuous_fst)
            (continuous_finsetSum _ fun m _ ↦ continuous_const.mul
              (continuous_step_z grid i m))).inter
          (isClosed_iInter fun i ↦ isClosed_eq
            ((ORPFState.continuous_qSh_apply i).comp continuous_fst)
            (continuous_finsetSum _ fun m _ ↦ continuous_const.mul
              (continuous_step_w grid i m))))))
  have hmcc : {t : ORPFState N G E × ORPFStepVec grid × ORPFStepVec grid |
      IsShuntMcCormickEnvelope (grid.baseGrid.vMin i ^ 2) (grid.baseGrid.vMax i ^ 2)
        (t.1.ac.cDiag i) (t.2.1 i m) (t.2.2 i m)} =
      {t | grid.baseGrid.vMin i ^ 2 * t.2.1 i m ≤ t.2.2 i m} ∩
      ({t | t.2.2 i m ≤ grid.baseGrid.vMax i ^ 2 * t.2.1 i m} ∩
      ({t | grid.baseGrid.vMin i ^ 2 * (1 - t.2.1 i m) ≤ t.1.ac.cDiag i - t.2.2 i m} ∩
        {t | t.1.ac.cDiag i - t.2.2 i m ≤ grid.baseGrid.vMax i ^ 2 * (1 - t.2.1 i m)})) := by
    ext t; simp only [Set.mem_ofPred_eq, isShuntMcCormickEnvelope_iff, Set.mem_inter_iff]
  rw [hmcc]
  exact (isClosed_le (continuous_const.mul (continuous_step_z grid i m))
      (continuous_step_w grid i m)).inter
    ((isClosed_le (continuous_step_w grid i m)
        (continuous_const.mul (continuous_step_z grid i m))).inter
      ((isClosed_le (continuous_const.mul (continuous_const.sub (continuous_step_z grid i m)))
          ((continuous_step_cDiag grid i).sub (continuous_step_w grid i m))).inter
        (isClosed_le ((continuous_step_cDiag grid i).sub (continuous_step_w grid i m))
          (continuous_const.mul (continuous_const.sub (continuous_step_z grid i m))))))

/-- Convexity of the `[0, 1]` relaxed step hypercube `{z | IsRelaxedStepVec grid z}`. -/
theorem convex_relaxedStepVec (grid : ORPFGrid N G E) :
    Convex ℝ {z : ORPFStepVec grid | IsRelaxedStepVec grid z} :=
  fun _ hx _ hy _ _ ha hb hab i m ↦ (convex_Icc (0 : ℝ) 1) (hx i m) (hy i m) ha hb hab

/-- Penalized QCAC-ORPF objective `orpfObjective grid y + rho * totalSlack xi`. -/
def orpfQCACObjective [Fintype N] [Fintype G] [Fintype E]
    (grid : ORPFGrid N G E) (rho : ℝ) (y : ORPFState N G E) (xi : QCACSlack N E) : ℝ :=
  orpfObjective grid y + rho * totalSlack xi
lemma orpfQCACObjective_def [Fintype N] [Fintype G] [Fintype E]
    (grid : ORPFGrid N G E) (rho : ℝ) :
    orpfQCACObjective grid rho = fun y xi ↦ orpfObjective grid y + rho * totalSlack xi := rfl
@[simp, grind =] lemma orpfQCACObjective_apply [Fintype N] [Fintype G] [Fintype E]
    (grid : ORPFGrid N G E) (rho : ℝ) (y : ORPFState N G E) (xi : QCACSlack N E) :
    orpfQCACObjective grid rho y xi = orpfObjective grid y + rho * totalSlack xi := rfl

/-- Continuous constraint core of the convexified QCAC-ORPF formulation prior to step
integrality. -/
def IsQCACORPFCore [Fintype G] [Fintype E]
    (grid : ORPFGrid N G E) (vBaseRe vBaseIm : N → ℝ)
    (y : ORPFState N G E) (xi : QCACSlack N E) (z w : ORPFStepVec grid) : Prop :=
  IsActiveOperationalCore grid.baseGrid y.ac ∧ IsORPFReactiveBalance grid y ∧
    IsQCACVoltageApprox grid.baseGrid vBaseRe vBaseIm y.ac xi ∧ IsShuntLinearCore grid y z w
lemma isQCACORPFCore_def [Fintype G] [Fintype E]
    (grid : ORPFGrid N G E) (vBaseRe vBaseIm : N → ℝ) :
    IsQCACORPFCore grid vBaseRe vBaseIm = fun y xi z w ↦
      IsActiveOperationalCore grid.baseGrid y.ac ∧ IsORPFReactiveBalance grid y ∧
        IsQCACVoltageApprox grid.baseGrid vBaseRe vBaseIm y.ac xi ∧
        IsShuntLinearCore grid y z w := rfl
@[simp, grind =] lemma isQCACORPFCore_iff [Fintype G] [Fintype E]
    (grid : ORPFGrid N G E) (vBaseRe vBaseIm : N → ℝ)
    (y : ORPFState N G E) (xi : QCACSlack N E) (z w : ORPFStepVec grid) :
    IsQCACORPFCore grid vBaseRe vBaseIm y xi z w ↔
      IsActiveOperationalCore grid.baseGrid y.ac ∧ IsORPFReactiveBalance grid y ∧
        IsQCACVoltageApprox grid.baseGrid vBaseRe vBaseIm y.ac xi ∧
        IsShuntLinearCore grid y z w := Iff.rfl

/-- Mixed-integer convex QCAC-ORPF feasibility predicate with binary step selectors `z`. -/
def IsQCACORPFFeasible [Fintype G] [Fintype E]
    (grid : ORPFGrid N G E) (vBaseRe vBaseIm : N → ℝ)
    (y : ORPFState N G E) (xi : QCACSlack N E) (z w : ORPFStepVec grid) : Prop :=
  IsQCACORPFCore grid vBaseRe vBaseIm y xi z w ∧ IsBinaryStepVec grid z
@[simp, grind =] lemma isQCACORPFFeasible_iff [Fintype G] [Fintype E]
    (grid : ORPFGrid N G E) (vBaseRe vBaseIm : N → ℝ)
    (y : ORPFState N G E) (xi : QCACSlack N E) (z w : ORPFStepVec grid) :
    IsQCACORPFFeasible grid vBaseRe vBaseIm y xi z w ↔
      IsQCACORPFCore grid vBaseRe vBaseIm y xi z w ∧ IsBinaryStepVec grid z := Iff.rfl

/-- Feasible region of the mixed-integer convex QCAC-ORPF problem. -/
def qcacORPFFeasibleSet [Fintype G] [Fintype E]
    (grid : ORPFGrid N G E) (vBaseRe vBaseIm : N → ℝ) :
    Set (ORPFState N G E × QCACSlack N E × ORPFStepVec grid × ORPFStepVec grid) :=
  {t | IsQCACORPFFeasible grid vBaseRe vBaseIm t.1 t.2.1 t.2.2.1 t.2.2.2}
@[simp, grind =] lemma mem_qcacORPFFeasibleSet_iff [Fintype G] [Fintype E]
    (grid : ORPFGrid N G E) (vBaseRe vBaseIm : N → ℝ)
    (t : ORPFState N G E × QCACSlack N E × ORPFStepVec grid × ORPFStepVec grid) :
    t ∈ qcacORPFFeasibleSet grid vBaseRe vBaseIm ↔
      IsQCACORPFFeasible grid vBaseRe vBaseIm t.1 t.2.1 t.2.2.1 t.2.2.2 := Iff.rfl

/-- Continuous `[0, 1]` relaxation feasibility predicate for QCAC-ORPF. -/
def IsQCACORPFContRelaxFeasible [Fintype G] [Fintype E]
    (grid : ORPFGrid N G E) (vBaseRe vBaseIm : N → ℝ)
    (y : ORPFState N G E) (xi : QCACSlack N E) (z w : ORPFStepVec grid) : Prop :=
  IsQCACORPFCore grid vBaseRe vBaseIm y xi z w ∧ IsRelaxedStepVec grid z
@[simp, grind =] lemma isQCACORPFContRelaxFeasible_iff [Fintype G] [Fintype E]
    (grid : ORPFGrid N G E) (vBaseRe vBaseIm : N → ℝ)
    (y : ORPFState N G E) (xi : QCACSlack N E) (z w : ORPFStepVec grid) :
    IsQCACORPFContRelaxFeasible grid vBaseRe vBaseIm y xi z w ↔
      IsQCACORPFCore grid vBaseRe vBaseIm y xi z w ∧ IsRelaxedStepVec grid z := Iff.rfl

/-- Continuous fiber of QCAC-ORPF over `(y, xi, w)` for any fixed step selector `z` (in particular
any binary `z`). -/
def qcacORPFFixedStepSet [Fintype G] [Fintype E]
    (grid : ORPFGrid N G E) (vBaseRe vBaseIm : N → ℝ) (z : ORPFStepVec grid) :
    Set (ORPFState N G E × QCACSlack N E × ORPFStepVec grid) :=
  {t | IsQCACORPFCore grid vBaseRe vBaseIm t.1 t.2.1 z t.2.2}
@[simp, grind =] lemma mem_qcacORPFFixedStepSet_iff [Fintype G] [Fintype E]
    (grid : ORPFGrid N G E) (vBaseRe vBaseIm : N → ℝ) (z : ORPFStepVec grid)
    (t : ORPFState N G E × QCACSlack N E × ORPFStepVec grid) :
    t ∈ qcacORPFFixedStepSet grid vBaseRe vBaseIm z ↔
      IsQCACORPFCore grid vBaseRe vBaseIm t.1 t.2.1 z t.2.2 := Iff.rfl

/-- Full `[0, 1]` continuous-relaxation feasible region of QCAC-ORPF in `(y, xi, z, w)`. -/
def qcacORPFContRelaxFeasibleSet [Fintype G] [Fintype E]
    (grid : ORPFGrid N G E) (vBaseRe vBaseIm : N → ℝ) :
    Set (ORPFState N G E × QCACSlack N E × ORPFStepVec grid × ORPFStepVec grid) :=
  {t | IsQCACORPFContRelaxFeasible grid vBaseRe vBaseIm t.1 t.2.1 t.2.2.1 t.2.2.2}
@[simp, grind =] lemma mem_qcacORPFContRelaxFeasibleSet_iff [Fintype G] [Fintype E]
    (grid : ORPFGrid N G E) (vBaseRe vBaseIm : N → ℝ)
    (t : ORPFState N G E × QCACSlack N E × ORPFStepVec grid × ORPFStepVec grid) :
    t ∈ qcacORPFContRelaxFeasibleSet grid vBaseRe vBaseIm ↔
      IsQCACORPFContRelaxFeasible grid vBaseRe vBaseIm t.1 t.2.1 t.2.2.1 t.2.2.2 := Iff.rfl

private theorem convex_qcacORPFCoreSet [Fintype G] [Fintype E]
    (grid : ORPFGrid N G E) (vBaseRe vBaseIm : N → ℝ) :
    Convex ℝ {t : ORPFState N G E × QCACSlack N E × ORPFStepVec grid × ORPFStepVec grid |
      IsQCACORPFCore grid vBaseRe vBaseIm t.1 t.2.1 t.2.2.1 t.2.2.2} := by
  let L_ac : (ORPFState N G E × QCACSlack N E × ORPFStepVec grid × ORPFStepVec grid) →ₗ[ℝ]
      ACState N G E :=
    ORPFState.acLM.comp (LinearMap.fst ℝ _ _)
  let L_y : (ORPFState N G E × QCACSlack N E × ORPFStepVec grid × ORPFStepVec grid) →ₗ[ℝ]
      ORPFState N G E :=
    LinearMap.fst ℝ _ _
  let L_qcac : (ORPFState N G E × QCACSlack N E × ORPFStepVec grid × ORPFStepVec grid) →ₗ[ℝ]
      (ACState N G E × QCACSlack N E) :=
    L_ac.prod ((LinearMap.fst ℝ _ _).comp (LinearMap.snd ℝ _ _))
  let L_shunt : (ORPFState N G E × QCACSlack N E × ORPFStepVec grid × ORPFStepVec grid) →ₗ[ℝ]
      (ORPFState N G E × ORPFStepVec grid × ORPFStepVec grid) :=
    L_y.prod ((LinearMap.snd ℝ _ _).comp (LinearMap.snd ℝ _ _))
  have hset : {t : ORPFState N G E × QCACSlack N E × ORPFStepVec grid × ORPFStepVec grid |
      IsQCACORPFCore grid vBaseRe vBaseIm t.1 t.2.1 t.2.2.1 t.2.2.2} =
      (L_ac ⁻¹' activeOperationalCoreSet grid.baseGrid) ∩
      ((L_y ⁻¹' {y | IsORPFReactiveBalance grid y}) ∩
      ((L_qcac ⁻¹' qcacVoltageApproxSet grid.baseGrid vBaseRe vBaseIm) ∩
        (L_shunt ⁻¹' {s | IsShuntLinearCore grid s.1 s.2.1 s.2.2}))) := rfl
  rw [hset]
  exact ((convex_activeOperationalCoreSet grid.baseGrid).linear_preimage L_ac).inter
    (((convex_orpfReactiveBalance grid).linear_preimage L_y).inter
      (((convex_qcacVoltageApproxSet grid.baseGrid vBaseRe vBaseIm).linear_preimage L_qcac).inter
        ((convex_shuntLinearCore grid).linear_preimage L_shunt)))

private theorem isClosed_qcacORPFCoreSet [Fintype G] [Fintype E]
    (grid : ORPFGrid N G E) (vBaseRe vBaseIm : N → ℝ) :
    IsClosed {t : ORPFState N G E × QCACSlack N E × ORPFStepVec grid × ORPFStepVec grid |
      IsQCACORPFCore grid vBaseRe vBaseIm t.1 t.2.1 t.2.2.1 t.2.2.2} := by
  have hset : {t : ORPFState N G E × QCACSlack N E × ORPFStepVec grid × ORPFStepVec grid |
      IsQCACORPFCore grid vBaseRe vBaseIm t.1 t.2.1 t.2.2.1 t.2.2.2} =
      ((ORPFState.ac ∘ Prod.fst) ⁻¹' activeOperationalCoreSet grid.baseGrid) ∩
      ((Prod.fst ⁻¹' {y | IsORPFReactiveBalance grid y}) ∩
      (((fun t : ORPFState N G E × QCACSlack N E × ORPFStepVec grid × ORPFStepVec grid ↦
          (t.1.ac, t.2.1)) ⁻¹' qcacVoltageApproxSet grid.baseGrid vBaseRe vBaseIm) ∩
        ((fun t : ORPFState N G E × QCACSlack N E × ORPFStepVec grid × ORPFStepVec grid ↦
          (t.1, t.2.2)) ⁻¹' {s | IsShuntLinearCore grid s.1 s.2.1 s.2.2}))) := by
    ext t
    simp only [Set.mem_ofPred_eq, isQCACORPFCore_iff, Set.mem_inter_iff, Set.mem_preimage,
      Function.comp_apply, mem_activeOperationalCoreSet_iff, mem_qcacVoltageApproxSet_iff]
  rw [hset]
  exact ((isClosed_activeOperationalCoreSet grid.baseGrid).preimage
      (ORPFState.continuous_ac.comp continuous_fst)).inter
    (((isClosed_orpfReactiveBalance grid).preimage continuous_fst).inter
      (((isClosed_qcacVoltageApproxSet grid.baseGrid vBaseRe vBaseIm).preimage
          ((ORPFState.continuous_ac.comp continuous_fst).prodMk
            (continuous_fst.comp continuous_snd))).inter
        ((isClosed_shuntLinearCore grid).preimage
          (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))))

/-- **Joint convexity of `qcacORPFFixedStepSet`**: fixing `z` (in particular to any binary vector)
renders QCAC-ORPF a jointly convex optimization problem in `(y, xi, w)`. -/
theorem convex_qcacORPFFixedStepSet [Fintype G] [Fintype E]
    (grid : ORPFGrid N G E) (vBaseRe vBaseIm : N → ℝ) (z : ORPFStepVec grid) :
    Convex ℝ (qcacORPFFixedStepSet grid vBaseRe vBaseIm z) := by
  let ι : (ORPFState N G E × QCACSlack N E × ORPFStepVec grid) →ᵃ[ℝ]
      (ORPFState N G E × QCACSlack N E × ORPFStepVec grid × ORPFStepVec grid) :=
    { toFun := fun t ↦ (t.1, t.2.1, z, t.2.2)
      linear := (LinearMap.fst ℝ _ _).prod
        (((LinearMap.fst ℝ _ _).comp (LinearMap.snd ℝ _ _)).prod
          ((0 : _ →ₗ[ℝ] ORPFStepVec grid).prod
            ((LinearMap.snd ℝ _ _).comp (LinearMap.snd ℝ _ _))))
      map_vadd' := fun p v ↦
        Prod.ext rfl (Prod.ext rfl (Prod.ext (zero_add z).symm rfl)) }
  have hpre : qcacORPFFixedStepSet grid vBaseRe vBaseIm z =
      ι ⁻¹' {t | IsQCACORPFCore grid vBaseRe vBaseIm t.1 t.2.1 t.2.2.1 t.2.2.2} := rfl
  rw [hpre]
  exact (convex_qcacORPFCoreSet grid vBaseRe vBaseIm).affine_preimage ι

/-- Closedness of `qcacORPFFixedStepSet` for any fixed step selector `z`. -/
theorem isClosed_qcacORPFFixedStepSet [Fintype G] [Fintype E]
    (grid : ORPFGrid N G E) (vBaseRe vBaseIm : N → ℝ) (z : ORPFStepVec grid) :
    IsClosed (qcacORPFFixedStepSet grid vBaseRe vBaseIm z) :=
  (isClosed_qcacORPFCoreSet grid vBaseRe vBaseIm).preimage
    (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
      (continuous_const.prodMk (continuous_snd.comp continuous_snd))))

/-- **Joint convexity of `qcacORPFContRelaxFeasibleSet`**: the `[0, 1]` continuous relaxation of
QCAC-ORPF is jointly convex in `(y, xi, z, w)`. -/
theorem convex_qcacORPFContRelaxFeasibleSet [Fintype G] [Fintype E]
    (grid : ORPFGrid N G E) (vBaseRe vBaseIm : N → ℝ) :
    Convex ℝ (qcacORPFContRelaxFeasibleSet grid vBaseRe vBaseIm) := by
  let L_z : (ORPFState N G E × QCACSlack N E × ORPFStepVec grid × ORPFStepVec grid) →ₗ[ℝ]
      ORPFStepVec grid :=
    (LinearMap.fst ℝ _ _).comp ((LinearMap.snd ℝ _ _).comp (LinearMap.snd ℝ _ _))
  have hset : qcacORPFContRelaxFeasibleSet grid vBaseRe vBaseIm =
      {t | IsQCACORPFCore grid vBaseRe vBaseIm t.1 t.2.1 t.2.2.1 t.2.2.2} ∩
      (L_z ⁻¹' {z | IsRelaxedStepVec grid z}) := rfl
  rw [hset]
  exact (convex_qcacORPFCoreSet grid vBaseRe vBaseIm).inter
    ((convex_relaxedStepVec grid).linear_preimage L_z)

/-- Closedness of `qcacORPFContRelaxFeasibleSet`. -/
theorem isClosed_qcacORPFContRelaxFeasibleSet [Fintype G] [Fintype E]
    (grid : ORPFGrid N G E) (vBaseRe vBaseIm : N → ℝ) :
    IsClosed (qcacORPFContRelaxFeasibleSet grid vBaseRe vBaseIm) := by
  have hset : qcacORPFContRelaxFeasibleSet grid vBaseRe vBaseIm =
      {t | IsQCACORPFCore grid vBaseRe vBaseIm t.1 t.2.1 t.2.2.1 t.2.2.2} ∩
      ((fun t : ORPFState N G E × QCACSlack N E × ORPFStepVec grid × ORPFStepVec grid ↦ t.2.2.1) ⁻¹'
        {z | IsRelaxedStepVec grid z}) := rfl
  rw [hset]
  exact (isClosed_qcacORPFCoreSet grid vBaseRe vBaseIm).inter
    ((isClosed_relaxedStepVec grid).preimage
      (continuous_fst.comp (continuous_snd.comp continuous_snd)))

/-- Inclusion `qcacORPFFeasibleSet grid vBaseRe vBaseIm ⊆
qcacORPFContRelaxFeasibleSet grid vBaseRe vBaseIm`. -/
theorem qcacORPFFeasibleSet_subset_contRelax [Fintype G] [Fintype E]
    (grid : ORPFGrid N G E) (vBaseRe vBaseIm : N → ℝ) :
    qcacORPFFeasibleSet grid vBaseRe vBaseIm ⊆
      qcacORPFContRelaxFeasibleSet grid vBaseRe vBaseIm :=
  fun _ ⟨hcore, hz⟩ ↦ ⟨hcore, hz.isRelaxedStepVec⟩

/-- **Canonical Lifting of Exact ORPF into `QCAC-ORPF`**: every exact mixed-integer ORPF state
`y ∈ orpfFeasibleSet grid` lifts around any base voltage profile `(vBaseRe, vBaseIm)` to a
mixed-integer feasible `QCAC-ORPF` tuple using `minimalQCACSlack`. -/
theorem exists_mem_qcacORPFFeasibleSet_of_mem_orpfFeasibleSet [Fintype G] [Fintype E]
    {grid : ORPFGrid N G E} (vBaseRe vBaseIm : N → ℝ) {y : ORPFState N G E}
    (hy : y ∈ orpfFeasibleSet grid) :
    ∃ z w : ORPFStepVec grid,
      (y, minimalQCACSlack grid.baseGrid vBaseRe vBaseIm y.ac, z, w) ∈
        qcacORPFFeasibleSet grid vBaseRe vBaseIm := by
  have hqcac := isQCACVoltageApprox_minimalQCACSlack grid.baseGrid vBaseRe vBaseIm
    (fun i ↦ (hy.2.1.1 i).ge)
  obtain ⟨hact, _, hbal, z, w, hz, hlin⟩ :=
    (isORPFFeasible_iff_exists_williams_mccormick grid y).mp hy
  exact ⟨z, w, ⟨hact, hbal, hqcac, hlin⟩, hz⟩

/-- **Zero-Slack Exactness of `QCAC-ORPF`**: any zero-slack mixed-integer `QCAC-ORPF` solution
`(y, 0, z, w)` recovers an exact mixed-integer AC-feasible ORPF state `y ∈ orpfFeasibleSet grid`
whose nodal voltages match `(vBaseRe, vBaseIm)`. -/
theorem mem_orpfFeasibleSet_of_zeroSlack_qcacORPFFeasible [Fintype G] [Fintype E]
    {grid : ORPFGrid N G E} {vBaseRe vBaseIm : N → ℝ} {y : ORPFState N G E}
    {z w : ORPFStepVec grid}
    (h : (y, (0 : QCACSlack N E), z, w) ∈ qcacORPFFeasibleSet grid vBaseRe vBaseIm) :
    y ∈ orpfFeasibleSet grid ∧ y.ac.vRe = vBaseRe ∧ y.ac.vIm = vBaseIm := by
  obtain ⟨⟨hact, hbal, hqc0, hlin⟩, hz⟩ := h
  obtain ⟨hqsh, hbsh, hdisc⟩ :=
    (shunt_nonlinear_iff_exists_williams_mccormick hact.2.2.2.1).mpr ⟨z, w, hz, hlin⟩
  let gVar : PowerGrid N G E := { grid.baseGrid with bSh := y.bShVar }
  have hreact : IsReactivePowerBalance gVar y.ac := fun i ↦ by
    have hr := hbal i; rw [hqsh i] at hr; exact hr
  have hz0 : IsZeroSlackQCACFeasible gVar vBaseRe vBaseIm y.ac :=
    ⟨⟨hact.1, hreact, hact.2⟩, hqc0⟩
  obtain ⟨⟨_, hlift⟩, hvRe, hvIm⟩ :=
    (isZeroSlackQCACFeasible_iff gVar vBaseRe vBaseIm y.ac).mp hz0
  exact ⟨⟨hact, hlift, hbal, hqsh, hbsh, hdisc⟩, hvRe, hvIm⟩

/-- Convexity of `orpfQCACObjective` on any convex QCAC-ORPF subset under convex unit costs. -/
theorem convexOn_orpfQCACObjective [Fintype N] [Fintype G] [Fintype E]
    {grid : ORPFGrid N G E} (rho : ℝ) {W : Type*} [AddCommGroup W] [Module ℝ W]
    {S : Set (ORPFState N G E × QCACSlack N E × W)} (hS : Convex ℝ S)
    (hcost : ∀ k : G, ConvexOn ℝ
      (Set.Icc (grid.baseGrid.pMin k) (grid.baseGrid.pMax k)) (grid.baseGrid.genCost k))
    (hgen : ∀ t ∈ S, IsActiveGenBounded grid.baseGrid t.1.ac) :
    ConvexOn ℝ S (fun t ↦ orpfQCACObjective grid rho t.1 t.2.1) := by
  let L : (ORPFState N G E × QCACSlack N E × W) →ₗ[ℝ] (ACState N G E × QCACSlack N E) :=
    (ORPFState.acLM.comp (LinearMap.fst ℝ _ _)).prod
      ((LinearMap.fst ℝ _ _).comp (LinearMap.snd ℝ _ _))
  have hobj : (fun t : ORPFState N G E × QCACSlack N E × W ↦
      orpfQCACObjective grid rho t.1 t.2.1) =
      (fun p : ACState N G E × QCACSlack N E ↦ qcacObjective grid.baseGrid rho p.1 p.2) ∘ L := by
    ext t; simp [L]
  rw [hobj]
  have himg_conv : Convex ℝ (L '' S) := hS.linear_image L
  have hconv := convexOn_qcacObjective (grid := grid.baseGrid) rho himg_conv hcost
    (by rintro _ ⟨t, ht, rfl⟩; exact hgen t ht)
  exact (hconv.comp_linearMap L).subset (fun t ht ↦ ⟨t, ht, rfl⟩) hS

/-- Continuous constraint core of the companion second-order conic `SOC-ORPF` formulation. -/
def IsSOCORPFCore [Fintype G] [Fintype E]
    (grid : ORPFGrid N G E) (y : ORPFState N G E) (z w : ORPFStepVec grid) : Prop :=
  IsActiveOperationalCore grid.baseGrid y.ac ∧ IsORPFReactiveBalance grid y ∧
    IsSOCVoltageRelaxed grid.baseGrid y.ac ∧ IsShuntLinearCore grid y z w
@[simp, grind =] lemma isSOCORPFCore_iff [Fintype G] [Fintype E]
    (grid : ORPFGrid N G E) (y : ORPFState N G E) (z w : ORPFStepVec grid) :
    IsSOCORPFCore grid y z w ↔
      IsActiveOperationalCore grid.baseGrid y.ac ∧ IsORPFReactiveBalance grid y ∧
        IsSOCVoltageRelaxed grid.baseGrid y.ac ∧ IsShuntLinearCore grid y z w := Iff.rfl

/-- Mixed-integer second-order conic `SOC-ORPF` feasibility predicate with binary selectors `z`. -/
def IsSOCORPFFeasible [Fintype G] [Fintype E]
    (grid : ORPFGrid N G E) (y : ORPFState N G E) (z w : ORPFStepVec grid) : Prop :=
  IsSOCORPFCore grid y z w ∧ IsBinaryStepVec grid z
@[simp, grind =] lemma isSOCORPFFeasible_iff [Fintype G] [Fintype E]
    (grid : ORPFGrid N G E) (y : ORPFState N G E) (z w : ORPFStepVec grid) :
    IsSOCORPFFeasible grid y z w ↔
      IsSOCORPFCore grid y z w ∧ IsBinaryStepVec grid z := Iff.rfl

/-- Continuous fiber of `SOC-ORPF` over `(y, w)` for any fixed step selector `z`. -/
def socORPFFixedStepSet [Fintype G] [Fintype E]
    (grid : ORPFGrid N G E) (z : ORPFStepVec grid) :
    Set (ORPFState N G E × ORPFStepVec grid) :=
  {t | IsSOCORPFCore grid t.1 z t.2}
@[simp, grind =] lemma mem_socORPFFixedStepSet_iff [Fintype G] [Fintype E]
    (grid : ORPFGrid N G E) (z : ORPFStepVec grid) (t : ORPFState N G E × ORPFStepVec grid) :
    t ∈ socORPFFixedStepSet grid z ↔ IsSOCORPFCore grid t.1 z t.2 := Iff.rfl

/-- Continuous `[0, 1]` relaxation feasibility predicate for `SOC-ORPF`. -/
def IsSOCORPFContRelaxFeasible [Fintype G] [Fintype E]
    (grid : ORPFGrid N G E) (y : ORPFState N G E) (z w : ORPFStepVec grid) : Prop :=
  IsSOCORPFCore grid y z w ∧ IsRelaxedStepVec grid z
@[simp, grind =] lemma isSOCORPFContRelaxFeasible_iff [Fintype G] [Fintype E]
    (grid : ORPFGrid N G E) (y : ORPFState N G E) (z w : ORPFStepVec grid) :
    IsSOCORPFContRelaxFeasible grid y z w ↔
      IsSOCORPFCore grid y z w ∧ IsRelaxedStepVec grid z := Iff.rfl

/-- Full `[0, 1]` continuous-relaxation feasible region of `SOC-ORPF` in `(y, z, w)`. -/
def socORPFContRelaxFeasibleSet [Fintype G] [Fintype E] (grid : ORPFGrid N G E) :
    Set (ORPFState N G E × ORPFStepVec grid × ORPFStepVec grid) :=
  {t | IsSOCORPFContRelaxFeasible grid t.1 t.2.1 t.2.2}
@[simp, grind =] lemma mem_socORPFContRelaxFeasibleSet_iff [Fintype G] [Fintype E]
    (grid : ORPFGrid N G E) (t : ORPFState N G E × ORPFStepVec grid × ORPFStepVec grid) :
    t ∈ socORPFContRelaxFeasibleSet grid ↔
      IsSOCORPFContRelaxFeasible grid t.1 t.2.1 t.2.2 := Iff.rfl

private theorem convex_socORPFCoreSet [Fintype G] [Fintype E] (grid : ORPFGrid N G E) :
    Convex ℝ {t : ORPFState N G E × ORPFStepVec grid × ORPFStepVec grid |
      IsSOCORPFCore grid t.1 t.2.1 t.2.2} := by
  let L_ac : (ORPFState N G E × ORPFStepVec grid × ORPFStepVec grid) →ₗ[ℝ] ACState N G E :=
    ORPFState.acLM.comp (LinearMap.fst ℝ _ _)
  let L_y : (ORPFState N G E × ORPFStepVec grid × ORPFStepVec grid) →ₗ[ℝ] ORPFState N G E :=
    LinearMap.fst ℝ _ _
  have hset : {t : ORPFState N G E × ORPFStepVec grid × ORPFStepVec grid |
      IsSOCORPFCore grid t.1 t.2.1 t.2.2} =
      (L_ac ⁻¹' activeOperationalCoreSet grid.baseGrid) ∩
      ((L_y ⁻¹' {y | IsORPFReactiveBalance grid y}) ∩
      ((L_ac ⁻¹' socVoltageRelaxedSet grid.baseGrid) ∩
        {s | IsShuntLinearCore grid s.1 s.2.1 s.2.2})) := by
    ext t
    simp only [Set.mem_ofPred_eq, isSOCORPFCore_iff, Set.mem_inter_iff, Set.mem_preimage,
      mem_activeOperationalCoreSet_iff, mem_socVoltageRelaxedSet_iff, L_ac, L_y,
      LinearMap.comp_apply, LinearMap.fst_apply, ORPFState.acLM_apply]
  rw [hset]
  exact ((convex_activeOperationalCoreSet grid.baseGrid).linear_preimage L_ac).inter
    (((convex_orpfReactiveBalance grid).linear_preimage L_y).inter
      (((convex_socVoltageRelaxedSet grid.baseGrid).linear_preimage L_ac).inter
        (convex_shuntLinearCore grid)))

/-- Joint convexity of `socORPFFixedStepSet` for any fixed step selector `z`. -/
theorem convex_socORPFFixedStepSet [Fintype G] [Fintype E]
    (grid : ORPFGrid N G E) (z : ORPFStepVec grid) :
    Convex ℝ (socORPFFixedStepSet grid z) := by
  let ι : (ORPFState N G E × ORPFStepVec grid) →ᵃ[ℝ]
      (ORPFState N G E × ORPFStepVec grid × ORPFStepVec grid) :=
    { toFun := fun t ↦ (t.1, z, t.2)
      linear := (LinearMap.fst ℝ _ _).prod
        ((0 : _ →ₗ[ℝ] ORPFStepVec grid).prod (LinearMap.snd ℝ _ _))
      map_vadd' := fun p v ↦ Prod.ext rfl (Prod.ext (zero_add z).symm rfl) }
  have hpre : socORPFFixedStepSet grid z =
      ι ⁻¹' {t | IsSOCORPFCore grid t.1 t.2.1 t.2.2} := rfl
  rw [hpre]
  exact (convex_socORPFCoreSet grid).affine_preimage ι

/-- **Joint convexity of `socORPFContRelaxFeasibleSet`**: the `[0, 1]` continuous relaxation of
`SOC-ORPF` is jointly convex in `(y, z, w)`. -/
theorem convex_socORPFContRelaxFeasibleSet [Fintype G] [Fintype E] (grid : ORPFGrid N G E) :
    Convex ℝ (socORPFContRelaxFeasibleSet grid) := by
  let L_z : (ORPFState N G E × ORPFStepVec grid × ORPFStepVec grid) →ₗ[ℝ] ORPFStepVec grid :=
    (LinearMap.fst ℝ _ _).comp (LinearMap.snd ℝ _ _)
  have hset : socORPFContRelaxFeasibleSet grid =
      {t | IsSOCORPFCore grid t.1 t.2.1 t.2.2} ∩ (L_z ⁻¹' {z | IsRelaxedStepVec grid z}) := rfl
  rw [hset]
  exact (convex_socORPFCoreSet grid).inter ((convex_relaxedStepVec grid).linear_preimage L_z)

/-- Closedness of `socORPFContRelaxFeasibleSet`. -/
theorem isClosed_socORPFContRelaxFeasibleSet [Fintype G] [Fintype E] (grid : ORPFGrid N G E) :
    IsClosed (socORPFContRelaxFeasibleSet grid) := by
  have hset : socORPFContRelaxFeasibleSet grid =
      (((ORPFState.ac ∘ Prod.fst) ⁻¹' activeOperationalCoreSet grid.baseGrid) ∩
      ((Prod.fst ⁻¹' {y | IsORPFReactiveBalance grid y}) ∩
      (((ORPFState.ac ∘ Prod.fst) ⁻¹' socVoltageRelaxedSet grid.baseGrid) ∩
        {s | IsShuntLinearCore grid s.1 s.2.1 s.2.2}))) ∩
      ((Prod.fst ∘ Prod.snd) ⁻¹' {z | IsRelaxedStepVec grid z}) := by
    ext t
    simp only [mem_socORPFContRelaxFeasibleSet_iff, isSOCORPFContRelaxFeasible_iff,
      isSOCORPFCore_iff, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq,
      Function.comp_apply, mem_activeOperationalCoreSet_iff, mem_socVoltageRelaxedSet_iff]
  rw [hset]
  exact (((isClosed_activeOperationalCoreSet grid.baseGrid).preimage
        (ORPFState.continuous_ac.comp continuous_fst)).inter
      (((isClosed_orpfReactiveBalance grid).preimage continuous_fst).inter
        (((isClosed_socVoltageRelaxedSet grid.baseGrid).preimage
            (ORPFState.continuous_ac.comp continuous_fst)).inter
          (isClosed_shuntLinearCore grid)))).inter
    ((isClosed_relaxedStepVec grid).preimage (continuous_fst.comp continuous_snd))

/-- Every mixed-integer exact ORPF state lifts to a mixed-integer feasible `SOC-ORPF` tuple
`(y, z, w)` (and hence also to `socORPFContRelaxFeasibleSet grid`). -/
theorem exists_isSOCORPFFeasible_of_mem_orpfFeasibleSet [Fintype G] [Fintype E]
    {grid : ORPFGrid N G E} {y : ORPFState N G E} (hy : y ∈ orpfFeasibleSet grid) :
    ∃ z w : ORPFStepVec grid, IsSOCORPFFeasible grid y z w ∧
      (y, z, w) ∈ socORPFContRelaxFeasibleSet grid := by
  obtain ⟨hact, hlift, hbal, hzw⟩ :=
    (isORPFFeasible_iff_exists_williams_mccormick grid y).mp hy
  obtain ⟨z, w, hz, hlin⟩ := hzw
  exact ⟨z, w, ⟨⟨hact, hbal, hlift.isSOCVoltageRelaxed, hlin⟩, hz⟩,
    ⟨hact, hbal, hlift.isSOCVoltageRelaxed, hlin⟩, hz.isRelaxedStepVec⟩

end WilliamsMcCormickAndConvexORPF

/-! ### 2. Three-Step Solution Procedure Reduction and Valid Upper Bound -/

section ThreeStepProcedure

variable {N G E : Type*}

/-- Standard AC-OPF `PowerGrid` induced by fixing discrete nodal shunt steps to `steps : N → ℕ` in
Step 3 of the ORPF solution procedure. -/
noncomputable def ORPFGrid.fixedStepsGrid (grid : ORPFGrid N G E) (steps : N → ℕ) :
    PowerGrid N G E :=
  { grid.baseGrid with bSh := fun i ↦ shuntStepSusceptance grid i (steps i : ℝ) }

/-- Canonical lift of an `ACState` on `grid.fixedStepsGrid steps` into `ORPFState N G E`. -/
noncomputable def ORPFGrid.liftFixedStepsState (grid : ORPFGrid N G E) (steps : N → ℕ)
    (x : ACState N G E) : ORPFState N G E where
  ac := x
  qSh i := shuntStepSusceptance grid i (steps i : ℝ) * x.cDiag i
  bShVar i := shuntStepSusceptance grid i (steps i : ℝ)
  nSh i := (steps i : ℝ)

@[simp, grind =] lemma ORPFGrid.liftFixedStepsState_ac (grid : ORPFGrid N G E) (steps : N → ℕ)
    (x : ACState N G E) : (grid.liftFixedStepsState steps x).ac = x := rfl
@[simp, grind =] lemma ORPFGrid.liftFixedStepsState_nSh (grid : ORPFGrid N G E) (steps : N → ℕ)
    (x : ACState N G E) (i : N) :
    (grid.liftFixedStepsState steps x).nSh i = (steps i : ℝ) := rfl
@[simp, grind =] lemma ORPFGrid.liftFixedStepsState_bShVar (grid : ORPFGrid N G E) (steps : N → ℕ)
    (x : ACState N G E) (i : N) :
    (grid.liftFixedStepsState steps x).bShVar i = shuntStepSusceptance grid i (steps i : ℝ) := rfl
@[simp, grind =] lemma ORPFGrid.liftFixedStepsState_qSh (grid : ORPFGrid N G E) (steps : N → ℕ)
    (x : ACState N G E) (i : N) :
    (grid.liftFixedStepsState steps x).qSh i =
      shuntStepSusceptance grid i (steps i : ℝ) * x.cDiag i := rfl

/-- Objective preservation between `grid.fixedStepsGrid steps`, `grid.baseGrid`, and
`orpfObjective grid`. -/
@[grind =] theorem orpfObjective_liftFixedStepsState [Fintype G]
    (grid : ORPFGrid N G E) (steps : N → ℕ) (x : ACState N G E) :
    orpfObjective grid (grid.liftFixedStepsState steps x) =
      acObjective (grid.fixedStepsGrid steps) x := rfl

/-- **Step 3 Fixed-Controller AC-OPF Equivalence**: for any valid step vector
`∀ i, steps i ≤ grid.nShMax i`, a state `x` is AC-OPF feasible on `grid.fixedStepsGrid steps` if and
only if `grid.liftFixedStepsState steps x` is ORPF-feasible on `grid`. -/
theorem mem_acFeasibleSet_fixedStepsGrid_iff [Fintype G] [Fintype E]
    {grid : ORPFGrid N G E} {steps : N → ℕ} (hsteps : ∀ i : N, steps i ≤ grid.nShMax i)
    (x : ACState N G E) :
    x ∈ acFeasibleSet (grid.fixedStepsGrid steps) ↔
      grid.liftFixedStepsState steps x ∈ orpfFeasibleSet grid := by
  constructor
  · rintro ⟨⟨hact, hreact, hbr⟩, hlift⟩
    exact ⟨⟨hact, hbr⟩, hlift, hreact, fun _ ↦ rfl, fun _ ↦ rfl, fun i ↦ ⟨steps i, hsteps i, rfl⟩⟩
  · rintro ⟨⟨hact, hbr⟩, hlift, hreact, _, _, _⟩
    exact ⟨⟨hact, hreact, hbr⟩, hlift⟩

/-- Projection from the fixed-step slice `{y ∈ orpfFeasibleSet grid | y.nSh = steps}` onto
`acFeasibleSet (grid.fixedStepsGrid steps)` with exact left-inverse reconstruction. -/
theorem ac_mem_fixedStepsGrid_and_lift_eq [Fintype G] [Fintype E]
    {grid : ORPFGrid N G E} {steps : N → ℕ} {y : ORPFState N G E}
    (hy : y ∈ orpfFeasibleSet grid) (hn : y.nSh = fun i ↦ (steps i : ℝ)) :
    y.ac ∈ acFeasibleSet (grid.fixedStepsGrid steps) ∧
      grid.liftFixedStepsState steps y.ac = y := by
  obtain ⟨⟨hact, hbr⟩, hlift, hreact, hqsh, hbsh, _⟩ := hy
  have hb : ∀ i : N, y.bShVar i = shuntStepSusceptance grid i (steps i : ℝ) := by
    intro i; rw [hbsh i, hn]
  have hq : ∀ i : N, y.qSh i = shuntStepSusceptance grid i (steps i : ℝ) * y.ac.cDiag i := by
    intro i; rw [hqsh i, hb i]
  refine ⟨⟨⟨hact, fun i ↦ ?_, hbr⟩, hlift⟩,
    ORPFState.ext rfl (funext fun i ↦ (hq i).symm) (funext fun i ↦ (hb i).symm) hn.symm⟩
  have hr := hreact i
  rw [hq i] at hr
  exact hr

/-- **Canonical Bijection for Step 3**: when `∀ i, steps i ≤ grid.nShMax i`,
`acFeasibleSet (grid.fixedStepsGrid steps)` is in canonical objective-preserving bijection with the
fixed-step slice
`{y : ORPFState N G E // y ∈ orpfFeasibleSet grid ∧ y.nSh = fun i ↦ (steps i : ℝ)}`. -/
noncomputable def fixedStepsACFeasibleEquiv [Fintype G] [Fintype E]
    (grid : ORPFGrid N G E) (steps : N → ℕ) (hsteps : ∀ i : N, steps i ≤ grid.nShMax i) :
    {x : ACState N G E // x ∈ acFeasibleSet (grid.fixedStepsGrid steps)} ≃
      {y : ORPFState N G E // y ∈ orpfFeasibleSet grid ∧ y.nSh = fun i ↦ (steps i : ℝ)} where
  toFun x := ⟨grid.liftFixedStepsState steps x.1,
    (mem_acFeasibleSet_fixedStepsGrid_iff hsteps x.1).mp x.2, rfl⟩
  invFun y := ⟨y.1.ac, (ac_mem_fixedStepsGrid_and_lift_eq y.2.1 y.2.2).1⟩
  left_inv _ := rfl
  right_inv y := Subtype.ext (ac_mem_fixedStepsGrid_and_lift_eq y.2.1 y.2.2).2

/-- **Step 3 Valid Upper Bound (Fixed Discrete Controllers)**: any AC-feasible solution `xStep3` of
the fixed-step AC-OPF problem `grid.fixedStepsGrid steps` yields a valid upper bound on the optimal
ORPF cost. -/
theorem orpfObjective_le_of_step3_fixedControllers [Fintype G] [Fintype E]
    {grid : ORPFGrid N G E} {steps : N → ℕ} (hsteps : ∀ i : N, steps i ≤ grid.nShMax i)
    {yStar : ORPFState N G E} {xStep3 : ACState N G E}
    (hyStar : IsORPFOptimal grid yStar)
    (hxStep3 : xStep3 ∈ acFeasibleSet (grid.fixedStepsGrid steps)) :
    orpfObjective grid yStar ≤ acObjective (grid.fixedStepsGrid steps) xStep3 :=
  hyStar.2 (grid.liftFixedStepsState steps xStep3)
    ((mem_acFeasibleSet_fixedStepsGrid_iff hsteps xStep3).mp hxStep3)

/-- **Step 3 Valid Upper Bound (Fixed Shunt Variables `(nSh, bShVar, qSh)`)**: fixing `(nSh, bShVar,
qSh)` to `(nFix, bFix, qFix)` restricts `orpfFeasibleSet grid`, so any feasible operating point
`yStep3` of the restricted problem upper-bounds the optimal ORPF cost. -/
theorem orpfObjective_le_of_step3_fixedShuntVariables [Fintype G] [Fintype E]
    {grid : ORPFGrid N G E} {nFix bFix qFix : N → ℝ} {yStar yStep3 : ORPFState N G E}
    (hyStar : IsORPFOptimal grid yStar)
    (hyStep3 : yStep3 ∈ {y ∈ orpfFeasibleSet grid |
      y.nSh = nFix ∧ y.bShVar = bFix ∧ y.qSh = qFix}) :
    orpfObjective grid yStar ≤ orpfObjective grid yStep3 :=
  hyStar.2 yStep3 hyStep3.1

/-- **Combined Continuous-Relaxation and Step 3 Sandwich Certificate**: bracket the globally optimal
ORPF cost from below by `IsORPFContRelaxOptimal` and from above by any Step 3 fixed-controller
AC-OPF solution. -/
theorem orpfObjective_contRelax_le_optimal_le_step3 [Fintype G] [Fintype E]
    {grid : ORPFGrid N G E} {steps : N → ℕ} (hsteps : ∀ i : N, steps i ≤ grid.nShMax i)
    {yRel yStar : ORPFState N G E} {xStep3 : ACState N G E}
    (hRel : IsORPFContRelaxOptimal grid yRel) (hyStar : IsORPFOptimal grid yStar)
    (hxStep3 : xStep3 ∈ acFeasibleSet (grid.fixedStepsGrid steps)) :
    orpfObjective grid yRel ≤ orpfObjective grid yStar ∧
      orpfObjective grid yStar ≤ acObjective (grid.fixedStepsGrid steps) xStep3 :=
  ⟨orpfObjective_isORPFContRelaxOptimal_le_isORPFOptimal hRel hyStar,
   orpfObjective_le_of_step3_fixedControllers hsteps hyStar hxStep3⟩

end ThreeStepProcedure

/-! ### 3. Concrete Non-Degenerate Two-Bus ORPF Cost-Savings Witness -/

section TwoBusORPFSavingsWitness

/-- Concrete two-bus resistive-inductive network with a lagging load `(31 / 400, 79 / 400)` at bus
`1` and a single switchable shunt capacitor bank (`bShMax 1 = 32 / 317`, `nShMax = 1`). -/
noncomputable def orpfTwoBusGrid : ORPFGrid (Fin 2) Unit Unit where
  baseGrid := {
    genBus := fun _ ↦ 0
    busFrom := fun _ ↦ 0
    busTo := fun _ ↦ 1
    gSh := fun _ ↦ 0
    bSh := fun _ ↦ 0
    pDemand := fun i ↦ if i = 0 then 0 else 31 / 400
    qDemand := fun i ↦ if i = 0 then 0 else 79 / 400
    vMin := fun _ ↦ 4 / 5
    vMax := fun _ ↦ 1
    gSeries := fun _ ↦ 1
    bSeries := fun _ ↦ -1
    bLineSh := fun _ ↦ 0
    tap := fun _ ↦ 1
    sMax := fun _ ↦ 2
    pMin := fun _ ↦ 0
    pMax := fun _ ↦ 2
    qMin := fun _ ↦ -2
    qMax := fun _ ↦ 2
    genCost := fun _ p ↦ p
  }
  bShMin := fun _ ↦ 0
  bShMax := fun i ↦ if i = 0 then 0 else 32 / 317
  nShMax := fun _ ↦ 1

/-- Non-degenerate AC-feasible baseline operating point (`step = 0`, `bSh = 0`) on
`orpfTwoBusGrid.baseGrid` with `V₀ = 1` and `V₁ = 83 / 100 + (6 / 100) j`. -/
noncomputable def orpfTwoBusBaseState : ACState (Fin 2) Unit Unit :=
  stateOfVoltages orpfTwoBusGrid.baseGrid (fun _ ↦ 11 / 100) (fun _ ↦ 23 / 100)
    (fun i ↦ if i = 0 then 1 else 83 / 100) (fun i ↦ if i = 0 then 0 else 6 / 100)

/-- `orpfTwoBusBaseState` is AC-OPF feasible on `orpfTwoBusGrid.baseGrid`. -/
theorem orpfTwoBusBaseState_mem_acFeasibleSet :
    orpfTwoBusBaseState ∈ acFeasibleSet orpfTwoBusGrid.baseGrid := by
  refine ⟨⟨?_, ?_, isBranchPowerFlow_stateOfVoltages _ _ _ _ _, ?_, ?_, ?_, ?_⟩,
    isExactVoltageLift_stateOfVoltages _ _ _ _ _⟩
  · intro i
    rw [nodalGenActive_eq_sum_filter, nodalBranchActiveOut_eq_sum_filter]
    fin_cases i <;> simp [orpfTwoBusBaseState, orpfTwoBusGrid] <;> norm_num
  · intro i
    rw [nodalGenReactive_eq_sum_filter, nodalBranchReactiveOut_eq_sum_filter]
    fin_cases i <;> simp [orpfTwoBusBaseState, orpfTwoBusGrid] <;> norm_num
  · intro _
    simp [orpfTwoBusBaseState, orpfTwoBusGrid]
    norm_num
  · intro i
    fin_cases i <;> simp [orpfTwoBusBaseState, orpfTwoBusGrid] <;> norm_num
  · intro _; simp [orpfTwoBusBaseState, orpfTwoBusGrid]; norm_num
  · intro _; simp [orpfTwoBusBaseState, orpfTwoBusGrid]; norm_num

/-- Non-degenerate ORPF-feasible switched-capacitor operating point (`steps = ![0, 1]`) on
`orpfTwoBusGrid` with `V₀ = 1`, `V₁ = 89 / 100 + (2 / 100) j`, and generation cost `9 / 100`. -/
noncomputable def orpfTwoBusSwitchState : ORPFState (Fin 2) Unit Unit :=
  let steps : Fin 2 → ℕ := fun i ↦ if i = 0 then 0 else 1
  orpfTwoBusGrid.liftFixedStepsState steps
    (stateOfVoltages (orpfTwoBusGrid.fixedStepsGrid steps)
      (fun _ ↦ 9 / 100) (fun _ ↦ 13 / 100)
      (fun i ↦ if i = 0 then 1 else 89 / 100) (fun i ↦ if i = 0 then 0 else 2 / 100))

/-- `orpfTwoBusSwitchState` belongs to `orpfFeasibleSet orpfTwoBusGrid`. -/
theorem orpfTwoBusSwitchState_mem_orpfFeasibleSet :
    orpfTwoBusSwitchState ∈ orpfFeasibleSet orpfTwoBusGrid := by
  let steps : Fin 2 → ℕ := fun i ↦ if i = 0 then 0 else 1
  have hsteps : ∀ i : Fin 2, steps i ≤ orpfTwoBusGrid.nShMax i := by
    intro i; fin_cases i <;> simp [steps, orpfTwoBusGrid]
  refine (mem_acFeasibleSet_fixedStepsGrid_iff hsteps _).mp ?_
  refine ⟨⟨?_, ?_, isBranchPowerFlow_stateOfVoltages _ _ _ _ _, ?_, ?_, ?_, ?_⟩,
    isExactVoltageLift_stateOfVoltages _ _ _ _ _⟩
  · intro i
    rw [nodalGenActive_eq_sum_filter, nodalBranchActiveOut_eq_sum_filter]
    fin_cases i <;>
      simp [ORPFGrid.fixedStepsGrid, orpfTwoBusGrid, steps] <;> norm_num
  · intro i
    rw [nodalGenReactive_eq_sum_filter, nodalBranchReactiveOut_eq_sum_filter]
    fin_cases i <;>
      simp [ORPFGrid.fixedStepsGrid, orpfTwoBusGrid, steps] <;> norm_num
  · intro _
    simp [ORPFGrid.fixedStepsGrid, orpfTwoBusGrid, steps]
    norm_num
  · intro i
    fin_cases i <;>
      simp [ORPFGrid.fixedStepsGrid, orpfTwoBusGrid, steps] <;> norm_num
  · intro _
    simp [ORPFGrid.fixedStepsGrid, orpfTwoBusGrid, steps]
    norm_num
  · intro _
    simp [ORPFGrid.fixedStepsGrid, orpfTwoBusGrid, steps]
    norm_num

/-- **Universal Baseline AC-OPF Loss and Cost Lower Bound on `orpfTwoBusGrid`**: without shunt
reactive compensation (`bSh = 0`), every AC-feasible baseline dispatch incurs active branch loss at
least `3601 / 160000` and total generation cost at least `16001 / 160000`. -/
theorem acObjective_orpfTwoBusGrid_ge_of_mem_acFeasibleSet
    {x : ACState (Fin 2) Unit Unit} (hx : x ∈ acFeasibleSet orpfTwoBusGrid.baseGrid) :
    3601 / 160000 ≤ x.pFr () + x.pTo () ∧
      16001 / 160000 ≤ acObjective orpfTwoBusGrid.baseGrid x := by
  obtain ⟨⟨hact, hreact, hflow, _, hvmag, _, _⟩, hlift⟩ := hx
  have ha0 := hact 0
  have ha1 := hact 1
  have hr1 := hreact 1
  rw [nodalGenActive_eq_sum_filter, nodalBranchActiveOut_eq_sum_filter] at ha0 ha1
  rw [nodalGenReactive_eq_sum_filter, nodalBranchReactiveOut_eq_sum_filter] at hr1
  simp only [orpfTwoBusGrid, Fin.isValue, ↓reduceIte, zero_mul, sub_zero, add_zero, Fin.reduceEq,
    Finset.sum_filter, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
    at ha0 ha1 hr1
  have hpFr := hflow.1 ()
  have hpTo := hflow.2.1 ()
  have hqTo := hflow.2.2.2 ()
  simp only [branchActiveFromVal_apply, branchActiveToVal_apply, branchReactiveToVal_apply,
    orpfTwoBusGrid, one_pow, div_one, add_zero] at hpFr hpTo hqTo
  have hcs := cBranch_sq_add_sBranch_sq_of_isExactVoltageLift hlift ()
  have h01 : orpfTwoBusGrid.baseGrid.busFrom () = 0 ∧ orpfTwoBusGrid.baseGrid.busTo () = 1 :=
    ⟨rfl, rfl⟩
  rw [h01.1, h01.2] at hcs
  have hsum : x.pFr () + x.pTo () = x.cDiag 0 + x.cDiag 1 - 2 * x.cBranch () := by linarith
  have h1 : x.pTo () = x.cDiag 1 - x.cBranch () + x.sBranch () := by linarith
  have h2 : x.qTo () = x.cDiag 1 - x.cBranch () - x.sBranch () := by linarith
  have hid : 2 * x.cDiag 1 * (x.pFr () + x.pTo ()) = x.pTo () ^ 2 + x.qTo () ^ 2 := by
    rw [hsum, h1, h2]
    nlinarith [hcs]
  have hloss_nn : 0 ≤ x.pFr () + x.pTo () :=
    branchActiveLoss_nonneg hflow hlift (by simp [orpfTwoBusGrid]) (by simp [orpfTwoBusGrid])
  have hc1_le : x.cDiag 1 ≤ 1 := by
    have := (hvmag 1).2; simpa [orpfTwoBusGrid] using this
  have hloss_lb : 3601 / 160000 ≤ x.pFr () + x.pTo () := by
    nlinarith [hid, ha1, hr1, hloss_nn, hc1_le]
  refine ⟨hloss_lb, ?_⟩
  simp only [acObjective_apply, orpfTwoBusGrid, Finset.univ_unique, PUnit.default_eq_unit,
    Finset.sum_singleton]
  linarith [ha0, ha1, hloss_lb]

/-- **Strict ORPF Loss and Cost Reduction over Baseline AC-OPF**: `orpfTwoBusSwitchState` achieves
strictly lower active line losses (`1 / 80 < 3601 / 160000`) and strictly lower generation cost
(`9 / 100 < 16001 / 160000`) than every AC-feasible baseline operating point on `orpfTwoBusGrid`. -/
theorem orpfTwoBus_strict_cost_savings :
    orpfTwoBusSwitchState ∈ orpfFeasibleSet orpfTwoBusGrid ∧
      orpfObjective orpfTwoBusGrid orpfTwoBusSwitchState = 9 / 100 ∧
      ∀ x ∈ acFeasibleSet orpfTwoBusGrid.baseGrid,
        orpfTwoBusSwitchState.ac.pFr () + orpfTwoBusSwitchState.ac.pTo () <
            x.pFr () + x.pTo () ∧
          orpfObjective orpfTwoBusGrid orpfTwoBusSwitchState <
            acObjective orpfTwoBusGrid.baseGrid x := by
  have hobj : orpfObjective orpfTwoBusGrid orpfTwoBusSwitchState = 9 / 100 := by
    simp [orpfTwoBusSwitchState, orpfTwoBusGrid]
  have hloss_sw :
      orpfTwoBusSwitchState.ac.pFr () + orpfTwoBusSwitchState.ac.pTo () = 1 / 80 := by
    simp [orpfTwoBusSwitchState, ORPFGrid.fixedStepsGrid, orpfTwoBusGrid]
    norm_num
  refine ⟨orpfTwoBusSwitchState_mem_orpfFeasibleSet, hobj, fun x hx ↦ ?_⟩
  obtain ⟨hloss_lb, hcost_lb⟩ := acObjective_orpfTwoBusGrid_ge_of_mem_acFeasibleSet hx
  exact ⟨by linarith, by linarith⟩

/-- **Unconditional Existence of Optimal ORPF and Baseline AC-OPF Solutions with Strict Cost
Savings** on `orpfTwoBusGrid`. -/
theorem exists_optimal_orpfTwoBus_strict_savings :
    ∃ (yStar : ORPFState (Fin 2) Unit Unit) (xStar : ACState (Fin 2) Unit Unit),
      IsORPFOptimal orpfTwoBusGrid yStar ∧
        IsACOptimal orpfTwoBusGrid.baseGrid xStar ∧
        orpfObjective orpfTwoBusGrid yStar < acObjective orpfTwoBusGrid.baseGrid xStar := by
  have hcost : ∀ k : Unit, ContinuousOn (orpfTwoBusGrid.baseGrid.genCost k)
      (Set.Icc (orpfTwoBusGrid.baseGrid.pMin k) (orpfTwoBusGrid.baseGrid.pMax k)) :=
    fun _ ↦ continuousOn_id
  obtain ⟨yStar, hyStar⟩ := exists_isORPFOptimal_of_nonempty
    ⟨orpfTwoBusSwitchState, orpfTwoBusSwitchState_mem_orpfFeasibleSet⟩ hcost
  obtain ⟨xStar, hxStar⟩ := exists_isACOptimal_of_nonempty
    ⟨orpfTwoBusBaseState, orpfTwoBusBaseState_mem_acFeasibleSet⟩ hcost
  have hle : orpfObjective orpfTwoBusGrid yStar ≤
      orpfObjective orpfTwoBusGrid orpfTwoBusSwitchState :=
    hyStar.2 orpfTwoBusSwitchState orpfTwoBusSwitchState_mem_orpfFeasibleSet
  have hlt : orpfObjective orpfTwoBusGrid orpfTwoBusSwitchState <
      acObjective orpfTwoBusGrid.baseGrid xStar :=
    (orpfTwoBus_strict_cost_savings.2.2 xStar hxStar.1).2
  exact ⟨yStar, xStar, hyStar, hxStar, hle.trans_lt hlt⟩

/-- For every base nodal voltage profile `(vBaseRe, vBaseIm)`, both `qcacORPFFeasibleSet` and
`qcacORPFContRelaxFeasibleSet` on `orpfTwoBusGrid` are inhabited. -/
theorem qcacORPFFeasibleSet_orpfTwoBusGrid_nonempty (vBaseRe vBaseIm : Fin 2 → ℝ) :
    (qcacORPFFeasibleSet orpfTwoBusGrid vBaseRe vBaseIm).Nonempty ∧
      (qcacORPFContRelaxFeasibleSet orpfTwoBusGrid vBaseRe vBaseIm).Nonempty := by
  obtain ⟨z, w, hmem⟩ := exists_mem_qcacORPFFeasibleSet_of_mem_orpfFeasibleSet
    vBaseRe vBaseIm orpfTwoBusSwitchState_mem_orpfFeasibleSet
  exact ⟨⟨_, hmem⟩, ⟨_, qcacORPFFeasibleSet_subset_contRelax _ _ _ hmem⟩⟩

end TwoBusORPFSavingsWitness

end Papers.arxiv_2501_05623
