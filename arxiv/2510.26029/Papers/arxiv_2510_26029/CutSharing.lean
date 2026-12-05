module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Lau, Filippo Pecci, Jesse D.
   Jenkins, "A Parallelized Cutting-Plane Algorithm for Computationally Efficient Modelling to
   Generate Alternatives", arXiv:2510.26029, https://arxiv.org/abs/2510.26029v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_26029.Formulation

import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# Cut Sharing Across MGA Iterates and Master Pool Tightening

This module formalizes shared operational Benders cuts, pool-initialized approximated MGA master
problems, general attainment and finite-pool cutting-plane termination, and the three cut-sharing
strategies across MGA iterates from Subsections 2.2–2.3 of Michael Lau, Filippo Pecci, and Jesse D.
Jenkins, *A Parallelized Cutting-Plane Algorithm for Computationally Efficient Modelling to Generate
Alternatives* (`arXiv:2510.26029v1`).

## Main declarations

- **Shared Benders cuts and objective/budget-independent validity**: `SharedCut`,
  `SharedCut.eval`, `SharedCut.eval_point`, `IsValidSharedCut`,
  `IsValidSharedCut.eval_le_subproblemCost`, `IsValidSharedCut.isBendersCut`, `mkSharedCut`,
  `isValidSharedCut_mkSharedCut`, `exists_validSharedCut_of_polyhedron`,
  `exists_validSharedCut_of_polyhedron_and_leastCost`, `IsValidCutPool`,
  `IsValidCutPool.subset`, `IsValidCutPool.take`.
- **Pool-initialized approximated MGA master problem**: `IsPoolApproxMGAFeasible`,
  `poolApproxMGAFeasibleSet`, `convex_poolApproxMGAFeasibleSet`,
  `IsPoolApproxMGAOptimal`, `poolApproxMGAOptimalValue`,
  `isPoolApproxMGAFeasible_of_isDecomposedMGAFeasible`,
  `IsPoolApproxMGAOptimal.mgaObj_le_of_isDecomposedMGAFeasible`,
  `poolApproxMGAOptimalValue_le_decomposedMGAOptimalValue`,
  `isDecomposedMGAOptimal_of_isPoolApproxMGAOptimal`,
  `poolApproxMGAOptimalValue_eq_decomposedMGAOptimalValue_of_exact`,
  `approx_certificate_of_isPoolApproxMGAOptimal`,
  `mgaObj_sandwich_of_isPoolApproxMGAOptimal`,
  `poolApproxMGAFeasibleSet_anti`, `poolApproxMGAOptimalValue_mono`.
- **General attainment and unconditional cutting-plane certificates**:
  `exists_isPoolApproxMGAOptimal_of_{isConvexPolyhedron,isCompact,isBounded_isConvexPolyhedron}`,
  `nonempty_decomposedMGAFeasibleSet_of_leastCost`,
  `exists_isPoolApproxMGAOptimal_of_{isCompact,isBounded_isConvexPolyhedron}_of_decomposed`,
  `exists_isPoolApproxMGAOptimal_mixedInt_of_{isCompact,isBounded_isConvexPolyhedron}`,
  `exists_isPoolApproxMGAOptimal_and_le_decomposed_of_{isCompact,isBounded_isConvexPolyhedron}`,
  `exists_poolApproxMGA_step_or_stop_of_{isCompact,isBounded_isConvexPolyhedron}`,
  `exists_poolApproxMGA_termination_of_{isCompact,isBounded_isConvexPolyhedron}_finite_pool`,
  `exists_poolApproxMGA_exact_termination_of_{isCompact,isBounded_isConvexPolyhedron}_finite_pool`.
- **Three cut-sharing strategies and master size vs. lower-bound tradeoffs**:
  `CutSharingStrategy`, `leastCostOnlyPool`, `allCutsPool`, `firstNCutsPool`, `sharedCutPool`,
  `isValidCutPool_sharedCutPool`, `leastCostOnlyPool_subset_allCutsPool`,
  `firstNCutsPool_subset_allCutsPool`, `leastCostOnlyPool_subset_firstNCutsPool`,
  `sharedCutPool_subset_allCuts`, `allCutsPool_mono_step`, `length_firstNCutsPool_le`,
  `length_allCutsPool`, `poolApproxMGAOptimalValue_nil_le_leastCostOnly`,
  `poolApproxMGAOptimalValue_leastCostOnly_le_allCuts`,
  `poolApproxMGAOptimalValue_firstNCuts_le_allCuts`,
  `poolApproxMGAOptimalValue_leastCostOnly_le_firstNCuts`,
  `poolApproxMGAOptimalValue_strategy_chain`,
  `poolApproxMGAOptimalValue_strategy_chain_of_{isCompact,isBounded_isConvexPolyhedron}`.

## Source correspondence

Corresponds to `Sections/Section2.tex` (`arXiv:2510.26029v1`):
- Subsection 2.2 (`\label{sec:BendersMGA}`,
  lines 178–192) and Subsection 2.3 (`\label{sec:CutSelection}`, lines 203–204):
  `SharedCut`, `SharedCut.eval`, `IsValidSharedCut`,
  `IsValidSharedCut.eval_le_subproblemCost`, `mkSharedCut`,
  `exists_validSharedCut_of_polyhedron`, `IsValidCutPool`,
  `IsPoolApproxMGAFeasible`, `poolApproxMGAFeasibleSet`,
  `IsPoolApproxMGAOptimal`, `poolApproxMGAOptimalValue`,
  `poolApproxMGAOptimalValue_le_decomposedMGAOptimalValue`,
  `isDecomposedMGAOptimal_of_isPoolApproxMGAOptimal`,
  `approx_certificate_of_isPoolApproxMGAOptimal`,
  `poolApproxMGAFeasibleSet_anti`, `poolApproxMGAOptimalValue_mono`.
- Subsection 2.3.1 (Cut Sharing strategies 1–3, lines 205–212):
  `CutSharingStrategy`, `leastCostOnlyPool`, `allCutsPool`, `firstNCutsPool`, `sharedCutPool`,
  `isValidCutPool_sharedCutPool`, `leastCostOnlyPool_subset_allCutsPool`,
  `firstNCutsPool_subset_allCutsPool`, `leastCostOnlyPool_subset_firstNCutsPool`,
  `allCutsPool_mono_step`, `length_firstNCutsPool_le`,
  `poolApproxMGAOptimalValue_nil_le_leastCostOnly`,
  `poolApproxMGAOptimalValue_leastCostOnly_le_allCuts`,
  `poolApproxMGAOptimalValue_firstNCuts_le_allCuts`,
  `poolApproxMGAOptimalValue_leastCostOnly_le_firstNCuts`,
  `poolApproxMGAOptimalValue_strategy_chain`.

## Formalization notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2510_26029

open Optimization

/-! ### 1. Shared affine Benders cuts, validity, and cut pools -/

section SharedCutData

/-- An operational Benders cut generated for operational period `period : P` at planning decision
vector `point : n → ℝ` with subproblem value `value : ℝ` and Lagrangian multiplier
`multiplier : n → ℝ`. -/
@[ext]
structure SharedCut (P n : Type*) where
  /-- Operational period for which the cut was generated. -/
  period : P
  /-- Planning decision vector at which the cut was generated. -/
  point : n → ℝ
  /-- Subproblem objective value at `point` in `period`. -/
  value : ℝ
  /-- Lagrangian multiplier vector for the copy constraint `x = point` in `period`. -/
  multiplier : n → ℝ

end SharedCutData

section SharedCutEval
variable {P n : Type*} [Fintype n]

/-- Affine Benders cut functional `bendersAffineCut cut.point cut.multiplier cut.value x`
evaluating `cut` at a candidate planning decision vector `x : n → ℝ`. -/
def SharedCut.eval (cut : SharedCut P n) (x : n → ℝ) : ℝ :=
  bendersAffineCut cut.point cut.multiplier cut.value x

lemma SharedCut.eval_def (cut : SharedCut P n) (x : n → ℝ) :
    cut.eval x = bendersAffineCut cut.point cut.multiplier cut.value x := rfl
@[simp, grind =] lemma SharedCut.eval_apply (cut : SharedCut P n) (x : n → ℝ) :
    cut.eval x = cut.value + (x - cut.point) ⬝ᵥ cut.multiplier := by
  rw [SharedCut.eval_def, bendersAffineCut_apply]

/-- Anchor exactness: evaluating a `SharedCut` at its generating `point` recovers `cut.value`. -/
theorem SharedCut.eval_point (cut : SharedCut P n) : cut.eval cut.point = cut.value := by
  rw [SharedCut.eval_def, bendersAffineCut_self]

/-- Affine preservation of `SharedCut.eval` on combinations `a₁ • x₁ + a₂ • x₂` with
`a₁ + a₂ = 1`. -/
theorem SharedCut.eval_combo (cut : SharedCut P n) {x₁ x₂ : n → ℝ} {a₁ a₂ : ℝ}
    (ha₁₂ : a₁ + a₂ = 1) :
    cut.eval (a₁ • x₁ + a₂ • x₂) = a₁ * cut.eval x₁ + a₂ * cut.eval x₂ := by
  have hSub : a₁ • x₁ + a₂ • x₂ - cut.point = a₁ • (x₁ - cut.point) + a₂ • (x₂ - cut.point) := by
    ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc
      a₁ * x₁ i + a₂ * x₂ i - cut.point i =
          a₁ * x₁ i + a₂ * x₂ i - (a₁ + a₂) * cut.point i := by rw [ha₁₂, one_mul]
      _ = a₁ * (x₁ i - cut.point i) + a₂ * (x₂ i - cut.point i) := by ring
  rw [SharedCut.eval_apply, SharedCut.eval_apply, SharedCut.eval_apply, hSub,
    add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  calc
    cut.value + (a₁ * ((x₁ - cut.point) ⬝ᵥ cut.multiplier) +
        a₂ * ((x₂ - cut.point) ⬝ᵥ cut.multiplier)) =
        (a₁ + a₂) * cut.value + (a₁ * ((x₁ - cut.point) ⬝ᵥ cut.multiplier) +
          a₂ * ((x₂ - cut.point) ⬝ᵥ cut.multiplier)) := by rw [ha₁₂, one_mul]
    _ = a₁ * (cut.value + (x₁ - cut.point) ⬝ᵥ cut.multiplier) +
          a₂ * (cut.value + (x₂ - cut.point) ⬝ᵥ cut.multiplier) := by ring

end SharedCutEval

section SharedCutValidity
variable {P n m r : Type*} [Fintype n] [Fintype m]

/-- Validity of a `SharedCut` for the operational subproblems `(d, A, B, b, Y)`: `cut.value` equals
`subproblemCost d A B b Y cut.period cut.point` and `cut.multiplier` satisfies
`IsSubproblemLagrangeMultiplier d A B b Y cut.period cut.point cut.multiplier`, independently of
planning cost `c`, planning domain `X`, MGA weight `w`, and budget `ε`. -/
def IsValidSharedCut (d : P → m → ℝ) (A : P → Matrix r n ℝ) (B : P → Matrix r m ℝ)
    (b : P → r → ℝ) (Y : P → Set (m → ℝ)) (cut : SharedCut P n) : Prop :=
  cut.value = subproblemCost d A B b Y cut.period cut.point ∧
    IsSubproblemLagrangeMultiplier d A B b Y cut.period cut.point cut.multiplier

lemma isValidSharedCut_def (d : P → m → ℝ) (A : P → Matrix r n ℝ) (B : P → Matrix r m ℝ)
    (b : P → r → ℝ) (Y : P → Set (m → ℝ)) (cut : SharedCut P n) :
    IsValidSharedCut d A B b Y cut =
      (cut.value = subproblemCost d A B b Y cut.period cut.point ∧
        IsSubproblemLagrangeMultiplier d A B b Y cut.period cut.point cut.multiplier) := rfl

variable {d : P → m → ℝ} {A : P → Matrix r n ℝ} {B : P → Matrix r m ℝ} {b : P → r → ℝ}
  {X : Set (n → ℝ)} {Y : P → Set (m → ℝ)} {cut : SharedCut P n} {p : P} {x x₀ lam : n → ℝ}

@[simp, grind =] lemma isValidSharedCut_iff :
    IsValidSharedCut d A B b Y cut ↔
      cut.value = subproblemCost d A B b Y cut.period cut.point ∧
        IsSubproblemLagrangeMultiplier d A B b Y cut.period cut.point cut.multiplier := Iff.rfl

/-- Intercept identity of a valid shared cut. -/
theorem IsValidSharedCut.value_eq (h : IsValidSharedCut d A B b Y cut) :
    cut.value = subproblemCost d A B b Y cut.period cut.point := h.1

/-- Lagrangian multiplier property of a valid shared cut. -/
theorem IsValidSharedCut.isSubproblemLagrangeMultiplier (h : IsValidSharedCut d A B b Y cut) :
    IsSubproblemLagrangeMultiplier d A B b Y cut.period cut.point cut.multiplier := h.2

/-- Objective- and budget-independent underestimation: any valid shared cut `cut` underestimates
`subproblemCost d A B b Y cut.period x` whenever period `cut.period` has nonempty operational
recourse at `x`, regardless of `c`, `w`, or `ε`. -/
theorem IsValidSharedCut.eval_le_subproblemCost (h : IsValidSharedCut d A B b Y cut)
    (hNe : (subproblemFeasibleSet A B b Y cut.period x).Nonempty) :
    cut.eval x ≤ subproblemCost d A B b Y cut.period x := by
  rw [SharedCut.eval_def, h.value_eq]
  exact bendersAffineCut_le_subproblemCost h.isSubproblemLagrangeMultiplier hNe

/-- Any valid shared cut induces an `Optimization.IsBendersCut` for `subproblemCost` on `X`
whenever period `cut.period` has nonempty operational recourse on `X`. -/
theorem IsValidSharedCut.isBendersCut (h : IsValidSharedCut d A B b Y cut)
    (hRec : ∀ x' ∈ X, (subproblemFeasibleSet A B b Y cut.period x').Nonempty) :
    IsBendersCut X (subproblemCost d A B b Y cut.period) cut.eval := by
  rw [isBendersCut_iff]; exact fun x' hx' ↦ h.eval_le_subproblemCost (hRec x' hx')

/-- Canonical `SharedCut` constructed from operational period `p`, generating planning point `x₀`,
and Lagrangian multiplier `lam` with `value = subproblemCost d A B b Y p x₀`. -/
noncomputable def mkSharedCut (d : P → m → ℝ) (A : P → Matrix r n ℝ) (B : P → Matrix r m ℝ)
    (b : P → r → ℝ) (Y : P → Set (m → ℝ)) (p : P) (x₀ lam : n → ℝ) : SharedCut P n where
  period := p
  point := x₀
  value := subproblemCost d A B b Y p x₀
  multiplier := lam

lemma mkSharedCut_def (d : P → m → ℝ) (A : P → Matrix r n ℝ) (B : P → Matrix r m ℝ)
    (b : P → r → ℝ) (Y : P → Set (m → ℝ)) (p : P) (x₀ lam : n → ℝ) :
    mkSharedCut d A B b Y p x₀ lam =
      { period := p, point := x₀, value := subproblemCost d A B b Y p x₀, multiplier := lam } := rfl
@[simp, grind =] lemma mkSharedCut_period (d : P → m → ℝ) (A : P → Matrix r n ℝ)
    (B : P → Matrix r m ℝ) (b : P → r → ℝ) (Y : P → Set (m → ℝ)) (p : P) (x₀ lam : n → ℝ) :
    (mkSharedCut d A B b Y p x₀ lam).period = p := rfl
@[simp, grind =] lemma mkSharedCut_point (d : P → m → ℝ) (A : P → Matrix r n ℝ)
    (B : P → Matrix r m ℝ) (b : P → r → ℝ) (Y : P → Set (m → ℝ)) (p : P) (x₀ lam : n → ℝ) :
    (mkSharedCut d A B b Y p x₀ lam).point = x₀ := rfl
@[simp, grind =] lemma mkSharedCut_value (d : P → m → ℝ) (A : P → Matrix r n ℝ)
    (B : P → Matrix r m ℝ) (b : P → r → ℝ) (Y : P → Set (m → ℝ)) (p : P) (x₀ lam : n → ℝ) :
    (mkSharedCut d A B b Y p x₀ lam).value = subproblemCost d A B b Y p x₀ := rfl
@[simp, grind =] lemma mkSharedCut_multiplier (d : P → m → ℝ) (A : P → Matrix r n ℝ)
    (B : P → Matrix r m ℝ) (b : P → r → ℝ) (Y : P → Set (m → ℝ)) (p : P) (x₀ lam : n → ℝ) :
    (mkSharedCut d A B b Y p x₀ lam).multiplier = lam := rfl

@[grind =] lemma isValidSharedCut_mkSharedCut_iff :
    IsValidSharedCut d A B b Y (mkSharedCut d A B b Y p x₀ lam) ↔
      IsSubproblemLagrangeMultiplier d A B b Y p x₀ lam := by
  rw [isValidSharedCut_iff, mkSharedCut_period, mkSharedCut_point, mkSharedCut_value,
    mkSharedCut_multiplier]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨rfl, h⟩⟩

/-- Constructing a cut via `mkSharedCut` from a subproblem Lagrangian multiplier yields a valid
shared Benders cut. -/
theorem isValidSharedCut_mkSharedCut
    (hLam : IsSubproblemLagrangeMultiplier d A B b Y p x₀ lam) :
    IsValidSharedCut d A B b Y (mkSharedCut d A B b Y p x₀ lam) :=
  isValidSharedCut_mkSharedCut_iff.mpr hLam

/-- Polyhedral existence of valid shared Benders cuts: if `Y p` is a convex polyhedron and the
period `p` subproblem at `x₀` is nonempty and bounded below, then there exists a valid `SharedCut`
generated at `(p, x₀)`. -/
theorem exists_validSharedCut_of_polyhedron [Finite r]
    (hPoly : TauCeti.IsConvexPolyhedron (Y p))
    (hNe : (subproblemFeasibleSet A B b Y p x₀).Nonempty)
    (hBdd : BddBelow ((d p ⬝ᵥ ·) '' subproblemFeasibleSet A B b Y p x₀)) :
    ∃ cut : SharedCut P n,
      cut.period = p ∧ cut.point = x₀ ∧ IsValidSharedCut d A B b Y cut := by
  obtain ⟨lam, hLam⟩ := exists_isSubproblemLagrangeMultiplier_of_polyhedron hPoly hNe hBdd
  exact ⟨mkSharedCut d A B b Y p x₀ lam, rfl, rfl, isValidSharedCut_mkSharedCut hLam⟩

/-- Polyhedral existence of valid shared Benders cuts at `x₀ ∈ X` when a least-cost optimal
solution `(xLS, yLS)` exists and operational recourse is nonempty in every period at `x₀`. -/
theorem exists_validSharedCut_of_polyhedron_and_leastCost [Fintype P] [Finite r]
    {c : n → ℝ} {xLS : n → ℝ} {yLS : P → m → ℝ}
    (hPoly : TauCeti.IsConvexPolyhedron (Y p)) (hLS : IsLeastCostOptimal c d A B b X Y xLS yLS)
    (hx₀ : x₀ ∈ X) (hRec : ∀ q : P, (subproblemFeasibleSet A B b Y q x₀).Nonempty) :
    ∃ cut : SharedCut P n,
      cut.period = p ∧ cut.point = x₀ ∧ IsValidSharedCut d A B b Y cut :=
  exists_validSharedCut_of_polyhedron hPoly (hRec p)
    (bddBelow_subproblem_of_isLeastCostOptimal hLS hx₀ hRec p)

end SharedCutValidity

section ValidCutPool
variable {P n m r : Type*} [Fintype n] [Fintype m]

/-- Validity of a shared cut pool `pool : List (SharedCut P n)`: every cut in `pool` satisfies
`IsValidSharedCut d A B b Y`. -/
def IsValidCutPool (d : P → m → ℝ) (A : P → Matrix r n ℝ) (B : P → Matrix r m ℝ)
    (b : P → r → ℝ) (Y : P → Set (m → ℝ)) (pool : List (SharedCut P n)) : Prop :=
  ∀ cut ∈ pool, IsValidSharedCut d A B b Y cut

lemma isValidCutPool_def (d : P → m → ℝ) (A : P → Matrix r n ℝ) (B : P → Matrix r m ℝ)
    (b : P → r → ℝ) (Y : P → Set (m → ℝ)) (pool : List (SharedCut P n)) :
    IsValidCutPool d A B b Y pool = (∀ cut ∈ pool, IsValidSharedCut d A B b Y cut) := rfl

variable {d : P → m → ℝ} {A : P → Matrix r n ℝ} {B : P → Matrix r m ℝ} {b : P → r → ℝ}
  {Y : P → Set (m → ℝ)} {cut : SharedCut P n} {pool pool₁ pool₂ : List (SharedCut P n)}

@[grind =] lemma isValidCutPool_iff :
    IsValidCutPool d A B b Y pool ↔ ∀ cut ∈ pool, IsValidSharedCut d A B b Y cut := Iff.rfl
@[simp] lemma isValidCutPool_nil : IsValidCutPool d A B b Y ([] : List (SharedCut P n)) :=
  fun _ h ↦ False.elim (List.not_mem_nil h)
@[simp] lemma isValidCutPool_cons :
    IsValidCutPool d A B b Y (cut :: pool) ↔
      IsValidSharedCut d A B b Y cut ∧ IsValidCutPool d A B b Y pool := by
  rw [isValidCutPool_iff, isValidCutPool_iff, List.forall_mem_cons]
@[simp] lemma isValidCutPool_append :
    IsValidCutPool d A B b Y (pool₁ ++ pool₂) ↔
      IsValidCutPool d A B b Y pool₁ ∧ IsValidCutPool d A B b Y pool₂ := by
  rw [isValidCutPool_iff, isValidCutPool_iff, isValidCutPool_iff, List.forall_mem_append]

/-- Subset monotonicity of `IsValidCutPool`: any sub-pool of a valid cut pool is valid. -/
theorem IsValidCutPool.subset (h : IsValidCutPool d A B b Y pool₂) (hSub : pool₁ ⊆ pool₂) :
    IsValidCutPool d A B b Y pool₁ := fun c hc ↦ h c (hSub hc)

/-- Retaining the first `maxCuts` cuts of a valid cut pool preserves cut-pool validity. -/
theorem IsValidCutPool.take (h : IsValidCutPool d A B b Y pool) (maxCuts : ℕ) :
    IsValidCutPool d A B b Y (pool.take maxCuts) := h.subset (List.take_subset maxCuts pool)

/-- Flattening a list of valid cut pools produces a valid cut pool. -/
theorem isValidCutPool_flatten {pools : List (List (SharedCut P n))} :
    IsValidCutPool d A B b Y pools.flatten ↔ ∀ l ∈ pools, IsValidCutPool d A B b Y l := by
  rw [isValidCutPool_iff]; simp only [List.mem_flatten, isValidCutPool_iff]
  exact ⟨fun h l hl c hc ↦ h c ⟨l, hl, hc⟩, fun h c ⟨l, hl, hc⟩ ↦ h l hl c hc⟩

end ValidCutPool

/-! ### 2. Pool-initialized approximated MGA master problem and monotone tightening -/

section PoolApproxMGADefs
variable {P n : Type*} [Fintype P] [Fintype n]

/-- Feasibility of `(x, θ)` in the approximated MGA master problem initialized with cut pool `pool`
and budget `ε`: `c ⬝ᵥ x + ∑ p : P, θ p ≤ ε`, `x ∈ X`, and `cut.eval x ≤ θ cut.period` for every
`cut ∈ pool`. -/
def IsPoolApproxMGAFeasible (c : n → ℝ) (X : Set (n → ℝ)) (pool : List (SharedCut P n))
    (ε : ℝ) (x : n → ℝ) (θ : P → ℝ) : Prop :=
  c ⬝ᵥ x + ∑ p : P, θ p ≤ ε ∧ x ∈ X ∧ ∀ cut ∈ pool, cut.eval x ≤ θ cut.period

lemma isPoolApproxMGAFeasible_def (c : n → ℝ) (X : Set (n → ℝ)) (pool : List (SharedCut P n))
    (ε : ℝ) (x : n → ℝ) (θ : P → ℝ) :
    IsPoolApproxMGAFeasible c X pool ε x θ =
      (c ⬝ᵥ x + ∑ p : P, θ p ≤ ε ∧ x ∈ X ∧ ∀ cut ∈ pool, cut.eval x ≤ θ cut.period) := rfl

variable {c : n → ℝ} {X : Set (n → ℝ)} {pool pool₁ pool₂ : List (SharedCut P n)}
  {w : n → ℝ} {ε : ℝ} {x x' : n → ℝ} {θ θ' : P → ℝ}

@[simp, grind =] lemma isPoolApproxMGAFeasible_iff :
    IsPoolApproxMGAFeasible c X pool ε x θ ↔
      c ⬝ᵥ x + ∑ p : P, θ p ≤ ε ∧ x ∈ X ∧ ∀ cut ∈ pool, cut.eval x ≤ θ cut.period := Iff.rfl

/-- Approximated cost budget inequality satisfied by a pool-feasible pair `(x, θ)`. -/
theorem IsPoolApproxMGAFeasible.budget_le
    (h : IsPoolApproxMGAFeasible c X pool ε x θ) : c ⬝ᵥ x + ∑ p : P, θ p ≤ ε := h.1

/-- Planning-domain membership of a pool-feasible pair `(x, θ)`. -/
theorem IsPoolApproxMGAFeasible.mem_plan
    (h : IsPoolApproxMGAFeasible c X pool ε x θ) : x ∈ X := h.2.1

/-- Cut lower-bound inequality `cut.eval x ≤ θ cut.period` for every `cut ∈ pool`. -/
theorem IsPoolApproxMGAFeasible.eval_le
    (h : IsPoolApproxMGAFeasible c X pool ε x θ) {cut : SharedCut P n} (hMem : cut ∈ pool) :
    cut.eval x ≤ θ cut.period := h.2.2 cut hMem

/-- Subset antitonicity of `IsPoolApproxMGAFeasible` with respect to the shared cut pool. -/
theorem IsPoolApproxMGAFeasible.of_subset
    (hSub : pool₁ ⊆ pool₂) (h : IsPoolApproxMGAFeasible c X pool₂ ε x θ) :
    IsPoolApproxMGAFeasible c X pool₁ ε x θ :=
  ⟨h.1, h.2.1, fun cut hMem ↦ h.2.2 cut (hSub hMem)⟩

/-- Feasible set `{xθ | IsPoolApproxMGAFeasible c X pool ε xθ.1 xθ.2}` of the pool-initialized
approximated MGA master problem in `(n → ℝ) × (P → ℝ)`. -/
def poolApproxMGAFeasibleSet (c : n → ℝ) (X : Set (n → ℝ)) (pool : List (SharedCut P n))
    (ε : ℝ) : Set ((n → ℝ) × (P → ℝ)) :=
  {xθ | IsPoolApproxMGAFeasible c X pool ε xθ.1 xθ.2}

lemma poolApproxMGAFeasibleSet_def (c : n → ℝ) (X : Set (n → ℝ)) (pool : List (SharedCut P n))
    (ε : ℝ) :
    poolApproxMGAFeasibleSet c X pool ε =
      {xθ | IsPoolApproxMGAFeasible c X pool ε xθ.1 xθ.2} := rfl
@[simp, grind =] lemma mem_poolApproxMGAFeasibleSet_iff {xθ : (n → ℝ) × (P → ℝ)} :
    xθ ∈ poolApproxMGAFeasibleSet c X pool ε ↔
      IsPoolApproxMGAFeasible c X pool ε xθ.1 xθ.2 := Iff.rfl

/-- Convexity of `poolApproxMGAFeasibleSet c X pool ε` whenever `X` is convex. -/
theorem convex_poolApproxMGAFeasibleSet (hX : Convex ℝ X) :
    Convex ℝ (poolApproxMGAFeasibleSet c X pool ε) := by
  rintro ⟨x₁, θ₁⟩ h₁ ⟨x₂, θ₂⟩ h₂ a₁ a₂ ha₁ ha₂ ha₁₂
  rw [mem_poolApproxMGAFeasibleSet_iff, isPoolApproxMGAFeasible_iff] at h₁ h₂ ⊢
  refine ⟨?_, hX h₁.2.1 h₂.2.1 ha₁ ha₂ ha₁₂, fun cut hMem ↦ ?_⟩
  · change c ⬝ᵥ (a₁ • x₁ + a₂ • x₂) + ∑ p : P, (a₁ • θ₁ + a₂ • θ₂) p ≤ ε
    simp only [dotProduct_add, dotProduct_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    calc
      a₁ * (c ⬝ᵥ x₁) + a₂ * (c ⬝ᵥ x₂) + (a₁ * ∑ p : P, θ₁ p + a₂ * ∑ p : P, θ₂ p) =
          a₁ * (c ⬝ᵥ x₁ + ∑ p : P, θ₁ p) + a₂ * (c ⬝ᵥ x₂ + ∑ p : P, θ₂ p) := by ring
      _ ≤ a₁ * ε + a₂ * ε :=
          add_le_add (mul_le_mul_of_nonneg_left h₁.1 ha₁) (mul_le_mul_of_nonneg_left h₂.1 ha₂)
      _ = (a₁ + a₂) * ε := by ring
      _ = ε := by rw [ha₁₂, one_mul]
  · change cut.eval (a₁ • x₁ + a₂ • x₂) ≤ (a₁ • θ₁ + a₂ • θ₂) cut.period
    rw [SharedCut.eval_combo cut ha₁₂]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (h₁.2.2 cut hMem) ha₁)
      (mul_le_mul_of_nonneg_left (h₂.2.2 cut hMem) ha₂)

/-- Optimality of `(x, θ)` for the pool-initialized approximated MGA master problem with MGA weight
vector `w` and budget `ε`. -/
def IsPoolApproxMGAOptimal (c : n → ℝ) (X : Set (n → ℝ)) (pool : List (SharedCut P n))
    (w : n → ℝ) (ε : ℝ) (x : n → ℝ) (θ : P → ℝ) : Prop :=
  IsPoolApproxMGAFeasible c X pool ε x θ ∧
    ∀ x' θ', IsPoolApproxMGAFeasible c X pool ε x' θ' → mgaObj w x ≤ mgaObj w x'

lemma isPoolApproxMGAOptimal_def (c : n → ℝ) (X : Set (n → ℝ)) (pool : List (SharedCut P n))
    (w : n → ℝ) (ε : ℝ) (x : n → ℝ) (θ : P → ℝ) :
    IsPoolApproxMGAOptimal c X pool w ε x θ =
      (IsPoolApproxMGAFeasible c X pool ε x θ ∧
        ∀ x' θ', IsPoolApproxMGAFeasible c X pool ε x' θ' → mgaObj w x ≤ mgaObj w x') := rfl
@[simp, grind =] lemma isPoolApproxMGAOptimal_iff :
    IsPoolApproxMGAOptimal c X pool w ε x θ ↔
      IsPoolApproxMGAFeasible c X pool ε x θ ∧
        ∀ x' θ', IsPoolApproxMGAFeasible c X pool ε x' θ' → mgaObj w x ≤ mgaObj w x' := Iff.rfl

/-- Every optimal pair `(x, θ)` of the approximated MGA master problem is pool-feasible. -/
theorem IsPoolApproxMGAOptimal.isPoolApproxMGAFeasible
    (h : IsPoolApproxMGAOptimal c X pool w ε x θ) : IsPoolApproxMGAFeasible c X pool ε x θ := h.1

/-- Objective bound of an optimal approximated MGA master pair against any pool-feasible pair. -/
theorem IsPoolApproxMGAOptimal.mgaObj_le (h : IsPoolApproxMGAOptimal c X pool w ε x θ)
    (h' : IsPoolApproxMGAFeasible c X pool ε x' θ') : mgaObj w x ≤ mgaObj w x' := h.2 x' θ' h'

/-- Infimal MGA objective value over `poolApproxMGAFeasibleSet c X pool ε`. -/
noncomputable def poolApproxMGAOptimalValue (c : n → ℝ) (X : Set (n → ℝ))
    (pool : List (SharedCut P n)) (w : n → ℝ) (ε : ℝ) : ℝ :=
  sInf ((fun xθ ↦ mgaObj w xθ.1) '' poolApproxMGAFeasibleSet c X pool ε)

lemma poolApproxMGAOptimalValue_def (c : n → ℝ) (X : Set (n → ℝ))
    (pool : List (SharedCut P n)) (w : n → ℝ) (ε : ℝ) :
    poolApproxMGAOptimalValue c X pool w ε =
      sInf ((fun xθ ↦ mgaObj w xθ.1) '' poolApproxMGAFeasibleSet c X pool ε) := rfl
@[simp, grind =] lemma poolApproxMGAOptimalValue_apply (c : n → ℝ) (X : Set (n → ℝ))
    (pool : List (SharedCut P n)) (w : n → ℝ) (ε : ℝ) :
    poolApproxMGAOptimalValue c X pool w ε =
      sInf ((fun xθ ↦ mgaObj w xθ.1) '' poolApproxMGAFeasibleSet c X pool ε) := rfl

/-- Any optimal pair `(x, θ)` of the pool-initialized approximated MGA master problem achieves
`poolApproxMGAOptimalValue c X pool w ε`. -/
theorem IsPoolApproxMGAOptimal.mgaObj_eq_poolApproxMGAOptimalValue
    (hOpt : IsPoolApproxMGAOptimal c X pool w ε x θ) :
    mgaObj w x = poolApproxMGAOptimalValue c X pool w ε := by
  rw [poolApproxMGAOptimalValue_apply]
  exact (sInf_eq_value_of_isMinOn (S := poolApproxMGAFeasibleSet c X pool ε)
    (f := fun xθ ↦ mgaObj w xθ.1) (x := (x, θ))
    (fun xθ hxθ ↦ hOpt.2 xθ.1 xθ.2 hxθ) hOpt.1).symm

/-- Enlarging the shared cut pool `pool₁ ⊆ pool₂` shrinks or preserves
`poolApproxMGAFeasibleSet`. -/
theorem poolApproxMGAFeasibleSet_anti (hSub : pool₁ ⊆ pool₂) :
    poolApproxMGAFeasibleSet c X pool₂ ε ⊆ poolApproxMGAFeasibleSet c X pool₁ ε :=
  fun _ hFeas ↦ hFeas.of_subset hSub

/-- Monotone lower-bound tightening under cut-pool enlargement: if `pool₁ ⊆ pool₂`, the `pool₂`
master problem is feasible, and `mgaObj w` is bounded below on the `pool₁` master feasible set,
then `poolApproxMGAOptimalValue c X pool₁ w ε ≤ poolApproxMGAOptimalValue c X pool₂ w ε`. -/
theorem poolApproxMGAOptimalValue_mono (hSub : pool₁ ⊆ pool₂)
    (hNe : (poolApproxMGAFeasibleSet c X pool₂ ε).Nonempty)
    (hBdd : BddBelow ((fun xθ ↦ mgaObj w xθ.1) '' poolApproxMGAFeasibleSet c X pool₁ ε)) :
    poolApproxMGAOptimalValue c X pool₁ w ε ≤ poolApproxMGAOptimalValue c X pool₂ w ε := by
  rw [poolApproxMGAOptimalValue_apply, poolApproxMGAOptimalValue_apply]
  exact csInf_le_csInf_of_relaxation (poolApproxMGAFeasibleSet_anti hSub) hNe hBdd

end PoolApproxMGADefs

section PoolApproxMGARelaxation
variable {P n m r : Type*} [Fintype P] [Fintype n] [Fintype m]
  {c : n → ℝ} {d : P → m → ℝ} {A : P → Matrix r n ℝ} {B : P → Matrix r m ℝ}
  {b : P → r → ℝ} {X : Set (n → ℝ)} {Y : P → Set (m → ℝ)}
  {pool : List (SharedCut P n)} {w : n → ℝ} {ε δMGA : ℝ} {x xk : n → ℝ} {θk : P → ℝ}

/-- Cross-MGA and least-cost warm-start relaxation validity: for any valid cut pool `pool` and
budget `ε`, every decomposed MGA feasible `x` with nonempty operational recourse lifts via
`θ p = subproblemCost d A B b Y p x` to `IsPoolApproxMGAFeasible c X pool ε x θ`. -/
theorem isPoolApproxMGAFeasible_of_isDecomposedMGAFeasible
    (hPool : IsValidCutPool d A B b Y pool)
    (hRec : ∀ p : P, (subproblemFeasibleSet A B b Y p x).Nonempty)
    (hFeas : IsDecomposedMGAFeasible c d A B b X Y ε x) :
    IsPoolApproxMGAFeasible c X pool ε x (fun p ↦ subproblemCost d A B b Y p x) := by
  rw [isDecomposedMGAFeasible_iff, decomposedMGACost_apply] at hFeas
  exact ⟨hFeas.1, hFeas.2, fun cut hMem ↦
    (hPool cut hMem).eval_le_subproblemCost (hRec cut.period)⟩

/-- Any optimal solution `(xk, θk)` of the pool-initialized approximated MGA master problem with a
valid cut pool lower-bounds `mgaObj w x` for every decomposed MGA feasible vector `x`, uniformly
across all MGA weights `w` and budgets `ε`. -/
theorem IsPoolApproxMGAOptimal.mgaObj_le_of_isDecomposedMGAFeasible
    (hPool : IsValidCutPool d A B b Y pool)
    (hRec : ∀ x' ∈ X, ∀ p : P, (subproblemFeasibleSet A B b Y p x').Nonempty)
    (hOpt : IsPoolApproxMGAOptimal c X pool w ε xk θk)
    (hx : IsDecomposedMGAFeasible c d A B b X Y ε x) :
    mgaObj w xk ≤ mgaObj w x :=
  hOpt.mgaObj_le
    (isPoolApproxMGAFeasible_of_isDecomposedMGAFeasible hPool (hRec x hx.mem_plan) hx)

/-- Any optimal solution `(xk, θk)` of the pool-initialized approximated MGA master problem
lower-bounds `decomposedMGAOptimalValue` whenever `decomposedMGAFeasibleSet` is nonempty. -/
theorem IsPoolApproxMGAOptimal.mgaObj_le_decomposedMGAOptimalValue
    (hPool : IsValidCutPool d A B b Y pool)
    (hRec : ∀ x' ∈ X, ∀ p : P, (subproblemFeasibleSet A B b Y p x').Nonempty)
    (hOpt : IsPoolApproxMGAOptimal c X pool w ε xk θk)
    (hNe : (decomposedMGAFeasibleSet c d A B b X Y ε).Nonempty) :
    mgaObj w xk ≤ decomposedMGAOptimalValue c d A B b X Y w ε := by
  rw [decomposedMGAOptimalValue_apply]
  refine le_csInf (hNe.image _) fun _ ⟨x', hx', hEq⟩ ↦ ?_
  rw [← hEq]; exact hOpt.mgaObj_le_of_isDecomposedMGAFeasible hPool hRec hx'

/-- Relaxation lower bound of the pool-initialized approximated MGA master problem: for any valid
cut pool `pool`, MGA weight `w`, and budget `ε`, if operational recourse holds on `X`, the
decomposed MGA problem is feasible, and `mgaObj w` is bounded below on the pool master feasible set,
then `poolApproxMGAOptimalValue` underestimates `decomposedMGAOptimalValue`. -/
theorem poolApproxMGAOptimalValue_le_decomposedMGAOptimalValue
    (hPool : IsValidCutPool d A B b Y pool)
    (hRec : ∀ x' ∈ X, ∀ p : P, (subproblemFeasibleSet A B b Y p x').Nonempty)
    (hNe : (decomposedMGAFeasibleSet c d A B b X Y ε).Nonempty)
    (hBdd : BddBelow ((fun xθ ↦ mgaObj w xθ.1) '' poolApproxMGAFeasibleSet c X pool ε)) :
    poolApproxMGAOptimalValue c X pool w ε ≤ decomposedMGAOptimalValue c d A B b X Y w ε := by
  rw [poolApproxMGAOptimalValue_apply, decomposedMGAOptimalValue_apply]
  refine le_csInf (hNe.image _) ?_
  rintro _ ⟨x', hx', rfl⟩
  rw [mem_decomposedMGAFeasibleSet_iff] at hx'
  exact csInf_le hBdd ⟨(x', fun p ↦ subproblemCost d A B b Y p x'),
    isPoolApproxMGAFeasible_of_isDecomposedMGAFeasible hPool (hRec x' hx'.mem_plan) hx', rfl⟩

/-- Exact stopping certificate on a shared cut pool: if `pool` is valid, operational recourse holds
on `X`, `(xk, θk)` solves the pool-initialized approximated MGA master problem, and
`decomposedMGACost c d A B b Y xk ≤ ε`, then `xk` solves the decomposed MGA problem exactly. -/
theorem isDecomposedMGAOptimal_of_isPoolApproxMGAOptimal
    (hPool : IsValidCutPool d A B b Y pool)
    (hRec : ∀ x' ∈ X, ∀ p : P, (subproblemFeasibleSet A B b Y p x').Nonempty)
    (hOpt : IsPoolApproxMGAOptimal c X pool w ε xk θk)
    (hBudget : decomposedMGACost c d A B b Y xk ≤ ε) :
    IsDecomposedMGAOptimal c d A B b X Y w ε xk :=
  ⟨⟨hBudget, hOpt.isPoolApproxMGAFeasible.mem_plan⟩,
    fun _ hx' ↦ hOpt.mgaObj_le_of_isDecomposedMGAFeasible hPool hRec hx'⟩

/-- Zero-gap optimal-value equality under the exact stopping criterion: when an approximated MGA
master optimum `(xk, θk)` on a valid cut pool satisfies `decomposedMGACost c d A B b Y xk ≤ ε`, the
pool relaxation optimal value equals `decomposedMGAOptimalValue` and both equal `mgaObj w xk`. -/
theorem poolApproxMGAOptimalValue_eq_decomposedMGAOptimalValue_of_exact
    (hPool : IsValidCutPool d A B b Y pool)
    (hRec : ∀ x' ∈ X, ∀ p : P, (subproblemFeasibleSet A B b Y p x').Nonempty)
    (hOpt : IsPoolApproxMGAOptimal c X pool w ε xk θk)
    (hBudget : decomposedMGACost c d A B b Y xk ≤ ε) :
    poolApproxMGAOptimalValue c X pool w ε = decomposedMGAOptimalValue c d A B b X Y w ε ∧
      mgaObj w xk = decomposedMGAOptimalValue c d A B b X Y w ε := by
  have hDecOpt := isDecomposedMGAOptimal_of_isPoolApproxMGAOptimal hPool hRec hOpt hBudget
  have h1 := hOpt.mgaObj_eq_poolApproxMGAOptimalValue
  have h2 := hDecOpt.mgaObj_eq_decomposedMGAOptimalValue
  exact ⟨h1.symm.trans h2, h2⟩

/-- Approximate (`δMGA`) stopping certificate on a shared cut pool: if `pool` is valid, operational
recourse holds on `X`, `(xk, θk)` solves the pool-initialized approximated MGA master problem at
budget `ε`, and `decomposedMGACost c d A B b Y xk ≤ ε * (1 + δMGA)`, then `xk` is decomposed MGA
feasible at budget `ε * (1 + δMGA)` and satisfies `mgaObj w xk ≤ mgaObj w x` for all `x` feasible
at budget `ε`. -/
theorem approx_certificate_of_isPoolApproxMGAOptimal
    (hPool : IsValidCutPool d A B b Y pool)
    (hRec : ∀ x' ∈ X, ∀ p : P, (subproblemFeasibleSet A B b Y p x').Nonempty)
    (hOpt : IsPoolApproxMGAOptimal c X pool w ε xk θk)
    (hBudget : decomposedMGACost c d A B b Y xk ≤ ε * (1 + δMGA)) :
    IsDecomposedMGAFeasible c d A B b X Y (ε * (1 + δMGA)) xk ∧
      ∀ x, IsDecomposedMGAFeasible c d A B b X Y ε x → mgaObj w xk ≤ mgaObj w x :=
  ⟨⟨hBudget, hOpt.isPoolApproxMGAFeasible.mem_plan⟩,
    fun _ hx ↦ hOpt.mgaObj_le_of_isDecomposedMGAFeasible hPool hRec hx⟩

/-- Optimal-value sandwich at `δMGA`-termination: for `0 ≤ ε` and `0 ≤ δMGA`, when `(xk, θk)`
terminates on a valid cut pool with `decomposedMGACost c d A B b Y xk ≤ ε * (1 + δMGA)`, the
terminated objective `mgaObj w xk` is bracketed between the optimal values at `ε * (1 + δMGA)` and
`ε`. -/
theorem mgaObj_sandwich_of_isPoolApproxMGAOptimal
    (hPool : IsValidCutPool d A B b Y pool)
    (hRec : ∀ x' ∈ X, ∀ p : P, (subproblemFeasibleSet A B b Y p x').Nonempty)
    (hOpt : IsPoolApproxMGAOptimal c X pool w ε xk θk)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δMGA) (hBudget : decomposedMGACost c d A B b Y xk ≤ ε * (1 + δMGA))
    (hNe : (decomposedMGAFeasibleSet c d A B b X Y ε).Nonempty)
    (hBdd : BddBelow (mgaObj w '' decomposedMGAFeasibleSet c d A B b X Y (ε * (1 + δMGA)))) :
    ε ≤ ε * (1 + δMGA) ∧
      IsDecomposedMGAFeasible c d A B b X Y (ε * (1 + δMGA)) xk ∧
      decomposedMGAOptimalValue c d A B b X Y w (ε * (1 + δMGA)) ≤ mgaObj w xk ∧
      mgaObj w xk ≤ decomposedMGAOptimalValue c d A B b X Y w ε := by
  have hCert := approx_certificate_of_isPoolApproxMGAOptimal hPool hRec hOpt hBudget
  have hLower : decomposedMGAOptimalValue c d A B b X Y w (ε * (1 + δMGA)) ≤ mgaObj w xk := by
    rw [decomposedMGAOptimalValue_apply]; exact csInf_le hBdd ⟨xk, hCert.1, rfl⟩
  exact ⟨by nlinarith, hCert.1, hLower, hOpt.mgaObj_le_decomposedMGAOptimalValue hPool hRec hNe⟩

end PoolApproxMGARelaxation

section PoolApproxMGAAttainment

private lemma continuous_finset_sum_real {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using continuous_const
  | insert a t ha ih =>
    have hEq : (fun x ↦ ∑ i ∈ insert a t, f i x) = f a + fun x ↦ ∑ i ∈ t, f i x :=
      funext fun _ ↦ Finset.sum_insert ha
    exact hEq ▸ (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_sharedCut_eval {P n : Type*} [Fintype n] (cut : SharedCut P n) :
    Continuous cut.eval := by
  have hEq : cut.eval =
      fun x ↦ cut.value + ∑ i : n, (x i - cut.point i) * cut.multiplier i := by
    ext x; simp [SharedCut.eval_apply, dotProduct]
  rw [hEq]
  refine continuous_const.add (continuous_finset_sum_real Finset.univ _ fun i _ ↦ ?_)
  exact ((continuous_apply i).sub continuous_const).mul continuous_const

private lemma isClosed_mixedIntPoints {n : Type*} (I : Set n) :
    IsClosed (mixedIntPoints I) := by
  have hEq : mixedIntPoints I =
      ⋂ i ∈ I, (fun x : n → ℝ ↦ x i) ⁻¹' Set.range (Int.cast : ℤ → ℝ) := by
    ext x; simp [mem_mixedIntPoints_iff, Set.mem_range]
  rw [hEq]
  exact isClosed_biInter fun i _ ↦
    Int.isClosedEmbedding_coe_real.isClosed_range.preimage (continuous_apply i)

private lemma isCompact_inter_mixedIntPoints {n : Type*} {X : Set (n → ℝ)}
    (hX : IsCompact X) (I : Set n) : IsCompact (X ∩ mixedIntPoints I) :=
  hX.inter_right (isClosed_mixedIntPoints I)

private lemma continuous_mgaObj {n : Type*} [Fintype n] (w : n → ℝ) :
    Continuous (mgaObj w) := by
  have hEq : mgaObj w = fun x ↦ ∑ i : n, w i * x i := by
    ext x; simp [mgaObj_apply, dotProduct]
  rw [hEq]
  exact continuous_finset_sum_real Finset.univ _ fun i _ ↦
    continuous_const.mul (continuous_apply i)

section MasterAttainment
variable {P n : Type*} [Fintype P] [Fintype n]
  {c : n → ℝ} {X : Set (n → ℝ)} {pool : List (SharedCut P n)} {w : n → ℝ} {ε : ℝ}

/-- General polyhedral attainment for the pool-initialized approximated MGA master problem. -/
theorem exists_isPoolApproxMGAOptimal_of_isConvexPolyhedron
    (hPolyX : TauCeti.IsConvexPolyhedron X)
    (hNe : (poolApproxMGAFeasibleSet c X pool ε).Nonempty)
    (hBdd : BddBelow ((fun xθ ↦ mgaObj w xθ.1) '' poolApproxMGAFeasibleSet c X pool ε)) :
    ∃ x θ, IsPoolApproxMGAOptimal c X pool w ε x θ := by
  classical
  let a : Option (Fin pool.length) → n → ℝ :=
    fun o ↦ Option.elim o c fun k ↦ (pool.get k).multiplier
  let β : Option (Fin pool.length) → P → ℝ :=
    fun o ↦ Option.elim o (fun _ ↦ 1) fun k p ↦ if p = (pool.get k).period then -1 else 0
  let rhs : Option (Fin pool.length) → ℝ :=
    fun o ↦ Option.elim o ε fun k ↦
      (pool.get k).point ⬝ᵥ (pool.get k).multiplier - (pool.get k).value
  have hSetEq :
      {xθ : (n → ℝ) × (P → ℝ) | xθ.1 ∈ X ∧ ∀ k : Option (Fin pool.length),
          a k ⬝ᵥ xθ.1 + β k ⬝ᵥ xθ.2 ≤ rhs k} =
        poolApproxMGAFeasibleSet c X pool ε := by
    ext ⟨x, θ⟩
    rw [Set.mem_ofPred_eq, mem_poolApproxMGAFeasibleSet_iff, isPoolApproxMGAFeasible_iff,
      Option.forall]
    have hBudg : a none ⬝ᵥ x + β none ⬝ᵥ θ ≤ rhs none ↔ c ⬝ᵥ x + ∑ p : P, θ p ≤ ε := by
      simp [a, β, rhs, dotProduct]
    have hCuts :
        (∀ k : Fin pool.length, a (some k) ⬝ᵥ x + β (some k) ⬝ᵥ θ ≤ rhs (some k)) ↔
          ∀ cut ∈ pool, cut.eval x ≤ θ cut.period := by
      have hK (k : Fin pool.length) :
          a (some k) ⬝ᵥ x + β (some k) ⬝ᵥ θ ≤ rhs (some k) ↔
            (pool.get k).eval x ≤ θ (pool.get k).period := by
        have hDot : (x - (pool.get k).point) ⬝ᵥ (pool.get k).multiplier =
            (pool.get k).multiplier ⬝ᵥ x -
              (pool.get k).point ⬝ᵥ (pool.get k).multiplier := by
          rw [sub_dotProduct, dotProduct_comm (pool.get k).multiplier x]
        have hBeta : (fun p ↦ if p = (pool.get k).period then (-1 : ℝ) else 0) ⬝ᵥ θ =
            -θ (pool.get k).period := by
          simp [dotProduct]
        simp only [a, β, rhs, Option.elim_some, SharedCut.eval_apply, hDot, hBeta]
        constructor <;> intro h <;> linarith
      refine ⟨fun h cut hcut ↦ ?_, fun h k ↦ (hK k).mpr (h _ (List.get_mem pool k))⟩
      obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hcut
      exact (hK k).mp (h k)
    rw [hBudg, hCuts]; tauto
  have hObjEq : (fun xθ : (n → ℝ) × (P → ℝ) ↦ w ⬝ᵥ xθ.1 + (0 : P → ℝ) ⬝ᵥ xθ.2) =
      fun xθ ↦ mgaObj w xθ.1 := by
    ext ⟨x, θ⟩; simp [mgaObj_apply]
  obtain ⟨⟨x, θ⟩, hMem, hMin⟩ :=
    Optimization.exists_isMinOn_prod_dotProduct_of_isConvexPolyhedron
      hPolyX a β rhs w 0 (hSetEq.symm ▸ hNe) (by rw [hSetEq, hObjEq]; exact hBdd)
  refine ⟨x, θ, show (x, θ) ∈ poolApproxMGAFeasibleSet c X pool ε from hSetEq ▸ hMem,
    fun x' θ' hx' ↦ ?_⟩
  have hLe := hMin (hSetEq.symm ▸ (show (x', θ') ∈ poolApproxMGAFeasibleSet c X pool ε from hx'))
  change w ⬝ᵥ x + (0 : P → ℝ) ⬝ᵥ θ ≤ w ⬝ᵥ x' + (0 : P → ℝ) ⬝ᵥ θ' at hLe
  simpa [mgaObj_apply] using hLe

/-- Compact attainment for the pool-initialized approximated MGA master problem. -/
theorem exists_isPoolApproxMGAOptimal_of_isCompact
    (hCompactX : IsCompact X)
    (hNe : (poolApproxMGAFeasibleSet c X pool ε).Nonempty) :
    ∃ x θ, IsPoolApproxMGAOptimal c X pool w ε x θ := by
  let period : Fin pool.length → P := fun k ↦ (pool.get k).period
  let cut : Fin pool.length → (n → ℝ) → ℝ := fun k ↦ (pool.get k).eval
  have hSetEq :
      {xθ : (n → ℝ) × (P → ℝ) | c ⬝ᵥ xθ.1 + ∑ p : P, xθ.2 p ≤ ε ∧ xθ.1 ∈ X ∧
          ∀ k : Fin pool.length, cut k xθ.1 ≤ xθ.2 (period k)} =
        poolApproxMGAFeasibleSet c X pool ε := by
    ext ⟨x, θ⟩
    refine and_congr_right' (and_congr_right' ⟨fun h c' hc' ↦ ?_,
      fun h k ↦ h _ (List.get_mem pool k)⟩)
    obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hc'
    exact h k
  obtain ⟨⟨x, θ⟩, hMem, hMin⟩ :=
    Optimization.exists_isMinOn_prod_budget_cut_of_isCompact hCompactX c w ε period cut
      (fun k ↦ continuous_sharedCut_eval (pool.get k)) (hSetEq.symm ▸ hNe)
  refine ⟨x, θ, show (x, θ) ∈ poolApproxMGAFeasibleSet c X pool ε from hSetEq ▸ hMem,
    fun x' θ' hx' ↦ ?_⟩
  have hLe := hMin (hSetEq.symm ▸ (show (x', θ') ∈ poolApproxMGAFeasibleSet c X pool ε from hx'))
  change w ⬝ᵥ x ≤ w ⬝ᵥ x' at hLe
  simpa [mgaObj_apply] using hLe

/-- Bounded convex polyhedral attainment for the pool-initialized approximated MGA master problem.
-/
theorem exists_isPoolApproxMGAOptimal_of_isBounded_isConvexPolyhedron
    (hPolyX : TauCeti.IsConvexPolyhedron X) (hBddX : Bornology.IsBounded X)
    (hNe : (poolApproxMGAFeasibleSet c X pool ε).Nonempty) :
    ∃ x θ, IsPoolApproxMGAOptimal c X pool w ε x θ :=
  exists_isPoolApproxMGAOptimal_of_isCompact
    (Metric.isCompact_of_isClosed_isBounded hPolyX.isClosed hBddX) hNe

/-- Compact mixed-integer attainment for the pool-initialized approximated MGA master problem on
`X ∩ mixedIntPoints I`. -/
theorem exists_isPoolApproxMGAOptimal_mixedInt_of_isCompact
    (hCompactX : IsCompact X) (I : Set n)
    (hNe : (poolApproxMGAFeasibleSet c (X ∩ mixedIntPoints I) pool ε).Nonempty) :
    ∃ x θ, IsPoolApproxMGAOptimal c (X ∩ mixedIntPoints I) pool w ε x θ :=
  exists_isPoolApproxMGAOptimal_of_isCompact (isCompact_inter_mixedIntPoints hCompactX I) hNe

/-- Bounded convex polyhedral mixed-integer attainment for the pool-initialized approximated MGA
master problem on `X ∩ mixedIntPoints I`. -/
theorem exists_isPoolApproxMGAOptimal_mixedInt_of_isBounded_isConvexPolyhedron
    (hPolyX : TauCeti.IsConvexPolyhedron X) (hBddX : Bornology.IsBounded X) (I : Set n)
    (hNe : (poolApproxMGAFeasibleSet c (X ∩ mixedIntPoints I) pool ε).Nonempty) :
    ∃ x θ, IsPoolApproxMGAOptimal c (X ∩ mixedIntPoints I) pool w ε x θ :=
  exists_isPoolApproxMGAOptimal_mixedInt_of_isCompact
    (Metric.isCompact_of_isClosed_isBounded hPolyX.isClosed hBddX) I hNe

end MasterAttainment

section DecomposedAttainment
variable {P n m r : Type*} [Fintype P] [Fintype n] [Fintype m]
  {c : n → ℝ} {d : P → m → ℝ} {A : P → Matrix r n ℝ} {B : P → Matrix r m ℝ}
  {b : P → r → ℝ} {X : Set (n → ℝ)} {Y : P → Set (m → ℝ)}
  {pool : List (SharedCut P n)} {w : n → ℝ} {ε δMGA : ℝ}

private lemma nonempty_poolApproxMGAFeasibleSet_of_decomposed
    (hPool : IsValidCutPool d A B b Y pool)
    (hRec : ∀ x ∈ X, ∀ p : P, (subproblemFeasibleSet A B b Y p x).Nonempty)
    (hNe : (decomposedMGAFeasibleSet c d A B b X Y ε).Nonempty) :
    (poolApproxMGAFeasibleSet c X pool ε).Nonempty := by
  obtain ⟨x₀, hx₀⟩ := hNe
  exact ⟨(x₀, fun p ↦ subproblemCost d A B b Y p x₀),
    isPoolApproxMGAFeasible_of_isDecomposedMGAFeasible hPool (hRec x₀ hx₀.mem_plan) hx₀⟩

/-- Nonemptiness of the decomposed MGA feasible set at `decomposedMGABudget c d A B b Y β xLS`
whenever `(xLS, yLS)` is least-cost optimal with nonnegative total system cost and `0 ≤ β`. -/
theorem nonempty_decomposedMGAFeasibleSet_of_leastCost
    {β : ℝ} {xLS : n → ℝ} {yLS : P → m → ℝ}
    (hLS : IsLeastCostOptimal c d A B b X Y xLS yLS)
    (hβ : 0 ≤ β) (hCost : 0 ≤ leastCostObj c d xLS yLS) :
    (decomposedMGAFeasibleSet c d A B b X Y
      (decomposedMGABudget c d A B b Y β xLS)).Nonempty := by
  refine ⟨xLS, ?_, hLS.isLeastCostFeasible.mem_plan⟩
  rw [decomposedMGABudget_apply, hLS.decomposedMGACost_eq_leastCostObj]
  nlinarith

/-- Compact attainment for the pool-initialized approximated MGA master problem deriving feasibility
from a valid cut pool, operational recourse on `X`, and decomposed MGA feasibility. -/
theorem exists_isPoolApproxMGAOptimal_of_isCompact_of_decomposed
    (hCompactX : IsCompact X)
    (hPool : IsValidCutPool d A B b Y pool)
    (hRec : ∀ x ∈ X, ∀ p : P, (subproblemFeasibleSet A B b Y p x).Nonempty)
    (hNe : (decomposedMGAFeasibleSet c d A B b X Y ε).Nonempty) :
    ∃ x θ, IsPoolApproxMGAOptimal c X pool w ε x θ :=
  exists_isPoolApproxMGAOptimal_of_isCompact hCompactX
    (nonempty_poolApproxMGAFeasibleSet_of_decomposed hPool hRec hNe)

/-- Bounded convex polyhedral attainment for the pool-initialized approximated MGA master problem
deriving feasibility from a valid cut pool, operational recourse on `X`, and decomposed MGA
feasibility. -/
theorem exists_isPoolApproxMGAOptimal_of_isBounded_isConvexPolyhedron_of_decomposed
    (hPolyX : TauCeti.IsConvexPolyhedron X) (hBddX : Bornology.IsBounded X)
    (hPool : IsValidCutPool d A B b Y pool)
    (hRec : ∀ x ∈ X, ∀ p : P, (subproblemFeasibleSet A B b Y p x).Nonempty)
    (hNe : (decomposedMGAFeasibleSet c d A B b X Y ε).Nonempty) :
    ∃ x θ, IsPoolApproxMGAOptimal c X pool w ε x θ :=
  exists_isPoolApproxMGAOptimal_of_isCompact_of_decomposed
    (Metric.isCompact_of_isClosed_isBounded hPolyX.isClosed hBddX) hPool hRec hNe

/-- Unconditional compact pool-initialized MGA lower-bound certificate constructing an optimal
master pair `(xk, θk)` and establishing `poolApproxMGAOptimalValue ≤ decomposedMGAOptimalValue`. -/
theorem exists_isPoolApproxMGAOptimal_and_le_decomposed_of_isCompact
    (hCompactX : IsCompact X)
    (hPool : IsValidCutPool d A B b Y pool)
    (hRec : ∀ x ∈ X, ∀ p : P, (subproblemFeasibleSet A B b Y p x).Nonempty)
    (hNe : (decomposedMGAFeasibleSet c d A B b X Y ε).Nonempty) :
    ∃ xk θk,
      IsPoolApproxMGAOptimal c X pool w ε xk θk ∧
        mgaObj w xk = poolApproxMGAOptimalValue c X pool w ε ∧
        poolApproxMGAOptimalValue c X pool w ε ≤ decomposedMGAOptimalValue c d A B b X Y w ε := by
  obtain ⟨xk, θk, hOpt⟩ :=
    exists_isPoolApproxMGAOptimal_of_isCompact_of_decomposed (w := w) hCompactX hPool hRec hNe
  have hEq := hOpt.mgaObj_eq_poolApproxMGAOptimalValue
  exact ⟨xk, θk, hOpt, hEq, hEq ▸ hOpt.mgaObj_le_decomposedMGAOptimalValue hPool hRec hNe⟩

/-- Unconditional bounded convex polyhedral pool-initialized MGA lower-bound certificate. -/
theorem exists_isPoolApproxMGAOptimal_and_le_decomposed_of_isBounded_isConvexPolyhedron
    (hPolyX : TauCeti.IsConvexPolyhedron X) (hBddX : Bornology.IsBounded X)
    (hPool : IsValidCutPool d A B b Y pool)
    (hRec : ∀ x ∈ X, ∀ p : P, (subproblemFeasibleSet A B b Y p x).Nonempty)
    (hNe : (decomposedMGAFeasibleSet c d A B b X Y ε).Nonempty) :
    ∃ xk θk,
      IsPoolApproxMGAOptimal c X pool w ε xk θk ∧
        mgaObj w xk = poolApproxMGAOptimalValue c X pool w ε ∧
        poolApproxMGAOptimalValue c X pool w ε ≤ decomposedMGAOptimalValue c d A B b X Y w ε :=
  exists_isPoolApproxMGAOptimal_and_le_decomposed_of_isCompact
    (Metric.isCompact_of_isClosed_isBounded hPolyX.isClosed hBddX) hPool hRec hNe

/-- Unconditional compact step-or-stop dichotomy for the pool-initialized approximated MGA cutting-
plane iteration: either the master optimum `(xk, θk)` satisfies the `δMGA` stopping certificate and
objective sandwich, or there exists a valid shared Benders cut strictly violated at `(xk, θk)`. -/
theorem exists_poolApproxMGA_step_or_stop_of_isCompact [Finite r]
    (hε : 0 ≤ ε) (hδ : 0 ≤ δMGA)
    (hCompactX : IsCompact X) (hPolyY : ∀ p : P, TauCeti.IsConvexPolyhedron (Y p))
    (hRec : ∀ x ∈ X, ∀ p : P, (subproblemFeasibleSet A B b Y p x).Nonempty)
    (hBddSub : ∀ x ∈ X, ∀ p : P, BddBelow ((d p ⬝ᵥ ·) '' subproblemFeasibleSet A B b Y p x))
    (hPool : IsValidCutPool d A B b Y pool)
    (hNe : (decomposedMGAFeasibleSet c d A B b X Y ε).Nonempty) :
    ∃ xk θk,
      IsPoolApproxMGAOptimal c X pool w ε xk θk ∧
        ((decomposedMGACost c d A B b Y xk ≤ ε * (1 + δMGA) ∧
            IsDecomposedMGAFeasible c d A B b X Y (ε * (1 + δMGA)) xk ∧
            decomposedMGAOptimalValue c d A B b X Y w (ε * (1 + δMGA)) ≤ mgaObj w xk ∧
            mgaObj w xk ≤ decomposedMGAOptimalValue c d A B b X Y w ε ∧
            ∀ x, IsDecomposedMGAFeasible c d A B b X Y ε x → mgaObj w xk ≤ mgaObj w x) ∨
          (∃ newCut : SharedCut P n,
            IsValidSharedCut d A B b Y newCut ∧
              newCut.point = xk ∧ θk newCut.period < newCut.eval xk)) := by
  obtain ⟨xk, θk, hOpt⟩ :=
    exists_isPoolApproxMGAOptimal_of_isCompact_of_decomposed hCompactX hPool hRec hNe
  refine ⟨xk, θk, hOpt, ?_⟩
  by_cases hStop : decomposedMGACost c d A B b Y xk ≤ ε * (1 + δMGA)
  · left
    obtain ⟨L, hL⟩ := (hCompactX.image (continuous_mgaObj w)).bddBelow
    have hBddEps :
        BddBelow (mgaObj w '' decomposedMGAFeasibleSet c d A B b X Y (ε * (1 + δMGA))) :=
      ⟨L, fun _ ⟨x, hx, hEq⟩ ↦ hEq ▸ hL ⟨x, hx.mem_plan, rfl⟩⟩
    have hSand := mgaObj_sandwich_of_isPoolApproxMGAOptimal hPool hRec hOpt hε hδ hStop hNe hBddEps
    have hCert := approx_certificate_of_isPoolApproxMGAOptimal hPool hRec hOpt hStop
    exact ⟨hStop, hSand.2.1, hSand.2.2.1, hSand.2.2.2, hCert.2⟩
  · right
    have hEpsLe : ε ≤ ε * (1 + δMGA) := by nlinarith
    have hLtCost : ε < decomposedMGACost c d A B b Y xk :=
      lt_of_le_of_lt hEpsLe (lt_of_not_ge hStop)
    have hBudg := hOpt.isPoolApproxMGAFeasible.budget_le
    rw [decomposedMGACost_apply] at hLtCost
    have hSumLt : ∑ p : P, θk p < ∑ p : P, subproblemCost d A B b Y p xk := by linarith
    have hExP : ∃ p₀ : P, θk p₀ < subproblemCost d A B b Y p₀ xk := by
      by_contra hAll
      push Not at hAll
      exact not_lt_of_ge (Finset.sum_le_sum fun p _ ↦ hAll p) hSumLt
    obtain ⟨p₀, hp₀⟩ := hExP
    have hxMem := hOpt.isPoolApproxMGAFeasible.mem_plan
    obtain ⟨newCut, hPer, hPt, hVal⟩ :=
      exists_validSharedCut_of_polyhedron (hPolyY p₀) (hRec xk hxMem p₀) (hBddSub xk hxMem p₀)
    refine ⟨newCut, hVal, hPt, ?_⟩
    rw [hPer, ← hPt, newCut.eval_point, hVal.value_eq, hPt, hPer]
    exact hp₀

/-- Unconditional bounded convex polyhedral step-or-stop dichotomy for the pool-initialized
approximated MGA cutting-plane iteration. -/
theorem exists_poolApproxMGA_step_or_stop_of_isBounded_isConvexPolyhedron [Finite r]
    (hε : 0 ≤ ε) (hδ : 0 ≤ δMGA)
    (hPolyX : TauCeti.IsConvexPolyhedron X) (hBddX : Bornology.IsBounded X)
    (hPolyY : ∀ p : P, TauCeti.IsConvexPolyhedron (Y p))
    (hRec : ∀ x ∈ X, ∀ p : P, (subproblemFeasibleSet A B b Y p x).Nonempty)
    (hBddSub : ∀ x ∈ X, ∀ p : P, BddBelow ((d p ⬝ᵥ ·) '' subproblemFeasibleSet A B b Y p x))
    (hPool : IsValidCutPool d A B b Y pool)
    (hNe : (decomposedMGAFeasibleSet c d A B b X Y ε).Nonempty) :
    ∃ xk θk,
      IsPoolApproxMGAOptimal c X pool w ε xk θk ∧
        ((decomposedMGACost c d A B b Y xk ≤ ε * (1 + δMGA) ∧
            IsDecomposedMGAFeasible c d A B b X Y (ε * (1 + δMGA)) xk ∧
            decomposedMGAOptimalValue c d A B b X Y w (ε * (1 + δMGA)) ≤ mgaObj w xk ∧
            mgaObj w xk ≤ decomposedMGAOptimalValue c d A B b X Y w ε ∧
            ∀ x, IsDecomposedMGAFeasible c d A B b X Y ε x → mgaObj w xk ≤ mgaObj w x) ∨
          (∃ newCut : SharedCut P n,
            IsValidSharedCut d A B b Y newCut ∧
              newCut.point = xk ∧ θk newCut.period < newCut.eval xk)) :=
  exists_poolApproxMGA_step_or_stop_of_isCompact hε hδ
    (Metric.isCompact_of_isClosed_isBounded hPolyX.isClosed hBddX)
    hPolyY hRec hBddSub hPool hNe

private theorem cuttingPlane_finite_termination {X γ : Type*} {C : Set γ} (hC : C.Finite)
    (eval : γ → X → ℝ) (x : ℕ → X) (θ : ℕ → ℝ) (c : ℕ → γ) (done : ℕ → Prop)
    (hCut : ∀ s t, s < t → ¬ done s → eval (c s) (x t) ≤ θ t)
    (hStep : ∀ t, ¬ done t → c t ∈ C ∧ θ t < eval (c t) (x t)) :
    let nonterm : Set ℕ := {t | ¬ done t}
    Set.InjOn c nonterm ∧ nonterm.Finite ∧ nonterm.ncard ≤ C.ncard ∧
      ∃ T ≤ C.ncard, done T := by
  intro nonterm
  have hInj : Set.InjOn c nonterm := by
    intro s hs t ht hEq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hst | hts
    · have h1 := hCut s t hst hs
      have h2 := (hStep t ht).2
      rw [hEq] at h1
      linarith
    · have h1 := hCut t s hts ht
      have h2 := (hStep s hs).2
      rw [← hEq] at h1
      linarith
  have hMaps : Set.MapsTo c nonterm C := fun t ht ↦ (hStep t ht).1
  have hFin : nonterm.Finite := (hC.subset hMaps.image_subset).of_finite_image hInj
  have hCard : nonterm.ncard ≤ C.ncard := by
    have : Finite C := hC
    let g : nonterm → C := fun t ↦ ⟨c t.1, hMaps t.2⟩
    have hgInj : Function.Injective g :=
      fun s t h ↦ Subtype.ext (hInj s.2 t.2 (congrArg Subtype.val h))
    rw [Set.ncard_def, Set.ncard_def]
    exact Nat.card_le_card_of_injective g hgInj
  refine ⟨hInj, hFin, hCard, ?_⟩
  by_contra hNo
  push Not at hNo
  have : Finite nonterm := hFin
  let f : Fin (C.ncard + 1) → nonterm :=
    fun i ↦ ⟨i.1, hNo i.1 (Nat.lt_succ_iff.mp i.2)⟩
  have hfInj : Function.Injective f := fun i j h ↦ Fin.ext (congrArg Subtype.val h)
  have hLe : C.ncard + 1 ≤ nonterm.ncard := by
    simpa only [Nat.card_fin, Nat.card_coe_set_eq] using Nat.card_le_card_of_injective f hfInj
  omega

private theorem exists_poolApproxMGA_termination_aux
    (hCompactX : IsCompact X) (hEpsLe : ε ≤ ε * (1 + δMGA))
    (hRec : ∀ x ∈ X, ∀ p : P, (subproblemFeasibleSet A B b Y p x).Nonempty)
    (hNe : (decomposedMGAFeasibleSet c d A B b X Y ε).Nonempty)
    {initPool : List (SharedCut P n)} (hInit : IsValidCutPool d A B b Y initPool)
    {C : Set (SharedCut P n)} (hC : C.Finite)
    (hCValid : ∀ cut ∈ C, IsValidSharedCut d A B b Y cut)
    (hCCover : ∀ x ∈ X, ∀ p : P,
      ∃ cut ∈ C, cut.period = p ∧ cut.eval x = subproblemCost d A B b Y p x) :
    ∃ (extraCuts : List (SharedCut P n)) (xSol : n → ℝ) (θSol : P → ℝ),
      extraCuts.length ≤ C.ncard ∧
      (∀ cut ∈ extraCuts, cut ∈ C) ∧
      IsValidCutPool d A B b Y (initPool ++ extraCuts) ∧
      IsPoolApproxMGAOptimal c X (initPool ++ extraCuts) w ε xSol θSol ∧
      decomposedMGACost c d A B b Y xSol ≤ ε * (1 + δMGA) ∧
      IsDecomposedMGAFeasible c d A B b X Y (ε * (1 + δMGA)) xSol ∧
      (∀ x', IsDecomposedMGAFeasible c d A B b X Y ε x' → mgaObj w xSol ≤ mgaObj w x') := by
  classical
  by_cases hP : Nonempty P
  · obtain ⟨p₀⟩ := hP
    let dCut : SharedCut P n := ⟨p₀, 0, 0, 0⟩
    let State := { l : List (SharedCut P n) // ∀ cut ∈ l, cut ∈ C }
    let validOf : State → Prop := fun s ↦ IsValidCutPool d A B b Y (initPool ++ s.1)
    have hValidOf (s : State) : validOf s :=
      isValidCutPool_append.mpr ⟨hInit, fun cut hc ↦ hCValid cut (s.2 cut hc)⟩
    let optEx (s : State) :=
      exists_isPoolApproxMGAOptimal_of_isCompact_of_decomposed (w := w) hCompactX (hValidOf s) hRec
        hNe
    let xOf (s : State) : n → ℝ := Classical.choose (optEx s)
    let θOf (s : State) : P → ℝ := Classical.choose (Classical.choose_spec (optEx s))
    have hOptOf (s : State) : IsPoolApproxMGAOptimal c X (initPool ++ s.1) w ε (xOf s) (θOf s) :=
      Classical.choose_spec (Classical.choose_spec (optEx s))
    let isDone (s : State) : Prop := decomposedMGACost c d A B b Y (xOf s) ≤ ε * (1 + δMGA)
    have hViol (s : State) (hs : ¬ isDone s) :
        ∃ cut ∈ C, θOf s cut.period < cut.eval (xOf s) := by
      have hLtCost : ε < decomposedMGACost c d A B b Y (xOf s) :=
        lt_of_le_of_lt hEpsLe (lt_of_not_ge hs)
      have hBudg := (hOptOf s).isPoolApproxMGAFeasible.budget_le
      rw [decomposedMGACost_apply] at hLtCost
      have hSumLt : ∑ p : P, θOf s p < ∑ p : P, subproblemCost d A B b Y p (xOf s) := by linarith
      have hExP : ∃ p : P, θOf s p < subproblemCost d A B b Y p (xOf s) := by
        by_contra hAll
        push Not at hAll
        exact not_lt_of_ge (Finset.sum_le_sum fun p _ ↦ hAll p) hSumLt
      obtain ⟨p, hp⟩ := hExP
      obtain ⟨cut, hcutC, hPer, hEq⟩ :=
        hCCover (xOf s) (hOptOf s).isPoolApproxMGAFeasible.mem_plan p
      exact ⟨cut, hcutC, by rwa [hPer, hEq]⟩
    let cutOf (s : State) : SharedCut P n :=
      if h : isDone s then dCut else Classical.choose (hViol s h)
    let seq : ℕ → State := Nat.rec
      ⟨[], fun _ h ↦ False.elim (List.not_mem_nil h)⟩
      fun _ s ↦ if h : isDone s then s else
        ⟨s.1 ++ [cutOf s], fun cut hc ↦ by
          rcases List.mem_append.mp hc with h1 | h2
          · exact s.2 cut h1
          · rw [List.mem_singleton.mp h2]
            simpa [cutOf, h] using (Classical.choose_spec (hViol s h)).1⟩
    have hLen : ∀ t : ℕ, (seq t).1.length ≤ t := fun t ↦ by
      induction t with
      | zero => simp [seq]
      | succ k ih =>
        dsimp only [seq]
        split_ifs
        · exact ih.trans (Nat.le_succ k)
        · simp only [List.length_append, List.length_singleton]; exact Nat.succ_le_succ ih
    have hMono : ∀ s t : ℕ, s ≤ t → (seq s).1 ⊆ (seq t).1 := fun s t hst ↦ by
      induction hst with
      | refl => exact List.Subset.refl _
      | @step k _ ih =>
        intro cut hcut
        dsimp only [seq]
        split_ifs
        · exact ih hcut
        · exact List.mem_append_left _ (ih hcut)
    have hTerm := cuttingPlane_finite_termination hC
      (fun cut (xθ : (n → ℝ) × (P → ℝ)) ↦ cut.eval xθ.1 - xθ.2 cut.period)
      (fun t ↦ (xOf (seq t), θOf (seq t))) (fun _ ↦ 0)
      (fun t ↦ cutOf (seq t)) (fun t ↦ isDone (seq t))
      (fun s t hst hs ↦ by
        have hMemSucc : cutOf (seq s) ∈ (seq (s + 1)).1 := by
          dsimp only [seq]
          split_ifs with h
          · exact False.elim (hs h)
          · exact List.mem_append_right _ (List.mem_singleton_self _)
        have hMemT : cutOf (seq s) ∈ initPool ++ (seq t).1 :=
          List.mem_append_right _ (hMono (s + 1) t hst hMemSucc)
        exact sub_nonpos.mpr ((hOptOf (seq t)).isPoolApproxMGAFeasible.eval_le hMemT))
      (fun t ht ↦ by
        have hSpec := Classical.choose_spec (hViol (seq t) ht)
        refine ⟨?_, ?_⟩
        · simpa [cutOf, ht] using hSpec.1
        · simpa [cutOf, ht, sub_pos] using hSpec.2)
    obtain ⟨T, hTLe, hTDone⟩ := hTerm.2.2.2
    have hCert := approx_certificate_of_isPoolApproxMGAOptimal (hValidOf (seq T)) hRec
      (hOptOf (seq T)) hTDone
    exact ⟨(seq T).1, xOf (seq T), θOf (seq T), (hLen T).trans hTLe, (seq T).2,
      hValidOf (seq T), hOptOf (seq T), hTDone, hCert.1, hCert.2⟩
  · let _ : IsEmpty P := not_nonempty_iff.mp hP
    obtain ⟨xSol, θSol, hOpt⟩ :=
      exists_isPoolApproxMGAOptimal_of_isCompact_of_decomposed (w := w) hCompactX hInit hRec hNe
    have hBudg : decomposedMGACost c d A B b Y xSol ≤ ε * (1 + δMGA) := by
      have hB := hOpt.isPoolApproxMGAFeasible.budget_le
      rw [decomposedMGACost_apply, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
      rw [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hB
      exact hB.trans hEpsLe
    have hCert := approx_certificate_of_isPoolApproxMGAOptimal hInit hRec hOpt hBudg
    refine ⟨[], xSol, θSol, Nat.zero_le _, fun _ h ↦ False.elim (List.not_mem_nil h),
      by simpa using hInit, by simpa using hOpt, hBudg, hCert.1, hCert.2⟩

/-- Finite-pool cutting-plane termination over a compact planning domain `X`: starting from any
valid initial cut pool `initPool`, appending at most `C.ncard` violated cuts from a finite valid
covering candidate pool `C` terminates at an approximate MGA master optimum `(xSol, θSol)`
satisfying the `δMGA` stopping criterion and feasibility/optimality certificates. -/
theorem exists_poolApproxMGA_termination_of_isCompact_finite_pool
    (hCompactX : IsCompact X) (hε : 0 ≤ ε) (hδ : 0 ≤ δMGA)
    (hRec : ∀ x ∈ X, ∀ p : P, (subproblemFeasibleSet A B b Y p x).Nonempty)
    (hNe : (decomposedMGAFeasibleSet c d A B b X Y ε).Nonempty)
    {initPool : List (SharedCut P n)} (hInit : IsValidCutPool d A B b Y initPool)
    {C : Set (SharedCut P n)} (hC : C.Finite)
    (hCValid : ∀ cut ∈ C, IsValidSharedCut d A B b Y cut)
    (hCCover : ∀ x ∈ X, ∀ p : P,
      ∃ cut ∈ C, cut.period = p ∧ cut.eval x = subproblemCost d A B b Y p x) :
    ∃ (extraCuts : List (SharedCut P n)) (xSol : n → ℝ) (θSol : P → ℝ),
      extraCuts.length ≤ C.ncard ∧
      (∀ cut ∈ extraCuts, cut ∈ C) ∧
      IsValidCutPool d A B b Y (initPool ++ extraCuts) ∧
      IsPoolApproxMGAOptimal c X (initPool ++ extraCuts) w ε xSol θSol ∧
      decomposedMGACost c d A B b Y xSol ≤ ε * (1 + δMGA) ∧
      IsDecomposedMGAFeasible c d A B b X Y (ε * (1 + δMGA)) xSol ∧
      (∀ x', IsDecomposedMGAFeasible c d A B b X Y ε x' → mgaObj w xSol ≤ mgaObj w x') :=
  exists_poolApproxMGA_termination_aux hCompactX (by nlinarith) hRec hNe hInit hC hCValid hCCover

/-- Finite-pool cutting-plane termination over a bounded convex polyhedral planning domain `X`. -/
theorem exists_poolApproxMGA_termination_of_isBounded_isConvexPolyhedron_finite_pool
    (hPolyX : TauCeti.IsConvexPolyhedron X) (hBddX : Bornology.IsBounded X)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δMGA)
    (hRec : ∀ x ∈ X, ∀ p : P, (subproblemFeasibleSet A B b Y p x).Nonempty)
    (hNe : (decomposedMGAFeasibleSet c d A B b X Y ε).Nonempty)
    {initPool : List (SharedCut P n)} (hInit : IsValidCutPool d A B b Y initPool)
    {C : Set (SharedCut P n)} (hC : C.Finite)
    (hCValid : ∀ cut ∈ C, IsValidSharedCut d A B b Y cut)
    (hCCover : ∀ x ∈ X, ∀ p : P,
      ∃ cut ∈ C, cut.period = p ∧ cut.eval x = subproblemCost d A B b Y p x) :
    ∃ (extraCuts : List (SharedCut P n)) (xSol : n → ℝ) (θSol : P → ℝ),
      extraCuts.length ≤ C.ncard ∧
      (∀ cut ∈ extraCuts, cut ∈ C) ∧
      IsValidCutPool d A B b Y (initPool ++ extraCuts) ∧
      IsPoolApproxMGAOptimal c X (initPool ++ extraCuts) w ε xSol θSol ∧
      decomposedMGACost c d A B b Y xSol ≤ ε * (1 + δMGA) ∧
      IsDecomposedMGAFeasible c d A B b X Y (ε * (1 + δMGA)) xSol ∧
      (∀ x', IsDecomposedMGAFeasible c d A B b X Y ε x' → mgaObj w xSol ≤ mgaObj w x') :=
  exists_poolApproxMGA_termination_of_isCompact_finite_pool
    (Metric.isCompact_of_isClosed_isBounded hPolyX.isClosed hBddX)
    hε hδ hRec hNe hInit hC hCValid hCCover

/-- Exact (`δMGA = 0`) finite-pool cutting-plane termination over a compact planning domain `X`,
producing an exact decomposed MGA optimal planning vector `xSol`. -/
theorem exists_poolApproxMGA_exact_termination_of_isCompact_finite_pool
    (hCompactX : IsCompact X)
    (hRec : ∀ x ∈ X, ∀ p : P, (subproblemFeasibleSet A B b Y p x).Nonempty)
    (hNe : (decomposedMGAFeasibleSet c d A B b X Y ε).Nonempty)
    {initPool : List (SharedCut P n)} (hInit : IsValidCutPool d A B b Y initPool)
    {C : Set (SharedCut P n)} (hC : C.Finite)
    (hCValid : ∀ cut ∈ C, IsValidSharedCut d A B b Y cut)
    (hCCover : ∀ x ∈ X, ∀ p : P,
      ∃ cut ∈ C, cut.period = p ∧ cut.eval x = subproblemCost d A B b Y p x) :
    ∃ (extraCuts : List (SharedCut P n)) (xSol : n → ℝ) (θSol : P → ℝ),
      extraCuts.length ≤ C.ncard ∧
      (∀ cut ∈ extraCuts, cut ∈ C) ∧
      IsValidCutPool d A B b Y (initPool ++ extraCuts) ∧
      IsPoolApproxMGAOptimal c X (initPool ++ extraCuts) w ε xSol θSol ∧
      IsDecomposedMGAOptimal c d A B b X Y w ε xSol := by
  obtain ⟨extraCuts, xSol, θSol, hLen, hMem, hValid, hOpt, hBudg, _, _⟩ :=
    exists_poolApproxMGA_termination_aux (δMGA := 0) hCompactX (by linarith) hRec hNe hInit hC
      hCValid hCCover
  have hBudg0 : decomposedMGACost c d A B b Y xSol ≤ ε := by linarith
  exact ⟨extraCuts, xSol, θSol, hLen, hMem, hValid, hOpt,
    isDecomposedMGAOptimal_of_isPoolApproxMGAOptimal hValid hRec hOpt hBudg0⟩

/-- Exact (`δMGA = 0`) finite-pool cutting-plane termination over a bounded convex polyhedral
planning domain `X`. -/
theorem exists_poolApproxMGA_exact_termination_of_isBounded_isConvexPolyhedron_finite_pool
    (hPolyX : TauCeti.IsConvexPolyhedron X) (hBddX : Bornology.IsBounded X)
    (hRec : ∀ x ∈ X, ∀ p : P, (subproblemFeasibleSet A B b Y p x).Nonempty)
    (hNe : (decomposedMGAFeasibleSet c d A B b X Y ε).Nonempty)
    {initPool : List (SharedCut P n)} (hInit : IsValidCutPool d A B b Y initPool)
    {C : Set (SharedCut P n)} (hC : C.Finite)
    (hCValid : ∀ cut ∈ C, IsValidSharedCut d A B b Y cut)
    (hCCover : ∀ x ∈ X, ∀ p : P,
      ∃ cut ∈ C, cut.period = p ∧ cut.eval x = subproblemCost d A B b Y p x) :
    ∃ (extraCuts : List (SharedCut P n)) (xSol : n → ℝ) (θSol : P → ℝ),
      extraCuts.length ≤ C.ncard ∧
      (∀ cut ∈ extraCuts, cut ∈ C) ∧
      IsValidCutPool d A B b Y (initPool ++ extraCuts) ∧
      IsPoolApproxMGAOptimal c X (initPool ++ extraCuts) w ε xSol θSol ∧
      IsDecomposedMGAOptimal c d A B b X Y w ε xSol :=
  exists_poolApproxMGA_exact_termination_of_isCompact_finite_pool
    (Metric.isCompact_of_isClosed_isBounded hPolyX.isClosed hBddX)
    hRec hNe hInit hC hCValid hCCover

end DecomposedAttainment

end PoolApproxMGAAttainment

/-! ### 3. Three cut-sharing strategies across MGA iterates -/

section CutSharingStrategies

/-- The three cut-sharing strategies for initializing each MGA master problem from previously
generated least-cost and MGA Benders cuts. -/
inductive CutSharingStrategy : Type
  /-- Strategy 1: retain cuts from the least-cost solution only between MGA iterations. -/
  | leastCostOnly : CutSharingStrategy
  /-- Strategy 2: retain all cuts from the least-cost solution and all prior MGA iterations. -/
  | allCuts : CutSharingStrategy
  /-- Strategy 3: retain at most the first `maxCuts` cuts from least-cost and early MGA runs. -/
  | firstNCuts (maxCuts : ℕ) : CutSharingStrategy
  deriving DecidableEq, Repr

variable {P n : Type*}

/-- Cut-sharing Strategy 1: retain only the cuts `lsCuts` generated during the least-cost solve. -/
def leastCostOnlyPool (lsCuts : List (SharedCut P n)) : List (SharedCut P n) := lsCuts

lemma leastCostOnlyPool_def (lsCuts : List (SharedCut P n)) :
    leastCostOnlyPool lsCuts = lsCuts := rfl
@[simp, grind =] lemma leastCostOnlyPool_apply (lsCuts : List (SharedCut P n)) :
    leastCostOnlyPool lsCuts = lsCuts := rfl

/-- Cut-sharing Strategy 2 at MGA iterate `s : ℕ`: retain `lsCuts` together with all cuts generated
in the first `s` MGA iterates `(mgaHistory.take s).flatten`. -/
def allCutsPool (lsCuts : List (SharedCut P n)) (mgaHistory : List (List (SharedCut P n)))
    (s : ℕ) : List (SharedCut P n) :=
  lsCuts ++ (mgaHistory.take s).flatten

lemma allCutsPool_def (lsCuts : List (SharedCut P n)) (mgaHistory : List (List (SharedCut P n)))
    (s : ℕ) : allCutsPool lsCuts mgaHistory s = lsCuts ++ (mgaHistory.take s).flatten := rfl
@[simp, grind =] lemma allCutsPool_apply (lsCuts : List (SharedCut P n))
    (mgaHistory : List (List (SharedCut P n))) (s : ℕ) :
    allCutsPool lsCuts mgaHistory s = lsCuts ++ (mgaHistory.take s).flatten := rfl

/-- At the initial MGA iterate `s = 0`, `allCutsPool` coincides with `lsCuts`. -/
theorem allCutsPool_zero (lsCuts : List (SharedCut P n))
    (mgaHistory : List (List (SharedCut P n))) :
    allCutsPool lsCuts mgaHistory 0 = lsCuts := by simp

/-- Cut-sharing Strategy 3 at MGA iterate `s : ℕ`: retain the first `maxCuts` cuts from
`allCutsPool lsCuts mgaHistory s`. -/
def firstNCutsPool (maxCuts : ℕ) (lsCuts : List (SharedCut P n))
    (mgaHistory : List (List (SharedCut P n))) (s : ℕ) : List (SharedCut P n) :=
  (allCutsPool lsCuts mgaHistory s).take maxCuts

lemma firstNCutsPool_def (maxCuts : ℕ) (lsCuts : List (SharedCut P n))
    (mgaHistory : List (List (SharedCut P n))) (s : ℕ) :
    firstNCutsPool maxCuts lsCuts mgaHistory s =
      (allCutsPool lsCuts mgaHistory s).take maxCuts := rfl
@[simp, grind =] lemma firstNCutsPool_apply (maxCuts : ℕ) (lsCuts : List (SharedCut P n))
    (mgaHistory : List (List (SharedCut P n))) (s : ℕ) :
    firstNCutsPool maxCuts lsCuts mgaHistory s =
      (lsCuts ++ (mgaHistory.take s).flatten).take maxCuts := rfl

/-- Initial shared cut pool dispatched to MGA iterate `s : ℕ` under cut-sharing strategy `strat`,
given least-cost cuts `lsCuts` and per-MGA-iterate cut history `mgaHistory`. -/
def sharedCutPool (strat : CutSharingStrategy) (lsCuts : List (SharedCut P n))
    (mgaHistory : List (List (SharedCut P n))) (s : ℕ) : List (SharedCut P n) :=
  match strat with
  | .leastCostOnly => leastCostOnlyPool lsCuts
  | .allCuts => allCutsPool lsCuts mgaHistory s
  | .firstNCuts maxCuts => firstNCutsPool maxCuts lsCuts mgaHistory s

lemma sharedCutPool_def (strat : CutSharingStrategy) (lsCuts : List (SharedCut P n))
    (mgaHistory : List (List (SharedCut P n))) (s : ℕ) :
    sharedCutPool strat lsCuts mgaHistory s =
      match strat with
      | .leastCostOnly => leastCostOnlyPool lsCuts
      | .allCuts => allCutsPool lsCuts mgaHistory s
      | .firstNCuts maxCuts => firstNCutsPool maxCuts lsCuts mgaHistory s := rfl
@[simp, grind =] lemma sharedCutPool_leastCostOnly (lsCuts : List (SharedCut P n))
    (mgaHistory : List (List (SharedCut P n))) (s : ℕ) :
    sharedCutPool .leastCostOnly lsCuts mgaHistory s = leastCostOnlyPool lsCuts := rfl
@[simp, grind =] lemma sharedCutPool_allCuts (lsCuts : List (SharedCut P n))
    (mgaHistory : List (List (SharedCut P n))) (s : ℕ) :
    sharedCutPool .allCuts lsCuts mgaHistory s = allCutsPool lsCuts mgaHistory s := rfl
@[simp, grind =] lemma sharedCutPool_firstNCuts (maxCuts : ℕ) (lsCuts : List (SharedCut P n))
    (mgaHistory : List (List (SharedCut P n))) (s : ℕ) :
    sharedCutPool (.firstNCuts maxCuts) lsCuts mgaHistory s =
      firstNCutsPool maxCuts lsCuts mgaHistory s := rfl

/-- Inclusion of Strategy 1 in Strategy 2: `leastCostOnlyPool` is a subset of `allCutsPool`. -/
theorem leastCostOnlyPool_subset_allCutsPool (lsCuts : List (SharedCut P n))
    (mgaHistory : List (List (SharedCut P n))) (s : ℕ) :
    leastCostOnlyPool lsCuts ⊆ allCutsPool lsCuts mgaHistory s := by
  intro cut hMem; rw [allCutsPool_apply]; exact List.mem_append_left _ hMem

/-- Inclusion of Strategy 3 in Strategy 2: `firstNCutsPool` is a subset of `allCutsPool`. -/
theorem firstNCutsPool_subset_allCutsPool (maxCuts : ℕ) (lsCuts : List (SharedCut P n))
    (mgaHistory : List (List (SharedCut P n))) (s : ℕ) :
    firstNCutsPool maxCuts lsCuts mgaHistory s ⊆ allCutsPool lsCuts mgaHistory s := by
  rw [firstNCutsPool_def]; exact List.take_subset maxCuts (allCutsPool lsCuts mgaHistory s)

/-- Whenever `lsCuts.length ≤ maxCuts`, Strategy 1 is contained in Strategy 3. -/
theorem leastCostOnlyPool_subset_firstNCutsPool {maxCuts : ℕ} {lsCuts : List (SharedCut P n)}
    (mgaHistory : List (List (SharedCut P n))) (s : ℕ) (hLen : lsCuts.length ≤ maxCuts) :
    leastCostOnlyPool lsCuts ⊆ firstNCutsPool maxCuts lsCuts mgaHistory s := by
  intro cut hMem
  rw [leastCostOnlyPool_apply] at hMem
  rw [firstNCutsPool_apply, List.take_append, List.take_of_length_le hLen]
  exact List.mem_append_left _ hMem

/-- Every cut-sharing strategy produces a sub-pool of Strategy 2 (`allCutsPool`). -/
theorem sharedCutPool_subset_allCuts (strat : CutSharingStrategy) (lsCuts : List (SharedCut P n))
    (mgaHistory : List (List (SharedCut P n))) (s : ℕ) :
    sharedCutPool strat lsCuts mgaHistory s ⊆ sharedCutPool .allCuts lsCuts mgaHistory s := by
  cases strat with
  | leastCostOnly => exact leastCostOnlyPool_subset_allCutsPool lsCuts mgaHistory s
  | allCuts => exact List.Subset.refl _
  | firstNCuts maxCuts => exact firstNCutsPool_subset_allCutsPool maxCuts lsCuts mgaHistory s

/-- Step monotonicity of `allCutsPool`: later MGA iterates `s₂ ≥ s₁` inherit all cuts available to
earlier MGA iterates. -/
theorem allCutsPool_mono_step {s₁ s₂ : ℕ} (lsCuts : List (SharedCut P n))
    (mgaHistory : List (List (SharedCut P n))) (hStep : s₁ ≤ s₂) :
    allCutsPool lsCuts mgaHistory s₁ ⊆ allCutsPool lsCuts mgaHistory s₂ := by
  intro cut hMem
  rw [allCutsPool_apply, List.mem_append] at hMem ⊢
  rcases hMem with hLS | hFlat
  · exact Or.inl hLS
  · right
    rw [List.mem_flatten] at hFlat ⊢
    obtain ⟨l, hl, hcut⟩ := hFlat
    have hTakeEq : mgaHistory.take s₁ = (mgaHistory.take s₂).take s₁ := by
      rw [List.take_take, Nat.min_eq_left hStep]
    rw [hTakeEq] at hl
    exact ⟨l, List.take_subset s₁ (mgaHistory.take s₂) hl, hcut⟩

/-- When total accumulated cuts do not exceed `maxCuts`, `firstNCutsPool` coincides with
`allCutsPool`. -/
theorem firstNCutsPool_eq_allCutsPool_of_length_le {maxCuts : ℕ}
    {lsCuts : List (SharedCut P n)} {mgaHistory : List (List (SharedCut P n))} {s : ℕ}
    (hLen : (allCutsPool lsCuts mgaHistory s).length ≤ maxCuts) :
    firstNCutsPool maxCuts lsCuts mgaHistory s = allCutsPool lsCuts mgaHistory s := by
  rw [firstNCutsPool_def]; exact List.take_of_length_le hLen

/-- Master problem row-count cap under Strategy 3: `firstNCutsPool` contains at most `maxCuts`
shared cuts regardless of the MGA iteration index `s`. -/
theorem length_firstNCutsPool_le (maxCuts : ℕ) (lsCuts : List (SharedCut P n))
    (mgaHistory : List (List (SharedCut P n))) (s : ℕ) :
    (firstNCutsPool maxCuts lsCuts mgaHistory s).length ≤ maxCuts := by
  rw [firstNCutsPool_def]; exact List.length_take_le maxCuts _

/-- Cumulative row count under Strategy 2: `allCutsPool` has length equal to `lsCuts.length` plus
the sum of newly generated cut counts across the first `s` MGA iterates. -/
theorem length_allCutsPool (lsCuts : List (SharedCut P n))
    (mgaHistory : List (List (SharedCut P n))) (s : ℕ) :
    (allCutsPool lsCuts mgaHistory s).length =
      lsCuts.length + ((mgaHistory.take s).map List.length).sum := by
  rw [allCutsPool_apply, List.length_append, List.length_flatten]

end CutSharingStrategies

section CutSharingValidity
variable {P n m r : Type*} [Fintype n] [Fintype m]
  {d : P → m → ℝ} {A : P → Matrix r n ℝ} {B : P → Matrix r m ℝ}
  {b : P → r → ℝ} {Y : P → Set (m → ℝ)}
  {lsCuts : List (SharedCut P n)} {mgaHistory : List (List (SharedCut P n))}

/-- Validity preservation for Strategy 2 (`allCutsPool`) when `lsCuts` and every batch in
`mgaHistory` are valid cut pools. -/
theorem isValidCutPool_allCutsPool (hLS : IsValidCutPool d A B b Y lsCuts)
    (hHist : ∀ l ∈ mgaHistory, IsValidCutPool d A B b Y l) (s : ℕ) :
    IsValidCutPool d A B b Y (allCutsPool lsCuts mgaHistory s) := by
  rw [allCutsPool_apply, isValidCutPool_append, isValidCutPool_flatten]
  exact ⟨hLS, fun l hl ↦ hHist l (List.take_subset s mgaHistory hl)⟩

/-- Validity preservation for Strategy 3 (`firstNCutsPool`) when `lsCuts` and every batch in
`mgaHistory` are valid cut pools. -/
theorem isValidCutPool_firstNCutsPool (hLS : IsValidCutPool d A B b Y lsCuts)
    (hHist : ∀ l ∈ mgaHistory, IsValidCutPool d A B b Y l) (maxCuts s : ℕ) :
    IsValidCutPool d A B b Y (firstNCutsPool maxCuts lsCuts mgaHistory s) :=
  (isValidCutPool_allCutsPool hLS hHist s).subset
    (firstNCutsPool_subset_allCutsPool maxCuts lsCuts mgaHistory s)

/-- Validity preservation for every `CutSharingStrategy`: if `lsCuts` and all MGA cut batches in
`mgaHistory` are valid, then `sharedCutPool strat lsCuts mgaHistory s` is a valid cut pool. -/
theorem isValidCutPool_sharedCutPool (strat : CutSharingStrategy)
    (hLS : IsValidCutPool d A B b Y lsCuts)
    (hHist : ∀ l ∈ mgaHistory, IsValidCutPool d A B b Y l) (s : ℕ) :
    IsValidCutPool d A B b Y (sharedCutPool strat lsCuts mgaHistory s) :=
  (isValidCutPool_allCutsPool hLS hHist s).subset
    (sharedCutPool_subset_allCuts strat lsCuts mgaHistory s)

end CutSharingValidity

section CutSharingLowerBounds
variable {P n m r : Type*} [Fintype P] [Fintype n] [Fintype m]
  {c : n → ℝ} {d : P → m → ℝ} {A : P → Matrix r n ℝ} {B : P → Matrix r m ℝ}
  {b : P → r → ℝ} {X : Set (n → ℝ)} {Y : P → Set (m → ℝ)}
  {lsCuts : List (SharedCut P n)} {mgaHistory : List (List (SharedCut P n))}
  {w : n → ℝ} {ε : ℝ} {s maxCuts : ℕ}

/-- Warm-starting with least-cost cuts tightens or preserves the initial MGA master lower bound
relative to cold-starting with no cuts `[]`. -/
theorem poolApproxMGAOptimalValue_nil_le_leastCostOnly
    (hNe : (poolApproxMGAFeasibleSet c X (leastCostOnlyPool lsCuts) ε).Nonempty)
    (hBdd : BddBelow ((fun xθ ↦ mgaObj w xθ.1) ''
      poolApproxMGAFeasibleSet c X ([] : List (SharedCut P n)) ε)) :
    poolApproxMGAOptimalValue c X ([] : List (SharedCut P n)) w ε ≤
      poolApproxMGAOptimalValue c X (leastCostOnlyPool lsCuts) w ε :=
  poolApproxMGAOptimalValue_mono (List.nil_subset _) hNe hBdd

/-- Retaining all least-cost and prior MGA cuts (`allCutsPool`) yields an initial master lower
bound at least as tight as retaining least-cost cuts alone (`leastCostOnlyPool`). -/
theorem poolApproxMGAOptimalValue_leastCostOnly_le_allCuts
    (hNe : (poolApproxMGAFeasibleSet c X (allCutsPool lsCuts mgaHistory s) ε).Nonempty)
    (hBdd : BddBelow ((fun xθ ↦ mgaObj w xθ.1) ''
      poolApproxMGAFeasibleSet c X (leastCostOnlyPool lsCuts) ε)) :
    poolApproxMGAOptimalValue c X (leastCostOnlyPool lsCuts) w ε ≤
      poolApproxMGAOptimalValue c X (allCutsPool lsCuts mgaHistory s) w ε :=
  poolApproxMGAOptimalValue_mono (leastCostOnlyPool_subset_allCutsPool lsCuts mgaHistory s)
    hNe hBdd

/-- Retaining all cuts (`allCutsPool`) yields an initial master lower bound at least as tight as
capping at the first `maxCuts` cuts (`firstNCutsPool`). -/
theorem poolApproxMGAOptimalValue_firstNCuts_le_allCuts
    (hNe : (poolApproxMGAFeasibleSet c X (allCutsPool lsCuts mgaHistory s) ε).Nonempty)
    (hBdd : BddBelow ((fun xθ ↦ mgaObj w xθ.1) ''
      poolApproxMGAFeasibleSet c X (firstNCutsPool maxCuts lsCuts mgaHistory s) ε)) :
    poolApproxMGAOptimalValue c X (firstNCutsPool maxCuts lsCuts mgaHistory s) w ε ≤
      poolApproxMGAOptimalValue c X (allCutsPool lsCuts mgaHistory s) w ε :=
  poolApproxMGAOptimalValue_mono
    (firstNCutsPool_subset_allCutsPool maxCuts lsCuts mgaHistory s) hNe hBdd

/-- When `lsCuts.length ≤ maxCuts`, retaining the first `maxCuts` cuts (`firstNCutsPool`) yields an
initial master lower bound at least as tight as retaining least-cost cuts alone. -/
theorem poolApproxMGAOptimalValue_leastCostOnly_le_firstNCuts (hLen : lsCuts.length ≤ maxCuts)
    (hNe : (poolApproxMGAFeasibleSet c X (firstNCutsPool maxCuts lsCuts mgaHistory s) ε).Nonempty)
    (hBdd : BddBelow ((fun xθ ↦ mgaObj w xθ.1) ''
      poolApproxMGAFeasibleSet c X (leastCostOnlyPool lsCuts) ε)) :
    poolApproxMGAOptimalValue c X (leastCostOnlyPool lsCuts) w ε ≤
      poolApproxMGAOptimalValue c X (firstNCutsPool maxCuts lsCuts mgaHistory s) w ε :=
  poolApproxMGAOptimalValue_mono
    (leastCostOnlyPool_subset_firstNCutsPool mgaHistory s hLen) hNe hBdd

/-- Full lower-bound hierarchy across all three cut-sharing strategies: whenever `lsCuts` and
`mgaHistory` contain valid cuts, operational recourse holds on `X`, the decomposed MGA problem is
feasible, `mgaObj w` is bounded below on the cold-start master set, and `lsCuts.length ≤ maxCuts`,
the initial master lower bounds satisfy
`[] ≤ leastCostOnlyPool ≤ firstNCutsPool ≤ allCutsPool ≤ decomposedMGAOptimalValue`. -/
theorem poolApproxMGAOptimalValue_strategy_chain
    (hLS : IsValidCutPool d A B b Y lsCuts)
    (hHist : ∀ l ∈ mgaHistory, IsValidCutPool d A B b Y l)
    (hRec : ∀ x' ∈ X, ∀ p : P, (subproblemFeasibleSet A B b Y p x').Nonempty)
    (hNe : (decomposedMGAFeasibleSet c d A B b X Y ε).Nonempty)
    (hBddNil : BddBelow ((fun xθ ↦ mgaObj w xθ.1) ''
      poolApproxMGAFeasibleSet c X ([] : List (SharedCut P n)) ε))
    (hLen : lsCuts.length ≤ maxCuts) :
    poolApproxMGAOptimalValue c X ([] : List (SharedCut P n)) w ε ≤
        poolApproxMGAOptimalValue c X (leastCostOnlyPool lsCuts) w ε ∧
      poolApproxMGAOptimalValue c X (leastCostOnlyPool lsCuts) w ε ≤
        poolApproxMGAOptimalValue c X (firstNCutsPool maxCuts lsCuts mgaHistory s) w ε ∧
      poolApproxMGAOptimalValue c X (firstNCutsPool maxCuts lsCuts mgaHistory s) w ε ≤
        poolApproxMGAOptimalValue c X (allCutsPool lsCuts mgaHistory s) w ε ∧
      poolApproxMGAOptimalValue c X (allCutsPool lsCuts mgaHistory s) w ε ≤
        decomposedMGAOptimalValue c d A B b X Y w ε := by
  have hAllValid := isValidCutPool_allCutsPool hLS hHist s
  rcases hNe with ⟨x₀, hx₀Mem⟩
  have hx₀ : IsDecomposedMGAFeasible c d A B b X Y ε x₀ :=
    mem_decomposedMGAFeasibleSet_iff.mp hx₀Mem
  have hAllNe : (poolApproxMGAFeasibleSet c X (allCutsPool lsCuts mgaHistory s) ε).Nonempty :=
    ⟨(x₀, fun p ↦ subproblemCost d A B b Y p x₀),
      isPoolApproxMGAFeasible_of_isDecomposedMGAFeasible hAllValid (hRec x₀ hx₀.mem_plan) hx₀⟩
  have hFirstSub := firstNCutsPool_subset_allCutsPool maxCuts lsCuts mgaHistory s
  have hLSSubFirst := leastCostOnlyPool_subset_firstNCutsPool mgaHistory s hLen
  have hFirstNe := hAllNe.mono (poolApproxMGAFeasibleSet_anti hFirstSub)
  have hLSNe := hFirstNe.mono (poolApproxMGAFeasibleSet_anti hLSSubFirst)
  have hBddLS := hBddNil.mono (Set.image_mono
    (poolApproxMGAFeasibleSet_anti (List.nil_subset (leastCostOnlyPool lsCuts))))
  have hBddFirst := hBddLS.mono (Set.image_mono (poolApproxMGAFeasibleSet_anti hLSSubFirst))
  have hBddAll := hBddFirst.mono (Set.image_mono (poolApproxMGAFeasibleSet_anti hFirstSub))
  exact ⟨poolApproxMGAOptimalValue_nil_le_leastCostOnly hLSNe hBddNil,
    poolApproxMGAOptimalValue_leastCostOnly_le_firstNCuts hLen hFirstNe hBddLS,
    poolApproxMGAOptimalValue_firstNCuts_le_allCuts hAllNe hBddFirst,
    poolApproxMGAOptimalValue_le_decomposedMGAOptimalValue hAllValid hRec ⟨x₀, hx₀Mem⟩ hBddAll⟩

/-- Unconditional compact lower-bound hierarchy across all three cut-sharing strategies: derives
boundedness below from compactness of `X`, constructs optimal master pairs `(x, θ)` for all four
pools (`[]`, `leastCostOnlyPool`, `firstNCutsPool`, `allCutsPool`), and establishes
`[] ≤ leastCostOnlyPool ≤ firstNCutsPool ≤ allCutsPool ≤ decomposedMGAOptimalValue`. -/
theorem poolApproxMGAOptimalValue_strategy_chain_of_isCompact
    (hCompactX : IsCompact X)
    (hLS : IsValidCutPool d A B b Y lsCuts)
    (hHist : ∀ l ∈ mgaHistory, IsValidCutPool d A B b Y l)
    (hRec : ∀ x' ∈ X, ∀ p : P, (subproblemFeasibleSet A B b Y p x').Nonempty)
    (hNe : (decomposedMGAFeasibleSet c d A B b X Y ε).Nonempty)
    (hLen : lsCuts.length ≤ maxCuts) :
    (∃ x₀ θ₀, IsPoolApproxMGAOptimal c X ([] : List (SharedCut P n)) w ε x₀ θ₀) ∧
      (∃ x₁ θ₁, IsPoolApproxMGAOptimal c X (leastCostOnlyPool lsCuts) w ε x₁ θ₁) ∧
      (∃ x₂ θ₂,
        IsPoolApproxMGAOptimal c X (firstNCutsPool maxCuts lsCuts mgaHistory s) w ε x₂ θ₂) ∧
      (∃ x₃ θ₃, IsPoolApproxMGAOptimal c X (allCutsPool lsCuts mgaHistory s) w ε x₃ θ₃) ∧
      poolApproxMGAOptimalValue c X ([] : List (SharedCut P n)) w ε ≤
        poolApproxMGAOptimalValue c X (leastCostOnlyPool lsCuts) w ε ∧
      poolApproxMGAOptimalValue c X (leastCostOnlyPool lsCuts) w ε ≤
        poolApproxMGAOptimalValue c X (firstNCutsPool maxCuts lsCuts mgaHistory s) w ε ∧
      poolApproxMGAOptimalValue c X (firstNCutsPool maxCuts lsCuts mgaHistory s) w ε ≤
        poolApproxMGAOptimalValue c X (allCutsPool lsCuts mgaHistory s) w ε ∧
      poolApproxMGAOptimalValue c X (allCutsPool lsCuts mgaHistory s) w ε ≤
        decomposedMGAOptimalValue c d A B b X Y w ε := by
  obtain ⟨L, hL⟩ := (hCompactX.image (continuous_mgaObj w)).bddBelow
  have hBddNil : BddBelow ((fun xθ ↦ mgaObj w xθ.1) ''
      poolApproxMGAFeasibleSet c X ([] : List (SharedCut P n)) ε) :=
    ⟨L, fun _ ⟨⟨x, _⟩, hx, hEq⟩ ↦ hEq ▸ hL ⟨x, hx.mem_plan, rfl⟩⟩
  have hOptNil := exists_isPoolApproxMGAOptimal_of_isCompact_of_decomposed
    (w := w) hCompactX isValidCutPool_nil hRec hNe
  have hOptLS := exists_isPoolApproxMGAOptimal_of_isCompact_of_decomposed
    (w := w) hCompactX hLS hRec hNe
  have hOptFirst := exists_isPoolApproxMGAOptimal_of_isCompact_of_decomposed
    (w := w) hCompactX (isValidCutPool_firstNCutsPool hLS hHist maxCuts s) hRec hNe
  have hOptAll := exists_isPoolApproxMGAOptimal_of_isCompact_of_decomposed
    (w := w) hCompactX (isValidCutPool_allCutsPool hLS hHist s) hRec hNe
  exact ⟨hOptNil, hOptLS, hOptFirst, hOptAll,
    poolApproxMGAOptimalValue_strategy_chain hLS hHist hRec hNe hBddNil hLen⟩

/-- Unconditional bounded convex polyhedral lower-bound hierarchy across all three cut-sharing
strategies, constructing optimal master pairs for all four pools. -/
theorem poolApproxMGAOptimalValue_strategy_chain_of_isBounded_isConvexPolyhedron
    (hPolyX : TauCeti.IsConvexPolyhedron X) (hBddX : Bornology.IsBounded X)
    (hLS : IsValidCutPool d A B b Y lsCuts)
    (hHist : ∀ l ∈ mgaHistory, IsValidCutPool d A B b Y l)
    (hRec : ∀ x' ∈ X, ∀ p : P, (subproblemFeasibleSet A B b Y p x').Nonempty)
    (hNe : (decomposedMGAFeasibleSet c d A B b X Y ε).Nonempty)
    (hLen : lsCuts.length ≤ maxCuts) :
    (∃ x₀ θ₀, IsPoolApproxMGAOptimal c X ([] : List (SharedCut P n)) w ε x₀ θ₀) ∧
      (∃ x₁ θ₁, IsPoolApproxMGAOptimal c X (leastCostOnlyPool lsCuts) w ε x₁ θ₁) ∧
      (∃ x₂ θ₂,
        IsPoolApproxMGAOptimal c X (firstNCutsPool maxCuts lsCuts mgaHistory s) w ε x₂ θ₂) ∧
      (∃ x₃ θ₃, IsPoolApproxMGAOptimal c X (allCutsPool lsCuts mgaHistory s) w ε x₃ θ₃) ∧
      poolApproxMGAOptimalValue c X ([] : List (SharedCut P n)) w ε ≤
        poolApproxMGAOptimalValue c X (leastCostOnlyPool lsCuts) w ε ∧
      poolApproxMGAOptimalValue c X (leastCostOnlyPool lsCuts) w ε ≤
        poolApproxMGAOptimalValue c X (firstNCutsPool maxCuts lsCuts mgaHistory s) w ε ∧
      poolApproxMGAOptimalValue c X (firstNCutsPool maxCuts lsCuts mgaHistory s) w ε ≤
        poolApproxMGAOptimalValue c X (allCutsPool lsCuts mgaHistory s) w ε ∧
      poolApproxMGAOptimalValue c X (allCutsPool lsCuts mgaHistory s) w ε ≤
        decomposedMGAOptimalValue c d A B b X Y w ε :=
  poolApproxMGAOptimalValue_strategy_chain_of_isCompact
    (Metric.isCompact_of_isClosed_isBounded hPolyX.isClosed hBddX)
    hLS hHist hRec hNe hLen

end CutSharingLowerBounds

end Papers.arxiv_2510_26029
