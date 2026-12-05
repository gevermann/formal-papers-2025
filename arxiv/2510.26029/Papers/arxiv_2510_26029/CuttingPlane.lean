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

/-!
# Least-Cost Benders Decomposition and MGA Cutting-Plane Algorithm

This module formalizes the piecewise-linear Benders subproblem approximation, the least-cost
Benders upper and lower bounds with relative-gap termination, the approximated Modelling to
Generate Alternatives (MGA) cutting-plane master problem with exact and approximate budget
stopping certificates and finite cut-pool termination, and the two-stage continuous-to-integer
investment relaxation from Subsection 2.2 of Michael Lau, Filippo Pecci, and Jesse D. Jenkins,
*A Parallelized Cutting-Plane Algorithm for Computationally Efficient Modelling to Generate
Alternatives* (`arXiv:2510.26029v1`).

## Main declarations

- **Piecewise-linear Benders approximation**: `piecewiseSubproblemApprox`,
  `bendersAffineCut_le_piecewiseSubproblemApprox`, `piecewiseSubproblemApprox_le_iff`,
  `convexOn_piecewiseSubproblemApprox`, `piecewiseSubproblemApprox_le_subproblemCost`,
  `piecewiseSubproblemApprox_eq_subproblemCost_of_iter`,
  `isBendersCutFamily_bendersAffineCut`.
- **Least-cost Benders bounds and stopping**: `paperSubproblemSumUB`,
  `leastCostBendersUB`, `leastCostBendersUB_zero_eq_paperSubproblemSumUB`,
  `exists_iter_decomposedMGACost_eq_leastCostBendersUB`,
  `leastCostOptimalValue_le_decomposedMGACost`,
  `leastCostOptimalValue_le_leastCostBendersUB`,
  `exists_counterexample_paperSubproblemSumUB_lt_leastCostOptimalValue`,
  `IsLeastCostMasterFeasible`, `leastCostMasterFeasibleSet`,
  `leastCostMasterObj`, `IsLeastCostMasterOptimal`,
  `leastCostBendersLB`, `isLeastCostMasterOptimal_le_leastCostObj`,
  `leastCostBendersLB_le_leastCostOptimalValue`,
  `leastCostBendersLB_mono_cuts`, `exists_iter_leastCost_eps_optimal_of_gap_le`.
- **Approximated MGA master problem and finite termination**: `IsApproxMGAFeasible`,
  `approxMGAFeasibleSet`, `IsApproxMGAOptimal`, `approxMGAOptimalValue`,
  `isApproxMGAFeasible_of_isDecomposedMGAFeasible`,
  `isApproxMGAOptimal_mgaObj_le_of_isDecomposedMGAFeasible`,
  `approxMGAOptimalValue_le_decomposedMGAOptimalValue`,
  `approxMGAOptimalValue_mono_cuts`,
  `isDecomposedMGAOptimal_of_isApproxMGAOptimal_exact`,
  `approxMGAOptimalValue_eq_decomposed_of_exact`,
  `exists_isMonolithicMGAOptimal_of_isApproxMGAOptimal_exact`,
  `approx_stopping_certificate_of_isApproxMGAOptimal`,
  `isDecomposedMGAOptimal_of_approx_stopping_zero`,
  `exists_strict_cut_violation_of_not_terminated`,
  `exists_strict_bendersAffineCut_violation_of_not_terminated`,
  `mga_cuttingPlane_finite_termination`.
- **Two-stage mixed-integer relaxation**: `isBendersCut_mixedInt_of_lp_relaxation`,
  `isBendersCutFamily_mixedInt_of_lp_relaxation`,
  `decomposedMGAOptimalValue_le_mixedInt`, `approxMGAOptimalValue_le_mixedInt`,
  `leastCostOptimalValue_le_mixedInt`, `leastCostBendersLB_le_mixedInt`,
  `isDecomposedMGAOptimal_mixedInt_of_isApproxMGAOptimal_exact`,
  `approx_stopping_certificate_mixedInt_of_isApproxMGAOptimal`.

## Source correspondence

Corresponds to `Sections/Section2.tex` (`arXiv:2510.26029v1`):
- Subsection 2.2, Equation (6) and
  Subsection 2.3.2 (line 214): `piecewiseSubproblemApprox`,
  `convexOn_piecewiseSubproblemApprox`, `piecewiseSubproblemApprox_le_subproblemCost`,
  `piecewiseSubproblemApprox_eq_subproblemCost_of_iter`,
  `isBendersCutFamily_bendersAffineCut`.
- Subsection 2.2, Equation (5), Problem (7),
  and Algorithm 1 (`\label{alg:least_cost_benders}`, lines 54–97):
  `paperSubproblemSumUB`, `leastCostBendersUB`,
  `leastCostOptimalValue_le_leastCostBendersUB`,
  `exists_counterexample_paperSubproblemSumUB_lt_leastCostOptimalValue`,
  `IsLeastCostMasterFeasible`, `leastCostMasterObj`,
  `IsLeastCostMasterOptimal`, `leastCostBendersLB`,
  `leastCostBendersLB_le_leastCostOptimalValue`,
  `leastCostBendersLB_mono_cuts`, `exists_iter_leastCost_eps_optimal_of_gap_le`.
- Subsection 2.2, Problem (12) and Algorithm 2
  (`\label{alg:cutting_plane}`, lines 139–176): `IsApproxMGAFeasible`,
  `approxMGAFeasibleSet`, `IsApproxMGAOptimal`, `approxMGAOptimalValue`,
  `approxMGAOptimalValue_le_decomposedMGAOptimalValue`,
  `approxMGAOptimalValue_mono_cuts`,
  `isDecomposedMGAOptimal_of_isApproxMGAOptimal_exact`,
  `exists_isMonolithicMGAOptimal_of_isApproxMGAOptimal_exact`,
  `approx_stopping_certificate_of_isApproxMGAOptimal`,
  `exists_strict_cut_violation_of_not_terminated`,
  `mga_cuttingPlane_finite_termination`.
- Subsection 2.2, two-stage mixed-integer investment relaxation (lines 73, 152, 164–168):
  `isBendersCut_mixedInt_of_lp_relaxation`,
  `decomposedMGAOptimalValue_le_mixedInt`, `approxMGAOptimalValue_le_mixedInt`,
  `leastCostOptimalValue_le_mixedInt`, `leastCostBendersLB_le_mixedInt`,
  `isDecomposedMGAOptimal_mixedInt_of_isApproxMGAOptimal_exact`,
  `approx_stopping_certificate_mixedInt_of_isApproxMGAOptimal`.

## Formalization notes

In Subsection 2.2 (`arXiv:2510.26029v1`, Equation (5)), the least-cost upper
bound is written as $\mathrm{UB}^k = \min_{j=1,\ldots,k} \sum_{p \in P} f_p(x^j)$, omitting the
fixed planning cost term $c^\top x^j$ inside the minimum over iterates relative to the total system
cost objective $c^\top x + \sum_{p \in P} d_p^\top y_p$ of Problem (1). Both the
literal subproblem-sum expression (`paperSubproblemSumUB`), a concrete two-period, two-technology
counterexample showing `paperSubproblemSumUB < leastCostOptimalValue` even at the exact least-cost
and no-cut master optimum (`exists_counterexample_paperSubproblemSumUB_lt_leastCostOptimalValue`),
and the repaired total-cost upper bound (`leastCostBendersUB`) are formalized here; see
`Papers/arxiv_2510_26029/README.md` (`## Formalization Notes`) for details.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2510_26029

open Optimization

private lemma bendersAffineCut_affine_combo {n : Type*} [Fintype n]
    (x₀ lam : n → ℝ) (v₀ : ℝ) (x₁ x₂ : n → ℝ) {α β : ℝ} (hαβ : α + β = 1) :
    bendersAffineCut x₀ lam v₀ (α • x₁ + β • x₂) =
      α * bendersAffineCut x₀ lam v₀ x₁ + β * bendersAffineCut x₀ lam v₀ x₂ := by
  have hx₀ : x₀ = α • x₀ + β • x₀ := by rw [← add_smul, hαβ, one_smul]
  have hSub : α • x₁ + β • x₂ - x₀ = α • (x₁ - x₀) + β • (x₂ - x₀) := by
    conv_lhs => rw [hx₀]
    ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [bendersAffineCut_apply, bendersAffineCut_apply, bendersAffineCut_apply, hSub,
    add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  calc
    v₀ + (α * ((x₁ - x₀) ⬝ᵥ lam) + β * ((x₂ - x₀) ⬝ᵥ lam)) =
        (α + β) * v₀ + (α * ((x₁ - x₀) ⬝ᵥ lam) + β * ((x₂ - x₀) ⬝ᵥ lam)) := by rw [hαβ, one_mul]
    _ = α * (v₀ + (x₁ - x₀) ⬝ᵥ lam) + β * (v₀ + (x₂ - x₀) ⬝ᵥ lam) := by ring

/-! ### 1. Piecewise-linear Benders subproblem approximation -/

section PiecewiseApprox
variable {P n m r ι : Type*} [Fintype n] [Fintype m] [Fintype ι] [Nonempty ι]

section Defs
variable (d : P → m → ℝ) (A : P → Matrix r n ℝ) (B : P → Matrix r m ℝ) (b : P → r → ℝ)
  (Y : P → Set (m → ℝ)) (xIter : ι → n → ℝ) (lam : ι → P → n → ℝ) (p : P)

/-- Piecewise-linear Benders lower approximation
$\max_{j \in \iota} (f_p(x^j) + (x - x^j)^\top \lambda_p^j)$ of the period `p` operational
subproblem cost generated from planning iterates `xIter` and dual multipliers `lam`. -/
noncomputable def piecewiseSubproblemApprox (x : n → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun j ↦
    bendersAffineCut (xIter j) (lam j p) (subproblemCost d A B b Y p (xIter j)) x
lemma piecewiseSubproblemApprox_def (x : n → ℝ) :
    piecewiseSubproblemApprox d A B b Y xIter lam p x = Finset.univ.sup' Finset.univ_nonempty
      fun j ↦ bendersAffineCut (xIter j) (lam j p) (subproblemCost d A B b Y p (xIter j)) x := rfl
@[simp, grind =] lemma piecewiseSubproblemApprox_apply (x : n → ℝ) :
    piecewiseSubproblemApprox d A B b Y xIter lam p x = Finset.univ.sup' Finset.univ_nonempty
      fun j ↦ bendersAffineCut (xIter j) (lam j p) (subproblemCost d A B b Y p (xIter j)) x := rfl
/-- Every individual Benders affine cut in the family lies below `piecewiseSubproblemApprox`. -/
theorem bendersAffineCut_le_piecewiseSubproblemApprox (j : ι) (x : n → ℝ) :
    bendersAffineCut (xIter j) (lam j p) (subproblemCost d A B b Y p (xIter j)) x ≤
      piecewiseSubproblemApprox d A B b Y xIter lam p x := by
  rw [piecewiseSubproblemApprox_apply]
  exact Finset.le_sup'
    (fun k ↦ bendersAffineCut (xIter k) (lam k p) (subproblemCost d A B b Y p (xIter k)) x)
    (Finset.mem_univ j)
end Defs

variable {d : P → m → ℝ} {A : P → Matrix r n ℝ} {B : P → Matrix r m ℝ} {b : P → r → ℝ}
  {Y : P → Set (m → ℝ)} {xIter : ι → n → ℝ} {lam : ι → P → n → ℝ} {p : P} {x : n → ℝ}

/-- Upper-bound characterization of `piecewiseSubproblemApprox` against a threshold `α`. -/
theorem piecewiseSubproblemApprox_le_iff {α : ℝ} :
    piecewiseSubproblemApprox d A B b Y xIter lam p x ≤ α ↔ ∀ j : ι,
      bendersAffineCut (xIter j) (lam j p) (subproblemCost d A B b Y p (xIter j)) x ≤ α := by
  rw [piecewiseSubproblemApprox_apply, Finset.sup'_le_iff]
  exact ⟨fun h j ↦ h j (Finset.mem_univ j), fun h j _ ↦ h j⟩

/-- `piecewiseSubproblemApprox` is convex on every convex planning set `S`. -/
theorem convexOn_piecewiseSubproblemApprox {S : Set (n → ℝ)} (hS : Convex ℝ S) :
    ConvexOn ℝ S (piecewiseSubproblemApprox d A B b Y xIter lam p) := by
  refine ⟨hS, fun x₁ _ x₂ _ α β hα hβ hαβ ↦ ?_⟩
  rw [piecewiseSubproblemApprox_le_iff]; intro j
  rw [bendersAffineCut_affine_combo _ _ _ x₁ x₂ hαβ, smul_eq_mul, smul_eq_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_left
      (bendersAffineCut_le_piecewiseSubproblemApprox d A B b Y xIter lam p j x₁) hα)
    (mul_le_mul_of_nonneg_left
      (bendersAffineCut_le_piecewiseSubproblemApprox d A B b Y xIter lam p j x₂) hβ)

/-- Piecewise-linear lower-bound validity under valid multipliers and operational recourse. -/
theorem piecewiseSubproblemApprox_le_subproblemCost
    (hLam : ∀ j : ι, IsSubproblemLagrangeMultiplier d A B b Y p (xIter j) (lam j p))
    (hNe : (subproblemFeasibleSet A B b Y p x).Nonempty) :
    piecewiseSubproblemApprox d A B b Y xIter lam p x ≤ subproblemCost d A B b Y p x := by
  rw [piecewiseSubproblemApprox_le_iff]
  exact fun j ↦ bendersAffineCut_le_subproblemCost (hLam j) hNe

/-- Interpolation exactness of `piecewiseSubproblemApprox` at any sampled iterate `xIter j₀`. -/
theorem piecewiseSubproblemApprox_eq_subproblemCost_of_iter {j₀ : ι}
    (hLam : ∀ j : ι, IsSubproblemLagrangeMultiplier d A B b Y p (xIter j) (lam j p))
    (hNe : (subproblemFeasibleSet A B b Y p (xIter j₀)).Nonempty) :
    piecewiseSubproblemApprox d A B b Y xIter lam p (xIter j₀) =
      subproblemCost d A B b Y p (xIter j₀) := by
  refine le_antisymm (piecewiseSubproblemApprox_le_subproblemCost hLam hNe) ?_
  have hLe := bendersAffineCut_le_piecewiseSubproblemApprox d A B b Y xIter lam p j₀ (xIter j₀)
  rwa [bendersAffineCut_self] at hLe
end PiecewiseApprox

section CutFamilyBridge
variable {P n m r ι : Type*} [Fintype n] [Fintype m]
  {d : P → m → ℝ} {A : P → Matrix r n ℝ} {B : P → Matrix r m ℝ} {b : P → r → ℝ}
  {X : Set (n → ℝ)} {Y : P → Set (m → ℝ)} {xIter : ι → n → ℝ} {lam : ι → P → n → ℝ} {p : P}

/-- Any family of valid subproblem Lagrangian multipliers `lam j p` at planning iterates `xIter j`
forms a valid `Optimization.IsBendersCutFamily` for `subproblemCost d A B b Y p` on `X` whenever
operational recourse is nonempty across `X`. -/
theorem isBendersCutFamily_bendersAffineCut
    (hLam : ∀ j : ι, IsSubproblemLagrangeMultiplier d A B b Y p (xIter j) (lam j p))
    (hRec : ∀ x ∈ X, (subproblemFeasibleSet A B b Y p x).Nonempty) :
    IsBendersCutFamily X (subproblemCost d A B b Y p)
      (fun j ↦ bendersAffineCut (xIter j) (lam j p) (subproblemCost d A B b Y p (xIter j))) := by
  rw [isBendersCutFamily_iff]; exact fun j ↦ isBendersCut_bendersAffineCut (hLam j) hRec

end CutFamilyBridge

/-! ### 2. Least-cost Benders upper and lower bounds and relative-gap stopping -/

section LeastCostUpperBounds
variable {P n m r ι : Type*} [Fintype P] [Fintype n] [Fintype m] [Fintype ι] [Nonempty ι]

section Defs
variable (c : n → ℝ) (d : P → m → ℝ) (A : P → Matrix r n ℝ) (B : P → Matrix r m ℝ)
  (b : P → r → ℝ) (Y : P → Set (m → ℝ)) (xIter : ι → n → ℝ)

/-- Literal subproblem-only minimum $\min_{j \in \iota} \sum_{p \in P} f_p(x^j)$ over sampled
planning iterates `xIter`, omitting the fixed planning cost `c ⬝ᵥ xIter j`. -/
noncomputable def paperSubproblemSumUB : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun j ↦ ∑ p : P, subproblemCost d A B b Y p (xIter j)
lemma paperSubproblemSumUB_def : paperSubproblemSumUB d A B b Y xIter =
    Finset.univ.inf' Finset.univ_nonempty fun j ↦ ∑ p : P, subproblemCost d A B b Y p (xIter j) :=
  rfl
@[simp, grind =] lemma paperSubproblemSumUB_apply : paperSubproblemSumUB d A B b Y xIter =
    Finset.univ.inf' Finset.univ_nonempty fun j ↦ ∑ p : P, subproblemCost d A B b Y p (xIter j) :=
  rfl
/-- `paperSubproblemSumUB` is bounded above by the period-summed operational cost at `xIter j`. -/
theorem paperSubproblemSumUB_le_sum_subproblemCost (j : ι) :
    paperSubproblemSumUB d A B b Y xIter ≤ ∑ p : P, subproblemCost d A B b Y p (xIter j) := by
  rw [paperSubproblemSumUB_apply]
  exact Finset.inf'_le (fun k ↦ ∑ p : P, subproblemCost d A B b Y p (xIter k)) (Finset.mem_univ j)

/-- Repaired least-cost Benders incumbent upper bound
$\min_{j \in \iota} (c^\top x^j + \sum_{p \in P} f_p(x^j))$ across sampled iterates `xIter`. -/
noncomputable def leastCostBendersUB : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun j ↦ decomposedMGACost c d A B b Y (xIter j)
lemma leastCostBendersUB_def : leastCostBendersUB c d A B b Y xIter =
    Finset.univ.inf' Finset.univ_nonempty fun j ↦ decomposedMGACost c d A B b Y (xIter j) := rfl
@[simp, grind =] lemma leastCostBendersUB_apply : leastCostBendersUB c d A B b Y xIter =
    Finset.univ.inf' Finset.univ_nonempty fun j ↦ decomposedMGACost c d A B b Y (xIter j) := rfl
/-- `leastCostBendersUB` is bounded above by `decomposedMGACost` at every iterate `xIter j`. -/
theorem leastCostBendersUB_le_decomposedMGACost (j : ι) :
    leastCostBendersUB c d A B b Y xIter ≤ decomposedMGACost c d A B b Y (xIter j) := by
  rw [leastCostBendersUB_apply]
  exact Finset.inf'_le (fun k ↦ decomposedMGACost c d A B b Y (xIter k)) (Finset.mem_univ j)
/-- When planning costs vanish (`c = 0`), `leastCostBendersUB` equals `paperSubproblemSumUB`. -/
theorem leastCostBendersUB_zero_eq_paperSubproblemSumUB :
    leastCostBendersUB 0 d A B b Y xIter = paperSubproblemSumUB d A B b Y xIter := by
  rw [leastCostBendersUB_apply, paperSubproblemSumUB_apply]
  refine Finset.inf'_congr Finset.univ_nonempty rfl fun j _ ↦ ?_
  rw [decomposedMGACost_apply, zero_dotProduct, zero_add]
/-- Attainment of `leastCostBendersUB` by an incumbent iterate `jStar : ι`. -/
theorem exists_iter_decomposedMGACost_eq_leastCostBendersUB :
    ∃ jStar : ι,
      decomposedMGACost c d A B b Y (xIter jStar) = leastCostBendersUB c d A B b Y xIter ∧
      ∀ j : ι, decomposedMGACost c d A B b Y (xIter jStar) ≤
        decomposedMGACost c d A B b Y (xIter j) := by
  obtain ⟨jStar, _, hjMin⟩ := Finset.exists_min_image Finset.univ
    (fun j : ι ↦ decomposedMGACost c d A B b Y (xIter j)) Finset.univ_nonempty
  have hAll : ∀ j : ι,
      decomposedMGACost c d A B b Y (xIter jStar) ≤ decomposedMGACost c d A B b Y (xIter j) :=
    fun j ↦ hjMin j (Finset.mem_univ j)
  refine ⟨jStar, le_antisymm ?_ (leastCostBendersUB_le_decomposedMGACost c d A B b Y xIter jStar),
    hAll⟩
  rw [leastCostBendersUB_apply]; exact (Finset.le_inf'_iff _ _).mpr fun j _ ↦ hAll j
end Defs

variable {c : n → ℝ} {d : P → m → ℝ} {A : P → Matrix r n ℝ} {B : P → Matrix r m ℝ}
  {b : P → r → ℝ} {X : Set (n → ℝ)} {Y : P → Set (m → ℝ)} {xIter : ι → n → ℝ}

/-- For any `x ∈ X` whose polyhedral operational subproblems are nonempty and bounded below,
`decomposedMGACost` at `x` upper-bounds `leastCostOptimalValue`. -/
theorem leastCostOptimalValue_le_decomposedMGACost [Finite r]
    (hPoly : ∀ p : P, TauCeti.IsConvexPolyhedron (Y p)) {x : n → ℝ} (hx : x ∈ X)
    (hRec : ∀ p : P, (subproblemFeasibleSet A B b Y p x).Nonempty)
    (hBddSub : ∀ p : P, BddBelow ((d p ⬝ᵥ ·) '' subproblemFeasibleSet A B b Y p x))
    (hBddLC : BddBelow ((fun xy ↦ leastCostObj c d xy.1 xy.2) '' leastCostFeasibleSet A B b X Y)) :
    leastCostOptimalValue c d A B b X Y ≤ decomposedMGACost c d A B b Y x := by
  choose y hy using fun p : P ↦
    exists_isSubproblemOptimal_of_polyhedron (hPoly p) (hRec p) (hBddSub p)
  have hFeas : IsLeastCostFeasible A B b X Y x y :=
    isLeastCostFeasible_iff_forall_isSubproblemFeasible.mpr
      ⟨hx, fun p ↦ (hy p).isSubproblemFeasible⟩
  rw [decomposedMGACost_eq_leastCostObj_of_forall_isSubproblemOptimal hy,
    leastCostOptimalValue_apply]
  exact csInf_le hBddLC ⟨(x, y), mem_leastCostFeasibleSet_iff.mpr hFeas, rfl⟩

/-- Upper-bound validity of `leastCostBendersUB`: when every `Y p` is a convex polyhedron, every
sampled iterate `xIter j` lies in `X` with nonempty bounded-below subproblems, and the least-cost
objective is bounded below, `leastCostOptimalValue ≤ leastCostBendersUB`. -/
theorem leastCostOptimalValue_le_leastCostBendersUB [Finite r]
    (hPoly : ∀ p : P, TauCeti.IsConvexPolyhedron (Y p)) (hxIter : ∀ j : ι, xIter j ∈ X)
    (hRec : ∀ (j : ι) (p : P), (subproblemFeasibleSet A B b Y p (xIter j)).Nonempty)
    (hBddSub : ∀ (j : ι) (p : P),
      BddBelow ((d p ⬝ᵥ ·) '' subproblemFeasibleSet A B b Y p (xIter j)))
    (hBddLC : BddBelow ((fun xy ↦ leastCostObj c d xy.1 xy.2) '' leastCostFeasibleSet A B b X Y)) :
    leastCostOptimalValue c d A B b X Y ≤ leastCostBendersUB c d A B b Y xIter := by
  rw [leastCostBendersUB_apply]
  exact (Finset.le_inf'_iff _ _).mpr fun j _ ↦
    leastCostOptimalValue_le_decomposedMGACost hPoly (hxIter j) (hRec j) (hBddSub j) hBddLC

end LeastCostUpperBounds

section LeastCostMasterFeasible
variable {P n m r ι : Type*} [Fintype n] [Fintype m]

section Defs
variable (d : P → m → ℝ) (A : P → Matrix r n ℝ) (B : P → Matrix r m ℝ) (b : P → r → ℝ)
  (X : Set (n → ℝ)) (Y : P → Set (m → ℝ)) (xIter : ι → n → ℝ) (lam : ι → P → n → ℝ)

/-- Feasibility of `(x, θ)` in the Benders relaxed least-cost master problem: `x ∈ X` and every
auxiliary variable `θ p` dominates all accumulated Benders affine cuts for period `p`. -/
def IsLeastCostMasterFeasible (x : n → ℝ) (θ : P → ℝ) : Prop :=
  x ∈ X ∧ ∀ (p : P) (j : ι),
    bendersAffineCut (xIter j) (lam j p) (subproblemCost d A B b Y p (xIter j)) x ≤ θ p
lemma isLeastCostMasterFeasible_def (x : n → ℝ) (θ : P → ℝ) :
    IsLeastCostMasterFeasible d A B b X Y xIter lam x θ = (x ∈ X ∧ ∀ (p : P) (j : ι),
      bendersAffineCut (xIter j) (lam j p) (subproblemCost d A B b Y p (xIter j)) x ≤ θ p) := rfl

/-- Feasible set of the Benders relaxed least-cost master problem in `(n → ℝ) × (P → ℝ)`. -/
def leastCostMasterFeasibleSet : Set ((n → ℝ) × (P → ℝ)) :=
  {xθ | IsLeastCostMasterFeasible d A B b X Y xIter lam xθ.1 xθ.2}
lemma leastCostMasterFeasibleSet_def : leastCostMasterFeasibleSet d A B b X Y xIter lam =
    {xθ | IsLeastCostMasterFeasible d A B b X Y xIter lam xθ.1 xθ.2} := rfl

end Defs

variable {d : P → m → ℝ} {A : P → Matrix r n ℝ} {B : P → Matrix r m ℝ}
  {b : P → r → ℝ} {X : Set (n → ℝ)} {Y : P → Set (m → ℝ)}
  {xIter : ι → n → ℝ} {lam : ι → P → n → ℝ} {x : n → ℝ} {θ : P → ℝ} {y : P → m → ℝ}

@[simp, grind =] lemma isLeastCostMasterFeasible_iff :
    IsLeastCostMasterFeasible d A B b X Y xIter lam x θ ↔ x ∈ X ∧ ∀ (p : P) (j : ι),
      bendersAffineCut (xIter j) (lam j p) (subproblemCost d A B b Y p (xIter j)) x ≤ θ p := Iff.rfl
@[simp, grind =] lemma mem_leastCostMasterFeasibleSet_iff {xθ : (n → ℝ) × (P → ℝ)} :
    xθ ∈ leastCostMasterFeasibleSet d A B b X Y xIter lam ↔
      IsLeastCostMasterFeasible d A B b X Y xIter lam xθ.1 xθ.2 := Iff.rfl
/-- Planning-domain membership of a least-cost master-feasible pair `(x, θ)`. -/
theorem IsLeastCostMasterFeasible.mem_plan
    (h : IsLeastCostMasterFeasible d A B b X Y xIter lam x θ) : x ∈ X := h.1
/-- Period `p`, iterate `j` cut inequality of a least-cost master-feasible pair `(x, θ)`. -/
theorem IsLeastCostMasterFeasible.cut_le
    (h : IsLeastCostMasterFeasible d A B b X Y xIter lam x θ) (p : P) (j : ι) :
    bendersAffineCut (xIter j) (lam j p) (subproblemCost d A B b Y p (xIter j)) x ≤ θ p := h.2 p j

/-- Over a nonempty finite cut-iterate index `ι`, `IsLeastCostMasterFeasible` is equivalent to
`x ∈ X` together with `piecewiseSubproblemApprox d A B b Y xIter lam p x ≤ θ p` for all `p : P`. -/
theorem isLeastCostMasterFeasible_iff_piecewiseSubproblemApprox_le [Fintype ι] [Nonempty ι] :
    IsLeastCostMasterFeasible d A B b X Y xIter lam x θ ↔
      x ∈ X ∧ ∀ p : P, piecewiseSubproblemApprox d A B b Y xIter lam p x ≤ θ p := by
  rw [isLeastCostMasterFeasible_iff]
  exact and_congr_right' (forall_congr' fun _ ↦ piecewiseSubproblemApprox_le_iff.symm)

/-- Every least-cost feasible pair `(x, y)` induces a master-feasible pair
`(x, fun p ↦ d p ⬝ᵥ y p)` whenever `lam j p` is a valid subproblem Lagrangian multiplier. -/
theorem isLeastCostMasterFeasible_dotProduct_of_isLeastCostFeasible
    (hLam : ∀ (j : ι) (p : P), IsSubproblemLagrangeMultiplier d A B b Y p (xIter j) (lam j p))
    (hFeas : IsLeastCostFeasible A B b X Y x y) :
    IsLeastCostMasterFeasible d A B b X Y xIter lam x (fun p ↦ d p ⬝ᵥ y p) := by
  rw [isLeastCostMasterFeasible_iff]; refine ⟨hFeas.mem_plan, fun p j ↦ ?_⟩
  have hSub := (isLeastCostFeasible_iff_forall_isSubproblemFeasible.mp hFeas).2 p
  have hMul := (isSubproblemLagrangeMultiplier_iff.mp (hLam j p)) x (y p) hSub
  have hNeg : (x - xIter j) ⬝ᵥ lam j p = -((xIter j - x) ⬝ᵥ lam j p) := by
    rw [← neg_sub (xIter j) x, neg_dotProduct]
  rw [bendersAffineCut_apply, hNeg]; linarith

/-- For any `x ∈ X` with nonempty operational recourse in every period, setting
`θ p = subproblemCost d A B b Y p x` yields a least-cost master-feasible pair under valid cuts. -/
theorem isLeastCostMasterFeasible_subproblemCost
    (hLam : ∀ (j : ι) (p : P), IsSubproblemLagrangeMultiplier d A B b Y p (xIter j) (lam j p))
    (hx : x ∈ X) (hRec : ∀ p : P, (subproblemFeasibleSet A B b Y p x).Nonempty) :
    IsLeastCostMasterFeasible d A B b X Y xIter lam x (fun p ↦ subproblemCost d A B b Y p x) :=
  isLeastCostMasterFeasible_iff.mpr
    ⟨hx, fun p j ↦ bendersAffineCut_le_subproblemCost (hLam j p) (hRec p)⟩

/-- Embedding an older cut family into a richer cut family via `φ : ι → ι'` shrinks
`leastCostMasterFeasibleSet`. -/
theorem leastCostMasterFeasibleSet_subset_of_embed {ι' : Type*}
    {xIter₁ : ι → n → ℝ} {lam₁ : ι → P → n → ℝ} {xIter₂ : ι' → n → ℝ} {lam₂ : ι' → P → n → ℝ}
    (φ : ι → ι') (hxIter : ∀ j : ι, xIter₂ (φ j) = xIter₁ j)
    (hLam : ∀ (j : ι) (p : P), lam₂ (φ j) p = lam₁ j p) :
    leastCostMasterFeasibleSet d A B b X Y xIter₂ lam₂ ⊆
      leastCostMasterFeasibleSet d A B b X Y xIter₁ lam₁ := by
  rintro ⟨x', θ'⟩ hFeas
  rw [mem_leastCostMasterFeasibleSet_iff, isLeastCostMasterFeasible_iff] at hFeas ⊢
  refine ⟨hFeas.1, fun p j ↦ ?_⟩
  have hCut := hFeas.2 p (φ j); rwa [hxIter j, hLam j p] at hCut

end LeastCostMasterFeasible

section LeastCostMasterObj
variable {P n : Type*} [Fintype P] [Fintype n]

/-- Objective function `c ⬝ᵥ x + ∑ p, θ p` of the Benders relaxed least-cost master problem. -/
def leastCostMasterObj (c : n → ℝ) (x : n → ℝ) (θ : P → ℝ) : ℝ := c ⬝ᵥ x + ∑ p : P, θ p
lemma leastCostMasterObj_def (c : n → ℝ) (x : n → ℝ) (θ : P → ℝ) :
    leastCostMasterObj c x θ = c ⬝ᵥ x + ∑ p : P, θ p := rfl
@[simp, grind =] lemma leastCostMasterObj_apply (c : n → ℝ) (x : n → ℝ) (θ : P → ℝ) :
    leastCostMasterObj c x θ = c ⬝ᵥ x + ∑ p : P, θ p := rfl

end LeastCostMasterObj

section LeastCostMasterOptimal
variable {P n m r ι : Type*} [Fintype P] [Fintype n] [Fintype m]

section Defs
variable (c : n → ℝ) (d : P → m → ℝ) (A : P → Matrix r n ℝ) (B : P → Matrix r m ℝ) (b : P → r → ℝ)
  (X : Set (n → ℝ)) (Y : P → Set (m → ℝ)) (xIter : ι → n → ℝ) (lam : ι → P → n → ℝ)

/-- Optimality of `(x, θ)` for the Benders relaxed least-cost master problem. -/
def IsLeastCostMasterOptimal (x : n → ℝ) (θ : P → ℝ) : Prop :=
  IsLeastCostMasterFeasible d A B b X Y xIter lam x θ ∧
    ∀ x' θ', IsLeastCostMasterFeasible d A B b X Y xIter lam x' θ' →
      leastCostMasterObj c x θ ≤ leastCostMasterObj c x' θ'
lemma isLeastCostMasterOptimal_def (x : n → ℝ) (θ : P → ℝ) :
    IsLeastCostMasterOptimal c d A B b X Y xIter lam x θ =
      (IsLeastCostMasterFeasible d A B b X Y xIter lam x θ ∧
        ∀ x' θ', IsLeastCostMasterFeasible d A B b X Y xIter lam x' θ' →
          leastCostMasterObj c x θ ≤ leastCostMasterObj c x' θ') := rfl
/-- Infimal objective value $\mathrm{LB}^k$ of the Benders relaxed least-cost master problem. -/
noncomputable def leastCostBendersLB : ℝ :=
  sInf ((fun xθ ↦ leastCostMasterObj c xθ.1 xθ.2) ''
    leastCostMasterFeasibleSet d A B b X Y xIter lam)
lemma leastCostBendersLB_def : leastCostBendersLB c d A B b X Y xIter lam =
    sInf ((fun xθ ↦ leastCostMasterObj c xθ.1 xθ.2) ''
      leastCostMasterFeasibleSet d A B b X Y xIter lam) := rfl
@[simp, grind =] lemma leastCostBendersLB_apply : leastCostBendersLB c d A B b X Y xIter lam =
    sInf ((fun xθ ↦ leastCostMasterObj c xθ.1 xθ.2) ''
      leastCostMasterFeasibleSet d A B b X Y xIter lam) := rfl
end Defs

variable {c : n → ℝ} {d : P → m → ℝ} {A : P → Matrix r n ℝ} {B : P → Matrix r m ℝ}
  {b : P → r → ℝ} {X : Set (n → ℝ)} {Y : P → Set (m → ℝ)}
  {xIter : ι → n → ℝ} {lam : ι → P → n → ℝ}
  {x x' xHat : n → ℝ} {θ θ' θHat : P → ℝ} {y : P → m → ℝ}

@[simp, grind =] lemma isLeastCostMasterOptimal_iff :
    IsLeastCostMasterOptimal c d A B b X Y xIter lam x θ ↔
      IsLeastCostMasterFeasible d A B b X Y xIter lam x θ ∧
        ∀ x' θ', IsLeastCostMasterFeasible d A B b X Y xIter lam x' θ' →
          leastCostMasterObj c x θ ≤ leastCostMasterObj c x' θ' := Iff.rfl
/-- Every least-cost master optimal solution is least-cost master feasible. -/
theorem IsLeastCostMasterOptimal.isLeastCostMasterFeasible
    (h : IsLeastCostMasterOptimal c d A B b X Y xIter lam x θ) :
    IsLeastCostMasterFeasible d A B b X Y xIter lam x θ := h.1
/-- Objective bound of a least-cost master optimal solution against any feasible competitor. -/
theorem IsLeastCostMasterOptimal.leastCostMasterObj_le
    (h : IsLeastCostMasterOptimal c d A B b X Y xIter lam x θ)
    (h' : IsLeastCostMasterFeasible d A B b X Y xIter lam x' θ') :
    leastCostMasterObj c x θ ≤ leastCostMasterObj c x' θ' := h.2 x' θ' h'
/-- Any optimal solution `(x, θ)` of the least-cost master problem achieves `leastCostBendersLB`. -/
theorem IsLeastCostMasterOptimal.leastCostMasterObj_eq_leastCostBendersLB
    (hOpt : IsLeastCostMasterOptimal c d A B b X Y xIter lam x θ) :
    leastCostMasterObj c x θ = leastCostBendersLB c d A B b X Y xIter lam := by
  rw [leastCostBendersLB_apply]
  exact (sInf_eq_value_of_isMinOn (S := leastCostMasterFeasibleSet d A B b X Y xIter lam)
    (f := fun xθ ↦ leastCostMasterObj c xθ.1 xθ.2) (x := (x, θ))
    (fun xθ hxθ ↦ hOpt.2 xθ.1 xθ.2 hxθ) hOpt.1).symm

/-- Any optimal solution `(xHat, θHat)` of the Benders relaxed least-cost master problem provides a
lower bound on `leastCostObj c d x y` for every least-cost feasible pair `(x, y)`. -/
theorem isLeastCostMasterOptimal_le_leastCostObj
    (hLam : ∀ (j : ι) (p : P), IsSubproblemLagrangeMultiplier d A B b Y p (xIter j) (lam j p))
    (hOpt : IsLeastCostMasterOptimal c d A B b X Y xIter lam xHat θHat)
    (hFeas : IsLeastCostFeasible A B b X Y x y) :
    leastCostMasterObj c xHat θHat ≤ leastCostObj c d x y := by
  have hLe := hOpt.leastCostMasterObj_le
    (isLeastCostMasterFeasible_dotProduct_of_isLeastCostFeasible hLam hFeas)
  rwa [leastCostMasterObj_apply c x, ← leastCostObj_apply] at hLe

/-- Lower-bound validity of `leastCostBendersLB` against `leastCostOptimalValue`. -/
theorem leastCostBendersLB_le_leastCostOptimalValue
    (hLam : ∀ (j : ι) (p : P), IsSubproblemLagrangeMultiplier d A B b Y p (xIter j) (lam j p))
    (hNe : (leastCostFeasibleSet A B b X Y).Nonempty)
    (hBdd : BddBelow ((fun xθ ↦ leastCostMasterObj c xθ.1 xθ.2) ''
      leastCostMasterFeasibleSet d A B b X Y xIter lam)) :
    leastCostBendersLB c d A B b X Y xIter lam ≤ leastCostOptimalValue c d A B b X Y := by
  rw [leastCostOptimalValue_apply]; refine le_csInf (hNe.image _) ?_
  rintro _ ⟨⟨x', y'⟩, hxy, rfl⟩; rw [mem_leastCostFeasibleSet_iff] at hxy
  have hMaster := isLeastCostMasterFeasible_dotProduct_of_isLeastCostFeasible hLam hxy
  have hLe : leastCostBendersLB c d A B b X Y xIter lam ≤
      leastCostMasterObj c x' (fun p ↦ d p ⬝ᵥ y' p) := by
    rw [leastCostBendersLB_apply]
    exact csInf_le hBdd ⟨(x', fun p ↦ d p ⬝ᵥ y' p),
      mem_leastCostMasterFeasibleSet_iff.mpr hMaster, rfl⟩
  rwa [leastCostMasterObj_apply, ← leastCostObj_apply] at hLe

/-- Adding cuts via an embedding `φ : ι → ι'` monotonically raises `leastCostBendersLB`. -/
theorem leastCostBendersLB_mono_cuts {ι' : Type*}
    {xIter₁ : ι → n → ℝ} {lam₁ : ι → P → n → ℝ} {xIter₂ : ι' → n → ℝ} {lam₂ : ι' → P → n → ℝ}
    (φ : ι → ι') (hxIter : ∀ j : ι, xIter₂ (φ j) = xIter₁ j)
    (hLam : ∀ (j : ι) (p : P), lam₂ (φ j) p = lam₁ j p)
    (hNe : (leastCostMasterFeasibleSet d A B b X Y xIter₂ lam₂).Nonempty)
    (hBdd : BddBelow ((fun xθ ↦ leastCostMasterObj c xθ.1 xθ.2) ''
      leastCostMasterFeasibleSet d A B b X Y xIter₁ lam₁)) :
    leastCostBendersLB c d A B b X Y xIter₁ lam₁ ≤
      leastCostBendersLB c d A B b X Y xIter₂ lam₂ := by
  rw [leastCostBendersLB_apply, leastCostBendersLB_apply]
  exact csInf_le_csInf_of_relaxation
    (leastCostMasterFeasibleSet_subset_of_embed φ hxIter hLam) hNe hBdd

end LeastCostMasterOptimal

section LeastCostStopping
variable {P n m r ι : Type*} [Fintype P] [Fintype n] [Fintype m] [Fintype ι] [Nonempty ι]

private lemma leastCost_eps_optimal_of_gap_le {lb ub vStar δLS : ℝ}
    (hlb : 0 < lb) (hδ : 0 ≤ δLS) (hLbLe : lb ≤ vStar) (hUbGe : vStar ≤ ub)
    (hGap : (ub - lb) / lb ≤ δLS) :
    0 ≤ ub - vStar ∧ ub ≤ (1 + δLS) * vStar ∧ ub - vStar ≤ δLS * vStar := by
  have hDiff : ub - lb ≤ δLS * lb := (div_le_iff₀ hlb).mp hGap
  have hScale : δLS * lb ≤ δLS * vStar := mul_le_mul_of_nonneg_left hLbLe hδ
  exact ⟨sub_nonneg.mpr hUbGe, by linarith, by linarith⟩

/-- End-to-end relative-gap termination guarantee for least-cost Benders decomposition: when
`0 < leastCostBendersLB`, `0 ≤ δLS`, and the relative gap is at most `δLS`, an incumbent planning
iterate `xIter jStar` with optimal dispatch `yStar` achieves `leastCostBendersUB` within factor
`1 + δLS` of `leastCostOptimalValue`. -/
theorem exists_iter_leastCost_eps_optimal_of_gap_le [Finite r]
    {c : n → ℝ} {d : P → m → ℝ} {A : P → Matrix r n ℝ} {B : P → Matrix r m ℝ}
    {b : P → r → ℝ} {X : Set (n → ℝ)} {Y : P → Set (m → ℝ)}
    {xIter : ι → n → ℝ} {lam : ι → P → n → ℝ} {δLS : ℝ}
    (hPoly : ∀ p : P, TauCeti.IsConvexPolyhedron (Y p)) (hxIter : ∀ j : ι, xIter j ∈ X)
    (hRec : ∀ (j : ι) (p : P), (subproblemFeasibleSet A B b Y p (xIter j)).Nonempty)
    (hBddSub : ∀ (j : ι) (p : P),
      BddBelow ((d p ⬝ᵥ ·) '' subproblemFeasibleSet A B b Y p (xIter j)))
    (hLam : ∀ (j : ι) (p : P), IsSubproblemLagrangeMultiplier d A B b Y p (xIter j) (lam j p))
    (hBddLC : BddBelow ((fun xy ↦ leastCostObj c d xy.1 xy.2) '' leastCostFeasibleSet A B b X Y))
    (hBddMaster : BddBelow ((fun xθ ↦ leastCostMasterObj c xθ.1 xθ.2) ''
      leastCostMasterFeasibleSet d A B b X Y xIter lam))
    (hLBPos : 0 < leastCostBendersLB c d A B b X Y xIter lam) (hδ : 0 ≤ δLS)
    (hGap : (leastCostBendersUB c d A B b Y xIter - leastCostBendersLB c d A B b X Y xIter lam) /
      leastCostBendersLB c d A B b X Y xIter lam ≤ δLS) :
    ∃ (jStar : ι) (yStar : P → m → ℝ),
      IsLeastCostFeasible A B b X Y (xIter jStar) yStar ∧
      leastCostObj c d (xIter jStar) yStar = leastCostBendersUB c d A B b Y xIter ∧
      decomposedMGACost c d A B b Y (xIter jStar) = leastCostBendersUB c d A B b Y xIter ∧
      leastCostOptimalValue c d A B b X Y ≤ decomposedMGACost c d A B b Y (xIter jStar) ∧
      decomposedMGACost c d A B b Y (xIter jStar) ≤
        (1 + δLS) * leastCostOptimalValue c d A B b X Y := by
  obtain ⟨jStar, hjEq, _⟩ := exists_iter_decomposedMGACost_eq_leastCostBendersUB c d A B b Y xIter
  choose yStar hyStar using fun p : P ↦
    exists_isSubproblemOptimal_of_polyhedron (hPoly p) (hRec jStar p) (hBddSub jStar p)
  have hFeas : IsLeastCostFeasible A B b X Y (xIter jStar) yStar :=
    isLeastCostFeasible_iff_forall_isSubproblemFeasible.mpr
      ⟨hxIter jStar, fun p ↦ (hyStar p).isSubproblemFeasible⟩
  have hNeLC : (leastCostFeasibleSet A B b X Y).Nonempty :=
    ⟨(xIter jStar, yStar), mem_leastCostFeasibleSet_iff.mpr hFeas⟩
  have hLbLe := leastCostBendersLB_le_leastCostOptimalValue hLam hNeLC hBddMaster
  have hUbGe := leastCostOptimalValue_le_leastCostBendersUB hPoly hxIter hRec hBddSub hBddLC
  have hCert := leastCost_eps_optimal_of_gap_le hLBPos hδ hLbLe hUbGe hGap
  have hObjEq := decomposedMGACost_eq_leastCostObj_of_forall_isSubproblemOptimal (c := c) hyStar
  refine ⟨jStar, yStar, hFeas, hObjEq.symm.trans hjEq, hjEq, ?_, ?_⟩
  · rwa [hjEq]
  · rw [hjEq]; exact hCert.2.1

end LeastCostStopping

/-! ### 3. Approximated MGA master problem, stopping criteria, and finite termination -/

section ApproxMGA
variable {P n m r ι : Type*} [Fintype P] [Fintype n] [Fintype m]

section Defs
variable (c : n → ℝ) (d : P → m → ℝ) (A : P → Matrix r n ℝ) (B : P → Matrix r m ℝ) (b : P → r → ℝ)
  (X : Set (n → ℝ)) (Y : P → Set (m → ℝ)) (xIter : ι → n → ℝ) (lam : ι → P → n → ℝ)

/-- Feasibility of `(x, θ)` in the approximated MGA cutting-plane master problem with budget `ε`. -/
def IsApproxMGAFeasible (ε : ℝ) (x : n → ℝ) (θ : P → ℝ) : Prop :=
  c ⬝ᵥ x + ∑ p : P, θ p ≤ ε ∧ IsLeastCostMasterFeasible d A B b X Y xIter lam x θ
lemma isApproxMGAFeasible_def (ε : ℝ) (x : n → ℝ) (θ : P → ℝ) :
    IsApproxMGAFeasible c d A B b X Y xIter lam ε x θ =
      (c ⬝ᵥ x + ∑ p : P, θ p ≤ ε ∧ IsLeastCostMasterFeasible d A B b X Y xIter lam x θ) := rfl
/-- Feasible set of the approximated MGA cutting-plane master problem in `(n → ℝ) × (P → ℝ)`. -/
def approxMGAFeasibleSet (ε : ℝ) : Set ((n → ℝ) × (P → ℝ)) :=
  {xθ | IsApproxMGAFeasible c d A B b X Y xIter lam ε xθ.1 xθ.2}
lemma approxMGAFeasibleSet_def (ε : ℝ) : approxMGAFeasibleSet c d A B b X Y xIter lam ε =
    {xθ | IsApproxMGAFeasible c d A B b X Y xIter lam ε xθ.1 xθ.2} := rfl
/-- Optimality of `(x, θ)` for the approximated MGA master problem at weight `w` and budget `ε`. -/
def IsApproxMGAOptimal (w : n → ℝ) (ε : ℝ) (x : n → ℝ) (θ : P → ℝ) : Prop :=
  IsApproxMGAFeasible c d A B b X Y xIter lam ε x θ ∧
    ∀ x' θ', IsApproxMGAFeasible c d A B b X Y xIter lam ε x' θ' → mgaObj w x ≤ mgaObj w x'
lemma isApproxMGAOptimal_def (w : n → ℝ) (ε : ℝ) (x : n → ℝ) (θ : P → ℝ) :
    IsApproxMGAOptimal c d A B b X Y xIter lam w ε x θ =
      (IsApproxMGAFeasible c d A B b X Y xIter lam ε x θ ∧
        ∀ x' θ', IsApproxMGAFeasible c d A B b X Y xIter lam ε x' θ' →
          mgaObj w x ≤ mgaObj w x') := rfl
/-- Infimal objective value of the approximated MGA master problem over `approxMGAFeasibleSet`. -/
noncomputable def approxMGAOptimalValue (w : n → ℝ) (ε : ℝ) : ℝ :=
  sInf ((fun xθ ↦ mgaObj w xθ.1) '' approxMGAFeasibleSet c d A B b X Y xIter lam ε)
lemma approxMGAOptimalValue_def (w : n → ℝ) (ε : ℝ) :
    approxMGAOptimalValue c d A B b X Y xIter lam w ε =
      sInf ((fun xθ ↦ mgaObj w xθ.1) '' approxMGAFeasibleSet c d A B b X Y xIter lam ε) := rfl
@[simp, grind =] lemma approxMGAOptimalValue_apply (w : n → ℝ) (ε : ℝ) :
    approxMGAOptimalValue c d A B b X Y xIter lam w ε =
      sInf ((fun xθ ↦ mgaObj w xθ.1) '' approxMGAFeasibleSet c d A B b X Y xIter lam ε) := rfl
end Defs

variable {c : n → ℝ} {d : P → m → ℝ} {A : P → Matrix r n ℝ} {B : P → Matrix r m ℝ}
  {b : P → r → ℝ} {X : Set (n → ℝ)} {Y : P → Set (m → ℝ)}
  {xIter : ι → n → ℝ} {lam : ι → P → n → ℝ}
  {w : n → ℝ} {ε δMGA : ℝ} {x x' xHat xk : n → ℝ} {θ θ' θHat θk : P → ℝ}

@[simp, grind =] lemma isApproxMGAFeasible_iff :
    IsApproxMGAFeasible c d A B b X Y xIter lam ε x θ ↔
      c ⬝ᵥ x + ∑ p : P, θ p ≤ ε ∧ IsLeastCostMasterFeasible d A B b X Y xIter lam x θ := Iff.rfl
@[simp, grind =] lemma mem_approxMGAFeasibleSet_iff {xθ : (n → ℝ) × (P → ℝ)} :
    xθ ∈ approxMGAFeasibleSet c d A B b X Y xIter lam ε ↔
      IsApproxMGAFeasible c d A B b X Y xIter lam ε xθ.1 xθ.2 := Iff.rfl
@[simp, grind =] lemma isApproxMGAOptimal_iff :
    IsApproxMGAOptimal c d A B b X Y xIter lam w ε x θ ↔
      IsApproxMGAFeasible c d A B b X Y xIter lam ε x θ ∧
        ∀ x' θ', IsApproxMGAFeasible c d A B b X Y xIter lam ε x' θ' →
          mgaObj w x ≤ mgaObj w x' := Iff.rfl
/-- Expanded constraint characterization of `IsApproxMGAFeasible`. -/
theorem isApproxMGAFeasible_iff_expanded :
    IsApproxMGAFeasible c d A B b X Y xIter lam ε x θ ↔ c ⬝ᵥ x + ∑ p : P, θ p ≤ ε ∧ x ∈ X ∧
      ∀ (p : P) (j : ι),
        bendersAffineCut (xIter j) (lam j p) (subproblemCost d A B b Y p (xIter j)) x ≤ θ p := by
  rw [isApproxMGAFeasible_iff, isLeastCostMasterFeasible_iff]
/-- Surrogate total-cost budget inequality of an approximated MGA feasible pair. -/
theorem IsApproxMGAFeasible.cost_le
    (h : IsApproxMGAFeasible c d A B b X Y xIter lam ε x θ) : c ⬝ᵥ x + ∑ p : P, θ p ≤ ε := h.1
/-- Underlying least-cost master feasibility of an approximated MGA feasible pair. -/
theorem IsApproxMGAFeasible.isLeastCostMasterFeasible
    (h : IsApproxMGAFeasible c d A B b X Y xIter lam ε x θ) :
    IsLeastCostMasterFeasible d A B b X Y xIter lam x θ := h.2
/-- Planning-domain membership of an approximated MGA feasible pair. -/
theorem IsApproxMGAFeasible.mem_plan
    (h : IsApproxMGAFeasible c d A B b X Y xIter lam ε x θ) : x ∈ X := h.2.mem_plan
/-- Period `p`, iterate `j` cut inequality satisfied by an approximated MGA feasible pair. -/
theorem IsApproxMGAFeasible.cut_le
    (h : IsApproxMGAFeasible c d A B b X Y xIter lam ε x θ) (p : P) (j : ι) :
    bendersAffineCut (xIter j) (lam j p) (subproblemCost d A B b Y p (xIter j)) x ≤ θ p :=
  h.2.cut_le p j
/-- Every optimal solution of the approximated MGA master problem is feasible for it. -/
theorem IsApproxMGAOptimal.isApproxMGAFeasible
    (h : IsApproxMGAOptimal c d A B b X Y xIter lam w ε x θ) :
    IsApproxMGAFeasible c d A B b X Y xIter lam ε x θ := h.1
/-- Objective bound of an approximated MGA optimal solution against any feasible competitor. -/
theorem IsApproxMGAOptimal.mgaObj_le
    (h : IsApproxMGAOptimal c d A B b X Y xIter lam w ε x θ)
    (h' : IsApproxMGAFeasible c d A B b X Y xIter lam ε x' θ') : mgaObj w x ≤ mgaObj w x' :=
  h.2 x' θ' h'
/-- Any optimal solution `(x, θ)` of the approximated MGA problem achieves `approxMGAOptimalValue`.
-/
theorem IsApproxMGAOptimal.mgaObj_eq_approxMGAOptimalValue
    (hOpt : IsApproxMGAOptimal c d A B b X Y xIter lam w ε x θ) :
    mgaObj w x = approxMGAOptimalValue c d A B b X Y xIter lam w ε := by
  rw [approxMGAOptimalValue_apply]
  exact (sInf_eq_value_of_isMinOn (S := approxMGAFeasibleSet c d A B b X Y xIter lam ε)
    (f := fun xθ ↦ mgaObj w xθ.1) (x := (x, θ)) (fun xθ hxθ ↦ hOpt.2 xθ.1 xθ.2 hxθ) hOpt.1).symm

/-- Embedding an older cut family into a richer cut family via `φ : ι → ι'` shrinks
`approxMGAFeasibleSet`. -/
theorem approxMGAFeasibleSet_subset_of_embed {ι' : Type*}
    {xIter₁ : ι → n → ℝ} {lam₁ : ι → P → n → ℝ} {xIter₂ : ι' → n → ℝ} {lam₂ : ι' → P → n → ℝ}
    (φ : ι → ι') (hxIter : ∀ j : ι, xIter₂ (φ j) = xIter₁ j)
    (hLam : ∀ (j : ι) (p : P), lam₂ (φ j) p = lam₁ j p) :
    approxMGAFeasibleSet c d A B b X Y xIter₂ lam₂ ε ⊆
      approxMGAFeasibleSet c d A B b X Y xIter₁ lam₁ ε := by
  rintro ⟨x', θ'⟩ hFeas
  rw [mem_approxMGAFeasibleSet_iff, isApproxMGAFeasible_iff] at hFeas ⊢
  exact ⟨hFeas.1, leastCostMasterFeasibleSet_subset_of_embed φ hxIter hLam hFeas.2⟩

/-- Relaxation property of the approximated MGA master problem: when all accumulated multipliers
`lam j p` are valid and operational recourse holds at `x` in every period, any `x` feasible for the
decomposed MGA problem lifts to `(x, fun p ↦ subproblemCost d A B b Y p x)`. -/
theorem isApproxMGAFeasible_of_isDecomposedMGAFeasible
    (hLam : ∀ (j : ι) (p : P), IsSubproblemLagrangeMultiplier d A B b Y p (xIter j) (lam j p))
    (hRec : ∀ p : P, (subproblemFeasibleSet A B b Y p x).Nonempty)
    (hFeas : IsDecomposedMGAFeasible c d A B b X Y ε x) :
    IsApproxMGAFeasible c d A B b X Y xIter lam ε x (fun p ↦ subproblemCost d A B b Y p x) := by
  rw [isApproxMGAFeasible_iff]
  have hCost : c ⬝ᵥ x + ∑ p : P, subproblemCost d A B b Y p x ≤ ε := by
    rw [← decomposedMGACost_apply]; exact hFeas.decomposedMGACost_le
  exact ⟨hCost, isLeastCostMasterFeasible_subproblemCost hLam hFeas.mem_plan hRec⟩

/-- Lower-bound property at an optimal approximated MGA solution `(xHat, θHat)` against any
decomposed MGA feasible vector `x`. -/
theorem isApproxMGAOptimal_mgaObj_le_of_isDecomposedMGAFeasible
    (hLam : ∀ (j : ι) (p : P), IsSubproblemLagrangeMultiplier d A B b Y p (xIter j) (lam j p))
    (hRec : ∀ x' ∈ X, ∀ p : P, (subproblemFeasibleSet A B b Y p x').Nonempty)
    (hOpt : IsApproxMGAOptimal c d A B b X Y xIter lam w ε xHat θHat)
    (hFeas : IsDecomposedMGAFeasible c d A B b X Y ε x) :
    mgaObj w xHat ≤ mgaObj w x :=
  hOpt.mgaObj_le
    (isApproxMGAFeasible_of_isDecomposedMGAFeasible hLam (hRec x hFeas.mem_plan) hFeas)

/-- Infimal lower-bound theorem: `approxMGAOptimalValue` underestimates `decomposedMGAOptimalValue`
under valid multipliers, operational recourse on `X`, nonemptiness, and boundedness below. -/
theorem approxMGAOptimalValue_le_decomposedMGAOptimalValue
    (hLam : ∀ (j : ι) (p : P), IsSubproblemLagrangeMultiplier d A B b Y p (xIter j) (lam j p))
    (hRec : ∀ x' ∈ X, ∀ p : P, (subproblemFeasibleSet A B b Y p x').Nonempty)
    (hNe : (decomposedMGAFeasibleSet c d A B b X Y ε).Nonempty)
    (hBdd : BddBelow ((fun xθ ↦ mgaObj w xθ.1) '' approxMGAFeasibleSet c d A B b X Y xIter lam ε)) :
    approxMGAOptimalValue c d A B b X Y xIter lam w ε ≤
      decomposedMGAOptimalValue c d A B b X Y w ε := by
  rw [decomposedMGAOptimalValue_apply]; refine le_csInf (hNe.image _) ?_
  rintro _ ⟨x', hx', rfl⟩; rw [mem_decomposedMGAFeasibleSet_iff] at hx'
  have hApp := isApproxMGAFeasible_of_isDecomposedMGAFeasible hLam (hRec x' hx'.mem_plan) hx'
  rw [approxMGAOptimalValue_apply]
  exact csInf_le hBdd ⟨(x', fun p ↦ subproblemCost d A B b Y p x'),
    mem_approxMGAFeasibleSet_iff.mpr hApp, rfl⟩

/-- Adding cuts via an embedding `φ : ι → ι'` monotonically tightens `approxMGAOptimalValue`. -/
theorem approxMGAOptimalValue_mono_cuts {ι' : Type*}
    {xIter₁ : ι → n → ℝ} {lam₁ : ι → P → n → ℝ} {xIter₂ : ι' → n → ℝ} {lam₂ : ι' → P → n → ℝ}
    (φ : ι → ι') (hxIter : ∀ j : ι, xIter₂ (φ j) = xIter₁ j)
    (hLam : ∀ (j : ι) (p : P), lam₂ (φ j) p = lam₁ j p)
    (hNe : (approxMGAFeasibleSet c d A B b X Y xIter₂ lam₂ ε).Nonempty)
    (hBdd : BddBelow ((fun xθ ↦ mgaObj w xθ.1) ''
      approxMGAFeasibleSet c d A B b X Y xIter₁ lam₁ ε)) :
    approxMGAOptimalValue c d A B b X Y xIter₁ lam₁ w ε ≤
      approxMGAOptimalValue c d A B b X Y xIter₂ lam₂ w ε := by
  rw [approxMGAOptimalValue_apply, approxMGAOptimalValue_apply]
  exact csInf_le_csInf_of_relaxation (approxMGAFeasibleSet_subset_of_embed φ hxIter hLam) hNe hBdd

/-- Exact budget-stopping optimality: if `(xHat, θHat)` is optimal for the approximated MGA master
problem under valid multipliers and operational recourse on `X`, and satisfies
`decomposedMGACost c d A B b Y xHat ≤ ε`, then `xHat` is optimal for the decomposed MGA problem. -/
theorem isDecomposedMGAOptimal_of_isApproxMGAOptimal_exact
    (hLam : ∀ (j : ι) (p : P), IsSubproblemLagrangeMultiplier d A B b Y p (xIter j) (lam j p))
    (hRec : ∀ x' ∈ X, ∀ p : P, (subproblemFeasibleSet A B b Y p x').Nonempty)
    (hOpt : IsApproxMGAOptimal c d A B b X Y xIter lam w ε xHat θHat)
    (hBudget : decomposedMGACost c d A B b Y xHat ≤ ε) :
    IsDecomposedMGAOptimal c d A B b X Y w ε xHat :=
  isDecomposedMGAOptimal_iff.mpr
    ⟨isDecomposedMGAFeasible_iff.mpr ⟨hBudget, hOpt.isApproxMGAFeasible.mem_plan⟩,
      fun _ hx' ↦ isApproxMGAOptimal_mgaObj_le_of_isDecomposedMGAFeasible hLam hRec hOpt hx'⟩
/-- Under exact budget satisfaction at `(xHat, θHat)`, `approxMGAOptimalValue` and
`decomposedMGAOptimalValue` coincide and equal `mgaObj w xHat`. -/
theorem approxMGAOptimalValue_eq_decomposed_of_exact
    (hLam : ∀ (j : ι) (p : P), IsSubproblemLagrangeMultiplier d A B b Y p (xIter j) (lam j p))
    (hRec : ∀ x' ∈ X, ∀ p : P, (subproblemFeasibleSet A B b Y p x').Nonempty)
    (hOpt : IsApproxMGAOptimal c d A B b X Y xIter lam w ε xHat θHat)
    (hBudget : decomposedMGACost c d A B b Y xHat ≤ ε) :
    approxMGAOptimalValue c d A B b X Y xIter lam w ε =
      decomposedMGAOptimalValue c d A B b X Y w ε ∧
      mgaObj w xHat = decomposedMGAOptimalValue c d A B b X Y w ε := by
  have hDec := isDecomposedMGAOptimal_of_isApproxMGAOptimal_exact hLam hRec hOpt hBudget
  have hValDec := hDec.mgaObj_eq_decomposedMGAOptimalValue
  exact ⟨hOpt.mgaObj_eq_approxMGAOptimalValue.symm.trans hValDec, hValDec⟩
/-- Lifting an exact-budget optimal solution `(xHat, θHat)` of the approximated MGA master problem
to an optimal joint solution `(xHat, yHat)` of the monolithic MGA problem on polyhedral `Y p`. -/
theorem exists_isMonolithicMGAOptimal_of_isApproxMGAOptimal_exact [Finite r]
    (hPoly : ∀ p : P, TauCeti.IsConvexPolyhedron (Y p))
    (hRec : ∀ x' ∈ X, ∀ p : P, (subproblemFeasibleSet A B b Y p x').Nonempty)
    (hBdd : ∀ x' ∈ X, ∀ p : P, BddBelow ((d p ⬝ᵥ ·) '' subproblemFeasibleSet A B b Y p x'))
    (hLam : ∀ (j : ι) (p : P), IsSubproblemLagrangeMultiplier d A B b Y p (xIter j) (lam j p))
    (hOpt : IsApproxMGAOptimal c d A B b X Y xIter lam w ε xHat θHat)
    (hBudget : decomposedMGACost c d A B b Y xHat ≤ ε) :
    ∃ yHat : P → m → ℝ, (∀ p : P, IsSubproblemOptimal d A B b Y p xHat (yHat p)) ∧
      IsMonolithicMGAOptimal c d A B b X Y w ε xHat yHat :=
  exists_isMonolithicMGAOptimal_of_isDecomposedMGAOptimal hPoly hRec hBdd
    (isDecomposedMGAOptimal_of_isApproxMGAOptimal_exact hLam hRec hOpt hBudget)
/-- Approximate budget-stopping certificate for `0 ≤ ε` and `0 ≤ δMGA` when
`decomposedMGACost c d A B b Y xk ≤ ε * (1 + δMGA)`. -/
theorem approx_stopping_certificate_of_isApproxMGAOptimal
    (hε : 0 ≤ ε) (hδ : 0 ≤ δMGA)
    (hLam : ∀ (j : ι) (p : P), IsSubproblemLagrangeMultiplier d A B b Y p (xIter j) (lam j p))
    (hRec : ∀ x' ∈ X, ∀ p : P, (subproblemFeasibleSet A B b Y p x').Nonempty)
    (hOpt : IsApproxMGAOptimal c d A B b X Y xIter lam w ε xk θk)
    (hStop : decomposedMGACost c d A B b Y xk ≤ ε * (1 + δMGA)) :
    IsDecomposedMGAFeasible c d A B b X Y (ε * (1 + δMGA)) xk ∧
      decomposedMGAFeasibleSet c d A B b X Y ε ⊆
        decomposedMGAFeasibleSet c d A B b X Y (ε * (1 + δMGA)) ∧
      ∀ x, IsDecomposedMGAFeasible c d A B b X Y ε x → mgaObj w xk ≤ mgaObj w x := by
  have hSlackNonneg : 0 ≤ ε * δMGA := mul_nonneg hε hδ
  have hSub : decomposedMGAFeasibleSet c d A B b X Y ε ⊆
      decomposedMGAFeasibleSet c d A B b X Y (ε * (1 + δMGA)) := by
    intro x' hx'; rw [mem_decomposedMGAFeasibleSet_iff, isDecomposedMGAFeasible_iff] at hx' ⊢
    exact ⟨by linarith [hx'.1], hx'.2⟩
  exact ⟨isDecomposedMGAFeasible_iff.mpr ⟨hStop, hOpt.isApproxMGAFeasible.mem_plan⟩, hSub,
    fun _ hx ↦ isApproxMGAOptimal_mgaObj_le_of_isDecomposedMGAFeasible hLam hRec hOpt hx⟩
/-- At zero relative budget tolerance (`δMGA = 0`), approximate stopping recovers exact decomposed
MGA optimality. -/
theorem isDecomposedMGAOptimal_of_approx_stopping_zero
    (hLam : ∀ (j : ι) (p : P), IsSubproblemLagrangeMultiplier d A B b Y p (xIter j) (lam j p))
    (hRec : ∀ x' ∈ X, ∀ p : P, (subproblemFeasibleSet A B b Y p x').Nonempty)
    (hOpt : IsApproxMGAOptimal c d A B b X Y xIter lam w ε xk θk)
    (hStop : decomposedMGACost c d A B b Y xk ≤ ε * (1 + 0)) :
    IsDecomposedMGAOptimal c d A B b X Y w ε xk := by
  rw [add_zero, mul_one] at hStop
  exact isDecomposedMGAOptimal_of_isApproxMGAOptimal_exact hLam hRec hOpt hStop
/-- Strict subproblem cut violation on non-termination for `0 ≤ ε` and `0 ≤ δMGA`. -/
theorem exists_strict_cut_violation_of_not_terminated
    (hε : 0 ≤ ε) (hδ : 0 ≤ δMGA) (hFeas : IsApproxMGAFeasible c d A B b X Y xIter lam ε xk θk)
    (hNotStop : ¬ (decomposedMGACost c d A B b Y xk ≤ ε * (1 + δMGA))) :
    ∃ p : P, θk p < subproblemCost d A B b Y p xk := by
  by_contra hAll; push Not at hAll
  have hSumLe : ∑ p : P, subproblemCost d A B b Y p xk ≤ ∑ p : P, θk p :=
    Finset.sum_le_sum fun p _ ↦ hAll p
  have hCostLe : decomposedMGACost c d A B b Y xk ≤ ε := by
    rw [decomposedMGACost_apply]; linarith [hFeas.cost_le]
  have hSlackNonneg : 0 ≤ ε * δMGA := mul_nonneg hε hδ
  exact hNotStop (by linarith)
/-- Strict newly-anchored Benders cut violation on non-termination. -/
theorem exists_strict_bendersAffineCut_violation_of_not_terminated
    (hε : 0 ≤ ε) (hδ : 0 ≤ δMGA) (hFeas : IsApproxMGAFeasible c d A B b X Y xIter lam ε xk θk)
    (hNotStop : ¬ (decomposedMGACost c d A B b Y xk ≤ ε * (1 + δMGA))) (lamNew : P → n → ℝ) :
    ∃ p : P, θk p < bendersAffineCut xk (lamNew p) (subproblemCost d A B b Y p xk) xk := by
  obtain ⟨p, hp⟩ := exists_strict_cut_violation_of_not_terminated hε hδ hFeas hNotStop
  exact ⟨p, by rwa [bendersAffineCut_self]⟩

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

/-- Finite termination of the MGA cutting-plane loop over any finite pool `C` of candidate
period-anchor-multiplier cut generators `(p, x₀, lam₀)`: if every non-terminating step `t` produces
a cut generator `cutGen t ∈ C` strictly violated by `(x t, θ t)` and retained at all subsequent
steps `s > t`, then cut generators on non-terminated steps are pairwise distinct and the loop
satisfies `decomposedMGACost c d A B b Y (x T) ≤ ε * (1 + δMGA)` at some step `T ≤ C.ncard`. -/
theorem mga_cuttingPlane_finite_termination
    {C : Set (P × (n → ℝ) × (n → ℝ))} (hC : C.Finite)
    {x : ℕ → n → ℝ} {θ : ℕ → P → ℝ} {cutGen : ℕ → P × (n → ℝ) × (n → ℝ)}
    (hRetain : ∀ s t, s < t → ¬ (decomposedMGACost c d A B b Y (x s) ≤ ε * (1 + δMGA)) →
      bendersAffineCut (cutGen s).2.1 (cutGen s).2.2
        (subproblemCost d A B b Y (cutGen s).1 (cutGen s).2.1) (x t) ≤ θ t (cutGen s).1)
    (hSep : ∀ t, ¬ (decomposedMGACost c d A B b Y (x t) ≤ ε * (1 + δMGA)) →
      cutGen t ∈ C ∧ θ t (cutGen t).1 < bendersAffineCut (cutGen t).2.1 (cutGen t).2.2
        (subproblemCost d A B b Y (cutGen t).1 (cutGen t).2.1) (x t)) :
    let nonterm : Set ℕ := {t | ¬ (decomposedMGACost c d A B b Y (x t) ≤ ε * (1 + δMGA))}
    Set.InjOn cutGen nonterm ∧ nonterm.Finite ∧ nonterm.ncard ≤ C.ncard ∧
      ∃ T ≤ C.ncard, decomposedMGACost c d A B b Y (x T) ≤ ε * (1 + δMGA) := by
  let eval : (P × (n → ℝ) × (n → ℝ)) → ((n → ℝ) × (P → ℝ)) → ℝ := fun g xθ ↦
    bendersAffineCut g.2.1 g.2.2 (subproblemCost d A B b Y g.1 g.2.1) xθ.1 - xθ.2 g.1
  exact cuttingPlane_finite_termination hC eval (fun t ↦ (x t, θ t)) (fun _ ↦ 0) cutGen
    (fun t ↦ decomposedMGACost c d A B b Y (x t) ≤ ε * (1 + δMGA))
    (fun s t hst hs ↦ sub_nonpos.mpr (hRetain s t hst hs))
    (fun t ht ↦ ⟨(hSep t ht).1, sub_pos.mpr (hSep t ht).2⟩)

end ApproxMGA

/-! ### 4. Two-stage mixed-integer investment relaxation -/

section MixedIntCuts
variable {P n m r ι : Type*} [Fintype n] [Fintype m]
  {d : P → m → ℝ} {A : P → Matrix r n ℝ} {B : P → Matrix r m ℝ}
  {b : P → r → ℝ} {X : Set (n → ℝ)} {Y : P → Set (m → ℝ)}
  {xIter : ι → n → ℝ} {lam : ι → P → n → ℝ} {p : P} {x₀ lam₀ : n → ℝ}

/-- Cut validity across the continuous-to-integer transition: any subproblem Lagrangian multiplier
`lam₀` generated at a continuous-relaxation planning point `x₀` yields a valid
`Optimization.IsBendersCut` for `subproblemCost d A B b Y p` on `X ∩ mixedIntPoints I` whenever
operational recourse holds on `X`. -/
theorem isBendersCut_mixedInt_of_lp_relaxation (I : Set n)
    (hLam : IsSubproblemLagrangeMultiplier d A B b Y p x₀ lam₀)
    (hRec : ∀ x ∈ X, (subproblemFeasibleSet A B b Y p x).Nonempty) :
    IsBendersCut (X ∩ mixedIntPoints I) (subproblemCost d A B b Y p)
      (bendersAffineCut x₀ lam₀ (subproblemCost d A B b Y p x₀)) :=
  isBendersCut_bendersAffineCut hLam fun x hx ↦ hRec x hx.1

/-- Any family of subproblem Lagrangian multipliers `lam j p` accumulated during the continuous
investment relaxation forms a valid `Optimization.IsBendersCutFamily` on `X ∩ mixedIntPoints I`
whenever operational recourse holds on `X`. -/
theorem isBendersCutFamily_mixedInt_of_lp_relaxation (I : Set n)
    (hLam : ∀ j : ι, IsSubproblemLagrangeMultiplier d A B b Y p (xIter j) (lam j p))
    (hRec : ∀ x ∈ X, (subproblemFeasibleSet A B b Y p x).Nonempty) :
    IsBendersCutFamily (X ∩ mixedIntPoints I) (subproblemCost d A B b Y p)
      (fun j ↦ bendersAffineCut (xIter j) (lam j p) (subproblemCost d A B b Y p (xIter j))) :=
  isBendersCutFamily_bendersAffineCut hLam fun x hx ↦ hRec x hx.1

end MixedIntCuts

section MixedIntRelaxation
variable {P n m r ι : Type*} [Fintype P] [Fintype n] [Fintype m]
  {c : n → ℝ} {d : P → m → ℝ} {A : P → Matrix r n ℝ} {B : P → Matrix r m ℝ}
  {b : P → r → ℝ} {X : Set (n → ℝ)} {Y : P → Set (m → ℝ)}
  {xIter : ι → n → ℝ} {lam : ι → P → n → ℝ}
  {I : Set n} {w : n → ℝ} {ε : ℝ} {xHat : n → ℝ} {θHat : P → ℝ}

/-- Relaxing `X ∩ mixedIntPoints I` to `X` lower-bounds `decomposedMGAOptimalValue`. -/
theorem decomposedMGAOptimalValue_le_mixedInt
    (hNe : (decomposedMGAFeasibleSet c d A B b (X ∩ mixedIntPoints I) Y ε).Nonempty)
    (hBdd : BddBelow (mgaObj w '' decomposedMGAFeasibleSet c d A B b X Y ε)) :
    decomposedMGAOptimalValue c d A B b X Y w ε ≤
      decomposedMGAOptimalValue c d A B b (X ∩ mixedIntPoints I) Y w ε := by
  rw [decomposedMGAOptimalValue_apply, decomposedMGAOptimalValue_apply]
  refine csInf_le_csInf_of_relaxation ?_ hNe hBdd
  intro x hx; rw [mem_decomposedMGAFeasibleSet_iff, isDecomposedMGAFeasible_iff] at hx ⊢
  exact ⟨hx.1, hx.2.1⟩
/-- Relaxing `X ∩ mixedIntPoints I` to `X` lower-bounds `approxMGAOptimalValue`. -/
theorem approxMGAOptimalValue_le_mixedInt
    (hNe : (approxMGAFeasibleSet c d A B b (X ∩ mixedIntPoints I) Y xIter lam ε).Nonempty)
    (hBdd : BddBelow ((fun xθ ↦ mgaObj w xθ.1) '' approxMGAFeasibleSet c d A B b X Y xIter lam ε)) :
    approxMGAOptimalValue c d A B b X Y xIter lam w ε ≤
      approxMGAOptimalValue c d A B b (X ∩ mixedIntPoints I) Y xIter lam w ε := by
  rw [approxMGAOptimalValue_apply, approxMGAOptimalValue_apply]
  refine csInf_le_csInf_of_relaxation ?_ hNe hBdd
  rintro ⟨x, θ⟩ hx; rw [mem_approxMGAFeasibleSet_iff, isApproxMGAFeasible_iff_expanded] at hx ⊢
  exact ⟨hx.1, hx.2.1.1, hx.2.2⟩
/-- Relaxing `X ∩ mixedIntPoints I` to `X` lower-bounds `leastCostOptimalValue`. -/
theorem leastCostOptimalValue_le_mixedInt
    (hNe : (leastCostFeasibleSet A B b (X ∩ mixedIntPoints I) Y).Nonempty)
    (hBdd : BddBelow ((fun xy ↦ leastCostObj c d xy.1 xy.2) '' leastCostFeasibleSet A B b X Y)) :
    leastCostOptimalValue c d A B b X Y ≤
      leastCostOptimalValue c d A B b (X ∩ mixedIntPoints I) Y := by
  rw [leastCostOptimalValue_apply, leastCostOptimalValue_apply]
  refine csInf_le_csInf_of_relaxation ?_ hNe hBdd
  rintro ⟨x, y⟩ hxy; rw [mem_leastCostFeasibleSet_iff, isLeastCostFeasible_iff] at hxy ⊢
  exact ⟨hxy.1.1, hxy.2⟩
/-- Relaxing `X ∩ mixedIntPoints I` to `X` lower-bounds `leastCostBendersLB`. -/
theorem leastCostBendersLB_le_mixedInt
    (hNe : (leastCostMasterFeasibleSet d A B b (X ∩ mixedIntPoints I) Y xIter lam).Nonempty)
    (hBdd : BddBelow ((fun xθ ↦ leastCostMasterObj c xθ.1 xθ.2) ''
      leastCostMasterFeasibleSet d A B b X Y xIter lam)) :
    leastCostBendersLB c d A B b X Y xIter lam ≤
      leastCostBendersLB c d A B b (X ∩ mixedIntPoints I) Y xIter lam := by
  rw [leastCostBendersLB_apply, leastCostBendersLB_apply]
  refine csInf_le_csInf_of_relaxation ?_ hNe hBdd
  rintro ⟨x, θ⟩ hx; rw [mem_leastCostMasterFeasibleSet_iff, isLeastCostMasterFeasible_iff] at hx ⊢
  exact ⟨hx.1.1, hx.2⟩
/-- Second-stage mixed-integer optimality with retained continuous-relaxation cuts. -/
theorem isDecomposedMGAOptimal_mixedInt_of_isApproxMGAOptimal_exact
    (hLam : ∀ (j : ι) (p : P), IsSubproblemLagrangeMultiplier d A B b Y p (xIter j) (lam j p))
    (hRec : ∀ x ∈ X, ∀ p : P, (subproblemFeasibleSet A B b Y p x).Nonempty)
    (hOpt : IsApproxMGAOptimal c d A B b (X ∩ mixedIntPoints I) Y xIter lam w ε xHat θHat)
    (hBudget : decomposedMGACost c d A B b Y xHat ≤ ε) :
    IsDecomposedMGAOptimal c d A B b (X ∩ mixedIntPoints I) Y w ε xHat :=
  isDecomposedMGAOptimal_of_isApproxMGAOptimal_exact hLam (fun x hx ↦ hRec x hx.1) hOpt hBudget

/-- Second-stage mixed-integer approximate (`δMGA`) stopping certificate with retained
continuous-relaxation cuts. -/
theorem approx_stopping_certificate_mixedInt_of_isApproxMGAOptimal {δMGA : ℝ}
    (hε : 0 ≤ ε) (hδ : 0 ≤ δMGA)
    (hLam : ∀ (j : ι) (p : P), IsSubproblemLagrangeMultiplier d A B b Y p (xIter j) (lam j p))
    (hRec : ∀ x ∈ X, ∀ p : P, (subproblemFeasibleSet A B b Y p x).Nonempty)
    (hOpt : IsApproxMGAOptimal c d A B b (X ∩ mixedIntPoints I) Y xIter lam w ε xHat θHat)
    (hStop : decomposedMGACost c d A B b Y xHat ≤ ε * (1 + δMGA)) :
    IsDecomposedMGAFeasible c d A B b (X ∩ mixedIntPoints I) Y (ε * (1 + δMGA)) xHat ∧
      decomposedMGAFeasibleSet c d A B b (X ∩ mixedIntPoints I) Y ε ⊆
        decomposedMGAFeasibleSet c d A B b (X ∩ mixedIntPoints I) Y (ε * (1 + δMGA)) ∧
      ∀ x, IsDecomposedMGAFeasible c d A B b (X ∩ mixedIntPoints I) Y ε x →
        mgaObj w xHat ≤ mgaObj w x :=
  approx_stopping_certificate_of_isApproxMGAOptimal hε hδ hLam (fun x hx ↦ hRec x hx.1) hOpt hStop

end MixedIntRelaxation

/-! ### 5. Counterexample to subproblem-only upper-bound formula without fixed planning cost -/

section SubproblemOnlyUBCounterexample

/-- Counterexample showing that the subproblem-only minimum `paperSubproblemSumUB d A B b Y xIter`
is not in general an upper bound on `leastCostOptimalValue c d A B b X Y` when fixed planning costs
are positive: on a two-period (`P = Fin 2`), two-technology (`n = m = r = Fin 2`) polyhedral
capacity expansion problem with complete operational recourse on `X`, `(xLS, yLS)` is least-cost
optimal with `leastCostOptimalValue = 3` and `xLS` also minimizes the no-cut planning cost `c ⬝ᵥ ·`
over `X`, yet evaluating at `xIter 0 = xLS` gives `paperSubproblemSumUB = 2 < 3 =
leastCostOptimalValue`, whereas `leastCostBendersUB = 3 ≥ leastCostOptimalValue`. -/
theorem exists_counterexample_paperSubproblemSumUB_lt_leastCostOptimalValue :
    ∃ (c : Fin 2 → ℝ) (d : Fin 2 → Fin 2 → ℝ)
      (A B : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → Fin 2 → ℝ)
      (X : Set (Fin 2 → ℝ)) (Y : Fin 2 → Set (Fin 2 → ℝ))
      (xLS : Fin 2 → ℝ) (yLS : Fin 2 → Fin 2 → ℝ) (xIter : Fin 1 → Fin 2 → ℝ),
      TauCeti.IsConvexPolyhedron X ∧
      (∀ p, TauCeti.IsConvexPolyhedron (Y p)) ∧
      (∀ x ∈ X, ∀ p, (subproblemFeasibleSet A B b Y p x).Nonempty) ∧
      IsLeastCostOptimal c d A B b X Y xLS yLS ∧
      (∀ x ∈ X, c ⬝ᵥ xLS ≤ c ⬝ᵥ x) ∧
      (∀ j, xIter j ∈ X) ∧
      paperSubproblemSumUB d A B b Y xIter < leastCostOptimalValue c d A B b X Y ∧
      leastCostOptimalValue c d A B b X Y ≤ leastCostBendersUB c d A B b Y xIter := by
  let DY : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 then -1
    else if i = 1 then (if j = 0 then -1 else 0)
    else (if j = 1 then -1 else 0)
  let eY : Fin 3 → ℝ := fun i ↦ if i = 0 then -1 else 0
  let S : Set (Fin 2 → ℝ) := DY.halfspacePolyhedron eY
  have hSMem (v : Fin 2 → ℝ) : v ∈ S ↔ 1 ≤ v 0 + v 1 ∧ 0 ≤ v 0 ∧ 0 ≤ v 1 := by
    rw [Matrix.mem_halfspacePolyhedron_iff, Pi.le_def]
    refine ⟨fun hv ↦ ?_, fun ⟨hSum, hv0, hv1⟩ i ↦ ?_⟩
    · have h0 := hv 0; have h1 := hv 1; have h2 := hv 2
      simp only [DY, eY, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Fin.isValue, ↓reduceIte, Fin.reduceEq] at h0 h1 h2
      exact ⟨by linarith, by linarith, by linarith⟩
    · fin_cases i <;>
        simp only [DY, eY, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
          Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, ↓reduceIte, Fin.reduceEq] <;>
        linarith
  let c : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 else 2
  let d : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
  let A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ -1
  let B : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let b : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 0
  let X : Set (Fin 2 → ℝ) := S
  let Y : Fin 2 → Set (Fin 2 → ℝ) := fun _ ↦ S
  let xLS : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 else 0
  let yLS : Fin 2 → Fin 2 → ℝ := fun _ j ↦ if j = 0 then 1 else 0
  let xIter : Fin 1 → Fin 2 → ℝ := fun _ ↦ xLS
  have hPolyX : TauCeti.IsConvexPolyhedron X := isConvexPolyhedron_halfspacePolyhedron DY eY
  have hPoly : ∀ p : Fin 2, TauCeti.IsConvexPolyhedron (Y p) :=
    fun _ ↦ isConvexPolyhedron_halfspacePolyhedron DY eY
  have hRec : ∀ x ∈ X, ∀ p : Fin 2, (subproblemFeasibleSet A B b Y p x).Nonempty := by
    intro x hx _
    obtain ⟨hxSum, hx0, _⟩ := (hSMem x).mp hx
    let yCand : Fin 2 → ℝ := fun j ↦ if j = 0 then min (x 0) 1 else 1 - min (x 0) 1
    refine ⟨yCand, ?_⟩
    rw [mem_subproblemFeasibleSet_iff, isSubproblemFeasible_iff]
    refine ⟨(hSMem yCand).mpr ?_, ?_⟩
    · simp only [yCand, Fin.isValue, ↓reduceIte, Fin.reduceEq]
      exact ⟨by linarith, le_min hx0 zero_le_one, sub_nonneg.mpr (min_le_right (x 0) 1)⟩
    · rw [Pi.le_def, Fin.forall_fin_two]
      simp only [A, B, b, yCand, Matrix.neg_mulVec, Matrix.one_mulVec, Pi.add_apply,
        Pi.neg_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq]
      refine ⟨by linarith [min_le_left (x 0) 1], ?_⟩
      by_cases hle : x 0 ≤ 1
      · rw [min_eq_left hle]; linarith
      · rw [min_eq_right (le_of_not_ge hle)]; linarith
  have hLS : IsLeastCostOptimal c d A B b X Y xLS yLS := by
    refine ⟨⟨(hSMem xLS).mpr (by norm_num [xLS]), fun p ↦ ⟨(hSMem (yLS p)).mpr (by norm_num [yLS]),
      by rw [Pi.le_def, Fin.forall_fin_two]
         norm_num [A, B, b, xLS, yLS, Matrix.neg_mulVec, Matrix.one_mulVec]⟩⟩,
      fun x' y' hFeas' ↦ ?_⟩
    obtain ⟨hx'Sum, _, hx'1⟩ := (hSMem x').mp hFeas'.1
    obtain ⟨hy0Sum, _, _⟩ := (hSMem (y' 0)).mp (hFeas'.2 0).1
    obtain ⟨hy1Sum, _, _⟩ := (hSMem (y' 1)).mp (hFeas'.2 1).1
    simp only [leastCostObj_apply, c, d, xLS, yLS, dotProduct, Fin.sum_univ_two, Fin.isValue,
      ↓reduceIte, Fin.reduceEq, one_mul]
    linarith
  have hNoCutMin : ∀ x ∈ X, c ⬝ᵥ xLS ≤ c ⬝ᵥ x := by
    intro x hx
    obtain ⟨hxSum, _, hx1⟩ := (hSMem x).mp hx
    simp only [c, xLS, dotProduct, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, Fin.reduceEq]
    linarith
  have hOptVal : leastCostOptimalValue c d A B b X Y = 3 := by
    rw [← hLS.leastCostObj_eq_leastCostOptimalValue]
    norm_num [leastCostObj_apply, c, d, xLS, yLS, dotProduct, Fin.sum_univ_two]
  have hSubAtIter (p : Fin 2) : subproblemCost d A B b Y p (xIter 0) = 1 := by
    change subproblemCost d A B b Y p xLS = 1
    rw [← (hLS.isSubproblemOptimal p).dotProduct_eq_subproblemCost]
    norm_num [d, yLS, dotProduct, Fin.sum_univ_two]
  have hUBPaper : paperSubproblemSumUB d A B b Y xIter = 2 := by
    rw [paperSubproblemSumUB_apply]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.inf'_singleton,
      Fin.sum_univ_two, hSubAtIter]
    norm_num
  have hUBFixed : leastCostBendersUB c d A B b Y xIter = 3 := by
    rw [leastCostBendersUB_apply]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.inf'_singleton,
      decomposedMGACost_apply, Fin.sum_univ_two, hSubAtIter]
    norm_num [c, xIter, xLS, dotProduct, Fin.sum_univ_two]
  refine ⟨c, d, A, B, b, X, Y, xLS, yLS, xIter, hPolyX, hPoly, hRec, hLS, hNoCutMin, ?_, ?_, ?_⟩
  · intro _; exact (hSMem xLS).mpr (by norm_num [xLS])
  · rw [hUBPaper, hOptVal]; norm_num
  · rw [hUBFixed, hOptVal]

end SubproblemOnlyUBCounterexample

end Papers.arxiv_2510_26029
