module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hòa T. Bùi and Alberto De Marchi, "Cutting plane methods with gradient-based heuristics",
arXiv:2511.00520 (v1), https://arxiv.org/abs/2511.00520v1. Original paper copyright (c) 2025
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Optimization.IntegerProgramming.Basic
public import PaperLib.Optimization.IntegerProgramming.BlockFixing
public import TauCeti.Analysis.Convex.Differentiability

/-!
# Nonlinear Discrete Optimization, Cutting-Plane Models, and Cut Sets (`arXiv:2511.00520v1`)

Foundational problem formulation, cutting-plane outer approximations, and cut-tightening sets for
Hòa T. Bùi and Alberto De Marchi, *Cutting plane methods with gradient-based heuristics*
(`main.tex`, `arXiv:2511.00520v1`):

- **Discrete feasible domains**: integer lattice `intLattice n`, nonnegative integer lattice
  `natLattice n`, binary domain `binarySet n`, and bounded polyhedral discrete feasible sets
  `discreteFeasibleSet n P = intLattice n ∩ P`, with unit minimum separation and finiteness under
  boundedness (`norm_ge_one_of_mem_intLattice_ne`, `finite_intLattice_inter_of_isBounded`).
- **Cutting-plane model `CP(A)` (`\eqref{eq:thetaProblem}`)**: tangent linearization
  `tangentLinearization`, cutting-plane feasibility and optimality (`IsCuttingPlaneFeasible`,
  `IsCuttingPlaneOptimal`), existence of optimal cutting-plane solutions on finite nonempty sets,
  convex lower-bound guarantee (`cuttingPlaneOptimal_le_of_convex`), exact equivalence with `(NDP)`
  when `X ⊆ A` (`isMinOn_iff_isCuttingPlaneOptimal_of_subset`), and the concrete `Fin 1`
  counterexample showing why the cutting-plane value is a lower bound rather than an upper bound.
- **Cut sets with offset (`\eqref{eq:cutsDefinition}`, `\eqref{eq:offset_constraints}`, Sec. 3)**:
  `cutHalfspace`, `cutSet`, exclusion of points exceeding `ub - τ` (`notMem_cutSet_of_lt`),
  existence of positive offsets when the incumbent is not optimal
  (`exists_pos_offset_inter_cutSet_nonempty`), immediate nonemptiness of `X ∩ cutSet` at the
  lower-bound point `xLB` when `τ ≤ κg * (ub - lb)` (`isCuttingPlaneOptimal_mem_cutSet`), and the
  one-dimensional convex cut-dominance lemma (`tangentLinearization_le_of_ordered`).

## Main declarations

- `Papers.arxiv_2511_00520.intLattice`, `Papers.arxiv_2511_00520.natLattice`,
  `Papers.arxiv_2511_00520.binarySet`, `Papers.arxiv_2511_00520.discreteFeasibleSet`,
  `Papers.arxiv_2511_00520.norm_ge_one_of_mem_intLattice_ne`,
  `Papers.arxiv_2511_00520.finite_intLattice_subset_of_isBounded`,
  `Papers.arxiv_2511_00520.isCompact_of_isBounded_isConvexPolyhedron`,
  `Papers.arxiv_2511_00520.exists_isMinOn_ndp`.
- `Papers.arxiv_2511_00520.tangentLinearization`,
  `Papers.arxiv_2511_00520.tangentLinearization_le_of_convexOn`,
  `Papers.arxiv_2511_00520.IsCuttingPlaneFeasible`,
  `Papers.arxiv_2511_00520.IsCuttingPlaneOptimal`,
  `Papers.arxiv_2511_00520.exists_isCuttingPlaneOptimal`,
  `Papers.arxiv_2511_00520.cuttingPlaneOptimal_le_of_convex`,
  `Papers.arxiv_2511_00520.isMinOn_iff_isCuttingPlaneOptimal_of_subset`,
  `Papers.arxiv_2511_00520.isCuttingPlaneOptimal_iff_isMinOn_and_eq`,
  `Papers.arxiv_2511_00520.exists_cuttingPlaneOptimal_lt_min_witness`.
- `Papers.arxiv_2511_00520.cutHalfspace`, `Papers.arxiv_2511_00520.cutSet`,
  `Papers.arxiv_2511_00520.mem_cutSet_iff_offset_constraints`,
  `Papers.arxiv_2511_00520.notMem_cutSet_of_lt`,
  `Papers.arxiv_2511_00520.mem_cutSet_of_val_le`,
  `Papers.arxiv_2511_00520.exists_pos_offset_inter_cutSet_nonempty`,
  `Papers.arxiv_2511_00520.isCuttingPlaneOptimal_mem_cutSet`,
  `Papers.arxiv_2511_00520.tangentLinearization_le_of_ordered`,
  `Papers.arxiv_2511_00520.tangentLinearization_le_of_ordered_right`.

## Source correspondence

- `main.tex` (Section 1 `\label{eq:P}`, Section 1.1
  `\label{eq:thetaProblem}`, Section 3.1
  `\label{eq:offset_constraints}`, Section 3.2, Figure 1 `\label{fig:cvx_illustration}`).

## Formalization Notes

- Section 1.1 (lines 97 and 99) describes the convex cutting-plane model `CP(A)` as providing an
  "upper bound" for `(NDP)`: `cuttingPlaneOptimal_le_of_convex` establishes the valid lower bound
  `θ ≤ f y`, and `exists_cuttingPlaneOptimal_lt_min_witness` exhibits a convex binary counterexample
  with `θ = -1 < 0 = min f`. See `README.md#formalization-notes`.
-/

@[expose] public section

open Set
open scoped InnerProductSpace

namespace Papers.arxiv_2511_00520

/-! ### Integer, natural, binary, and polyhedral discrete sets -/

section DiscreteSets

/-- The integer lattice `ℤⁿ` embedded in `EuclideanSpace ℝ (Fin n)`. -/
def intLattice (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin n, ∃ z : ℤ, (z : ℝ) = x i}

lemma intLattice_def (n : ℕ) :
    intLattice n = {x | ∀ i : Fin n, ∃ z : ℤ, (z : ℝ) = x i} := rfl

@[simp, grind =]
lemma mem_intLattice_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ intLattice n ↔ ∀ i : Fin n, ∃ z : ℤ, (z : ℝ) = x i := Iff.rfl

/-- Bridge identifying `intLattice n` with `intPoints (Fin n)` via `WithLp.equiv 2`. -/
theorem mem_intLattice_iff_mem_intPoints {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ intLattice n ↔ WithLp.equiv 2 (Fin n → ℝ) x ∈ intPoints (Fin n) := by
  rw [mem_intLattice_iff, mem_intPoints_iff]
  rfl

/-- The nonnegative integer lattice `ℕⁿ` embedded in `EuclideanSpace ℝ (Fin n)`. -/
def natLattice (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin n, ∃ k : ℕ, (k : ℝ) = x i}

lemma natLattice_def (n : ℕ) :
    natLattice n = {x | ∀ i : Fin n, ∃ k : ℕ, (k : ℝ) = x i} := rfl

@[simp, grind =]
lemma mem_natLattice_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ natLattice n ↔ ∀ i : Fin n, ∃ k : ℕ, (k : ℝ) = x i := Iff.rfl

/-- Every point of `natLattice n` belongs to `intLattice n`. -/
theorem natLattice_subset_intLattice (n : ℕ) : natLattice n ⊆ intLattice n := fun _ hx i ↦
  let ⟨k, hk⟩ := hx i
  ⟨(k : ℤ), by simpa using hk⟩

/-- The binary hypercube `{0, 1}ⁿ` inside `EuclideanSpace ℝ (Fin n)`. -/
def binarySet (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | Optimization.IsBinaryVec (WithLp.equiv 2 (Fin n → ℝ) x)}

lemma binarySet_def (n : ℕ) :
    binarySet n = {x | Optimization.IsBinaryVec (WithLp.equiv 2 (Fin n → ℝ) x)} := rfl

@[simp, grind =]
lemma mem_binarySet_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ binarySet n ↔ ∀ i : Fin n, x i = 0 ∨ x i = 1 := by
  simp only [binarySet_def, mem_ofPred_eq, Optimization.isBinaryVec_iff,
    Optimization.isBinary_iff]
  rfl

/-- Every binary vector belongs to `natLattice n`. -/
theorem binarySet_subset_natLattice (n : ℕ) : binarySet n ⊆ natLattice n := fun _ hx i ↦ by
  rcases (mem_binarySet_iff.mp hx) i with h0 | h1
  · exact ⟨0, by simp [h0]⟩
  · exact ⟨1, by simp [h1]⟩

/-- Every binary vector belongs to `intLattice n`. -/
theorem binarySet_subset_intLattice (n : ℕ) : binarySet n ⊆ intLattice n :=
  (binarySet_subset_natLattice n).trans (natLattice_subset_intLattice n)

/-- The discrete feasible set `𝒳 := ℤⁿ ∩ P` of a nonlinear discrete optimization problem. -/
def discreteFeasibleSet (n : ℕ) (P : Set (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  intLattice n ∩ P

lemma discreteFeasibleSet_def (n : ℕ) (P : Set (EuclideanSpace ℝ (Fin n))) :
    discreteFeasibleSet n P = intLattice n ∩ P := rfl

@[simp, grind =]
lemma mem_discreteFeasibleSet_iff {n : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ discreteFeasibleSet n P ↔ x ∈ intLattice n ∧ x ∈ P := Iff.rfl

/-- Distinct points in `intLattice n` have Euclidean distance at least `1`. -/
theorem norm_ge_one_of_mem_intLattice_ne {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ intLattice n) (hy : y ∈ intLattice n) (hne : x ≠ y) :
    1 ≤ ‖x - y‖ := by
  have hex : ∃ i : Fin n, x i ≠ y i := by
    by_contra hAll
    push Not at hAll
    exact hne (PiLp.ext hAll)
  rcases hex with ⟨i, hi⟩
  rcases hx i with ⟨zx, hzx⟩
  rcases hy i with ⟨zy, hzy⟩
  have hzne : zx ≠ zy := fun hEq ↦ hi (by rw [← hzx, ← hzy, hEq])
  have hdiff_ge : (1 : ℝ) ≤ |(zx - zy : ℤ)| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hzne)
  have hcoord : (1 : ℝ) ≤ ‖(x - y) i‖ := by
    rw [Real.norm_eq_abs, PiLp.sub_apply, ← hzx, ← hzy]
    simpa [Int.cast_sub] using hdiff_ge
  exact le_trans hcoord (PiLp.norm_apply_le (x - y) i)

/-- Every bounded subset of `intLattice n` is finite. -/
theorem finite_intLattice_subset_of_isBounded {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : A ⊆ intLattice n) (hbdd : Bornology.IsBounded A) :
    A.Finite := by
  rcases hbdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin n)) with ⟨R, hR⟩
  let B : ℤ := ⌈max R 0⌉
  let Sbox : Set (Fin n → ℤ) := {z | ∀ i : Fin n, z i ∈ Finset.Icc (-B) B}
  have hSbox_fin : Sbox.Finite :=
    Set.Finite.pi' fun _ ↦ (Finset.Icc (-B) B).finite_toSet
  let castMap : (Fin n → ℤ) → EuclideanSpace ℝ (Fin n) :=
    fun z ↦ (WithLp.equiv 2 (Fin n → ℝ)).symm (fun i ↦ (z i : ℝ))
  refine (hSbox_fin.image castMap).subset fun x hxA ↦ ?_
  have hxi : ∀ i : Fin n, ∃ z : ℤ, (z : ℝ) = x i := hA hxA
  choose z hz using hxi
  have hxnorm : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hxA
  refine ⟨z, fun i ↦ Finset.mem_Icc.mpr ?_, PiLp.ext fun i ↦ hz i⟩
  have hleR : |(z i : ℝ)| ≤ max R 0 := by
    calc |(z i : ℝ)| = ‖x i‖ := by rw [hz i, Real.norm_eq_abs]
      _ ≤ ‖x‖ := PiLp.norm_apply_le x i
      _ ≤ max R 0 := hxnorm.trans (le_max_left R 0)
  have hleB : |(z i : ℝ)| ≤ (B : ℝ) := hleR.trans (Int.le_ceil _)
  have habs : |z i| ≤ B := by exact_mod_cast hleB
  exact abs_le.mp habs

/-- Every compact subset of `intLattice n` is finite. -/
theorem finite_intLattice_subset_of_isCompact {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : A ⊆ intLattice n) (hcpt : IsCompact A) : A.Finite :=
  finite_intLattice_subset_of_isBounded hA hcpt.isBounded

/-- For any bounded set `P`, `discreteFeasibleSet n P` is finite. -/
theorem finite_discreteFeasibleSet_of_isBounded {n : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))}
    (hbdd : Bornology.IsBounded P) :
    (discreteFeasibleSet n P).Finite :=
  finite_intLattice_subset_of_isBounded Set.inter_subset_left
    (hbdd.subset Set.inter_subset_right)

/-- Any bounded convex polyhedron `P` in `EuclideanSpace ℝ (Fin n)` is compact. -/
theorem isCompact_of_isBounded_isConvexPolyhedron {n : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin n))} (hP : TauCeti.IsConvexPolyhedron P)
    (hbdd : Bornology.IsBounded P) :
    IsCompact P :=
  Metric.isCompact_of_isClosed_isBounded hP.isClosed hbdd

/-- Every nonempty finite set admits a global minimizer of any real-valued objective `f`. -/
theorem exists_isMinOn_of_finite {E : Type*} {X : Set E} (f : E → ℝ)
    (hXfin : X.Finite) (hXne : X.Nonempty) :
    ∃ xStar ∈ X, IsMinOn f X xStar := by
  classical
  obtain ⟨xStar, hxMem, hmin⟩ := hXfin.toFinset.exists_min_image f
    (hXfin.toFinset_nonempty.mpr hXne)
  exact ⟨xStar, (hXfin.mem_toFinset).mp hxMem,
    fun y hy ↦ hmin y ((hXfin.mem_toFinset).mpr hy)⟩

/-- Existence of a global minimizer for a discrete polyhedral optimization problem: when `P` is a
bounded convex polyhedron and `discreteFeasibleSet n P` is nonempty, every real-valued objective
`f` attains its minimum on `discreteFeasibleSet n P`. -/
theorem exists_isMinOn_ndp {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {P : Set (EuclideanSpace ℝ (Fin n))} (hP : TauCeti.IsConvexPolyhedron P)
    (hbdd : Bornology.IsBounded P) (hne : (discreteFeasibleSet n P).Nonempty) :
    ∃ xStar ∈ discreteFeasibleSet n P, IsMinOn f (discreteFeasibleSet n P) xStar :=
  exists_isMinOn_of_finite f
    (finite_intLattice_subset_of_isBounded Set.inter_subset_left
      ((isCompact_of_isBounded_isConvexPolyhedron hP hbdd).isBounded.subset Set.inter_subset_right))
    hne

end DiscreteSets

/-! ### Tangent linearizations and the cutting-plane model `CP(A)` -/

section CuttingPlaneModel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- First-order tangent linearization `x ↦ f(xₐ) + ⟪∇f(xₐ), x - xₐ⟫` of `f` at `xₐ`. -/
noncomputable def tangentLinearization (f : E → ℝ) (xₐ x : E) : ℝ :=
  f xₐ + ⟪gradient f xₐ, x - xₐ⟫_ℝ

lemma tangentLinearization_def (f : E → ℝ) (xₐ x : E) :
    tangentLinearization f xₐ x = f xₐ + ⟪gradient f xₐ, x - xₐ⟫_ℝ := rfl

@[grind =]
lemma tangentLinearization_apply (f : E → ℝ) (xₐ x : E) :
    tangentLinearization f xₐ x = f xₐ + ⟪gradient f xₐ, x - xₐ⟫_ℝ := rfl

/-- Evaluating the tangent linearization of `f` at `xₐ` at the base point `xₐ` gives `f(xₐ)`. -/
@[simp]
theorem tangentLinearization_self (f : E → ℝ) (xₐ : E) :
    tangentLinearization f xₐ xₐ = f xₐ := by
  rw [tangentLinearization_apply, sub_self, inner_zero_right, add_zero]

/-- For a convex differentiable function `f`, every tangent linearization underestimates `f`. -/
theorem tangentLinearization_le_of_convexOn {f : E → ℝ} (hconv : ConvexOn ℝ Set.univ f)
    {xₐ : E} (hdiff : DifferentiableAt ℝ f xₐ) (x : E) :
    tangentLinearization f xₐ x ≤ f x := by
  have hle := hconv.inner_gradient_sub_le hdiff x
  rw [tangentLinearization_apply]
  linarith

/-- Feasibility for the cutting-plane model `CP(A)`: `x ∈ X` and `tangentLinearization f xₐ x ≤ θ`
for every `xₐ ∈ A`. -/
def IsCuttingPlaneFeasible (f : E → ℝ) (X A : Set E) (x : E) (θ : ℝ) : Prop :=
  x ∈ X ∧ ∀ xₐ ∈ A, tangentLinearization f xₐ x ≤ θ

lemma isCuttingPlaneFeasible_def (f : E → ℝ) (X A : Set E) (x : E) (θ : ℝ) :
    IsCuttingPlaneFeasible f X A x θ =
      (x ∈ X ∧ ∀ xₐ ∈ A, tangentLinearization f xₐ x ≤ θ) := rfl

@[simp, grind =]
lemma isCuttingPlaneFeasible_iff {f : E → ℝ} {X A : Set E} {x : E} {θ : ℝ} :
    IsCuttingPlaneFeasible f X A x θ ↔
      x ∈ X ∧ ∀ xₐ ∈ A, tangentLinearization f xₐ x ≤ θ := Iff.rfl

/-- Optimality for the cutting-plane model `CP(A)`. -/
def IsCuttingPlaneOptimal (f : E → ℝ) (X A : Set E) (x : E) (θ : ℝ) : Prop :=
  IsCuttingPlaneFeasible f X A x θ ∧
    ∀ y : E, ∀ η : ℝ, IsCuttingPlaneFeasible f X A y η → θ ≤ η

lemma isCuttingPlaneOptimal_def (f : E → ℝ) (X A : Set E) (x : E) (θ : ℝ) :
    IsCuttingPlaneOptimal f X A x θ =
      (IsCuttingPlaneFeasible f X A x θ ∧
        ∀ y : E, ∀ η : ℝ, IsCuttingPlaneFeasible f X A y η → θ ≤ η) := rfl

@[simp, grind =]
lemma isCuttingPlaneOptimal_iff {f : E → ℝ} {X A : Set E} {x : E} {θ : ℝ} :
    IsCuttingPlaneOptimal f X A x θ ↔
      IsCuttingPlaneFeasible f X A x θ ∧
        ∀ y : E, ∀ η : ℝ, IsCuttingPlaneFeasible f X A y η → θ ≤ η := Iff.rfl

/-- Pointwise cutting-plane lower approximation value `sup_{xₐ ∈ A} tangentLinearization f xₐ x`
for a finite nonempty oracle `A`. -/
noncomputable def cuttingPlaneValue (f : E → ℝ) (A : Set E) (x : E) : ℝ := by
  classical
  exact if h : A.Finite ∧ A.Nonempty then
    (h.1.toFinset).sup' (h.1.toFinset_nonempty.mpr h.2) fun xₐ ↦ tangentLinearization f xₐ x
  else 0

/-- Explicit finitary supremum formula for `cuttingPlaneValue f A x` when `A` is finite and
nonempty. -/
theorem cuttingPlaneValue_def (f : E → ℝ) {A : Set E} (hAfin : A.Finite) (hAne : A.Nonempty)
    (x : E) :
    cuttingPlaneValue f A x =
      by
        classical
        exact (hAfin.toFinset).sup' (hAfin.toFinset_nonempty.mpr hAne)
          fun xₐ ↦ tangentLinearization f xₐ x := by
  classical
  unfold cuttingPlaneValue
  split_ifs with h
  · rfl
  · exact absurd ⟨hAfin, hAne⟩ h

/-- For finite nonempty `A`, `tangentLinearization f xₐ x ≤ cuttingPlaneValue f A x` for `xₐ ∈ A`.
-/
theorem tangentLinearization_le_cuttingPlaneValue {f : E → ℝ} {A : Set E}
    (hAfin : A.Finite) (hAne : A.Nonempty) {xₐ : E} (hxₐ : xₐ ∈ A) (x : E) :
    tangentLinearization f xₐ x ≤ cuttingPlaneValue f A x := by
  classical
  rw [cuttingPlaneValue_def f hAfin hAne x]
  exact Finset.le_sup' (fun z ↦ tangentLinearization f z x) ((hAfin.mem_toFinset).mpr hxₐ)

/-- For finite nonempty `A`, `cuttingPlaneValue f A x ≤ θ` iff every cut at `xₐ ∈ A` is `≤ θ`. -/
theorem cuttingPlaneValue_le_iff {f : E → ℝ} {A : Set E} (hAfin : A.Finite) (hAne : A.Nonempty)
    {x : E} {θ : ℝ} :
    cuttingPlaneValue f A x ≤ θ ↔ ∀ xₐ ∈ A, tangentLinearization f xₐ x ≤ θ := by
  classical
  rw [cuttingPlaneValue_def f hAfin hAne x, Finset.sup'_le_iff]
  refine ⟨fun h xₐ hxₐ ↦ h xₐ ((hAfin.mem_toFinset).mpr hxₐ),
    fun h xₐ hxₐ ↦ h xₐ ((hAfin.mem_toFinset).mp hxₐ)⟩

/-- For finite nonempty `X` and `A`, the cutting-plane model `CP(A)` admits an optimal solution. -/
theorem exists_isCuttingPlaneOptimal (f : E → ℝ) {X A : Set E}
    (hXfin : X.Finite) (hXne : X.Nonempty) (hAfin : A.Finite) (hAne : A.Nonempty) :
    ∃ x ∈ X, ∃ θ : ℝ, IsCuttingPlaneOptimal f X A x θ := by
  obtain ⟨xStar, hxStarMem, hmin⟩ := exists_isMinOn_of_finite (cuttingPlaneValue f A) hXfin hXne
  refine ⟨xStar, hxStarMem, cuttingPlaneValue f A xStar, ?_, ?_⟩
  · exact ⟨hxStarMem, fun xₐ hxₐ ↦ tangentLinearization_le_cuttingPlaneValue hAfin hAne hxₐ xStar⟩
  · intro y η ⟨hyMem, hyCuts⟩
    exact le_trans (hmin hyMem) ((cuttingPlaneValue_le_iff hAfin hAne).mpr hyCuts)

/-- For a convex differentiable objective `f`, `(y, f y)` is feasible for `CP(A)` for every
`y ∈ X`. -/
theorem isCuttingPlaneFeasible_self_of_convex {f : E → ℝ} (hconv : ConvexOn ℝ Set.univ f)
    (hdiff : Differentiable ℝ f) {X A : Set E} {y : E} (hy : y ∈ X) :
    IsCuttingPlaneFeasible f X A y (f y) :=
  ⟨hy, fun xₐ _ ↦ tangentLinearization_le_of_convexOn hconv (hdiff xₐ) y⟩

/-- **Lower-bound property of `CP(A)`**: when `f` is convex and differentiable, any optimal
value `θ` of `CP(A)` is a valid *lower bound* for `(NDP)`, i.e. `θ ≤ f y` for all `y ∈ X`. -/
theorem cuttingPlaneOptimal_le_of_convex {f : E → ℝ} (hconv : ConvexOn ℝ Set.univ f)
    (hdiff : Differentiable ℝ f) {X A : Set E} {x : E} {θ : ℝ}
    (hopt : IsCuttingPlaneOptimal f X A x θ) {y : E} (hy : y ∈ X) :
    θ ≤ f y :=
  hopt.2 y (f y) (isCuttingPlaneFeasible_self_of_convex hconv hdiff hy)

/-- Monotonicity of cutting-plane lower bounds under adding cuts (`A ⊆ B`). -/
theorem cuttingPlaneOptimal_le_of_subset {f : E → ℝ} {X A B : Set E} (hAB : A ⊆ B)
    {xA xB : E} {θA θB : ℝ}
    (hoptA : IsCuttingPlaneOptimal f X A xA θA) (hoptB : IsCuttingPlaneOptimal f X B xB θB) :
    θA ≤ θB :=
  hoptA.2 xB θB ⟨hoptB.1.1, fun xₐ hxₐ ↦ hoptB.1.2 xₐ (hAB hxₐ)⟩

/-- **Equivalence between `(NDP)` and `CP(A)` when `X ⊆ A`**: for convex differentiable `f`,
`x*` is optimal for `(NDP)` iff `(x*, f x*)` is optimal for `CP(A)`. -/
theorem isMinOn_iff_isCuttingPlaneOptimal_of_subset {f : E → ℝ} (hconv : ConvexOn ℝ Set.univ f)
    (hdiff : Differentiable ℝ f) {X A : Set E} (hXA : X ⊆ A) {xStar : E} (hxStar : xStar ∈ X) :
    IsMinOn f X xStar ↔ IsCuttingPlaneOptimal f X A xStar (f xStar) := by
  refine ⟨fun hmin ↦ ?_, fun hopt y hy ↦ ?_⟩
  · refine ⟨isCuttingPlaneFeasible_self_of_convex hconv hdiff hxStar, fun y η ⟨hyX, hyCuts⟩ ↦ ?_⟩
    have hfy : f y ≤ η := by
      simpa [tangentLinearization_self] using hyCuts y (hXA hyX)
    exact le_trans (hmin hyX) hfy
  · exact cuttingPlaneOptimal_le_of_convex hconv hdiff hopt hy

/-- Exact equivalence of `(NDP)` and `CP(X)` at `A = X`: `(x*, θ*)` is optimal for `CP(X)` iff
`x*` is optimal for `(NDP)` and `θ* = f x*`. -/
theorem isCuttingPlaneOptimal_iff_isMinOn_and_eq {f : E → ℝ} (hconv : ConvexOn ℝ Set.univ f)
    (hdiff : Differentiable ℝ f) {X : Set E} {xStar : E} {θStar : ℝ} :
    IsCuttingPlaneOptimal f X X xStar θStar ↔
      xStar ∈ X ∧ IsMinOn f X xStar ∧ θStar = f xStar := by
  refine ⟨fun hopt ↦ ?_, fun ⟨hxStar, hmin, hθ⟩ ↦ ?_⟩
  · have hxStar : xStar ∈ X := hopt.1.1
    have hge : f xStar ≤ θStar := by
      simpa [tangentLinearization_self] using hopt.1.2 xStar hxStar
    have hle : θStar ≤ f xStar := cuttingPlaneOptimal_le_of_convex hconv hdiff hopt hxStar
    have hθeq : θStar = f xStar := le_antisymm hle hge
    refine ⟨hxStar, fun y hy ↦ ?_, hθeq⟩
    exact hθeq ▸ cuttingPlaneOptimal_le_of_convex hconv hdiff hopt hy
  · subst hθ
    exact (isMinOn_iff_isCuttingPlaneOptimal_of_subset hconv hdiff Subset.rfl hxStar).mp hmin

/-- **Lower-bound witness for `CP(A)`**: for `n = 1`, `P = [0, 1]`, `X = ℤ ∩ P = {0, 1}`, convex
smooth `f(x) = x²`, and `A = {1}`, `(0, -1)` is optimal for `CP(A)` with
`θ = -1 < 0 = min_{x ∈ X} f(x)`. -/
theorem exists_cuttingPlaneOptimal_lt_min_witness :
    ∃ (P : Set (EuclideanSpace ℝ (Fin 1))) (f : EuclideanSpace ℝ (Fin 1) → ℝ)
      (A : Set (EuclideanSpace ℝ (Fin 1))) (xStar xMin : EuclideanSpace ℝ (Fin 1)) (θ : ℝ),
      TauCeti.IsConvexPolyhedron P ∧ Bornology.IsBounded P ∧ P.Nonempty ∧
      ConvexOn ℝ Set.univ f ∧ Differentiable ℝ f ∧
      A.Nonempty ∧ A ⊆ discreteFeasibleSet 1 P ∧
      xMin ∈ discreteFeasibleSet 1 P ∧ IsMinOn f (discreteFeasibleSet 1 P) xMin ∧
      IsCuttingPlaneOptimal f (discreteFeasibleSet 1 P) A xStar θ ∧ θ < f xMin := by
  let P : Set (EuclideanSpace ℝ (Fin 1)) := {x | 0 ≤ x 0 ∧ x 0 ≤ 1}
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (x 0) ^ 2
  let x₀ : EuclideanSpace ℝ (Fin 1) := (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![0]
  let x₁ : EuclideanSpace ℝ (Fin 1) := (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![1]
  let A : Set (EuclideanSpace ℝ (Fin 1)) := {x₁}
  have hPpoly : TauCeti.IsConvexPolyhedron P := by
    let coord : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
        (EuclideanSpace.equiv (Fin 1) ℝ).toContinuousLinearMap
    let g₀ : EuclideanSpace ℝ (Fin 1) →ᴬ[ℝ] ℝ := (-coord).toContinuousAffineMap
    let g₁ : EuclideanSpace ℝ (Fin 1) →ᴬ[ℝ] ℝ :=
      coord.toContinuousAffineMap - ContinuousAffineMap.const ℝ (EuclideanSpace ℝ (Fin 1)) 1
    have hEq : P = {x | ∀ i : Fin 2, (if i = 0 then g₀ else g₁) x ≤ 0} := by
      ext x
      simp only [P, mem_ofPred_eq, Fin.forall_fin_two, Fin.isValue, ↓reduceIte,
        show (1 : Fin 2) ≠ 0 by decide, ContinuousAffineMap.coe_sub, ContinuousAffineMap.coe_const,
        ContinuousLinearMap.coe_toContinuousAffineMap, neg_apply,
        ContinuousLinearMap.comp_apply, Pi.sub_apply, Function.const_apply, g₀, g₁, coord,
        ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.proj_apply, sub_nonpos]
      exact ⟨fun ⟨h0, h1⟩ ↦ ⟨by change -(x 0) ≤ 0; linarith, h1⟩,
        fun ⟨h0, h1⟩ ↦ ⟨by change -(x 0) ≤ 0 at h0; linarith, h1⟩⟩
    rw [hEq]
    exact TauCeti.isConvexPolyhedron_setOf_forall _
  have hPbdd : Bornology.IsBounded P := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 1))]
    refine ⟨1, fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖x‖ ^ 2 ≤ 1 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
      have h0 : 0 ≤ x 0 := hx.1
      have h1 : x 0 ≤ 1 := hx.2
      nlinarith
    exact le_of_sq_le_sq hsq (by norm_num)
  have hx₀X : x₀ ∈ discreteFeasibleSet 1 P := by
    refine ⟨fun i ↦ ⟨0, by fin_cases i; simp [x₀]⟩, ?_⟩
    simp [P, x₀]
  have hx₁X : x₁ ∈ discreteFeasibleSet 1 P := by
    refine ⟨fun i ↦ ⟨1, by fin_cases i; simp [x₁]⟩, ?_⟩
    simp [P, x₁]
  have hPne : P.Nonempty := ⟨x₀, hx₀X.2⟩
  have hconv : ConvexOn ℝ Set.univ f := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    dsimp [f, smul_eq_mul]
    nlinarith [sq_nonneg (x 0 - y 0), mul_nonneg ha hb]
  let coord : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
      (EuclideanSpace.equiv (Fin 1) ℝ).toContinuousLinearMap
  have hcoord_hasDeriv (x : EuclideanSpace ℝ (Fin 1)) :
      HasGradientAt f ((2 * x 0) • EuclideanSpace.basisFun (Fin 1) ℝ 0) x := by
    have hp : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) coord x :=
      coord.hasFDerivAt
    have hsq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0 * z 0)
        (x 0 • coord + x 0 • coord) x := hp.mul hp
    have hsq' : HasFDerivAt f ((2 * x 0) • coord) x := by
      refine hsq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ ?_) |>.congr_fderiv ?_
      · simp [f, sq]
      · ext v; simp [two_mul, add_smul]
    rw [hasGradientAt_iff_hasFDerivAt]
    convert hsq' using 1
    ext v
    simp [coord, PiLp.inner_apply, EuclideanSpace.basisFun_apply]
  have hdiff : Differentiable ℝ f := fun x ↦ (hcoord_hasDeriv x).differentiableAt
  have hgrad (x : EuclideanSpace ℝ (Fin 1)) :
      gradient f x = (2 * x 0) • EuclideanSpace.basisFun (Fin 1) ℝ 0 :=
    (hcoord_hasDeriv x).gradient
  have htan (y : EuclideanSpace ℝ (Fin 1)) :
      tangentLinearization f x₁ y = 2 * y 0 - 1 := by
    rw [tangentLinearization_apply, hgrad x₁]
    have hx₁0 : x₁ 0 = 1 := by simp [x₁]
    have hfx₁ : f x₁ = 1 := by simp [f, hx₁0]
    rw [hfx₁, hx₁0, real_inner_smul_left, PiLp.inner_apply, Fin.sum_univ_one]
    simp [EuclideanSpace.basisFun_apply, hx₁0]
    ring
  have hmin : IsMinOn f (discreteFeasibleSet 1 P) x₀ := fun y _ ↦ by
    have fx₀ : f x₀ = 0 := by simp [f, x₀]
    rw [fx₀]
    exact sq_nonneg (y 0)
  have hopt : IsCuttingPlaneOptimal f (discreteFeasibleSet 1 P) A x₀ (-1) := by
    refine ⟨⟨hx₀X, fun xₐ hxₐ ↦ ?_⟩, fun y η ⟨hyX, hyCuts⟩ ↦ ?_⟩
    · rw [Set.mem_singleton_iff.mp hxₐ, htan x₀]
      have hx₀0 : x₀ 0 = 0 := by simp [x₀]
      linarith
    · have hcut := hyCuts x₁ (Set.mem_singleton x₁)
      rw [htan y] at hcut
      have hy0 : 0 ≤ y 0 := hyX.2.1
      linarith
  refine ⟨P, f, A, x₀, x₀, -1, hPpoly, hPbdd, hPne, hconv, hdiff,
    ⟨x₁, Set.mem_singleton x₁⟩, Set.singleton_subset_iff.mpr hx₁X, hx₀X, hmin, hopt, ?_⟩
  have fx₀ : f x₀ = 0 := by simp [f, x₀]
  linarith

end CuttingPlaneModel

/-! ### Cut sets `C_{A, UB}`, offset feasibility, and lower-bound cut geometry -/

section CutSets

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Half-space cut `F_{xₐ, ub} := {x | f(xₐ) + ⟪∇f(xₐ), x - xₐ⟫ ≤ ub - τ}`. -/
def cutHalfspace (f : E → ℝ) (xₐ : E) (ub τ : ℝ) : Set E :=
  {x | tangentLinearization f xₐ x ≤ ub - τ}

lemma cutHalfspace_def (f : E → ℝ) (xₐ : E) (ub τ : ℝ) :
    cutHalfspace f xₐ ub τ = {x | tangentLinearization f xₐ x ≤ ub - τ} := rfl

@[simp, grind =]
lemma mem_cutHalfspace_iff {f : E → ℝ} {xₐ : E} {ub τ : ℝ} {x : E} :
    x ∈ cutHalfspace f xₐ ub τ ↔ tangentLinearization f xₐ x ≤ ub - τ := Iff.rfl

/-- Cutting-plane intersection set `C_{A, ub} := ⋂_{xₐ ∈ A} F_{xₐ, ub}`. -/
def cutSet (f : E → ℝ) (A : Set E) (ub τ : ℝ) : Set E :=
  ⋂ xₐ ∈ A, cutHalfspace f xₐ ub τ

lemma cutSet_def (f : E → ℝ) (A : Set E) (ub τ : ℝ) :
    cutSet f A ub τ = ⋂ xₐ ∈ A, cutHalfspace f xₐ ub τ := rfl

@[simp, grind =]
lemma mem_cutSet_iff {f : E → ℝ} {A : Set E} {ub τ : ℝ} {x : E} :
    x ∈ cutSet f A ub τ ↔ ∀ xₐ ∈ A, tangentLinearization f xₐ x ≤ ub - τ := by
  simp [cutSet_def]

/-- Rearranged linear inequality characterization of membership in `cutSet`. -/
theorem mem_cutSet_iff_offset_constraints {f : E → ℝ} {A : Set E} {ub τ : ℝ} {x : E} :
    x ∈ cutSet f A ub τ ↔
      ∀ xₐ ∈ A, ⟪gradient f xₐ, x⟫_ℝ ≤ ub - τ - f xₐ + ⟪gradient f xₐ, xₐ⟫_ℝ := by
  rw [mem_cutSet_iff]
  refine forall₂_congr fun xₐ _ ↦ ?_
  rw [tangentLinearization_apply, inner_sub_right]
  constructor <;> intro h <;> linarith

/-- Any reference point `xₐ ∈ A` with `ub - τ < f xₐ` (in particular `f xₐ > ub` when `τ ≥ 0`,
or `f xₐ ≥ ub` when `τ > 0`) is excluded from `cutSet f A ub τ`. -/
theorem notMem_cutSet_of_lt {f : E → ℝ} {A : Set E} {ub τ : ℝ} {xₐ : E}
    (hxₐ : xₐ ∈ A) (hlt : ub - τ < f xₐ) :
    xₐ ∉ cutSet f A ub τ := by
  intro hmem
  have hle := (mem_cutSet_iff.mp hmem) xₐ hxₐ
  rw [tangentLinearization_self] at hle
  linarith

/-- For convex differentiable `f`, every point `x` with `f x ≤ ub - τ` belongs to `cutSet`. -/
theorem mem_cutSet_of_val_le {f : E → ℝ} (hconv : ConvexOn ℝ Set.univ f)
    (hdiff : Differentiable ℝ f) (A : Set E) {ub τ : ℝ} {x : E} (hx : f x ≤ ub - τ) :
    x ∈ cutSet f A ub τ :=
  mem_cutSet_iff.mpr fun xₐ _ ↦ (tangentLinearization_le_of_convexOn hconv (hdiff xₐ) x).trans hx

/-- **Existence of a strictly positive feasible offset**: whenever `f` is convex differentiable
and `ub` is strictly above the value of some `x* ∈ X`, there exists `τ > 0` such that
`X ∩ cutSet f A ub τ` is nonempty. -/
theorem exists_pos_offset_inter_cutSet_nonempty {f : E → ℝ} (hconv : ConvexOn ℝ Set.univ f)
    (hdiff : Differentiable ℝ f) {X A : Set E} {ub : ℝ}
    (hNonOpt : ∃ xStar ∈ X, f xStar < ub) :
    ∃ τ > (0 : ℝ), (X ∩ cutSet f A ub τ).Nonempty := by
  rcases hNonOpt with ⟨xStar, hxStar, hlt⟩
  refine ⟨ub - f xStar, sub_pos.mpr hlt, xStar, hxStar,
    mem_cutSet_of_val_le hconv hdiff A (by linarith)⟩

/-- **Immediate offset feasibility**: if `(xLB, lb)` is feasible for `CP(A)` and
`τ ≤ κg * (ub - lb)` with `κg ≤ 1` and `lb ≤ ub`, then `xLB` itself already lies in
`X ∩ cutSet f A ub τ`. -/
theorem isCuttingPlaneOptimal_mem_cutSet {f : E → ℝ} {X A : Set E} {xLB : E} {lb ub κg τ : ℝ}
    (hfeas : IsCuttingPlaneFeasible f X A xLB lb)
    (hκg : κg ≤ 1) (hgap : 0 ≤ ub - lb) (hτ : τ ≤ κg * (ub - lb)) :
    xLB ∈ X ∩ cutSet f A ub τ := by
  have hτle : τ ≤ ub - lb := hτ.trans (mul_le_of_le_one_left hgap hκg)
  refine ⟨hfeas.1, mem_cutSet_iff.mpr fun xₐ hxₐ ↦ ?_⟩
  exact (hfeas.2 xₐ hxₐ).trans (by linarith)

/-- **One-dimensional tangent cut dominance (left ordering)**: for convex differentiable
`f : ℝ → ℝ` and points `x ≤ x₁ ≤ x₂`, the tangent cut at `x₁` dominates (lies at or above) the
tangent cut at `x₂` at `x`. -/
theorem tangentLinearization_le_of_ordered {f : ℝ → ℝ} (hconv : ConvexOn ℝ Set.univ f)
    (hdiff : Differentiable ℝ f) {x x₁ x₂ : ℝ} (hx : x ≤ x₁) (hx₁₂ : x₁ ≤ x₂) :
    f x₂ + deriv f x₂ * (x - x₂) ≤ f x₁ + deriv f x₁ * (x - x₁) := by
  have hd₁ : DifferentiableAt ℝ f x₁ := hdiff x₁
  have hd₂ : DifferentiableAt ℝ f x₂ := hdiff x₂
  have hconvex_at_2 : deriv f x₂ * (x₁ - x₂) ≤ f x₁ - f x₂ := by
    have h := hconv.inner_gradient_sub_le hd₂ x₁
    simpa [RCLike.inner_apply, gradient_eq_deriv, mul_comm] using h
  have hslope_mono : deriv f x₁ ≤ deriv f x₂ := by
    have h1 := hconv.inner_gradient_sub_le hd₁ x₂
    have h2 := hconv.inner_gradient_sub_le hd₂ x₁
    simp only [RCLike.inner_apply, conj_trivial, gradient_eq_deriv] at h1 h2
    rcases eq_or_lt_of_le hx₁₂ with rfl | hlt
    · exact le_rfl
    · have hsum : (deriv f x₁ - deriv f x₂) * (x₂ - x₁) ≤ 0 := by linarith
      have hpos : 0 < x₂ - x₁ := sub_pos.mpr hlt
      exact sub_nonpos.mp (nonpos_of_mul_nonpos_left hsum hpos)
  have hmul : deriv f x₂ * (x - x₁) ≤ deriv f x₁ * (x - x₁) :=
    mul_le_mul_of_nonpos_right hslope_mono (sub_nonpos.mpr hx)
  have hsplit : f x₂ + deriv f x₂ * (x - x₂) =
      (f x₂ + deriv f x₂ * (x₁ - x₂)) + deriv f x₂ * (x - x₁) := by ring
  linarith

/-- **One-dimensional tangent cut dominance (right ordering)**: for convex differentiable
`f : ℝ → ℝ` and points `x₂ ≤ x₁ ≤ x`, the tangent cut at `x₁` dominates (lies at or above) the
tangent cut at `x₂` at `x`. -/
theorem tangentLinearization_le_of_ordered_right {f : ℝ → ℝ} (hconv : ConvexOn ℝ Set.univ f)
    (hdiff : Differentiable ℝ f) {x x₁ x₂ : ℝ} (hx₂₁ : x₂ ≤ x₁) (hx₁ : x₁ ≤ x) :
    f x₂ + deriv f x₂ * (x - x₂) ≤ f x₁ + deriv f x₁ * (x - x₁) := by
  have hd₁ : DifferentiableAt ℝ f x₁ := hdiff x₁
  have hd₂ : DifferentiableAt ℝ f x₂ := hdiff x₂
  have hconvex_at_2 : deriv f x₂ * (x₁ - x₂) ≤ f x₁ - f x₂ := by
    have h := hconv.inner_gradient_sub_le hd₂ x₁
    simpa [RCLike.inner_apply, gradient_eq_deriv, mul_comm] using h
  have hslope_mono : deriv f x₂ ≤ deriv f x₁ := by
    have h1 := hconv.inner_gradient_sub_le hd₁ x₂
    have h2 := hconv.inner_gradient_sub_le hd₂ x₁
    simp only [RCLike.inner_apply, conj_trivial, gradient_eq_deriv] at h1 h2
    rcases eq_or_lt_of_le hx₂₁ with rfl | hlt
    · exact le_rfl
    · have hsum : (deriv f x₂ - deriv f x₁) * (x₁ - x₂) ≤ 0 := by linarith
      have hpos : 0 < x₁ - x₂ := sub_pos.mpr hlt
      exact sub_nonpos.mp (nonpos_of_mul_nonpos_left hsum hpos)
  have hmul : deriv f x₂ * (x - x₁) ≤ deriv f x₁ * (x - x₁) :=
    mul_le_mul_of_nonneg_right hslope_mono (sub_nonneg.mpr hx₁)
  have hsplit : f x₂ + deriv f x₂ * (x - x₂) =
      (f x₂ + deriv f x₂ * (x₁ - x₂)) + deriv f x₂ * (x - x₁) := by ring
  linarith

end CutSets

end Papers.arxiv_2511_00520
