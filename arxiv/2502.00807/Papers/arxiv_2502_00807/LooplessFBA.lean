module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannah Troppens, Mathieu Besançon, St.
   Elmo Wilken, Sebastian Pokutta, "Mixed-Integer Optimization for Loopless Flux Distributions
   in Metabolic Networks", arXiv:2502.00807, https://arxiv.org/abs/2502.00807. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Block
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.Compactness.Compact

import Mathlib.Topology.Order.Compact

/-!
# Flux Balance Analysis, Loopless Fluxes, Thermodynamic Loop Law, and Enzyme Constraints

This module formalizes under standard Lean axioms the foundational metabolic network models,
thermodynamic loop-law characterizations, worked five-reaction network, and enzyme-constrained
flux balance extension from Troppens, Besançon, Wilken, and Pokutta, *Mixed-Integer Optimization
for Loopless Flux Distributions in Metabolic Networks* (`arXiv:2502.00807`).

Specifically, for finite index types of internal metabolites `m`, reactions `n`, and internal
reactions `k` embedded via `ι : k ↪ n`:

1. **Flux Balance Analysis (`FBA`)**: steady-state feasibility `S *ᵥ v = 0` with box bounds
   `l ≤ v ≤ u`, convexity, closedness, compactness, explicit matrix half-space polyhedron
   realization, and existence of optimal solutions for nonempty feasible sets.
2. **Internal Submatrix, Loops, and Kirchhoff's Second Law**: the internal stoichiometric matrix
   `internalMatrix S ι`, internal reaction fluxes `internalFlux v ι`, steady-state internal loops
   `IsInternalLoop`, sign-consistent active internal loops `IsActiveInternalLoop`, and the
   equivalence between thermodynamic potential differences `Δμ = S_Iᵀ *ᵥ μ`, orthogonality to
   `ker S_I`, and `Bᵀ *ᵥ Δμ = 0` for any nullspace-spanning matrix or nullspace basis `b`.
3. **Strict-Sign Loopless FBA and the Noor–Lewis–Milo Loop Law**: equivalence between existence
   of a thermodynamic potential `(Δμ, μ)` opposing `v` on all active internal reactions and the
   absence of active internal loops, characterizing `origLooplessFluxSet`.
4. **$\varepsilon$-Separated Disjunctive `ll-FBA`**: the standard disjunctive formulation
   `IsLooplessFeasible`, rescaling invariance across all `ε > 0`, emptiness when an internal
   reaction has zero stoichiometric column, exact equality with `origLooplessFluxSet` whenever all
   internal reaction columns of `S` are nonzero, closedness and compactness of `looplessFluxSet`
   as a finite union of polyhedral slices, and existence of optimal loopless flux distributions.
5. **Worked Three-Metabolite, Five-Reaction Network**: exact verification of the FBA optimum with
   objective value `40`, its active internal cycle of magnitude `20`, its exclusion from
   `origLooplessFluxSet` and `looplessFluxSet`, and optimality of the loopless flux distribution
   with objective value `20`.
6. **Enzyme-Constrained FBA (`ENZ`)**: block stoichiometric extension `enzymeMatrix` and general
   `p`-enzyme coupling `genEnzymeMatrix`, enzyme mass balance `kcat j * e j = v j` under nonzero
   turnover numbers, and equivalence between enzyme-constrained feasibility and FBA with tightened
   bounds `[max(l_j, 0), min(u_j, kcat_j * E_j)]` under positive turnover numbers.

## Main declarations

- `Papers.arxiv_2502_00807.IsFBAFeasible`, `Papers.arxiv_2502_00807.fbaFeasibleSet`,
  `Papers.arxiv_2502_00807.IsFBAOptimal`,
  `Papers.arxiv_2502_00807.fbaFeasibleSet_eq_halfspacePolyhedron`,
  `Papers.arxiv_2502_00807.exists_isFBAOptimal_of_nonempty`: FBA polytope and LP solvability.
- `Papers.arxiv_2502_00807.internalMatrix`, `Papers.arxiv_2502_00807.IsInternalLoop`,
  `Papers.arxiv_2502_00807.IsActiveInternalLoop`,
  `Papers.arxiv_2502_00807.kirchhoff_potential_iff_nullspace_orthog`,
  `Papers.arxiv_2502_00807.kirchhoff_potential_iff_basisMatrix_mulVec_eq_zero`: internal loops
  and Kirchhoff's second law.
- `Papers.arxiv_2502_00807.IsOrigLooplessFeasible`,
  `Papers.arxiv_2502_00807.origLooplessFluxSet`,
  `Papers.arxiv_2502_00807.exists_thermodynamic_potential_iff_no_active_loop`,
  `Papers.arxiv_2502_00807.mem_origLooplessFluxSet_iff_no_active_loop`: strict-sign `ll-FBA` and
  the Noor–Lewis–Milo loop-law theorem.
- `Papers.arxiv_2502_00807.IsLooplessFeasible`, `Papers.arxiv_2502_00807.looplessFluxSet`,
  `Papers.arxiv_2502_00807.IsLooplessOptimal`,
  `Papers.arxiv_2502_00807.looplessFluxSet_eq_of_pos`,
  `Papers.arxiv_2502_00807.looplessFluxSet_eq_origLooplessFluxSet_of_col_ne_zero`,
  `Papers.arxiv_2502_00807.isCompact_looplessFluxSet`,
  `Papers.arxiv_2502_00807.exists_isLooplessOptimal_of_nonempty`: $\varepsilon$-separated
  disjunctive `ll-FBA`, invariance, exact loop-law agreement, compactness, and solvability.
- `Papers.arxiv_2502_00807.loopExampleS`,
  `Papers.arxiv_2502_00807.isFBAOptimal_loopExampleFBAOpt`,
  `Papers.arxiv_2502_00807.isActiveInternalLoop_loopExampleFBAOpt`,
  `Papers.arxiv_2502_00807.isLooplessOptimal_loopExampleLooplessOpt`: worked five-reaction
  benchmark network.
- `Papers.arxiv_2502_00807.enzymeMatrix`, `Papers.arxiv_2502_00807.genEnzymeMatrix`,
  `Papers.arxiv_2502_00807.IsEnzymeFBAFeasible`, `Papers.arxiv_2502_00807.IsEnzymeFBAOptimal`,
  `Papers.arxiv_2502_00807.enzymeMatrix_mulVec_eq_zero_iff`,
  `Papers.arxiv_2502_00807.exists_isEnzymeFBAFeasible_iff`: enzyme-constrained FBA model.

## Source correspondence

Source file `loopless_fluxes_with_mixed_integer_optimization.tex`
(`arXiv:2502.00807`, lines 162–308):

- `\label{eq:FBA}` (lines 167–178): `IsFBAFeasible`, `fbaFeasibleSet`, `IsFBAOptimal`,
  `convex_fbaFeasibleSet`, `isClosed_fbaFeasibleSet`, `isCompact_fbaFeasibleSet`,
  `fbaFeasibleSet_eq_halfspacePolyhedron`, `exists_isFBAOptimal_of_nonempty`.
- Internal loops and notation (lines 179–201): `internalMatrix`, `internalFlux`, `IsInternalLoop`,
  `IsActiveInternalLoop`, `IsActiveInternalLoop.support_subset`, `basisMatrix`.
- `\label{eq:llfba_original}` and Kirchhoff's second law (lines 202–215):
  `kirchhoff_potential_iff_nullspace_orthog`, `kirchhoff_potential_iff_spanning_mulVec_eq_zero`,
  `kirchhoff_potential_iff_basisMatrix_mulVec_eq_zero`, `IsOrigLooplessFeasible`,
  `origLooplessFluxSet`, `exists_thermodynamic_potential_iff_no_active_loop`,
  `mem_origLooplessFluxSet_iff_no_active_loop`.
- `\label{llFBA}` (lines 218–228): `IsLooplessFeasible`, `looplessFluxSet`, `IsLooplessOptimal`,
  `isOrigLooplessFeasible_of_isLooplessFeasible`, `looplessFluxSet_subset_origLooplessFluxSet`,
  `not_exists_activeInternalLoop_of_mem_looplessFluxSet`, `isLooplessFeasible_rescale`,
  `looplessFluxSet_eq_of_pos`, `looplessFluxSet_eq_empty_of_col_eq_zero`,
  `looplessFluxSet_eq_origLooplessFluxSet_of_col_ne_zero`, `isCompact_looplessFluxSet`,
  `exists_isLooplessOptimal_of_nonempty`.
- `\label{Eq:S_loop}`, `\label{fig:loop_solutions}`
  (lines 230–268): `loopExampleS`, `loopExampleInternal`, `loopExampleLower`, `loopExampleUpper`,
  `loopExampleObj`, `loopExampleFBAOpt`, `loopExampleCycle`, `loopExampleLooplessOpt`,
  `isFBAOptimal_loopExampleFBAOpt`, `isActiveInternalLoop_loopExampleFBAOpt`,
  `isLooplessOptimal_loopExampleLooplessOpt`.
- `\label{ENZ}` (lines 270–308): `enzymeMatrix`, `genEnzymeMatrix`, `IsEnzymeFBAFeasible`,
  `enzymeFBAFeasibleSet`, `IsEnzymeFBAOptimal`, `enzymeMatrix_mulVec_eq_zero_iff`,
  `exists_isEnzymeFBAFeasible_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2502_00807

open scoped Matrix

/-! ### 1. Flux Balance Analysis (FBA) -/

/-- Steady-state and box-bound feasibility of a flux vector `v : n → ℝ` for stoichiometric matrix
`S : Matrix m n ℝ` and reaction bounds `l u : n → ℝ`. -/
def IsFBAFeasible {m n : Type*} [Fintype n] (S : Matrix m n ℝ) (l u v : n → ℝ) : Prop :=
  S *ᵥ v = 0 ∧ l ≤ v ∧ v ≤ u

/-- Definitional equality for `IsFBAFeasible`. -/
lemma isFBAFeasible_def {m n : Type*} [Fintype n] (S : Matrix m n ℝ) (l u v : n → ℝ) :
    IsFBAFeasible S l u v = (S *ᵥ v = 0 ∧ l ≤ v ∧ v ≤ u) := rfl

/-- Unfolding characterization of `IsFBAFeasible`. -/
@[simp, grind =]
lemma isFBAFeasible_iff {m n : Type*} [Fintype n] {S : Matrix m n ℝ} {l u v : n → ℝ} :
    IsFBAFeasible S l u v ↔ S *ᵥ v = 0 ∧ l ≤ v ∧ v ≤ u := Iff.rfl

/-- The FBA feasible flux polytope `{v : n → ℝ | S *ᵥ v = 0 ∧ l ≤ v ∧ v ≤ u}`. -/
def fbaFeasibleSet {m n : Type*} [Fintype n] (S : Matrix m n ℝ) (l u : n → ℝ) : Set (n → ℝ) :=
  {v | IsFBAFeasible S l u v}

/-- Definitional equality for `fbaFeasibleSet`. -/
lemma fbaFeasibleSet_def {m n : Type*} [Fintype n] (S : Matrix m n ℝ) (l u : n → ℝ) :
    fbaFeasibleSet S l u = {v | IsFBAFeasible S l u v} := rfl

/-- Membership in `fbaFeasibleSet S l u` holds if and only if `IsFBAFeasible S l u v`. -/
@[simp, grind =]
lemma mem_fbaFeasibleSet_iff {m n : Type*} [Fintype n] {S : Matrix m n ℝ} {l u v : n → ℝ} :
    v ∈ fbaFeasibleSet S l u ↔ IsFBAFeasible S l u v := Iff.rfl

/-- Every FBA-feasible flux vector lies in the coordinate box `Set.Icc l u`. -/
lemma fbaFeasibleSet_subset_Icc {m n : Type*} [Fintype n] (S : Matrix m n ℝ) (l u : n → ℝ) :
    fbaFeasibleSet S l u ⊆ Set.Icc l u := fun _ hv ↦ ⟨hv.2.1, hv.2.2⟩

/-- Optimality of a flux vector `v : n → ℝ` for the FBA linear program maximizing `c ⬝ᵥ w` over
`fbaFeasibleSet S l u`. -/
def IsFBAOptimal {m n : Type*} [Fintype n] (S : Matrix m n ℝ) (l u c v : n → ℝ) : Prop :=
  IsFBAFeasible S l u v ∧ IsMaxOn (fun w ↦ c ⬝ᵥ w) (fbaFeasibleSet S l u) v

/-- Definitional equality for `IsFBAOptimal`. -/
lemma isFBAOptimal_def {m n : Type*} [Fintype n] (S : Matrix m n ℝ) (l u c v : n → ℝ) :
    IsFBAOptimal S l u c v =
      (IsFBAFeasible S l u v ∧ IsMaxOn (fun w ↦ c ⬝ᵥ w) (fbaFeasibleSet S l u) v) := rfl

/-- Pointwise optimality characterization of `IsFBAOptimal`. -/
@[simp, grind =]
lemma isFBAOptimal_iff {m n : Type*} [Fintype n] {S : Matrix m n ℝ} {l u c v : n → ℝ} :
    IsFBAOptimal S l u c v ↔
      v ∈ fbaFeasibleSet S l u ∧ ∀ w ∈ fbaFeasibleSet S l u, c ⬝ᵥ w ≤ c ⬝ᵥ v :=
  and_congr_right' isMaxOn_iff

/-- The FBA feasible set is convex over `ℝ`. -/
theorem convex_fbaFeasibleSet {m n : Type*} [Fintype n] (S : Matrix m n ℝ) (l u : n → ℝ) :
    Convex ℝ (fbaFeasibleSet S l u) := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_, (convex_Icc l u ⟨hx.2.1, hx.2.2⟩ ⟨hy.2.1, hy.2.2⟩ ha hb hab).1,
    (convex_Icc l u ⟨hx.2.1, hx.2.2⟩ ⟨hy.2.1, hy.2.2⟩ ha hb hab).2⟩
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hx.1, hy.1, smul_zero,
    smul_zero, add_zero]

/-- Continuity of the linear objective `w ↦ c ⬝ᵥ w` on `n → ℝ`. -/
private lemma continuous_dotProduct_left {n : Type*} [Fintype n] (c : n → ℝ) :
    Continuous fun w : n → ℝ ↦ c ⬝ᵥ w := by
  let ℓ : (n → ℝ) →L[ℝ] ℝ := ∑ j : n, c j • ContinuousLinearMap.proj j
  have hℓ : (fun w : n → ℝ ↦ c ⬝ᵥ w) = ℓ := by
    ext w
    simp [ℓ, dotProduct]
  exact hℓ ▸ ℓ.continuous

/-- The FBA feasible set is closed in the product topology on `n → ℝ`. -/
theorem isClosed_fbaFeasibleSet {m n : Type*} [Fintype n] (S : Matrix m n ℝ) (l u : n → ℝ) :
    IsClosed (fbaFeasibleSet S l u) := by
  have heq : fbaFeasibleSet S l u = (⋂ r : m, {v : n → ℝ | S r ⬝ᵥ v = 0}) ∩ Set.Icc l u := by
    ext v; simp [funext_iff, Matrix.mulVec, Set.mem_Icc]
  rw [heq]
  exact (isClosed_iInter fun r ↦
    isClosed_eq (continuous_dotProduct_left (S r)) continuous_const).inter isClosed_Icc

/-- The FBA feasible set is compact in `n → ℝ` as a closed subset of the box `Set.Icc l u`. -/
theorem isCompact_fbaFeasibleSet {m n : Type*} [Fintype n] (S : Matrix m n ℝ) (l u : n → ℝ) :
    IsCompact (fbaFeasibleSet S l u) :=
  IsCompact.of_isClosed_subset isCompact_Icc (isClosed_fbaFeasibleSet S l u)
    (fbaFeasibleSet_subset_Icc S l u)

/-- Nonemptiness of `fbaFeasibleSet S l u` forces `l ≤ u`. -/
lemma le_of_fbaFeasibleSet_nonempty {m n : Type*} [Fintype n] {S : Matrix m n ℝ} {l u : n → ℝ}
    (h : (fbaFeasibleSet S l u).Nonempty) : l ≤ u :=
  let ⟨_, hv⟩ := h; hv.2.1.trans hv.2.2

/-- The zero flux belongs to `fbaFeasibleSet S l u` if and only if `0 ∈ Set.Icc l u`. -/
lemma zero_mem_fbaFeasibleSet_iff {m n : Type*} [Fintype n] {S : Matrix m n ℝ} {l u : n → ℝ} :
    (0 : n → ℝ) ∈ fbaFeasibleSet S l u ↔ (0 : n → ℝ) ∈ Set.Icc l u := by
  simp [Matrix.mulVec_zero, Set.mem_Icc]

/-- Whenever `0 ∈ Set.Icc l u`, `fbaFeasibleSet S l u` is nonempty. -/
lemma fbaFeasibleSet_nonempty_of_zero_mem_Icc {m n : Type*} [Fintype n] (S : Matrix m n ℝ)
    {l u : n → ℝ} (h0 : (0 : n → ℝ) ∈ Set.Icc l u) : (fbaFeasibleSet S l u).Nonempty :=
  ⟨0, zero_mem_fbaFeasibleSet_iff.mpr h0⟩

/-- For zero stoichiometry, `fbaFeasibleSet 0 l u` is nonempty if and only if `l ≤ u`. -/
theorem fbaFeasibleSet_nonempty_iff_le {m n : Type*} [Fintype n] {l u : n → ℝ} :
    (fbaFeasibleSet (0 : Matrix m n ℝ) l u).Nonempty ↔ l ≤ u :=
  ⟨le_of_fbaFeasibleSet_nonempty, fun hlu ↦ ⟨l, by simp [hlu]⟩⟩

/-- For symmetric bounds `[-u, u]`, `fbaFeasibleSet S (-u) u` is nonempty if and only if `0 ≤ u`. -/
theorem fbaFeasibleSet_symm_nonempty_iff {m n : Type*} [Fintype n] (S : Matrix m n ℝ)
    (u : n → ℝ) : (fbaFeasibleSet S (-u) u).Nonempty ↔ 0 ≤ u := by
  refine ⟨fun h j ↦ ?_, fun hu ↦ fbaFeasibleSet_nonempty_of_zero_mem_Icc S ⟨neg_nonpos.mpr hu, hu⟩⟩
  have hj : (-u) j ≤ u j := le_of_fbaFeasibleSet_nonempty h j
  simp only [Pi.neg_apply, Pi.zero_apply] at hj ⊢
  linarith

/-- Finite half-space polyhedron realization of `fbaFeasibleSet S l u`. -/
theorem fbaFeasibleSet_eq_halfspacePolyhedron {m n : Type*} [Finite m] [Fintype n]
    (S : Matrix m n ℝ) (l u : n → ℝ) :
    ∃ (M_idx : Type) (_ : Fintype M_idx) (A : Matrix M_idx n ℝ) (b : M_idx → ℝ),
      fbaFeasibleSet S l u = A.halfspacePolyhedron b := by
  classical
  let _ := Fintype.ofFinite m
  let idx := (m ⊕ m) ⊕ (n ⊕ n)
  let A₀ : Matrix idx n ℝ := Matrix.of fun r j ↦
    match r with
    | Sum.inl (Sum.inl i) => S i j
    | Sum.inl (Sum.inr i) => -S i j
    | Sum.inr (Sum.inl i) => if i = j then -1 else 0
    | Sum.inr (Sum.inr i) => if i = j then 1 else 0
  let b₀ : idx → ℝ := Sum.elim 0 (Sum.elim (-l) u)
  have hA₀_inr (v : n → ℝ) (r : m) : (A₀ *ᵥ v) (Sum.inl (Sum.inr r)) = -(S *ᵥ v) r := by
    simp [A₀, Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]
  let e := Fintype.equivFin idx
  refine ⟨Fin (Fintype.card idx), inferInstance, A₀.submatrix e.symm id, b₀ ∘ e.symm, ?_⟩
  have hA₀ : fbaFeasibleSet S l u = A₀.halfspacePolyhedron b₀ := by
    ext v
    simp only [mem_fbaFeasibleSet_iff, isFBAFeasible_iff, Matrix.mem_halfspacePolyhedron_iff]
    constructor
    · rintro ⟨hSv, hlv, hvu⟩ r
      rcases r with (r | r) | (i | i)
      · simpa [A₀, b₀, Matrix.mulVec, dotProduct] using (congrFun hSv r).le
      · rw [hA₀_inr, congrFun hSv r]
        simp [b₀]
      · simpa [A₀, b₀, Matrix.mulVec, dotProduct] using neg_le_neg (hlv i)
      · simpa [A₀, b₀, Matrix.mulVec, dotProduct] using hvu i
    · intro h
      refine ⟨funext fun r ↦ le_antisymm ?_ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
      · simpa [A₀, b₀, Matrix.mulVec, dotProduct] using h (Sum.inl (Sum.inl r))
      · have hr := h (Sum.inl (Sum.inr r))
        rw [hA₀_inr] at hr
        exact neg_nonpos.mp (by simpa [b₀] using hr)
      · exact neg_le_neg_iff.mp
          (by simpa [A₀, b₀, Matrix.mulVec, dotProduct] using h (Sum.inr (Sum.inl i)))
      · simpa [A₀, b₀, Matrix.mulVec, dotProduct] using h (Sum.inr (Sum.inr i))
  rw [hA₀]
  ext v
  simp only [Matrix.mem_halfspacePolyhedron_iff, Pi.le_def, Matrix.mulVec, dotProduct,
    Matrix.submatrix_apply, id_eq, Function.comp_apply]
  exact ⟨fun h r ↦ h (e.symm r), fun h r ↦ by simpa using h (e r)⟩

/-- Every nonempty FBA feasible set admits an optimal flux vector maximizing `c ⬝ᵥ w`. -/
theorem exists_isFBAOptimal_of_nonempty {m n : Type*} [Fintype n] {S : Matrix m n ℝ}
    {l u : n → ℝ} (c : n → ℝ) (hne : (fbaFeasibleSet S l u).Nonempty) :
    ∃ v : n → ℝ, IsFBAOptimal S l u c v := by
  obtain ⟨v, hv, hmax⟩ :=
    (isCompact_fbaFeasibleSet S l u).exists_isMaxOn hne (continuous_dotProduct_left c).continuousOn
  exact ⟨v, hv, hmax⟩

/-! ### 2. Internal Submatrix, Internal Loops, and Kirchhoff's Second Law -/

/-- The internal stoichiometric submatrix `S_I : Matrix m k ℝ` formed by restricting columns of
`S : Matrix m n ℝ` along an embedding `ι : k ↪ n` of internal reactions. -/
def internalMatrix {m n k : Type*} (S : Matrix m n ℝ) (ι : k ↪ n) : Matrix m k ℝ :=
  S.submatrix id ι

/-- Definitional equality for `internalMatrix`. -/
lemma internalMatrix_def {m n k : Type*} (S : Matrix m n ℝ) (ι : k ↪ n) :
    internalMatrix S ι = S.submatrix id ι := rfl

/-- Entrywise evaluation of `internalMatrix S ι`. -/
@[simp, grind =]
lemma internalMatrix_apply {m n k : Type*} (S : Matrix m n ℝ) (ι : k ↪ n) (r : m) (i : k) :
    internalMatrix S ι r i = S r (ι i) := rfl

/-- Restriction of a reaction flux vector `v : n → ℝ` to the internal reactions `ι : k ↪ n`. -/
def internalFlux {n k : Type*} (v : n → ℝ) (ι : k ↪ n) : k → ℝ := fun i ↦ v (ι i)

/-- Definitional equality for `internalFlux`. -/
lemma internalFlux_def {n k : Type*} (v : n → ℝ) (ι : k ↪ n) :
    internalFlux v ι = fun i ↦ v (ι i) := rfl

/-- Coordinatewise evaluation of `internalFlux v ι`. -/
@[simp, grind =]
lemma internalFlux_apply {n k : Type*} (v : n → ℝ) (ι : k ↪ n) (i : k) :
    internalFlux v ι i = v (ι i) := rfl

/-- An internal loop is a nonzero internal flux vector `ℓ : k → ℝ` in `ker (internalMatrix S ι)`. -/
def IsInternalLoop {m n k : Type*} [Fintype k] (S : Matrix m n ℝ) (ι : k ↪ n) (ℓ : k → ℝ) :
    Prop := ℓ ≠ 0 ∧ internalMatrix S ι *ᵥ ℓ = 0

/-- Definitional equality for `IsInternalLoop`. -/
lemma isInternalLoop_def {m n k : Type*} [Fintype k] (S : Matrix m n ℝ) (ι : k ↪ n) (ℓ : k → ℝ) :
    IsInternalLoop S ι ℓ = (ℓ ≠ 0 ∧ internalMatrix S ι *ᵥ ℓ = 0) := rfl

/-- Unfolding characterization of `IsInternalLoop`. -/
@[simp, grind =]
lemma isInternalLoop_iff {m n k : Type*} [Fintype k] {S : Matrix m n ℝ} {ι : k ↪ n} {ℓ : k → ℝ} :
    IsInternalLoop S ι ℓ ↔ ℓ ≠ 0 ∧ internalMatrix S ι *ᵥ ℓ = 0 := Iff.rfl

/-- An internal loop `ℓ : k → ℝ` is active in `v : n → ℝ` if every nonzero entry `ℓ i` has the same
strict sign as `v (ι i)`. -/
def IsActiveInternalLoop {m n k : Type*} [Fintype k] (S : Matrix m n ℝ) (ι : k ↪ n) (v : n → ℝ)
    (ℓ : k → ℝ) : Prop :=
  IsInternalLoop S ι ℓ ∧ ∀ i : k, ℓ i ≠ 0 → 0 < ℓ i * v (ι i)

/-- Definitional equality for `IsActiveInternalLoop`. -/
lemma isActiveInternalLoop_def {m n k : Type*} [Fintype k] (S : Matrix m n ℝ) (ι : k ↪ n)
    (v : n → ℝ) (ℓ : k → ℝ) :
    IsActiveInternalLoop S ι v ℓ =
      (IsInternalLoop S ι ℓ ∧ ∀ i : k, ℓ i ≠ 0 → 0 < ℓ i * v (ι i)) := rfl

/-- Unfolding characterization of `IsActiveInternalLoop`. -/
@[simp, grind =]
lemma isActiveInternalLoop_iff {m n k : Type*} [Fintype k] {S : Matrix m n ℝ} {ι : k ↪ n}
    {v : n → ℝ} {ℓ : k → ℝ} :
    IsActiveInternalLoop S ι v ℓ ↔
      IsInternalLoop S ι ℓ ∧ ∀ i : k, ℓ i ≠ 0 → 0 < ℓ i * v (ι i) := Iff.rfl

/-- Every active internal loop is an internal loop. -/
lemma IsActiveInternalLoop.isInternalLoop {m n k : Type*} [Fintype k] {S : Matrix m n ℝ}
    {ι : k ↪ n} {v : n → ℝ} {ℓ : k → ℝ} (h : IsActiveInternalLoop S ι v ℓ) :
    IsInternalLoop S ι ℓ := h.1

/-- The support of any internal loop active in `v` is contained in the support of
`internalFlux v ι`. -/
lemma IsActiveInternalLoop.support_subset {m n k : Type*} [Fintype k] {S : Matrix m n ℝ}
    {ι : k ↪ n} {v : n → ℝ} {ℓ : k → ℝ} (h : IsActiveInternalLoop S ι v ℓ) :
    Function.support ℓ ⊆ Function.support (internalFlux v ι) := by
  intro i hi
  rw [Function.mem_support] at hi ⊢
  intro hvi
  have hpos := h.2 i hi
  rw [internalFlux_apply] at hvi
  simp [hvi] at hpos

/-- Positive scalar multiples of an active internal loop remain active internal loops. -/
lemma IsActiveInternalLoop.smul {m n k : Type*} [Fintype k] {S : Matrix m n ℝ} {ι : k ↪ n}
    {v : n → ℝ} {ℓ : k → ℝ} (h : IsActiveInternalLoop S ι v ℓ) {c : ℝ} (hc : 0 < c) :
    IsActiveInternalLoop S ι v (c • ℓ) := by
  refine ⟨⟨smul_ne_zero hc.ne' h.1.1, by rw [Matrix.mulVec_smul, h.1.2, smul_zero]⟩, fun i hi ↦ ?_⟩
  have hℓi : ℓ i ≠ 0 := fun h0 ↦ hi (by simp [h0])
  change 0 < (c * ℓ i) * v (ι i)
  rw [mul_assoc]
  exact mul_pos hc (h.2 i hℓi)

/-- Matrix whose columns are the ambient coordinate vectors of a basis `b` of `W ≤ (k → ℝ)`. -/
noncomputable def basisMatrix {k p : Type*} {W : Submodule ℝ (k → ℝ)} (b : Module.Basis p ℝ W) :
    Matrix k p ℝ := Matrix.of fun i j ↦ (b j : k → ℝ) i

/-- Definitional equality for `basisMatrix`. -/
lemma basisMatrix_def {k p : Type*} {W : Submodule ℝ (k → ℝ)} (b : Module.Basis p ℝ W) :
    basisMatrix b = Matrix.of fun i j ↦ (b j : k → ℝ) i := rfl

/-- Entrywise evaluation of `basisMatrix b`. -/
@[simp, grind =]
lemma basisMatrix_apply {k p : Type*} {W : Submodule ℝ (k → ℝ)} (b : Module.Basis p ℝ W)
    (i : k) (j : p) : basisMatrix b i j = (b j : k → ℝ) i := rfl

/-- **Kirchhoff's second law (nullspace orthogonality form).** An internal energy-change vector
`Δμ : k → ℝ` arises from metabolite potentials `μ : m → ℝ` via `Δμ = (internalMatrix S ι)ᵀ *ᵥ μ`
if and only if `ℓ ⬝ᵥ Δμ = 0` around every steady-state vector `ℓ` in the nullspace of
`internalMatrix S ι`. -/
theorem kirchhoff_potential_iff_nullspace_orthog {m n k : Type*} [Fintype m] [Fintype k]
    (S : Matrix m n ℝ) (ι : k ↪ n) (Δμ : k → ℝ) :
    (∃ μ : m → ℝ, Δμ = (internalMatrix S ι)ᵀ *ᵥ μ) ↔
      ∀ ℓ : k → ℝ, internalMatrix S ι *ᵥ ℓ = 0 → ℓ ⬝ᵥ Δμ = 0 := by
  constructor
  · rintro ⟨μ, rfl⟩ ℓ hℓ
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hℓ, zero_dotProduct]
  · intro horth
    let M : Matrix (m ⊕ m) k ℝ := Matrix.of fun r i ↦
      Sum.elim (fun r₁ ↦ internalMatrix S ι r₁ i) (fun r₂ ↦ -internalMatrix S ι r₂ i) r
    have hM_inl (ℓ : k → ℝ) (r : m) : (M *ᵥ ℓ) (Sum.inl r) = (internalMatrix S ι *ᵥ ℓ) r := by
      simp [M, Matrix.mulVec, dotProduct]
    have hM_inr (ℓ : k → ℝ) (r : m) : (M *ᵥ ℓ) (Sum.inr r) = -(internalMatrix S ι *ᵥ ℓ) r := by
      simp [M, Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]
    have hhom : ∀ ℓ : k → ℝ, M *ᵥ ℓ ≤ 0 → Δμ ⬝ᵥ ℓ ≤ 0 := by
      intro ℓ hMℓ
      have hAℓ : internalMatrix S ι *ᵥ ℓ = 0 := funext fun r ↦ le_antisymm
        (by simpa [hM_inl] using hMℓ (Sum.inl r))
        (neg_nonpos.mp (by simpa [hM_inr] using hMℓ (Sum.inr r)))
      rw [dotProduct_comm, horth ℓ hAℓ]
    obtain ⟨u, _, hMu⟩ := (M.farkas_homogeneous Δμ).mpr hhom
    refine ⟨fun r ↦ u (Sum.inl r) - u (Sum.inr r), ?_⟩
    ext i
    have hi := congrFun hMu i
    simp only [M, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
      Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, internalMatrix_apply] at hi ⊢
    rw [← hi, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by ring

/-- **Kirchhoff's second law (spanning nullspace matrix form).** If the columns of
`B : Matrix k p ℝ` belong to and span `{ℓ | internalMatrix S ι *ᵥ ℓ = 0}`, then
`∃ μ, Δμ = (internalMatrix S ι)ᵀ *ᵥ μ` holds if and only if `Bᵀ *ᵥ Δμ = 0`. -/
theorem kirchhoff_potential_iff_spanning_mulVec_eq_zero {m n k p : Type*}
    [Fintype m] [Fintype k] [Fintype p] (S : Matrix m n ℝ) (ι : k ↪ n) (B : Matrix k p ℝ)
    (hker : ∀ j : p, internalMatrix S ι *ᵥ (fun i ↦ B i j) = 0)
    (hspan : ∀ ℓ : k → ℝ, internalMatrix S ι *ᵥ ℓ = 0 → ∃ z : p → ℝ, B *ᵥ z = ℓ)
    (Δμ : k → ℝ) :
    (∃ μ : m → ℝ, Δμ = (internalMatrix S ι)ᵀ *ᵥ μ) ↔ Bᵀ *ᵥ Δμ = 0 := by
  rw [kirchhoff_potential_iff_nullspace_orthog]
  constructor
  · intro horth
    ext j
    simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply] using horth (fun i ↦ B i j) (hker j)
  · intro hB ℓ hℓ
    obtain ⟨z, rfl⟩ := hspan ℓ hℓ
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hB, zero_dotProduct]

/-- **Kirchhoff's second law (nullspace basis form).** For any basis `b` of the nullspace
`LinearMap.ker (internalMatrix S ι).mulVecLin`, `Δμ = (internalMatrix S ι)ᵀ *ᵥ μ` is solvable in
`μ` if and only if `(basisMatrix b)ᵀ *ᵥ Δμ = 0`. -/
theorem kirchhoff_potential_iff_basisMatrix_mulVec_eq_zero {m n k p : Type*}
    [Fintype m] [Fintype k] [Finite p] (S : Matrix m n ℝ) (ι : k ↪ n)
    (b : Module.Basis p ℝ (LinearMap.ker (internalMatrix S ι).mulVecLin)) (Δμ : k → ℝ) :
    (∃ μ : m → ℝ, Δμ = (internalMatrix S ι)ᵀ *ᵥ μ) ↔ (basisMatrix b)ᵀ *ᵥ Δμ = 0 := by
  classical
  let _ := Fintype.ofFinite p
  refine kirchhoff_potential_iff_spanning_mulVec_eq_zero S ι (basisMatrix b)
    (fun j ↦ LinearMap.mem_ker.mp (b j).2) (fun ℓ hℓ ↦ ?_) Δμ
  let ℓ' : LinearMap.ker (internalMatrix S ι).mulVecLin := ⟨ℓ, LinearMap.mem_ker.mpr hℓ⟩
  refine ⟨fun j ↦ b.repr ℓ' j, ?_⟩
  have hsum : ∑ j : p, (b.repr ℓ' j) • b j = ℓ' := b.sum_repr ℓ'
  ext i
  have hi := congrFun (congrArg Subtype.val hsum) i
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul] at hi
  simpa [Matrix.mulVec, dotProduct, mul_comm] using hi

/-! ### 3. Strict-Sign Loopless FBA and the Noor–Lewis–Milo Loop Law -/

/-- Joint feasibility of `(v, Δμ, μ)` in the strict-sign thermodynamic formulation of loopless FBA:
`v` is FBA-feasible, `Δμ = (internalMatrix S ι)ᵀ *ᵥ μ`, and `Δμ i * v (ι i) < 0` on every active
internal reaction. -/
def IsOrigLooplessFeasible {m n k : Type*} [Fintype m] [Fintype n] (S : Matrix m n ℝ) (ι : k ↪ n)
    (l u v : n → ℝ) (Δμ : k → ℝ) (μ : m → ℝ) : Prop :=
  IsFBAFeasible S l u v ∧ (∀ i : k, Δμ i * v (ι i) < 0 ∨ v (ι i) = 0) ∧
    Δμ = (internalMatrix S ι)ᵀ *ᵥ μ

/-- Definitional equality for `IsOrigLooplessFeasible`. -/
lemma isOrigLooplessFeasible_def {m n k : Type*} [Fintype m] [Fintype n] (S : Matrix m n ℝ)
    (ι : k ↪ n) (l u v : n → ℝ) (Δμ : k → ℝ) (μ : m → ℝ) :
    IsOrigLooplessFeasible S ι l u v Δμ μ =
      (IsFBAFeasible S l u v ∧ (∀ i : k, Δμ i * v (ι i) < 0 ∨ v (ι i) = 0) ∧
        Δμ = (internalMatrix S ι)ᵀ *ᵥ μ) := rfl

/-- Unfolding characterization of `IsOrigLooplessFeasible`. -/
@[simp, grind =]
lemma isOrigLooplessFeasible_iff {m n k : Type*} [Fintype m] [Fintype n] {S : Matrix m n ℝ}
    {ι : k ↪ n} {l u v : n → ℝ} {Δμ : k → ℝ} {μ : m → ℝ} :
    IsOrigLooplessFeasible S ι l u v Δμ μ ↔
      IsFBAFeasible S l u v ∧ (∀ i : k, Δμ i * v (ι i) < 0 ∨ v (ι i) = 0) ∧
        Δμ = (internalMatrix S ι)ᵀ *ᵥ μ := Iff.rfl

/-- Projection onto flux space `n → ℝ` of the strict-sign loopless FBA feasible set. -/
def origLooplessFluxSet {m n k : Type*} [Fintype m] [Fintype n] (S : Matrix m n ℝ) (ι : k ↪ n)
    (l u : n → ℝ) : Set (n → ℝ) :=
  {v | ∃ (Δμ : k → ℝ) (μ : m → ℝ), IsOrigLooplessFeasible S ι l u v Δμ μ}

/-- Definitional equality for `origLooplessFluxSet`. -/
lemma origLooplessFluxSet_def {m n k : Type*} [Fintype m] [Fintype n] (S : Matrix m n ℝ)
    (ι : k ↪ n) (l u : n → ℝ) :
    origLooplessFluxSet S ι l u =
      {v | ∃ (Δμ : k → ℝ) (μ : m → ℝ), IsOrigLooplessFeasible S ι l u v Δμ μ} := rfl

/-- Membership characterization of `origLooplessFluxSet`. -/
@[simp, grind =]
lemma mem_origLooplessFluxSet_iff {m n k : Type*} [Fintype m] [Fintype n] {S : Matrix m n ℝ}
    {ι : k ↪ n} {l u v : n → ℝ} :
    v ∈ origLooplessFluxSet S ι l u ↔
      ∃ (Δμ : k → ℝ) (μ : m → ℝ), IsOrigLooplessFeasible S ι l u v Δμ μ := Iff.rfl

/-- Every strict-sign loopless feasible flux lies in `fbaFeasibleSet S l u`. -/
lemma origLooplessFluxSet_subset_fbaFeasibleSet {m n k : Type*} [Fintype m] [Fintype n]
    (S : Matrix m n ℝ) (ι : k ↪ n) (l u : n → ℝ) :
    origLooplessFluxSet S ι l u ⊆ fbaFeasibleSet S l u := fun _ ⟨_, _, hv, _, _⟩ ↦ hv

/-- **Noor–Lewis–Milo thermodynamic loop-law theorem.** For any reaction flux vector `v : n → ℝ`,
there exist a thermodynamic energy-change vector `Δμ : k → ℝ` and metabolite potential vector
`μ : m → ℝ` satisfying `Δμ = (internalMatrix S ι)ᵀ *ᵥ μ` and opposing `v` on every nonzero internal
reaction if and only if `v` admits no active internal loop. -/
theorem exists_thermodynamic_potential_iff_no_active_loop {m n k : Type*} [Fintype m] [Fintype k]
    (S : Matrix m n ℝ) (ι : k ↪ n) (v : n → ℝ) :
    (∃ (Δμ : k → ℝ) (μ : m → ℝ),
      (∀ i : k, Δμ i * v (ι i) < 0 ∨ v (ι i) = 0) ∧ Δμ = (internalMatrix S ι)ᵀ *ᵥ μ) ↔
      ¬ ∃ ℓ : k → ℝ, IsActiveInternalLoop S ι v ℓ := by
  classical
  constructor
  · rintro ⟨Δμ, μ, hsign, rfl⟩ ⟨ℓ, ⟨hℓ_ne, hAℓ⟩, hact⟩
    have horth : ℓ ⬝ᵥ ((internalMatrix S ι)ᵀ *ᵥ μ) = 0 := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hAℓ, zero_dotProduct]
    have hneg_of_ne : ∀ i : k, ℓ i ≠ 0 → ℓ i * ((internalMatrix S ι)ᵀ *ᵥ μ) i < 0 := fun i hℓi ↦ by
      have hpos : 0 < ℓ i * v (ι i) := hact i hℓi
      have hvi : v (ι i) ≠ 0 := fun h0 ↦ by simp [h0] at hpos
      have hneg : ((internalMatrix S ι)ᵀ *ᵥ μ) i * v (ι i) < 0 := (hsign i).resolve_right hvi
      have hprod : (ℓ i * ((internalMatrix S ι)ᵀ *ᵥ μ) i) * (v (ι i) * v (ι i)) < 0 := by
        calc
          (ℓ i * ((internalMatrix S ι)ᵀ *ᵥ μ) i) * (v (ι i) * v (ι i)) =
              (ℓ i * v (ι i)) * (((internalMatrix S ι)ᵀ *ᵥ μ) i * v (ι i)) := by ring
          _ < 0 := mul_neg_of_pos_of_neg hpos hneg
      exact neg_of_mul_neg_left hprod (mul_self_nonneg (v (ι i)))
    have hle : ∀ i : k, ℓ i * ((internalMatrix S ι)ᵀ *ᵥ μ) i ≤ 0 := fun i ↦
      if hℓi : ℓ i = 0 then by simp [hℓi] else (hneg_of_ne i hℓi).le
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hℓ_ne
    have hsum_neg : ℓ ⬝ᵥ ((internalMatrix S ι)ᵀ *ᵥ μ) < 0 := by
      simpa only [dotProduct, Finset.sum_const_zero] using Finset.sum_lt_sum (s := Finset.univ)
        (fun i _ ↦ hle i) ⟨i₀, Finset.mem_univ i₀, hneg_of_ne i₀ hi₀⟩
    exact hsum_neg.ne horth
  · intro hnoloop
    let D : Matrix k m ℝ := Matrix.of fun i r ↦ v (ι i) * internalMatrix S ι r i
    let d : k → ℝ := fun i ↦ if v (ι i) = 0 then 0 else -1
    have hfeas : ∃ μ : m → ℝ, D *ᵥ μ ≤ d := by
      rw [D.exists_mulVec_le_iff_not_exists_dual d]
      rintro ⟨w, hw0, hDw, hwd⟩
      apply hnoloop
      let ℓ : k → ℝ := fun i ↦ w i * v (ι i)
      refine ⟨ℓ, ⟨?_, ?_⟩, ?_⟩
      · intro hℓ0
        have hwd0 : w ⬝ᵥ d = 0 := Finset.sum_eq_zero fun i _ ↦ by
          by_cases hvi : v (ι i) = 0
          · simp [d, hvi]
          · have hwi : w i = 0 := (mul_eq_zero.mp (congrFun hℓ0 i)).resolve_right hvi
            simp [d, hwi]
        exact hwd.ne hwd0
      · ext r
        have hr : (Dᵀ *ᵥ w) r = 0 := congrFun hDw r
        simp only [D, ℓ, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
          Matrix.of_apply, Pi.zero_apply] at hr ⊢
        rw [← hr]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      · intro i hℓi
        have hwi : w i ≠ 0 := fun h0 ↦ hℓi (by simp [ℓ, h0])
        have hvi : v (ι i) ≠ 0 := fun h0 ↦ hℓi (by simp [ℓ, h0])
        calc
          0 < w i * (v (ι i) * v (ι i)) :=
            mul_pos (lt_of_le_of_ne (hw0 i) hwi.symm) (mul_self_pos.mpr hvi)
          _ = ℓ i * v (ι i) := by simp [ℓ, mul_assoc]
    obtain ⟨μ, hDμ⟩ := hfeas
    refine ⟨(internalMatrix S ι)ᵀ *ᵥ μ, μ, fun i ↦ ?_, rfl⟩
    by_cases hvi : v (ι i) = 0
    · exact Or.inr hvi
    · left
      have hi : (D *ᵥ μ) i ≤ d i := hDμ i
      have hcalc : (D *ᵥ μ) i = ((internalMatrix S ι)ᵀ *ᵥ μ) i * v (ι i) := by
        simp only [D, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
          Finset.sum_mul]
        exact Finset.sum_congr rfl fun r _ ↦ by ring
      rw [hcalc] at hi
      simp only [d, hvi, ↓reduceIte] at hi
      linarith

/-- Loop-law characterization of `origLooplessFluxSet`: `v ∈ origLooplessFluxSet S ι l u` holds if
and only if `v` is FBA-feasible and admits no active internal loop. -/
theorem mem_origLooplessFluxSet_iff_no_active_loop {m n k : Type*}
    [Fintype m] [Fintype n] [Fintype k] (S : Matrix m n ℝ) (ι : k ↪ n) (l u v : n → ℝ) :
    v ∈ origLooplessFluxSet S ι l u ↔
      IsFBAFeasible S l u v ∧ ¬ ∃ ℓ : k → ℝ, IsActiveInternalLoop S ι v ℓ := by
  constructor
  · rintro ⟨Δμ, μ, hfba, hsign, hμ⟩
    exact ⟨hfba, (exists_thermodynamic_potential_iff_no_active_loop S ι v).mp ⟨Δμ, μ, hsign, hμ⟩⟩
  · rintro ⟨hfba, hno⟩
    obtain ⟨Δμ, μ, hsign, hμ⟩ := (exists_thermodynamic_potential_iff_no_active_loop S ι v).mpr hno
    exact ⟨Δμ, μ, hfba, hsign, hμ⟩

/-! ### 4. ε-Separated Disjunctive Loopless FBA (`ll-FBA`) -/

/-- Joint feasibility of `(v, Δμ, μ)` in the $\varepsilon$-separated disjunctive `ll-FBA` model. -/
def IsLooplessFeasible {m n k : Type*} [Fintype m] [Fintype n] (S : Matrix m n ℝ) (ι : k ↪ n)
    (l u : n → ℝ) (ε : ℝ) (v : n → ℝ) (Δμ : k → ℝ) (μ : m → ℝ) : Prop :=
  IsFBAFeasible S l u v ∧
    (∀ i : k, (0 ≤ v (ι i) ∧ Δμ i ≤ -ε) ∨ (v (ι i) ≤ 0 ∧ ε ≤ Δμ i)) ∧
    Δμ = (internalMatrix S ι)ᵀ *ᵥ μ

/-- Definitional equality for `IsLooplessFeasible`. -/
lemma isLooplessFeasible_def {m n k : Type*} [Fintype m] [Fintype n] (S : Matrix m n ℝ)
    (ι : k ↪ n) (l u : n → ℝ) (ε : ℝ) (v : n → ℝ) (Δμ : k → ℝ) (μ : m → ℝ) :
    IsLooplessFeasible S ι l u ε v Δμ μ =
      (IsFBAFeasible S l u v ∧
        (∀ i : k, (0 ≤ v (ι i) ∧ Δμ i ≤ -ε) ∨ (v (ι i) ≤ 0 ∧ ε ≤ Δμ i)) ∧
        Δμ = (internalMatrix S ι)ᵀ *ᵥ μ) := rfl

/-- Unfolding characterization of `IsLooplessFeasible`. -/
@[simp, grind =]
lemma isLooplessFeasible_iff {m n k : Type*} [Fintype m] [Fintype n] {S : Matrix m n ℝ}
    {ι : k ↪ n} {l u : n → ℝ} {ε : ℝ} {v : n → ℝ} {Δμ : k → ℝ} {μ : m → ℝ} :
    IsLooplessFeasible S ι l u ε v Δμ μ ↔
      IsFBAFeasible S l u v ∧
        (∀ i : k, (0 ≤ v (ι i) ∧ Δμ i ≤ -ε) ∨ (v (ι i) ≤ 0 ∧ ε ≤ Δμ i)) ∧
        Δμ = (internalMatrix S ι)ᵀ *ᵥ μ := Iff.rfl

/-- Projection onto flux space `n → ℝ` of the $\varepsilon$-separated disjunctive `ll-FBA` set. -/
def looplessFluxSet {m n k : Type*} [Fintype m] [Fintype n] (S : Matrix m n ℝ) (ι : k ↪ n)
    (l u : n → ℝ) (ε : ℝ) : Set (n → ℝ) :=
  {v | ∃ (Δμ : k → ℝ) (μ : m → ℝ), IsLooplessFeasible S ι l u ε v Δμ μ}

/-- Definitional equality for `looplessFluxSet`. -/
lemma looplessFluxSet_def {m n k : Type*} [Fintype m] [Fintype n] (S : Matrix m n ℝ) (ι : k ↪ n)
    (l u : n → ℝ) (ε : ℝ) :
    looplessFluxSet S ι l u ε =
      {v | ∃ (Δμ : k → ℝ) (μ : m → ℝ), IsLooplessFeasible S ι l u ε v Δμ μ} := rfl

/-- Membership characterization of `looplessFluxSet`. -/
@[simp, grind =]
lemma mem_looplessFluxSet_iff {m n k : Type*} [Fintype m] [Fintype n] {S : Matrix m n ℝ}
    {ι : k ↪ n} {l u : n → ℝ} {ε : ℝ} {v : n → ℝ} :
    v ∈ looplessFluxSet S ι l u ε ↔
      ∃ (Δμ : k → ℝ) (μ : m → ℝ), IsLooplessFeasible S ι l u ε v Δμ μ := Iff.rfl

/-- Optimality of `v : n → ℝ` for `ll-FBA` maximizing `c ⬝ᵥ w` over `looplessFluxSet S ι l u ε`. -/
def IsLooplessOptimal {m n k : Type*} [Fintype m] [Fintype n] (S : Matrix m n ℝ) (ι : k ↪ n)
    (l u c : n → ℝ) (ε : ℝ) (v : n → ℝ) : Prop :=
  v ∈ looplessFluxSet S ι l u ε ∧ IsMaxOn (fun w ↦ c ⬝ᵥ w) (looplessFluxSet S ι l u ε) v

/-- Definitional equality for `IsLooplessOptimal`. -/
lemma isLooplessOptimal_def {m n k : Type*} [Fintype m] [Fintype n] (S : Matrix m n ℝ)
    (ι : k ↪ n) (l u c : n → ℝ) (ε : ℝ) (v : n → ℝ) :
    IsLooplessOptimal S ι l u c ε v =
      (v ∈ looplessFluxSet S ι l u ε ∧ IsMaxOn (fun w ↦ c ⬝ᵥ w) (looplessFluxSet S ι l u ε) v) :=
  rfl

/-- Pointwise optimality characterization of `IsLooplessOptimal`. -/
@[simp, grind =]
lemma isLooplessOptimal_iff {m n k : Type*} [Fintype m] [Fintype n] {S : Matrix m n ℝ}
    {ι : k ↪ n} {l u c : n → ℝ} {ε : ℝ} {v : n → ℝ} :
    IsLooplessOptimal S ι l u c ε v ↔
      v ∈ looplessFluxSet S ι l u ε ∧ ∀ w ∈ looplessFluxSet S ι l u ε, c ⬝ᵥ w ≤ c ⬝ᵥ v :=
  and_congr_right' isMaxOn_iff

/-- Every `ll-FBA`-feasible flux vector belongs to `fbaFeasibleSet S l u`. -/
lemma looplessFluxSet_subset_fbaFeasibleSet {m n k : Type*} [Fintype m] [Fintype n]
    (S : Matrix m n ℝ) (ι : k ↪ n) (l u : n → ℝ) (ε : ℝ) :
    looplessFluxSet S ι l u ε ⊆ fbaFeasibleSet S l u := fun _ ⟨_, _, hv, _, _⟩ ↦ hv

/-- For `0 < ε`, any $\varepsilon$-separated loopless feasible triple `(v, Δμ, μ)` satisfies the
strict-sign loopless FBA constraints. -/
theorem isOrigLooplessFeasible_of_isLooplessFeasible {m n k : Type*} [Fintype m] [Fintype n]
    {S : Matrix m n ℝ} {ι : k ↪ n} {l u : n → ℝ} {ε : ℝ} {v : n → ℝ} {Δμ : k → ℝ} {μ : m → ℝ}
    (hε : 0 < ε) (h : IsLooplessFeasible S ι l u ε v Δμ μ) :
    IsOrigLooplessFeasible S ι l u v Δμ μ := by
  refine ⟨h.1, fun i ↦ ?_, h.2.2⟩
  by_cases hvi : v (ι i) = 0
  · exact Or.inr hvi
  · left
    rcases h.2.1 i with ⟨hv0, hΔ⟩ | ⟨hv0, hΔ⟩
    · exact mul_neg_of_neg_of_pos (by linarith) (lt_of_le_of_ne hv0 (Ne.symm hvi))
    · exact mul_neg_of_pos_of_neg (by linarith) (lt_of_le_of_ne hv0 hvi)

/-- For `0 < ε`, `looplessFluxSet S ι l u ε` is contained in `origLooplessFluxSet S ι l u`. -/
theorem looplessFluxSet_subset_origLooplessFluxSet {m n k : Type*} [Fintype m] [Fintype n]
    (S : Matrix m n ℝ) (ι : k ↪ n) (l u : n → ℝ) {ε : ℝ} (hε : 0 < ε) :
    looplessFluxSet S ι l u ε ⊆ origLooplessFluxSet S ι l u :=
  fun _ ⟨Δμ, μ, h⟩ ↦ ⟨Δμ, μ, isOrigLooplessFeasible_of_isLooplessFeasible hε h⟩

/-- For `0 < ε`, no flux vector in `looplessFluxSet S ι l u ε` contains an active internal loop. -/
theorem not_exists_activeInternalLoop_of_mem_looplessFluxSet {m n k : Type*}
    [Fintype m] [Fintype n] [Fintype k] {S : Matrix m n ℝ} {ι : k ↪ n} {l u : n → ℝ} {ε : ℝ}
    {v : n → ℝ} (hε : 0 < ε) (hv : v ∈ looplessFluxSet S ι l u ε) :
    ¬ ∃ ℓ : k → ℝ, IsActiveInternalLoop S ι v ℓ :=
  ((mem_origLooplessFluxSet_iff_no_active_loop S ι l u v).mp
    (looplessFluxSet_subset_origLooplessFluxSet S ι l u hε hv)).2

/-- Positive rescaling of `(Δμ, μ)` maps `IsLooplessFeasible` at threshold `ε₁ > 0` to threshold
`ε₂ > 0` for the same flux vector `v`. -/
theorem isLooplessFeasible_rescale {m n k : Type*} [Fintype m] [Fintype n] {S : Matrix m n ℝ}
    {ι : k ↪ n} {l u : n → ℝ} {ε₁ ε₂ : ℝ} {v : n → ℝ} {Δμ : k → ℝ} {μ : m → ℝ}
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (h : IsLooplessFeasible S ι l u ε₁ v Δμ μ) :
    IsLooplessFeasible S ι l u ε₂ v ((ε₂ / ε₁) • Δμ) ((ε₂ / ε₁) • μ) := by
  have ht : 0 < ε₂ / ε₁ := div_pos hε₂ hε₁
  refine ⟨h.1, fun i ↦ ?_, by rw [h.2.2, Matrix.mulVec_smul]⟩
  rcases h.2.1 i with ⟨hv0, hΔ⟩ | ⟨hv0, hΔ⟩
  · refine Or.inl ⟨hv0, ?_⟩
    change (ε₂ / ε₁) * Δμ i ≤ -ε₂
    calc
      (ε₂ / ε₁) * Δμ i ≤ (ε₂ / ε₁) * (-ε₁) := mul_le_mul_of_nonneg_left hΔ ht.le
      _ = -ε₂ := by rw [mul_neg, div_mul_cancel₀ _ hε₁.ne']
  · refine Or.inr ⟨hv0, ?_⟩
    change ε₂ ≤ (ε₂ / ε₁) * Δμ i
    calc
      ε₂ = (ε₂ / ε₁) * ε₁ := (div_mul_cancel₀ _ hε₁.ne').symm
      _ ≤ (ε₂ / ε₁) * Δμ i := mul_le_mul_of_nonneg_left hΔ ht.le

/-- The feasible flux set `looplessFluxSet S ι l u ε` is invariant across all `ε > 0`. -/
theorem looplessFluxSet_eq_of_pos {m n k : Type*} [Fintype m] [Fintype n] (S : Matrix m n ℝ)
    (ι : k ↪ n) (l u : n → ℝ) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) :
    looplessFluxSet S ι l u ε₁ = looplessFluxSet S ι l u ε₂ := by
  ext v
  exact ⟨fun ⟨Δμ, μ, h⟩ ↦ ⟨_, _, isLooplessFeasible_rescale hε₁ hε₂ h⟩,
    fun ⟨Δμ, μ, h⟩ ↦ ⟨_, _, isLooplessFeasible_rescale hε₂ hε₁ h⟩⟩

/-- Optimality in `ll-FBA` is invariant across all positive thresholds `ε > 0`. -/
theorem isLooplessOptimal_iff_of_pos {m n k : Type*} [Fintype m] [Fintype n] (S : Matrix m n ℝ)
    (ι : k ↪ n) (l u c : n → ℝ) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (v : n → ℝ) :
    IsLooplessOptimal S ι l u c ε₁ v ↔ IsLooplessOptimal S ι l u c ε₂ v := by
  simp only [isLooplessOptimal_def, looplessFluxSet_eq_of_pos S ι l u hε₁ hε₂]

/-- If `0 < ε` and some internal reaction `i : k` has zero column in `S`, `looplessFluxSet` is
empty. -/
theorem looplessFluxSet_eq_empty_of_col_eq_zero {m n k : Type*} [Fintype m] [Fintype n]
    (S : Matrix m n ℝ) (ι : k ↪ n) (l u : n → ℝ) {ε : ℝ} (hε : 0 < ε) {i : k}
    (hcol : (fun r : m ↦ S r (ι i)) = 0) :
    looplessFluxSet S ι l u ε = ∅ := by
  ext v
  simp only [mem_looplessFluxSet_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨Δμ, μ, _, hdisj, rfl⟩
  have hzero : ((internalMatrix S ι)ᵀ *ᵥ μ) i = 0 := by
    have h0 : ∀ r : m, S r (ι i) = 0 := congrFun hcol
    simp [Matrix.mulVec, dotProduct, h0]
  rcases hdisj i with ⟨_, hle⟩ | ⟨_, hge⟩ <;> linarith

/-- Finite hyperplane avoidance: nonzero internal reaction columns admit `w` with all entries of
`(internalMatrix S ι)ᵀ *ᵥ w` nonzero on `s`. -/
private lemma exists_mulVec_transpose_ne_zero_of_col_ne_zero {m n k : Type*} [Fintype m]
    (S : Matrix m n ℝ) (ι : k ↪ n) (s : Finset k)
    (hcol : ∀ i ∈ s, (fun r : m ↦ S r (ι i)) ≠ 0) :
    ∃ w : m → ℝ, ∀ i ∈ s, ((internalMatrix S ι)ᵀ *ᵥ w) i ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun _ hi ↦ False.elim (Finset.notMem_empty _ hi)⟩
  | @insert a s ha ih =>
    obtain ⟨w, hw⟩ := ih (fun i hi ↦ hcol i (Finset.mem_insert_of_mem hi))
    by_cases hwa : ((internalMatrix S ι)ᵀ *ᵥ w) a = 0
    · obtain ⟨r₀, hr₀⟩ := Function.ne_iff.mp (hcol a (Finset.mem_insert_self a s))
      simp only [Pi.zero_apply] at hr₀
      let e : m → ℝ := Pi.single r₀ 1
      have he_apply (i : k) : ((internalMatrix S ι)ᵀ *ᵥ e) i = S r₀ (ι i) := by
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, internalMatrix_apply, e]
        rw [Finset.sum_eq_single r₀]
        · simp
        · exact fun r _ hr ↦ by simp [Pi.single_eq_of_ne hr]
        · exact fun h ↦ False.elim (h (Finset.mem_univ r₀))
      let f : k → ℝ := fun j ↦ |((internalMatrix S ι)ᵀ *ᵥ e) j| / |((internalMatrix S ι)ᵀ *ᵥ w) j|
      let t : ℝ := 1 + ∑ j ∈ s, f j
      have ht_pos : 0 < t := by
        have hsum : 0 ≤ ∑ j ∈ s, f j :=
          Finset.sum_nonneg fun _ _ ↦ div_nonneg (abs_nonneg _) (abs_nonneg _)
        linarith
      refine ⟨t • w + e, fun i hi ↦ ?_⟩
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rcases Finset.mem_insert.mp hi with rfl | his
      · rw [hwa, mul_zero, zero_add, he_apply]
        exact hr₀
      · have hw_abs : 0 < |((internalMatrix S ι)ᵀ *ᵥ w) i| := abs_pos.mpr (hw i his)
        have hle_sum : f i ≤ ∑ j ∈ s, f j :=
          Finset.single_le_sum (fun _ _ ↦ div_nonneg (abs_nonneg _) (abs_nonneg _)) his
        have hlt_t : |((internalMatrix S ι)ᵀ *ᵥ e) i| / |((internalMatrix S ι)ᵀ *ᵥ w) i| < t := by
          change f i < t
          linarith
        have hlt_mul :
            |((internalMatrix S ι)ᵀ *ᵥ e) i| < |t * ((internalMatrix S ι)ᵀ *ᵥ w) i| := by
          rw [abs_mul, abs_of_pos ht_pos]
          exact (div_lt_iff₀ hw_abs).mp hlt_t
        intro hsum0
        rw [eq_neg_of_add_eq_zero_right hsum0, abs_neg] at hlt_mul
        exact lt_irrefl _ hlt_mul
    · exact ⟨w, fun i hi ↦ (Finset.mem_insert.mp hi).elim (fun h ↦ h ▸ hwa) (hw i)⟩

/-- Whenever `0 < ε` and every internal reaction column of `S` is nonzero, the
$\varepsilon$-separated `ll-FBA` flux set coincides with `origLooplessFluxSet S ι l u`. -/
theorem looplessFluxSet_eq_origLooplessFluxSet_of_col_ne_zero {m n k : Type*}
    [Fintype m] [Fintype n] (S : Matrix m n ℝ) (ι : k ↪ n) (l u : n → ℝ) {ε : ℝ}
    (hε : 0 < ε) (hcol : ∀ i : k, (fun r : m ↦ S r (ι i)) ≠ 0) :
    looplessFluxSet S ι l u ε = origLooplessFluxSet S ι l u := by
  classical
  have : Finite k := Finite.of_injective ι ι.injective
  let _ := Fintype.ofFinite k
  apply Set.Subset.antisymm (looplessFluxSet_subset_origLooplessFluxSet S ι l u hε)
  rintro v ⟨Δμ, μ, hfba, hsign, rfl⟩
  obtain ⟨w, hw⟩ := exists_mulVec_transpose_ne_zero_of_col_ne_zero S ι Finset.univ
    (fun i _ ↦ hcol i)
  let ratio : k → ℝ := fun i ↦
    if ((internalMatrix S ι)ᵀ *ᵥ μ) i = 0 then 0
    else |((internalMatrix S ι)ᵀ *ᵥ w) i| / |((internalMatrix S ι)ᵀ *ᵥ μ) i|
  have hratio_nonneg (i : k) : 0 ≤ ratio i := by
    simp only [ratio]; split_ifs; exacts [le_rfl, div_nonneg (abs_nonneg _) (abs_nonneg _)]
  let t : ℝ := 1 + ∑ i : k, ratio i
  let μ₁ : m → ℝ := t • μ + w
  let Δμ₁ : k → ℝ := (internalMatrix S ι)ᵀ *ᵥ μ₁
  have hΔμ₁_eq (i : k) :
      Δμ₁ i = t * ((internalMatrix S ι)ᵀ *ᵥ μ) i + ((internalMatrix S ι)ᵀ *ᵥ w) i := by
    simp [Δμ₁, μ₁, Matrix.mulVec_add, Matrix.mulVec_smul]
  have hstrict : ∀ i : k, (0 ≤ v (ι i) ∧ Δμ₁ i < 0) ∨ (v (ι i) ≤ 0 ∧ 0 < Δμ₁ i) := by
    intro i
    by_cases hμi : ((internalMatrix S ι)ᵀ *ᵥ μ) i = 0
    · have hvi0 : v (ι i) = 0 := (hsign i).resolve_left (by simp [hμi])
      have hΔ1 : Δμ₁ i = ((internalMatrix S ι)ᵀ *ᵥ w) i := by simp [hΔμ₁_eq, hμi]
      exact (lt_or_gt_of_ne (hw i (Finset.mem_univ i))).elim
        (fun hlt ↦ Or.inl ⟨hvi0.ge, hΔ1 ▸ hlt⟩) (fun hgt ↦ Or.inr ⟨hvi0.le, hΔ1 ▸ hgt⟩)
    · have habs_pos : 0 < |((internalMatrix S ι)ᵀ *ᵥ μ) i| := abs_pos.mpr hμi
      have hle_sum : ratio i ≤ ∑ j : k, ratio j :=
        Finset.single_le_sum (fun j _ ↦ hratio_nonneg j) (Finset.mem_univ i)
      have hlt_t : |((internalMatrix S ι)ᵀ *ᵥ w) i| / |((internalMatrix S ι)ᵀ *ᵥ μ) i| < t := by
        have hri : ratio i =
            |((internalMatrix S ι)ᵀ *ᵥ w) i| / |((internalMatrix S ι)ᵀ *ᵥ μ) i| := by
          simp [ratio, hμi]
        linarith
      have hbound : |((internalMatrix S ι)ᵀ *ᵥ w) i| < t * |((internalMatrix S ι)ᵀ *ᵥ μ) i| :=
        (div_lt_iff₀ habs_pos).mp hlt_t
      rcases lt_or_gt_of_ne hμi with hμ_neg | hμ_pos
      · refine Or.inl ⟨(hsign i).elim (fun hp ↦ (pos_of_mul_neg_right hp hμ_neg.le).le)
          (fun hv0 ↦ hv0.ge), ?_⟩
        rw [abs_of_neg hμ_neg] at hbound
        linarith [hΔμ₁_eq i, le_abs_self (((internalMatrix S ι)ᵀ *ᵥ w) i), hbound]
      · refine Or.inr ⟨(hsign i).elim (fun hp ↦ (neg_of_mul_neg_right hp hμ_pos.le).le)
          (fun hv0 ↦ hv0.le), ?_⟩
        rw [abs_of_pos hμ_pos] at hbound
        linarith [hΔμ₁_eq i, neg_abs_le (((internalMatrix S ι)ᵀ *ᵥ w) i), hbound]
  have hΔμ₁_ne (i : k) : Δμ₁ i ≠ 0 :=
    (hstrict i).elim (fun h ↦ h.2.ne) (fun h ↦ h.2.ne')
  let g : k → ℝ := fun j ↦ ε / |Δμ₁ j|
  let s : ℝ := 1 + ∑ i : k, g i
  refine ⟨s • Δμ₁, s • μ₁, hfba, fun i ↦ ?_, by simp [Δμ₁, Matrix.mulVec_smul]⟩
  have habs_pos : 0 < |Δμ₁ i| := abs_pos.mpr (hΔμ₁_ne i)
  have hle_s : ε / |Δμ₁ i| ≤ s := by
    have hle_sum : g i ≤ ∑ j : k, g j :=
      Finset.single_le_sum (fun _ _ ↦ div_nonneg hε.le (abs_nonneg _)) (Finset.mem_univ i)
    change g i ≤ s
    linarith
  have hε_le : ε ≤ s * |Δμ₁ i| := (div_le_iff₀ habs_pos).mp hle_s
  rcases hstrict i with ⟨hv0, hlt⟩ | ⟨hv0, hgt⟩
  · rw [abs_of_neg hlt] at hε_le
    exact Or.inl ⟨hv0, by change s * Δμ₁ i ≤ -ε; linarith⟩
  · rw [abs_of_pos hgt] at hε_le
    exact Or.inr ⟨hv0, by change ε ≤ s * Δμ₁ i; linarith⟩

/-- The disjunctive `ll-FBA` feasible flux set `looplessFluxSet S ι l u ε` is closed in `n → ℝ`. -/
theorem isClosed_looplessFluxSet {m n k : Type*} [Fintype m] [Fintype n]
    (S : Matrix m n ℝ) (ι : k ↪ n) (l u : n → ℝ) (ε : ℝ) :
    IsClosed (looplessFluxSet S ι l u ε) := by
  classical
  have : Finite k := Finite.of_injective ι ι.injective
  have horth : looplessFluxSet S ι l u ε =
      ⋃ (σ : k → Bool),
        if (∃ μ : m → ℝ, ∀ i : k,
            if σ i then ((internalMatrix S ι)ᵀ *ᵥ μ) i ≤ -ε
            else ε ≤ ((internalMatrix S ι)ᵀ *ᵥ μ) i)
        then {v ∈ fbaFeasibleSet S l u | ∀ i : k, if σ i then 0 ≤ v (ι i) else v (ι i) ≤ 0}
        else ∅ := by
    ext v
    simp only [mem_looplessFluxSet_iff, isLooplessFeasible_iff, Set.mem_iUnion]
    constructor
    · rintro ⟨Δμ, μ, hfba, hdisj, rfl⟩
      let σ : k → Bool := fun i ↦ decide (0 ≤ v (ι i) ∧ ((internalMatrix S ι)ᵀ *ᵥ μ) i ≤ -ε)
      refine ⟨σ, ?_⟩
      have hμ : ∃ μ' : m → ℝ, ∀ i : k,
          if σ i then ((internalMatrix S ι)ᵀ *ᵥ μ') i ≤ -ε
          else ε ≤ ((internalMatrix S ι)ᵀ *ᵥ μ') i := ⟨μ, fun i ↦ by
        by_cases hi : 0 ≤ v (ι i) ∧ ((internalMatrix S ι)ᵀ *ᵥ μ) i ≤ -ε
        · simp [σ, hi]
        · simp [σ, hi, ((hdisj i).resolve_left hi).2]⟩
      split_ifs
      refine ⟨hfba, fun i ↦ ?_⟩
      by_cases hi : 0 ≤ v (ι i) ∧ ((internalMatrix S ι)ᵀ *ᵥ μ) i ≤ -ε
      · simp [σ, hi]
      · simp [σ, hi, ((hdisj i).resolve_left hi).1]
    · rintro ⟨σ, hv⟩
      split_ifs at hv with hμ
      · obtain ⟨μ, hμ⟩ := hμ
        rcases hv with ⟨hfba, hvσ⟩
        refine ⟨(internalMatrix S ι)ᵀ *ᵥ μ, μ, hfba, fun i ↦ ?_, rfl⟩
        have hvi := hvσ i; have hμi := hμ i
        cases hσ : σ i <;> simp only [hσ, Bool.false_eq_true, ↓reduceIte] at hvi hμi
        · exact Or.inr ⟨hvi, hμi⟩
        · exact Or.inl ⟨hvi, hμi⟩
      · exact False.elim hv
  rw [horth]
  refine isClosed_iUnion_of_finite fun σ ↦ ?_
  split_ifs
  · have heq : {v ∈ fbaFeasibleSet S l u | ∀ i : k, if σ i then 0 ≤ v (ι i) else v (ι i) ≤ 0} =
        fbaFeasibleSet S l u ∩
          ⋂ i : k, (if σ i then {v : n → ℝ | 0 ≤ v (ι i)} else {v : n → ℝ | v (ι i) ≤ 0}) := by
      ext v
      simp only [Set.mem_sep_iff, Set.mem_inter_iff, Set.mem_iInter]
      exact and_congr_right fun _ ↦ forall_congr' fun i ↦ by cases σ i <;> simp
    rw [heq]
    refine (isClosed_fbaFeasibleSet S l u).inter (isClosed_iInter fun i ↦ ?_)
    cases σ i
    · exact isClosed_le (continuous_apply (ι i)) continuous_const
    · exact isClosed_le continuous_const (continuous_apply (ι i))
  · exact isClosed_empty

/-- The disjunctive `ll-FBA` feasible flux set `looplessFluxSet S ι l u ε` is compact in `n → ℝ`. -/
theorem isCompact_looplessFluxSet {m n k : Type*} [Fintype m] [Fintype n]
    (S : Matrix m n ℝ) (ι : k ↪ n) (l u : n → ℝ) (ε : ℝ) :
    IsCompact (looplessFluxSet S ι l u ε) :=
  IsCompact.of_isClosed_subset (isCompact_fbaFeasibleSet S l u)
    (isClosed_looplessFluxSet S ι l u ε) (looplessFluxSet_subset_fbaFeasibleSet S ι l u ε)

/-- Every nonempty disjunctive `ll-FBA` feasible set admits an optimal loopless flux vector. -/
theorem exists_isLooplessOptimal_of_nonempty {m n k : Type*} [Fintype m] [Fintype n]
    {S : Matrix m n ℝ} {ι : k ↪ n} {l u : n → ℝ} (c : n → ℝ) {ε : ℝ}
    (hne : (looplessFluxSet S ι l u ε).Nonempty) :
    ∃ v : n → ℝ, IsLooplessOptimal S ι l u c ε v := by
  obtain ⟨v, hv, hmax⟩ :=
    (isCompact_looplessFluxSet S ι l u ε).exists_isMaxOn hne
      (continuous_dotProduct_left c).continuousOn
  exact ⟨v, hv, hmax⟩

/-! ### 5. Worked Three-Metabolite, Five-Reaction Benchmark Network -/

/-- Stoichiometric matrix `S : Matrix (Fin 3) (Fin 5) ℝ` of the five-reaction benchmark network. -/
def loopExampleS : Matrix (Fin 3) (Fin 5) ℝ :=
  Matrix.of ![![1, -1, 0, -1, 0], ![0, 1, -1, 0, 0], ![0, 0, 1, 1, -1]]

/-- Definitional equality for `loopExampleS`. -/
lemma loopExampleS_def :
    loopExampleS = Matrix.of ![![1, -1, 0, -1, 0], ![0, 1, -1, 0, 0], ![0, 0, 1, 1, -1]] := rfl

/-- Entrywise evaluation of `loopExampleS`. -/
@[simp, grind =]
lemma loopExampleS_apply (r : Fin 3) (j : Fin 5) :
    loopExampleS r j = ![![1, -1, 0, -1, 0], ![0, 1, -1, 0, 0], ![0, 0, 1, 1, -1]] r j := rfl

/-- Embedding of the three internal reactions `(1, 2, 3)` into `Fin 5`. -/
def loopExampleInternal : Fin 3 ↪ Fin 5 := ⟨![1, 2, 3], by decide⟩

/-- Definitional equality for `loopExampleInternal`. -/
lemma loopExampleInternal_def : loopExampleInternal = ⟨![1, 2, 3], by decide⟩ := rfl

/-- Applying `loopExampleInternal` selects reactions `![1, 2, 3]`. -/
@[simp, grind =]
lemma loopExampleInternal_apply (i : Fin 3) :
    loopExampleInternal i = (![1, 2, 3] : Fin 3 → Fin 5) i := rfl

/-- Lower flux bounds `![0, -30, -30, -30, 0]` of the five-reaction benchmark network. -/
def loopExampleLower : Fin 5 → ℝ := ![0, -30, -30, -30, 0]

/-- Definitional equality for `loopExampleLower`. -/
lemma loopExampleLower_def : loopExampleLower = ![0, -30, -30, -30, 0] := rfl

/-- Coordinatewise evaluation of `loopExampleLower`. -/
@[simp, grind =]
lemma loopExampleLower_apply (j : Fin 5) :
    loopExampleLower j = (![0, -30, -30, -30, 0] : Fin 5 → ℝ) j := rfl

/-- Upper flux bounds `![10, 30, 30, 30, 10]` of the five-reaction benchmark network. -/
def loopExampleUpper : Fin 5 → ℝ := ![10, 30, 30, 30, 10]

/-- Definitional equality for `loopExampleUpper`. -/
lemma loopExampleUpper_def : loopExampleUpper = ![10, 30, 30, 30, 10] := rfl

/-- Coordinatewise evaluation of `loopExampleUpper`. -/
@[simp, grind =]
lemma loopExampleUpper_apply (j : Fin 5) :
    loopExampleUpper j = (![10, 30, 30, 30, 10] : Fin 5 → ℝ) j := rfl

/-- Objective vector `![0, 1, 1, 1, 0]` maximizing total internal flux. -/
def loopExampleObj : Fin 5 → ℝ := ![0, 1, 1, 1, 0]

/-- Definitional equality for `loopExampleObj`. -/
lemma loopExampleObj_def : loopExampleObj = ![0, 1, 1, 1, 0] := rfl

/-- Coordinatewise evaluation of `loopExampleObj`. -/
@[simp, grind =]
lemma loopExampleObj_apply (j : Fin 5) :
    loopExampleObj j = (![0, 1, 1, 1, 0] : Fin 5 → ℝ) j := rfl

/-- Optimal FBA flux vector `![10, 30, 30, -20, 10]` containing an internal cycle of flux `20`. -/
def loopExampleFBAOpt : Fin 5 → ℝ := ![10, 30, 30, -20, 10]

/-- Definitional equality for `loopExampleFBAOpt`. -/
lemma loopExampleFBAOpt_def : loopExampleFBAOpt = ![10, 30, 30, -20, 10] := rfl

/-- Coordinatewise evaluation of `loopExampleFBAOpt`. -/
@[simp, grind =]
lemma loopExampleFBAOpt_apply (j : Fin 5) :
    loopExampleFBAOpt j = (![10, 30, 30, -20, 10] : Fin 5 → ℝ) j := rfl

/-- Internal cycle vector `![20, 20, -20]` active in `loopExampleFBAOpt`. -/
def loopExampleCycle : Fin 3 → ℝ := ![20, 20, -20]

/-- Definitional equality for `loopExampleCycle`. -/
lemma loopExampleCycle_def : loopExampleCycle = ![20, 20, -20] := rfl

/-- Coordinatewise evaluation of `loopExampleCycle`. -/
@[simp, grind =]
lemma loopExampleCycle_apply (i : Fin 3) :
    loopExampleCycle i = (![20, 20, -20] : Fin 3 → ℝ) i := rfl

/-- Optimal loopless flux vector `![10, 10, 10, 0, 10]` for the five-reaction benchmark network. -/
def loopExampleLooplessOpt : Fin 5 → ℝ := ![10, 10, 10, 0, 10]

/-- Definitional equality for `loopExampleLooplessOpt`. -/
lemma loopExampleLooplessOpt_def : loopExampleLooplessOpt = ![10, 10, 10, 0, 10] := rfl

/-- Coordinatewise evaluation of `loopExampleLooplessOpt`. -/
@[simp, grind =]
lemma loopExampleLooplessOpt_apply (j : Fin 5) :
    loopExampleLooplessOpt j = (![10, 10, 10, 0, 10] : Fin 5 → ℝ) j := rfl

/-- Objective value of `loopExampleFBAOpt` equals `40`. -/
@[simp]
theorem loopExampleObj_dotProduct_fbaOpt : loopExampleObj ⬝ᵥ loopExampleFBAOpt = 40 := by
  norm_num [dotProduct, Fin.sum_univ_five]

/-- `loopExampleFBAOpt` is optimal for the FBA linear program on the benchmark network. -/
theorem isFBAOptimal_loopExampleFBAOpt :
    IsFBAOptimal loopExampleS loopExampleLower loopExampleUpper loopExampleObj
      loopExampleFBAOpt := by
  rw [isFBAOptimal_iff]
  refine ⟨⟨funext fun r ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩, fun w ⟨hSw, _, hwu⟩ ↦ ?_⟩
  · fin_cases r <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_five]
  · fin_cases j <;> norm_num
  · fin_cases j <;> norm_num
  · have hr0 : w 0 + -w 1 + -w 3 = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_five] using congrFun hSw 0
    have hu0 : w 0 ≤ 10 := by simpa using hwu 0
    have hu2 : w 2 ≤ 30 := by simpa using hwu 2
    have hobj : loopExampleObj ⬝ᵥ w = w 1 + w 2 + w 3 := by
      simp [dotProduct, Fin.sum_univ_five]
    rw [hobj, loopExampleObj_dotProduct_fbaOpt]
    linarith

/-- `loopExampleCycle` is an internal loop active in `loopExampleFBAOpt`. -/
theorem isActiveInternalLoop_loopExampleFBAOpt :
    IsActiveInternalLoop loopExampleS loopExampleInternal loopExampleFBAOpt loopExampleCycle := by
  refine ⟨⟨fun h0 ↦ ?_, ?_⟩, fun i _ ↦ ?_⟩
  · have h00 : loopExampleCycle 0 = 0 := congrFun h0 0
    norm_num at h00
  · ext r; fin_cases r <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · fin_cases i <;> norm_num

/-- `loopExampleFBAOpt` is excluded from `origLooplessFluxSet`. -/
theorem loopExampleFBAOpt_notMem_origLooplessFluxSet :
    loopExampleFBAOpt ∉
      origLooplessFluxSet loopExampleS loopExampleInternal loopExampleLower loopExampleUpper := by
  rw [mem_origLooplessFluxSet_iff_no_active_loop]
  exact fun ⟨_, hno⟩ ↦ hno ⟨loopExampleCycle, isActiveInternalLoop_loopExampleFBAOpt⟩

/-- `loopExampleFBAOpt` is excluded from `looplessFluxSet` at threshold `ε = 1`. -/
theorem loopExampleFBAOpt_notMem_looplessFluxSet :
    loopExampleFBAOpt ∉
      looplessFluxSet loopExampleS loopExampleInternal loopExampleLower loopExampleUpper 1 :=
  fun hv ↦ loopExampleFBAOpt_notMem_origLooplessFluxSet
    (looplessFluxSet_subset_origLooplessFluxSet _ _ _ _ zero_lt_one hv)

/-- Objective value of `loopExampleLooplessOpt` equals `20`. -/
@[simp]
theorem loopExampleObj_dotProduct_looplessOpt :
    loopExampleObj ⬝ᵥ loopExampleLooplessOpt = 20 := by
  norm_num [dotProduct, Fin.sum_univ_five]

/-- `loopExampleLooplessOpt` is feasible in `ll-FBA` at threshold `ε = 1`. -/
theorem loopExampleLooplessOpt_mem_looplessFluxSet :
    loopExampleLooplessOpt ∈
      looplessFluxSet loopExampleS loopExampleInternal loopExampleLower loopExampleUpper 1 := by
  refine ⟨![-1, -1, -2], ![2, 1, 0], ⟨funext fun r ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩,
    fun i ↦ ?_, funext fun i ↦ ?_⟩
  · fin_cases r <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_five]
  · fin_cases j <;> norm_num
  · fin_cases j <;> norm_num
  · fin_cases i <;> left <;> norm_num
  · fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_three]

/-- `loopExampleLooplessOpt` is optimal for `ll-FBA` on the benchmark network at `ε = 1`. -/
theorem isLooplessOptimal_loopExampleLooplessOpt :
    IsLooplessOptimal loopExampleS loopExampleInternal loopExampleLower loopExampleUpper
      loopExampleObj 1 loopExampleLooplessOpt := by
  rw [isLooplessOptimal_iff]
  refine ⟨loopExampleLooplessOpt_mem_looplessFluxSet, fun w hw ↦ ?_⟩
  have horig := looplessFluxSet_subset_origLooplessFluxSet _ _ _ _ zero_lt_one hw
  rw [mem_origLooplessFluxSet_iff_no_active_loop] at horig
  rcases horig with ⟨⟨hSw, _, hwu⟩, hnoloop⟩
  have hr0 : w 0 + -w 1 + -w 3 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_five] using congrFun hSw 0
  have hr1 : w 1 + -w 2 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_five] using congrFun hSw 1
  have hu0 : w 0 ≤ 10 := by simpa using hwu 0
  have hobj : loopExampleObj ⬝ᵥ w = w 1 + w 2 + w 3 := by
    simp [dotProduct, Fin.sum_univ_five]
  rw [hobj, loopExampleObj_dotProduct_looplessOpt]
  rcases le_or_gt (w 1) 0 with hw1 | hw1
  · linarith
  · have hw3_nonneg : 0 ≤ w 3 := by
      by_contra hw3
      push Not at hw3
      refine hnoloop ⟨loopExampleCycle, isActiveInternalLoop_loopExampleFBAOpt.1, fun i _ ↦ ?_⟩
      fin_cases i
      · simpa using mul_pos (by norm_num : (0 : ℝ) < 20) hw1
      · simpa using mul_pos (by norm_num : (0 : ℝ) < 20) (by linarith : 0 < w 2)
      · simpa using mul_pos_of_neg_of_neg (by norm_num : (-20 : ℝ) < 0) hw3
    linarith

/-! ### 6. Enzyme-Constrained FBA Extension (`ENZ`) -/

/-- General block stoichiometric matrix coupling `S : Matrix m n ℝ` with `K : Matrix p n ℝ`. -/
def genEnzymeMatrix {m n p : Type*} [DecidableEq p] (S : Matrix m n ℝ) (K : Matrix p n ℝ) :
    Matrix (m ⊕ p) (n ⊕ p) ℝ := Matrix.fromBlocks S 0 K 1

/-- Definitional equality for `genEnzymeMatrix`. -/
lemma genEnzymeMatrix_def {m n p : Type*} [DecidableEq p] (S : Matrix m n ℝ) (K : Matrix p n ℝ) :
    genEnzymeMatrix S K = Matrix.fromBlocks S 0 K 1 := rfl

/-- Upper-left block of `genEnzymeMatrix S K` equals `S`. -/
@[simp, grind =]
lemma genEnzymeMatrix_inl_inl {m n p : Type*} [DecidableEq p] (S : Matrix m n ℝ)
    (K : Matrix p n ℝ) (r : m) (j : n) : genEnzymeMatrix S K (Sum.inl r) (Sum.inl j) = S r j := rfl

/-- Upper-right block of `genEnzymeMatrix S K` vanishes. -/
@[simp, grind =]
lemma genEnzymeMatrix_inl_inr {m n p : Type*} [DecidableEq p] (S : Matrix m n ℝ)
    (K : Matrix p n ℝ) (r : m) (i : p) : genEnzymeMatrix S K (Sum.inl r) (Sum.inr i) = 0 := rfl

/-- Lower-left block of `genEnzymeMatrix S K` equals `K`. -/
@[simp, grind =]
lemma genEnzymeMatrix_inr_inl {m n p : Type*} [DecidableEq p] (S : Matrix m n ℝ)
    (K : Matrix p n ℝ) (i : p) (j : n) : genEnzymeMatrix S K (Sum.inr i) (Sum.inl j) = K i j := rfl

/-- Lower-right block of `genEnzymeMatrix S K` is the Kronecker delta on `p`. -/
@[simp, grind =]
lemma genEnzymeMatrix_inr_inr {m n p : Type*} [DecidableEq p] (S : Matrix m n ℝ)
    (K : Matrix p n ℝ) (i j : p) :
    genEnzymeMatrix S K (Sum.inr i) (Sum.inr j) = if i = j then 1 else 0 := by
  simp [genEnzymeMatrix, Matrix.one_apply]

/-- Homogeneous steady-state equation for `genEnzymeMatrix S K` splits into `S *ᵥ v = 0` and
`K *ᵥ v + e = 0`. -/
theorem genEnzymeMatrix_mulVec_eq_zero_iff {m n p : Type*} [Fintype n] [Fintype p] [DecidableEq p]
    (S : Matrix m n ℝ) (K : Matrix p n ℝ) (v : n → ℝ) (e : p → ℝ) :
    genEnzymeMatrix S K *ᵥ Sum.elim v e = 0 ↔ S *ᵥ v = 0 ∧ K *ᵥ v + e = 0 := by
  rw [genEnzymeMatrix_def, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero,
    Matrix.one_mulVec]
  exact ⟨fun h ↦ ⟨funext fun r ↦ congrFun h (Sum.inl r), funext fun i ↦ congrFun h (Sum.inr i)⟩,
    fun ⟨hS, hK⟩ ↦ funext fun x ↦ x.casesOn (congrFun hS) (congrFun hK)⟩

/-- Extended stoichiometric matrix `S^{ENZ} : Matrix (m ⊕ n) (n ⊕ n) ℝ` coupling each reaction `j`
with turnover number `kcat j` to enzyme usage `e j` via `diag(-(1 / kcat j))`. -/
noncomputable def enzymeMatrix {m n : Type*} [DecidableEq n] (S : Matrix m n ℝ) (kcat : n → ℝ) :
    Matrix (m ⊕ n) (n ⊕ n) ℝ :=
  Matrix.fromBlocks S 0 (Matrix.diagonal fun j ↦ -(1 / kcat j)) 1

/-- Definitional equality for `enzymeMatrix`. -/
lemma enzymeMatrix_def {m n : Type*} [DecidableEq n] (S : Matrix m n ℝ) (kcat : n → ℝ) :
    enzymeMatrix S kcat = Matrix.fromBlocks S 0 (Matrix.diagonal fun j ↦ -(1 / kcat j)) 1 := rfl

/-- `enzymeMatrix S kcat` is the diagonal specialization of `genEnzymeMatrix`. -/
lemma enzymeMatrix_eq_genEnzymeMatrix {m n : Type*} [DecidableEq n] (S : Matrix m n ℝ)
    (kcat : n → ℝ) :
    enzymeMatrix S kcat = genEnzymeMatrix S (Matrix.diagonal fun j ↦ -(1 / kcat j)) := rfl

/-- Upper-left block of `enzymeMatrix S kcat` equals `S`. -/
@[simp, grind =]
lemma enzymeMatrix_inl_inl {m n : Type*} [DecidableEq n] (S : Matrix m n ℝ) (kcat : n → ℝ)
    (r : m) (j : n) : enzymeMatrix S kcat (Sum.inl r) (Sum.inl j) = S r j := rfl

/-- Upper-right block of `enzymeMatrix S kcat` vanishes. -/
@[simp, grind =]
lemma enzymeMatrix_inl_inr {m n : Type*} [DecidableEq n] (S : Matrix m n ℝ) (kcat : n → ℝ)
    (r : m) (j : n) : enzymeMatrix S kcat (Sum.inl r) (Sum.inr j) = 0 := rfl

/-- Lower-left block of `enzymeMatrix S kcat` has `-(1 / kcat i)` on the diagonal and `0` off. -/
@[simp, grind =]
lemma enzymeMatrix_inr_inl {m n : Type*} [DecidableEq n] (S : Matrix m n ℝ) (kcat : n → ℝ)
    (i j : n) :
    enzymeMatrix S kcat (Sum.inr i) (Sum.inl j) = if i = j then -(1 / kcat i) else 0 := by
  simp [enzymeMatrix, Matrix.diagonal_apply]

/-- Lower-right block of `enzymeMatrix S kcat` is the Kronecker delta on `n`. -/
@[simp, grind =]
lemma enzymeMatrix_inr_inr {m n : Type*} [DecidableEq n] (S : Matrix m n ℝ) (kcat : n → ℝ)
    (i j : n) : enzymeMatrix S kcat (Sum.inr i) (Sum.inr j) = if i = j then 1 else 0 := by
  simp [enzymeMatrix, Matrix.one_apply]

/-- Feasibility of a flux-enzyme pair `(v, e)` in the enzyme-constrained FBA model (`ENZ`). -/
def IsEnzymeFBAFeasible {m n : Type*} [Fintype n] [DecidableEq n] (S : Matrix m n ℝ)
    (l u kcat E v e : n → ℝ) : Prop :=
  enzymeMatrix S kcat *ᵥ Sum.elim v e = 0 ∧ l ≤ v ∧ v ≤ u ∧ 0 ≤ e ∧ e ≤ E

/-- Definitional equality for `IsEnzymeFBAFeasible`. -/
lemma isEnzymeFBAFeasible_def {m n : Type*} [Fintype n] [DecidableEq n] (S : Matrix m n ℝ)
    (l u kcat E v e : n → ℝ) :
    IsEnzymeFBAFeasible S l u kcat E v e =
      (enzymeMatrix S kcat *ᵥ Sum.elim v e = 0 ∧ l ≤ v ∧ v ≤ u ∧ 0 ≤ e ∧ e ≤ E) := rfl

/-- Unfolding characterization of `IsEnzymeFBAFeasible`. -/
@[simp, grind =]
lemma isEnzymeFBAFeasible_iff {m n : Type*} [Fintype n] [DecidableEq n] {S : Matrix m n ℝ}
    {l u kcat E v e : n → ℝ} :
    IsEnzymeFBAFeasible S l u kcat E v e ↔
      enzymeMatrix S kcat *ᵥ Sum.elim v e = 0 ∧ l ≤ v ∧ v ≤ u ∧ 0 ≤ e ∧ e ≤ E := Iff.rfl

/-- Set of feasible flux-enzyme pairs `(v, e)` in `(n → ℝ) × (n → ℝ)` for the `ENZ` model. -/
def enzymeFBAFeasibleSet {m n : Type*} [Fintype n] [DecidableEq n] (S : Matrix m n ℝ)
    (l u kcat E : n → ℝ) : Set ((n → ℝ) × (n → ℝ)) :=
  {ve | IsEnzymeFBAFeasible S l u kcat E ve.1 ve.2}

/-- Definitional equality for `enzymeFBAFeasibleSet`. -/
lemma enzymeFBAFeasibleSet_def {m n : Type*} [Fintype n] [DecidableEq n] (S : Matrix m n ℝ)
    (l u kcat E : n → ℝ) :
    enzymeFBAFeasibleSet S l u kcat E = {ve | IsEnzymeFBAFeasible S l u kcat E ve.1 ve.2} := rfl

/-- Membership characterization of `enzymeFBAFeasibleSet`. -/
@[simp, grind =]
lemma mem_enzymeFBAFeasibleSet_iff {m n : Type*} [Fintype n] [DecidableEq n] {S : Matrix m n ℝ}
    {l u kcat E : n → ℝ} {ve : (n → ℝ) × (n → ℝ)} :
    ve ∈ enzymeFBAFeasibleSet S l u kcat E ↔ IsEnzymeFBAFeasible S l u kcat E ve.1 ve.2 := Iff.rfl

/-- Optimality of `(v, e)` for `ENZ` maximizing `c ⬝ᵥ w` over `enzymeFBAFeasibleSet`. -/
def IsEnzymeFBAOptimal {m n : Type*} [Fintype n] [DecidableEq n] (S : Matrix m n ℝ)
    (l u kcat E c v e : n → ℝ) : Prop :=
  IsEnzymeFBAFeasible S l u kcat E v e ∧
    IsMaxOn (fun ve : (n → ℝ) × (n → ℝ) ↦ c ⬝ᵥ ve.1) (enzymeFBAFeasibleSet S l u kcat E) (v, e)

/-- Definitional equality for `IsEnzymeFBAOptimal`. -/
lemma isEnzymeFBAOptimal_def {m n : Type*} [Fintype n] [DecidableEq n] (S : Matrix m n ℝ)
    (l u kcat E c v e : n → ℝ) :
    IsEnzymeFBAOptimal S l u kcat E c v e =
      (IsEnzymeFBAFeasible S l u kcat E v e ∧
        IsMaxOn (fun ve : (n → ℝ) × (n → ℝ) ↦ c ⬝ᵥ ve.1)
          (enzymeFBAFeasibleSet S l u kcat E) (v, e)) := rfl

/-- Pointwise optimality characterization of `IsEnzymeFBAOptimal`. -/
@[simp, grind =]
lemma isEnzymeFBAOptimal_iff {m n : Type*} [Fintype n] [DecidableEq n] {S : Matrix m n ℝ}
    {l u kcat E c v e : n → ℝ} :
    IsEnzymeFBAOptimal S l u kcat E c v e ↔
      IsEnzymeFBAFeasible S l u kcat E v e ∧
        ∀ w e', IsEnzymeFBAFeasible S l u kcat E w e' → c ⬝ᵥ w ≤ c ⬝ᵥ v := by
  rw [isEnzymeFBAOptimal_def, isMaxOn_iff]
  exact and_congr_right fun _ ↦ Prod.forall

/-- Under nonzero turnover numbers `kcat j ≠ 0`, `enzymeMatrix S kcat *ᵥ Sum.elim v e = 0` holds if
and only if `S *ᵥ v = 0` and reaction-wise enzyme mass balance `kcat j * e j = v j` hold. -/
theorem enzymeMatrix_mulVec_eq_zero_iff {m n : Type*} [Fintype n] [DecidableEq n]
    (S : Matrix m n ℝ) {kcat : n → ℝ} (hkcat : ∀ j : n, kcat j ≠ 0) (v e : n → ℝ) :
    enzymeMatrix S kcat *ᵥ Sum.elim v e = 0 ↔
      S *ᵥ v = 0 ∧ ∀ j : n, kcat j * e j = v j := by
  rw [enzymeMatrix_eq_genEnzymeMatrix, genEnzymeMatrix_mulVec_eq_zero_iff]
  refine and_congr_right fun _ ↦ ?_
  rw [funext_iff]
  refine forall_congr' fun j ↦ ?_
  simp only [Pi.add_apply, Pi.zero_apply, Matrix.mulVec_diagonal]
  have hnz : kcat j ≠ 0 := hkcat j
  constructor
  · intro hj
    have he : e j = (1 / kcat j) * v j := by linarith
    rw [he, ← mul_assoc, mul_one_div_cancel hnz, one_mul]
  · intro hj
    rw [← hj]
    calc
      -(1 / kcat j) * (kcat j * e j) + e j = -((1 / kcat j * kcat j) * e j) + e j := by ring
      _ = -(1 * e j) + e j := by rw [one_div_mul_cancel hnz]
      _ = 0 := by ring

/-- Every enzyme-feasible flux `v` lies in the classical FBA feasible set `fbaFeasibleSet S l u`. -/
lemma mem_fbaFeasibleSet_of_isEnzymeFBAFeasible {m n : Type*} [Fintype n] [DecidableEq n]
    {S : Matrix m n ℝ} {l u kcat E v e : n → ℝ} (h : IsEnzymeFBAFeasible S l u kcat E v e) :
    v ∈ fbaFeasibleSet S l u := by
  have h0 := h.1
  rw [enzymeMatrix_eq_genEnzymeMatrix, genEnzymeMatrix_mulVec_eq_zero_iff] at h0
  exact ⟨h0.1, h.2.1, h.2.2.1⟩

/-- Under positive turnover numbers `0 < kcat j`, `v` admits a feasible enzyme allocation `e` in
`ENZ` if and only if `v` is FBA-feasible with bounds
`max (l j) 0 ≤ v j ≤ min (u j) (kcat j * E j)`. -/
theorem exists_isEnzymeFBAFeasible_iff {m n : Type*} [Fintype n] [DecidableEq n]
    (S : Matrix m n ℝ) (l u : n → ℝ) {kcat : n → ℝ} (hkcat : ∀ j : n, 0 < kcat j)
    (E v : n → ℝ) :
    (∃ e : n → ℝ, IsEnzymeFBAFeasible S l u kcat E v e) ↔
      IsFBAFeasible S (fun j ↦ max (l j) 0) (fun j ↦ min (u j) (kcat j * E j)) v := by
  have hnz : ∀ j : n, kcat j ≠ 0 := fun j ↦ (hkcat j).ne'
  constructor
  · rintro ⟨e, hSe, hlv, hvu, he0, heE⟩
    rw [enzymeMatrix_mulVec_eq_zero_iff S hnz] at hSe
    refine ⟨hSe.1, fun j ↦ max_le (hlv j) ?_, fun j ↦ le_min (hvu j) ?_⟩
    · rw [← hSe.2 j]; exact mul_nonneg (hkcat j).le (he0 j)
    · rw [← hSe.2 j]; exact mul_le_mul_of_nonneg_left (heE j) (hkcat j).le
  · rintro ⟨hSv, hl_max, hu_min⟩
    refine ⟨fun j ↦ v j / kcat j, ?_, fun j ↦ (le_max_left _ _).trans (hl_max j),
      fun j ↦ (hu_min j).trans (min_le_left _ _),
      fun j ↦ div_nonneg ((le_max_right _ _).trans (hl_max j)) (hkcat j).le, fun j ↦ ?_⟩
    · rw [enzymeMatrix_mulVec_eq_zero_iff S hnz]
      exact ⟨hSv, fun j ↦ mul_div_cancel₀ (v j) (hnz j)⟩
    · rw [div_le_iff₀ (hkcat j), mul_comm]
      exact (hu_min j).trans (min_le_right _ _)

/-- Under positive turnover numbers `0 < kcat j`, `(v, e)` is optimal for `ENZ` if and only if
`(v, e)` is feasible for `ENZ` and `v` is FBA-optimal with tightened bounds
`[max(l_j, 0), min(u_j, kcat_j * E_j)]`. -/
theorem isEnzymeFBAOptimal_iff_isFBAOptimal {m n : Type*} [Fintype n] [DecidableEq n]
    (S : Matrix m n ℝ) (l u : n → ℝ) {kcat : n → ℝ} (hkcat : ∀ j : n, 0 < kcat j)
    (E c v e : n → ℝ) :
    IsEnzymeFBAOptimal S l u kcat E c v e ↔
      IsEnzymeFBAFeasible S l u kcat E v e ∧
        IsFBAOptimal S (fun j ↦ max (l j) 0) (fun j ↦ min (u j) (kcat j * E j)) c v := by
  rw [isEnzymeFBAOptimal_iff, isFBAOptimal_iff]
  refine and_congr_right fun hve ↦ ?_
  have hv_feas : v ∈ fbaFeasibleSet S (fun j ↦ max (l j) 0) (fun j ↦ min (u j) (kcat j * E j)) :=
    (exists_isEnzymeFBAFeasible_iff S l u hkcat E v).mp ⟨e, hve⟩
  constructor
  · refine fun hmax ↦ ⟨hv_feas, fun w hw ↦ ?_⟩
    obtain ⟨e', he'⟩ := (exists_isEnzymeFBAFeasible_iff S l u hkcat E w).mpr hw
    exact hmax w e' he'
  · exact fun ⟨_, hmax⟩ w e' hwe' ↦
      hmax w ((exists_isEnzymeFBAFeasible_iff S l u hkcat E w).mp ⟨e', hwe'⟩)

end Papers.arxiv_2502_00807
