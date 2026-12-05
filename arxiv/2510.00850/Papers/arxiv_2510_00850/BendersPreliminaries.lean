module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassaan Khalid, Bradley Sturt, "Assortment
   Optimization and the Sample Average Approximation", arXiv:2510.00850 (v1),
   https://arxiv.org/abs/2510.00850v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.LinearProgramming.UnrestrictedDual
public import Mathlib.Analysis.Convex.Hull
public import Papers.arxiv_2510_00850.Preliminaries

/-!
# Preliminaries: Bertsimas–Mišić MIP and Benders Primal–Dual Decomposition

This module formalizes Section 2.4 and Appendix A of Hassaan Khalid and Bradley Sturt,
*Assortment Optimization and the Sample Average Approximation* (`arXiv:2510.00850v1`), under
standard Lean axioms:

1. **Assortment polytope**: binary and relaxed assortment sets `BinaryAssortment` and
   `RelaxedAssortment`, convex-hull theorem `convexHull_binaryAssortment`, and assortment indicator
   bijection `assortmentIndicatorEquiv`.
2. **Bertsimas–Mišić MIP**: feasibility `IsMisicYFeasible` / `IsMisicFeasible` and objective
   `misicObjective`, equivalence of cumulative push-up and tail constraints, uniqueness of feasible
   `y` for binary assortments (`existsUnique_isMisicYFeasible_assortmentIndicator`), and exact
   equivalence with `rankingObjective`.
3. **Benders primal–dual decomposition**: inner primal LP `innerPrimalObj` / `innerValue` (with
   explicit prefix-capped primal witness `prefixCapY`), dual cut polyhedron `DualCut` /
   `DualCutFeasible` and objective `dualCutObj`, weak LP duality (`innerPrimalObj_le_dualCutObj`),
   unconditional strong LP duality (`inner_strong_duality`) proved directly via
   `LinearProgramming.exists_isUnrestrictedIneqPrimalOptimal_and_dualOptimal_of_feasible`,
   equivalence of `(prob:misic)` and `(prob:outer)`, equivalence of `(prob:outer)` and the
   semi-infinite master formulations, and the finite-cut Benders stopping criterion
   `isOuterOptimal_of_isFiniteCutOuterOptimal`.

## Main declarations

* `Papers.arxiv_2510_00850.BinaryAssortment`, `Papers.arxiv_2510_00850.RelaxedAssortment`,
  `Papers.arxiv_2510_00850.convexHull_binaryAssortment`,
  `Papers.arxiv_2510_00850.assortmentIndicator`,
  `Papers.arxiv_2510_00850.assortmentIndicatorEquiv`.
* `Papers.arxiv_2510_00850.IsMisicYFeasible`, `Papers.arxiv_2510_00850.IsMisicFeasible`,
  `Papers.arxiv_2510_00850.misicObjective`,
  `Papers.arxiv_2510_00850.pushup_iff_tail_le_one_sub_of_sum_eq_one`,
  `Papers.arxiv_2510_00850.existsUnique_isMisicYFeasible_assortmentIndicator`,
  `Papers.arxiv_2510_00850.misicObjective_eq_rankingObjective_of_isMisicFeasible`.
* `Papers.arxiv_2510_00850.innerPrimalObj`, `Papers.arxiv_2510_00850.innerValue`,
  `Papers.arxiv_2510_00850.DualCut`, `Papers.arxiv_2510_00850.DualCutFeasible`,
  `Papers.arxiv_2510_00850.dualCutObj`, `Papers.arxiv_2510_00850.innerPrimalObj_le_dualCutObj`,
  `Papers.arxiv_2510_00850.inner_strong_duality`,
  `Papers.arxiv_2510_00850.IsOuterFeasible`,
  `Papers.arxiv_2510_00850.IsSemiInfiniteOuterFeasible`,
  `Papers.arxiv_2510_00850.IsFiniteCutOuterFeasible`,
  `Papers.arxiv_2510_00850.isSemiInfiniteOuterFeasible_iff_isOuterFeasible`,
  `Papers.arxiv_2510_00850.misic_outer_equivalence`,
  `Papers.arxiv_2510_00850.isOuterOptimal_of_isFiniteCutOuterOptimal`.

## Source correspondence

* `\label{sec:review:mip}`, `\label{appendix:equivalence}`:
  `BinaryAssortment`, `RelaxedAssortment`, `convexHull_binaryAssortment`, `assortmentIndicator`,
  `assortmentIndicatorEquiv`, `IsMisicYFeasible`, `IsMisicFeasible`, `misicObjective`,
  `pushup_iff_tail_le_one_sub_of_sum_eq_one`, `existsUnique_isMisicYFeasible_assortmentIndicator`,
  `misicObjective_eq_rankingObjective_of_isMisicFeasible`.
* `\label{sec:benders}`,
  `\label{prob:outer_seminfinite:mip}`: `innerPrimalObj`, `innerValue`, `DualCut`,
  `DualCutFeasible`, `dualCutObj`, `innerPrimalObj_le_dualCutObj`, `inner_strong_duality`,
  `IsOuterFeasible`, `IsSemiInfiniteOuterFeasible`, `IsFiniteCutOuterFeasible`, `outerObjective`,
  `isSemiInfiniteOuterFeasible_iff_isOuterFeasible`, `misic_outer_equivalence`,
  `isOuterOptimal_of_isFiniteCutOuterOptimal`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_00850

open Finset
open scoped Matrix

/-- Set of binary assortment indicator vectors
$\mathcal{X} = \{x \in \{0, 1\}^{N+1} : x_{N+1} = 1\}$. -/
def BinaryAssortment (N : ℕ) : Set (Fin (N + 1) → ℝ) :=
  {x | (∀ i, x i = 0 ∨ x i = 1) ∧ x (Fin.last N) = 1}

lemma binaryAssortment_def (N : ℕ) :
    BinaryAssortment N = {x | (∀ i, x i = 0 ∨ x i = 1) ∧ x (Fin.last N) = 1} := rfl

@[simp, grind =]
lemma mem_binaryAssortment_iff {N : ℕ} {x : Fin (N + 1) → ℝ} :
    x ∈ BinaryAssortment N ↔ (∀ i, x i = 0 ∨ x i = 1) ∧ x (Fin.last N) = 1 := .rfl

/-- Set of relaxed assortment vectors
$\mathcal{X}^c = \{x \in [0, 1]^{N+1} : x_{N+1} = 1\}$. -/
def RelaxedAssortment (N : ℕ) : Set (Fin (N + 1) → ℝ) :=
  {x | (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ x (Fin.last N) = 1}

lemma relaxedAssortment_def (N : ℕ) :
    RelaxedAssortment N = {x | (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ x (Fin.last N) = 1} := rfl

@[simp, grind =]
lemma mem_relaxedAssortment_iff {N : ℕ} {x : Fin (N + 1) → ℝ} :
    x ∈ RelaxedAssortment N ↔ (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ x (Fin.last N) = 1 := .rfl

/-- Every binary assortment indicator vector lies in `RelaxedAssortment N`. -/
theorem binaryAssortment_subset_relaxedAssortment (N : ℕ) :
    BinaryAssortment N ⊆ RelaxedAssortment N := by
  rintro x ⟨hbin, hlast⟩
  refine ⟨fun i ↦ ?_, hlast⟩
  rcases hbin i with hi | hi <;> simp [hi]

/-- `RelaxedAssortment N` is convex over `ℝ`. -/
theorem convex_relaxedAssortment (N : ℕ) : Convex ℝ (RelaxedAssortment N) := by
  rintro x ⟨hx, hxlast⟩ y ⟨hy, hylast⟩ a b ha hb hab
  refine ⟨fun i ↦ ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ⟨by nlinarith [(hx i).1, (hy i).1], by nlinarith [(hx i).2, (hy i).2]⟩
  · simp [hxlast, hylast, hab]

/-- Indicator vector `assortmentIndicator S : Fin (N + 1) → ℝ` assigning `1` to `i ∈ S` and `0` to
`i ∉ S`. -/
def assortmentIndicator {N : ℕ} (S : Finset (Fin (N + 1))) : Fin (N + 1) → ℝ :=
  fun i ↦ if i ∈ S then 1 else 0

lemma assortmentIndicator_def {N : ℕ} (S : Finset (Fin (N + 1))) :
    assortmentIndicator S = fun i ↦ if i ∈ S then 1 else 0 := rfl

@[simp, grind =]
lemma assortmentIndicator_apply {N : ℕ} (S : Finset (Fin (N + 1))) (i : Fin (N + 1)) :
    assortmentIndicator S i = if i ∈ S then 1 else 0 := rfl

/-- `assortmentIndicator S` belongs to `BinaryAssortment N` if and only if `Fin.last N ∈ S`. -/
theorem assortmentIndicator_mem_binaryAssortment_iff {N : ℕ} {S : Finset (Fin (N + 1))} :
    assortmentIndicator S ∈ BinaryAssortment N ↔ Fin.last N ∈ S := by
  rw [mem_binaryAssortment_iff]
  refine ⟨fun ⟨_, hlast⟩ ↦ ?_, fun hS ↦ ⟨fun i ↦ ?_, by simp [hS]⟩⟩
  · by_contra hnot
    simp [hnot] at hlast
  · by_cases hi : i ∈ S <;> simp [hi]

/-- Exact equivalence between assortments `{S : Finset (Fin (N + 1)) // Fin.last N ∈ S}` and
`BinaryAssortment N` via `assortmentIndicator`. -/
noncomputable def assortmentIndicatorEquiv (N : ℕ) :
    {S : Finset (Fin (N + 1)) // Fin.last N ∈ S} ≃ BinaryAssortment N where
  toFun S := ⟨assortmentIndicator S.1, assortmentIndicator_mem_binaryAssortment_iff.mpr S.2⟩
  invFun x := ⟨by classical exact univ.filter fun i ↦ x.1 i = 1,
    by classical simp [x.2.2]⟩
  left_inv S := by
    ext i
    classical
    simp
  right_inv x := by
    ext i
    classical
    simp only [assortmentIndicator_apply, mem_filter, mem_univ, true_and]
    rcases x.2.1 i with h0 | h1
    · simp [h0]
    · simp [h1]

@[simp]
lemma assortmentIndicatorEquiv_apply_coe {N : ℕ}
    (S : {S : Finset (Fin (N + 1)) // Fin.last N ∈ S}) :
    (assortmentIndicatorEquiv N S : Fin (N + 1) → ℝ) = assortmentIndicator S.1 := rfl

private lemma mem_convexHull_binary_hypercube :
    ∀ (m : ℕ) (z : Fin m → ℝ), (∀ i, 0 ≤ z i ∧ z i ≤ 1) →
      z ∈ convexHull ℝ {v : Fin m → ℝ | ∀ i, v i = 0 ∨ v i = 1}
  | 0, z, _ => by
    refine subset_convexHull ℝ _ ?_
    intro i; exact i.elim0
  | m + 1, z, hz => by
    have htail : (fun i : Fin m ↦ z i.succ) ∈
        convexHull ℝ {v : Fin m → ℝ | ∀ i, v i = 0 ∨ v i = 1} :=
      mem_convexHull_binary_hypercube m _ fun i ↦ hz i.succ
    let f0 : (Fin m → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ) :=
      { toFun := fun u ↦ Fin.cons (0 : ℝ) u
        map_add' := fun u v ↦ by
          ext j; refine Fin.cases ?_ (fun i ↦ ?_) j <;> simp
        map_smul' := fun c u ↦ by
          ext j; refine Fin.cases ?_ (fun i ↦ ?_) j <;> simp }
    let g1 : (Fin m → ℝ) →ᵃ[ℝ] (Fin (m + 1) → ℝ) :=
      { toFun := fun u ↦ Fin.cons (1 : ℝ) u
        linear := f0
        map_vadd' := fun p v ↦ by
          ext j; refine Fin.cases ?_ (fun i ↦ ?_) j <;> simp [f0, vadd_eq_add] }
    have h0_mem : Fin.cons (0 : ℝ) (fun i : Fin m ↦ z i.succ) ∈
        convexHull ℝ {v : Fin (m + 1) → ℝ | ∀ i, v i = 0 ∨ v i = 1} := by
      have himg : f0 (fun i : Fin m ↦ z i.succ) ∈
          convexHull ℝ (f0 '' {v : Fin m → ℝ | ∀ i, v i = 0 ∨ v i = 1}) := by
        rw [← LinearMap.image_convexHull]
        exact ⟨_, htail, rfl⟩
      refine convexHull_mono (fun v hv ↦ ?_) himg
      rcases hv with ⟨u, hu, rfl⟩
      intro j; refine Fin.cases (Or.inl rfl) (fun i ↦ hu i) j
    have h1_mem : Fin.cons (1 : ℝ) (fun i : Fin m ↦ z i.succ) ∈
        convexHull ℝ {v : Fin (m + 1) → ℝ | ∀ i, v i = 0 ∨ v i = 1} := by
      have himg : g1 (fun i : Fin m ↦ z i.succ) ∈
          convexHull ℝ (g1 '' {v : Fin m → ℝ | ∀ i, v i = 0 ∨ v i = 1}) := by
        rw [← AffineMap.image_convexHull]
        exact ⟨_, htail, rfl⟩
      refine convexHull_mono (fun v hv ↦ ?_) himg
      rcases hv with ⟨u, hu, rfl⟩
      intro j; refine Fin.cases (Or.inr rfl) (fun i ↦ hu i) j
    have hz_comb : z = (1 - z 0) • Fin.cons (0 : ℝ) (fun i : Fin m ↦ z i.succ) +
        z 0 • Fin.cons (1 : ℝ) (fun i : Fin m ↦ z i.succ) := by
      ext j
      refine Fin.cases ?_ (fun i ↦ ?_) j
      · simp
      · simp only [Pi.add_apply, Pi.smul_apply, Fin.cons_succ, smul_eq_mul]
        ring
    rw [hz_comb]
    exact (convex_convexHull ℝ {v : Fin (m + 1) → ℝ | ∀ i, v i = 0 ∨ v i = 1})
      h0_mem h1_mem (by linarith [(hz 0).2]) (hz 0).1 (by ring)

/-- **Convex hull of binary assortments**:
`convexHull ℝ (BinaryAssortment N) = RelaxedAssortment N`. -/
theorem convexHull_binaryAssortment (N : ℕ) :
    convexHull ℝ (BinaryAssortment N) = RelaxedAssortment N := by
  refine Set.Subset.antisymm
    (convexHull_min (binaryAssortment_subset_relaxedAssortment N) (convex_relaxedAssortment N)) ?_
  intro x ⟨hx, hxlast⟩
  have hprefix : (fun i : Fin N ↦ x i.castSucc) ∈
      convexHull ℝ {v : Fin N → ℝ | ∀ i, v i = 0 ∨ v i = 1} :=
    mem_convexHull_binary_hypercube N _ fun i ↦ hx i.castSucc
  let liftLin : (Fin N → ℝ) →ₗ[ℝ] (Fin (N + 1) → ℝ) :=
    { toFun := fun u ↦ Fin.snoc u (0 : ℝ)
      map_add' := fun u v ↦ by
        ext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp
      map_smul' := fun c u ↦ by
        ext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp }
  let liftAff : (Fin N → ℝ) →ᵃ[ℝ] (Fin (N + 1) → ℝ) :=
    { toFun := fun u ↦ Fin.snoc u (1 : ℝ)
      linear := liftLin
      map_vadd' := fun p v ↦ by
        ext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp [liftLin, vadd_eq_add] }
  have himg : liftAff (fun i : Fin N ↦ x i.castSucc) ∈
      convexHull ℝ (liftAff '' {v : Fin N → ℝ | ∀ i, v i = 0 ∨ v i = 1}) := by
    rw [← AffineMap.image_convexHull]
    exact ⟨_, hprefix, rfl⟩
  have hsub : liftAff '' {v : Fin N → ℝ | ∀ i, v i = 0 ∨ v i = 1} ⊆ BinaryAssortment N := by
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨fun j ↦ Fin.lastCases (Or.inr (by simp [liftAff]))
      (fun i ↦ by simpa [liftAff] using hu i) j, by simp [liftAff]⟩
  have hx_eq : liftAff (fun i : Fin N ↦ x i.castSucc) = x := by
    ext j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp [liftAff, hxlast]
    · simp [liftAff]
  exact hx_eq ▸ convexHull_mono hsub himg

/-- Per-ranking MIP / inner primal LP feasibility `IsMisicYFeasible σk x yk` encoding constraints
`(prob:misic:atmostone)`–`(prob:misic:nonneg)` (and `(prob:inner)`). -/
def IsMisicYFeasible {N : ℕ} (σk : Equiv.Perm (Fin (N + 1))) (x yk : Fin (N + 1) → ℝ) : Prop :=
  (∑ ℓ : Fin (N + 1), yk ℓ = 1) ∧
    (∀ ℓ : Fin (N + 1), x (sortedProduct σk ℓ) ≤ ∑ ℓ' ∈ Iic ℓ, yk ℓ') ∧
    (∀ ℓ : Fin (N + 1), 0 ≤ yk ℓ ∧ yk ℓ ≤ x (sortedProduct σk ℓ))

lemma isMisicYFeasible_def {N : ℕ} (σk : Equiv.Perm (Fin (N + 1))) (x yk : Fin (N + 1) → ℝ) :
    IsMisicYFeasible σk x yk =
      ((∑ ℓ : Fin (N + 1), yk ℓ = 1) ∧
        (∀ ℓ : Fin (N + 1), x (sortedProduct σk ℓ) ≤ ∑ ℓ' ∈ Iic ℓ, yk ℓ') ∧
        (∀ ℓ : Fin (N + 1), 0 ≤ yk ℓ ∧ yk ℓ ≤ x (sortedProduct σk ℓ))) := rfl

@[simp, grind =]
lemma isMisicYFeasible_iff {N : ℕ} {σk : Equiv.Perm (Fin (N + 1))} {x yk : Fin (N + 1) → ℝ} :
    IsMisicYFeasible σk x yk ↔
      (∑ ℓ : Fin (N + 1), yk ℓ = 1) ∧
        (∀ ℓ : Fin (N + 1), x (sortedProduct σk ℓ) ≤ ∑ ℓ' ∈ Iic ℓ, yk ℓ') ∧
        (∀ ℓ : Fin (N + 1), 0 ≤ yk ℓ ∧ yk ℓ ≤ x (sortedProduct σk ℓ)) := .rfl

/-- Full Bertsimas–Mišić MIP feasibility `(prob:misic)` for `x ∈ BinaryAssortment N` and
`y : Fin K → Fin (N + 1) → ℝ`. -/
def IsMisicFeasible {N K : ℕ} (σ : Fin K → Equiv.Perm (Fin (N + 1)))
    (x : Fin (N + 1) → ℝ) (y : Fin K → Fin (N + 1) → ℝ) : Prop :=
  x ∈ BinaryAssortment N ∧ ∀ k : Fin K, IsMisicYFeasible (σ k) x (y k)

lemma isMisicFeasible_def {N K : ℕ} (σ : Fin K → Equiv.Perm (Fin (N + 1)))
    (x : Fin (N + 1) → ℝ) (y : Fin K → Fin (N + 1) → ℝ) :
    IsMisicFeasible σ x y =
      (x ∈ BinaryAssortment N ∧ ∀ k : Fin K, IsMisicYFeasible (σ k) x (y k)) := rfl

@[simp, grind =]
lemma isMisicFeasible_iff {N K : ℕ} {σ : Fin K → Equiv.Perm (Fin (N + 1))}
    {x : Fin (N + 1) → ℝ} {y : Fin K → Fin (N + 1) → ℝ} :
    IsMisicFeasible σ x y ↔
      x ∈ BinaryAssortment N ∧ ∀ k : Fin K, IsMisicYFeasible (σ k) x (y k) := .rfl

/-- Objective function of the Bertsimas–Mišić MIP `(prob:misic)`. -/
def misicObjective {N K : ℕ} (r : Fin (N + 1) → ℝ) (σ : Fin K → Equiv.Perm (Fin (N + 1)))
    (lam : Fin K → ℝ) (y : Fin K → Fin (N + 1) → ℝ) : ℝ :=
  ∑ k : Fin K, ∑ ℓ : Fin (N + 1), r (sortedProduct (σ k) ℓ) * y k ℓ * lam k

lemma misicObjective_def {N K : ℕ} (r : Fin (N + 1) → ℝ) (σ : Fin K → Equiv.Perm (Fin (N + 1)))
    (lam : Fin K → ℝ) (y : Fin K → Fin (N + 1) → ℝ) :
    misicObjective r σ lam y =
      ∑ k : Fin K, ∑ ℓ : Fin (N + 1), r (sortedProduct (σ k) ℓ) * y k ℓ * lam k := rfl

@[simp, grind =]
lemma misicObjective_apply {N K : ℕ} (r : Fin (N + 1) → ℝ)
    (σ : Fin K → Equiv.Perm (Fin (N + 1))) (lam : Fin K → ℝ) (y : Fin K → Fin (N + 1) → ℝ) :
    misicObjective r σ lam y =
      ∑ k : Fin K, ∑ ℓ : Fin (N + 1), r (sortedProduct (σ k) ℓ) * y k ℓ * lam k := rfl

/-- **Appendix A.1 equivalence of MIP push-up and tail constraints**: whenever
`∑ ℓ, yk ℓ = 1`, the cumulative push-up constraints
`∀ ℓ, x (sortedProduct σk ℓ) ≤ ∑ ℓ' ∈ Iic ℓ, yk ℓ'` hold if and only if the tail constraints
`∀ ℓ, ∑ ℓ' ∈ Ioi ℓ, yk ℓ' ≤ 1 - x (sortedProduct σk ℓ)` hold. -/
theorem pushup_iff_tail_le_one_sub_of_sum_eq_one {N : ℕ} (σk : Equiv.Perm (Fin (N + 1)))
    (x : Fin (N + 1) → ℝ) {yk : Fin (N + 1) → ℝ} (hsum : ∑ ℓ : Fin (N + 1), yk ℓ = 1) :
    (∀ ℓ : Fin (N + 1), x (sortedProduct σk ℓ) ≤ ∑ ℓ' ∈ Iic ℓ, yk ℓ') ↔
      (∀ ℓ : Fin (N + 1), ∑ ℓ' ∈ Ioi ℓ, yk ℓ' ≤ 1 - x (sortedProduct σk ℓ)) := by
  refine forall_congr' fun ℓ ↦ ?_
  have hsplit : ∑ ℓ' ∈ Iic ℓ, yk ℓ' + ∑ ℓ' ∈ Ioi ℓ, yk ℓ' = 1 := by
    rw [← sum_union (disjoint_left.mpr fun m hm₁ hm₂ ↦ not_lt_of_ge (mem_Iic.mp hm₁)
      (mem_Ioi.mp hm₂))]
    have hunion : Iic ℓ ∪ Ioi ℓ = univ := by ext m; simp [le_or_gt]
    rw [hunion, hsum]
  constructor <;> intro h <;> linarith

/-- **Uniqueness of `yk` for binary assortments**: for any assortment `S` (`Fin.last N ∈ S`),
there is a unique vector `yk : Fin (N + 1) → ℝ` satisfying
`IsMisicYFeasible σk (assortmentIndicator S) yk`, namely the unit basis vector at the
rank-minimizing sorted index `ℓ* = (S.image σk).min' ((⟨Fin.last N, hS⟩ : S.Nonempty).image σk)`. -/
theorem existsUnique_isMisicYFeasible_assortmentIndicator {N : ℕ}
    (σk : Equiv.Perm (Fin (N + 1))) {S : Finset (Fin (N + 1))} (hS : Fin.last N ∈ S) :
    ∃! yk : Fin (N + 1) → ℝ, IsMisicYFeasible σk (assortmentIndicator S) yk := by
  have hne : S.Nonempty := ⟨Fin.last N, hS⟩
  let ℓStar : Fin (N + 1) := (S.image σk).min' (hne.image σk)
  obtain ⟨hiStarS, hle, _⟩ := rankingAssortmentRev_eq_min (fun _ ↦ 0) σk hne
  change sortedProduct σk ℓStar ∈ S at hiStarS
  let yStar : Fin (N + 1) → ℝ := fun ℓ ↦ if ℓ = ℓStar then 1 else 0
  refine ⟨yStar, ?_, fun yk hyk ↦ ?_⟩
  · refine ⟨by simp [yStar], fun ℓ ↦ ?_, fun ℓ ↦ ?_⟩
    · by_cases hmem : sortedProduct σk ℓ ∈ S
      · have hℓStar_le : ℓStar ≤ ℓ := by simpa [ℓStar] using hle (sortedProduct σk ℓ) hmem
        simp [yStar, assortmentIndicator_apply, hmem, mem_Iic.mpr hℓStar_le]
      · have hnonneg : 0 ≤ ∑ ℓ' ∈ Iic ℓ, yStar ℓ' :=
          sum_nonneg fun ℓ' _ ↦ by simp only [yStar]; split_ifs <;> norm_num
        simpa [assortmentIndicator_apply, hmem] using hnonneg
    · by_cases hEq : ℓ = ℓStar
      · subst hEq; simp [yStar, assortmentIndicator_apply, hiStarS]
      · simp only [yStar, hEq, ↓reduceIte, le_refl, true_and]
        by_cases hmem : sortedProduct σk ℓ ∈ S <;> simp [assortmentIndicator_apply, hmem]
  · obtain ⟨hy_sum, hy_push, hy_bounds⟩ := hyk
    have hy_zero_lt : ∀ ℓ < ℓStar, yk ℓ = 0 := fun ℓ hlt ↦ by
      have hnotS : sortedProduct σk ℓ ∉ S := fun hmem ↦
        not_le_of_gt hlt (by simpa [ℓStar] using hle (sortedProduct σk ℓ) hmem)
      have hbd := (hy_bounds ℓ).2
      simp only [assortmentIndicator_apply, hnotS, ↓reduceIte] at hbd
      exact le_antisymm hbd (hy_bounds ℓ).1
    have hy_ℓStar_ge : 1 ≤ yk ℓStar := by
      have hpush := hy_push ℓStar
      simp only [assortmentIndicator_apply, hiStarS, ↓reduceIte] at hpush
      have hIic_sum : ∑ ℓ' ∈ Iic ℓStar, yk ℓ' = yk ℓStar := by
        rw [sum_eq_single ℓStar]
        · intro ℓ hℓ hne
          exact hy_zero_lt ℓ (lt_of_le_of_ne (mem_Iic.mp hℓ) hne)
        · simp
      linarith
    have hy_ℓStar_eq : yk ℓStar = 1 := by
      have hbd := (hy_bounds ℓStar).2
      simp only [assortmentIndicator_apply, hiStarS, ↓reduceIte] at hbd
      linarith
    have hy_zero_ne : ∀ ℓ ≠ ℓStar, yk ℓ = 0 := by
      have hrest : ∑ ℓ ∈ univ.erase ℓStar, yk ℓ = 0 := by
        have := add_sum_erase univ yk (mem_univ ℓStar)
        linarith
      have hzero_all := (sum_eq_zero_iff_of_nonneg fun ℓ _ ↦ (hy_bounds ℓ).1).mp hrest
      exact fun ℓ hne ↦ hzero_all ℓ (mem_erase.mpr ⟨hne, mem_univ ℓ⟩)
    ext ℓ
    by_cases hEq : ℓ = ℓStar
    · subst hEq; simp [yStar, hy_ℓStar_eq]
    · simp [yStar, hEq, hy_zero_ne ℓ hEq]

/-- For any assortment `S` (`Fin.last N ∈ S`) and any `yk` satisfying
`IsMisicYFeasible σk (assortmentIndicator S) yk`, the inner objective
`∑ ℓ, r (sortedProduct σk ℓ) * yk ℓ` equals `rankingAssortmentRev r σk S`. -/
theorem sum_sortedProduct_mul_eq_rankingAssortmentRev {N : ℕ} (r : Fin (N + 1) → ℝ)
    (σk : Equiv.Perm (Fin (N + 1))) {S : Finset (Fin (N + 1))} (hS : Fin.last N ∈ S)
    {yk : Fin (N + 1) → ℝ} (hyk : IsMisicYFeasible σk (assortmentIndicator S) yk) :
    ∑ ℓ : Fin (N + 1), r (sortedProduct σk ℓ) * yk ℓ = rankingAssortmentRev r σk S := by
  have hne : S.Nonempty := ⟨Fin.last N, hS⟩
  let ℓStar : Fin (N + 1) := (S.image σk).min' (hne.image σk)
  obtain ⟨hiStarS, hle, hrev⟩ := rankingAssortmentRev_eq_min r σk hne
  change sortedProduct σk ℓStar ∈ S at hiStarS
  let yStar : Fin (N + 1) → ℝ := fun ℓ ↦ if ℓ = ℓStar then 1 else 0
  have hyStar_feas : IsMisicYFeasible σk (assortmentIndicator S) yStar := by
    refine ⟨by simp [yStar], fun ℓ ↦ ?_, fun ℓ ↦ ?_⟩
    · by_cases hmem : sortedProduct σk ℓ ∈ S
      · have hIic : ℓStar ∈ Iic ℓ :=
          mem_Iic.mpr (by simpa [ℓStar] using hle (sortedProduct σk ℓ) hmem)
        simp [yStar, assortmentIndicator_apply, hmem, hIic]
      · have hnonneg : 0 ≤ ∑ ℓ' ∈ Iic ℓ, yStar ℓ' :=
          sum_nonneg fun ℓ' _ ↦ by simp only [yStar]; split_ifs <;> norm_num
        simpa [assortmentIndicator_apply, hmem] using hnonneg
    · by_cases hEq : ℓ = ℓStar
      · subst hEq; simp [yStar, assortmentIndicator_apply, hiStarS]
      · simp only [yStar, hEq, ↓reduceIte, le_refl, true_and]
        by_cases hmem : sortedProduct σk ℓ ∈ S <;> simp [assortmentIndicator_apply, hmem]
  obtain ⟨_, _, huniq⟩ := existsUnique_isMisicYFeasible_assortmentIndicator σk hS
  have hyEq : yk = yStar := (huniq yk hyk).trans (huniq yStar hyStar_feas).symm
  rw [hyEq, hrev]
  simp only [yStar, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]
  rfl

/-- **Exact equivalence of `(prob:misic)` and `(prob:ranking)`**: for any assortment `S`
(`Fin.last N ∈ S`) and any `y` with `IsMisicFeasible σ (assortmentIndicator S) y`,
`misicObjective r σ lam y = rankingObjective r σ lam S` (applicable to unconstrained or arbitrarily
constrained assortment families `𝒮`). -/
theorem misicObjective_eq_rankingObjective_of_isMisicFeasible {N K : ℕ}
    (r : Fin (N + 1) → ℝ) (σ : Fin K → Equiv.Perm (Fin (N + 1))) (lam : Fin K → ℝ)
    {S : Finset (Fin (N + 1))} (hS : Fin.last N ∈ S)
    {y : Fin K → Fin (N + 1) → ℝ} (hy : IsMisicFeasible σ (assortmentIndicator S) y) :
    misicObjective r σ lam y = rankingObjective r σ lam S := by
  rw [misicObjective_def, rankingObjective_def]
  refine sum_congr rfl fun k _ ↦ ?_
  have hk := sum_sortedProduct_mul_eq_rankingAssortmentRev r (σ k) hS (hy.2 k)
  calc ∑ ℓ : Fin (N + 1), r (sortedProduct (σ k) ℓ) * y k ℓ * lam k
    _ = (∑ ℓ : Fin (N + 1), r (sortedProduct (σ k) ℓ) * y k ℓ) * lam k := by rw [sum_mul]
    _ = lam k * rankingAssortmentRev r (σ k) S := by rw [hk, mul_comm]

/-- Conversely, every assortment `S` (`Fin.last N ∈ S`) admits a unique `y` satisfying
`IsMisicFeasible σ (assortmentIndicator S) y`, achieving `misicObjective r σ lam y =
rankingObjective r σ lam S`. -/
theorem exists_isMisicFeasible_assortmentIndicator {N K : ℕ}
    (r : Fin (N + 1) → ℝ) (σ : Fin K → Equiv.Perm (Fin (N + 1))) (lam : Fin K → ℝ)
    {S : Finset (Fin (N + 1))} (hS : Fin.last N ∈ S) :
    ∃ y : Fin K → Fin (N + 1) → ℝ,
      IsMisicFeasible σ (assortmentIndicator S) y ∧
      misicObjective r σ lam y = rankingObjective r σ lam S := by
  choose y hy using fun k : Fin K ↦
    (existsUnique_isMisicYFeasible_assortmentIndicator (σ k) hS).exists
  have hfeas : IsMisicFeasible σ (assortmentIndicator S) y :=
    ⟨assortmentIndicator_mem_binaryAssortment_iff.mpr hS, hy⟩
  exact ⟨y, hfeas, misicObjective_eq_rankingObjective_of_isMisicFeasible r σ lam hS hfeas⟩

/-- Prefix-capped primal solution $y_\ell = \min(1, \sum_{\ell' \le \ell} x_{i_{k,\ell'}}) -
\min(1, \sum_{\ell' < \ell} x_{i_{k,\ell'}})$ witnessing primal feasibility of `(prob:inner)` on all
of `RelaxedAssortment N`. -/
def prefixCapY {N : ℕ} (σk : Equiv.Perm (Fin (N + 1))) (x : Fin (N + 1) → ℝ)
    (ℓ : Fin (N + 1)) : ℝ :=
  min 1 (∑ ℓ' ∈ Iic ℓ, x (sortedProduct σk ℓ')) -
    min 1 (∑ ℓ' ∈ Iio ℓ, x (sortedProduct σk ℓ'))

/-- For every `x ∈ RelaxedAssortment N`, `prefixCapY σk x` satisfies `IsMisicYFeasible σk x`. -/
theorem isMisicYFeasible_prefixCapY {N : ℕ} (σk : Equiv.Perm (Fin (N + 1)))
    {x : Fin (N + 1) → ℝ} (hx : x ∈ RelaxedAssortment N) :
    IsMisicYFeasible σk x (prefixCapY σk x) := by
  have hcum : ∀ (v : ℕ) (hv : v < N + 1),
      ∑ m ∈ Iic (⟨v, hv⟩ : Fin (N + 1)), prefixCapY σk x m =
        min 1 (∑ m ∈ Iic (⟨v, hv⟩ : Fin (N + 1)), x (sortedProduct σk m)) := by
    intro v
    induction v with
    | zero =>
      intro hv
      have hIic0 : Iic (⟨0, hv⟩ : Fin (N + 1)) = {⟨0, hv⟩} := by
        ext m; simp only [mem_Iic, mem_singleton, Fin.le_def, Fin.ext_iff]; omega
      have hIio0 : Iio (⟨0, hv⟩ : Fin (N + 1)) = ∅ := by
        ext m; simp only [mem_Iio, notMem_empty, iff_false, not_lt, Fin.le_def]; omega
      rw [hIic0, sum_singleton]
      simp only [prefixCapY, hIic0, hIio0, sum_empty, min_eq_right zero_le_one, sub_zero]
    | succ v ih =>
      intro hv
      let cur : Fin (N + 1) := ⟨v + 1, hv⟩
      let prev : Fin (N + 1) := ⟨v, Nat.lt_of_succ_lt hv⟩
      have hpart : Iic cur = insert cur (Iic prev) := by
        ext m; simp only [mem_Iic, mem_insert, Fin.le_def, Fin.ext_iff, cur, prev]; omega
      have hnotmem : cur ∉ Iic prev := by simp only [mem_Iic, Fin.le_def, cur, prev]; omega
      have hIio : Iio cur = Iic prev := by
        ext m; simp only [mem_Iio, mem_Iic, Fin.lt_def, Fin.le_def, cur, prev]; omega
      change ∑ m ∈ Iic cur, prefixCapY σk x m = min 1 (∑ m ∈ Iic cur, x (sortedProduct σk m))
      rw [hpart, sum_insert hnotmem, ih (Nat.lt_of_succ_lt hv)]
      simp only [prefixCapY, hIio, ← hpart]
      ring
  refine ⟨?_, fun ℓ ↦ ?_, fun ℓ ↦ ⟨?_, ?_⟩⟩
  · have huniv : (univ : Finset (Fin (N + 1))) = Iic (Fin.last N) := by
      ext m; simp [Fin.le_last]
    rw [huniv]
    have hlast : (Fin.last N : Fin (N + 1)) = ⟨N, Nat.lt_succ_self N⟩ := rfl
    rw [hlast, hcum N (Nat.lt_succ_self N)]
    have hge1 : 1 ≤ ∑ m ∈ Iic (⟨N, Nat.lt_succ_self N⟩ : Fin (N + 1)),
        x (sortedProduct σk m) := by
      rw [← hlast, ← huniv]
      calc (1 : ℝ) = x (sortedProduct σk (σk (Fin.last N))) := by simp [hx.2]
        _ ≤ ∑ m : Fin (N + 1), x (sortedProduct σk m) :=
          single_le_sum (fun m _ ↦ (hx.1 _).1) (mem_univ _)
    exact min_eq_left hge1
  · rw [show ℓ = ⟨ℓ.val, ℓ.isLt⟩ from Fin.eta ℓ ℓ.isLt, hcum ℓ.val ℓ.isLt]
    exact le_min (hx.1 (sortedProduct σk ℓ)).2
      (single_le_sum (fun m _ ↦ (hx.1 _).1) (mem_Iic.mpr le_rfl))
  · simp only [prefixCapY, sub_nonneg]
    exact min_le_min_left 1 (sum_le_sum_of_subset_of_nonneg
      (fun m hm ↦ mem_Iic.mpr (mem_Iio.mp hm).le) fun m _ _ ↦ (hx.1 _).1)
  · simp only [prefixCapY]
    have hsplit : ∑ m ∈ Iic ℓ, x (sortedProduct σk m) =
        ∑ m ∈ Iio ℓ, x (sortedProduct σk m) + x (sortedProduct σk ℓ) := by
      have hins : Iic ℓ = insert ℓ (Iio ℓ) := by ext m; simp [le_iff_eq_or_lt]
      rw [hins, sum_insert (by simp), add_comm]
    have hx_nonneg : 0 ≤ x (sortedProduct σk ℓ) := (hx.1 _).1
    rcases le_total 1 (∑ m ∈ Iio ℓ, x (sortedProduct σk m)) with h1 | h1
    · have h2 : 1 ≤ ∑ m ∈ Iic ℓ, x (sortedProduct σk m) := by linarith
      rw [min_eq_left h1, min_eq_left h2, sub_self]
      exact hx_nonneg
    · rw [min_eq_right h1]
      have hle : min 1 (∑ m ∈ Iic ℓ, x (sortedProduct σk m)) ≤
          ∑ m ∈ Iic ℓ, x (sortedProduct σk m) := min_le_right _ _
      linarith

/-- The inner primal feasible set `{y | IsMisicYFeasible σk x y}` is nonempty for every
`x ∈ RelaxedAssortment N`. -/
theorem innerPrimalFeasible_nonempty {N : ℕ} (σk : Equiv.Perm (Fin (N + 1)))
    {x : Fin (N + 1) → ℝ} (hx : x ∈ RelaxedAssortment N) :
    {y : Fin (N + 1) → ℝ | IsMisicYFeasible σk x y}.Nonempty :=
  ⟨prefixCapY σk x, isMisicYFeasible_prefixCapY σk hx⟩

/-- Objective function of the inner primal LP `(prob:inner)`:
$\sum_{\ell=1}^{N+1} r_{i_{k,\ell}} y_\ell$. -/
def innerPrimalObj {N : ℕ} (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1)))
    (y : Fin (N + 1) → ℝ) : ℝ :=
  ∑ ℓ : Fin (N + 1), r (sortedProduct σk ℓ) * y ℓ

lemma innerPrimalObj_def {N : ℕ} (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1)))
    (y : Fin (N + 1) → ℝ) :
    innerPrimalObj r σk y = ∑ ℓ : Fin (N + 1), r (sortedProduct σk ℓ) * y ℓ := rfl

@[simp, grind =]
lemma innerPrimalObj_apply {N : ℕ} (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1)))
    (y : Fin (N + 1) → ℝ) :
    innerPrimalObj r σk y = ∑ ℓ : Fin (N + 1), r (sortedProduct σk ℓ) * y ℓ := rfl

/-- Optimal value $\rho_k(x)$ of the inner primal LP `(prob:inner)`. -/
noncomputable def innerValue {N : ℕ} (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1)))
    (x : Fin (N + 1) → ℝ) : ℝ :=
  sSup (innerPrimalObj r σk '' {y | IsMisicYFeasible σk x y})

lemma innerValue_def {N : ℕ} (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1)))
    (x : Fin (N + 1) → ℝ) :
    innerValue r σk x = sSup (innerPrimalObj r σk '' {y | IsMisicYFeasible σk x y}) := rfl

/-- Dual variables $(\alpha, \beta, \gamma) \in \mathbb{R}^{N+1} \times \mathbb{R}^{N+1} \times
\mathbb{R}$ for the inner dual LP `(prob:dual)`. -/
@[ext]
structure DualCut (N : ℕ) where
  /-- Upper-bound dual multipliers $\alpha \in \mathbb{R}^{N+1}$ on $y_\ell \le x_{i_{k,\ell}}$. -/
  alpha : Fin (N + 1) → ℝ
  /-- Push-up dual multipliers $\beta \in \mathbb{R}^{N+1}$ on
  $x_{i_{k,\ell}} \le \sum_{\ell' \le \ell} y_{\ell'}$. -/
  beta : Fin (N + 1) → ℝ
  /-- Equality dual multiplier $\gamma \in \mathbb{R}$ on $\sum_{\ell} y_\ell = 1$. -/
  gamma : ℝ

/-- Dual feasible polyhedron $\mathcal{D}_k$ of `(prob:dual)` (`2_preliminaries.tex:124-132`). -/
def DualCutFeasible {N : ℕ} (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1))) :
    Set (DualCut N) :=
  {c | (∀ ℓ : Fin (N + 1),
      r (sortedProduct σk ℓ) ≤ c.gamma + c.alpha ℓ - ∑ ℓ' ∈ Ici ℓ, c.beta ℓ') ∧
    (∀ ℓ : Fin (N + 1), 0 ≤ c.alpha ℓ ∧ 0 ≤ c.beta ℓ)}

lemma dualCutFeasible_def {N : ℕ} (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1))) :
    DualCutFeasible r σk =
      {c | (∀ ℓ : Fin (N + 1),
          r (sortedProduct σk ℓ) ≤ c.gamma + c.alpha ℓ - ∑ ℓ' ∈ Ici ℓ, c.beta ℓ') ∧
        (∀ ℓ : Fin (N + 1), 0 ≤ c.alpha ℓ ∧ 0 ≤ c.beta ℓ)} := rfl

@[simp, grind =]
lemma mem_dualCutFeasible_iff {N : ℕ} {r : Fin (N + 1) → ℝ} {σk : Equiv.Perm (Fin (N + 1))}
    {c : DualCut N} :
    c ∈ DualCutFeasible r σk ↔
      (∀ ℓ : Fin (N + 1),
        r (sortedProduct σk ℓ) ≤ c.gamma + c.alpha ℓ - ∑ ℓ' ∈ Ici ℓ, c.beta ℓ') ∧
      (∀ ℓ : Fin (N + 1), 0 ≤ c.alpha ℓ ∧ 0 ≤ c.beta ℓ) := .rfl

/-- Objective function of `(prob:dual)` evaluated at cut `c` and assortment vector `x`:
$\gamma + \sum_{\ell=1}^{N+1} (\alpha_\ell - \beta_\ell) x_{i_{k,\ell}}$. -/
def dualCutObj {N : ℕ} (σk : Equiv.Perm (Fin (N + 1))) (c : DualCut N)
    (x : Fin (N + 1) → ℝ) : ℝ :=
  c.gamma + ∑ ℓ : Fin (N + 1), (c.alpha ℓ - c.beta ℓ) * x (sortedProduct σk ℓ)

lemma dualCutObj_def {N : ℕ} (σk : Equiv.Perm (Fin (N + 1))) (c : DualCut N)
    (x : Fin (N + 1) → ℝ) :
    dualCutObj σk c x =
      c.gamma + ∑ ℓ : Fin (N + 1), (c.alpha ℓ - c.beta ℓ) * x (sortedProduct σk ℓ) := rfl

@[simp, grind =]
lemma dualCutObj_apply {N : ℕ} (σk : Equiv.Perm (Fin (N + 1))) (c : DualCut N)
    (x : Fin (N + 1) → ℝ) :
    dualCutObj σk c x =
      c.gamma + ∑ ℓ : Fin (N + 1), (c.alpha ℓ - c.beta ℓ) * x (sortedProduct σk ℓ) := rfl

/-- `DualCutFeasible r σk` is always nonempty (witnessed by $\alpha = 0$, $\beta = 0$, and
$\gamma = \max_i r_i$). -/
theorem dualCutFeasible_nonempty {N : ℕ} (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1))) :
    (DualCutFeasible r σk).Nonempty := by
  refine ⟨⟨0, 0, univ.sup' univ_nonempty r⟩, fun ℓ ↦ ?_, fun _ ↦ ⟨le_rfl, le_rfl⟩⟩
  simp only [Pi.zero_apply, sum_const_zero, add_zero, sub_zero]
  exact le_sup' r (mem_univ (sortedProduct σk ℓ))

/-- **Weak LP duality** between `(prob:inner)` and `(prob:dual)`: for any primal feasible `y`
satisfying `IsMisicYFeasible σk x y` and any dual feasible `c ∈ DualCutFeasible r σk`,
`innerPrimalObj r σk y ≤ dualCutObj σk c x`. -/
theorem innerPrimalObj_le_dualCutObj {N : ℕ} {r : Fin (N + 1) → ℝ}
    {σk : Equiv.Perm (Fin (N + 1))} {x y : Fin (N + 1) → ℝ} {c : DualCut N}
    (hy : IsMisicYFeasible σk x y) (hc : c ∈ DualCutFeasible r σk) :
    innerPrimalObj r σk y ≤ dualCutObj σk c x := by
  obtain ⟨hysum, hypush, hybd⟩ := hy
  obtain ⟨hcon, hnonneg⟩ := hc
  have h1 : ∑ ℓ : Fin (N + 1), r (sortedProduct σk ℓ) * y ℓ ≤
      ∑ ℓ : Fin (N + 1), (c.gamma + c.alpha ℓ - ∑ ℓ' ∈ Ici ℓ, c.beta ℓ') * y ℓ :=
    sum_le_sum fun ℓ _ ↦ mul_le_mul_of_nonneg_right (hcon ℓ) (hybd ℓ).1
  have hswap : ∑ ℓ : Fin (N + 1), (∑ ℓ' ∈ Ici ℓ, c.beta ℓ') * y ℓ =
      ∑ ℓ' : Fin (N + 1), c.beta ℓ' * (∑ ℓ ∈ Iic ℓ', y ℓ) := by
    calc ∑ ℓ : Fin (N + 1), (∑ ℓ' ∈ Ici ℓ, c.beta ℓ') * y ℓ
      _ = ∑ ℓ : Fin (N + 1), ∑ ℓ' ∈ univ, if ℓ ≤ ℓ' then c.beta ℓ' * y ℓ else 0 := by
          refine sum_congr rfl fun ℓ _ ↦ ?_
          rw [sum_mul, ← sum_filter]; congr 2; ext ℓ'; simp
      _ = ∑ ℓ' : Fin (N + 1), ∑ ℓ ∈ univ, if ℓ ≤ ℓ' then c.beta ℓ' * y ℓ else 0 := sum_comm
      _ = ∑ ℓ' : Fin (N + 1), c.beta ℓ' * (∑ ℓ ∈ Iic ℓ', y ℓ) := by
          refine sum_congr rfl fun ℓ' _ ↦ ?_
          rw [mul_sum, ← sum_filter]; congr 2; ext ℓ; simp
  have halpha : ∑ ℓ : Fin (N + 1), c.alpha ℓ * y ℓ ≤
      ∑ ℓ : Fin (N + 1), c.alpha ℓ * x (sortedProduct σk ℓ) :=
    sum_le_sum fun ℓ _ ↦ mul_le_mul_of_nonneg_left (hybd ℓ).2 (hnonneg ℓ).1
  have hbeta : ∑ ℓ' : Fin (N + 1), c.beta ℓ' * x (sortedProduct σk ℓ') ≤
      ∑ ℓ' : Fin (N + 1), c.beta ℓ' * (∑ ℓ ∈ Iic ℓ', y ℓ) :=
    sum_le_sum fun ℓ' _ ↦ mul_le_mul_of_nonneg_left (hypush ℓ') (hnonneg ℓ').2
  have hdecomp : ∑ ℓ : Fin (N + 1), (c.gamma + c.alpha ℓ - ∑ ℓ' ∈ Ici ℓ, c.beta ℓ') * y ℓ =
      c.gamma * (∑ ℓ : Fin (N + 1), y ℓ) + ∑ ℓ : Fin (N + 1), c.alpha ℓ * y ℓ -
        ∑ ℓ : Fin (N + 1), (∑ ℓ' ∈ Ici ℓ, c.beta ℓ') * y ℓ := by
    simp only [sub_mul, add_mul, sum_sub_distrib, sum_add_distrib, ← mul_sum]
  have hdual_eq : dualCutObj σk c x =
      c.gamma + ∑ ℓ : Fin (N + 1), c.alpha ℓ * x (sortedProduct σk ℓ) -
        ∑ ℓ : Fin (N + 1), c.beta ℓ * x (sortedProduct σk ℓ) := by
    rw [dualCutObj_def]; simp only [sub_mul, sum_sub_distrib]; ring
  rw [innerPrimalObj_def, hdual_eq]
  rw [hdecomp, hysum, mul_one, hswap] at h1
  linarith

/-- For every `x ∈ RelaxedAssortment N`, the inner primal objective image is bounded above. -/
theorem bddAbove_innerPrimalObj {N : ℕ} (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1)))
    (x : Fin (N + 1) → ℝ) :
    BddAbove (innerPrimalObj r σk '' {y | IsMisicYFeasible σk x y}) := by
  obtain ⟨c, hc⟩ := dualCutFeasible_nonempty r σk
  refine ⟨dualCutObj σk c x, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact innerPrimalObj_le_dualCutObj hy hc

/-- For every `x ∈ RelaxedAssortment N`, the inner dual objective image is bounded below. -/
theorem bddBelow_dualCutObj {N : ℕ} (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1)))
    {x : Fin (N + 1) → ℝ} (hx : x ∈ RelaxedAssortment N) :
    BddBelow ((fun c ↦ dualCutObj σk c x) '' DualCutFeasible r σk) := by
  obtain ⟨y, hy⟩ := innerPrimalFeasible_nonempty σk hx
  refine ⟨innerPrimalObj r σk y, ?_⟩
  rintro _ ⟨c, hc, rfl⟩
  exact innerPrimalObj_le_dualCutObj hy hc

/-- **Unconditional Strong LP Duality** between `(prob:inner)` and `(prob:dual)` over `ℝ`: for
every `x ∈ RelaxedAssortment N`, there exist primal-feasible `yStar` (`IsMisicYFeasible σk x yStar`)
and dual-feasible `cStar ∈ DualCutFeasible r σk` simultaneously attaining the common optimal value:
`innerPrimalObj r σk yStar = dualCutObj σk cStar x = innerValue r σk x =
sInf ((fun c ↦ dualCutObj σk c x) '' DualCutFeasible r σk)`. -/
theorem inner_strong_duality {N : ℕ} (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1)))
    {x : Fin (N + 1) → ℝ} (hx : x ∈ RelaxedAssortment N) :
    ∃ (yStar : Fin (N + 1) → ℝ) (cStar : DualCut N),
      IsMisicYFeasible σk x yStar ∧
      cStar ∈ DualCutFeasible r σk ∧
      innerPrimalObj r σk yStar = dualCutObj σk cStar x ∧
      innerValue r σk x = innerPrimalObj r σk yStar ∧
      sInf ((fun c ↦ dualCutObj σk c x) '' DualCutFeasible r σk) = dualCutObj σk cStar x := by
  classical
  let Var := (Fin (N + 1) ⊕ Fin (N + 1)) ⊕ Unit
  let Row := Fin (N + 1) ⊕ (Fin (N + 1) ⊕ Fin (N + 1))
  let A : Matrix Row Var ℝ := Matrix.of fun row col ↦
    match row, col with
    | .inl ℓ, .inl (.inl m) => if m = ℓ then 1 else 0
    | .inl ℓ, .inl (.inr m) => if ℓ ≤ m then -1 else 0
    | .inl _, .inr () => 1
    | .inr (.inl ℓ), .inl (.inl m) => if m = ℓ then 1 else 0
    | .inr (.inl _), _ => 0
    | .inr (.inr ℓ), .inl (.inr m) => if m = ℓ then 1 else 0
    | .inr (.inr _), _ => 0
  let b : Row → ℝ := fun row ↦
    match row with
    | .inl ℓ => r (sortedProduct σk ℓ)
    | .inr _ => 0
  let cost : Var → ℝ := fun col ↦
    match col with
    | .inl (.inl ℓ) => x (sortedProduct σk ℓ)
    | .inl (.inr ℓ) => -x (sortedProduct σk ℓ)
    | .inr () => 1
  let toVar : DualCut N → (Var → ℝ) := fun c col ↦
    match col with
    | .inl (.inl ℓ) => c.alpha ℓ
    | .inl (.inr ℓ) => c.beta ℓ
    | .inr () => c.gamma
  let ofVar : (Var → ℝ) → DualCut N := fun z ↦
    ⟨fun ℓ ↦ z (.inl (.inl ℓ)), fun ℓ ↦ z (.inl (.inr ℓ)), z (.inr ())⟩
  have hAz_inl : ∀ (z : Var → ℝ) (ℓ : Fin (N + 1)),
      (A *ᵥ z) (.inl ℓ) =
        z (.inr ()) + z (.inl (.inl ℓ)) - ∑ ℓ' ∈ Ici ℓ, z (.inl (.inr ℓ')) := by
    intro z ℓ
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [A, Matrix.of_apply, Fintype.sum_unique, one_mul, ite_mul, zero_mul,
      sum_ite_eq', mem_univ, ↓reduceIte]
    have hIci : (∑ m : Fin (N + 1), if ℓ ≤ m then -1 * z (.inl (.inr m)) else 0) =
        -∑ m ∈ Ici ℓ, z (.inl (.inr m)) := by
      rw [← sum_filter, ← neg_one_mul, ← mul_sum]
      simp only [neg_one_mul, neg_inj]
      congr 1; ext m; simp
    rw [hIci]; ring
  have hAz_inr_inl : ∀ (z : Var → ℝ) (ℓ : Fin (N + 1)),
      (A *ᵥ z) (.inr (.inl ℓ)) = z (.inl (.inl ℓ)) := fun z ℓ ↦ by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp [A]
  have hAz_inr_inr : ∀ (z : Var → ℝ) (ℓ : Fin (N + 1)),
      (A *ᵥ z) (.inr (.inr ℓ)) = z (.inl (.inr ℓ)) := fun z ℓ ↦ by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp [A]
  have hfeas_iff : ∀ z : Var → ℝ,
      LinearProgramming.IsUnrestrictedIneqPrimalFeasible A b z ↔
        ofVar z ∈ DualCutFeasible r σk := fun z ↦ by
    rw [LinearProgramming.isUnrestrictedIneqPrimalFeasible_iff, mem_dualCutFeasible_iff]
    refine ⟨fun hz ↦ ⟨fun ℓ ↦ ?_, fun ℓ ↦ ⟨?_, ?_⟩⟩, fun ⟨h1, h2⟩ row ↦ ?_⟩
    · have h := hz (.inl ℓ); rwa [hAz_inl] at h
    · have h := hz (.inr (.inl ℓ)); rwa [hAz_inr_inl] at h
    · have h := hz (.inr (.inr ℓ)); rwa [hAz_inr_inr] at h
    · rcases row with ℓ | (ℓ | ℓ)
      · rw [hAz_inl]; exact h1 ℓ
      · rw [hAz_inr_inl]; exact (h2 ℓ).1
      · rw [hAz_inr_inr]; exact (h2 ℓ).2
  have hcost_eq : ∀ z : Var → ℝ, cost ⬝ᵥ z = dualCutObj σk (ofVar z) x := fun z ↦ by
    rw [dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [cost, dualCutObj_def, ofVar, Fintype.sum_unique, one_mul, neg_mul, sub_mul,
      sum_sub_distrib, sum_neg_distrib]
    have h1 : ∑ ℓ : Fin (N + 1), x (sortedProduct σk ℓ) * z (.inl (.inl ℓ)) =
        ∑ ℓ : Fin (N + 1), z (.inl (.inl ℓ)) * x (sortedProduct σk ℓ) :=
      sum_congr rfl fun _ _ ↦ mul_comm _ _
    have h2 : ∑ ℓ : Fin (N + 1), x (sortedProduct σk ℓ) * z (.inl (.inr ℓ)) =
        ∑ ℓ : Fin (N + 1), z (.inl (.inr ℓ)) * x (sortedProduct σk ℓ) :=
      sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [h1, h2]; ring
  have hdual_iff : ∀ w : Row → ℝ,
      LinearProgramming.IsUnrestrictedIneqDualFeasible A cost w ↔
        IsMisicYFeasible σk x (fun ℓ ↦ w (.inl ℓ)) ∧
        (∀ ℓ, w (.inr (.inl ℓ)) = x (sortedProduct σk ℓ) - w (.inl ℓ)) ∧
        (∀ ℓ, w (.inr (.inr ℓ)) = (∑ ℓ' ∈ Iic ℓ, w (.inl ℓ')) - x (sortedProduct σk ℓ)) := by
    intro w
    rw [LinearProgramming.isUnrestrictedIneqDualFeasible_iff, isMisicYFeasible_iff]
    have hAT_inl_inl : ∀ ℓ : Fin (N + 1),
        (Aᵀ *ᵥ w) (.inl (.inl ℓ)) = w (.inl ℓ) + w (.inr (.inl ℓ)) := fun ℓ ↦ by
      rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp [A]
    have hAT_inl_inr : ∀ ℓ : Fin (N + 1),
        (Aᵀ *ᵥ w) (.inl (.inr ℓ)) = -(∑ m ∈ Iic ℓ, w (.inl m)) + w (.inr (.inr ℓ)) := by
      intro ℓ
      rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [A, Matrix.transpose_apply, Matrix.of_apply, ite_mul, neg_mul, one_mul, zero_mul,
        sum_ite_eq, mem_univ, ↓reduceIte, sum_const_zero, zero_add]
      have hIic : (∑ m : Fin (N + 1), if m ≤ ℓ then -w (.inl m) else 0) =
          -∑ m ∈ Iic ℓ, w (.inl m) := by
        rw [← sum_filter, sum_neg_distrib]; congr 2; ext m; simp
      rw [hIic]
    have hAT_inr : (Aᵀ *ᵥ w) (.inr ()) = ∑ ℓ : Fin (N + 1), w (.inl ℓ) := by
      rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp [A]
    refine ⟨fun ⟨hAT, hw0⟩ ↦ ?_, fun ⟨⟨hsum, hpush, hbd⟩, hw_a, hw_b⟩ ↦ ⟨?_, ?_⟩⟩
    · have hsum : ∑ ℓ : Fin (N + 1), w (.inl ℓ) = 1 := by
        have h := congrFun hAT (.inr ()); rwa [hAT_inr] at h
      have hw_a : ∀ ℓ, w (.inr (.inl ℓ)) = x (sortedProduct σk ℓ) - w (.inl ℓ) := fun ℓ ↦ by
        have h := congrFun hAT (.inl (.inl ℓ)); rw [hAT_inl_inl] at h; simp only [cost] at h
        linarith
      have hw_b : ∀ ℓ, w (.inr (.inr ℓ)) =
          (∑ ℓ' ∈ Iic ℓ, w (.inl ℓ')) - x (sortedProduct σk ℓ) := fun ℓ ↦ by
        have h := congrFun hAT (.inl (.inr ℓ)); rw [hAT_inl_inr] at h; simp only [cost] at h
        linarith
      refine ⟨⟨hsum, fun ℓ ↦ ?_, fun ℓ ↦ ⟨hw0 (.inl ℓ), ?_⟩⟩, hw_a, hw_b⟩
      · have := hw0 (.inr (.inr ℓ)); linarith [hw_b ℓ]
      · have := hw0 (.inr (.inl ℓ)); linarith [hw_a ℓ]
    · ext col
      rcases col with (ℓ | ℓ) | ⟨⟩
      · rw [hAT_inl_inl, hw_a ℓ]; simp [cost]
      · rw [hAT_inl_inr, hw_b ℓ]; simp only [cost]; ring
      · rw [hAT_inr, hsum]
    · intro row
      rcases row with ℓ | (ℓ | ℓ)
      · exact (hbd ℓ).1
      · rw [hw_a ℓ]; linarith [(hbd ℓ).2]
      · rw [hw_b ℓ]; linarith [hpush ℓ]
  have hbdot : ∀ w : Row → ℝ, b ⬝ᵥ w = innerPrimalObj r σk (fun ℓ ↦ w (.inl ℓ)) := fun w ↦ by
    rw [dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp [b]
  obtain ⟨c₀, hc₀⟩ := dualCutFeasible_nonempty r σk
  have hP : ∃ z : Var → ℝ, LinearProgramming.IsUnrestrictedIneqPrimalFeasible A b z :=
    ⟨toVar c₀, (hfeas_iff (toVar c₀)).mpr hc₀⟩
  obtain ⟨y₀, hy₀⟩ := innerPrimalFeasible_nonempty σk hx
  let w₀ : Row → ℝ := fun row ↦
    match row with
    | .inl ℓ => y₀ ℓ
    | .inr (.inl ℓ) => x (sortedProduct σk ℓ) - y₀ ℓ
    | .inr (.inr ℓ) => (∑ ℓ' ∈ Iic ℓ, y₀ ℓ') - x (sortedProduct σk ℓ)
  have hD : ∃ w : Row → ℝ, LinearProgramming.IsUnrestrictedIneqDualFeasible A cost w :=
    ⟨w₀, (hdual_iff w₀).mpr ⟨hy₀, fun _ ↦ rfl, fun _ ↦ rfl⟩⟩
  obtain ⟨zStar, wStar, hzOpt, hwOpt, hEq⟩ :=
    LinearProgramming.exists_isUnrestrictedIneqPrimalOptimal_and_dualOptimal_of_feasible hP hD
  let yStar : Fin (N + 1) → ℝ := fun ℓ ↦ wStar (.inl ℓ)
  let cStar : DualCut N := ofVar zStar
  have hyStar : IsMisicYFeasible σk x yStar :=
    ((hdual_iff wStar).mp hwOpt.isUnrestrictedIneqDualFeasible).1
  have hcStar : cStar ∈ DualCutFeasible r σk :=
    (hfeas_iff zStar).mp hzOpt.isUnrestrictedIneqPrimalFeasible
  have hval_eq : innerPrimalObj r σk yStar = dualCutObj σk cStar x := by
    rw [← hbdot wStar, ← hcost_eq zStar, hEq]
  refine ⟨yStar, cStar, hyStar, hcStar, hval_eq, ?_, ?_⟩
  · refine IsGreatest.csSup_eq ⟨⟨yStar, hyStar, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact (innerPrimalObj_le_dualCutObj hy hcStar).trans_eq hval_eq.symm
  · refine IsLeast.csInf_eq ⟨⟨cStar, hcStar, rfl⟩, ?_⟩
    rintro _ ⟨c, hc, rfl⟩
    exact hval_eq.symm.trans_le (innerPrimalObj_le_dualCutObj hyStar hc)

/-- For every `x ∈ RelaxedAssortment N`, the inner primal optimal value `innerValue r σk x` equals
the dual optimal value `sInf ((fun c ↦ dualCutObj σk c x) '' DualCutFeasible r σk)`. -/
theorem innerValue_eq_sInf_dualCutObj {N : ℕ} (r : Fin (N + 1) → ℝ)
    (σk : Equiv.Perm (Fin (N + 1))) {x : Fin (N + 1) → ℝ} (hx : x ∈ RelaxedAssortment N) :
    innerValue r σk x = sInf ((fun c ↦ dualCutObj σk c x) '' DualCutFeasible r σk) := by
  obtain ⟨yStar, cStar, _, _, hEq, hsup, hinf⟩ := inner_strong_duality r σk hx
  rw [hsup, hinf, hEq]

/-- For every `x ∈ RelaxedAssortment N` and scalar `q : ℝ`, `q ≤ innerValue r σk x` holds if and
only if `q ≤ dualCutObj σk c x` for every `c ∈ DualCutFeasible r σk`. -/
theorem le_innerValue_iff_forall_dualCutFeasible {N : ℕ} (r : Fin (N + 1) → ℝ)
    (σk : Equiv.Perm (Fin (N + 1))) {x : Fin (N + 1) → ℝ} (hx : x ∈ RelaxedAssortment N)
    {q : ℝ} :
    q ≤ innerValue r σk x ↔ ∀ c ∈ DualCutFeasible r σk, q ≤ dualCutObj σk c x := by
  rw [innerValue_eq_sInf_dualCutObj r σk hx,
    le_csInf_iff (bddBelow_dualCutObj r σk hx) ((dualCutFeasible_nonempty r σk).image _)]
  simp only [Set.mem_image, forall_exists_index, and_imp]
  exact ⟨fun h c hc ↦ h (dualCutObj σk c x) c hc rfl, fun h _ c hc heq ↦ heq ▸ h c hc⟩

/-- Outer master objective $\sum_{k=1}^K \lambda_k q_k$ for `(prob:outer)` and its semi-infinite
and finite-cut Benders relaxations. -/
def outerObjective {K : ℕ} (lam q : Fin K → ℝ) : ℝ :=
  ∑ k : Fin K, lam k * q k

lemma outerObjective_def {K : ℕ} (lam q : Fin K → ℝ) :
    outerObjective lam q = ∑ k : Fin K, lam k * q k := rfl

@[simp, grind =]
lemma outerObjective_apply {K : ℕ} (lam q : Fin K → ℝ) :
    outerObjective lam q = ∑ k : Fin K, lam k * q k := rfl

/-- Feasibility for the outer Benders problem `(prob:outer)` over domain `X` (`BinaryAssortment N`
in Phase 2 or `RelaxedAssortment N` in Phase 1): `x ∈ X` and `∀ k, q k ≤ innerValue r (σ k) x`. -/
def IsOuterFeasible {N K : ℕ} (r : Fin (N + 1) → ℝ) (σ : Fin K → Equiv.Perm (Fin (N + 1)))
    (X : Set (Fin (N + 1) → ℝ)) (x : Fin (N + 1) → ℝ) (q : Fin K → ℝ) : Prop :=
  x ∈ X ∧ ∀ k : Fin K, q k ≤ innerValue r (σ k) x

lemma isOuterFeasible_def {N K : ℕ} (r : Fin (N + 1) → ℝ) (σ : Fin K → Equiv.Perm (Fin (N + 1)))
    (X : Set (Fin (N + 1) → ℝ)) (x : Fin (N + 1) → ℝ) (q : Fin K → ℝ) :
    IsOuterFeasible r σ X x q = (x ∈ X ∧ ∀ k : Fin K, q k ≤ innerValue r (σ k) x) := rfl

@[simp, grind =]
lemma isOuterFeasible_iff {N K : ℕ} {r : Fin (N + 1) → ℝ} {σ : Fin K → Equiv.Perm (Fin (N + 1))}
    {X : Set (Fin (N + 1) → ℝ)} {x : Fin (N + 1) → ℝ} {q : Fin K → ℝ} :
    IsOuterFeasible r σ X x q ↔ x ∈ X ∧ ∀ k : Fin K, q k ≤ innerValue r (σ k) x := .rfl

/-- Feasibility for the semi-infinite Benders master formulations `(prob:outer_seminfinite:lp)`
(`X = RelaxedAssortment N`) and `(prob:outer_seminfinite:mip)` (`X = BinaryAssortment N`). -/
def IsSemiInfiniteOuterFeasible {N K : ℕ} (r : Fin (N + 1) → ℝ)
    (σ : Fin K → Equiv.Perm (Fin (N + 1))) (X : Set (Fin (N + 1) → ℝ))
    (x : Fin (N + 1) → ℝ) (q : Fin K → ℝ) : Prop :=
  x ∈ X ∧ ∀ (k : Fin K), ∀ c ∈ DualCutFeasible r (σ k), q k ≤ dualCutObj (σ k) c x

lemma isSemiInfiniteOuterFeasible_def {N K : ℕ} (r : Fin (N + 1) → ℝ)
    (σ : Fin K → Equiv.Perm (Fin (N + 1))) (X : Set (Fin (N + 1) → ℝ))
    (x : Fin (N + 1) → ℝ) (q : Fin K → ℝ) :
    IsSemiInfiniteOuterFeasible r σ X x q =
      (x ∈ X ∧ ∀ (k : Fin K), ∀ c ∈ DualCutFeasible r (σ k), q k ≤ dualCutObj (σ k) c x) := rfl

@[simp, grind =]
lemma isSemiInfiniteOuterFeasible_iff {N K : ℕ} {r : Fin (N + 1) → ℝ}
    {σ : Fin K → Equiv.Perm (Fin (N + 1))} {X : Set (Fin (N + 1) → ℝ)}
    {x : Fin (N + 1) → ℝ} {q : Fin K → ℝ} :
    IsSemiInfiniteOuterFeasible r σ X x q ↔
      x ∈ X ∧ ∀ (k : Fin K), ∀ c ∈ DualCutFeasible r (σ k), q k ≤ dualCutObj (σ k) c x := .rfl

/-- Feasibility for the finite-cut master relaxation over cut subsets
`Dhat k : Finset (DualCut N)`. -/
def IsFiniteCutOuterFeasible {N K : ℕ} (σ : Fin K → Equiv.Perm (Fin (N + 1)))
    (X : Set (Fin (N + 1) → ℝ)) (Dhat : Fin K → Finset (DualCut N))
    (x : Fin (N + 1) → ℝ) (q : Fin K → ℝ) : Prop :=
  x ∈ X ∧ ∀ (k : Fin K), ∀ c ∈ Dhat k, q k ≤ dualCutObj (σ k) c x

lemma isFiniteCutOuterFeasible_def {N K : ℕ} (σ : Fin K → Equiv.Perm (Fin (N + 1)))
    (X : Set (Fin (N + 1) → ℝ)) (Dhat : Fin K → Finset (DualCut N))
    (x : Fin (N + 1) → ℝ) (q : Fin K → ℝ) :
    IsFiniteCutOuterFeasible σ X Dhat x q =
      (x ∈ X ∧ ∀ (k : Fin K), ∀ c ∈ Dhat k, q k ≤ dualCutObj (σ k) c x) := rfl

@[simp, grind =]
lemma isFiniteCutOuterFeasible_iff {N K : ℕ} {σ : Fin K → Equiv.Perm (Fin (N + 1))}
    {X : Set (Fin (N + 1) → ℝ)} {Dhat : Fin K → Finset (DualCut N)}
    {x : Fin (N + 1) → ℝ} {q : Fin K → ℝ} :
    IsFiniteCutOuterFeasible σ X Dhat x q ↔
      x ∈ X ∧ ∀ (k : Fin K), ∀ c ∈ Dhat k, q k ≤ dualCutObj (σ k) c x := .rfl

/-- **Exact equivalence of `(prob:outer)` and `(prob:outer_seminfinite:lp)` /
`(prob:outer_seminfinite:mip)`** (`A_section_2_details.tex:19-35`): for any domain
`X ⊆ RelaxedAssortment N` (in particular both `RelaxedAssortment N` and `BinaryAssortment N`),
`IsSemiInfiniteOuterFeasible r σ X x q ↔ IsOuterFeasible r σ X x q`. -/
theorem isSemiInfiniteOuterFeasible_iff_isOuterFeasible {N K : ℕ}
    (r : Fin (N + 1) → ℝ) (σ : Fin K → Equiv.Perm (Fin (N + 1)))
    {X : Set (Fin (N + 1) → ℝ)} (hX : X ⊆ RelaxedAssortment N)
    {x : Fin (N + 1) → ℝ} {q : Fin K → ℝ} :
    IsSemiInfiniteOuterFeasible r σ X x q ↔ IsOuterFeasible r σ X x q := by
  rw [isSemiInfiniteOuterFeasible_iff, isOuterFeasible_iff]
  refine and_congr_right fun hxX ↦ forall_congr' fun k ↦ ?_
  exact (le_innerValue_iff_forall_dualCutFeasible r (σ k) (hX hxX)).symm

/-- **Equivalence between `(prob:misic)` (or its LP relaxation) and `(prob:outer)`** under
nonnegative weights `lam`: every `(x, y)` with `x ∈ X` (`X ⊆ RelaxedAssortment N`) and
`∀ k, IsMisicYFeasible (σ k) x (y k)` induces an outer-feasible `(x, q)` with matching objective,
and every outer-feasible `(x, q)` is dominated by an outer-feasible `(x, q*)` induced by an
optimal inner primal tuple `y*` with `outerObjective lam q ≤ misicObjective r σ lam y*`. -/
theorem misic_outer_equivalence {N K : ℕ} (r : Fin (N + 1) → ℝ)
    (σ : Fin K → Equiv.Perm (Fin (N + 1))) {lam : Fin K → ℝ} (hlam : ∀ k, 0 ≤ lam k)
    {X : Set (Fin (N + 1) → ℝ)} (hX : X ⊆ RelaxedAssortment N) :
    (∀ (x : Fin (N + 1) → ℝ) (y : Fin K → Fin (N + 1) → ℝ),
      x ∈ X → (∀ k, IsMisicYFeasible (σ k) x (y k)) →
      IsOuterFeasible r σ X x (fun k ↦ innerPrimalObj r (σ k) (y k)) ∧
        outerObjective lam (fun k ↦ innerPrimalObj r (σ k) (y k)) = misicObjective r σ lam y) ∧
    (∀ (x : Fin (N + 1) → ℝ) (q : Fin K → ℝ),
      IsOuterFeasible r σ X x q →
      ∃ y : Fin K → Fin (N + 1) → ℝ,
        (∀ k, IsMisicYFeasible (σ k) x (y k)) ∧
        outerObjective lam q ≤ misicObjective r σ lam y) := by
  refine ⟨fun x y hxX hy ↦ ⟨⟨hxX, fun k ↦ ?_⟩, ?_⟩, fun x q ⟨hxX, hq⟩ ↦ ?_⟩
  · exact le_csSup (bddAbove_innerPrimalObj r (σ k) x) ⟨y k, hy k, rfl⟩
  · simp only [outerObjective_def, innerPrimalObj_def, misicObjective_def]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [mul_sum]
    exact sum_congr rfl fun ℓ _ ↦ by ring
  · choose yStar _ hyFeas _ _ hval _ using fun k : Fin K ↦ inner_strong_duality r (σ k) (hX hxX)
    refine ⟨yStar, hyFeas, ?_⟩
    rw [outerObjective_def, misicObjective_def]
    refine sum_le_sum fun k _ ↦ ?_
    have hqk : q k ≤ innerPrimalObj r (σ k) (yStar k) := (hq k).trans_eq (hval k)
    have hterm : ∑ ℓ : Fin (N + 1), r (sortedProduct (σ k) ℓ) * yStar k ℓ * lam k =
        lam k * innerPrimalObj r (σ k) (yStar k) := by
      rw [innerPrimalObj_def, mul_sum]
      exact sum_congr rfl fun ℓ _ ↦ by ring
    rw [hterm]
    exact mul_le_mul_of_nonneg_left hqk (hlam k)

/-- **Finite-cut Benders stopping criterion (`A_section_2_details.tex:26-35`)**: if `(xHat, qHat)`
maximizes `outerObjective lam` over the finite-cut master relaxation
`IsFiniteCutOuterFeasible σ X Dhat` where each `Dhat k` is a subset of `DualCutFeasible r (σ k)`
(`X ⊆ RelaxedAssortment N`), and `∀ k, qHat k ≤ innerValue r (σ k) xHat` (no violated Benders cuts
exist), then `(xHat, qHat)` is globally optimal for both `(prob:outer)` and the semi-infinite
master problem over `X`. -/
theorem isOuterOptimal_of_isFiniteCutOuterOptimal {N K : ℕ} (r : Fin (N + 1) → ℝ)
    (σ : Fin K → Equiv.Perm (Fin (N + 1))) (lam : Fin K → ℝ)
    {X : Set (Fin (N + 1) → ℝ)} (hX : X ⊆ RelaxedAssortment N)
    {Dhat : Fin K → Finset (DualCut N)}
    (hDhat : ∀ k, (Dhat k : Set (DualCut N)) ⊆ DualCutFeasible r (σ k))
    {xHat : Fin (N + 1) → ℝ} {qHat : Fin K → ℝ}
    (hhat_feas : IsFiniteCutOuterFeasible σ X Dhat xHat qHat)
    (hhat_opt : ∀ x' q', IsFiniteCutOuterFeasible σ X Dhat x' q' →
      outerObjective lam q' ≤ outerObjective lam qHat)
    (hstop : ∀ k : Fin K, qHat k ≤ innerValue r (σ k) xHat) :
    IsOuterFeasible r σ X xHat qHat ∧
      IsSemiInfiniteOuterFeasible r σ X xHat qHat ∧
      (∀ x' q', IsOuterFeasible r σ X x' q' → outerObjective lam q' ≤ outerObjective lam qHat) ∧
      (∀ x' q', IsSemiInfiniteOuterFeasible r σ X x' q' →
        outerObjective lam q' ≤ outerObjective lam qHat) := by
  have hout : IsOuterFeasible r σ X xHat qHat := ⟨hhat_feas.1, hstop⟩
  have hsemi : IsSemiInfiniteOuterFeasible r σ X xHat qHat :=
    (isSemiInfiniteOuterFeasible_iff_isOuterFeasible r σ hX).mpr hout
  have hsemi_opt : ∀ x' q', IsSemiInfiniteOuterFeasible r σ X x' q' →
      outerObjective lam q' ≤ outerObjective lam qHat := fun x' q' h' ↦
    hhat_opt x' q' ⟨h'.1, fun k c hc ↦ h'.2 k c (hDhat k hc)⟩
  refine ⟨hout, hsemi, fun x' q' h' ↦ ?_, hsemi_opt⟩
  exact hsemi_opt x' q' ((isSemiInfiniteOuterFeasible_iff_isOuterFeasible r σ hX).mpr h')

end Papers.arxiv_2510_00850
