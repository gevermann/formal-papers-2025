module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Evren M. Turan, Stefano Moret, André Bardow, "ORACLE: A rigorous metric and method to explore all
near-optimal designs for energy systems", arXiv:2509.26452 (2025-11-19),
https://arxiv.org/abs/2509.26452. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2509_26452.Defs
public import TauCeti.Analysis.Convex.Polyhedron.Basic

import Mathlib.Tactic.Linarith

/-!
# Near-Optimal Spaces and Implicit Convex-Hull Inner Approximations

Polyhedrality, convexity, closedness, compactness, budget monotonicity, exact $\varepsilon = 0$
optimality equivalence, and negative-cost boundary behavior for the LP feasible region, full
near-optimal space $\mathcal{X}_\varepsilon$, and projected near-optimal space
$\mathcal{Z}_\varepsilon$, together with convexity, compactness, and soundness of the implicit
convex-hull inner approximation $\mathcal{I}$.

## Main declarations

- **LP and near-optimal space geometry**:
  `Papers.«arxiv-2509.26452».LinearProgram.isConvexPolyhedron_feasibleSet`,
  `Papers.«arxiv-2509.26452».LinearProgram.convex_feasibleSet`,
  `Papers.«arxiv-2509.26452».LinearProgram.isClosed_feasibleSet`,
  `Papers.«arxiv-2509.26452».LinearProgram.isConvexPolyhedron_nearOptimalSet`,
  `Papers.«arxiv-2509.26452».LinearProgram.convex_nearOptimalSet`,
  `Papers.«arxiv-2509.26452».LinearProgram.isClosed_nearOptimalSet`,
  `Papers.«arxiv-2509.26452».LinearProgram.IsOptimal.optVal_eq`,
  `Papers.«arxiv-2509.26452».LinearProgram.IsOptimal.mem_nearOptimalSet`,
  `Papers.«arxiv-2509.26452».LinearProgram.IsOptimal.mulVec_mem_projectedNearOptimalSet`,
  `Papers.«arxiv-2509.26452».LinearProgram.nearOptimalSet_eq_empty_of_isOptimal_of_neg`,
  `Papers.«arxiv-2509.26452».LinearProgram.exists_optimal_notMem_nearOptimalSet_of_neg_optVal`,
  `Papers.«arxiv-2509.26452».LinearProgram.nearOptimalSet_mono`,
  `Papers.«arxiv-2509.26452».LinearProgram.projectedNearOptimalSet_mono`,
  `Papers.«arxiv-2509.26452».LinearProgram.mem_nearOptimalSet_zero_iff`,
  `Papers.«arxiv-2509.26452».LinearProgram.projectedNearOptimalSet_eq_image`,
  `Papers.«arxiv-2509.26452».LinearProgram.convex_projectedNearOptimalSet`,
  `Papers.«arxiv-2509.26452».LinearProgram.isCompact_projectedNearOptimalSet_of_isCompact`.
- **Implicit convex-hull inner approximation**:
  `Papers.«arxiv-2509.26452».pts_mem_innerApprox`,
  `Papers.«arxiv-2509.26452».innerApprox_eq_empty_of_zero`,
  `Papers.«arxiv-2509.26452».nonempty_innerApprox_iff`,
  `Papers.«arxiv-2509.26452».convex_innerApprox`,
  `Papers.«arxiv-2509.26452».innerApprox_subset_of_convex`,
  `Papers.«arxiv-2509.26452».innerApprox_eq_convexHull_range`,
  `Papers.«arxiv-2509.26452».isCompact_innerApprox`,
  `Papers.«arxiv-2509.26452».LinearProgram.innerApprox_subset_projectedNearOptimalSet`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2509.26452`, 2025-11-19):
- Section 2.1 (`\label{eq: system-model-LP}`, `\label{eq: define-full-nearopt-space}`,
  `\label{eq: set-noteation-Zeps}`): polyhedrality, convexity, closedness, optimal containment,
  budget monotonicity, `ε = 0` exact optimality, and projection properties.
- Section 2.3 & Section 3.2.1 (`\label{eq: define-IA}`): equivalence of `innerApprox` with
  `convexHull ℝ (Set.range pts)`, compactness, and soundness.

## Formalization notes

Note that the multiplicative near-optimality budget
$v^*(1 + \varepsilon)$ in `\eqref{eq: define-full-nearopt-space}` assumes $v^* \ge 0$;
`exists_optimal_notMem_nearOptimalSet_of_neg_optVal` records the empty near-optimal set when
$v^* < 0$ and $\varepsilon > 0$.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2509_26452

/-! ### 0. Private Continuity and Affine Functional Helpers -/

section Helpers

private def dotCLM {n : ℕ} (v : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  ∑ j : Fin n, v j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j

@[simp]
private lemma dotCLM_apply {n : ℕ} (v x : Fin n → ℝ) : dotCLM v x = v ⬝ᵥ x := by
  simp [dotCLM, dotProduct]

private def affineHalfspaceMap {n : ℕ} (v : Fin n → ℝ) (rhs : ℝ) : (Fin n → ℝ) →ᴬ[ℝ] ℝ :=
  (dotCLM v).toContinuousAffineMap - ContinuousAffineMap.const ℝ (Fin n → ℝ) rhs

@[simp]
private lemma affineHalfspaceMap_apply {n : ℕ} (v : Fin n → ℝ) (rhs : ℝ) (x : Fin n → ℝ) :
    affineHalfspaceMap v rhs x = v ⬝ᵥ x - rhs :=
  by simp [affineHalfspaceMap]

private lemma continuous_mulVec {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    Continuous (fun x : Fin n → ℝ ↦ M *ᵥ x) := by
  let L : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ) := ContinuousLinearMap.pi fun i ↦ dotCLM (M i)
  have hL : (fun x : Fin n → ℝ ↦ M *ᵥ x) = L := by
    ext x i
    simp [L, Matrix.mulVec]
  rw [hL]
  exact L.continuous

end Helpers

/-! ### 1. LP Feasible Set, Optimal Value, and Near-Optimal Spaces (Section 2.1) -/

namespace LinearProgram

section FeasibleAndNearOptimal

variable {n_x n_i n_e : ℕ} (P : LinearProgram n_x n_i n_e)

/-- The LP feasible set `{x | A x ≤ b ∧ F x = d}` is a convex polyhedron in the sense of
`TauCeti.IsConvexPolyhedron`. -/
theorem isConvexPolyhedron_feasibleSet : TauCeti.IsConvexPolyhedron P.feasibleSet := by
  let g : Fin n_i ⊕ (Fin n_e ⊕ Fin n_e) → ((Fin n_x → ℝ) →ᴬ[ℝ] ℝ) :=
    Sum.elim (fun i ↦ affineHalfspaceMap (P.ineqMat i) (P.ineqRhs i))
      (Sum.elim (fun j ↦ affineHalfspaceMap (P.eqMat j) (P.eqRhs j))
        (fun j ↦ affineHalfspaceMap (-P.eqMat j) (-P.eqRhs j)))
  have hset : P.feasibleSet = {x | ∀ k, g k x ≤ 0} := by
    ext x
    simp only [mem_feasibleSet_iff, isFeasible_iff, Set.mem_ofPred_eq, g, Sum.forall,
      Sum.elim_inl, Sum.elim_inr, affineHalfspaceMap_apply, neg_dotProduct, Pi.le_def,
      funext_iff, sub_nonpos, neg_le_neg_iff]
    constructor
    · rintro ⟨hineq, heq⟩
      exact ⟨fun i ↦ hineq i, fun j ↦ (heq j).le, fun j ↦ (heq j).ge⟩
    · rintro ⟨hineq, hle, hge⟩
      exact ⟨hineq, fun j ↦ le_antisymm (hle j) (hge j)⟩
  rw [hset]
  exact TauCeti.isConvexPolyhedron_setOf_forall g

/-- The LP feasible set `P.feasibleSet` is convex. -/
theorem convex_feasibleSet : Convex ℝ P.feasibleSet :=
  P.isConvexPolyhedron_feasibleSet.convex

/-- The LP feasible set `P.feasibleSet` is closed. -/
theorem isClosed_feasibleSet : IsClosed P.feasibleSet :=
  P.isConvexPolyhedron_feasibleSet.isClosed

/-- The full near-optimal space `P.nearOptimalSet vStar ε` is a convex polyhedron. -/
theorem isConvexPolyhedron_nearOptimalSet (vStar ε : ℝ) :
    TauCeti.IsConvexPolyhedron (P.nearOptimalSet vStar ε) := by
  have hset : P.nearOptimalSet vStar ε =
      P.feasibleSet ∩ {x | affineHalfspaceMap P.cost (vStar * (1 + ε)) x ≤ 0} := by
    ext x
    simp
  rw [hset]
  exact P.isConvexPolyhedron_feasibleSet.inter (TauCeti.isConvexPolyhedron_setOf_le _)

/-- The full near-optimal space `P.nearOptimalSet vStar ε` is convex. -/
theorem convex_nearOptimalSet (vStar ε : ℝ) : Convex ℝ (P.nearOptimalSet vStar ε) :=
  (P.isConvexPolyhedron_nearOptimalSet vStar ε).convex

/-- The full near-optimal space `P.nearOptimalSet vStar ε` is closed. -/
theorem isClosed_nearOptimalSet (vStar ε : ℝ) : IsClosed (P.nearOptimalSet vStar ε) :=
  (P.isConvexPolyhedron_nearOptimalSet vStar ε).isClosed

/-- If `xStar` is LP-optimal for `P`, then `P.optVal` equals `P.cost ⬝ᵥ xStar`. -/
theorem IsOptimal.optVal_eq {P : LinearProgram n_x n_i n_e} {xStar : Fin n_x → ℝ}
    (hopt : P.IsOptimal xStar) : P.optVal = P.cost ⬝ᵥ xStar := by
  rw [optVal_def]
  rw [isOptimal_iff] at hopt
  obtain ⟨hfeas, hmin⟩ := hopt
  apply le_antisymm
  · refine csInf_le ?_ ⟨xStar, (mem_feasibleSet_iff P).mpr hfeas, rfl⟩
    exact ⟨P.cost ⬝ᵥ xStar, fun _ ⟨x', hx', hxeq⟩ ↦ hxeq ▸ hmin x' ((mem_feasibleSet_iff P).mp hx')⟩
  · refine le_csInf ⟨P.cost ⬝ᵥ xStar, xStar, (mem_feasibleSet_iff P).mpr hfeas, rfl⟩ ?_
    rintro _ ⟨x', hx', rfl⟩
    exact hmin x' ((mem_feasibleSet_iff P).mp hx')

/-- When `0 ≤ vStar` and `0 ≤ ε`, an optimal point `xStar` with cost `vStar` lies in
`P.nearOptimalSet vStar ε`. -/
theorem IsOptimal.mem_nearOptimalSet {P : LinearProgram n_x n_i n_e} {xStar : Fin n_x → ℝ}
    (hopt : P.IsOptimal xStar) {vStar ε : ℝ} (hvEq : P.cost ⬝ᵥ xStar = vStar)
    (hv : 0 ≤ vStar) (hε : 0 ≤ ε) :
    xStar ∈ P.nearOptimalSet vStar ε := by
  rw [mem_nearOptimalSet_iff]
  rw [isOptimal_iff] at hopt
  refine ⟨hopt.1, ?_⟩
  rw [hvEq]
  nlinarith

/-- When `0 ≤ vStar` and `0 ≤ ε`, the projection `S *ᵥ xStar` of an optimal point `xStar` with
cost `vStar` lies in `P.projectedNearOptimalSet S vStar ε`. -/
theorem IsOptimal.mulVec_mem_projectedNearOptimalSet {P : LinearProgram n_x n_i n_e}
    {xStar : Fin n_x → ℝ} (hopt : P.IsOptimal xStar) {n_z : ℕ}
    (S : Matrix (Fin n_z) (Fin n_x) ℝ) {vStar ε : ℝ} (hvEq : P.cost ⬝ᵥ xStar = vStar)
    (hv : 0 ≤ vStar) (hε : 0 ≤ ε) :
    S *ᵥ xStar ∈ P.projectedNearOptimalSet S vStar ε := by
  rw [mem_projectedNearOptimalSet_iff]
  exact ⟨xStar, rfl, hopt.mem_nearOptimalSet hvEq hv hε⟩

/-- If `xStar` is LP-optimal with strictly negative optimal cost `vStar < 0` and `0 < ε`, then
the multiplicative budget `vStar * (1 + ε)` is strictly below `vStar`, so `xStar` is excluded
and `P.nearOptimalSet vStar ε = ∅`. -/
theorem nearOptimalSet_eq_empty_of_isOptimal_of_neg {xStar : Fin n_x → ℝ}
    (hopt : P.IsOptimal xStar) {vStar ε : ℝ} (hvEq : P.cost ⬝ᵥ xStar = vStar)
    (hv : vStar < 0) (hε : 0 < ε) :
    xStar ∉ P.nearOptimalSet vStar ε ∧ P.nearOptimalSet vStar ε = ∅ := by
  have hlt : vStar * (1 + ε) < vStar := by nlinarith
  rw [isOptimal_iff] at hopt
  have hmin : ∀ x', P.IsFeasible x' → vStar ≤ P.cost ⬝ᵥ x' :=
    fun x' hx' ↦ hvEq ▸ hopt.2 x' hx'
  refine ⟨?_, ?_⟩
  · intro hx
    rw [mem_nearOptimalSet_iff] at hx
    linarith [hx.2, hvEq]
  · ext x
    simp only [mem_nearOptimalSet_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hx
    linarith [hmin x hx]

/-- Counterexample documenting the nonnegative-cost convention for the multiplicative budget
$v^*(1 + \varepsilon)$: for any `vStar < 0` and `0 < ε`, there exists a bounded 1-variable LP
with optimal solution `xStar` and `P.optVal = vStar` such that `xStar ∉ P.nearOptimalSet vStar ε`
and `P.nearOptimalSet vStar ε = ∅`. -/
theorem exists_optimal_notMem_nearOptimalSet_of_neg_optVal {vStar ε : ℝ}
    (hv : vStar < 0) (hε : 0 < ε) :
    ∃ (P : LinearProgram 1 2 0) (xStar : Fin 1 → ℝ),
      P.IsOptimal xStar ∧ P.optVal = vStar ∧
        xStar ∉ P.nearOptimalSet vStar ε ∧ P.nearOptimalSet vStar ε = ∅ := by
  let P : LinearProgram 1 2 0 :=
    { ineqMat := Matrix.of fun i _ ↦ if i = 0 then 1 else -1
      ineqRhs := ![1, 0]
      eqMat := Matrix.of fun i _ ↦ Fin.elim0 i
      eqRhs := Fin.elim0
      cost := ![vStar] }
  let xStar : Fin 1 → ℝ := ![1]
  have hfeas : ∀ x : Fin 1 → ℝ, P.IsFeasible x ↔ 0 ≤ x 0 ∧ x 0 ≤ 1 := by
    intro x
    have heq : P.eqMat *ᵥ x = P.eqRhs := funext fun i ↦ Fin.elim0 i
    rw [isFeasible_iff]
    simp only [heq, and_true, Pi.le_def, Fin.forall_fin_two]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply, P]
    norm_num
    exact and_comm
  have hopt : P.IsOptimal xStar := by
    rw [isOptimal_iff]
    refine ⟨(hfeas xStar).mpr (by norm_num [xStar]), fun x' hx' ↦ ?_⟩
    have hx'1 : x' 0 ≤ 1 := ((hfeas x').mp hx').2
    simp only [dotProduct, Fin.sum_univ_one, P, xStar]
    change vStar * 1 ≤ vStar * x' 0
    exact mul_le_mul_of_nonpos_left hx'1 hv.le
  have hvEq : P.cost ⬝ᵥ xStar = vStar := by
    simp [dotProduct, P, xStar]
  obtain ⟨hnotmem, hempty⟩ := P.nearOptimalSet_eq_empty_of_isOptimal_of_neg hopt hvEq hv hε
  exact ⟨P, xStar, hopt, hopt.optVal_eq.trans hvEq, hnotmem, hempty⟩

/-- Budget monotonicity of the full near-optimal space when `0 ≤ vStar`. -/
theorem nearOptimalSet_mono {vStar ε₁ ε₂ : ℝ} (hv : 0 ≤ vStar) (hε : ε₁ ≤ ε₂) :
    P.nearOptimalSet vStar ε₁ ⊆ P.nearOptimalSet vStar ε₂ := by
  intro x hx
  rw [mem_nearOptimalSet_iff] at hx ⊢
  refine ⟨hx.1, hx.2.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (by linarith) hv

/-- Budget monotonicity of the projected near-optimal space when `0 ≤ vStar`. -/
theorem projectedNearOptimalSet_mono {n_z : ℕ} (S : Matrix (Fin n_z) (Fin n_x) ℝ)
    {vStar ε₁ ε₂ : ℝ} (hv : 0 ≤ vStar) (hε : ε₁ ≤ ε₂) :
    P.projectedNearOptimalSet S vStar ε₁ ⊆ P.projectedNearOptimalSet S vStar ε₂ := by
  intro z hz
  rw [mem_projectedNearOptimalSet_iff] at hz ⊢
  obtain ⟨x, hSx, hx⟩ := hz
  exact ⟨x, hSx, P.nearOptimalSet_mono hv hε hx⟩

/-- At `ε = 0`, `P.nearOptimalSet vStar 0` coincides exactly with the set of LP-optimal solutions
whenever `vStar` is the optimal cost of some `xStar`. -/
theorem mem_nearOptimalSet_zero_iff {xStar : Fin n_x → ℝ} (hopt : P.IsOptimal xStar)
    {vStar : ℝ} (hvEq : P.cost ⬝ᵥ xStar = vStar) (x : Fin n_x → ℝ) :
    x ∈ P.nearOptimalSet vStar 0 ↔ P.IsOptimal x := by
  rw [mem_nearOptimalSet_iff, isOptimal_iff]
  rw [isOptimal_iff] at hopt
  constructor
  · rintro ⟨hx, hle⟩
    refine ⟨hx, fun x' hx' ↦ ?_⟩
    have h1 : P.cost ⬝ᵥ x ≤ vStar := by linarith
    have h2 : vStar ≤ P.cost ⬝ᵥ x' := hvEq ▸ hopt.2 x' hx'
    exact h1.trans h2
  · rintro ⟨hx, hmin⟩
    refine ⟨hx, ?_⟩
    have hle : P.cost ⬝ᵥ x ≤ P.cost ⬝ᵥ xStar := hmin xStar hopt.1
    linarith [hvEq]

/-- `P.projectedNearOptimalSet S vStar ε` is the image of `P.nearOptimalSet vStar ε` under the
linear map `S.mulVecLin`. -/
theorem projectedNearOptimalSet_eq_image {n_z : ℕ} (S : Matrix (Fin n_z) (Fin n_x) ℝ)
    (vStar ε : ℝ) :
    P.projectedNearOptimalSet S vStar ε = S.mulVecLin '' P.nearOptimalSet vStar ε := by
  ext z
  simp [and_comm]

/-- The projected near-optimal space `P.projectedNearOptimalSet S vStar ε` is convex. -/
theorem convex_projectedNearOptimalSet {n_z : ℕ} (S : Matrix (Fin n_z) (Fin n_x) ℝ)
    (vStar ε : ℝ) :
    Convex ℝ (P.projectedNearOptimalSet S vStar ε) := by
  rw [P.projectedNearOptimalSet_eq_image S vStar ε]
  exact (P.convex_nearOptimalSet vStar ε).linear_image S.mulVecLin

/-- If the full near-optimal space `P.nearOptimalSet vStar ε` is compact, then its projection
`P.projectedNearOptimalSet S vStar ε` is compact. -/
theorem isCompact_projectedNearOptimalSet_of_isCompact {n_z : ℕ}
    (S : Matrix (Fin n_z) (Fin n_x) ℝ) {vStar ε : ℝ}
    (hK : IsCompact (P.nearOptimalSet vStar ε)) :
    IsCompact (P.projectedNearOptimalSet S vStar ε) := by
  rw [P.projectedNearOptimalSet_eq_image S vStar ε]
  exact hK.image (continuous_mulVec S)

end FeasibleAndNearOptimal

end LinearProgram

/-! ### 2. Implicit Convex-Hull Inner Approximation (Sections 2.3 & 3.2.1) -/

section InnerApprox

/-- Every generating point `pts i` lies in `innerApprox pts`. -/
theorem pts_mem_innerApprox {E : Type*} [AddCommMonoid E] [Module ℝ E] {m : ℕ}
    (pts : Fin m → E) (i : Fin m) :
    pts i ∈ innerApprox pts := by
  classical
  rw [mem_innerApprox_iff]
  refine ⟨fun j ↦ if j = i then 1 else 0, fun j ↦ ?_, ?_, ?_⟩
  · dsimp only
    split_ifs <;> norm_num
  · simp
  · simp

/-- When `m = 0`, no weights sum to `1`, so `innerApprox pts = ∅`. -/
@[simp]
theorem innerApprox_eq_empty_of_zero {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (pts : Fin 0 → E) :
    innerApprox pts = ∅ := by
  ext z
  simp

/-- `innerApprox pts` is nonempty if and only if `0 < m`. -/
@[simp]
theorem nonempty_innerApprox_iff {E : Type*} [AddCommMonoid E] [Module ℝ E] {m : ℕ}
    (pts : Fin m → E) :
    (innerApprox pts).Nonempty ↔ 0 < m := by
  cases m with
  | zero => simp
  | succ k =>
    simp only [Nat.succ_pos', iff_true]
    exact ⟨pts 0, pts_mem_innerApprox pts 0⟩

/-- The implicit convex hull `innerApprox pts` is convex. -/
theorem convex_innerApprox {E : Type*} [AddCommMonoid E] [Module ℝ E] {m : ℕ}
    (pts : Fin m → E) :
    Convex ℝ (innerApprox pts) := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  rw [mem_innerApprox_iff] at hz₁ hz₂ ⊢
  obtain ⟨lam₁, h1_nonneg, h1_sum, h1_eq⟩ := hz₁
  obtain ⟨lam₂, h2_nonneg, h2_sum, h2_eq⟩ := hz₂
  refine ⟨fun i ↦ a * lam₁ i + b * lam₂ i,
    fun i ↦ add_nonneg (mul_nonneg ha (h1_nonneg i)) (mul_nonneg hb (h2_nonneg i)), ?_, ?_⟩
  · calc
      ∑ i, (a * lam₁ i + b * lam₂ i)
          = a * (∑ i, lam₁ i) + b * (∑ i, lam₂ i) := by
            simp [Finset.sum_add_distrib, Finset.mul_sum]
      _ = 1 := by rw [h1_sum, h2_sum]; linarith
  · calc
      ∑ i, (a * lam₁ i + b * lam₂ i) • pts i
          = a • (∑ i, lam₁ i • pts i) + b • (∑ i, lam₂ i • pts i) := by
            simp [add_smul, Finset.sum_add_distrib, Finset.smul_sum, mul_smul]
      _ = a • z₁ + b • z₂ := by rw [h1_eq, h2_eq]

private lemma convex_finset_sum_mem {E ι : Type*} [AddCommMonoid E] [Module ℝ E]
    {Z : Set E} (hZ : Convex ℝ Z) {s : Finset ι} {w : ι → ℝ} {p : ι → E}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1) (hp : ∀ i ∈ s, p i ∈ Z) :
    ∑ i ∈ s, w i • p i ∈ Z := by
  classical
  induction s using Finset.induction_on generalizing w with
  | empty =>
    simp at hsum
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha] at hsum ⊢
    have hwa : 0 ≤ w a := hw a (Finset.mem_insert_self a s)
    have hws : ∀ i ∈ s, 0 ≤ w i := fun i hi ↦ hw i (Finset.mem_insert_of_mem hi)
    have hW : 0 ≤ ∑ i ∈ s, w i := Finset.sum_nonneg hws
    rcases hW.eq_or_lt with hW0 | hWpos
    · have hzero : ∀ i ∈ s, w i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg hws).mp hW0.symm
      have hwa1 : w a = 1 := by linarith
      have hsum0 : ∑ i ∈ s, w i • p i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by rw [hzero i hi, zero_smul]
      rw [hwa1, one_smul, hsum0, add_zero]
      exact hp a (Finset.mem_insert_self a s)
    · let W := ∑ i ∈ s, w i
      have hy : ∑ i ∈ s, (w i / W) • p i ∈ Z := by
        refine ih (fun i hi ↦ div_nonneg (hws i hi) hWpos.le) ?_
          (fun i hi ↦ hp i (Finset.mem_insert_of_mem hi))
        rw [← Finset.sum_div]
        exact div_self hWpos.ne'
      have hscaled : ∑ i ∈ s, w i • p i = W • ∑ i ∈ s, (w i / W) • p i := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [smul_smul, mul_div_cancel₀ _ hWpos.ne']
      rw [hscaled]
      exact hZ (hp a (Finset.mem_insert_self a s)) hy hwa hWpos.le hsum

/-- Soundness of `innerApprox`: if all generating points lie in a convex set `Z`, then
`innerApprox pts ⊆ Z`. -/
theorem innerApprox_subset_of_convex {E : Type*} [AddCommMonoid E] [Module ℝ E] {m : ℕ}
    {pts : Fin m → E} {Z : Set E} (hpts : ∀ i, pts i ∈ Z) (hZ : Convex ℝ Z) :
    innerApprox pts ⊆ Z := by
  intro z hz
  rw [mem_innerApprox_iff] at hz
  obtain ⟨lam, hnonneg, hsum, rfl⟩ := hz
  exact convex_finset_sum_mem hZ (fun i _ ↦ hnonneg i) hsum (fun i _ ↦ hpts i)

/-- The implicit convex hull `innerApprox pts` equals `convexHull ℝ (Set.range pts)`, including
at `m = 0` where both equal `∅`. -/
theorem innerApprox_eq_convexHull_range {E : Type*} [AddCommGroup E] [Module ℝ E] {m : ℕ}
    (pts : Fin m → E) :
    innerApprox pts = convexHull ℝ (Set.range pts) := by
  refine subset_antisymm ?_ ?_
  · exact innerApprox_subset_of_convex (fun i ↦ subset_convexHull ℝ _ ⟨i, rfl⟩)
      (convex_convexHull ℝ _)
  · exact convexHull_min (Set.range_subset_iff.mpr (pts_mem_innerApprox pts))
      (convex_innerApprox pts)

/-- In any real topological vector space (in particular any finite-dimensional normed space),
`innerApprox pts` is compact as the continuous image of the standard simplex. -/
theorem isCompact_innerApprox {E : Type*} [AddCommMonoid E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] {m : ℕ} (pts : Fin m → E) :
    IsCompact (innerApprox pts) := by
  let sumCLM : (Fin m → ℝ) →L[ℝ] ℝ :=
    ∑ i : Fin m, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i
  let combCLM : (Fin m → ℝ) →L[ℝ] E :=
    ∑ i : Fin m, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i).smulRight (pts i)
  let Δ : Set (Fin m → ℝ) :=
    (Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1) ∩ {lam | sumCLM lam = 1}
  have hΔ : IsCompact Δ :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_right
      (isClosed_eq sumCLM.continuous continuous_const)
  have hImg : innerApprox pts = combCLM '' Δ := by
    ext z
    simp only [mem_innerApprox_iff, Set.mem_image, Set.mem_inter_iff, Set.mem_pi,
      Set.mem_univ, Set.mem_Icc, Set.mem_ofPred_eq, true_implies, Δ, sumCLM, combCLM,
      FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.proj_apply,
      ContinuousLinearMap.smulRight_apply]
    constructor
    · rintro ⟨lam, h0, h1, hsum⟩
      refine ⟨lam, ⟨fun i ↦ ⟨h0 i, ?_⟩, h1⟩, hsum⟩
      exact h1 ▸ Finset.single_le_sum (fun j _ ↦ h0 j) (Finset.mem_univ i)
    · rintro ⟨lam, ⟨hIcc, h1⟩, hsum⟩
      exact ⟨lam, fun i ↦ (hIcc i).1, h1, hsum⟩
  rw [hImg]
  exact hΔ.image combCLM.continuous

/-- Inner-approximation soundness for the projected near-optimal space: any finite collection of
near-optimal exploratory points spans an inner approximation contained in
`P.projectedNearOptimalSet S vStar ε`. -/
theorem LinearProgram.innerApprox_subset_projectedNearOptimalSet {n_x n_i n_e n_z m : ℕ}
    (P : LinearProgram n_x n_i n_e) (S : Matrix (Fin n_z) (Fin n_x) ℝ)
    (vStar ε : ℝ) {pts : Fin m → (Fin n_z → ℝ)}
    (hpts : ∀ i, pts i ∈ P.projectedNearOptimalSet S vStar ε) :
    innerApprox pts ⊆ P.projectedNearOptimalSet S vStar ε :=
  innerApprox_subset_of_convex hpts (P.convex_projectedNearOptimalSet S vStar ε)

end InnerApprox

end Papers.arxiv_2509_26452
