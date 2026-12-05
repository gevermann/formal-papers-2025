/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xun Tang, Michael Shavlovsky, Holakou
   Rahmanian, Tesi Xiao, Lexing Ying, "An efficient algorithm for entropic optimal transport
   under martingale-type constraints", arXiv:2508.17641, https://arxiv.org/abs/2508.17641, DOI:
   https://doi.org/10.1007/s40687-026-00637-8. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_17641.ProblemFormulation

/-!
# Stability, Exponential Convergence, and Sparsity of Entropic MOT

Formalizes Sections 3.2–3.3 and Section 4.3 (basic-solution sparsity) of
Tang–Shavlovsky–Rahmanian–Xiao–Ying, *An efficient algorithm for entropic optimal transport under
martingale-type constraints* (`arXiv:2508.17641`, `main.tex`),
in `namespace Papers.arxiv_2508_17641`.

## Main declarations
- **Polyhedral structure & LP vertex notation (`defn: notation for LP vertex`, `eqn: LP`)**:
  `MotApproxPolyIdx`, `motApproxPolyFun`, `motApproxPolyRhs`, `polyhedron_motApproxPolyFun_eq`,
  `exists_finset_extremePoints_motApproxFeasible`, `motOptVal`, `motOptVertices`,
  `motNonOptVertices`, `motVertexGap`.
- **Slack polytope, $R_1$ bound, and unique entropic minimizer**:
  `MotSlackPolyIdx`, `motSlackPolyFun`, `motSlackPolyRhs`, `polyhedron_motSlackPolyFun_eq`,
  `image_packMotVar_motSlackFeasible`, `isCompact_entropicLpFeasible_motConstraintMatrix`,
  `exists_finset_extremePoints_motSlackFeasible`, `motSlackFeasible_l1_bound`,
  `existsUnique_motEntropicObj`, `motEntropicOpt`, `motEntropicOpt_spec`,
  `motEntropicOpt_unique`, `motEntropicOptPlan`, `motEntropicOptPlan_mem_motApproxFeasible`.
- **Exponential convergence (`thm: exp convergence OT`)**:
  `thm_exp_convergence_OT_rect`, `thm_exp_convergence_OT`, `thm_exp_convergence_OT_of_ext`.
- **Basic-solution sparsity & approximate sparsity (Section 4.3)**:
  `mot_extremePoint_nnz_le_of_lt`, `mot_extremePoint_nnz_le`, `mot_unique_opt_nnz_le`,
  `mot_entropic_opt_approx_sparse`.
- **Non-vacuity witness**: `mot_stability_fin_two_witness`.

## Source correspondence (`arXiv:2508.17641`, `main.tex`)
- `\label{defn: notation for LP vertex}`, `\label{eqn: LP}` (lines 269–282):
  `motApproxPolyFun`, `motApproxPolyRhs`, `polyhedron_motApproxPolyFun_eq`,
  `exists_finset_extremePoints_motApproxFeasible`, `motOptVal`, `motOptVertices`,
  `motNonOptVertices`, `motVertexGap`.
- `\label{appendix: proof of OT exp convergence}` (lines 286–331):
  `polyhedron_motSlackPolyFun_eq`, `isCompact_entropicLpFeasible_motConstraintMatrix`,
  `exists_finset_extremePoints_motSlackFeasible`, `motSlackFeasible_l1_bound`, `motEntropicOpt`,
  `motEntropicOptPlan`, `thm_exp_convergence_OT_rect`, `thm_exp_convergence_OT`,
  `thm_exp_convergence_OT_of_ext`.
- `\label{thm: exp convergence OT}` (lines 256–261): `thm_exp_convergence_OT`.
- Section 4.3 (line 430): `mot_extremePoint_nnz_le`, `mot_unique_opt_nnz_le`,
  `mot_entropic_opt_approx_sparse`.

## Formalization Notes
See `README.md#formalization-notes` (Section 1): in `\label{appendix: proof of OT exp convergence}`
(lines 300–317),
the paper bounds $R_H$ of $\mathcal{Q}$ by $\log(n^2) + 3\varepsilon\log(3nd+1)$ and sets $\Delta$
to the vertex gap of $\mathcal{P}$; applying Weed's bound directly on $\mathcal{Q}$ with its
intrinsic oscillation $R_H$ and gap $\Delta_{\mathcal{Q}}$ yields the theorem conclusion with
$\Delta := \Delta_{\mathcal{Q}} / (1 + R_H) > 0$.
-/

@[expose] public section
open Filter Set Topology
open scoped Matrix
namespace Papers.arxiv_2508_17641

/-! ### 1. Polyhedral Structure of `motApproxFeasible` and LP Vertex Notation -/
section PolyhedralApproxP

/-- Index type for the finite half-space description of `motApproxFeasible`. -/
abbrev MotApproxPolyIdx (ι κ δ : Type*) := (ι × κ) ⊕ ι ⊕ ι ⊕ κ ⊕ κ ⊕ (ι × δ → Bool)

section MatrixDuals
variable {ι κ δ : Type*}
/-- Entry evaluation dual functional `P ↦ P i j` on `Matrix ι κ ℝ`. -/
def matEntryDual (i : ι) (j : κ) : Module.Dual ℝ (Matrix ι κ ℝ) where
  toFun P := P i j; map_add' _ _ := rfl; map_smul' _ _ := rfl
/-- Row-sum dual functional `P ↦ ∑ j, P i j` on `Matrix ι κ ℝ`. -/
def matRowSumDual [Fintype κ] (i : ι) : Module.Dual ℝ (Matrix ι κ ℝ) where
  toFun P := ∑ j, P i j; map_add' _ _ := Finset.sum_add_distrib
  map_smul' _ _ := by simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
/-- Column-sum dual functional `P ↦ ∑ i, P i j` on `Matrix ι κ ℝ`. -/
def matColSumDual [Fintype ι] (j : κ) : Module.Dual ℝ (Matrix ι κ ℝ) where
  toFun P := ∑ i, P i j; map_add' _ _ := Finset.sum_add_distrib
  map_smul' _ _ := by simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
/-- Matrix-product entry functional `P ↦ (P * V) i k` on `Matrix ι κ ℝ`. -/
def matMulEntryDual [Fintype κ] (V : Matrix κ δ ℝ) (i : ι) (k : δ) :
    Module.Dual ℝ (Matrix ι κ ℝ) where
  toFun P := (P * V) i k; map_add' _ _ := by simp [Matrix.add_mul]
  map_smul' _ _ := by simp [Matrix.smul_mul]
/-- Signed $\ell_1$-pattern functional `P ↦ -∑ i k, (±1) * (P * V) i k` on `Matrix ι κ ℝ`. -/
def matSignMulDual [Fintype ι] [Fintype κ] [Fintype δ] (V : Matrix κ δ ℝ)
    (s : ι × δ → Bool) : Module.Dual ℝ (Matrix ι κ ℝ) :=
  -∑ i : ι, ∑ k : δ, (if s (i, k) then (1 : ℝ) else -1) • matMulEntryDual V i k
@[simp] theorem matRowSumDual_apply [Fintype κ] (i : ι) (P : Matrix ι κ ℝ) :
    matRowSumDual i P = ∑ j, P i j := rfl
@[simp] theorem matColSumDual_apply [Fintype ι] (j : κ) (P : Matrix ι κ ℝ) :
    matColSumDual j P = ∑ i, P i j := rfl
@[simp] theorem matSignMulDual_apply [Fintype ι] [Fintype κ] [Fintype δ] (V : Matrix κ δ ℝ)
    (s : ι × δ → Bool) (P : Matrix ι κ ℝ) : matSignMulDual V s P =
      -∑ i : ι, ∑ k : δ, (if s (i, k) then (1 : ℝ) else -1) * (P * V) i k := by
  simp only [matSignMulDual, LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul]; rfl
/-- Dual linear functionals defining `motApproxFeasible` as a `TauCeti.polyhedron`. -/
def motApproxPolyFun [Fintype ι] [Fintype κ] [Fintype δ] (V : Matrix κ δ ℝ) :
    MotApproxPolyIdx ι κ δ → Module.Dual ℝ (Matrix ι κ ℝ)
  | Sum.inl (i, j) => matEntryDual i j
  | Sum.inr (Sum.inl i) => matRowSumDual i
  | Sum.inr (Sum.inr (Sum.inl i)) => -matRowSumDual i
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl j))) => matColSumDual j
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))) => -matColSumDual j
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr s)))) => matSignMulDual V s
/-- Right-hand side lower bounds for the `TauCeti.polyhedron` of `motApproxFeasible`. -/
def motApproxPolyRhs [Fintype ι] [Fintype δ] (r : ι → ℝ) (c : κ → ℝ) (W : Matrix ι δ ℝ)
    (ε : ℝ) : MotApproxPolyIdx ι κ δ → ℝ
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl i) => r i
  | Sum.inr (Sum.inr (Sum.inl i)) => -r i
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl j))) => c j
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))) => -c j
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr s)))) =>
      -(ε + ∑ i : ι, ∑ k : δ, (if s (i, k) then (1 : ℝ) else -1) * W i k)
@[simp, grind =] theorem motApproxPolyFun_inl [Fintype ι] [Fintype κ] [Fintype δ]
    (V : Matrix κ δ ℝ) (i : ι) (j : κ) (P : Matrix ι κ ℝ) :
    motApproxPolyFun V (Sum.inl (i, j)) P = P i j := rfl
@[simp, grind =] theorem motApproxPolyFun_rowPos [Fintype ι] [Fintype κ] [Fintype δ]
    (V : Matrix κ δ ℝ) (i : ι) (P : Matrix ι κ ℝ) :
    motApproxPolyFun V (Sum.inr (Sum.inl i)) P = ∑ j, P i j := rfl
@[simp, grind =] theorem motApproxPolyFun_rowNeg [Fintype ι] [Fintype κ] [Fintype δ]
    (V : Matrix κ δ ℝ) (i : ι) (P : Matrix ι κ ℝ) :
    motApproxPolyFun V (Sum.inr (Sum.inr (Sum.inl i))) P = -(∑ j, P i j) := rfl
@[simp, grind =] theorem motApproxPolyFun_colPos [Fintype ι] [Fintype κ] [Fintype δ]
    (V : Matrix κ δ ℝ) (j : κ) (P : Matrix ι κ ℝ) :
    motApproxPolyFun V (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))) P = ∑ i, P i j := rfl
@[simp, grind =] theorem motApproxPolyFun_colNeg [Fintype ι] [Fintype κ] [Fintype δ]
    (V : Matrix κ δ ℝ) (j : κ) (P : Matrix ι κ ℝ) :
    motApproxPolyFun V (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))) P = -(∑ i, P i j) := rfl
@[simp, grind =] theorem motApproxPolyFun_sign [Fintype ι] [Fintype κ] [Fintype δ]
    (V : Matrix κ δ ℝ) (s : ι × δ → Bool) (P : Matrix ι κ ℝ) :
    motApproxPolyFun V (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr s))))) P =
      -∑ i : ι, ∑ k : δ, (if s (i, k) then (1 : ℝ) else -1) * (P * V) i k :=
  matSignMulDual_apply V s P
@[simp, grind =] theorem motApproxPolyRhs_inl [Fintype ι] [Fintype δ] (r : ι → ℝ) (c : κ → ℝ)
    (W : Matrix ι δ ℝ) (ε : ℝ) (p : ι × κ) : motApproxPolyRhs r c W ε (Sum.inl p) = 0 := rfl
@[simp, grind =] theorem motApproxPolyRhs_rowPos [Fintype ι] [Fintype δ] (r : ι → ℝ) (c : κ → ℝ)
    (W : Matrix ι δ ℝ) (ε : ℝ) (i : ι) : motApproxPolyRhs r c W ε (Sum.inr (Sum.inl i)) = r i := rfl
@[simp, grind =] theorem motApproxPolyRhs_rowNeg [Fintype ι] [Fintype δ] (r : ι → ℝ) (c : κ → ℝ)
    (W : Matrix ι δ ℝ) (ε : ℝ) (i : ι) :
    motApproxPolyRhs r c W ε (Sum.inr (Sum.inr (Sum.inl i))) = -r i := rfl
@[simp, grind =] theorem motApproxPolyRhs_colPos [Fintype ι] [Fintype δ] (r : ι → ℝ) (c : κ → ℝ)
    (W : Matrix ι δ ℝ) (ε : ℝ) (j : κ) :
    motApproxPolyRhs r c W ε (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))) = c j := rfl
@[simp, grind =] theorem motApproxPolyRhs_colNeg [Fintype ι] [Fintype δ] (r : ι → ℝ) (c : κ → ℝ)
    (W : Matrix ι δ ℝ) (ε : ℝ) (j : κ) :
    motApproxPolyRhs r c W ε (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))) = -c j := rfl
@[simp, grind =] theorem motApproxPolyRhs_sign [Fintype ι] [Fintype δ] (r : ι → ℝ) (c : κ → ℝ)
    (W : Matrix ι δ ℝ) (ε : ℝ) (s : ι × δ → Bool) :
    motApproxPolyRhs r c W ε (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr s))))) =
      -(ε + ∑ i : ι, ∑ k : δ, (if s (i, k) then (1 : ℝ) else -1) * W i k) := rfl
end MatrixDuals

section PolyApproxProps
variable {ι κ δ : Type*} [Fintype ι] [Fintype κ] [Fintype δ]
private lemma sign_sum_mul_le_matrixL1Norm (M : Matrix ι δ ℝ) (s : ι × δ → Bool) :
    ∑ i : ι, ∑ k : δ, (if s (i, k) then (1 : ℝ) else -1) * M i k ≤ matrixL1Norm M := by
  rw [matrixL1Norm_def]; exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦ by
    split_ifs <;> simp [le_abs_self, neg_le_abs]
private lemma sign_sum_sub_eq (s : ι × δ → Bool) (A B : Matrix ι δ ℝ) :
    ∑ i : ι, ∑ k : δ, (if s (i, k) then (1 : ℝ) else -1) * (A - B) i k =
      (∑ i : ι, ∑ k : δ, (if s (i, k) then (1 : ℝ) else -1) * A i k) -
        (∑ i : ι, ∑ k : δ, (if s (i, k) then (1 : ℝ) else -1) * B i k) := by
  simp only [Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]
private lemma matrixL1Norm_le_iff_forall_sign_sum_le (M : Matrix ι δ ℝ) (ε : ℝ) :
    matrixL1Norm M ≤ ε ↔
      ∀ s : ι × δ → Bool, ∑ i : ι, ∑ k : δ, (if s (i, k) then (1 : ℝ) else -1) * M i k ≤ ε := by
  classical
  refine ⟨fun h s ↦ (sign_sum_mul_le_matrixL1Norm M s).trans h, fun hs ↦ ?_⟩
  let s₀ : ι × δ → Bool := fun p ↦ decide (0 ≤ M p.1 p.2)
  have heq : matrixL1Norm M = ∑ i : ι, ∑ k : δ, (if s₀ (i, k) then (1 : ℝ) else -1) * M i k := by
    rw [matrixL1Norm_def]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases h0 : 0 ≤ M i k <;> simp [s₀, h0, abs_of_nonneg, abs_of_neg, lt_of_not_ge]
  exact heq.trans_le (hs s₀)
/-- Exact polyhedral representation of `motApproxFeasible`: `TauCeti.polyhedron` equals
`motApproxFeasible r c V W ε`. -/
theorem polyhedron_motApproxPolyFun_eq (r : ι → ℝ) (c : κ → ℝ) (V : Matrix κ δ ℝ)
    (W : Matrix ι δ ℝ) (ε : ℝ) :
    TauCeti.polyhedron (motApproxPolyFun V) (motApproxPolyRhs r c W ε) =
      motApproxFeasible r c V W ε := by
  ext P; rw [TauCeti.mem_polyhedron, mem_motApproxFeasible_iff, Matrix.hasMarginals_def,
    matrixL1Norm_le_iff_forall_sign_sum_le]
  refine ⟨fun h ↦ ⟨fun i j ↦ by simpa using h (Sum.inl (i, j)),
    ⟨fun i ↦ le_antisymm (by simpa using h (Sum.inr (Sum.inr (Sum.inl i))))
      (by simpa using h (Sum.inr (Sum.inl i))),
     fun j ↦ le_antisymm (by simpa using h (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))))
      (by simpa using h (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))))⟩, fun s ↦ ?_⟩,
    fun ⟨hnn, ⟨hrow, hcol⟩, hs⟩ idx ↦ ?_⟩
  · have h' := h (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr s)))))
    simp only [motApproxPolyRhs_sign, motApproxPolyFun_sign, neg_le_neg_iff] at h'
    linarith [sign_sum_sub_eq s (P * V) W]
  · rcases idx with ⟨i, j⟩ | i | i | j | j | s <;>
      simp only [motApproxPolyFun_inl, motApproxPolyRhs_inl, motApproxPolyFun_rowPos,
        motApproxPolyRhs_rowPos, motApproxPolyFun_rowNeg, motApproxPolyRhs_rowNeg,
        motApproxPolyFun_colPos, motApproxPolyRhs_colPos, motApproxPolyFun_colNeg,
        motApproxPolyRhs_colNeg, motApproxPolyFun_sign, motApproxPolyRhs_sign, neg_le_neg_iff]
    exacts [hnn i j, (hrow i).ge, (hrow i).le, (hcol j).ge, (hcol j).le,
      by linarith [hs s, sign_sum_sub_eq s (P * V) W]]
end PolyApproxProps

section VertexConversion
variable {ι κ : Type*}
/-- Flatten a matrix `P : Matrix ι κ ℝ` into a vector `ι × κ → ℝ`. -/
def matToProd (P : Matrix ι κ ℝ) : ι × κ → ℝ := fun p ↦ P p.1 p.2
/-- Unflatten a vector `v : ι × κ → ℝ` into a matrix `Matrix ι κ ℝ`. -/
def prodToMat (v : ι × κ → ℝ) : Matrix ι κ ℝ := Matrix.of fun i j ↦ v (i, j)
@[simp, grind =] theorem prodToMat_matToProd (P : Matrix ι κ ℝ) : prodToMat (matToProd P) = P := by
  ext i j; rfl
@[simp, grind =] theorem matToProd_prodToMat (v : ι × κ → ℝ) : matToProd (prodToMat v) = v := by
  ext ⟨i, j⟩; rfl
private lemma sum_matToProd_mul [Fintype ι] [Fintype κ] (C P : Matrix ι κ ℝ) :
    ∑ p : ι × κ, matToProd C p * matToProd P p = matrixDot C P := by
  rw [Fintype.sum_prod_type, matrixDot_def]; rfl
end VertexConversion

section PolyApproxExtreme
variable {ι κ δ : Type*} [Fintype ι] [Fintype κ] [Fintype δ]
/-- Every approximate MOT feasible polytope `motApproxFeasible r c V W ε` equals the convex hull
of a finite `Finset` of its extreme points. -/
theorem exists_finset_extremePoints_motApproxFeasible (r : ι → ℝ) (c : κ → ℝ)
    (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ) (ε : ℝ) :
    ∃ V_P : Finset (Matrix ι κ ℝ),
      (V_P : Set (Matrix ι κ ℝ)) = (motApproxFeasible r c V W ε).extremePoints ℝ ∧
      convexHull ℝ (V_P : Set (Matrix ι κ ℝ)) = motApproxFeasible r c V W ε := by
  classical
  let e : Matrix ι κ ℝ ≃L[ℝ] (ι × κ → ℝ) :=
    { toFun := matToProd, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      invFun := prodToMat, left_inv := prodToMat_matToProd, right_inv := matToProd_prodToMat
      continuous_toFun := continuous_pi fun p ↦ (continuous_apply p.2).comp (continuous_apply p.1)
      continuous_invFun := continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_apply (i, j) }
  let f' : MotApproxPolyIdx ι κ δ → Module.Dual ℝ (ι × κ → ℝ) :=
    fun idx ↦ (motApproxPolyFun V idx).comp e.symm.toLinearMap
  have heq : e '' motApproxFeasible r c V W ε =
      TauCeti.polyhedron f' (motApproxPolyRhs r c W ε) := by
    ext v; rw [TauCeti.mem_polyhedron]
    refine ⟨fun ⟨P, hP, hPv⟩ ↦ hPv ▸ fun idx ↦ ?_, fun hv ↦ ⟨e.symm v, ?_, e.apply_symm_apply v⟩⟩
    · rw [← polyhedron_motApproxPolyFun_eq] at hP; simpa [f'] using TauCeti.mem_polyhedron.mp hP idx
    · rw [← polyhedron_motApproxPolyFun_eq, TauCeti.mem_polyhedron]; exact hv
  have hbdd : Bornology.IsBounded (TauCeti.polyhedron f' (motApproxPolyRhs r c W ε)) := by
    rw [← heq]; exact ((isCompact_motApproxFeasible r c V W ε).image e.continuous).isBounded
  obtain ⟨V_v, hVv_ext, hVv_conv⟩ := LinearProgramming.exists_finset_extremePoints_polyhedron hbdd
  refine ⟨V_v.image prodToMat, ?_, le_antisymm ?_ ?_⟩
  · ext P
    have hext_iff : P ∈ (motApproxFeasible r c V W ε).extremePoints ℝ ↔
        e P ∈ (TauCeti.polyhedron f' (motApproxPolyRhs r c W ε)).extremePoints ℝ := by
      rw [← heq]
      refine ⟨fun ⟨hP, hseg⟩ ↦ mem_extremePoints_iff_left.mpr ⟨⟨P, hP, rfl⟩, ?_⟩,
        fun ⟨⟨Q, hQ, hQP⟩, hseg⟩ ↦ ?_⟩
      · rintro y₁ ⟨P₁, hP₁, rfl⟩ y₂ ⟨P₂, hP₂, rfl⟩ ⟨a, b, ha, hb, hab, hcomb⟩
        exact congrArg e (hseg hP₁ hP₂ ⟨a, b, ha, hb, hab, e.injective (by simpa [e] using hcomb)⟩)
      · have hPQ : Q = P := e.injective hQP; subst hPQ
        refine mem_extremePoints_iff_left.mpr ⟨hQ, fun P₁ hP₁ P₂ hP₂ ⟨a, b, ha, hb, hab, hc⟩ ↦ ?_⟩
        exact e.injective (hseg ⟨P₁, hP₁, rfl⟩ ⟨P₂, hP₂, rfl⟩
          ⟨a, b, ha, hb, hab, by rw [← hc, map_add, map_smul, map_smul]⟩)
    rw [Finset.mem_coe, Finset.mem_image, hext_iff, ← hVv_ext, Finset.mem_coe]
    exact ⟨fun ⟨v, hv, hvp⟩ ↦ by
        subst hvp; rwa [show e (prodToMat v) = v from matToProd_prodToMat v],
      fun h ↦ ⟨e P, h, prodToMat_matToProd P⟩⟩
  · refine (convex_motApproxFeasible r c V W ε).convexHull_subset_iff.mpr fun P hP ↦ ?_
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hP
    have hv_conv : v ∈ convexHull ℝ (V_v : Set (ι × κ → ℝ)) := subset_convexHull _ _ hv
    rw [hVv_conv, ← heq] at hv_conv; obtain ⟨Q, hQ, hQv⟩ := hv_conv
    rwa [show prodToMat v = Q by rw [← hQv]; exact prodToMat_matToProd Q]
  · intro P hP
    have heP : e P ∈ convexHull ℝ (V_v : Set (ι × κ → ℝ)) := by
      rw [hVv_conv, ← heq]; exact ⟨P, hP, rfl⟩
    have hconv : Convex ℝ {v : ι × κ → ℝ |
        prodToMat v ∈ convexHull ℝ (V_v.image prodToMat : Set (Matrix ι κ ℝ))} :=
      fun x hx y hy a b ha hb hab ↦ (convex_convexHull ℝ _) hx hy ha hb hab
    have hsub : (V_v : Set (ι × κ → ℝ)) ⊆
        {v | prodToMat v ∈ convexHull ℝ (V_v.image prodToMat : Set (Matrix ι κ ℝ))} := fun v hv ↦
      subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hv))
    have h := convexHull_min hsub hconv heP
    rwa [Set.mem_ofPred_eq, show prodToMat (e P) = P from prodToMat_matToProd P] at h
end PolyApproxExtreme

section VertexNotation
/-- Optimal LP value over a nonempty vertex `Finset` `V_P` (`defn: notation for LP vertex`). -/
noncomputable def motOptVal {ι κ : Type*} [Fintype ι] [Fintype κ] (V_P : Finset (Matrix ι κ ℝ))
    (hV : V_P.Nonempty) (C : Matrix ι κ ℝ) : ℝ :=
  LinearProgramming.lpOptVal (V_P.image matToProd) (hV.image matToProd) (matToProd C)
theorem motOptVal_def {ι κ : Type*} [Fintype ι] [Fintype κ] (V_P : Finset (Matrix ι κ ℝ))
    (hV : V_P.Nonempty) (C : Matrix ι κ ℝ) : motOptVal V_P hV C =
      LinearProgramming.lpOptVal (V_P.image matToProd) (hV.image matToProd) (matToProd C) := rfl
/-- Explicit `Finset.inf'` expression for `motOptVal`. -/
theorem motOptVal_eq_inf' {ι κ : Type*} [Fintype ι] [Fintype κ] (V_P : Finset (Matrix ι κ ℝ))
    (hV : V_P.Nonempty) (C : Matrix ι κ ℝ) : motOptVal V_P hV C = V_P.inf' hV (matrixDot C) := by
  rw [motOptVal_def, LinearProgramming.lpOptVal_def]
  refine le_antisymm (Finset.le_inf' hV (matrixDot C) fun P hP ↦ ?_)
    (Finset.le_inf' (hV.image matToProd) _ fun v hv ↦ ?_)
  · exact (Finset.inf'_le (fun v ↦ ∑ p, matToProd C p * v p)
      (Finset.mem_image_of_mem matToProd hP)).trans_eq (sum_matToProd_mul C P)
  · obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hv
    exact (Finset.inf'_le (matrixDot C) hP).trans_eq (sum_matToProd_mul C P).symm
/-- Set of optimal vertices $\mathcal{O} = \mathrm{argmin}_{P \in V_P} C \cdot P$ (`eqn: LP`). -/
noncomputable def motOptVertices {ι κ : Type*} [Fintype ι] [Fintype κ]
    (V_P : Finset (Matrix ι κ ℝ)) (hV : V_P.Nonempty) (C : Matrix ι κ ℝ) :
    Finset (Matrix ι κ ℝ) := by
  classical exact (LinearProgramming.lpOptVertices (V_P.image matToProd) (hV.image matToProd)
    (matToProd C)).image prodToMat
@[simp, grind =] theorem mem_motOptVertices {ι κ : Type*} [Fintype ι] [Fintype κ]
    {V_P : Finset (Matrix ι κ ℝ)} {hV : V_P.Nonempty} {C P : Matrix ι κ ℝ} :
    P ∈ motOptVertices V_P hV C ↔ P ∈ V_P ∧ matrixDot C P = motOptVal V_P hV C := by
  classical simp only [motOptVertices, Finset.mem_image, LinearProgramming.mem_lpOptVertices]
  refine ⟨fun ⟨v, ⟨⟨Q, hQ, hQv⟩, hv⟩, hvP⟩ ↦ ?_, fun ⟨hP, hval⟩ ↦ ⟨matToProd P, ⟨⟨P, hP, rfl⟩,
    by rw [sum_matToProd_mul, ← motOptVal_def V_P hV C]; exact hval⟩, prodToMat_matToProd P⟩⟩
  have hQP : Q = P := by rw [← hvP, ← hQv, prodToMat_matToProd]
  subst hQP; rw [← hQv, sum_matToProd_mul, ← motOptVal_def V_P hV C] at hv; exact ⟨hQ, hv⟩
/-- `motOptVertices` is nonempty whenever `V_P` is nonempty. -/
theorem motOptVertices_nonempty {ι κ : Type*} [Fintype ι] [Fintype κ]
    (V_P : Finset (Matrix ι κ ℝ)) (hV : V_P.Nonempty) (C : Matrix ι κ ℝ) :
    (motOptVertices V_P hV C).Nonempty := by
  obtain ⟨P, hP_mem, hP_eq⟩ := Finset.exists_mem_eq_inf' hV (matrixDot C)
  exact ⟨P, mem_motOptVertices.mpr ⟨hP_mem, by rw [motOptVal_eq_inf', ← hP_eq]⟩⟩
/-- Set of non-optimal vertices $V_P \setminus \mathcal{O}$ (`defn: notation for LP vertex`). -/
noncomputable def motNonOptVertices {ι κ : Type*} [Fintype ι] [Fintype κ]
    (V_P : Finset (Matrix ι κ ℝ)) (hV : V_P.Nonempty) (C : Matrix ι κ ℝ) :
    Finset (Matrix ι κ ℝ) := by
  classical exact (LinearProgramming.lpNonOptVertices (V_P.image matToProd) (hV.image matToProd)
    (matToProd C)).image prodToMat
@[simp, grind =] theorem mem_motNonOptVertices {ι κ : Type*} [Fintype ι] [Fintype κ]
    {V_P : Finset (Matrix ι κ ℝ)} {hV : V_P.Nonempty} {C P : Matrix ι κ ℝ} :
    P ∈ motNonOptVertices V_P hV C ↔ P ∈ V_P ∧ matrixDot C P ≠ motOptVal V_P hV C := by
  classical simp only [motNonOptVertices, Finset.mem_image, LinearProgramming.mem_lpNonOptVertices]
  refine ⟨fun ⟨v, ⟨⟨Q, hQ, hQv⟩, hv⟩, hvP⟩ ↦ ?_, fun ⟨hP, hval⟩ ↦ ⟨matToProd P, ⟨⟨P, hP, rfl⟩,
    by rw [sum_matToProd_mul, ← motOptVal_def V_P hV C]; exact hval⟩, prodToMat_matToProd P⟩⟩
  have hQP : Q = P := by rw [← hvP, ← hQv, prodToMat_matToProd]
  subst hQP; rw [← hQv, sum_matToProd_mul, ← motOptVal_def V_P hV C] at hv; exact ⟨hQ, hv⟩
/-- Transfer nonemptiness of `motNonOptVertices` to `LinearProgramming.lpNonOptVertices`. -/
theorem lpNonOptVertices_nonempty_of_motNonOptVertices {ι κ : Type*} [Fintype ι] [Fintype κ]
    {V_P : Finset (Matrix ι κ ℝ)} {hV : V_P.Nonempty} {C : Matrix ι κ ℝ}
    (hno : (motNonOptVertices V_P hV C).Nonempty) :
    (LinearProgramming.lpNonOptVertices (V_P.image matToProd) (hV.image matToProd)
      (matToProd C)).Nonempty := by
  obtain ⟨P, hP⟩ := hno; rw [mem_motNonOptVertices] at hP
  exact ⟨matToProd P, LinearProgramming.mem_lpNonOptVertices.mpr
    ⟨Finset.mem_image_of_mem _ hP.1, by rw [sum_matToProd_mul, ← motOptVal_def]; exact hP.2⟩⟩
/-- Vertex optimality gap $\Delta$ (`defn: notation for LP vertex`). -/
noncomputable def motVertexGap {ι κ : Type*} [Fintype ι] [Fintype κ]
    (V_P : Finset (Matrix ι κ ℝ)) (hV : V_P.Nonempty) (C : Matrix ι κ ℝ)
    (hno : (motNonOptVertices V_P hV C).Nonempty) : ℝ :=
  LinearProgramming.lpVertexGap (V_P.image matToProd) (hV.image matToProd) (matToProd C)
    (lpNonOptVertices_nonempty_of_motNonOptVertices hno)
theorem motVertexGap_def {ι κ : Type*} [Fintype ι] [Fintype κ] (V_P : Finset (Matrix ι κ ℝ))
    (hV : V_P.Nonempty) (C : Matrix ι κ ℝ) (hno : (motNonOptVertices V_P hV C).Nonempty) :
    motVertexGap V_P hV C hno =
      (motNonOptVertices V_P hV C).inf' hno (matrixDot C) - motOptVal V_P hV C := by
  rw [motVertexGap, LinearProgramming.lpVertexGap_def, motOptVal_def]; congr 1
  refine le_antisymm (Finset.le_inf' hno (matrixDot C) fun P hP ↦ ?_)
    (Finset.le_inf' (lpNonOptVertices_nonempty_of_motNonOptVertices hno) _ fun v hv ↦ ?_)
  · rw [mem_motNonOptVertices] at hP
    have hv : matToProd P ∈ LinearProgramming.lpNonOptVertices (V_P.image matToProd)
        (hV.image matToProd) (matToProd C) := LinearProgramming.mem_lpNonOptVertices.mpr
      ⟨Finset.mem_image_of_mem matToProd hP.1,
        by rw [sum_matToProd_mul, ← motOptVal_def]; exact hP.2⟩
    exact (Finset.inf'_le (fun v ↦ ∑ p, matToProd C p * v p) hv).trans_eq (sum_matToProd_mul C P)
  · have hv' := LinearProgramming.mem_lpNonOptVertices.mp hv
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hv'.1
    have hPm : P ∈ motNonOptVertices V_P hV C := mem_motNonOptVertices.mpr
      ⟨hP, by rw [motOptVal_def, ← sum_matToProd_mul]; exact hv'.2⟩
    exact (Finset.inf'_le (matrixDot C) hPm).trans_eq (sum_matToProd_mul C P).symm
/-- Strict positivity of the vertex optimality gap when non-optimal vertices exist. -/
theorem motVertexGap_pos {ι κ : Type*} [Fintype ι] [Fintype κ] (V_P : Finset (Matrix ι κ ℝ))
    (hV : V_P.Nonempty) (C : Matrix ι κ ℝ) (hno : (motNonOptVertices V_P hV C).Nonempty) :
    0 < motVertexGap V_P hV C hno := LinearProgramming.lpVertexGap_pos _ _ _ _
end VertexNotation
end PolyhedralApproxP

/-! ### 2. Slack Polytope $\mathcal{Q}$, $R_1$ Bound, and Unique Entropic Minimizer -/
section SlackPolytopeAndEntropicOpt

/-- Index type for the half-space description of `motConstraintMatrix V *ᵥ z = motRhs ...`. -/
abbrev MotSlackPolyIdx (ι κ δ : Type*) := MotVar ι κ δ ⊕ MotCons ι κ δ ⊕ MotCons ι κ δ

section SlackHelpers
variable {ι κ δ : Type*}
private lemma unpackMotVar_fst_apply (z : MotVar ι κ δ → ℝ) (i : ι) (j : κ) :
    (unpackMotVar z).1 i j = z (Sum.inl (i, j)) := by
  rw [← packMotVar_inl (unpackMotVar z) (i, j), packMotVar_unpackMotVar]
private lemma unpackMotVar_S_apply (z : MotVar ι κ δ → ℝ) (i : ι) (k : δ) :
    (unpackMotVar z).2.1 i k = z (Sum.inr (Sum.inl (i, k))) := by
  rw [← packMotVar_inr_inl (unpackMotVar z) (i, k), packMotVar_unpackMotVar]
private lemma unpackMotVar_T_apply (z : MotVar ι κ δ → ℝ) (i : ι) (k : δ) :
    (unpackMotVar z).2.2.1 i k = z (Sum.inr (Sum.inr (Sum.inl (i, k)))) := by
  rw [← packMotVar_inr_inr_inl (unpackMotVar z) (i, k), packMotVar_unpackMotVar]
private lemma unpackMotVar_E_apply (z : MotVar ι κ δ → ℝ) (i : ι) (k : δ) :
    (unpackMotVar z).2.2.2.1 i k = z (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, k))))) := by
  rw [← packMotVar_inr_inr_inr_inl (unpackMotVar z) (i, k), packMotVar_unpackMotVar]
private lemma unpackMotVar_q_eq (z : MotVar ι κ δ → ℝ) :
    (unpackMotVar z).2.2.2.2 = z (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))) := by
  rw [← packMotVar_inr_inr_inr_inr (unpackMotVar z) (), packMotVar_unpackMotVar]
private lemma sum_motVar_unpack [Fintype ι] [Fintype κ] [Fintype δ] (z : MotVar ι κ δ → ℝ) :
    ∑ v : MotVar ι κ δ, z v =
      (∑ i, ∑ j, (unpackMotVar z).1 i j) + (∑ i, ∑ k, (unpackMotVar z).2.1 i k) +
      (∑ i, ∑ k, (unpackMotVar z).2.2.1 i k) + (∑ i, ∑ k, (unpackMotVar z).2.2.2.1 i k) +
      (unpackMotVar z).2.2.2.2 := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type,
    Fintype.sum_unique (ι := Unit)]
  simp only [unpackMotVar_fst_apply, unpackMotVar_S_apply, unpackMotVar_T_apply,
    unpackMotVar_E_apply, unpackMotVar_q_eq]; ring
private lemma sum_motCost_mul [Fintype ι] [Fintype κ] [Fintype δ] (C : Matrix ι κ ℝ)
    (z : MotVar ι κ δ → ℝ) : ∑ v : MotVar ι κ δ, motCost C v * z v =
      matrixDot C (unpackMotVar z).1 := by
  have h1 := motEntropicObj_eq_lpEntropicObj C 1 z
  rw [motEntropicObj_def, LinearProgramming.lpEntropicObj_def] at h1; linarith
end SlackHelpers

section SlackPolyRhs
variable {ι κ δ : Type*}
/-- Right-hand side lower bounds for the `TauCeti.polyhedron` of `motSlackFeasible`. -/
def motSlackPolyRhs (r : ι → ℝ) (c : κ → ℝ) (W : Matrix ι δ ℝ) (ε : ℝ) :
    MotSlackPolyIdx ι κ δ → ℝ
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl row) => motRhs r c W ε row
  | Sum.inr (Sum.inr row) => -motRhs r c W ε row
@[simp, grind =] theorem motSlackPolyRhs_inl (r : ι → ℝ) (c : κ → ℝ) (W : Matrix ι δ ℝ)
    (ε : ℝ) (v : MotVar ι κ δ) : motSlackPolyRhs r c W ε (Sum.inl v) = 0 := rfl
@[simp, grind =] theorem motSlackPolyRhs_eqPos (r : ι → ℝ) (c : κ → ℝ) (W : Matrix ι δ ℝ)
    (ε : ℝ) (row : MotCons ι κ δ) :
    motSlackPolyRhs r c W ε (Sum.inr (Sum.inl row)) = motRhs r c W ε row := rfl
@[simp, grind =] theorem motSlackPolyRhs_eqNeg (r : ι → ℝ) (c : κ → ℝ) (W : Matrix ι δ ℝ)
    (ε : ℝ) (row : MotCons ι κ δ) :
    motSlackPolyRhs r c W ε (Sum.inr (Sum.inr row)) = -motRhs r c W ε row := rfl
end SlackPolyRhs

section SlackPolytope
variable {ι κ δ : Type*} [Fintype ι] [Fintype κ] [Fintype δ]
/-- Dual linear functionals cutting out `packMotVar '' motSlackFeasible r c V W ε`. -/
noncomputable def motSlackPolyFun (V : Matrix κ δ ℝ) :
    MotSlackPolyIdx ι κ δ → Module.Dual ℝ (MotVar ι κ δ → ℝ)
  | Sum.inl v => LinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) v
  | Sum.inr (Sum.inl row) =>
      (LinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) row).comp (Matrix.mulVecLin (motConstraintMatrix V))
  | Sum.inr (Sum.inr row) =>
      -((LinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) row).comp
        (Matrix.mulVecLin (motConstraintMatrix V)))
@[simp, grind =] theorem motSlackPolyFun_inl (V : Matrix κ δ ℝ) (v : MotVar ι κ δ)
    (z : MotVar ι κ δ → ℝ) : motSlackPolyFun V (Sum.inl v) z = z v := rfl
@[simp, grind =] theorem motSlackPolyFun_eqPos (V : Matrix κ δ ℝ) (row : MotCons ι κ δ)
    (z : MotVar ι κ δ → ℝ) :
    motSlackPolyFun V (Sum.inr (Sum.inl row)) z = (motConstraintMatrix V *ᵥ z) row := rfl
@[simp, grind =] theorem motSlackPolyFun_eqNeg (V : Matrix κ δ ℝ) (row : MotCons ι κ δ)
    (z : MotVar ι κ δ → ℝ) :
    motSlackPolyFun V (Sum.inr (Sum.inr row)) z = -(motConstraintMatrix V *ᵥ z) row := rfl
/-- Polyhedral representation of `entropicLpFeasible (motConstraintMatrix V) (motRhs r c W ε)`. -/
theorem polyhedron_motSlackPolyFun_eq (r : ι → ℝ) (c : κ → ℝ) (V : Matrix κ δ ℝ)
    (W : Matrix ι δ ℝ) (ε : ℝ) :
    TauCeti.polyhedron (motSlackPolyFun V) (motSlackPolyRhs r c W ε) =
      LinearProgramming.entropicLpFeasible (motConstraintMatrix V) (motRhs r c W ε) := by
  ext z; rw [TauCeti.mem_polyhedron, LinearProgramming.mem_entropicLpFeasible_iff]
  refine ⟨fun h ↦ ⟨fun v ↦ by simpa using h (Sum.inl v), funext fun row ↦ le_antisymm ?_ ?_⟩,
    fun ⟨hnn, heq⟩ idx ↦ by rcases idx with v | row | row <;> simp [hnn, heq]⟩
  · have hn := h (Sum.inr (Sum.inr row))
    simp only [motSlackPolyRhs_eqNeg, motSlackPolyFun_eqNeg, neg_le_neg_iff] at hn; exact hn
  · exact h (Sum.inr (Sum.inl row))
/-- Image of `motSlackFeasible r c V W ε` under `packMotVar` equals
`entropicLpFeasible (motConstraintMatrix V) (motRhs r c W ε)`. -/
theorem image_packMotVar_motSlackFeasible (r : ι → ℝ) (c : κ → ℝ) (V : Matrix κ δ ℝ)
    (W : Matrix ι δ ℝ) (ε : ℝ) :
    packMotVar '' motSlackFeasible r c V W ε =
      LinearProgramming.entropicLpFeasible (motConstraintMatrix V) (motRhs r c W ε) := by
  ext z; rw [mem_entropicLpFeasible_motConstraintMatrix_iff]
  exact ⟨fun ⟨_, hx, hxz⟩ ↦ hxz ▸ by simpa [unpackMotVar_packMotVar] using hx,
    fun hz ↦ ⟨unpackMotVar z, hz, packMotVar_unpackMotVar z⟩⟩
/-- Compactness of `entropicLpFeasible (motConstraintMatrix V) (motRhs r c W ε)`. -/
theorem isCompact_entropicLpFeasible_motConstraintMatrix (r : ι → ℝ) (c : κ → ℝ)
    (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ) (ε : ℝ) :
    IsCompact (LinearProgramming.entropicLpFeasible (motConstraintMatrix V) (motRhs r c W ε)) := by
  let M : ℝ := max 0 (max (∑ i, r i) (2 * ε))
  refine (isCompact_univ_pi fun _ : MotVar ι κ δ ↦
    isCompact_Icc (a := 0) (b := M)).of_isClosed_subset
      (LinearProgramming.isClosed_entropicLpFeasible (motConstraintMatrix V) (motRhs r c W ε))
      fun z hz ↦ ?_
  rw [mem_entropicLpFeasible_motConstraintMatrix_iff, mem_motSlackFeasible_iff] at hz
  rcases hz with ⟨hP, hS, hT, hE, hq, hmarg, hSeq, hTeq, hEsum⟩
  have hE_le : ∀ i k, (unpackMotVar z).2.2.2.1 i k ≤ ε := fun i k ↦ by
    have hrow : (unpackMotVar z).2.2.2.1 i k ≤ ∑ k', (unpackMotVar z).2.2.2.1 i k' :=
      Finset.single_le_sum (fun k' _ ↦ hE i k') (Finset.mem_univ k)
    have htot : (∑ k', (unpackMotVar z).2.2.2.1 i k') ≤
        ∑ i', ∑ k', (unpackMotVar z).2.2.2.1 i' k' :=
      Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun k' _ ↦ hE i' k') (Finset.mem_univ i)
    linarith
  have hST : ∀ i k, (unpackMotVar z).2.1 i k + (unpackMotVar z).2.2.1 i k =
      2 * (unpackMotVar z).2.2.2.1 i k := fun i k ↦ by
    have h1 := congrFun (congrFun hSeq i) k; have h2 := congrFun (congrFun hTeq i) k
    simp only [Matrix.add_apply, Matrix.sub_apply] at h1 h2; linarith
  have hP_le : ∀ i j, (unpackMotVar z).1 i j ≤ ∑ i', r i' := fun i j ↦ by
    have hrow : (unpackMotVar z).1 i j ≤ r i := ((Matrix.hasMarginals_def _ _ _).mp hmarg).1 i ▸
      Finset.single_le_sum (fun j' _ ↦ hP i j') (Finset.mem_univ j)
    have hri : ∀ i', 0 ≤ r i' := fun i' ↦ by
      rw [← ((Matrix.hasMarginals_def _ _ _).mp hmarg).1 i']
      exact Finset.sum_nonneg fun j' _ ↦ hP i' j'
    exact hrow.trans (Finset.single_le_sum (fun i' _ ↦ hri i') (Finset.mem_univ i))
  have hm2 : 2 * ε ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  intro v _; rcases v with ⟨i, j⟩ | ⟨i, k⟩ | ⟨i, k⟩ | ⟨i, k⟩ | ⟨⟩
  · rw [← unpackMotVar_fst_apply z]
    exact ⟨hP i j, (hP_le i j).trans ((le_max_left _ _).trans (le_max_right _ _))⟩
  · rw [← unpackMotVar_S_apply z]
    exact ⟨hS i k, (by linarith [hT i k, hST i k, hE_le i k] :
      (unpackMotVar z).2.1 i k ≤ 2 * ε).trans hm2⟩
  · rw [← unpackMotVar_T_apply z]
    exact ⟨hT i k, (by linarith [hS i k, hST i k, hE_le i k] :
      (unpackMotVar z).2.2.1 i k ≤ 2 * ε).trans hm2⟩
  · rw [← unpackMotVar_E_apply z]
    exact ⟨hE i k, (by linarith [hE i k, hE_le i k] :
      (unpackMotVar z).2.2.2.1 i k ≤ 2 * ε).trans hm2⟩
  · rw [← unpackMotVar_q_eq z]
    have hsum_nn : 0 ≤ ∑ i, ∑ k, (unpackMotVar z).2.2.2.1 i k :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦ hE i k
    exact ⟨hq, (by linarith : (unpackMotVar z).2.2.2.2 ≤ 2 * ε).trans hm2⟩
/-- Finite extreme-point Minkowski–Carathéodory representation of the slack polytope. -/
theorem exists_finset_extremePoints_motSlackFeasible (r : ι → ℝ) (c : κ → ℝ)
    (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ) (ε : ℝ) :
    ∃ V_Q : Finset (MotVar ι κ δ → ℝ), (V_Q : Set (MotVar ι κ δ → ℝ)) =
      (LinearProgramming.entropicLpFeasible (motConstraintMatrix V)
        (motRhs r c W ε)).extremePoints ℝ ∧ convexHull ℝ (V_Q : Set (MotVar ι κ δ → ℝ)) =
        LinearProgramming.entropicLpFeasible (motConstraintMatrix V) (motRhs r c W ε) := by
  have hbdd : Bornology.IsBounded
      (TauCeti.polyhedron (motSlackPolyFun (ι := ι) (κ := κ) V) (motSlackPolyRhs r c W ε)) := by
    rw [polyhedron_motSlackPolyFun_eq]
    exact (isCompact_entropicLpFeasible_motConstraintMatrix r c V W ε).isBounded
  simpa only [polyhedron_motSlackPolyFun_eq] using
    LinearProgramming.exists_finset_extremePoints_polyhedron hbdd
/-- **Exact $R_1$ Bound on the Slack Polytope $\mathcal{Q}$** (`lines 293–296`). -/
theorem motSlackFeasible_l1_bound {r : ι → ℝ} {c : κ → ℝ} {V : Matrix κ δ ℝ}
    {W : Matrix ι δ ℝ} {ε : ℝ} (hr_sum : ∑ i, r i = 1) {z : MotVar ι κ δ → ℝ}
    (hz : z ∈ LinearProgramming.entropicLpFeasible (motConstraintMatrix V) (motRhs r c W ε)) :
    let (_, S, T, E, q) := unpackMotVar z
    matrixL1Norm S + matrixL1Norm T = 2 * matrixL1Norm E ∧
      1 ≤ ∑ v, z v ∧ ∑ v, z v = 1 + 3 * matrixL1Norm E + q ∧ ∑ v, z v ≤ 1 + 3 * ε := by
  dsimp only; rw [mem_entropicLpFeasible_motConstraintMatrix_iff, mem_motSlackFeasible_iff] at hz
  rcases hz with ⟨_, hS, hT, hE, hq, hmarg, hSeq, hTeq, hEsum⟩
  have hPsum : ∑ i, ∑ j, (unpackMotVar z).1 i j = 1 := by
    simp_rw [((Matrix.hasMarginals_def _ _ _).mp hmarg).1, hr_sum]
  have hSnorm := matrixL1Norm_eq_sum_of_nonneg hS; have hTnorm := matrixL1Norm_eq_sum_of_nonneg hT
  have hEnorm := matrixL1Norm_eq_sum_of_nonneg hE
  have hST : matrixL1Norm (unpackMotVar z).2.1 + matrixL1Norm (unpackMotVar z).2.2.1 =
      2 * matrixL1Norm (unpackMotVar z).2.2.2.1 := by
    rw [hSnorm, hTnorm, hEnorm, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h1 := congrFun (congrFun hSeq i) k; have h2 := congrFun (congrFun hTeq i) k
    simp only [Matrix.add_apply, Matrix.sub_apply] at h1 h2; linarith
  have hsum : ∑ v, z v =
      1 + 3 * matrixL1Norm (unpackMotVar z).2.2.2.1 + (unpackMotVar z).2.2.2.2 := by
    rw [sum_motVar_unpack, hPsum, ← hSnorm, ← hTnorm, ← hEnorm]; linarith
  have hEnn := matrixL1Norm_nonneg (unpackMotVar z).2.2.2.1
  exact ⟨hST, by linarith, hsum, by linarith [hEnorm]⟩
/-- Existence and uniqueness of the entropic MOT minimizer on `entropicLpFeasible`. -/
theorem existsUnique_motEntropicObj (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ)
    (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ) (ε η : ℝ)
    (hne : (motSlackFeasible r c V W ε).Nonempty) (hη : 0 < η) :
    ∃! z : MotVar ι κ δ → ℝ,
      z ∈ LinearProgramming.entropicLpFeasible (motConstraintMatrix V) (motRhs r c W ε) ∧
      IsMinOn (motEntropicObj C η)
        (LinearProgramming.entropicLpFeasible (motConstraintMatrix V) (motRhs r c W ε)) z := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hx : unpackMotVar (packMotVar x₀) ∈ motSlackFeasible r c V W ε := by
    rw [unpackMotVar_packMotVar]; exact hx₀
  have hQ_ne : (LinearProgramming.entropicLpFeasible (motConstraintMatrix V)
      (motRhs r c W ε)).Nonempty := ⟨packMotVar x₀, (mem_entropicLpFeasible_motConstraintMatrix_iff
      (r := r) (c := c) (V := V) (W := W) (ε := ε) (z := packMotVar x₀)).mpr hx⟩
  rw [← funext fun z ↦ (motEntropicObj_eq_lpEntropicObj (δ := δ) C η z).symm]
  exact LinearProgramming.existsUnique_isMinOn_lpEntropicObj (motCost C) hη hQ_ne
    (isCompact_entropicLpFeasible_motConstraintMatrix r c V W ε)
    (LinearProgramming.convex_entropicLpFeasible (motConstraintMatrix V) (motRhs r c W ε))
    (fun _ hz ↦ (LinearProgramming.mem_entropicLpFeasible_iff.mp hz).1)
/-- Unique optimal slack vector solving `eqn: entropic MOT` (returning `0` off-domain). -/
noncomputable def motEntropicOpt (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ)
    (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ) (ε η : ℝ) : MotVar ι κ δ → ℝ := by
  classical exact if h : (motSlackFeasible r c V W ε).Nonempty ∧ 0 < η then
    Classical.choose (existsUnique_motEntropicObj C r c V W ε η h.1 h.2) else 0
/-- Feasibility and global optimality specification for `motEntropicOpt`. -/
theorem motEntropicOpt_spec {C : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
    {V : Matrix κ δ ℝ} {W : Matrix ι δ ℝ} {ε η : ℝ}
    (hne : (motSlackFeasible r c V W ε).Nonempty) (hη : 0 < η) :
    motEntropicOpt C r c V W ε η ∈
        LinearProgramming.entropicLpFeasible (motConstraintMatrix V) (motRhs r c W ε) ∧
      IsMinOn (motEntropicObj C η)
        (LinearProgramming.entropicLpFeasible (motConstraintMatrix V) (motRhs r c W ε))
        (motEntropicOpt C r c V W ε η) := by
  classical rw [motEntropicOpt]; split_ifs with h
  exacts [(Classical.choose_spec (existsUnique_motEntropicObj C r c V W ε η hne hη)).1,
    absurd ⟨hne, hη⟩ h]
/-- Uniqueness characterization of `motEntropicOpt`. -/
theorem motEntropicOpt_unique {C : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
    {V : Matrix κ δ ℝ} {W : Matrix ι δ ℝ} {ε η : ℝ}
    (hne : (motSlackFeasible r c V W ε).Nonempty) (hη : 0 < η) {z : MotVar ι κ δ → ℝ}
    (hz_mem : z ∈ LinearProgramming.entropicLpFeasible (motConstraintMatrix V) (motRhs r c W ε))
    (hz_min : IsMinOn (motEntropicObj C η)
      (LinearProgramming.entropicLpFeasible (motConstraintMatrix V) (motRhs r c W ε)) z) :
    z = motEntropicOpt C r c V W ε η := by
  classical rw [motEntropicOpt]; split_ifs with h
  exacts [(Classical.choose_spec (existsUnique_motEntropicObj C r c V W ε η hne hη)).2 z
    ⟨hz_mem, hz_min⟩, absurd ⟨hne, hη⟩ h]
/-- Entropically optimal transport plan $P^\star_\eta$ (`eqn: entropic MOT`). -/
noncomputable def motEntropicOptPlan (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ)
    (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ) (ε η : ℝ) : Matrix ι κ ℝ :=
  (unpackMotVar (motEntropicOpt C r c V W ε η)).1
theorem motEntropicOptPlan_def (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ)
    (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ) (ε η : ℝ) :
    motEntropicOptPlan C r c V W ε η = (unpackMotVar (motEntropicOpt C r c V W ε η)).1 := rfl
private lemma unpackMotVar_fst_mem_motApproxFeasible {r : ι → ℝ} {c : κ → ℝ}
    {V : Matrix κ δ ℝ} {W : Matrix ι δ ℝ} {ε : ℝ} {z : MotVar ι κ δ → ℝ}
    (hz : z ∈ LinearProgramming.entropicLpFeasible (motConstraintMatrix V) (motRhs r c W ε)) :
    (unpackMotVar z).1 ∈ motApproxFeasible r c V W ε := by
  rw [mem_entropicLpFeasible_motConstraintMatrix_iff, mem_motSlackFeasible_iff] at hz
  rcases hz with ⟨hP, hS, hT, _, hq, hmarg, hSeq, hTeq, hEsum⟩
  refine mem_motApproxFeasible_iff.mpr ⟨hP, hmarg, ?_⟩; rw [matrixL1Norm_def]
  have hle : ∀ i k, |((unpackMotVar z).1 * V - W) i k| ≤ (unpackMotVar z).2.2.2.1 i k := by
    intro i k; have h1 := congrFun (congrFun hSeq i) k; have h2 := congrFun (congrFun hTeq i) k
    simp only [Matrix.add_apply, Matrix.sub_apply] at h1 h2 ⊢
    have hS0 := hS i k; have hT0 := hT i k; exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦ hle i k).trans (by linarith)
/-- Whenever `motSlackFeasible r c V W ε` is nonempty and `0 < η`, `motEntropicOptPlan` is
feasible in `motApproxFeasible r c V W ε`. -/
theorem motEntropicOptPlan_mem_motApproxFeasible {C : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
    {V : Matrix κ δ ℝ} {W : Matrix ι δ ℝ} {ε η : ℝ}
    (hne : (motSlackFeasible r c V W ε).Nonempty) (hη : 0 < η) :
    motEntropicOptPlan C r c V W ε η ∈ motApproxFeasible r c V W ε :=
  unpackMotVar_fst_mem_motApproxFeasible (motEntropicOpt_spec hne hη).1
end SlackPolytope
end SlackPolytopeAndEntropicOpt

/-! ### 3. Exponential Convergence (`thm: exp convergence OT`) -/
section ExponentialConvergence
private lemma packMotVar_approx_mem_slack {ι κ δ : Type*} [Fintype ι] [Fintype κ] [Fintype δ]
    {r : ι → ℝ} {c : κ → ℝ} {V : Matrix κ δ ℝ} {W : Matrix ι δ ℝ} {ε : ℝ}
    {P : Matrix ι κ ℝ} (hP : P ∈ motApproxFeasible r c V W ε) :
    let E : Matrix ι δ ℝ := Matrix.of fun i k ↦ |(P * V - W) i k|
    packMotVar (P, W - P * V + E, P * V - W + E, E, ε - matrixL1Norm (P * V - W)) ∈
      LinearProgramming.entropicLpFeasible (motConstraintMatrix V) (motRhs r c W ε) := by
  obtain ⟨hP0, hPmarg, hPl1⟩ := mem_motApproxFeasible_iff.mp hP
  rw [mem_entropicLpFeasible_motConstraintMatrix_iff, unpackMotVar_packMotVar,
    mem_motSlackFeasible_iff]
  refine ⟨hP0, fun i k ↦ ?_, fun i k ↦ ?_, fun _ _ ↦ abs_nonneg _, sub_nonneg.mpr hPl1, hPmarg,
    rfl, rfl, by simp [matrixL1Norm_def]⟩
  · have h := le_abs_self ((P * V - W) i k)
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.of_apply] at h ⊢; linarith
  · have h := neg_abs_le ((P * V - W) i k)
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.of_apply] at h ⊢; linarith
private lemma nonempty_of_sum_eq_one {α : Type*} [Fintype α] {f : α → ℝ} (hf : ∑ a, f a = 1) :
    Nonempty α := by by_contra hne; have _ : IsEmpty α := not_nonempty_iff.mp hne; simp at hf
private lemma sum_motCost_eq_lpOptVal {ι κ δ : Type*} [Fintype ι] [Fintype κ] [Fintype δ]
    {V_Q : Finset (MotVar ι κ δ → ℝ)} (hV_Q : V_Q.Nonempty) (C : Matrix ι κ ℝ)
    {z : MotVar ι κ δ → ℝ} (hz : z ∈ convexHull ℝ (LinearProgramming.lpOptVertices V_Q hV_Q
      (motCost C) : Set (MotVar ι κ δ → ℝ))) :
    ∑ v, motCost C v * z v = LinearProgramming.lpOptVal V_Q hV_Q (motCost C) := by
  have hconv : Convex ℝ {x : MotVar ι κ δ → ℝ |
      ∑ v, motCost C v * x v = LinearProgramming.lpOptVal V_Q hV_Q (motCost C)} := by
    intro x hx y hy a b _ _ hab
    have hcomb : ∑ v, motCost C v * (a • x + b • y) v =
        a * (∑ v, motCost C v * x v) + b * (∑ v, motCost C v * y v) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
        Finset.mul_sum]; congr 1 <;> refine Finset.sum_congr rfl fun v _ ↦ by ring
    rw [Set.mem_ofPred_eq, hcomb, hx, hy, ← add_mul, hab, one_mul]
  exact convexHull_min (fun _ hv ↦ (LinearProgramming.mem_lpOptVertices.mp hv).2) hconv hz
private lemma matrixL1Norm_plan_sub_le_sum_motVar {ι κ δ : Type*} [Fintype ι] [Fintype κ]
    [Fintype δ] (z₁ z₂ : MotVar ι κ δ → ℝ) :
    matrixL1Norm ((unpackMotVar z₁).1 - (unpackMotVar z₂).1) ≤
      ∑ v : MotVar ι κ δ, |z₁ v - z₂ v| := by
  rw [matrixL1Norm_def, show (∑ i : ι, ∑ j : κ, |((unpackMotVar z₁).1 - (unpackMotVar z₂).1) i j|) =
    ∑ i : ι, ∑ j : κ, |z₁ (Sum.inl (i, j)) - z₂ (Sum.inl (i, j))| from Finset.sum_congr rfl
      fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by simp [Matrix.sub_apply, unpackMotVar_fst_apply],
    Fintype.sum_sum_type, Fintype.sum_prod_type]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
private lemma exp_one_le_three : Real.exp 1 ≤ 3 := by
  have h0 : (5 / 6 : ℝ) ≤ Real.exp (-(1 / 6 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 6 : ℝ))]
  have h1 : Real.exp (1 / 6 : ℝ) ≤ 6 / 5 := by
    rw [Real.exp_neg] at h0
    rw [show (6 / 5 : ℝ) = (5 / 6 : ℝ)⁻¹ by norm_num, le_inv_comm₀ (Real.exp_pos _) (by positivity)]
    exact h0
  rw [show (1 : ℝ) = ((6 : ℕ) : ℝ) * (1 / 6 : ℝ) by norm_num, Real.exp_nat_mul]
  exact (pow_le_pow_left₀ (Real.exp_pos _).le h1 6).trans (by norm_num)

/-- **Exponential Convergence of Entropic MOT** (general rectangular dimensions `ι × κ`). -/
theorem thm_exp_convergence_OT_rect {ι κ δ : Type*} [Fintype ι] [Fintype κ] [Fintype δ]
    (C : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ) (V : Matrix κ δ ℝ) (W : Matrix ι δ ℝ)
    {ε : ℝ} (hr_sum : ∑ i, r i = 1) (hc_sum : ∑ j, c j = 1) (hε : 0 < ε)
    (huniq : ∃! PStar, PStar ∈ motApproxFeasible r c V W ε ∧
      IsMinOn (matrixDot C) (motApproxFeasible r c V W ε) PStar) :
    let PStar := Classical.choose huniq
    let m : ℕ := Fintype.card ι; let n : ℕ := Fintype.card κ; let d : ℕ := Fintype.card δ
    ∃ Δ > 0, ∀ η : ℝ,
      (1 + 3 * ε * (1 + Real.log (3 * (m : ℝ) * (d : ℝ) + 1))) / Δ ≤ η →
      matrixL1Norm (motEntropicOptPlan C r c V W ε η - PStar) ≤
        6 * (m : ℝ) * (n : ℝ) * (1 + 3 * ε) *
          Real.exp ((-η * Δ + 3 * ε * Real.log (3 * (m : ℝ) * (d : ℝ) + 1)) / (1 + 3 * ε)) := by
  intro PStar m n d
  have hspec := Classical.choose_spec huniq
  have hPStar_mem : PStar ∈ motApproxFeasible r c V W ε := hspec.1.1
  have hPStar_min : IsMinOn (matrixDot C) (motApproxFeasible r c V W ε) PStar := hspec.1.2
  have hι : Nonempty ι := nonempty_of_sum_eq_one hr_sum
  have hκ : Nonempty κ := nonempty_of_sum_eq_one hc_sum
  have hmn_ge : (1 : ℝ) ≤ (m : ℝ) * (n : ℝ) := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos; nlinarith
  have hlog_nn : 0 ≤ Real.log (3 * (m : ℝ) * (d : ℝ) + 1) :=
    Real.log_nonneg (by linarith [show (0 : ℝ) ≤ 3 * (m : ℝ) * (d : ℝ) by positivity])
  have hnum_ge : 1 ≤ 1 + 3 * ε * (1 + Real.log (3 * (m : ℝ) * (d : ℝ) + 1)) := by
    linarith [show 0 ≤ 3 * ε * (1 + Real.log (3 * (m : ℝ) * (d : ℝ) + 1)) by positivity]
  let Q_feas := LinearProgramming.entropicLpFeasible (motConstraintMatrix V) (motRhs r c W ε)
  have hQ_ne : Q_feas.Nonempty := ⟨_, packMotVar_approx_mem_slack hPStar_mem⟩
  have hSlack_ne : (motSlackFeasible r c V W ε).Nonempty :=
    let ⟨z₀, hz₀⟩ := hQ_ne; ⟨unpackMotVar z₀, mem_entropicLpFeasible_motConstraintMatrix_iff.mp hz₀⟩
  obtain ⟨V_Q, hV_Q_ext, hV_Q_conv⟩ := exists_finset_extremePoints_motSlackFeasible r c V W ε
  have hV_Q_ne : V_Q.Nonempty := by
    by_contra hne; rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.coe_empty,
      convexHull_empty] at hV_Q_conv
    obtain ⟨z₀, hz₀⟩ := hQ_ne; dsimp only [Q_feas] at hz₀; rw [← hV_Q_conv] at hz₀; exact hz₀
  have hV_Q_sub : ∀ v ∈ V_Q, v ∈ Q_feas := fun v hv ↦
    extremePoints_subset (by rw [← hV_Q_ext]; exact hv)
  have hV_Q_nn : ∀ v ∈ V_Q, ∀ a, 0 ≤ v a := fun v hv a ↦
    (LinearProgramming.mem_entropicLpFeasible_iff.mp (hV_Q_sub v hv)).1 a
  have hR₁_pos : (0 : ℝ) < 1 + 3 * ε := by positivity
  have hR₁ : ∀ v ∈ V_Q, ∑ a, v a ≤ 1 + 3 * ε := fun v hv ↦
    (motSlackFeasible_l1_bound hr_sum (hV_Q_sub v hv)).2.2.2
  have hvalStar : matrixDot C PStar = LinearProgramming.lpOptVal V_Q hV_Q_ne (motCost C) := by
    obtain ⟨v₀, hv₀⟩ := LinearProgramming.lpOptVertices_nonempty V_Q hV_Q_ne (motCost C)
    have hv₀_feas : v₀ ∈ Q_feas := hV_Q_sub v₀ (LinearProgramming.mem_lpOptVertices.mp hv₀).1
    have h1 : matrixDot C PStar ≤ LinearProgramming.lpOptVal V_Q hV_Q_ne (motCost C) := by
      rw [← (LinearProgramming.mem_lpOptVertices.mp hv₀).2, sum_motCost_mul]
      exact hPStar_min (unpackMotVar_fst_mem_motApproxFeasible hv₀_feas)
    have h2 : LinearProgramming.lpOptVal V_Q hV_Q_ne (motCost C) ≤ matrixDot C PStar := by
      have hzP := packMotVar_approx_mem_slack hPStar_mem; rw [← hV_Q_conv] at hzP
      have hle := LinearProgramming.lpOptVal_le_of_mem_convexHull (V := V_Q) (hV := hV_Q_ne)
        (c := motCost C) hzP
      rwa [sum_motCost_mul, unpackMotVar_packMotVar] at hle
    exact le_antisymm h1 h2
  have optFace_eq_PStar : ∀ z ∈ convexHull ℝ (LinearProgramming.lpOptVertices V_Q hV_Q_ne
      (motCost C) : Set (MotVar ι κ δ → ℝ)), (unpackMotVar z).1 = PStar := by
    intro z hz
    have hz_feas : z ∈ Q_feas := by
      dsimp only [Q_feas]; rw [← hV_Q_conv]
      exact convexHull_mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)) hz
    have hval_z : matrixDot C (unpackMotVar z).1 = matrixDot C PStar := by
      rw [← sum_motCost_mul, sum_motCost_eq_lpOptVal hV_Q_ne C hz, ← hvalStar]
    exact hspec.2 _ ⟨unpackMotVar_fst_mem_motApproxFeasible hz_feas, fun Q hQ ↦
      hval_z.trans_le (hPStar_min hQ)⟩
  by_cases hno : (LinearProgramming.lpNonOptVertices V_Q hV_Q_ne (motCost C)).Nonempty
  · have hQ_comp := isCompact_entropicLpFeasible_motConstraintMatrix r c V W ε
    obtain ⟨xMax, _, hxMax⟩ :=
      hQ_comp.exists_isMaxOn hQ_ne LinearProgramming.continuous_lpNegEntropy.continuousOn
    obtain ⟨xMin, hxMin_mem, hxMin⟩ :=
      hQ_comp.exists_isMinOn hQ_ne LinearProgramming.continuous_lpNegEntropy.continuousOn
    let R_H : ℝ := LinearProgramming.lpNegEntropy xMax - LinearProgramming.lpNegEntropy xMin
    have hR_H_nn : 0 ≤ R_H := sub_nonneg.mpr (hxMax hxMin_mem)
    have hR_H : ∀ x ∈ convexHull ℝ (V_Q : Set (MotVar ι κ δ → ℝ)),
        ∀ y ∈ convexHull ℝ (V_Q : Set (MotVar ι κ δ → ℝ)),
        LinearProgramming.lpNegEntropy x - LinearProgramming.lpNegEntropy y ≤ R_H := by
      intro x hx y hy; rw [hV_Q_conv] at hx hy; exact sub_le_sub (hxMax hx) (hxMin hy)
    let Δ_Q : ℝ := LinearProgramming.lpVertexGap V_Q hV_Q_ne (motCost C) hno
    have hΔ_Q_pos : 0 < Δ_Q := LinearProgramming.lpVertexGap_pos V_Q hV_Q_ne (motCost C) hno
    let Δ : ℝ := Δ_Q / (1 + R_H)
    have hΔ_pos : 0 < Δ := div_pos hΔ_Q_pos (by linarith)
    refine ⟨Δ, hΔ_pos, fun η hη_lb ↦ ?_⟩
    have h1Δ : 1 / Δ ≤ η := (div_le_div_of_nonneg_right hnum_ge hΔ_pos.le).trans hη_lb
    have hηΔ : 1 ≤ η * Δ := (div_le_iff₀ hΔ_pos).mp h1Δ
    have hη_pos : 0 < η := lt_of_lt_of_le (div_pos zero_lt_one hΔ_pos) h1Δ
    let z_η := motEntropicOpt C r c V W ε η
    obtain ⟨hz_feas, hz_min⟩ := motEntropicOpt_spec (C := C) hSlack_ne hη_pos
    have hz_min' : IsMinOn (LinearProgramming.lpEntropicObj (motCost C) η)
        (convexHull ℝ (V_Q : Set (MotVar ι κ δ → ℝ))) z_η := by
      rw [hV_Q_conv]; intro y hy; simpa only [← motEntropicObj_eq_lpEntropicObj] using hz_min hy
    obtain ⟨z', hz'_face, hz'_dist⟩ := LinearProgramming.entropicLP_l1_dist_to_optFace_le
      hV_Q_ne hV_Q_nn (motCost C) hR₁_pos hR₁ hR_H
      (fun _ hv hne ↦ LinearProgramming.lpOptVal_add_lpVertexGap_le V_Q hV_Q_ne (motCost C) hno
        (LinearProgramming.mem_lpNonOptVertices.mpr ⟨hv, hne⟩))
      hη_pos (by rw [hV_Q_conv]; exact hz_feas) hz_min'
    have hdist : matrixL1Norm (motEntropicOptPlan C r c V W ε η - PStar) ≤
        2 * (1 + 3 * ε) * Real.exp (1 + (-η * Δ_Q + R_H) / (1 + 3 * ε)) := by
      rw [motEntropicOptPlan_def, ← optFace_eq_PStar z' hz'_face]
      exact (matrixL1Norm_plan_sub_le_sum_motVar z_η z').trans
        (hz'_dist.trans_eq (by congr 2; ring))
    have hexp_le : (-η * Δ_Q + R_H) / (1 + 3 * ε) ≤
        (-η * Δ + 3 * ε * Real.log (3 * (m : ℝ) * (d : ℝ) + 1)) / (1 + 3 * ε) := by
      refine div_le_div_of_nonneg_right ?_ hR₁_pos.le
      have hgap : Δ_Q - Δ = Δ * R_H := by
        dsimp [Δ]; field_simp [show 1 + R_H ≠ 0 by linarith]; ring
      have hRH_le : R_H ≤ η * (Δ_Q - Δ) := by
        rw [hgap, ← mul_assoc]; exact le_mul_of_one_le_left hR_H_nn hηΔ
      linarith [show 0 ≤ 3 * ε * Real.log (3 * (m : ℝ) * (d : ℝ) + 1) by positivity]
    have he1 : 2 * Real.exp 1 ≤ 6 := by linarith [exp_one_le_three]
    have hcoeff : 2 * Real.exp 1 * (1 + 3 * ε) ≤ 6 * (m : ℝ) * (n : ℝ) * (1 + 3 * ε) := by
      have h6 : 6 * (1 : ℝ) ≤ 6 * ((m : ℝ) * (n : ℝ)) := by nlinarith
      nlinarith
    calc matrixL1Norm (motEntropicOptPlan C r c V W ε η - PStar)
        ≤ 2 * (1 + 3 * ε) * Real.exp (1 + (-η * Δ_Q + R_H) / (1 + 3 * ε)) := hdist
      _ = 2 * Real.exp 1 * (1 + 3 * ε) * Real.exp ((-η * Δ_Q + R_H) / (1 + 3 * ε)) := by
          rw [Real.exp_add]; ring
      _ ≤ 6 * (m : ℝ) * (n : ℝ) * (1 + 3 * ε) *
            Real.exp ((-η * Δ + 3 * ε * Real.log (3 * (m : ℝ) * (d : ℝ) + 1)) / (1 + 3 * ε)) :=
          mul_le_mul hcoeff (Real.exp_le_exp.mpr hexp_le) (by positivity) (by positivity)
  · refine ⟨1, zero_lt_one, fun η hη_lb ↦ ?_⟩
    have hη_pos : 0 < η := lt_of_lt_of_le zero_lt_one (hnum_ge.trans (by simpa using hη_lb))
    let z_η := motEntropicOpt C r c V W ε η
    have hz_conv : z_η ∈ convexHull ℝ (V_Q : Set (MotVar ι κ δ → ℝ)) := by
      rw [hV_Q_conv]; exact (motEntropicOpt_spec (C := C) hSlack_ne hη_pos).1
    have hz_face : z_η ∈ convexHull ℝ (LinearProgramming.lpOptVertices V_Q hV_Q_ne
        (motCost C) : Set (MotVar ι κ δ → ℝ)) := by
      rcases LinearProgramming.exists_opt_nonOpt_split_of_mem_convexHull hV_Q_ne (motCost C)
          hz_conv with hface | ⟨_, _, _, _, _, zN, hzN, _⟩
      · exact hface
      · exfalso
        rw [Finset.not_nonempty_iff_eq_empty.mp hno, Finset.coe_empty, convexHull_empty] at hzN
        exact hzN
    rw [motEntropicOptPlan_def, optFace_eq_PStar z_η hz_face, sub_self, matrixL1Norm_zero]
    positivity
/-- **Exponential Convergence of Entropic MOT** (`\label{thm: exp convergence OT}`,
lines 256–261). -/
theorem thm_exp_convergence_OT {ι δ : Type*} [Fintype ι] [Fintype δ]
    (C : Matrix ι ι ℝ) (r c : ι → ℝ) (V W : Matrix ι δ ℝ) {ε : ℝ}
    (hr_sum : ∑ i, r i = 1) (hc_sum : ∑ j, c j = 1) (hε : 0 < ε)
    (huniq : ∃! PStar, PStar ∈ motApproxFeasible r c V W ε ∧
      IsMinOn (matrixDot C) (motApproxFeasible r c V W ε) PStar) :
    let PStar := Classical.choose huniq
    let n : ℕ := Fintype.card ι; let d : ℕ := Fintype.card δ
    ∃ Δ > 0, ∀ η : ℝ,
      (1 + 3 * ε * (1 + Real.log (3 * (n : ℝ) * (d : ℝ) + 1))) / Δ ≤ η →
      matrixL1Norm (motEntropicOptPlan C r c V W ε η - PStar) ≤
        6 * (n : ℝ) ^ 2 * (1 + 3 * ε) *
          Real.exp ((-η * Δ + 3 * ε * Real.log (3 * (n : ℝ) * (d : ℝ) + 1)) / (1 + 3 * ε)) := by
  simpa only [sq, mul_assoc] using thm_exp_convergence_OT_rect C r c V W hr_sum hc_sum hε huniq
/-- Corollary of `thm_exp_convergence_OT` assuming uniqueness on `motApproxExtFeasible`
(`eqn: LP correct equivalent form`) via `isMinOn_motApproxFeasible_iff`. -/
theorem thm_exp_convergence_OT_of_ext {ι δ : Type*} [Fintype ι] [Fintype δ]
    (C : Matrix ι ι ℝ) (r c : ι → ℝ) (V W : Matrix ι δ ℝ) {ε : ℝ}
    (hr_sum : ∑ i, r i = 1) (hc_sum : ∑ j, c j = 1) (hε : 0 < ε)
    (huniq_ext : ∃! p : Matrix ι ι ℝ × Matrix ι δ ℝ, p ∈ motApproxExtFeasible r c V W ε ∧
      IsMinOn (fun q : Matrix ι ι ℝ × Matrix ι δ ℝ ↦ matrixDot C q.1)
        (motApproxExtFeasible r c V W ε) p) :
    let PStar := (Classical.choose huniq_ext).1
    let n : ℕ := Fintype.card ι; let d : ℕ := Fintype.card δ
    ∃ Δ > 0, ∀ η : ℝ,
      (1 + 3 * ε * (1 + Real.log (3 * (n : ℝ) * (d : ℝ) + 1))) / Δ ≤ η →
      matrixL1Norm (motEntropicOptPlan C r c V W ε η - PStar) ≤
        6 * (n : ℝ) ^ 2 * (1 + 3 * ε) *
          Real.exp ((-η * Δ + 3 * ε * Real.log (3 * (n : ℝ) * (d : ℝ) + 1)) / (1 + 3 * ε)) := by
  have hspec := Classical.choose_spec huniq_ext
  have hPStar : (Classical.choose huniq_ext).1 ∈ motApproxFeasible r c V W ε ∧
      IsMinOn (matrixDot C) (motApproxFeasible r c V W ε) (Classical.choose huniq_ext).1 :=
    isMinOn_motApproxFeasible_iff.mpr ⟨(Classical.choose huniq_ext).2, hspec.1.1, hspec.1.2⟩
  have huniq : ∃! PStar, PStar ∈ motApproxFeasible r c V W ε ∧
      IsMinOn (matrixDot C) (motApproxFeasible r c V W ε) PStar :=
    ⟨(Classical.choose huniq_ext).1, hPStar, fun Q hQ ↦
      let ⟨E, hQE, hQmin⟩ := isMinOn_motApproxFeasible_iff.mp hQ
      congrArg Prod.fst (hspec.2 (Q, E) ⟨hQE, hQmin⟩)⟩
  have hPeq : Classical.choose huniq = (Classical.choose huniq_ext).1 :=
    ((Classical.choose_spec huniq).2 (Classical.choose huniq_ext).1 hPStar).symm
  simpa only [hPeq] using thm_exp_convergence_OT C r c V W hr_sum hc_sum hε huniq
end ExponentialConvergence

/-! ### 4. Basic-Solution Sparsity and Approximate Sparsity (`line 430`) -/
section BasicSolutionSparsity
section ExtremeSparsity
variable {ι κ δ : Type*} [Fintype ι] [Fintype κ] [Fintype δ]
private def setRC (i₀ : ι) : Set (Module.Dual ℝ (Matrix ι κ ℝ)) :=
  (matRowSumDual (κ := κ) '' {i : ι | i ≠ i₀}) ∪ Set.range (matColSumDual (ι := ι))
private noncomputable def spanRC (i₀ : ι) : Submodule ℝ (Module.Dual ℝ (Matrix ι κ ℝ)) :=
  Submodule.span ℝ (setRC (κ := κ) i₀)
private lemma matRowSumDual_mem_spanRC (i₀ i : ι) : matRowSumDual (κ := κ) i ∈ spanRC i₀ := by
  classical
  by_cases hi : i = i₀
  · subst hi
    have hrel : matRowSumDual (κ := κ) i =
        (∑ j : κ, matColSumDual j) - ∑ i' ∈ Finset.univ.erase i, matRowSumDual i' := by
      ext A; simp only [LinearMap.sub_apply, LinearMap.coe_sum, Finset.sum_apply,
        matRowSumDual_apply, matColSumDual_apply]
      rw [Finset.sum_comm]
      linarith [Finset.add_sum_erase Finset.univ (fun i' ↦ ∑ j : κ, A i' j) (Finset.mem_univ i)]
    rw [hrel]
    exact Submodule.sub_mem _
      (Submodule.sum_mem _ fun j _ ↦ Submodule.subset_span (Or.inr ⟨j, rfl⟩))
      (Submodule.sum_mem _ fun i' hi' ↦ Submodule.subset_span
        (Or.inl ⟨i', (Finset.mem_erase.mp hi').1, rfl⟩))
  · exact Submodule.subset_span (Or.inl ⟨i, hi, rfl⟩)
private lemma matColSumDual_mem_spanRC (i₀ : ι) (j : κ) : matColSumDual (ι := ι) j ∈ spanRC i₀ :=
  Submodule.subset_span (Or.inr ⟨j, rfl⟩)
private lemma setRC_eq_coe [DecidableEq ι] [DecidableEq (Module.Dual ℝ (Matrix ι κ ℝ))] (i₀ : ι) :
    setRC (κ := κ) i₀ = (((Finset.univ.erase i₀).image (matRowSumDual (κ := κ)) ∪
      Finset.univ.image (matColSumDual (ι := ι)) : Finset _) : Set _) := by ext f; simp [setRC]
private lemma card_finsetRC_le [DecidableEq ι] [DecidableEq (Module.Dual ℝ (Matrix ι κ ℝ))]
    [Nonempty ι] (i₀ : ι) :
    ((Finset.univ.erase i₀).image (matRowSumDual (κ := κ)) ∪
      Finset.univ.image (matColSumDual (ι := ι))).card ≤ Fintype.card ι + Fintype.card κ - 1 := by
  have h1 : ((Finset.univ.erase i₀).image (matRowSumDual (κ := κ))).card ≤ Fintype.card ι - 1 :=
    Finset.card_image_le.trans (by rw [Finset.card_erase_of_mem (Finset.mem_univ i₀),
      Finset.card_univ])
  have h2 : (Finset.univ.image (matColSumDual (ι := ι) (κ := κ))).card ≤ Fintype.card κ :=
    Finset.card_image_le.trans (by rw [Finset.card_univ])
  have hpos : 1 ≤ Fintype.card ι := Fintype.card_pos
  exact (Finset.card_union_le _ _).trans ((add_le_add h1 h2).trans_eq (by omega))
/-- **Basic-Solution Sparsity when the $\ell_1$-Constraint is Slack**: any extreme point `P` of
`motApproxFeasible r c V W ε` satisfying `‖P * V - W‖₁ < ε` has `P.nnz ≤ |ι| + |κ| - 1`. -/
theorem mot_extremePoint_nnz_le_of_lt [Nonempty ι] {r : ι → ℝ} {c : κ → ℝ}
    {V : Matrix κ δ ℝ} {W : Matrix ι δ ℝ} {ε : ℝ} {P : Matrix ι κ ℝ}
    (hP : P ∈ (motApproxFeasible r c V W ε).extremePoints ℝ)
    (hlt : matrixL1Norm (P * V - W) < ε) :
    P.nnz ≤ Fintype.card ι + Fintype.card κ - 1 := by
  classical
  let i₀ : ι := Classical.arbitrary ι
  have hP_poly : P ∈ (TauCeti.polyhedron (motApproxPolyFun V)
      (motApproxPolyRhs r c W ε)).extremePoints ℝ := by rwa [polyhedron_motApproxPolyFun_eq]
  have hnnz : P.nnz ≤ Module.finrank ℝ (spanRC (κ := κ) i₀) := by
    refine LinearProgramming.nnz_le_finrank_of_extremePoint_polyhedron
      (spanRC (κ := κ) i₀) hP_poly fun idx hidx ↦ ?_
    rw [TauCeti.mem_activeSet] at hidx
    rcases idx with ⟨i, j⟩ | i | i | j | j | s
    · left; intro w hw; simpa using hw i j (by simpa using hidx)
    · exact Or.inr (matRowSumDual_mem_spanRC i₀ i)
    · exact Or.inr (neg_mem (matRowSumDual_mem_spanRC i₀ i))
    · exact Or.inr (matColSumDual_mem_spanRC i₀ j)
    · exact Or.inr (neg_mem (matColSumDual_mem_spanRC i₀ j))
    · exfalso; simp only [motApproxPolyFun_sign, motApproxPolyRhs_sign, neg_inj] at hidx
      linarith [sign_sum_mul_le_matrixL1Norm (P * V - W) s, sign_sum_sub_eq s (P * V) W]
  rw [spanRC, setRC_eq_coe] at hnnz
  exact hnnz.trans ((finrank_span_finset_le_card _).trans (card_finsetRC_le i₀))
/-- **Basic-Solution Sparsity Bound** (`line 430`): any extreme point `P` of
`motApproxFeasible r c V W ε` has `P.nnz ≤ |ι| + |κ| - 1 + |ι| * |δ|` (`2 * n - 1 + n * d`
when `κ = ι`). -/
theorem mot_extremePoint_nnz_le [Nonempty ι] {r : ι → ℝ} {c : κ → ℝ}
    {V : Matrix κ δ ℝ} {W : Matrix ι δ ℝ} {ε : ℝ} {P : Matrix ι κ ℝ}
    (hP : P ∈ (motApproxFeasible r c V W ε).extremePoints ℝ) :
    P.nnz ≤ Fintype.card ι + Fintype.card κ - 1 + Fintype.card ι * Fintype.card δ := by
  classical
  let i₀ : ι := Classical.arbitrary ι
  let S_rc : Finset (Module.Dual ℝ (Matrix ι κ ℝ)) :=
    (Finset.univ.erase i₀).image matRowSumDual ∪ Finset.univ.image matColSumDual
  let S_l1 : Finset (Module.Dual ℝ (Matrix ι κ ℝ)) :=
    Finset.univ.image fun p : ι × δ ↦ matMulEntryDual V p.1 p.2
  let S_all : Finset (Module.Dual ℝ (Matrix ι κ ℝ)) := S_rc ∪ S_l1
  let S₀ : Submodule ℝ (Module.Dual ℝ (Matrix ι κ ℝ)) := Submodule.span ℝ (S_all : Set _)
  have hrc_sub : spanRC (κ := κ) i₀ ≤ S₀ := by
    rw [spanRC, setRC_eq_coe]
    exact Submodule.span_mono (Finset.coe_subset.mpr Finset.subset_union_left)
  have hP_poly : P ∈ (TauCeti.polyhedron (motApproxPolyFun V)
      (motApproxPolyRhs r c W ε)).extremePoints ℝ := by rwa [polyhedron_motApproxPolyFun_eq]
  have hnnz : P.nnz ≤ Module.finrank ℝ S₀ := by
    refine LinearProgramming.nnz_le_finrank_of_extremePoint_polyhedron S₀ hP_poly fun idx hidx ↦ ?_
    rw [TauCeti.mem_activeSet] at hidx
    rcases idx with ⟨i, j⟩ | i | i | j | j | s
    · left; intro w hw; simpa using hw i j (by simpa using hidx)
    · exact Or.inr (hrc_sub (matRowSumDual_mem_spanRC i₀ i))
    · exact Or.inr (neg_mem (hrc_sub (matRowSumDual_mem_spanRC i₀ i)))
    · exact Or.inr (hrc_sub (matColSumDual_mem_spanRC i₀ j))
    · exact Or.inr (neg_mem (hrc_sub (matColSumDual_mem_spanRC i₀ j)))
    · right
      rw [show motApproxPolyFun V (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr s))))) =
        matSignMulDual V s from rfl]
      exact neg_mem (Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun k _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.mpr
          (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(i, k), Finset.mem_univ _, rfl⟩)))))
  have hl1 : S_l1.card ≤ Fintype.card ι * Fintype.card δ :=
    Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_prod])
  exact hnnz.trans ((finrank_span_finset_le_card S_all).trans
    ((Finset.card_union_le _ _).trans (add_le_add (card_finsetRC_le i₀) hl1)))
/-- **Basic-Solution Sparsity of the Unique Optimal Plan** (`line 430`). -/
theorem mot_unique_opt_nnz_le [Nonempty ι] {C : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
    {V : Matrix κ δ ℝ} {W : Matrix ι δ ℝ} {ε : ℝ} {PStar : Matrix ι κ ℝ}
    (hPStar_mem : PStar ∈ motApproxFeasible r c V W ε)
    (hPStar_min : IsMinOn (matrixDot C) (motApproxFeasible r c V W ε) PStar)
    (hPStar_uniq : ∀ Q ∈ motApproxFeasible r c V W ε,
      IsMinOn (matrixDot C) (motApproxFeasible r c V W ε) Q → Q = PStar) :
    PStar.nnz ≤ Fintype.card ι + Fintype.card κ - 1 + Fintype.card ι * Fintype.card δ := by
  let ℓ : Module.Dual ℝ (Matrix ι κ ℝ) :=
    { toFun := matrixDot C, map_add' := matrixDot_add_right C
      map_smul' := fun a A ↦ matrixDot_smul_right a C A }
  exact mot_extremePoint_nnz_le (LinearProgramming.mem_extremePoints_of_unique_isMinOn
    (ℓ := ℓ) hPStar_mem hPStar_min hPStar_uniq)
end ExtremeSparsity

section ApproxSparsity
/-- **Approximate Sparsity of $P^\star_\eta$** (`line 430`). -/
theorem mot_entropic_opt_approx_sparse {ι δ : Type*} [Fintype ι] [Fintype δ]
    (C : Matrix ι ι ℝ) (r c : ι → ℝ) (V W : Matrix ι δ ℝ) {ε : ℝ}
    (hr_sum : ∑ i, r i = 1) (hc_sum : ∑ j, c j = 1) (hε : 0 < ε)
    (huniq : ∃! PStar, PStar ∈ motApproxFeasible r c V W ε ∧
      IsMinOn (matrixDot C) (motApproxFeasible r c V W ε) PStar) :
    let n : ℕ := Fintype.card ι; let d : ℕ := Fintype.card δ
    ∃ Δ > 0, ∀ η : ℝ,
      (1 + 3 * ε * (1 + Real.log (3 * (n : ℝ) * (d : ℝ) + 1))) / Δ ≤ η →
      IsApproxSparse (motEntropicOptPlan C r c V W ε η)
        ((2 * (n : ℝ) - 1 + (n : ℝ) * (d : ℝ)) / ((n : ℝ) ^ 2))
        (6 * (n : ℝ) ^ 2 * (1 + 3 * ε) *
          Real.exp ((-η * Δ + 3 * ε * Real.log (3 * (n : ℝ) * (d : ℝ) + 1)) / (1 + 3 * ε))) := by
  intro n d
  have hι : Nonempty ι := nonempty_of_sum_eq_one hr_sum
  have hspec := Classical.choose_spec huniq; let PStar := Classical.choose huniq
  have hnnz : PStar.nnz ≤ 2 * n - 1 + n * d := by
    have h1 := mot_unique_opt_nnz_le hspec.1.1 hspec.1.2 (fun Q hQ hQmin ↦ hspec.2 Q ⟨hQ, hQmin⟩)
    dsimp only [PStar, n, d]; omega
  have h2n : 1 ≤ 2 * n := by have := Fintype.card_pos (α := ι); omega
  have hsp : matrixSparsity PStar ≤ (2 * (n : ℝ) - 1 + (n : ℝ) * (d : ℝ)) / ((n : ℝ) ^ 2) := by
    rw [matrixSparsity_def, ← sq]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hcast : (PStar.nnz : ℝ) ≤ ((2 * n - 1 + n * d : ℕ) : ℝ) := by exact_mod_cast hnnz
    have heq : ((2 * n - 1 + n * d : ℕ) : ℝ) = 2 * (n : ℝ) - 1 + (n : ℝ) * (d : ℝ) := by
      push_cast [h2n]; ring
    linarith
  obtain ⟨Δ, hΔ, hconv⟩ := thm_exp_convergence_OT C r c V W hr_sum hc_sum hε huniq
  exact ⟨Δ, hΔ, fun η hη ↦ (isApproxSparse_iff).mpr ⟨PStar, hsp, hconv η hη⟩⟩
end ApproxSparsity
end BasicSolutionSparsity

/-! ### 5. Joint Non-Vacuity Witness on `Fin 2` -/
section Witness
/-- **Joint Non-Vacuity Witness on `Fin 2`**: verifies exact MOT infeasibility, strict slack
feasibility, unique LP optimality on both `motApproxFeasible` and `motApproxExtFeasible` with
active $\ell_1$ bound `‖PStar * V - W‖₁ = ε`, basic-solution sparsity `PStar.nnz = 2`,
`thm_exp_convergence_OT`, and `mot_entropic_opt_approx_sparse`. -/
theorem mot_stability_fin_two_witness :
    let r : Fin 2 → ℝ := ![1 / 2, 1 / 2]; let c : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let V : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun j _ ↦ if j = 0 then 0 else 1
    let W : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 / 8 else 1 / 4
    let ε : ℝ := 3 / 8; let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
    let PStar : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1 / 2, 0], ![0, 1 / 2]]
    let EStar : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 / 8 else 1 / 4
    motExactFeasible r c V W = ∅ ∧
      (LinearProgramming.entropicLpStrictFeasible (motConstraintMatrix V)
        (motRhs r c W ε)).Nonempty ∧ (PStar, EStar) ∈ motApproxExtFeasible r c V W ε ∧
      PStar ∈ motApproxFeasible r c V W ε ∧
      (∃! p : Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 1) ℝ,
        p ∈ motApproxExtFeasible r c V W ε ∧
          IsMinOn (fun q ↦ matrixDot C q.1) (motApproxExtFeasible r c V W ε) p) ∧
      (∃! P, P ∈ motApproxFeasible r c V W ε ∧
        IsMinOn (matrixDot C) (motApproxFeasible r c V W ε) P) ∧ PStar.nnz = 2 ∧
      PStar.nnz ≤ 2 * Fintype.card (Fin 2) - 1 + Fintype.card (Fin 2) * Fintype.card (Fin 1) ∧
      (∃ Δ > 0, ∀ η : ℝ,
        (1 + 3 * ε * (1 + Real.log (3 * (2 : ℝ) * (1 : ℝ) + 1))) / Δ ≤ η →
        matrixL1Norm (motEntropicOptPlan C r c V W ε η - PStar) ≤
          6 * (2 : ℝ) ^ 2 * (1 + 3 * ε) *
            Real.exp ((-η * Δ + 3 * ε * Real.log (3 * (2 : ℝ) * (1 : ℝ) + 1)) / (1 + 3 * ε)) ∧
        IsApproxSparse (motEntropicOptPlan C r c V W ε η)
          ((2 * (2 : ℝ) - 1 + (2 : ℝ) * (1 : ℝ)) / ((2 : ℝ) ^ 2))
          (6 * (2 : ℝ) ^ 2 * (1 + 3 * ε) *
            Real.exp ((-η * Δ + 3 * ε * Real.log (3 * (2 : ℝ) * (1 : ℝ) + 1)) / (1 + 3 * ε)))) := by
  intro r c V W ε C PStar EStar
  have hr_sum : ∑ i, r i = 1 := by simp [r, Fin.sum_univ_two]; norm_num
  have hc_sum : ∑ j, c j = 1 := by simp [c, Fin.sum_univ_two]; norm_num
  have hε : 0 < ε := by norm_num [ε]
  have hexact : motExactFeasible r c V W = ∅ :=
    motExactFeasible_eq_empty_of_barycenter_ne (v := fun j k ↦ V j k)
      (w := fun i k ↦ (r i)⁻¹ * W i k) (fun _ _ ↦ rfl)
      (fun i k ↦ by fin_cases i <;> fin_cases k <;> simp [r, W])
      ⟨0, by simp [r, c, V, W, Fin.sum_univ_two]; norm_num⟩
  let Q₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3 / 8, 1 / 8], ![1 / 8, 3 / 8]]
  have hstrict : (LinearProgramming.entropicLpStrictFeasible (motConstraintMatrix V)
      (motRhs r c W ε)).Nonempty := exists_entropicLpStrictFeasible_motConstraintMatrix_of_pos
    ⟨Q₀, fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [Q₀],
     (Matrix.hasMarginals_def _ _ _).mpr
       ⟨fun i ↦ by fin_cases i <;> simp [Q₀, r, Fin.sum_univ_two] <;> norm_num,
        fun j ↦ by fin_cases j <;> simp [Q₀, c, Fin.sum_univ_two] <;> norm_num⟩,
     by simp only [matrixL1Norm_def, Fin.sum_univ_two, Fin.sum_univ_one, Matrix.sub_apply,
          Matrix.mul_apply, Q₀, V, W, ε]; norm_num⟩
  have hPStar_mem : PStar ∈ motApproxFeasible r c V W ε := mem_motApproxFeasible_iff.mpr
    ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [PStar],
     (Matrix.hasMarginals_def _ _ _).mpr
       ⟨fun i ↦ by fin_cases i <;> simp [PStar, r, Fin.sum_univ_two],
        fun j ↦ by fin_cases j <;> simp [PStar, c, Fin.sum_univ_two]⟩,
     by simp only [matrixL1Norm_def, Fin.sum_univ_two, Fin.sum_univ_one, Matrix.sub_apply,
          Matrix.mul_apply, PStar, V, W, ε]; norm_num⟩
  have hdot_PStar : matrixDot C PStar = 0 := by simp [matrixDot_def, Fin.sum_univ_two, C, PStar]
  have hPStar_min : IsMinOn (matrixDot C) (motApproxFeasible r c V W ε) PStar := fun P hP ↦ by
    have hnn := (mem_motApproxFeasible_iff.mp hP).1
    change matrixDot C PStar ≤ matrixDot C P
    simp only [hdot_PStar, matrixDot_def, Fin.sum_univ_two, C, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, one_mul, zero_add, add_zero]
    exact add_nonneg (hnn 0 1) (hnn 1 0)
  have hPStar_uniq : ∀ Q ∈ motApproxFeasible r c V W ε,
      IsMinOn (matrixDot C) (motApproxFeasible r c V W ε) Q → Q = PStar := by
    intro Q hQ hQmin
    have hle : matrixDot C Q ≤ 0 := by simpa [hdot_PStar] using hQmin hPStar_mem
    obtain ⟨hQ0, hQmarg, _⟩ := mem_motApproxFeasible_iff.mp hQ
    have hdotQ : matrixDot C Q = Q 0 1 + Q 1 0 := by simp [matrixDot_def, Fin.sum_univ_two, C]
    have h01 : Q 0 1 = 0 := by linarith [hQ0 0 1, hQ0 1 0]
    have h10 : Q 1 0 = 0 := by linarith [hQ0 0 1, hQ0 1 0]
    have hr0 := ((Matrix.hasMarginals_def _ _ _).mp hQmarg).1 0
    have hr1 := ((Matrix.hasMarginals_def _ _ _).mp hQmarg).1 1
    simp only [Fin.sum_univ_two, r, Matrix.cons_val_zero, Matrix.cons_val_one] at hr0 hr1
    ext i j; fin_cases i <;> fin_cases j <;> simp [PStar, h01, h10] <;> linarith
  have huniq : ∃! P, P ∈ motApproxFeasible r c V W ε ∧
      IsMinOn (matrixDot C) (motApproxFeasible r c V W ε) P :=
    ⟨PStar, ⟨hPStar_mem, hPStar_min⟩, fun Q ⟨hQ, hQmin⟩ ↦ hPStar_uniq Q hQ hQmin⟩
  have hPV00 : (PStar * V) 0 0 = 0 := by
    rw [Matrix.mul_apply, Fin.sum_univ_two]; norm_num [PStar, V]
  have hPV10 : (PStar * V) 1 0 = 1 / 2 := by
    rw [Matrix.mul_apply, Fin.sum_univ_two]; norm_num [PStar, V]
  have hPE : (PStar, EStar) ∈ motApproxExtFeasible r c V W ε := mem_motApproxExtFeasible_iff.mpr
    ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [PStar],
     fun i k ↦ by fin_cases i <;> fin_cases k <;> norm_num [EStar],
     (mem_motApproxFeasible_iff.mp hPStar_mem).2.1,
     by simp [Fin.sum_univ_two, EStar, ε]; norm_num,
     fun i k ↦ by
       have hk : k = 0 := Subsingleton.elim k 0; subst hk; fin_cases i
       · simp [Matrix.sub_apply, hPV00, W, EStar]
       · simp [Matrix.sub_apply, hPV10, W, EStar]; norm_num,
     fun i k ↦ by
       have hk : k = 0 := Subsingleton.elim k 0; subst hk; fin_cases i
       · simp [Matrix.add_apply, Matrix.sub_apply, hPV00, W, EStar]
       · simp [Matrix.add_apply, Matrix.sub_apply, hPV10, W, EStar]⟩
  have huniq_ext : ∃! p : Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 1) ℝ,
      p ∈ motApproxExtFeasible r c V W ε ∧
        IsMinOn (fun q ↦ matrixDot C q.1) (motApproxExtFeasible r c V W ε) p := by
    refine ⟨(PStar, EStar), ⟨hPE, isMinOn_motApproxExtFeasible_iff.mpr hPStar_min⟩, ?_⟩
    rintro ⟨Q, E⟩ ⟨hQE, hQmin⟩
    have hQ_eq : Q = PStar := hPStar_uniq Q
      (mem_motApproxFeasible_iff_exists_mem_motApproxExtFeasible.mpr ⟨E, hQE⟩)
      (isMinOn_motApproxExtFeasible_iff.mp hQmin)
    subst hQ_eq; obtain ⟨_, _, _, hEsum, hle, hge⟩ := mem_motApproxExtFeasible_iff.mp hQE
    have hE00 : 1 / 8 ≤ E 0 0 := by
      have h := hge 0 0; simp [Matrix.add_apply, Matrix.sub_apply, hPV00, W] at h; linarith
    have hE10 : 1 / 4 ≤ E 1 0 := by
      have h := hle 1 0; simp [Matrix.sub_apply, hPV10, W] at h; linarith
    simp only [Fin.sum_univ_two, Fin.sum_univ_one, ε] at hEsum
    refine Prod.ext rfl (Matrix.ext fun i k ↦ ?_)
    fin_cases i <;> fin_cases k <;> simp [EStar] <;> linarith
  have hPStar_nnz_eq : PStar.nnz = 2 := by
    have hsupp : PStar.supportPattern = {(0, 0), (1, 1)} := by
      ext ⟨i, j⟩; rw [Matrix.mem_supportPattern_iff]; fin_cases i <;> fin_cases j <;> simp [PStar]
    rw [Matrix.nnz_def, hsupp, Set.ncard_pair (by decide)]
  have hP_eq : Classical.choose huniq = PStar :=
    ((Classical.choose_spec huniq).2 PStar ⟨hPStar_mem, hPStar_min⟩).symm
  obtain ⟨Δ, hΔ, hconv⟩ := thm_exp_convergence_OT C r c V W hr_sum hc_sum hε huniq
  rw [hP_eq] at hconv; simp only [Fintype.card_fin, Nat.cast_ofNat, Nat.cast_one] at hconv
  refine ⟨hexact, hstrict, hPE, hPStar_mem, huniq_ext, huniq, hPStar_nnz_eq,
    mot_unique_opt_nnz_le hPStar_mem hPStar_min hPStar_uniq, Δ, hΔ, fun η hη ↦ ?_⟩
  exact ⟨hconv η hη, (isApproxSparse_iff).mpr ⟨PStar,
    by rw [matrixSparsity_def, hPStar_nnz_eq]; norm_num, hconv η hη⟩⟩
end Witness

end Papers.arxiv_2508_17641
