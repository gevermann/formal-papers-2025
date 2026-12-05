module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Burer, Karthik Natarajan, Rick
   Willemsen, "On the Semidefinite Representability of Continuous Quadratic Submodular
   Minimization With Applications to Pricing and Moment Problems", arXiv:2504.03996v3,
   https://arxiv.org/abs/2504.03996. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2504_03996.QSMBVerification

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Pataki Rank Bound, Completely Positive Cone, and Variable Sorting for QSMB

This module formalizes Section 2.2 (`\label{sec:tight}`, lines 517–626) of Burer, Natarajan, and
Willemsen (`arXiv:2504.03996v3`): the bordered rank `borderedRank`, active RLT count
`activeRLTCount`, Pataki's rank bound at extreme points (`pataki_rank_bound`)
and low-rank combinations (`pataki_low_rank_cases`), the completely positive box cone `cpBoxCone`
and homogeneous SDP set `homogSDPSet` with tightness criterion
(`qsmb_sdp_tight_of_mem_cpBoxCone`, and `qsmb_sdp_tight_of_rank_one`), the active inequality
classes
(`IsDiagActive`, `IsSUpperActive`, `IsSLowerActive`), and sorting by `x`
(`exists_sorted_perm_qsmbSDPFeasible`).

Every result is proved `sorry`-free under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2504_03996.borderedRank`: Rank of `borderedMatrix x X`.
- `Papers.arxiv_2504_03996.activeRLTCount`: Number of active RLT inequalities `X i j = x i`.
- `Papers.arxiv_2504_03996.homogUnitBoxCone`: Homogenized unit box `\mathcal{J}`.
- `Papers.arxiv_2504_03996.cpBoxCone`: Completely positive cone `\mathcal{CP}(\mathcal{J})`.
- `Papers.arxiv_2504_03996.homogSDPSet`: Homogeneous SDP set `\mathcal{L}`.
- `Papers.arxiv_2504_03996.IsDiagActive`, `Papers.arxiv_2504_03996.IsSUpperActive`,
  `Papers.arxiv_2504_03996.IsSLowerActive`: Diagonal, strictly upper, and strictly lower active
  RLT inequality predicates.
- `Papers.arxiv_2504_03996.pataki_rank_bound`,
  `Papers.arxiv_2504_03996.pataki_low_rank_cases`: Lemma `\label{lem:pataki}`.
- `Papers.arxiv_2504_03996.cpBoxCone_subset_homogSDPSet`,
  `Papers.arxiv_2504_03996.qsmb_sdp_tight_of_mem_cpBoxCone`,
  `Papers.arxiv_2504_03996.rank_one_mem_cpBoxCone`,
  `Papers.arxiv_2504_03996.qsmb_sdp_tight_of_rank_one`: Lemma `\label{lem:cp}` and rank-1 case.
- `Papers.arxiv_2504_03996.permAction`,
  `Papers.arxiv_2504_03996.exists_sorted_perm_qsmbSDPFeasible`: Coordinate permutations and
  sorting by `x`.
-/

public section

namespace Papers.arxiv_2504_03996

open scoped Matrix

section DefinitionsAndRank

/-- Rank `r(x, X) = rank(borderedMatrix x X)` of the bordered moment matrix. -/
noncomputable def borderedRank {n : ℕ} (x : Fin n → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) : ℕ :=
  (borderedMatrix x X).rank

theorem borderedRank_def {n : ℕ} (x : Fin n → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    borderedRank x X = (borderedMatrix x X).rank := by
  rfl

/-- Since `borderedMatrix x X` has top-left entry `1`, its rank is always at least `1`. -/
theorem one_le_borderedRank {n : ℕ} (x : Fin n → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    1 ≤ borderedRank x X := by
  let e : Fin 1 → Unit ⊕ Fin n := fun _ ↦ Sum.inl ()
  have hsub : (borderedMatrix x X).submatrix e e = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j
    have hi : i = 0 := Fin.fin_one_eq_zero i
    have hj : j = 0 := Fin.fin_one_eq_zero j
    subst hi hj
    simp [e]
  have hle : ((borderedMatrix x X).submatrix e e).rank ≤ (borderedMatrix x X).rank :=
    Matrix.rank_submatrix_le (borderedMatrix x X) e e
  rw [hsub, Matrix.rank_one, Fintype.card_fin] at hle
  exact hle

/-- Full-column-rank factorization `V * Vᵀ = borderedMatrix x X` of a positive semidefinite
bordered matrix, with `Vᵀ.mulVec` surjective and `ker V.mulVecLin = ⊥`. -/
theorem exists_bordered_psd_rank_factor {n : ℕ} {x : Fin n → ℝ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hpsd : (borderedMatrix x X).PosSemidef) :
    let r0 : ℕ := Module.finrank ℝ (LinearMap.range (X - Matrix.vecMulVec x x).mulVecLin)
    ∃ V : Matrix (Unit ⊕ Fin n) (Fin (1 + r0)) ℝ,
      V * Vᵀ = borderedMatrix x X ∧
      Function.Surjective Vᵀ.mulVec ∧
      LinearMap.ker V.mulVecLin = ⊥ := by
  intro r0
  have hY : (X - Matrix.vecMulVec x x).PosSemidef :=
    borderedMatrix_posSemidef_iff_sub_vecMulVec.mp hpsd
  obtain ⟨U, hUU, hkerU, _, hsurjU⟩ := exists_psd_rank_factor hY
  let eUnit : Unit ≃ Fin 1 :=
    { toFun := fun _ ↦ 0
      invFun := fun _ ↦ ()
      left_inv := fun _ ↦ rfl
      right_inv := fun i ↦ (Fin.fin_one_eq_zero i).symm }
  let eCol : Unit ⊕ Fin r0 ≃ Fin (1 + r0) :=
    (Equiv.sumCongr eUnit (Equiv.refl (Fin r0))).trans finSumFinEquiv
  let V0 : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin r0) ℝ :=
    Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) 0 (Matrix.replicateCol Unit x) U
  let V : Matrix (Unit ⊕ Fin n) (Fin (1 + r0)) ℝ := V0.submatrix id eCol.symm
  have hVV : V * Vᵀ = borderedMatrix x X := by
    ext a b
    have hV0_mul : (V * Vᵀ) a b = (V0 * V0ᵀ) a b := by
      simp only [V, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.transpose_apply, id_eq]
      exact eCol.symm.sum_comp fun q ↦ V0 a q * V0 b q
    rw [hV0_mul]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type,
      Fintype.univ_punit, Finset.sum_singleton]
    rcases a with ⟨⟩ | i <;> rcases b with ⟨⟩ | j
    · simp [V0]
    · simp [V0]
    · simp [V0]
    · have hU_ij : (∑ p : Fin r0, U i p * U j p) = (U * Uᵀ) i j := by
        dsimp only [r0]
        simp [Matrix.mul_apply, Matrix.transpose_apply]
      have hX_ij : x i * x j + (X - Matrix.vecMulVec x x) i j = X i j := by
        simp [Matrix.vecMulVec_apply]
      simp only [V0, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.replicateCol_apply, borderedMatrix_apply₂₂]
      rw [hU_ij, hUU, hX_ij]
  have hsurjV : Function.Surjective Vᵀ.mulVec := by
    intro z
    let z0 : Unit ⊕ Fin r0 → ℝ := z ∘ eCol
    let t : ℝ := z0 (Sum.inl ())
    let z' : Fin r0 → ℝ := fun p ↦ z0 (Sum.inr p)
    obtain ⟨v, hv⟩ := hsurjU z'
    let w : Unit ⊕ Fin n → ℝ := Sum.elim (fun _ ↦ t - x ⬝ᵥ v) v
    refine ⟨w, ?_⟩
    have hV0_w : V0ᵀ *ᵥ w = z0 := by
      ext q
      rcases q with ⟨⟩ | p
      · simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
          Fintype.univ_punit, Finset.sum_singleton, w, Sum.elim_inl, Sum.elim_inr, V0,
          Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.one_apply_eq,
          Matrix.replicateCol_apply, one_mul, t]
        have hxv : (∑ i : Fin n, x i * v i) = x ⬝ᵥ v := rfl
        rw [hxv]
        ring
      · have hUp : (∑ i : Fin n, U i p * v i) = (Uᵀ *ᵥ v) p := by
          simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
          Fintype.univ_punit, Finset.sum_singleton, w, Sum.elim_inl, Sum.elim_inr, V0,
          Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
          zero_add]
        rw [hUp, hv]
    ext k
    have hVk : (Vᵀ *ᵥ w) k = (V0ᵀ *ᵥ w) (eCol.symm k) := by
      simp [V, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    rw [hVk, hV0_w]
    simp [z0]
  have hkerV : LinearMap.ker V.mulVecLin = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro α hα
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hα
    let α0 : Unit ⊕ Fin r0 → ℝ := α ∘ eCol
    have hV0α : V0 *ᵥ α0 = 0 := by
      ext a
      have ha := congrFun hα a
      have hsum : (V0 *ᵥ α0) a = (V *ᵥ α) a := by
        simp only [Matrix.mulVec, dotProduct, V, Matrix.submatrix_apply, id_eq, α0]
        symm
        simpa only [Equiv.apply_symm_apply, Function.comp_apply] using
          eCol.symm.sum_comp fun q ↦ V0 a q * α (eCol q)
      rw [hsum, ha]
    have htop : α0 (Sum.inl ()) = 0 := by
      have h := congrFun hV0α (Sum.inl ())
      simpa [V0, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using h
    have hbot : (fun p : Fin r0 ↦ α0 (Sum.inr p)) ∈ LinearMap.ker U.mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      ext i
      have hi := congrFun hV0α (Sum.inr i)
      simpa [V0, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, htop] using hi
    rw [hkerU, Submodule.mem_bot] at hbot
    ext k
    have hk : α k = α0 (eCol.symm k) := by simp [α0]
    rw [hk]
    rcases hk_eq : eCol.symm k with ⟨⟩ | p
    · exact htop
    · exact congrFun hbot p
  exact ⟨V, hVV, hsurjV, hkerV⟩

/-- Rank formula for a positive semidefinite bordered matrix:
`rank(borderedMatrix x X) = 1 + rank(X - x xᵀ)`. -/
theorem borderedMatrix_rank_eq_one_add_finrank_range {n : ℕ} {x : Fin n → ℝ}
    {X : Matrix (Fin n) (Fin n) ℝ} (hpsd : (borderedMatrix x X).PosSemidef) :
    (borderedMatrix x X).rank =
      1 + Module.finrank ℝ (LinearMap.range (X - Matrix.vecMulVec x x).mulVecLin) := by
  obtain ⟨V, hVV, hsurjV, _⟩ := exists_bordered_psd_rank_factor hpsd
  have hrVt : Vᵀ.rank = 1 + Module.finrank ℝ
      (LinearMap.range (X - Matrix.vecMulVec x x).mulVecLin) := by
    rw [Matrix.mulVec_surjective_iff_rank_eq_card.mp hsurjV, Fintype.card_fin]
  rw [← hVV, Matrix.rank_self_mul_transpose, ← Matrix.rank_transpose, hrVt]

theorem borderedRank_eq_one_add_finrank_range {n : ℕ} {x : Fin n → ℝ}
    {X : Matrix (Fin n) (Fin n) ℝ} (hpsd : (borderedMatrix x X).PosSemidef) :
    borderedRank x X =
      1 + Module.finrank ℝ (LinearMap.range (X - Matrix.vecMulVec x x).mulVecLin) :=
  borderedMatrix_rank_eq_one_add_finrank_range hpsd

/-- Number `a(x, X) = |{(i, j) : X i j = x i}|` of active RLT inequalities. -/
noncomputable def activeRLTCount {n : ℕ} (x : Fin n → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) : ℕ :=
  (activeRLTSet x (X - Matrix.vecMulVec x x)).card

theorem activeRLTCount_def {n : ℕ} (x : Fin n → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    activeRLTCount x X = (activeRLTSet x (X - Matrix.vecMulVec x x)).card := by
  rfl

@[simp]
theorem mem_activeRLTSet_sub_iff {n : ℕ} {x : Fin n → ℝ} {X : Matrix (Fin n) (Fin n) ℝ}
    {i j : Fin n} :
    (i, j) ∈ activeRLTSet x (X - Matrix.vecMulVec x x) ↔ X i j = x i := by
  rw [mem_activeRLTSet_iff]
  simp [Matrix.vecMulVec_apply]

theorem activeRLTCount_le_sq {n : ℕ} (x : Fin n → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    activeRLTCount x X ≤ n * n := by
  rw [activeRLTCount_def]
  calc (activeRLTSet x (X - Matrix.vecMulVec x x)).card
      ≤ (Finset.univ : Finset (Fin n × Fin n)).card := Finset.card_le_univ _
    _ = n * n := by simp

/-- Homogenization `\mathcal{J} = {(x₀, x) ∈ ℝ^{n+1} : 0 ≤ x ≤ x₀ e}` of `[0, 1]^n`. -/
def homogUnitBoxCone (n : ℕ) : Set (Unit ⊕ Fin n → ℝ) :=
  {y | 0 ≤ y (Sum.inl ()) ∧ ∀ i, 0 ≤ y (Sum.inr i) ∧ y (Sum.inr i) ≤ y (Sum.inl ())}

theorem homogUnitBoxCone_def (n : ℕ) :
    homogUnitBoxCone n =
      {y | 0 ≤ y (Sum.inl ()) ∧ ∀ i, 0 ≤ y (Sum.inr i) ∧ y (Sum.inr i) ≤ y (Sum.inl ())} := by
  rfl

@[simp]
theorem mem_homogUnitBoxCone_iff {n : ℕ} {y : Unit ⊕ Fin n → ℝ} :
    y ∈ homogUnitBoxCone n ↔
      0 ≤ y (Sum.inl ()) ∧ ∀ i, 0 ≤ y (Sum.inr i) ∧ y (Sum.inr i) ≤ y (Sum.inl ()) :=
  Iff.rfl

/-- Completely positive cone `\mathcal{CP}(\mathcal{J}) = conv {y yᵀ : y ∈ \mathcal{J}}`. -/
def cpBoxCone (n : ℕ) : Set (Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ) :=
  convexHull ℝ {M | ∃ y ∈ homogUnitBoxCone n, M = Matrix.vecMulVec y y}

theorem cpBoxCone_def (n : ℕ) :
    cpBoxCone n = convexHull ℝ {M | ∃ y ∈ homogUnitBoxCone n, M = Matrix.vecMulVec y y} := by
  rfl

theorem convex_cpBoxCone (n : ℕ) : Convex ℝ (cpBoxCone n) :=
  convex_convexHull ℝ _

theorem vecMulVec_mem_cpBoxCone {n : ℕ} {y : Unit ⊕ Fin n → ℝ} (hy : y ∈ homogUnitBoxCone n) :
    Matrix.vecMulVec y y ∈ cpBoxCone n :=
  subset_convexHull ℝ _ ⟨y, hy, rfl⟩

/-- Homogeneous SDP relaxation set `\mathcal{L}` containing `\mathcal{CP}(\mathcal{J})`. -/
def homogSDPSet (n : ℕ) : Set (Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ) :=
  {Y | Y.PosSemidef ∧ ∀ i j : Fin n, Y (Sum.inr i) (Sum.inr j) ≤ Y (Sum.inl ()) (Sum.inr i)}

theorem homogSDPSet_def (n : ℕ) :
    homogSDPSet n =
      {Y | Y.PosSemidef ∧
        ∀ i j : Fin n, Y (Sum.inr i) (Sum.inr j) ≤ Y (Sum.inl ()) (Sum.inr i)} := by
  rfl

@[simp]
theorem mem_homogSDPSet_iff {n : ℕ} {Y : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ} :
    Y ∈ homogSDPSet n ↔
      Y.PosSemidef ∧ ∀ i j : Fin n, Y (Sum.inr i) (Sum.inr j) ≤ Y (Sum.inl ()) (Sum.inr i) :=
  Iff.rfl

theorem borderedMatrix_mem_homogSDPSet_iff {n : ℕ} {x : Fin n → ℝ}
    {X : Matrix (Fin n) (Fin n) ℝ} :
    borderedMatrix x X ∈ homogSDPSet n ↔ (x, X) ∈ qsmbSDPFeasible n := by
  rw [mem_homogSDPSet_iff]
  constructor
  · rintro ⟨hpsd, hrlt⟩
    refine ⟨fun i j ↦ ?_, hpsd⟩
    simpa only [borderedMatrix_apply₂₂, borderedMatrix_apply₁₂] using hrlt i j
  · rintro ⟨hrlt, hpsd⟩
    refine ⟨hpsd, fun i j ↦ ?_⟩
    simpa only [borderedMatrix_apply₂₂, borderedMatrix_apply₁₂] using hrlt i j

theorem convex_homogSDPSet (n : ℕ) : Convex ℝ (homogSDPSet n) := by
  rintro Y₁ hY₁ Y₂ hY₂ a b ha hb _
  refine ⟨(hY₁.1.smul ha).add (hY₂.1.smul hb), fun i j ↦ ?_⟩
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hY₁.2 i j) ha)
    (mul_le_mul_of_nonneg_left (hY₂.2 i j) hb)

/-- Active diagonal RLT inequality predicate `X i i = x i`. -/
def IsDiagActive {n : ℕ} (x : Fin n → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : Prop :=
  X i i = x i

@[simp]
theorem isDiagActive_iff {n : ℕ} {x : Fin n → ℝ} {X : Matrix (Fin n) (Fin n) ℝ} {i : Fin n} :
    IsDiagActive x X i ↔ X i i = x i :=
  Iff.rfl

/-- Active strictly upper (s-upper) RLT inequality predicate `i < j ∧ X i j = x i`. -/
def IsSUpperActive {n : ℕ} (x : Fin n → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : Prop :=
  i < j ∧ X i j = x i

@[simp]
theorem isSUpperActive_iff {n : ℕ} {x : Fin n → ℝ} {X : Matrix (Fin n) (Fin n) ℝ}
    {i j : Fin n} :
    IsSUpperActive x X i j ↔ i < j ∧ X i j = x i :=
  Iff.rfl

/-- Active strictly lower (s-lower) RLT inequality predicate `i > j ∧ X i j = x i`. -/
def IsSLowerActive {n : ℕ} (x : Fin n → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : Prop :=
  i > j ∧ X i j = x i

@[simp]
theorem isSLowerActive_iff {n : ℕ} {x : Fin n → ℝ} {X : Matrix (Fin n) (Fin n) ℝ}
    {i j : Fin n} :
    IsSLowerActive x X i j ↔ i > j ∧ X i j = x i :=
  Iff.rfl

/-- When `X` is symmetric, an active upper-triangle lower-bound `X i j = x j` (`i < j`) gives
`IsSLowerActive x X j i`. -/
theorem isSLowerActive_symm_of_lt {n : ℕ} {x : Fin n → ℝ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.IsSymm) {i j : Fin n} (hij : i < j) (hact : X i j = x j) :
    IsSLowerActive x X j i :=
  ⟨hij, by rw [hX.apply i j, hact]⟩

/-- When `x` is monotone and `(x, X)` is feasible, an active s-lower inequality forces `x i = x j`.
-/
theorem eq_of_isSLowerActive_of_monotone {n : ℕ} {x : Fin n → ℝ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.IsSymm) (hrlt : RLTUpperBound x X) (hmono : Monotone x) {i j : Fin n}
    (hij : i < j) (hact : IsSLowerActive x X j i) :
    x i = x j := by
  have h1 : X i j = x j := by rw [← hX.apply i j]; exact hact.2
  have h2 : X i j ≤ x i := hrlt i j
  have h3 : x i ≤ x j := hmono hij.le
  linarith

/-- When `x` is monotone and `(x, X)` is feasible, an active s-lower inequality forces the
corresponding s-upper inequality to be active as well. -/
theorem isSUpperActive_of_isSLowerActive_of_monotone {n : ℕ} {x : Fin n → ℝ}
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.IsSymm) (hrlt : RLTUpperBound x X)
    (hmono : Monotone x) {i j : Fin n} (hij : i < j) (hact : IsSLowerActive x X j i) :
    IsSUpperActive x X i j := by
  have heq := eq_of_isSLowerActive_of_monotone hX hrlt hmono hij hact
  refine ⟨hij, ?_⟩
  rw [← hX.apply i j, hact.2, heq]

end DefinitionsAndRank

section PatakiBound

private lemma card_upperIdx_mul_two (r : ℕ) :
    2 * Fintype.card {pq : Fin r × Fin r // pq.1.1 ≤ pq.2.1} = r * (r + 1) := by
  let upper := Finset.univ.filter fun pq : Fin r × Fin r ↦ pq.1.1 ≤ pq.2.1
  let lower := Finset.univ.filter fun pq : Fin r × Fin r ↦ pq.2.1 ≤ pq.1.1
  have hswap : lower.card = upper.card :=
    Finset.card_bij (fun pq _ ↦ (pq.2, pq.1))
      (fun pq hpq ↦ by
        simp only [lower, upper, Finset.mem_filter, Finset.mem_univ, true_and] at hpq ⊢
        exact hpq)
      (fun _ _ _ _ h ↦ Prod.ext (Prod.ext_iff.mp h).2 (Prod.ext_iff.mp h).1)
      (fun pq hpq ↦ ⟨(pq.2, pq.1), by
        simp only [lower, upper, Finset.mem_filter, Finset.mem_univ, true_and] at hpq ⊢
        exact hpq, rfl⟩)
  have hsum : upper.card + lower.card = r * r + r := by
    rw [← Finset.card_union_add_card_inter upper lower]
    have hunion : upper ∪ lower = Finset.univ := by
      ext ⟨p, q⟩
      simp only [upper, lower, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact iff_true_intro (le_total p.1 q.1)
    have hinter : upper ∩ lower = Finset.univ.image (fun p : Fin r ↦ (p, p)) := by
      ext ⟨p, q⟩
      simp only [upper, lower, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_image]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨p, Prod.ext rfl (Fin.ext (le_antisymm h1 h2))⟩
      · rintro ⟨i, hi⟩; rcases Prod.ext_iff.mp hi with ⟨rfl, rfl⟩; exact ⟨le_rfl, le_rfl⟩
    rw [hunion, hinter, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.ext_iff.mp h).1)]
    simp
  have hcard_eq : Fintype.card {pq : Fin r × Fin r // pq.1.1 ≤ pq.2.1} = upper.card :=
    Fintype.card_subtype _
  have hmul : r * (r + 1) = r * r + r := by ring
  omega

/-- **Pataki's rank bound**: At any extreme point `(x, X)` of
`qsmbSDPFeasible n`, letting `r = borderedRank x X` and `a = activeRLTCount x X`, we have
`r * (r + 1) ≤ 2 * (a + 1)`. -/
theorem pataki_rank_bound {n : ℕ} {x : Fin n → ℝ} {X : Matrix (Fin n) (Fin n) ℝ}
    (h : (x, X) ∈ (qsmbSDPFeasible n).extremePoints ℝ) :
    borderedRank x X * (borderedRank x X + 1) ≤ 2 * (activeRLTCount x X + 1) := by
  by_contra hnot
  obtain ⟨hfeas, hext⟩ := mem_extremePoints.mp h
  let r0 : ℕ := Module.finrank ℝ (LinearMap.range (X - Matrix.vecMulVec x x).mulVecLin)
  let r : ℕ := 1 + r0
  have hr_eq : borderedRank x X = r := borderedRank_eq_one_add_finrank_range hfeas.2
  obtain ⟨V, hVV, hsurjV, _⟩ := exists_bordered_psd_rank_factor hfeas.2
  let act := activeRLTSet x (X - Matrix.vecMulVec x x)
  have ha_eq : activeRLTCount x X = act.card := activeRLTCount_def x X
  let UpperIdx := {pq : Fin r × Fin r // pq.1.1 ≤ pq.2.1}
  let unpackS : (UpperIdx → ℝ) → Matrix (Fin r) (Fin r) ℝ := fun s ↦
    Matrix.of fun p q ↦
      if h : p.1 ≤ q.1 then s ⟨(p, q), h⟩ else s ⟨(q, p), le_of_not_ge h⟩
  have hunpack_add : ∀ s₁ s₂ : UpperIdx → ℝ, unpackS (s₁ + s₂) = unpackS s₁ + unpackS s₂ := by
    intro s₁ s₂; ext p q
    simp only [unpackS, Matrix.of_apply, Pi.add_apply, Matrix.add_apply]
    split_ifs <;> rfl
  have hunpack_smul : ∀ (c : ℝ) (s : UpperIdx → ℝ),
      unpackS (c • s) = c • unpackS s := by
    intro c s; ext p q
    simp only [unpackS, Matrix.of_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> rfl
  have hunpack_symm : ∀ s : UpperIdx → ℝ, (unpackS s).IsSymm := by
    intro s; ext p q
    simp only [Matrix.transpose_apply, unpackS, Matrix.of_apply]
    by_cases hpq : p.1 ≤ q.1
    · by_cases hqp : q.1 ≤ p.1
      · have heq : p = q := Fin.ext (le_antisymm hpq hqp); subst heq; simp
      · simp [hpq, hqp]
    · have hqp : q.1 ≤ p.1 := le_of_not_ge hpq
      simp [hpq, hqp]
  let L : (UpperIdx → ℝ) →ₗ[ℝ] (Unit ⊕ act → ℝ) :=
    { toFun := fun s idx ↦
        let ΔM := V * unpackS s * Vᵀ
        match idx with
        | Sum.inl () => ΔM (Sum.inl ()) (Sum.inl ())
        | Sum.inr ab => ΔM (Sum.inr ab.1.1) (Sum.inr ab.1.2) - ΔM (Sum.inr ab.1.1) (Sum.inl ())
      map_add' := fun s₁ s₂ ↦ by
        ext idx
        have hΔM : V * unpackS (s₁ + s₂) * Vᵀ =
            V * unpackS s₁ * Vᵀ + V * unpackS s₂ * Vᵀ := by
          rw [hunpack_add, Matrix.mul_add, Matrix.add_mul]
        rcases idx with ⟨⟩ | ab
        · simp [hΔM]
        · simp [hΔM]; ring
      map_smul' := fun c s ↦ by
        ext idx
        have hΔM : V * unpackS (c • s) * Vᵀ = c • (V * unpackS s * Vᵀ) := by
          rw [hunpack_smul, Matrix.mul_smul, Matrix.smul_mul]
        rcases idx with ⟨⟩ | ab
        · simp [hΔM]
        · simp [hΔM]; ring }
  have hfin_lt : Module.finrank ℝ (Unit ⊕ act → ℝ) < Module.finrank ℝ (UpperIdx → ℝ) := by
    dsimp only [UpperIdx]
    rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_sum, Fintype.card_punit,
      Fintype.card_coe]
    have hcard_r := card_upperIdx_mul_two r
    rw [hr_eq, ha_eq] at hnot
    omega
  have hker_ne : LinearMap.ker L ≠ ⊥ := by
    intro hbot
    have hle := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hbot)
    omega
  obtain ⟨s, hs_ker, hs_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  let S_r : Matrix (Fin r) (Fin r) ℝ := unpackS s
  have hSr_symm : S_r.IsSymm := hunpack_symm s
  have hSr_ne : S_r ≠ 0 := by
    intro h0
    apply hs_ne
    ext ⟨⟨p, q⟩, hpq⟩
    have hpq0 := congrFun (congrFun h0 p) q
    simp only [S_r, unpackS, Matrix.of_apply, Matrix.zero_apply] at hpq0
    rw [dite_eq_left hpq] at hpq0
    exact hpq0
  let ΔM : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ := V * S_r * Vᵀ
  have hΔM_symm : ΔM.IsSymm := by
    ext a b
    simp only [ΔM, Matrix.transpose_apply, Matrix.mul_apply]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    rw [hSr_symm.apply q p]
    ring
  have hΔM_ne : ΔM ≠ 0 := by
    intro h0
    apply hSr_ne
    ext p q
    obtain ⟨w₁, hw₁⟩ := hsurjV (Pi.single p 1)
    obtain ⟨w₂, hw₂⟩ := hsurjV (Pi.single q 1)
    have hquad : w₁ ⬝ᵥ (ΔM *ᵥ w₂) = (Vᵀ *ᵥ w₁) ⬝ᵥ (S_r *ᵥ (Vᵀ *ᵥ w₂)) := by
      dsimp [ΔM]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, Matrix.mulVec_transpose, Matrix.mulVec_transpose]
    rw [h0, Matrix.zero_mulVec, dotProduct_zero, hw₁, hw₂] at hquad
    have hsing : (Pi.single p (1 : ℝ)) ⬝ᵥ (S_r *ᵥ Pi.single q 1) = S_r p q := by
      simp only [dotProduct, Matrix.mulVec, Pi.single_apply]
      have h1 : (∑ i : Fin r, (if i = p then (1 : ℝ) else 0) *
          ∑ j : Fin r, S_r i j * (if j = q then (1 : ℝ) else 0)) =
          ∑ i : Fin r, if i = p then S_r p q else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hip : i = p
        · subst hip
          have hj : (∑ j : Fin r, S_r i j * (if j = q then (1 : ℝ) else 0)) =
              ∑ j : Fin r, if j = q then S_r i q else 0 :=
            Finset.sum_congr rfl fun j _ ↦ by by_cases hjq : j = q <;> simp [hjq]
          rw [hj, Finset.sum_ite_eq']; simp
        · simp [hip]
      rw [h1, Finset.sum_ite_eq']; simp
    simp only [Matrix.zero_apply]
    linarith
  have hΔM_top : ΔM (Sum.inl ()) (Sum.inl ()) = 0 := congrFun hs_ker (Sum.inl ())
  have hΔM_act : ∀ i j : Fin n, (i, j) ∈ act →
      ΔM (Sum.inr i) (Sum.inr j) - ΔM (Sum.inr i) (Sum.inl ()) = 0 := fun i j hij ↦
    congrFun hs_ker (Sum.inr ⟨(i, j), hij⟩)
  let Δx : Fin n → ℝ := fun i ↦ ΔM (Sum.inr i) (Sum.inl ())
  let ΔX : Matrix (Fin n) (Fin n) ℝ := fun i j ↦ ΔM (Sum.inr i) (Sum.inr j)
  have hΔp_ne : Δx ≠ 0 ∨ ΔX ≠ 0 := by
    by_contra hboth
    push Not at hboth
    apply hΔM_ne
    ext a b
    rcases a with ⟨⟩ | i <;> rcases b with ⟨⟩ | j
    · exact hΔM_top
    · rw [← hΔM_symm.apply (Sum.inl ()) (Sum.inr j)]
      exact congrFun hboth.1 j
    · exact congrFun hboth.1 i
    · exact congrFun (congrFun hboth.2 i) j
  have h1_psd : (1 : Matrix (Fin r) (Fin r) ℝ).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_one, fun z ↦ ?_⟩
    simp only [star_trivial, Matrix.one_mulVec, dotProduct]
    exact Finset.sum_nonneg fun p _ ↦ mul_self_nonneg (z p)
  obtain ⟨δ₁, hδ₁_pos, hδ₁_psd⟩ := posSemidef_add_mul_symm_mul_of_small h1_psd hSr_symm
  let inact := Finset.univ.filter fun ij : Fin n × Fin n ↦ ij ∉ act
  let gInact : ℝ := if hne : inact.Nonempty then
    inact.inf' hne fun ij ↦ x ij.1 - X ij.1 ij.2 else 1
  have hg_pos : 0 < gInact := by
    dsimp [gInact]
    split_ifs with hne
    · rw [Finset.lt_inf'_iff]
      intro ij hij
      simp only [inact, Finset.mem_filter, Finset.mem_univ, true_and, act] at hij
      rw [mem_activeRLTSet_sub_iff] at hij
      exact sub_pos.mpr (lt_of_le_of_ne (hfeas.1 ij.1 ij.2) hij)
    · exact zero_lt_one
  let mSlope : ℝ := ∑ ij ∈ inact, (|ΔX ij.1 ij.2 - Δx ij.1| + 1) + 1
  have hmSlope_pos : 0 < mSlope := by
    have : 0 ≤ ∑ ij ∈ inact, (|ΔX ij.1 ij.2 - Δx ij.1| + 1) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    dsimp [mSlope]; linarith
  let ε : ℝ := min δ₁ (gInact / mSlope)
  have hε_pos : 0 < ε := lt_min hδ₁_pos (div_pos hg_pos hmSlope_pos)
  have hpert_feas : ∀ t : ℝ, |t| ≤ ε → (x + t • Δx, X + t • ΔX) ∈ qsmbSDPFeasible n := by
    intro t ht
    refine ⟨fun i j ↦ ?_, ?_⟩
    · by_cases hij : (i, j) ∈ act
      · have hact_eq : X i j = x i := mem_activeRLTSet_sub_iff.mp hij
        have hΔ_eq : ΔX i j = Δx i := sub_eq_zero.mp (hΔM_act i j hij)
        simp only [Matrix.add_apply, Matrix.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          hact_eq, hΔ_eq, le_refl]
      · have hij_in : (i, j) ∈ inact := by simp [inact, hij]
        have hgap : gInact ≤ x i - X i j := by
          dsimp [gInact]; rw [dite_eq_left ⟨(i, j), hij_in⟩]
          exact Finset.inf'_le _ hij_in
        have hslope : |ΔX i j - Δx i| ≤ mSlope := by
          have hs := Finset.single_le_sum
            (f := fun ij : Fin n × Fin n ↦ |ΔX ij.1 ij.2 - Δx ij.1| + 1)
            (fun _ _ ↦ by positivity) hij_in
          dsimp [mSlope]; linarith
        have ht_le : |t| ≤ gInact / mSlope := le_trans ht (min_le_right _ _)
        have hmul : |t| * |ΔX i j - Δx i| ≤ gInact := by
          calc |t| * |ΔX i j - Δx i|
              ≤ (gInact / mSlope) * mSlope :=
                mul_le_mul ht_le hslope (abs_nonneg _) (div_nonneg hg_pos.le hmSlope_pos.le)
            _ = gInact := by field_simp [hmSlope_pos.ne']
        have hle_g : t * (ΔX i j - Δx i) ≤ gInact :=
          le_trans (le_abs_self _) (by rw [abs_mul]; exact hmul)
        simp only [Matrix.add_apply, Matrix.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linarith
    · have hbord : borderedMatrix (x + t • Δx) (X + t • ΔX) =
          V * ((1 : Matrix (Fin r) (Fin r) ℝ) + t • S_r) * Vᵀ := by
        have hadd : borderedMatrix (x + t • Δx) (X + t • ΔX) = borderedMatrix x X + t • ΔM := by
          ext a b
          rcases a with ⟨⟩ | i <;> rcases b with ⟨⟩ | j
          · simp [hΔM_top]
          · simp [Δx, hΔM_symm.apply (Sum.inl ()) (Sum.inr j)]
          · simp [Δx]
          · simp only [borderedMatrix_apply₂₂, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
            rfl
        rw [hadd, ← hVV, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_smul,
          Matrix.smul_mul]
      rw [hbord]
      have hMr : ((1 : Matrix (Fin r) (Fin r) ℝ) + t • S_r).PosSemidef := by
        have h1 : (1 : Matrix (Fin r) (Fin r) ℝ) + t • S_r =
            (1 : Matrix (Fin r) (Fin r) ℝ) +
              t • ((1 : Matrix (Fin r) (Fin r) ℝ) * S_r * 1) := by
          rw [Matrix.one_mul, Matrix.mul_one]
        rw [h1]
        exact hδ₁_psd t (le_trans ht (min_le_left _ _))
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, fun w ↦ ?_⟩
      · have hsym := hMr.isHermitian
        ext a b
        simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.mul_apply,
          Matrix.transpose_apply]
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
        simp only [star_trivial, ← hsym.apply p q]
        ring
      · have hquad : w ⬝ᵥ ((V * ((1 : Matrix (Fin r) (Fin r) ℝ) + t • S_r) * Vᵀ) *ᵥ w) =
            (Vᵀ *ᵥ w) ⬝ᵥ (((1 : Matrix (Fin r) (Fin r) ℝ) + t • S_r) *ᵥ (Vᵀ *ᵥ w)) := by
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
        simpa [star_trivial, hquad] using hMr.dotProduct_mulVec_nonneg (Vᵀ *ᵥ w)
  have hp1_feas : (x + (-ε) • Δx, X + (-ε) • ΔX) ∈ qsmbSDPFeasible n :=
    hpert_feas (-ε) (by rw [abs_neg, abs_of_pos hε_pos])
  have hp2_feas : (x + ε • Δx, X + ε • ΔX) ∈ qsmbSDPFeasible n :=
    hpert_feas ε (by rw [abs_of_pos hε_pos])
  have hseg : (x, X) ∈ openSegment ℝ (x + (-ε) • Δx, X + (-ε) • ΔX) (x + ε • Δx, X + ε • ΔX) := by
    refine ⟨(1 / 2 : ℝ), (1 / 2 : ℝ), by norm_num, by norm_num, by norm_num, ?_⟩
    ext <;> simp [smul_smul] <;> ring
  have hp_eq := (hext _ hp1_feas _ hp2_feas hseg).2
  have hdx : ε • Δx = 0 := by
    have h1 := congrArg Prod.fst hp_eq
    simpa [add_eq_left] using h1
  have hdX : ε • ΔX = 0 := by
    have h2 := congrArg Prod.snd hp_eq
    simpa [add_eq_left] using h2
  rcases hΔp_ne with hne | hne
  · exact hne ((smul_eq_zero.mp hdx).resolve_left hε_pos.ne')
  · exact hne ((smul_eq_zero.mp hdX).resolve_left hε_pos.ne')

/-- Low-rank active-RLT lower bounds from Pataki's lemma:
`r = 1 → 0 ≤ a`, `r = 2 → 2 ≤ a`, `r = 3 → 5 ≤ a`, and `r = 4 → 9 ≤ a`. -/
theorem pataki_low_rank_cases {n : ℕ} {x : Fin n → ℝ} {X : Matrix (Fin n) (Fin n) ℝ}
    (h : (x, X) ∈ (qsmbSDPFeasible n).extremePoints ℝ) :
    (borderedRank x X = 1 → 0 ≤ activeRLTCount x X) ∧
    (borderedRank x X = 2 → 2 ≤ activeRLTCount x X) ∧
    (borderedRank x X = 3 → 5 ≤ activeRLTCount x X) ∧
    (borderedRank x X = 4 → 9 ≤ activeRLTCount x X) := by
  have hpat := pataki_rank_bound h
  refine ⟨fun _ ↦ Nat.zero_le _, fun hr ↦ ?_, fun hr ↦ ?_, fun hr ↦ ?_⟩ <;>
    · rw [hr] at hpat; omega

end PatakiBound

section CompletelyPositiveCone

/-- **Lemma `\label{lem:cp}` (part 1)**: `\mathcal{CP}(\mathcal{J}) ⊆ \mathcal{L}`. -/
theorem cpBoxCone_subset_homogSDPSet (n : ℕ) : cpBoxCone n ⊆ homogSDPSet n := by
  refine convexHull_min ?_ (convex_homogSDPSet n)
  rintro M ⟨y, hy, rfl⟩
  rw [mem_homogUnitBoxCone_iff] at hy
  refine ⟨?_, fun i j ↦ ?_⟩
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun z ↦ ?_⟩
    · ext a b
      simp [Matrix.vecMulVec_apply, mul_comm]
    · have hq : star z ⬝ᵥ (Matrix.vecMulVec y y *ᵥ z) = (y ⬝ᵥ z) ^ 2 := by
        simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, sq,
          Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
      rw [hq]
      exact sq_nonneg _
  · simp only [Matrix.vecMulVec_apply]
    calc y (Sum.inr i) * y (Sum.inr j)
        ≤ y (Sum.inr i) * y (Sum.inl ()) :=
          mul_le_mul_of_nonneg_left (hy.2 j).2 (hy.2 i).1
      _ = y (Sum.inl ()) * y (Sum.inr i) := mul_comm _ _

/-- **Lemma `\label{lem:cp}` (part 2)**: If `(x, X)` is an optimal SDP solution whose bordered
matrix lies in `\mathcal{CP}(\mathcal{J})`, then the SDP relaxation is tight. -/
theorem qsmb_sdp_tight_of_mem_cpBoxCone {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} {c : Fin n → ℝ}
    {κ : ℝ} {x : Fin n → ℝ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hopt : IsQSMBSDPOptimal Q c κ (x, X)) (hcp : borderedMatrix x X ∈ cpBoxCone n) :
    qsmbSDPOptVal Q c κ = qsmbOptVal Q c κ := by
  refine le_antisymm (qsmbSDPOptVal_le_qsmbOptVal Q c κ) ?_
  rw [hopt.qsmbSDPOptVal_eq]
  rw [cpBoxCone_def, mem_convexHull_iff_exists_fintype] at hcp
  obtain ⟨ι, _, w, M, hw0, hw1, hM, hsum⟩ := hcp
  choose y hy_cone hMy using hM
  let y0 : ι → ℝ := fun k ↦ y k (Sum.inl ())
  let z : ι → Fin n → ℝ := fun k i ↦ y k (Sum.inr i)
  let lam : ι → ℝ := fun k ↦ w k * y0 k ^ 2
  let u : ι → Fin n → ℝ := fun k ↦ if y0 k = 0 then 0 else fun i ↦ z k i / y0 k
  have hu_box : ∀ k, u k ∈ unitBox n := by
    intro k
    rw [mem_unitBox_iff]
    intro i
    dsimp [u]
    split_ifs with h0
    · exact ⟨le_rfl, zero_le_one⟩
    · have hy0_pos : 0 < y0 k := lt_of_le_of_ne (hy_cone k).1 (Ne.symm h0)
      have hi := (hy_cone k).2 i
      exact ⟨div_nonneg hi.1 hy0_pos.le, (div_le_one hy0_pos).mpr hi.2⟩
  have hsum_entry : ∀ a b : Unit ⊕ Fin n,
      (∑ k : ι, w k * (y k a * y k b)) = borderedMatrix x X a b := by
    intro a b
    have h := congrFun (congrFun hsum a) b
    simpa [hMy, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul] using h
  have hlam0 : ∀ k, 0 ≤ lam k := fun k ↦ mul_nonneg (hw0 k) (sq_nonneg _)
  have hlam1 : ∑ k : ι, lam k = 1 := by
    have h := hsum_entry (Sum.inl ()) (Sum.inl ())
    simpa [lam, y0, sq] using h
  have hx_eq : ∀ i : Fin n, (∑ k : ι, lam k * u k i) = x i := by
    intro i
    have h := hsum_entry (Sum.inl ()) (Sum.inr i)
    have hterm : ∀ k : ι, lam k * u k i = w k * (y k (Sum.inl ()) * y k (Sum.inr i)) := by
      intro k
      dsimp [lam, u, y0, z]
      split_ifs with h0
      · have hzi0 : y k (Sum.inr i) = 0 := by
          have hi := (hy_cone k).2 i
          linarith
        simp [h0, hzi0]
      · field_simp [h0]
    simp_rw [hterm]
    simpa using h
  have hX_eq : ∀ i j : Fin n, (∑ k : ι, lam k * u k i * u k j) = X i j := by
    intro i j
    have h := hsum_entry (Sum.inr i) (Sum.inr j)
    have hterm : ∀ k : ι,
        lam k * u k i * u k j = w k * (y k (Sum.inr i) * y k (Sum.inr j)) := by
      intro k
      dsimp [lam, u, y0, z]
      split_ifs with h0
      · have hzi0 : y k (Sum.inr i) = 0 := by have hi := (hy_cone k).2 i; linarith
        have hzj0 : y k (Sum.inr j) = 0 := by have hj := (hy_cone k).2 j; linarith
        simp [h0, hzi0, hzj0]
      · field_simp [h0]
    simp_rw [hterm]
    simpa using h
  have hval_le : qsmbOptVal Q c κ ≤ ∑ k : ι, lam k * quadFun Q c κ (u k) := by
    calc qsmbOptVal Q c κ
        = (∑ k : ι, lam k) * qsmbOptVal Q c κ := by rw [hlam1, one_mul]
      _ = ∑ k : ι, lam k * qsmbOptVal Q c κ := Finset.sum_mul _ _ _
      _ ≤ ∑ k : ι, lam k * quadFun Q c κ (u k) :=
          Finset.sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_left (qsmbOptVal_le_of_mem Q c κ (hu_box k)) (hlam0 k)
  have hsum_obj : (∑ k : ι, lam k * quadFun Q c κ (u k)) = sdpObj Q c κ (x, X) := by
    simp only [quadFun_apply_sum, sdpObj_mk, frobInner_eq_sum, dotProduct]
    have hsplit : (∑ k : ι, lam k *
        ((∑ i : Fin n, ∑ j : Fin n, Q i j * u k i * u k j) + (∑ i : Fin n, c i * u k i) + κ)) =
        (∑ k : ι, ∑ i : Fin n, ∑ j : Fin n, Q i j * (lam k * u k i * u k j)) +
        (∑ k : ι, ∑ i : Fin n, c i * (lam k * u k i)) +
        (∑ k : ι, lam k) * κ := by
      rw [Finset.sum_mul]
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      · congr 1
        · refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
            Finset.sum_congr rfl fun j _ ↦ by ring
        · refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsplit, hlam1, one_mul]
    have hq_sum : (∑ k : ι, ∑ i : Fin n, ∑ j : Fin n, Q i j * (lam k * u k i * u k j)) =
        ∑ i : Fin n, ∑ j : Fin n, Q i j * X i j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.mul_sum, hX_eq i j]
    have hc_sum : (∑ k : ι, ∑ i : Fin n, c i * (lam k * u k i)) = ∑ i : Fin n, c i * x i := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.mul_sum, hx_eq i]
    rw [hq_sum, hc_sum]
  linarith

/-- Any rank-`1` SDP-feasible pair `(x, X)` has `borderedMatrix x X ∈ cpBoxCone n`. -/
theorem rank_one_mem_cpBoxCone {n : ℕ} {x : Fin n → ℝ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hfeas : (x, X) ∈ qsmbSDPFeasible n) (hrank : borderedRank x X = 1) :
    borderedMatrix x X ∈ cpBoxCone n := by
  have hr_eq := borderedRank_eq_one_add_finrank_range hfeas.2
  rw [hrank] at hr_eq
  dsimp only at hr_eq
  have hfin0 : Module.finrank ℝ (LinearMap.range (X - Matrix.vecMulVec x x).mulVecLin) = 0 := by
    omega
  have hbot : LinearMap.range (X - Matrix.vecMulVec x x).mulVecLin = ⊥ :=
    Submodule.finrank_eq_zero.mp hfin0
  have hX_eq : X = Matrix.vecMulVec x x := by
    rw [← sub_eq_zero]
    ext i j
    have hcol : (X - Matrix.vecMulVec x x) *ᵥ Pi.single j 1 ∈
        LinearMap.range (X - Matrix.vecMulVec x x).mulVecLin :=
      ⟨Pi.single j 1, rfl⟩
    rw [hbot, Submodule.mem_bot] at hcol
    have hi := congrFun hcol i
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply, Pi.zero_apply] at hi
    have h1 : (∑ k : Fin n, (X - Matrix.vecMulVec x x) i k * (if k = j then (1 : ℝ) else 0)) =
        ∑ k : Fin n, if k = j then (X - Matrix.vecMulVec x x) i j else 0 :=
      Finset.sum_congr rfl fun k _ ↦ by by_cases hkj : k = j <;> simp [hkj]
    rw [h1, Finset.sum_ite_eq'] at hi
    simpa using hi
  let y : Unit ⊕ Fin n → ℝ := Sum.elim (fun _ ↦ 1) x
  have hy_cone : y ∈ homogUnitBoxCone n := by
    have hx := mem_unitBox_iff.mp (qsmbSDPFeasible_mem_unitBox hfeas)
    exact ⟨zero_le_one, fun i ↦ hx i⟩
  have hmat : borderedMatrix x X = Matrix.vecMulVec y y := by
    ext a b
    rcases a with ⟨⟩ | i <;> rcases b with ⟨⟩ | j
    · simp [y, Matrix.vecMulVec_apply]
    · simp [y, Matrix.vecMulVec_apply]
    · simp [y, Matrix.vecMulVec_apply]
    · simp [y, hX_eq, Matrix.vecMulVec_apply]
  rw [hmat]
  exact vecMulVec_mem_cpBoxCone hy_cone

/-- Any rank-`1` optimal SDP solution gives SDP tightness. -/
theorem qsmb_sdp_tight_of_rank_one {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} {c : Fin n → ℝ} {κ : ℝ}
    {x : Fin n → ℝ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hopt : IsQSMBSDPOptimal Q c κ (x, X)) (hrank : borderedRank x X = 1) :
    qsmbSDPOptVal Q c κ = qsmbOptVal Q c κ :=
  qsmb_sdp_tight_of_mem_cpBoxCone hopt (rank_one_mem_cpBoxCone hopt.1 hrank)

end CompletelyPositiveCone

section SortingByX

/-- Action of a coordinate permutation `σ : Equiv.Perm (Fin n)` on an SDP pair `(x, X)`. -/
def permAction {n : ℕ} (σ : Equiv.Perm (Fin n))
    (p : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ) :
    (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ :=
  (p.1 ∘ σ, p.2.submatrix σ σ)

theorem permAction_def {n : ℕ} (σ : Equiv.Perm (Fin n))
    (p : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ) :
    permAction σ p = (p.1 ∘ σ, p.2.submatrix σ σ) := by
  rfl

@[simp]
theorem permAction_fst {n : ℕ} (σ : Equiv.Perm (Fin n))
    (p : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ) :
    (permAction σ p).1 = p.1 ∘ σ := by
  rfl

@[simp]
theorem permAction_snd {n : ℕ} (σ : Equiv.Perm (Fin n))
    (p : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ) :
    (permAction σ p).2 = p.2.submatrix σ σ := by
  rfl

@[simp]
theorem permAction_mk {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    permAction σ (x, X) = (x ∘ σ, X.submatrix σ σ) := by
  rfl

theorem borderedMatrix_submatrix_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    borderedMatrix (x ∘ σ) (X.submatrix σ σ) =
      (borderedMatrix x X).submatrix
        (Equiv.sumCongr (Equiv.refl Unit) σ)
        (Equiv.sumCongr (Equiv.refl Unit) σ) := by
  ext a b
  rcases a with ⟨⟩ | i <;> rcases b with ⟨⟩ | j <;> simp

theorem permAction_mem_qsmbSDPFeasible_iff {n : ℕ} (σ : Equiv.Perm (Fin n))
    (p : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ) :
    permAction σ p ∈ qsmbSDPFeasible n ↔ p ∈ qsmbSDPFeasible n := by
  let e : Unit ⊕ Fin n ≃ Unit ⊕ Fin n := Equiv.sumCongr (Equiv.refl Unit) σ
  constructor
  · rintro ⟨hrlt, hpsd⟩
    refine ⟨fun i j ↦ ?_, ?_⟩
    · have h1 := hrlt (σ.symm i) (σ.symm j)
      simpa [Matrix.submatrix_apply] using h1
    · have hsub : borderedMatrix p.1 p.2 =
          (borderedMatrix (p.1 ∘ σ) (p.2.submatrix σ σ)).submatrix e.symm e.symm := by
        rw [borderedMatrix_submatrix_perm]
        ext a b
        rcases a with ⟨⟩ | i <;> rcases b with ⟨⟩ | j <;> simp [e]
      rw [hsub]
      exact hpsd.submatrix e.symm
  · rintro ⟨hrlt, hpsd⟩
    refine ⟨fun i j ↦ hrlt (σ i) (σ j), ?_⟩
    rw [permAction_fst, permAction_snd, borderedMatrix_submatrix_perm]
    exact hpsd.submatrix e

theorem borderedMatrix_perm_mem_homogSDPSet_iff {n : ℕ} (σ : Equiv.Perm (Fin n))
    (x : Fin n → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    borderedMatrix (x ∘ σ) (X.submatrix σ σ) ∈ homogSDPSet n ↔
      borderedMatrix x X ∈ homogSDPSet n := by
  rw [borderedMatrix_mem_homogSDPSet_iff, borderedMatrix_mem_homogSDPSet_iff]
  exact permAction_mem_qsmbSDPFeasible_iff σ (x, X)

theorem borderedMatrix_perm_mem_cpBoxCone_iff {n : ℕ} (σ : Equiv.Perm (Fin n))
    (x : Fin n → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    borderedMatrix (x ∘ σ) (X.submatrix σ σ) ∈ cpBoxCone n ↔
      borderedMatrix x X ∈ cpBoxCone n := by
  let e : Unit ⊕ Fin n ≃ Unit ⊕ Fin n := Equiv.sumCongr (Equiv.refl Unit) σ
  let f : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ →ₗ[ℝ]
      Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ :=
    { toFun := fun M ↦ M.submatrix e e
      map_add' := fun A B ↦ rfl
      map_smul' := fun c A ↦ rfl }
  have hcone_inv : ∀ (τ : Equiv.Perm (Fin n)) (y : Unit ⊕ Fin n → ℝ),
      y ∈ homogUnitBoxCone n →
      y ∘ (Equiv.sumCongr (Equiv.refl Unit) τ : Unit ⊕ Fin n ≃ Unit ⊕ Fin n) ∈
        homogUnitBoxCone n := fun τ y hy ↦ ⟨hy.1, fun i ↦ hy.2 (τ i)⟩
  have himg : ∀ (τ : Equiv.Perm (Fin n)) (M : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ),
      M ∈ cpBoxCone n →
      M.submatrix (Equiv.sumCongr (Equiv.refl Unit) τ) (Equiv.sumCongr (Equiv.refl Unit) τ) ∈
        cpBoxCone n := by
    intro τ M hM
    let eτ : Unit ⊕ Fin n ≃ Unit ⊕ Fin n := Equiv.sumCongr (Equiv.refl Unit) τ
    let fτ : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ →ₗ[ℝ]
        Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ :=
      { toFun := fun N ↦ N.submatrix eτ eτ
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hsub : fτ '' {N | ∃ y ∈ homogUnitBoxCone n, N = Matrix.vecMulVec y y} ⊆
        {N | ∃ y ∈ homogUnitBoxCone n, N = Matrix.vecMulVec y y} := by
      rintro _ ⟨N, ⟨y, hy, rfl⟩, rfl⟩
      refine ⟨y ∘ eτ, hcone_inv τ y hy, ?_⟩
      ext a b
      change (Matrix.vecMulVec y y).submatrix eτ eτ a b = (y ∘ eτ) a * (y ∘ eτ) b
      simp [Matrix.vecMulVec_apply]
    have hmem : fτ M ∈ convexHull ℝ (fτ '' {N | ∃ y ∈ homogUnitBoxCone n, N =
      Matrix.vecMulVec y y}) := by
      rw [← LinearMap.image_convexHull]
      exact ⟨M, hM, rfl⟩
    exact convexHull_mono hsub hmem
  constructor
  · intro h
    have h1 := himg σ.symm _ h
    have hback : (borderedMatrix (x ∘ σ) (X.submatrix σ σ)).submatrix
        (Equiv.sumCongr (Equiv.refl Unit) σ.symm)
        (Equiv.sumCongr (Equiv.refl Unit) σ.symm) =
        borderedMatrix x X := by
      rw [borderedMatrix_submatrix_perm]
      ext a b
      rcases a with ⟨⟩ | i <;> rcases b with ⟨⟩ | j <;> simp
    rwa [hback] at h1
  · intro h
    rw [borderedMatrix_submatrix_perm]
    exact himg σ _ h

theorem quadFun_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (Q : Matrix (Fin n) (Fin n) ℝ)
    (c : Fin n → ℝ) (κ : ℝ) (x : Fin n → ℝ) :
    quadFun (Q.submatrix σ σ) (c ∘ σ) κ (x ∘ σ) = quadFun Q c κ x := by
  simp only [quadFun_apply_sum, Matrix.submatrix_apply, Function.comp_apply]
  have hlin : (∑ i : Fin n, c (σ i) * x (σ i)) = ∑ i : Fin n, c i * x i :=
    Equiv.sum_comp σ fun i ↦ c i * x i
  have hquad : (∑ i : Fin n, ∑ j : Fin n, Q (σ i) (σ j) * x (σ i) * x (σ j)) =
      ∑ i : Fin n, ∑ j : Fin n, Q i j * x i * x j := by
    rw [Equiv.sum_comp σ fun i ↦ ∑ j : Fin n, Q i (σ j) * x i * x (σ j)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact Equiv.sum_comp σ fun j ↦ Q i j * x i * x j
  rw [hlin, hquad]

theorem sdpObj_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (Q : Matrix (Fin n) (Fin n) ℝ)
    (c : Fin n → ℝ) (κ : ℝ) (p : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ) :
    sdpObj (Q.submatrix σ σ) (c ∘ σ) κ (permAction σ p) = sdpObj Q c κ p := by
  simp only [sdpObj_def, frobInner_eq_sum, dotProduct, permAction_fst, permAction_snd,
    Matrix.submatrix_apply, Function.comp_apply]
  have hlin : (∑ i : Fin n, c (σ i) * p.1 (σ i)) = ∑ i : Fin n, c i * p.1 i :=
    Equiv.sum_comp σ fun i ↦ c i * p.1 i
  have hquad : (∑ i : Fin n, ∑ j : Fin n, Q (σ i) (σ j) * p.2 (σ i) (σ j)) =
      ∑ i : Fin n, ∑ j : Fin n, Q i j * p.2 i j := by
    rw [Equiv.sum_comp σ fun i ↦ ∑ j : Fin n, Q i (σ j) * p.2 i (σ j)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact Equiv.sum_comp σ fun j ↦ Q i j * p.2 i j
  rw [hlin, hquad]

theorem borderedRank_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    borderedRank (x ∘ σ) (X.submatrix σ σ) = borderedRank x X := by
  rw [borderedRank_def, borderedRank_def, borderedMatrix_submatrix_perm]
  exact Matrix.rank_submatrix (borderedMatrix x X) _ _

theorem activeRLTCount_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    activeRLTCount (x ∘ σ) (X.submatrix σ σ) = activeRLTCount x X := by
  rw [activeRLTCount_def, activeRLTCount_def]
  refine Finset.card_bij (fun ij _ ↦ (σ ij.1, σ ij.2)) (fun ij hij ↦ ?_) (fun _ _ _ _ h ↦ ?_)
    (fun ij hij ↦ ?_)
  · rw [mem_activeRLTSet_sub_iff] at hij ⊢
    simpa [Matrix.submatrix_apply] using hij
  · exact Prod.ext (σ.injective (Prod.ext_iff.mp h).1) (σ.injective (Prod.ext_iff.mp h).2)
  · refine ⟨(σ.symm ij.1, σ.symm ij.2), ?_, by simp⟩
    rw [mem_activeRLTSet_sub_iff] at hij ⊢
    simpa [Matrix.submatrix_apply] using hij

theorem isSubmodularMatrix_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) {Q : Matrix (Fin n) (Fin n) ℝ}
    (hsub : IsSubmodularMatrix Q) :
    IsSubmodularMatrix (Q.submatrix σ σ) :=
  hsub.submatrix σ.injective

theorem isSymm_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsSymm) :
    (Q.submatrix σ σ).IsSymm :=
  hQ.submatrix σ

theorem qsmbOptVal_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (Q : Matrix (Fin n) (Fin n) ℝ)
    (c : Fin n → ℝ) (κ : ℝ) :
    qsmbOptVal (Q.submatrix σ σ) (c ∘ σ) κ = qsmbOptVal Q c κ := by
  refine le_antisymm ?_ ?_
  · obtain ⟨x, hx⟩ := exists_isQSMBOptimal Q c κ
    have hbox : x ∘ σ ∈ unitBox n := mem_unitBox_iff.mpr fun i ↦ (mem_unitBox_iff.mp hx.1) (σ i)
    have hval := qsmbOptVal_le_of_mem (Q.submatrix σ σ) (c ∘ σ) κ hbox
    rwa [quadFun_perm σ Q c κ x, ← hx.qsmbOptVal_eq] at hval
  · obtain ⟨y, hy⟩ := exists_isQSMBOptimal (Q.submatrix σ σ) (c ∘ σ) κ
    have hbox : y ∘ σ.symm ∈ unitBox n :=
      mem_unitBox_iff.mpr fun i ↦ (mem_unitBox_iff.mp hy.1) (σ.symm i)
    have hback : (y ∘ σ.symm) ∘ σ = y := by ext i; simp
    have hval := qsmbOptVal_le_of_mem Q c κ hbox
    rwa [← quadFun_perm σ Q c κ (y ∘ σ.symm), hback, ← hy.qsmbOptVal_eq] at hval

theorem isQSMBSDPOptimal_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) {Q : Matrix (Fin n) (Fin n) ℝ}
    {c : Fin n → ℝ} {κ : ℝ} {p : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ}
    (hopt : IsQSMBSDPOptimal Q c κ p) :
    IsQSMBSDPOptimal (Q.submatrix σ σ) (c ∘ σ) κ (permAction σ p) := by
  refine ⟨(permAction_mem_qsmbSDPFeasible_iff σ p).mpr hopt.1, fun q hq ↦ ?_⟩
  have hback : permAction σ (permAction σ.symm q) = q := by
    ext <;> simp [permAction]
  rw [sdpObj_perm, ← hback, sdpObj_perm]
  exact hopt.2 (permAction σ.symm q) ((permAction_mem_qsmbSDPFeasible_iff σ.symm q).mpr hq)

theorem qsmbSDPOptVal_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (Q : Matrix (Fin n) (Fin n) ℝ)
    (c : Fin n → ℝ) (κ : ℝ) :
    qsmbSDPOptVal (Q.submatrix σ σ) (c ∘ σ) κ = qsmbSDPOptVal Q c κ := by
  obtain ⟨p, hp⟩ := exists_isQSMBSDPOptimal Q c κ
  rw [hp.qsmbSDPOptVal_eq, (isQSMBSDPOptimal_perm σ hp).qsmbSDPOptVal_eq, sdpObj_perm]

/-- **Sorting by `x` (`main1.tex:615–619`)**: Given any `p ∈ qsmbSDPFeasible n`, there exists a
coordinate permutation `σ : Equiv.Perm (Fin n)` sorting `x' := p.1 ∘ σ` in nondecreasing order
while preserving feasibility, objective value, bordered rank, active RLT count, symmetry and
submodularity of `Q`, both optimal values, and SDP optimality. -/
theorem exists_sorted_perm_qsmbSDPFeasible {n : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm) (hsub : IsSubmodularMatrix Q)
    (c : Fin n → ℝ) (κ : ℝ) {p : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ}
    (hp : p ∈ qsmbSDPFeasible n) :
    ∃ σ : Equiv.Perm (Fin n),
      let x' := p.1 ∘ σ
      let X' := p.2.submatrix σ σ
      Monotone x' ∧
      (x', X') ∈ qsmbSDPFeasible n ∧
      sdpObj (Q.submatrix σ σ) (c ∘ σ) κ (x', X') = sdpObj Q c κ p ∧
      borderedRank x' X' = borderedRank p.1 p.2 ∧
      activeRLTCount x' X' = activeRLTCount p.1 p.2 ∧
      IsSubmodularMatrix (Q.submatrix σ σ) ∧
      (Q.submatrix σ σ).IsSymm ∧
      qsmbOptVal (Q.submatrix σ σ) (c ∘ σ) κ = qsmbOptVal Q c κ ∧
      qsmbSDPOptVal (Q.submatrix σ σ) (c ∘ σ) κ = qsmbSDPOptVal Q c κ ∧
      (IsQSMBSDPOptimal Q c κ p →
        IsQSMBSDPOptimal (Q.submatrix σ σ) (c ∘ σ) κ (x', X')) := by
  let σ : Equiv.Perm (Fin n) := Tuple.sort p.1
  refine ⟨σ, Tuple.monotone_sort p.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun hopt ↦ ?_⟩
  · exact (permAction_mem_qsmbSDPFeasible_iff σ p).mpr hp
  · exact sdpObj_perm σ Q c κ p
  · exact borderedRank_perm σ p.1 p.2
  · exact activeRLTCount_perm σ p.1 p.2
  · exact isSubmodularMatrix_perm σ hsub
  · exact isSymm_perm σ hQ
  · exact qsmbOptVal_perm σ Q c κ
  · exact qsmbSDPOptVal_perm σ Q c κ
  · exact isQSMBSDPOptimal_perm σ hopt

end SortingByX

end Papers.arxiv_2504_03996
