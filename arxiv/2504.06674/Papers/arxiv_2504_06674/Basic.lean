module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong Lu, Qi Shen, "The row left rank of a
   quaternion unit gain graph in terms of maximum degree", arXiv:2504.06674,
   https://arxiv.org/abs/2504.06674. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2504_06674/README.md.
-/

public import PaperLib.LinearAlgebra.NoncommMatrix.RankOperations
public import Mathlib.Analysis.Quaternion
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Walk.Basic

import Mathlib.Tactic.FinCases

/-!
# Quaternion Unit Gain Graphs, Adjacency Ranks, and Cycle Types

Formalization of Section 1 and Definition 2.1 of Yong Lu and Qi Shen, *"The row left rank of a
quaternion unit gain graph in terms of maximum degree"* (`arXiv:2504.06674`).

## Main definitions

- `Papers.arxiv_2504_06674.QuatUnitGainGraph`: a quaternion unit gain graph `Φ = (G, U(ℍ), φ)` on
  vertex type `V`, consisting of an underlying simple graph `G` and unit-quaternion gains satisfying
  `φ(v, u) = star (φ(u, v))` on edges and `0` on non-edges.
- `QuatUnitGainGraph.adjMatrix`: the Hermitian adjacency matrix `A(Φ) : Matrix V V ℍ`.
- `QuatUnitGainGraph.rowLeftRank`, `rowRightRank`, `colLeftRank`, `colRightRank`: the four
  quaternion matrix ranks of `A(Φ)` (with `rowLeftRank` serving as the paper's `r(G^φ)`).
- `QuatUnitGainGraph.induce`, `deleteVerts`, `deleteVert`, `switch`, `Iso`: induced subgraphs,
  vertex deletions, unitary diagonal switching, and gain-preserving isomorphisms.
- `QuatUnitGainGraph.walkGain`, `CycleType`, `cycleTypeOfGain`, `QuatUnitGainGraph.cycleType`:
  walk gains and the four cycle types of Definition 2.1, together with rotation, reversal, and
  switching invariance (using `normSq_eq_one_of_norm_eq_one`, `mul_star_eq_one_of_norm_eq_one`,
  `star_mul_eq_one_of_norm_eq_one`, `inv_eq_star_of_norm_eq_one`, and `re_conj_eq_re`).

## Main results

- `Papers.arxiv_2504_06674.lemma_1_1`: Lemma 1.1 (row left rank = column right rank, and row
  right rank = column left rank for any quaternion matrix).
- `Papers.arxiv_2504_06674.example_1_1`: Example 1.1 (concrete `2 × 2` matrices `A'` and `A` over
  `ℍ` with ranks `(1, 1, 1, 1)` and `(1, 2, 2, 1)` respectively).
-/

@[expose] public section

namespace Papers.arxiv_2504_06674

open scoped Matrix Quaternion

/-! ### Quaternion unit helpers and matrix rank definitions -/

section QuatHelpers

/-- Imaginary quaternion units `i, j, k : ℍ`. -/
def qI : ℍ := ⟨0, 1, 0, 0⟩
/-- Imaginary quaternion unit `j : ℍ`. -/
def qJ : ℍ := ⟨0, 0, 1, 0⟩
/-- Imaginary quaternion unit `k : ℍ`. -/
def qK : ℍ := ⟨0, 0, 0, 1⟩

@[simp] theorem norm_qI : ‖qI‖ = 1 := by
  rw [← Real.sqrt_mul_self (norm_nonneg qI), ← Quaternion.normSq_eq_norm_mul_self,
    Quaternion.normSq_def']
  simp [qI]

@[simp] theorem norm_qJ : ‖qJ‖ = 1 := by
  rw [← Real.sqrt_mul_self (norm_nonneg qJ), ← Quaternion.normSq_eq_norm_mul_self,
    Quaternion.normSq_def']
  simp [qJ]

@[simp] theorem norm_qK : ‖qK‖ = 1 := by
  rw [← Real.sqrt_mul_self (norm_nonneg qK), ← Quaternion.normSq_eq_norm_mul_self,
    Quaternion.normSq_def']
  simp [qK]

@[simp] theorem qI_re : qI.re = 0 := rfl
@[simp] theorem qI_imI : qI.imI = 1 := rfl
@[simp] theorem qJ_re : qJ.re = 0 := rfl
@[simp] theorem qJ_imI : qJ.imI = 0 := rfl
@[simp] theorem qJ_imJ : qJ.imJ = 1 := rfl
@[simp] theorem qK_re : qK.re = 0 := rfl
@[simp] theorem qK_imK : qK.imK = 1 := rfl

theorem re_mul_comm (a b : ℍ) : (a * b).re = (b * a).re := by
  simp only [Quaternion.re_mul]
  ring

theorem normSq_eq_one_of_norm_eq_one {q : ℍ} (hq : ‖q‖ = 1) : Quaternion.normSq q = 1 := by
  rw [Quaternion.normSq_eq_norm_mul_self, hq, mul_one]

theorem mul_star_eq_one_of_norm_eq_one {q : ℍ} (hq : ‖q‖ = 1) : q * star q = 1 := by
  rw [Quaternion.self_mul_star, normSq_eq_one_of_norm_eq_one hq, Quaternion.coe_one]

theorem star_mul_eq_one_of_norm_eq_one {q : ℍ} (hq : ‖q‖ = 1) : star q * q = 1 := by
  rw [Quaternion.star_mul_self, normSq_eq_one_of_norm_eq_one hq, Quaternion.coe_one]

theorem inv_eq_star_of_norm_eq_one {q : ℍ} (hq : ‖q‖ = 1) : q⁻¹ = star q := by
  rw [Quaternion.inv_def, normSq_eq_one_of_norm_eq_one hq, inv_one, one_smul]

theorem ne_zero_of_norm_eq_one {q : ℍ} (hq : ‖q‖ = 1) : q ≠ 0 := by
  intro h0
  rw [h0, norm_zero] at hq
  exact zero_ne_one hq

theorem conj_coe_real_eq_self (r : ℝ) {a : ℍ} (ha : ‖a‖ = 1) :
    star a * (r : ℍ) * a = (r : ℍ) := by
  rw [← Quaternion.coe_commutes r (star a), mul_assoc,
    star_mul_eq_one_of_norm_eq_one ha, mul_one]

theorem re_conj_eq_re (q : ℍ) {a : ℍ} (ha : ‖a‖ = 1) : (star a * q * a).re = q.re := by
  rw [re_mul_comm, ← mul_assoc, mul_star_eq_one_of_norm_eq_one ha, one_mul]

/-- Row left rank of a quaternion matrix `A : Matrix m n ℍ`. -/
noncomputable def matRowLeftRank {m n : Type*} [Fintype m] (A : Matrix m n ℍ) : ℕ :=
  Module.finrank ℍ A.leftRowSpace

/-- Row right rank of a quaternion matrix `A : Matrix m n ℍ`. -/
noncomputable def matRowRightRank {m n : Type*} [Fintype m] (A : Matrix m n ℍ) : ℕ :=
  Module.finrank ℍᵐᵒᵖ A.rightRowSpace

/-- Column left rank of a quaternion matrix `A : Matrix m n ℍ`. -/
noncomputable def matColLeftRank {m n : Type*} [Fintype n] (A : Matrix m n ℍ) : ℕ :=
  Module.finrank ℍ A.leftColSpace

/-- Column right rank of a quaternion matrix `A : Matrix m n ℍ`. -/
noncomputable def matColRightRank {m n : Type*} [Fintype n] (A : Matrix m n ℍ) : ℕ :=
  Module.finrank ℍᵐᵒᵖ A.rightColSpace

/-- **Lemma 1.1 (`le:1.1`)**: For any quaternion matrix `A : Matrix m n ℍ`, the row left rank
equals the column right rank, and the row right rank equals the column left rank. -/
theorem lemma_1_1 {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℍ) :
    matRowLeftRank A = matColRightRank A ∧ matRowRightRank A = matColLeftRank A := by
  refine ⟨?_, ?_⟩
  · exact (Matrix.finrank_rightColSpace_eq_finrank_leftRowSpace A).symm
  · exact Matrix.finrank_rightRowSpace_eq_finrank_leftColSpace A

/-- **Example 1.1 (`ex:1.1`)**: Concrete `2 × 2` quaternion matrices `A' = [[1, i], [-i, 1]]` and
`A = [[1 - ji, j + i], [-i, 1]]`: `A'` has all four ranks equal to `1`, whereas `A` has row left
rank `1`, column right rank `1`, row right rank `2`, and column left rank `2`. -/
theorem example_1_1 :
    let A' : Matrix (Fin 2) (Fin 2) ℍ :=
      Matrix.of fun r c ↦ match r, c with | 0, 0 => 1 | 0, 1 => qI | 1, 0 => -qI | 1, 1 => 1
    let A : Matrix (Fin 2) (Fin 2) ℍ :=
      Matrix.of fun r c ↦ match r, c with
        | 0, 0 => 1 - qJ * qI | 0, 1 => qJ + qI | 1, 0 => -qI | 1, 1 => 1
    (matRowLeftRank A' = 1 ∧ matRowRightRank A' = 1 ∧
      matColLeftRank A' = 1 ∧ matColRightRank A' = 1) ∧
    (matRowLeftRank A = 1 ∧ matRowRightRank A = 2 ∧
      matColLeftRank A = 2 ∧ matColRightRank A = 1) := by
  dsimp only
  let A' : Matrix (Fin 2) (Fin 2) ℍ :=
    Matrix.of fun r c ↦ match r, c with | 0, 0 => 1 | 0, 1 => qI | 1, 0 => -qI | 1, 1 => 1
  have hA'_col1 : A'.col 1 = MulOpposite.op qI • A'.col 0 := funext fun r ↦ by
    fin_cases r <;> (apply QuaternionAlgebra.ext <;> simp [A', qI])
  have hA'_col0_ne : A'.col 0 ≠ 0 := fun h0 ↦ by
    have hre := congrArg QuaternionAlgebra.re (congrFun h0 0)
    simp [A'] at hre
  have hA'_rc : A'.rightColSpace = Submodule.span ℍᵐᵒᵖ {A'.col 0} := by
    rw [Matrix.rightColSpace_eq_span_cols]
    refine le_antisymm (Submodule.span_le.mpr ?_)
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Submodule.subset_span ⟨0, rfl⟩)))
    rintro _ ⟨c, rfl⟩
    fin_cases c
    · exact Submodule.subset_span rfl
    · change A'.col 1 ∈ _
      rw [hA'_col1]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  have hA'_cr : matColRightRank A' = 1 := by
    rw [matColRightRank, hA'_rc, finrank_span_singleton hA'_col0_ne]
  have hA'_rl : matRowLeftRank A' = 1 := (lemma_1_1 A').1.trans hA'_cr
  have hA'T_col1 : A'ᵀ.col 1 = MulOpposite.op (-qI) • A'ᵀ.col 0 := funext fun r ↦ by
    fin_cases r <;> (apply QuaternionAlgebra.ext <;> simp [A', qI])
  have hA'T_col0_ne : A'ᵀ.col 0 ≠ 0 := fun h0 ↦ by
    have hre := congrArg QuaternionAlgebra.re (congrFun h0 0)
    simp [A'] at hre
  have hA'T_rc : A'ᵀ.rightColSpace = Submodule.span ℍᵐᵒᵖ {A'ᵀ.col 0} := by
    rw [Matrix.rightColSpace_eq_span_cols]
    refine le_antisymm (Submodule.span_le.mpr ?_)
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Submodule.subset_span ⟨0, rfl⟩)))
    rintro _ ⟨c, rfl⟩
    fin_cases c
    · exact Submodule.subset_span rfl
    · change A'ᵀ.col 1 ∈ _
      rw [hA'T_col1]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  have hA'_rr : matRowRightRank A' = 1 := by
    rw [matRowRightRank, Matrix.rightRowSpace_def, hA'T_rc, finrank_span_singleton hA'T_col0_ne]
  have hA'_cl : matColLeftRank A' = 1 := (lemma_1_1 A').2.symm.trans hA'_rr
  let A : Matrix (Fin 2) (Fin 2) ℍ :=
    Matrix.of fun r c ↦ match r, c with
      | 0, 0 => 1 - qJ * qI | 0, 1 => qJ + qI | 1, 0 => -qI | 1, 1 => 1
  have hA_row0 : A.row 0 = (qJ + qI) • A.row 1 := funext fun c ↦ by
    fin_cases c <;> (apply QuaternionAlgebra.ext <;> simp [A, qI, qJ])
  have hA_row1_ne : A.row 1 ≠ 0 := fun h0 ↦ by
    have hre := congrArg QuaternionAlgebra.re (congrFun h0 1)
    simp [A] at hre
  have hA_lr : A.leftRowSpace = Submodule.span ℍ {A.row 1} := by
    rw [Matrix.leftRowSpace_eq_span_rows]
    refine le_antisymm (Submodule.span_le.mpr ?_)
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Submodule.subset_span ⟨1, rfl⟩)))
    rintro _ ⟨r, rfl⟩
    fin_cases r
    · change A.row 0 ∈ _
      rw [hA_row0]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    · exact Submodule.subset_span rfl
  have hA_rl : matRowLeftRank A = 1 := by
    rw [matRowLeftRank, hA_lr, finrank_span_singleton hA_row1_ne]
  have hA_cr : matColRightRank A = 1 := (lemma_1_1 A).1.symm.trans hA_rl
  have hAT_inj : Function.Injective Aᵀ.rightMulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker, Matrix.rightMulVecLin_apply] at hx
    have h0 : (1 - qJ * qI) * x 0 + (-qI) * x 1 = 0 := by
      simpa [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hx 0
    have h1 : (qJ + qI) * x 0 + x 1 = 0 := by
      simpa [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hx 1
    have hx1 : x 1 = -((qJ + qI) * x 0) := eq_neg_of_add_eq_zero_right h1
    have h2 : (1 - qJ * qI + qI * (qJ + qI)) * x 0 = 0 := by
      rw [hx1] at h0
      simpa only [neg_mul, mul_neg, neg_neg, mul_assoc, add_mul] using h0
    have hcoef_ne : (1 - qJ * qI + qI * (qJ + qI) : ℍ) ≠ 0 := fun hc ↦ by
      have hk := congrArg QuaternionAlgebra.imK hc
      simp [qI, qJ] at hk
    have hx0 : x 0 = 0 := (mul_eq_zero.mp h2).resolve_left hcoef_ne
    have hx1' : x 1 = 0 := by rw [hx1, hx0, mul_zero, neg_zero]
    exact funext fun c ↦ by fin_cases c <;> assumption
  have hAT_unit : IsUnit Aᵀ := (Matrix.isUnit_iff_injective_rightMulVecLin Aᵀ).mpr hAT_inj
  have hAT_rank : Aᵀ.divRingRank = 2 := by
    simpa using (Matrix.isUnit_iff_divRingRank_eq Aᵀ).mp hAT_unit
  have hA_rr : matRowRightRank A = 2 := by
    rw [matRowRightRank, Matrix.rightRowSpace_def, ← Matrix.divRingRank_def, hAT_rank]
  have hA_cl : matColLeftRank A = 2 := (lemma_1_1 A).2.symm.trans hA_rr
  exact ⟨⟨hA'_rl, hA'_rr, hA'_cl, hA'_cr⟩, ⟨hA_rl, hA_rr, hA_cl, hA_cr⟩⟩

end QuatHelpers

/-! ### Quaternion unit gain graphs: core structure and adjacency matrix -/

/-- A **quaternion unit gain graph** `Φ = (G, U(ℍ), φ)` on vertex type `V`, consisting of an
underlying simple graph `G` and a gain function `φ : V → V → ℍ` taking unit-quaternion values on
adjacent pairs, satisfying `φ(v, u) = star (φ(u, v))` on edges and `0` on non-edges. -/
@[ext]
structure QuatUnitGainGraph (V : Type*) where
  /-- Underlying simple graph. -/
  graph : SimpleGraph V
  /-- Oriented gain function (zero on non-edges). -/
  gain : V → V → ℍ
  /-- Gains on edges have modulus `1`. -/
  gain_unit : ∀ ⦃u v : V⦄, graph.Adj u v → ‖gain u v‖ = 1
  /-- Opposite orientations have conjugate gains. -/
  gain_symm : ∀ ⦃u v : V⦄, graph.Adj u v → gain v u = star (gain u v)
  /-- Non-adjacent pairs carry gain `0`. -/
  gain_nonadj : ∀ ⦃u v : V⦄, ¬ graph.Adj u v → gain u v = 0

namespace QuatUnitGainGraph

variable {V W : Type*}

/-- Gain on an adjacent pair is nonzero. -/
theorem gain_ne_zero (Φ : QuatUnitGainGraph V) {u v : V} (h : Φ.graph.Adj u v) :
    Φ.gain u v ≠ 0 :=
  ne_zero_of_norm_eq_one (Φ.gain_unit h)

/-- Gain on the reverse edge equals the multiplicative inverse of the forward gain. -/
theorem gain_symm_eq_inv (Φ : QuatUnitGainGraph V) {u v : V} (h : Φ.graph.Adj u v) :
    Φ.gain v u = (Φ.gain u v)⁻¹ := by
  rw [Φ.gain_symm h, inv_eq_star_of_norm_eq_one (Φ.gain_unit h)]

@[simp]
theorem gain_self (Φ : QuatUnitGainGraph V) (v : V) : Φ.gain v v = 0 :=
  Φ.gain_nonadj (Φ.graph.loopless.irrefl v)

theorem gain_mul_gain_symm (Φ : QuatUnitGainGraph V) {u v : V} (h : Φ.graph.Adj u v) :
    Φ.gain u v * Φ.gain v u = 1 := by
  rw [Φ.gain_symm h, mul_star_eq_one_of_norm_eq_one (Φ.gain_unit h)]

theorem gain_symm_mul_gain (Φ : QuatUnitGainGraph V) {u v : V} (h : Φ.graph.Adj u v) :
    Φ.gain v u * Φ.gain u v = 1 := by
  rw [Φ.gain_symm h, star_mul_eq_one_of_norm_eq_one (Φ.gain_unit h)]

/-- Construct a `QuatUnitGainGraph` from an arbitrary simple graph by assigning trivial gain `1` to
every edge. -/
noncomputable def trivial (G : SimpleGraph V) : QuatUnitGainGraph V where
  graph := G
  gain u v := by classical exact if G.Adj u v then 1 else 0
  gain_unit u v h := by classical simp [h]
  gain_symm u v h := by classical simp [h, h.symm]
  gain_nonadj u v h := by classical simp [h]

/-- Unfolding equation for `trivial.gain`. -/
@[simp]
theorem trivial_gain (G : SimpleGraph V) (u v : V) :
    (trivial G).gain u v = by classical exact if G.Adj u v then 1 else 0 := rfl

@[simp]
theorem trivial_graph (G : SimpleGraph V) : (trivial G).graph = G := rfl

/-- Construct a `QuatUnitGainGraph` from a simple graph on a linearly ordered vertex type and gains
specified on ordered pairs `u < v`. -/
def mkOfLT [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : V → V → ℍ) (hunit : ∀ ⦃u v : V⦄, u < v → G.Adj u v → ‖φ u v‖ = 1) :
    QuatUnitGainGraph V where
  graph := G
  gain u v := if G.Adj u v then (if u < v then φ u v else star (φ v u)) else 0
  gain_unit u v h := by
    simp only [h, ↓reduceIte]
    split_ifs with huv
    · exact hunit huv h
    · have hlt : v < u := lt_of_le_of_ne (not_lt.mp huv) h.symm.ne
      rw [Quaternion.norm_star]
      exact hunit hlt h.symm
  gain_symm u v h := by
    simp only [h, h.symm, ↓reduceIte]
    split_ifs with hvu huv huv
    · exact (lt_asymm hvu huv).elim
    · rw [star_star]
    · simp
    · exact (h.ne (le_antisymm (not_lt.mp hvu) (not_lt.mp huv))).elim
  gain_nonadj u v h := by simp [h]

@[simp]
theorem mkOfLT_graph [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : V → V → ℍ) (hunit : ∀ ⦃u v : V⦄, u < v → G.Adj u v → ‖φ u v‖ = 1) :
    (mkOfLT G φ hunit).graph = G := rfl

@[simp]
theorem mkOfLT_gain [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : V → V → ℍ) (hunit : ∀ ⦃u v : V⦄, u < v → G.Adj u v → ‖φ u v‖ = 1) (u v : V) :
    (mkOfLT G φ hunit).gain u v =
      if G.Adj u v then (if u < v then φ u v else star (φ v u)) else 0 := rfl

/-- The Hermitian adjacency matrix `A(Φ)` of `Φ`. -/
def adjMatrix (Φ : QuatUnitGainGraph V) : Matrix V V ℍ :=
  Matrix.of Φ.gain

@[simp]
theorem adjMatrix_apply (Φ : QuatUnitGainGraph V) (u v : V) :
    Φ.adjMatrix u v = Φ.gain u v := rfl

/-- The adjacency matrix `A(Φ)` is Hermitian. -/
theorem isHermitian_adjMatrix (Φ : QuatUnitGainGraph V) : Φ.adjMatrix.IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j ↦ ?_
  by_cases h : Φ.graph.Adj i j
  · simp [adjMatrix, Φ.gain_symm h]
  · have h' : ¬ Φ.graph.Adj j i := fun hji ↦ h hji.symm
    simp [adjMatrix, Φ.gain_nonadj h, Φ.gain_nonadj h']

/-- The row left rank `r(Φ)` of `Φ`, defined as `Φ.adjMatrix.divRingRank` (equivalently
`Module.finrank ℍ Φ.adjMatrix.leftRowSpace`). -/
noncomputable def rowLeftRank [Fintype V] (Φ : QuatUnitGainGraph V) : ℕ :=
  Φ.adjMatrix.divRingRank

theorem rowLeftRank_def [Fintype V] (Φ : QuatUnitGainGraph V) :
    Φ.rowLeftRank = Φ.adjMatrix.divRingRank := rfl

/-- The row right rank of `Φ`. -/
noncomputable def rowRightRank [Fintype V] (Φ : QuatUnitGainGraph V) : ℕ :=
  matRowRightRank Φ.adjMatrix

/-- The column left rank of `Φ`. -/
noncomputable def colLeftRank [Fintype V] (Φ : QuatUnitGainGraph V) : ℕ :=
  matColLeftRank Φ.adjMatrix

/-- The column right rank of `Φ`. -/
noncomputable def colRightRank [Fintype V] (Φ : QuatUnitGainGraph V) : ℕ :=
  matColRightRank Φ.adjMatrix

theorem rowLeftRank_eq_finrank_leftRowSpace [Fintype V] (Φ : QuatUnitGainGraph V) :
    Φ.rowLeftRank = Module.finrank ℍ Φ.adjMatrix.leftRowSpace :=
  Matrix.divRingRank_eq_finrank_leftRowSpace Φ.adjMatrix

theorem rowLeftRank_eq_colRightRank [Fintype V] (Φ : QuatUnitGainGraph V) :
    Φ.rowLeftRank = Φ.colRightRank := by
  rw [rowLeftRank, Matrix.divRingRank_def, colRightRank, matColRightRank]

theorem rowRightRank_eq_colLeftRank [Fintype V] (Φ : QuatUnitGainGraph V) :
    Φ.rowRightRank = Φ.colLeftRank :=
  (lemma_1_1 Φ.adjMatrix).2

@[simp]
theorem rowLeftRank_trivial_eq_rank [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (trivial G).rowLeftRank = (G.adjMatrix ℝ).rank := by
  rw [rowLeftRank]
  let f : ℝ →+* ℍ := algebraMap ℝ ℍ
  have hadj : (trivial G).adjMatrix = (G.adjMatrix ℝ).map f := by
    refine Matrix.ext fun u v ↦ ?_
    by_cases h : G.Adj u v
    · simp [trivial, SimpleGraph.adjMatrix_apply, h, f]
    · simp [trivial, SimpleGraph.adjMatrix_apply, h, f]
  rw [hadj, Matrix.divRingRank_map_of_field]

/-! ### Induced subgraphs, vertex deletion, switching, and isomorphism -/

/-- Induced quaternion unit gain subgraph `Φ[S]` on a subset `S : Set V`. -/
def induce (Φ : QuatUnitGainGraph V) (S : Set V) : QuatUnitGainGraph S where
  graph := Φ.graph.induce S
  gain u v := Φ.gain u.1 v.1
  gain_unit _ _ h := Φ.gain_unit h
  gain_symm _ _ h := Φ.gain_symm h
  gain_nonadj _ _ h := Φ.gain_nonadj h

@[simp]
theorem induce_graph (Φ : QuatUnitGainGraph V) (S : Set V) :
    (Φ.induce S).graph = Φ.graph.induce S := rfl

@[simp]
theorem induce_gain (Φ : QuatUnitGainGraph V) (S : Set V) (u v : S) :
    (Φ.induce S).gain u v = Φ.gain u.1 v.1 := rfl

@[simp]
theorem adjMatrix_induce (Φ : QuatUnitGainGraph V) (S : Set V) :
    (Φ.induce S).adjMatrix = Φ.adjMatrix.submatrix Subtype.val Subtype.val := rfl

/-- Deletion of a vertex set `U : Set V`: `Φ - U := Φ[Uᶜ]`. -/
abbrev deleteVerts (Φ : QuatUnitGainGraph V) (U : Set V) : QuatUnitGainGraph (Uᶜ : Set V) :=
  Φ.induce Uᶜ

/-- Deletion of a single vertex `x : V`: `Φ - x := Φ[{x}ᶜ]`. -/
abbrev deleteVert (Φ : QuatUnitGainGraph V) (x : V) : QuatUnitGainGraph ({x}ᶜ : Set V) :=
  Φ.induce {x}ᶜ

/-- Unitary diagonal switching of `Φ` by `d : V → ℍ` (requiring `∀ v, ‖d v‖ = 1`). -/
def switch (Φ : QuatUnitGainGraph V) (d : V → ℍ) (hd : ∀ v : V, ‖d v‖ = 1) :
    QuatUnitGainGraph V where
  graph := Φ.graph
  gain u v := d u * Φ.gain u v * star (d v)
  gain_unit u v h := by
    rw [norm_mul, norm_mul, hd u, Quaternion.norm_star, hd v, Φ.gain_unit h, mul_one, mul_one]
  gain_symm u v h := by
    rw [Φ.gain_symm h, star_mul, star_mul, star_star, mul_assoc]
  gain_nonadj u v h := by
    rw [Φ.gain_nonadj h, mul_zero, zero_mul]

@[simp]
theorem switch_graph (Φ : QuatUnitGainGraph V) (d : V → ℍ) (hd : ∀ v : V, ‖d v‖ = 1) :
    (Φ.switch d hd).graph = Φ.graph := rfl

@[simp]
theorem switch_gain (Φ : QuatUnitGainGraph V) (d : V → ℍ) (hd : ∀ v : V, ‖d v‖ = 1)
    (u v : V) :
    (Φ.switch d hd).gain u v = d u * Φ.gain u v * star (d v) := rfl

theorem adjMatrix_switch [Fintype V] [DecidableEq V] (Φ : QuatUnitGainGraph V) (d : V → ℍ)
    (hd : ∀ v : V, ‖d v‖ = 1) :
    (Φ.switch d hd).adjMatrix =
      Matrix.diagonal d * Φ.adjMatrix * (Matrix.diagonal d)ᴴ := by
  refine Matrix.ext fun u v ↦ ?_
  simp [switch, Matrix.mul_apply, Matrix.diagonal_apply, mul_assoc]

/-- Unitary diagonal switching preserves `rowLeftRank`. -/
theorem rowLeftRank_switch [Fintype V] (Φ : QuatUnitGainGraph V) (d : V → ℍ)
    (hd : ∀ v : V, ‖d v‖ = 1) :
    (Φ.switch d hd).rowLeftRank = Φ.rowLeftRank := by
  classical
  rw [rowLeftRank, rowLeftRank, adjMatrix_switch]
  exact Matrix.divRingRank_diagonal_mul_conjTranspose_diagonal Φ.adjMatrix
    (fun v ↦ ne_zero_of_norm_eq_one (hd v))

/-- Gain-preserving isomorphism between quaternion unit gain graphs. -/
structure Iso (Φ₁ : QuatUnitGainGraph V) (Φ₂ : QuatUnitGainGraph W) where
  /-- Underlying vertex bijection. -/
  toEquiv : V ≃ W
  /-- Adjacency preservation. -/
  map_adj_iff' : ∀ {u v : V}, Φ₂.graph.Adj (toEquiv u) (toEquiv v) ↔ Φ₁.graph.Adj u v
  /-- Gain preservation. -/
  map_gain' : ∀ u v : V, Φ₂.gain (toEquiv u) (toEquiv v) = Φ₁.gain u v

/-- Induced isomorphism of underlying simple graphs. -/
def Iso.toGraphIso {Φ₁ : QuatUnitGainGraph V} {Φ₂ : QuatUnitGainGraph W} (e : Iso Φ₁ Φ₂) :
    Φ₁.graph ≃g Φ₂.graph where
  toEquiv := e.toEquiv
  map_rel_iff' := e.map_adj_iff'

/-- Reflexivity of gain-graph isomorphism. -/
def Iso.refl (Φ : QuatUnitGainGraph V) : Iso Φ Φ where
  toEquiv := Equiv.refl V
  map_adj_iff' := Iff.rfl
  map_gain' _ _ := rfl

/-- Symmetry of gain-graph isomorphism. -/
def Iso.symm {Φ₁ : QuatUnitGainGraph V} {Φ₂ : QuatUnitGainGraph W} (e : Iso Φ₁ Φ₂) :
    Iso Φ₂ Φ₁ where
  toEquiv := e.toEquiv.symm
  map_adj_iff' := by
    intro u v
    simpa using (e.map_adj_iff' (u := e.toEquiv.symm u) (v := e.toEquiv.symm v)).symm
  map_gain' u v := by
    simpa using (e.map_gain' (e.toEquiv.symm u) (e.toEquiv.symm v)).symm

/-- Transitivity of gain-graph isomorphism. -/
def Iso.trans {U : Type*} {Φ₁ : QuatUnitGainGraph V} {Φ₂ : QuatUnitGainGraph W}
    {Φ₃ : QuatUnitGainGraph U} (e₁ : Iso Φ₁ Φ₂) (e₂ : Iso Φ₂ Φ₃) : Iso Φ₁ Φ₃ where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_adj_iff' := by
    intro u v
    exact (e₂.map_adj_iff' (u := e₁.toEquiv u) (v := e₁.toEquiv v)).trans e₁.map_adj_iff'
  map_gain' u v := by
    simpa using (e₂.map_gain' (e₁.toEquiv u) (e₁.toEquiv v)).trans (e₁.map_gain' u v)

/-- Isomorphic `QuatUnitGainGraph`s have equal `rowLeftRank`. -/
theorem Iso.rowLeftRank_eq [Fintype V] [Fintype W] {Φ₁ : QuatUnitGainGraph V}
    {Φ₂ : QuatUnitGainGraph W} (e : Iso Φ₁ Φ₂) :
    Φ₁.rowLeftRank = Φ₂.rowLeftRank := by
  have hre : Φ₂.adjMatrix.reindex e.toEquiv.symm e.toEquiv.symm = Φ₁.adjMatrix := by
    refine Matrix.ext fun u v ↦ ?_
    simp [Matrix.reindex_apply, e.map_gain']
  rw [rowLeftRank, rowLeftRank, ← hre, Matrix.divRingRank_reindex]

/-- Transport `Φ` along a vertex equivalence `e : V ≃ W`. -/
def comap (Φ : QuatUnitGainGraph W) (e : V ≃ W) : QuatUnitGainGraph V where
  graph := Φ.graph.comap e
  gain u v := Φ.gain (e u) (e v)
  gain_unit _ _ h := Φ.gain_unit h
  gain_symm _ _ h := Φ.gain_symm h
  gain_nonadj _ _ h := Φ.gain_nonadj h

/-- Canonical isomorphism `Φ.comap e ≃ Φ`. -/
def comapIso (Φ : QuatUnitGainGraph W) (e : V ≃ W) : Iso (Φ.comap e) Φ where
  toEquiv := e
  map_adj_iff' := Iff.rfl
  map_gain' _ _ := rfl

/-! ### Walk gains and Cycle Types 1–4 (Definition 2.1) -/

/-- Gain product along a walk `w : Φ.graph.Walk u v`. -/
def walkGain (Φ : QuatUnitGainGraph V) : ∀ {u v : V}, Φ.graph.Walk u v → ℍ
  | _, _, .nil => 1
  | u, _, .cons (v := v) _ w => Φ.gain u v * Φ.walkGain w

@[simp]
theorem walkGain_nil (Φ : QuatUnitGainGraph V) (u : V) :
    Φ.walkGain (.nil : Φ.graph.Walk u u) = 1 := rfl

@[simp]
theorem walkGain_cons (Φ : QuatUnitGainGraph V) {u v w : V} (h : Φ.graph.Adj u v)
    (p : Φ.graph.Walk v w) :
    Φ.walkGain (.cons h p) = Φ.gain u v * Φ.walkGain p := rfl

theorem walkGain_append (Φ : QuatUnitGainGraph V) {u v w : V}
    (p : Φ.graph.Walk u v) (q : Φ.graph.Walk v w) :
    Φ.walkGain (p.append q) = Φ.walkGain p * Φ.walkGain q := by
  induction p with
  | nil => simp
  | cons h p ih => simp [ih, mul_assoc]

@[simp]
theorem norm_walkGain (Φ : QuatUnitGainGraph V) {u v : V} (p : Φ.graph.Walk u v) :
    ‖Φ.walkGain p‖ = 1 := by
  induction p with
  | nil => simp
  | cons h p ih => rw [walkGain_cons, norm_mul, Φ.gain_unit h, ih, one_mul]

theorem walkGain_reverse (Φ : QuatUnitGainGraph V) {u v : V} (p : Φ.graph.Walk u v) :
    Φ.walkGain p.reverse = star (Φ.walkGain p) := by
  induction p with
  | nil => simp
  | cons h p ih =>
      rw [SimpleGraph.Walk.reverse_cons, walkGain_append, walkGain_cons, walkGain_cons,
        walkGain_nil, mul_one, ih, star_mul, Φ.gain_symm h]

theorem walkGain_switch (Φ : QuatUnitGainGraph V) (d : V → ℍ) (hd : ∀ v : V, ‖d v‖ = 1)
    {u v : V} (p : Φ.graph.Walk u v) :
    (Φ.switch d hd).walkGain p = d u * Φ.walkGain p * star (d v) := by
  induction p with
  | nil =>
      change (Φ.switch d hd).walkGain (.nil : (Φ.switch d hd).graph.Walk _ _) =
        d _ * 1 * star (d _)
      rw [walkGain_nil, mul_one, mul_star_eq_one_of_norm_eq_one (hd _)]
  | @cons u x v h p ih =>
      have hcons : (Φ.switch d hd).walkGain (.cons h p : (Φ.switch d hd).graph.Walk u v) =
          (Φ.switch d hd).gain u x * (Φ.switch d hd).walkGain p := rfl
      change (Φ.switch d hd).walkGain (.cons h p : (Φ.switch d hd).graph.Walk u v) = _
      rw [hcons, ih, walkGain_cons]
      change (d u * Φ.gain u x * star (d x)) * (d x * Φ.walkGain p * star (d v)) =
        d u * (Φ.gain u x * Φ.walkGain p) * star (d v)
      calc
        (d u * Φ.gain u x * star (d x)) * (d x * Φ.walkGain p * star (d v))
            = d u * Φ.gain u x * (star (d x) * d x) * Φ.walkGain p * star (d v) := by
              simp only [mul_assoc]
        _ = d u * Φ.gain u x * 1 * Φ.walkGain p * star (d v) := by
              rw [star_mul_eq_one_of_norm_eq_one (hd x)]
        _ = d u * (Φ.gain u x * Φ.walkGain p) * star (d v) := by
              simp only [mul_one, mul_assoc]

theorem walkGain_rotate_eq_conj (Φ : QuatUnitGainGraph V) {u v : V}
    (p : Φ.graph.Walk u v) (q : Φ.graph.Walk v u) :
    Φ.walkGain (q.append p) = star (Φ.walkGain p) * Φ.walkGain (p.append q) * Φ.walkGain p := by
  calc
    Φ.walkGain (q.append p) = Φ.walkGain q * Φ.walkGain p := Φ.walkGain_append q p
    _ = 1 * Φ.walkGain q * Φ.walkGain p := by rw [one_mul]
    _ = (star (Φ.walkGain p) * Φ.walkGain p) * Φ.walkGain q * Φ.walkGain p := by
      rw [star_mul_eq_one_of_norm_eq_one (Φ.norm_walkGain p)]
    _ = star (Φ.walkGain p) * Φ.walkGain (p.append q) * Φ.walkGain p := by
      simp only [Φ.walkGain_append p q, mul_assoc]

/-- The four cycle types of Definition 2.1 (`de:2.1`). -/
inductive CycleType
  | type1
  | type2
  | type3
  | type4
  deriving DecidableEq, Repr

/-- Cycle type determined by cycle length `n` and closed-walk gain `q` (`de:2.1`). -/
noncomputable def cycleTypeOfGain (n : ℕ) (q : ℍ) : CycleType := by
  classical
  exact if Even n then
    if q = (((-1 : ℝ) ^ (n / 2) : ℝ) : ℍ) then .type1 else .type2
  else
    if ((((-1 : ℝ) ^ ((n - 1) / 2) : ℝ) : ℍ) * q).re ≠ 0 then .type3 else .type4

/-- Cycle type of a closed walk `c : Φ.graph.Walk v v`. -/
noncomputable def cycleType (Φ : QuatUnitGainGraph V) {v : V} (c : Φ.graph.Walk v v) :
    CycleType :=
  cycleTypeOfGain c.length (Φ.walkGain c)

theorem cycleType_def (Φ : QuatUnitGainGraph V) {v : V} (c : Φ.graph.Walk v v) :
    Φ.cycleType c = cycleTypeOfGain c.length (Φ.walkGain c) := rfl

theorem cycleTypeOfGain_even {n : ℕ} (hn : Even n) (q : ℍ) :
    cycleTypeOfGain n q =
      by classical exact if q = (((-1 : ℝ) ^ (n / 2) : ℝ) : ℍ) then .type1 else .type2 := by
  classical
  simp [cycleTypeOfGain, hn]

theorem cycleTypeOfGain_odd {n : ℕ} (hn : ¬ Even n) (q : ℍ) :
    cycleTypeOfGain n q =
      by classical
        exact if ((((-1 : ℝ) ^ ((n - 1) / 2) : ℝ) : ℍ) * q).re ≠ 0 then .type3 else .type4 := by
  classical
  simp [cycleTypeOfGain, hn]

theorem cycleTypeOfGain_four_eq_type1_iff (q : ℍ) :
    cycleTypeOfGain 4 q = .type1 ↔ q = 1 := by
  classical
  simp [cycleTypeOfGain, show Even 4 by decide]

theorem cycleTypeOfGain_conj (n : ℕ) (q : ℍ) {a : ℍ} (ha : ‖a‖ = 1) :
    cycleTypeOfGain n (star a * q * a) = cycleTypeOfGain n q := by
  classical
  by_cases hn : Even n
  · simp only [cycleTypeOfGain, hn, ↓reduceIte]
    have heq : star a * q * a = (((-1 : ℝ) ^ (n / 2) : ℝ) : ℍ) ↔
        q = (((-1 : ℝ) ^ (n / 2) : ℝ) : ℍ) := by
      constructor
      · intro h
        have hinv : a * (star a * q * a) * star a = q := by
          calc
            a * (star a * q * a) * star a
                = (a * star a) * q * (a * star a) := by simp only [mul_assoc]
            _ = 1 * q * 1 := by rw [mul_star_eq_one_of_norm_eq_one ha]
            _ = q := by simp
        calc
          q = a * (star a * q * a) * star a := hinv.symm
          _ = a * (((-1 : ℝ) ^ (n / 2) : ℝ) : ℍ) * star a := by rw [h]
          _ = (((-1 : ℝ) ^ (n / 2) : ℝ) : ℍ) := by
            rw [← star_star a]
            have hstar : ‖star a‖ = 1 := by simpa [Quaternion.norm_star] using ha
            simpa using conj_coe_real_eq_self ((-1 : ℝ) ^ (n / 2)) hstar
      · intro h
        rw [h]
        exact conj_coe_real_eq_self ((-1 : ℝ) ^ (n / 2)) ha
    simp only [heq]
  · simp only [cycleTypeOfGain, hn, ↓reduceIte]
    have hcomm : (((-1 : ℝ) ^ ((n - 1) / 2) : ℝ) : ℍ) * (star a * q * a) =
        star a * ((((-1 : ℝ) ^ ((n - 1) / 2) : ℝ) : ℍ) * q) * a := by
      rw [← mul_assoc, ← mul_assoc, Quaternion.coe_commutes]
      simp only [mul_assoc]
    rw [hcomm, re_conj_eq_re _ ha]

theorem cycleTypeOfGain_star (n : ℕ) (q : ℍ) :
    cycleTypeOfGain n (star q) = cycleTypeOfGain n q := by
  classical
  by_cases hn : Even n
  · simp only [cycleTypeOfGain, hn, ↓reduceIte]
    have heq : star q = (((-1 : ℝ) ^ (n / 2) : ℝ) : ℍ) ↔
        q = (((-1 : ℝ) ^ (n / 2) : ℝ) : ℍ) := by
      constructor <;> intro h <;> simpa using congrArg star h
    simp only [heq]
  · simp only [cycleTypeOfGain, hn, ↓reduceIte]
    have hre : ((((-1 : ℝ) ^ ((n - 1) / 2) : ℝ) : ℍ) * star q).re =
        (((((-1 : ℝ) ^ ((n - 1) / 2) : ℝ) : ℍ) * q)).re := by
      have hstar : star ((((-1 : ℝ) ^ ((n - 1) / 2) : ℝ) : ℍ) * q) =
          ((((-1 : ℝ) ^ ((n - 1) / 2) : ℝ) : ℍ) * star q) := by
        rw [star_mul, Quaternion.star_coe, Quaternion.coe_commutes]
      rw [← hstar, Quaternion.re_star]
    rw [hre]

theorem cycleType_reverse (Φ : QuatUnitGainGraph V) {v : V} (c : Φ.graph.Walk v v) :
    Φ.cycleType c.reverse = Φ.cycleType c := by
  rw [cycleType, cycleType, SimpleGraph.Walk.length_reverse, walkGain_reverse,
    cycleTypeOfGain_star]

theorem cycleType_rotate (Φ : QuatUnitGainGraph V) {u v : V}
    (p : Φ.graph.Walk u v) (q : Φ.graph.Walk v u) :
    Φ.cycleType (q.append p) = Φ.cycleType (p.append q) := by
  rw [cycleType, cycleType, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_append,
    add_comm q.length p.length, walkGain_rotate_eq_conj,
    cycleTypeOfGain_conj _ _ (Φ.norm_walkGain p)]

theorem cycleType_switch (Φ : QuatUnitGainGraph V) (d : V → ℍ) (hd : ∀ v : V, ‖d v‖ = 1)
    {v : V} (c : Φ.graph.Walk v v) :
    (Φ.switch d hd).cycleType c = Φ.cycleType c := by
  change cycleTypeOfGain c.length ((Φ.switch d hd).walkGain c) =
    cycleTypeOfGain c.length (Φ.walkGain c)
  rw [walkGain_switch]
  have hstar : ‖star (d v)‖ = 1 := by simpa [Quaternion.norm_star] using hd v
  have hconj : d v * Φ.walkGain c * star (d v) = star (star (d v)) * Φ.walkGain c * star (d v) := by
    rw [star_star]
  rw [hconj, cycleTypeOfGain_conj _ _ hstar]

/-- Canonical 4-cycle gain `φ_{u₁ v₁} φ_{v₁ u₂} φ_{u₂ v₂} φ_{v₂ u₁}` on four vertices. -/
def fourCycleGain (Φ : QuatUnitGainGraph V) (u₁ v₁ u₂ v₂ : V) : ℍ :=
  Φ.gain u₁ v₁ * Φ.gain v₁ u₂ * Φ.gain u₂ v₂ * Φ.gain v₂ u₁

theorem fourCycleGain_def (Φ : QuatUnitGainGraph V) (u₁ v₁ u₂ v₂ : V) :
    Φ.fourCycleGain u₁ v₁ u₂ v₂ =
      Φ.gain u₁ v₁ * Φ.gain v₁ u₂ * Φ.gain u₂ v₂ * Φ.gain v₂ u₁ := rfl

/-- A 4-cycle `(u₁, v₁, u₂, v₂)` in `Φ` is of Type 1 iff its gain product equals `1`. -/
def IsType1FourCycle (Φ : QuatUnitGainGraph V) (u₁ v₁ u₂ v₂ : V) : Prop :=
  Φ.fourCycleGain u₁ v₁ u₂ v₂ = 1

theorem isType1FourCycle_def (Φ : QuatUnitGainGraph V) (u₁ v₁ u₂ v₂ : V) :
    Φ.IsType1FourCycle u₁ v₁ u₂ v₂ ↔ Φ.fourCycleGain u₁ v₁ u₂ v₂ = 1 := Iff.rfl

theorem isType1FourCycle_iff_cycleType (Φ : QuatUnitGainGraph V) {u₁ v₁ u₂ v₂ : V}
    (h₁ : Φ.graph.Adj u₁ v₁) (h₂ : Φ.graph.Adj v₁ u₂)
    (h₃ : Φ.graph.Adj u₂ v₂) (h₄ : Φ.graph.Adj v₂ u₁) :
    Φ.IsType1FourCycle u₁ v₁ u₂ v₂ ↔
      Φ.cycleType (.cons h₁ (.cons h₂ (.cons h₃ (.cons h₄ .nil)))) = .type1 := by
  have hgain : Φ.walkGain (.cons h₁ (.cons h₂ (.cons h₃ (.cons h₄ .nil)))) =
      Φ.fourCycleGain u₁ v₁ u₂ v₂ := by
    simp [fourCycleGain, mul_assoc]
  rw [isType1FourCycle_def, cycleType, hgain]
  simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil]
  exact (cycleTypeOfGain_four_eq_type1_iff _).symm

/-- Predicate asserting that every `4`-cycle `(u₁, v₁, u₂, v₂)` in `Φ` (four pairwise distinct
vertices with `u₁ ~ v₁ ~ u₂ ~ v₂ ~ u₁`) is of Type 1. -/
def AllFourCyclesType1 (Φ : QuatUnitGainGraph V) : Prop :=
  ∀ u₁ v₁ u₂ v₂ : V, u₁ ≠ u₂ → v₁ ≠ v₂ →
    Φ.graph.Adj u₁ v₁ → Φ.graph.Adj v₁ u₂ → Φ.graph.Adj u₂ v₂ → Φ.graph.Adj v₂ u₁ →
    Φ.IsType1FourCycle u₁ v₁ u₂ v₂

end QuatUnitGainGraph

end Papers.arxiv_2504_06674
