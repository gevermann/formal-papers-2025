module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krystal Guo, Gordon F. Royle, "Cubic graphs
   with no eigenvalues in the interval (-2,0)", arXiv:2506.05861 (v1),
   https://arxiv.org/abs/2506.05861v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_05861.CycleCorona
public import Papers.arxiv_2506_05861.Defs
public import Papers.arxiv_2506_05861.GirthFourSubmatrix
public import Papers.arxiv_2506_05861.SpectralMatrix
public import Papers.arxiv_2506_05861.TutteEightCage

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Girth-Eight Antipodal Minor, Short-Walk Engine, and `30`-Vertex Cage Model

This module builds the reusable infrastructure for the girth-`8` uniqueness proof of Krystal Guo
and Gordon F. Royle, *"Cubic graphs with no eigenvalues in the interval (-2,0)"*
(`arXiv:2506.05861v1`, `hardpart.tex:158-479`):

1. **The `7 × 7` antipodal minor and common-neighbor lemma** (`hardpart.tex:202-221`,
   `\label{fig:corona8}`): defines `girth8Submatrix α`, proves
   `det (girth8Submatrix α) = -51 * α ^ 2 + 112 * α - 45` (`-45` at `α = 0`), and establishes that
   in any finite cubic graph of extended girth `≥ 8` avoiding `(-2, 0)`, the third neighbors off
   any `8`-cycle of any pair of antipodal cycle vertices share a unique common neighbor.
2. **Short closed-walk obstruction**: any non-backtracking closed walk of length `1 ≤ n ≤ 7` is
   impossible when `(8 : ℕ∞) ≤ G.egirth`.
3. **Explicit `30`-vertex Tutte cage model** (`hardpart.tex:479`): defines `tutteModelGraph` on
   `Fin 30` matching the reconstructed `45`-edge configuration on
   `{u₀..u₇, v₀..v₇, v₀₄..v₃₇, w₀..w₇, a, b}`, proves `3`-regularity, and constructs an explicit
   isomorphism `nonempty_iso_tutteModelGraph_tutteEightCage :
   Nonempty (tutteModelGraph ≃g tutteEightCage)`.

## Main declarations

- `Papers.«arxiv-2506.05861».girth8Submatrix`,
  `Papers.«arxiv-2506.05861».det_girth8Submatrix`,
  `Papers.«arxiv-2506.05861».det_girth8Submatrix_zero`: `7 × 7` principal submatrix family
  `M_{TT}(α)` and its determinant formula.
- `Papers.«arxiv-2506.05861».existsUnique_commonNeighbor_antipodal_thirdNeighbor`: antipodal
  common-neighbor lemma on any `8`-cycle.
- `Papers.«arxiv-2506.05861».not_closed_walk_of_eight_le_egirth`,
  `Papers.«arxiv-2506.05861».injective_of_bounded_step_witness`: short closed-walk obstruction and
  diameter-`7` local-to-global injectivity principle when `(8 : ℕ∞) ≤ G.egirth`.
- `Papers.«arxiv-2506.05861».tutteModelGraph`,
  `Papers.«arxiv-2506.05861».isRegularOfDegree_tutteModelGraph`,
  `Papers.«arxiv-2506.05861».nonempty_iso_tutteModelGraph_tutteEightCage`: explicit `30`-vertex
  cage model and graph isomorphism to `tutteEightCage`.

## Source correspondence

- `hardpart.tex` (`202-221`, `\label{fig:corona8}`): `girth8Submatrix`,
  `det_girth8Submatrix_zero`, `existsUnique_commonNeighbor_antipodal_thirdNeighbor`.
- `hardpart.tex` (`402-479`, `\label{fig:partialtutte2}`): `tutteModelGraph`,
  `nonempty_iso_tutteModelGraph_tutteEightCage`.

-/

@[expose] public section

open scoped BigOperators Finset Matrix

namespace Papers.arxiv_2506_05861

/-! ### 1. The `7 × 7` Antipodal Minor and Antipodal Common-Neighbor Lemma -/

section AntipodalMinor

/-- Entry formula for the parameterized `7 × 7` submatrix `girth8Submatrix α`
(`hardpart.tex:204-215`). -/
def girth8SubmatrixFun (α : ℝ) (i j : Fin 7) : ℝ :=
  match i.val, j.val with
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 | 5, 5 | 6, 6 => 3
  | 0, 1 | 1, 0 | 2, 3 | 3, 2 | 4, 5 | 5, 4 => 2
  | 0, 2 | 2, 0 | 2, 4 | 4, 2 | 4, 6 | 6, 4 | 0, 6 | 6, 0 => 1
  | 1, 5 | 5, 1 => α
  | _, _ => 0

/-- Definitional expansion of `girth8SubmatrixFun`. -/
theorem girth8SubmatrixFun_def (α : ℝ) (i j : Fin 7) :
    girth8SubmatrixFun α i j =
      match i.val, j.val with
      | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 | 5, 5 | 6, 6 => 3
      | 0, 1 | 1, 0 | 2, 3 | 3, 2 | 4, 5 | 5, 4 => 2
      | 0, 2 | 2, 0 | 2, 4 | 4, 2 | 4, 6 | 6, 4 | 0, 6 | 6, 0 => 1
      | 1, 5 | 5, 1 => α
      | _, _ => 0 := rfl

/-- Diagonal evaluation of `girth8SubmatrixFun`. -/
@[simp]
theorem girth8SubmatrixFun_self (α : ℝ) (i : Fin 7) :
    girth8SubmatrixFun α i i = 3 := by
  fin_cases i <;> rfl

/-- The parameterized `7 × 7` principal submatrix family `M_{TT}(α)` arising from
`T = [u₀, v₀, u₂, v₂, u₄, v₄, u₆]` in the corona of an `8`-cycle (`hardpart.tex:204-215`). -/
def girth8Submatrix (α : ℝ) : Matrix (Fin 7) (Fin 7) ℝ :=
  Matrix.of (girth8SubmatrixFun α)

/-- Definitional expansion of `girth8Submatrix`. -/
theorem girth8Submatrix_def (α : ℝ) :
    girth8Submatrix α = Matrix.of (girth8SubmatrixFun α) := rfl

/-- Entrywise evaluation of `girth8Submatrix`. -/
@[simp, grind =]
theorem girth8Submatrix_apply (α : ℝ) (i j : Fin 7) :
    girth8Submatrix α i j = girth8SubmatrixFun α i j := rfl

private def girth8BlockEquiv : Fin 3 ⊕ Fin 4 ≃ Fin 7 where
  toFun
    | Sum.inl 0 => 2 | Sum.inl 1 => 3 | Sum.inl 2 => 6
    | Sum.inr 0 => 0 | Sum.inr 1 => 1 | Sum.inr 2 => 4 | Sum.inr 3 => 5
  invFun
    | 0 => Sum.inr 0 | 1 => Sum.inr 1 | 2 => Sum.inl 0 | 3 => Sum.inl 1
    | 4 => Sum.inr 2 | 5 => Sum.inr 3 | 6 => Sum.inl 2
  left_inv s := by
    rcases s with i | j
    · fin_cases i <;> rfl
    · fin_cases j <;> rfl
  right_inv i := by fin_cases i <;> rfl

private def girth8BlockA : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 | 1, 1 | 2, 2 => 3
    | 0, 1 | 1, 0 => 2
    | _, _ => 0

private noncomputable def girth8BlockAinv : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 | 1, 1 => 3 / 5
    | 0, 1 | 1, 0 => -2 / 5
    | 2, 2 => 1 / 3
    | _, _ => 0

private def girth8BlockB : Matrix (Fin 3) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 | 0, 2 | 2, 0 | 2, 2 => 1
    | _, _ => 0

private def girth8BlockD (α : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 => 3
    | 0, 1 | 1, 0 | 2, 3 | 3, 2 => 2
    | 1, 3 | 3, 1 => α
    | _, _ => 0

private noncomputable def girth8Schur (α : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 | 2, 2 => 31 / 15
    | 0, 2 | 2, 0 => -14 / 15
    | 1, 1 | 3, 3 => 3
    | 0, 1 | 1, 0 | 2, 3 | 3, 2 => 2
    | 1, 3 | 3, 1 => α
    | _, _ => 0

@[instance_reducible]
private noncomputable def girth8BlockAInvertible : Invertible girth8BlockA where
  invOf := girth8BlockAinv
  invOf_mul_self := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [girth8BlockA, girth8BlockAinv, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  mul_invOf_self := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [girth8BlockA, girth8BlockAinv, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

private lemma submatrix_girth8Submatrix (α : ℝ) :
    (girth8Submatrix α).submatrix girth8BlockEquiv girth8BlockEquiv =
      Matrix.fromBlocks girth8BlockA girth8BlockB girth8BlockBᵀ (girth8BlockD α) := by
  ext s t
  rcases s with i | i <;> rcases t with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [girth8BlockEquiv, girth8SubmatrixFun, girth8BlockA, girth8BlockB, girth8BlockD,
      Function.swap]

private lemma girth8Schur_eq (α : ℝ) :
    girth8BlockD α - girth8BlockBᵀ * girth8BlockAinv * girth8BlockB = girth8Schur α := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [girth8BlockD, girth8BlockB, girth8BlockAinv, girth8Schur, Matrix.mul_apply,
      Fin.sum_univ_three, Function.swap] <;> norm_num

/-- Exact determinant formula `det (girth8Submatrix α) = -51 * α ^ 2 + 112 * α - 45`. -/
theorem det_girth8Submatrix (α : ℝ) :
    (girth8Submatrix α).det = -51 * α ^ 2 + 112 * α - 45 := by
  have hdetA : girth8BlockA.det = 15 := by
    rw [Matrix.det_fin_three]
    norm_num [girth8BlockA]
  rw [← Matrix.det_submatrix_equiv_self girth8BlockEquiv (girth8Submatrix α),
    submatrix_girth8Submatrix α,
    @Matrix.det_fromBlocks₁₁ _ _ _ _ _ _ _ _ girth8BlockA girth8BlockB girth8BlockBᵀ
      (girth8BlockD α) girth8BlockAInvertible,
    hdetA]
  change (15 : ℝ) *
      (girth8BlockD α - girth8BlockBᵀ * girth8BlockAinv * girth8BlockB).det = _
  rw [girth8Schur_eq α, det_fin_four]
  simp only [girth8Schur, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
    show ((3 : Fin 4) : ℕ) = 3 from rfl]
  ring

/-- When `v₀` and `v₄` share no common neighbor (`α = 0`), `det M_{TT} = -45`
(`hardpart.tex:216`). -/
theorem det_girth8Submatrix_zero : (girth8Submatrix 0).det = -45 := by
  rw [det_girth8Submatrix]
  norm_num

private lemma mMatrix_commonNeighbor_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hg5 : (5 : ℕ∞) ≤ G.egirth)
    {x y : V} (w : V) (hne : x ≠ y) (hnot : ¬ G.Adj x y)
    (hxw : G.Adj x w) (hyw : G.Adj y w) : mMatrix G x y = 1 := by
  rw [mMatrix_apply_of_ne_of_not_adj G hne hnot]
  have hle := card_inter_neighborFinset_le_one_of_five_le_egirth hg5 hne
  have hge : 1 ≤ (G.neighborFinset x ∩ G.neighborFinset y).card :=
    Finset.card_pos.mpr ⟨w, Finset.mem_inter.mpr
      ⟨(G.mem_neighborFinset x w).mpr hxw, (G.mem_neighborFinset y w).mpr hyw⟩⟩
  have hcard : (G.neighborFinset x ∩ G.neighborFinset y).card = 1 := by omega
  rw [hcard, Nat.cast_one]

private lemma mMatrix_zero_of_eight_cycle {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    {u : ZMod 8 → V} (hu_inj : Function.Injective u)
    (hu_adj : ∀ t : ZMod 8, G.Adj (u t) (u (t + 1))) (i : ZMod 8) {y : V}
    (hne : u i ≠ y) (hnot : ¬ G.Adj (u i) y)
    (hp : ¬ G.Adj (u (i - 1)) y) (hn : ¬ G.Adj (u (i + 1)) y)
    (hv : ¬ G.Adj (thirdNeighbor G hreg (by decide : 3 ≤ 8) u hu_inj hu_adj i) y) :
    mMatrix G (u i) y = 0 := by
  rw [mMatrix_apply_of_ne_of_not_adj G hne hnot]
  have hinter : G.neighborFinset (u i) ∩ G.neighborFinset y = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro w hw
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hw
    rw [adj_cycle_iff_eq_prev_or_next_or_thirdNeighbor hreg (by decide : 3 ≤ 8) hu_inj hu_adj] at hw
    rcases hw.1 with rfl | rfl | rfl
    · exact hp hw.2.symm
    · exact hn hw.2.symm
    · exact hv hw.2.symm
  rw [hinter, Finset.card_empty, Nat.cast_zero]

private lemma commonNeighbor_thirdNeighbor_eight_imp {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    (heg8 : (8 : ℕ∞) ≤ G.egirth) {u : ZMod 8 → V} (hu_inj : Function.Injective u)
    (hu_adj : ∀ t : ZMod 8, G.Adj (u t) (u (t + 1))) {i j : ZMod 8} (hij : i ≠ j) {w : V}
    (hwi : G.Adj (thirdNeighbor G hreg (by decide : 3 ≤ 8) u hu_inj hu_adj i) w)
    (hwj : G.Adj (thirdNeighbor G hreg (by decide : 3 ≤ 8) u hu_inj hu_adj j) w) :
    w ∉ Set.range u ∧ j = i + 4 := by
  obtain ⟨hw_ext, k, _, hk2, hge, hdir⟩ :=
    commonNeighbor_thirdNeighbor_imp_of_five_le_egirth hreg (by decide : 5 ≤ 8) heg8
      hu_inj hu_adj hij hwi hwj
  have hk4 : k = 4 := by omega
  subst hk4
  refine ⟨hw_ext, ?_⟩
  rcases hdir with h | h
  · simpa using h
  · have h44 : (4 : ZMod 8) + 4 = 0 := by decide
    rw [h]
    calc j = j + ((4 : ZMod 8) + 4) := by rw [h44, add_zero]
      _ = j + ((4 : ℕ) : ZMod 8) + 4 := by ring

private lemma exists_commonNeighbor_antipodal_zero {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    (heg8 : (8 : ℕ∞) ≤ G.egirth) (hno : NoEigenvaluesInOpenNegTwoZero G)
    {u : ZMod 8 → V} (hu_inj : Function.Injective u)
    (hu_adj : ∀ t : ZMod 8, G.Adj (u t) (u (t + 1))) :
    ∃ w : V,
      G.Adj (thirdNeighbor G hreg (by decide : 3 ≤ 8) u hu_inj hu_adj 0) w ∧
      G.Adj (thirdNeighbor G hreg (by decide : 3 ≤ 8) u hu_inj hu_adj 4) w := by
  by_contra hnone
  push Not at hnone
  have heg5 : (5 : ℕ∞) ≤ G.egirth := (by decide : (5 : ℕ∞) ≤ 8).trans heg8
  have heg4 : (4 : ℕ∞) ≤ G.egirth := (by decide : (4 : ℕ∞) ≤ 8).trans heg8
  let v := thirdNeighbor G hreg (by decide : 3 ≤ 8) u hu_inj hu_adj
  have hv_inj : Function.Injective v :=
    thirdNeighbor_injective_of_five_le_egirth hreg (by decide : 5 ≤ 8) heg8 hu_inj hu_adj
  have hv_ext := thirdNeighbor_notMem_range_of_egirth hreg (by decide : 3 ≤ 8) heg8 hu_inj hu_adj
  have hv_nadj : ∀ a b : ZMod 8, ¬ G.Adj (v a) (v b) :=
    not_adj_thirdNeighbor_of_seven_le_egirth hreg (by decide : 7 ≤ 8) heg8 hu_inj hu_adj
  have hadj_uu : ∀ a b : ZMod 8, G.Adj (u a) (u b) ↔ b = a + 1 ∨ b = a - 1 :=
    cycle_adj_iff_of_egirth heg8 u hu_inj hu_adj
  have hadj_uv : ∀ a b : ZMod 8, G.Adj (u b) (v a) ↔ b = a :=
    cycle_adj_thirdNeighbor_iff_of_five_le_egirth hreg (by decide : 5 ≤ 8) heg8 hu_inj hu_adj
  have huu0 : ∀ {a b : ZMod 8}, a ≠ b → ¬ G.Adj (u a) (u b) → ¬ G.Adj (u (a - 1)) (u b) →
      ¬ G.Adj (u (a + 1)) (u b) → mMatrix G (u a) (u b) = 0 := fun {a b} hab hnot hp hn ↦
    mMatrix_zero_of_eight_cycle hreg hu_inj hu_adj a (fun h ↦ hab (hu_inj h)) hnot hp hn
      (by rw [G.adj_comm, hadj_uv]; exact hab.symm)
  have huv0 : ∀ {a b : ZMod 8}, a ≠ b → a - 1 ≠ b → a + 1 ≠ b → mMatrix G (u a) (v b) = 0 :=
    fun {a b} h0 hp hn ↦ mMatrix_zero_of_eight_cycle hreg hu_inj hu_adj a
      (fun h ↦ hv_ext b ⟨a, h⟩) (by rw [hadj_uv]; exact h0) (by rw [hadj_uv]; exact hp)
      (by rw [hadj_uv]; exact hn) (hv_nadj a b)
  have hvv_non_antip : ∀ {a b : ZMod 8}, a ≠ b → b ≠ a + 4 → mMatrix G (v a) (v b) = 0 := by
    intro a b hab hna
    rw [mMatrix_apply_of_ne_of_not_adj G (fun h ↦ hab (hv_inj h)) (hv_nadj a b)]
    have hinter : G.neighborFinset (v a) ∩ G.neighborFinset (v b) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro w hw
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hw
      exact hna (commonNeighbor_thirdNeighbor_eight_imp hreg heg8 hu_inj hu_adj hab hw.1 hw.2).2
    rw [hinter, Finset.card_empty, Nat.cast_zero]
  have hv04 : mMatrix G (v 0) (v 4) = 0 := by
    rw [mMatrix_apply_of_ne_of_not_adj G (fun h ↦ by cases hv_inj h) (hv_nadj 0 4)]
    have hinter : G.neighborFinset (v 0) ∩ G.neighborFinset (v 4) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro w hw
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hw
      exact hnone w hw.1 hw.2
    rw [hinter, Finset.card_empty, Nat.cast_zero]
  have h01 : mMatrix G (u 0) (v 0) = 2 :=
    mMatrix_adj_of_egirth G heg4 (thirdNeighbor_adj hreg (by decide : 3 ≤ 8) hu_inj hu_adj 0)
  have h02 : mMatrix G (u 0) (u 2) = 1 :=
    mMatrix_commonNeighbor_eq_one heg5 (u 1) (fun h ↦ by cases hu_inj h)
      (by rw [hadj_uu]; decide) (hu_adj 0) (by rw [hadj_uu]; decide)
  have h03 : mMatrix G (u 0) (v 2) = 0 := huv0 (by decide) (by decide) (by decide)
  have h04 : mMatrix G (u 0) (u 4) = 0 := huu0 (by decide)
    (by rw [hadj_uu]; decide) (by rw [hadj_uu]; decide) (by rw [hadj_uu]; decide)
  have h05 : mMatrix G (u 0) (v 4) = 0 := huv0 (by decide) (by decide) (by decide)
  have h06 : mMatrix G (u 0) (u 6) = 1 :=
    mMatrix_commonNeighbor_eq_one heg5 (u 7) (fun h ↦ by cases hu_inj h)
      (by rw [hadj_uu]; decide) (by rw [hadj_uu]; decide) (by rw [hadj_uu]; decide)
  have h21 : mMatrix G (u 2) (v 0) = 0 := huv0 (by decide) (by decide) (by decide)
  have h12 : mMatrix G (v 0) (u 2) = 0 := (mMatrix_symm G _ _).trans h21
  have h13 : mMatrix G (v 0) (v 2) = 0 := hvv_non_antip (by decide) (by decide)
  have h41 : mMatrix G (u 4) (v 0) = 0 := huv0 (by decide) (by decide) (by decide)
  have h14 : mMatrix G (v 0) (u 4) = 0 := (mMatrix_symm G _ _).trans h41
  have h15 : mMatrix G (v 0) (v 4) = 0 := hv04
  have h61 : mMatrix G (u 6) (v 0) = 0 := huv0 (by decide) (by decide) (by decide)
  have h16 : mMatrix G (v 0) (u 6) = 0 := (mMatrix_symm G _ _).trans h61
  have h23 : mMatrix G (u 2) (v 2) = 2 :=
    mMatrix_adj_of_egirth G heg4 (thirdNeighbor_adj hreg (by decide : 3 ≤ 8) hu_inj hu_adj 2)
  have h24 : mMatrix G (u 2) (u 4) = 1 :=
    mMatrix_commonNeighbor_eq_one heg5 (u 3) (fun h ↦ by cases hu_inj h)
      (by rw [hadj_uu]; decide) (hu_adj 2) (by rw [hadj_uu]; decide)
  have h25 : mMatrix G (u 2) (v 4) = 0 := huv0 (by decide) (by decide) (by decide)
  have h26 : mMatrix G (u 2) (u 6) = 0 := huu0 (by decide)
    (by rw [hadj_uu]; decide) (by rw [hadj_uu]; decide) (by rw [hadj_uu]; decide)
  have h43 : mMatrix G (u 4) (v 2) = 0 := huv0 (by decide) (by decide) (by decide)
  have h34 : mMatrix G (v 2) (u 4) = 0 := (mMatrix_symm G _ _).trans h43
  have h35 : mMatrix G (v 2) (v 4) = 0 := hvv_non_antip (by decide) (by decide)
  have h63 : mMatrix G (u 6) (v 2) = 0 := huv0 (by decide) (by decide) (by decide)
  have h36 : mMatrix G (v 2) (u 6) = 0 := (mMatrix_symm G _ _).trans h63
  have h45 : mMatrix G (u 4) (v 4) = 2 :=
    mMatrix_adj_of_egirth G heg4 (thirdNeighbor_adj hreg (by decide : 3 ≤ 8) hu_inj hu_adj 4)
  have h46 : mMatrix G (u 4) (u 6) = 1 :=
    mMatrix_commonNeighbor_eq_one heg5 (u 5) (fun h ↦ by cases hu_inj h)
      (by rw [hadj_uu]; decide) (hu_adj 4) (by rw [hadj_uu]; decide)
  have h65 : mMatrix G (u 6) (v 4) = 0 := huv0 (by decide) (by decide) (by decide)
  have h56 : mMatrix G (v 4) (u 6) = 0 := (mMatrix_symm G _ _).trans h65
  let ι : Fin 7 → V := ![u 0, v 0, u 2, v 2, u 4, v 4, u 6]
  have hsub : (mMatrix G).submatrix ι ι = girth8Submatrix 0 := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [ι, girth8SubmatrixFun, hreg, h01, h02, h03, h04, h05, h06,
        h12, h21, h13, h14, h41, h15, h16, h61, h23, h24, h25, h26,
        h34, h43, h35, h36, h63, h45, h46, h56, h65, mMatrix_symm]
  refine not_noEigenvaluesInOpenNegTwoZero_of_det_submatrix_neg G ι ?_ hno
  rw [hsub, det_girth8Submatrix_zero]
  norm_num

/-- **Antipodal Common-Neighbor Lemma** (`hardpart.tex:218-221`): in any finite cubic graph `G`
with `(8 : ℕ∞) ≤ G.egirth` and `NoEigenvaluesInOpenNegTwoZero G`, for any `8`-cycle
`u : ZMod 8 → V` and any `i : ZMod 8`, the third neighbors `v i` and `v (i + 4)` off `u` of the
antipodal cycle vertices `u i` and `u (i + 4)` share a unique common neighbor `w`. -/
theorem existsUnique_commonNeighbor_antipodal_thirdNeighbor {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    (heg8 : (8 : ℕ∞) ≤ G.egirth) (hno : NoEigenvaluesInOpenNegTwoZero G)
    {u : ZMod 8 → V} (hu_inj : Function.Injective u)
    (hu_adj : ∀ t : ZMod 8, G.Adj (u t) (u (t + 1))) (i : ZMod 8) :
    ∃! w : V,
      G.Adj (thirdNeighbor G hreg (by decide : 3 ≤ 8) u hu_inj hu_adj i) w ∧
      G.Adj (thirdNeighbor G hreg (by decide : 3 ≤ 8) u hu_inj hu_adj (i + 4)) w := by
  let u' : ZMod 8 → V := fun t ↦ u (t + i)
  have hu'_inj : Function.Injective u' := fun a b hab ↦ add_right_cancel (hu_inj hab)
  have hu'_adj : ∀ t : ZMod 8, G.Adj (u' t) (u' (t + 1)) := fun t ↦ by
    simpa [u', add_right_comm t 1 i] using hu_adj (t + i)
  have hshift : ∀ t : ZMod 8,
      thirdNeighbor G hreg (by decide : 3 ≤ 8) u' hu'_inj hu'_adj t =
        thirdNeighbor G hreg (by decide : 3 ≤ 8) u hu_inj hu_adj (t + i) := fun t ↦ by
    apply (existsUnique_thirdNeighbor hreg (by decide : 3 ≤ 8) u hu_inj hu_adj (t + i)).unique
    · refine ⟨?_, ?_, ?_⟩
      · simpa [u'] using thirdNeighbor_adj hreg (by decide : 3 ≤ 8) hu'_inj hu'_adj t
      · simpa [u', sub_add_eq_add_sub] using
          thirdNeighbor_ne_prev hreg (by decide : 3 ≤ 8) hu'_inj hu'_adj t
      · simpa [u', add_right_comm t 1 i] using
          thirdNeighbor_ne_next hreg (by decide : 3 ≤ 8) hu'_inj hu'_adj t
    · exact (existsUnique_thirdNeighbor hreg (by decide : 3 ≤ 8) u hu_inj hu_adj
        (t + i)).choose_spec.1
  obtain ⟨w, hw0, hw4⟩ := exists_commonNeighbor_antipodal_zero hreg heg8 hno hu'_inj hu'_adj
  have hw_i : G.Adj (thirdNeighbor G hreg (by decide : 3 ≤ 8) u hu_inj hu_adj i) w := by
    simpa [hshift 0] using hw0
  have hw_i4 : G.Adj (thirdNeighbor G hreg (by decide : 3 ≤ 8) u hu_inj hu_adj (i + 4)) w := by
    simpa [hshift 4, add_comm (4 : ZMod 8) i] using hw4
  have hv_inj :=
    thirdNeighbor_injective_of_five_le_egirth hreg (by decide : 5 ≤ 8) heg8 hu_inj hu_adj
  have hne : thirdNeighbor G hreg (by decide : 3 ≤ 8) u hu_inj hu_adj i ≠
      thirdNeighbor G hreg (by decide : 3 ≤ 8) u hu_inj hu_adj (i + 4) :=
    fun h ↦ absurd (sub_eq_zero.mp (by linear_combination hv_inj h))
      (by decide : (-4 : ZMod 8) ≠ 0)
  have heg5 : (5 : ℕ∞) ≤ G.egirth := (by decide : (5 : ℕ∞) ≤ 8).trans heg8
  have hle1 := card_inter_neighborFinset_le_one_of_five_le_egirth heg5 hne
  refine ⟨w, ⟨hw_i, hw_i4⟩, fun w' ⟨hw'_i, hw'_i4⟩ ↦ ?_⟩
  exact Finset.card_le_one.mp hle1 w'
    (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hw'_i,
      (G.mem_neighborFinset _ _).mpr hw'_i4⟩)
    w
    (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hw_i,
      (G.mem_neighborFinset _ _).mpr hw_i4⟩)

end AntipodalMinor

/-! ### 2. Non-Backtracking Short Closed Walks vs. `8 ≤ G.egirth` -/

section ShortWalkObstruction

private def walkOfPrefix {V : Type*} {G : SimpleGraph V} (p : ℕ → V) :
    (k : ℕ) → (∀ i < k, G.Adj (p i) (p (i + 1))) → G.Walk (p 0) (p k)
  | 0, _ => .nil
  | k + 1, hadj =>
    (walkOfPrefix p k (fun i hi ↦ hadj i (Nat.lt_succ_of_lt hi))).concat
      (hadj k (Nat.lt_succ_self k))

private lemma length_walkOfPrefix {V : Type*} {G : SimpleGraph V} (p : ℕ → V)
    (k : ℕ) (hadj : ∀ i < k, G.Adj (p i) (p (i + 1))) :
    (walkOfPrefix p k hadj).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [walkOfPrefix, ih]

private lemma support_walkOfPrefix {V : Type*} {G : SimpleGraph V} (p : ℕ → V)
    (k : ℕ) (hadj : ∀ i < k, G.Adj (p i) (p (i + 1))) :
    (walkOfPrefix p k hadj).support = (List.range (k + 1)).map p := by
  induction k with
  | zero => simp [walkOfPrefix]
  | succ k ih =>
    simp [walkOfPrefix, ih (fun i hi ↦ hadj i (Nat.lt_succ_of_lt hi)), List.range_succ]

/-- In any simple graph `G` with `(8 : ℕ∞) ≤ G.egirth`, there is no non-backtracking closed walk
`p 0, p 1, …, p n = p 0` of length `1 ≤ n ≤ 7` (`p k ≠ p (k + 2)` for `k + 2 ≤ n`). -/
theorem not_closed_walk_of_eight_le_egirth {V : Type*} {G : SimpleGraph V}
    (heg8 : (8 : ℕ∞) ≤ G.egirth) {n : ℕ} (hn1 : 1 ≤ n) (hn7 : n ≤ 7)
    (p : ℕ → V) (hp0 : p 0 = p n)
    (hadj : ∀ k < n, G.Adj (p k) (p (k + 1)))
    (hback : ∀ k, k + 2 ≤ n → p k ≠ p (k + 2)) : False := by
  classical
  revert p hn1 hn7
  refine Nat.strongRecOn n fun m ih hm1 hm7 p hp0 hadj hback ↦ ?_
  by_cases hdup : ∃ i j : ℕ, i < j ∧ j < m ∧ p i = p j
  · obtain ⟨i, j, hij, hjm, hpij⟩ := hdup
    by_cases hij1 : j = i + 1
    · subst hij1
      exact (hadj i (by omega)).ne hpij
    · by_cases hij2 : j = i + 2
      · subst hij2
        exact hback i (by omega) hpij
      · refine ih (j - i) (by omega) (by omega) (by omega) (fun k ↦ p (i + k))
          (by show p (i + 0) = p (i + (j - i)); rw [Nat.add_zero, show i + (j - i) = j by omega]
              exact hpij)
          (fun k hk ↦ by
            show G.Adj (p (i + k)) (p (i + (k + 1)))
            rw [show i + (k + 1) = (i + k) + 1 by omega]
            exact hadj (i + k) (by omega))
          (fun k hk ↦ by
            show p (i + k) ≠ p (i + (k + 2))
            rw [show i + (k + 2) = (i + k) + 2 by omega]
            exact hback (i + k) (by omega))
  · push Not at hdup
    have hm3 : 3 ≤ m := by
      by_cases hm_eq1 : m = 1
      · subst hm_eq1
        exact ((hadj 0 (by omega)).ne hp0).elim
      · by_cases hm_eq2 : m = 2
        · subst hm_eq2
          exact (hback 0 le_rfl hp0).elim
        · omega
    let w : G.Walk (p 0) (p 0) := (walkOfPrefix p m hadj).copy rfl hp0.symm
    have hw_len : w.length = m := by
      simp [w, length_walkOfPrefix]
    have hw_nnil : ¬ w.Nil := SimpleGraph.Walk.not_nil_iff_lt_length.mpr (by omega)
    have htail_sup : w.tail.support = ((List.range m).map fun k ↦ p (k + 1)) := by
      rw [SimpleGraph.Walk.support_tail_of_not_nil w hw_nnil]
      simp only [w, SimpleGraph.Walk.support_copy, support_walkOfPrefix, List.range_succ_eq_map,
        List.map_cons, List.tail_cons, List.map_map, Function.comp_def]
    have hnodup : w.tail.IsPath := by
      rw [SimpleGraph.Walk.isPath_def, htail_sup, List.nodup_iff_injective_getElem]
      intro ⟨a, ha⟩ ⟨b, hb⟩ hab
      simp only [List.length_map, List.length_range] at ha hb
      simp only [List.getElem_map, List.getElem_range] at hab
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · exfalso
        by_cases hb_last : b + 1 = m
        · have hp_am : p (a + 1) = p 0 := by rw [hab, hb_last, ← hp0]
          exact hdup 0 (a + 1) (by omega) (by omega) hp_am.symm
        · exact hdup (a + 1) (b + 1) (by omega) (by omega) hab
      · rfl
      · exfalso
        by_cases ha_last : a + 1 = m
        · have hp_bm : p (b + 1) = p 0 := by rw [← hab, ha_last, ← hp0]
          exact hdup 0 (b + 1) (by omega) (by omega) hp_bm.symm
        · exact hdup (b + 1) (a + 1) (by omega) (by omega) hab.symm
    have hcyc : w.IsCycle :=
      SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨hnodup, by omega⟩
    have hle := hcyc.egirth_le_length
    rw [hw_len] at hle
    have h8m : 8 ≤ m := Nat.cast_le.mp (heg8.trans hle)
    omega

/-- **Diameter-`7` Local-to-Global Injectivity Principle**: if `adj` is a symmetric graph relation
on `Fin n`, `d : Fin n → Fin n → ℕ` is a bounded distance witness (`d x x = 0`, `1 ≤ d x y ≤ 7` and
a stepping neighbor `m` with `d m y + 1 = d x y` for all `x ≠ y`), and `f : Fin n → V` is a locally
injective homomorphism into a simple graph `G` with `(8 : ℕ∞) ≤ G.egirth`, then `f` is globally
injective. -/
theorem injective_of_bounded_step_witness {V : Type*} {G : SimpleGraph V}
    (heg8 : (8 : ℕ∞) ≤ G.egirth) {n : ℕ}
    (adj : Fin n → Fin n → Bool)
    (hsymm : ∀ x y : Fin n, adj x y = true → adj y x = true)
    (d : Fin n → Fin n → ℕ)
    (hwit : (List.finRange n).all (fun s ↦ (List.finRange n).all (fun t ↦
      if s == t then d s t == 0
      else 1 ≤ d s t && d s t ≤ 7 &&
        (List.finRange n).any (fun m ↦ adj s m && d m t + 1 == d s t))) = true)
    (f : Fin n → V)
    (hf_hom : ∀ x y : Fin n, adj x y = true → G.Adj (f x) (f y))
    (hf_loc : ∀ x y z : Fin n, adj x y = true → adj x z = true → f y = f z → y = z) :
    Function.Injective f := by
  have hall : ∀ s t : Fin n,
      if s == t then d s t == 0
      else (1 ≤ d s t && d s t ≤ 7 &&
        (List.finRange n).any (fun m ↦ adj s m && d m t + 1 == d s t)) = true := by
    intro s t
    have hs := List.all_eq_true.mp hwit s (List.mem_finRange s)
    have ht := List.all_eq_true.mp hs t (List.mem_finRange t)
    by_cases hst : s == t <;> simp_all
  have hd_zero : ∀ s : Fin n, d s s = 0 := fun s ↦ by
    simpa using hall s s
  have hstep : ∀ {s t : Fin n}, s ≠ t →
      1 ≤ d s t ∧ d s t ≤ 7 ∧ ∃ m : Fin n, adj s m = true ∧ d m t + 1 = d s t := by
    intro s t hst
    have h := hall s t
    have hbeq : (s == t) = false := beq_false_of_ne hst
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
      List.any_eq_true, beq_iff_eq] at h
    obtain ⟨⟨h1, h7⟩, m, _, hm_adj, hm_d⟩ := h
    exact ⟨h1, h7, m, hm_adj, hm_d⟩
  have build_walk : ∀ (k : ℕ) (s t : Fin n), d s t = k →
      ∃ q : ℕ → Fin n, q 0 = s ∧ q k = t ∧
        (∀ i ≤ k, d (q i) t + i = k) ∧
        (∀ i < k, adj (q i) (q (i + 1)) = true) := by
    intro k
    induction k with
    | zero =>
      intro s t h0
      have hst : s = t := by
        by_contra hne
        have ⟨h1, _⟩ := hstep hne
        omega
      subst hst
      refine ⟨fun _ ↦ s, rfl, rfl, ?_, fun _ hi ↦ by omega⟩
      intro i hi
      obtain rfl : i = 0 := by omega
      simp [h0]
    | succ k ih =>
      intro s t hsk
      have hst : s ≠ t := by
        rintro rfl
        have := hd_zero s
        omega
      obtain ⟨_, _, m, hsm, hmt⟩ := hstep hst
      obtain ⟨q', hq'0, hq'k, hq'd, hq'adj⟩ := ih m t (by omega)
      refine ⟨fun i ↦ match i with | 0 => s | j + 1 => q' j, rfl, hq'k, ?_, ?_⟩
      · intro i hi
        cases i with
        | zero => simp [hsk]
        | succ j =>
          have hj := hq'd j (by omega)
          dsimp
          omega
      · intro i hi
        cases i with
        | zero => simpa [hq'0] using hsm
        | succ j => exact hq'adj j (by omega)
  intro s t hfeq
  by_contra hst
  obtain ⟨hk1, hk7, _⟩ := hstep hst
  obtain ⟨q, hq0, hqk, hqd, hqadj⟩ := build_walk (d s t) s t rfl
  refine not_closed_walk_of_eight_le_egirth heg8 hk1 hk7 (fun i ↦ f (q i))
    (by rw [hq0, hqk, hfeq])
    (fun i hi ↦ hf_hom _ _ (hqadj i hi))
    (fun i hi ↦ ?_)
  intro hback
  have h1 : adj (q (i + 1)) (q i) = true := hsymm _ _ (hqadj i (by omega))
  have h2 : adj (q (i + 1)) (q (i + 2)) = true := hqadj (i + 1) (by omega)
  have hqi_eq : q i = q (i + 2) := hf_loc (q (i + 1)) (q i) (q (i + 2)) h1 h2 hback
  have hdi := hqd i (by omega)
  have hdi2 := hqd (i + 2) hi
  rw [hqi_eq] at hdi
  omega

end ShortWalkObstruction

/-! ### 3. Explicit `30`-Vertex Tutte Cage Model and Isomorphism -/

section TutteModel

/-- Directed edge predicate on `Fin 30` encoding the `45` edges of the reconstructed `30`-vertex
cage configuration `{u₀..u₇, v₀..v₇, v₀₄..v₃₇, w₀..w₇, a, b}` (`hardpart.tex:402-479`). -/
def tutteModelDirAdj (x y : Fin 30) : Bool :=
  (x.val < 8 && y.val == (x.val + 1) % 8) ||
  (x.val < 8 && y.val == x.val + 8) ||
  (8 ≤ x.val && x.val < 16 && y.val == 16 + (x.val - 8) % 4) ||
  (8 ≤ x.val && x.val < 16 && y.val == x.val + 12) ||
  (20 ≤ x.val && x.val < 28 && y.val == 20 + (x.val - 20 + 3) % 8) ||
  (x.val == 28 && (y.val == 16 || y.val == 18 || y.val == 29)) ||
  (x.val == 29 && (y.val == 17 || y.val == 19))

/-- Definitional unfolding of `tutteModelDirAdj`. -/
theorem tutteModelDirAdj_def (x y : Fin 30) :
    tutteModelDirAdj x y =
      ((x.val < 8 && y.val == (x.val + 1) % 8) ||
       (x.val < 8 && y.val == x.val + 8) ||
       (8 ≤ x.val && x.val < 16 && y.val == 16 + (x.val - 8) % 4) ||
       (8 ≤ x.val && x.val < 16 && y.val == x.val + 12) ||
       (20 ≤ x.val && x.val < 28 && y.val == 20 + (x.val - 20 + 3) % 8) ||
       (x.val == 28 && (y.val == 16 || y.val == 18 || y.val == 29)) ||
       (x.val == 29 && (y.val == 17 || y.val == 19))) := rfl

/-- Irreflexivity of `tutteModelDirAdj`. -/
@[simp]
theorem tutteModelDirAdj_self (x : Fin 30) : tutteModelDirAdj x x = false := by
  revert x; decide

/-- The `30`-vertex simple graph on `Fin 30` modeling the reconstructed Tutte `8`-cage
configuration (`0..7` for `u`, `8..15` for `v`, `16..19` for `v_{04}..v_{37}`, `20..27` for `w`,
`28` for `a`, and `29` for `b`). -/
def tutteModelGraph : SimpleGraph (Fin 30) where
  Adj x y := (tutteModelDirAdj x y || tutteModelDirAdj y x) = true
  symm := ⟨fun x y h ↦ by rwa [Bool.or_comm]⟩
  loopless := ⟨fun x h ↦ by simp at h⟩

/-- Decidable adjacency instance for `tutteModelGraph`. -/
instance instDecidableRelTutteModelGraphAdj : DecidableRel tutteModelGraph.Adj :=
  fun x y ↦ inferInstanceAs (Decidable ((tutteModelDirAdj x y || tutteModelDirAdj y x) = true))

/-- Definitional unfolding of adjacency in `tutteModelGraph`. -/
theorem tutteModelGraph_def (x y : Fin 30) :
    tutteModelGraph.Adj x y ↔ (tutteModelDirAdj x y || tutteModelDirAdj y x) = true := Iff.rfl

/-- Boolean adjacency characterization of `tutteModelGraph`. -/
@[simp, grind =]
theorem tutteModelGraph_adj (x y : Fin 30) :
    tutteModelGraph.Adj x y ↔ tutteModelDirAdj x y = true ∨ tutteModelDirAdj y x = true := by
  rw [tutteModelGraph_def, Bool.or_eq_true]

/-- Every vertex of `tutteModelGraph` has degree `3`. -/
theorem isRegularOfDegree_tutteModelGraph : tutteModelGraph.IsRegularOfDegree 3 :=
  show ∀ x : Fin 30, tutteModelGraph.degree x = 3 by decide

private def tutteModelToCageFun (x : Fin 30) :
    Fin 15 ⊕ BlockIncidence.Line BlockIncidence.symplecticW2Lines :=
  match x.val with
  | 0 => Sum.inl 0 | 1 => Sum.inr ⟨0⟩ | 2 => Sum.inl 3
  | 3 => Sum.inr ⟨7⟩ | 4 => Sum.inl 1 | 5 => Sum.inr ⟨1⟩
  | 6 => Sum.inl 7 | 7 => Sum.inr ⟨3⟩ | 8 => Sum.inr ⟨4⟩
  | 9 => Sum.inl 4 | 10 => Sum.inr ⟨8⟩ | 11 => Sum.inl 5
  | 12 => Sum.inr ⟨9⟩ | 13 => Sum.inl 9 | 14 => Sum.inr ⟨5⟩
  | 15 => Sum.inl 8 | 16 => Sum.inl 11 | 17 => Sum.inr ⟨11⟩
  | 18 => Sum.inl 2 | 19 => Sum.inr ⟨2⟩ | 20 => Sum.inl 12
  | 21 => Sum.inr ⟨12⟩ | 22 => Sum.inl 6 | 23 => Sum.inr ⟨10⟩
  | 24 => Sum.inl 13 | 25 => Sum.inr ⟨13⟩ | 26 => Sum.inl 10
  | 27 => Sum.inr ⟨6⟩ | 28 => Sum.inr ⟨14⟩ | _ => Sum.inl 14

private def cageToTutteModelFun :
    Fin 15 ⊕ BlockIncidence.Line BlockIncidence.symplecticW2Lines → Fin 30
  | Sum.inl p =>
    match p.val with
    | 0 => 0 | 1 => 4 | 2 => 18 | 3 => 2 | 4 => 9
    | 5 => 11 | 6 => 22 | 7 => 6 | 8 => 15 | 9 => 13
    | 10 => 26 | 11 => 16 | 12 => 20 | 13 => 24 | _ => 29
  | Sum.inr l =>
    match l.index.val with
    | 0 => 1 | 1 => 5 | 2 => 19 | 3 => 7 | 4 => 8
    | 5 => 14 | 6 => 27 | 7 => 3 | 8 => 10 | 9 => 12
    | 10 => 23 | 11 => 17 | 12 => 21 | 13 => 25 | _ => 28

private def tutteEightCageAdjBool
    (u v : Fin 15 ⊕ BlockIncidence.Line BlockIncidence.symplecticW2Lines) : Bool :=
  match u, v with
  | Sum.inl p, Sum.inr l => BlockIncidence.symplecticW2Incident p l.index
  | Sum.inr l, Sum.inl p => BlockIncidence.symplecticW2Incident p l.index
  | _, _ => false

private lemma tutteEightCage_adj_decide
    (u v : Fin 15 ⊕ BlockIncidence.Line BlockIncidence.symplecticW2Lines) :
    tutteEightCage.Adj u v ↔ tutteEightCageAdjBool u v = true := by
  rcases u with p | l <;> rcases v with q | m
  · simp [tutteEightCageAdjBool]
  · rw [Configuration.leviGraph_adj_inl_inr
        (L := BlockIncidence.Line BlockIncidence.symplecticW2Lines),
      BlockIncidence.Line.mem_iff, BlockIncidence.mem_symplecticW2Lines]
    rfl
  · rw [Configuration.leviGraph_adj_inr_inl
        (L := BlockIncidence.Line BlockIncidence.symplecticW2Lines),
      BlockIncidence.Line.mem_iff, BlockIncidence.mem_symplecticW2Lines]
    rfl
  · simp [tutteEightCageAdjBool]

/-- The `30`-vertex cage model `tutteModelGraph` is isomorphic to the canonical symplectic Levi
incidence graph `tutteEightCage`. -/
theorem nonempty_iso_tutteModelGraph_tutteEightCage :
    Nonempty (tutteModelGraph ≃g tutteEightCage) :=
  ⟨{ toFun := tutteModelToCageFun
     invFun := cageToTutteModelFun
     left_inv := fun x ↦ by revert x; decide
     right_inv := fun y ↦ by
       rcases y with p | ⟨l⟩
       · revert p; decide
       · revert l; decide
     map_rel_iff' := fun {x y} ↦ by
       change tutteEightCage.Adj (tutteModelToCageFun x) (tutteModelToCageFun y) ↔
         tutteModelGraph.Adj x y
       rw [tutteEightCage_adj_decide, tutteModelGraph_def]
       revert x y
       decide }⟩

end TutteModel

end Papers.arxiv_2506_05861
