module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Cooper, Zhibin Du, "Determinants of
   Steiner Distance Hypermatrices", arXiv:2505.10501 (v1), https://arxiv.org/abs/2505.10501.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2505_10501.Defs

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.IntermediateValue

/-!
# Hyperdeterminant Sign and Twisted Positive Definiteness (`arXiv:2505.10501v1`)

This module formalizes the hyperdeterminant sign theorems, all-ones reflection matrix, and
order-`2` / order-`4` twisted positive-definiteness results of Cooper & Du (`arXiv:2505.10501v1`)
inside `namespace Papers.arxiv_2505_10501` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2505_10501.steinerHypermatrixSignAt_completeGraph_fin_two_paper`,
  `Papers.arxiv_2505_10501.steinerHyperdet_of_card_eq_two`,
  `Papers.arxiv_2505_10501.steinerHypermatrixSignAt_of_card_eq_two`: unconditional verification
  of `SimpleGraph.SteinerHypermatrixSignAt` for `K_2` and arbitrary `2`-vertex trees (`k ≥ 2`).
- `Papers.arxiv_2505_10501.projAllOnes`, `Papers.arxiv_2505_10501.projZeroSum`,
  `Papers.arxiv_2505_10501.reflectionAllOnesMatrix_mulVec_decomp`,
  `Papers.arxiv_2505_10501.reflectionAllOnesMatrix_mem_orthogonalGroup`,
  `Papers.arxiv_2505_10501.inv_reflectionAllOnesMatrix`,
  `Papers.arxiv_2505_10501.det_reflectionAllOnesMatrix`: orthogonal projection decomposition and
  all-ones reflection matrix properties (`A⁻¹ = A`, orthogonality, `det A = (-1)^{|V| - 1}`).
- `Papers.arxiv_2505_10501.dotProduct_symTwistedDistMatrix_mulVec_decomp`,
  `Papers.arxiv_2505_10501.posDef_symTwistedDistMatrix`,
  `Papers.arxiv_2505_10501.dotProduct_twistedDistMatrix_pos`,
  `Papers.arxiv_2505_10501.det_twistedDistMatrix_pos`,
  `Papers.arxiv_2505_10501.exists_tree_not_isSymm_twistedDistMatrix`,
  `Papers.arxiv_2505_10501.det_steinerDistMatrix_sign`,
  `Papers.arxiv_2505_10501.steinerHypermatrixSignAt_two`: positive definiteness of `D = MA + AM`,
  quadratic and determinant positivity of `C = MA`, and unconditional `k = 2` sign theorem.
- `Papers.arxiv_2505_10501.eval_quarticTwistC1_decomp`,
  `Papers.arxiv_2505_10501.eval_quarticTwistC3_decomp`,
  `Papers.arxiv_2505_10501.eval_quarticTwistC1_add_C3_decomp`,
  `Papers.arxiv_2505_10501.eval_quarticTwistC1_add_C3_pos`,
  `Papers.arxiv_2505_10501.pathGraph_three_joint_witness`: strict positive definiteness of the
  order-`4` twisted hypermatrix `C_1 + C_3` and joint non-vacuity witness on `pathGraph 3`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2505.10501v1`):
- Lines 286–300: `SimpleGraph.SteinerHypermatrixSignConjecture`,
  `steinerHypermatrixSignAt_completeGraph_fin_two_paper`, `steinerHypermatrixSignAt_of_card_eq_two`.
- Lines 304–315, 363: `reflectionAllOnesMatrix_mulVec_decomp`,
  `reflectionAllOnesMatrix_mem_orthogonalGroup`, `inv_reflectionAllOnesMatrix`,
  `det_reflectionAllOnesMatrix`.
- Lines 328–366: `posDef_symTwistedDistMatrix`,
  `dotProduct_twistedDistMatrix_pos`, `det_twistedDistMatrix_pos`, `det_steinerDistMatrix_sign`,
  `steinerHypermatrixSignAt_two`.
- Lines 368–399: `eval_quarticTwistC1_add_C3_decomp`,
  `eval_quarticTwistC1_add_C3_pos`.

## Formalization Notes

None (for `|V| = 1`, the distance matrix `M` is `0`, so `D = M A + A M` and `C = M A` are strictly
positive definite for `2 ≤ Fintype.card V`; `SteinerHypermatrixSignAt 2` holds unconditionally for
all finite trees including `|V| = 1`).
-/

public section

namespace Papers.arxiv_2505_10501

open SimpleGraph
open scoped Matrix

/-! ### 1. Hyperdeterminant Sign on `K_2` and `2`-Vertex Trees -/

private def isoCompleteGraphFinTwo {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (e : V ≃ Fin 2) : completeGraph (Fin 2) ≃g T where
  toEquiv := e.symm
  map_rel_iff' := by
    intro a b
    by_cases hab : a = b
    · subst hab; simp
    · refine ⟨fun _ ↦ hab, fun _ ↦ ?_⟩
      have hadj := hT.adj_treeParent (e.symm.injective.ne (Ne.symm hab))
      have he_ne_b : e (hT.treeParent (e.symm a) (e.symm b)) ≠ b := fun h ↦
        T.ne_of_adj hadj (e.injective (h.trans (e.apply_symm_apply b).symm))
      have he_eq_a : e (hT.treeParent (e.symm a) (e.symm b)) = a := by
        fin_cases a <;> fin_cases b
        · exact absurd rfl hab
        · have hp := (e (hT.treeParent (e.symm 0) (e.symm 1))).isLt
          have hv := Fin.val_ne_of_ne he_ne_b
          exact Fin.ext (by omega)
        · have hp := (e (hT.treeParent (e.symm 1) (e.symm 0))).isLt
          have hv := Fin.val_ne_of_ne he_ne_b
          exact Fin.ext (by omega)
        · exact absurd rfl hab
      have hp_eq : hT.treeParent (e.symm a) (e.symm b) = e.symm a :=
        e.injective (he_eq_a.trans (e.apply_symm_apply a).symm)
      rwa [hp_eq] at hadj

private lemma hyperdet_steinerHypermatrix_of_card_eq_two {W : Type*}
    {G : SimpleGraph W} (hG : G.IsTree) (n : ℕ) (hn : n = 2) (e : W ≃ Fin n) (k : ℕ) :
    Hypermatrix.hyperdet (fun m : Fin k → Fin n ↦
      (G.steinerHypermatrix k : Hypermatrix k W ℝ) (e.symm ∘ m)) =
    Hypermatrix.hyperdet
      ((completeGraph (Fin 2)).steinerHypermatrix k : Hypermatrix k (Fin 2) ℝ) := by
  subst hn
  exact congrArg Hypermatrix.hyperdet
    (funext fun m ↦ (isoCompleteGraphFinTwo hG e).steinerHypermatrix_eq k m)

/-- The hyperdeterminant sign identity `SteinerHypermatrixSignAt k` holds unconditionally for
`completeGraph (Fin 2)` and every order `2 ≤ k`. -/
theorem steinerHypermatrixSignAt_completeGraph_fin_two_paper {k : ℕ} (hk : 2 ≤ k) :
    (completeGraph (Fin 2)).SteinerHypermatrixSignAt k :=
  SimpleGraph.steinerHypermatrixSignAt_completeGraph_fin_two hk

/-- For any `2`-vertex tree `T`, `T.steinerHyperdet k = (completeGraph (Fin 2)).steinerHyperdet k`.
-/
theorem steinerHyperdet_of_card_eq_two {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hcard : Fintype.card V = 2) (k : ℕ) :
    T.steinerHyperdet k = (completeGraph (Fin 2)).steinerHyperdet k := by
  rw [SimpleGraph.steinerHyperdet_def, SimpleGraph.steinerHyperdet_def,
    hyperdet_steinerHypermatrix_of_card_eq_two hT (Fintype.card V) hcard (Fintype.equivFin V) k,
    hyperdet_steinerHypermatrix_of_card_eq_two isTree_completeGraph_fin_two
      (Fintype.card (Fin 2)) (Fintype.card_fin 2) (Fintype.equivFin (Fin 2)) k]

/-- The hyperdeterminant sign identity `T.SteinerHypermatrixSignAt k` holds unconditionally for
every `2`-vertex tree `T` and every order `2 ≤ k`. -/
theorem steinerHypermatrixSignAt_of_card_eq_two {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hcard : Fintype.card V = 2) {k : ℕ} (hk : 2 ≤ k) :
    T.SteinerHypermatrixSignAt k := by
  rw [SimpleGraph.steinerHypermatrixSignAt_iff, steinerHyperdet_of_card_eq_two hT hcard k, hcard]
  have hK2 := (SimpleGraph.steinerHypermatrixSignAt_iff (completeGraph (Fin 2)) k).mp
    (SimpleGraph.steinerHypermatrixSignAt_completeGraph_fin_two hk)
  rwa [Fintype.card_fin] at hK2

/-! ### 2. Orthogonal Decomposition and All-Ones Reflection Matrix -/

/-- Orthogonal projection `v₁ = ((v ⬝ᵥ J) / |V|) • J` onto `ℝ ∙ allOnesVec V`. -/
noncomputable def projAllOnes {V : Type*} [Fintype V] (v : V → ℝ) : V → ℝ :=
  ((v ⬝ᵥ allOnesVec V) / (Fintype.card V : ℝ)) • allOnesVec V

theorem projAllOnes_def {V : Type*} [Fintype V] (v : V → ℝ) :
    projAllOnes v = ((v ⬝ᵥ allOnesVec V) / (Fintype.card V : ℝ)) • allOnesVec V := by rfl

@[simp]
theorem projAllOnes_apply {V : Type*} [Fintype V] (v : V → ℝ) (u : V) :
    projAllOnes v u = (∑ w : V, v w) / (Fintype.card V : ℝ) := by simp [projAllOnes_def]

/-- Orthogonal projection `v₀ = v - projAllOnes v` onto `zeroSumSubmodule V`. -/
noncomputable def projZeroSum {V : Type*} [Fintype V] (v : V → ℝ) : V → ℝ :=
  v - projAllOnes v

theorem projZeroSum_def {V : Type*} [Fintype V] (v : V → ℝ) :
    projZeroSum v = v - projAllOnes v := by rfl

@[simp]
theorem projZeroSum_apply {V : Type*} [Fintype V] (v : V → ℝ) (u : V) :
    projZeroSum v u = v u - (∑ w : V, v w) / (Fintype.card V : ℝ) := by simp [projZeroSum_def]

@[simp]
theorem projZeroSum_add_projAllOnes {V : Type*} [Fintype V] (v : V → ℝ) :
    projZeroSum v + projAllOnes v = v := by rw [projZeroSum_def, sub_add_cancel]

/-- For nonempty `V`, `projZeroSum v` lies in `zeroSumSubmodule V`. -/
theorem projZeroSum_mem_zeroSumSubmodule {V : Type*} [Fintype V] [Nonempty V] (v : V → ℝ) :
    projZeroSum v ∈ zeroSumSubmodule V := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [mem_zeroSumSubmodule_iff]
  simp [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hn]

private lemma allOnesMatrix_mulVec {V : Type*} [Fintype V] (v : V → ℝ) :
    allOnesMatrix V *ᵥ v = (∑ w : V, v w) • allOnesVec V := by
  ext u; simp [Matrix.mulVec, dotProduct, allOnesMatrix_apply, allOnesVec_apply]

private lemma allOnesMatrix_mul_self (V : Type*) [Fintype V] :
    allOnesMatrix V * allOnesMatrix V = (Fintype.card V : ℝ) • allOnesMatrix V := by
  ext u v; simp [Matrix.mul_apply, allOnesMatrix_apply]

/-- The reflection matrix `reflectionAllOnesMatrix V` fixes the all-ones vector `allOnesVec V`. -/
theorem reflectionAllOnesMatrix_mulVec_allOnesVec (V : Type*) [Fintype V] [DecidableEq V]
    [Nonempty V] :
    reflectionAllOnesMatrix V *ᵥ allOnesVec V = allOnesVec V := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ext u
  rw [reflectionAllOnesMatrix_def, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    allOnesMatrix_mulVec]
  simp only [Pi.sub_apply, Pi.smul_apply, allOnesVec_apply, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, smul_eq_mul, div_mul_cancel₀ _ hn]
  ring

/-- The reflection matrix `reflectionAllOnesMatrix V` negates every vector in `zeroSumSubmodule V`.
-/
theorem reflectionAllOnesMatrix_mulVec_of_mem_zeroSumSubmodule {V : Type*} [Fintype V]
    [DecidableEq V] {y : V → ℝ} (hy : y ∈ zeroSumSubmodule V) :
    reflectionAllOnesMatrix V *ᵥ y = -y := by
  rw [reflectionAllOnesMatrix_def, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    allOnesMatrix_mulVec, (mem_zeroSumSubmodule_iff y).mp hy, zero_smul, smul_zero, zero_sub]

/-- For nonempty `V`, `reflectionAllOnesMatrix V` maps `v = projZeroSum v + projAllOnes v` to
`-projZeroSum v + projAllOnes v`. -/
theorem reflectionAllOnesMatrix_mulVec_decomp {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (v : V → ℝ) :
    reflectionAllOnesMatrix V *ᵥ v = -projZeroSum v + projAllOnes v := by
  conv_lhs => rw [← projZeroSum_add_projAllOnes v]
  rw [Matrix.mulVec_add,
    reflectionAllOnesMatrix_mulVec_of_mem_zeroSumSubmodule (projZeroSum_mem_zeroSumSubmodule v),
    projAllOnes_def, Matrix.mulVec_smul, reflectionAllOnesMatrix_mulVec_allOnesVec]

/-- `reflectionAllOnesMatrix V` is symmetric (`Aᵀ = A`). -/
theorem transpose_reflectionAllOnesMatrix (V : Type*) [Fintype V] [DecidableEq V] :
    (reflectionAllOnesMatrix V)ᵀ = reflectionAllOnesMatrix V := by
  ext u v; simp [Matrix.transpose_apply, reflectionAllOnesMatrix_apply, eq_comm]

/-- `reflectionAllOnesMatrix V` is Hermitian over `ℝ`. -/
theorem isHermitian_reflectionAllOnesMatrix (V : Type*) [Fintype V] [DecidableEq V] :
    (reflectionAllOnesMatrix V).IsHermitian := by
  ext u v
  simpa [Matrix.conjTranspose_apply] using
    congrFun (congrFun (transpose_reflectionAllOnesMatrix V) u) v

/-- For nonempty `V`, `reflectionAllOnesMatrix V * reflectionAllOnesMatrix V = 1`. -/
theorem reflectionAllOnesMatrix_mul_self (V : Type*) [Fintype V] [DecidableEq V] [Nonempty V] :
    reflectionAllOnesMatrix V * reflectionAllOnesMatrix V = 1 := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [reflectionAllOnesMatrix_def, sub_mul, mul_sub, mul_sub, one_mul, mul_one, mul_one,
    smul_mul_assoc, mul_smul_comm, allOnesMatrix_mul_self, smul_smul, smul_smul]
  have hcoeff :
      (2 : ℝ) / (Fintype.card V : ℝ) * ((2 : ℝ) / (Fintype.card V : ℝ)) * (Fintype.card V : ℝ) =
        (2 : ℝ) / (Fintype.card V : ℝ) + (2 : ℝ) / (Fintype.card V : ℝ) := by
    field_simp; ring
  rw [hcoeff, add_smul]
  abel

/-- For nonempty `V`, `reflectionAllOnesMatrix V ∈ Matrix.orthogonalGroup V ℝ`. -/
theorem reflectionAllOnesMatrix_mem_orthogonalGroup (V : Type*) [Fintype V] [DecidableEq V]
    [Nonempty V] :
    reflectionAllOnesMatrix V ∈ Matrix.orthogonalGroup V ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, transpose_reflectionAllOnesMatrix,
    reflectionAllOnesMatrix_mul_self]

/-- For nonempty `V`, `(reflectionAllOnesMatrix V)⁻¹ = reflectionAllOnesMatrix V`. -/
theorem inv_reflectionAllOnesMatrix (V : Type*) [Fintype V] [DecidableEq V] [Nonempty V] :
    (reflectionAllOnesMatrix V)⁻¹ = reflectionAllOnesMatrix V :=
  Matrix.inv_eq_right_inv (reflectionAllOnesMatrix_mul_self V)

/-- For nonempty `V`, `(reflectionAllOnesMatrix V).det = (-1 : ℝ) ^ (Fintype.card V - 1)`. -/
theorem det_reflectionAllOnesMatrix (V : Type*) [Fintype V] [DecidableEq V] [Nonempty V] :
    (reflectionAllOnesMatrix V).det = (-1 : ℝ) ^ (Fintype.card V - 1) := by
  let c : ℝ := -(2 : ℝ) / (Fintype.card V : ℝ)
  let P : Matrix V Unit ℝ := Matrix.of fun _ _ ↦ 1
  let Q : Matrix Unit V ℝ := Matrix.of fun _ _ ↦ c
  have hA : reflectionAllOnesMatrix V = -(1 + P * Q) := by
    ext u v
    simp only [reflectionAllOnesMatrix_apply, Matrix.neg_apply, Matrix.add_apply, Matrix.one_apply,
      Matrix.mul_apply, P, Q, Matrix.of_apply, c, Finset.univ_unique, PUnit.default_eq_unit,
      Finset.sum_singleton, one_mul]
    ring
  have hQP : (1 + Q * P).det = -1 := by
    have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [Matrix.det_unique]
    simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply, Q, P, Matrix.of_apply, c,
      mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp; ring
  rw [hA, Matrix.det_neg, Matrix.det_one_add_mul_comm P Q, hQP]
  have hcard : Fintype.card V = (Fintype.card V - 1) + 1 :=
    (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr Fintype.card_ne_zero)).symm
  conv_lhs => rw [hcard, pow_succ]
  ring

/-! ### 3. Tree Definiteness Helpers and Positive Definiteness of `symTwistedDistMatrix` -/

private lemma isConditionallyStrictNegDef_steinerHypermatrix_even_aux {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {k : ℕ} (hk : 2 ≤ k) (heven : Even k) :
    IsConditionallyStrictNegDef (T.steinerHypermatrix k : Hypermatrix k V ℝ) := by
  classical
  rw [isConditionallyStrictNegDef_iff]
  intro c hc0 hc
  have hsum0 : ∑ v : V, c v = 0 := (mem_zeroSumSubmodule_iff c).mp hc
  obtain ⟨r⟩ := hT.connected.nonempty
  let Z := hT.treeZetaMatrix r ℝ
  rw [hT.eval_steinerHypermatrix_eq_sum (by omega : 1 ≤ k) c,
    ← Finset.sum_coe_sort T.edgeFinset, ← Equiv.sum_comp (hT.treeParentEdgeEquiv r)]
  have hterm : ∀ w : {w : V // w ≠ r},
      Sym2.lift
        ⟨fun u v ↦ (∑ v' : V, c v') ^ k - (∑ v' ∈ T.edgeSide u v, c v') ^ k -
          (∑ v' ∈ T.edgeSide v u, c v') ^ k,
         fun _ _ ↦ by simp only [sub_sub, add_comm]⟩ (hT.treeParentEdgeEquiv r w).1 =
        -2 * ((Z *ᵥ c) w.1) ^ k := by
    intro w
    rw [hT.treeParentEdgeEquiv_apply_coe, Sym2.lift_mk]
    dsimp only
    rw [hsum0, zero_pow (by omega : k ≠ 0)]
    have hbr : T.IsBridge s(w.1, hT.treeParent r w.1) :=
      isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic (hT.adj_treeParent w.2).symm
    have hcompl : (T.edgeSide w.1 (hT.treeParent r w.1))ᶜ = T.edgeSide (hT.treeParent r w.1) w.1 :=
      hbr.compl_edgeSide hT.connected.preconnected
    have hpart : (∑ v' ∈ T.edgeSide w.1 (hT.treeParent r w.1), c v') +
        ∑ v' ∈ T.edgeSide (hT.treeParent r w.1) w.1, c v' = 0 := by
      rw [← hcompl, Finset.sum_add_sum_compl, hsum0]
    have hzw : ∑ v' ∈ T.edgeSide w.1 (hT.treeParent r w.1), c v' = (Z *ᵥ c) w.1 :=
      (hT.treeZetaMatrix_mulVec_eq_sum_edgeSide w.2 c).symm
    have hneg : ∑ v' ∈ T.edgeSide (hT.treeParent r w.1) w.1, c v' = -((Z *ᵥ c) w.1) := by linarith
    rw [hzw, hneg, heven.neg_pow]; ring
  simp_rw [hterm, ← Finset.mul_sum]
  have hpos : 0 < ∑ w : {w : V // w ≠ r}, ((Z *ᵥ c) w.1) ^ k := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ heven.pow_nonneg _) fun hzero ↦ hc0 ?_
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ heven.pow_nonneg _)).mp hzero.symm
    have hZc : Z *ᵥ c = 0 := funext fun v ↦ by
      by_cases hvr : v = r
      · subst hvr; rw [Pi.zero_apply, hT.treeZetaMatrix_mulVec_root, hsum0]
      · exact eq_zero_of_pow_eq_zero (hall ⟨v, hvr⟩ (Finset.mem_univ _))
    calc c = (1 : Matrix V V ℝ) *ᵥ c := (Matrix.one_mulVec c).symm
      _ = (hT.treeMobiusMatrix r ℝ * Z) *ᵥ c := by rw [hT.treeMobiusMatrix_mul_treeZetaMatrix]
      _ = hT.treeMobiusMatrix r ℝ *ᵥ (Z *ᵥ c) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hZc, Matrix.mulVec_zero]
  linarith

private lemma eval_steinerHypermatrix_allOnesVec_pos_aux {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hcard : 2 ≤ Fintype.card V) {k : ℕ} (hk : 2 ≤ k) :
    0 < (T.steinerHypermatrix k : Hypermatrix k V ℝ).eval (allOnesVec V) := by
  classical
  obtain ⟨u, v, huv_ne⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card V)
  let p := hT.treeParent u v
  have hadj : T.Adj p v := hT.adj_treeParent (Ne.symm huv_ne)
  let m₀ : Fin k → V := fun j ↦ if j.val = 0 then p else v
  rw [Hypermatrix.eval_def]
  refine Finset.sum_pos' (fun m _ ↦ ?_) ⟨m₀, Finset.mem_univ m₀, ?_⟩
  · have hnn := (Hypermatrix.isNonneg_iff _).mp (isNonneg_steinerHypermatrix (R := ℝ) T k) m
    rw [Finset.prod_eq_one fun _ _ ↦ allOnesVec_apply _, mul_one]
    exact hnn
  · have hrange : Set.range m₀ = {p, v} := by
      ext x
      simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨j, rfl⟩
        by_cases hj : j.val = 0 <;> simp [m₀, hj]
      · rintro (rfl | rfl)
        · exact ⟨⟨0, by omega⟩, by simp [m₀]⟩
        · exact ⟨⟨1, by omega⟩, by simp [m₀]⟩
    have hrange2 : Set.range (![p, v] : Fin 2 → V) = {p, v} := by
      ext x
      simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    have h2 : (T.steinerHypermatrix 2 : Hypermatrix 2 V ℝ) ![p, v] = T.dist p v := by
      rw [steinerHypermatrix_two_eq_dist hT.connected]; rfl
    rw [steinerHypermatrix_apply, hrange2] at h2
    rw [Finset.prod_eq_one fun _ _ ↦ allOnesVec_apply _, mul_one, steinerHypermatrix_apply,
      hrange, h2, dist_eq_one_iff_adj.mpr hadj, Nat.cast_one]
    exact zero_lt_one

private lemma eval_projAllOnes_sub_eval_projZeroSum_pos {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hcard : 2 ≤ Fintype.card V) {k : ℕ} (hk : 2 ≤ k)
    (heven : Even k) {w : V → ℝ} (hw : w ≠ 0) :
    0 < (T.steinerHypermatrix k : Hypermatrix k V ℝ).eval (projAllOnes w) -
      (T.steinerHypermatrix k : Hypermatrix k V ℝ).eval (projZeroSum w) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let x := projAllOnes w
  let y := projZeroSum w
  let c : ℝ := (w ⬝ᵥ allOnesVec V) / (Fintype.card V : ℝ)
  have hJpos := eval_steinerHypermatrix_allOnesVec_pos_aux hT hcard hk
  have hcnd := isConditionallyStrictNegDef_steinerHypermatrix_even_aux hT hk heven
  have hx_eval : (T.steinerHypermatrix k : Hypermatrix k V ℝ).eval x =
      c ^ k * (T.steinerHypermatrix k : Hypermatrix k V ℝ).eval (allOnesVec V) := by
    dsimp [x, c]; rw [projAllOnes_def, Hypermatrix.eval_smul_right]
  have hx_nonneg : 0 ≤ (T.steinerHypermatrix k : Hypermatrix k V ℝ).eval x := by
    rw [hx_eval]; exact mul_nonneg (heven.pow_nonneg c) hJpos.le
  by_cases hy0 : y = 0
  · have hy_eval : (T.steinerHypermatrix k : Hypermatrix k V ℝ).eval y = 0 := by
      rw [hy0, Hypermatrix.eval_zero_right (by omega : 1 ≤ k)]
    have hc0 : c ≠ 0 := fun hc0 ↦ hw <| by
      have hsum := projZeroSum_add_projAllOnes w
      change y + x = w at hsum
      have hx0 : x = 0 := by dsimp [x, c] at hc0 ⊢; rw [projAllOnes_def, hc0, zero_smul]
      rw [hy0, hx0, add_zero] at hsum
      exact hsum.symm
    have hx_pos : 0 < (T.steinerHypermatrix k : Hypermatrix k V ℝ).eval x := by
      rw [hx_eval]; exact mul_pos (heven.pow_pos hc0) hJpos
    linarith
  · have hy_neg : (T.steinerHypermatrix k : Hypermatrix k V ℝ).eval y < 0 :=
      (isConditionallyStrictNegDef_iff _).mp hcnd y hy0 (projZeroSum_mem_zeroSumSubmodule w)
    linarith

/-- `steinerDistMatrix G` is symmetric (`Mᵀ = M`). -/
theorem transpose_steinerDistMatrix {V : Type*} (G : SimpleGraph V) :
    (steinerDistMatrix G)ᵀ = steinerDistMatrix G := by
  ext u v
  rw [Matrix.transpose_apply, steinerDistMatrix_apply, steinerDistMatrix_apply]
  have hsymm := (Hypermatrix.isSymmetric_iff _).mp (isSymmetric_steinerHypermatrix (R := ℝ) G 2)
  have hswap : (![u, v] : Fin 2 → V) ∘ Equiv.swap 0 1 = ![v, u] := by ext j; fin_cases j <;> rfl
  rw [← hswap]
  exact hsymm (Equiv.swap 0 1) ![u, v]

/-- Quadratic form of `steinerDistMatrix G` equals `(G.steinerHypermatrix 2).eval`. -/
theorem dotProduct_steinerDistMatrix_mulVec {V : Type*} [Fintype V] (G : SimpleGraph V)
    (x : V → ℝ) :
    x ⬝ᵥ (steinerDistMatrix G *ᵥ x) = (G.steinerHypermatrix 2 : Hypermatrix 2 V ℝ).eval x := by
  rw [Hypermatrix.eval_def]
  simp only [dotProduct, Matrix.mulVec, steinerDistMatrix_apply, Finset.mul_sum]
  rw [← Equiv.sum_comp (finTwoArrowEquiv V).symm]
  simp only [Fintype.sum_prod_type, finTwoArrowEquiv_symm_apply, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring

private lemma dotProduct_symm_mulVec_comm {V : Type*} [Fintype V] {M : Matrix V V ℝ}
    (hM : Mᵀ = M) (u v : V → ℝ) :
    u ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ (M *ᵥ u) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM, dotProduct_comm]

/-- `symTwistedDistMatrix G = twistedDistMatrix G + (twistedDistMatrix G)ᵀ`. -/
theorem symTwistedDistMatrix_eq_add_transpose {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    symTwistedDistMatrix G = twistedDistMatrix G + (twistedDistMatrix G)ᵀ := by
  rw [symTwistedDistMatrix_def, twistedDistMatrix_def, Matrix.transpose_mul,
    transpose_steinerDistMatrix, transpose_reflectionAllOnesMatrix]

/-- `symTwistedDistMatrix G` is Hermitian (symmetric over `ℝ`). -/
theorem isHermitian_symTwistedDistMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    (symTwistedDistMatrix G).IsHermitian := by
  have hsymm : (symTwistedDistMatrix G)ᵀ = symTwistedDistMatrix G := by
    rw [symTwistedDistMatrix_eq_add_transpose, Matrix.transpose_add, Matrix.transpose_transpose,
      add_comm]
  ext u v; simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hsymm u) v

/-- For nonempty `V`, the quadratic form of `symTwistedDistMatrix G` decomposes as
`-2 * (y ⬝ᵥ (M *ᵥ y)) + 2 * (z ⬝ᵥ (M *ᵥ z))` for `y = projZeroSum x` and `z = projAllOnes x`. -/
theorem dotProduct_symTwistedDistMatrix_mulVec_decomp {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) (x : V → ℝ) :
    x ⬝ᵥ (symTwistedDistMatrix G *ᵥ x) =
      -2 * (projZeroSum x ⬝ᵥ (steinerDistMatrix G *ᵥ projZeroSum x)) +
        2 * (projAllOnes x ⬝ᵥ (steinerDistMatrix G *ᵥ projAllOnes x)) := by
  let y := projZeroSum x
  let z := projAllOnes x
  let M := steinerDistMatrix G
  let A := reflectionAllOnesMatrix V
  have hx : x = y + z := (projZeroSum_add_projAllOnes x).symm
  have hAy : A *ᵥ y = -y :=
    reflectionAllOnesMatrix_mulVec_of_mem_zeroSumSubmodule (projZeroSum_mem_zeroSumSubmodule x)
  have hAz : A *ᵥ z = z := by
    dsimp [A, z]
    rw [projAllOnes_def, Matrix.mulVec_smul, reflectionAllOnesMatrix_mulVec_allOnesVec]
  have hCyz : (y + z) ⬝ᵥ (M *ᵥ (A *ᵥ (y + z))) = -(y ⬝ᵥ (M *ᵥ y)) + z ⬝ᵥ (M *ᵥ z) := by
    rw [Matrix.mulVec_add, hAy, hAz, Matrix.mulVec_add, Matrix.mulVec_neg, add_dotProduct,
      dotProduct_add, dotProduct_add, dotProduct_neg, dotProduct_neg,
      dotProduct_symm_mulVec_comm (transpose_steinerDistMatrix G) z y]
    ring
  have htr : x ⬝ᵥ ((twistedDistMatrix G)ᵀ *ᵥ x) = x ⬝ᵥ (twistedDistMatrix G *ᵥ x) := by
    rw [Matrix.mulVec_transpose, dotProduct_comm, Matrix.dotProduct_mulVec]
  conv_lhs =>
    rw [symTwistedDistMatrix_eq_add_transpose, Matrix.add_mulVec, dotProduct_add, htr, hx,
      twistedDistMatrix_def, ← Matrix.mulVec_mulVec]
  dsimp only [y, z, M, A] at hCyz ⊢
  linarith [hCyz]

/-- For every finite tree `T` with `2 ≤ Fintype.card V`, `symTwistedDistMatrix T = M A + A M` is
positive definite. -/
theorem posDef_symTwistedDistMatrix {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) (hcard : 2 ≤ Fintype.card V) :
    (symTwistedDistMatrix T).PosDef := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_symTwistedDistMatrix T) fun {x} hx ↦ ?_
  rw [star_trivial, dotProduct_symTwistedDistMatrix_mulVec_decomp,
    dotProduct_steinerDistMatrix_mulVec, dotProduct_steinerDistMatrix_mulVec]
  linarith [eval_projAllOnes_sub_eval_projZeroSum_pos hT hcard (by decide : 2 ≤ 2) ⟨1, rfl⟩ hx]

/-! ### 4. Quadratic and Determinant Positivity of `C = M A` and `k = 2` Sign Theorem -/

/-- For every finite tree `T` with `2 ≤ Fintype.card V` and every nonzero `x : V → ℝ`,
`0 < x ⬝ᵥ (twistedDistMatrix T *ᵥ x)`. -/
theorem dotProduct_twistedDistMatrix_pos {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (hcard : 2 ≤ Fintype.card V)
    {x : V → ℝ} (hx : x ≠ 0) :
    0 < x ⬝ᵥ (twistedDistMatrix T *ᵥ x) := by
  have hD : 0 < x ⬝ᵥ (symTwistedDistMatrix T *ᵥ x) := by
    simpa [star_trivial] using (posDef_symTwistedDistMatrix hT hcard).dotProduct_mulVec_pos hx
  have htr : x ⬝ᵥ ((twistedDistMatrix T)ᵀ *ᵥ x) = x ⬝ᵥ (twistedDistMatrix T *ᵥ x) := by
    rw [Matrix.mulVec_transpose, dotProduct_comm, Matrix.dotProduct_mulVec]
  rw [symTwistedDistMatrix_eq_add_transpose, Matrix.add_mulVec, dotProduct_add, htr] at hD
  linarith

private lemma det_pos_of_dotProduct_mulVec_pos {V : Type*} [Fintype V] [DecidableEq V]
    {C : Matrix V V ℝ} (hC : ∀ {x : V → ℝ}, x ≠ 0 → 0 < x ⬝ᵥ (C *ᵥ x)) :
    0 < C.det := by
  let H : ℝ → Matrix V V ℝ := fun t ↦ (1 - t) • (1 : Matrix V V ℝ) + t • C
  have hcont : Continuous (fun t ↦ (H t).det) :=
    (((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)).matrix_det
  have hne : ∀ t ∈ Set.Icc (0 : ℝ) 1, (H t).det ≠ 0 := by
    rintro t ⟨ht0, ht1⟩ hdet0
    obtain ⟨v, hv0, hHv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv0
    have hvv : 0 < v ⬝ᵥ v := Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (v i))
      ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
    have hvCv : 0 < v ⬝ᵥ (C *ᵥ v) := hC hv0
    have hzero : v ⬝ᵥ (H t *ᵥ v) = 0 := by rw [hHv, dotProduct_zero]
    have hexp : v ⬝ᵥ (H t *ᵥ v) = (1 - t) * (v ⬝ᵥ v) + t * (v ⬝ᵥ (C *ᵥ v)) := by
      dsimp [H]
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    rw [hexp] at hzero
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · linarith
    · linarith [mul_nonneg (by linarith : 0 ≤ 1 - t) hvv.le, mul_pos ht_pos hvCv]
  by_contra hle
  push Not at hle
  obtain ⟨t, htIcc, ht0⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hcont.continuousOn
    (⟨by simpa [H] using hle, by simp [H]⟩ : (0 : ℝ) ∈ Set.Icc ((H 1).det) ((H 0).det))
  exact hne t htIcc ht0

/-- For every finite tree `T` with `2 ≤ Fintype.card V`, `0 < (twistedDistMatrix T).det`. -/
theorem det_twistedDistMatrix_pos {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) (hcard : 2 ≤ Fintype.card V) :
    0 < (twistedDistMatrix T).det :=
  det_pos_of_dotProduct_mulVec_pos (dotProduct_twistedDistMatrix_pos hT hcard)

private lemma steinerDistMatrix_pathGraph_three :
    steinerDistMatrix (pathGraph 3) = !![(0 : ℝ), 1, 2; 1, 0, 1; 2, 1, 0] := by
  have hT : (pathGraph 3).IsTree := isTree_pathGraph_add_one 2
  have hd01 : (pathGraph 3).dist 0 1 = 1 := dist_eq_one_iff_adj.mpr (by simp [pathGraph_adj])
  have hd12 : (pathGraph 3).dist 1 2 = 1 := dist_eq_one_iff_adj.mpr (by simp [pathGraph_adj])
  have hd10 : (pathGraph 3).dist 1 0 = 1 := by rw [dist_comm, hd01]
  have hd21 : (pathGraph 3).dist 2 1 = 1 := by rw [dist_comm, hd12]
  have hd02 : (pathGraph 3).dist 0 2 = 2 := by
    have hgt := hT.connected.one_lt_dist_of_ne_of_not_adj (u := 0) (v := 2) (by decide)
      (by simp [pathGraph_adj])
    have hle := hT.connected.dist_triangle (u := 0) (v := 1) (w := 2)
    omega
  have hd20 : (pathGraph 3).dist 2 0 = 2 := by rw [dist_comm, hd02]
  ext i j
  rw [steinerDistMatrix_apply, steinerHypermatrix_two_eq_dist hT.connected]
  fin_cases i <;> fin_cases j <;> simp [hd01, hd12, hd10, hd21, hd02, hd20]

/-- On the `3`-vertex tree `pathGraph 3`, `twistedDistMatrix (pathGraph 3)` is not symmetric. -/
theorem exists_tree_not_isSymm_twistedDistMatrix :
    (pathGraph 3).IsTree ∧ ¬ (twistedDistMatrix (pathGraph 3)).IsSymm := by
  refine ⟨isTree_pathGraph_add_one 2, fun hsymm ↦ ?_⟩
  have h01 := hsymm.apply 0 1
  rw [twistedDistMatrix_def, steinerDistMatrix_pathGraph_three] at h01
  simp only [Matrix.mul_apply, Fin.sum_univ_three, reflectionAllOnesMatrix_apply,
    Fintype.card_fin] at h01
  norm_num at h01

/-- At order `k = 2` (for nonempty `V`), `G.steinerHyperdet 2 = (steinerDistMatrix G).det`. -/
theorem steinerHyperdet_two_eq_det_steinerDistMatrix {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) :
    G.steinerHyperdet 2 = (steinerDistMatrix G).det := by
  rw [SimpleGraph.steinerHyperdet_def, Hypermatrix.hyperdet_two Fintype.card_pos]
  have hmat :
      (Matrix.of fun i j : Fin (Fintype.card V) ↦
        (G.steinerHypermatrix 2 : Hypermatrix 2 V ℝ) ((Fintype.equivFin V).symm ∘ ![i, j])) =
        Matrix.reindex (Fintype.equivFin V) (Fintype.equivFin V) (steinerDistMatrix G) := by
    ext i j
    simp only [Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      steinerDistMatrix_apply]
    exact congrArg _ (funext fun a ↦ by fin_cases a <;> rfl)
  rw [hmat, Matrix.det_reindex_self]

/-- For every finite tree `T` with `2 ≤ Fintype.card V`, `(steinerDistMatrix T).det ≠ 0` and
`Real.sign (steinerDistMatrix T).det = (-1 : ℝ) ^ (Fintype.card V - 1)`. -/
theorem det_steinerDistMatrix_sign {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) (hcard : 2 ≤ Fintype.card V) :
    (steinerDistMatrix T).det ≠ 0 ∧
      Real.sign (steinerDistMatrix T).det = (-1 : ℝ) ^ (Fintype.card V - 1) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hCpos : 0 < (twistedDistMatrix T).det := det_twistedDistMatrix_pos hT hcard
  have hmul : (twistedDistMatrix T).det =
      (steinerDistMatrix T).det * (-1 : ℝ) ^ (Fintype.card V - 1) := by
    rw [twistedDistMatrix_def, Matrix.det_mul, det_reflectionAllOnesMatrix]
  rcases Nat.even_or_odd (Fintype.card V - 1) with he | ho
  · rw [he.neg_one_pow, mul_one] at hmul
    rw [he.neg_one_pow, ← hmul]
    exact ⟨hCpos.ne', Real.sign_of_pos hCpos⟩
  · rw [ho.neg_one_pow, mul_neg_one] at hmul
    have hMneg : (steinerDistMatrix T).det < 0 := by linarith
    rw [ho.neg_one_pow]
    exact ⟨hMneg.ne, Real.sign_of_neg hMneg⟩

/-- `T.SteinerHypermatrixSignAt 2` holds unconditionally for every finite tree `T`. -/
theorem steinerHypermatrixSignAt_two {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) :
    T.SteinerHypermatrixSignAt 2 := by
  classical
  have : Nonempty V := hT.connected.nonempty
  have hpos : 1 ≤ Fintype.card V :=
    Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr hT.connected.nonempty)
  rcases eq_or_lt_of_le hpos with h1 | h2
  · exact T.steinerHypermatrixSignAt_of_card_eq_one h1.symm (by decide)
  · rw [SimpleGraph.steinerHypermatrixSignAt_iff, steinerHyperdet_two_eq_det_steinerDistMatrix]
    exact fun _ ↦ (det_steinerDistMatrix_sign hT h2).2

/-! ### 5. Order-`4` Twisted Steiner Hypermatrix `C_1 + C_3` -/

/-- Multilinear-form representation `(quarticTwistC1 G).eval w = M(w, w, w, A w)`. -/
theorem eval_quarticTwistC1 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (w : V → ℝ) :
    (quarticTwistC1 G).eval w =
      (G.steinerHypermatrix 4 : Hypermatrix 4 V ℝ).toMultilinearMap
        ![w, w, w, reflectionAllOnesMatrix V *ᵥ w] := by
  let e : ((Fin 3 → V) × V) ≃ (Fin 4 → V) :=
    { toFun := fun ⟨p, d⟩ ↦ ![p 0, p 1, p 2, d]
      invFun := fun m ↦ (![m 0, m 1, m 2], m 3)
      left_inv := fun ⟨p, d⟩ ↦ Prod.ext (by ext j; fin_cases j <;> rfl) rfl
      right_inv := fun m ↦ by ext j; fin_cases j <;> rfl }
  rw [Hypermatrix.eval_def, Hypermatrix.toMultilinearMap_apply, ← Equiv.sum_comp e,
    ← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hupd : ∀ d v : V,
      Function.update (![p 0, p 1, p 2, d] : Fin 4 → V) 3 v = ![p 0, p 1, p 2, v] :=
    fun _ _ ↦ by ext j; fin_cases j <;> rfl
  simp only [e, Equiv.coe_fn_mk, quarticTwistC1_apply, Fin.prod_univ_four, hupd,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun d _ ↦ by ring

private lemma sum_fin_three {V : Type*} [Fintype V] (g : V → V → V → ℝ) :
    (∑ v₁ : V, ∑ v₂ : V, ∑ v₃ : V, g v₁ v₂ v₃) = ∑ q : Fin 3 → V, g (q 0) (q 1) (q 2) := by
  let e3 : (V × (V × V)) ≃ (Fin 3 → V) :=
    { toFun := fun ⟨v₁, v₂, v₃⟩ ↦ ![v₁, v₂, v₃]
      invFun := fun q ↦ (q 0, (q 1, q 2))
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun q ↦ by ext j; fin_cases j <;> rfl }
  rw [← Equiv.sum_comp e3, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v₁ _ ↦ ?_
  rw [Fintype.sum_prod_type]
  rfl

private lemma mul_three_sums {V : Type*} [Fintype V] (c₀ : ℝ) (f₁ f₂ f₃ : V → ℝ) :
    c₀ * ((∑ b : V, f₁ b) * ((∑ c : V, f₂ c) * (∑ d : V, f₃ d))) =
      ∑ b : V, ∑ c : V, ∑ d : V, c₀ * (f₁ b * (f₂ c * f₃ d)) := by
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]

/-- Multilinear-form representation `(quarticTwistC3 G).eval w = M(w, A w, A w, A w)`. -/
theorem eval_quarticTwistC3 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (w : V → ℝ) :
    (quarticTwistC3 G).eval w =
      (G.steinerHypermatrix 4 : Hypermatrix 4 V ℝ).toMultilinearMap
        ![w, reflectionAllOnesMatrix V *ᵥ w, reflectionAllOnesMatrix V *ᵥ w,
          reflectionAllOnesMatrix V *ᵥ w] := by
  let e : (V × (Fin 3 → V)) ≃ (Fin 4 → V) :=
    { toFun := fun ⟨a, p⟩ ↦ ![a, p 0, p 1, p 2]
      invFun := fun m ↦ (m 0, ![m 1, m 2, m 3])
      left_inv := fun ⟨a, p⟩ ↦ Prod.ext rfl (by ext j; fin_cases j <;> rfl)
      right_inv := fun m ↦ by ext j; fin_cases j <;> rfl }
  rw [Hypermatrix.eval_def, Hypermatrix.toMultilinearMap_apply, ← Equiv.sum_comp e,
    ← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [e, Equiv.coe_fn_mk, quarticTwistC3_apply, Fin.prod_univ_four, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons]
  have hlhs : ∀ p : Fin 3 → V,
      (∑ v₁ : V, ∑ v₂ : V, ∑ v₃ : V,
          (G.steinerHypermatrix 4 : Hypermatrix 4 V ℝ) ![a, v₁, v₂, v₃] *
            (reflectionAllOnesMatrix V v₁ (p 0) * reflectionAllOnesMatrix V v₂ (p 1) *
              reflectionAllOnesMatrix V v₃ (p 2))) *
        (w a * w (p 0) * w (p 1) * w (p 2)) =
      ∑ q : Fin 3 → V,
        (G.steinerHypermatrix 4 : Hypermatrix 4 V ℝ) ![a, q 0, q 1, q 2] *
          (reflectionAllOnesMatrix V (q 0) (p 0) * reflectionAllOnesMatrix V (q 1) (p 1) *
            reflectionAllOnesMatrix V (q 2) (p 2)) *
          (w a * w (p 0) * w (p 1) * w (p 2)) := fun p ↦ by
    rw [sum_fin_three fun v₁ v₂ v₃ ↦
      (G.steinerHypermatrix 4 : Hypermatrix 4 V ℝ) ![a, v₁, v₂, v₃] *
        (reflectionAllOnesMatrix V v₁ (p 0) * reflectionAllOnesMatrix V v₂ (p 1) *
          reflectionAllOnesMatrix V v₃ (p 2)), Finset.sum_mul]
  simp_rw [hlhs]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [← sum_fin_three fun b c d ↦
    (G.steinerHypermatrix 4 : Hypermatrix 4 V ℝ) ![a, q 0, q 1, q 2] *
      (reflectionAllOnesMatrix V (q 0) b * reflectionAllOnesMatrix V (q 1) c *
        reflectionAllOnesMatrix V (q 2) d) *
      (w a * w b * w c * w d)]
  have hassoc : ∀ x y₁ y₂ y₃ y₄ : ℝ, x * (y₁ * y₂ * y₃ * y₄) = (x * y₁) * (y₂ * (y₃ * y₄)) :=
    fun _ _ _ _ _ ↦ by ring
  rw [hassoc]
  simp only [Matrix.mulVec, dotProduct]
  rw [mul_three_sums]
  exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦
    Finset.sum_congr rfl fun d _ ↦ by ring

private lemma symm_hypermatrix_fin4_three_one {V : Type*} [Fintype V] {M : Hypermatrix 4 V ℝ}
    (hM : M.IsSymmetric) (a b : V → ℝ) :
    4 * M.toMultilinearMap ![a, a, a, b] =
      M.toMultilinearMap ![a, a, a, b] + M.toMultilinearMap ![a, a, b, a] +
        M.toMultilinearMap ![a, b, a, a] + M.toMultilinearMap ![b, a, a, a] := by
  have hu := hM.toMultilinearMap
  have h23 : M.toMultilinearMap ![a, a, b, a] = M.toMultilinearMap ![a, a, a, b] := by
    have hs : (![a, a, a, b] : Fin 4 → V → ℝ) ∘ Equiv.swap 2 3 = ![a, a, b, a] := by
      ext j; fin_cases j <;> rfl
    rw [← hs]; exact hu.apply_comp (Equiv.swap 2 3) _
  have h13 : M.toMultilinearMap ![a, b, a, a] = M.toMultilinearMap ![a, a, a, b] := by
    have hs : (![a, a, a, b] : Fin 4 → V → ℝ) ∘ Equiv.swap 1 3 = ![a, b, a, a] := by
      ext j; fin_cases j <;> rfl
    rw [← hs]; exact hu.apply_comp (Equiv.swap 1 3) _
  have h03 : M.toMultilinearMap ![b, a, a, a] = M.toMultilinearMap ![a, a, a, b] := by
    have hs : (![a, a, a, b] : Fin 4 → V → ℝ) ∘ Equiv.swap 0 3 = ![b, a, a, a] := by
      ext j; fin_cases j <;> rfl
    rw [← hs]; exact hu.apply_comp (Equiv.swap 0 3) _
  linarith

private lemma symm_hypermatrix_fin4_c1 {V : Type*} [Fintype V] {M : Hypermatrix 4 V ℝ}
    (hM : M.IsSymmetric) (x y : V → ℝ) :
    M.toMultilinearMap ![x + y, x + y, x + y, x - y] =
      M.eval x + 2 * M.toMultilinearMap ![x, x, x, y] -
        2 * M.toMultilinearMap ![x, y, y, y] - M.eval y := by
  have hs1 := symm_hypermatrix_fin4_three_one hM (x + y) (x - y)
  have hs2 := symm_hypermatrix_fin4_three_one hM x y
  have hs3 : 4 * M.toMultilinearMap ![x, y, y, y] =
      M.toMultilinearMap ![y, y, y, x] + M.toMultilinearMap ![y, y, x, y] +
        M.toMultilinearMap ![y, x, y, y] + M.toMultilinearMap ![x, y, y, y] := by
    have hs : (![x, y, y, y] : Fin 4 → V → ℝ) ∘ Equiv.swap 0 3 = ![y, y, y, x] := by
      ext j; fin_cases j <;> rfl
    have h03 : M.toMultilinearMap ![y, y, y, x] = M.toMultilinearMap ![x, y, y, y] := by
      rw [← hs]; exact hM.toMultilinearMap.apply_comp (Equiv.swap 0 3) _
    linarith [symm_hypermatrix_fin4_three_one hM y x, h03]
  have hsum :
      M.toMultilinearMap ![x + y, x + y, x + y, x - y] +
        M.toMultilinearMap ![x + y, x + y, x - y, x + y] +
        M.toMultilinearMap ![x + y, x - y, x + y, x + y] +
        M.toMultilinearMap ![x - y, x + y, x + y, x + y] =
      4 * M.eval x +
        2 * (M.toMultilinearMap ![x, x, x, y] + M.toMultilinearMap ![x, x, y, x] +
          M.toMultilinearMap ![x, y, x, x] + M.toMultilinearMap ![y, x, x, x]) -
        2 * (M.toMultilinearMap ![y, y, y, x] + M.toMultilinearMap ![y, y, x, y] +
          M.toMultilinearMap ![y, x, y, y] + M.toMultilinearMap ![x, y, y, y]) -
        4 * M.eval y := by
    simp only [Hypermatrix.toMultilinearMap_apply, Hypermatrix.eval_def, Fin.prod_univ_four,
      Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Pi.add_apply, Pi.sub_apply]
    ring
  linarith

/-- Orthogonal projection expansion of `(quarticTwistC1 G).eval w`: for `x = projAllOnes w` and
`y = projZeroSum w`, `C_1.eval w = M.eval x + 2 M(x, x, x, y) - 2 M(x, y, y, y) - M.eval y`. -/
theorem eval_quarticTwistC1_decomp {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) (w : V → ℝ) :
    (quarticTwistC1 G).eval w =
      (G.steinerHypermatrix 4 : Hypermatrix 4 V ℝ).eval (projAllOnes w) +
        2 * (G.steinerHypermatrix 4 : Hypermatrix 4 V ℝ).toMultilinearMap
          ![projAllOnes w, projAllOnes w, projAllOnes w, projZeroSum w] -
        2 * (G.steinerHypermatrix 4 : Hypermatrix 4 V ℝ).toMultilinearMap
          ![projAllOnes w, projZeroSum w, projZeroSum w, projZeroSum w] -
        (G.steinerHypermatrix 4 : Hypermatrix 4 V ℝ).eval (projZeroSum w) := by
  have hw_eq : w = projAllOnes w + projZeroSum w := by rw [add_comm, projZeroSum_add_projAllOnes]
  have hAw_eq : reflectionAllOnesMatrix V *ᵥ w = projAllOnes w - projZeroSum w := by
    rw [reflectionAllOnesMatrix_mulVec_decomp]; abel
  rw [eval_quarticTwistC1, congrArg₂
    (fun u v ↦ (G.steinerHypermatrix 4 : Hypermatrix 4 V ℝ).toMultilinearMap ![u, u, u, v])
    hw_eq hAw_eq]
  exact symm_hypermatrix_fin4_c1 (isSymmetric_steinerHypermatrix (R := ℝ) G 4)
    (projAllOnes w) (projZeroSum w)

/-- Orthogonal projection expansion of `(quarticTwistC3 G).eval w`: for `x = projAllOnes w` and
`y = projZeroSum w`, `C_3.eval w = M.eval x - 2 M(x, x, x, y) + 2 M(x, y, y, y) - M.eval y`. -/
theorem eval_quarticTwistC3_decomp {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) (w : V → ℝ) :
    (quarticTwistC3 G).eval w =
      (G.steinerHypermatrix 4 : Hypermatrix 4 V ℝ).eval (projAllOnes w) -
        2 * (G.steinerHypermatrix 4 : Hypermatrix 4 V ℝ).toMultilinearMap
          ![projAllOnes w, projAllOnes w, projAllOnes w, projZeroSum w] +
        2 * (G.steinerHypermatrix 4 : Hypermatrix 4 V ℝ).toMultilinearMap
          ![projAllOnes w, projZeroSum w, projZeroSum w, projZeroSum w] -
        (G.steinerHypermatrix 4 : Hypermatrix 4 V ℝ).eval (projZeroSum w) := by
  let x := projAllOnes w
  let y := projZeroSum w
  let M : Hypermatrix 4 V ℝ := G.steinerHypermatrix 4
  have hM := isSymmetric_steinerHypermatrix (R := ℝ) G 4
  have hw_eq : w = x - (-y) := by
    dsimp [x, y]; rw [sub_neg_eq_add, add_comm, projZeroSum_add_projAllOnes]
  have hAw_eq : reflectionAllOnesMatrix V *ᵥ w = x + (-y) := by
    dsimp [x, y]; rw [reflectionAllOnesMatrix_mulVec_decomp]; abel
  have harg : (![x + (-y), x + (-y), x + (-y), x - (-y)] : Fin 4 → V → ℝ) ∘ Equiv.swap 0 3 =
      ![x - (-y), x + (-y), x + (-y), x + (-y)] := by ext j; fin_cases j <;> rfl
  have hsw : M.toMultilinearMap ![x - (-y), x + (-y), x + (-y), x + (-y)] =
      M.toMultilinearMap ![x + (-y), x + (-y), x + (-y), x - (-y)] := by
    rw [← harg]; exact hM.toMultilinearMap.apply_comp (Equiv.swap 0 3) _
  have hc := symm_hypermatrix_fin4_c1 hM x (-y)
  have hn1 : M.toMultilinearMap ![x, x, x, -y] = -M.toMultilinearMap ![x, x, x, y] := by
    simp [Hypermatrix.toMultilinearMap_apply, Fin.prod_univ_four, ← Finset.sum_neg_distrib]
  have hn3 : M.toMultilinearMap ![x, -y, -y, -y] = -M.toMultilinearMap ![x, y, y, y] := by
    simp [Hypermatrix.toMultilinearMap_apply, Fin.prod_univ_four, ← Finset.sum_neg_distrib]
  have hn4 : M.eval (-y) = M.eval y := by
    have heq : (-y : V → ℝ) = (-1 : ℝ) • y := by ext u; simp
    rw [heq, Hypermatrix.eval_smul_right]; norm_num
  rw [eval_quarticTwistC3,
    congrArg₂ (fun u v ↦ M.toMultilinearMap ![u, v, v, v]) hw_eq hAw_eq,
    hsw, hc, hn1, hn3, hn4]
  ring

/-- For nonempty `V`, `(quarticTwistC1 G + quarticTwistC3 G).eval w` simplifies to
`2 * M.eval (projAllOnes w) - 2 * M.eval (projZeroSum w)`. -/
theorem eval_quarticTwistC1_add_C3_decomp {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) (w : V → ℝ) :
    ((quarticTwistC1 G + quarticTwistC3 G) : Hypermatrix 4 V ℝ).eval w =
      2 * (G.steinerHypermatrix 4 : Hypermatrix 4 V ℝ).eval (projAllOnes w) -
        2 * (G.steinerHypermatrix 4 : Hypermatrix 4 V ℝ).eval (projZeroSum w) := by
  rw [Hypermatrix.eval_add, eval_quarticTwistC1_decomp, eval_quarticTwistC3_decomp]
  ring

/-- For every finite tree `T` with `2 ≤ Fintype.card V` and every nonzero `w : V → ℝ`,
`0 < ((quarticTwistC1 T + quarticTwistC3 T) : Hypermatrix 4 V ℝ).eval w`. -/
theorem eval_quarticTwistC1_add_C3_pos {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) (hcard : 2 ≤ Fintype.card V) {w : V → ℝ} (hw : w ≠ 0) :
    0 < ((quarticTwistC1 T + quarticTwistC3 T) : Hypermatrix 4 V ℝ).eval w := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  rw [eval_quarticTwistC1_add_C3_decomp T w]
  linarith [eval_projAllOnes_sub_eval_projZeroSum_pos hT hcard (by decide : 2 ≤ 4) ⟨2, rfl⟩ hw]

/-! ### 6. Joint Non-Vacuity Witness on `pathGraph 3` -/

/-- **Joint Non-Vacuity Witness on `pathGraph 3` (`|V| = 3`)**: simultaneously inhabits `IsTree`,
conditional strict negative definiteness of `steinerHypermatrix 4`, positive definiteness of
`symTwistedDistMatrix`, determinant positivity of `twistedDistMatrix`, `SteinerHypermatrixSignAt 2`
with exact value `steinerHyperdet 2 = 4`, and strict positive definiteness of
`quarticTwistC1 + quarticTwistC3`. -/
theorem pathGraph_three_joint_witness :
    (pathGraph 3).IsTree ∧
      IsConditionallyStrictNegDef
        ((pathGraph 3).steinerHypermatrix 4 : Hypermatrix 4 (Fin 3) ℝ) ∧
      (symTwistedDistMatrix (pathGraph 3)).PosDef ∧
      0 < (twistedDistMatrix (pathGraph 3)).det ∧
      (pathGraph 3).SteinerHypermatrixSignAt 2 ∧
      (pathGraph 3).steinerHyperdet 2 = 4 ∧
      ∀ w : Fin 3 → ℝ, w ≠ 0 →
        0 < ((quarticTwistC1 (pathGraph 3) + quarticTwistC3 (pathGraph 3)) :
          Hypermatrix 4 (Fin 3) ℝ).eval w := by
  have hT : (pathGraph 3).IsTree := isTree_pathGraph_add_one 2
  have hcard : 2 ≤ Fintype.card (Fin 3) := by simp
  have hdet4 : (pathGraph 3).steinerHyperdet 2 = 4 := by
    rw [steinerHyperdet_two_eq_det_steinerDistMatrix, steinerDistMatrix_pathGraph_three,
      Matrix.det_fin_three]
    norm_num
  exact ⟨hT,
    isConditionallyStrictNegDef_steinerHypermatrix_even_aux hT (by decide : 2 ≤ 4) ⟨2, rfl⟩,
    posDef_symTwistedDistMatrix hT hcard,
    det_twistedDistMatrix_pos hT hcard,
    steinerHypermatrixSignAt_two hT,
    hdet4,
    fun _ hw ↦ eval_quarticTwistC1_add_C3_pos hT hcard hw⟩

end Papers.arxiv_2505_10501
