module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darij Grinberg, Ekaterina A. Vassilieva, "A
   permutation based approach to the $q$-deformation of the Dynkin Operator", arXiv:2504.09709
   (v2), https://arxiv.org/abs/2504.09709v2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_09709.IdempotenceAndSpectrum
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.LinearAlgebra.Semisimple
public import Mathlib.RingTheory.RootsOfUnity.Complex

import Mathlib.Tactic.Ring

/-!
# Non-Diagonalizability of the $q$-Dynkin Operator at $n = 7$ and $q = e^{\pi i / 3}$

Formalization of Remark 1 of Grinberg and Vassilieva (`arXiv:2504.09709v2`,
`20241107GrinbergVassilieva.tex`, lines 726–735) under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`): left multiplication by
`\mathbf{V}_7^{(q)}` on `\Sigma_7` has a nontrivial Jordan block at eigenvalue `1` and is not
diagonalizable whenever `q^2 - q + 1 = 0` in a field `k`, in particular for any primitive `6`-th
root of unity and for `q = e^{\pi i / 3} \in \mathbb{C}`.

## Main declarations

- `sq_sub_add_one_eq_zero_of_isPrimitiveRoot_six`: `q^2 - q + 1 = 0` for primitive `6`-th roots.
- `range_sq_lt_range_dynkinLeftMul_seven_sub_one`,
  `dynkinLeftMul_seven_eigenspace_one_lt_genEigenspace`,
  `exists_nontrivial_jordan_chain_dynkinLeftMul_seven`: strict range drop and nontrivial
  Jordan block for eigenvalue `1`.
- `not_isSemisimple_dynkinLeftMul_seven`, `not_iSup_eigenspace_eq_top_dynkinLeftMul_seven`,
  `not_isDiag_toMatrix_dynkinLeftMul_seven`, `not_exists_isDiag_toMatrix_dynkinLeftMul_seven`
  (and `*_of_isPrimitiveRoot` corollaries): non-semisimplicity and non-diagonalizability.
- `isPrimitiveRoot_exp_pi_I_div_three`, `exp_pi_I_div_three_sq_sub_add_one`,
  `remark1_nontrivial_jordan_block_and_not_diagonalizable`: specialization at `e^{\pi i / 3}`.
-/

public section

namespace Papers.arxiv_2504_09709

open Finset
open QAnalogue

/-! ### 1. Arithmetic for `q^2 - q + 1 = 0` and Primitive Sixth Roots of Unity -/

section SixthRootArithmetic

/-- Every primitive `6`-th root of unity `q` in a field `k` satisfies `q ^ 2 - q + 1 = 0`. -/
theorem sq_sub_add_one_eq_zero_of_isPrimitiveRoot_six (k : Type*) [Field k] {q : k}
    (hq : IsPrimitiveRoot q 6) : q ^ 2 - q + 1 = 0 := by
  have hq6 : q ^ 6 = 1 := hq.pow_eq_one
  have hq3_ne : q ^ 3 ≠ 1 := (hq.pow_eq_one_iff_dvd 3).not.mpr (by decide)
  have hq2_ne : q ^ 2 ≠ 1 := (hq.pow_eq_one_iff_dvd 2).not.mpr (by decide)
  have hprod3 : (q ^ 3 - 1) * (q ^ 3 + 1) = 0 := by
    calc (q ^ 3 - 1) * (q ^ 3 + 1) = q ^ 6 - 1 := by ring
      _ = 0 := by rw [hq6, sub_self]
  have hq3_add : q ^ 3 + 1 = 0 := (mul_eq_zero.mp hprod3).resolve_left (sub_ne_zero.mpr hq3_ne)
  have hq1_add : q + 1 ≠ 0 := fun h ↦ hq2_ne <| by rw [eq_neg_of_add_eq_zero_left h, neg_one_sq]
  have hfac : (q + 1) * (q ^ 2 - q + 1) = 0 := by
    calc (q + 1) * (q ^ 2 - q + 1) = q ^ 3 + 1 := by ring
      _ = 0 := hq3_add
  exact (mul_eq_zero.mp hfac).resolve_left hq1_add

private theorem q_ne_zero_of_rel {k : Type*} [Field k] {q : k} (hq : q ^ 2 - q + 1 = 0) :
    q ≠ 0 := fun h ↦ by simp [h] at hq

private theorem q_inv_eq_of_rel {k : Type*} [Field k] {q : k} (hq : q ^ 2 - q + 1 = 0) :
    q⁻¹ = 1 - q :=
  inv_eq_of_mul_eq_one_right <| by
    calc q * (1 - q) = -(q ^ 2 - q + 1) + 1 := by ring
      _ = 1 := by rw [hq, neg_zero, zero_add]

private theorem one_sub_q_inv_of_rel {k : Type*} [Field k] {q : k} (hq : q ^ 2 - q + 1 = 0) :
    1 - q⁻¹ = q := by rw [q_inv_eq_of_rel hq]; ring

private theorem q_pow_three_of_rel {k : Type*} [Field k] {q : k} (hq : q ^ 2 - q + 1 = 0) :
    q ^ 3 = -1 := by
  calc q ^ 3 = (q + 1) * (q ^ 2 - q + 1) - 1 := by ring
    _ = -1 := by rw [hq, mul_zero, zero_sub]

private theorem q_pow_six_of_rel {k : Type*} [Field k] {q : k} (hq : q ^ 2 - q + 1 = 0) :
    q ^ 6 = 1 := by rw [show q ^ 6 = (q ^ 3) ^ 2 by ring, q_pow_three_of_rel hq, neg_one_sq]

private theorem qInt_q_inv_five_of_rel {k : Type*} [Field k] {q : k} (hq : q ^ 2 - q + 1 = 0) :
    qInt q⁻¹ 5 = -q := by
  have hexp : qInt q⁻¹ 5 = 1 + q⁻¹ + q⁻¹ ^ 2 + q⁻¹ ^ 3 + q⁻¹ ^ 4 := by
    simp only [qInt_succ, qInt_zero, zero_add, pow_zero, pow_one]
  rw [hexp, q_inv_eq_of_rel hq]
  calc 1 + (1 - q) + (1 - q) ^ 2 + (1 - q) ^ 3 + (1 - q) ^ 4
      = (q ^ 2 - q + 1) * (q ^ 2 - 4 * q + 5) - q := by ring
    _ = -q := by rw [hq, zero_mul, zero_sub]

private theorem qInt_q_inv_six_of_rel {k : Type*} [Field k] {q : k} (hq : q ^ 2 - q + 1 = 0) :
    qInt q⁻¹ 6 = 0 := by
  have h5 : q⁻¹ ^ 5 = q := by
    rw [q_inv_eq_of_rel hq]
    calc (1 - q) ^ 5 = (q ^ 2 - q + 1) * (-q ^ 3 + 4 * q ^ 2 - 5 * q + 1) + q := by ring
      _ = q := by rw [hq, zero_mul, zero_add]
  rw [qInt_succ, qInt_q_inv_five_of_rel hq, h5, neg_add_cancel]

private theorem qInt_q_inv_seven_of_rel {k : Type*} [Field k] {q : k} (hq : q ^ 2 - q + 1 = 0) :
    qInt q⁻¹ 7 = 1 := by
  have h6 : q⁻¹ ^ 6 = 1 := by rw [inv_pow, q_pow_six_of_rel hq, inv_one]
  rw [qInt_succ, qInt_q_inv_six_of_rel hq, h6, zero_add]

end SixthRootArithmetic

/-! ### 2. Explicit `n = 7` Action on `{∅, {0}, {5}, {0, 5}}` -/

section SevenAction

private theorem descentSetToComp_eq {n : ℕ} (D : Finset (Fin (n - 1))) (α : List ℕ+)
    (hw : NSym.compWeight α = n) (h : ∀ j : Fin (n - 1), j ∈ D ↔
      ∃ k : Fin α.length, 1 ≤ k.1 ∧ NSym.compWeight (α.take k.1) = j.1 + 1) :
    DualEquivalence.descentSetToComp n D = α := by
  have hsymm : (DualEquivalence.descentSetCompEquiv n).symm ⟨α, hw⟩ = D := by
    ext j
    simp only [DualEquivalence.descentSetCompEquiv_symm_apply, mem_map,
      DualEquivalence.mem_compToDescentSet_iff, Equiv.toEmbedding_apply]
    exact ⟨fun ⟨_, ⟨k, h1, h2, h3⟩, hfl⟩ ↦ (h j).mpr ⟨⟨k, h2⟩, h1, hfl ▸ h3⟩,
      fun hj ↦ let ⟨k, h1, h3⟩ := (h j).mp hj; ⟨⟨j.1, hw ▸ j.2⟩, ⟨k.1, h1, k.2, h3⟩, rfl⟩⟩
  exact (DualEquivalence.descentSetCompEquiv_apply n D).symm.trans
    (congrArg Subtype.val (hsymm ▸ (DualEquivalence.descentSetCompEquiv n).apply_symm_apply _))

private theorem comp_empty_7 :
    DualEquivalence.descentSetToComp 7 (∅ : Finset (Fin 6)) = [(7 : ℕ+)] :=
  descentSetToComp_empty (by decide)

private theorem comp_singleton0_7 :
    DualEquivalence.descentSetToComp 7 ({0} : Finset (Fin 6)) = [(1 : ℕ+), 6] :=
  descentSetToComp_eq {0} [(1 : ℕ+), 6] rfl (by decide)

private theorem comp_singleton5_7 :
    DualEquivalence.descentSetToComp 7 ({5} : Finset (Fin 6)) = [(6 : ℕ+), 1] :=
  descentSetToComp_eq {5} [(6 : ℕ+), 1] rfl (by decide)

private theorem comp_pair05_7 :
    DualEquivalence.descentSetToComp 7 ({0, 5} : Finset (Fin 6)) = [(1 : ℕ+), 5, 1] :=
  descentSetToComp_eq {0, 5} [(1 : ℕ+), 5, 1] rfl (by decide)

private theorem split_05_0 :
    subsetSplitRight 7 ({0, 5} : Finset (Fin 6)) {0} = [(1 : ℕ+), 1] := by
  let L : List (List ℕ+) := [[(1 : ℕ+)], [(5 : ℕ+), 1]]
  have hsplit : compSplit [(1 : ℕ+), 5, 1] [(1 : ℕ+), 6] = L :=
    compSplit_eq_of_witness (L := L) (β := [(1 : ℕ+), 6]) rfl
  rw [subsetSplitRight_of_subset (by decide), compSplitRight_def, comp_pair05_7,
    comp_singleton0_7, hsplit]; rfl

private theorem split_05_5 :
    subsetSplitRight 7 ({0, 5} : Finset (Fin 6)) {5} = [(5 : ℕ+), 1] := by
  let L : List (List ℕ+) := [[(1 : ℕ+), 5], [(1 : ℕ+)]]
  have hsplit : compSplit [(1 : ℕ+), 5, 1] [(6 : ℕ+), 1] = L :=
    compSplit_eq_of_witness (L := L) (β := [(6 : ℕ+), 1]) rfl
  rw [subsetSplitRight_of_subset (by decide), compSplitRight_def, comp_pair05_7,
    comp_singleton5_7, hsplit]; rfl

private theorem coeffB_seven_of_subset {k : Type*} [Field k] {q : k} (hq : q ^ 2 - q + 1 = 0)
    {I K : Finset (Fin 6)} (hIK : I ⊆ K) :
    coeffB k 7 K (dynkinQ k 7 q * basisB k 7 I) =
      (-1 : k) ^ K.card * q ^ I.card *
        ((subsetSplitRight 7 K I).map fun v : ℕ+ ↦ qInt q⁻¹ (v : ℕ)).prod := by
  rw [coeffB_dynkinQ_mul_basisB_field k (n := 7) (by decide) (q_ne_zero_of_rel hq) I K,
    ite_eq_left hIK, show q ^ (7 - 1) = 1 from q_pow_six_of_rel hq, mul_one,
    one_sub_q_inv_of_rel hq]

private theorem coeffB_empty_empty {k : Type*} [Field k] {q : k} (hq : q ^ 2 - q + 1 = 0) :
    coeffB k 7 (∅ : Finset (Fin 6)) (dynkinQ k 7 q * basisB k 7 ∅) = 1 := by
  rw [coeffB_seven_of_subset hq Subset.rfl, subsetSplitRight_self, comp_empty_7]
  simp only [card_empty, pow_zero, mul_one, List.map_singleton, List.prod_singleton,
    PNat.val_ofNat, qInt_q_inv_seven_of_rel hq]

private theorem coeffB_0_empty {k : Type*} [Field k] {q : k} (hq : q ^ 2 - q + 1 = 0) :
    coeffB k 7 ({0} : Finset (Fin 6)) (dynkinQ k 7 q * basisB k 7 ∅) = 0 := by
  have hs : subsetSplitRight 7 ({0} : Finset (Fin 6)) ∅ = [(6 : ℕ+)] := by
    rw [subsetSplitRight_empty_right (n := 7) (by decide)]; simp only [comp_singleton0_7]; rfl
  rw [coeffB_seven_of_subset hq (empty_subset _), hs]
  simp only [List.map_singleton, List.prod_singleton, PNat.val_ofNat, qInt_q_inv_six_of_rel hq,
    mul_zero]

private theorem coeffB_0_0 {k : Type*} [Field k] {q : k} (hq : q ^ 2 - q + 1 = 0) :
    coeffB k 7 ({0} : Finset (Fin 6)) (dynkinQ k 7 q * basisB k 7 {0}) = 0 := by
  rw [coeffB_seven_of_subset hq Subset.rfl, subsetSplitRight_self, comp_singleton0_7]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, PNat.val_ofNat,
    qInt_one_right, qInt_q_inv_six_of_rel hq, mul_one, mul_zero]

private theorem coeffB_5_empty {k : Type*} [Field k] {q : k} (hq : q ^ 2 - q + 1 = 0) :
    coeffB k 7 ({5} : Finset (Fin 6)) (dynkinQ k 7 q * basisB k 7 ∅) = -1 := by
  have hs : subsetSplitRight 7 ({5} : Finset (Fin 6)) ∅ = [(1 : ℕ+)] := by
    rw [subsetSplitRight_empty_right (n := 7) (by decide)]; simp only [comp_singleton5_7]; rfl
  rw [coeffB_seven_of_subset hq (empty_subset _), hs]
  simp only [card_singleton, pow_one, card_empty, pow_zero, mul_one, List.map_singleton,
    List.prod_singleton, PNat.val_ofNat, qInt_one_right]

private theorem coeffB_5_5 {k : Type*} [Field k] {q : k} (hq : q ^ 2 - q + 1 = 0) :
    coeffB k 7 ({5} : Finset (Fin 6)) (dynkinQ k 7 q * basisB k 7 {5}) = 0 := by
  rw [coeffB_seven_of_subset hq Subset.rfl, subsetSplitRight_self, comp_singleton5_7]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, PNat.val_ofNat,
    qInt_q_inv_six_of_rel hq, qInt_one_right, zero_mul, mul_zero]

private theorem coeffB_05_empty {k : Type*} [Field k] {q : k} (hq : q ^ 2 - q + 1 = 0) :
    coeffB k 7 ({0, 5} : Finset (Fin 6)) (dynkinQ k 7 q * basisB k 7 ∅) = 1 := by
  have hs : subsetSplitRight 7 ({0, 5} : Finset (Fin 6)) ∅ = [(1 : ℕ+)] := by
    rw [subsetSplitRight_empty_right (n := 7) (by decide)]; simp only [comp_pair05_7]; rfl
  have hcard : ({0, 5} : Finset (Fin 6)).card = 2 := by decide
  rw [coeffB_seven_of_subset hq (empty_subset _), hs]
  simp only [hcard, neg_one_sq, card_empty, pow_zero, mul_one, List.map_singleton,
    List.prod_singleton, PNat.val_ofNat, qInt_one_right]

private theorem coeffB_05_0 {k : Type*} [Field k] {q : k} (hq : q ^ 2 - q + 1 = 0) :
    coeffB k 7 ({0, 5} : Finset (Fin 6)) (dynkinQ k 7 q * basisB k 7 {0}) = q := by
  have hcard : ({0, 5} : Finset (Fin 6)).card = 2 := by decide
  rw [coeffB_seven_of_subset hq (by decide), split_05_0]
  simp only [hcard, neg_one_sq, card_singleton, pow_one, one_mul, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, PNat.val_ofNat, qInt_one_right, mul_one]

private theorem coeffB_05_5 {k : Type*} [Field k] {q : k} (hq : q ^ 2 - q + 1 = 0) :
    coeffB k 7 ({0, 5} : Finset (Fin 6)) (dynkinQ k 7 q * basisB k 7 {5}) = 1 - q := by
  have hcard : ({0, 5} : Finset (Fin 6)).card = 2 := by decide
  rw [coeffB_seven_of_subset hq (by decide), split_05_5]
  simp only [hcard, neg_one_sq, card_singleton, pow_one, one_mul, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, PNat.val_ofNat, qInt_q_inv_five_of_rel hq, qInt_one_right,
    mul_one]
  calc q * -q = -(q ^ 2 - q + 1) + (1 - q) := by ring
    _ = 1 - q := by rw [hq, neg_zero, zero_add]

private theorem coeffB_05_05 {k : Type*} [Field k] {q : k} (hq : q ^ 2 - q + 1 = 0) :
    coeffB k 7 ({0, 5} : Finset (Fin 6)) (dynkinQ k 7 q * basisB k 7 {0, 5}) = 1 := by
  have hcard : ({0, 5} : Finset (Fin 6)).card = 2 := by decide
  rw [coeffB_seven_of_subset hq Subset.rfl, subsetSplitRight_self, comp_pair05_7]
  simp only [hcard, neg_one_sq, one_mul, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, PNat.val_ofNat, qInt_one_right, qInt_q_inv_five_of_rel hq, mul_one]
  calc q ^ 2 * -q = -(q ^ 3) := by ring
    _ = 1 := by rw [q_pow_three_of_rel hq, neg_neg]

private theorem coeffB_dynkinQ_mul_basisB_of_not_sub {k : Type*} [CommRing k] (n : ℕ) (q : k)
    {I K : Finset (Fin (n - 1))} (hIK : ¬ I ⊆ K) :
    coeffB k n K (dynkinQ k n q * basisB k n I) = 0 := by
  rw [dynkinQ_eq_sum_dynkinPiece, Finset.sum_mul, map_sum]
  exact Finset.sum_eq_zero fun m _ ↦ by
    rw [smul_mul_assoc, map_smul, coeffB_dynkinPiece_mul_basisB_of_not_subset k m.1 I K hIK,
      smul_zero]

private theorem coeffB_dynkinLeftMul_eq_sum_powerset {k : Type*} [CommRing k] {n : ℕ} {q : k}
    (K : Finset (Fin (n - 1))) (x : descentSubalgebra k n) :
    coeffB k n K (dynkinLeftMul k n q x).1 =
      ∑ I ∈ K.powerset,
        coeffB k n I x.1 * coeffB k n K (dynkinQ k n q * basisB k n I) := by
  have hxmem : x.1 ∈ descentSubmodule k n := (mem_descentSubalgebra_iff k n x.1).mp x.2
  have hsum : coeffB k n K (dynkinLeftMul k n q x).1 =
      ∑ I : Finset (Fin (n - 1)),
        coeffB k n I x.1 * coeffB k n K (dynkinQ k n q * basisB k n I) := by
    calc coeffB k n K (dynkinLeftMul k n q x).1
        = coeffB k n K (dynkinQ k n q * x.1) := by rw [dynkinLeftMul_apply]
      _ = coeffB k n K (dynkinQ k n q * ∑ I : Finset (Fin (n - 1)),
            coeffB k n I x.1 • basisB k n I) := by
            conv_lhs => rw [eq_sum_coeffB_smul_basisB k n hxmem]
      _ = ∑ I : Finset (Fin (n - 1)),
            coeffB k n I x.1 * coeffB k n K (dynkinQ k n q * basisB k n I) := by
            rw [Finset.mul_sum, map_sum]
            exact Finset.sum_congr rfl fun I _ ↦ by
              rw [Algebra.mul_smul_comm, map_smul, smul_eq_mul]
  rw [hsum]
  exact (Finset.sum_subset (Finset.subset_univ K.powerset) fun I _ hI ↦ by
    rw [Finset.mem_powerset] at hI
    rw [coeffB_dynkinQ_mul_basisB_of_not_sub n q hI, mul_zero]).symm

private theorem coeffB_sub_one_empty {k : Type*} [Field k] {q : k} (hq : q ^ 2 - q + 1 = 0)
    (x : descentSubalgebra k 7) :
    coeffB k 7 (∅ : Finset (Fin 6)) ((dynkinLeftMul k 7 q - 1) x).1 = 0 := by
  rw [LinearMap.sub_apply, one_apply_eq_self, Subalgebra.coe_sub, map_sub,
    coeffB_dynkinLeftMul_eq_sum_powerset, Finset.powerset_empty, Finset.sum_singleton,
    coeffB_empty_empty hq, mul_one, sub_self]

private theorem coeffB_sub_one_0 {k : Type*} [Field k] {q : k} (hq : q ^ 2 - q + 1 = 0)
    (x : descentSubalgebra k 7) :
    coeffB k 7 ({0} : Finset (Fin 6)) ((dynkinLeftMul k 7 q - 1) x).1 =
      -coeffB k 7 ({0} : Finset (Fin 6)) x.1 := by
  have hp : ({0} : Finset (Fin 6)).powerset = insert ∅ ({{0}} : Finset (Finset (Fin 6))) := by
    decide
  rw [LinearMap.sub_apply, one_apply_eq_self, Subalgebra.coe_sub, map_sub,
    coeffB_dynkinLeftMul_eq_sum_powerset, hp, Finset.sum_insert (by decide), Finset.sum_singleton,
    coeffB_0_empty hq, coeffB_0_0 hq, mul_zero, mul_zero, zero_add, zero_sub]

private theorem coeffB_sub_one_5 {k : Type*} [Field k] {q : k} (hq : q ^ 2 - q + 1 = 0)
    (x : descentSubalgebra k 7) :
    coeffB k 7 ({5} : Finset (Fin 6)) ((dynkinLeftMul k 7 q - 1) x).1 =
      -coeffB k 7 (∅ : Finset (Fin 6)) x.1 - coeffB k 7 ({5} : Finset (Fin 6)) x.1 := by
  have hp : ({5} : Finset (Fin 6)).powerset = insert ∅ ({{5}} : Finset (Finset (Fin 6))) := by
    decide
  rw [LinearMap.sub_apply, one_apply_eq_self, Subalgebra.coe_sub, map_sub,
    coeffB_dynkinLeftMul_eq_sum_powerset, hp, Finset.sum_insert (by decide), Finset.sum_singleton,
    coeffB_5_empty hq, coeffB_5_5 hq, mul_neg_one, mul_zero, add_zero]

private theorem coeffB_sub_one_05 {k : Type*} [Field k] {q : k} (hq : q ^ 2 - q + 1 = 0)
    (x : descentSubalgebra k 7) :
    coeffB k 7 ({0, 5} : Finset (Fin 6)) ((dynkinLeftMul k 7 q - 1) x).1 =
      coeffB k 7 (∅ : Finset (Fin 6)) x.1 + q * coeffB k 7 ({0} : Finset (Fin 6)) x.1 +
        (1 - q) * coeffB k 7 ({5} : Finset (Fin 6)) x.1 := by
  have hp : ({0, 5} : Finset (Fin 6)).powerset =
      insert ∅ (insert {0} (insert {5} ({{0, 5}} : Finset (Finset (Fin 6))))) := by decide
  rw [LinearMap.sub_apply, one_apply_eq_self, Subalgebra.coe_sub, map_sub,
    coeffB_dynkinLeftMul_eq_sum_powerset, hp, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    coeffB_05_empty hq, coeffB_05_0 hq, coeffB_05_5 hq, coeffB_05_05 hq]
  ring

end SevenAction

/-! ### 3. Linear Functional Obstruction, Nontrivial Jordan Block, and Non-Diagonalizability -/

section NonDiagonalizability

private noncomputable def jordanFunctional (k : Type*) [CommRing k] (q : k) :
    descentSubalgebra k 7 →ₗ[k] k where
  toFun x := coeffB k 7 ({0, 5} : Finset (Fin 6)) x.1 +
    q * coeffB k 7 ({0} : Finset (Fin 6)) x.1 + (1 - q) * coeffB k 7 ({5} : Finset (Fin 6)) x.1
  map_add' x y := by simp only [Subalgebra.coe_add, map_add]; ring
  map_smul' c x := by simp only [SetLike.val_smul, map_smul, smul_eq_mul, RingHom.id_apply]; ring

private theorem jordanFunctional_sub_one_apply {k : Type*} [Field k] {q : k}
    (hq : q ^ 2 - q + 1 = 0) (x : descentSubalgebra k 7) :
    jordanFunctional k q ((dynkinLeftMul k 7 q - 1) x) =
      q * coeffB k 7 (∅ : Finset (Fin 6)) x.1 := by
  simp only [jordanFunctional, LinearMap.coe_mk, AddHom.coe_mk, coeffB_sub_one_05 hq,
    coeffB_sub_one_0 hq, coeffB_sub_one_5 hq]
  ring

private theorem jordanFunctional_sub_one_sq_apply {k : Type*} [Field k] {q : k}
    (hq : q ^ 2 - q + 1 = 0) (x : descentSubalgebra k 7) :
    jordanFunctional k q (((dynkinLeftMul k 7 q - 1) ^ 2 : Module.End k _) x) = 0 := by
  rw [sq, mul_apply_eq_comp, jordanFunctional_sub_one_apply hq, coeffB_sub_one_empty hq, mul_zero]

private noncomputable def subalgebraBasisB (k : Type*) [CommRing k] (n : ℕ) :
    Module.Basis (Finset (Fin (n - 1))) k (descentSubalgebra k n) :=
  (descentBasisB k n).map
    { toFun := fun x ↦ ⟨x.1, (mem_descentSubalgebra_iff k n x.1).mpr x.2⟩
      invFun := fun x ↦ ⟨x.1, (mem_descentSubalgebra_iff k n x.1).mp x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private theorem jordanFunctional_sub_one_basis_empty {k : Type*} [Field k] {q : k}
    (hq : q ^ 2 - q + 1 = 0) :
    jordanFunctional k q ((dynkinLeftMul k 7 q - 1) (subalgebraBasisB k 7 ∅)) = q := by
  have hcoe : (subalgebraBasisB k 7 ∅ : MonoidAlgebra k (Equiv.Perm (Fin 7))) = basisB k 7 ∅ :=
    descentBasisB_apply k 7 ∅
  rw [jordanFunctional_sub_one_apply hq, hcoe, coeffB_basisB, ite_eq_left rfl, mul_one]

/-- Whenever `q ^ 2 - q + 1 = 0` in a field `k`, the range of `(dynkinLeftMul k 7 q - 1) ^ 2` is
strictly contained in the range of `dynkinLeftMul k 7 q - 1`. -/
theorem range_sq_lt_range_dynkinLeftMul_seven_sub_one (k : Type*) [Field k] {q : k}
    (hq : q ^ 2 - q + 1 = 0) :
    LinearMap.range ((dynkinLeftMul k 7 q - 1) ^ 2) <
      LinearMap.range (dynkinLeftMul k 7 q - 1) := by
  let A := dynkinLeftMul k 7 q - 1
  have hle : LinearMap.range (A ^ 2) ≤ LinearMap.range A := by
    rintro y ⟨x, rfl⟩; exact ⟨A x, by rw [sq, mul_apply_eq_comp]⟩
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hmem : A (subalgebraBasisB k 7 ∅) ∈ LinearMap.range (A ^ 2) := by
    rw [heq]; exact ⟨subalgebraBasisB k 7 ∅, rfl⟩
  rcases hmem with ⟨y, hy⟩
  have h0 : jordanFunctional k q (A (subalgebraBasisB k 7 ∅)) = 0 := by
    rw [← hy]; exact jordanFunctional_sub_one_sq_apply hq y
  rw [jordanFunctional_sub_one_basis_empty hq] at h0
  exact q_ne_zero_of_rel hq h0

/-- Whenever `q ^ 2 - q + 1 = 0` in a field `k`, the `1`-eigenspace of `dynkinLeftMul k 7 q` is
strictly contained in its generalized `1`-eigenspace of order `2`, exhibiting a nontrivial Jordan
block for eigenvalue `1`. -/
theorem dynkinLeftMul_seven_eigenspace_one_lt_genEigenspace (k : Type*) [Field k] {q : k}
    (hq : q ^ 2 - q + 1 = 0) :
    (dynkinLeftMul k 7 q).eigenspace 1 < (dynkinLeftMul k 7 q).genEigenspace 1 2 := by
  let T := dynkinLeftMul k 7 q
  let A := T - 1
  have : Module.Finite k (descentSubalgebra k 7) := Module.Finite.of_basis (subalgebraBasisB k 7)
  have h1 : T.eigenspace 1 = LinearMap.ker A := by rw [Module.End.eigenspace_def, one_smul]
  have h2 : T.genEigenspace 1 2 = LinearMap.ker (A ^ 2) := by
    rw [← Nat.cast_two, Module.End.genEigenspace_nat, one_smul]
  rw [h1, h2]
  have hle : LinearMap.ker A ≤ LinearMap.ker (A ^ 2) := fun x hx ↦ by
    rw [LinearMap.mem_ker] at hx ⊢; rw [sq, mul_apply_eq_comp, hx, map_zero]
  have hlt_range :
      Module.finrank k (LinearMap.range (A ^ 2)) < Module.finrank k (LinearMap.range A) :=
    Submodule.finrank_lt_finrank_of_lt (range_sq_lt_range_dynkinLeftMul_seven_sub_one k hq)
  have hrn1 := LinearMap.finrank_range_add_finrank_ker A
  have hrn2 := LinearMap.finrank_range_add_finrank_ker (A ^ 2)
  have hlt_ker : Module.finrank k (LinearMap.ker A) < Module.finrank k (LinearMap.ker (A ^ 2)) :=
    by omega
  exact lt_of_le_of_ne hle fun heq ↦ by rw [heq] at hlt_ker; exact lt_irrefl _ hlt_ker

/-- Whenever `q ^ 2 - q + 1 = 0` in a field `k`, there exists a vector `v ∈ \Sigma_7` forming a
nontrivial Jordan chain of length `2` for `dynkinLeftMul k 7 q` at eigenvalue `1`. -/
theorem exists_nontrivial_jordan_chain_dynkinLeftMul_seven (k : Type*) [Field k] {q : k}
    (hq : q ^ 2 - q + 1 = 0) :
    ∃ v : descentSubalgebra k 7,
      (dynkinLeftMul k 7 q - 1) v ≠ 0 ∧
        ((dynkinLeftMul k 7 q - 1) ^ 2 : Module.End k _) v = 0 := by
  have hlt := dynkinLeftMul_seven_eigenspace_one_lt_genEigenspace k hq
  rw [Module.End.eigenspace_def, ← Nat.cast_two, Module.End.genEigenspace_nat, one_smul] at hlt
  have hnot : ¬ LinearMap.ker ((dynkinLeftMul k 7 q - 1) ^ 2) ≤
      LinearMap.ker (dynkinLeftMul k 7 q - 1) := not_le_of_gt hlt
  rw [IsConcreteLE.not_le_iff_exists] at hnot
  rcases hnot with ⟨v, hv2, hv1⟩
  simp only [LinearMap.mem_ker] at hv2 hv1
  exact ⟨v, hv1, hv2⟩

/-- Whenever `q ^ 2 - q + 1 = 0` in a field `k`, `dynkinLeftMul k 7 q` is not semisimple. -/
theorem not_isSemisimple_dynkinLeftMul_seven (k : Type*) [Field k] {q : k}
    (hq : q ^ 2 - q + 1 = 0) : ¬ (dynkinLeftMul k 7 q).IsSemisimple := by
  intro hss
  obtain ⟨v, hv1, hv2⟩ := exists_nontrivial_jordan_chain_dynkinLeftMul_seven k hq
  let T := dynkinLeftMul k 7 q
  let A := T - 1
  have hssA : A.IsSemisimple := by
    rw [show A = T - algebraMap k (Module.End k (descentSubalgebra k 7)) 1 by rw [map_one]]
    exact Module.End.isSemisimple_sub_algebraMap_iff.mpr hss
  let p : Submodule k (descentSubalgebra k 7) := LinearMap.ker (A ^ 2)
  have hp : ∀ x ∈ p, A x ∈ p := fun x hx ↦ by
    simp only [p, LinearMap.mem_ker] at hx ⊢
    calc (A ^ 2) (A x) = A (A (A x)) := by rw [sq, mul_apply_eq_comp]
      _ = A ((A ^ 2) x) := by rw [sq, mul_apply_eq_comp]
      _ = 0 := by rw [hx, map_zero]
  have hnil : IsNilpotent (A.restrict hp) := by
    refine ⟨2, LinearMap.ext fun ⟨x, hx⟩ ↦ Subtype.ext ?_⟩
    rw [LinearMap.zero_apply, ZeroMemClass.coe_zero, Module.End.pow_restrict,
      LinearMap.restrict_apply]
    exact LinearMap.mem_ker.mp hx
  have hres_zero : A.restrict hp = 0 := Module.End.eq_zero_of_isNilpotent_isSemisimple hnil
    (hssA.restrict ((A.mem_invtSubmodule_iff_forall_mem_of_mem).mpr hp))
  exact hv1 (congrArg Subtype.val (LinearMap.congr_fun hres_zero ⟨v, LinearMap.mem_ker.mpr hv2⟩))

/-- Whenever `q ^ 2 - q + 1 = 0` in a field `k`, the eigenspaces of `dynkinLeftMul k 7 q` do not
span `descentSubalgebra k 7`. -/
theorem not_iSup_eigenspace_eq_top_dynkinLeftMul_seven (k : Type*) [Field k] {q : k}
    (hq : q ^ 2 - q + 1 = 0) :
    (⨆ μ : k, (dynkinLeftMul k 7 q).eigenspace μ) ≠ ⊤ := by
  let T := dynkinLeftMul k 7 q
  let A := T - 1
  have hsub : ⨆ μ : k, T.eigenspace μ ≤ (LinearMap.range (A ^ 2)).comap A := by
    refine iSup_le fun μ x hx ↦ ?_
    rw [Module.End.mem_eigenspace_iff] at hx
    have hAx : A x = (μ - 1) • x := by
      rw [LinearMap.sub_apply, one_apply_eq_self, hx, sub_smul, one_smul]
    have hA2x : (A ^ 2) x = (μ - 1) • ((μ - 1) • x) := by
      rw [sq, mul_apply_eq_comp, hAx, map_smul, hAx]
    rw [Submodule.mem_comap]
    by_cases hμ : μ = 1
    · subst hμ; rw [hAx, sub_self, zero_smul]; exact (LinearMap.range (A ^ 2)).zero_mem
    · refine ⟨(μ - 1)⁻¹ • x, ?_⟩
      rw [map_smul, hA2x, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hμ), one_smul, hAx]
  intro htop
  rw [htop, top_le_iff] at hsub
  have hmem : A (subalgebraBasisB k 7 ∅) ∈ LinearMap.range (A ^ 2) :=
    Submodule.mem_comap.mp (by rw [hsub]; trivial)
  rcases hmem with ⟨y, hy⟩
  have h0 : jordanFunctional k q (A (subalgebraBasisB k 7 ∅)) = 0 := by
    rw [← hy]; exact jordanFunctional_sub_one_sq_apply hq y
  rw [jordanFunctional_sub_one_basis_empty hq] at h0
  exact q_ne_zero_of_rel hq h0

/-- Whenever `q ^ 2 - q + 1 = 0` in a field `k`, the matrix of `dynkinLeftMul k 7 q` is not
diagonal in any finite basis of `descentSubalgebra k 7`. -/
theorem not_isDiag_toMatrix_dynkinLeftMul_seven (k : Type*) [Field k] {q : k}
    (hq : q ^ 2 - q + 1 = 0) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι k (descentSubalgebra k 7)) :
    ¬ (LinearMap.toMatrix b b (dynkinLeftMul k 7 q)).IsDiag := by
  intro hdiag
  let T := dynkinLeftMul k 7 q
  let M := LinearMap.toMatrix b b T
  change M.IsDiag at hdiag
  have heig : ∀ i : ι, b i ∈ T.eigenspace (M i i) := fun i ↦ by
    rw [Module.End.mem_eigenspace_iff]
    calc T (b i) = Matrix.toLin b b M (b i) := by rw [Matrix.toLin_toMatrix]
      _ = ∑ j : ι, M j i • b j := Matrix.toLin_self b b M i
      _ = M i i • b i := Finset.sum_eq_single i (fun j _ hji ↦ by rw [hdiag hji, zero_smul])
            (fun h ↦ absurd (Finset.mem_univ i) h)
  have htop : (⨆ μ : k, T.eigenspace μ) = ⊤ := by
    rw [eq_top_iff, ← b.span_eq, Submodule.span_le]
    rintro - ⟨i, rfl⟩
    exact Submodule.mem_iSup_of_mem (M i i) (heig i)
  exact not_iSup_eigenspace_eq_top_dynkinLeftMul_seven k hq htop

/-- Whenever `q ^ 2 - q + 1 = 0` in a field `k`, there is no basis of `descentSubalgebra k 7`
indexed by `Finset (Fin 6)` in which `dynkinLeftMul k 7 q` has a diagonal matrix. -/
theorem not_exists_isDiag_toMatrix_dynkinLeftMul_seven (k : Type*) [Field k] {q : k}
    (hq : q ^ 2 - q + 1 = 0) :
    ¬ ∃ b : Module.Basis (Finset (Fin 6)) k (descentSubalgebra k 7),
      (LinearMap.toMatrix b b (dynkinLeftMul k 7 q)).IsDiag :=
  fun ⟨b, hb⟩ ↦ not_isDiag_toMatrix_dynkinLeftMul_seven k hq b hb

end NonDiagonalizability

/-! ### 4. Primitive `6`-th Roots of Unity and Complex Specialization (`q = e^{\pi i / 3}`) -/

section Remark1Corollaries

/-- If `q` is a primitive `6`-th root of unity in a field `k`, then `eigenspace 1 <
genEigenspace 1 2` for `dynkinLeftMul k 7 q`. -/
theorem dynkinLeftMul_seven_eigenspace_one_lt_genEigenspace_of_isPrimitiveRoot
    (k : Type*) [Field k] {q : k} (hq : IsPrimitiveRoot q 6) :
    (dynkinLeftMul k 7 q).eigenspace 1 < (dynkinLeftMul k 7 q).genEigenspace 1 2 :=
  dynkinLeftMul_seven_eigenspace_one_lt_genEigenspace k
    (sq_sub_add_one_eq_zero_of_isPrimitiveRoot_six k hq)

/-- If `q` is a primitive `6`-th root of unity in a field `k`, then `dynkinLeftMul k 7 q` has a
nontrivial Jordan chain of length `2` for eigenvalue `1`. -/
theorem exists_nontrivial_jordan_chain_dynkinLeftMul_seven_of_isPrimitiveRoot
    (k : Type*) [Field k] {q : k} (hq : IsPrimitiveRoot q 6) :
    ∃ v : descentSubalgebra k 7,
      (dynkinLeftMul k 7 q - 1) v ≠ 0 ∧
        ((dynkinLeftMul k 7 q - 1) ^ 2 : Module.End k _) v = 0 :=
  exists_nontrivial_jordan_chain_dynkinLeftMul_seven k
    (sq_sub_add_one_eq_zero_of_isPrimitiveRoot_six k hq)

/-- If `q` is a primitive `6`-th root of unity in a field `k`, `dynkinLeftMul k 7 q` is not
semisimple. -/
theorem not_isSemisimple_dynkinLeftMul_seven_of_isPrimitiveRoot
    (k : Type*) [Field k] {q : k} (hq : IsPrimitiveRoot q 6) :
    ¬ (dynkinLeftMul k 7 q).IsSemisimple :=
  not_isSemisimple_dynkinLeftMul_seven k (sq_sub_add_one_eq_zero_of_isPrimitiveRoot_six k hq)

/-- If `q` is a primitive `6`-th root of unity in a field `k`, the eigenspaces of
`dynkinLeftMul k 7 q` do not span `\Sigma_7`. -/
theorem not_iSup_eigenspace_eq_top_dynkinLeftMul_seven_of_isPrimitiveRoot
    (k : Type*) [Field k] {q : k} (hq : IsPrimitiveRoot q 6) :
    (⨆ μ : k, (dynkinLeftMul k 7 q).eigenspace μ) ≠ ⊤ :=
  not_iSup_eigenspace_eq_top_dynkinLeftMul_seven k
    (sq_sub_add_one_eq_zero_of_isPrimitiveRoot_six k hq)

/-- If `q` is a primitive `6`-th root of unity in a field `k`, `dynkinLeftMul k 7 q` is not
diagonalizable in any basis of `\Sigma_7` indexed by `Finset (Fin 6)`. -/
theorem not_exists_isDiag_toMatrix_dynkinLeftMul_seven_of_isPrimitiveRoot
    (k : Type*) [Field k] {q : k} (hq : IsPrimitiveRoot q 6) :
    ¬ ∃ b : Module.Basis (Finset (Fin 6)) k (descentSubalgebra k 7),
      (LinearMap.toMatrix b b (dynkinLeftMul k 7 q)).IsDiag :=
  not_exists_isDiag_toMatrix_dynkinLeftMul_seven k
    (sq_sub_add_one_eq_zero_of_isPrimitiveRoot_six k hq)

/-- `e^{\pi i / 3}` is a primitive `6`-th root of unity in `\mathbb{C}`. -/
theorem isPrimitiveRoot_exp_pi_I_div_three :
    IsPrimitiveRoot (Complex.exp (↑Real.pi * Complex.I / 3)) 6 := by
  have hexp :
      (2 : ℂ) * (Real.pi : ℂ) * Complex.I / ((6 : ℕ) : ℂ) = (Real.pi : ℂ) * Complex.I / 3 := by
    push_cast; ring
  simpa only [hexp] using Complex.isPrimitiveRoot_exp 6 (by decide)

/-- `e^{\pi i / 3}` satisfies `q^2 - q + 1 = 0`. -/
theorem exp_pi_I_div_three_sq_sub_add_one :
    (Complex.exp (↑Real.pi * Complex.I / 3)) ^ 2 - Complex.exp (↑Real.pi * Complex.I / 3) + 1 =
      0 :=
  sq_sub_add_one_eq_zero_of_isPrimitiveRoot_six ℂ isPrimitiveRoot_exp_pi_I_div_three

/-- **Remark 1** (`arXiv:2504.09709v2`, `20241107GrinbergVassilieva.tex:726–735`): for `n = 7`
and `q = e^{\pi i / 3} \in \mathbb{C}`, left multiplication by `\mathbf{V}_7^{(q)}` on `\Sigma_7`
has a nontrivial Jordan block for eigenvalue `1` (`eigenspace 1 < genEigenspace 1 2` and an
explicit Jordan chain of length `2`), is not semisimple, does not have spanning eigenspaces, and
is not diagonalizable in any basis. -/
theorem remark1_nontrivial_jordan_block_and_not_diagonalizable :
    (dynkinLeftMul ℂ 7 (Complex.exp (↑Real.pi * Complex.I / 3))).eigenspace 1 <
        (dynkinLeftMul ℂ 7 (Complex.exp (↑Real.pi * Complex.I / 3))).genEigenspace 1 2 ∧
      (∃ v : descentSubalgebra ℂ 7,
        (dynkinLeftMul ℂ 7 (Complex.exp (↑Real.pi * Complex.I / 3)) - 1) v ≠ 0 ∧
          ((dynkinLeftMul ℂ 7 (Complex.exp (↑Real.pi * Complex.I / 3)) - 1) ^ 2 :
            Module.End ℂ _) v = 0) ∧
      ¬ (dynkinLeftMul ℂ 7 (Complex.exp (↑Real.pi * Complex.I / 3))).IsSemisimple ∧
      (⨆ μ : ℂ, (dynkinLeftMul ℂ 7 (Complex.exp (↑Real.pi * Complex.I / 3))).eigenspace μ) ≠
        ⊤ ∧
      ¬ ∃ b : Module.Basis (Finset (Fin 6)) ℂ (descentSubalgebra ℂ 7),
        (LinearMap.toMatrix b b
          (dynkinLeftMul ℂ 7 (Complex.exp (↑Real.pi * Complex.I / 3)))).IsDiag :=
  ⟨dynkinLeftMul_seven_eigenspace_one_lt_genEigenspace ℂ exp_pi_I_div_three_sq_sub_add_one,
    exists_nontrivial_jordan_chain_dynkinLeftMul_seven ℂ exp_pi_I_div_three_sq_sub_add_one,
    not_isSemisimple_dynkinLeftMul_seven ℂ exp_pi_I_div_three_sq_sub_add_one,
    not_iSup_eigenspace_eq_top_dynkinLeftMul_seven ℂ exp_pi_I_div_three_sq_sub_add_one,
    not_exists_isDiag_toMatrix_dynkinLeftMul_seven ℂ exp_pi_I_div_three_sq_sub_add_one⟩

end Remark1Corollaries

end Papers.arxiv_2504_09709
