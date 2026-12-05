module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Cleve, Zhiqian Ding, Luke
   Schaeffer, "Improved Clifford operations in constant commutative depth", arXiv:2510.04921,
   https://arxiv.org/abs/2510.04921. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2510_04921.PrefixSum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum

/-!
# Depth-15 Commutative-Depth Circuit for `P_m ⊕ P_m`

This module formalizes Section 3.2 (Eq. `fig:simpler-P-P`) of `arXiv:2510.04921`: for every odd
`m`, the block-diagonal prefix sum `P_m ⊕ P_m` is realized in commutative depth 15 over
`cliffordGateSet` with size `Θ(m log m)`.

## Main definitions

* `Papers.arxiv_2510_04921.hadamardLeftLayer`, `hadamardRightLayer`:
  half-register Hadamard layers `H^{⊗ m} ⊗ I` and `I ⊗ H^{⊗ m}`.
* `Papers.arxiv_2510_04921.prefixSumDoubleLayers`, `prefixSumDoubleCircuit`:
  the 15 commuting layers implementing `P_m ⊕ P_m`.

## Main results

* `Papers.arxiv_2510_04921.depth_prefixSumDoubleCircuit`,
  `Papers.arxiv_2510_04921.matrix_prefixSumDoubleCircuit`:
  exact depth 15 and unitary correctness `P_m ⊕ P_m`.
* `Papers.arxiv_2510_04921.size_prefixSumDoubleCircuit_le`,
  `Papers.arxiv_2510_04921.size_prefixSumDoubleCircuit_ge`:
  `O(m log m)` and `Ω(m log m)` size bounds.
-/

public section

namespace Papers.arxiv_2510_04921

open Matrix Finset Cslib.Quantum Cslib.BitString

/-! ### Section 3.2: Depth-15 circuit for `P_m ⊕ P_m` (`fig:simpler-P-P`) -/

/-- Hadamard layer on the first `m` qubits of a `2m`-qubit register (`H^{⊗ m} ⊗ I`). -/
noncomputable def hadamardLeftLayer (m : ℕ) : Circuit (m + m) :=
  Circuit.embed (Fin.castAddEmb m) (hadamardAllLayer m)

/-- Hadamard layer on the second `m` qubits of a `2m`-qubit register (`I ⊗ H^{⊗ m}`). -/
noncomputable def hadamardRightLayer (m : ℕ) : Circuit (m + m) :=
  Circuit.embed (Fin.natAddEmb m) (hadamardAllLayer m)

theorem isCommutingLayer_hadamardLeftLayer (m : ℕ) :
    IsCommutingLayer cliffordGateSet (hadamardLeftLayer m) :=
  (isCommutingLayer_hadamardAllLayer m).embed (Fin.castAddEmb m)

theorem isCommutingLayer_hadamardRightLayer (m : ℕ) :
    IsCommutingLayer cliffordGateSet (hadamardRightLayer m) :=
  (isCommutingLayer_hadamardAllLayer m).embed (Fin.natAddEmb m)

theorem length_hadamardLeftLayer (m : ℕ) : (hadamardLeftLayer m).length = m := by
  simp [hadamardLeftLayer, Circuit.length_embed, length_hadamardAllLayer]

theorem length_hadamardRightLayer (m : ℕ) : (hadamardRightLayer m).length = m := by
  simp [hadamardRightLayer, Circuit.length_embed, length_hadamardAllLayer]

private theorem castAddEmb_disjoint_natAddEmb (m : ℕ) :
    ∀ i₁ i₂ : Fin m, Fin.castAddEmb m i₁ ≠ Fin.natAddEmb m i₂ := by
  intro i₁ i₂ h
  have := congrArg Fin.val h
  simp only [Fin.castAddEmb_apply, Fin.natAddEmb_apply, Fin.val_castAdd, Fin.val_natAdd] at this
  omega

private theorem hadamardLeft_conj_blockDiag {m : ℕ} (A B : GL (Fin m) (ZMod 2)) :
    (hadamardLeftLayer m).matrix * linearPermUnitary (blockDiagGL A B) *
      (hadamardLeftLayer m).matrix =
    linearPermUnitary (blockDiagGL (transposeGL A)⁻¹ B) := by
  simp only [hadamardLeftLayer, Circuit.matrix_embed, hadamardAllLayer_matrix]
  rw [← place_left_mul_place_right_linearPerm, ← place_left_mul_place_right_linearPerm]
  have hcomm : Commute (place (Fin.castAddEmb m) (hadamardAllUnitary m))
      (place (Fin.natAddEmb m) (linearPermUnitary B)) :=
    place_commute_of_disjoint _ _ (castAddEmb_disjoint_natAddEmb m) _ _
  calc place (Fin.castAddEmb m) (hadamardAllUnitary m) *
        (place (Fin.castAddEmb m) (linearPermUnitary A) *
          place (Fin.natAddEmb m) (linearPermUnitary B)) *
        place (Fin.castAddEmb m) (hadamardAllUnitary m)
      = place (Fin.castAddEmb m) (hadamardAllUnitary m) *
          place (Fin.castAddEmb m) (linearPermUnitary A) *
          (place (Fin.natAddEmb m) (linearPermUnitary B) *
            place (Fin.castAddEmb m) (hadamardAllUnitary m)) := by simp only [mul_assoc]
    _ = place (Fin.castAddEmb m) (hadamardAllUnitary m) *
          place (Fin.castAddEmb m) (linearPermUnitary A) *
          (place (Fin.castAddEmb m) (hadamardAllUnitary m) *
            place (Fin.natAddEmb m) (linearPermUnitary B)) := by rw [← hcomm.eq]
    _ = place (Fin.castAddEmb m)
          (hadamardAllUnitary m * linearPermUnitary A * hadamardAllUnitary m) *
          place (Fin.natAddEmb m) (linearPermUnitary B) := by
        simp only [map_mul, mul_assoc]
    _ = place (Fin.castAddEmb m) (linearPermUnitary (transposeGL A)⁻¹) *
          place (Fin.natAddEmb m) (linearPermUnitary B) := by
        rw [hadamardAll_conj_linearPermUnitary]

private theorem hadamardRight_conj_blockDiag {m : ℕ} (A B : GL (Fin m) (ZMod 2)) :
    (hadamardRightLayer m).matrix * linearPermUnitary (blockDiagGL A B) *
      (hadamardRightLayer m).matrix =
    linearPermUnitary (blockDiagGL A (transposeGL B)⁻¹) := by
  simp only [hadamardRightLayer, Circuit.matrix_embed, hadamardAllLayer_matrix]
  rw [← place_left_mul_place_right_linearPerm, ← place_left_mul_place_right_linearPerm]
  have hcomm : Commute (place (Fin.castAddEmb m) (linearPermUnitary A))
      (place (Fin.natAddEmb m) (hadamardAllUnitary m)) :=
    place_commute_of_disjoint _ _ (castAddEmb_disjoint_natAddEmb m) _ _
  calc place (Fin.natAddEmb m) (hadamardAllUnitary m) *
        (place (Fin.castAddEmb m) (linearPermUnitary A) *
          place (Fin.natAddEmb m) (linearPermUnitary B)) *
        place (Fin.natAddEmb m) (hadamardAllUnitary m)
      = (place (Fin.natAddEmb m) (hadamardAllUnitary m) *
          place (Fin.castAddEmb m) (linearPermUnitary A)) *
          place (Fin.natAddEmb m) (linearPermUnitary B) *
          place (Fin.natAddEmb m) (hadamardAllUnitary m) := by simp only [mul_assoc]
    _ = (place (Fin.castAddEmb m) (linearPermUnitary A) *
          place (Fin.natAddEmb m) (hadamardAllUnitary m)) *
          place (Fin.natAddEmb m) (linearPermUnitary B) *
          place (Fin.natAddEmb m) (hadamardAllUnitary m) := by rw [← hcomm.eq]
    _ = place (Fin.castAddEmb m) (linearPermUnitary A) *
          place (Fin.natAddEmb m)
            (hadamardAllUnitary m * linearPermUnitary B * hadamardAllUnitary m) := by
        simp only [map_mul, mul_assoc]
    _ = place (Fin.castAddEmb m) (linearPermUnitary A) *
          place (Fin.natAddEmb m) (linearPermUnitary (transposeGL B)⁻¹) := by
        rw [hadamardAll_conj_linearPermUnitary]

private theorem hadamardLeft_mul_self (m : ℕ) :
    (hadamardLeftLayer m).matrix * (hadamardLeftLayer m).matrix = 1 := by
  simp only [hadamardLeftLayer, Circuit.matrix_embed, hadamardAllLayer_matrix, ← map_mul,
    hadamardAllUnitary_mul_self, map_one]

private theorem hadamardRight_mul_self (m : ℕ) :
    (hadamardRightLayer m).matrix * (hadamardRightLayer m).matrix = 1 := by
  simp only [hadamardRightLayer, Circuit.matrix_embed, hadamardAllLayer_matrix, ← map_mul,
    hadamardAllUnitary_mul_self, map_one]

private theorem hadamardLeft_comm_blockDiag_rev (m : ℕ) (B₁ B₂ : GL (Fin m) (ZMod 2))
    (hB₁ : B₁ = 1 ∨ B₁ = revGL m) :
    (hadamardLeftLayer m).matrix * linearPermUnitary (blockDiagGL B₁ B₂) =
      linearPermUnitary (blockDiagGL B₁ B₂) * (hadamardLeftLayer m).matrix := by
  have ht : (transposeGL B₁)⁻¹ = B₁ := by
    rcases hB₁ with rfl | rfl
    · apply Units.ext; rw [transposeGL_inv]; simp
    · apply Units.ext; rw [transposeGL_inv, revGL_inv_val, revGL_val, revMatrix_transpose]
  have h := hadamardLeft_conj_blockDiag B₁ B₂
  rw [ht] at h
  calc (hadamardLeftLayer m).matrix * linearPermUnitary (blockDiagGL B₁ B₂)
      = ((hadamardLeftLayer m).matrix * linearPermUnitary (blockDiagGL B₁ B₂) *
          (hadamardLeftLayer m).matrix) * (hadamardLeftLayer m).matrix := by
        rw [mul_assoc, hadamardLeft_mul_self, mul_one]
    _ = linearPermUnitary (blockDiagGL B₁ B₂) * (hadamardLeftLayer m).matrix := by rw [h]

private theorem hadamardRight_comm_blockDiag_rev (m : ℕ) (B₁ B₂ : GL (Fin m) (ZMod 2))
    (hB₂ : B₂ = 1 ∨ B₂ = revGL m) :
    (hadamardRightLayer m).matrix * linearPermUnitary (blockDiagGL B₁ B₂) =
      linearPermUnitary (blockDiagGL B₁ B₂) * (hadamardRightLayer m).matrix := by
  have ht : (transposeGL B₂)⁻¹ = B₂ := by
    rcases hB₂ with rfl | rfl
    · apply Units.ext; rw [transposeGL_inv]; simp
    · apply Units.ext; rw [transposeGL_inv, revGL_inv_val, revGL_val, revMatrix_transpose]
  have h := hadamardRight_conj_blockDiag B₁ B₂
  rw [ht] at h
  calc (hadamardRightLayer m).matrix * linearPermUnitary (blockDiagGL B₁ B₂)
      = ((hadamardRightLayer m).matrix * linearPermUnitary (blockDiagGL B₁ B₂) *
          (hadamardRightLayer m).matrix) * (hadamardRightLayer m).matrix := by
        rw [mul_assoc, hadamardRight_mul_self, mul_one]
    _ = linearPermUnitary (blockDiagGL B₁ B₂) * (hadamardRightLayer m).matrix := by rw [h]

private theorem blockDiag_mul_lowerAdd {m : ℕ} (D₁ D₂ : GL (Fin m) (ZMod 2))
    (M : Matrix (Fin m) (Fin m) (ZMod 2)) :
    blockDiagGL D₁ D₂ * lowerAddGL M * blockDiagGL D₁⁻¹ D₂⁻¹ =
      lowerAddGL (D₂.val * M * D₁.inv) := by
  apply Units.ext
  have h1 : (D₁⁻¹ : GL (Fin m) (ZMod 2)).val = D₁.inv := rfl
  have h2 : (D₂⁻¹ : GL (Fin m) (ZMod 2)).val = D₂.inv := rfl
  simp only [Units.val_mul, blockDiagGL_val, lowerAddGL_val, h1, h2,
    fromBlocksFin_mul, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one,
    add_zero, zero_add, D₁.val_inv, D₂.val_inv]

private theorem blockDiag_mul_upperAdd {m : ℕ} (D₁ D₂ : GL (Fin m) (ZMod 2))
    (M : Matrix (Fin m) (Fin m) (ZMod 2)) :
    blockDiagGL D₁ D₂ * upperAddGL M * blockDiagGL D₁⁻¹ D₂⁻¹ =
      upperAddGL (D₁.val * M * D₂.inv) := by
  apply Units.ext
  have h1 : (D₁⁻¹ : GL (Fin m) (ZMod 2)).val = D₁.inv := rfl
  have h2 : (D₂⁻¹ : GL (Fin m) (ZMod 2)).val = D₂.inv := rfl
  simp only [Units.val_mul, blockDiagGL_val, upperAddGL_val, h1, h2,
    fromBlocksFin_mul, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one,
    add_zero, zero_add, D₁.val_inv, D₂.val_inv]

private theorem swap_conj_hadamardLeft (m : ℕ) :
    linearPermUnitary (swapBlocksGL m) * (hadamardLeftLayer m).matrix *
      linearPermUnitary (swapBlocksGL m) = (hadamardRightLayer m).matrix := by
  have hswap_entry : ∀ x : Fin (m + m) → Bool,
      (applyBinMat (swapBlocksGL m).val x ∘ Fin.castAddEmb m = x ∘ Fin.natAddEmb m) ∧
      (applyBinMat (swapBlocksGL m).val x ∘ Fin.natAddEmb m = x ∘ Fin.castAddEmb m) := by
    intro x
    constructor
    · funext i; apply boolToZMod2.injective
      simp only [Function.comp_apply, applyBinMat_apply, swapBlocksGL_val, mulVec, dotProduct,
        fromBlocksFin_apply, vecToZMod2_apply, Fin.castAddEmb_apply, Fin.natAddEmb_apply]
      have hs : finSumFinEquiv.symm (Fin.castAdd m i) = Sum.inl i := by
        rw [← finSumFinEquiv_apply_left, Equiv.symm_apply_apply]
      rw [hs, ← finSumFinEquiv.sum_comp]
      simp [Fintype.sum_sum_type, Matrix.one_apply]
    · funext i; apply boolToZMod2.injective
      simp only [Function.comp_apply, applyBinMat_apply, swapBlocksGL_val, mulVec, dotProduct,
        fromBlocksFin_apply, vecToZMod2_apply, Fin.castAddEmb_apply, Fin.natAddEmb_apply]
      have hs : finSumFinEquiv.symm (Fin.natAdd m i) = Sum.inr i := by
        rw [← finSumFinEquiv_apply_right, Equiv.symm_apply_apply]
      rw [hs, ← finSumFinEquiv.sum_comp]
      simp [Fintype.sum_sum_type, Matrix.one_apply]
  apply Subtype.ext
  ext y x
  simp only [Submonoid.coe_mul, Matrix.mul_apply, linearPermUnitary_apply,
    hadamardLeftLayer, hadamardRightLayer, Circuit.matrix_embed, hadamardAllLayer_matrix,
    place_apply]
  let sx := applyBinMat (swapBlocksGL m).val x
  let sy := applyBinMat (swapBlocksGL m).val y
  have hsy_inv : applyBinMat (swapBlocksGL m).val sy = y := by
    rw [← applyBinMat_mul]; change applyBinMat (swapBlocksGL m * swapBlocksGL m).val y = y
    rw [swapBlocksGL_mul_self]; exact applyBinMat_one y
  have hinner : ∀ u : Fin (m + m) → Bool,
      (∑ z : Fin (m + m) → Bool,
        (if y = applyBinMat (swapBlocksGL m).val z then (1 : ℂ) else 0) *
        (if ∀ j, (¬∃ i : Fin m, Fin.castAddEmb m i = j) → z j = u j then
          (hadamardAllUnitary m : Matrix _ _ ℂ) (z ∘ Fin.castAddEmb m) (u ∘ Fin.castAddEmb m)
        else 0)) =
      if ∀ j, (¬∃ i : Fin m, Fin.castAddEmb m i = j) → sy j = u j then
        (hadamardAllUnitary m : Matrix _ _ ℂ) (sy ∘ Fin.castAddEmb m) (u ∘ Fin.castAddEmb m)
      else 0 := by
    intro u
    rw [Finset.sum_eq_single sy]
    · simp [hsy_inv]
    · intro z _ hz
      have hne : y ≠ applyBinMat (swapBlocksGL m).val z := by
        intro h; apply hz
        have := congrArg (applyBinMat (swapBlocksGL m).val) h
        rw [← applyBinMat_mul] at this
        have hsq : (swapBlocksGL m).val * (swapBlocksGL m).val = 1 :=
          congrArg Units.val (swapBlocksGL_mul_self m)
        rw [hsq, applyBinMat_one] at this
        exact this.symm
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hinner]
  rw [Finset.sum_eq_single sx]
  · rw [ite_eq_left rfl, mul_one]
    have hiff : (∀ j, (¬∃ i : Fin m, Fin.castAddEmb m i = j) → sy j = sx j) ↔
        (∀ j, (¬∃ i : Fin m, Fin.natAddEmb m i = j) → y j = x j) := by
      constructor
      · intro h j hj
        cases hjj : finSumFinEquiv.symm j with
        | inl i =>
          have hj_eq : j = Fin.castAdd m i := by
            rw [← finSumFinEquiv_apply_left, ← hjj, Equiv.apply_symm_apply]
          have hnot : ¬∃ k : Fin m, Fin.castAddEmb m k = Fin.natAddEmb m i := by
            rintro ⟨k, hk⟩
            exact castAddEmb_disjoint_natAddEmb m k i hk
          have hsy := h (Fin.natAddEmb m i) hnot
          have h1 := congrFun (hswap_entry y).2 i
          have h2 := congrFun (hswap_entry x).2 i
          change sy (Fin.natAddEmb m i) = y (Fin.castAdd m i) at h1
          change sx (Fin.natAddEmb m i) = x (Fin.castAdd m i) at h2
          rw [hj_eq, ← h1, ← h2, hsy]
        | inr i =>
          exfalso
          apply hj
          refine ⟨i, ?_⟩
          change Fin.natAdd m i = j
          rw [← finSumFinEquiv_apply_right, ← hjj, Equiv.apply_symm_apply]
      · intro h j hj
        cases hjj : finSumFinEquiv.symm j with
        | inl i =>
          exfalso
          apply hj
          refine ⟨i, ?_⟩
          change Fin.castAdd m i = j
          rw [← finSumFinEquiv_apply_left, ← hjj, Equiv.apply_symm_apply]
        | inr i =>
          have hj_eq : j = Fin.natAdd m i := by
            rw [← finSumFinEquiv_apply_right, ← hjj, Equiv.apply_symm_apply]
          have hnot : ¬∃ k : Fin m, Fin.natAddEmb m k = Fin.castAddEmb m i := by
            rintro ⟨k, hk⟩
            exact (castAddEmb_disjoint_natAddEmb m i k).symm hk
          have hyx := h (Fin.castAddEmb m i) hnot
          have h1 := congrFun (hswap_entry y).2 i
          have h2 := congrFun (hswap_entry x).2 i
          change sy (Fin.natAdd m i) = y (Fin.castAddEmb m i) at h1
          change sx (Fin.natAdd m i) = x (Fin.castAddEmb m i) at h2
          rw [hj_eq, h1, h2, hyx]
    have hsy_c : sy ∘ Fin.castAddEmb m = y ∘ Fin.natAddEmb m := (hswap_entry y).1
    have hsx_c : sx ∘ Fin.castAddEmb m = x ∘ Fin.natAddEmb m := (hswap_entry x).1
    rw [hsy_c, hsx_c]
    simp only [hiff]
  · intro u _ hu
    have hne : u ≠ applyBinMat (swapBlocksGL m).val x := hu
    rw [ite_eq_right hne, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The 15 commuting layers of Eq. `fig:simpler-P-P` (with qubit reversals absorbed into CNOTs)
computing `P_m ⊕ P_m` for any odd `m`. -/
noncomputable def prefixSumDoubleLayers (m : ℕ) (hm : Odd m) : List (Circuit (m + m)) :=
  let L := prunedLGL m hm
  let R := prunedRGL m hm
  let B := revMatrix m
  [ hadamardRightLayer m,
    lowerAddLayer (B * R.val),
    upperAddLayer (R.inv * B),
    lowerAddLayer (B * R.val),
    hadamardLeftLayer m,
    lowerAddLayer (B * R.val * B),
    upperAddLayer (B * R.inv * B),
    lowerAddLayer (B * (R.val + L.val) * B),
    upperAddLayer (B * L.inv * B),
    lowerAddLayer (B * L.val * B),
    hadamardRightLayer m,
    lowerAddLayer (L.val * B),
    upperAddLayer (B * L.inv),
    lowerAddLayer (L.val * B),
    hadamardLeftLayer m ]

/-- Section 3.2: the depth-15 layered circuit for `P_m ⊕ P_m` over `cliffordGateSet`. -/
noncomputable def prefixSumDoubleCircuit (m : ℕ) (hm : Odd m) :
    LayeredCircuit cliffordGateSet (m + m) where
  layers := prefixSumDoubleLayers m hm
  isCommuting L hL := by
    simp only [prefixSumDoubleLayers, List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl
    · exact isCommutingLayer_hadamardRightLayer m
    · exact (isCommutingLayer_lowerAddLayer _).mono cnotGateSet_subset_cliffordGateSet
    · exact (isCommutingLayer_upperAddLayer _).mono cnotGateSet_subset_cliffordGateSet
    · exact (isCommutingLayer_lowerAddLayer _).mono cnotGateSet_subset_cliffordGateSet
    · exact isCommutingLayer_hadamardLeftLayer m
    · exact (isCommutingLayer_lowerAddLayer _).mono cnotGateSet_subset_cliffordGateSet
    · exact (isCommutingLayer_upperAddLayer _).mono cnotGateSet_subset_cliffordGateSet
    · exact (isCommutingLayer_lowerAddLayer _).mono cnotGateSet_subset_cliffordGateSet
    · exact (isCommutingLayer_upperAddLayer _).mono cnotGateSet_subset_cliffordGateSet
    · exact (isCommutingLayer_lowerAddLayer _).mono cnotGateSet_subset_cliffordGateSet
    · exact isCommutingLayer_hadamardRightLayer m
    · exact (isCommutingLayer_lowerAddLayer _).mono cnotGateSet_subset_cliffordGateSet
    · exact (isCommutingLayer_upperAddLayer _).mono cnotGateSet_subset_cliffordGateSet
    · exact (isCommutingLayer_lowerAddLayer _).mono cnotGateSet_subset_cliffordGateSet
    · exact isCommutingLayer_hadamardLeftLayer m

theorem depth_prefixSumDoubleCircuit (m : ℕ) (hm : Odd m) :
    (prefixSumDoubleCircuit m hm).depth = 15 := by
  rw [LayeredCircuit.depth_eq_layers_length]; rfl

private theorem swap_conj_hadamardRight (m : ℕ) :
    linearPermUnitary (swapBlocksGL m) * (hadamardRightLayer m).matrix *
      linearPermUnitary (swapBlocksGL m) = (hadamardLeftLayer m).matrix := by
  rw [← swap_conj_hadamardLeft]
  have hsq : linearPermUnitary (swapBlocksGL m) * linearPermUnitary (swapBlocksGL m) = 1 := by
    rw [← linearPermUnitary_mul, swapBlocksGL_mul_self, linearPermUnitary_one]
  calc linearPermUnitary (swapBlocksGL m) *
        (linearPermUnitary (swapBlocksGL m) * (hadamardLeftLayer m).matrix *
          linearPermUnitary (swapBlocksGL m)) *
        linearPermUnitary (swapBlocksGL m)
      = (linearPermUnitary (swapBlocksGL m) * linearPermUnitary (swapBlocksGL m)) *
          (hadamardLeftLayer m).matrix *
          (linearPermUnitary (swapBlocksGL m) * linearPermUnitary (swapBlocksGL m)) := by
        simp only [mul_assoc]
    _ = (hadamardLeftLayer m).matrix := by rw [hsq, one_mul, mul_one]

private theorem swap_conj_blockDiag {m : ℕ} (A B : GL (Fin m) (ZMod 2)) :
    swapBlocksGL m * blockDiagGL A B * swapBlocksGL m = blockDiagGL B A := by
  apply Units.ext
  simp only [Units.val_mul, swapBlocksGL_val, blockDiagGL_val, fromBlocksFin_mul,
    Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, add_zero, zero_add]

/-- Section 3.2: the 15-layer circuit `prefixSumDoubleCircuit m hm` implements `P_m ⊕ P_m`. -/
theorem matrix_prefixSumDoubleCircuit (m : ℕ) (hm : Odd m) :
    (prefixSumDoubleCircuit m hm).matrix =
      linearPermUnitary (blockDiagGL (prefixSumGL m) (prefixSumGL m)) := by
  let L := prunedLGL m hm
  let R := prunedRGL m hm
  let B := revGL m
  let B1 := blockDiagGL B 1
  let B2 := blockDiagGL 1 B
  let B12 := blockDiagGL B B
  let S := swapBlocksGL m
  let H1 := (hadamardLeftLayer m).matrix
  let H2 := (hadamardRightLayer m).matrix
  have hBinv : B⁻¹ = B := revGL_inv m
  have hBinv_val : B.inv = B.val := by rw [revGL_inv_val, revGL_val]
  have hBsq : B * B = 1 := by
    apply Units.ext; rw [Units.val_mul, revGL_val, revMatrix_mul_self]; rfl
  have hB1sq : B1 * B1 = 1 := by
    change blockDiagGL B 1 * blockDiagGL B 1 = 1
    rw [blockDiagGL_mul, hBsq, mul_one, blockDiagGL_one]
  have hB2sq : B2 * B2 = 1 := by
    change blockDiagGL 1 B * blockDiagGL 1 B = 1
    rw [blockDiagGL_mul, hBsq, mul_one, blockDiagGL_one]
  have hB12sq : B12 * B12 = 1 := by
    change blockDiagGL B B * blockDiagGL B B = 1
    rw [blockDiagGL_mul, hBsq, blockDiagGL_one]
  have hB1B12 : B1 * B12 = B2 := by
    change blockDiagGL B 1 * blockDiagGL B B = blockDiagGL 1 B
    rw [blockDiagGL_mul, one_mul, hBsq]
  have hB12B2 : B12 * B2 = B1 := by
    change blockDiagGL B B * blockDiagGL 1 B = blockDiagGL B 1
    rw [blockDiagGL_mul, mul_one, hBsq]
  have h3_lower : ∀ M : GL (Fin m) (ZMod 2),
      lowerAddGL M.val * upperAddGL M.inv * lowerAddGL M.val = S * blockDiagGL M M⁻¹ := by
    intro M
    have h := blockDiag_mul_inv_eq_add_layers M
    calc lowerAddGL M.val * upperAddGL M.inv * lowerAddGL M.val
        = S * (S * lowerAddGL M.val * upperAddGL M.inv * lowerAddGL M.val) := by
          simp only [← mul_assoc, S, swapBlocksGL_mul_self, one_mul]
      _ = S * blockDiagGL M M⁻¹ := by rw [h]
  have h3_lower' : ∀ M : GL (Fin m) (ZMod 2),
      lowerAddGL M.val * upperAddGL M.inv * lowerAddGL M.val = blockDiagGL M⁻¹ M * S := by
    intro M
    have h := blockDiag_inv_mul_eq_add_layers M
    calc lowerAddGL M.val * upperAddGL M.inv * lowerAddGL M.val
        = (lowerAddGL M.val * upperAddGL M.inv * lowerAddGL M.val * S) * S := by
          simp only [mul_assoc, S, swapBlocksGL_mul_self, mul_one]
      _ = blockDiagGL M⁻¹ M * S := by rw [h]
  have hchunk1 :
      lowerAddGL (B.val * R.val) * upperAddGL (R.inv * B.val) * lowerAddGL (B.val * R.val) =
      B2 * S * blockDiagGL R R⁻¹ * B2 := by
    have ha : lowerAddGL (B.val * R.val) = B2 * lowerAddGL R.val * B2 := by
      have := blockDiag_mul_lowerAdd (1 : GL (Fin m) (ZMod 2)) B R.val
      simp only [inv_one, hBinv] at this
      simpa [B2, Matrix.mul_one] using this.symm
    have hb : upperAddGL (R.inv * B.val) = B2 * upperAddGL R.inv * B2 := by
      have := blockDiag_mul_upperAdd (1 : GL (Fin m) (ZMod 2)) B R.inv
      simp only [inv_one, hBinv, hBinv_val] at this
      simpa [B2, Matrix.one_mul] using this.symm
    rw [ha, hb]
    calc (B2 * lowerAddGL R.val * B2) * (B2 * upperAddGL R.inv * B2) *
            (B2 * lowerAddGL R.val * B2)
        = B2 * (lowerAddGL R.val * (B2 * B2) * upperAddGL R.inv * (B2 * B2) *
            lowerAddGL R.val) * B2 := by simp only [mul_assoc]
      _ = B2 * (lowerAddGL R.val * upperAddGL R.inv * lowerAddGL R.val) * B2 := by
          rw [hB2sq, mul_one, mul_one]
      _ = B2 * S * blockDiagGL R R⁻¹ * B2 := by rw [h3_lower R]; simp only [mul_assoc]
  have hchunk2 :
      lowerAddGL (B.val * R.val * B.val) * upperAddGL (B.val * R.inv * B.val) *
        lowerAddGL (B.val * R.val * B.val) =
      B12 * blockDiagGL R⁻¹ R * S * B12 := by
    have ha : lowerAddGL (B.val * R.val * B.val) = B12 * lowerAddGL R.val * B12 := by
      have := blockDiag_mul_lowerAdd B B R.val
      simp only [hBinv, hBinv_val] at this
      exact this.symm
    have hb : upperAddGL (B.val * R.inv * B.val) = B12 * upperAddGL R.inv * B12 := by
      have := blockDiag_mul_upperAdd B B R.inv
      simp only [hBinv, hBinv_val] at this
      exact this.symm
    rw [ha, hb]
    calc (B12 * lowerAddGL R.val * B12) * (B12 * upperAddGL R.inv * B12) *
            (B12 * lowerAddGL R.val * B12)
        = B12 * (lowerAddGL R.val * (B12 * B12) * upperAddGL R.inv * (B12 * B12) *
            lowerAddGL R.val) * B12 := by simp only [mul_assoc]
      _ = B12 * (lowerAddGL R.val * upperAddGL R.inv * lowerAddGL R.val) * B12 := by
          rw [hB12sq, mul_one, mul_one]
      _ = B12 * blockDiagGL R⁻¹ R * S * B12 := by rw [h3_lower' R]; simp only [mul_assoc]
  have hchunk3 :
      lowerAddGL (B.val * L.val * B.val) * upperAddGL (B.val * L.inv * B.val) *
        lowerAddGL (B.val * L.val * B.val) =
      B12 * S * blockDiagGL L L⁻¹ * B12 := by
    have ha : lowerAddGL (B.val * L.val * B.val) = B12 * lowerAddGL L.val * B12 := by
      have := blockDiag_mul_lowerAdd B B L.val
      simp only [hBinv, hBinv_val] at this
      exact this.symm
    have hb : upperAddGL (B.val * L.inv * B.val) = B12 * upperAddGL L.inv * B12 := by
      have := blockDiag_mul_upperAdd B B L.inv
      simp only [hBinv, hBinv_val] at this
      exact this.symm
    rw [ha, hb]
    calc (B12 * lowerAddGL L.val * B12) * (B12 * upperAddGL L.inv * B12) *
            (B12 * lowerAddGL L.val * B12)
        = B12 * (lowerAddGL L.val * (B12 * B12) * upperAddGL L.inv * (B12 * B12) *
            lowerAddGL L.val) * B12 := by simp only [mul_assoc]
      _ = B12 * (lowerAddGL L.val * upperAddGL L.inv * lowerAddGL L.val) * B12 := by
          rw [hB12sq, mul_one, mul_one]
      _ = B12 * S * blockDiagGL L L⁻¹ * B12 := by rw [h3_lower L]; simp only [mul_assoc]
  have hchunk4 :
      lowerAddGL (L.val * B.val) * upperAddGL (B.val * L.inv) * lowerAddGL (L.val * B.val) =
      B1 * blockDiagGL L⁻¹ L * S * B1 := by
    have ha : lowerAddGL (L.val * B.val) = B1 * lowerAddGL L.val * B1 := by
      have := blockDiag_mul_lowerAdd B (1 : GL (Fin m) (ZMod 2)) L.val
      simp only [inv_one, hBinv, hBinv_val] at this
      simpa [B1, Matrix.one_mul] using this.symm
    have hb : upperAddGL (B.val * L.inv) = B1 * upperAddGL L.inv * B1 := by
      have := blockDiag_mul_upperAdd B (1 : GL (Fin m) (ZMod 2)) L.inv
      simp only [inv_one, hBinv] at this
      simpa [B1, Matrix.mul_one] using this.symm
    rw [ha, hb]
    calc (B1 * lowerAddGL L.val * B1) * (B1 * upperAddGL L.inv * B1) *
            (B1 * lowerAddGL L.val * B1)
        = B1 * (lowerAddGL L.val * (B1 * B1) * upperAddGL L.inv * (B1 * B1) *
            lowerAddGL L.val) * B1 := by simp only [mul_assoc]
      _ = B1 * (lowerAddGL L.val * upperAddGL L.inv * lowerAddGL L.val) * B1 := by
          rw [hB1sq, mul_one, mul_one]
      _ = B1 * blockDiagGL L⁻¹ L * S * B1 := by rw [h3_lower' L]; simp only [mul_assoc]
  have hmid_split :
      lowerAddGL (B.val * (R.val + L.val) * B.val) =
      lowerAddGL (B.val * L.val * B.val) * lowerAddGL (B.val * R.val * B.val) := by
    rw [lowerAddGL_mul, Matrix.mul_add, Matrix.add_mul]
  have hHL : H1 * linearPermUnitary (B1 * blockDiagGL L⁻¹ L * B1) * H1 =
      linearPermUnitary (blockDiagGL R L) := by
    have h1 : B1 * blockDiagGL L⁻¹ L * B1 = blockDiagGL (B * L⁻¹ * B) L := by
      simp only [B1, blockDiagGL_mul, mul_one, one_mul]
    rw [h1, hadamardLeft_conj_blockDiag, transposeGL_conj_rev_inv]
    rw [← prunedRGL_eq_antiTransposeGL m hm]
  have hHR : H2 * linearPermUnitary (B2 * blockDiagGL R R⁻¹ * B2) * H2 =
      linearPermUnitary (blockDiagGL R L) := by
    have h1 : B2 * blockDiagGL R R⁻¹ * B2 = blockDiagGL R (B * R⁻¹ * B) := by
      simp only [B2, blockDiagGL_mul, mul_one, one_mul]
    rw [h1, hadamardRight_conj_blockDiag, transposeGL_conj_rev_inv]
    congr 1; congr 1
    rw [show R = antiTransposeGL L from prunedRGL_eq_antiTransposeGL m hm,
      antiTransposeGL_antiTransposeGL]
  have hflat : (prefixSumDoubleCircuit m hm).matrix =
      H1 *
      (linearPermUnitary (lowerAddGL (L.val * B.val)) *
        linearPermUnitary (upperAddGL (B.val * L.inv)) *
        linearPermUnitary (lowerAddGL (L.val * B.val))) *
      H2 *
      (linearPermUnitary (lowerAddGL (B.val * L.val * B.val)) *
        linearPermUnitary (upperAddGL (B.val * L.inv * B.val)) *
        linearPermUnitary (lowerAddGL (B.val * (R.val + L.val) * B.val)) *
        linearPermUnitary (upperAddGL (B.val * R.inv * B.val)) *
        linearPermUnitary (lowerAddGL (B.val * R.val * B.val))) *
      H1 *
      (linearPermUnitary (lowerAddGL (B.val * R.val)) *
        linearPermUnitary (upperAddGL (R.inv * B.val)) *
        linearPermUnitary (lowerAddGL (B.val * R.val))) *
      H2 := by
    rw [LayeredCircuit.matrix_eq_flatten]
    change Circuit.matrix (prefixSumDoubleLayers m hm).flatten = _
    simp only [prefixSumDoubleLayers, List.flatten_cons, List.flatten_nil, List.append_nil,
      Circuit.matrix_append, matrix_lowerAddLayer, matrix_upperAddLayer, ← revGL_val, mul_assoc]
    rfl
  rw [hflat]
  -- Group each CNOT run via `linearPermUnitary_mul` and rewrite by `hchunk1..4`.
  have hg1 :
      linearPermUnitary (lowerAddGL (B.val * R.val)) *
        linearPermUnitary (upperAddGL (R.inv * B.val)) *
        linearPermUnitary (lowerAddGL (B.val * R.val)) =
      linearPermUnitary (B2 * S * blockDiagGL R R⁻¹ * B2) := by
    simp only [← linearPermUnitary_mul, hchunk1]
  have hg4 :
      linearPermUnitary (lowerAddGL (L.val * B.val)) *
        linearPermUnitary (upperAddGL (B.val * L.inv)) *
        linearPermUnitary (lowerAddGL (L.val * B.val)) =
      linearPermUnitary (B1 * blockDiagGL L⁻¹ L * S * B1) := by
    simp only [← linearPermUnitary_mul, hchunk4]
  have hg23 :
      linearPermUnitary (lowerAddGL (B.val * L.val * B.val)) *
        linearPermUnitary (upperAddGL (B.val * L.inv * B.val)) *
        linearPermUnitary (lowerAddGL (B.val * (R.val + L.val) * B.val)) *
        linearPermUnitary (upperAddGL (B.val * R.inv * B.val)) *
        linearPermUnitary (lowerAddGL (B.val * R.val * B.val)) =
      linearPermUnitary (B12 * S * blockDiagGL L L⁻¹ * blockDiagGL R⁻¹ R * S * B12) := by
    simp only [← linearPermUnitary_mul, hmid_split]
    congr 1
    calc lowerAddGL (B.val * L.val * B.val) * upperAddGL (B.val * L.inv * B.val) *
            (lowerAddGL (B.val * L.val * B.val) * lowerAddGL (B.val * R.val * B.val)) *
            upperAddGL (B.val * R.inv * B.val) * lowerAddGL (B.val * R.val * B.val)
        = (lowerAddGL (B.val * L.val * B.val) * upperAddGL (B.val * L.inv * B.val) *
            lowerAddGL (B.val * L.val * B.val)) *
          (lowerAddGL (B.val * R.val * B.val) * upperAddGL (B.val * R.inv * B.val) *
            lowerAddGL (B.val * R.val * B.val)) := by simp only [mul_assoc]
      _ = (B12 * S * blockDiagGL L L⁻¹ * B12) * (B12 * blockDiagGL R⁻¹ R * S * B12) := by
          rw [hchunk3, hchunk2]
      _ = B12 * S * blockDiagGL L L⁻¹ * (B12 * B12) * blockDiagGL R⁻¹ R * S * B12 := by
          simp only [mul_assoc]
      _ = B12 * S * blockDiagGL L L⁻¹ * blockDiagGL R⁻¹ R * S * B12 := by
          rw [hB12sq, mul_one]
  rw [hg1, hg23, hg4]
  -- Simplify the left and right `S * B * H * B * S` junctions!
  have hleft_junc :
      linearPermUnitary S * linearPermUnitary B1 * H2 *
        linearPermUnitary B12 * linearPermUnitary S =
      linearPermUnitary B1 * H1 := by
    have hcomm1 : linearPermUnitary B1 * H2 = H2 * linearPermUnitary B1 :=
      (hadamardRight_comm_blockDiag_rev m B 1 (Or.inl rfl)).symm
    have hcomm2 : H2 * linearPermUnitary B2 = linearPermUnitary B2 * H2 :=
      hadamardRight_comm_blockDiag_rev m 1 B (Or.inr rfl)
    calc linearPermUnitary S * linearPermUnitary B1 * H2 *
            linearPermUnitary B12 * linearPermUnitary S
        = linearPermUnitary S * (linearPermUnitary B1 * H2) *
            linearPermUnitary B12 * linearPermUnitary S := by simp only [mul_assoc]
      _ = linearPermUnitary S * H2 * (linearPermUnitary B1 * linearPermUnitary B12) *
            linearPermUnitary S := by rw [hcomm1]; simp only [mul_assoc]
      _ = linearPermUnitary S * (H2 * linearPermUnitary B2) * linearPermUnitary S := by
          rw [← linearPermUnitary_mul, hB1B12]; simp only [mul_assoc]
      _ = (linearPermUnitary S * linearPermUnitary B2 * linearPermUnitary S) *
            (linearPermUnitary S * H2 * linearPermUnitary S) := by
          rw [hcomm2]
          have hSsq : linearPermUnitary S * linearPermUnitary S = 1 := by
            rw [← linearPermUnitary_mul, swapBlocksGL_mul_self, linearPermUnitary_one]
          calc linearPermUnitary S * (linearPermUnitary B2 * H2) * linearPermUnitary S
              = linearPermUnitary S * linearPermUnitary B2 *
                  (linearPermUnitary S * linearPermUnitary S) * H2 * linearPermUnitary S := by
                rw [hSsq, mul_one]; simp only [mul_assoc]
            _ = _ := by simp only [mul_assoc]
      _ = linearPermUnitary B1 * H1 := by
          rw [← linearPermUnitary_mul, ← linearPermUnitary_mul, swap_conj_blockDiag,
            swap_conj_hadamardRight]
  have hright_junc :
      linearPermUnitary S * linearPermUnitary B12 * H1 *
        linearPermUnitary B2 * linearPermUnitary S =
      H2 * linearPermUnitary B2 := by
    have hcomm1 : H1 * linearPermUnitary B2 = linearPermUnitary B2 * H1 :=
      hadamardLeft_comm_blockDiag_rev m 1 B (Or.inl rfl)
    have hcomm2 : linearPermUnitary B1 * H1 = H1 * linearPermUnitary B1 :=
      (hadamardLeft_comm_blockDiag_rev m B 1 (Or.inr rfl)).symm
    calc linearPermUnitary S * linearPermUnitary B12 * H1 *
            linearPermUnitary B2 * linearPermUnitary S
        = linearPermUnitary S * linearPermUnitary B12 * (H1 * linearPermUnitary B2) *
            linearPermUnitary S := by simp only [mul_assoc]
      _ = linearPermUnitary S * (linearPermUnitary B12 * linearPermUnitary B2) * H1 *
            linearPermUnitary S := by rw [hcomm1]; simp only [mul_assoc]
      _ = linearPermUnitary S * (H1 * linearPermUnitary B1) * linearPermUnitary S := by
          rw [← linearPermUnitary_mul, hB12B2, ← hcomm2]; simp only [mul_assoc]
      _ = (linearPermUnitary S * H1 * linearPermUnitary S) *
            (linearPermUnitary S * linearPermUnitary B1 * linearPermUnitary S) := by
          have hSsq : linearPermUnitary S * linearPermUnitary S = 1 := by
            rw [← linearPermUnitary_mul, swapBlocksGL_mul_self, linearPermUnitary_one]
          calc linearPermUnitary S * (H1 * linearPermUnitary B1) * linearPermUnitary S
              = linearPermUnitary S * H1 * (linearPermUnitary S * linearPermUnitary S) *
                  linearPermUnitary B1 * linearPermUnitary S := by
                rw [hSsq, mul_one]; simp only [mul_assoc]
            _ = _ := by simp only [mul_assoc]
      _ = H2 * linearPermUnitary B2 := by
          rw [swap_conj_hadamardLeft, ← linearPermUnitary_mul, ← linearPermUnitary_mul,
            swap_conj_blockDiag]
  -- Assemble the full product!
  simp only [linearPermUnitary_mul]
  calc H1 * (linearPermUnitary B1 * linearPermUnitary (blockDiagGL L⁻¹ L) *
          linearPermUnitary S * linearPermUnitary B1) * H2 *
        (linearPermUnitary B12 * linearPermUnitary S * linearPermUnitary (blockDiagGL L L⁻¹) *
          linearPermUnitary (blockDiagGL R⁻¹ R) * linearPermUnitary S * linearPermUnitary B12) *
        H1 * (linearPermUnitary B2 * linearPermUnitary S * linearPermUnitary (blockDiagGL R R⁻¹) *
          linearPermUnitary B2) * H2
      = (H1 * linearPermUnitary B1 * linearPermUnitary (blockDiagGL L⁻¹ L)) *
        (linearPermUnitary S * linearPermUnitary B1 * H2 *
          linearPermUnitary B12 * linearPermUnitary S) *
        linearPermUnitary (blockDiagGL L L⁻¹) * linearPermUnitary (blockDiagGL R⁻¹ R) *
        (linearPermUnitary S * linearPermUnitary B12 * H1 *
          linearPermUnitary B2 * linearPermUnitary S) *
        (linearPermUnitary (blockDiagGL R R⁻¹) * linearPermUnitary B2 * H2) := by
        simp only [mul_assoc]
    _ = (H1 * linearPermUnitary (B1 * blockDiagGL L⁻¹ L * B1) * H1) *
        linearPermUnitary (blockDiagGL L L⁻¹) * linearPermUnitary (blockDiagGL R⁻¹ R) *
        (H2 * linearPermUnitary (B2 * blockDiagGL R R⁻¹ * B2) * H2) := by
        rw [hleft_junc, hright_junc]
        simp only [linearPermUnitary_mul, mul_assoc]
    _ = linearPermUnitary (blockDiagGL R L) *
        linearPermUnitary (blockDiagGL L L⁻¹) *
        linearPermUnitary (blockDiagGL R⁻¹ R) *
        linearPermUnitary (blockDiagGL R L) := by rw [hHL, hHR]
    _ = linearPermUnitary (blockDiagGL (prefixSumGL m) (prefixSumGL m)) := by
        simp only [← linearPermUnitary_mul, blockDiagGL_mul]
        congr 1; congr 1
        · calc R * L * R⁻¹ * R = R * L * (R⁻¹ * R) := by simp only [mul_assoc]
            _ = R * L := by rw [inv_mul_cancel, mul_one]
            _ = prefixSumGL m := prunedRGL_mul_prunedLGL m hm
        · calc L * L⁻¹ * R * L = R * L := by rw [mul_inv_cancel, one_mul]
            _ = prefixSumGL m := prunedRGL_mul_prunedLGL m hm

/-- Upper size bound for `prefixSumDoubleCircuit`: `≤ 8 * m * (log₂ m + 1) + 20 * m`. -/
theorem size_prefixSumDoubleCircuit_le (m : ℕ) (hm : Odd m) :
    (prefixSumDoubleCircuit m hm).size ≤ 8 * m * (Nat.log 2 m + 1) + 20 * m := by
  rw [LayeredCircuit.size_eq_layers_sum]
  change ((prefixSumDoubleLayers m hm).map List.length).sum ≤ _
  simp only [prefixSumDoubleLayers, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, length_hadamardLeftLayer, length_hadamardRightLayer, length_lowerAddLayer,
    length_upperAddLayer, matrixWeight_rev_mul, matrixWeight_mul_rev]
  have hRL : matrixWeight ((prunedRGL m hm).val + (prunedLGL m hm).val) ≤
      matrixWeight (prunedRGL m hm).val + matrixWeight (prunedLGL m hm).val :=
    matrixWeight_add_le _ _
  have hR : matrixWeight (prunedRGL m hm).val = matrixWeight (prunedL m hm) := by
    rw [prunedRGL_val, matrixWeight_prunedR_eq]
  have hL : matrixWeight (prunedLGL m hm).val = matrixWeight (prunedL m hm) := by
    rw [prunedLGL_val]
  have hLle : matrixWeight (prunedL m hm) ≤ m * (Nat.log 2 m + 1) :=
    matrixWeight_prunedL_le m hm
  have hLinv : matrixWeight (prunedLGL m hm).inv ≤ 4 * m := matrixWeight_prunedLInv_le m hm
  have hRinv : matrixWeight (prunedRGL m hm).inv = matrixWeight (prunedLGL m hm).inv :=
    matrixWeight_prunedRInv_eq m hm
  have hmul8 : 8 * (m * (Nat.log 2 m + 1)) = 8 * m * (Nat.log 2 m + 1) := by ring
  omega

/-- Lower size bound for `prefixSumDoubleCircuit`: `≥ 6 * w(prunedL m)`. -/
theorem size_prefixSumDoubleCircuit_ge (m : ℕ) (hm : Odd m) :
    6 * matrixWeight (prunedL m hm) ≤ (prefixSumDoubleCircuit m hm).size := by
  rw [LayeredCircuit.size_eq_layers_sum]
  change _ ≤ ((prefixSumDoubleLayers m hm).map List.length).sum
  simp only [prefixSumDoubleLayers, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, length_hadamardLeftLayer, length_hadamardRightLayer, length_lowerAddLayer,
    length_upperAddLayer, matrixWeight_rev_mul, matrixWeight_mul_rev]
  have hR : matrixWeight (prunedRGL m hm).val = matrixWeight (prunedL m hm) := by
    rw [prunedRGL_val, matrixWeight_prunedR_eq]
  have hL : matrixWeight (prunedLGL m hm).val = matrixWeight (prunedL m hm) := by
    rw [prunedLGL_val]
  omega

theorem mem_hadamardLeftLayer {m : ℕ} {g : PlacedGate (m + m)} :
    g ∈ hadamardLeftLayer m ↔
      ∃ q : Fin m, g = PlacedGate.embed (Fin.castAddEmb m) (placeOne Gate.hadamard q) := by
  simp only [hadamardLeftLayer, Circuit.mem_embed, mem_hadamardAllLayer]
  constructor
  · rintro ⟨g₀, ⟨q, rfl⟩, rfl⟩; exact ⟨q, rfl⟩
  · rintro ⟨q, rfl⟩; exact ⟨placeOne Gate.hadamard q, ⟨q, rfl⟩, rfl⟩

theorem mem_hadamardRightLayer {m : ℕ} {g : PlacedGate (m + m)} :
    g ∈ hadamardRightLayer m ↔
      ∃ q : Fin m, g = PlacedGate.embed (Fin.natAddEmb m) (placeOne Gate.hadamard q) := by
  simp only [hadamardRightLayer, Circuit.mem_embed, mem_hadamardAllLayer]
  constructor
  · rintro ⟨g₀, ⟨q, rfl⟩, rfl⟩; exact ⟨q, rfl⟩
  · rintro ⟨q, rfl⟩; exact ⟨placeOne Gate.hadamard q, ⟨q, rfl⟩, rfl⟩

theorem prefixSumDoubleCircuit_layers (m : ℕ) (hm : Odd m) :
    (prefixSumDoubleCircuit m hm).layers = prefixSumDoubleLayers m hm := by rfl

/-- The 13 interior layers of `prefixSumDoubleLayers`, between the initial `I ⊕ H` layer and the
final `H ⊕ I` layer. -/
noncomputable def prefixSumDoubleMidLayers (m : ℕ) (hm : Odd m) : List (Circuit (m + m)) :=
  (prefixSumDoubleLayers m hm).tail.dropLast

theorem prefixSumDoubleLayers_eq_cons_append (m : ℕ) (hm : Odd m) :
    prefixSumDoubleLayers m hm =
      hadamardRightLayer m :: (prefixSumDoubleMidLayers m hm ++ [hadamardLeftLayer m]) := by
  rfl

theorem length_prefixSumDoubleMidLayers (m : ℕ) (hm : Odd m) :
    (prefixSumDoubleMidLayers m hm).length = 13 := by rfl

theorem isCommutingLayer_prefixSumDoubleMidLayers (m : ℕ) (hm : Odd m) {L : Circuit (m + m)}
    (hL : L ∈ prefixSumDoubleMidLayers m hm) :
    IsCommutingLayer cliffordGateSet L := by
  apply (prefixSumDoubleCircuit m hm).isCommuting L
  rw [prefixSumDoubleCircuit_layers, prefixSumDoubleLayers_eq_cons_append]
  exact List.mem_cons_of_mem _ (List.mem_append_left _ hL)

end Papers.arxiv_2510_04921
