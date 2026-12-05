module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominic J. Williamson, "Partial
   Self-Correction in Layer Codes", arXiv:2510.09218, https://arxiv.org/abs/2510.09218. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.CSSCode.HypergraphProduct
public import PaperLib.InformationTheory.Coding.StabilizerCode.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.InformationTheory.Coding.GeneratorParityCheck

/-!
# Surface Code Layers and 1D/2D Chain Homology for Layer Codes

This module constructs the three 2D surface-code layer types (blue $X$-check layers, grey data
layers, and red $Z$-check layers) as concrete `InformationTheory.Coding.CSSCode` instances via
`QuantumCoding.CSSCode.hgpCode` and `QuantumCoding.CSSCode.repetitionParityCheck`, and proves
their exact homology, surjectivity, logical-sector, cut-weight, and green-defect properties used
in the 3D extended Layer Code construction and Concatenated Matching Decoder of
`arXiv:2510.09218`.

## Main definitions

* `Papers.arxiv_2510_09218.hgpCSS`: bridges `QuantumCoding.CSSCode.hgpCode` to
  `InformationTheory.Coding.CSSCode`.
* `Papers.arxiv_2510_09218.greenDefectVec`: prefix-parity 1-chain solving `R_mᵀ *ᵥ g = s` for
  any even-parity vector `s : Fin (m + 1) → ZMod 2`.
* `Papers.arxiv_2510_09218.blueLayerCode`, `Papers.arxiv_2510_09218.greyLayerCode`,
  `Papers.arxiv_2510_09218.redLayerCode`: the three surface-code layer CSS codes.
* `Papers.arxiv_2510_09218.greyLogicalXRep`, `Papers.arxiv_2510_09218.greyLogicalXParity`:
  canonical logical $X$-representative and logical $X$-sector functional on a grey layer.

## Main results

* `repMat_surjective`, `repMat_mulVec_eq_zero_iff`, `repMat_transpose_mulVec_greenDefectVec`,
  `repMat_transpose_split_mul_diag`: exact 1D chain-complex identities for `repetitionParityCheck`.
* `blueLayerCode_hZ_surjective`, `blueLayerCode_ker_hZ_iff`, `blueLayerCode_numLogicalQubits`,
  `blueLayerCode_cut_weight_bound`: homology and Stage-1 dirty-column cut bound on blue layers.
* `greyLayerCode_hZ_surjective`, `greyLayerCode_ker_hZ_mem_generatedBy_iff`,
  `greyLayerCode_logicalX_weight_ge`, `greyLayerCode_numLogicalQubits`: homology and distance
  lower bound `Lx + 1` on grey layers.
* `redLayerCode_sum_hZ_mulVec`, `redLayerCode_hZ_mem_range_iff`, `redLayerCode_ker_hZ_iff`,
  `redLayerCode_numLogicalQubits`: even-parity characterization and trivial homology on red layers.
-/

public section

namespace Papers.arxiv_2510_09218

open Finset Matrix InformationTheory.Coding
open QuantumCoding.CSSCode (repetitionParityCheck hgpHX hgpHZ hgpCode_commutes)

/-! ### 1. 1D Repetition Chain-Complex Identities -/

section RepChain

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  revert a; decide

private lemma fin_castSucc_ne_succ {m : ℕ} (i : Fin m) : i.castSucc ≠ i.succ := by
  intro h
  have hv : i.castSucc.1 = i.succ.1 := congrArg Fin.val h
  simp only [Fin.val_castSucc, Fin.val_succ] at hv
  omega

/-- Entrywise expansion of `repetitionParityCheck m *ᵥ v`. -/
theorem repMat_mulVec_apply (m : ℕ) (v : Fin (m + 1) → ZMod 2) (i : Fin m) :
    (repetitionParityCheck m *ᵥ v) i = v i.castSucc + v i.succ := by
  rw [Matrix.mulVec, dotProduct]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i.castSucc)]
  have hmem : i.succ ∈ Finset.univ.erase i.castSucc :=
    Finset.mem_erase.mpr ⟨(fin_castSucc_ne_succ i).symm, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ hmem]
  have hzero :
      ∑ c ∈ (Finset.univ.erase i.castSucc).erase i.succ,
        repetitionParityCheck m i c * v c = 0 := by
    refine Finset.sum_eq_zero fun c hc ↦ ?_
    rw [Finset.mem_erase, Finset.mem_erase] at hc
    obtain ⟨hc2, hc1, _⟩ := hc
    have hne1 : c.1 ≠ i.1 := fun h ↦ hc1 (Fin.ext h)
    have hne2 : c.1 ≠ i.1 + 1 := fun h ↦ hc2 (Fin.ext h)
    simp [QuantumCoding.CSSCode.repetitionParityCheck_apply, hne1, hne2]
  rw [hzero, add_zero]
  simp [QuantumCoding.CSSCode.repetitionParityCheck_apply]

/-- Explicit right inverse of `repetitionParityCheck m`: suffix sum `j ↦ ∑_{i ≥ j} s i`. -/
def repRightInv (m : ℕ) (s : Fin m → ZMod 2) : Fin (m + 1) → ZMod 2 :=
  fun j ↦ ∑ i ∈ Finset.univ.filter fun i : Fin m ↦ j.1 ≤ i.1, s i

/-- Applying `repetitionParityCheck m` to `repRightInv m s` recovers `s`. -/
theorem repMat_mulVec_repRightInv (m : ℕ) (s : Fin m → ZMod 2) :
    repetitionParityCheck m *ᵥ repRightInv m s = s := by
  ext i
  rw [repMat_mulVec_apply]
  simp only [repRightInv, Fin.val_castSucc, Fin.val_succ]
  have hsplit :
      (Finset.univ.filter fun k : Fin m ↦ i.1 ≤ k.1) =
        insert i (Finset.univ.filter fun k : Fin m ↦ i.1 + 1 ≤ k.1) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnot : i ∉ Finset.univ.filter fun k : Fin m ↦ i.1 + 1 ≤ k.1 := by
    simp
  rw [hsplit, Finset.sum_insert hnot, add_assoc, zmod2_add_self, add_zero]

/-- `repetitionParityCheck m` is surjective as a map `mulVec`. -/
theorem repMat_surjective (m : ℕ) (s : Fin m → ZMod 2) :
    ∃ v : Fin (m + 1) → ZMod 2, repetitionParityCheck m *ᵥ v = s :=
  ⟨repRightInv m s, repMat_mulVec_repRightInv m s⟩

/-- A vector lies in `ker (repetitionParityCheck m)` iff it is constant. -/
theorem repMat_mulVec_eq_zero_iff (m : ℕ) (v : Fin (m + 1) → ZMod 2) :
    repetitionParityCheck m *ᵥ v = 0 ↔ ∀ j : Fin (m + 1), v j = v 0 := by
  constructor
  · intro hv j
    rcases j with ⟨k, hk⟩
    induction k with
    | zero => rfl
    | succ k ih =>
      have hi : (repetitionParityCheck m *ᵥ v) ⟨k, by omega⟩ = 0 := congrFun hv ⟨k, by omega⟩
      rw [repMat_mulVec_apply] at hi
      have hprev : v ⟨k, by omega⟩ = v 0 := ih (by omega)
      have hcast : (⟨k, by omega⟩ : Fin m).castSucc = ⟨k, by omega⟩ := rfl
      have hsucc : (⟨k, by omega⟩ : Fin m).succ = ⟨k + 1, hk⟩ := rfl
      rw [hcast, hsucc, hprev] at hi
      have hadd := congrArg (v 0 + ·) hi
      rw [← add_assoc, zmod2_add_self, zero_add, add_zero] at hadd
      exact hadd
  · intro hconst
    ext i
    rw [repMat_mulVec_apply, hconst i.castSucc, hconst i.succ, zmod2_add_self]
    rfl

/-- Every vector `u ᵥ* repetitionParityCheck m` has even total sum (zero in `ZMod 2`). -/
theorem sum_repMat_transpose_mulVec (m : ℕ) (u : Fin m → ZMod 2) :
    ∑ j : Fin (m + 1), ((repetitionParityCheck m)ᵀ *ᵥ u) j = 0 := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have h1 :
      ∑ j : Fin (m + 1), repetitionParityCheck m i j * u i =
        (repetitionParityCheck m *ᵥ fun _ ↦ u i) i := rfl
  rw [h1, repMat_mulVec_apply, zmod2_add_self]

/-- Lower-diagonal matrix `L₀ : Fin (m + 1) × Fin m` with `(L₀) j i = 1` iff `j = i`. -/
def repLower0 (m : ℕ) : Matrix (Fin (m + 1)) (Fin m) (ZMod 2) :=
  Matrix.of fun j i ↦ if j.1 = i.1 then 1 else 0

/-- Shifted lower-diagonal matrix `L₁ : Fin (m + 1) × Fin m` with `(L₁) j i = 1` iff `j = i + 1`. -/
def repLower1 (m : ℕ) : Matrix (Fin (m + 1)) (Fin m) (ZMod 2) :=
  Matrix.of fun j i ↦ if j.1 = i.1 + 1 then 1 else 0

/-- `(repetitionParityCheck m)ᵀ = repLower0 m + repLower1 m`. -/
theorem repMat_transpose_eq_add (m : ℕ) :
    (repetitionParityCheck m)ᵀ = repLower0 m + repLower1 m := by
  ext j i
  simp only [Matrix.transpose_apply, Matrix.add_apply, repLower0, repLower1, Matrix.of_apply,
    QuantumCoding.CSSCode.repetitionParityCheck_apply]
  by_cases h1 : j.1 = i.1
  · simp [h1]
  · by_cases h2 : j.1 = i.1 + 1
    · simp [h2]
    · simp [h1, h2]

/-- Entrywise evaluation of `repLower0 m *ᵥ g`. -/
theorem repLower0_mulVec_apply (m : ℕ) (g : Fin m → ZMod 2) (j : Fin (m + 1)) :
    (repLower0 m *ᵥ g) j = if h : j.1 < m then g ⟨j.1, h⟩ else 0 := by
  rw [Matrix.mulVec, dotProduct]
  by_cases h : j.1 < m
  · simp only [h, ↓reduceDIte]
    rw [Finset.sum_eq_single (⟨j.1, h⟩ : Fin m)]
    · simp [repLower0]
    · intro i _ hne
      have hval : j.1 ≠ i.1 := fun heq ↦ hne (Fin.ext heq.symm)
      simp [repLower0, hval]
    · intro habs; exact (habs (Finset.mem_univ _)).elim
  · simp only [h, ↓reduceDIte]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hval : j.1 ≠ i.1 := by omega
    simp [repLower0, hval]

/-- Entrywise evaluation of `repLower1 m *ᵥ g`. -/
theorem repLower1_mulVec_apply (m : ℕ) (g : Fin m → ZMod 2) (j : Fin (m + 1)) :
    (repLower1 m *ᵥ g) j = if h : 0 < j.1 then g ⟨j.1 - 1, by omega⟩ else 0 := by
  rw [Matrix.mulVec, dotProduct]
  by_cases h : 0 < j.1
  · simp only [h, ↓reduceDIte]
    let i₀ : Fin m := ⟨j.1 - 1, by omega⟩
    rw [Finset.sum_eq_single i₀]
    · have hi₀ : j.1 = i₀.1 + 1 := by simp only [i₀]; omega
      simp [repLower1, hi₀]
    · intro i _ hne
      have hval : j.1 ≠ i.1 + 1 := fun heq ↦ hne (Fin.ext (by simp only [i₀]; omega))
      simp [repLower1, hval]
    · intro habs; exact (habs (Finset.mem_univ _)).elim
  · simp only [h, ↓reduceDIte]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hval : j.1 ≠ i.1 + 1 := by omega
    simp [repLower1, hval]

/-- Prefix-parity vector `greenDefectVec m s : Fin m → ZMod 2` for green defect lines:
entry `i` is `∑_{j ≤ i} s j`. -/
def greenDefectVec (m : ℕ) (s : Fin (m + 1) → ZMod 2) : Fin m → ZMod 2 :=
  fun i ↦ ∑ j ∈ Finset.univ.filter fun j : Fin (m + 1) ↦ j.1 ≤ i.1, s j

/-- For any even-parity `s : Fin (m + 1) → ZMod 2`,
`(repetitionParityCheck m)ᵀ *ᵥ greenDefectVec m s = s`. -/
theorem repMat_transpose_mulVec_greenDefectVec (m : ℕ) {s : Fin (m + 1) → ZMod 2}
    (hs : ∑ j : Fin (m + 1), s j = 0) :
    (repetitionParityCheck m)ᵀ *ᵥ greenDefectVec m s = s := by
  ext j
  rw [repMat_transpose_eq_add, Matrix.add_mulVec, Pi.add_apply,
    repLower0_mulVec_apply, repLower1_mulVec_apply]
  by_cases h0 : j.1 = 0
  · have hlt : ¬ 0 < j.1 := by omega
    simp only [hlt, ↓reduceDIte, add_zero]
    by_cases hm : j.1 < m
    · simp only [hm, ↓reduceDIte, greenDefectVec]
      have hfilt : (Finset.univ.filter fun k : Fin (m + 1) ↦ k.1 ≤ j.1) = {j} := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
        omega
      rw [hfilt, Finset.sum_singleton]
    · simp only [hm, ↓reduceDIte]
      have hm0 : m = 0 := by omega
      subst hm0
      have hsing : (Finset.univ : Finset (Fin 1)) = {j} := by
        ext k; simp [Fin.ext_iff]
      rw [hsing, Finset.sum_singleton] at hs
      exact hs.symm
  · have hpos : 0 < j.1 := by omega
    simp only [hpos, ↓reduceDIte]
    by_cases hm : j.1 < m
    · simp only [hm, ↓reduceDIte, greenDefectVec]
      have hsplit :
          (Finset.univ.filter fun k : Fin (m + 1) ↦ k.1 ≤ j.1) =
            insert j (Finset.univ.filter fun k : Fin (m + 1) ↦ k.1 ≤ j.1 - 1) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnot : j ∉ Finset.univ.filter fun k : Fin (m + 1) ↦ k.1 ≤ j.1 - 1 := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
        omega
      rw [hsplit, Finset.sum_insert hnot, add_assoc, zmod2_add_self, add_zero]
    · simp only [hm, ↓reduceDIte, zero_add, greenDefectVec]
      have hjm : j.1 = m := by omega
      have hsplit :
          (Finset.univ : Finset (Fin (m + 1))) =
            insert j (Finset.univ.filter fun k : Fin (m + 1) ↦ k.1 ≤ j.1 - 1) := by
        ext k
        have hk := k.isLt
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, Fin.ext_iff,
          true_iff]
        omega
      have hnot : j ∉ Finset.univ.filter fun k : Fin (m + 1) ↦ k.1 ≤ j.1 - 1 := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
        omega
      rw [hsplit, Finset.sum_insert hnot] at hs
      have hadd := congrArg (s j + ·) hs
      rw [← add_assoc, zmod2_add_self, zero_add, add_zero] at hadd
      exact hadd

/-- `(repetitionParityCheck m)ᵀ` has trivial kernel (`mulVec` is injective). -/
theorem repMat_transpose_mulVec_eq_zero_iff (m : ℕ) (u : Fin m → ZMod 2) :
    (repetitionParityCheck m)ᵀ *ᵥ u = 0 ↔ u = 0 := by
  constructor
  · intro hu
    ext ⟨k, hk⟩
    induction k with
    | zero =>
      have h0 := congrFun hu ⟨0, by omega⟩
      rw [repMat_transpose_eq_add, Matrix.add_mulVec, Pi.add_apply,
        repLower0_mulVec_apply, repLower1_mulVec_apply] at h0
      simpa [hk] using h0
    | succ k ih =>
      have h1 := congrFun hu ⟨k + 1, by omega⟩
      rw [repMat_transpose_eq_add, Matrix.add_mulVec, Pi.add_apply,
        repLower0_mulVec_apply, repLower1_mulVec_apply] at h1
      have hprev : u ⟨k, by omega⟩ = 0 := ih (by omega)
      simp only [hk, ↓reduceDIte, Nat.succ_pos, Nat.add_sub_cancel, hprev, add_zero] at h1
      exact h1
  · rintro rfl; simp

/-- Key green-defect matrix identity:
`R_mᵀ * diag(g) * L₀ᵀ + L₁ * diag(g) * R_m = diag(R_mᵀ *ᵥ g)`. -/
theorem repMat_transpose_split_mul_diag (m : ℕ) (g : Fin m → ZMod 2)
    (j₁ j₂ : Fin (m + 1)) :
    ((repetitionParityCheck m)ᵀ * Matrix.diagonal g * (repLower0 m)ᵀ +
      repLower1 m * Matrix.diagonal g * repetitionParityCheck m) j₁ j₂ =
      if j₁ = j₂ then ((repetitionParityCheck m)ᵀ *ᵥ g) j₁ else 0 := by
  have h1 :
      (repetitionParityCheck m)ᵀ * Matrix.diagonal g * (repLower0 m)ᵀ +
        repLower1 m * Matrix.diagonal g * repetitionParityCheck m =
      repLower0 m * Matrix.diagonal g * (repLower0 m)ᵀ +
        repLower1 m * Matrix.diagonal g * (repLower1 m)ᵀ := by
    have htr : repetitionParityCheck m = (repLower0 m)ᵀ + (repLower1 m)ᵀ := by
      rw [← Matrix.transpose_add, ← repMat_transpose_eq_add, Matrix.transpose_transpose]
    rw [repMat_transpose_eq_add, htr]
    simp only [Matrix.add_mul, Matrix.mul_add]
    ext a b
    simp only [Matrix.add_apply]
    set x := (repLower1 m * Matrix.diagonal g * (repLower0 m)ᵀ) a b
    calc
      (repLower0 m * Matrix.diagonal g * (repLower0 m)ᵀ) a b + x +
          (x + (repLower1 m * Matrix.diagonal g * (repLower1 m)ᵀ) a b)
        = (repLower0 m * Matrix.diagonal g * (repLower0 m)ᵀ) a b + (x + x) +
            (repLower1 m * Matrix.diagonal g * (repLower1 m)ᵀ) a b := by ring
      _ = (repLower0 m * Matrix.diagonal g * (repLower0 m)ᵀ) a b +
            (repLower1 m * Matrix.diagonal g * (repLower1 m)ᵀ) a b := by
          rw [zmod2_add_self, add_zero]
  rw [h1, Matrix.add_apply]
  have hL0 :
      (repLower0 m * Matrix.diagonal g * (repLower0 m)ᵀ) j₁ j₂ =
        if j₁ = j₂ then (repLower0 m *ᵥ g) j₁ else 0 := by
    rw [repLower0_mulVec_apply]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, repLower0,
      Matrix.of_apply, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    by_cases heq : j₁ = j₂
    · subst heq
      simp only [↓reduceIte]
      by_cases hlt : j₁.1 < m
      · simp only [hlt, ↓reduceDIte]
        rw [Finset.sum_eq_single (⟨j₁.1, hlt⟩ : Fin m)]
        · simp
        · intro i _ hne
          have hv : j₁.1 ≠ i.1 := fun h ↦ hne (Fin.ext h.symm)
          simp [hv]
        · intro habs; exact (habs (Finset.mem_univ _)).elim
      · simp only [hlt, ↓reduceDIte]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hv : j₁.1 ≠ i.1 := by omega
        simp [hv]
    · simp only [heq, ↓reduceIte]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases h1 : j₁.1 = i.1
      · have h2 : j₂.1 ≠ i.1 := fun h ↦ heq (Fin.ext (h1.trans h.symm))
        simp [h2]
      · simp [h1]
  have hL1 :
      (repLower1 m * Matrix.diagonal g * (repLower1 m)ᵀ) j₁ j₂ =
        if j₁ = j₂ then (repLower1 m *ᵥ g) j₁ else 0 := by
    rw [repLower1_mulVec_apply]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, repLower1,
      Matrix.of_apply, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    by_cases heq : j₁ = j₂
    · subst heq
      simp only [↓reduceIte]
      by_cases hpos : 0 < j₁.1
      · simp only [hpos, ↓reduceDIte]
        let i₀ : Fin m := ⟨j₁.1 - 1, by omega⟩
        rw [Finset.sum_eq_single i₀]
        · have hi₀ : j₁.1 = i₀.1 + 1 := by simp only [i₀]; omega
          simp [hi₀]
        · intro i _ hne
          have hv : j₁.1 ≠ i.1 + 1 := fun h ↦ hne (Fin.ext (by simp only [i₀]; omega))
          simp [hv]
        · intro habs; exact (habs (Finset.mem_univ _)).elim
      · simp only [hpos, ↓reduceDIte]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hv : j₁.1 ≠ i.1 + 1 := by omega
        simp [hv]
    · simp only [heq, ↓reduceIte]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases h1 : j₁.1 = i.1 + 1
      · have h2 : j₂.1 ≠ i.1 + 1 := fun h ↦ heq (Fin.ext (h1.trans h.symm))
        simp [h2]
      · simp [h1]
  rw [hL0, hL1]
  by_cases heq : j₁ = j₂
  · subst heq
    simp only [↓reduceIte, repMat_transpose_eq_add, Matrix.add_mulVec, Pi.add_apply]
  · simp [heq]

/-- Every column of `repetitionParityCheck m` has Hamming weight at most `2`. -/
theorem hammingNorm_repMat_col_le_two (m : ℕ) (c : Fin (m + 1)) :
    hammingNorm ((repetitionParityCheck m).col c) ≤ 2 := by
  have hsub :
      (Finset.univ.filter fun r : Fin m ↦ (repetitionParityCheck m).col c r ≠ 0) ⊆
        (Finset.univ.filter fun r : Fin m ↦ r.1 = c.1) ∪
          (Finset.univ.filter fun r : Fin m ↦ r.1 + 1 = c.1) := by
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Matrix.col_apply,
      QuantumCoding.CSSCode.repetitionParityCheck_apply, ne_eq, ite_eq_right_iff, one_ne_zero,
      imp_false, not_not, Finset.mem_union] at hr ⊢
    rcases hr with h | h <;> [left; right] <;> omega
  have hc1 : (Finset.univ.filter fun r : Fin m ↦ r.1 = c.1).card ≤ 1 :=
    Finset.card_le_one.mpr fun a ha b hb ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact Fin.ext (ha.trans hb.symm)
  have hc2 : (Finset.univ.filter fun r : Fin m ↦ r.1 + 1 = c.1).card ≤ 1 :=
    Finset.card_le_one.mpr fun a ha b hb ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact Fin.ext (by omega)
  calc
    hammingNorm ((repetitionParityCheck m).col c)
      ≤ ((Finset.univ.filter fun r : Fin m ↦ r.1 = c.1) ∪
          (Finset.univ.filter fun r : Fin m ↦ r.1 + 1 = c.1)).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ.filter fun r : Fin m ↦ r.1 = c.1).card +
          (Finset.univ.filter fun r : Fin m ↦ r.1 + 1 = c.1).card := Finset.card_union_le _ _
    _ ≤ 1 + 1 := add_le_add hc1 hc2
    _ = 2 := rfl

/-- Reversing indices preserves `repetitionParityCheck m`. -/
theorem repMat_rev (m : ℕ) (r : Fin m) (c : Fin (m + 1)) :
    repetitionParityCheck m r.rev c.rev = repetitionParityCheck m r c := by
  simp only [QuantumCoding.CSSCode.repetitionParityCheck_apply, Fin.val_rev]
  have hr := r.isLt
  have hc := c.isLt
  have hiff : (m - c.1 = m - (r.1 + 1) ∨ m - c.1 = m - (r.1 + 1) + 1) ↔
      (c.1 = r.1 ∨ c.1 = r.1 + 1) := by omega
  simp [hiff]

/-- Reversing indices exchanges `repLower0 m` and `repLower1 m`. -/
theorem repLower0_rev (m : ℕ) (j : Fin (m + 1)) (i : Fin m) :
    repLower0 m j.rev i.rev = repLower1 m j i := by
  simp only [repLower0, repLower1, Matrix.of_apply, Fin.val_rev]
  have hj := j.isLt
  have hi := i.isLt
  have hiff : m - j.1 = m - (i.1 + 1) ↔ j.1 = i.1 + 1 := by omega
  simp [hiff]

/-- Reversing indices exchanges `repLower1 m` and `repLower0 m`. -/
theorem repLower1_rev (m : ℕ) (j : Fin (m + 1)) (i : Fin m) :
    repLower1 m j.rev i.rev = repLower0 m j i := by
  have h := repLower0_rev m j.rev i.rev
  simpa using h.symm

/-- Reversing an even-parity boundary reverses its `greenDefectVec`. -/
theorem greenDefectVec_comp_rev (m : ℕ) {s : Fin (m + 1) → ZMod 2}
    (hs : ∑ j : Fin (m + 1), s j = 0) (i : Fin m) :
    greenDefectVec m (fun j ↦ s j.rev) i = greenDefectVec m s i.rev := by
  have h1 : (repetitionParityCheck m)ᵀ *ᵥ (fun k ↦ greenDefectVec m s k.rev) =
      fun j ↦ s j.rev := by
    ext j
    have hj := congrFun (repMat_transpose_mulVec_greenDefectVec m hs) j.rev
    rw [Matrix.mulVec, dotProduct] at hj ⊢
    rw [← hj]
    refine Fintype.sum_equiv Fin.revPerm _ _ fun k ↦ ?_
    change repetitionParityCheck m k j * greenDefectVec m s k.rev =
      repetitionParityCheck m k.rev j.rev * greenDefectVec m s k.rev
    rw [repMat_rev]
  have h2 : (repetitionParityCheck m)ᵀ *ᵥ greenDefectVec m (fun j ↦ s j.rev) =
      fun j ↦ s j.rev := by
    apply repMat_transpose_mulVec_greenDefectVec m
    have := Fintype.sum_equiv Fin.revPerm (fun j ↦ s j.rev) s (fun j ↦ by simp)
    exact this.trans hs
  have hdiff : (repetitionParityCheck m)ᵀ *ᵥ
      (greenDefectVec m (fun j ↦ s j.rev) + fun k ↦ greenDefectVec m s k.rev) = 0 := by
    rw [Matrix.mulVec_add, h2, h1]
    ext j; exact zmod2_add_self _
  have h0 := congrFun ((repMat_transpose_mulVec_eq_zero_iff m _).mp hdiff) i
  simp only [Pi.add_apply, Pi.zero_apply] at h0
  have hadd := congrArg (· + greenDefectVec m s i.rev) h0
  rw [add_assoc, zmod2_add_self, add_zero, zero_add] at hadd
  exact hadd

end RepChain

/-! ### 2. Hypergraph Product Bridge and the Three Surface-Code Layer Types -/

section LayerDefs

/-- Convert a `QuantumCoding.CSSCode.hgpCode` into `InformationTheory.Coding.CSSCode`. -/
def hgpCSS {A B A' B' : Type*} [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
    [DecidableEq A] [DecidableEq B] [DecidableEq A'] [DecidableEq B']
    (H : Matrix B A (ZMod 2)) (H' : Matrix B' A' (ZMod 2)) :
    CSSCode (A × B') (B × A') ((A × A') ⊕ (B × B')) where
  hX := hgpHX H H'
  hZ := hgpHZ H H'
  orth := hgpCode_commutes H H'

/-- Qubit index type of a blue ($X$-check) $xy$-layer of dimensions `Lx × Ly`. -/
abbrev BlueQubit (Lx Ly : ℕ) :=
  (Fin (Lx + 1) × Fin Ly) ⊕ (Fin Lx × Fin (Ly + 1))

/-- $X$-check index type of a blue ($X$-check) $xy$-layer of dimensions `Lx × Ly`. -/
abbrev BlueXCheck (Lx Ly : ℕ) := Fin (Lx + 1) × Fin (Ly + 1)

/-- $Z$-check index type of a blue ($X$-check) $xy$-layer of dimensions `Lx × Ly`. -/
abbrev BlueZCheck (Lx Ly : ℕ) := Fin Lx × Fin Ly

/-- Blue ($X$-check) surface code layer with all-smooth ($m$-condensing) boundaries. -/
def blueLayerCode (Lx Ly : ℕ) : CSSCode (BlueXCheck Lx Ly) (BlueZCheck Lx Ly) (BlueQubit Lx Ly) :=
  hgpCSS (repetitionParityCheck Lx) (repetitionParityCheck Ly)ᵀ

/-- Qubit index type of a grey (data) $xz$-layer of dimensions `Lx × Lz`. -/
abbrev GreyQubit (Lx Lz : ℕ) :=
  (Fin (Lx + 1) × Fin (Lz + 1)) ⊕ (Fin Lx × Fin Lz)

/-- $X$-check index type of a grey (data) $xz$-layer of dimensions `Lx × Lz`. -/
abbrev GreyXCheck (Lx Lz : ℕ) := Fin (Lx + 1) × Fin Lz

/-- $Z$-check index type of a grey (data) $xz$-layer of dimensions `Lx × Lz`. -/
abbrev GreyZCheck (Lx Lz : ℕ) := Fin Lx × Fin (Lz + 1)

/-- Grey (data) surface code layer with standard alternating rough/smooth boundaries. -/
def greyLayerCode (Lx Lz : ℕ) : CSSCode (GreyXCheck Lx Lz) (GreyZCheck Lx Lz) (GreyQubit Lx Lz) :=
  hgpCSS (repetitionParityCheck Lx) (repetitionParityCheck Lz)

/-- Qubit index type of a red ($Z$-check) $yz$-layer of dimensions `Ly × Lz`. -/
abbrev RedQubit (Ly Lz : ℕ) :=
  (Fin Ly × Fin (Lz + 1)) ⊕ (Fin (Ly + 1) × Fin Lz)

/-- $X$-check index type of a red ($Z$-check) $yz$-layer of dimensions `Ly × Lz`. -/
abbrev RedXCheck (Ly Lz : ℕ) := Fin Ly × Fin Lz

/-- $Z$-check index type of a red ($Z$-check) $yz$-layer of dimensions `Ly × Lz`. -/
abbrev RedZCheck (Ly Lz : ℕ) := Fin (Ly + 1) × Fin (Lz + 1)

/-- Red ($Z$-check) surface code layer with all-rough ($e$-condensing) boundaries. -/
def redLayerCode (Ly Lz : ℕ) : CSSCode (RedXCheck Ly Lz) (RedZCheck Ly Lz) (RedQubit Ly Lz) :=
  hgpCSS (repetitionParityCheck Ly)ᵀ (repetitionParityCheck Lz)

@[simp] theorem blueLayerCode_hX (Lx Ly : ℕ) :
    (blueLayerCode Lx Ly).hX = hgpHX (repetitionParityCheck Lx) (repetitionParityCheck Ly)ᵀ := by
  rfl

@[simp] theorem blueLayerCode_hZ (Lx Ly : ℕ) :
    (blueLayerCode Lx Ly).hZ = hgpHZ (repetitionParityCheck Lx) (repetitionParityCheck Ly)ᵀ := by
  rfl

@[simp] theorem greyLayerCode_hX (Lx Lz : ℕ) :
    (greyLayerCode Lx Lz).hX = hgpHX (repetitionParityCheck Lx) (repetitionParityCheck Lz) := by
  rfl

@[simp] theorem greyLayerCode_hZ (Lx Lz : ℕ) :
    (greyLayerCode Lx Lz).hZ = hgpHZ (repetitionParityCheck Lx) (repetitionParityCheck Lz) := by
  rfl

@[simp] theorem redLayerCode_hX (Ly Lz : ℕ) :
    (redLayerCode Ly Lz).hX = hgpHX (repetitionParityCheck Ly)ᵀ (repetitionParityCheck Lz) := by
  rfl

@[simp] theorem redLayerCode_hZ (Ly Lz : ℕ) :
    (redLayerCode Ly Lz).hZ = hgpHZ (repetitionParityCheck Ly)ᵀ (repetitionParityCheck Lz) := by
  rfl

end LayerDefs

/-! ### 3. General Hypergraph Product Evaluation Formulas -/

section HGPApply

/-- Evaluation of `hgpHZ H H' *ᵥ e` at `(b, a')`. -/
theorem hgpHZ_mulVec_apply {A B A' B' : Type*} [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
    [DecidableEq B] [DecidableEq A']
    (H : Matrix B A (ZMod 2)) (H' : Matrix B' A' (ZMod 2))
    (e : (A × A') ⊕ (B × B') → ZMod 2) (b : B) (a' : A') :
    (hgpHZ H H' *ᵥ e) (b, a') =
      (H *ᵥ fun a ↦ e (.inl (a, a'))) b + (H'ᵀ *ᵥ fun b' ↦ e (.inr (b, b'))) a' := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Fintype.sum_prod_type]
  congr 1
  · simp only [QuantumCoding.CSSCode.hgpHZ_apply_inl, ite_mul, zero_mul, Matrix.mulVec,
      dotProduct]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_eq_single a']
    · simp
    · intro a₁ _ hne; simp [Ne.symm hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · simp only [QuantumCoding.CSSCode.hgpHZ_apply_inr, ite_mul, zero_mul, Matrix.mulVec,
      dotProduct, Matrix.transpose_apply]
    rw [Finset.sum_eq_single b]
    · simp
    · intro b₁ _ hne
      exact Finset.sum_eq_zero fun b' _ ↦ by simp [Ne.symm hne]
    · intro h; exact (h (Finset.mem_univ _)).elim

/-- Evaluation of `hgpHX H H' *ᵥ e` at `(a, b')`. -/
theorem hgpHX_mulVec_apply {A B A' B' : Type*} [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
    [DecidableEq A] [DecidableEq B']
    (H : Matrix B A (ZMod 2)) (H' : Matrix B' A' (ZMod 2))
    (e : (A × A') ⊕ (B × B') → ZMod 2) (a : A) (b' : B') :
    (hgpHX H H' *ᵥ e) (a, b') =
      (H' *ᵥ fun a' ↦ e (.inl (a, a'))) b' + (Hᵀ *ᵥ fun b ↦ e (.inr (b, b'))) a := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Fintype.sum_prod_type]
  congr 1
  · simp only [QuantumCoding.CSSCode.hgpHX_apply_inl, ite_mul, zero_mul, Matrix.mulVec,
      dotProduct]
    rw [Finset.sum_eq_single a]
    · simp
    · intro a₁ _ hne
      exact Finset.sum_eq_zero fun a' _ ↦ by simp [Ne.symm hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · simp only [QuantumCoding.CSSCode.hgpHX_apply_inr, ite_mul, zero_mul, Matrix.mulVec,
      dotProduct, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_eq_single b']
    · simp
    · intro b₁ _ hne; simp [Ne.symm hne]
    · intro h; exact (h (Finset.mem_univ _)).elim

/-- Evaluation of `u ᵥ* hgpHX H H'` on left-sector qubits `.inl (a, a')`. -/
theorem vecMul_hgpHX_inl {A B A' B' : Type*} [Fintype A] [Fintype B']
    [DecidableEq A] [DecidableEq B']
    (H : Matrix B A (ZMod 2)) (H' : Matrix B' A' (ZMod 2))
    (u : A × B' → ZMod 2) (a : A) (a' : A') :
    (u ᵥ* hgpHX H H') (.inl (a, a')) = (H'ᵀ *ᵥ fun b' ↦ u (a, b')) a' := by
  rw [Matrix.vecMul, dotProduct, Fintype.sum_prod_type, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single a]
  · refine Finset.sum_congr rfl fun b' _ ↦ ?_
    simp [QuantumCoding.CSSCode.hgpHX_apply_inl, mul_comm]
  · intro a₁ _ hne
    exact Finset.sum_eq_zero fun b' _ ↦ by simp [QuantumCoding.CSSCode.hgpHX_apply_inl, hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Evaluation of `u ᵥ* hgpHX H H'` on right-sector qubits `.inr (b, b')`. -/
theorem vecMul_hgpHX_inr {A B A' B' : Type*} [Fintype A] [Fintype B']
    [DecidableEq A] [DecidableEq B']
    (H : Matrix B A (ZMod 2)) (H' : Matrix B' A' (ZMod 2))
    (u : A × B' → ZMod 2) (b : B) (b' : B') :
    (u ᵥ* hgpHX H H') (.inr (b, b')) = (H *ᵥ fun a ↦ u (a, b')) b := by
  rw [Matrix.vecMul, dotProduct, Fintype.sum_prod_type, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single b']
  · simp [QuantumCoding.CSSCode.hgpHX_apply_inr, mul_comm]
  · intro b₁ _ hne; simp [QuantumCoding.CSSCode.hgpHX_apply_inr, hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Evaluation of `u ᵥ* hgpHZ H H'` on left-sector qubits `.inl (a, a')`. -/
theorem vecMul_hgpHZ_inl {A B A' B' : Type*} [Fintype B] [Fintype A']
    [DecidableEq B] [DecidableEq A']
    (H : Matrix B A (ZMod 2)) (H' : Matrix B' A' (ZMod 2))
    (u : B × A' → ZMod 2) (a : A) (a' : A') :
    (u ᵥ* hgpHZ H H') (.inl (a, a')) = (Hᵀ *ᵥ fun b ↦ u (b, a')) a := by
  rw [Matrix.vecMul, dotProduct, Fintype.sum_prod_type, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_eq_single a']
  · simp [QuantumCoding.CSSCode.hgpHZ_apply_inl, mul_comm]
  · intro a₁ _ hne; simp [QuantumCoding.CSSCode.hgpHZ_apply_inl, hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Evaluation of `u ᵥ* hgpHZ H H'` on right-sector qubits `.inr (b, b')`. -/
theorem vecMul_hgpHZ_inr {A B A' B' : Type*} [Fintype B] [Fintype A']
    [DecidableEq B] [DecidableEq A']
    (H : Matrix B A (ZMod 2)) (H' : Matrix B' A' (ZMod 2))
    (u : B × A' → ZMod 2) (b : B) (b' : B') :
    (u ᵥ* hgpHZ H H') (.inr (b, b')) = (H' *ᵥ fun a' ↦ u (b, a')) b' := by
  rw [Matrix.vecMul, dotProduct, Fintype.sum_prod_type, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single b]
  · refine Finset.sum_congr rfl fun a' _ ↦ ?_
    simp [QuantumCoding.CSSCode.hgpHZ_apply_inr, mul_comm]
  · intro b₁ _ hne
    exact Finset.sum_eq_zero fun a' _ ↦ by simp [QuantumCoding.CSSCode.hgpHZ_apply_inr, hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

end HGPApply

/-! ### 4. Blue Layer Homology and Cut-Weight Bound -/

section BlueLayer

/-- Evaluation of `(blueLayerCode Lx Ly).hZ *ᵥ e` at plaquette `(x, y)`. -/
theorem blueLayerCode_hZ_mulVec_apply (Lx Ly : ℕ) (e : BlueQubit Lx Ly → ZMod 2)
    (x : Fin Lx) (y : Fin Ly) :
    ((blueLayerCode Lx Ly).hZ *ᵥ e) (x, y) =
      e (.inl (x.castSucc, y)) + e (.inl (x.succ, y)) +
        (e (.inr (x, y.castSucc)) + e (.inr (x, y.succ))) := by
  rw [blueLayerCode_hZ, hgpHZ_mulVec_apply, Matrix.transpose_transpose,
    repMat_mulVec_apply, repMat_mulVec_apply]

/-- Evaluation of `u ᵥ* (blueLayerCode Lx Ly).hX` on vertical qubits `.inl (x, y)`. -/
theorem blueLayerCode_vecMul_hX_inl (Lx Ly : ℕ) (u : BlueXCheck Lx Ly → ZMod 2)
    (x : Fin (Lx + 1)) (y : Fin Ly) :
    (u ᵥ* (blueLayerCode Lx Ly).hX) (.inl (x, y)) =
      u (x, y.castSucc) + u (x, y.succ) := by
  rw [blueLayerCode_hX, vecMul_hgpHX_inl, Matrix.transpose_transpose, repMat_mulVec_apply]

/-- Evaluation of `u ᵥ* (blueLayerCode Lx Ly).hX` on horizontal qubits `.inr (x, y)`. -/
theorem blueLayerCode_vecMul_hX_inr (Lx Ly : ℕ) (u : BlueXCheck Lx Ly → ZMod 2)
    (x : Fin Lx) (y : Fin (Ly + 1)) :
    (u ᵥ* (blueLayerCode Lx Ly).hX) (.inr (x, y)) =
      u (x.castSucc, y) + u (x.succ, y) := by
  rw [blueLayerCode_hX, vecMul_hgpHX_inr, repMat_mulVec_apply]

/-- Every $Z$-syndrome on a blue layer is realized by an $X$-operator on that layer. -/
theorem blueLayerCode_hZ_surjective (Lx Ly : ℕ) (s : BlueZCheck Lx Ly → ZMod 2) :
    ∃ e : BlueQubit Lx Ly → ZMod 2, (blueLayerCode Lx Ly).hZ *ᵥ e = s := by
  refine ⟨Sum.elim (fun p ↦ repRightInv Lx (fun x ↦ s (x, p.2)) p.1) (fun _ ↦ 0), ?_⟩
  ext ⟨x, y⟩
  rw [blueLayerCode_hZ, hgpHZ_mulVec_apply, Matrix.transpose_transpose]
  simp only [Sum.elim_inl, Sum.elim_inr]
  have h1 := congrFun (repMat_mulVec_repRightInv Lx (fun x' ↦ s (x', y))) x
  have h2 : (repetitionParityCheck Ly *ᵥ (0 : Fin (Ly + 1) → ZMod 2)) y = 0 := by simp
  change (repetitionParityCheck Lx *ᵥ repRightInv Lx fun x' ↦ s (x', y)) x +
    (repetitionParityCheck Ly *ᵥ (0 : Fin (Ly + 1) → ZMod 2)) y = s (x, y)
  rw [h1, h2, add_zero]

/-- Exact $X$-homology on a blue layer: `hZ *ᵥ e = 0` iff `e ∈ hX.generatedBy`. -/
theorem blueLayerCode_ker_hZ_iff (Lx Ly : ℕ) (e : BlueQubit Lx Ly → ZMod 2) :
    (blueLayerCode Lx Ly).hZ *ᵥ e = 0 ↔ e ∈ (blueLayerCode Lx Ly).hX.generatedBy := by
  constructor
  · intro he
    rw [Matrix.mem_generatedBy_iff]
    let u : BlueXCheck Lx Ly → ZMod 2 := fun p ↦
      (∑ x ∈ Finset.univ.filter fun x : Fin Lx ↦ x.1 < p.1.1, e (.inr (x, 0))) +
        (∑ y ∈ Finset.univ.filter fun y : Fin Ly ↦ y.1 < p.2.1, e (.inl (p.1, y)))
    refine ⟨u, ?_⟩
    funext q
    rcases q with ⟨x, y⟩ | ⟨x, y⟩
    · rw [blueLayerCode_vecMul_hX_inl]
      simp only [u, Fin.val_castSucc, Fin.val_succ]
      have hsplit :
          (Finset.univ.filter fun k : Fin Ly ↦ k.1 < y.1 + 1) =
            insert y (Finset.univ.filter fun k : Fin Ly ↦ k.1 < y.1) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnot : y ∉ Finset.univ.filter fun k : Fin Ly ↦ k.1 < y.1 := by simp
      rw [hsplit, Finset.sum_insert hnot]
      set a := ∑ k ∈ Finset.univ.filter fun k : Fin Lx ↦ k.1 < x.1, e (.inr (k, 0))
      set b := ∑ k ∈ Finset.univ.filter fun k : Fin Ly ↦ k.1 < y.1, e (.inl (x, k))
      calc
        a + b + (a + (e (.inl (x, y)) + b))
          = (a + a) + (b + b) + e (.inl (x, y)) := by ring
        _ = e (.inl (x, y)) := by rw [zmod2_add_self, zmod2_add_self, zero_add, zero_add]
    · rw [blueLayerCode_vecMul_hX_inr]
      rcases y with ⟨k, hk⟩
      induction k with
      | zero =>
        simp only [u, Fin.val_castSucc, Fin.val_succ]
        have hlt0 : ∀ y' : Fin Ly, ¬ y'.1 < 0 := fun _ ↦ Nat.not_lt_zero _
        simp only [hlt0, Finset.filter_false, Finset.sum_empty, add_zero]
        have hsplit :
            (Finset.univ.filter fun t : Fin Lx ↦ t.1 < x.1 + 1) =
              insert x (Finset.univ.filter fun t : Fin Lx ↦ t.1 < x.1) := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          omega
        have hnot : x ∉ Finset.univ.filter fun t : Fin Lx ↦ t.1 < x.1 := by simp
        rw [hsplit, Finset.sum_insert hnot]
        set a := ∑ t ∈ Finset.univ.filter fun t : Fin Lx ↦ t.1 < x.1, e (.inr (t, 0))
        calc
          a + (e (.inr (x, 0)) + a) = (a + a) + e (.inr (x, 0)) := by ring
          _ = e (.inr (x, 0)) := by rw [zmod2_add_self, zero_add]
      | succ k ih =>
        let yk : Fin Ly := ⟨k, by omega⟩
        have hprev : u (x.castSucc, yk.castSucc) + u (x.succ, yk.castSucc) =
            e (.inr (x, yk.castSucc)) := ih (by omega)
        have hplaq := congrFun he (x, yk)
        rw [blueLayerCode_hZ_mulVec_apply, Pi.zero_apply] at hplaq
        have hvert1 : u (x.castSucc, yk.succ) =
            u (x.castSucc, yk.castSucc) + e (.inl (x.castSucc, yk)) := by
          have hv : u (x.castSucc, yk.castSucc) + u (x.castSucc, yk.succ) =
              e (.inl (x.castSucc, yk)) := by
            simp only [u, Fin.val_castSucc, Fin.val_succ]
            have hsplit :
                (Finset.univ.filter fun t : Fin Ly ↦ t.1 < k + 1) =
                  insert yk (Finset.univ.filter fun t : Fin Ly ↦ t.1 < k) := by
              ext t
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Fin.ext_iff, yk]
              omega
            have hnot : yk ∉ Finset.univ.filter fun t : Fin Ly ↦ t.1 < k := by simp [yk]
            rw [hsplit, Finset.sum_insert hnot]
            set a := ∑ t ∈ Finset.univ.filter fun t : Fin Lx ↦ t.1 < x.1, e (.inr (t, 0))
            set b := ∑ t ∈ Finset.univ.filter fun t : Fin Ly ↦ t.1 < k, e (.inl (x.castSucc, t))
            calc
              a + b + (a + (e (.inl (x.castSucc, yk)) + b))
                = (a + a) + (b + b) + e (.inl (x.castSucc, yk)) := by ring
              _ = e (.inl (x.castSucc, yk)) := by
                  rw [zmod2_add_self, zmod2_add_self, zero_add, zero_add]
          have := congrArg (u (x.castSucc, yk.castSucc) + ·) hv
          rw [← add_assoc, zmod2_add_self, zero_add] at this
          exact this
        have hvert2 : u (x.succ, yk.succ) =
            u (x.succ, yk.castSucc) + e (.inl (x.succ, yk)) := by
          have hv : u (x.succ, yk.castSucc) + u (x.succ, yk.succ) =
              e (.inl (x.succ, yk)) := by
            simp only [u, Fin.val_castSucc, Fin.val_succ]
            have hsplit :
                (Finset.univ.filter fun t : Fin Ly ↦ t.1 < k + 1) =
                  insert yk (Finset.univ.filter fun t : Fin Ly ↦ t.1 < k) := by
              ext t
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Fin.ext_iff, yk]
              omega
            have hnot : yk ∉ Finset.univ.filter fun t : Fin Ly ↦ t.1 < k := by simp [yk]
            rw [hsplit, Finset.sum_insert hnot]
            set a := ∑ t ∈ Finset.univ.filter fun t : Fin Lx ↦ t.1 < x.1 + 1, e (.inr (t, 0))
            set b := ∑ t ∈ Finset.univ.filter fun t : Fin Ly ↦ t.1 < k, e (.inl (x.succ, t))
            calc
              a + b + (a + (e (.inl (x.succ, yk)) + b))
                = (a + a) + (b + b) + e (.inl (x.succ, yk)) := by ring
              _ = e (.inl (x.succ, yk)) := by
                  rw [zmod2_add_self, zmod2_add_self, zero_add, zero_add]
          have := congrArg (u (x.succ, yk.castSucc) + ·) hv
          rw [← add_assoc, zmod2_add_self, zero_add] at this
          exact this
        have hsucc_eq : (⟨k + 1, hk⟩ : Fin (Ly + 1)) = yk.succ := rfl
        rw [hsucc_eq, hvert1, hvert2]
        have hsum :
            u (x.castSucc, yk.castSucc) + e (.inl (x.castSucc, yk)) +
              (u (x.succ, yk.castSucc) + e (.inl (x.succ, yk))) =
            (u (x.castSucc, yk.castSucc) + u (x.succ, yk.castSucc)) +
              (e (.inl (x.castSucc, yk)) + e (.inl (x.succ, yk))) := by ring
        rw [hsum, hprev]
        have hmove := congrArg (· + e (.inr (x, yk.succ))) hplaq
        rw [zero_add] at hmove
        have hre :
            e (.inl (x.castSucc, yk)) + e (.inl (x.succ, yk)) +
              (e (.inr (x, yk.castSucc)) + e (.inr (x, yk.succ))) + e (.inr (x, yk.succ)) =
            e (.inr (x, yk.castSucc)) +
              (e (.inl (x.castSucc, yk)) + e (.inl (x.succ, yk))) := by
          calc
            e (.inl (x.castSucc, yk)) + e (.inl (x.succ, yk)) +
                (e (.inr (x, yk.castSucc)) + e (.inr (x, yk.succ))) + e (.inr (x, yk.succ))
              = e (.inr (x, yk.castSucc)) +
                  (e (.inl (x.castSucc, yk)) + e (.inl (x.succ, yk))) +
                  (e (.inr (x, yk.succ)) + e (.inr (x, yk.succ))) := by ring
            _ = e (.inr (x, yk.castSucc)) +
                  (e (.inl (x.castSucc, yk)) + e (.inl (x.succ, yk))) := by
                rw [zmod2_add_self, add_zero]
        rw [← hre, hmove]
  · intro he
    have horth : (blueLayerCode Lx Ly).hZ * (blueLayerCode Lx Ly).hXᵀ = 0 := by
      simpa using (blueLayerCode Lx Ly).swapXZ.orth
    exact Matrix.mem_checkedBy_iff.mp ((Matrix.generatedBy_le_checkedBy_iff.mpr horth) he)

/-- A blue $X$-check vector `u` satisfies `u ᵥ* hX = 0` iff `u` is constant across the grid. -/
theorem blueLayerCode_vecMul_hX_eq_zero_iff (Lx Ly : ℕ) (u : BlueXCheck Lx Ly → ZMod 2) :
    u ᵥ* (blueLayerCode Lx Ly).hX = 0 ↔ ∀ x y, u (x, y) = u (0, 0) := by
  constructor
  · intro hu x y
    have hcol : ∀ x' y', u (x', y') = u (x', 0) := fun x' ↦
      (repMat_mulVec_eq_zero_iff Ly (fun y' ↦ u (x', y'))).mp (by
        ext y'
        have := congrFun hu (.inl (x', y'))
        rw [blueLayerCode_vecMul_hX_inl, Pi.zero_apply] at this
        simpa [repMat_mulVec_apply] using this)
    have hrow : ∀ x', u (x', 0) = u (0, 0) :=
      (repMat_mulVec_eq_zero_iff Lx (fun x' ↦ u (x', 0))).mp (by
        ext x'
        have := congrFun hu (.inr (x', 0))
        rw [blueLayerCode_vecMul_hX_inr, Pi.zero_apply] at this
        simpa [repMat_mulVec_apply] using this)
    rw [hcol x y, hrow x]
  · intro hconst
    funext q
    rcases q with ⟨x, y⟩ | ⟨x, y⟩
    · rw [blueLayerCode_vecMul_hX_inl, hconst x y.castSucc, hconst x y.succ, zmod2_add_self]; rfl
    · rw [blueLayerCode_vecMul_hX_inr, hconst x.castSucc y, hconst x.succ y, zmod2_add_self]; rfl

/-- Blue layers encode `0` logical qubits. -/
theorem blueLayerCode_numLogicalQubits (Lx Ly : ℕ) :
    (blueLayerCode Lx Ly).toStabilizerCode.numLogicalQubits = 0 := by
  rw [(blueLayerCode Lx Ly).numLogicalQubits_toStabilizerCode]
  have hEq : (blueLayerCode Lx Ly).hX.generatedBy = (blueLayerCode Lx Ly).hZ.checkedBy := by
    ext e
    rw [Matrix.mem_checkedBy_iff]
    exact (blueLayerCode_ker_hZ_iff Lx Ly e).symm
  have hrk := congrArg (fun S : TauCeti.LinearCode (ZMod 2) (BlueQubit Lx Ly) ↦
    Module.finrank (ZMod 2) S) hEq
  rw [Matrix.finrank_generatedBy, Matrix.finrank_checkedBy] at hrk
  omega

/-- **Blue-layer cut-weight bound** (used in Lemma 2): if `u ᵥ* hX` has Hamming weight strictly
less than `min (Lx + 1) (Ly + 1)`, there is a global offset `c : ZMod 2` such that on every row
`y`, at most `hammingNorm (u ᵥ* hX)` columns `x` satisfy `u (x, y) + c ≠ 0`. -/
theorem blueLayerCode_cut_weight_bound (Lx Ly : ℕ) (u : BlueXCheck Lx Ly → ZMod 2)
    (hwt : hammingNorm (u ᵥ* (blueLayerCode Lx Ly).hX) < min (Lx + 1) (Ly + 1)) :
    ∃ c : ZMod 2, ∀ y : Fin (Ly + 1),
      (Finset.univ.filter fun x : Fin (Lx + 1) ↦ u (x, y) + c ≠ 0).card ≤
        hammingNorm (u ᵥ* (blueLayerCode Lx Ly).hX) := by
  let cut := u ᵥ* (blueLayerCode Lx Ly).hX
  let dirtyCols : Finset (Fin (Lx + 1)) :=
    Finset.univ.filter fun x : Fin (Lx + 1) ↦ ∃ y : Fin Ly, cut (.inl (x, y)) ≠ 0
  have hdirty_le : dirtyCols.card ≤ hammingNorm cut := by
    have hmap : ∀ x ∈ dirtyCols, ∃ y : Fin Ly, cut (.inl (x, y)) ≠ 0 :=
      fun x hx ↦ (Finset.mem_filter.mp hx).2
    classical
    choose fy hfy using hmap
    by_cases hLy : Ly = 0
    · subst hLy
      have hemp : dirtyCols = ∅ := by
        ext x; simp [dirtyCols]
      simp [hemp]
    · have hpos : 0 < Ly := Nat.pos_of_ne_zero hLy
      let g : Fin (Lx + 1) → BlueQubit Lx Ly := fun x ↦
        if hx : x ∈ dirtyCols then .inl (x, fy x hx) else .inl (x, ⟨0, hpos⟩)
      have hmaps : Set.MapsTo g (dirtyCols : Set (Fin (Lx + 1)))
          ((Finset.univ.filter fun q : BlueQubit Lx Ly ↦ cut q ≠ 0) : Set (BlueQubit Lx Ly)) := by
        intro x hx
        have hx' : x ∈ dirtyCols := Finset.mem_coe.mp hx
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, g, hx',
          ↓reduceDIte]
        exact hfy x hx'
      have hginj : Set.InjOn g (dirtyCols : Set (Fin (Lx + 1))) := by
        intro a ha b hb hab
        simp only [Finset.mem_coe] at ha hb
        simp only [g, ha, hb, ↓reduceDIte, Sum.inl.injEq, Prod.mk.injEq] at hab
        exact hab.1
      simpa [hammingNorm] using Finset.card_le_card_of_injOn g hmaps hginj
  have hlt_x : dirtyCols.card < Fintype.card (Fin (Lx + 1)) := by
    rw [Fintype.card_fin]
    exact lt_of_le_of_lt hdirty_le (lt_of_lt_of_le hwt (min_le_left _ _))
  have hex_clean : ∃ x₀ : Fin (Lx + 1), x₀ ∉ dirtyCols := by
    by_contra hall
    push Not at hall
    have huniv : dirtyCols = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
    rw [huniv, Finset.card_univ] at hlt_x
    exact lt_irrefl _ hlt_x
  obtain ⟨x₀, hx₀⟩ := hex_clean
  have hclean_const : ∀ x : Fin (Lx + 1), x ∉ dirtyCols → ∀ y : Fin (Ly + 1), u (x, y) = u (x, 0) :=
    fun x hx ↦ (repMat_mulVec_eq_zero_iff Ly (fun y ↦ u (x, y))).mp (by
      ext y
      have hnot : ¬ cut (.inl (x, y)) ≠ 0 := fun hne ↦
        hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, y, hne⟩)
      push Not at hnot
      rw [repMat_mulVec_apply, Pi.zero_apply, ← blueLayerCode_vecMul_hX_inl Lx Ly u x y]
      exact hnot)
  refine ⟨u (x₀, 0), fun y ↦ ?_⟩
  have hsub : (Finset.univ.filter fun x : Fin (Lx + 1) ↦ u (x, y) + u (x₀, 0) ≠ 0) ⊆ dirtyCols := by
    intro x hx
    by_contra hclean
    have hux : u (x, y) = u (x, 0) := hclean_const x hclean y
    have hne : u (x, 0) ≠ u (x₀, 0) := by
      have hmem := (Finset.mem_filter.mp hx).2
      rw [hux] at hmem
      intro heq
      rw [heq, zmod2_add_self] at hmem
      exact hmem rfl
    have hrow_cut : ∀ y' : Fin (Ly + 1), ∃ x' : Fin Lx, cut (.inr (x', y')) ≠ 0 := by
      intro y'
      by_contra hno
      push Not at hno
      have hconst := (repMat_mulVec_eq_zero_iff Lx (fun x' ↦ u (x', y'))).mp (by
        ext x'
        rw [repMat_mulVec_apply, Pi.zero_apply, ← blueLayerCode_vecMul_hX_inr Lx Ly u x' y']
        exact hno x')
      have heq : u (x, y') = u (x₀, y') := (hconst x).trans (hconst x₀).symm
      rw [hclean_const x hclean y', hclean_const x₀ hx₀ y'] at heq
      exact hne heq
    classical
    choose fx hfx using hrow_cut
    have hle_y : Ly + 1 ≤ hammingNorm cut := by
      have hmaps : Set.MapsTo (fun y' : Fin (Ly + 1) ↦ (Sum.inr (fx y', y') : BlueQubit Lx Ly))
          ((Finset.univ : Finset (Fin (Ly + 1))) : Set (Fin (Ly + 1)))
          ((Finset.univ.filter fun q : BlueQubit Lx Ly ↦ cut q ≠ 0) : Set (BlueQubit Lx Ly)) := by
        intro y' _
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hfx y'
      have hinj : Set.InjOn (fun y' : Fin (Ly + 1) ↦ (Sum.inr (fx y', y') : BlueQubit Lx Ly))
          ((Finset.univ : Finset (Fin (Ly + 1))) : Set (Fin (Ly + 1))) := by
        intro a _ b _ hab
        simp only [Sum.inr.injEq, Prod.mk.injEq] at hab
        exact hab.2
      have hcard := Finset.card_le_card_of_injOn _ hmaps hinj
      simpa [hammingNorm] using hcard
    have hlt_y : hammingNorm cut < Ly + 1 := lt_of_lt_of_le hwt (min_le_right _ _)
    omega
  exact (Finset.card_le_card hsub).trans hdirty_le

end BlueLayer

/-! ### 5. Grey Layer Homology, Logical Sector, and Distance Lower Bound -/

section GreyLayer

/-- Evaluation of `(greyLayerCode Lx Lz).hZ *ᵥ e` at `(x, z)`. -/
theorem greyLayerCode_hZ_mulVec_apply (Lx Lz : ℕ) (e : GreyQubit Lx Lz → ZMod 2)
    (x : Fin Lx) (z : Fin (Lz + 1)) :
    ((greyLayerCode Lx Lz).hZ *ᵥ e) (x, z) =
      e (.inl (x.castSucc, z)) + e (.inl (x.succ, z)) +
        ((repetitionParityCheck Lz)ᵀ *ᵥ fun z' ↦ e (.inr (x, z'))) z := by
  rw [greyLayerCode_hZ, hgpHZ_mulVec_apply, repMat_mulVec_apply]

/-- Evaluation of `u ᵥ* (greyLayerCode Lx Lz).hX` on `.inl (x, z)`. -/
theorem greyLayerCode_vecMul_hX_inl (Lx Lz : ℕ) (u : GreyXCheck Lx Lz → ZMod 2)
    (x : Fin (Lx + 1)) (z : Fin (Lz + 1)) :
    (u ᵥ* (greyLayerCode Lx Lz).hX) (.inl (x, z)) =
      ((repetitionParityCheck Lz)ᵀ *ᵥ fun z' ↦ u (x, z')) z := by
  rw [greyLayerCode_hX, vecMul_hgpHX_inl]

/-- Evaluation of `u ᵥ* (greyLayerCode Lx Lz).hX` on `.inr (x, z)`. -/
theorem greyLayerCode_vecMul_hX_inr (Lx Lz : ℕ) (u : GreyXCheck Lx Lz → ZMod 2)
    (x : Fin Lx) (z : Fin Lz) :
    (u ᵥ* (greyLayerCode Lx Lz).hX) (.inr (x, z)) =
      u (x.castSucc, z) + u (x.succ, z) := by
  rw [greyLayerCode_hX, vecMul_hgpHX_inr, repMat_mulVec_apply]

/-- Every $Z$-syndrome on a grey layer is realized by an $X$-operator on that layer. -/
theorem greyLayerCode_hZ_surjective (Lx Lz : ℕ) (s : GreyZCheck Lx Lz → ZMod 2) :
    ∃ e : GreyQubit Lx Lz → ZMod 2, (greyLayerCode Lx Lz).hZ *ᵥ e = s := by
  refine ⟨Sum.elim (fun p ↦ repRightInv Lx (fun x ↦ s (x, p.2)) p.1) (fun _ ↦ 0), ?_⟩
  ext ⟨x, z⟩
  rw [greyLayerCode_hZ, hgpHZ_mulVec_apply]
  simp only [Sum.elim_inl, Sum.elim_inr]
  have h1 := congrFun (repMat_mulVec_repRightInv Lx (fun x' ↦ s (x', z))) x
  have h2 : ((repetitionParityCheck Lz)ᵀ *ᵥ (0 : Fin Lz → ZMod 2)) z = 0 := by simp
  change (repetitionParityCheck Lx *ᵥ repRightInv Lx fun x' ↦ s (x', z)) x +
    ((repetitionParityCheck Lz)ᵀ *ᵥ (0 : Fin Lz → ZMod 2)) z = s (x, z)
  rw [h1, h2, add_zero]

/-- Every $X$-syndrome on a grey layer is realized by a $Z$-operator on that layer. -/
theorem greyLayerCode_hX_surjective (Lx Lz : ℕ) (s : GreyXCheck Lx Lz → ZMod 2) :
    ∃ e : GreyQubit Lx Lz → ZMod 2, (greyLayerCode Lx Lz).hX *ᵥ e = s := by
  refine ⟨Sum.elim (fun p ↦ repRightInv Lz (fun z ↦ s (p.1, z)) p.2) (fun _ ↦ 0), ?_⟩
  ext ⟨x, z⟩
  rw [greyLayerCode_hX, hgpHX_mulVec_apply]
  simp only [Sum.elim_inl, Sum.elim_inr]
  have h1 := congrFun (repMat_mulVec_repRightInv Lz (fun z' ↦ s (x, z'))) z
  have h2 : ((repetitionParityCheck Lx)ᵀ *ᵥ (0 : Fin Lx → ZMod 2)) x = 0 := by simp
  change (repetitionParityCheck Lz *ᵥ repRightInv Lz fun z' ↦ s (x, z')) z +
    ((repetitionParityCheck Lx)ᵀ *ᵥ (0 : Fin Lx → ZMod 2)) x = s (x, z)
  rw [h1, h2, add_zero]

/-- Canonical logical $X$-representative on a grey layer: horizontal line at `z = 0`. -/
def greyLogicalXRep (Lx Lz : ℕ) : GreyQubit Lx Lz → ZMod 2
  | .inl (_, z) => if z = 0 then 1 else 0
  | .inr _ => 0

/-- Logical $X$-sector parity functional on a grey layer: vertical slice parity at `x = 0`. -/
def greyLogicalXParity {Lx Lz : ℕ} (e : GreyQubit Lx Lz → ZMod 2) : ZMod 2 :=
  ∑ z : Fin (Lz + 1), e (.inl (0, z))

/-- Evaluation of `greyLogicalXParity` as the vertical slice sum at `x = 0`. -/
theorem greyLogicalXParity_eq {Lx Lz : ℕ} (e : GreyQubit Lx Lz → ZMod 2) :
    greyLogicalXParity e = ∑ z : Fin (Lz + 1), e (.inl (0, z)) := by
  rfl

/-- `greyLogicalXParity` is additive. -/
theorem greyLogicalXParity_add {Lx Lz : ℕ} (e₁ e₂ : GreyQubit Lx Lz → ZMod 2) :
    greyLogicalXParity (e₁ + e₂) = greyLogicalXParity e₁ + greyLogicalXParity e₂ := by
  simp [greyLogicalXParity, Finset.sum_add_distrib]

/-- `greyLogicalXParity 0 = 0`. -/
@[simp] theorem greyLogicalXParity_zero (Lx Lz : ℕ) :
    greyLogicalXParity (0 : GreyQubit Lx Lz → ZMod 2) = 0 := by
  simp [greyLogicalXParity]

/-- `greyLogicalXRep` has zero grey $Z$-syndrome. -/
theorem greyLayerCode_hZ_mulVec_logicalXRep (Lx Lz : ℕ) :
    (greyLayerCode Lx Lz).hZ *ᵥ greyLogicalXRep Lx Lz = 0 := by
  ext ⟨x, z⟩
  rw [greyLayerCode_hZ_mulVec_apply]
  have h2 : ((repetitionParityCheck Lz)ᵀ *ᵥ (0 : Fin Lz → ZMod 2)) z = 0 := by simp
  change greyLogicalXRep Lx Lz (.inl (x.castSucc, z)) +
    greyLogicalXRep Lx Lz (.inl (x.succ, z)) +
    ((repetitionParityCheck Lz)ᵀ *ᵥ (0 : Fin Lz → ZMod 2)) z = 0
  simp [greyLogicalXRep, h2, zmod2_add_self]

/-- `greyLogicalXRep` has nontrivial logical $X$-sector `1`. -/
@[simp] theorem greyLogicalXParity_logicalXRep (Lx Lz : ℕ) :
    greyLogicalXParity (greyLogicalXRep Lx Lz) = 1 := by
  simp only [greyLogicalXParity, greyLogicalXRep]
  rw [Finset.sum_eq_single (0 : Fin (Lz + 1))]
  · simp
  · intro z _ hz; simp [hz]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- For any `e ∈ ker (greyLayerCode.hZ)`, every vertical slice `x` has the same parity
`greyLogicalXParity e`. -/
theorem greyLayerCode_slice_parity_eq {Lx Lz : ℕ} {e : GreyQubit Lx Lz → ZMod 2}
    (he : (greyLayerCode Lx Lz).hZ *ᵥ e = 0) (x : Fin (Lx + 1)) :
    ∑ z : Fin (Lz + 1), e (.inl (x, z)) = greyLogicalXParity e := by
  rcases x with ⟨k, hk⟩
  induction k with
  | zero => rfl
  | succ k ih =>
    have hsum : ∑ z : Fin (Lz + 1),
        ((greyLayerCode Lx Lz).hZ *ᵥ e) (⟨k, by omega⟩, z) = 0 := by
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      exact congrFun he (⟨k, by omega⟩, z)
    simp_rw [greyLayerCode_hZ_mulVec_apply, Finset.sum_add_distrib] at hsum
    rw [sum_repMat_transpose_mulVec, add_zero] at hsum
    have hcast : (⟨k, by omega⟩ : Fin Lx).castSucc = ⟨k, by omega⟩ := rfl
    have hsucc : (⟨k, by omega⟩ : Fin Lx).succ = ⟨k + 1, hk⟩ := rfl
    rw [hcast, hsucc, ih (by omega)] at hsum
    have hadd := congrArg (greyLogicalXParity e + ·) hsum
    rw [← add_assoc, zmod2_add_self, zero_add, add_zero] at hadd
    exact hadd

/-- Every grey $X$-stabilizer has trivial parity on every vertical slice `x`. -/
theorem greyLayerCode_slice_parity_vecMul_hX (Lx Lz : ℕ) (u : GreyXCheck Lx Lz → ZMod 2)
    (x : Fin (Lx + 1)) :
    ∑ z : Fin (Lz + 1), (u ᵥ* (greyLayerCode Lx Lz).hX) (.inl (x, z)) = 0 := by
  simp_rw [greyLayerCode_vecMul_hX_inl]
  exact sum_repMat_transpose_mulVec Lz (fun z' ↦ u (x, z'))

/-- **Grey-layer distance lower bound**: any `e ∈ ker (greyLayerCode.hZ)` with nontrivial
logical $X$-sector has Hamming weight at least `Lx + 1`. -/
theorem greyLayerCode_logicalX_weight_ge {Lx Lz : ℕ} {e : GreyQubit Lx Lz → ZMod 2}
    (he : (greyLayerCode Lx Lz).hZ *ᵥ e = 0) (hpar : greyLogicalXParity e ≠ 0) :
    Lx + 1 ≤ hammingNorm e := by
  have hex : ∀ x : Fin (Lx + 1), ∃ z : Fin (Lz + 1), e (.inl (x, z)) ≠ 0 := by
    intro x
    by_contra hno
    push Not at hno
    have h0 : ∑ z : Fin (Lz + 1), e (.inl (x, z)) = 0 := Finset.sum_eq_zero fun z _ ↦ hno z
    rw [greyLayerCode_slice_parity_eq he x] at h0
    exact hpar h0
  classical
  choose fz hfz using hex
  have hmaps : Set.MapsTo (fun x : Fin (Lx + 1) ↦ (Sum.inl (x, fz x) : GreyQubit Lx Lz))
      ((Finset.univ : Finset (Fin (Lx + 1))) : Set (Fin (Lx + 1)))
      ((Finset.univ.filter fun q : GreyQubit Lx Lz ↦ e q ≠ 0) : Set (GreyQubit Lx Lz)) := by
    intro x _
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hfz x
  have hinj : Set.InjOn (fun x : Fin (Lx + 1) ↦ (Sum.inl (x, fz x) : GreyQubit Lx Lz))
      ((Finset.univ : Finset (Fin (Lx + 1))) : Set (Fin (Lx + 1))) := by
    intro a _ b _ hab
    simp only [Sum.inl.injEq, Prod.mk.injEq] at hab
    exact hab.1
  simpa [hammingNorm] using Finset.card_le_card_of_injOn _ hmaps hinj

/-- Exact $X$-homology on a grey layer: for `e ∈ ker hZ`, `e ∈ hX.generatedBy` iff
`greyLogicalXParity e = 0`. -/
theorem greyLayerCode_ker_hZ_mem_generatedBy_iff {Lx Lz : ℕ} {e : GreyQubit Lx Lz → ZMod 2}
    (he : (greyLayerCode Lx Lz).hZ *ᵥ e = 0) :
    e ∈ (greyLayerCode Lx Lz).hX.generatedBy ↔ greyLogicalXParity e = 0 := by
  constructor
  · intro hmem
    obtain ⟨u, rfl⟩ := Matrix.mem_generatedBy_iff.mp hmem
    exact greyLayerCode_slice_parity_vecMul_hX Lx Lz u 0
  · intro hpar
    rw [Matrix.mem_generatedBy_iff]
    let u : GreyXCheck Lx Lz → ZMod 2 := fun p ↦
      greenDefectVec Lz (fun z ↦ e (.inl (p.1, z))) p.2
    refine ⟨u, ?_⟩
    funext q
    rcases q with ⟨x, z⟩ | ⟨x, z⟩
    · rw [greyLayerCode_vecMul_hX_inl]
      have hslice : ∑ z' : Fin (Lz + 1), e (.inl (x, z')) = 0 :=
        (greyLayerCode_slice_parity_eq he x).trans hpar
      exact congrFun (repMat_transpose_mulVec_greenDefectVec Lz hslice) z
    · rw [greyLayerCode_vecMul_hX_inr]
      have hvec : (repetitionParityCheck Lz)ᵀ *ᵥ
          ((fun z' ↦ u (x.castSucc, z')) + (fun z' ↦ u (x.succ, z'))) =
          (repetitionParityCheck Lz)ᵀ *ᵥ (fun z' ↦ e (.inr (x, z'))) := by
        ext z'
        rw [Matrix.mulVec_add, Pi.add_apply]
        have h1 : ∑ z₀ : Fin (Lz + 1), e (.inl (x.castSucc, z₀)) = 0 :=
          (greyLayerCode_slice_parity_eq he x.castSucc).trans hpar
        have h2 : ∑ z₀ : Fin (Lz + 1), e (.inl (x.succ, z₀)) = 0 :=
          (greyLayerCode_slice_parity_eq he x.succ).trans hpar
        have hu1 := congrFun (repMat_transpose_mulVec_greenDefectVec Lz h1) z'
        have hu2 := congrFun (repMat_transpose_mulVec_greenDefectVec Lz h2) z'
        have hplaq := congrFun he (x, z')
        rw [greyLayerCode_hZ_mulVec_apply, Pi.zero_apply] at hplaq
        change ((repetitionParityCheck Lz)ᵀ *ᵥ
            greenDefectVec Lz (fun z₀ ↦ e (.inl (x.castSucc, z₀)))) z' +
          ((repetitionParityCheck Lz)ᵀ *ᵥ
            greenDefectVec Lz (fun z₀ ↦ e (.inl (x.succ, z₀)))) z' = _
        rw [hu1, hu2]
        have hadd := congrArg (· + ((repetitionParityCheck Lz)ᵀ *ᵥ
          fun z₀ ↦ e (.inr (x, z₀))) z') hplaq
        rw [zero_add, add_assoc, zmod2_add_self, add_zero] at hadd
        exact hadd
      have hdiff : (repetitionParityCheck Lz)ᵀ *ᵥ
          (((fun z' ↦ u (x.castSucc, z')) + (fun z' ↦ u (x.succ, z'))) +
            (fun z' ↦ e (.inr (x, z')))) = 0 := by
        rw [Matrix.mulVec_add, hvec]
        ext z'; exact zmod2_add_self _
      have hzero := (repMat_transpose_mulVec_eq_zero_iff Lz _).mp hdiff
      have hz := congrFun hzero z
      simp only [Pi.add_apply, Pi.zero_apply] at hz
      have hadd := congrArg (· + e (.inr (x, z))) hz
      rw [add_assoc, zmod2_add_self, add_zero, zero_add] at hadd
      exact hadd

/-- Every grey `e ∈ ker hZ` decomposes as a grey $X$-stabilizer plus
`greyLogicalXParity e • greyLogicalXRep Lx Lz`. -/
theorem greyLayerCode_decomp_ker_hZ {Lx Lz : ℕ} {e : GreyQubit Lx Lz → ZMod 2}
    (he : (greyLayerCode Lx Lz).hZ *ᵥ e = 0) :
    e + greyLogicalXParity e • greyLogicalXRep Lx Lz ∈ (greyLayerCode Lx Lz).hX.generatedBy := by
  have he' :
      (greyLayerCode Lx Lz).hZ *ᵥ (e + greyLogicalXParity e • greyLogicalXRep Lx Lz) = 0 := by
    rw [Matrix.mulVec_add, he, zero_add, Matrix.mulVec_smul,
      greyLayerCode_hZ_mulVec_logicalXRep, smul_zero]
  rw [greyLayerCode_ker_hZ_mem_generatedBy_iff he', greyLogicalXParity_add]
  have hsmul : greyLogicalXParity (greyLogicalXParity e • greyLogicalXRep Lx Lz) =
      greyLogicalXParity e := by
    simp only [greyLogicalXParity, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    have hrep : ∑ z : Fin (Lz + 1), greyLogicalXRep Lx Lz (.inl (0, z)) = 1 :=
      greyLogicalXParity_logicalXRep Lx Lz
    rw [hrep, mul_one]
  rw [hsmul, zmod2_add_self]

/-- Grey layers encode exactly `1` logical qubit. -/
theorem greyLayerCode_numLogicalQubits (Lx Lz : ℕ) :
    (greyLayerCode Lx Lz).toStabilizerCode.numLogicalQubits = 1 := by
  rw [(greyLayerCode Lx Lz).numLogicalQubits_toStabilizerCode]
  have hX_full : (greyLayerCode Lx Lz).hX.rank = (Lx + 1) * Lz := by
    have hsurj : Function.Surjective (greyLayerCode Lx Lz).hX.mulVecLin := fun s ↦
      greyLayerCode_hX_surjective Lx Lz s
    have hrg : LinearMap.range (greyLayerCode Lx Lz).hX.mulVecLin = ⊤ :=
      LinearMap.range_eq_top.mpr hsurj
    have hfin := congrArg (fun S : Submodule (ZMod 2) (GreyXCheck Lx Lz → ZMod 2) ↦
      Module.finrank (ZMod 2) S) hrg
    rw [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin] at hfin
    rw [Matrix.rank, hfin]
  have hZ_full : (greyLayerCode Lx Lz).hZ.rank = Lx * (Lz + 1) := by
    have hsurj : Function.Surjective (greyLayerCode Lx Lz).hZ.mulVecLin := fun s ↦
      greyLayerCode_hZ_surjective Lx Lz s
    have hrg : LinearMap.range (greyLayerCode Lx Lz).hZ.mulVecLin = ⊤ :=
      LinearMap.range_eq_top.mpr hsurj
    have hfin := congrArg (fun S : Submodule (ZMod 2) (GreyZCheck Lx Lz → ZMod 2) ↦
      Module.finrank (ZMod 2) S) hrg
    rw [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin] at hfin
    rw [Matrix.rank, hfin]
  have hcard : Fintype.card (GreyQubit Lx Lz) = (Lx + 1) * (Lz + 1) + Lx * Lz := by
    simp [GreyQubit]
  rw [hcard, hX_full, hZ_full]
  have hlin : (Lx + 1) * (Lz + 1) + Lx * Lz = (Lx + 1) * Lz + Lx * (Lz + 1) + 1 := by ring
  omega

end GreyLayer

/-! ### 6. Red Layer Even-Parity Syndrome Characterization and Trivial Homology -/

section RedLayer

/-- Evaluation of `(redLayerCode Ly Lz).hZ *ᵥ e` at `(y, z)`. -/
theorem redLayerCode_hZ_mulVec_apply (Ly Lz : ℕ) (e : RedQubit Ly Lz → ZMod 2)
    (y : Fin (Ly + 1)) (z : Fin (Lz + 1)) :
    ((redLayerCode Ly Lz).hZ *ᵥ e) (y, z) =
      ((repetitionParityCheck Ly)ᵀ *ᵥ fun y' ↦ e (.inl (y', z))) y +
        ((repetitionParityCheck Lz)ᵀ *ᵥ fun z' ↦ e (.inr (y, z'))) z := by
  rw [redLayerCode_hZ, hgpHZ_mulVec_apply]

/-- Evaluation of `u ᵥ* (redLayerCode Ly Lz).hX` on `.inl (y, z)`. -/
theorem redLayerCode_vecMul_hX_inl (Ly Lz : ℕ) (u : RedXCheck Ly Lz → ZMod 2)
    (y : Fin Ly) (z : Fin (Lz + 1)) :
    (u ᵥ* (redLayerCode Ly Lz).hX) (.inl (y, z)) =
      ((repetitionParityCheck Lz)ᵀ *ᵥ fun z' ↦ u (y, z')) z := by
  rw [redLayerCode_hX, vecMul_hgpHX_inl]

/-- Evaluation of `u ᵥ* (redLayerCode Ly Lz).hX` on `.inr (y, z)`. -/
theorem redLayerCode_vecMul_hX_inr (Ly Lz : ℕ) (u : RedXCheck Ly Lz → ZMod 2)
    (y : Fin (Ly + 1)) (z : Fin Lz) :
    (u ᵥ* (redLayerCode Ly Lz).hX) (.inr (y, z)) =
      ((repetitionParityCheck Ly)ᵀ *ᵥ fun y' ↦ u (y', z)) y := by
  rw [redLayerCode_hX, vecMul_hgpHX_inr]

/-- Every $Z$-syndrome created by an $X$-operator on a red layer has even total parity. -/
theorem redLayerCode_sum_hZ_mulVec (Ly Lz : ℕ) (e : RedQubit Ly Lz → ZMod 2) :
    ∑ p : RedZCheck Ly Lz, ((redLayerCode Ly Lz).hZ *ᵥ e) p = 0 := by
  rw [Fintype.sum_prod_type]
  simp_rw [redLayerCode_hZ_mulVec_apply, Finset.sum_add_distrib]
  have h1 :
      ∑ y : Fin (Ly + 1), ∑ z : Fin (Lz + 1),
        ((repetitionParityCheck Ly)ᵀ *ᵥ fun y' ↦ e (.inl (y', z))) y = 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun z _ ↦ sum_repMat_transpose_mulVec Ly _
  have h2 :
      ∑ y : Fin (Ly + 1), ∑ z : Fin (Lz + 1),
        ((repetitionParityCheck Lz)ᵀ *ᵥ fun z' ↦ e (.inr (y, z'))) z = 0 :=
    Finset.sum_eq_zero fun y _ ↦ sum_repMat_transpose_mulVec Lz _
  rw [h1, h2, add_zero]

/-- A red-layer $Z$-syndrome `s` lies in the range of `(redLayerCode Ly Lz).hZ` iff its total
parity is even (`∑ p, s p = 0`). -/
theorem redLayerCode_hZ_mem_range_iff (Ly Lz : ℕ) (s : RedZCheck Ly Lz → ZMod 2) :
    (∃ e : RedQubit Ly Lz → ZMod 2, (redLayerCode Ly Lz).hZ *ᵥ e = s) ↔
      ∑ p : RedZCheck Ly Lz, s p = 0 := by
  constructor
  · rintro ⟨e, rfl⟩
    exact redLayerCode_sum_hZ_mulVec Ly Lz e
  · intro hs
    let rowPar : Fin (Lz + 1) → ZMod 2 := fun z ↦ ∑ y : Fin (Ly + 1), s (y, z)
    have hrowPar_sum : ∑ z : Fin (Lz + 1), rowPar z = 0 := by
      simp only [rowPar]
      rw [Finset.sum_comm, ← Fintype.sum_prod_type]
      exact hs
    let sRow : Fin (Lz + 1) → Fin (Ly + 1) → ZMod 2 :=
      fun z y ↦ s (y, z) + if y = 0 then rowPar z else 0
    have hsRow_sum : ∀ z : Fin (Lz + 1), ∑ y : Fin (Ly + 1), sRow z y = 0 := by
      intro z
      simp only [sRow, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact zmod2_add_self (rowPar z)
    let e : RedQubit Ly Lz → ZMod 2 :=
      Sum.elim (fun p ↦ greenDefectVec Ly (sRow p.2) p.1)
        (fun p ↦ if p.1 = 0 then greenDefectVec Lz rowPar p.2 else 0)
    refine ⟨e, ?_⟩
    ext ⟨y, z⟩
    rw [redLayerCode_hZ_mulVec_apply]
    have hL : ((repetitionParityCheck Ly)ᵀ *ᵥ fun y' ↦ e (.inl (y', z))) y = sRow z y :=
      congrFun (repMat_transpose_mulVec_greenDefectVec Ly (hsRow_sum z)) y
    have hR : ((repetitionParityCheck Lz)ᵀ *ᵥ fun z' ↦ e (.inr (y, z'))) z =
        if y = 0 then rowPar z else 0 := by
      by_cases hy : y = 0
      · subst hy
        simp only [↓reduceIte]
        exact congrFun (repMat_transpose_mulVec_greenDefectVec Lz hrowPar_sum) z
      · simp only [hy, ↓reduceIte]
        have hzero : (fun z' ↦ e (.inr (y, z'))) = 0 := funext fun z' ↦ by simp [e, hy]
        rw [hzero, Matrix.mulVec_zero, Pi.zero_apply]
    rw [hL, hR]
    simp only [sRow]
    rw [add_assoc, zmod2_add_self, add_zero]

/-- Exact $X$-homology on a red layer: `hZ *ᵥ e = 0` iff `e ∈ hX.generatedBy`. -/
theorem redLayerCode_ker_hZ_iff (Ly Lz : ℕ) (e : RedQubit Ly Lz → ZMod 2) :
    (redLayerCode Ly Lz).hZ *ᵥ e = 0 ↔ e ∈ (redLayerCode Ly Lz).hX.generatedBy := by
  constructor
  · intro he
    rw [Matrix.mem_generatedBy_iff]
    have hcol_sum : ∀ y' : Fin Ly, ∑ z : Fin (Lz + 1), e (.inl (y', z)) = 0 := by
      have hvec : (repetitionParityCheck Ly)ᵀ *ᵥ
          (fun y' : Fin Ly ↦ ∑ z : Fin (Lz + 1), e (.inl (y', z))) = 0 := by
        ext y
        have hsum : ∑ z : Fin (Lz + 1), ((redLayerCode Ly Lz).hZ *ᵥ e) (y, z) = 0 :=
          Finset.sum_eq_zero fun z _ ↦ congrFun he (y, z)
        simp_rw [redLayerCode_hZ_mulVec_apply, Finset.sum_add_distrib] at hsum
        rw [sum_repMat_transpose_mulVec, add_zero] at hsum
        simpa [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_comm] using hsum
      exact congrFun ((repMat_transpose_mulVec_eq_zero_iff Ly _).mp hvec)
    let u : RedXCheck Ly Lz → ZMod 2 := fun p ↦
      greenDefectVec Lz (fun z ↦ e (.inl (p.1, z))) p.2
    refine ⟨u, ?_⟩
    funext q
    rcases q with ⟨y', z⟩ | ⟨y, z'⟩
    · rw [redLayerCode_vecMul_hX_inl]
      exact congrFun (repMat_transpose_mulVec_greenDefectVec Lz (hcol_sum y')) z
    · rw [redLayerCode_vecMul_hX_inr]
      have hvec : (repetitionParityCheck Lz)ᵀ *ᵥ
          ((fun z₀ ↦ ((repetitionParityCheck Ly)ᵀ *ᵥ fun y' ↦ u (y', z₀)) y) +
            (fun z₀ ↦ e (.inr (y, z₀)))) = 0 := by
        ext z
        rw [Matrix.mulVec_add, Pi.add_apply]
        have hswap :
            ((repetitionParityCheck Lz)ᵀ *ᵥ
              fun z₀ ↦ ((repetitionParityCheck Ly)ᵀ *ᵥ fun y' ↦ u (y', z₀)) y) z =
            ((repetitionParityCheck Ly)ᵀ *ᵥ
              fun y' ↦ ((repetitionParityCheck Lz)ᵀ *ᵥ fun z₀ ↦ u (y', z₀)) z) y := by
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y' _ ↦ Finset.sum_congr rfl fun z₀ _ ↦ by ring
        rw [hswap]
        have hinner : (fun y' ↦ ((repetitionParityCheck Lz)ᵀ *ᵥ fun z₀ ↦ u (y', z₀)) z) =
            fun y' ↦ e (.inl (y', z)) := funext fun y' ↦
          congrFun (repMat_transpose_mulVec_greenDefectVec Lz (hcol_sum y')) z
        rw [hinner]
        have hplaq := congrFun he (y, z)
        rw [redLayerCode_hZ_mulVec_apply, Pi.zero_apply] at hplaq
        exact hplaq
      have hz := congrFun ((repMat_transpose_mulVec_eq_zero_iff Lz _).mp hvec) z'
      simp only [Pi.add_apply, Pi.zero_apply] at hz
      have hadd := congrArg (· + e (.inr (y, z'))) hz
      rw [add_assoc, zmod2_add_self, add_zero, zero_add] at hadd
      exact hadd
  · intro he
    have horth : (redLayerCode Ly Lz).hZ * (redLayerCode Ly Lz).hXᵀ = 0 := by
      simpa using (redLayerCode Ly Lz).swapXZ.orth
    exact Matrix.mem_checkedBy_iff.mp ((Matrix.generatedBy_le_checkedBy_iff.mpr horth) he)

/-- Red layers encode `0` logical qubits. -/
theorem redLayerCode_numLogicalQubits (Ly Lz : ℕ) :
    (redLayerCode Ly Lz).toStabilizerCode.numLogicalQubits = 0 := by
  rw [(redLayerCode Ly Lz).numLogicalQubits_toStabilizerCode]
  have hEq : (redLayerCode Ly Lz).hX.generatedBy = (redLayerCode Ly Lz).hZ.checkedBy := by
    ext e
    rw [Matrix.mem_checkedBy_iff]
    exact (redLayerCode_ker_hZ_iff Ly Lz e).symm
  have hrk := congrArg (fun S : TauCeti.LinearCode (ZMod 2) (RedQubit Ly Lz) ↦
    Module.finrank (ZMod 2) S) hEq
  rw [Matrix.finrank_generatedBy, Matrix.finrank_checkedBy] at hrk
  omega

end RedLayer

end Papers.arxiv_2510_09218
