module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meir Ariel, "Decryption Through Polynomial
   Ambiguity: Noise-Enhanced High-Memory Convolutional Codes for Post-Quantum Cryptography",
   arXiv:2512.02822, https://arxiv.org/abs/2512.02822, DOI:
   https://doi.org/10.5121/ijcis.2025.15401. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PaperLib.InformationTheory.Coding.SpherePacking
public import Papers.arxiv_2512_02822.Defs

import CslibFrontier.Foundations.Data.Nat.Choose.Entropy
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Structural Security, Error Propagation, and Gilbert–Entropy Bounds

This module formalizes Sections 6 and 7 (Equations (29)–(35)) of Meir Ariel,
*"Decryption Through Polynomial Ambiguity: Noise-Enhanced High-Memory Convolutional Codes for
Post-Quantum Cryptography"* (`arXiv:2512.02822`):

- **Section 6 — Rank preservation and left-kernel characterization**: lower bound
  `rank(G_{PQ} + G̃) ≥ K - l`, rank invariance `rank(G) = rank(G_{PQ} + G̃)`, full-rank criterion
  from `Im(G_{PQ}) ⊓ LS(ℒ) = ⊥`, and `w (G_{PQ} + G̃) = 0 ↔ w G_{PQ} = w G̃`;
- **Section 6 — Exact linear-test uniformity over `GL_K(𝔽₂)`**: for any nonzero column `v` and
  nonzero test `h`, the exact fraction of invertible matrices `S ∈ GL_K(𝔽₂)` with
  `h ⬝ᵥ (S *ᵥ v) = 1` is `2^{K - 1} / (2^K - 1)`;
- **Section 6 — Masking entropy**: `l^K` masks from `ℒ`, `2^{l K}` masks from `LS(ℒ)`, and the
  certified `K = 2000, l = 5` entropy bound `2^{4643} < 5^{2000} < 2^{4644}`;
- **Section 7 — Error propagation (Equations (29)–(31))**: zero amplification for monomials
  `q(x) = x^i`, exact quotient weight `m / q` for `X^m / (1 + X^q)`, and linear propagation bound
  `polyWeight (e / (1 + X^q)) ≤ ((L - 1) / q) * wt(e)`;
- **Section 7 — Coset leaders and Gilbert–entropy volume bounds (Equations (33)–(35))**:
  ML-decoding coset leader property, binary Hamming ball volume bounds via base-2 binary entropy
  `binEntropyBits`, covering radius volume lower bound, Gilbert existence bound, and unique
  existence of the Gilbert distance ratio `δ ∈ [0, 1/2]` solving `E(δ) = 1 - ρ`.
-/

public section

namespace Papers.arxiv_2512_02822

open Matrix Polynomial

/-! ### Section 6: Rank Preservation and Left-Kernel Characterization -/

section StructuralSecurity

variable {n K p q l : ℕ}

/-- Rank lower bound for the masked generator matrix: `rank(G_{PQ}) - rank(G̃) ≤ rank(G_{PQ} + G̃)`
(Section 6, "Rank Preservation"). -/
theorem rank_masked_ge_sub (key : MCCKey n K p q l) :
    key.highMemGenMatrix.rank - key.maskMatrix.rank ≤
      (key.highMemGenMatrix + key.maskMatrix).rank := by
  have hcancel : key.highMemGenMatrix =
      (key.highMemGenMatrix + key.maskMatrix) + key.maskMatrix := by
    ext r c
    simp only [Matrix.add_apply]
    rw [add_assoc, zmod2_add_self, add_zero]
  have hle : key.highMemGenMatrix.rank ≤
      (key.highMemGenMatrix + key.maskMatrix).rank + key.maskMatrix.rank := by
    conv_lhs => rw [hcancel]
    exact Matrix.rank_add_le _ _
  omega

/-- When `G_{PQ}` has full row rank `K` (e.g. some `p_i ≠ 0`), `rank(G_{PQ} + G̃) ≥ K - l`
(Section 6, "Rank Preservation"). -/
theorem rank_masked_ge_sub_l (key : MCCKey n K p q l) (hpNz : ∃ i, key.pPolys i ≠ 0) :
    K - l ≤ (key.highMemGenMatrix + key.maskMatrix).rank := by
  have hnzPQ : ∃ i, key.highMemPolys i ≠ 0 := by
    rcases hpNz with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    rw [key.highMemPolys_apply]
    exact mul_ne_zero hi (key.hqNeZero i)
  have hrankPQ : key.highMemGenMatrix.rank = K := by
    rw [key.highMemGenMatrix_eq]
    exact convGeneratorMatrix_rank key.natDegree_highMemPolys_le hnzPQ
  have hsub := rank_masked_ge_sub key
  have hmask := key.rank_maskMatrix_le
  omega

/-- Multiplication by the nonsingular matrix `S` and permutation matrix `R` preserves rank:
`rank(G) = rank(G_{PQ} + G̃)` (Section 6, "Rank Preservation" and Section 8). -/
theorem rank_publicGenMatrix_eq (key : MCCKey n K p q l) :
    key.publicGenMatrix.rank = (key.highMemGenMatrix + key.maskMatrix).rank := by
  rw [key.publicGenMatrix_eq_mul]
  have hdetS : IsUnit key.scramble.det := (Matrix.isUnit_iff_isUnit_det _).mp key.hScramble
  have hdetR : IsUnit key.permMatrix.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp key.isUnit_permMatrix
  have hright : (key.scramble * (key.highMemGenMatrix + key.maskMatrix) * key.permMatrix).rank =
      (key.scramble * (key.highMemGenMatrix + key.maskMatrix)).rank := by
    rw [← Matrix.rank_transpose, Matrix.transpose_mul,
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ (by simpa using hdetR), Matrix.rank_transpose]
  rw [hright, Matrix.rank_mul_eq_right_of_isUnit_det _ _ hdetS]

/-- Left-kernel characterization (Section 6, "Suppression of Low-Weight Dual Codewords"):
over `𝔽₂`, `w ᵥ* (G_{PQ} + G̃) = 0 ↔ w ᵥ* G_{PQ} = w ᵥ* G̃`. -/
theorem leftKernel_masked_iff (key : MCCKey n K p q l) (w : Fin K → ZMod 2) :
    w ᵥ* (key.highMemGenMatrix + key.maskMatrix) = 0 ↔
      w ᵥ* key.highMemGenMatrix = w ᵥ* key.maskMatrix := by
  rw [Matrix.vecMul_add]
  constructor
  · intro h
    ext c
    have hc := congrFun h c
    simp only [Pi.add_apply, Pi.zero_apply] at hc
    calc
      (w ᵥ* key.highMemGenMatrix) c
          = (w ᵥ* key.highMemGenMatrix) c + (w ᵥ* key.maskMatrix) c + (w ᵥ* key.maskMatrix) c := by
            rw [add_assoc, zmod2_add_self, add_zero]
      _ = (w ᵥ* key.maskMatrix) c := by rw [hc, zero_add]
  · intro h
    rw [h, vec_zmod2_add_self]

/-- Sufficient algebraic condition for full row rank of `G`: if some `p_i ≠ 0` and
`Im(G_{PQ}) ⊓ LS(ℒ) = ⊥`, then `rank(G) = K` (Section 3 and Section 6). -/
theorem rank_publicGenMatrix_eq_of_disjoint (key : MCCKey n K p q l)
    (hpNz : ∃ i, key.pPolys i ≠ 0)
    (hdisj : key.highMemGenMatrix.generatedBy ⊓ key.maskSpan = ⊥) :
    key.publicGenMatrix.rank = K := by
  rw [rank_publicGenMatrix_eq]
  have hnzPQ : ∃ i, key.highMemPolys i ≠ 0 := by
    rcases hpNz with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    rw [key.highMemPolys_apply]
    exact mul_ne_zero hi (key.hqNeZero i)
  have hinjPQ : Function.Injective key.highMemGenMatrix.vecMul := by
    rw [key.highMemGenMatrix_eq]
    exact vecMul_convGeneratorMatrix_injective key.natDegree_highMemPolys_le hnzPQ
  have hinj : Function.Injective (key.highMemGenMatrix + key.maskMatrix).vecMul := by
    intro w₁ w₂ hw
    dsimp only at hw
    have hdiff : (w₁ - w₂) ᵥ* (key.highMemGenMatrix + key.maskMatrix) = 0 := by
      rw [Matrix.sub_vecMul, hw, sub_self]
    have heq := (leftKernel_masked_iff key (w₁ - w₂)).mp hdiff
    have hmem : (w₁ - w₂) ᵥ* key.highMemGenMatrix ∈
        key.highMemGenMatrix.generatedBy ⊓ key.maskSpan := by
      refine ⟨Matrix.mem_generatedBy_iff.mpr ⟨w₁ - w₂, rfl⟩, ?_⟩
      rw [heq]
      exact key.vecMul_maskMatrix_mem_maskSpan (w₁ - w₂)
    rw [hdisj, Submodule.mem_bot] at hmem
    have h0 : w₁ - w₂ = 0 := hinjPQ (by simpa [Matrix.zero_vecMul] using hmem)
    exact sub_eq_zero.mp h0
  simpa using (Matrix.rank_eq_card_iff_vecMul_injective _).mpr hinj

/-! ### Section 6: Exact Linear-Test Uniformity under `GL_K(𝔽₂)` -/

/-- `GL_K(𝔽₂)` acts transitively on nonzero vectors in `𝔽₂^K`. -/
private theorem exists_gl_mulVec_eq {v₁ v₂ : Fin K → ZMod 2} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    ∃ A : GL (Fin K) (ZMod 2), A.val *ᵥ v₁ = v₂ := by
  classical
  let L₁ : Submodule (ZMod 2) (Fin K → ZMod 2) :=
    Submodule.span (ZMod 2) (Set.range fun (_ : Unit) ↦ v₁)
  let L₂ : Submodule (ZMod 2) (Fin K → ZMod 2) :=
    Submodule.span (ZMod 2) (Set.range fun (_ : Unit) ↦ v₂)
  rcases Submodule.exists_isCompl L₁ with ⟨W₁, hW₁⟩
  rcases Submodule.exists_isCompl L₂ with ⟨W₂, hW₂⟩
  have hL₁_eq : L₁ = Submodule.span (ZMod 2) {v₁} := by simp [L₁]
  have hL₂_eq : L₂ = Submodule.span (ZMod 2) {v₂} := by simp [L₂]
  have hfinL₁ : Module.finrank (ZMod 2) L₁ = 1 := by
    rw [hL₁_eq]; exact finrank_span_singleton hv₁
  have hfinL₂ : Module.finrank (ZMod 2) L₂ = 1 := by
    rw [hL₂_eq]; exact finrank_span_singleton hv₂
  have hsum₁ := Submodule.finrank_add_eq_of_isCompl hW₁
  have hsum₂ := Submodule.finrank_add_eq_of_isCompl hW₂
  have hfinW : Module.finrank (ZMod 2) W₁ = Module.finrank (ZMod 2) W₂ := by omega
  let eW : W₁ ≃ₗ[ZMod 2] W₂ := LinearEquiv.ofFinrankEq W₁ W₂ hfinW
  have hli₁ : LinearIndependent (ZMod 2) (fun (_ : Unit) ↦ v₁) := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    have hsi : i = () := Subsingleton.elim _ _
    have hseq : s = {()} := Finset.Subset.antisymm (fun x _ ↦ by simp)
      (Finset.singleton_subset_iff.mpr (hsi ▸ hi))
    rw [hseq, Finset.sum_singleton] at hg
    rcases smul_eq_zero.mp hg with h0 | h0
    · exact hsi ▸ h0
    · exact absurd h0 hv₁
  have hli₂ : LinearIndependent (ZMod 2) (fun (_ : Unit) ↦ v₂) := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    have hsi : i = () := Subsingleton.elim _ _
    have hseq : s = {()} := Finset.Subset.antisymm (fun x _ ↦ by simp)
      (Finset.singleton_subset_iff.mpr (hsi ▸ hi))
    rw [hseq, Finset.sum_singleton] at hg
    rcases smul_eq_zero.mp hg with h0 | h0
    · exact hsi ▸ h0
    · exact absurd h0 hv₂
  let bL₁ : Module.Basis Unit (ZMod 2) L₁ := Module.Basis.span hli₁
  let bL₂ : Module.Basis Unit (ZMod 2) L₂ := Module.Basis.span hli₂
  let eL : L₁ ≃ₗ[ZMod 2] L₂ := bL₁.equiv bL₂ (Equiv.refl Unit)
  have heL : (eL (bL₁ ()) : Fin K → ZMod 2) = v₂ := by
    have h1 : eL (bL₁ ()) = bL₂ () := by simp [eL]
    rw [h1]
    exact congrArg Subtype.val (Module.Basis.span_apply hli₂ ())
  let p₁ : (L₁ × W₁) ≃ₗ[ZMod 2] (Fin K → ZMod 2) := Submodule.prodEquivOfIsCompl L₁ W₁ hW₁
  let p₂ : (L₂ × W₂) ≃ₗ[ZMod 2] (Fin K → ZMod 2) := Submodule.prodEquivOfIsCompl L₂ W₂ hW₂
  let f : (Fin K → ZMod 2) ≃ₗ[ZMod 2] (Fin K → ZMod 2) :=
    p₁.symm.trans ((eL.prodCongr eW).trans p₂)
  have hf : f v₁ = v₂ := by
    have hp₁ : p₁ (bL₁ (), 0) = v₁ := by
      rw [Submodule.coe_prodEquivOfIsCompl']
      simp only [Submodule.coe_zero, add_zero]
      exact congrArg Subtype.val (Module.Basis.span_apply hli₁ ())
    rw [← hp₁]
    simp [f, p₂, heL]
  let A : Matrix (Fin K) (Fin K) (ZMod 2) := LinearMap.toMatrix' f.toLinearMap
  let B : Matrix (Fin K) (Fin K) (ZMod 2) := LinearMap.toMatrix' f.symm.toLinearMap
  have hAB : A * B = 1 := by
    rw [← LinearMap.toMatrix'_comp]
    have hcomp : f.toLinearMap.comp f.symm.toLinearMap = LinearMap.id := by
      ext x; simp
    rw [hcomp, LinearMap.toMatrix'_id]
  have hBA : B * A = 1 := by
    rw [← LinearMap.toMatrix'_comp]
    have hcomp : f.symm.toLinearMap.comp f.toLinearMap = LinearMap.id := by
      ext x; simp
    rw [hcomp, LinearMap.toMatrix'_id]
  refine ⟨⟨A, B, hAB, hBA⟩, ?_⟩
  simpa [A] using hf

/-- Exact count of vectors `y ∈ 𝔽₂^K` having dot product `1` with a nonzero test vector `h`:
precisely `2^{K - 1}` vectors satisfy `h ⬝ᵥ y = 1`. -/
private theorem card_dotProduct_eq_one {h : Fin K → ZMod 2} (hh : h ≠ 0) :
    (Finset.univ.filter fun y : Fin K → ZMod 2 ↦ h ⬝ᵥ y = 1).card = 2 ^ (K - 1) := by
  classical
  have hex : ∃ i₀ : Fin K, h i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hh (funext hall)
  rcases hex with ⟨i₀, hi₀⟩
  have hi1 : h i₀ = 1 := by
    generalize h i₀ = b at hi₀ ⊢
    fin_cases b
    · exact absurd rfl hi₀
    · rfl
  let flip : (Fin K → ZMod 2) → (Fin K → ZMod 2) := fun y ↦ y + Pi.single i₀ 1
  have hflip_dot : ∀ y, h ⬝ᵥ flip y = h ⬝ᵥ y + 1 := by
    intro y
    simp only [flip, dotProduct_add, dotProduct_single, mul_one, hi1]
  have hcard_eq :
      (Finset.univ.filter fun y : Fin K → ZMod 2 ↦ h ⬝ᵥ y = 1).card =
      (Finset.univ.filter fun y : Fin K → ZMod 2 ↦ h ⬝ᵥ y = 0).card := by
    refine Finset.card_bij (fun y _ ↦ flip y) ?_ ?_ ?_
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      rw [hflip_dot, hy]
      rfl
    · intro a _ b _ hab
      have h' := congrArg flip hab
      simpa [flip, add_assoc, vec_zmod2_add_self] using h'
    · intro z hz
      refine ⟨flip z, ?_, by simp [flip, add_assoc, vec_zmod2_add_self]⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      rw [hflip_dot, hz, zero_add]
  have hsum :
      (Finset.univ.filter fun y : Fin K → ZMod 2 ↦ h ⬝ᵥ y = 1).card +
      (Finset.univ.filter fun y : Fin K → ZMod 2 ↦ h ⬝ᵥ y = 0).card = 2 ^ K := by
    have hdisj : Disjoint
        (Finset.univ.filter fun y : Fin K → ZMod 2 ↦ h ⬝ᵥ y = 1)
        (Finset.univ.filter fun y : Fin K → ZMod 2 ↦ h ⬝ᵥ y = 0) := by
      rw [Finset.disjoint_filter]
      intro y _ h1 h0
      rw [h1] at h0
      exact one_ne_zero h0
    rw [← Finset.card_union_of_disjoint hdisj]
    have hunion :
        (Finset.univ.filter fun y : Fin K → ZMod 2 ↦ h ⬝ᵥ y = 1) ∪
        (Finset.univ.filter fun y : Fin K → ZMod 2 ↦ h ⬝ᵥ y = 0) = Finset.univ := by
      ext y
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      generalize h ⬝ᵥ y = b
      fin_cases b
      · right; rfl
      · left; rfl
    rw [hunion]
    simp [ZMod.card]
  have hKpos : 1 ≤ K := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (fun h0 ↦ by
    subst h0; exact Fin.elim0 i₀))
  have hpow : 2 ^ K = 2 * 2 ^ (K - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hKpos, pow_succ, mul_comm]
  omega

/-- **Exact Linear-Test Uniformity Theorem (Section 6, "Column Randomness via Linear Tests")**:
For any nonzero column `v ∈ 𝔽₂^K \ {0}` and any nonzero linear test vector `h ∈ 𝔽₂^K \ {0}`,
uniformly sampling the invertible scrambling matrix `S ∈ GL_K(𝔽₂)` makes the parity bit
`h ⬝ᵥ (S *ᵥ v)` take the value `1` on exact fraction `2^{K - 1} / (2^K - 1)` of `GL_K(𝔽₂)`,
independent of both `v` and `h`:
`(2^K - 1) * #{S ∈ GL_K(𝔽₂) | h ⬝ᵥ (S *ᵥ v) = 1} = 2^{K - 1} * |GL_K(𝔽₂)|`. -/
theorem gl_linearTest_exact_count {v h : Fin K → ZMod 2} (hv : v ≠ 0) (hh : h ≠ 0) :
    (2 ^ K - 1) *
      (Finset.univ.filter fun S : GL (Fin K) (ZMod 2) ↦ h ⬝ᵥ (S.val *ᵥ v) = 1).card =
    2 ^ (K - 1) * Fintype.card (GL (Fin K) (ZMod 2)) := by
  classical
  let nz : Finset (Fin K → ZMod 2) := Finset.univ.filter (· ≠ 0)
  let fiber : (Fin K → ZMod 2) → Finset (GL (Fin K) (ZMod 2)) :=
    fun y ↦ Finset.univ.filter fun S : GL (Fin K) (ZMod 2) ↦ S.val *ᵥ v = y
  have hfiber_eq : ∀ y ∈ nz, (fiber y).card = (fiber v).card := by
    intro y hy
    have hy0 : y ≠ 0 := (Finset.mem_filter.mp hy).2
    rcases exists_gl_mulVec_eq hy0 hv with ⟨A, hA⟩
    refine Finset.card_bij (fun S _ ↦ A * S) ?_ ?_ ?_
    · intro S hS
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
      rw [Units.val_mul, ← Matrix.mulVec_mulVec, hS, hA]
    · intro S₁ _ S₂ _ hEq
      exact mul_left_cancel hEq
    · intro T hT
      refine ⟨A⁻¹ * T, ?_, by simp⟩
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
      have hAinv : A⁻¹.val *ᵥ v = y := by
        rw [← hA, Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
          Matrix.one_mulVec]
      rw [Units.val_mul, ← Matrix.mulVec_mulVec, hT, hAinv]
  have hnz_image : ∀ S : GL (Fin K) (ZMod 2), S.val *ᵥ v ∈ nz := by
    intro S
    simp only [nz, Finset.mem_filter, Finset.mem_univ, true_and]
    intro h0
    have hv0 : v = 0 := by
      calc
        v = (S⁻¹ * S).val *ᵥ v := by rw [inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
        _ = S⁻¹.val *ᵥ (S.val *ᵥ v) := by rw [Units.val_mul, Matrix.mulVec_mulVec]
        _ = 0 := by rw [h0, Matrix.mulVec_zero]
    exact hv hv0
  have hcard_nz : nz.card = 2 ^ K - 1 := by
    have h0mem : (0 : Fin K → ZMod 2) ∈ (Finset.univ : Finset (Fin K → ZMod 2)) := Finset.mem_univ 0
    have hnz_eq : nz = Finset.univ.erase 0 := by
      ext y
      simp [nz]
    rw [hnz_eq, Finset.card_erase_of_mem h0mem]
    simp [ZMod.card]
  have hcard_gl : Fintype.card (GL (Fin K) (ZMod 2)) = (2 ^ K - 1) * (fiber v).card := by
    have hpart : (Finset.univ : Finset (GL (Fin K) (ZMod 2))).card =
        ∑ y ∈ nz, (fiber y).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext S
        simp only [Finset.mem_univ, Finset.mem_biUnion, fiber, Finset.mem_filter, true_and,
          true_iff]
        exact ⟨S.val *ᵥ v, hnz_image S, rfl⟩
      · intro y₁ _ y₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro S h1 h2
        simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact hne (h1.symm.trans h2)
    rw [← Finset.card_univ, hpart, Finset.sum_congr rfl hfiber_eq, Finset.sum_const, smul_eq_mul,
      hcard_nz]
  let ones : Finset (Fin K → ZMod 2) := Finset.univ.filter fun y : Fin K → ZMod 2 ↦ h ⬝ᵥ y = 1
  have hones_sub : ones ⊆ nz := by
    intro y hy
    simp only [ones, nz, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    intro hy0
    rw [hy0, dotProduct_zero] at hy
    exact zero_ne_one hy
  have hcard_test :
      (Finset.univ.filter fun S : GL (Fin K) (ZMod 2) ↦ h ⬝ᵥ (S.val *ᵥ v) = 1).card =
      2 ^ (K - 1) * (fiber v).card := by
    have hpart :
        (Finset.univ.filter fun S : GL (Fin K) (ZMod 2) ↦ h ⬝ᵥ (S.val *ᵥ v) = 1).card =
        ∑ y ∈ ones, (fiber y).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext S
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, ones, fiber]
        constructor
        · intro h1
          exact ⟨S.val *ᵥ v, h1, rfl⟩
        · rintro ⟨y, hy1, rfl⟩
          exact hy1
      · intro y₁ _ y₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro S h1 h2
        simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact hne (h1.symm.trans h2)
    rw [hpart, Finset.sum_congr rfl (fun y hy ↦ hfiber_eq y (hones_sub hy)), Finset.sum_const,
      smul_eq_mul, card_dotProduct_eq_one hh]
  rw [hcard_test, hcard_gl]
  ring

/-! ### Section 6: Masking Entropy (Lines 350–354) -/

/-- Number of `K × N` binary matrices whose rows are chosen independently from a set `Lset` of
`l` binary vectors is `l^K` (Section 6, "Masking Entropy"). -/
theorem card_maskMatrices_from_finset {N : ℕ} (Lset : Finset (Fin N → ZMod 2)) :
    Nat.card { M : Matrix (Fin K) (Fin N) (ZMod 2) // ∀ r : Fin K, M.row r ∈ Lset } =
      Lset.card ^ K := by
  let e : { M : Matrix (Fin K) (Fin N) (ZMod 2) // ∀ r : Fin K, M.row r ∈ Lset } ≃
      (Fin K → Lset) :=
    { toFun := fun M r ↦ ⟨M.1.row r, M.2 r⟩
      invFun := fun f ↦ ⟨Matrix.of fun r c ↦ (f r).1 c, fun r ↦ by
        have hr : (Matrix.of fun r c ↦ (f r).1 c).row r = (f r).1 := by
          ext c; rfl
        rw [hr]; exact (f r).2⟩
      left_inv := fun M ↦ by ext r c; rfl
      right_inv := fun f ↦ by ext r c; rfl }
  rw [Nat.card_congr e]
  simp [Nat.card_eq_fintype_card]

/-- Number of `K × N` masking matrices with rows in `LS(ℒ)` is `2^{l K}` whenever `ℒ` is linearly
independent, and always satisfies `l^K ≤ 2^{l K}` (Section 6, "Masking Entropy"). -/
theorem card_maskMatrices_from_maskSpan (key : MCCKey n K p q l)
    (hli : LinearIndependent (ZMod 2) key.maskBasis) :
    Nat.card { M : Matrix (Fin K) (Fin (n * (K + (p + q)))) (ZMod 2) //
        ∀ r : Fin K, M.row r ∈ key.maskSpan } = 2 ^ (l * K) ∧
      l ^ K ≤ 2 ^ (l * K) := by
  let e : { M : Matrix (Fin K) (Fin (n * (K + (p + q)))) (ZMod 2) //
        ∀ r : Fin K, M.row r ∈ key.maskSpan } ≃ (Fin K → key.maskSpan) :=
    { toFun := fun M r ↦ ⟨M.1.row r, M.2 r⟩
      invFun := fun f ↦ ⟨Matrix.of fun r c ↦ (f r).1 c, fun r ↦ by
        have hr : (Matrix.of fun r c ↦ (f r).1 c).row r = (f r).1 := by
          ext c; rfl
        rw [hr]; exact (f r).2⟩
      left_inv := fun M ↦ by ext r c; rfl
      right_inv := fun f ↦ by ext r c; rfl }
  have hcard : Nat.card (Fin K → key.maskSpan) = (Nat.card key.maskSpan) ^ K := by
    classical
    simp [Nat.card_eq_fintype_card]
  have h1 : Nat.card { M : Matrix (Fin K) (Fin (n * (K + (p + q)))) (ZMod 2) //
      ∀ r : Fin K, M.row r ∈ key.maskSpan } = 2 ^ (l * K) := by
    rw [Nat.card_congr e, hcard, key.natCard_maskSpan_eq hli, ← pow_mul]
  have h2 : l ^ K ≤ 2 ^ (l * K) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (le_of_lt Nat.lt_two_pow_self) K
  exact ⟨h1, h2⟩

/-- Certified entropy bound for the Section 6 example `K = 2000, l = 5`: `5^{2000}` lies strictly
between `2^{4643}` and `2^{4644}` (~4644 bits of masking entropy, Section 6 line 352). -/
theorem masking_entropy_2000_5 :
    2 ^ 4643 < 5 ^ 2000 ∧ 5 ^ 2000 < 2 ^ 4644 := by
  have hlo1 : (1142 : ℕ) * 2 ^ 232 < 1000 * 5 ^ 100 := by norm_num
  have hhi1 : (1000 : ℕ) * 5 ^ 100 < 1143 * 2 ^ 232 := by norm_num
  have hlo2 : (8 : ℕ) * 1000 ^ 20 < 1142 ^ 20 := by norm_num
  have hhi2 : (1143 : ℕ) ^ 20 < 16 * 1000 ^ 20 := by norm_num
  set A : ℕ := 2 ^ 232
  set B : ℕ := 5 ^ 100
  have hApos : 0 < A ^ 20 := pow_pos (pow_pos (by decide : 0 < 2) 232) 20
  have hpowLo : 1142 ^ 20 * A ^ 20 < 1000 ^ 20 * B ^ 20 := by
    simpa [mul_pow] using Nat.pow_lt_pow_left hlo1 (by decide : 20 ≠ 0)
  have hpowHi : 1000 ^ 20 * B ^ 20 < 1143 ^ 20 * A ^ 20 := by
    simpa [mul_pow] using Nat.pow_lt_pow_left hhi1 (by decide : 20 ≠ 0)
  have h5 : (5 : ℕ) ^ 2000 = B ^ 20 := by
    rw [show (2000 : ℕ) = 100 * 20 by rfl, pow_mul]
  constructor
  · have hmul : 1000 ^ 20 * 2 ^ 4643 < 1000 ^ 20 * 5 ^ 2000 := by
      have h4643 : (2 : ℕ) ^ 4643 = 8 * A ^ 20 := by
        rw [show (4643 : ℕ) = 3 + 232 * 20 by rfl, pow_add, pow_mul]
        rfl
      rw [h4643, h5]
      calc
        1000 ^ 20 * (8 * A ^ 20) = (8 * 1000 ^ 20) * A ^ 20 := by
          rw [mul_left_comm, mul_assoc]
        _ < 1142 ^ 20 * A ^ 20 := Nat.mul_lt_mul_of_pos_right hlo2 hApos
        _ < 1000 ^ 20 * B ^ 20 := hpowLo
    exact Nat.lt_of_mul_lt_mul_left hmul
  · have hmul : 1000 ^ 20 * 5 ^ 2000 < 1000 ^ 20 * 2 ^ 4644 := by
      have h4644 : (2 : ℕ) ^ 4644 = 16 * A ^ 20 := by
        rw [show (4644 : ℕ) = 4 + 232 * 20 by rfl, pow_add, pow_mul]
        rfl
      rw [h4644, h5]
      calc
        1000 ^ 20 * B ^ 20 < 1143 ^ 20 * A ^ 20 := hpowHi
        _ < (16 * 1000 ^ 20) * A ^ 20 := Nat.mul_lt_mul_of_pos_right hhi2 hApos
        _ = 1000 ^ 20 * (16 * A ^ 20) := by
          rw [mul_assoc, mul_left_comm]
    exact Nat.lt_of_mul_lt_mul_left hmul

end StructuralSecurity

/-! ### Section 7: Polynomial Selection and Error Propagation (Equations (29)–(31)) -/

section ErrorPropagation

/-- Euclidean division in `𝔽₂[X]` is additive in the dividend: `(f + g) / d = f / d + g / d`. -/
theorem poly_add_div (f g d : (ZMod 2)[X]) :
    (f + g) / d = f / d + g / d := by
  by_cases hd : d = 0
  · subst hd
    simp
  · have hqr : f + g = d * (f / d + g / d) + (f % d + g % d) := by
      have hf := EuclideanDomain.div_add_mod f d
      have hg := EuclideanDomain.div_add_mod g d
      linear_combination -hf - hg
    have hrem : (f % d + g % d).degree < d.degree :=
      lt_of_le_of_lt (Polynomial.degree_add_le _ _)
        (max_lt (Polynomial.degree_mod_lt f hd) (Polynomial.degree_mod_lt g hd))
    have hdiv2 := EuclideanDomain.div_add_mod (f + g) d
    have hrem2 : ((f + g) % d).degree < d.degree := Polynomial.degree_mod_lt (f + g) hd
    have hdiff : d * ((f + g) / d - (f / d + g / d)) = (f % d + g % d) - (f + g) % d := by
      linear_combination hdiv2 + hqr
    by_contra hne
    have hsub : (f + g) / d - (f / d + g / d) ≠ 0 := sub_ne_zero.mpr hne
    have hdegL : d.degree ≤ (d * ((f + g) / d - (f / d + g / d))).degree := by
      rw [Polynomial.degree_mul]
      have h0 : (0 : WithBot ℕ) ≤ ((f + g) / d - (f / d + g / d)).degree :=
        Polynomial.zero_le_degree_iff.mpr hsub
      calc
        d.degree = d.degree + 0 := (add_zero _).symm
        _ ≤ d.degree + ((f + g) / d - (f / d + g / d)).degree :=
          add_le_add (le_refl d.degree) h0
    have hdegR : ((f % d + g % d) - (f + g) % d).degree < d.degree :=
      lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt hrem hrem2)
    rw [hdiff] at hdegL
    exact not_lt_of_ge hdegL hdegR

/-- Finite-sum linearity of Euclidean polynomial division in `𝔽₂[X]`. -/
theorem poly_sum_div {ι : Type*} (s : Finset ι) (f : ι → (ZMod 2)[X]) (d : (ZMod 2)[X]) :
    (∑ i ∈ s, f i) / d = ∑ i ∈ s, f i / d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [EuclideanDomain.zero_div]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, poly_add_div, ih]

/-- Uniqueness of Euclidean quotient in `𝔽₂[X]`: if `f = d * q + r` with `r.degree < d.degree`,
then `f / d = q`. -/
private theorem poly_div_eq_of_eq_mul_add {f d q r : (ZMod 2)[X]}
    (heq : f = d * q + r) (hrem : r.degree < d.degree) : f / d = q := by
  have hd : d ≠ 0 := by
    intro h0
    subst h0
    simp at hrem
  have hdiv := EuclideanDomain.div_add_mod f d
  have hrem2 : (f % d).degree < d.degree := Polynomial.degree_mod_lt f hd
  have hdiff : d * (f / d - q) = r - f % d := by
    linear_combination hdiv + heq
  by_contra hne
  have hsub : f / d - q ≠ 0 := sub_ne_zero.mpr hne
  have hdegL : d.degree ≤ (d * (f / d - q)).degree := by
    rw [Polynomial.degree_mul]
    have h0 : (0 : WithBot ℕ) ≤ (f / d - q).degree := Polynomial.zero_le_degree_iff.mpr hsub
    calc
      d.degree = d.degree + 0 := (add_zero _).symm
      _ ≤ d.degree + (f / d - q).degree := add_le_add (le_refl d.degree) h0
  have hdegR : (r - f % d).degree < d.degree :=
    lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt hrem hrem2)
  rw [hdiff] at hdegL
  exact not_lt_of_ge hdegL hdegR

/-- Exact coefficient formula for dividing a binary polynomial by a monomial `X^i`
(Section 7, line 375): `(e / X^i).coeff k = e.coeff (k + i)`. -/
theorem coeff_div_X_pow (e : (ZMod 2)[X]) (i k : ℕ) :
    (e / X ^ i).coeff k = e.coeff (k + i) := by
  let qPoly : (ZMod 2)[X] :=
    ∑ m ∈ e.support.filter (fun m ↦ i ≤ m), X ^ (m - i)
  let rPoly : (ZMod 2)[X] :=
    ∑ m ∈ e.support.filter (fun m ↦ m < i), X ^ m
  have he : e = X ^ i * qPoly + rPoly := by
    ext d
    have hq : (X ^ i * qPoly).coeff d = if i ≤ d then e.coeff d else 0 := by
      rw [Polynomial.coeff_X_pow_mul']
      split_ifs with hle
      · rw [show qPoly.coeff (d - i) =
            ∑ m ∈ e.support.filter (fun m ↦ i ≤ m), (X ^ (m - i) : (ZMod 2)[X]).coeff (d - i)
            from map_sum (Polynomial.lcoeff (ZMod 2) (d - i)) _ _]
        simp only [Polynomial.coeff_X_pow]
        by_cases hmem : d ∈ e.support
        · rw [Finset.sum_eq_single d]
          · have h1 : e.coeff d = 1 := by
              have hne := Polynomial.mem_support_iff.mp hmem
              generalize e.coeff d = b at hne ⊢
              fin_cases b
              · exact absurd rfl hne
              · rfl
            simp [h1]
          · intro b hb hne
            have hbi : i ≤ b := (Finset.mem_filter.mp hb).2
            have hne' : d - i ≠ b - i := by omega
            simp [hne']
          · intro hnot
            exact absurd (Finset.mem_filter.mpr ⟨hmem, hle⟩) hnot
        · have h0 : e.coeff d = 0 := Polynomial.notMem_support_iff.mp hmem
          rw [h0]
          apply Finset.sum_eq_zero
          intro b hb
          have hne : d ≠ b := fun hEq ↦ hmem (hEq ▸ (Finset.mem_filter.mp hb).1)
          have hbi : i ≤ b := (Finset.mem_filter.mp hb).2
          have hne' : d - i ≠ b - i := by omega
          simp [hne']
      · rfl
    have hr : rPoly.coeff d = if d < i then e.coeff d else 0 := by
      rw [show rPoly.coeff d =
          ∑ m ∈ e.support.filter (fun m ↦ m < i), (X ^ m : (ZMod 2)[X]).coeff d
          from map_sum (Polynomial.lcoeff (ZMod 2) d) _ _]
      simp only [Polynomial.coeff_X_pow]
      split_ifs with hlt
      · by_cases hmem : d ∈ e.support
        · rw [Finset.sum_eq_single d]
          · have h1 : e.coeff d = 1 := by
              have hne := Polynomial.mem_support_iff.mp hmem
              generalize e.coeff d = b at hne ⊢
              fin_cases b
              · exact absurd rfl hne
              · rfl
            simp [h1]
          · intro b _ hne
            simp [Ne.symm hne]
          · intro hnot
            exact absurd (Finset.mem_filter.mpr ⟨hmem, hlt⟩) hnot
        · have h0 : e.coeff d = 0 := Polynomial.notMem_support_iff.mp hmem
          rw [h0]
          apply Finset.sum_eq_zero
          intro b hb
          have hne : d ≠ b := fun hEq ↦ hmem (hEq ▸ (Finset.mem_filter.mp hb).1)
          simp [hne]
      · apply Finset.sum_eq_zero
        intro b hb
        have hbi : b < i := (Finset.mem_filter.mp hb).2
        have hne : d ≠ b := by omega
        simp [hne]
    rw [Polynomial.coeff_add, hq, hr]
    by_cases hle : i ≤ d
    · have hnot : ¬ d < i := by omega
      simp [hle, hnot]
    · have hlt : d < i := by omega
      simp [hle, hlt]
  have hdegR : rPoly.degree < (X ^ i : (ZMod 2)[X]).degree := by
    rw [Polynomial.degree_X_pow]
    by_cases hr0 : rPoly = 0
    · rw [hr0, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe i
    · rw [Polynomial.degree_eq_natDegree hr0]
      apply WithBot.coe_lt_coe.mpr
      by_contra hge
      have hlead : rPoly.leadingCoeff = 0 := by
        rw [Polynomial.leadingCoeff]
        have hge' : i ≤ rPoly.natDegree := Nat.le_of_not_lt hge
        rw [show rPoly.coeff rPoly.natDegree =
            ∑ m ∈ e.support.filter (fun m ↦ m < i), (X ^ m : (ZMod 2)[X]).coeff rPoly.natDegree
            from map_sum (Polynomial.lcoeff (ZMod 2) rPoly.natDegree) _ _]
        apply Finset.sum_eq_zero
        intro b hb
        have hbi : b < i := (Finset.mem_filter.mp hb).2
        have hne : rPoly.natDegree ≠ b := by omega
        simp [Polynomial.coeff_X_pow, hne]
      exact hr0 (Polynomial.leadingCoeff_eq_zero.mp hlead)
  have hdiv : e / X ^ i = qPoly := poly_div_eq_of_eq_mul_add he hdegR
  rw [hdiv]
  rw [show qPoly.coeff k =
      ∑ m ∈ e.support.filter (fun m ↦ i ≤ m), (X ^ (m - i) : (ZMod 2)[X]).coeff k
      from map_sum (Polynomial.lcoeff (ZMod 2) k) _ _]
  simp only [Polynomial.coeff_X_pow]
  by_cases hmem : k + i ∈ e.support
  · rw [Finset.sum_eq_single (k + i)]
    · have h1 : e.coeff (k + i) = 1 := by
        have hne := Polynomial.mem_support_iff.mp hmem
        generalize e.coeff (k + i) = b at hne ⊢
        fin_cases b
        · exact absurd rfl hne
        · rfl
      simp [h1]
    · intro b hb hne
      have hbi : i ≤ b := (Finset.mem_filter.mp hb).2
      have hne' : k ≠ b - i := by omega
      simp [hne']
    · intro hnot
      exact absurd (Finset.mem_filter.mpr ⟨hmem, Nat.le_add_left i k⟩) hnot
  · have h0 : e.coeff (k + i) = 0 := Polynomial.notMem_support_iff.mp hmem
    rw [h0]
    apply Finset.sum_eq_zero
    intro b hb
    have hbi : i ≤ b := (Finset.mem_filter.mp hb).2
    have hne : k + i ≠ b := fun hEq ↦ hmem (hEq ▸ (Finset.mem_filter.mp hb).1)
    have hne' : k ≠ b - i := by omega
    simp [hne']

/-- **Monomial Zero Error-Amplification Theorem (Section 7, line 375)**:
Dividing any binary error polynomial by a monomial `q(x) = x^i` never increases Hamming weight:
`wt(e / x^i) ≤ wt(e)`. -/
theorem polyWeight_div_X_pow_le (e : (ZMod 2)[X]) (i : ℕ) :
    polyWeight (e / X ^ i) ≤ polyWeight e := by
  classical
  rw [polyWeight_eq_card_support, polyWeight_eq_card_support]
  have hcard : (e / X ^ i).support.card = ((e / X ^ i).support.image (· + i)).card :=
    (Finset.card_image_of_injective _ (fun a b hab ↦ by omega)).symm
  rw [hcard]
  apply Finset.card_le_card
  intro d hd
  rcases Finset.mem_image.mp hd with ⟨k, hk, rfl⟩
  rw [Polynomial.mem_support_iff, coeff_div_X_pow] at hk
  exact Polynomial.mem_support_iff.mpr hk

/-- Exact division formula for a single-bit error `X^m` divided by the two-term high-memory
polynomial `1 + X^q` over `𝔽₂[X]` (Section 7, Equation (30)):
`X^m / (1 + X^q) = ∑_{t=0}^{m/q - 1} X^{m - (t + 1) q}`. -/
theorem X_pow_div_one_add_X_pow {q : ℕ} (hq : 0 < q) (m : ℕ) :
    (X ^ m : (ZMod 2)[X]) / (1 + X ^ q) =
      ∑ t ∈ Finset.range (m / q), X ^ (m - (t + 1) * q) := by
  let Q : (ZMod 2)[X] := ∑ t ∈ Finset.range (m / q), X ^ (m - (t + 1) * q)
  have htele : (1 + X ^ q) * Q + X ^ (m % q) = X ^ m := by
    have hmul : (1 + X ^ q) * Q =
        (∑ t ∈ Finset.range (m / q), X ^ (m - (t + 1) * q)) +
        ∑ t ∈ Finset.range (m / q), X ^ (m - t * q) := by
      rw [add_mul, one_mul, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro t ht
      have hlt : t < m / q := Finset.mem_range.mp ht
      have hle : (t + 1) * q ≤ m := by
        have h1 : t + 1 ≤ m / q := hlt
        exact le_trans (Nat.mul_le_mul_right q h1) (Nat.div_mul_le_self m q)
      rw [← pow_add]
      congr 1
      have hmul' : (t + 1) * q = t * q + q := by ring
      omega
    rw [hmul]
    have hind : ∀ k : ℕ, k * q ≤ m →
        ((∑ t ∈ Finset.range k, (X ^ (m - (t + 1) * q) : (ZMod 2)[X])) +
          ∑ t ∈ Finset.range k, X ^ (m - t * q)) + X ^ (m - k * q) = X ^ m := by
      intro k
      induction k with
      | zero =>
        intro _
        simp
      | succ k ih =>
        intro hk
        have hkle : k * q ≤ m := by
          have : k * q ≤ (k + 1) * q := Nat.mul_le_mul_right q (Nat.le_succ k)
          omega
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have hcancel : (X ^ (m - (k + 1) * q) : (ZMod 2)[X]) + X ^ (m - (k + 1) * q) = 0 :=
          poly_zmod2_add_self _
        calc
          ((∑ t ∈ Finset.range k, (X ^ (m - (t + 1) * q) : (ZMod 2)[X]) +
              X ^ (m - (k + 1) * q)) +
            (∑ t ∈ Finset.range k, X ^ (m - t * q) + X ^ (m - k * q))) +
              X ^ (m - (k + 1) * q)
              = ((∑ t ∈ Finset.range k, (X ^ (m - (t + 1) * q) : (ZMod 2)[X]) +
                  ∑ t ∈ Finset.range k, X ^ (m - t * q)) + X ^ (m - k * q)) +
                (X ^ (m - (k + 1) * q) + X ^ (m - (k + 1) * q)) := by ring
          _ = X ^ m := by rw [hcancel, add_zero, ih hkle]
    have hrem_eq : m % q = m - (m / q) * q := by
      have hdiv := Nat.div_add_mod m q
      rw [mul_comm] at hdiv
      omega
    rw [hrem_eq]
    exact hind (m / q) (Nat.div_mul_le_self m q)
  have hdegD : (1 + X ^ q : (ZMod 2)[X]).degree = q := by
    rw [add_comm]
    have h1lt : (1 : (ZMod 2)[X]).degree < (X ^ q : (ZMod 2)[X]).degree := by
      rw [Polynomial.degree_one, Polynomial.degree_X_pow]
      exact WithBot.coe_lt_coe.mpr hq
    rw [Polynomial.degree_add_eq_left_of_degree_lt h1lt, Polynomial.degree_X_pow]
  have hdegR : (X ^ (m % q) : (ZMod 2)[X]).degree < (1 + X ^ q : (ZMod 2)[X]).degree := by
    rw [Polynomial.degree_X_pow, hdegD]
    exact WithBot.coe_lt_coe.mpr (Nat.mod_lt m hq)
  exact poly_div_eq_of_eq_mul_add htele.symm hdegR

/-- Exact Hamming weight of a single isolated error `X^m` after division by `1 + X^q`
(Section 7, Equation (30)): `wt(X^m / (1 + X^q)) = m / q`. -/
theorem polyWeight_X_pow_div_one_add_X_pow {q : ℕ} (hq : 0 < q) (m : ℕ) :
    polyWeight ((X ^ m : (ZMod 2)[X]) / (1 + X ^ q)) = m / q := by
  classical
  rw [X_pow_div_one_add_X_pow hq m, polyWeight_eq_card_support]
  have hsup : (∑ t ∈ Finset.range (m / q), (X ^ (m - (t + 1) * q) : (ZMod 2)[X])).support =
      (Finset.range (m / q)).image (fun t ↦ m - (t + 1) * q) := by
    ext d
    simp only [Polynomial.mem_support_iff, Finset.mem_image, Finset.mem_range]
    rw [show (∑ t ∈ Finset.range (m / q), (X ^ (m - (t + 1) * q) : (ZMod 2)[X])).coeff d =
        ∑ t ∈ Finset.range (m / q), (X ^ (m - (t + 1) * q) : (ZMod 2)[X]).coeff d
        from map_sum (Polynomial.lcoeff (ZMod 2) d) _ _]
    simp only [Polynomial.coeff_X_pow]
    constructor
    · intro hne
      by_contra hall
      push Not at hall
      apply hne
      apply Finset.sum_eq_zero
      intro t ht
      have hne' : d ≠ m - (t + 1) * q := fun hEq ↦ hall t (Finset.mem_range.mp ht) hEq.symm
      simp [hne']
    · rintro ⟨t₀, ht₀, rfl⟩
      rw [Finset.sum_eq_single t₀]
      · simp
      · intro t ht hne
        have h1 : t < m / q := Finset.mem_range.mp ht
        have hle1 : (t + 1) * q ≤ m :=
          le_trans (Nat.mul_le_mul_right q h1) (Nat.div_mul_le_self m q)
        have hle0 : (t₀ + 1) * q ≤ m :=
          le_trans (Nat.mul_le_mul_right q ht₀) (Nat.div_mul_le_self m q)
        have hdiff : m - (t₀ + 1) * q ≠ m - (t + 1) * q := by
          intro hEq
          have hmulEq : (t₀ + 1) * q = (t + 1) * q := by omega
          have htEq : t₀ + 1 = t + 1 := Nat.eq_of_mul_eq_mul_right hq hmulEq
          exact hne (by omega)
        simp [hdiff]
      · intro hnot
        exact absurd (Finset.mem_range.mpr ht₀) hnot
  rw [hsup, Finset.card_image_of_injOn]
  · simp
  · intro t₁ ht₁ t₂ ht₂ hEq
    dsimp only at hEq
    have h1 : t₁ < m / q := Finset.mem_range.mp ht₁
    have h2 : t₂ < m / q := Finset.mem_range.mp ht₂
    have hle1 : (t₁ + 1) * q ≤ m :=
      le_trans (Nat.mul_le_mul_right q h1) (Nat.div_mul_le_self m q)
    have hle2 : (t₂ + 1) * q ≤ m :=
      le_trans (Nat.mul_le_mul_right q h2) (Nat.div_mul_le_self m q)
    have hmulEq : (t₁ + 1) * q = (t₂ + 1) * q := by omega
    have htEq : t₁ + 1 = t₂ + 1 := Nat.eq_of_mul_eq_mul_right hq hmulEq
    omega

/-- **Two-Term Polynomial Error-Propagation Upper Bound (Section 7, Equation (30))**:
For any binary error polynomial `e ∈ 𝔽₂[X]` of length at most `L` (`∀ k ≥ L, e.coeff k = 0`) and
`q > 0`, dividing by `1 + X^q` multiplies Hamming weight by at most `(L - 1) / q`. -/
theorem polyWeight_div_one_add_X_pow_le {L q : ℕ} (hq : 0 < q) {e : (ZMod 2)[X]}
    (hL : ∀ k, L ≤ k → e.coeff k = 0) :
    polyWeight (e / (1 + X ^ q)) ≤ ((L - 1) / q) * polyWeight e := by
  classical
  have he : e = ∑ m ∈ e.support, (X ^ m : (ZMod 2)[X]) := by
    ext d
    rw [show (∑ m ∈ e.support, (X ^ m : (ZMod 2)[X])).coeff d =
        ∑ m ∈ e.support, (X ^ m : (ZMod 2)[X]).coeff d
        from map_sum (Polynomial.lcoeff (ZMod 2) d) _ _]
    simp only [Polynomial.coeff_X_pow]
    by_cases hmem : d ∈ e.support
    · rw [Finset.sum_eq_single d]
      · have h1 : e.coeff d = 1 := by
          have hne := Polynomial.mem_support_iff.mp hmem
          generalize e.coeff d = b at hne ⊢
          fin_cases b
          · exact absurd rfl hne
          · rfl
        simp [h1]
      · intro b _ hne
        simp [Ne.symm hne]
      · intro hnot
        exact absurd hmem hnot
    · have h0 : e.coeff d = 0 := Polynomial.notMem_support_iff.mp hmem
      rw [h0]
      symm
      apply Finset.sum_eq_zero
      intro b hb
      have hne : d ≠ b := fun hEq ↦ hmem (hEq ▸ hb)
      simp [hne]
  conv_lhs => rw [he]
  rw [poly_sum_div]
  calc
    polyWeight (∑ m ∈ e.support, (X ^ m : (ZMod 2)[X]) / (1 + X ^ q))
        ≤ ∑ m ∈ e.support, polyWeight ((X ^ m : (ZMod 2)[X]) / (1 + X ^ q)) :=
          polyWeight_sum_le _ _
    _ = ∑ m ∈ e.support, (m / q) := by
          apply Finset.sum_congr rfl
          intro m _
          exact polyWeight_X_pow_div_one_add_X_pow hq m
    _ ≤ ∑ _m ∈ e.support, ((L - 1) / q) := by
          apply Finset.sum_le_sum
          intro m hm
          have hlt : m < L := by
            by_contra hge
            exact Polynomial.mem_support_iff.mp hm (hL m (Nat.le_of_not_lt hge))
          exact Nat.div_le_div_right (by omega)
    _ = ((L - 1) / q) * polyWeight e := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm, polyWeight_eq_card_support]

end ErrorPropagation

/-! ### Section 7: Coset Leaders, Binary Entropy, and Gilbert Volume Bounds (Eqs. (33)–(35)) -/

section GilbertEntropyBounds

/-- Base-2 binary entropy function `E(p) = H_e(p) / ln 2` (Section 7, Equations (34)–(35)). -/
noncomputable def binEntropyBits (p : ℝ) : ℝ :=
  Real.binEntropy p / Real.log 2

/-- Maximum-likelihood decoding returns a coset leader (Section 7, line 394): if `c ∈ C` achieves
the minimum Hamming distance `hammingDistInf y C`, then `y - c` is a coset leader of `C`. -/
theorem ml_decoding_isCosetLeader {ι : Type*} [Fintype ι]
    (C : TauCeti.LinearCode (ZMod 2) ι) (y c : ι → ZMod 2) (hc : c ∈ C)
    (hmin : hammingDist y c = TauCeti.hammingDistInf y (C : Set (ι → ZMod 2))) :
    C.IsCosetLeader (y - c) := by
  have hwt : hammingNorm (y - c) = hammingDist y c := by
    rw [hammingDist_eq_hammingNorm]
    have hsub : y - c = -y + c := by
      ext i
      simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply]
      rw [sub_eq_add_neg, zmod2_neg_eq, zmod2_neg_eq]
    rw [hsub]
  rw [TauCeti.LinearCode.isCosetLeader_iff]
  intro c' hc'
  have hcsub : c - c' ∈ C := C.sub_mem hc hc'
  have hdist : hammingNorm (y - c + c') = hammingDist y (c - c') := by
    rw [hammingDist_eq_hammingNorm]
    have hsub : -y + (c - c') = y - c + c' := by
      ext i
      simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply]
      rw [zmod2_neg_eq, sub_eq_add_neg, sub_eq_add_neg, zmod2_neg_eq, zmod2_neg_eq, add_assoc]
    rw [hsub]
  rw [hwt, hmin, hdist]
  exact TauCeti.hammingDistInf_le hcsub

/-- **Binary Hamming Ball Volume vs. Binary Entropy Bounds (Section 7, Equation (34))**:
For `1 ≤ N` and `2 * δ ≤ N`, the binary Hamming ball volume `∑_{i=0}^δ C(N, i)` satisfies
`2^{N * E(δ/N)} / (N + 1) ≤ hammingBallVolume 2 N δ ≤ 2^{N * E(δ/N)}`. -/
theorem binary_hammingBallVolume_bounds {N δ : ℕ} (hN : 1 ≤ N) (hδ : 2 * δ ≤ N) :
    (2 : ℝ) ^ ((N : ℝ) * binEntropyBits ((δ : ℝ) / N)) / (N + 1 : ℝ) ≤
      (TauCeti.hammingBallVolume 2 N δ : ℝ) ∧
    (TauCeti.hammingBallVolume 2 N δ : ℝ) ≤
      (2 : ℝ) ^ ((N : ℝ) * binEntropyBits ((δ : ℝ) / N)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hrpow : (2 : ℝ) ^ ((N : ℝ) * binEntropyBits ((δ : ℝ) / N)) =
      Real.exp ((N : ℝ) * Real.binEntropy ((δ : ℝ) / N)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    unfold binEntropyBits
    field_simp [ne_of_gt hlog2]
  have hvol : (TauCeti.hammingBallVolume 2 N δ : ℝ) =
      ∑ j ∈ Finset.range (δ + 1), (N.choose j : ℝ) := by
    rw [TauCeti.hammingBallVolume_def]
    push_cast
    apply Finset.sum_congr rfl
    intro j _
    norm_num
  rw [hrpow, hvol]
  constructor
  · have hle : δ ≤ N := by omega
    have hlow := Cslib.exp_mul_binEntropy_le_succ_mul_choose hle
    have hterm : (N.choose δ : ℝ) ≤ ∑ j ∈ Finset.range (δ + 1), (N.choose j : ℝ) :=
      Finset.single_le_sum (fun j _ ↦ Nat.cast_nonneg _)
        (Finset.mem_range.mpr (Nat.lt_succ_self δ))
    have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    rw [div_le_iff₀ hN1]
    calc
      Real.exp ((N : ℝ) * Real.binEntropy ((δ : ℝ) / N))
          ≤ ((N : ℝ) + 1) * (N.choose δ : ℝ) := hlow
      _ ≤ ((N : ℝ) + 1) * ∑ j ∈ Finset.range (δ + 1), (N.choose j : ℝ) :=
        mul_le_mul_of_nonneg_left hterm (le_of_lt hN1)
      _ = (∑ j ∈ Finset.range (δ + 1), (N.choose j : ℝ)) * ((N : ℝ) + 1) := mul_comm _ _
  · have hα0 : (0 : ℝ) ≤ (δ : ℝ) / N := by positivity
    have hαhalf : (δ : ℝ) / N ≤ 1 / 2 := by
      rw [div_le_iff₀ hNpos]
      have hcast : (2 : ℝ) * δ ≤ N := by exact_mod_cast hδ
      linarith
    have hr : (δ : ℝ) ≤ ((δ : ℝ) / N) * N := by
      rw [div_mul_cancel₀ _ (ne_of_gt hNpos)]
    exact Cslib.sum_choose_le_exp_mul_binEntropy hα0 hαhalf hr

/-- **Covering Radius Volume Lower Bound (Section 7, Equation (33))**:
For any binary linear code `C ⊆ 𝔽₂^N` of dimension `K = finrank C`,
`2^{N - K} ≤ hammingBallVolume 2 N (coveringRadius C)`. -/
theorem coveringRadius_volume_lower_bound {N : ℕ} (C : TauCeti.LinearCode (ZMod 2) (Fin N)) :
    2 ^ (N - Module.finrank (ZMod 2) C) ≤
      TauCeti.hammingBallVolume 2 N (TauCeti.coveringRadius (C : Set (Fin N → ZMod 2))) := by
  have hcov := TauCeti.pow_le_natCard_mul_hammingBallVolume_of_coveringRadius_le
    (C := (C : Set (Fin N → ZMod 2))) ⟨0, C.zero_mem⟩ (le_refl _)
  have hcardC : Nat.card (C : Set (Fin N → ZMod 2)) = 2 ^ Module.finrank (ZMod 2) C := by
    let b := Module.finBasis (ZMod 2) C
    have h1 : Nat.card (C : Set (Fin N → ZMod 2)) =
        Nat.card (Fin (Module.finrank (ZMod 2) C) → ZMod 2) :=
      Nat.card_congr b.equivFun.toEquiv
    rw [h1]
    simp [Nat.card_eq_fintype_card, ZMod.card]
  have hdimLe : Module.finrank (ZMod 2) C ≤ N := by
    have h := Submodule.finrank_le C
    simpa [Module.finrank_fin_fun] using h
  simp only [ZMod.card, Fintype.card_fin] at hcov
  rw [hcardC] at hcov
  have hmul : 2 ^ Module.finrank (ZMod 2) C * 2 ^ (N - Module.finrank (ZMod 2) C) ≤
      2 ^ Module.finrank (ZMod 2) C *
        TauCeti.hammingBallVolume 2 N (TauCeti.coveringRadius (C : Set (Fin N → ZMod 2))) := by
    rw [← pow_add, Nat.add_sub_of_le hdimLe]
    exact hcov
  exact Nat.le_of_mul_le_mul_left hmul (by positivity)

/-- **Gilbert Bound Existence (Section 7, Equation (33))**:
For every block length `N` and minimum distance `d ≥ 1`, there exists a nonempty binary code
`C ⊆ 𝔽₂^N` with minimum distance `≥ d`, covering radius `≤ d - 1`, and
`2^N ≤ |C| * hammingBallVolume 2 N (d - 1)`. -/
theorem exists_binary_code_gilbert_bound {N d : ℕ} (hd : 1 ≤ d) :
    ∃ C : Set (Fin N → ZMod 2), C.Nonempty ∧
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y) ∧
      TauCeti.coveringRadius C ≤ d - 1 ∧
      2 ^ N ≤ Nat.card C * TauCeti.hammingBallVolume 2 N (d - 1) := by
  simpa [ZMod.card, Fintype.card_fin] using
    (TauCeti.exists_code_gilbert_bound (ι := Fin N) (α := ZMod 2) hd)

/-- **Unique Existence of the Gilbert Distance Ratio (Section 7, Equation (35))**:
For every code rate `ρ ∈ [0, 1]`, there exists a unique relative distance `δ ∈ [0, 1/2]` such that
`binEntropyBits δ = 1 - ρ`. -/
theorem existsUnique_gilbert_ratio {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    ∃! δ : ℝ, δ ∈ Set.Icc (0 : ℝ) (1 / 2) ∧ binEntropyBits δ = 1 - ρ := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hcont : ContinuousOn binEntropyBits (Set.Icc (0 : ℝ) (1 / 2)) :=
    (Real.binEntropy_continuous.div_const (Real.log 2)).continuousOn
  have h0 : binEntropyBits 0 = 0 := by simp [binEntropyBits, Real.binEntropy_zero]
  have hhalf : binEntropyBits (1 / 2) = 1 := by
    unfold binEntropyBits
    rw [one_div, Real.binEntropy_two_inv, div_self (ne_of_gt hlog2)]
  have hmem : 1 - ρ ∈ Set.Icc (binEntropyBits 0) (binEntropyBits (1 / 2)) := by
    rw [h0, hhalf]
    exact ⟨by linarith, by linarith⟩
  rcases intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2) hcont hmem with ⟨δ, hδIcc, hδEq⟩
  have hmono : StrictMonoOn binEntropyBits (Set.Icc (0 : ℝ) (1 / 2)) := by
    intro x hx y hy hxy
    unfold binEntropyBits
    have hx' : x ∈ Set.Icc (0 : ℝ) (2⁻¹ : ℝ) := by simpa [one_div] using hx
    have hy' : y ∈ Set.Icc (0 : ℝ) (2⁻¹ : ℝ) := by simpa [one_div] using hy
    exact div_lt_div_of_pos_right (Real.binEntropy_strictMonoOn hx' hy' hxy) hlog2
  refine ⟨δ, ⟨hδIcc, hδEq⟩, ?_⟩
  intro δ' ⟨hδ'Icc, hδ'Eq⟩
  exact hmono.injOn hδ'Icc hδIcc (hδ'Eq.trans hδEq.symm)

end GilbertEntropyBounds

end Papers.arxiv_2512_02822
