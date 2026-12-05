module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meir Ariel, "High Memory Masked
   Convolutional Codes for PQC", arXiv:2510.15515, https://arxiv.org/abs/2510.15515. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import PaperLib.InformationTheory.Coding.SpherePacking
public import Papers.arxiv_2510_15515.Viterbi
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Positivity
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Structural Security, Polynomial-Division Error Propagation, and Gilbert Entropy Bounds

This module formalizes Sections 5 and 6 (Equations (32)–(35)) of Meir Ariel,
*High-Memory Masked Convolutional Codes for Post-Quantum Cryptography* (`arXiv:2510.15515`):

- **Section 5 (Rank Preservation)**: exact full-row-rank criterion for `convGenMatrix` and
  `sk.highMemGenMatrix`, lower bound `K - l ≤ (G_PQ + G_tilde).rank`, and invariance of rank under
  `S` and `R` (`sk.publicGenMatrix.rank = (G_PQ + G_tilde).rank`).
- **Section 5 (Column Randomness via Linear Tests)**: transitivity of `GL_K(ZMod 2)` on nonzero
  vectors and exact finite counting of linear-test outcomes `a ⬝ᵥ (S *ᵥ y) = 1` over `GL_K(ZMod 2)`,
  proving probability `2^(K - 1) / (2^K - 1)` (bias `1 / (2(2^K - 1))` from `1/2`).
- **Section 5 (Suppression of Low-Weight Duals / Left Kernel)**: algebraic characterization
  `w ᵥ* (G_PQ + G_tilde) = 0 ↔ w ᵥ* G_PQ = w ᵥ* G_tilde` and sufficient full-rank criterion when
  `G_PQ.generatedBy` intersects `maskSpan sk.maskSet` trivially.
- **Section 5 (Masking Entropy)**: exact count `|L|^K` of masking matrices and the concrete
  parameter bound `2^4643 < 5^2000 < 2^4644` (`≈ 4644` bits for `K = 2000, l = 5`).
- **Section 6 (Error Propagation `α`, Equations (32)–(35))**: exact identity relating total
  quotient weight to `wt(e) + α`, zero error propagation for monomials `q_j(x) = x^i`, and exact
  quotient formula and linear spread bound for two-term divisors `q_j(x) = 1 + x^q` (Equation (33)).
- **Section 6 (Gilbert / Binary Entropy Volume Bound)**: Chernoff upper bound
  `hammingBallVolume 2 N δ ≤ 2^(N * E(δ / N))`, covering-radius entropy lower bound
  `1 - K / N ≤ E(R_cov / N)`, and verified thresholds at code rates `ρ = 1/2, 1/3, 1/4`.
-/

namespace Papers.arxiv_2510_15515

public section

open Polynomial Matrix

/-! ## Section 5.1: Rank Preservation -/

/-- Exact full-row-rank characterization for `convGenMatrix K n mem ps` (Section 2, line 142;
Section 5, line 356): it has full row rank `K` if and only if `K = 0` or some `ps j ≠ 0`. -/
theorem rank_convGenMatrix_eq_iff {K n mem : ℕ}
    {ps : Fin n → Polynomial (ZMod 2)} (hdeg : ∀ j, (ps j).natDegree ≤ mem) :
    (convGenMatrix K n mem ps).rank = K ↔ K = 0 ∨ ∃ j : Fin n, ps j ≠ 0 := by
  constructor
  · intro hrank
    by_cases hK : K = 0
    · exact Or.inl hK
    · right
      by_contra hall
      push Not at hall
      have hzero : convGenMatrix K n mem ps = 0 := by
        ext r c
        have hce : c = interleaveIdxEquiv n (K + mem) ((interleaveIdxEquiv n (K + mem)).symm c) :=
          (Equiv.apply_symm_apply _ _).symm
        rw [hce, convGenMatrix_apply_equiv, hall]
        simp
      rw [hzero, Matrix.rank_zero] at hrank
      exact hK hrank.symm
  · rintro (rfl | hne)
    · have hzero : convGenMatrix 0 n mem ps = 0 := Subsingleton.elim _ _
      rw [hzero, Matrix.rank_zero]
    · have hinj : Function.Injective (convGenMatrix K n mem ps).vecMulLinear :=
        vecMul_convGenMatrix_injective hdeg hne
      rw [← Matrix.finrank_generatedBy, Matrix.generatedBy_def]
      have hfin := LinearEquiv.finrank_eq (LinearEquiv.ofInjective _ hinj)
      simpa using hfin.symm

/-- High-memory generator matrix `G_PQ` has full row rank `K` whenever some `p_j ≠ 0` and
`q_j ≠ 0` (Section 5, line 356). -/
theorem MCCPrivateKey.rank_highMemGenMatrix_eq {n K p q : ℕ} (sk : MCCPrivateKey n K p q)
    (hne : ∃ j : Fin n, sk.genP j ≠ 0 ∧ sk.genQ j ≠ 0) :
    sk.highMemGenMatrix.rank = K := by
  rw [MCCPrivateKey.highMemGenMatrix_eq,
    rank_convGenMatrix_eq_iff (natDegree_highMemPolyGen_le sk.hgenP_deg sk.hgenQ_deg)]
  right
  rcases hne with ⟨j, hp, hq⟩
  exact ⟨j, by rw [highMemPolyGen_apply]; exact mul_ne_zero hp hq⟩

/-- Rank subadditivity lower bound (Section 5, line 356):
if `G_PQ` has rank `K` and `G_tilde` has rank at most `l`, then `K - l ≤ (G_PQ + G_tilde).rank`. -/
theorem MCCPrivateKey.rank_add_mask_ge {n K p q l : ℕ} (sk : MCCPrivateKey n K p q)
    (hfull : sk.highMemGenMatrix.rank = K) (hmask : sk.mask.rank ≤ l) :
    K - l ≤ (sk.highMemGenMatrix + sk.mask).rank := by
  have hcancel : sk.highMemGenMatrix = (sk.highMemGenMatrix + sk.mask) + sk.mask := by
    ext r c
    simp only [Matrix.add_apply]
    rw [add_assoc, zmod2_add_self, add_zero]
  have hle : sk.highMemGenMatrix.rank ≤ (sk.highMemGenMatrix + sk.mask).rank + sk.mask.rank := by
    conv_lhs => rw [hcancel]
    exact Matrix.rank_add_le _ _
  omega

/-- Multiplication on the left by an invertible square matrix preserves rank. -/
private theorem rank_mul_of_isUnit_left {K N : ℕ} {S : Matrix (Fin K) (Fin K) (ZMod 2)}
    (hS : IsUnit S) (A : Matrix (Fin K) (Fin N) (ZMod 2)) :
    (S * A).rank = A.rank := by
  have hSinv : S⁻¹ * S = 1 :=
    Matrix.nonsing_inv_mul S (Matrix.isUnit_iff_isUnit_det S |>.mp hS)
  apply le_antisymm
  · exact Matrix.rank_mul_le_right S A
  · calc A.rank = ((1 : Matrix (Fin K) (Fin K) (ZMod 2)) * A).rank := by rw [Matrix.one_mul]
      _ = (S⁻¹ * (S * A)).rank := by rw [← Matrix.mul_assoc, hSinv]
      _ ≤ (S * A).rank := Matrix.rank_mul_le_right S⁻¹ (S * A)

/-- Multiplication on the right by an invertible square matrix preserves rank. -/
private theorem rank_mul_of_isUnit_right {K N : ℕ} (A : Matrix (Fin K) (Fin N) (ZMod 2))
    {R : Matrix (Fin N) (Fin N) (ZMod 2)} (hR : IsUnit R) :
    (A * R).rank = A.rank := by
  have hRinv : R * R⁻¹ = 1 :=
    Matrix.mul_nonsing_inv R (Matrix.isUnit_iff_isUnit_det R |>.mp hR)
  apply le_antisymm
  · exact Matrix.rank_mul_le_left A R
  · calc A.rank = (A * (1 : Matrix (Fin N) (Fin N) (ZMod 2))).rank := by rw [Matrix.mul_one]
      _ = ((A * R) * R⁻¹).rank := by rw [Matrix.mul_assoc, hRinv]
      _ ≤ (A * R).rank := Matrix.rank_mul_le_left (A * R) R⁻¹

/-- Rank preservation under scrambling `S` and permutation `R` (Section 5, line 358):
`rank(G) = rank(G_PQ + G_tilde)`. -/
theorem MCCPrivateKey.rank_publicGenMatrix_eq {n K p q : ℕ} (sk : MCCPrivateKey n K p q) :
    sk.publicGenMatrix.rank = (sk.highMemGenMatrix + sk.mask).rank := by
  rw [MCCPrivateKey.publicGenMatrix_eq]
  have hR : IsUnit sk.permMatrix :=
    ⟨⟨sk.permMatrix, sk.permMatrixᵀ, sk.permMatrix_mul_transpose, sk.transpose_mul_permMatrix⟩,
      rfl⟩
  rw [rank_mul_of_isUnit_right _ hR, rank_mul_of_isUnit_left sk.hS]

/-! ## Section 5.2: Column Randomness via Linear Tests over `GL_K(ZMod 2)` -/

private theorem zmod2_eq_zero_or_one_sec (c : ZMod 2) : c = 0 ∨ c = 1 := by
  revert c
  decide

/-- Transitivity of `GL_K(ZMod 2)` on nonzero vectors in `Fin K → ZMod 2`. -/
theorem exists_gl_mulVec_eq {K : ℕ} {y z : Fin K → ZMod 2} (hy : y ≠ 0) (hz : z ≠ 0) :
    ∃ S : Matrix.GeneralLinearGroup (Fin K) (ZMod 2),
      (S : Matrix (Fin K) (Fin K) (ZMod 2)) *ᵥ y = z := by
  classical
  let Py : Submodule (ZMod 2) (Fin K → ZMod 2) := Submodule.span (ZMod 2) {y}
  let Pz : Submodule (ZMod 2) (Fin K → ZMod 2) := Submodule.span (ZMod 2) {z}
  rcases Submodule.exists_isCompl Py with ⟨Qy, hQy⟩
  rcases Submodule.exists_isCompl Pz with ⟨Qz, hQz⟩
  have hPy_dim : Module.finrank (ZMod 2) Py = 1 := finrank_span_singleton hy
  have hPz_dim : Module.finrank (ZMod 2) Pz = 1 := finrank_span_singleton hz
  have hQy_dim : Module.finrank (ZMod 2) Qy = Module.finrank (ZMod 2) Qz := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hQy
    have h2 := Submodule.finrank_add_eq_of_isCompl hQz
    omega
  let eP : Py ≃ₗ[ZMod 2] Pz := LinearEquiv.ofFinrankEq Py Pz (by rw [hPy_dim, hPz_dim])
  let eQ : Qy ≃ₗ[ZMod 2] Qz := LinearEquiv.ofFinrankEq Qy Qz hQy_dim
  let eTotal : (Fin K → ZMod 2) ≃ₗ[ZMod 2] (Fin K → ZMod 2) :=
    (Submodule.prodEquivOfIsCompl Py Qy hQy).symm.trans
      ((eP.prodCongr eQ).trans (Submodule.prodEquivOfIsCompl Pz Qz hQz))
  have he_y : eTotal y = z := by
    have hy_mem : y ∈ Py := Submodule.subset_span (Set.mem_singleton y)
    have hpre : (Submodule.prodEquivOfIsCompl Py Qy hQy).symm y = (⟨y, hy_mem⟩, 0) := by
      apply (Submodule.prodEquivOfIsCompl Py Qy hQy).injective
      rw [LinearEquiv.apply_symm_apply]
      change y = y + 0
      simp
    simp only [eTotal, LinearEquiv.trans_apply, hpre, LinearEquiv.prodCongr_apply, map_zero]
    change (eP ⟨y, hy_mem⟩ : Fin K → ZMod 2) + 0 = z
    rw [add_zero]
    have hne : (eP ⟨y, hy_mem⟩ : Fin K → ZMod 2) ≠ 0 := by
      intro h0
      have he0 : eP ⟨y, hy_mem⟩ = 0 := Subtype.ext h0
      have hy0 : (⟨y, hy_mem⟩ : Py) = 0 := eP.injective (by simpa using he0)
      exact hy (congrArg Subtype.val hy0)
    have hmemz : (eP ⟨y, hy_mem⟩ : Fin K → ZMod 2) ∈ Pz := (eP ⟨y, hy_mem⟩).2
    rw [Submodule.mem_span_singleton] at hmemz
    rcases hmemz with ⟨c, hc⟩
    rcases zmod2_eq_zero_or_one_sec c with rfl | rfl
    · simp only [zero_smul] at hc
      exact absurd hc.symm hne
    · simpa using hc.symm
  let M : Matrix (Fin K) (Fin K) (ZMod 2) := LinearMap.toMatrix' eTotal.toLinearMap
  let Minv : Matrix (Fin K) (Fin K) (ZMod 2) := LinearMap.toMatrix' eTotal.symm.toLinearMap
  have hMM : M * Minv = 1 := by
    rw [← LinearMap.toMatrix'_mul]
    have hcomp : eTotal.toLinearMap * eTotal.symm.toLinearMap = LinearMap.id := by
      ext v
      simp
    rw [hcomp, LinearMap.toMatrix'_id]
  have hMM' : Minv * M = 1 := by
    rw [← LinearMap.toMatrix'_mul]
    have hcomp : eTotal.symm.toLinearMap * eTotal.toLinearMap = LinearMap.id := by
      ext v
      simp
    rw [hcomp, LinearMap.toMatrix'_id]
  refine ⟨⟨M, Minv, hMM, hMM'⟩, ?_⟩
  change M *ᵥ y = z
  rw [LinearMap.toMatrix'_mulVec]
  exact he_y

/-- Exact fiber-uniformity of the `GL_K(ZMod 2)` action on nonzero columns:
for any `y` and any nonzero `z₁, z₂`, the number of `S ∈ GL_K(ZMod 2)` sending
`y` to `z₁` equals the number sending `y` to `z₂`. -/
theorem card_gl_mulVec_eq_eq {K : ℕ} {y z₁ z₂ : Fin K → ZMod 2}
    (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) :
    (Finset.univ.filter fun S : Matrix.GeneralLinearGroup (Fin K) (ZMod 2) ↦
        (S : Matrix (Fin K) (Fin K) (ZMod 2)) *ᵥ y = z₁).card =
      (Finset.univ.filter fun S : Matrix.GeneralLinearGroup (Fin K) (ZMod 2) ↦
        (S : Matrix (Fin K) (Fin K) (ZMod 2)) *ᵥ y = z₂).card := by
  classical
  rcases exists_gl_mulVec_eq hz₁ hz₂ with ⟨T, hT⟩
  refine Finset.card_bij (fun S _ ↦ T * S) ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
    rw [Units.val_mul, ← Matrix.mulVec_mulVec, hS, hT]
  · intro S₁ _ S₂ _ hEq
    exact mul_left_cancel hEq
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    refine ⟨T⁻¹ * S, ?_, mul_inv_cancel_left T S⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Units.val_mul, ← Matrix.mulVec_mulVec, hS]
    have hTinv : (T⁻¹ : Matrix.GeneralLinearGroup (Fin K) (ZMod 2)).1 *ᵥ z₂ = z₁ := by
      rw [← hT, Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        Matrix.one_mulVec]
    exact hTinv

/-- Counting linear test outcomes over `Fin K → ZMod 2`: for any nonzero `a : Fin K → ZMod 2`,
exactly `2 ^ (K - 1)` vectors `v` satisfy `a ⬝ᵥ v = 1`. -/
private theorem card_dotProduct_eq_one {K : ℕ} {a : Fin K → ZMod 2} (ha : a ≠ 0) :
    (Finset.univ.filter fun v : Fin K → ZMod 2 ↦ a ⬝ᵥ v = 1).card = 2 ^ (K - 1) := by
  classical
  have hex : ∃ i : Fin K, a i ≠ 0 := by
    by_contra h
    push Not at h
    exact ha (funext h)
  rcases hex with ⟨i₀, hi₀⟩
  have hai : a i₀ = 1 := by
    rcases zmod2_eq_zero_or_one_sec (a i₀) with h0 | h1
    · exact absurd h0 hi₀
    · exact h1
  -- Flip coordinate `i₀` to swap `{a ⬝ᵥ v = 0}` and `{a ⬝ᵥ v = 1}`
  let flip : (Fin K → ZMod 2) → (Fin K → ZMod 2) := fun v j ↦ if j = i₀ then v j + 1 else v j
  have hflip_dot : ∀ v, a ⬝ᵥ flip v = a ⬝ᵥ v + 1 := by
    intro v
    simp only [dotProduct, flip]
    have hsplit : ∀ j : Fin K, a j * (if j = i₀ then v j + 1 else v j) =
        a j * v j + if j = i₀ then 1 else 0 := by
      intro j
      by_cases hj : j = i₀
      · subst hj; simp [hai, mul_add]
      · simp [hj]
    simp_rw [hsplit, Finset.sum_add_distrib]
    simp
  have hflip_inv : ∀ v, flip (flip v) = v := by
    intro v
    ext j
    by_cases hj : j = i₀
    · subst hj; simp [flip, add_assoc, zmod2_add_self]
    · simp [flip, hj]
  have hcard_eq :
      (Finset.univ.filter fun v : Fin K → ZMod 2 ↦ a ⬝ᵥ v = 1).card =
      (Finset.univ.filter fun v : Fin K → ZMod 2 ↦ a ⬝ᵥ v = 0).card := by
    refine Finset.card_bij (fun v _ ↦ flip v) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      rw [hflip_dot, hv, zmod2_add_self]
    · intro v₁ _ v₂ _ h
      have := congrArg flip h
      rwa [hflip_inv, hflip_inv] at this
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      refine ⟨flip v, ?_, hflip_inv v⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hflip_dot, hv, zero_add]
  have hsum :
      (Finset.univ.filter fun v : Fin K → ZMod 2 ↦ a ⬝ᵥ v = 1).card +
      (Finset.univ.filter fun v : Fin K → ZMod 2 ↦ a ⬝ᵥ v = 0).card = 2 ^ K := by
    have hdisj : Disjoint
        (Finset.univ.filter fun v : Fin K → ZMod 2 ↦ a ⬝ᵥ v = 1)
        (Finset.univ.filter fun v : Fin K → ZMod 2 ↦ a ⬝ᵥ v = 0) := by
      rw [Finset.disjoint_left]
      intro v h1 h0
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h0
      rw [h1] at h0
      exact absurd h0 (by decide)
    rw [← Finset.card_union_of_disjoint hdisj]
    have hunion :
        (Finset.univ.filter fun v : Fin K → ZMod 2 ↦ a ⬝ᵥ v = 1) ∪
        (Finset.univ.filter fun v : Fin K → ZMod 2 ↦ a ⬝ᵥ v = 0) = Finset.univ := by
      ext v
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rcases zmod2_eq_zero_or_one_sec (a ⬝ᵥ v) with h0 | h1
      · exact Or.inr h0
      · exact Or.inl h1
    rw [hunion, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hKpos : 1 ≤ K := Nat.pos_of_ne_zero (fun h0 ↦ by subst h0; exact Fin.elim0 i₀)
  have hpow : 2 ^ K = 2 * 2 ^ (K - 1) := by
    conv_lhs => rw [show K = (K - 1) + 1 by omega, pow_succ, mul_comm]
  omega

/-- **Column Randomness via Linear Tests Theorem** (Section 5, lines 360–364):
for any fixed nonzero column `y : Fin K → ZMod 2` and any nonzero linear test `a : Fin K → ZMod 2`,
the exact fraction of invertible matrices `S ∈ GL_K(ZMod 2)` yielding `a ⬝ᵥ (S *ᵥ y) = 1` satisfies
`(2^K - 1) * #{S | a ⬝ᵥ (S *ᵥ y) = 1} = 2^(K - 1) * |GL_K(ZMod 2)|`. -/
theorem card_gl_linear_test_eq_one {K : ℕ} {a y : Fin K → ZMod 2} (ha : a ≠ 0) (hy : y ≠ 0) :
    (2 ^ K - 1) *
      (Finset.univ.filter fun S : Matrix.GeneralLinearGroup (Fin K) (ZMod 2) ↦
        a ⬝ᵥ ((S : Matrix (Fin K) (Fin K) (ZMod 2)) *ᵥ y) = 1).card =
      2 ^ (K - 1) * Fintype.card (Matrix.GeneralLinearGroup (Fin K) (ZMod 2)) := by
  classical
  let GLK := Matrix.GeneralLinearGroup (Fin K) (ZMod 2)
  let nz : Finset (Fin K → ZMod 2) := Finset.univ.filter (· ≠ 0)
  let hit : Finset (Fin K → ZMod 2) := Finset.univ.filter (fun v ↦ a ⬝ᵥ v = 1)
  have hhit_sub : hit ⊆ nz := by
    intro v hv
    simp only [hit, nz, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    intro h0
    rw [h0, dotProduct_zero] at hv
    exact absurd hv (by decide)
  have hnz_card : nz.card = 2 ^ K - 1 := by
    have h0 : ({0} : Finset (Fin K → ZMod 2)).card = 1 := Finset.card_singleton 0
    have hcompl : nz = Finset.univ \ {0} := by
      ext v
      simp [nz]
    rw [hcompl, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fun,
      ZMod.card, Fintype.card_fin, h0]
  -- Every `S : GLK` maps `y ≠ 0` into `nz`
  have hmap_nz : ∀ S : GLK, (S : Matrix (Fin K) (Fin K) (ZMod 2)) *ᵥ y ∈ nz := by
    intro S
    simp only [nz, Finset.mem_filter, Finset.mem_univ, true_and]
    intro h0
    have h1 := congrArg (fun v ↦ (S⁻¹ : GLK).1 *ᵥ v) h0
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    exact hy h1
  let fiber : (Fin K → ZMod 2) → Finset GLK :=
    fun z ↦ Finset.univ.filter fun S : GLK ↦ (S : Matrix (Fin K) (Fin K) (ZMod 2)) *ᵥ y = z
  have hfiber_const : ∀ z ∈ nz, (fiber z).card = (fiber y).card := by
    intro z hz
    simp only [nz, Finset.mem_filter, Finset.mem_univ, true_and] at hz
    exact card_gl_mulVec_eq_eq hz hy
  have htotal : Fintype.card GLK = (2 ^ K - 1) * (fiber y).card := by
    have hbi : (Finset.univ : Finset GLK) = nz.biUnion fiber := by
      ext S
      simp only [Finset.mem_univ, Finset.mem_biUnion, true_iff, fiber]
      exact ⟨(S : Matrix (Fin K) (Fin K) (ZMod 2)) *ᵥ y, hmap_nz S, by simp⟩
    have hdisj : (nz : Set (Fin K → ZMod 2)).PairwiseDisjoint fiber := by
      intro z₁ _ z₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro S h1 h2
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (h1.symm.trans h2)
    rw [← Finset.card_univ, hbi, Finset.card_biUnion hdisj]
    rw [Finset.sum_congr rfl hfiber_const, Finset.sum_const, smul_eq_mul, hnz_card]
  have htest :
      (Finset.univ.filter fun S : GLK ↦
        a ⬝ᵥ ((S : Matrix (Fin K) (Fin K) (ZMod 2)) *ᵥ y) = 1).card =
      2 ^ (K - 1) * (fiber y).card := by
    have hbi :
        (Finset.univ.filter fun S : GLK ↦
          a ⬝ᵥ ((S : Matrix (Fin K) (Fin K) (ZMod 2)) *ᵥ y) = 1) =
        hit.biUnion fiber := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, hit, fiber]
      constructor
      · intro h
        exact ⟨(S : Matrix (Fin K) (Fin K) (ZMod 2)) *ᵥ y, h, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        exact hz
    have hdisj : (hit : Set (Fin K → ZMod 2)).PairwiseDisjoint fiber := by
      intro z₁ _ z₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro S h1 h2
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (h1.symm.trans h2)
    rw [hbi, Finset.card_biUnion hdisj]
    have hconst_hit : ∀ z ∈ hit, (fiber z).card = (fiber y).card :=
      fun z hz ↦ hfiber_const z (hhit_sub hz)
    rw [Finset.sum_congr rfl hconst_hit, Finset.sum_const, smul_eq_mul, card_dotProduct_eq_one ha]
  rw [htest, htotal]
  ring

/-! ## Section 5.3: Suppression of Low-Weight Duals (Left Kernel) -/

/-- Over `ZMod 2`, a vector `w ∈ F_2^K` satisfies `w (G_PQ + G_tilde) = 0` if and only if
`w G_PQ = w G_tilde` (Section 5, lines 366–370). -/
theorem vecMul_add_mask_eq_zero_iff {n K p q : ℕ} (sk : MCCPrivateKey n K p q)
    (w : Fin K → ZMod 2) :
    w ᵥ* (sk.highMemGenMatrix + sk.mask) = 0 ↔ w ᵥ* sk.highMemGenMatrix = w ᵥ* sk.mask := by
  rw [Matrix.vecMul_add]
  constructor
  · intro h
    ext c
    have hc := congrFun h c
    simp only [Pi.add_apply, Pi.zero_apply] at hc
    calc (w ᵥ* sk.highMemGenMatrix) c
        = (w ᵥ* sk.highMemGenMatrix) c + ((w ᵥ* sk.mask) c + (w ᵥ* sk.mask) c) := by
            rw [zmod2_add_self, add_zero]
      _ = ((w ᵥ* sk.highMemGenMatrix) c + (w ᵥ* sk.mask) c) + (w ᵥ* sk.mask) c := by abel
      _ = (w ᵥ* sk.mask) c := by rw [hc, zero_add]
  · intro h
    rw [h]
    ext c
    simp only [Pi.add_apply, Pi.zero_apply, zmod2_add_self]

/-- Any nonzero left-kernel vector `w` of `G_PQ + G_tilde` maps under `G_PQ` to a nonzero element
of `maskSpan sk.maskSet` (Section 5, line 370). -/
theorem vecMul_highMem_mem_maskSpan_of_left_ker {n K p q : ℕ} (sk : MCCPrivateKey n K p q)
    (hne : ∃ j : Fin n, sk.genP j ≠ 0 ∧ sk.genQ j ≠ 0)
    {w : Fin K → ZMod 2} (hw : w ≠ 0)
    (hker : w ᵥ* (sk.highMemGenMatrix + sk.mask) = 0) :
    w ᵥ* sk.highMemGenMatrix ≠ 0 ∧ w ᵥ* sk.highMemGenMatrix ∈ maskSpan sk.maskSet := by
  have heq := (vecMul_add_mask_eq_zero_iff sk w).mp hker
  have hinj : Function.Injective (fun v : Fin K → ZMod 2 ↦ v ᵥ* sk.highMemGenMatrix) := by
    rw [MCCPrivateKey.highMemGenMatrix_eq]
    rcases hne with ⟨j, hp, hq⟩
    exact vecMul_convGenMatrix_injective (natDegree_highMemPolyGen_le sk.hgenP_deg sk.hgenQ_deg)
      ⟨j, by rw [highMemPolyGen_apply]; exact mul_ne_zero hp hq⟩
  refine ⟨?_, ?_⟩
  · intro h0
    exact hw (hinj (by simpa [Matrix.zero_vecMul] using h0))
  · rw [heq]
    exact vecMul_mask_mem_maskSpan sk w

/-- Sufficient full-rank criterion for the public generator matrix `G` (Section 5, line 370):
if `G_PQ` has full row rank and its row space intersects `LS(L)` trivially, then `G_PQ + G_tilde`
and `G` both have exact full row rank `K`. -/
theorem MCCPrivateKey.rank_publicGenMatrix_eq_full_of_disjoint {n K p q : ℕ}
    (sk : MCCPrivateKey n K p q)
    (hne : ∃ j : Fin n, sk.genP j ≠ 0 ∧ sk.genQ j ≠ 0)
    (hdisj : Disjoint sk.highMemGenMatrix.generatedBy (maskSpan sk.maskSet)) :
    (sk.highMemGenMatrix + sk.mask).rank = K ∧ sk.publicGenMatrix.rank = K := by
  have hinj : Function.Injective (sk.highMemGenMatrix + sk.mask).vecMulLinear := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    by_contra hwne
    have hmem := vecMul_highMem_mem_maskSpan_of_left_ker sk hne hwne hw
    have hbot : w ᵥ* sk.highMemGenMatrix ∈ (⊥ : Submodule (ZMod 2) _) := by
      rw [← hdisj.eq_bot]
      exact ⟨Matrix.mem_generatedBy_iff.mpr ⟨w, rfl⟩, hmem.2⟩
    rw [Submodule.mem_bot] at hbot
    exact hmem.1 hbot
  have hr : (sk.highMemGenMatrix + sk.mask).rank = K := by
    rw [← Matrix.finrank_generatedBy, Matrix.generatedBy_def]
    have hfin := LinearEquiv.finrank_eq (LinearEquiv.ofInjective _ hinj)
    simpa using hfin.symm
  exact ⟨hr, sk.rank_publicGenMatrix_eq.trans hr⟩

/-! ## Section 5.4: Masking Entropy -/

/-- Exact count of `K × N` binary masking matrices whose rows are chosen from a pattern set `L`
(Section 5, line 372): there are `L.card ^ K` distinct masking matrices. -/
theorem card_maskingMatrices {K N : ℕ} (L : Finset (Fin N → ZMod 2)) :
    Nat.card { M : Matrix (Fin K) (Fin N) (ZMod 2) // ∀ r : Fin K, M r ∈ L } = L.card ^ K := by
  classical
  let e : { M : Matrix (Fin K) (Fin N) (ZMod 2) // ∀ r : Fin K, M r ∈ L } ≃ (Fin K → L) :=
    { toFun := fun M r ↦ ⟨M.1 r, M.2 r⟩
      invFun := fun f ↦ ⟨Matrix.of fun r ↦ (f r).1, fun r ↦ (f r).2⟩
      left_inv := fun M ↦ Subtype.ext (by ext r c; rfl)
      right_inv := fun f ↦ by ext r c; rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_coe,
    Fintype.card_fin]

/-- Concrete masking-entropy parameter bound (Section 5, line 372):
for `K = 2000` and `l = 5`, `2 ^ 4643 < 5 ^ 2000 < 2 ^ 4644` (`≈ 4644` bits of entropy). -/
theorem masking_entropy_2000_5 :
    2 ^ 4643 < 5 ^ 2000 ∧ 5 ^ 2000 < 2 ^ 4644 := by
  have h1 : 2 ^ 232 * 1142 < 5 ^ 100 * 1000 := by norm_num
  have h2 : 5 ^ 100 * 1000 < 2 ^ 232 * 1144 := by norm_num
  have h3 : 2 ^ 3 * 1000 ^ 20 < 1142 ^ 20 := by norm_num
  have h4 : 1144 ^ 20 < 2 ^ 4 * 1000 ^ 20 := by norm_num
  have hp2 : (2 ^ 232) ^ 20 = 2 ^ 4640 := by rw [← pow_mul]
  have hp5 : (5 ^ 100) ^ 20 = 5 ^ 2000 := by rw [← pow_mul]
  constructor
  · have hpow : (2 ^ 232 * 1142) ^ 20 < (5 ^ 100 * 1000) ^ 20 :=
      Nat.pow_lt_pow_left h1 (by norm_num)
    have hmul : 2 ^ 4643 * 1000 ^ 20 < 5 ^ 2000 * 1000 ^ 20 := by
      calc 2 ^ 4643 * 1000 ^ 20 = 2 ^ 4640 * (2 ^ 3 * 1000 ^ 20) := by
            rw [← mul_assoc, ← pow_add]
        _ < 2 ^ 4640 * 1142 ^ 20 := Nat.mul_lt_mul_of_pos_left h3 (by positivity)
        _ = (2 ^ 232 * 1142) ^ 20 := by rw [mul_pow, hp2]
        _ < (5 ^ 100 * 1000) ^ 20 := hpow
        _ = 5 ^ 2000 * 1000 ^ 20 := by rw [mul_pow, hp5]
    exact Nat.lt_of_mul_lt_mul_right hmul
  · have hpow : (5 ^ 100 * 1000) ^ 20 < (2 ^ 232 * 1144) ^ 20 :=
      Nat.pow_lt_pow_left h2 (by norm_num)
    have hmul : 5 ^ 2000 * 1000 ^ 20 < 2 ^ 4644 * 1000 ^ 20 := by
      calc 5 ^ 2000 * 1000 ^ 20 = (5 ^ 100 * 1000) ^ 20 := by rw [mul_pow, hp5]
        _ < (2 ^ 232 * 1144) ^ 20 := hpow
        _ = 2 ^ 4640 * 1144 ^ 20 := by rw [mul_pow, hp2]
        _ < 2 ^ 4640 * (2 ^ 4 * 1000 ^ 20) := Nat.mul_lt_mul_of_pos_left h4 (by positivity)
        _ = 2 ^ 4644 * 1000 ^ 20 := by rw [← mul_assoc, ← pow_add]
    exact Nat.lt_of_mul_lt_mul_right hmul

/-! ## Section 6.1: Polynomial-Division Error Propagation (Equations (32)–(35)) -/

/-- Additional errors `α` introduced by channel-wise polynomial division by `G_Q(x)`
(Equation (32), signed integer to avoid natural-number truncation when quotient weight drops). -/
noncomputable def polyDivExtraErrors {n L : ℕ} (genQ : Fin n → Polynomial (ZMod 2))
    (err : Fin (n * L) → ZMod 2) : ℤ :=
  ∑ j : Fin n,
    (((vecToPoly (deinterleave err j) / genQ j).support.card : ℤ) -
      (hammingNorm (deinterleave err j) : ℤ))

/-- Total post-division quotient weight equals `wt(err) + α` (Equations (32) and (35)). -/
theorem sum_quotient_weight_eq_add_alpha {n L : ℕ} (genQ : Fin n → Polynomial (ZMod 2))
    (err : Fin (n * L) → ZMod 2) :
    (∑ j : Fin n, ((vecToPoly (deinterleave err j) / genQ j).support.card : ℤ)) =
      (hammingNorm err : ℤ) + polyDivExtraErrors genQ err := by
  rw [polyDivExtraErrors, Finset.sum_sub_distrib, hammingNorm_eq_sum_deinterleave]
  push_cast
  ring

/-- Exact coefficient formula for polynomial division by a monomial `X ^ i` over `ZMod 2`. -/
theorem coeff_div_X_pow (f : Polynomial (ZMod 2)) (i k : ℕ) :
    (f / X ^ i).coeff k = f.coeff (k + i) := by
  have hm : (X ^ i : Polynomial (ZMod 2)).Monic := monic_X_pow i
  -- Define shifted polynomial g with g.coeff k = f.coeff (k + i) and remainder r
  let g : Polynomial (ZMod 2) :=
    ∑ m ∈ f.support.filter (i ≤ ·), C (f.coeff m) * X ^ (m - i)
  let r : Polynomial (ZMod 2) :=
    ∑ m ∈ f.support.filter (· < i), C (f.coeff m) * X ^ m
  have hg_coeff : ∀ k, g.coeff k = f.coeff (k + i) := by
    intro k
    have hsum : g.coeff k =
        ∑ m ∈ f.support.filter (i ≤ ·), (C (f.coeff m) * X ^ (m - i)).coeff k := by
      simp [g]
    rw [hsum]
    simp_rw [coeff_C_mul, coeff_X_pow]
    by_cases hmem : k + i ∈ f.support
    · rw [Finset.sum_eq_single (k + i)]
      · simp
      · intro m hm hne
        have hmi : i ≤ m := (Finset.mem_filter.mp hm).2
        have hsub : k ≠ m - i := by omega
        simp [hsub]
      · intro habs
        exact False.elim (habs (Finset.mem_filter.mpr ⟨hmem, by omega⟩))
    · have hf0 : f.coeff (k + i) = 0 := notMem_support_iff.mp hmem
      rw [hf0]
      apply Finset.sum_eq_zero
      intro m hm
      have hmi : i ≤ m := (Finset.mem_filter.mp hm).2
      by_cases hsub : k = m - i
      · have hmeq : m = k + i := by omega
        subst hmeq
        exact False.elim (hmem (Finset.mem_filter.mp hm).1)
      · simp [hsub]
  have hdecomp : f = X ^ i * g + r := by
    ext m
    rw [coeff_add, coeff_X_pow_mul']
    have hr_coeff : r.coeff m = if m < i then f.coeff m else 0 := by
      have hsum : r.coeff m =
          ∑ t ∈ f.support.filter (· < i), (C (f.coeff t) * X ^ t).coeff m := by
        simp [r]
      rw [hsum]
      simp_rw [coeff_C_mul, coeff_X_pow]
      by_cases hmi : m < i
      · simp only [hmi, ↓reduceIte]
        by_cases hmem : m ∈ f.support
        · rw [Finset.sum_eq_single m]
          · simp
          · intro t _ hne; simp [Ne.symm hne]
          · intro habs; exact False.elim (habs (Finset.mem_filter.mpr ⟨hmem, hmi⟩))
        · rw [notMem_support_iff.mp hmem]
          apply Finset.sum_eq_zero
          intro t ht
          have hne : m ≠ t := fun h ↦ hmem (h ▸ (Finset.mem_filter.mp ht).1)
          simp [hne]
      · simp only [hmi, ↓reduceIte]
        apply Finset.sum_eq_zero
        intro t ht
        have hti : t < i := (Finset.mem_filter.mp ht).2
        have hne : m ≠ t := by omega
        simp [hne]
    rw [hr_coeff]
    by_cases hmi : i ≤ m
    · have hnotlt : ¬ m < i := by omega
      simp only [hmi, hnotlt, ↓reduceIte, add_zero, hg_coeff]
      congr 1
      omega
    · have hlt : m < i := by omega
      simp [hmi, hlt]
  have hr_deg : r.degree < (X ^ i : Polynomial (ZMod 2)).degree := by
    rw [Polynomial.degree_X_pow]
    by_cases hr0 : r = 0
    · rw [hr0, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe i
    · rw [Polynomial.degree_eq_natDegree hr0]
      norm_cast
      by_contra hge
      have hle : i ≤ r.natDegree := Nat.le_of_not_lt hge
      have hlc : r.coeff r.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hr0
      have hrc : r.coeff r.natDegree = 0 := by
        have hsum : r.coeff r.natDegree =
            ∑ t ∈ f.support.filter (· < i), (C (f.coeff t) * X ^ t).coeff r.natDegree := by
          simp [r]
        rw [hsum]
        apply Finset.sum_eq_zero
        intro t ht
        have hti : t < i := (Finset.mem_filter.mp ht).2
        rw [coeff_C_mul, coeff_X_pow]
        have hne : r.natDegree ≠ t := by omega
        simp [hne]
      exact hlc hrc
  have hdiv_eq : f / X ^ i = g := by
    rw [hdecomp, mul_comm (X ^ i) g, (poly_mul_add_div_eq (pow_ne_zero i X_ne_zero)).1]
    have hrdiv : r / X ^ i = 0 := by
      rw [Polynomial.div_def, hm.leadingCoeff, inv_one, map_one, one_mul, mul_one,
        Polynomial.divByMonic_eq_zero_iff hm]
      exact hr_deg
    rw [hrdiv, add_zero]
  rw [hdiv_eq, hg_coeff]

/-- **Monomial No-Error-Propagation Theorem** (Section 6, line 394):
dividing by a monomial `q_j(x) = x^i` never increases Hamming weight (`wt(f / x^i) ≤ wt(f)`). -/
theorem card_support_div_X_pow_le (f : Polynomial (ZMod 2)) (i : ℕ) :
    (f / X ^ i).support.card ≤ f.support.card := by
  refine Finset.card_le_card_of_injOn (fun k ↦ k + i) ?_ ?_
  · intro k hk
    rw [Finset.mem_coe, mem_support_iff] at hk ⊢
    rwa [coeff_div_X_pow] at hk
  · intro k₁ _ k₂ _ h
    dsimp only at h
    omega

/-- When every high-memory divisor is a monomial `q_j(x) = x^{idx j}`, the additional error count
`α` is nonpositive (`α ≤ 0`, zero error propagation; Section 6, line 394). -/
theorem polyDivExtraErrors_monomial_nonpos {n L : ℕ} (idx : Fin n → ℕ)
    (err : Fin (n * L) → ZMod 2) :
    polyDivExtraErrors (fun j ↦ X ^ idx j) err ≤ 0 := by
  rw [polyDivExtraErrors]
  apply Finset.sum_nonpos
  intro j _
  have hle : (vecToPoly (deinterleave err j) / X ^ idx j).support.card ≤
      hammingNorm (deinterleave err j) := by
    rw [← card_support_vecToPoly]
    exact card_support_div_X_pow_le _ _
  omega

/-- Exact linearity of polynomial division over `Polynomial (ZMod 2)`:
`(f + g) / Q = f / Q + g / Q` for any divisor `Q : Polynomial (ZMod 2)`. -/
theorem poly_add_div (f g Q : Polynomial (ZMod 2)) :
    (f + g) / Q = f / Q + g / Q := by
  by_cases hQ : Q = 0
  · subst hQ; simp
  · have hm := monic_of_ne_zero_zmod2 hQ
    have hdiv : ∀ p : Polynomial (ZMod 2), p / Q = p /ₘ Q := fun p ↦ by
      rw [Polynomial.div_def, hm.leadingCoeff, inv_one, map_one, one_mul, mul_one]
    rw [hdiv, hdiv, hdiv, Polynomial.add_divByMonic]

/-- Linearity of polynomial division over finite sums. -/
theorem poly_sum_div {ι : Type*} (s : Finset ι) (f : ι → Polynomial (ZMod 2))
    (Q : Polynomial (ZMod 2)) :
    (∑ i ∈ s, f i) / Q = ∑ i ∈ s, f i / Q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, poly_add_div, ih, Finset.sum_insert ha]

/-- **Exact Quotient Formula for Two-Term Polynomial `1 + x^q`** (Equation (33), Section 6):
for `q ≥ 1` and any monomial error `x^d`,
`x^d / (1 + x^q) = ∑ s ∈ Finset.range (d / q), x^(s * q + d % q)`. -/
theorem X_pow_div_one_add_X_pow {q : ℕ} (hq : 0 < q) (d : ℕ) :
    (X ^ d : Polynomial (ZMod 2)) / (1 + X ^ q) =
      ∑ s ∈ Finset.range (d / q), X ^ (s * q + d % q) := by
  set Q : Polynomial (ZMod 2) := 1 + X ^ q
  set m := d / q
  set r := d % q
  have hQ_deg : Q.natDegree = q := by
    have hlt : (1 : Polynomial (ZMod 2)).natDegree < (X ^ q : Polynomial (ZMod 2)).natDegree := by
      rw [natDegree_one, natDegree_X_pow]
      exact hq
    rw [natDegree_add_eq_right_of_natDegree_lt hlt, natDegree_X_pow]
  have hQ_ne : Q ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hQ_deg
    omega
  have hQ_monic : Q.Monic := monic_of_ne_zero_zmod2 hQ_ne
  -- Telescoping identity: (∑_{s < m} X^(s*q + r)) * (1 + X^q) + X^r = X^d over ZMod 2
  have htele :
      (∑ s ∈ Finset.range m, (X : Polynomial (ZMod 2)) ^ (s * q + r)) * Q + X ^ r = X ^ d := by
    have hmul :
        (∑ s ∈ Finset.range m, (X : Polynomial (ZMod 2)) ^ (s * q + r)) * Q =
        (∑ s ∈ Finset.range m, (X : Polynomial (ZMod 2)) ^ (s * q + r)) +
        (∑ s ∈ Finset.range m, (X : Polynomial (ZMod 2)) ^ ((s + 1) * q + r)) := by
      simp only [Q, mul_add, mul_one, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← pow_add]
      congr 1
      ring
    rw [hmul]
    have hshift :
        (∑ s ∈ Finset.range m, (X : Polynomial (ZMod 2)) ^ (s * q + r)) +
        (∑ s ∈ Finset.range m, (X : Polynomial (ZMod 2)) ^ ((s + 1) * q + r)) + X ^ r =
        X ^ (m * q + r) := by
      clear hQ_deg hQ_ne hQ_monic hmul
      induction m with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have hself : (X : Polynomial (ZMod 2)) ^ (k * q + r) +
            (X : Polynomial (ZMod 2)) ^ (k * q + r) = 0 := by
          ext j
          rw [coeff_add, coeff_zero, zmod2_add_self]
        calc (∑ s ∈ Finset.range k, X ^ (s * q + r)) + X ^ (k * q + r) +
              ((∑ s ∈ Finset.range k, X ^ ((s + 1) * q + r)) + X ^ ((k + 1) * q + r)) + X ^ r
            = ((∑ s ∈ Finset.range k, X ^ (s * q + r)) +
                (∑ s ∈ Finset.range k, X ^ ((s + 1) * q + r)) + X ^ r) +
                X ^ (k * q + r) + X ^ ((k + 1) * q + r) := by abel
          _ = X ^ (k * q + r) + X ^ (k * q + r) + X ^ ((k + 1) * q + r) := by rw [ih]
          _ = X ^ ((k + 1) * q + r) := by rw [hself, zero_add]
    rw [hshift]
    congr 1
    have hdm := Nat.div_add_mod d q
    change d / q * q + d % q = d
    linarith
  have hr_div : (X ^ r : Polynomial (ZMod 2)) / Q = 0 := by
    rw [Polynomial.div_def, hQ_monic.leadingCoeff, inv_one, map_one, one_mul, mul_one,
      Polynomial.divByMonic_eq_zero_iff hQ_monic]
    rw [Polynomial.degree_X_pow, Polynomial.degree_eq_natDegree hQ_ne, hQ_deg]
    exact WithBot.coe_lt_coe.mpr (Nat.mod_lt d hq)
  rw [← htele, (poly_mul_add_div_eq hQ_ne).1, hr_div, add_zero]

/-- Subadditivity of support cardinality for sums of polynomials. -/
private theorem card_support_sum_le {ι : Type*} (s : Finset ι) (f : ι → Polynomial (ZMod 2)) :
    (∑ i ∈ s, f i).support.card ≤ ∑ i ∈ s, (f i).support.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hsub : (f a + ∑ i ∈ s, f i).support ⊆ (f a).support ∪ (∑ i ∈ s, f i).support :=
      Polynomial.support_add
    exact ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans
      (Nat.add_le_add_left ih _)

/-- **Two-Term Error-Spread Upper Bound** (Equation (33), Section 6):
for `q ≥ 1` and any error polynomial `f` of length `L` (`∀ k ≥ L, f.coeff k = 0`),
dividing by `1 + x^q` amplifies Hamming weight by at most `⌊(L - 1) / q⌋`. -/
theorem card_support_div_one_add_X_pow_le {q L : ℕ} (hq : 0 < q)
    {f : Polynomial (ZMod 2)} (hf : ∀ k, L ≤ k → f.coeff k = 0) :
    (f / (1 + X ^ q)).support.card ≤ ((L - 1) / q) * f.support.card := by
  have hf_sum : f = ∑ d ∈ f.support, (X : Polynomial (ZMod 2)) ^ d := by
    ext k
    have hsum : (∑ d ∈ f.support, (X : Polynomial (ZMod 2)) ^ d).coeff k =
        ∑ d ∈ f.support, ((X : Polynomial (ZMod 2)) ^ d).coeff k := by
      simp
    rw [hsum]
    simp_rw [coeff_X_pow]
    by_cases hmem : k ∈ f.support
    · rw [Finset.sum_eq_single k]
      · have hne : f.coeff k ≠ 0 := mem_support_iff.mp hmem
        rcases zmod2_eq_zero_or_one_sec (f.coeff k) with h0 | h1
        · exact absurd h0 hne
        · simp [h1]
      · intro d _ hne; simp [Ne.symm hne]
      · intro habs; exact False.elim (habs hmem)
    · rw [notMem_support_iff.mp hmem]
      symm
      apply Finset.sum_eq_zero
      intro d hd
      have hne : k ≠ d := fun h ↦ hmem (h ▸ hd)
      simp [hne]
  conv_lhs => rw [hf_sum, poly_sum_div]
  refine (card_support_sum_le f.support _).trans ?_
  calc ∑ d ∈ f.support, ((X : Polynomial (ZMod 2)) ^ d / (1 + X ^ q)).support.card
      ≤ ∑ d ∈ f.support, (L - 1) / q := by
        refine Finset.sum_le_sum fun d hd ↦ ?_
        rw [X_pow_div_one_add_X_pow hq d]
        have hd_lt : d < L := by
          by_contra hge
          exact (mem_support_iff.mp hd) (hf d (Nat.le_of_not_lt hge))
        calc (∑ s ∈ Finset.range (d / q), (X : Polynomial (ZMod 2)) ^ (s * q + d % q)).support.card
            ≤ ∑ s ∈ Finset.range (d / q),
                ((X : Polynomial (ZMod 2)) ^ (s * q + d % q)).support.card :=
              card_support_sum_le _ _
          _ ≤ ∑ _s ∈ Finset.range (d / q), 1 := by
              refine Finset.sum_le_sum fun s _ ↦ ?_
              rw [Polynomial.support_X_pow]
              exact le_rfl
          _ = d / q := by simp
          _ ≤ (L - 1) / q := Nat.div_le_div_right (by omega)
    _ = ((L - 1) / q) * f.support.card := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-! ## Section 6.2: Binary Entropy and Gilbert Volume Bound -/

/-- Base-2 binary entropy `E(p) = binEntropy p / log 2` (Section 6, lines 421–431). -/
noncomputable def binEntropy2 (p : ℝ) : ℝ :=
  Real.binEntropy p / Real.log 2

/-- Base-2 binary entropy is strictly increasing on `[0, 1/2]`. -/
theorem binEntropy2_strictMonoOn : StrictMonoOn binEntropy2 (Set.Icc 0 (2⁻¹ : ℝ)) := by
  intro x hx y hy hxy
  rw [binEntropy2, binEntropy2]
  exact div_lt_div_of_pos_right (Real.binEntropy_strictMonoOn hx hy hxy) (Real.log_pos one_lt_two)

/-- Identity `2 ^ (N * E(p)) = p ^ (-N * p) * (1 - p) ^ (-N * (1 - p))` rewritten in exponential
form for `p ∈ (0, 1)`. -/
private theorem two_rpow_mul_binEntropy2 (N : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (2 : ℝ) ^ ((N : ℝ) * binEntropy2 p) =
      (p ^ ((N : ℝ) * p) * (1 - p) ^ ((N : ℝ) * (1 - p)))⁻¹ := by
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos one_lt_two)
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), binEntropy2,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [Real.negMulLog]
  have hexp :
      Real.log 2 * ((N : ℝ) * ((-p * Real.log p + -(1 - p) * Real.log (1 - p)) / Real.log 2)) =
      -(((N : ℝ) * p) * Real.log p + ((N : ℝ) * (1 - p)) * Real.log (1 - p)) := by
    field_simp [hlog2]
    ring
  rw [hexp, Real.exp_neg, Real.exp_add]
  rw [Real.rpow_def_of_pos hp0, Real.rpow_def_of_pos h1p,
    mul_comm (Real.log p), mul_comm (Real.log (1 - p))]

/-- **Chernoff / Binary Entropy Upper Bound on the Binary Hamming Ball Volume**
(Section 6, lines 419–422):
for `0 < δ` and `2 * δ ≤ N`, `∑_{i ≤ δ} C(N, i) ≤ 2 ^ (N * E(δ / N))`. -/
theorem hammingBallVolume_le_two_rpow_binEntropy2 {N δ : ℕ} (hδ : 0 < δ) (h2 : 2 * δ ≤ N) :
    (TauCeti.hammingBallVolume 2 N δ : ℝ) ≤ (2 : ℝ) ^ ((N : ℝ) * binEntropy2 ((δ : ℝ) / N)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  set p : ℝ := (δ : ℝ) / N
  have hp0 : 0 < p := div_pos (by exact_mod_cast hδ) hNpos
  have hp_half : p ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hNpos (by norm_num)]
    have : (2 : ℝ) * δ ≤ N := by exact_mod_cast h2
    linarith
  have hp1 : p < 1 := lt_of_le_of_lt hp_half (by norm_num)
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hratio : p / (1 - p) ≤ 1 := by
    rw [div_le_one h1p]
    linarith
  have hvol : (TauCeti.hammingBallVolume 2 N δ : ℝ) =
      ∑ i ∈ Finset.range (δ + 1), (N.choose i : ℝ) := by
    rw [TauCeti.hammingBallVolume_def]
    push_cast
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp
  have hterm : ∀ i ∈ Finset.range (δ + 1),
      p ^ δ * (1 - p) ^ (N - δ) ≤ p ^ i * (1 - p) ^ (N - i) := by
    intro i hi
    have hiδ : i ≤ δ := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hδN : δ ≤ N := by omega
    have hiN : i ≤ N := hiδ.trans hδN
    have h1 : p ^ δ * (1 - p) ^ (N - δ) =
        (p ^ i * (1 - p) ^ (N - i)) * (p / (1 - p)) ^ (δ - i) := by
      have hp_split : p ^ δ = p ^ i * p ^ (δ - i) := by
        rw [← pow_add, Nat.add_sub_of_le hiδ]
      have h1p_split : (1 - p) ^ (N - i) = (1 - p) ^ (N - δ) * (1 - p) ^ (δ - i) := by
        rw [← pow_add, show N - δ + (δ - i) = N - i by omega]
      rw [hp_split, h1p_split, div_pow (a := p)]
      field_simp [pow_ne_zero _ (ne_of_gt h1p)]
    rw [h1]
    have hpow_le : (p / (1 - p)) ^ (δ - i) ≤ 1 :=
      pow_le_one₀ (div_nonneg (le_of_lt hp0) (le_of_lt h1p)) hratio
    exact mul_le_of_le_one_right (by positivity) hpow_le
  have hbinom :
      p ^ δ * (1 - p) ^ (N - δ) * (∑ i ∈ Finset.range (δ + 1), (N.choose i : ℝ)) ≤ 1 := by
    calc p ^ δ * (1 - p) ^ (N - δ) * (∑ i ∈ Finset.range (δ + 1), (N.choose i : ℝ))
        = ∑ i ∈ Finset.range (δ + 1), (N.choose i : ℝ) * (p ^ δ * (1 - p) ^ (N - δ)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ ∑ i ∈ Finset.range (δ + 1), (N.choose i : ℝ) * (p ^ i * (1 - p) ^ (N - i)) :=
            Finset.sum_le_sum fun i hi ↦
              mul_le_mul_of_nonneg_left (hterm i hi) (Nat.cast_nonneg _)
      _ ≤ ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * (p ^ i * (1 - p) ^ (N - i)) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.range_mono (by omega)) fun i _ _ ↦ by positivity
      _ = (p + (1 - p)) ^ N := by
            rw [add_pow]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = 1 := by ring
  have hNp : (N : ℝ) * p = (δ : ℝ) := mul_div_cancel₀ _ (ne_of_gt hNpos)
  have hN1p : (N : ℝ) * (1 - p) = ((N - δ : ℕ) : ℝ) := by
    rw [mul_sub, mul_one, hNp, Nat.cast_sub (by omega)]
  have hpow_eq :
      p ^ ((N : ℝ) * p) * (1 - p) ^ ((N : ℝ) * (1 - p)) = p ^ δ * (1 - p) ^ (N - δ) := by
    rw [hNp, hN1p, Real.rpow_natCast, Real.rpow_natCast]
  rw [hvol, two_rpow_mul_binEntropy2 N hp0 hp1, hpow_eq]
  have hpos : 0 < p ^ δ * (1 - p) ^ (N - δ) := by positivity
  rw [← one_div, le_div_iff₀' hpos]
  exact hbinom

/-- **Covering-Radius / Gilbert Entropy Lower Bound** (Section 6, lines 415–426):
for any binary linear code `C ⊆ F_2^N` of dimension `K` with covering radius `R = coveringRadius C`
satisfying `0 < R` and `2 * R ≤ N`, we have `1 - K / N ≤ E(R / N)`. -/
theorem one_sub_rate_le_binEntropy2_coveringRadius {N : ℕ}
    (C : TauCeti.LinearCode (ZMod 2) (Fin N))
    (hR0 : 0 < TauCeti.coveringRadius (C : Set (Fin N → ZMod 2)))
    (h2R : 2 * TauCeti.coveringRadius (C : Set (Fin N → ZMod 2)) ≤ N) :
    1 - (Module.finrank (ZMod 2) C : ℝ) / N ≤
      binEntropy2 ((TauCeti.coveringRadius (C : Set (Fin N → ZMod 2)) : ℝ) / N) := by
  classical
  set R := TauCeti.coveringRadius (C : Set (Fin N → ZMod 2))
  set K := Module.finrank (ZMod 2) C
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hcov : 2 ^ N ≤ Nat.card (C : Set (Fin N → ZMod 2)) * TauCeti.hammingBallVolume 2 N R := by
    have h := TauCeti.pow_le_natCard_mul_hammingBallVolume_of_coveringRadius_le
      (C := (C : Set (Fin N → ZMod 2))) ⟨0, SetLike.mem_coe.mpr C.zero_mem⟩ le_rfl
    simpa [ZMod.card, Fintype.card_fin] using h
  have hcardC : Nat.card (C : Set (Fin N → ZMod 2)) = 2 ^ K := by
    change Nat.card C = 2 ^ K
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
  rw [hcardC] at hcov
  have hKle : K ≤ N := by
    have h1 := Submodule.finrank_le C
    simpa [Module.finrank_pi] using h1
  have hvol_ge : (2 : ℝ) ^ (N - K) ≤ (TauCeti.hammingBallVolume 2 N R : ℝ) := by
    have hnat : 2 ^ (N - K) ≤ TauCeti.hammingBallVolume 2 N R := by
      have hmul : 2 ^ K * 2 ^ (N - K) ≤ 2 ^ K * TauCeti.hammingBallVolume 2 N R := by
        rw [← pow_add, show K + (N - K) = N by omega]
        exact hcov
      exact Nat.le_of_mul_le_mul_left hmul (by positivity)
    exact_mod_cast hnat
  have hchain : (2 : ℝ) ^ ((N - K : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((N : ℝ) * binEntropy2 ((R : ℝ) / N)) := by
    rw [Real.rpow_natCast]
    exact hvol_ge.trans (hammingBallVolume_le_two_rpow_binEntropy2 hR0 h2R)
  have hexp : ((N - K : ℕ) : ℝ) ≤ (N : ℝ) * binEntropy2 ((R : ℝ) / N) := by
    have hlog := Real.log_le_log (by positivity) hchain
    rw [Real.log_rpow (by norm_num), Real.log_rpow (by norm_num)] at hlog
    exact le_of_mul_le_mul_right hlog (Real.log_pos one_lt_two)
  rw [Nat.cast_sub hKle] at hexp
  have hdiv : ((N : ℝ) - (K : ℝ)) / (N : ℝ) ≤ binEntropy2 ((R : ℝ) / N) :=
    (div_le_iff₀ hNpos).mpr (by linarith)
  have hsplit : ((N : ℝ) - (K : ℝ)) / (N : ℝ) = 1 - (K : ℝ) / (N : ℝ) := by
    rw [sub_div, div_self (ne_of_gt hNpos)]
  rwa [hsplit] at hdiv

/-- Helper comparing `binEntropy2 (a / b)` against a rational threshold `r / s` using pure
integer power inequalities (avoiding transcendental approximations). -/
private theorem binEntropy2_lt_iff_pow {a b r s : ℕ}
    (ha : 0 < a) (hab : a < b) (hs : 0 < s) :
    binEntropy2 ((a : ℝ) / b) < (r : ℝ) / s ↔
      (b : ℝ) ^ (b * s) <
        (2 : ℝ) ^ (r * b) * (a : ℝ) ^ (a * s) * ((b - a : ℕ) : ℝ) ^ ((b - a) * s) := by
  have hbpos : (0 : ℝ) < b := by exact_mod_cast (lt_trans ha hab)
  have hspos : (0 : ℝ) < s := by exact_mod_cast hs
  have hapos : (0 : ℝ) < a := by exact_mod_cast ha
  have hbapos : (0 : ℝ) < ((b - a : ℕ) : ℝ) := by exact_mod_cast (show 0 < b - a by omega)
  have hp0 : 0 < (a : ℝ) / b := div_pos hapos hbpos
  have hp1 : (a : ℝ) / b < 1 := (div_lt_one hbpos).mpr (by exact_mod_cast hab)
  have h1p : 1 - (a : ℝ) / b = ((b - a : ℕ) : ℝ) / b := by
    rw [one_sub_div (ne_of_gt hbpos), Nat.cast_sub (le_of_lt hab)]
  have h2pow :
      (2 : ℝ) ^ ((b * s : ℕ) * binEntropy2 ((a : ℝ) / b)) =
        (b : ℝ) ^ (b * s) / ((a : ℝ) ^ (a * s) * ((b - a : ℕ) : ℝ) ^ ((b - a) * s)) := by
    rw [two_rpow_mul_binEntropy2 (b * s) hp0 hp1, h1p]
    have he1 : ((b * s : ℕ) : ℝ) * ((a : ℝ) / b) = ((a * s : ℕ) : ℝ) := by
      push_cast; field_simp [ne_of_gt hbpos]
    have he2 : ((b * s : ℕ) : ℝ) * (((b - a : ℕ) : ℝ) / b) = (((b - a) * s : ℕ) : ℝ) := by
      push_cast; field_simp [ne_of_gt hbpos]
    rw [he1, he2, Real.rpow_natCast, Real.rpow_natCast, div_pow, div_pow,
      div_mul_div_comm, ← pow_add, show a * s + (b - a) * s = b * s by
        rw [← add_mul, Nat.add_sub_of_le (le_of_lt hab)], inv_div]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hbs_pos : (0 : ℝ) < (b * s : ℕ) := by exact_mod_cast Nat.mul_pos (lt_trans ha hab) hs
  have hiff1 : binEntropy2 ((a : ℝ) / b) < (r : ℝ) / s ↔
      ((b * s : ℕ) : ℝ) * binEntropy2 ((a : ℝ) / b) < ((r * b : ℕ) : ℝ) := by
    constructor
    · intro h
      have := mul_lt_mul_of_pos_left h hbs_pos
      have hrhs : ((b * s : ℕ) : ℝ) * ((r : ℝ) / s) = ((r * b : ℕ) : ℝ) := by
        push_cast; field_simp [ne_of_gt hspos]
      rwa [hrhs] at this
    · intro h
      have hrhs : ((b * s : ℕ) : ℝ) * ((r : ℝ) / s) = ((r * b : ℕ) : ℝ) := by
        push_cast; field_simp [ne_of_gt hspos]
      rw [← hrhs] at h
      exact lt_of_mul_lt_mul_left h (le_of_lt hbs_pos)
  rw [hiff1]
  have hiff2 :
      ((b * s : ℕ) : ℝ) * binEntropy2 ((a : ℝ) / b) < ((r * b : ℕ) : ℝ) ↔
      (2 : ℝ) ^ (((b * s : ℕ) : ℝ) * binEntropy2 ((a : ℝ) / b)) < (2 : ℝ) ^ ((r * b : ℕ) : ℝ) := by
    constructor
    · intro h; exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two h
    · intro h
      have hlog := Real.log_lt_log (by positivity) h
      rw [Real.log_rpow (by norm_num), Real.log_rpow (by norm_num)] at hlog
      exact lt_of_mul_lt_mul_right hlog (le_of_lt hlog2)
  rw [hiff2, h2pow, Real.rpow_natCast, div_lt_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

/-- Mirror helper for `r / s < binEntropy2 (a / b)`. -/
private theorem lt_binEntropy2_iff_pow {a b r s : ℕ}
    (ha : 0 < a) (hab : a < b) (hs : 0 < s) :
    (r : ℝ) / s < binEntropy2 ((a : ℝ) / b) ↔
      (2 : ℝ) ^ (r * b) * (a : ℝ) ^ (a * s) * ((b - a : ℕ) : ℝ) ^ ((b - a) * s) <
        (b : ℝ) ^ (b * s) := by
  have hbpos : (0 : ℝ) < b := by exact_mod_cast (lt_trans ha hab)
  have hspos : (0 : ℝ) < s := by exact_mod_cast hs
  have hapos : (0 : ℝ) < a := by exact_mod_cast ha
  have hbapos : (0 : ℝ) < ((b - a : ℕ) : ℝ) := by exact_mod_cast (show 0 < b - a by omega)
  have hp0 : 0 < (a : ℝ) / b := div_pos hapos hbpos
  have hp1 : (a : ℝ) / b < 1 := (div_lt_one hbpos).mpr (by exact_mod_cast hab)
  have h1p : 1 - (a : ℝ) / b = ((b - a : ℕ) : ℝ) / b := by
    rw [one_sub_div (ne_of_gt hbpos), Nat.cast_sub (le_of_lt hab)]
  have h2pow :
      (2 : ℝ) ^ ((b * s : ℕ) * binEntropy2 ((a : ℝ) / b)) =
        (b : ℝ) ^ (b * s) / ((a : ℝ) ^ (a * s) * ((b - a : ℕ) : ℝ) ^ ((b - a) * s)) := by
    rw [two_rpow_mul_binEntropy2 (b * s) hp0 hp1, h1p]
    have he1 : ((b * s : ℕ) : ℝ) * ((a : ℝ) / b) = ((a * s : ℕ) : ℝ) := by
      push_cast; field_simp [ne_of_gt hbpos]
    have he2 : ((b * s : ℕ) : ℝ) * (((b - a : ℕ) : ℝ) / b) = (((b - a) * s : ℕ) : ℝ) := by
      push_cast; field_simp [ne_of_gt hbpos]
    rw [he1, he2, Real.rpow_natCast, Real.rpow_natCast, div_pow, div_pow,
      div_mul_div_comm, ← pow_add, show a * s + (b - a) * s = b * s by
        rw [← add_mul, Nat.add_sub_of_le (le_of_lt hab)], inv_div]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hbs_pos : (0 : ℝ) < (b * s : ℕ) := by exact_mod_cast Nat.mul_pos (lt_trans ha hab) hs
  have hiff1 : (r : ℝ) / s < binEntropy2 ((a : ℝ) / b) ↔
      ((r * b : ℕ) : ℝ) < ((b * s : ℕ) : ℝ) * binEntropy2 ((a : ℝ) / b) := by
    constructor
    · intro h
      have := mul_lt_mul_of_pos_left h hbs_pos
      have hlhs : ((b * s : ℕ) : ℝ) * ((r : ℝ) / s) = ((r * b : ℕ) : ℝ) := by
        push_cast; field_simp [ne_of_gt hspos]
      rwa [hlhs] at this
    · intro h
      have hlhs : ((b * s : ℕ) : ℝ) * ((r : ℝ) / s) = ((r * b : ℕ) : ℝ) := by
        push_cast; field_simp [ne_of_gt hspos]
      rw [← hlhs] at h
      exact lt_of_mul_lt_mul_left h (le_of_lt hbs_pos)
  rw [hiff1]
  have hiff2 :
      ((r * b : ℕ) : ℝ) < ((b * s : ℕ) : ℝ) * binEntropy2 ((a : ℝ) / b) ↔
      (2 : ℝ) ^ ((r * b : ℕ) : ℝ) < (2 : ℝ) ^ (((b * s : ℕ) : ℝ) * binEntropy2 ((a : ℝ) / b)) := by
    constructor
    · intro h; exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two h
    · intro h
      have hlog := Real.log_lt_log (by positivity) h
      rw [Real.log_rpow (by norm_num), Real.log_rpow (by norm_num)] at hlog
      exact lt_of_mul_lt_mul_right hlog (le_of_lt hlog2)
  rw [hiff2, h2pow, Real.rpow_natCast, lt_div_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

/-- Verified Gilbert entropy threshold for code rate `ρ = 1/2` (Section 6, line 429):
the solution to `E(δ / N) = 1/2` lies strictly in `(0.11, 0.111)`. -/
theorem binEntropy2_rate_half_bracket :
    binEntropy2 (11 / 100 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < binEntropy2 (111 / 1000 : ℝ) := by
  constructor
  · have h := (binEntropy2_lt_iff_pow (a := 11) (b := 100) (r := 1) (s := 2)
      (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
    simpa using h
  · have h12 : (1 / 2 : ℝ) < binEntropy2 ((12 : ℝ) / 109) := by
      have h := (lt_binEntropy2_iff_pow (a := 12) (b := 109) (r := 1) (s := 2)
        (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
      simpa using h
    have hmono : binEntropy2 ((12 : ℝ) / 109) < binEntropy2 (111 / 1000 : ℝ) :=
      binEntropy2_strictMonoOn ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
    exact lt_trans h12 hmono

/-- Verified Gilbert entropy threshold for code rate `ρ = 1/3` (Section 6, line 431):
the solution to `E(δ / N) = 2/3` lies strictly in `(0.173, 0.175)` (specifically `(4/23, 7/40)`). -/
theorem binEntropy2_rate_third_bracket :
    binEntropy2 (173 / 1000 : ℝ) < 2 / 3 ∧ (2 / 3 : ℝ) < binEntropy2 (175 / 1000 : ℝ) := by
  constructor
  · have h4 : binEntropy2 ((4 : ℝ) / 23) < 2 / 3 := by
      have h := (binEntropy2_lt_iff_pow (a := 4) (b := 23) (r := 2) (s := 3)
        (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
      simpa using h
    have hmono : binEntropy2 (173 / 1000 : ℝ) < binEntropy2 ((4 : ℝ) / 23) :=
      binEntropy2_strictMonoOn ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
    exact lt_trans hmono h4
  · have h7 : (2 / 3 : ℝ) < binEntropy2 ((7 : ℝ) / 40) := by
      have h := (lt_binEntropy2_iff_pow (a := 7) (b := 40) (r := 2) (s := 3)
        (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
      simpa using h
    simpa [show (7 : ℝ) / 40 = 175 / 1000 by norm_num] using h7

/-- Verified Gilbert entropy threshold for code rate `ρ = 1/4` (Section 6, line 431):
the solution to `E(δ / N) = 3/4` lies strictly in `(0.214, 0.215)`. -/
theorem binEntropy2_rate_quarter_bracket :
    binEntropy2 (214 / 1000 : ℝ) < 3 / 4 ∧ (3 / 4 : ℝ) < binEntropy2 (215 / 1000 : ℝ) := by
  constructor
  · have h3 : binEntropy2 ((3 : ℝ) / 14) < 3 / 4 := by
      have h := (binEntropy2_lt_iff_pow (a := 3) (b := 14) (r := 3) (s := 4)
        (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
      simpa using h
    have hmono : binEntropy2 (214 / 1000 : ℝ) < binEntropy2 ((3 : ℝ) / 14) :=
      binEntropy2_strictMonoOn ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
    exact lt_trans hmono h3
  · -- `215/1000 = 43/200`, and `3/4 * 200 = 150` is exact, so all exponents stay ≤ 200.
    have h43 : (3 / 4 : ℝ) < binEntropy2 ((43 : ℝ) / 200) := by
      have hp0 : 0 < (43 : ℝ) / 200 := by norm_num
      have hp1 : (43 : ℝ) / 200 < 1 := by norm_num
      have h2pow :
          (2 : ℝ) ^ (((200 : ℕ) : ℝ) * binEntropy2 ((43 : ℝ) / 200)) =
            (200 : ℝ) ^ 200 / ((43 : ℝ) ^ 43 * (157 : ℝ) ^ 157) := by
        rw [two_rpow_mul_binEntropy2 200 hp0 hp1]
        have h1 : ((200 : ℕ) : ℝ) * ((43 : ℝ) / 200) = ((43 : ℕ) : ℝ) := by norm_num
        have h2 : ((200 : ℕ) : ℝ) * (1 - (43 : ℝ) / 200) = ((157 : ℕ) : ℝ) := by norm_num
        have h3 : 1 - (43 : ℝ) / 200 = (157 : ℝ) / 200 := by norm_num
        rw [h1, h2, h3, Real.rpow_natCast, Real.rpow_natCast, div_pow, div_pow,
          div_mul_div_comm, ← pow_add, show (43 : ℕ) + 157 = 200 by norm_num, inv_div]
      have hpow_lt : (2 : ℝ) ^ 150 * (43 : ℝ) ^ 43 * (157 : ℝ) ^ 157 < (200 : ℝ) ^ 200 := by
        norm_num
      have hcmp :
          (2 : ℝ) ^ (150 : ℝ) < (2 : ℝ) ^ (((200 : ℕ) : ℝ) * binEntropy2 ((43 : ℝ) / 200)) := by
        rw [h2pow, show (150 : ℝ) = ((150 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
          lt_div_iff₀ (by positivity)]
        linarith
      have hlog := Real.log_lt_log (by positivity) hcmp
      rw [Real.log_rpow (by norm_num), Real.log_rpow (by norm_num)] at hlog
      have hexp := lt_of_mul_lt_mul_right hlog (le_of_lt (Real.log_pos one_lt_two))
      norm_num at hexp
      linarith
    simpa [show (43 : ℝ) / 200 = 215 / 1000 by norm_num] using h43

end

end Papers.arxiv_2510_15515
