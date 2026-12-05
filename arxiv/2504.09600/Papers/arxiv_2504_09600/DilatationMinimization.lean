module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Phoebus Rosakis,
"Uniqueness for Some Mixed Problems of Nonlinear Elastostatics", arXiv:2504.09600 (v1),
https://arxiv.org/abs/2504.09600. Original paper copyright (c) 2025 Phoebus Rosakis,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See Papers/arxiv-2504.09600/README.md.
-/

public import Papers.arxiv_2504_09600.PrincipalStretches

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Strict Baker--Ericksen Inequalities and Dilatation Energy Minimization

This module derives the strict Baker--Ericksen inequalities from strict rank-one convexity of an
isotropic stored energy on $\mathrm{Lin}_+$ and proves Mizel's theorem that conformal matrices
strictly minimize any $C^2$ isotropic strictly rank-one convex stored energy on determinant level
sets $\mathcal{A}_J$ (without requiring growth hypotheses at infinity).

## Main declarations

- `Papers.«arxiv-2504.09600».strict_baker_ericksen_of_isStrictRankOneConvexEnergy`: strict
Baker--Ericksen
  inequalities $(\mu_i \partial_i \Phi(\mu) - \mu_j \partial_j \Phi(\mu))(\mu_i - \mu_j) > 0$
  for $\mu_i \ne \mu_j$.
- `Papers.«arxiv-2504.09600».strict_min_dilatationEnergy_on_detLevelSet`,
  `Papers.«arxiv-2504.09600».ge_dilatationEnergy_of_mem_linPos`,
  `Papers.«arxiv-2504.09600».eq_dilatationEnergy_iff_mem_conformalSet`: strict minimization
  $W(F) > \varphi(J)$ on $\mathcal{A}_J \setminus \mathcal{C}$, global lower bound
  $W(F) \ge \varphi(\det F)$ on $\mathrm{Lin}_+$, and equality characterization
  $W(F) = \varphi(\det F) \iff F \in \mathcal{C}$.

## Source correspondence

Corresponds to `UniquenessMixed.tex`:
- Section 4 (`\label{s4}`), `\eqref{sbe}`:
  `Papers.«arxiv-2504.09600».strict_baker_ericksen_of_isStrictRankOneConvexEnergy`.
- Section 5 (`\label{s5}`), `\label{l8}`:
  `Papers.«arxiv-2504.09600».strict_min_dilatationEnergy_on_detLevelSet`,
  `Papers.«arxiv-2504.09600».ge_dilatationEnergy_of_mem_linPos`,
  `Papers.«arxiv-2504.09600».eq_dilatationEnergy_iff_mem_conformalSet`.
-/

public section

namespace Papers.arxiv_2504_09600

open Filter Metric Set
open scoped Matrix Matrix.Norms.Frobenius ContDiff Topology

private lemma sum_two_ite {N : ℕ} {i j : Fin N} (hij : i ≠ j) (a b : ℝ) :
    (∑ k : Fin N, if k = i then a else if k = j then b else 0) = a + b := by
  have hsplit : ∀ k : Fin N,
      (if k = i then a else if k = j then b else 0) =
        (if k = i then a else 0) + (if k = j then b else 0) := by
    intro k
    rcases eq_or_ne k i with rfl | hki
    · simp [hij]
    · simp [hki]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]
  simp


/-! ### Strict Baker--Ericksen Inequalities and Dilatation Energy Minimization -/

/-- Strict Baker--Ericksen inequalities: for a $C^2$ isotropic stored-energy function $W$ that is
strictly rank-one convex on $\mathrm{Lin}_+$, every $\mu \in \mathbb{R}_+^N$ and every pair of
indices $i, j$ with $\mu_i \ne \mu_j$ satisfy
$(\mu_i \partial_i \Phi(\mu) - \mu_j \partial_j \Phi(\mu))(\mu_i - \mu_j) > 0$, where
$\Phi = \text{`stretchRep W`}$. -/
theorem strict_baker_ericksen_of_isStrictRankOneConvexEnergy {N : ℕ}
    {W : Matrix (Fin N) (Fin N) ℝ → ℝ}
    (hW : IsStoredEnergy W) (hiso : IsIsotropicEnergy W)
    (hroc : IsStrictRankOneConvexEnergy W) {μ : Fin N → ℝ} (hμ : μ ∈ posOrthant N)
    {i j : Fin N} (hneq : μ i ≠ μ j) :
    (μ i * stretchPartial (stretchRep W) μ i -
      μ j * stretchPartial (stretchRep W) μ j) * (μ i - μ j) > 0 := by
  have hij : i ≠ j := fun h ↦ hneq (congrArg μ h)
  -- Assume without loss of generality that `μ j < μ i` by symmetry in `(i, j)`.
  suffices h_ord : ∀ {a b : Fin N}, a ≠ b → μ b < μ a →
      (μ a * stretchPartial (stretchRep W) μ a -
        μ b * stretchPartial (stretchRep W) μ b) * (μ a - μ b) > 0 by
    rcases lt_or_gt_of_ne hneq with hlt | hgt
    · have h := h_ord hij.symm hlt
      linarith
    · exact h_ord hij hgt
  intro a b hab hlt
  have hμa : 0 < μ a := mem_posOrthant_iff.mp hμ a
  have hμb : 0 < μ b := mem_posOrthant_iff.mp hμ b
  have hsum_pos : 0 < μ a + μ b := add_pos hμa hμb
  let s : ℝ := 2 * (μ a - μ b) / (μ a + μ b)
  have hs_pos : 0 < s := div_pos (by linarith) hsum_pos
  let c : ℝ := (μ a - μ b) / (μ a + μ b)
  let t : ℝ := 2 * √(μ a * μ b) / (μ a + μ b)
  have hcs_sq : c ^ 2 + t ^ 2 = 1 := by
    dsimp only [c, t]
    rw [div_pow, div_pow, mul_pow, Real.sq_sqrt (mul_pos hμa hμb).le]
    field_simp [hsum_pos.ne']
    ring
  let e : Fin 2 ⊕ {k : Fin N // k ≠ a ∧ k ≠ b} ≃ Fin N :=
    { toFun := Sum.elim (Fin.cons a (Fin.cons b finZeroElim)) Subtype.val
      invFun := fun k ↦
        if hka : k = a then Sum.inl 0
        else if hkb : k = b then Sum.inl 1
        else Sum.inr ⟨k, hka, hkb⟩
      left_inv := by
        rintro (x | ⟨k, hka, hkb⟩)
        · fin_cases x <;> simp [hab.symm]
        · simp [hka, hkb]
      right_inv := fun k ↦ by
        rcases eq_or_ne k a with rfl | hka
        · simp
        · rcases eq_or_ne k b with rfl | hkb
          · simp [hab.symm]
          · simp [hka, hkb] }
  let B_R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![c, -t], ![t, c]]
  let B_Q : Matrix (Fin 2) (Fin 2) ℝ := -B_R
  have hBR_orth : B_Rᵀ * B_R = 1 := by
    ext x y
    fin_cases x <;> fin_cases y <;>
      simp [B_R, Matrix.mul_apply, Fin.sum_univ_two] <;>
      linarith [hcs_sq]
  have hBR_det : B_R.det = 1 := by
    simp [B_R, Matrix.det_fin_two]
    linarith [hcs_sq]
  have hBQ_orth : B_Qᵀ * B_Q = 1 := by
    simp [B_Q, hBR_orth]
  have hBQ_det : B_Q.det = 1 := by
    simp [B_Q, Matrix.det_neg, Fintype.card_fin, hBR_det]
  let Q : Matrix (Fin N) (Fin N) ℝ := Matrix.reindex e e (Matrix.fromBlocks B_Q 0 0 1)
  let R : Matrix (Fin N) (Fin N) ℝ := Matrix.reindex e e (Matrix.fromBlocks B_R 0 0 1)
  have h_reind_orthPos (B : Matrix (Fin 2) (Fin 2) ℝ) (hBo : Bᵀ * B = 1) (hBd : B.det = 1) :
      Matrix.reindex e e (Matrix.fromBlocks B 0 0 1) ∈ orthPos N := by
    rw [mem_orthPos_iff]
    refine ⟨?_, ?_⟩
    · calc (Matrix.reindex e e (Matrix.fromBlocks B 0 0 1))ᵀ *
              Matrix.reindex e e (Matrix.fromBlocks B 0 0 1)
          = Matrix.reindex e e
              ((Matrix.fromBlocks B 0 0 (1 : Matrix {k : Fin N // k ≠ a ∧ k ≠ b} _ ℝ))ᵀ *
                Matrix.fromBlocks B 0 0 1) := by
              simp [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
        _ = Matrix.reindex e e 1 := by
              rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
              simp [hBo, Matrix.fromBlocks_one]
        _ = 1 := by simp
    · rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, hBd, Matrix.det_one, mul_one]
  have hQ_mem : Q ∈ orthPos N := h_reind_orthPos B_Q hBQ_orth hBQ_det
  have hR_mem : R ∈ orthPos N := h_reind_orthPos B_R hBR_orth hBR_det
  let F : Matrix (Fin N) (Fin N) ℝ := Matrix.diagonal μ
  have hF_mem : F ∈ linPos N := diagonal_mem_linPos_of_mem_posOrthant hμ
  let A : Matrix (Fin N) (Fin N) ℝ := Q * F * R
  have hA_mem : A ∈ linPos N := mul_mem_linPos_of_orthPos hF_mem hQ_mem hR_mem
  have hWA : W A = W F := isIsotropicEnergy_iff.mp hiso F hF_mem Q hQ_mem R hR_mem
  -- Express `F` in the reindexed block basis `e`.
  let d₂ : Fin 2 → ℝ := ![μ a, μ b]
  let d_rem : {k : Fin N // k ≠ a ∧ k ≠ b} → ℝ := fun k ↦ μ k.1
  have hF_reind : F = Matrix.reindex e e (Matrix.fromBlocks (Matrix.diagonal d₂) 0 0
      (Matrix.diagonal d_rem)) := by
    ext r col
    obtain ⟨u, rfl⟩ := e.surjective r
    obtain ⟨v, rfl⟩ := e.surjective col
    simp only [F, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
    rcases u with xr | ⟨kr, hkra, hkrb⟩ <;> rcases v with xs | ⟨ks, hksa, hksb⟩
    · fin_cases xr <;> fin_cases xs <;>
        simp [e, d₂, hab, hab.symm]
    · fin_cases xr <;> simp [e, hksa.symm, hksb.symm]
    · fin_cases xs <;> simp [e, hkra, hkrb]
    · rcases eq_or_ne kr ks with rfl | hne_k
      · simp [e, d_rem]
      · simp [e, Subtype.ext_iff, hne_k]
  let M₂ : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of ![![μ a * (1 - s), s * √(μ a * μ b)], ![-s * √(μ a * μ b), μ b * (1 + s)]]
  have hM₂_eq : B_Q * Matrix.diagonal d₂ * B_R = M₂ := by
    have hsq_ab : (√(μ a * μ b)) ^ 2 = μ a * μ b := Real.sq_sqrt (mul_pos hμa hμb).le
    have hmul_ab : √(μ a * μ b) * √(μ a * μ b) = μ a * μ b :=
      Real.mul_self_sqrt (mul_pos hμa hμb).le
    have h_mul_apply_diag (x y : Fin 2) :
        (B_Q * Matrix.diagonal d₂ * B_R) x y =
          (B_Q x 0 * μ a) * B_R 0 y + (B_Q x 1 * μ b) * B_R 1 y := by
      rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.mul_apply,
        Fin.sum_univ_two, Fin.sum_univ_two]
      simp [d₂]
    have hmul_00 : (B_Q * Matrix.diagonal d₂ * B_R) 0 0 = -(c ^ 2 * μ a) + t ^ 2 * μ b := by
      rw [h_mul_apply_diag]; simp [B_Q, B_R]; ring
    have hmul_01 : (B_Q * Matrix.diagonal d₂ * B_R) 0 1 = c * t * (μ a + μ b) := by
      rw [h_mul_apply_diag]; simp [B_Q, B_R]; ring
    have hmul_10 : (B_Q * Matrix.diagonal d₂ * B_R) 1 0 = -c * t * (μ a + μ b) := by
      rw [h_mul_apply_diag]; simp [B_Q, B_R]; ring
    have hmul_11 : (B_Q * Matrix.diagonal d₂ * B_R) 1 1 = t ^ 2 * μ a - c ^ 2 * μ b := by
      rw [h_mul_apply_diag]; simp [B_Q, B_R]; ring
    ext x y
    fin_cases x <;> fin_cases y
    · change (B_Q * Matrix.diagonal d₂ * B_R) 0 0 = μ a * (1 - s)
      rw [hmul_00]; dsimp only [c, t, s]; field_simp [hsum_pos.ne']
      rw [hsq_ab]; ring
    · change (B_Q * Matrix.diagonal d₂ * B_R) 0 1 = s * √(μ a * μ b)
      rw [hmul_01]; dsimp only [c, t, s]; field_simp [hsum_pos.ne']
    · change (B_Q * Matrix.diagonal d₂ * B_R) 1 0 = -s * √(μ a * μ b)
      rw [hmul_10]; dsimp only [c, t, s]; field_simp [hsum_pos.ne']
    · change (B_Q * Matrix.diagonal d₂ * B_R) 1 1 = μ b * (1 + s)
      rw [hmul_11]; dsimp only [c, t, s]; field_simp [hsum_pos.ne']
      rw [hsq_ab]; ring
  have hA_reind :
      A = Matrix.reindex e e (Matrix.fromBlocks M₂ 0 0 (Matrix.diagonal d_rem)) := by
    dsimp only [A, Q, R]
    rw [hF_reind]
    simp only [Matrix.reindex_apply]
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
    congr 1
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp [hM₂_eq]
  -- Now verify `A - F = vecMulVec u v` and `A ≠ F`.
  let u : Fin N → ℝ :=
    fun r ↦ if r = a then -s * √(μ a) else if r = b then -s * √(μ b) else 0
  let v : Fin N → ℝ :=
    fun col ↦ if col = a then √(μ a) else if col = b then -√(μ b) else 0
  have hAF_rank1 : A - F = Matrix.vecMulVec u v := by
    ext r col
    obtain ⟨xr, rfl⟩ := e.surjective r
    obtain ⟨xc, rfl⟩ := e.surjective col
    rw [hA_reind, hF_reind]
    simp only [Matrix.sub_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply, Matrix.vecMulVec_apply]
    rcases xr with ir | ⟨kr, hkra, hkrb⟩ <;> rcases xc with ic | ⟨kc, hksa, hksb⟩
    · have hea : e (Sum.inl 0) = a := rfl
      have heb : e (Sum.inl 1) = b := rfl
      have hsqa : √(μ a) * √(μ a) = μ a := Real.mul_self_sqrt hμa.le
      have hsqb : √(μ b) * √(μ b) = μ b := Real.mul_self_sqrt hμb.le
      have hsqab : √(μ a * μ b) = √(μ a) * √(μ b) := Real.sqrt_mul hμa.le (μ b)
      fin_cases ir <;> fin_cases ic
      · simp [hea, M₂, d₂, u, v]; nlinarith
      · simp [hea, heb, M₂, d₂, u, v, hab.symm, hsqab]; ring
      · simp [hea, heb, M₂, d₂, u, v, hab.symm, hsqab]; ring
      · simp [heb, M₂, d₂, u, v, hab.symm]; nlinarith
    · fin_cases ir
      · simp [e, hksa, hksb, u, v]
      · simp [e, hksa, hksb, u, v, hab.symm]
    · fin_cases ic
      · simp [e, hkra, hkrb, u, v]
      · simp [e, hkra, hkrb, u, v, hab.symm]
    · simp [e, hkra, hkrb, hksa, hksb, u, v]
  have hAF_ne : A ≠ F := by
    intro heq
    have h_entry := congrFun (congrFun (congrArg (fun M ↦ M - F) heq) a) a
    rw [sub_self, hAF_rank1, Matrix.vecMulVec_apply] at h_entry
    simp only [Matrix.zero_apply, u, v, ↓reduceIte] at h_entry
    have hsqa : √(μ a) * √(μ a) = μ a := Real.mul_self_sqrt hμa.le
    have hmul : -s * μ a = 0 := by nlinarith
    nlinarith [mul_pos hs_pos hμa]
  have hroc_ineq := (isStrictRankOneConvexEnergy_iff.mp hroc) A hA_mem F hF_mem hAF_ne
    ⟨u, v, hAF_rank1⟩
  rw [hWA, sub_self, hAF_rank1] at hroc_ineq
  have hS_diag : piolaStress W F = Matrix.diagonal (stretchPartial (stretchRep W) μ) :=
    piolaStress_diagonal_of_isIsotropicEnergy hW hiso hμ
  rw [hS_diag, Matrix.frobInner_def, Matrix.trace] at hroc_ineq
  have hfrob_val :
      ∑ k : Fin N, (Matrix.diagonal (stretchPartial (stretchRep W) μ) *
        (Matrix.vecMulVec u v)ᵀ).diag k =
        -s * (μ a * stretchPartial (stretchRep W) μ a -
          μ b * stretchPartial (stretchRep W) μ b) := by
    have hterm (k : Fin N) :
        (Matrix.diagonal (stretchPartial (stretchRep W) μ) *
          (Matrix.vecMulVec u v)ᵀ).diag k =
          if k = a then -s * (μ a * stretchPartial (stretchRep W) μ a)
          else if k = b then s * (μ b * stretchPartial (stretchRep W) μ b)
          else 0 := by
      simp only [Matrix.diag_apply, Matrix.diagonal_mul, Matrix.transpose_apply,
        Matrix.vecMulVec_apply]
      rcases eq_or_ne k a with rfl | hka
      · simp only [↓reduceIte, u, v]
        have hsqa : √(μ k) * √(μ k) = μ k := Real.mul_self_sqrt hμa.le
        have h_eq : stretchPartial (stretchRep W) μ k * (-(s * √(μ k)) * √(μ k)) =
            -s * (μ k * stretchPartial (stretchRep W) μ k) := by
          calc stretchPartial (stretchRep W) μ k * (-(s * √(μ k)) * √(μ k))
              = -s * ((√(μ k) * √(μ k)) * stretchPartial (stretchRep W) μ k) := by ring
            _ = -s * (μ k * stretchPartial (stretchRep W) μ k) := by rw [hsqa]
        simpa [mul_assoc] using h_eq
      · rcases eq_or_ne k b with rfl | hkb
        · simp only [hka, ↓reduceIte, u, v]
          have hsqb : √(μ k) * √(μ k) = μ k := Real.mul_self_sqrt hμb.le
          have h_eq : stretchPartial (stretchRep W) μ k * (-(s * √(μ k)) * -√(μ k)) =
              s * (μ k * stretchPartial (stretchRep W) μ k) := by
            calc stretchPartial (stretchRep W) μ k * (-(s * √(μ k)) * -√(μ k))
                = s * ((√(μ k) * √(μ k)) * stretchPartial (stretchRep W) μ k) := by ring
              _ = s * (μ k * stretchPartial (stretchRep W) μ k) := by rw [hsqb]
          simpa [mul_assoc] using h_eq
        · simp [u, v, hka, hkb]
    simp_rw [hterm]
    rw [sum_two_ite hab]
    ring
  rw [hfrob_val] at hroc_ineq
  have hpos_diff : 0 < μ a - μ b := sub_pos.mpr hlt
  have hbe_pos : 0 < μ a * stretchPartial (stretchRep W) μ a -
      μ b * stretchPartial (stretchRep W) μ b := by
    nlinarith
  exact mul_pos hbe_pos hpos_diff

/-! ### Strict Minimization of Dilatation Energy on Determinant Level Sets -/

/-- Mizel's dilatation minimization lemma: for a $C^2$ isotropic, strictly rank-one convex
stored-energy function $W$ on $\mathrm{Lin}_+$ and $J > 0$, every nonconformal matrix
$F \in \mathcal{A}_J \setminus \mathcal{C}$ satisfies $W(F) > \varphi(J)$, where
$\varphi(J) = W(J^{1/N} I)$ is the dilatation energy. -/
theorem strict_min_dilatationEnergy_on_detLevelSet {N : ℕ}
    {W : Matrix (Fin N) (Fin N) ℝ → ℝ}
    (hW : IsStoredEnergy W) (hiso : IsIsotropicEnergy W)
    (hroc : IsStrictRankOneConvexEnergy W) {J : ℝ} (hJ : 0 < J)
    {F : Matrix (Fin N) (Fin N) ℝ} (hFJ : F ∈ detLevelSet N J) (hFc : F ∉ conformalSet N) :
    W F > dilatationEnergy W J := by
  have hF_lin : F ∈ linPos N := (mem_detLevelSet_iff.mp hFJ).1
  have hF_det : F.det = J := (mem_detLevelSet_iff.mp hFJ).2
  have hN_pos : 0 < N := by
    by_contra hN0
    have hN : N = 0 := Nat.eq_zero_of_not_pos hN0
    subst hN
    apply hFc
    rw [mem_conformalSet_iff]
    refine ⟨1, zero_lt_one, 1, one_mem_orthPos 0, ?_⟩
    ext i; exact i.elim0
  let Φ : (Fin N → ℝ) → ℝ := stretchRep W
  let K : Set (Fin N → ℝ) := {μ ∈ posOrthant N |
    (∏ i : Fin N, μ i = J) ∧ ∑ i : Fin N, μ i ^ 2 ≤ ‖F‖ ^ 2}
  have hK_closed_in_pos : IsClosed {μ : Fin N → ℝ |
      (∀ i, 0 ≤ μ i) ∧ (∏ i : Fin N, μ i = J) ∧ ∑ i : Fin N, μ i ^ 2 ≤ ‖F‖ ^ 2} := by
    have h1 : IsClosed {μ : Fin N → ℝ | ∀ i, 0 ≤ μ i} := by
      have heq : {μ : Fin N → ℝ | ∀ i, 0 ≤ μ i} = ⋂ i : Fin N, {μ | 0 ≤ μ i} := by
        ext μ; simp
      rw [heq]
      exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed {μ : Fin N → ℝ | ∏ i : Fin N, μ i = J} :=
      isClosed_eq (by fun_prop) continuous_const
    have h3 : IsClosed {μ : Fin N → ℝ | ∑ i : Fin N, μ i ^ 2 ≤ ‖F‖ ^ 2} :=
      isClosed_le (by fun_prop) continuous_const
    simpa only [Set.ofPred_and] using h1.inter (h2.inter h3)
  have hK_eq : K = {μ : Fin N → ℝ |
      (∀ i, 0 ≤ μ i) ∧ (∏ i : Fin N, μ i = J) ∧ ∑ i : Fin N, μ i ^ 2 ≤ ‖F‖ ^ 2} := by
    ext μ
    simp only [K, Set.mem_ofPred_eq, mem_posOrthant_iff]
    constructor
    · rintro ⟨hpos, hprod, hsum⟩
      exact ⟨fun i ↦ (hpos i).le, hprod, hsum⟩
    · rintro ⟨hnn, hprod, hsum⟩
      refine ⟨fun i ↦ ?_, hprod, hsum⟩
      rcases (hnn i).eq_or_lt with hi0 | hi_pos
      · exfalso
        have h0 : ∏ k : Fin N, μ k = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) hi0.symm
        linarith
      · exact hi_pos
  have hK_bounded : Bornology.IsBounded K := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨‖F‖, fun μ hμ ↦ ?_⟩
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg F)]
    intro i
    have hsq_le : μ i ^ 2 ≤ ‖F‖ ^ 2 := by
      have hsingle : μ i ^ 2 ≤ ∑ k : Fin N, μ k ^ 2 :=
        Finset.single_le_sum (fun k _ ↦ sq_nonneg (μ k)) (Finset.mem_univ i)
      exact hsingle.trans hμ.2.2
    rw [Real.norm_eq_abs]
    exact (sq_le_sq₀ (abs_nonneg (μ i)) (norm_nonneg F)).mp (by simpa [sq_abs] using hsq_le)
  have hK_compact : IsCompact K := by
    rw [hK_eq] at hK_bounded ⊢
    exact Metric.isCompact_of_isClosed_isBounded hK_closed_in_pos hK_bounded
  have h_lam_mem : principalStretches F ∈ K := by
    refine ⟨principalStretches_mem_posOrthant hF_lin, ?_, ?_⟩
    · rw [prod_principalStretches_eq_det hF_lin, hF_det]
    · rw [sum_sq_principalStretches_eq_norm_sq F]
  have hK_ne : K.Nonempty := ⟨principalStretches F, h_lam_mem⟩
  have hΦ_cont : ContinuousOn Φ K :=
    (contDiffOn_stretchRep hW).continuousOn.mono fun μ hμ ↦ hμ.1
  obtain ⟨μ₀, hμ₀_mem, hmin⟩ := hK_compact.exists_isMinOn hK_ne hΦ_cont
  have hΦ_le : Φ μ₀ ≤ Φ (principalStretches F) := hmin h_lam_mem
  have all_eq_of_isMin {μ₁ : Fin N → ℝ}
      (hμ₁_mem : μ₁ ∈ K) (hμ₁_min : IsMinOn Φ K μ₁) :
      ∀ i j : Fin N, μ₁ i = μ₁ j := by
    by_contra h_not_eq
    push Not at h_not_eq
    obtain ⟨i₀, j₀, hne₀⟩ := h_not_eq
    obtain ⟨a, -, ha_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin N)) μ₁
      ⟨⟨0, hN_pos⟩, Finset.mem_univ _⟩
    obtain ⟨b, -, hb_min⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin N)) μ₁
      ⟨⟨0, hN_pos⟩, Finset.mem_univ _⟩
    have hlt : μ₁ b < μ₁ a := by
      have hle1 : μ₁ i₀ ≤ μ₁ a := ha_max i₀ (Finset.mem_univ i₀)
      have hle2 : μ₁ b ≤ μ₁ i₀ := hb_min i₀ (Finset.mem_univ i₀)
      have hle3 : μ₁ j₀ ≤ μ₁ a := ha_max j₀ (Finset.mem_univ j₀)
      have hle4 : μ₁ b ≤ μ₁ j₀ := hb_min j₀ (Finset.mem_univ j₀)
      rcases lt_or_gt_of_ne hne₀ with hlt₀ | hgt₀ <;> linarith
    have hab : a ≠ b := fun h ↦ hlt.ne (congrArg μ₁ h).symm
    have hμ₁_pos : μ₁ ∈ posOrthant N := hμ₁_mem.1
    have hμa : 0 < μ₁ a := mem_posOrthant_iff.mp hμ₁_pos a
    have hμb : 0 < μ₁ b := mem_posOrthant_iff.mp hμ₁_pos b
    let γ : ℝ → Fin N → ℝ := fun t k ↦
      if k = a then μ₁ a * Real.exp (-t) else if k = b then μ₁ b * Real.exp t else μ₁ k
    have hγ_pos (t : ℝ) : γ t ∈ posOrthant N := by
      rw [mem_posOrthant_iff]
      intro k
      rcases eq_or_ne k a with rfl | hka
      · simp only [γ, ↓reduceIte]; exact mul_pos hμa (Real.exp_pos _)
      · rcases eq_or_ne k b with rfl | hkb
        · simp only [γ, hka, ↓reduceIte]; exact mul_pos hμb (Real.exp_pos _)
        · simp only [γ, hka, hkb, ↓reduceIte]; exact mem_posOrthant_iff.mp hμ₁_pos k
    have hγ_prod (t : ℝ) : ∏ k : Fin N, γ t k = J := by
      have hfac : ∏ k : Fin N, γ t k = γ t a * ∏ k ∈ Finset.univ.erase a, γ t k :=
        (Finset.mul_prod_erase Finset.univ (γ t) (Finset.mem_univ a)).symm
      have hb_mem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
      have hfac2 : ∏ k ∈ Finset.univ.erase a, γ t k =
          γ t b * ∏ k ∈ (Finset.univ.erase a).erase b, γ t k :=
        (Finset.mul_prod_erase (Finset.univ.erase a) (γ t) hb_mem).symm
      have hprod_rest :
          ∏ k ∈ (Finset.univ.erase a).erase b, γ t k =
            ∏ k ∈ (Finset.univ.erase a).erase b, μ₁ k := by
        refine Finset.prod_congr rfl fun k hk ↦ ?_
        have hkb : k ≠ b := (Finset.mem_erase.mp hk).1
        have hka : k ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [γ, hka, hkb]
      have hμ_prod : ∏ k : Fin N, μ₁ k =
          μ₁ a * (μ₁ b * ∏ k ∈ (Finset.univ.erase a).erase b, μ₁ k) := by
        have h1 : ∏ k : Fin N, μ₁ k = μ₁ a * ∏ k ∈ Finset.univ.erase a, μ₁ k :=
          (Finset.mul_prod_erase Finset.univ μ₁ (Finset.mem_univ a)).symm
        have h2 : ∏ k ∈ Finset.univ.erase a, μ₁ k =
            μ₁ b * ∏ k ∈ (Finset.univ.erase a).erase b, μ₁ k :=
          (Finset.mul_prod_erase (Finset.univ.erase a) μ₁ hb_mem).symm
        rw [h1, h2]
      rw [hfac, hfac2, hprod_rest]
      have hga : γ t a = μ₁ a * Real.exp (-t) := by simp [γ]
      have hgb : γ t b = μ₁ b * Real.exp t := by simp [γ, hab.symm]
      rw [hga, hgb]
      calc (μ₁ a * Real.exp (-t)) * ((μ₁ b * Real.exp t) *
              ∏ k ∈ (Finset.univ.erase a).erase b, μ₁ k)
          = (Real.exp (-t) * Real.exp t) *
              (μ₁ a * (μ₁ b * ∏ k ∈ (Finset.univ.erase a).erase b, μ₁ k)) := by ring
        _ = ∏ k : Fin N, μ₁ k := by
              rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, hμ_prod]
        _ = J := hμ₁_mem.2.1
    have hγ_zero : γ 0 = μ₁ := by
      ext k
      rcases eq_or_ne k a with rfl | hka
      · simp [γ]
      · rcases eq_or_ne k b with rfl | hkb
        · simp [γ, hka]
        · simp [γ, hka, hkb]
    let v : Fin N → ℝ :=
      fun k ↦ if k = a then -μ₁ a else if k = b then μ₁ b else 0
    have hγ_deriv : HasDerivAt γ v 0 := by
      rw [hasDerivAt_pi]
      intro k
      rcases eq_or_ne k a with rfl | hka
      · have hL : (fun t ↦ γ t k) = fun t ↦ μ₁ k * Real.exp (-t) := by
          ext t; simp [γ]
        have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-1) 0 := by
          have h1 := (Real.hasDerivAt_exp (-0)).comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
          change HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (Real.exp (-0) * -1) 0 at h1
          simpa using h1
        have hd2 := hd.const_mul (μ₁ k)
        have hv : μ₁ k * (-1 : ℝ) = v k := by simp [v]
        rw [hL, ← hv]
        exact hd2
      · rcases eq_or_ne k b with rfl | hkb
        · have hL : (fun t ↦ γ t k) = fun t ↦ μ₁ k * Real.exp t := by
            ext t; simp [γ, hka]
          have hd := (Real.hasDerivAt_exp (0 : ℝ)).const_mul (μ₁ k)
          have hv : μ₁ k * Real.exp 0 = v k := by simp [v, hka]
          rw [hL, ← hv]
          exact hd
        · have hL : (fun t ↦ γ t k) = fun _ ↦ μ₁ k := by
            ext t; simp [γ, hka, hkb]
          have hv : (0 : ℝ) = v k := by simp [v, hka, hkb]
          rw [hL, ← hv]
          exact hasDerivAt_const (0 : ℝ) (μ₁ k)
    have h_sum_sq_deriv : HasDerivAt (fun t ↦ ∑ k : Fin N, γ t k ^ 2)
        (-2 * (μ₁ a ^ 2 - μ₁ b ^ 2)) 0 := by
      have hterm : ∀ k : Fin N, HasDerivAt (fun t ↦ γ t k ^ 2) (2 * μ₁ k * v k) 0 := by
        intro k
        have hk : HasDerivAt (fun t ↦ γ t k) (v k) 0 := hasDerivAt_pi.mp hγ_deriv k
        have hpow : HasDerivAt (fun t ↦ γ t k ^ 2) ((2 : ℕ) * γ 0 k ^ (2 - 1) * v k) 0 := hk.pow 2
        have h0 : γ 0 k = μ₁ k := congrFun hγ_zero k
        rw [h0] at hpow
        simpa [mul_comm, mul_assoc, mul_left_comm] using hpow
      have hsum : HasDerivAt (fun t ↦ ∑ k : Fin N, γ t k ^ 2) (∑ k : Fin N, 2 * μ₁ k * v k) 0 := by
        have hs := HasDerivAt.sum fun k (_ : k ∈ (Finset.univ : Finset (Fin N))) ↦ hterm k
        have hfn : (∑ k : Fin N, fun t ↦ γ t k ^ 2) = fun t ↦ ∑ k : Fin N, γ t k ^ 2 := by
          ext t; simp
        rwa [hfn] at hs
      have hsum_eq : (∑ k : Fin N, 2 * μ₁ k * v k) = -2 * (μ₁ a ^ 2 - μ₁ b ^ 2) := by
        have hterm2 (k : Fin N) :
            2 * μ₁ k * v k =
              if k = a then -2 * μ₁ a ^ 2
              else if k = b then 2 * μ₁ b ^ 2
              else 0 := by
          rcases eq_or_ne k a with rfl | hka
          · simp [v]; ring
          · rcases eq_or_ne k b with rfl | hkb
            · simp [v, hka]; ring
            · simp [v, hka, hkb]
        simp_rw [hterm2]
        rw [sum_two_ite hab]
        ring
      rw [← hsum_eq]
      exact hsum
    have h_sum_sq_neg : ∃ δ > (0 : ℝ),
        ∀ t ∈ Ioo 0 δ, ∑ k : Fin N, γ t k ^ 2 < ∑ k : Fin N, μ₁ k ^ 2 := by
      have hlt_deriv : (-2 * (μ₁ a ^ 2 - μ₁ b ^ 2)) < 0 := by nlinarith
      have h_tendsto : Tendsto (fun t ↦ (∑ k : Fin N, γ t k ^ 2 - ∑ k : Fin N, μ₁ k ^ 2) / t)
          (𝓝[>] (0 : ℝ)) (𝓝 (-2 * (μ₁ a ^ 2 - μ₁ b ^ 2))) := by
        have hslope := hasDerivAt_iff_tendsto_slope.mp h_sum_sq_deriv
        have h0 : (∑ k : Fin N, γ 0 k ^ 2) = ∑ k : Fin N, μ₁ k ^ 2 := by simp [hγ_zero]
        have hslope' : Tendsto (fun t ↦ (∑ k : Fin N, γ t k ^ 2 - ∑ k : Fin N, μ₁ k ^ 2) / t)
            (𝓝[≠] (0 : ℝ)) (𝓝 (-2 * (μ₁ a ^ 2 - μ₁ b ^ 2))) := by
          refine hslope.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with t _
          simp [slope_def_field, h0, div_eq_inv_mul]
        exact hslope'.mono_left (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)
      have h_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
          (∑ k : Fin N, γ t k ^ 2 - ∑ k : Fin N, μ₁ k ^ 2) / t < 0 :=
        h_tendsto.eventually (Iio_mem_nhds hlt_deriv)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h_ev
      obtain ⟨δ, hδ_pos, hδ⟩ := h_ev
      refine ⟨δ, hδ_pos, fun t ht ↦ ?_⟩
      have ht_mem : t ∈ Metric.ball 0 δ := by simpa [Real.norm_eq_abs, abs_of_pos ht.1] using ht.2
      have hdiv_neg : (∑ k : Fin N, γ t k ^ 2 - ∑ k : Fin N, μ₁ k ^ 2) / t < 0 := hδ ht_mem ht.1
      have hsub_neg : ∑ k : Fin N, γ t k ^ 2 - ∑ k : Fin N, μ₁ k ^ 2 < 0 := by
        have hmul := mul_neg_of_neg_of_pos hdiv_neg ht.1
        rwa [div_mul_cancel₀ _ ht.1.ne'] at hmul
      linarith
    have hΦ_deriv : HasDerivAt (fun t ↦ Φ (γ t))
        (-(μ₁ a * stretchPartial Φ μ₁ a - μ₁ b * stretchPartial Φ μ₁ b)) 0 := by
      have hΦ_fd : HasFDerivAt Φ (fderiv ℝ Φ μ₁) μ₁ :=
        (((contDiffOn_stretchRep hW).contDiffAt
          ((isOpen_posOrthant N).mem_nhds hμ₁_pos)).differentiableAt (by decide)).hasFDerivAt
      have hΦ_fd0 : HasFDerivAt Φ (fderiv ℝ Φ μ₁) (γ 0) := by rwa [hγ_zero]
      have hcomp := hΦ_fd0.comp_hasDerivAt (0 : ℝ) hγ_deriv
      have hval_eq : (fderiv ℝ Φ μ₁) v =
          -(μ₁ a * stretchPartial Φ μ₁ a - μ₁ b * stretchPartial Φ μ₁ b) := by
        rw [fderiv_eq_sum_stretchPartial]
        have hterm (k : Fin N) :
            stretchPartial Φ μ₁ k * v k =
              if k = a then -(μ₁ a * stretchPartial Φ μ₁ a)
              else if k = b then μ₁ b * stretchPartial Φ μ₁ b
              else 0 := by
          rcases eq_or_ne k a with rfl | hka
          · simp [v]; ring
          · rcases eq_or_ne k b with rfl | hkb
            · simp [v, hka]; ring
            · simp [v, hka, hkb]
        simp_rw [hterm]
        rw [sum_two_ite hab]
        ring
      rwa [hval_eq] at hcomp
    have h_be : 0 < μ₁ a * stretchPartial Φ μ₁ a - μ₁ b * stretchPartial Φ μ₁ b := by
      have h := strict_baker_ericksen_of_isStrictRankOneConvexEnergy hW hiso hroc hμ₁_pos hlt.ne'
      have hpos : 0 < μ₁ a - μ₁ b := sub_pos.mpr hlt
      exact (mul_pos_iff_of_pos_right hpos).mp h
    have hΦ_neg : ∃ δ' > (0 : ℝ), ∀ t ∈ Ioo 0 δ', Φ (γ t) < Φ μ₁ := by
      have hlt_deriv : -(μ₁ a * stretchPartial Φ μ₁ a - μ₁ b * stretchPartial Φ μ₁ b) < 0 := by
        linarith
      have h_tendsto : Tendsto (fun t ↦ (Φ (γ t) - Φ μ₁) / t) (𝓝[>] (0 : ℝ))
          (𝓝 (-(μ₁ a * stretchPartial Φ μ₁ a - μ₁ b * stretchPartial Φ μ₁ b))) := by
        have hslope := hasDerivAt_iff_tendsto_slope.mp hΦ_deriv
        have h0 : Φ (γ 0) = Φ μ₁ := by rw [hγ_zero]
        have hslope' : Tendsto (fun t ↦ (Φ (γ t) - Φ μ₁) / t) (𝓝[≠] (0 : ℝ))
            (𝓝 (-(μ₁ a * stretchPartial Φ μ₁ a - μ₁ b * stretchPartial Φ μ₁ b))) := by
          refine hslope.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with t _
          simp [slope_def_field, h0, div_eq_inv_mul]
        exact hslope'.mono_left (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)
      have h_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), (Φ (γ t) - Φ μ₁) / t < 0 :=
        h_tendsto.eventually (Iio_mem_nhds hlt_deriv)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h_ev
      obtain ⟨δ', hδ'_pos, hδ'⟩ := h_ev
      refine ⟨δ', hδ'_pos, fun t ht ↦ ?_⟩
      have ht_mem : t ∈ Metric.ball 0 δ' := by simpa [Real.norm_eq_abs, abs_of_pos ht.1] using ht.2
      have hdiv_neg : (Φ (γ t) - Φ μ₁) / t < 0 := hδ' ht_mem ht.1
      have hsub_neg : Φ (γ t) - Φ μ₁ < 0 := by
        have hmul := mul_neg_of_neg_of_pos hdiv_neg ht.1
        rwa [div_mul_cancel₀ _ ht.1.ne'] at hmul
      linarith
    obtain ⟨δ, hδ_pos, hδ⟩ := h_sum_sq_neg
    obtain ⟨δ', hδ'_pos, hδ'⟩ := hΦ_neg
    let t₀ : ℝ := min δ δ' / 2
    have ht₀_pos : 0 < t₀ := half_pos (lt_min hδ_pos hδ'_pos)
    have ht₀_mem1 : t₀ ∈ Ioo 0 δ :=
      ⟨ht₀_pos, lt_of_lt_of_le (half_lt_self (lt_min hδ_pos hδ'_pos)) (min_le_left _ _)⟩
    have ht₀_mem2 : t₀ ∈ Ioo 0 δ' :=
      ⟨ht₀_pos, lt_of_lt_of_le (half_lt_self (lt_min hδ_pos hδ'_pos)) (min_le_right _ _)⟩
    have hγt₀_K : γ t₀ ∈ K :=
      ⟨hγ_pos t₀, hγ_prod t₀, (hδ t₀ ht₀_mem1).le.trans hμ₁_mem.2.2⟩
    have hmin_lt : Φ μ₁ ≤ Φ (γ t₀) := hμ₁_min hγt₀_K
    have hstrict_lt := hδ' t₀ ht₀_mem2
    linarith
  have h_all_eq : ∀ i j : Fin N, μ₀ i = μ₀ j := all_eq_of_isMin hμ₀_mem hmin
  -- Step 2: Every entry of `μ₀` equals `J ^ ((N : ℝ)⁻¹)`!
  let δ₀ : ℝ := J ^ ((N : ℝ)⁻¹)
  have hδ₀_pos : 0 < δ₀ := Real.rpow_pos_of_pos hJ _
  have hμ₀_const : μ₀ = fun _ ↦ δ₀ := by
    let i₀ : Fin N := ⟨0, hN_pos⟩
    have hconst : ∀ i : Fin N, μ₀ i = μ₀ i₀ := fun i ↦ h_all_eq i i₀
    have hprod_eq : (μ₀ i₀) ^ N = J := by
      calc (μ₀ i₀) ^ N
          = ∏ i : Fin N, μ₀ i₀ := by simp [Finset.prod_const]
        _ = ∏ i : Fin N, μ₀ i := Finset.prod_congr rfl fun i _ ↦ (hconst i).symm
        _ = J := hμ₀_mem.2.1
    have hi₀_pos : 0 < μ₀ i₀ := mem_posOrthant_iff.mp hμ₀_mem.1 i₀
    have h_eq : μ₀ i₀ = δ₀ := by
      dsimp only [δ₀]
      calc μ₀ i₀ = ((μ₀ i₀) ^ N) ^ ((N : ℝ)⁻¹) := by
            rw [← Real.rpow_natCast (μ₀ i₀) N, ← Real.rpow_mul hi₀_pos.le]
            have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
            simp [hN_ne]
        _ = J ^ ((N : ℝ)⁻¹) := by rw [hprod_eq]
    ext i
    rw [hconst i, h_eq]
  have h_dil : dilatationEnergy W J = Φ μ₀ := by
    rw [dilatationEnergy_apply, hμ₀_const]
    simp only [Φ, stretchRep_apply, one_div]
    congr 1
    ext row col
    rcases eq_or_ne row col with rfl | h_ne
    · simp [δ₀]
    · simp [h_ne]
  -- Step 3: Show `Φ μ₀ < Φ (principalStretches F) = W F`!
  have hlam_ne : principalStretches F ≠ μ₀ := by
    intro heq
    apply hFc
    obtain ⟨Q, hQ, R, hR, hF_svd⟩ := exists_orthPos_svd hF_lin
    rw [mem_conformalSet_iff]
    refine ⟨δ₀, hδ₀_pos, Q * R, mul_mem_orthPos hQ hR, ?_⟩
    have hdiag_smul :
        Matrix.diagonal (principalStretches F) = δ₀ • (1 : Matrix (Fin N) (Fin N) ℝ) := by
      rw [heq, hμ₀_const]
      ext row col
      rcases eq_or_ne row col with rfl | h_ne
      · simp
      · simp [h_ne]
    calc F = Q * Matrix.diagonal (principalStretches F) * R := hF_svd
      _ = Q * (δ₀ • 1) * R := by rw [hdiag_smul]
      _ = δ₀ • (Q * R) := by simp
  have h_not_min : ¬ (Φ (principalStretches F) ≤ Φ μ₀) := by
    intro hle
    have hF_isMin : IsMinOn Φ K (principalStretches F) :=
      fun μ hμ ↦ hle.trans (hmin hμ)
    have h_all_eq_F := all_eq_of_isMin h_lam_mem hF_isMin
    apply hlam_ne
    let i₀ : Fin N := ⟨0, hN_pos⟩
    have hconst : ∀ i : Fin N, principalStretches F i = principalStretches F i₀ :=
      fun i ↦ h_all_eq_F i i₀
    have hprod_eq : (principalStretches F i₀) ^ N = J := by
      calc (principalStretches F i₀) ^ N
          = ∏ i : Fin N, principalStretches F i₀ := by simp [Finset.prod_const]
        _ = ∏ i : Fin N, principalStretches F i :=
              Finset.prod_congr rfl fun i _ ↦ (hconst i).symm
        _ = J := by rw [prod_principalStretches_eq_det hF_lin, hF_det]
    have hi₀_pos : 0 < principalStretches F i₀ :=
      mem_posOrthant_iff.mp (principalStretches_mem_posOrthant hF_lin) i₀
    have h_eq : principalStretches F i₀ = δ₀ := by
      dsimp only [δ₀]
      calc principalStretches F i₀ = ((principalStretches F i₀) ^ N) ^ ((N : ℝ)⁻¹) := by
            rw [← Real.rpow_natCast (principalStretches F i₀) N, ← Real.rpow_mul hi₀_pos.le]
            have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
            simp [hN_ne]
        _ = J ^ ((N : ℝ)⁻¹) := by rw [hprod_eq]
    ext i
    rw [hconst i, h_eq, hμ₀_const]
  rw [eq_stretchRep_principalStretches hiso hF_lin, h_dil]
  exact lt_of_not_ge h_not_min

/-- For a $C^2$ isotropic, strictly rank-one convex stored-energy function $W$ on $\mathrm{Lin}_+$,
every $F \in \mathrm{Lin}_+$ satisfies $W(F) \ge \varphi(\det F)$. -/
theorem ge_dilatationEnergy_of_mem_linPos {N : ℕ} {W : Matrix (Fin N) (Fin N) ℝ → ℝ}
    (hW : IsStoredEnergy W) (hiso : IsIsotropicEnergy W)
    (hroc : IsStrictRankOneConvexEnergy W) {F : Matrix (Fin N) (Fin N) ℝ} (hF : F ∈ linPos N) :
    W F ≥ dilatationEnergy W F.det := by
  by_cases hFc : F ∈ conformalSet N
  · obtain ⟨δ, hδ, R, hR, rfl⟩ := mem_conformalSet_iff.mp hFc
    have hdet : (δ • R).det = δ ^ N := by
      rw [Matrix.det_smul, Fintype.card_fin, (mem_orthPos_iff.mp hR).2, mul_one]
    rcases Nat.eq_zero_or_pos N with rfl | hN_pos
    · have hsub : δ • R = (1 : Matrix (Fin 0) (Fin 0) ℝ) := by ext i; exact i.elim0
      have h1 : (((1 : Matrix (Fin 0) (Fin 0) ℝ).det) ^ (1 / ((0 : ℕ) : ℝ))) •
          (1 : Matrix (Fin 0) (Fin 0) ℝ) = 1 := by
        ext i; exact i.elim0
      rw [hsub, dilatationEnergy_apply, h1]
    · have h_rpow : (δ ^ N) ^ ((N : ℝ)⁻¹) = δ := by
        rw [← Real.rpow_natCast δ N, ← Real.rpow_mul hδ.le]
        have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
        simp [hN_ne]
      rw [hdet, dilatationEnergy_apply, one_div, h_rpow]
      have hsmul_eq : δ • R = (1 : Matrix (Fin N) (Fin N) ℝ) * (δ • 1) * R := by
        simp
      rw [hsmul_eq, isIsotropicEnergy_iff.mp hiso (δ • 1) (by
        rw [mem_linPos_iff, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
        exact pow_pos hδ N) 1 (one_mem_orthPos N) R hR]
  · exact (strict_min_dilatationEnergy_on_detLevelSet hW hiso hroc (mem_linPos_iff.mp hF)
      (mem_detLevelSet_iff.mpr ⟨hF, rfl⟩) hFc).le

/-- Characterization of conformal equality $W(F) = \varphi(\det F)$ on $\mathrm{Lin}_+$ for a
$C^2$ isotropic, strictly rank-one convex stored-energy function $W$: equality holds if and only if
$F \in \mathcal{C}$. -/
theorem eq_dilatationEnergy_iff_mem_conformalSet {N : ℕ} {W : Matrix (Fin N) (Fin N) ℝ → ℝ}
    (hW : IsStoredEnergy W) (hiso : IsIsotropicEnergy W)
    (hroc : IsStrictRankOneConvexEnergy W) {F : Matrix (Fin N) (Fin N) ℝ} (hF : F ∈ linPos N) :
    W F = dilatationEnergy W F.det ↔ F ∈ conformalSet N := by
  constructor
  · intro heq
    by_contra hFc
    have hlt := strict_min_dilatationEnergy_on_detLevelSet hW hiso hroc (mem_linPos_iff.mp hF)
      (mem_detLevelSet_iff.mpr ⟨hF, rfl⟩) hFc
    linarith
  · intro hFc
    obtain ⟨δ, hδ, R, hR, rfl⟩ := mem_conformalSet_iff.mp hFc
    have hdet : (δ • R).det = δ ^ N := by
      rw [Matrix.det_smul, Fintype.card_fin, (mem_orthPos_iff.mp hR).2, mul_one]
    rcases Nat.eq_zero_or_pos N with rfl | hN_pos
    · have hsub : δ • R = (1 : Matrix (Fin 0) (Fin 0) ℝ) := by ext i; exact i.elim0
      have h1 : (((1 : Matrix (Fin 0) (Fin 0) ℝ).det) ^ (1 / ((0 : ℕ) : ℝ))) •
          (1 : Matrix (Fin 0) (Fin 0) ℝ) = 1 := by
        ext i; exact i.elim0
      rw [hsub, dilatationEnergy_apply, h1]
    · have h_rpow : (δ ^ N) ^ ((N : ℝ)⁻¹) = δ := by
        rw [← Real.rpow_natCast δ N, ← Real.rpow_mul hδ.le]
        have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
        simp [hN_ne]
      rw [hdet, dilatationEnergy_apply, one_div, h_rpow]
      have hsmul_eq : δ • R = (1 : Matrix (Fin N) (Fin N) ℝ) * (δ • 1) * R := by
        simp
      rw [hsmul_eq, isIsotropicEnergy_iff.mp hiso (δ • 1) (by
        rw [mem_linPos_iff, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
        exact pow_pos hδ N) 1 (one_mem_orthPos N) R hR]

end Papers.arxiv_2504_09600
