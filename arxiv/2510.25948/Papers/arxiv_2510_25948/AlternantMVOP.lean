module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin Labriet, Lucia Morey, Luc Vinet,
   "Algebraic interpretation of discrete families of matrix valued orthogonal polynomials",
   arXiv:2510.25948 (v2), https://arxiv.org/abs/2510.25948. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Block
public import Papers.arxiv_2510_25948.GeneralMVOP

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Alternant Factorization and Orthogonal Block Polynomials

Formalization of Proposition `\label{prop:L-R}` / `\label{prop:Vandermonde}`
(`\eqref{eq:alternant-general}`) in Section 3 (*Algebraic interpretation for MVOPs*,
lines 550–648) of Labriet–Morey–Vinet, *Algebraic interpretation of discrete families of
matrix valued orthogonal polynomials* (`arXiv:2510.25948v2`):

1. Alternant matrix `alternantL`, diagonal weight `diagW`, and polynomial block `alternantR`.
2. Finite-rank and countable-rank alternant weight factorizations (`alternant_factorization_fin`,
   `alternant_factorization_nat`).
3. Orthogonality of `R_k(j)` with respect to `D(j)` (`alternantR_orthogonality_fin`,
   `alternantR_orthogonality_nat`).
4. Spectral parameter conjugation `θ_j = L(j) diag(d) L(j)⁻¹` (`spectralTheta_eq_alternantL_conj`,
   `spectralTheta_eq_alternantL_conj_nat`) and polynomial evaluation
   `Π_k(θ_j) = R_k(j) L(j)⁻¹` (`mvopPoly_eval_spectralTheta_eq_alternantR_mul_inv`).
-/

@[expose] public section

namespace Papers.arxiv_2510_25948

open Matrix
open scoped ComplexConjugate InnerProductSpace Matrix.Module

section AlternantMVOP

/-- Alternant matrix `L(j)_{i, ℓ} = S i (n * j + ℓ)` (`\eqref{eq:alternant-general}`). -/
def alternantL (n : ℕ) (S : ℕ → ℕ → ℂ) (j : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i ℓ ↦ S i.1 (n * j + ℓ.1)

/-- Entry evaluation of `alternantL`. -/
@[simp] theorem alternantL_apply (n : ℕ) (S : ℕ → ℕ → ℂ) (j : ℕ) (i ℓ : Fin n) :
    alternantL n S j i ℓ = S i.1 (n * j + ℓ.1) := rfl

/-- Diagonal weight matrix `D(j) = diag(w_{nj}, …, w_{nj+n-1})`. -/
def diagW (n : ℕ) (w : ℕ → ℝ) (j : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal fun ℓ ↦ (w (n * j + ℓ.1) : ℂ)

/-- Equational definition of `diagW`. -/
theorem diagW_def (n : ℕ) (w : ℕ → ℝ) (j : ℕ) :
    diagW n w j = Matrix.diagonal fun ℓ ↦ (w (n * j + ℓ.1) : ℂ) := rfl

/-- Entry evaluation of `diagW`. -/
@[simp] theorem diagW_apply (n : ℕ) (w : ℕ → ℝ) (j : ℕ) (i ℓ : Fin n) :
    diagW n w j i ℓ = if i = ℓ then (w (n * j + i.1) : ℂ) else 0 := by
  by_cases h : i = ℓ <;> simp [diagW, h]

/-- Block polynomial matrix `R_k(j)_{i, ℓ} = S (n * k + i) (n * j + ℓ)`. -/
def alternantR (n : ℕ) (S : ℕ → ℕ → ℂ) (k j : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i ℓ ↦ S (n * k + i.1) (n * j + ℓ.1)

/-- Entry evaluation of `alternantR`. -/
@[simp] theorem alternantR_apply (n : ℕ) (S : ℕ → ℕ → ℂ) (k j : ℕ) (i ℓ : Fin n) :
    alternantR n S k j i ℓ = S (n * k + i.1) (n * j + ℓ.1) := rfl

/-- Alternant decomposition Proposition (`lines 550–648`, finite rank): if
`⟪φ j ℓ, e k i⟫_ℂ = S (n * k + i) (n * j + ℓ) * √(w_{nj+ℓ})`, then:
1. `(e_0, Φ_j) = L(j) diag(√w_{nj}, …, √w_{nj+n-1})` and `W(j) = L(j) D(j) L(j)^ᴴ`.
2. `(e_k, Φ_j) = R_k(j) diag(√w_{nj}, …, √w_{nj+n-1})`, so `Π_k(θ_j) = R_k(j) L(j)⁻¹`. -/
theorem alternant_factorization_fin {n N : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (e φ : Fin (N + 1) → Fin n → V) (S : ℕ → ℕ → ℂ) (w : ℕ → ℝ)
    (hw : ∀ s, 0 ≤ w s)
    (hinner : ∀ k j : Fin (N + 1), ∀ i ℓ : Fin n,
      ⟪φ j ℓ, e k i⟫_ℂ = S (n * k.1 + i.1) (n * j.1 + ℓ.1) * (Real.sqrt (w (n * j.1 + ℓ.1)) : ℂ)) :
    (∀ j : Fin (N + 1), matInner (n := n) (e ⟨0, Nat.succ_pos N⟩) (φ j) =
      alternantL n S j.1 * Matrix.diagonal fun ℓ ↦ (Real.sqrt (w (n * j.1 + ℓ.1)) : ℂ)) ∧
    (∀ j : Fin (N + 1), mvopWeight (n := n) (e ⟨0, Nat.succ_pos N⟩) (φ j) =
      alternantL n S j.1 * diagW n w j.1 * (alternantL n S j.1)ᴴ) ∧
    (∀ k j : Fin (N + 1), IsUnit (alternantL n S j.1) →
      (∀ ℓ : Fin n, 0 < w (n * j.1 + ℓ.1)) →
      matInner (n := n) (e k) (φ j) *
          Ring.inverse (matInner (n := n) (e ⟨0, Nat.succ_pos N⟩) (φ j)) =
        alternantR n S k.1 j.1 * Ring.inverse (alternantL n S j.1)) := by
  refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun k j hL hwpos ↦ ?_⟩
  · ext i ℓ
    rw [matInner_fun_apply, hinner ⟨0, Nat.succ_pos N⟩ j i ℓ, Matrix.mul_diagonal]
    simp [alternantL]
  · have hD_eq : (Matrix.diagonal fun ℓ : Fin n ↦ (Real.sqrt (w (n * j.1 + ℓ.1)) : ℂ)) *
        (Matrix.diagonal fun ℓ : Fin n ↦ (Real.sqrt (w (n * j.1 + ℓ.1)) : ℂ))ᴴ = diagW n w j.1 := by
      ext a b
      by_cases hab : a = b
      · subst hab
        simp [diagW, ← Complex.ofReal_mul, Real.mul_self_sqrt (hw _)]
      · simp [diagW, hab]
    have h0 : matInner (n := n) (e ⟨0, Nat.succ_pos N⟩) (φ j) =
        alternantL n S j.1 * Matrix.diagonal fun ℓ ↦ (Real.sqrt (w (n * j.1 + ℓ.1)) : ℂ) := by
      ext i ℓ
      rw [matInner_fun_apply, hinner ⟨0, Nat.succ_pos N⟩ j i ℓ, Matrix.mul_diagonal]
      simp [alternantL]
    rw [mvopWeight_def, h0, conjTranspose_mul]
    calc alternantL n S j.1 * (Matrix.diagonal fun ℓ ↦ (Real.sqrt (w (n * j.1 + ℓ.1)) : ℂ)) *
          ((Matrix.diagonal fun ℓ ↦ (Real.sqrt (w (n * j.1 + ℓ.1)) : ℂ))ᴴ * (alternantL n S j.1)ᴴ)
        = alternantL n S j.1 * ((Matrix.diagonal fun ℓ ↦ (Real.sqrt (w (n * j.1 + ℓ.1)) : ℂ)) *
            (Matrix.diagonal fun ℓ ↦ (Real.sqrt (w (n * j.1 + ℓ.1)) : ℂ))ᴴ) *
            (alternantL n S j.1)ᴴ := by noncomm_ring
      _ = alternantL n S j.1 * diagW n w j.1 * (alternantL n S j.1)ᴴ := by rw [hD_eq]
  · let Dsq := Matrix.diagonal fun ℓ : Fin n ↦ (Real.sqrt (w (n * j.1 + ℓ.1)) : ℂ)
    have hDsq : IsUnit Dsq := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal]
      refine isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun ℓ _ ↦ ?_)
      exact Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (hwpos ℓ))
    have hk : matInner (n := n) (e k) (φ j) = alternantR n S k.1 j.1 * Dsq := by
      ext i ℓ
      rw [matInner_fun_apply, hinner k j i ℓ, Matrix.mul_diagonal]
      rfl
    have h0 : matInner (n := n) (e ⟨0, Nat.succ_pos N⟩) (φ j) = alternantL n S j.1 * Dsq := by
      ext i ℓ
      rw [matInner_fun_apply, hinner ⟨0, Nat.succ_pos N⟩ j i ℓ, Matrix.mul_diagonal]
      simp [alternantL]
    rw [hk, h0, Ring.inverse_mul (Or.inl hL)]
    calc alternantR n S k.1 j.1 * Dsq * (Ring.inverse Dsq * Ring.inverse (alternantL n S j.1))
        = alternantR n S k.1 j.1 * (Dsq * Ring.inverse Dsq) *
            Ring.inverse (alternantL n S j.1) := by noncomm_ring
      _ = alternantR n S k.1 j.1 * Ring.inverse (alternantL n S j.1) := by
          rw [Ring.mul_inverse_cancel _ hDsq, mul_one]

/-- Alternant decomposition Proposition (`lines 550–648`, countable rank). -/
theorem alternant_factorization_nat {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (e φ : ℕ → Fin n → V) (S : ℕ → ℕ → ℂ) (w : ℕ → ℝ) (hw : ∀ s, 0 ≤ w s)
    (hinner : ∀ k j : ℕ, ∀ i ℓ : Fin n,
      ⟪φ j ℓ, e k i⟫_ℂ = S (n * k + i.1) (n * j + ℓ.1) * (Real.sqrt (w (n * j + ℓ.1)) : ℂ)) :
    (∀ j : ℕ, matInner (n := n) (e 0) (φ j) =
      alternantL n S j * Matrix.diagonal fun ℓ ↦ (Real.sqrt (w (n * j + ℓ.1)) : ℂ)) ∧
    (∀ j : ℕ, mvopWeight (n := n) (e 0) (φ j) =
      alternantL n S j * diagW n w j * (alternantL n S j)ᴴ) ∧
    (∀ k j : ℕ, IsUnit (alternantL n S j) → (∀ ℓ : Fin n, 0 < w (n * j + ℓ.1)) →
      matInner (n := n) (e k) (φ j) * Ring.inverse (matInner (n := n) (e 0) (φ j)) =
        alternantR n S k j * Ring.inverse (alternantL n S j)) := by
  refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun k j hL hwpos ↦ ?_⟩
  · ext i ℓ
    rw [matInner_fun_apply, hinner 0 j i ℓ, Matrix.mul_diagonal]
    simp [alternantL]
  · have hD_eq : (Matrix.diagonal fun ℓ : Fin n ↦ (Real.sqrt (w (n * j + ℓ.1)) : ℂ)) *
        (Matrix.diagonal fun ℓ : Fin n ↦ (Real.sqrt (w (n * j + ℓ.1)) : ℂ))ᴴ = diagW n w j := by
      ext a b
      by_cases hab : a = b
      · subst hab
        simp [diagW, ← Complex.ofReal_mul, Real.mul_self_sqrt (hw _)]
      · simp [diagW, hab]
    have h0 : matInner (n := n) (e 0) (φ j) =
        alternantL n S j * Matrix.diagonal fun ℓ ↦ (Real.sqrt (w (n * j + ℓ.1)) : ℂ) := by
      ext i ℓ
      rw [matInner_fun_apply, hinner 0 j i ℓ, Matrix.mul_diagonal]
      simp [alternantL]
    rw [mvopWeight_def, h0, conjTranspose_mul]
    calc alternantL n S j * (Matrix.diagonal fun ℓ ↦ (Real.sqrt (w (n * j + ℓ.1)) : ℂ)) *
          ((Matrix.diagonal fun ℓ ↦ (Real.sqrt (w (n * j + ℓ.1)) : ℂ))ᴴ * (alternantL n S j)ᴴ)
        = alternantL n S j * ((Matrix.diagonal fun ℓ ↦ (Real.sqrt (w (n * j + ℓ.1)) : ℂ)) *
            (Matrix.diagonal fun ℓ ↦ (Real.sqrt (w (n * j + ℓ.1)) : ℂ))ᴴ) *
            (alternantL n S j)ᴴ := by noncomm_ring
      _ = alternantL n S j * diagW n w j * (alternantL n S j)ᴴ := by rw [hD_eq]
  · let Dsq := Matrix.diagonal fun ℓ : Fin n ↦ (Real.sqrt (w (n * j + ℓ.1)) : ℂ)
    have hDsq : IsUnit Dsq := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal]
      refine isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun ℓ _ ↦ ?_)
      exact Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (hwpos ℓ))
    have hk : matInner (n := n) (e k) (φ j) = alternantR n S k j * Dsq := by
      ext i ℓ
      rw [matInner_fun_apply, hinner k j i ℓ, Matrix.mul_diagonal]
      rfl
    have h0 : matInner (n := n) (e 0) (φ j) = alternantL n S j * Dsq := by
      ext i ℓ
      rw [matInner_fun_apply, hinner 0 j i ℓ, Matrix.mul_diagonal]
      simp [alternantL]
    rw [hk, h0, Ring.inverse_mul (Or.inl hL)]
    calc alternantR n S k j * Dsq * (Ring.inverse Dsq * Ring.inverse (alternantL n S j))
        = alternantR n S k j * (Dsq * Ring.inverse Dsq) * Ring.inverse (alternantL n S j) := by
          noncomm_ring
      _ = alternantR n S k j * Ring.inverse (alternantL n S j) := by
          rw [Ring.mul_inverse_cancel _ hDsq, mul_one]

/-- Orthogonality of the alternant-factorized matrices `R_k(j)` (`line 563`, finite rank) from
scalar orthogonality of `(S, w)`. -/
theorem alternantR_orthogonality_fin {n N : ℕ} (S : ℕ → ℕ → ℂ) (w : ℕ → ℝ)
    (horth : ∀ a b : ℕ, a < n * (N + 1) → b < n * (N + 1) →
      (∑ s : Fin (n * (N + 1)), S a s.1 * star (S b s.1) * (w s.1 : ℂ)) =
        if a = b then 1 else 0)
    (k m : Fin (N + 1)) :
    (∑ j : Fin (N + 1), alternantR n S k.1 j.1 * diagW n w j.1 * (alternantR n S m.1 j.1)ᴴ) =
      if k = m then 1 else 0 := by
  ext i ℓ
  simp only [Matrix.sum_apply]
  have hterm : ∀ j : Fin (N + 1),
      (alternantR n S k.1 j.1 * diagW n w j.1 * (alternantR n S m.1 j.1)ᴴ) i ℓ =
        ∑ s : Fin n, S (n * k.1 + i.1) (n * j.1 + s.1) *
          star (S (n * m.1 + ℓ.1) (n * j.1 + s.1)) * (w (n * j.1 + s.1) : ℂ) := by
    intro j
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_eq_single s]
    · simp only [alternantR, diagW, Matrix.of_apply, Matrix.diagonal_apply, ↓reduceIte,
        conjTranspose_apply]
      ring
    · intro x _ hxs
      simp [diagW, hxs]
    · intro hs; exact absurd (Finset.mem_univ s) hs
  rw [Finset.sum_congr rfl (fun j _ ↦ hterm j)]
  let idxEquiv : (Fin (N + 1) × Fin n) ≃ Fin (n * (N + 1)) :=
    finProdFinEquiv.trans (finCongr (mul_comm (N + 1) n))
  have hsum : (∑ j : Fin (N + 1), ∑ s : Fin n, S (n * k.1 + i.1) (n * j.1 + s.1) *
        star (S (n * m.1 + ℓ.1) (n * j.1 + s.1)) * (w (n * j.1 + s.1) : ℂ)) =
      ∑ r : Fin (n * (N + 1)), S (n * k.1 + i.1) r.1 *
        star (S (n * m.1 + ℓ.1) r.1) * (w r.1 : ℂ) := by
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv idxEquiv _ _ fun ⟨j, s⟩ ↦ ?_
    have hval : (idxEquiv (j, s)).1 = n * j.1 + s.1 := by
      simp [idxEquiv, finProdFinEquiv, mul_comm n j.1, add_comm]
    rw [hval]
  have hka : n * k.1 + i.1 < n * (N + 1) := by nlinarith [k.2, i.2]
  rw [hsum, horth (n * k.1 + i.1) (n * m.1 + ℓ.1) hka (by nlinarith [m.2, ℓ.2])]
  by_cases hkm : k = m
  · subst hkm
    by_cases hiℓ : i = ℓ
    · subst hiℓ; simp
    · have hne' : i.1 ≠ ℓ.1 := Fin.val_ne_of_ne hiℓ
      simp [hne', hiℓ]
  · have hne : n * k.1 + i.1 ≠ n * m.1 + ℓ.1 := by
      intro h
      apply hkm
      have hi2 := i.2; have hℓ2 := ℓ.2
      exact Fin.ext (by nlinarith)
    simp [hne, hkm]

/-- Countable-rank orthogonality of the alternant-factorized matrices `R_k(j)` (`line 563`) from
scalar `HasSum` orthogonality of `(S, w)`. -/
theorem alternantR_orthogonality_nat {n : ℕ} [NeZero n] (S : ℕ → ℕ → ℂ) (w : ℕ → ℝ)
    (horth : ∀ a b : ℕ,
      HasSum (fun r : ℕ ↦ S a r * star (S b r) * (w r : ℂ)) (if a = b then 1 else 0))
    (k m : ℕ) :
    HasSum (fun j : ℕ ↦ alternantR n S k j * diagW n w j * (alternantR n S m j)ᴴ)
      (if k = m then 1 else 0) := by
  refine Pi.hasSum.mpr fun i ↦ Pi.hasSum.mpr fun ℓ ↦ ?_
  have hpi : HasSum (fun p : ℕ × Fin n ↦
        S (n * k + i.1) (n * p.1 + p.2.1) * star (S (n * m + ℓ.1) (n * p.1 + p.2.1)) *
          (w (n * p.1 + p.2.1) : ℂ))
      (if n * k + i.1 = n * m + ℓ.1 then 1 else 0) :=
    (natBlockEquiv n).hasSum_iff.mpr (horth (n * k + i.1) (n * m + ℓ.1))
  have hblock : HasSum (fun j : ℕ ↦ ∑ s : Fin n,
        S (n * k + i.1) (n * j + s.1) * star (S (n * m + ℓ.1) (n * j + s.1)) *
          (w (n * j + s.1) : ℂ))
      (if n * k + i.1 = n * m + ℓ.1 then 1 else 0) :=
    hpi.prod_fiberwise fun _ ↦ hasSum_fintype _
  have hterm : ∀ j : ℕ,
      (alternantR n S k j * diagW n w j * (alternantR n S m j)ᴴ) i ℓ =
        ∑ s : Fin n, S (n * k + i.1) (n * j + s.1) *
          star (S (n * m + ℓ.1) (n * j + s.1)) * (w (n * j + s.1) : ℂ) := by
    intro j
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_eq_single s]
    · simp only [alternantR, diagW, Matrix.of_apply, Matrix.diagonal_apply, ↓reduceIte,
        conjTranspose_apply]
      ring
    · intro x _ hxs
      simp [diagW, hxs]
    · intro hs; exact absurd (Finset.mem_univ s) hs
  have htarget : (if n * k + i.1 = n * m + ℓ.1 then (1 : ℂ) else 0) =
      (if k = m then (1 : Matrix (Fin n) (Fin n) ℂ) else 0) i ℓ := by
    by_cases hkm : k = m
    · subst hkm
      by_cases hiℓ : i = ℓ
      · subst hiℓ; simp
      · have hne' : i.1 ≠ ℓ.1 := Fin.val_ne_of_ne hiℓ
        simp [hne', hiℓ]
    · have hne : n * k + i.1 ≠ n * m + ℓ.1 := by
        intro h
        apply hkm
        have := congrArg (natBlockEquiv n).symm h
        have ha : natBlockEquiv n (k, i) = n * k + i.1 := rfl
        have hb : natBlockEquiv n (m, ℓ) = n * m + ℓ.1 := rfl
        rw [← ha, ← hb, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at this
        exact (Prod.mk.inj this).1
      simp [hne, hkm]
  simpa only [hterm, htarget] using hblock

private lemma isUnit_diag_sqrt {n : ℕ} (f : Fin n → ℝ) (hf : ∀ ℓ : Fin n, 0 < f ℓ) :
    IsUnit (Matrix.diagonal fun ℓ : Fin n ↦ (Real.sqrt (f ℓ) : ℂ)) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal]
  refine isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun ℓ _ ↦ ?_)
  exact Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (hf ℓ))

private lemma spectralTheta_diag_mul_conj {n : ℕ} {M : Type*} [MatrixInner n M]
    (e0 φj : M) (L : Matrix (Fin n) (Fin n) ℂ) (f : Fin n → ℝ) (d : Fin n → ℝ)
    (hf : ∀ ℓ : Fin n, 0 < f ℓ) (hL : IsUnit L)
    (hmat : matInner (n := n) e0 φj =
      L * Matrix.diagonal fun ℓ : Fin n ↦ (Real.sqrt (f ℓ) : ℂ)) :
    spectralTheta (n := n) e0 φj (Matrix.diagonal fun ℓ ↦ (d ℓ : ℂ)) =
      L * (Matrix.diagonal fun ℓ ↦ (d ℓ : ℂ)) * Ring.inverse L := by
  let Dsq := Matrix.diagonal fun ℓ : Fin n ↦ (Real.sqrt (f ℓ) : ℂ)
  let D := Matrix.diagonal fun ℓ : Fin n ↦ (d ℓ : ℂ)
  have hDsq : IsUnit Dsq := isUnit_diag_sqrt f hf
  have hDh : Dᴴ = D := by
    simp [D, Matrix.diagonal_conjTranspose]
  have hcomm : Dsq * D = D * Dsq := by
    simp only [Dsq, D, Matrix.diagonal_mul_diagonal]
    congr 1; funext ℓ; ring
  rw [spectralTheta_def, hmat, hDh, Ring.inverse_mul (Or.inl hL)]
  calc L * Dsq * D * (Ring.inverse Dsq * Ring.inverse L)
      = L * (Dsq * D) * Ring.inverse Dsq * Ring.inverse L := by noncomm_ring
    _ = L * (D * Dsq) * Ring.inverse Dsq * Ring.inverse L := by rw [hcomm]
    _ = L * D * (Dsq * Ring.inverse Dsq) * Ring.inverse L := by noncomm_ring
    _ = L * D * Ring.inverse L := by rw [Ring.mul_inverse_cancel _ hDsq, mul_one]

/-- Spectral parameter conjugation (`prop:L-R` item 2, `lines 559, 578–630`, finite rank):
when `(φ j ℓ, e k i) = S (n * k + i) (n * j + ℓ) √(w_{nj+ℓ})`, `L(j)` is invertible,
and `w_{nj+ℓ} > 0`, the spectral parameter of `diag(d)` satisfies
`θ_j = L(j) diag(d) L(j)⁻¹`. -/
theorem spectralTheta_eq_alternantL_conj {n N : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (e φ : Fin (N + 1) → Fin n → V) (S : ℕ → ℕ → ℂ) (w : ℕ → ℝ) (hw : ∀ s, 0 ≤ w s)
    (hinner : ∀ k j : Fin (N + 1), ∀ i ℓ : Fin n,
      ⟪φ j ℓ, e k i⟫_ℂ = S (n * k.1 + i.1) (n * j.1 + ℓ.1) * (Real.sqrt (w (n * j.1 + ℓ.1)) : ℂ))
    (j : Fin (N + 1)) (hL : IsUnit (alternantL n S j.1))
    (hwpos : ∀ ℓ : Fin n, 0 < w (n * j.1 + ℓ.1)) (d : Fin n → ℝ) :
    spectralTheta (n := n) (e ⟨0, Nat.succ_pos N⟩) (φ j)
        (Matrix.diagonal fun ℓ ↦ (d ℓ : ℂ)) =
      alternantL n S j.1 * (Matrix.diagonal fun ℓ ↦ (d ℓ : ℂ)) *
        Ring.inverse (alternantL n S j.1) :=
  spectralTheta_diag_mul_conj (e ⟨0, Nat.succ_pos N⟩) (φ j) (alternantL n S j.1)
    (fun ℓ ↦ w (n * j.1 + ℓ.1)) d hwpos hL ((alternant_factorization_fin e φ S w hw hinner).1 j)

/-- Spectral parameter conjugation (`prop:L-R` item 2, countable rank):
`θ_j = L(j) diag(d) L(j)⁻¹`. -/
theorem spectralTheta_eq_alternantL_conj_nat {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (e φ : ℕ → Fin n → V) (S : ℕ → ℕ → ℂ) (w : ℕ → ℝ) (hw : ∀ s, 0 ≤ w s)
    (hinner : ∀ k j : ℕ, ∀ i ℓ : Fin n,
      ⟪φ j ℓ, e k i⟫_ℂ = S (n * k + i.1) (n * j + ℓ.1) * (Real.sqrt (w (n * j + ℓ.1)) : ℂ))
    (j : ℕ) (hL : IsUnit (alternantL n S j))
    (hwpos : ∀ ℓ : Fin n, 0 < w (n * j + ℓ.1)) (d : Fin n → ℝ) :
    spectralTheta (n := n) (e 0) (φ j) (Matrix.diagonal fun ℓ ↦ (d ℓ : ℂ)) =
      alternantL n S j * (Matrix.diagonal fun ℓ ↦ (d ℓ : ℂ)) * Ring.inverse (alternantL n S j) :=
  spectralTheta_diag_mul_conj (e 0) (φ j) (alternantL n S j)
    (fun ℓ ↦ w (n * j + ℓ.1)) d hwpos hL ((alternant_factorization_nat e φ S w hw hinner).1 j)

/-- Block polynomial evaluation (`prop:L-R` item 5, `lines 564, 637–646`, finite rank):
combining `matInner_eq_mvopPoly_eval_fin` with `alternant_factorization_fin`,
`Π_k(θ_j) = R_k(j) L(j)⁻¹`. -/
theorem mvopPoly_eval_spectralTheta_eq_alternantR_mul_inv {n N : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (e φ : Fin (N + 1) → Fin n → V)
    (P : (Fin n → V) →ₗ[Matrix (Fin n) (Fin n) ℂ] (Fin n → V))
    (A B : Fin (N + 1) → Matrix (Fin n) (Fin n) ℂ)
    (hPsym : IsMatSelfAdjoint (n := n) P) (hPtrid : IsMatTridiagonalFin P e A B)
    (hA : ∀ k : Fin (N + 1), 1 ≤ k.1 → IsUnit (A k))
    (S : ℕ → ℕ → ℂ) (w : ℕ → ℝ) (hw : ∀ s, 0 ≤ w s)
    (hinner : ∀ k j : Fin (N + 1), ∀ i ℓ : Fin n,
      ⟪φ j ℓ, e k i⟫_ℂ = S (n * k.1 + i.1) (n * j.1 + ℓ.1) * (Real.sqrt (w (n * j.1 + ℓ.1)) : ℂ))
    (k j : Fin (N + 1)) (αj : Matrix (Fin n) (Fin n) ℂ) (hφj : P (φ j) = αj • φ j)
    (hL : IsUnit (alternantL n S j.1)) (hwpos : ∀ ℓ : Fin n, 0 < w (n * j.1 + ℓ.1)) :
    (mvopPoly (fun r ↦ if hr : r ≤ N then A ⟨r, Nat.lt_succ_of_le hr⟩ else 1)
        (fun r ↦ if hr : r ≤ N then B ⟨r, Nat.lt_succ_of_le hr⟩ else 0) k.1).eval
      (spectralTheta (n := n) (e ⟨0, Nat.succ_pos N⟩) (φ j) αj) =
      alternantR n S k.1 j.1 * Ring.inverse (alternantL n S j.1) := by
  have hfac := alternant_factorization_fin e φ S w hw hinner
  let Dsq : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.diagonal fun ℓ ↦ (Real.sqrt (w (n * j.1 + ℓ.1)) : ℂ)
  have hDsq : IsUnit Dsq := isUnit_diag_sqrt (fun ℓ ↦ w (n * j.1 + ℓ.1)) hwpos
  have h0 : IsUnit (matInner (n := n) (e ⟨0, Nat.succ_pos N⟩) (φ j)) := by
    rw [hfac.1 j]
    exact hL.mul hDsq
  have htr := matInner_eq_mvopPoly_eval_fin hPsym hPtrid hA hφj h0 k
  have hR := hfac.2.2 k j hL hwpos
  have hmul := congrArg (· * Ring.inverse (matInner (n := n) (e ⟨0, Nat.succ_pos N⟩) (φ j))) htr
  change matInner (n := n) (e k) (φ j) *
      Ring.inverse (matInner (n := n) (e ⟨0, Nat.succ_pos N⟩) (φ j)) =
    (mvopPoly (fun r ↦ if hr : r ≤ N then A ⟨r, Nat.lt_succ_of_le hr⟩ else 1)
        (fun r ↦ if hr : r ≤ N then B ⟨r, Nat.lt_succ_of_le hr⟩ else 0) k.1).eval
      (spectralTheta (n := n) (e ⟨0, Nat.succ_pos N⟩) (φ j) αj) *
      matInner (n := n) (e ⟨0, Nat.succ_pos N⟩) (φ j) *
      Ring.inverse (matInner (n := n) (e ⟨0, Nat.succ_pos N⟩) (φ j)) at hmul
  rw [hR, mul_assoc, Ring.mul_inverse_cancel _ h0, mul_one] at hmul
  exact hmul.symm

end AlternantMVOP

end Papers.arxiv_2510_25948
