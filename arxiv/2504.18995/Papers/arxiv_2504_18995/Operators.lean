/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Yan, "On the spectral identities and
   fundamental properties of one-sided Drazin inverses in Banach algebras", arXiv:2504.18995v1,
   https://arxiv.org/abs/2504.18995v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fredholm.BFredholmDrazin
public import Papers.arxiv_2504_18995.Intertwining

/-!
# Spectral Identities for One-Sided B-Fredholm Operators on Banach Spaces

Formalization of Section 5 of Kai Yan, *"On the spectral identities and fundamental properties of
one-sided Drazin inverses in Banach algebras"* (`arXiv:2504.18995`), under standard Lean axioms
only:

* **Theorem 5.1**: Hamdan--Berkani Atkinson-type characterizations of left, right, and two-sided
  B-Fredholm operators $T \in \mathcal{B}(X)$ via one-sided and two-sided Drazin invertibility
  of $\pi(T)$ in the finite-rank quotient $\mathcal{B}(X)/\mathcal{F}(X)$
  (`ContinuousLinearMap.finiteRankMk`):
  `isLeftBFredholm_iff_isLeftDrazinInvertible_finiteRankMk`,
  `isRightBFredholm_iff_isRightDrazinInvertible_finiteRankMk`, and
  `isBFredholm_iff_isDrazinInvertible_finiteRankMk`.
* **Corollary 5.2 (`\label{5.2}`)**: Nonzero spectral identities
  $\sigma_{*}(T S) \setminus \{0\} = \sigma_{*}(S T) \setminus \{0\}$ for
  $* \in \{\mathrm{LBF}, \mathrm{RBF}, \mathrm{BF}\}$.
* **Corollary 5.3 (`\label{5.3}`)**: Nonzero spectral identities
  $\sigma_{*}(T) \setminus \{0\} = \sigma_{*}(S) \setminus \{0\}$ for intertwining bounded linear
  operators satisfying $S T^n = T^{n+1}$ and $T S^n = S^{n+1}$ for
  $* \in \{\mathrm{LBF}, \mathrm{RBF}, \mathrm{BF}\}$.

All declarations live inside `namespace Papers.«arxiv-2504.18995»`.
-/

public section

namespace Papers.arxiv_2504_18995

open GeneralizedInverse

section BFredholmAtkinsonAndSpectra

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]

/-- Left B-Fredholm Atkinson-type characterization: a bounded linear operator $T \in \mathcal{B}(X)$
on a Banach space is left B-Fredholm if and only if its quotient image $\pi(T)$ in
$\mathcal{B}(X)/\mathcal{F}(X)$ is left Drazin invertible. -/
theorem isLeftBFredholm_iff_isLeftDrazinInvertible_finiteRankMk (T : X →L[𝕜] X) :
    T.IsLeftBFredholm ↔ IsLeftDrazinInvertible (ContinuousLinearMap.finiteRankMk 𝕜 X T) :=
  ContinuousLinearMap.isLeftBFredholm_iff_isLeftDrazinInvertible_finiteRankMk T

/-- Right B-Fredholm Atkinson-type characterization: a bounded linear operator
$T \in \mathcal{B}(X)$ on a Banach space is right B-Fredholm if and only if its quotient image
$\pi(T)$ in $\mathcal{B}(X)/\mathcal{F}(X)$ is right Drazin invertible. -/
theorem isRightBFredholm_iff_isRightDrazinInvertible_finiteRankMk (T : X →L[𝕜] X) :
    T.IsRightBFredholm ↔ IsRightDrazinInvertible (ContinuousLinearMap.finiteRankMk 𝕜 X T) :=
  ContinuousLinearMap.isRightBFredholm_iff_isRightDrazinInvertible_finiteRankMk T

/-- Two-sided B-Fredholm Atkinson-type characterization: a bounded linear operator
$T \in \mathcal{B}(X)$ on a Banach space is B-Fredholm if and only if its quotient image $\pi(T)$
in $\mathcal{B}(X)/\mathcal{F}(X)$ is Drazin invertible. -/
theorem isBFredholm_iff_isDrazinInvertible_finiteRankMk (T : X →L[𝕜] X) :
    T.IsBFredholm ↔ IsDrazinInvertible (ContinuousLinearMap.finiteRankMk 𝕜 X T) :=
  ContinuousLinearMap.isBFredholm_iff_isDrazinInvertible_finiteRankMk T

/-- Identification of the left B-Fredholm spectrum of $T \in \mathcal{B}(X)$ with the left
Drazin spectrum of $\pi(T)$ in $\mathcal{B}(X)/\mathcal{F}(X)$. -/
theorem leftBFredholmSpectrum_eq_leftDrazinSpectrum (T : X →L[𝕜] X) :
    ContinuousLinearMap.leftBFredholmSpectrum 𝕜 T =
      leftDrazinSpectrum 𝕜 (ContinuousLinearMap.finiteRankMk 𝕜 X T) := by
  ext μ
  simp only [ContinuousLinearMap.mem_leftBFredholmSpectrum_iff, mem_leftDrazinSpectrum_iff,
    isLeftBFredholm_iff_isLeftDrazinInvertible_finiteRankMk, map_sub, AlgHom.commutes]

/-- Identification of the right B-Fredholm spectrum of $T \in \mathcal{B}(X)$ with the right
Drazin spectrum of $\pi(T)$ in $\mathcal{B}(X)/\mathcal{F}(X)$. -/
theorem rightBFredholmSpectrum_eq_rightDrazinSpectrum (T : X →L[𝕜] X) :
    ContinuousLinearMap.rightBFredholmSpectrum 𝕜 T =
      rightDrazinSpectrum 𝕜 (ContinuousLinearMap.finiteRankMk 𝕜 X T) := by
  ext μ
  simp only [ContinuousLinearMap.mem_rightBFredholmSpectrum_iff, mem_rightDrazinSpectrum_iff,
    isRightBFredholm_iff_isRightDrazinInvertible_finiteRankMk, map_sub, AlgHom.commutes]

private lemma isDrazinInverseOf_neg {R : Type*} [Ring R] {b x : R} {k : ℕ}
    (hx : IsDrazinInverseOf b x k) : IsDrazinInverseOf (-b) (-x) k := by
  rw [isDrazinInverseOf_iff] at hx ⊢
  refine ⟨hx.1.neg_left.neg_right, ?_, ?_⟩
  · rw [neg_mul_neg, mul_neg, hx.2.1]
  · rw [neg_pow, mul_assoc ((-1 : R) ^ k * b ^ k), neg_mul_neg, mul_assoc ((-1 : R) ^ k),
      ← mul_assoc (b ^ k), hx.2.2, ← neg_pow]

private lemma isDrazinInvertible_neg_iff {R : Type*} [Ring R] {b : R} :
    IsDrazinInvertible (-b) ↔ IsDrazinInvertible b := by
  simp only [isDrazinInvertible_iff]
  exact ⟨fun ⟨x, k, hx⟩ ↦ ⟨-x, k, neg_neg b ▸ isDrazinInverseOf_neg hx⟩,
    fun ⟨x, k, hx⟩ ↦ ⟨-x, k, isDrazinInverseOf_neg hx⟩⟩

/-- Identification of the B-Fredholm spectrum of $T \in \mathcal{B}(X)$ with the Drazin spectrum
of $\pi(T)$ in $\mathcal{B}(X)/\mathcal{F}(X)$. -/
theorem bfredholmSpectrum_eq_drazinSpectrum (T : X →L[𝕜] X) :
    ContinuousLinearMap.bfredholmSpectrum 𝕜 T =
      drazinSpectrum 𝕜 (ContinuousLinearMap.finiteRankMk 𝕜 X T) := by
  ext μ
  simp only [ContinuousLinearMap.mem_bfredholmSpectrum_iff, mem_drazinSpectrum_iff,
    isBFredholm_iff_isDrazinInvertible_finiteRankMk, map_sub, AlgHom.commutes]
  rw [← neg_sub (ContinuousLinearMap.finiteRankMk 𝕜 X T) (algebraMap 𝕜 _ μ),
    isDrazinInvertible_neg_iff]

/-- Decomposition of the B-Fredholm spectrum as the union of the left and right B-Fredholm
spectra. -/
theorem bfredholmSpectrum_eq_union (T : X →L[𝕜] X) :
    ContinuousLinearMap.bfredholmSpectrum 𝕜 T =
      ContinuousLinearMap.leftBFredholmSpectrum 𝕜 T ∪
        ContinuousLinearMap.rightBFredholmSpectrum 𝕜 T := by
  ext μ
  simp only [ContinuousLinearMap.mem_bfredholmSpectrum_iff, Set.mem_union,
    ContinuousLinearMap.mem_leftBFredholmSpectrum_iff,
    ContinuousLinearMap.mem_rightBFredholmSpectrum_iff,
    ContinuousLinearMap.isBFredholm_iff_isLeftBFredholm_and_isRightBFredholm, not_and_or]

/-- Nonzero left B-Fredholm spectral identity for operator products:
$\sigma_{\mathrm{LBF}}(T S) \setminus \{0\} = \sigma_{\mathrm{LBF}}(S T) \setminus \{0\}$. -/
theorem leftBFredholmSpectrum_mul_diff_zero (T S : X →L[𝕜] X) :
    ContinuousLinearMap.leftBFredholmSpectrum 𝕜 (T * S) \ {0} =
      ContinuousLinearMap.leftBFredholmSpectrum 𝕜 (S * T) \ {0} := by
  rw [leftBFredholmSpectrum_eq_leftDrazinSpectrum, leftBFredholmSpectrum_eq_leftDrazinSpectrum,
    map_mul, map_mul]
  exact leftDrazinSpectrum_mul_diff_zero 𝕜
    (ContinuousLinearMap.finiteRankMk 𝕜 X T) (ContinuousLinearMap.finiteRankMk 𝕜 X S)

/-- Nonzero right B-Fredholm spectral identity for operator products:
$\sigma_{\mathrm{RBF}}(T S) \setminus \{0\} = \sigma_{\mathrm{RBF}}(S T) \setminus \{0\}$. -/
theorem rightBFredholmSpectrum_mul_diff_zero (T S : X →L[𝕜] X) :
    ContinuousLinearMap.rightBFredholmSpectrum 𝕜 (T * S) \ {0} =
      ContinuousLinearMap.rightBFredholmSpectrum 𝕜 (S * T) \ {0} := by
  rw [rightBFredholmSpectrum_eq_rightDrazinSpectrum, rightBFredholmSpectrum_eq_rightDrazinSpectrum,
    map_mul, map_mul]
  exact rightDrazinSpectrum_mul_diff_zero 𝕜
    (ContinuousLinearMap.finiteRankMk 𝕜 X T) (ContinuousLinearMap.finiteRankMk 𝕜 X S)

/-- Nonzero B-Fredholm spectral identity for operator products:
$\sigma_{\mathrm{BF}}(T S) \setminus \{0\} = \sigma_{\mathrm{BF}}(S T) \setminus \{0\}$. -/
theorem bfredholmSpectrum_mul_diff_zero (T S : X →L[𝕜] X) :
    ContinuousLinearMap.bfredholmSpectrum 𝕜 (T * S) \ {0} =
      ContinuousLinearMap.bfredholmSpectrum 𝕜 (S * T) \ {0} := by
  rw [bfredholmSpectrum_eq_union, bfredholmSpectrum_eq_union,
    Set.union_sdiff_distrib, Set.union_sdiff_distrib,
    leftBFredholmSpectrum_mul_diff_zero, rightBFredholmSpectrum_mul_diff_zero]

/-- Nonzero left B-Fredholm spectral identity for power-intertwining operators: if
$S T^n = T^{n+1}$ and $T S^n = S^{n+1}$, then
$\sigma_{\mathrm{LBF}}(T) \setminus \{0\} = \sigma_{\mathrm{LBF}}(S) \setminus \{0\}$. -/
theorem leftBFredholmSpectrum_diff_zero_of_intertwine {T S : X →L[𝕜] X} {n : ℕ}
    (hST : S * T ^ n = T ^ (n + 1)) (hTS : T * S ^ n = S ^ (n + 1)) :
    ContinuousLinearMap.leftBFredholmSpectrum 𝕜 T \ {0} =
      ContinuousLinearMap.leftBFredholmSpectrum 𝕜 S \ {0} := by
  rw [leftBFredholmSpectrum_eq_leftDrazinSpectrum, leftBFredholmSpectrum_eq_leftDrazinSpectrum]
  have h1 : ContinuousLinearMap.finiteRankMk 𝕜 X T *
      (ContinuousLinearMap.finiteRankMk 𝕜 X S) ^ n =
      (ContinuousLinearMap.finiteRankMk 𝕜 X S) ^ (n + 1) := by
    rw [← map_pow, ← map_mul, hTS, map_pow]
  have h2 : ContinuousLinearMap.finiteRankMk 𝕜 X S *
      (ContinuousLinearMap.finiteRankMk 𝕜 X T) ^ n =
      (ContinuousLinearMap.finiteRankMk 𝕜 X T) ^ (n + 1) := by
    rw [← map_pow, ← map_mul, hST, map_pow]
  exact leftDrazinSpectrum_diff_zero_of_intertwine 𝕜 h1 h2

/-- Nonzero right B-Fredholm spectral identity for power-intertwining operators: if
$S T^n = T^{n+1}$ and $T S^n = S^{n+1}$, then
$\sigma_{\mathrm{RBF}}(T) \setminus \{0\} = \sigma_{\mathrm{RBF}}(S) \setminus \{0\}$. -/
theorem rightBFredholmSpectrum_diff_zero_of_intertwine {T S : X →L[𝕜] X} {n : ℕ}
    (hST : S * T ^ n = T ^ (n + 1)) (hTS : T * S ^ n = S ^ (n + 1)) :
    ContinuousLinearMap.rightBFredholmSpectrum 𝕜 T \ {0} =
      ContinuousLinearMap.rightBFredholmSpectrum 𝕜 S \ {0} := by
  rw [rightBFredholmSpectrum_eq_rightDrazinSpectrum, rightBFredholmSpectrum_eq_rightDrazinSpectrum]
  have h1 : ContinuousLinearMap.finiteRankMk 𝕜 X T *
      (ContinuousLinearMap.finiteRankMk 𝕜 X S) ^ n =
      (ContinuousLinearMap.finiteRankMk 𝕜 X S) ^ (n + 1) := by
    rw [← map_pow, ← map_mul, hTS, map_pow]
  have h2 : ContinuousLinearMap.finiteRankMk 𝕜 X S *
      (ContinuousLinearMap.finiteRankMk 𝕜 X T) ^ n =
      (ContinuousLinearMap.finiteRankMk 𝕜 X T) ^ (n + 1) := by
    rw [← map_pow, ← map_mul, hST, map_pow]
  exact rightDrazinSpectrum_diff_zero_of_intertwine 𝕜 h1 h2

/-- Nonzero B-Fredholm spectral identity for power-intertwining operators: if
$S T^n = T^{n+1}$ and $T S^n = S^{n+1}$, then
$\sigma_{\mathrm{BF}}(T) \setminus \{0\} = \sigma_{\mathrm{BF}}(S) \setminus \{0\}$. -/
theorem bfredholmSpectrum_diff_zero_of_intertwine {T S : X →L[𝕜] X} {n : ℕ}
    (hST : S * T ^ n = T ^ (n + 1)) (hTS : T * S ^ n = S ^ (n + 1)) :
    ContinuousLinearMap.bfredholmSpectrum 𝕜 T \ {0} =
      ContinuousLinearMap.bfredholmSpectrum 𝕜 S \ {0} := by
  rw [bfredholmSpectrum_eq_union, bfredholmSpectrum_eq_union,
    Set.union_sdiff_distrib, Set.union_sdiff_distrib,
    leftBFredholmSpectrum_diff_zero_of_intertwine hST hTS,
    rightBFredholmSpectrum_diff_zero_of_intertwine hST hTS]

end BFredholmAtkinsonAndSpectra

end Papers.arxiv_2504_18995

end
