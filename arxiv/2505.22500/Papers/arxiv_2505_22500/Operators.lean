module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Orozco López, "Deformed Bivariate
   $q$-Appell Polynomials", arXiv:2505.22500 (arXiv:2505.22500v1),
   https://arxiv.org/abs/2505.22500. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_22500.OrderIdentities

/-!
# Deformed $q$-Appell Operators and Quasi-$q$-Appell Polynomials

This module formalizes Definitions 3--4, the partial Jackson $q$-derivative formulas, the
non-Appell witnesses, the comparison identities, and Theorems 13--15 in Section 3 of Ronald Orozco
López, *Deformed Bivariate $q$-Appell Polynomials* (`arXiv:2505.22500v1`):

1. **Locally-Finite $X^k$-Weighted Formal Series Sums (`psFormalSumX`)**: coefficientwise formal
   sum $\sum_{k=0}^\infty G_k(X) X^k \in R\llbracket X \rrbracket$, finite-truncation agreement,
   left-multiplication distributivity, constant-series specialization, and triangular reindexing.
2. **Deformed $q$-Appell Operators and Quasi-$q$-Appell Polynomials**: operators
   $\mathscr{A}_\alpha(y D_q \mid u)$ and $\mathscr{A}_\alpha(x, y; D_q \mid u)$ on `Polynomial K`
   and `PowerSeries K`, $u$-deformed homogeneous quasi-$q$-Appell polynomials
   $\mathrm{Q}_{n,q}^{(\alpha)}(x, y; u)$, and $u$-deformed trivariate quasi-$q$-Appell polynomials
   $\mathrm{Q}_{n,q}^{(\alpha)}(x, y, z; u)$ (plus complex-order wrappers over $\mathbb{C}$).
3. **Partial Jackson $q$-Derivatives, Non-Appell Witnesses, and Comparison Relations**: all five
   partial Jackson $q$-derivatives, non-Appell witnesses for $u \ne 1$, and comparison identities.
4. **Monomial Action and Formal $q$-Exponential Generating Series**: operator action on $z^n$,
   formal operator bridge, and little/big $q$-exponential generating series.

## Main declarations

* `Papers.«arxiv-2505.22500».psFormalSumX`,
  `Papers.«arxiv-2505.22500».coeff_psFormalSumX_eq_sum_range`,
  `Papers.«arxiv-2505.22500».mul_psFormalSumX`, `Papers.«arxiv-2505.22500».psFormalSumX_C`,
  `Papers.«arxiv-2505.22500».psFormalSumX_sum_range`.
* `Papers.«arxiv-2505.22500».homogQuasiQAppell`,
  `Papers.«arxiv-2505.22500».trivariateQuasiQAppell`,
  `Papers.«arxiv-2505.22500».homogQuasiQAppellOrder`,
  `Papers.«arxiv-2505.22500».trivariateQuasiQAppellOrder`,
  `Papers.«arxiv-2505.22500».deformedQAppellOp`, `Papers.«arxiv-2505.22500».psDeformedQAppellOpX`,
  `Papers.«arxiv-2505.22500».deformedBivariateQAppellOp`,
  `Papers.«arxiv-2505.22500».psDeformedBivariateQAppellOp`,
  `Papers.«arxiv-2505.22500».psDeformedBivariateQAppellOpZ`.
* `Papers.«arxiv-2505.22500».qDeriv_homogQuasiQAppell_left`,
  `Papers.«arxiv-2505.22500».qDeriv_homogQuasiQAppell_right`,
  `Papers.«arxiv-2505.22500».qDeriv_trivariateQuasiQAppell_x`,
  `Papers.«arxiv-2505.22500».qDeriv_trivariateQuasiQAppell_y`,
  `Papers.«arxiv-2505.22500».qDeriv_trivariateQuasiQAppell_z`,
  `Papers.«arxiv-2505.22500».qDeriv_homogQuasiQAppell_left_ne_deformed`,
  `Papers.«arxiv-2505.22500».qDeriv_trivariateQuasiQAppell_z_ne_deformed`,
  `Papers.«arxiv-2505.22500».deformedQAppellPoly_eq_homogQuasiQAppell`,
  `Papers.«arxiv-2505.22500».deformedBivariateQAppell_eq_trivariateQuasiQAppell`.
* `Papers.«arxiv-2505.22500».eval_deformedBivariateQAppellOp_X_pow`,
  `Papers.«arxiv-2505.22500».qEGF_trivariateQuasiQAppell_eq_op`,
  `Papers.«arxiv-2505.22500».qEGF_trivariateQuasiQAppell`,
  `Papers.«arxiv-2505.22500».qEGF_q_pow_trivariateQuasiQAppell`.

## Source correspondence

* `main.tex` (`arXiv:2505.22500v1`, Section 3, lines 494--578):
  - Definition 3 (lines 496--505): `deformedQAppellOp`, `psDeformedQAppellOpX`,
    `deformedBivariateQAppellOp`, `psDeformedBivariateQAppellOp`, `psDeformedBivariateQAppellOpZ`.
  - Definition 4 (`\label{eqn_dhq_appell}`, `\label{eqn_dtq_appell}`, lines 507--516):
    `homogQuasiQAppell`, `trivariateQuasiQAppell`, `homogQuasiQAppellOrder`,
    `trivariateQuasiQAppellOrder`.
  - Partial $q$-derivatives, non-Appell remark, and comparison relations (lines 518--532):
    `qDeriv_homogQuasiQAppell_left`, `qDeriv_homogQuasiQAppell_right`,
    `qDeriv_trivariateQuasiQAppell_x`, `qDeriv_trivariateQuasiQAppell_y`,
    `qDeriv_trivariateQuasiQAppell_z`, `qDeriv_homogQuasiQAppell_left_ne_deformed`,
    `exists_homogQuasiQAppell_not_deformedQAppell`, `qDeriv_trivariateQuasiQAppell_z_ne_deformed`,
    `exists_trivariateQuasiQAppell_not_deformedQAppell`,
    `deformedQAppellPoly_eq_homogQuasiQAppell`,
    `deformedBivariateQAppell_eq_trivariateQuasiQAppell`.
  - Theorem 13 (lines 535--546): `eval_deformedQAppellOp_X_pow`,
    `eval_deformedBivariateQAppellOp_X_pow`, `qEGF_trivariateQuasiQAppell_eq_op`,
    `qEGF_trivariateQuasiQAppell_one_eq_op`.
  - Theorem 14 (lines 548--562): `qEGF_trivariateQuasiQAppell`,
    `qEGF_trivariateQuasiQAppellOrder`.
  - Theorem 15 (lines 564--578): `qEGF_q_pow_trivariateQuasiQAppell`,
    `qEGF_q_pow_trivariateQuasiQAppellOrder`.
-/

@[expose] public section

namespace Papers.arxiv_2505_22500

open Finset

/-! ### Locally-finite $X^k$-weighted formal series sums (`psFormalSumX`) -/

section FormalSumX

variable {R : Type*} [CommRing R]

/-- Locally-finite $X^k$-weighted formal power series sum
$\sum_{k=0}^\infty G_k(X) X^k \in R\llbracket X \rrbracket$, with $n$-th coefficient
$\sum_{k=0}^n [X^{n-k}] G_k(X)$. -/
noncomputable def psFormalSumX (G : ℕ → PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun n ↦ ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff (n - k) (G k)

/-- Unfolding formula for `psFormalSumX`. -/
theorem psFormalSumX_def (G : ℕ → PowerSeries R) :
    psFormalSumX G =
      PowerSeries.mk fun n ↦ ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff (n - k) (G k) := rfl

@[simp, grind =]
theorem coeff_psFormalSumX (G : ℕ → PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (psFormalSumX G) =
      ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff (n - k) (G k) :=
  PowerSeries.coeff_mk n _

/-- Finite-truncation agreement: for $n \le N$, the $n$-th coefficient of `psFormalSumX G` agrees
with that of the finite truncation $\sum_{k=0}^N G_k(X) X^k$. -/
theorem coeff_psFormalSumX_eq_sum_range (G : ℕ → PowerSeries R) {n N : ℕ} (hnN : n ≤ N) :
    PowerSeries.coeff n (psFormalSumX G) =
      PowerSeries.coeff n (∑ k ∈ Finset.range (N + 1), G k * PowerSeries.X ^ k) := by
  rw [coeff_psFormalSumX, map_sum, ← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hnN))]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [PowerSeries.coeff_mul_X_pow', ite_eq_left hkn]
  · intro k _ hkn
    have hnot : ¬ k ≤ n := fun h ↦ hkn (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
    rw [PowerSeries.coeff_mul_X_pow', ite_eq_right hnot]

private lemma coeff_mul_eq_of_coeff_eq (H A B : PowerSeries R) {n : ℕ}
    (h : ∀ m ≤ n, PowerSeries.coeff m A = PowerSeries.coeff m B) :
    PowerSeries.coeff n (H * A) = PowerSeries.coeff n (H * B) := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  have hij_le : ij.2 ≤ n := by
    have hsum := Finset.mem_antidiagonal.mp hij
    omega
  rw [h ij.2 hij_le]

/-- Left multiplication distributes into `psFormalSumX`:
$H(X) \sum_{k=0}^\infty G_k(X) X^k = \sum_{k=0}^\infty (H(X) G_k(X)) X^k$. -/
theorem mul_psFormalSumX (H : PowerSeries R) (G : ℕ → PowerSeries R) :
    H * psFormalSumX G = psFormalSumX (fun k ↦ H * G k) := by
  ext n
  rw [coeff_mul_eq_of_coeff_eq H _ (∑ k ∈ Finset.range (n + 1), G k * PowerSeries.X ^ k)
    (fun m hm ↦ coeff_psFormalSumX_eq_sum_range G hm),
    Finset.mul_sum, coeff_psFormalSumX_eq_sum_range (fun k ↦ H * G k) le_rfl]
  simp only [mul_assoc]

/-- Specialization of `psFormalSumX` to constant series $G_k = c_k$ recovers `PowerSeries.mk c`. -/
theorem psFormalSumX_C (c : ℕ → R) :
    psFormalSumX (fun k ↦ PowerSeries.C (c k)) = PowerSeries.mk c := by
  ext n
  rw [coeff_psFormalSumX, PowerSeries.coeff_mk, Finset.sum_eq_single n]
  · simp
  · intro k hk hkn
    have hlt : k < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hkn
    rw [PowerSeries.coeff_C, ite_eq_right (Nat.sub_ne_zero_of_lt hlt)]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) h

/-- Triangular double-sum reindexing for `psFormalSumX`:
$\sum_{m=0}^\infty \bigl(\sum_{i=0}^m A_i(X) B_{i, m-i}(X)\bigr) X^m =
\sum_{i=0}^\infty A_i(X) X^i \sum_{k=0}^\infty B_{i, k}(X) X^k$. -/
theorem psFormalSumX_sum_range (A : ℕ → PowerSeries R) (B : ℕ → ℕ → PowerSeries R) :
    psFormalSumX (fun m ↦ ∑ i ∈ Finset.range (m + 1), A i * B i (m - i)) =
      psFormalSumX (fun i ↦ A i * psFormalSumX (fun k ↦ B i k)) := by
  ext N
  simp_rw [mul_psFormalSumX]
  simp only [coeff_psFormalSumX, map_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun x ↦ ⟨x.2, x.1 - x.2⟩) (fun y ↦ ⟨y.1 + y.2, y.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨m, i⟩ hmi
    simp only [Finset.mem_sigma, Finset.mem_range] at hmi ⊢
    omega
  · rintro ⟨i, k⟩ hik
    simp only [Finset.mem_sigma, Finset.mem_range] at hik ⊢
    omega
  · rintro ⟨m, i⟩ hmi
    simp only [Finset.mem_sigma, Finset.mem_range] at hmi
    exact Sigma.ext (by dsimp only; omega) HEq.rfl
  · rintro ⟨i, k⟩ hik
    simp only [Finset.mem_sigma, Finset.mem_range] at hik
    exact Sigma.ext rfl (heq_of_eq (by dsimp only; omega))
  · rintro ⟨m, i⟩ hmi
    simp only [Finset.mem_sigma, Finset.mem_range] at hmi
    dsimp
    rw [show N - i - (m - i) = N - m by omega]

end FormalSumX

/-! ### Quasi-$q$-Appell polynomials and deformed $q$-Appell operators -/

section QuasiQAppellDefs

variable {R : Type*} [CommRing R]

/-- The $u$-deformed homogeneous quasi-$q$-Appell polynomial
$\mathrm{Q}_{n,q}^{(\alpha)}(x, y; u) =
\sum_{k=0}^n \binom{n}{k}_q u^{\binom{k}{2}} a_k y^k x^{n-k}$. -/
def homogQuasiQAppell (q u : R) (a : ℕ → R) (n : ℕ) (x y : R) : R :=
  ∑ k ∈ Finset.range (n + 1),
    QAnalogue.qBinom q n k * u ^ (k.choose 2) * a k * y ^ k * x ^ (n - k)

/-- Unfolding formula for `homogQuasiQAppell`. -/
theorem homogQuasiQAppell_def (q u : R) (a : ℕ → R) (n : ℕ) (x y : R) :
    homogQuasiQAppell q u a n x y =
      ∑ k ∈ Finset.range (n + 1),
        QAnalogue.qBinom q n k * u ^ (k.choose 2) * a k * y ^ k * x ^ (n - k) := rfl

@[simp, grind =]
theorem homogQuasiQAppell_zero (q u : R) (a : ℕ → R) (x y : R) :
    homogQuasiQAppell q u a 0 x y = a 0 := by
  simp [homogQuasiQAppell_def]

/-- The $u$-deformed trivariate quasi-$q$-Appell polynomial
$\mathrm{Q}_{n,q}^{(\alpha)}(x, y, z; u) =
\sum_{k=0}^n \binom{n}{k}_q \mathrm{P}_{k,q}^{(\alpha)}(x; u) y^k z^{n-k}$. -/
noncomputable def trivariateQuasiQAppell (q u : R) (a : ℕ → R) (n : ℕ) (x y z : R) : R :=
  ∑ k ∈ Finset.range (n + 1),
    QAnalogue.qBinom q n k * (deformedQAppellPoly q u a k).eval x * y ^ k * z ^ (n - k)

/-- Unfolding formula for `trivariateQuasiQAppell`. -/
theorem trivariateQuasiQAppell_def (q u : R) (a : ℕ → R) (n : ℕ) (x y z : R) :
    trivariateQuasiQAppell q u a n x y z =
      ∑ k ∈ Finset.range (n + 1),
        QAnalogue.qBinom q n k * (deformedQAppellPoly q u a k).eval x * y ^ k * z ^ (n - k) := rfl

@[simp, grind =]
theorem trivariateQuasiQAppell_zero (q u : R) (a : ℕ → R) (x y z : R) :
    trivariateQuasiQAppell q u a 0 x y z = a 0 := by
  simp [trivariateQuasiQAppell_def, deformedQAppellPoly_def]

end QuasiQAppellDefs

section ComplexOrderQuasiQAppell

/-- Homogeneous $u$-deformed quasi-$q$-Appell polynomial $\mathrm{Q}_{n,q}^{(\alpha)}(x, y; u)$ of
complex order $\alpha \in \mathbb{C}$ associated with determining series
$\mathcal{A} \in \mathbb{C}\llbracket t \rrbracket$. -/
noncomputable def homogQuasiQAppellOrder (q u : ℂ) (A : PowerSeries ℂ) (α : ℂ) (n : ℕ)
    (x y : ℂ) : ℂ :=
  homogQuasiQAppell q u (seqOfQEGF q (psComplexPow A α)) n x y

/-- Unfolding formula for `homogQuasiQAppellOrder`. -/
theorem homogQuasiQAppellOrder_def (q u : ℂ) (A : PowerSeries ℂ) (α : ℂ) (n : ℕ) (x y : ℂ) :
    homogQuasiQAppellOrder q u A α n x y =
      homogQuasiQAppell q u (seqOfQEGF q (psComplexPow A α)) n x y := rfl

/-- Trivariate $u$-deformed quasi-$q$-Appell polynomial $\mathrm{Q}_{n,q}^{(\alpha)}(x, y, z; u)$
of complex order $\alpha \in \mathbb{C}$ associated with determining series
$\mathcal{A} \in \mathbb{C}\llbracket t \rrbracket$. -/
noncomputable def trivariateQuasiQAppellOrder (q u : ℂ) (A : PowerSeries ℂ) (α : ℂ) (n : ℕ)
    (x y z : ℂ) : ℂ :=
  trivariateQuasiQAppell q u (seqOfQEGF q (psComplexPow A α)) n x y z

/-- Unfolding formula for `trivariateQuasiQAppellOrder`. -/
theorem trivariateQuasiQAppellOrder_def (q u : ℂ) (A : PowerSeries ℂ) (α : ℂ) (n : ℕ)
    (x y z : ℂ) :
    trivariateQuasiQAppellOrder q u A α n x y z =
      trivariateQuasiQAppell q u (seqOfQEGF q (psComplexPow A α)) n x y z := rfl

end ComplexOrderQuasiQAppell

section DeformedQAppellOperators

variable {K : Type*} [Field K]

/-- The deformed $q$-Appell operator
$\mathscr{A}_\alpha(y D_q \mid u) = \sum_{k=0}^\infty u^{\binom{k}{2}} a_k \frac{y^k}{[k]_q!} D_q^k$
acting on `Polynomial K`. -/
noncomputable def deformedQAppellOp (q u : K) (a : ℕ → K) (y : K) (P : Polynomial K) :
    Polynomial K :=
  ∑ k ∈ Finset.range (P.natDegree + 1),
    (u ^ (k.choose 2) * a k * y ^ k / QAnalogue.qFactorial q k) •
      (⇑(QAnalogue.polyQDeriv q))^[k] P

/-- Unfolding formula for `deformedQAppellOp`. -/
theorem deformedQAppellOp_def (q u : K) (a : ℕ → K) (y : K) (P : Polynomial K) :
    deformedQAppellOp q u a y P =
      ∑ k ∈ Finset.range (P.natDegree + 1),
        (u ^ (k.choose 2) * a k * y ^ k / QAnalogue.qFactorial q k) •
          (⇑(QAnalogue.polyQDeriv q))^[k] P := rfl

/-- Formal-power-series action of $\mathscr{A}_\alpha(y D_q \mid u)$ on
$F \in K\llbracket t \rrbracket$:
$\sum_{k=0}^\infty u^{\binom{k}{2}} a_k \frac{(y t)^k}{[k]_q!} (D_q^k F)(t)$. -/
noncomputable def psDeformedQAppellOpX (q u : K) (a : ℕ → K) (y : K) (F : PowerSeries K) :
    PowerSeries K :=
  psFormalSumX fun k ↦
    PowerSeries.C (u ^ (k.choose 2) * a k * y ^ k / QAnalogue.qFactorial q k) *
      (psQDeriv q)^[k] F

/-- Unfolding formula for `psDeformedQAppellOpX`. -/
theorem psDeformedQAppellOpX_def (q u : K) (a : ℕ → K) (y : K) (F : PowerSeries K) :
    psDeformedQAppellOpX q u a y F =
      psFormalSumX fun k ↦
        PowerSeries.C (u ^ (k.choose 2) * a k * y ^ k / QAnalogue.qFactorial q k) *
          (psQDeriv q)^[k] F := rfl

/-- The deformed bivariate $q$-Appell operator
$\mathscr{A}_\alpha(x, y; D_q \mid u) =
\sum_{k=0}^\infty \mathrm{P}_{k,q}^{(\alpha)}(x; u) \frac{y^k}{[k]_q!} D_q^k$ acting on
`Polynomial K`. -/
noncomputable def deformedBivariateQAppellOp (q u : K) (a : ℕ → K) (x y : K) (P : Polynomial K) :
    Polynomial K :=
  ∑ k ∈ Finset.range (P.natDegree + 1),
    ((deformedQAppellPoly q u a k).eval x * y ^ k / QAnalogue.qFactorial q k) •
      (⇑(QAnalogue.polyQDeriv q))^[k] P

/-- Unfolding formula for `deformedBivariateQAppellOp`. -/
theorem deformedBivariateQAppellOp_def (q u : K) (a : ℕ → K) (x y : K) (P : Polynomial K) :
    deformedBivariateQAppellOp q u a x y P =
      ∑ k ∈ Finset.range (P.natDegree + 1),
        ((deformedQAppellPoly q u a k).eval x * y ^ k / QAnalogue.qFactorial q k) •
          (⇑(QAnalogue.polyQDeriv q))^[k] P := rfl

/-- Formal-power-series action of $\mathscr{A}_\alpha(x, y; D_q \mid u)$ on
$F \in K\llbracket t \rrbracket$:
$\sum_{k=0}^\infty \mathrm{P}_{k,q}^{(\alpha)}(x; u) \frac{(y t)^k}{[k]_q!} (D_q^k F)(t)$. -/
noncomputable def psDeformedBivariateQAppellOp (q u : K) (a : ℕ → K) (x y : K)
    (F : PowerSeries K) : PowerSeries K :=
  psFormalSumX fun k ↦
    PowerSeries.C ((deformedQAppellPoly q u a k).eval x * y ^ k / QAnalogue.qFactorial q k) *
      (psQDeriv q)^[k] F

/-- Unfolding formula for `psDeformedBivariateQAppellOp`. -/
theorem psDeformedBivariateQAppellOp_def (q u : K) (a : ℕ → K) (x y : K) (F : PowerSeries K) :
    psDeformedBivariateQAppellOp q u a x y F =
      psFormalSumX fun k ↦
        PowerSeries.C ((deformedQAppellPoly q u a k).eval x * y ^ k / QAnalogue.qFactorial q k) *
          (psQDeriv q)^[k] F := rfl

/-- Rescaled formal-power-series action
$\mathscr{A}_\alpha(x, y; D_{q, z} \mid u)\{F(z t)\} =
\sum_{k=0}^\infty \mathrm{P}_{k,q}^{(\alpha)}(x; u) \frac{(y t)^k}{[k]_q!} (D_q^k F)(z t)$ in
`PowerSeries K`. -/
noncomputable def psDeformedBivariateQAppellOpZ (q u : K) (a : ℕ → K) (x y z : K)
    (F : PowerSeries K) : PowerSeries K :=
  psFormalSumX fun k ↦
    PowerSeries.C ((deformedQAppellPoly q u a k).eval x * y ^ k / QAnalogue.qFactorial q k) *
      PowerSeries.rescale z ((psQDeriv q)^[k] F)

/-- Unfolding formula for `psDeformedBivariateQAppellOpZ`. -/
theorem psDeformedBivariateQAppellOpZ_def (q u : K) (a : ℕ → K) (x y z : K) (F : PowerSeries K) :
    psDeformedBivariateQAppellOpZ q u a x y z F =
      psFormalSumX fun k ↦
        PowerSeries.C ((deformedQAppellPoly q u a k).eval x * y ^ k / QAnalogue.qFactorial q k) *
          PowerSeries.rescale z ((psQDeriv q)^[k] F) := rfl

private lemma rescale_one_ps {S : Type*} [CommRing S] (F : PowerSeries S) :
    PowerSeries.rescale 1 F = F := by
  ext n; simp

private lemma rescale_rescale_ps {S : Type*} [CommRing S] (a b : S) (F : PowerSeries S) :
    PowerSeries.rescale a (PowerSeries.rescale b F) = PowerSeries.rescale (b * a) F := by
  ext n; simp only [PowerSeries.coeff_rescale]; rw [mul_pow]; ring

@[simp, grind =]
theorem psDeformedBivariateQAppellOpZ_one (q u : K) (a : ℕ → K) (x y : K) (F : PowerSeries K) :
    psDeformedBivariateQAppellOpZ q u a x y 1 F = psDeformedBivariateQAppellOp q u a x y F := by
  rw [psDeformedBivariateQAppellOpZ_def, psDeformedBivariateQAppellOp_def]
  simp_rw [rescale_one_ps]

end DeformedQAppellOperators

/-! ### Partial Jackson $q$-derivatives, non-Appell witness, and comparison identities -/

section PartialQDerivatives

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

private lemma qDeriv_qBinom_pow_sub {q : 𝕜} (hq : q ≠ 1) (f : ℕ → 𝕜) (n : ℕ) (x : 𝕜) :
    QCalculus.qDeriv q
        (fun t ↦ ∑ k ∈ Finset.range (n + 1), QAnalogue.qBinom q n k * f k * t ^ (n - k)) x =
      QAnalogue.qInt q n *
        ∑ k ∈ Finset.range (n - 1 + 1), QAnalogue.qBinom q (n - 1) k * f k * x ^ (n - 1 - k) := by
  have heq : (fun t : 𝕜 ↦ ∑ k ∈ Finset.range (n + 1), QAnalogue.qBinom q n k * f k * t ^ (n - k)) =
      fun t ↦ ∑ j ∈ Finset.range (n + 1), (QAnalogue.qBinom q n (n - j) * f (n - j)) * t ^ j := by
    funext t
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp only [Nat.add_sub_cancel]
    rw [show n - (n - j) = j by omega]
  rw [heq, QCalculus.qDeriv_sum_pow hq, ← Finset.sum_range_reflect]
  rcases n with _ | m
  · simp
  · simp only [Nat.add_sub_cancel]
    rw [Finset.sum_range_succ _ (m + 1)]
    simp only [Nat.sub_self, QAnalogue.qInt_zero, zero_mul, mul_zero, add_zero]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have habs := QAnalogue.qBinom_mul_qInt_sub q m k
    rw [show m + 1 - (m + 1 - k) = k by omega, show m + 1 - k - 1 = m - k by omega]
    linear_combination (f k * x ^ (m - k)) * habs

private lemma qDeriv_qBinom_pow_left {q : 𝕜} (hq : q ≠ 1) (f : ℕ → 𝕜) (n : ℕ) (x z : 𝕜) :
    QCalculus.qDeriv q
        (fun t ↦ ∑ k ∈ Finset.range (n + 1), QAnalogue.qBinom q n k * f k * t ^ k * z ^ (n - k))
        x =
      QAnalogue.qInt q n *
        ∑ k ∈ Finset.range n,
          QAnalogue.qBinom q (n - 1) k * f (k + 1) * x ^ k * z ^ (n - 1 - k) := by
  have heq :
      (fun t : 𝕜 ↦ ∑ k ∈ Finset.range (n + 1), QAnalogue.qBinom q n k * f k * t ^ k * z ^ (n - k)) =
        fun t ↦ ∑ j ∈ Finset.range (n + 1), (QAnalogue.qBinom q n j * f j * z ^ (n - j)) * t ^ j :=
    funext fun _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [heq, QCalculus.qDeriv_sum_pow hq]
  rcases n with _ | m
  · simp
  · rw [Finset.sum_range_succ' _ (m + 1)]
    simp only [QAnalogue.qInt_zero, zero_mul, mul_zero, add_zero, Nat.add_sub_cancel]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsucc := QAnalogue.qBinom_succ_mul_qInt q m k
    rw [show m + 1 - (k + 1) = m - k by omega]
    linear_combination (f (k + 1) * x ^ k * z ^ (m - k)) * hsucc

/-- Partial Jackson $q$-derivative of $\mathrm{Q}_{n,q}^{(\alpha)}(x, y; u)$ with respect to $x$:
$D_{q, x} \mathrm{Q}_{n,q}^{(\alpha)}(x, y; u) = [n]_q \mathrm{Q}_{n-1,q}^{(\alpha)}(x, y; u)$
for $q \ne 1$. -/
theorem qDeriv_homogQuasiQAppell_left {q : 𝕜} (hq : q ≠ 1) (u : 𝕜) (a : ℕ → 𝕜) (n : ℕ)
    (x y : 𝕜) :
    QCalculus.qDeriv q (fun t ↦ homogQuasiQAppell q u a n t y) x =
      QAnalogue.qInt q n * homogQuasiQAppell q u a (n - 1) x y := by
  simp_rw [homogQuasiQAppell_def, mul_assoc (QAnalogue.qBinom q _ _)]
  simpa only [← mul_assoc] using
    qDeriv_qBinom_pow_sub hq (fun k ↦ u ^ (k.choose 2) * (a k * y ^ k)) n x

/-- Partial Jackson $q$-derivative of $\mathrm{Q}_{n,q}^{(\alpha)}(x, y; u)$ with respect to $y$:
$D_{q, y} \mathrm{Q}_{n,q}^{(\alpha)}(x, y; u) =
[n]_q \sum_{k=0}^{n-1} \binom{n-1}{k}_q u^{\binom{k}{2}} a_{k+1} (u y)^k x^{n-1-k}$ for
$q \ne 1$. -/
theorem qDeriv_homogQuasiQAppell_right {q : 𝕜} (hq : q ≠ 1) (u : 𝕜) (a : ℕ → 𝕜) (n : ℕ)
    (x y : 𝕜) :
    QCalculus.qDeriv q (fun t ↦ homogQuasiQAppell q u a n x t) y =
      QAnalogue.qInt q n *
        ∑ k ∈ Finset.range n,
          QAnalogue.qBinom q (n - 1) k * u ^ (k.choose 2) * a (k + 1) * (u * y) ^ k *
            x ^ (n - 1 - k) := by
  have hf : (fun t ↦ homogQuasiQAppell q u a n x t) = fun t ↦
      ∑ k ∈ Finset.range (n + 1),
        QAnalogue.qBinom q n k * (u ^ (k.choose 2) * a k) * t ^ k * x ^ (n - k) :=
    funext fun _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hf, qDeriv_qBinom_pow_left hq]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hch : (k + 1).choose 2 = k.choose 2 + k := by
    rw [Nat.choose_succ_succ' k 1, Nat.choose_one_right, add_comm]
  rw [hch, pow_add u (k.choose 2) k, mul_pow u y k]
  ring

/-- Partial Jackson $q$-derivative of $\mathrm{Q}_{n,q}^{(\alpha)}(x, y, z; u)$ with respect to
$x$: $D_{q, x} \mathrm{Q}_{n,q}^{(\alpha)}(x, y, z; u) =
[n]_q y \mathrm{Q}_{n-1,q}^{(\alpha)}(u x, y, z; u)$ for $q \ne 1$. -/
theorem qDeriv_trivariateQuasiQAppell_x {q : 𝕜} (hq : q ≠ 1) (u : 𝕜) (a : ℕ → 𝕜) (n : ℕ)
    (x y z : 𝕜) :
    QCalculus.qDeriv q (fun t ↦ trivariateQuasiQAppell q u a n t y z) x =
      QAnalogue.qInt q n * y * trivariateQuasiQAppell q u a (n - 1) (u * x) y z := by
  let P : Polynomial 𝕜 :=
    ∑ k ∈ Finset.range (n + 1),
      (QAnalogue.qBinom q n k * y ^ k * z ^ (n - k)) • deformedQAppellPoly q u a k
  have hP : (fun t : 𝕜 ↦ trivariateQuasiQAppell q u a n t y z) = fun t ↦ P.eval t := by
    funext t; dsimp only [P]
    rw [trivariateQuasiQAppell_def, ← Polynomial.coe_evalRingHom, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_smul, smul_eq_mul]; ring
  rw [hP, ← eval_polyQDeriv_eq_qDeriv hq]
  dsimp only [P]
  rw [map_sum, ← Polynomial.coe_evalRingHom, map_sum]
  rcases n with _ | m
  · simp [map_smul, polyQDeriv_deformedQAppellPoly]
  · rw [Finset.sum_range_succ' _ (m + 1)]
    simp only [QAnalogue.qBinom_zero_right, pow_zero, one_mul, Nat.sub_zero, map_smul,
      polyQDeriv_deformedQAppellPoly, QAnalogue.qInt_zero, zero_smul, smul_zero, map_zero,
      add_zero, Nat.add_sub_cancel, Polynomial.coe_evalRingHom, Polynomial.eval_smul,
      Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      smul_eq_mul]
    rw [trivariateQuasiQAppell_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsucc := QAnalogue.qBinom_succ_mul_qInt q m k
    rw [pow_succ y k, show m + 1 - (k + 1) = m - k by omega]
    linear_combination
      (y * (deformedQAppellPoly q u a k).eval (u * x) * y ^ k * z ^ (m - k)) * hsucc

/-- Partial Jackson $q$-derivative of $\mathrm{Q}_{n,q}^{(\alpha)}(x, y, z; u)$ with respect to
$y$: $D_{q, y} \mathrm{Q}_{n,q}^{(\alpha)}(x, y, z; u) =
[n]_q \sum_{k=0}^{n-1} \binom{n-1}{k}_q \mathrm{P}_{k+1,q}^{(\alpha)}(x; u) y^k z^{n-1-k}$ for
$q \ne 1$. -/
theorem qDeriv_trivariateQuasiQAppell_y {q : 𝕜} (hq : q ≠ 1) (u : 𝕜) (a : ℕ → 𝕜) (n : ℕ)
    (x y z : 𝕜) :
    QCalculus.qDeriv q (fun t ↦ trivariateQuasiQAppell q u a n x t z) y =
      QAnalogue.qInt q n *
        ∑ k ∈ Finset.range n,
          QAnalogue.qBinom q (n - 1) k * (deformedQAppellPoly q u a (k + 1)).eval x * y ^ k *
            z ^ (n - 1 - k) :=
  qDeriv_qBinom_pow_left hq (fun k ↦ (deformedQAppellPoly q u a k).eval x) n y z

/-- Partial Jackson $q$-derivative of $\mathrm{Q}_{n,q}^{(\alpha)}(x, y, z; u)$ with respect to
$z$: $D_{q, z} \mathrm{Q}_{n,q}^{(\alpha)}(x, y, z; u) =
[n]_q \mathrm{Q}_{n-1,q}^{(\alpha)}(x, y, z; u)$ for $q \ne 1$. -/
theorem qDeriv_trivariateQuasiQAppell_z {q : 𝕜} (hq : q ≠ 1) (u : 𝕜) (a : ℕ → 𝕜) (n : ℕ)
    (x y z : 𝕜) :
    QCalculus.qDeriv q (fun t ↦ trivariateQuasiQAppell q u a n x y t) z =
      QAnalogue.qInt q n * trivariateQuasiQAppell q u a (n - 1) x y z := by
  simp_rw [trivariateQuasiQAppell_def, mul_assoc (QAnalogue.qBinom q _ _)]
  simpa only [← mul_assoc] using
    qDeriv_qBinom_pow_sub hq (fun k ↦ (deformedQAppellPoly q u a k).eval x * y ^ k) n z

/-- Non-Appell witness in $x$: whenever $q \ne 1$, $[2]_q \ne 0$, $u \ne 1$, $a_0 \ne 0$, and
$x \ne 0$, $\mathrm{Q}_{2,q}^{(\alpha)}(x, y; u)$ does not satisfy the $u$-deformed $q$-Appell
rule $D_{q, x} Q_2(x) = [2]_q Q_1(u x)$. -/
theorem qDeriv_homogQuasiQAppell_left_ne_deformed {q : 𝕜} (hq : q ≠ 1)
    (hq2 : QAnalogue.qInt q 2 ≠ 0) {u : 𝕜} (hu : u ≠ 1) {a : ℕ → 𝕜} (ha0 : a 0 ≠ 0) {x : 𝕜}
    (hx : x ≠ 0) (y : 𝕜) :
    QCalculus.qDeriv q (fun t ↦ homogQuasiQAppell q u a 2 t y) x ≠
      QAnalogue.qInt q 2 * homogQuasiQAppell q u a 1 (u * x) y := by
  rw [qDeriv_homogQuasiQAppell_left hq]
  intro heq
  have h1 := mul_left_cancel₀ hq2 heq
  change homogQuasiQAppell q u a 1 x y = homogQuasiQAppell q u a 1 (u * x) y at h1
  rw [homogQuasiQAppell_def, homogQuasiQAppell_def, Finset.sum_range_succ, Finset.sum_range_one,
    Finset.sum_range_succ, Finset.sum_range_one] at h1
  simp only [QAnalogue.qBinom_zero_right, QAnalogue.qBinom_self,
    show Nat.choose 0 2 = 0 by rfl, show Nat.choose 1 2 = 0 by rfl,
    pow_zero, pow_one, one_mul, mul_one, Nat.sub_zero, Nat.sub_self] at h1
  have hdiff : a 0 * (1 - u) * x = 0 := by linear_combination h1
  rcases mul_eq_zero.mp hdiff with h0 | hx0
  · rcases mul_eq_zero.mp h0 with ha | hu0
    · exact ha0 ha
    · exact hu (sub_eq_zero.mp hu0).symm
  · exact hx hx0

/-- Concrete witness over $\mathbb{C}$ showing that `homogQuasiQAppell` does not satisfy the
$u$-deformed $q$-Appell $q$-derivative rule $D_{q, x} Q_n(x) = [n]_q Q_{n-1}(u x)$ for $u \ne 1$. -/
theorem exists_homogQuasiQAppell_not_deformedQAppell :
    ∃ (q u : ℂ) (a : ℕ → ℂ) (n : ℕ) (x y : ℂ),
      q ≠ 1 ∧ u ≠ 1 ∧
        QCalculus.qDeriv q (fun t ↦ homogQuasiQAppell q u a n t y) x ≠
          QAnalogue.qInt q n * homogQuasiQAppell q u a (n - 1) (u * x) y := by
  refine ⟨1 / 2, 2, fun _ ↦ 1, 2, 1, 1, by norm_num, by norm_num, ?_⟩
  apply qDeriv_homogQuasiQAppell_left_ne_deformed (by norm_num) _ (by norm_num) (by norm_num)
    (by norm_num)
  rw [QAnalogue.qInt_succ, QAnalogue.qInt_succ, QAnalogue.qInt_zero]
  norm_num

/-- Non-Appell witness in $z$: whenever $q \ne 1$, $[2]_q \ne 0$, $u \ne 1$, $a_0 \ne 0$, and
$z \ne 0$, $\mathrm{Q}_{2,q}^{(\alpha)}(x, y, z; u)$ does not satisfy the $u$-deformed $q$-Appell
rule $D_{q, z} Q_2(x, y, z) = [2]_q Q_1(x, y, u z)$. -/
theorem qDeriv_trivariateQuasiQAppell_z_ne_deformed {q : 𝕜} (hq : q ≠ 1)
    (hq2 : QAnalogue.qInt q 2 ≠ 0) {u : 𝕜} (hu : u ≠ 1) {a : ℕ → 𝕜} (ha0 : a 0 ≠ 0) (x y : 𝕜)
    {z : 𝕜} (hz : z ≠ 0) :
    QCalculus.qDeriv q (fun t ↦ trivariateQuasiQAppell q u a 2 x y t) z ≠
      QAnalogue.qInt q 2 * trivariateQuasiQAppell q u a 1 x y (u * z) := by
  rw [qDeriv_trivariateQuasiQAppell_z hq]
  intro heq
  have h1 := mul_left_cancel₀ hq2 heq
  change trivariateQuasiQAppell q u a 1 x y z = trivariateQuasiQAppell q u a 1 x y (u * z) at h1
  rw [trivariateQuasiQAppell_def, trivariateQuasiQAppell_def, Finset.sum_range_succ,
    Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_one] at h1
  have hp0 : (deformedQAppellPoly q u a 0).eval x = a 0 := by
    rw [eval_deformedQAppellPoly, Finset.sum_range_one]
    simp
  simp only [QAnalogue.qBinom_zero_right, QAnalogue.qBinom_self, hp0, pow_zero, pow_one, one_mul,
    mul_one, Nat.sub_zero, Nat.sub_self] at h1
  have hdiff : a 0 * (1 - u) * z = 0 := by linear_combination h1
  rcases mul_eq_zero.mp hdiff with h0 | hz0
  · rcases mul_eq_zero.mp h0 with ha | hu0
    · exact ha0 ha
    · exact hu (sub_eq_zero.mp hu0).symm
  · exact hz hz0

/-- Concrete witness over $\mathbb{C}$ showing that `trivariateQuasiQAppell` does not satisfy the
$u$-deformed $q$-Appell $q$-derivative rule $D_{q, z} Q_n(x, y, z) = [n]_q Q_{n-1}(x, y, u z)$
for $u \ne 1$. -/
theorem exists_trivariateQuasiQAppell_not_deformedQAppell :
    ∃ (q u : ℂ) (a : ℕ → ℂ) (n : ℕ) (x y z : ℂ),
      q ≠ 1 ∧ u ≠ 1 ∧
        QCalculus.qDeriv q (fun t ↦ trivariateQuasiQAppell q u a n x y t) z ≠
          QAnalogue.qInt q n * trivariateQuasiQAppell q u a (n - 1) x y (u * z) := by
  refine ⟨1 / 2, 1 / 3, fun _ ↦ 1, 2, 1, 1, 1, by norm_num, by norm_num, ?_⟩
  apply qDeriv_trivariateQuasiQAppell_z_ne_deformed (by norm_num) _ (by norm_num) (by norm_num)
    1 1 (by norm_num)
  rw [QAnalogue.qInt_succ, QAnalogue.qInt_succ, QAnalogue.qInt_zero]
  norm_num

end PartialQDerivatives

/-! ### Comparison identities, monomial operator action, and $q$-EGF theorems -/

section OperatorAndGeneratingIdentities

variable {K : Type*} [Field K]

/-- Repaired comparison identity between `deformedQAppellPoly` and `homogQuasiQAppell`:
$\mathrm{P}_{n,q}^{(\alpha)}(x; u) = u^{\binom{n}{2}} \mathrm{Q}_{n,q}^{(\alpha)}(x, u^{1-n}; u)$
for $u \ne 0$. -/
theorem deformedQAppellPoly_eq_homogQuasiQAppell (q : K) {u : K} (hu : u ≠ 0) (a : ℕ → K)
    (n : ℕ) (x : K) :
    (deformedQAppellPoly q u a n).eval x =
      u ^ (n.choose 2) * homogQuasiQAppell q u a n x (u ^ (1 - (n : ℤ))) := by
  rw [eval_deformedQAppellPoly, homogQuasiQAppell_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hpow : u ^ ((n - k).choose 2) =
      u ^ (n.choose 2) * u ^ (k.choose 2) * (u ^ (1 - (n : ℤ))) ^ k := by
    rw [← zpow_natCast u ((n - k).choose 2), choose_sub_two hkn, zpow_add₀ hu, zpow_add₀ hu,
      zpow_natCast, zpow_natCast, mul_comm (k : ℤ) (1 - (n : ℤ)), zpow_mul, zpow_natCast]
  rw [hpow]
  ring

/-- Repaired comparison identity between `deformedBivariateQAppell` and
`trivariateQuasiQAppell`:
$\mathrm{P}_{n,q}^{(\alpha)}(x, y; u) = \mathrm{Q}_{n,q}^{(\alpha)}(y, 1, x; u)$ when
$[m]_q! \ne 0$ for all $m$. -/
theorem deformedBivariateQAppell_eq_trivariateQuasiQAppell {q : K}
    (hq : ∀ n : ℕ, QAnalogue.qFactorial q n ≠ 0) (u : K) (a : ℕ → K) (n : ℕ) (x y : K) :
    deformedBivariateQAppell q u a n x y = trivariateQuasiQAppell q u a n y 1 x := by
  rw [deformedBivariateQAppell_eq_sum_deformedQAppell hq, trivariateQuasiQAppell_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [one_pow, mul_one]

/-- Monomial action of `deformedQAppellOp`:
$\mathscr{A}_\alpha(y D_q \mid u)\{X^n\}(x) = \mathrm{Q}_{n,q}^{(\alpha)}(x, y; u)$ when
$[m]_q! \ne 0$ for all $m$. -/
theorem eval_deformedQAppellOp_X_pow {q : K} (hq : ∀ n : ℕ, QAnalogue.qFactorial q n ≠ 0)
    (u : K) (a : ℕ → K) (n : ℕ) (x y : K) :
    (deformedQAppellOp q u a y ((Polynomial.X : Polynomial K) ^ n)).eval x =
      homogQuasiQAppell q u a n x y := by
  rw [deformedQAppellOp_def, Polynomial.natDegree_X_pow, ← Polynomial.coe_evalRingHom, map_sum,
    homogQuasiQAppell_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [iterate_polyQDeriv_X_pow, smul_smul, Polynomial.coe_evalRingHom, Polynomial.eval_smul,
    Polynomial.eval_pow, Polynomial.eval_X, smul_eq_mul]
  field_simp [hq k]

/-- Monomial action of `deformedBivariateQAppellOp`:
$\mathscr{A}_\alpha(x, y; D_q \mid u)\{X^n\}(z) = \mathrm{Q}_{n,q}^{(\alpha)}(x, y, z; u)$ when
$[m]_q! \ne 0$ for all $m$. -/
theorem eval_deformedBivariateQAppellOp_X_pow {q : K}
    (hq : ∀ n : ℕ, QAnalogue.qFactorial q n ≠ 0) (u : K) (a : ℕ → K) (n : ℕ) (x y z : K) :
    (deformedBivariateQAppellOp q u a x y ((Polynomial.X : Polynomial K) ^ n)).eval z =
      trivariateQuasiQAppell q u a n x y z := by
  rw [deformedBivariateQAppellOp_def, Polynomial.natDegree_X_pow, ← Polynomial.coe_evalRingHom,
    map_sum, trivariateQuasiQAppell_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [iterate_polyQDeriv_X_pow, smul_smul, Polynomial.coe_evalRingHom, Polynomial.eval_smul,
    Polynomial.eval_pow, Polynomial.eval_X, smul_eq_mul]
  field_simp [hq k]

/-- Formal-series operator bridge for `trivariateQuasiQAppell` and
`psDeformedBivariateQAppellOpZ`:
$\sum_{n=0}^\infty c_n \mathrm{Q}_{n,q}^{(\alpha)}(x, y, z; u) \frac{t^n}{[n]_q!} =
\mathscr{A}_\alpha(x, y; D_{q, z} \mid u)
\bigl\{\sum_{n=0}^\infty c_n \frac{(z t)^n}{[n]_q!}\bigr\}$. -/
theorem qEGF_trivariateQuasiQAppell_eq_op {q : K} (hq : ∀ n : ℕ, QAnalogue.qFactorial q n ≠ 0)
    (u : K) (a c : ℕ → K) (x y z : K) :
    qEGF q (fun n ↦ c n * trivariateQuasiQAppell q u a n x y z) =
      psDeformedBivariateQAppellOpZ q u a x y z (qEGF q c) := by
  ext n
  rw [coeff_qEGF, trivariateQuasiQAppell_def, Finset.mul_sum, Finset.sum_div,
    psDeformedBivariateQAppellOpZ_def, coeff_psFormalSumX]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [iterate_psQDeriv_qEGF hq, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, coeff_qEGF,
    Nat.sub_add_cancel hkn]
  have hbin := QAnalogue.qBinom_mul_qFactorial_mul_qFactorial q hkn
  field_simp [hq n, hq k, hq (n - k)]
  rw [← hbin]
  ring

/-- Specialization of `qEGF_trivariateQuasiQAppell_eq_op` at $z = 1$ via
`psDeformedBivariateQAppellOp`. -/
theorem qEGF_trivariateQuasiQAppell_one_eq_op {q : K} (hq : ∀ n : ℕ, QAnalogue.qFactorial q n ≠ 0)
    (u : K) (a c : ℕ → K) (x y : K) :
    qEGF q (fun n ↦ c n * trivariateQuasiQAppell q u a n x y 1) =
      psDeformedBivariateQAppellOp q u a x y (qEGF q c) := by
  rw [qEGF_trivariateQuasiQAppell_eq_op hq, psDeformedBivariateQAppellOpZ_one]

private lemma qEGF_pow_choose_two_eq (q u : K) :
    qEGF q (fun n ↦ u ^ (n.choose 2)) = deformedQExpSeries q u := by
  ext n; rw [coeff_qEGF, coeff_deformedQExpSeries]

private lemma rescale_qEGF_eq (q y : K) (f : ℕ → K) :
    PowerSeries.rescale y (qEGF q f) = qEGF q (fun n ↦ f n * y ^ n) := by
  ext n; rw [PowerSeries.coeff_rescale, coeff_qEGF, coeff_qEGF]; ring

/-- Formal $q$-exponential generating function of `trivariateQuasiQAppell`:
$\sum_{n=0}^\infty \mathrm{Q}_{n,q}^{(\alpha)}(x, y, z; u) \frac{t^n}{[n]_q!} =
\mathrm{e}_q(z t) \mathcal{A}_q(y t) \mathrm{e}_q(x y t, u)$ when $[n]_q! \ne 0$ for all $n$. -/
theorem qEGF_trivariateQuasiQAppell {q : K} (hq : ∀ n : ℕ, QAnalogue.qFactorial q n ≠ 0)
    (u : K) (a : ℕ → K) (x y z : K) :
    qEGF q (fun n ↦ trivariateQuasiQAppell q u a n x y z) =
      PowerSeries.rescale z (deformedQExpSeries q 1) * PowerSeries.rescale y (qEGF q a) *
        PowerSeries.rescale (x * y) (deformedQExpSeries q u) := by
  have h1 : (fun n ↦ trivariateQuasiQAppell q u a n x y z) =
      fun n ↦ (1 : K) ^ (n.choose 2) * trivariateQuasiQAppell q u a n x y z := by
    funext n; simp
  rw [h1, qEGF_trivariateQuasiQAppell_eq_op hq, qEGF_pow_choose_two_eq,
    psDeformedBivariateQAppellOpZ_def]
  have hderiv : ∀ k : ℕ,
      (psQDeriv q)^[k] (deformedQExpSeries q 1) = deformedQExpSeries q 1 := fun k ↦ by
    simpa [rescale_one_ps] using iterate_psQDeriv_rescale_deformedQExpSeries hq 1 1 k
  simp_rw [hderiv, mul_comm (PowerSeries.C _) (PowerSeries.rescale z (deformedQExpSeries q 1)),
    ← mul_psFormalSumX, psFormalSumX_C]
  have hmk : (PowerSeries.mk fun k ↦
      (deformedQAppellPoly q u a k).eval x * y ^ k / QAnalogue.qFactorial q k) =
      PowerSeries.rescale y (qEGF q (fun k ↦ (deformedQAppellPoly q u a k).eval x)) := by
    rw [rescale_qEGF_eq]; rfl
  rw [hmk, ← qEGF_deformedQAppellPoly hq u a x, map_mul, rescale_rescale_ps, mul_assoc]

/-- Big $q$-exponential generating function of $q^{\binom{n}{2}} \mathrm{Q}_{n,q}^{(\alpha)}$:
$\sum_{n=0}^\infty q^{\binom{n}{2}} \mathrm{Q}_{n,q}^{(\alpha)}(x, y, z; u) \frac{t^n}{[n]_q!} =
\mathrm{E}_q(z t) \sum_{k=0}^\infty q^{\binom{k}{2}}
\frac{\mathrm{P}_{k,q}^{(\alpha)}(x; u)}{(-(1 - q) z t; q)_k [k]_q!} (t y)^k$ when
$[n]_q! \ne 0$ for all $n$. -/
theorem qEGF_q_pow_trivariateQuasiQAppell {q : K} (hq : ∀ n : ℕ, QAnalogue.qFactorial q n ≠ 0)
    (u : K) (a : ℕ → K) (x y z : K) :
    qEGF q (fun n ↦ q ^ (n.choose 2) * trivariateQuasiQAppell q u a n x y z) =
      PowerSeries.rescale z (deformedQExpSeries q q) *
        psFormalSumX (fun k ↦
          PowerSeries.C
              (q ^ (k.choose 2) * (deformedQAppellPoly q u a k).eval x * y ^ k /
                QAnalogue.qFactorial q k) *
            (psQPochhammer (-((1 - q) * z)) q k)⁻¹) := by
  rw [qEGF_trivariateQuasiQAppell_eq_op hq, qEGF_pow_choose_two_eq,
    psDeformedBivariateQAppellOpZ_def, mul_psFormalSumX]
  congr 1; funext k
  have hderiv : (psQDeriv q)^[k] (deformedQExpSeries q q) =
      PowerSeries.C (q ^ (k.choose 2)) * PowerSeries.rescale (q ^ k) (deformedQExpSeries q q) := by
    simpa [rescale_one_ps] using iterate_psQDeriv_rescale_deformedQExpSeries hq 1 q k
  have hrescC : ∀ c : K, PowerSeries.rescale z (PowerSeries.C c) = PowerSeries.C c := fun c ↦ by
    ext m; rcases m with _ | m <;> simp
  have hbig := rescale_bigQExpSeries_eq_mul_q_pow hq z k
  have hP : PowerSeries.constantCoeff (psQPochhammer (-((1 - q) * z)) q k) ≠ 0 := by simp
  have hinv : PowerSeries.rescale (q ^ k * z) (deformedQExpSeries q q) =
      PowerSeries.rescale z (deformedQExpSeries q q) *
        (psQPochhammer (-((1 - q) * z)) q k)⁻¹ := by
    linear_combination
      (psQPochhammer (-((1 - q) * z)) q k)⁻¹ * hbig.symm -
        PowerSeries.rescale (q ^ k * z) (deformedQExpSeries q q) *
          (PowerSeries.inv_mul_cancel _ hP)
  have hcoeff : PowerSeries.C
      ((deformedQAppellPoly q u a k).eval x * y ^ k / QAnalogue.qFactorial q k) *
      PowerSeries.C (q ^ k.choose 2) =
      PowerSeries.C
        (q ^ k.choose 2 * (deformedQAppellPoly q u a k).eval x * y ^ k /
          QAnalogue.qFactorial q k) := by
    rw [← map_mul]; congr 1; ring
  rw [hderiv, map_mul, hrescC, rescale_rescale_ps, hinv]
  linear_combination
    PowerSeries.rescale z (deformedQExpSeries q q) * (psQPochhammer (-((1 - q) * z)) q k)⁻¹ *
      hcoeff

end OperatorAndGeneratingIdentities

section ComplexOrderGeneratingIdentities

/-- Complex-order formal $q$-EGF of `trivariateQuasiQAppellOrder` over $\mathbb{C}$:
$\sum_{n=0}^\infty \mathrm{Q}_{n,q}^{(\alpha)}(x, y, z; u) \frac{t^n}{[n]_q!} =
\mathrm{e}_q(z t) (\mathcal{A}(y t))^\alpha \mathrm{e}_q(x y t, u)$. -/
theorem qEGF_trivariateQuasiQAppellOrder {q : ℂ} (hq : ∀ n : ℕ, QAnalogue.qFactorial q n ≠ 0)
    (u : ℂ) (A : PowerSeries ℂ) (α : ℂ) (x y z : ℂ) :
    qEGF q (fun n ↦ trivariateQuasiQAppellOrder q u A α n x y z) =
      PowerSeries.rescale z (deformedQExpSeries q 1) * PowerSeries.rescale y (psComplexPow A α) *
        PowerSeries.rescale (x * y) (deformedQExpSeries q u) := by
  simp_rw [trivariateQuasiQAppellOrder_def]
  rw [qEGF_trivariateQuasiQAppell hq, qEGF_seqOfQEGF hq]

/-- Complex-order big $q$-exponential generating function of
$q^{\binom{n}{2}} \mathrm{Q}_{n,q}^{(\alpha)}(x, y, z; u)$ over $\mathbb{C}$. -/
theorem qEGF_q_pow_trivariateQuasiQAppellOrder {q : ℂ}
    (hq : ∀ n : ℕ, QAnalogue.qFactorial q n ≠ 0) (u : ℂ) (A : PowerSeries ℂ) (α : ℂ)
    (x y z : ℂ) :
    qEGF q (fun n ↦ q ^ (n.choose 2) * trivariateQuasiQAppellOrder q u A α n x y z) =
      PowerSeries.rescale z (deformedQExpSeries q q) *
        psFormalSumX (fun k ↦
          PowerSeries.C
              (q ^ (k.choose 2) * (deformedQAppellOrder q u A α k).eval x * y ^ k /
                QAnalogue.qFactorial q k) *
            (psQPochhammer (-((1 - q) * z)) q k)⁻¹) := by
  simp_rw [trivariateQuasiQAppellOrder_def, deformedQAppellOrder_def]
  exact qEGF_q_pow_trivariateQuasiQAppell hq u _ x y z

end ComplexOrderGeneratingIdentities

end Papers.arxiv_2505_22500
