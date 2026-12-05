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

public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Papers.arxiv_2505_22500.Operators

/-!
# Shifted $q$-Generating Series, Mehler's Formula, and the Rogers Formula

This module formalizes the shifted $q$-exponential generating series $\mathcal{A}_{q,k}(t)$,
Mehler's formula (Theorem 16), and the Rogers formula (Theorem 17) in Section 3 of Ronald Orozco
López, *Deformed Bivariate $q$-Appell Polynomials* (`arXiv:2505.22500v1`):

1. **Shifted $q$-EGF Series (`shiftedQEGF`, `shiftedQEGFOrder`)**: formal series
   $\mathcal{A}_{q,k}(t) = \sum_{n=0}^\infty a_{n+k} \frac{t^n}{[n]_q!} = D_q^k \mathcal{A}_q(t)$
   and the unconditional shifted $u$-deformed $q$-Appell generating-function expansion.
2. **Mehler's Formula**: single-sum intermediate expansions and the double formal-series Mehler
   formula for $\sum_{n=0}^\infty \mathrm{Q}_{n,q}^{(\alpha)}(x, y, z; u)
   \mathrm{P}_{n,q}^{(\beta)}(w) \frac{t^n}{[n]_q!}$, plus complex-order specialization over
   $\mathbb{C}$.
3. **Bivariate Formal $q$-EGF Infrastructure and Rogers's Formula**: bivariate generating series
   `mvQEGF2` on `MvPowerSeries (Fin 2) K`, coordinate embeddings `mvInLeft` and `mvInRight`,
   total-degree locally-finite sums `mvFormalSumDeg` with finite-truncation agreement, and the
   Rogers formula (plus complex-order specialization over $\mathbb{C}$).

## Main declarations

* `Papers.«arxiv-2505.22500».shiftedQEGF`, `Papers.«arxiv-2505.22500».shiftedQEGFOrder`,
  `Papers.«arxiv-2505.22500».iterate_psQDeriv_qEGF_eq_shiftedQEGF`,
  `Papers.«arxiv-2505.22500».qEGF_shifted_deformedQAppellPoly_mul_pow`.
* `Papers.«arxiv-2505.22500».mehler_intermediate_shifted`,
  `Papers.«arxiv-2505.22500».mehler_single_sum`, `Papers.«arxiv-2505.22500».mehler_formula`,
  `Papers.«arxiv-2505.22500».mehler_formula_order`.
* `Papers.«arxiv-2505.22500».mvQEGF2`, `Papers.«arxiv-2505.22500».mvInLeft`,
  `Papers.«arxiv-2505.22500».mvInRight`, `Papers.«arxiv-2505.22500».mvFormalSumDeg`,
  `Papers.«arxiv-2505.22500».coeff_mvFormalSumDeg_eq_sum_range`,
  `Papers.«arxiv-2505.22500».mul_mvFormalSumDeg`, `Papers.«arxiv-2505.22500».rogers_formula`,
  `Papers.«arxiv-2505.22500».rogers_formula_order`.

## Source correspondence

* `main.tex` (`arXiv:2505.22500v1`, Section 3, lines 580--636):
  - Shifted $q$-EGF (line 587) and shifted $u$-deformed $q$-Appell generating series
    (lines 604--605): `shiftedQEGF`, `shiftedQEGFOrder`,
    `qEGF_shifted_deformedQAppellPoly_mul_pow`.
  - Theorem 16 (Mehler's formula, lines 580--615): `mehler_intermediate_shifted`,
    `mehler_single_sum`, `mehler_formula`, `mehler_formula_order`.
  - Theorem 17 (Rogers formula, lines 619--636): `mvQEGF2`, `mvInLeft`, `mvInRight`,
    `mvFormalSumDeg`, `rogers_formula`, `rogers_formula_order`.
-/

@[expose] public section

namespace Papers.arxiv_2505_22500

open Finset

/-! ### Shifted $q$-EGF series and shifted $u$-deformed $q$-Appell generating series -/

section ShiftedQEGF

variable {K : Type*} [Field K]

/-- The shifted formal $q$-exponential generating series
$\mathcal{A}_{q,k}(t) = \sum_{n=0}^\infty a_{n+k} \frac{t^n}{[n]_q!}
\in K\llbracket t \rrbracket$. -/
noncomputable def shiftedQEGF (q : K) (a : ℕ → K) (k : ℕ) : PowerSeries K :=
  qEGF q (fun n ↦ a (n + k))

/-- Unfolding formula for `shiftedQEGF`. -/
theorem shiftedQEGF_def (q : K) (a : ℕ → K) (k : ℕ) :
    shiftedQEGF q a k = qEGF q (fun n ↦ a (n + k)) := rfl

@[simp, grind =]
theorem coeff_shiftedQEGF (q : K) (a : ℕ → K) (k n : ℕ) :
    PowerSeries.coeff n (shiftedQEGF q a k) = a (n + k) / QAnalogue.qFactorial q n :=
  coeff_qEGF q _ n

@[simp, grind =]
theorem shiftedQEGF_zero (q : K) (a : ℕ → K) : shiftedQEGF q a 0 = qEGF q a := by
  simp [shiftedQEGF]

/-- Iterated formal Jackson $q$-derivative of `qEGF q a` equals `shiftedQEGF q a k` when
$[n]_q! \ne 0$ for all $n$. -/
theorem iterate_psQDeriv_qEGF_eq_shiftedQEGF {q : K}
    (hq : ∀ n : ℕ, QAnalogue.qFactorial q n ≠ 0) (a : ℕ → K) (k : ℕ) :
    (psQDeriv q)^[k] (qEGF q a) = shiftedQEGF q a k :=
  iterate_psQDeriv_qEGF hq a k

private lemma rescale_C_ps {S : Type*} [CommRing S] (v c : S) :
    PowerSeries.rescale v (PowerSeries.C c) = PowerSeries.C c := by
  ext m; rcases m with _ | m <;> simp

private lemma rescale_rescale_ps {S : Type*} [CommRing S] (a b : S) (F : PowerSeries S) :
    PowerSeries.rescale a (PowerSeries.rescale b F) = PowerSeries.rescale (b * a) F := by
  ext n; simp only [PowerSeries.coeff_rescale]; rw [mul_pow]; ring

private lemma rescale_qEGF_eq (q v : K) (f : ℕ → K) :
    PowerSeries.rescale v (qEGF q f) = qEGF q (fun n ↦ f n * v ^ n) := by
  ext n; rw [PowerSeries.coeff_rescale, coeff_qEGF, coeff_qEGF]; ring

/-- Unconditional formal generating function of the shifted $u$-deformed $q$-Appell polynomials:
$\sum_{n=0}^\infty \mathrm{P}_{n+k,q}^{(\alpha)}(x; u) \frac{(v t)^n}{[n]_q!} =
\sum_{i=0}^k \binom{k}{i}_q u^{\binom{k-i}{2}} x^{k-i} \mathcal{A}_{q,i}(v t)
\mathrm{e}_q(q^i u^{k-i} v x t, u)$ for all $x, v, u \in K$ when $[n]_q! \ne 0$ for all $n$. -/
theorem qEGF_shifted_deformedQAppellPoly_mul_pow {q : K}
    (hq : ∀ n : ℕ, QAnalogue.qFactorial q n ≠ 0) (u : K) (a : ℕ → K) (k : ℕ) (x v : K) :
    qEGF q (fun n ↦ (deformedQAppellPoly q u a (n + k)).eval x * v ^ n) =
      ∑ i ∈ Finset.range (k + 1),
        PowerSeries.C (QAnalogue.qBinom q k i * u ^ ((k - i).choose 2) * x ^ (k - i)) *
          PowerSeries.rescale v (shiftedQEGF q a i) *
          PowerSeries.rescale (q ^ i * u ^ (k - i) * v * x) (deformedQExpSeries q u) := by
  rw [← rescale_qEGF_eq,
    ← iterate_psQDeriv_qEGF hq (fun m ↦ (deformedQAppellPoly q u a m).eval x) k,
    ← qEGF_deformedQAppellPoly hq u a x, iterate_psQDeriv_mul, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [iterate_psQDeriv_qEGF_eq_shiftedQEGF hq,
    iterate_psQDeriv_rescale_deformedQExpSeries hq x u (k - i)]
  simp only [map_mul, rescale_C_ps, rescale_rescale_ps]
  have harg : u ^ (k - i) * x * q ^ i * v = q ^ i * u ^ (k - i) * v * x := by ring
  rw [harg]
  ring

end ShiftedQEGF

section ShiftedQEGFOrder

/-- Complex-order shifted formal $q$-exponential generating series $\mathcal{A}_{q,k}^\alpha(t)$
over $\mathbb{C}$ associated with $\mathcal{A} \in \mathbb{C}\llbracket t \rrbracket$. -/
noncomputable def shiftedQEGFOrder (q : ℂ) (A : PowerSeries ℂ) (α : ℂ) (k : ℕ) :
    PowerSeries ℂ :=
  shiftedQEGF q (seqOfQEGF q (psComplexPow A α)) k

/-- Unfolding formula for `shiftedQEGFOrder`. -/
theorem shiftedQEGFOrder_def (q : ℂ) (A : PowerSeries ℂ) (α : ℂ) (k : ℕ) :
    shiftedQEGFOrder q A α k = shiftedQEGF q (seqOfQEGF q (psComplexPow A α)) k := rfl

/-- Iterated formal Jackson $q$-derivative of `psComplexPow A α` equals `shiftedQEGFOrder q A α k`
when $[n]_q! \ne 0$ for all $n$. -/
theorem iterate_psQDeriv_psComplexPow_eq_shiftedQEGFOrder {q : ℂ}
    (hq : ∀ n : ℕ, QAnalogue.qFactorial q n ≠ 0) (A : PowerSeries ℂ) (α : ℂ) (k : ℕ) :
    (psQDeriv q)^[k] (psComplexPow A α) = shiftedQEGFOrder q A α k := by
  rw [shiftedQEGFOrder_def, ← iterate_psQDeriv_qEGF_eq_shiftedQEGF hq, qEGF_seqOfQEGF hq]

end ShiftedQEGFOrder

/-! ### Mehler's formula for trivariate quasi-$q$-Appell polynomials -/

section MehlerFormula

variable {K : Type*} [Field K]

/-- First single-sum intermediate form of Mehler's formula in terms of the shifted generating
series of $\mathrm{P}_{m+k,q}^{(\alpha)}(x; u)$. -/
theorem mehler_intermediate_shifted {q : K} (hq : ∀ n : ℕ, QAnalogue.qFactorial q n ≠ 0)
    (u : K) (a b : ℕ → K) (x y z w : K) :
    qEGF q (fun n ↦ trivariateQuasiQAppell q u a n x y z * (qAppellPoly q b n).eval w) =
      PowerSeries.rescale (w * z) (deformedQExpSeries q 1) *
        psFormalSumX (fun k ↦
          PowerSeries.C (y ^ k / QAnalogue.qFactorial q k) *
            PowerSeries.rescale z (shiftedQEGF q b k) *
            psQPochhammer ((1 - q) * w * z) q k *
            qEGF q (fun m ↦ (deformedQAppellPoly q u a (m + k)).eval x * (y * w) ^ m)) := by
  have hcomm : (fun n ↦ trivariateQuasiQAppell q u a n x y z * (qAppellPoly q b n).eval w) =
      fun n ↦ (qAppellPoly q b n).eval w * trivariateQuasiQAppell q u a n x y z :=
    funext fun _ ↦ mul_comm _ _
  have hqb : qEGF q (fun n ↦ (qAppellPoly q b n).eval w) =
      qEGF q b * PowerSeries.rescale w (deformedQExpSeries q 1) := by
    simp_rw [qAppellPoly_def]; exact (qEGF_deformedQAppellPoly hq 1 b w).symm
  rw [hcomm, qEGF_trivariateQuasiQAppell_eq_op hq, hqb, psDeformedBivariateQAppellOpZ_def]
  let A' : ℕ → PowerSeries K := fun k ↦
    PowerSeries.C (y ^ k / QAnalogue.qFactorial q k) *
      PowerSeries.rescale z (shiftedQEGF q b k) * psQPochhammer ((1 - q) * w * z) q k
  let B' : ℕ → ℕ → PowerSeries K := fun k m ↦
    PowerSeries.C
      ((deformedQAppellPoly q u a (m + k)).eval x * (y * w) ^ m / QAnalogue.qFactorial q m)
  have hstep :
      (fun n ↦
        PowerSeries.C ((deformedQAppellPoly q u a n).eval x * y ^ n / QAnalogue.qFactorial q n) *
          PowerSeries.rescale z
            ((psQDeriv q)^[n] (qEGF q b * PowerSeries.rescale w (deformedQExpSeries q 1)))) =
      fun n ↦ PowerSeries.rescale (w * z) (deformedQExpSeries q 1) *
        ∑ k ∈ Finset.range (n + 1), A' k * B' k (n - k) := by
    funext n
    rw [iterate_psQDeriv_mul, map_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [iterate_psQDeriv_qEGF_eq_shiftedQEGF hq,
      iterate_psQDeriv_rescale_deformedQExpSeries hq w 1 (n - k)]
    simp only [one_pow, one_mul, map_mul, rescale_C_ps, rescale_rescale_ps]
    have hshift : PowerSeries.rescale (w * q ^ k * z) (deformedQExpSeries q 1) =
        psQPochhammer ((1 - q) * w * z) q k *
          PowerSeries.rescale (w * z) (deformedQExpSeries q 1) := by
      rw [show w * q ^ k * z = q ^ k * (w * z) by ring, rescale_q_pow_littleQExpSeries hq,
        mul_assoc (1 - q) w z]
    rw [hshift]
    dsimp only [A', B']
    have hsub : n - k + k = n := Nat.sub_add_cancel hkn
    have hbin := QAnalogue.qBinom_mul_qFactorial_mul_qFactorial q hkn
    have hsc :
        ((deformedQAppellPoly q u a n).eval x * y ^ n / QAnalogue.qFactorial q n) *
          QAnalogue.qBinom q n k * w ^ (n - k) =
        (y ^ k / QAnalogue.qFactorial q k) *
          ((deformedQAppellPoly q u a (n - k + k)).eval x * (y * w) ^ (n - k) /
            QAnalogue.qFactorial q (n - k)) := by
      rw [hsub, mul_pow y w (n - k)]
      have hy : y ^ k * y ^ (n - k) = y ^ n := by rw [← pow_add, add_comm, hsub]
      field_simp [hq n, hq k, hq (n - k)]
      linear_combination
        ((deformedQAppellPoly q u a n).eval x * y ^ n * w ^ (n - k)) * hbin -
          (QAnalogue.qFactorial q n * (deformedQAppellPoly q u a n).eval x * w ^ (n - k)) * hy
    have hC :
        PowerSeries.C ((deformedQAppellPoly q u a n).eval x * y ^ n / QAnalogue.qFactorial q n) *
          PowerSeries.C (QAnalogue.qBinom q n k) * PowerSeries.C (w ^ (n - k)) =
        PowerSeries.C (y ^ k / QAnalogue.qFactorial q k) *
          PowerSeries.C
            ((deformedQAppellPoly q u a (n - k + k)).eval x * (y * w) ^ (n - k) /
              QAnalogue.qFactorial q (n - k)) := by
      rw [← map_mul, ← map_mul, ← map_mul, hsc]
    linear_combination
      PowerSeries.rescale z (shiftedQEGF q b k) * psQPochhammer ((1 - q) * w * z) q k *
        PowerSeries.rescale (w * z) (deformedQExpSeries q 1) * hC
  rw [hstep, ← mul_psFormalSumX, psFormalSumX_sum_range]
  congr 2; funext k; dsimp only [A', B']; rw [psFormalSumX_C]; rfl

/-- Single-sum expansion of Mehler's formula prior to triangular double-sum reindexing. -/
theorem mehler_single_sum {q : K} (hq : ∀ n : ℕ, QAnalogue.qFactorial q n ≠ 0)
    (u : K) (a b : ℕ → K) (x y z w : K) :
    qEGF q (fun n ↦ trivariateQuasiQAppell q u a n x y z * (qAppellPoly q b n).eval w) =
      PowerSeries.rescale (w * z) (deformedQExpSeries q 1) *
        psFormalSumX (fun k ↦
          PowerSeries.C (y ^ k / QAnalogue.qFactorial q k) *
            PowerSeries.rescale z (shiftedQEGF q b k) *
            psQPochhammer ((1 - q) * w * z) q k *
            ∑ i ∈ Finset.range (k + 1),
              PowerSeries.C (QAnalogue.qBinom q k i * u ^ ((k - i).choose 2) * x ^ (k - i)) *
                PowerSeries.rescale (y * w) (shiftedQEGF q a i) *
                PowerSeries.rescale (q ^ i * u ^ (k - i) * (y * w) * x)
                  (deformedQExpSeries q u)) := by
  rw [mehler_intermediate_shifted hq]
  simp_rw [qEGF_shifted_deformedQAppellPoly_mul_pow hq]

/-- Mehler's formula for trivariate $u$-deformed quasi-$q$-Appell polynomials:
for all $x, y, z, w, u \in K$ when $[n]_q! \ne 0$ for all $n$,
$\sum_{n=0}^\infty \mathrm{Q}_{n,q}^{(\alpha)}(x, y, z; u) \mathrm{P}_{n,q}^{(\beta)}(w)
\frac{t^n}{[n]_q!} =
\mathrm{e}_q(w z t) \sum_{i=0}^\infty \frac{\mathcal{A}_{q,i}(y w t) (y t)^i}{[i]_q!}
\sum_{k=0}^\infty u^{\binom{k}{2}}
\frac{\mathcal{B}_{q, k+i}(z t) ((1 - q) w z t; q)_{k+i} (x y t)^k}{[k]_q!}
\mathrm{e}_q(q^i u^k y w x t, u)$. -/
theorem mehler_formula {q : K} (hq : ∀ n : ℕ, QAnalogue.qFactorial q n ≠ 0)
    (u : K) (a b : ℕ → K) (x y z w : K) :
    qEGF q (fun n ↦ trivariateQuasiQAppell q u a n x y z * (qAppellPoly q b n).eval w) =
      PowerSeries.rescale (w * z) (deformedQExpSeries q 1) *
        psFormalSumX (fun i ↦
          PowerSeries.C (y ^ i / QAnalogue.qFactorial q i) *
            PowerSeries.rescale (y * w) (shiftedQEGF q a i) *
            psFormalSumX (fun k ↦
              PowerSeries.C (u ^ (k.choose 2) * (x * y) ^ k / QAnalogue.qFactorial q k) *
                PowerSeries.rescale z (shiftedQEGF q b (k + i)) *
                psQPochhammer ((1 - q) * w * z) q (k + i) *
                PowerSeries.rescale (q ^ i * u ^ k * y * w * x) (deformedQExpSeries q u))) := by
  rw [mehler_single_sum hq]
  let A : ℕ → PowerSeries K := fun i ↦
    PowerSeries.C (y ^ i / QAnalogue.qFactorial q i) *
      PowerSeries.rescale (y * w) (shiftedQEGF q a i)
  let B : ℕ → ℕ → PowerSeries K := fun i k ↦
    PowerSeries.C (u ^ (k.choose 2) * (x * y) ^ k / QAnalogue.qFactorial q k) *
      PowerSeries.rescale z (shiftedQEGF q b (k + i)) *
      psQPochhammer ((1 - q) * w * z) q (k + i) *
      PowerSeries.rescale (q ^ i * u ^ k * y * w * x) (deformedQExpSeries q u)
  have hreidx :
      (fun m ↦
        PowerSeries.C (y ^ m / QAnalogue.qFactorial q m) *
          PowerSeries.rescale z (shiftedQEGF q b m) *
          psQPochhammer ((1 - q) * w * z) q m *
          ∑ i ∈ Finset.range (m + 1),
            PowerSeries.C (QAnalogue.qBinom q m i * u ^ ((m - i).choose 2) * x ^ (m - i)) *
              PowerSeries.rescale (y * w) (shiftedQEGF q a i) *
              PowerSeries.rescale (q ^ i * u ^ (m - i) * (y * w) * x)
                (deformedQExpSeries q u)) =
      fun m ↦ ∑ i ∈ Finset.range (m + 1), A i * B i (m - i) := by
    funext m
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hsub : m - i + i = m := Nat.sub_add_cancel him
    have hbin := QAnalogue.qBinom_mul_qFactorial_mul_qFactorial q him
    dsimp only [A, B]
    rw [hsub, show q ^ i * u ^ (m - i) * (y * w) * x = q ^ i * u ^ (m - i) * y * w * x by ring]
    have hsc :
        (y ^ m / QAnalogue.qFactorial q m) *
          (QAnalogue.qBinom q m i * u ^ ((m - i).choose 2) * x ^ (m - i)) =
        (y ^ i / QAnalogue.qFactorial q i) *
          (u ^ ((m - i).choose 2) * (x * y) ^ (m - i) / QAnalogue.qFactorial q (m - i)) := by
      rw [mul_pow x y (m - i)]
      have hy : y ^ i * y ^ (m - i) = y ^ m := by rw [← pow_add, add_comm, hsub]
      field_simp [hq m, hq i, hq (m - i)]
      linear_combination
        (u ^ (m - i).choose 2 * x ^ (m - i) * y ^ m) * hbin -
          (QAnalogue.qFactorial q m * u ^ (m - i).choose 2 * x ^ (m - i)) * hy
    have hC :
        PowerSeries.C (y ^ m / QAnalogue.qFactorial q m) *
          PowerSeries.C (QAnalogue.qBinom q m i * u ^ ((m - i).choose 2) * x ^ (m - i)) =
        PowerSeries.C (y ^ i / QAnalogue.qFactorial q i) *
          PowerSeries.C
            (u ^ ((m - i).choose 2) * (x * y) ^ (m - i) / QAnalogue.qFactorial q (m - i)) := by
      rw [← map_mul, ← map_mul, hsc]
    linear_combination
      PowerSeries.rescale z (shiftedQEGF q b m) * psQPochhammer ((1 - q) * w * z) q m *
        PowerSeries.rescale (y * w) (shiftedQEGF q a i) *
        PowerSeries.rescale (q ^ i * u ^ (m - i) * y * w * x) (deformedQExpSeries q u) * hC
  rw [hreidx, psFormalSumX_sum_range]

end MehlerFormula

section MehlerFormulaOrder

/-- Complex-order Mehler formula over $\mathbb{C}$ for `trivariateQuasiQAppellOrder` and
`qAppellOrder`. -/
theorem mehler_formula_order {q : ℂ} (hq : ∀ n : ℕ, QAnalogue.qFactorial q n ≠ 0)
    (u : ℂ) (A B : PowerSeries ℂ) (α β : ℂ) (x y z w : ℂ) :
    qEGF q (fun n ↦
        trivariateQuasiQAppellOrder q u A α n x y z * (qAppellOrder q B β n).eval w) =
      PowerSeries.rescale (w * z) (deformedQExpSeries q 1) *
        psFormalSumX (fun i ↦
          PowerSeries.C (y ^ i / QAnalogue.qFactorial q i) *
            PowerSeries.rescale (y * w) (shiftedQEGFOrder q A α i) *
            psFormalSumX (fun k ↦
              PowerSeries.C (u ^ (k.choose 2) * (x * y) ^ k / QAnalogue.qFactorial q k) *
                PowerSeries.rescale z (shiftedQEGFOrder q B β (k + i)) *
                psQPochhammer ((1 - q) * w * z) q (k + i) *
                PowerSeries.rescale (q ^ i * u ^ k * y * w * x) (deformedQExpSeries q u))) := by
  simp_rw [trivariateQuasiQAppellOrder_def, qAppellOrder_def, deformedQAppellOrder_def,
    ← qAppellPoly_def, shiftedQEGFOrder_def]
  exact mehler_formula hq u _ _ x y z w

end MehlerFormulaOrder

/-! ### Bivariate formal $q$-EGF infrastructure and Rogers's formula -/

section BivariatePowerSeries

variable {R : Type*} [CommRing R]

private lemma fin2_ext {d e : Fin 2 →₀ ℕ} (h0 : d 0 = e 0) (h1 : d 1 = e 1) : d = e := by
  ext ⟨i, hi⟩
  match i, hi with
  | 0, _ => exact h0
  | 1, _ => exact h1

/-- Embedding $R\llbracket X \rrbracket \to R\llbracket t, s \rrbracket$ into the first
indeterminate `t = MvPowerSeries.X 0`. -/
noncomputable def mvInLeft : PowerSeries R →+* MvPowerSeries (Fin 2) R :=
  (PowerSeries.substAlgHom (PowerSeries.HasSubst.X (0 : Fin 2) (S := R))).toRingHom

/-- Unfolding formula for `mvInLeft`. -/
theorem mvInLeft_def :
    (mvInLeft : PowerSeries R →+* MvPowerSeries (Fin 2) R) =
      (PowerSeries.substAlgHom (PowerSeries.HasSubst.X (0 : Fin 2) (S := R))).toRingHom := rfl

/-- Embedding $R\llbracket X \rrbracket \to R\llbracket t, s \rrbracket$ into the second
indeterminate `s = MvPowerSeries.X 1`. -/
noncomputable def mvInRight : PowerSeries R →+* MvPowerSeries (Fin 2) R :=
  (PowerSeries.substAlgHom (PowerSeries.HasSubst.X (1 : Fin 2) (S := R))).toRingHom

/-- Unfolding formula for `mvInRight`. -/
theorem mvInRight_def :
    (mvInRight : PowerSeries R →+* MvPowerSeries (Fin 2) R) =
      (PowerSeries.substAlgHom (PowerSeries.HasSubst.X (1 : Fin 2) (S := R))).toRingHom := rfl

@[simp, grind =]
theorem mvInLeft_C (c : R) : mvInLeft (PowerSeries.C c) = MvPowerSeries.C c := by
  rw [mvInLeft_def, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, PowerSeries.coe_substAlgHom,
    PowerSeries.subst_C]

@[simp, grind =]
theorem mvInRight_C (c : R) : mvInRight (PowerSeries.C c) = MvPowerSeries.C c := by
  rw [mvInRight_def, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, PowerSeries.coe_substAlgHom,
    PowerSeries.subst_C]

@[simp, grind =]
theorem mvInLeft_X : mvInLeft (PowerSeries.X : PowerSeries R) = MvPowerSeries.X 0 :=
  PowerSeries.substAlgHom_X (PowerSeries.HasSubst.X (0 : Fin 2) (S := R))

@[simp, grind =]
theorem mvInRight_X : mvInRight (PowerSeries.X : PowerSeries R) = MvPowerSeries.X 1 :=
  PowerSeries.substAlgHom_X (PowerSeries.HasSubst.X (1 : Fin 2) (S := R))

@[simp, grind =]
theorem coeff_mvInLeft (F : PowerSeries R) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (mvInLeft F) =
      if d 1 = 0 then PowerSeries.coeff (d 0) F else 0 := by
  rw [mvInLeft_def, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, PowerSeries.coe_substAlgHom,
    PowerSeries.coeff_subst_single]
  have hiff : d = Finsupp.single 0 (d 0) ↔ d 1 = 0 :=
    ⟨fun hd ↦ by simpa using congrArg (· 1) hd, fun h1 ↦ fin2_ext (by simp) (by simp [h1])⟩
  simp [hiff]

@[simp, grind =]
theorem coeff_mvInRight (F : PowerSeries R) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (mvInRight F) =
      if d 0 = 0 then PowerSeries.coeff (d 1) F else 0 := by
  rw [mvInRight_def, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, PowerSeries.coe_substAlgHom,
    PowerSeries.coeff_subst_single]
  have hiff : d = Finsupp.single 1 (d 1) ↔ d 0 = 0 :=
    ⟨fun hd ↦ by simpa using congrArg (· 0) hd, fun h0 ↦ fin2_ext (by simp [h0]) (by simp)⟩
  simp [hiff]

/-- Coefficient of $t^{d_0} s^{d_1}$ in `mvInLeft F * mvInRight G` factors as
`coeff (d 0) F * coeff (d 1) G`. -/
theorem coeff_mvInLeft_mul_mvInRight (F G : PowerSeries R) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (mvInLeft F * mvInRight G) =
      PowerSeries.coeff (d 0) F * PowerSeries.coeff (d 1) G := by
  rw [MvPowerSeries.coeff_mul,
    Finset.sum_eq_single (Finsupp.single (0 : Fin 2) (d 0), Finsupp.single (1 : Fin 2) (d 1))]
  · simp
  · intro p hp hne
    rw [coeff_mvInLeft, coeff_mvInRight]
    by_cases hp1 : p.1 1 = 0
    · by_cases hp2 : p.2 0 = 0
      · exfalso; apply hne
        have hp_eq := Finset.mem_antidiagonal.mp hp
        have h0 := congrArg (fun x : Fin 2 →₀ ℕ ↦ x 0) hp_eq
        have h1 := congrArg (fun x : Fin 2 →₀ ℕ ↦ x 1) hp_eq
        simp only [Finsupp.add_apply, hp1, hp2, add_zero, zero_add] at h0 h1
        exact Prod.ext (fin2_ext (by simp [h0]) (by simp [hp1]))
          (fin2_ext (by simp [hp2]) (by simp [h1]))
      · simp [hp2]
    · simp [hp1]
  · intro hmem
    exact absurd (Finset.mem_antidiagonal.mpr (fin2_ext (by simp) (by simp))) hmem

/-- Total-degree locally-finite formal power series sum on `MvPowerSeries (Fin 2) R`, defined at
multi-index $d$ by summing $\sum_{n=0}^{d_0 + d_1} [t^{d_0} s^{d_1}] G_n$. -/
def mvFormalSumDeg (G : ℕ → MvPowerSeries (Fin 2) R) : MvPowerSeries (Fin 2) R :=
  fun d ↦ ∑ n ∈ Finset.range (d 0 + d 1 + 1), MvPowerSeries.coeff d (G n)

/-- Unfolding formula for `mvFormalSumDeg`. -/
theorem mvFormalSumDeg_def (G : ℕ → MvPowerSeries (Fin 2) R) :
    mvFormalSumDeg G =
      fun d ↦ ∑ n ∈ Finset.range (d 0 + d 1 + 1), MvPowerSeries.coeff d (G n) := rfl

@[simp, grind =]
theorem coeff_mvFormalSumDeg (G : ℕ → MvPowerSeries (Fin 2) R) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (mvFormalSumDeg G) =
      ∑ n ∈ Finset.range (d 0 + d 1 + 1), MvPowerSeries.coeff d (G n) := rfl

/-- Finite-truncation agreement modulo total degree $N$: if $[t^{d_0} s^{d_1}] G_n = 0$ whenever
$d_0 + d_1 < n$, then for every $d$ with $d_0 + d_1 \le N$, `coeff d (mvFormalSumDeg G)` agrees
with `coeff d (∑ n ∈ range (N + 1), G n)`. -/
theorem coeff_mvFormalSumDeg_eq_sum_range {G : ℕ → MvPowerSeries (Fin 2) R}
    (hG : ∀ n : ℕ, ∀ d : Fin 2 →₀ ℕ, d 0 + d 1 < n → MvPowerSeries.coeff d (G n) = 0)
    {d : Fin 2 →₀ ℕ} {N : ℕ} (hdN : d 0 + d 1 ≤ N) :
    MvPowerSeries.coeff d (mvFormalSumDeg G) =
      MvPowerSeries.coeff d (∑ n ∈ Finset.range (N + 1), G n) := by
  rw [coeff_mvFormalSumDeg, map_sum]
  exact Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hdN)) fun n _ hnd ↦
    hG n d (by rw [Finset.mem_range, not_lt] at hnd; omega)

/-- Left multiplication distributes into `mvFormalSumDeg` for total-degree locally-finite families
`G`. -/
theorem mul_mvFormalSumDeg (H : MvPowerSeries (Fin 2) R) {G : ℕ → MvPowerSeries (Fin 2) R}
    (hG : ∀ n : ℕ, ∀ d : Fin 2 →₀ ℕ, d 0 + d 1 < n → MvPowerSeries.coeff d (G n) = 0) :
    H * mvFormalSumDeg G = mvFormalSumDeg (fun n ↦ H * G n) := by
  have hHG : ∀ n : ℕ, ∀ d : Fin 2 →₀ ℕ, d 0 + d 1 < n →
      MvPowerSeries.coeff d (H * G n) = 0 := by
    intro n d hdn
    rw [MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hp_eq := Finset.mem_antidiagonal.mp hp
    have h0 := congrArg (fun x : Fin 2 →₀ ℕ ↦ x 0) hp_eq
    have h1 := congrArg (fun x : Fin 2 →₀ ℕ ↦ x 1) hp_eq
    simp only [Finsupp.add_apply] at h0 h1
    rw [hG n p.2 (by omega), mul_zero]
  ext d
  rw [coeff_mvFormalSumDeg_eq_sum_range hHG le_rfl, ← Finset.mul_sum, MvPowerSeries.coeff_mul,
    MvPowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp_eq := Finset.mem_antidiagonal.mp hp
  have h0 := congrArg (fun x : Fin 2 →₀ ℕ ↦ x 0) hp_eq
  have h1 := congrArg (fun x : Fin 2 →₀ ℕ ↦ x 1) hp_eq
  simp only [Finsupp.add_apply] at h0 h1
  rw [coeff_mvFormalSumDeg_eq_sum_range hG (show p.2 0 + p.2 1 ≤ d 0 + d 1 by omega)]

end BivariatePowerSeries

/-! ### Rogers's formula -/

section RogersFormula

variable {K : Type*} [Field K]

/-- Bivariate formal $q$-exponential generating series
$\sum_{n=0}^\infty \sum_{m=0}^\infty F(n, m) \frac{t^n}{[n]_q!} \frac{s^m}{[m]_q!}$ in
`MvPowerSeries (Fin 2) K` (`t = MvPowerSeries.X 0`, `s = MvPowerSeries.X 1`). -/
noncomputable def mvQEGF2 (q : K) (F : ℕ → ℕ → K) : MvPowerSeries (Fin 2) K :=
  fun d ↦ F (d 0) (d 1) / (QAnalogue.qFactorial q (d 0) * QAnalogue.qFactorial q (d 1))

/-- Unfolding formula for `mvQEGF2`. -/
theorem mvQEGF2_def (q : K) (F : ℕ → ℕ → K) :
    mvQEGF2 q F =
      fun d ↦ F (d 0) (d 1) / (QAnalogue.qFactorial q (d 0) * QAnalogue.qFactorial q (d 1)) := rfl

@[simp, grind =]
theorem coeff_mvQEGF2 (q : K) (F : ℕ → ℕ → K) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (mvQEGF2 q F) =
      F (d 0) (d 1) / (QAnalogue.qFactorial q (d 0) * QAnalogue.qFactorial q (d 1)) := rfl

/-- `[t^n s^m]` coefficient of `mvQEGF2 q F`. -/
theorem coeff_mvQEGF2_single_add (q : K) (F : ℕ → ℕ → K) (n m : ℕ) :
    MvPowerSeries.coeff (Finsupp.single 0 n + Finsupp.single 1 m) (mvQEGF2 q F) =
      F n m / (QAnalogue.qFactorial q n * QAnalogue.qFactorial q m) := by
  simp

private lemma qBinom_leibniz_monomial {q : K} (hq : ∀ r : ℕ, QAnalogue.qFactorial q r ≠ 0)
    {n m N : ℕ} (hN : N ≤ n + m) :
    (∑ k ∈ Finset.range (N + 1),
        QAnalogue.qBinom q N k *
          (if k ≤ n ∧ N - k ≤ m then
            (1 / QAnalogue.qFactorial q (n - k)) *
              ((q ^ k) ^ (m - (N - k)) / QAnalogue.qFactorial q (m - (N - k)))
          else 0)) =
      QAnalogue.qBinom q (n + m) N * QAnalogue.qFactorial q N /
        (QAnalogue.qFactorial q n * QAnalogue.qFactorial q m) := by
  let M : ℕ → PowerSeries K := fun r ↦ qEGF q (fun i ↦ if i = r then 1 else 0)
  have hM_mul : M n * M m = PowerSeries.C (QAnalogue.qBinom q (n + m) n) * M (n + m) := by
    dsimp only [M]
    rw [qEGF_mul_qEGF hq, ← qEGF_smul]
    congr 1; funext s
    by_cases hs : s = n + m
    · subst hs
      rw [Finset.sum_eq_single n]
      · simp
      · intro j _ hjn; simp [hjn]
      · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
    · simp only [ite_eq_right hs, mul_zero]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjs : j ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      by_cases hjn : j = n
      · subst hjn; simp [show s - j ≠ m by omega]
      · simp [hjn]
  have hiter_C : ∀ (c : K) (k : ℕ) (H : PowerSeries K),
      (psQDeriv q)^[k] (PowerSeries.C c * H) = PowerSeries.C c * (psQDeriv q)^[k] H := by
    intro c k H
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, psQDeriv_C_mul]
  have heq := congrArg (fun H ↦ PowerSeries.coeff (n + m - N) ((psQDeriv q)^[N] H)) hM_mul
  rw [iterate_psQDeriv_mul, map_sum, hiter_C, PowerSeries.coeff_C_mul] at heq
  dsimp only [M] at heq
  rw [iterate_psQDeriv_qEGF hq, coeff_qEGF, ite_eq_left (Nat.sub_add_cancel hN)] at heq
  have hlhs :
      (∑ x ∈ Finset.range (N + 1),
        PowerSeries.coeff (n + m - N)
          (PowerSeries.C (QAnalogue.qBinom q N x) *
            (psQDeriv q)^[x] (qEGF q (fun i ↦ if i = n then 1 else 0)) *
            PowerSeries.rescale (q ^ x)
              ((psQDeriv q)^[N - x] (qEGF q (fun i ↦ if i = m then 1 else 0))))) =
      ∑ k ∈ Finset.range (N + 1),
        QAnalogue.qBinom q N k *
          (if k ≤ n ∧ N - k ≤ m then
            (1 / QAnalogue.qFactorial q (n - k)) *
              ((q ^ k) ^ (m - (N - k)) / QAnalogue.qFactorial q (m - (N - k)))
          else 0) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [mul_assoc, PowerSeries.coeff_C_mul]
    congr 1
    rw [iterate_psQDeriv_qEGF hq, iterate_psQDeriv_qEGF hq, PowerSeries.coeff_mul]
    by_cases hcond : k ≤ n ∧ N - k ≤ m
    · rw [ite_eq_left hcond, Finset.sum_eq_single (n - k, m - (N - k))]
      · simp only [PowerSeries.coeff_rescale, coeff_qEGF, Nat.sub_add_cancel hcond.1,
          Nat.sub_add_cancel hcond.2, ite_true]
        ring
      · intro ij _ hne
        simp only [coeff_qEGF, PowerSeries.coeff_rescale]
        by_cases h1 : ij.1 + k = n
        · simp [show ij.2 + (N - k) ≠ m from fun h2 ↦ hne (Prod.ext (by omega) (by omega))]
        · simp [h1]
      · intro hmem
        exact absurd (Finset.mem_antidiagonal.mpr (by dsimp; omega)) hmem
    · rw [ite_eq_right hcond]
      refine Finset.sum_eq_zero fun ij _ ↦ ?_
      simp only [coeff_qEGF, PowerSeries.coeff_rescale]
      by_cases h1 : ij.1 + k = n
      · simp [show ij.2 + (N - k) ≠ m from fun h2 ↦ hcond ⟨by omega, by omega⟩]
      · simp [h1]
  have hrhs :
      QAnalogue.qBinom q (n + m) n * (1 / QAnalogue.qFactorial q (n + m - N)) =
        QAnalogue.qBinom q (n + m) N * QAnalogue.qFactorial q N /
          (QAnalogue.qFactorial q n * QAnalogue.qFactorial q m) := by
    have hb1 := QAnalogue.qBinom_mul_qFactorial_mul_qFactorial q (Nat.le_add_right n m)
    rw [Nat.add_sub_cancel_left] at hb1
    have hb2 := QAnalogue.qBinom_mul_qFactorial_mul_qFactorial q hN
    field_simp [hq n, hq m, hq (n + m - N)]
    linear_combination hb1 - hb2
  rw [← hlhs, heq, hrhs]

/-- Rogers formula for trivariate $u$-deformed quasi-$q$-Appell polynomials:
$\sum_{n=0}^\infty \sum_{m=0}^\infty \mathrm{Q}_{n+m,q}^{(\alpha)}(x, y, z; u)
\frac{t^n}{[n]_q!} \frac{s^m}{[m]_q!} =
\mathrm{e}_q(z t) \mathrm{e}_q(z s) \sum_{n=0}^\infty
\frac{\mathrm{P}_{n,q}^{(\alpha)}(x; u) y^n}{[n]_q!}
\sum_{k=0}^n \binom{n}{k}_q t^k s^{n-k} ((1 - q) z s; q)_k$ in `MvPowerSeries (Fin 2) K` when
$[r]_q! \ne 0$ for all $r$. -/
theorem rogers_formula {q : K} (hq : ∀ n : ℕ, QAnalogue.qFactorial q n ≠ 0)
    (u : K) (a : ℕ → K) (x y z : K) :
    mvQEGF2 q (fun n m ↦ trivariateQuasiQAppell q u a (n + m) x y z) =
      mvInLeft (PowerSeries.rescale z (deformedQExpSeries q 1)) *
        mvInRight (PowerSeries.rescale z (deformedQExpSeries q 1)) *
        mvFormalSumDeg (fun n ↦
          MvPowerSeries.C
              ((deformedQAppellPoly q u a n).eval x * y ^ n / QAnalogue.qFactorial q n) *
            ∑ k ∈ Finset.range (n + 1),
              MvPowerSeries.C (QAnalogue.qBinom q n k) *
                MvPowerSeries.X 0 ^ k * MvPowerSeries.X 1 ^ (n - k) *
                mvInRight (psQPochhammer ((1 - q) * z) q k)) := by
  let G : ℕ → MvPowerSeries (Fin 2) K := fun n ↦
    MvPowerSeries.C ((deformedQAppellPoly q u a n).eval x * y ^ n / QAnalogue.qFactorial q n) *
      ∑ k ∈ Finset.range (n + 1),
        MvPowerSeries.C (QAnalogue.qBinom q n k) *
          MvPowerSeries.X 0 ^ k * MvPowerSeries.X 1 ^ (n - k) *
          mvInRight (psQPochhammer ((1 - q) * z) q k)
  have hG : ∀ n : ℕ, ∀ d : Fin 2 →₀ ℕ, d 0 + d 1 < n → MvPowerSeries.coeff d (G n) = 0 := by
    intro n d hdn
    dsimp only [G]
    rw [MvPowerSeries.coeff_C_mul, map_sum]
    suffices h0 : (∑ k ∈ Finset.range (n + 1), MvPowerSeries.coeff d
        (MvPowerSeries.C (QAnalogue.qBinom q n k) * MvPowerSeries.X 0 ^ k *
          MvPowerSeries.X 1 ^ (n - k) * mvInRight (psQPochhammer ((1 - q) * z) q k))) = 0 by
      rw [h0, mul_zero]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hexpr : MvPowerSeries.C (QAnalogue.qBinom q n k) * MvPowerSeries.X 0 ^ k *
        MvPowerSeries.X 1 ^ (n - k) * mvInRight (psQPochhammer ((1 - q) * z) q k) =
        MvPowerSeries.C (QAnalogue.qBinom q n k) *
          (mvInLeft (PowerSeries.X ^ k) *
            mvInRight (PowerSeries.X ^ (n - k) * psQPochhammer ((1 - q) * z) q k)) := by
      rw [map_pow, mvInLeft_X, map_mul, map_pow, mvInRight_X]; ring
    rw [hexpr, MvPowerSeries.coeff_C_mul, coeff_mvInLeft_mul_mvInRight, PowerSeries.coeff_X_pow,
      PowerSeries.coeff_X_pow_mul']
    by_cases hk0 : d 0 = k
    · rw [ite_eq_right (show ¬ (n - k ≤ d 1) by omega), mul_zero, mul_zero]
    · rw [ite_eq_right hk0, zero_mul, mul_zero]
  change mvQEGF2 q (fun n m ↦ trivariateQuasiQAppell q u a (n + m) x y z) =
    mvInLeft (PowerSeries.rescale z (deformedQExpSeries q 1)) *
      mvInRight (PowerSeries.rescale z (deformedQExpSeries q 1)) * mvFormalSumDeg G
  rw [mul_mvFormalSumDeg _ hG]
  ext d
  rw [coeff_mvQEGF2, trivariateQuasiQAppell_def, Finset.sum_div, coeff_mvFormalSumDeg]
  refine Finset.sum_congr rfl fun N hN_mem ↦ ?_
  have hN : N ≤ d 0 + d 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hN_mem)
  dsimp only [G]
  rw [mul_left_comm _ (MvPowerSeries.C _), MvPowerSeries.coeff_C_mul, Finset.mul_sum, map_sum]
  have hinner :
      (∑ k ∈ Finset.range (N + 1),
        MvPowerSeries.coeff d
          (mvInLeft (PowerSeries.rescale z (deformedQExpSeries q 1)) *
            mvInRight (PowerSeries.rescale z (deformedQExpSeries q 1)) *
            (MvPowerSeries.C (QAnalogue.qBinom q N k) *
              MvPowerSeries.X 0 ^ k * MvPowerSeries.X 1 ^ (N - k) *
              mvInRight (psQPochhammer ((1 - q) * z) q k)))) =
      z ^ (d 0 + d 1 - N) *
        ∑ k ∈ Finset.range (N + 1),
          QAnalogue.qBinom q N k *
            (if k ≤ d 0 ∧ N - k ≤ d 1 then
              (1 / QAnalogue.qFactorial q (d 0 - k)) *
                ((q ^ k) ^ (d 1 - (N - k)) / QAnalogue.qFactorial q (d 1 - (N - k)))
            else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hprod :
        mvInLeft (PowerSeries.rescale z (deformedQExpSeries q 1)) *
          mvInRight (PowerSeries.rescale z (deformedQExpSeries q 1)) *
          (MvPowerSeries.C (QAnalogue.qBinom q N k) *
            MvPowerSeries.X 0 ^ k * MvPowerSeries.X 1 ^ (N - k) *
            mvInRight (psQPochhammer ((1 - q) * z) q k)) =
        MvPowerSeries.C (QAnalogue.qBinom q N k) *
          (mvInLeft (PowerSeries.X ^ k * PowerSeries.rescale z (deformedQExpSeries q 1)) *
            mvInRight
              (PowerSeries.X ^ (N - k) *
                PowerSeries.rescale (q ^ k * z) (deformedQExpSeries q 1))) := by
      rw [map_mul, map_pow, mvInLeft_X, map_mul, map_pow, mvInRight_X,
        rescale_q_pow_littleQExpSeries hq z k, map_mul]
      ring
    rw [hprod, MvPowerSeries.coeff_C_mul, coeff_mvInLeft_mul_mvInRight,
      PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']
    by_cases hcond : k ≤ d 0 ∧ N - k ≤ d 1
    · rw [ite_eq_left hcond, ite_eq_left hcond.1, ite_eq_left hcond.2, PowerSeries.coeff_rescale,
        coeff_deformedQExpSeries, one_pow, PowerSeries.coeff_rescale, coeff_deformedQExpSeries,
        one_pow, mul_pow (q ^ k) z (d 1 - (N - k))]
      have hz : z ^ (d 0 - k) * z ^ (d 1 - (N - k)) = z ^ (d 0 + d 1 - N) := by
        rw [← pow_add, show d 0 - k + (d 1 - (N - k)) = d 0 + d 1 - N by omega]
      linear_combination (QAnalogue.qBinom q N k * (1 / QAnalogue.qFactorial q (d 0 - k)) *
        ((q ^ k) ^ (d 1 - (N - k)) / QAnalogue.qFactorial q (d 1 - (N - k)))) * hz
    · rw [ite_eq_right hcond]
      by_cases h1 : k ≤ d 0
      · simp [h1, show ¬ (N - k ≤ d 1) from fun h2 ↦ hcond ⟨h1, h2⟩]
      · simp [h1]
  rw [hinner, qBinom_leibniz_monomial hq hN]
  field_simp [hq N, hq (d 0), hq (d 1)]

end RogersFormula

section RogersFormulaOrder

/-- Complex-order Rogers formula over $\mathbb{C}$ for `trivariateQuasiQAppellOrder` and
`deformedQAppellOrder`. -/
theorem rogers_formula_order {q : ℂ} (hq : ∀ n : ℕ, QAnalogue.qFactorial q n ≠ 0)
    (u : ℂ) (A : PowerSeries ℂ) (α : ℂ) (x y z : ℂ) :
    mvQEGF2 q (fun n m ↦ trivariateQuasiQAppellOrder q u A α (n + m) x y z) =
      mvInLeft (PowerSeries.rescale z (deformedQExpSeries q 1)) *
        mvInRight (PowerSeries.rescale z (deformedQExpSeries q 1)) *
        mvFormalSumDeg (fun n ↦
          MvPowerSeries.C
              ((deformedQAppellOrder q u A α n).eval x * y ^ n / QAnalogue.qFactorial q n) *
            ∑ k ∈ Finset.range (n + 1),
              MvPowerSeries.C (QAnalogue.qBinom q n k) *
                MvPowerSeries.X 0 ^ k * MvPowerSeries.X 1 ^ (n - k) *
                mvInRight (psQPochhammer ((1 - q) * z) q k)) := by
  simp_rw [trivariateQuasiQAppellOrder_def, deformedQAppellOrder_def]
  exact rogers_formula hq u _ x y z

end RogersFormulaOrder

end Papers.arxiv_2505_22500
