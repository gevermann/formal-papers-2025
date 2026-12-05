module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kurt Girstmair, "Hecke's inverse cotangent
   numbers", arXiv:2503.01349, https://arxiv.org/abs/2503.01349, DOI:
   https://doi.org/10.1007/s00605-026-02178-2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_01349.TheoremOne

import PaperLib.NumberTheory.LSeries.MoebiusDirichlet

/-!
# Series Giving Rational Values (Section 5)

This module formalizes Section 5 of Kurt Girstmair's *"Hecke's inverse cotangent numbers"*
(`arXiv:2503.01349`), establishing the matrix products `(5.2)` relating
$\widehat{\mathrm{Ct}}^{(r)}$ and $(\widehat{B}^{(r)})^T$, Proposition 4 (`\label{p4}`, eqs.
`(5.4)` and `(5.6)`) expressing the Möbius-twisted sine and cosine Dirichlet series as rational
multiples of $\pi^{-r} \widehat{B}_{1,1}^{(r)}$ (via symmetric conditional convergence at $r = 1$
and absolute convergence at $r \ge 2$), and the explicit numerical example $n = 35, r = 3$.

## Main declarations

* `Papers.«arxiv-2503.01349».invCotangentMatrix_mul_sinRootMatrix`,
  `Papers.«arxiv-2503.01349».invCotangentMatrix_mul_cosRootMatrix`: matrix identities `(5.2)`.
* `Papers.«arxiv-2503.01349».invCotangentMatrix_mul_sinRootMatrix_entry_one_one`,
  `Papers.«arxiv-2503.01349».invCotangentMatrix_mul_cosRootMatrix_entry_one_one`: `(1, 1)`-entry
  identities expressing $\widehat{B}_{1,1}^{(r)}$ as finite sums over $\mathcal{R}$.
* `Papers.«arxiv-2503.01349».sum_halfResidues_heckeD_mul_sin_eq`,
  `Papers.«arxiv-2503.01349».sum_halfResidues_heckeD_mul_cos_eq`: unit-group folding identities
  relating sums over $\mathcal{R}$ to sums over $(\mathbb{Z}/n\mathbb{Z})^\times$.
* `Papers.«arxiv-2503.01349».tendsto_sum_Icc_coprime_moebius_mul_sin_div_complex`,
  `Papers.«arxiv-2503.01349».tendsto_sum_Icc_coprime_moebius_mul_sin_div`: Proposition 4 (`5.4`)
  for $r = 1$ (conditional convergence of partial sums).
* `Papers.«arxiv-2503.01349».summable_coprime_moebius_mul_sin_div_pow`,
  `Papers.«arxiv-2503.01349».tsum_coprime_moebius_mul_sin_div_pow_eq`: Proposition 4 (`5.4`) for
  odd $r \ge 3$ (absolute convergence).
* `Papers.«arxiv-2503.01349».summable_coprime_moebius_mul_cos_div_pow`,
  `Papers.«arxiv-2503.01349».tsum_coprime_moebius_mul_cos_div_pow_eq`: Proposition 4 (`5.6`) for
  even $r \ge 2$ (absolute convergence).
* `Papers.«arxiv-2503.01349».invBernoulliMatrix_35_3_entry_one_one`,
  `Papers.«arxiv-2503.01349».tsum_coprime_moebius_mul_sin_div_cube_35`: Section 5 example at
  $n = 35, r = 3$.

## Source correspondence

* `main.tex` (`arXiv:2503.01349`, lines 664–699):
  - Eq. `(5.2)`: `invCotangentMatrix_mul_sinRootMatrix`, `invCotangentMatrix_mul_cosRootMatrix`.
  - Proposition 4 (`\label{p4}`, eqs. `5.4`, `5.6`):
    `tendsto_sum_Icc_coprime_moebius_mul_sin_div`, `summable_coprime_moebius_mul_sin_div_pow`,
    `tsum_coprime_moebius_mul_sin_div_pow_eq`, `summable_coprime_moebius_mul_cos_div_pow`,
    `tsum_coprime_moebius_mul_cos_div_pow_eq`.
  - Section 5 Example ($n = 35, r = 3$): `invBernoulliMatrix_35_3_entry_one_one`,
    `tsum_coprime_moebius_mul_sin_div_cube_35`.
-/

@[expose] public section

open Complex Filter Finset Matrix
open scoped Topology ArithmeticFunction.Moebius

namespace Papers.arxiv_2503_01349

/-! ### Matrix Identities (`5.2`) -/

/-- For square-free $n \ge 3$ and odd $r$,
$\widehat{\mathrm{Ct}}^{(r)} \cdot S = (\widehat{B}^{(r)})^T$. -/
theorem invCotangentMatrix_mul_sinRootMatrix {n r : ℕ} (hn : 3 ≤ n) (hsq : Squarefree n)
    (hodd : Odd r) :
    invCotangentMatrix n r * sinRootMatrix n =
      ((invBernoulliMatrix n r).map (algebraMap ℚ ℂ)).transpose := by
  have hinv : invSinRootMatrix n * sinRootMatrix n = 1 :=
    _root_.mul_eq_one_comm.mp (sinRootMatrix_mul_invSinRootMatrix hn hsq)
  rw [invCotangentMatrix_eq_transpose_mul_invSinRootMatrix hn hsq hodd, Matrix.mul_assoc, hinv,
    Matrix.mul_one]

/-- For square-free $n \ge 3$ and even $r \ge 2$,
$\widehat{\mathrm{Ct}}^{(r)} \cdot C = (\widehat{B}^{(r)})^T$. -/
theorem invCotangentMatrix_mul_cosRootMatrix {n r : ℕ} (hn : 3 ≤ n) (hsq : Squarefree n)
    (hr : 1 ≤ r) (heven : Even r) :
    invCotangentMatrix n r * cosRootMatrix n =
      ((invBernoulliMatrix n r).map (algebraMap ℚ ℂ)).transpose := by
  have hinv : invCosRootMatrix n * cosRootMatrix n = 1 :=
    _root_.mul_eq_one_comm.mp (cosRootMatrix_mul_invCosRootMatrix hn hsq)
  rw [invCotangentMatrix_eq_transpose_mul_invCosRootMatrix hn hsq hr heven, Matrix.mul_assoc, hinv,
    Matrix.mul_one]

/-! ### `(1, 1)`-Entry Identities and Unit-Group Folding -/

private lemma neg_I_pow_mul_I_of_odd {r : ℕ} (hodd : Odd r) :
    (-Complex.I ^ r) * Complex.I = (-1 : ℂ) ^ ((r - 1) / 2) := by
  obtain ⟨m, rfl⟩ := hodd
  have hm : (2 * m + 1 - 1) / 2 = m := by omega
  rw [hm, pow_succ, pow_mul, Complex.I_sq]
  calc -((-1 : ℂ) ^ m * Complex.I) * Complex.I
      = -((-1 : ℂ) ^ m * Complex.I ^ 2) := by ring
    _ = -((-1 : ℂ) ^ m * (-1)) := by rw [Complex.I_sq]
    _ = (-1 : ℂ) ^ m := by ring

private lemma neg_I_pow_of_even_two_le {r : ℕ} (hr : 2 ≤ r) (heven : Even r) :
    -Complex.I ^ r = (-1 : ℂ) ^ (r / 2 - 1) := by
  obtain ⟨m, rfl⟩ := heven
  have hm1 : 1 ≤ m := by omega
  have hdiv : (m + m) / 2 - 1 = m - 1 := by omega
  have hexp : m + m = 2 * (m - 1) + 2 := by omega
  rw [hdiv, hexp, pow_add, pow_mul, Complex.I_sq]
  ring

/-- Entry $(1, 1)$ of $\widehat{\mathrm{Ct}}^{(r)} \cdot S = (\widehat{B}^{(r)})^T$ for odd $r$:
$(-1)^{(r-1)/2} \frac{2\pi^r}{n^r (r-1)!} \sum_{k \in \mathcal{R}}
d_{k^*}^{(r)} \sin(2\pi k / n) = \widehat{B}_{1,1}^{(r)}$. -/
theorem invCotangentMatrix_mul_sinRootMatrix_entry_one_one {n r : ℕ} (hn : 3 ≤ n)
    (hsq : Squarefree n) (hodd : Odd r) :
    (-1 : ℝ) ^ ((r - 1) / 2) * (2 * Real.pi ^ r / ((n : ℝ) ^ r * ((r - 1).factorial : ℝ))) *
        ∑ k ∈ halfResidues n,
          heckeD n r (invMod n k : ℤ) * Real.sin (2 * Real.pi * (k : ℝ) / n) =
      (invBernoulliMatrix n r ⟨1, one_mem_halfResidues hn⟩
        ⟨1, one_mem_halfResidues hn⟩ : ℝ) := by
  have : NeZero n := ⟨by omega⟩
  have hn0 : 0 < n := by omega
  have h1 : 1 ∈ halfResidues n := one_mem_halfResidues hn
  have hentry := congrFun (congrFun
    (invCotangentMatrix_mul_sinRootMatrix hn hsq hodd) ⟨1, h1⟩) ⟨1, h1⟩
  rw [Matrix.mul_apply] at hentry
  have hterm (k : halfResidues n) :
      invCotangentMatrix n r ⟨1, h1⟩ k * sinRootMatrix n k ⟨1, h1⟩ =
        ((-1 : ℂ) ^ ((r - 1) / 2) *
          (2 * (Real.pi : ℂ) ^ r / ((n : ℂ) ^ r * ((r - 1).factorial : ℂ)))) *
          ((heckeD n r (invMod n k.1 : ℤ) : ℂ) *
            (Real.sin (2 * Real.pi * (k.1 : ℝ) / n) : ℂ)) := by
    rw [invCotangentMatrix_apply hn ⟨1, h1⟩ k, invCotangentNum_def, sinRootMatrix_def,
      Matrix.of_apply]
    dsimp only
    simp only [Nat.cast_one, one_mul]
    have hrep : modRep n ((k.1 : ℤ) * (invMod n 1 : ℤ)) = k.1 := by
      rw [invMod_one_eq_one hn, Nat.cast_one, mul_one]
      exact modRep_unit_eq_self hn _ k (by simp [val_halfResiduesUnit])
    rw [hrep, sinRoot_eq_two_mul_I_mul_sin hn0]
    have hsin : Complex.sin (2 * (Real.pi : ℂ) * ((k.1 : ℤ) : ℂ) / (n : ℂ)) =
        (Real.sin (2 * Real.pi * (k.1 : ℝ) / n) : ℂ) := by
      rw [Complex.ofReal_sin]; push_cast; rfl
    rw [hsin, ← neg_I_pow_mul_I_of_odd hodd]
    ring
  simp_rw [hterm, ← Finset.mul_sum] at hentry
  rw [Finset.sum_coe_sort (halfResidues n)
    (fun k ↦ (heckeD n r (invMod n k : ℤ) : ℂ) *
      (Real.sin (2 * Real.pi * (k : ℝ) / n) : ℂ))] at hentry
  apply Complex.ofReal_injective
  push_cast
  simpa [Matrix.transpose_apply, Matrix.map_apply, eq_ratCast] using hentry

/-- Entry $(1, 1)$ of $\widehat{\mathrm{Ct}}^{(r)} \cdot C = (\widehat{B}^{(r)})^T$ for even
$r \ge 2$: $(-1)^{r/2 - 1} \frac{2\pi^r}{n^r (r-1)!} \sum_{k \in \mathcal{R}}
d_{k^*}^{(r)} \cos(2\pi k / n) = \widehat{B}_{1,1}^{(r)}$. -/
theorem invCotangentMatrix_mul_cosRootMatrix_entry_one_one {n r : ℕ} (hn : 3 ≤ n)
    (hsq : Squarefree n) (hr : 2 ≤ r) (heven : Even r) :
    (-1 : ℝ) ^ (r / 2 - 1) * (2 * Real.pi ^ r / ((n : ℝ) ^ r * ((r - 1).factorial : ℝ))) *
        ∑ k ∈ halfResidues n,
          heckeD n r (invMod n k : ℤ) * Real.cos (2 * Real.pi * (k : ℝ) / n) =
      (invBernoulliMatrix n r ⟨1, one_mem_halfResidues hn⟩
        ⟨1, one_mem_halfResidues hn⟩ : ℝ) := by
  have : NeZero n := ⟨by omega⟩
  have hn0 : 0 < n := by omega
  have h1 : 1 ∈ halfResidues n := one_mem_halfResidues hn
  have hentry := congrFun (congrFun
    (invCotangentMatrix_mul_cosRootMatrix hn hsq (by omega) heven) ⟨1, h1⟩) ⟨1, h1⟩
  rw [Matrix.mul_apply] at hentry
  have hterm (k : halfResidues n) :
      invCotangentMatrix n r ⟨1, h1⟩ k * cosRootMatrix n k ⟨1, h1⟩ =
        ((-1 : ℂ) ^ (r / 2 - 1) *
          (2 * (Real.pi : ℂ) ^ r / ((n : ℂ) ^ r * ((r - 1).factorial : ℂ)))) *
          ((heckeD n r (invMod n k.1 : ℤ) : ℂ) *
            (Real.cos (2 * Real.pi * (k.1 : ℝ) / n) : ℂ)) := by
    rw [invCotangentMatrix_apply hn ⟨1, h1⟩ k, invCotangentNum_def, cosRootMatrix_def,
      Matrix.of_apply]
    dsimp only
    simp only [Nat.cast_one, one_mul]
    have hrep : modRep n ((k.1 : ℤ) * (invMod n 1 : ℤ)) = k.1 := by
      rw [invMod_one_eq_one hn, Nat.cast_one, mul_one]
      exact modRep_unit_eq_self hn _ k (by simp [val_halfResiduesUnit])
    rw [hrep, cosRoot_eq_two_mul_cos hn0]
    have hcos : Complex.cos (2 * (Real.pi : ℂ) * ((k.1 : ℤ) : ℂ) / (n : ℂ)) =
        (Real.cos (2 * Real.pi * (k.1 : ℝ) / n) : ℂ) := by
      rw [Complex.ofReal_cos]; push_cast; rfl
    rw [hcos, ← neg_I_pow_of_even_two_le hr heven]
    ring
  simp_rw [hterm, ← Finset.mul_sum] at hentry
  rw [Finset.sum_coe_sort (halfResidues n)
    (fun k ↦ (heckeD n r (invMod n k : ℤ) : ℂ) *
      (Real.cos (2 * Real.pi * (k : ℝ) / n) : ℂ))] at hentry
  apply Complex.ofReal_injective
  push_cast
  simpa [Matrix.transpose_apply, Matrix.map_apply, eq_ratCast] using hentry

private lemma neg_unit_val_modEq {n : ℕ} [NeZero n] (u : (ZMod n)ˣ) :
    (((-u : (ZMod n)ˣ) : ZMod n).val : ℤ) ≡ -((u : ZMod n).val : ℤ) [ZMOD n] := by
  rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, ZMod.natCast_zmod_val,
    Units.val_neg, Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val]

private lemma zmod_neg_unit_val {n : ℕ} (hn : 3 ≤ n) (w : (ZMod n)ˣ) :
    (((-w : (ZMod n)ˣ) : ZMod n).val : ℝ) = (n : ℝ) - ((w : ZMod n).val : ℝ) := by
  have : NeZero n := ⟨by omega⟩
  have : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr (by omega)
  have hne0 : (w : ZMod n) ≠ 0 := Units.ne_zero w
  have hlt : (w : ZMod n).val < n := ZMod.val_lt _
  rw [Units.val_neg, ZMod.neg_val, ite_eq_right hne0, Nat.cast_sub hlt.le]

private lemma sin_two_pi_neg_unit {n : ℕ} (hn : 3 ≤ n) (w : (ZMod n)ˣ) :
    Real.sin (2 * Real.pi * (((-w : (ZMod n)ˣ) : ZMod n).val : ℝ) / n) =
      -Real.sin (2 * Real.pi * ((w : ZMod n).val : ℝ) / n) := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [zmod_neg_unit_val hn w]
  have harg : 2 * Real.pi * ((n : ℝ) - ((w : ZMod n).val : ℝ)) / n =
      2 * Real.pi - 2 * Real.pi * ((w : ZMod n).val : ℝ) / n := by
    field_simp [hnR]
  rw [harg, Real.sin_two_pi_sub]

private lemma cos_two_pi_neg_unit {n : ℕ} (hn : 3 ≤ n) (w : (ZMod n)ˣ) :
    Real.cos (2 * Real.pi * (((-w : (ZMod n)ˣ) : ZMod n).val : ℝ) / n) =
      Real.cos (2 * Real.pi * ((w : ZMod n).val : ℝ) / n) := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [zmod_neg_unit_val hn w]
  have harg : 2 * Real.pi * ((n : ℝ) - ((w : ZMod n).val : ℝ)) / n =
      2 * Real.pi - 2 * Real.pi * ((w : ZMod n).val : ℝ) / n := by
    field_simp [hnR]
  rw [harg, Real.cos_two_pi_sub]

private lemma sum_halfResidues_heckeD_mul_trig_eq {n r : ℕ} [NeZero n] (hn : 3 ≤ n) (hr : 1 ≤ r)
    (trig : ℝ → ℝ) (htrig : ∀ w : (ZMod n)ˣ,
      trig (2 * Real.pi * (((-w : (ZMod n)ˣ) : ZMod n).val : ℝ) / n) =
        (-1 : ℝ) ^ r * trig (2 * Real.pi * ((w : ZMod n).val : ℝ) / n)) :
    ∑ k ∈ halfResidues n,
        heckeD n r (invMod n k : ℤ) * trig (2 * Real.pi * (k : ℝ) / n) =
      (1 / 2 : ℝ) * ∑ v : (ZMod n)ˣ,
        heckeD n r ((v : ZMod n).val : ℤ) *
          trig (2 * Real.pi * (((v⁻¹ : (ZMod n)ˣ) : ZMod n).val : ℝ) / n) := by
  have hn0 : 0 < n := by omega
  let f : (ZMod n)ˣ → ℝ := fun v ↦
    heckeD n r ((v : ZMod n).val : ℤ) *
      trig (2 * Real.pi * (((v⁻¹ : (ZMod n)ˣ) : ZMod n).val : ℝ) / n)
  have hf_even : ∀ v : (ZMod n)ˣ, f (-v) = f v := fun v ↦ by
    dsimp only [f]
    have hcop : IsCoprime ((v : ZMod n).val : ℤ) n :=
      Int.isCoprime_iff_nat_coprime.mpr (ZMod.val_coe_unit_coprime v)
    rw [heckeD_congr n r (neg_unit_val_modEq v), heckeD_neg hn0 hr hcop, inv_neg, htrig v⁻¹]
    have hsq : (-1 : ℝ) ^ r * (-1 : ℝ) ^ r = 1 := by
      rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
    calc ((-1 : ℝ) ^ r * heckeD n r ((v : ZMod n).val : ℤ)) *
          ((-1 : ℝ) ^ r * trig (2 * Real.pi * (((v⁻¹ : (ZMod n)ˣ) : ZMod n).val : ℝ) / n))
        = ((-1 : ℝ) ^ r * (-1 : ℝ) ^ r) * f v := by dsimp [f]; ring
      _ = f v := by rw [hsq, one_mul]
  have hinv_sum : ∑ v : (ZMod n)ˣ, f v = ∑ v : (ZMod n)ˣ, f v⁻¹ :=
    (Fintype.sum_equiv (Equiv.inv (ZMod n)ˣ) _ _ fun _ ↦ rfl).symm
  have hfold := sum_units_eq_two_mul_sum_halfResidues hn (fun v ↦ f v⁻¹) (fun v ↦ by
    rw [inv_neg]; exact hf_even v⁻¹)
  rw [← hinv_sum, nsmul_eq_mul, Nat.cast_ofNat] at hfold
  have hhalf : ∑ k : halfResidues n, f (halfResiduesUnit n k)⁻¹ =
      ∑ k ∈ halfResidues n,
        heckeD n r (invMod n k : ℤ) * trig (2 * Real.pi * (k : ℝ) / n) := by
    rw [← Finset.sum_coe_sort (halfResidues n)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [f]
    rw [inv_inv, val_halfResiduesUnit,
      ZMod.val_natCast_of_lt (pos_and_lt_of_mem_halfResidues hn k.2).2]
    have hmod : ((((halfResiduesUnit n k)⁻¹ : (ZMod n)ˣ) : ZMod n).val : ℤ) ≡
        (invMod n k.1 : ℤ) [ZMOD n] := by
      rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, ZMod.natCast_zmod_val,
        Int.cast_natCast, natCast_invMod_zmod, Int.cast_natCast, ← ZMod.inv_coe_unit,
        val_halfResiduesUnit]
    rw [heckeD_congr n r hmod]
  change ∑ k ∈ halfResidues n,
      heckeD n r (invMod n k : ℤ) * trig (2 * Real.pi * (k : ℝ) / n) =
    (1 / 2 : ℝ) * ∑ v : (ZMod n)ˣ, f v
  rw [hfold, hhalf]
  ring

/-- Unit-group folding identity (odd $r$):
$\sum_{k \in \mathcal{R}} d_{k^*}^{(r)} \sin(2\pi k/n) =
\frac{1}{2} \sum_{v \in (\mathbb{Z}/n\mathbb{Z})^\times} d_v^{(r)} \sin(2\pi v^{-1}/n)$. -/
theorem sum_halfResidues_heckeD_mul_sin_eq {n r : ℕ} [NeZero n] (hn : 3 ≤ n) (hodd : Odd r) :
    ∑ k ∈ halfResidues n,
        heckeD n r (invMod n k : ℤ) * Real.sin (2 * Real.pi * (k : ℝ) / n) =
      (1 / 2 : ℝ) * ∑ v : (ZMod n)ˣ,
        heckeD n r ((v : ZMod n).val : ℤ) *
          Real.sin (2 * Real.pi * (((v⁻¹ : (ZMod n)ˣ) : ZMod n).val : ℝ) / n) :=
  sum_halfResidues_heckeD_mul_trig_eq hn hodd.pos Real.sin fun w ↦ by
    rw [sin_two_pi_neg_unit hn w, hodd.neg_one_pow, neg_one_mul]

/-- Unit-group folding identity (even $r \ge 2$):
$\sum_{k \in \mathcal{R}} d_{k^*}^{(r)} \cos(2\pi k/n) =
\frac{1}{2} \sum_{v \in (\mathbb{Z}/n\mathbb{Z})^\times} d_v^{(r)} \cos(2\pi v^{-1}/n)$. -/
theorem sum_halfResidues_heckeD_mul_cos_eq {n r : ℕ} [NeZero n] (hn : 3 ≤ n) (hr : 1 ≤ r)
    (heven : Even r) :
    ∑ k ∈ halfResidues n,
        heckeD n r (invMod n k : ℤ) * Real.cos (2 * Real.pi * (k : ℝ) / n) =
      (1 / 2 : ℝ) * ∑ v : (ZMod n)ˣ,
        heckeD n r ((v : ZMod n).val : ℤ) *
          Real.cos (2 * Real.pi * (((v⁻¹ : (ZMod n)ˣ) : ZMod n).val : ℝ) / n) :=
  sum_halfResidues_heckeD_mul_trig_eq hn hr Real.cos fun w ↦ by
    rw [cos_two_pi_neg_unit hn w, heven.neg_one_pow, one_mul]

/-! ### Proposition 4 (`p4`, Eqs. `5.4` & `5.6`) -/

private lemma isUnit_zmod_iff_pos_and_coprime {n : ℕ} (hn : 3 ≤ n) (m : ℕ) :
    IsUnit (m : ZMod n) ↔ 0 < m ∧ Nat.Coprime m n := by
  rw [ZMod.isUnit_iff_coprime]
  refine ⟨fun h ↦ ⟨Nat.pos_of_ne_zero fun hm0 ↦ ?_, h⟩, fun h ↦ h.2⟩
  subst hm0
  rw [Nat.coprime_zero_left] at h
  omega

private lemma invMod_nat_eq_zmod_inv_val {n : ℕ} (hn : 3 ≤ n) {m : ℕ}
    (hm : IsUnit (m : ZMod n)) :
    invMod n m = ((m : ZMod n)⁻¹).val := by
  have : NeZero n := ⟨by omega⟩
  have hu : ((hm.unit⁻¹ : (ZMod n)ˣ) : ZMod n) = (m : ZMod n)⁻¹ := by
    rw [← ZMod.inv_coe_unit, IsUnit.unit_spec hm]
  rw [invMod_def, Int.cast_natCast, modRep_unit_eq_val (by omega) _ hm.unit⁻¹ (by simp [hu]), hu]

private noncomputable def gTrigMod (n : ℕ) (trig : ℝ → ℝ) (l : ZMod n) : ℂ :=
  (trig (2 * Real.pi * ((l⁻¹).val : ℝ) / n) : ℂ)

private lemma gTrigMod_unit {n : ℕ} (trig : ℝ → ℝ) (u : (ZMod n)ˣ) :
    gTrigMod n trig (u : ZMod n) =
      (trig (2 * Real.pi * (((u⁻¹ : (ZMod n)ˣ) : ZMod n).val : ℝ) / n) : ℂ) := by
  dsimp only [gTrigMod]
  rw [ZMod.inv_coe_unit]

private lemma gTrigMod_neg_unit {n : ℕ} (trig : ℝ → ℝ) (u : (ZMod n)ˣ) :
    gTrigMod n trig (-(u : ZMod n)) =
      (trig (2 * Real.pi * (((-(u⁻¹ : (ZMod n)ˣ) : (ZMod n)ˣ) : ZMod n).val : ℝ) / n) : ℂ) := by
  dsimp only [gTrigMod]
  have hneg : (-(u : ZMod n))⁻¹ = ((-u⁻¹ : (ZMod n)ˣ) : ZMod n) := by
    rw [← Units.val_neg, ZMod.inv_coe_unit (-u), inv_neg]
  rw [hneg]

/-- Complex-valued conditional convergence for square-free $n \ge 3$ and $r = 1$:
$\frac{2\pi}{n} \sum_{1 \le m \le K,\, (m, n)=1} \mu(m)\frac{\sin(2\pi m^*/n)}{m} \to
\widehat{B}_{1,1}^{(1)}$. -/
theorem tendsto_sum_Icc_coprime_moebius_mul_sin_div_complex {n : ℕ} (hn : 3 ≤ n)
    (hsq : Squarefree n) :
    Tendsto (fun K : ℕ ↦ ((2 * Real.pi / n : ℝ) : ℂ) *
        ∑ m ∈ Finset.Icc 1 K,
          if Nat.Coprime m n then
            ((μ m : ℝ) * Real.sin (2 * Real.pi * (invMod n m : ℝ) / n) / (m : ℝ) : ℂ)
          else 0)
      atTop
      (𝓝 ((invBernoulliMatrix n 1 ⟨1, one_mem_halfResidues hn⟩
        ⟨1, one_mem_halfResidues hn⟩ : ℝ) : ℂ)) := by
  classical
  have : NeZero n := ⟨by omega⟩
  have hg_neg : ∀ u : (ZMod n)ˣ, gTrigMod n Real.sin (-(u : ZMod n)) =
      -gTrigMod n Real.sin (u : ZMod n) := fun u ↦ by
    rw [gTrigMod_neg_unit Real.sin u, sin_two_pi_neg_unit hn u⁻¹, Complex.ofReal_neg,
      gTrigMod_unit Real.sin u]
  have hlim := (ZMod.tendsto_sum_Icc_coprime_mul_div_of_odd_parity n (gTrigMod n Real.sin)
    hg_neg).const_mul ((2 * Real.pi / n : ℝ) : ℂ)
  have hlim_eq : ((2 * Real.pi / n : ℝ) : ℂ) * ((1 / 2 : ℂ) * ∑ v : (ZMod n)ˣ,
      gTrigMod n Real.sin (v : ZMod n) * ((2 / (n.totient : ℂ)) *
        ∑ χ : DirichletCharacter ℂ n with χ.Odd,
          χ⁻¹ (v : ZMod n) * (χ.LFunction 1)⁻¹)) =
      ((invBernoulliMatrix n 1 ⟨1, one_mem_halfResidues hn⟩
        ⟨1, one_mem_halfResidues hn⟩ : ℝ) : ℂ) := by
    have hsum_v : ∑ v : (ZMod n)ˣ, gTrigMod n Real.sin (v : ZMod n) *
          ((2 / (n.totient : ℂ)) * ∑ χ : DirichletCharacter ℂ n with χ.Odd,
            χ⁻¹ (v : ZMod n) * (χ.LFunction 1)⁻¹) =
        ((∑ v : (ZMod n)ˣ, heckeD n 1 ((v : ZMod n).val : ℤ) *
          Real.sin (2 * Real.pi * (((v⁻¹ : (ZMod n)ˣ) : ZMod n).val : ℝ) / n) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [← heckeD_one_unit_eq n v, gTrigMod_unit]
      push_cast; ring
    rw [hsum_v]
    have hfold := sum_halfResidues_heckeD_mul_sin_eq hn odd_one
    have hentry := invCotangentMatrix_mul_sinRootMatrix_entry_one_one hn hsq odd_one
    simp only [Nat.sub_self, Nat.zero_div, pow_zero, pow_one,
      Nat.factorial_zero, Nat.cast_one, mul_one, one_mul] at hentry
    rw [← hentry, hfold]
    push_cast; ring
  rw [hlim_eq] at hlim
  refine hlim.congr fun K ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  by_cases hcop : Nat.Coprime m n
  · have hm_unit : IsUnit (m : ZMod n) := (ZMod.isUnit_iff_coprime m n).mpr hcop
    rw [ite_eq_left hm_unit, ite_eq_left hcop]
    dsimp only [gTrigMod]
    rw [invMod_nat_eq_zmod_inv_val hn hm_unit]
    push_cast; ring
  · have hm_nunit : ¬ IsUnit (m : ZMod n) := by rwa [ZMod.isUnit_iff_coprime]
    rw [ite_eq_right hm_nunit, ite_eq_right hcop]

/-- Conditional convergence for square-free $n \ge 3$ and $r = 1$:
$\frac{2\pi}{n} \sum_{1 \le m \le K,\, (m, n)=1} \mu(m)\frac{\sin(2\pi m^*/n)}{m} \to
\widehat{B}_{1,1}^{(1)}$. -/
theorem tendsto_sum_Icc_coprime_moebius_mul_sin_div {n : ℕ} (hn : 3 ≤ n) (hsq : Squarefree n) :
    Tendsto (fun K : ℕ ↦ (2 * Real.pi / n) *
        ∑ m ∈ Finset.Icc 1 K,
          if Nat.Coprime m n then
            (μ m : ℝ) * Real.sin (2 * Real.pi * (invMod n m : ℝ) / n) / (m : ℝ)
          else 0)
      atTop
      (𝓝 (invBernoulliMatrix n 1 ⟨1, one_mem_halfResidues hn⟩
        ⟨1, one_mem_halfResidues hn⟩ : ℝ)) := by
  have hre := (Complex.continuous_re.tendsto _).comp
    (tendsto_sum_Icc_coprime_moebius_mul_sin_div_complex hn hsq)
  rw [Complex.ofReal_re] at hre
  refine hre.congr fun K ↦ ?_
  simp only [Function.comp_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  split_ifs
  · norm_cast
  · simp

private lemma summable_coprime_moebius_mul_trig_div_pow {n r : ℕ} (hn : 3 ≤ n) (hr : 2 ≤ r)
    (trig : ℝ → ℝ) :
    Summable (fun m : ℕ ↦
      if 0 < m ∧ Nat.Coprime m n then
        (μ m : ℝ) * trig (2 * Real.pi * (invMod n m : ℝ) / n) / (m : ℝ) ^ r
      else 0) := by
  have : NeZero n := ⟨by omega⟩
  have hC := ZMod.summable_nat_coprime_mul_div_pow n hr (gTrigMod n trig)
  have hre := Complex.reCLM.summable hC
  refine hre.congr fun m ↦ ?_
  by_cases hm : 0 < m ∧ Nat.Coprime m n
  · have hunit : IsUnit (m : ZMod n) := (isUnit_zmod_iff_pos_and_coprime hn m).mpr hm
    rw [ite_eq_left hunit, ite_eq_left hm]
    dsimp only [gTrigMod]
    rw [invMod_nat_eq_zmod_inv_val hn hunit]
    norm_cast
  · have hnunit : ¬ IsUnit (m : ZMod n) := by rwa [isUnit_zmod_iff_pos_and_coprime hn m]
    simp [ite_eq_right hnunit, ite_eq_right hm]

private lemma tsum_coprime_moebius_mul_trig_div_pow_eq {n r : ℕ} [NeZero n] (hn : 3 ≤ n)
    (hr : 2 ≤ r) (trig : ℝ → ℝ)
    (hg : ∀ u : (ZMod n)ˣ,
      gTrigMod n trig (-(u : ZMod n)) = (-1 : ℂ) ^ r * gTrigMod n trig (u : ZMod n)) :
    ∑' m : ℕ, (if 0 < m ∧ Nat.Coprime m n then
        (μ m : ℝ) * trig (2 * Real.pi * (invMod n m : ℝ) / n) / (m : ℝ) ^ r
      else 0) =
      (1 / 2 : ℝ) * ∑ v : (ZMod n)ˣ, heckeD n r ((v : ZMod n).val : ℤ) *
        trig (2 * Real.pi * (((v⁻¹ : (ZMod n)ˣ) : ZMod n).val : ℝ) / n) := by
  have htsum := ZMod.tsum_nat_coprime_mul_div_pow_eq_half_sum_units n hr (gTrigMod n trig) hg
  have hC_eq :
      ((∑' m : ℕ, (if 0 < m ∧ Nat.Coprime m n then
        (μ m : ℝ) * trig (2 * Real.pi * (invMod n m : ℝ) / n) / (m : ℝ) ^ r
      else 0) : ℝ) : ℂ) =
      (((1 / 2 : ℝ) * ∑ v : (ZMod n)ˣ, heckeD n r ((v : ZMod n).val : ℤ) *
        trig (2 * Real.pi * (((v⁻¹ : (ZMod n)ˣ) : ZMod n).val : ℝ) / n) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    have hlhs : (∑' m : ℕ, ((if 0 < m ∧ Nat.Coprime m n then
          (μ m : ℝ) * trig (2 * Real.pi * (invMod n m : ℝ) / n) / (m : ℝ) ^ r
        else 0 : ℝ) : ℂ)) =
        ∑' m : ℕ, (if IsUnit (m : ZMod n) then
          (μ m : ℂ) * gTrigMod n trig (m : ZMod n) / (m : ℂ) ^ r else 0) := by
      refine tsum_congr fun m ↦ ?_
      by_cases hm : 0 < m ∧ Nat.Coprime m n
      · have hunit : IsUnit (m : ZMod n) := (isUnit_zmod_iff_pos_and_coprime hn m).mpr hm
        rw [ite_eq_left hm, ite_eq_left hunit]
        dsimp only [gTrigMod]
        rw [invMod_nat_eq_zmod_inv_val hn hunit]
        push_cast; rfl
      · have hnunit : ¬ IsUnit (m : ZMod n) := by rwa [isUnit_zmod_iff_pos_and_coprime hn m]
        rw [ite_eq_right hm, ite_eq_right hnunit, Complex.ofReal_zero]
    rw [hlhs, htsum]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← heckeD_of_two_le_unit_eq n hr v, gTrigMod_unit]
    ring
  exact Complex.ofReal_injective hC_eq

/-- Absolute convergence of $\sum_{(m, n) = 1} \mu(m) \sin(2\pi m^*/n) / m^r$ for $n \ge 3$ and
$r \ge 2$. -/
theorem summable_coprime_moebius_mul_sin_div_pow {n r : ℕ} (hn : 3 ≤ n) (hr : 2 ≤ r) :
    Summable (fun m : ℕ ↦
      if 0 < m ∧ Nat.Coprime m n then
        (μ m : ℝ) * Real.sin (2 * Real.pi * (invMod n m : ℝ) / n) / (m : ℝ) ^ r
      else 0) :=
  summable_coprime_moebius_mul_trig_div_pow hn hr Real.sin

/-- For square-free $n \ge 3$ and odd $r \ge 3$,
$(-1)^{(r-1)/2}\frac{2\pi^r}{n^r(r-1)!} \sum_{m > 0,\, (m,n)=1}
\mu(m)\frac{\sin(2\pi m^*/n)}{m^r} = \widehat{B}_{1,1}^{(r)}$. -/
theorem tsum_coprime_moebius_mul_sin_div_pow_eq {n r : ℕ} (hn : 3 ≤ n) (hsq : Squarefree n)
    (hr : 3 ≤ r) (hodd : Odd r) :
    (-1 : ℝ) ^ ((r - 1) / 2) * (2 * Real.pi ^ r / ((n : ℝ) ^ r * ((r - 1).factorial : ℝ))) *
        ∑' m : ℕ, (if 0 < m ∧ Nat.Coprime m n then
          (μ m : ℝ) * Real.sin (2 * Real.pi * (invMod n m : ℝ) / n) / (m : ℝ) ^ r
        else 0) =
      (invBernoulliMatrix n r ⟨1, one_mem_halfResidues hn⟩
        ⟨1, one_mem_halfResidues hn⟩ : ℝ) := by
  have : NeZero n := ⟨by omega⟩
  have hg : ∀ u : (ZMod n)ˣ,
      gTrigMod n Real.sin (-(u : ZMod n)) = (-1 : ℂ) ^ r * gTrigMod n Real.sin (u : ZMod n) :=
    fun u ↦ by
      rw [gTrigMod_neg_unit Real.sin u, sin_two_pi_neg_unit hn u⁻¹, Complex.ofReal_neg,
        gTrigMod_unit Real.sin u, hodd.neg_one_pow, neg_one_mul]
  rw [tsum_coprime_moebius_mul_trig_div_pow_eq hn (by omega) Real.sin hg,
    ← sum_halfResidues_heckeD_mul_sin_eq hn hodd]
  exact invCotangentMatrix_mul_sinRootMatrix_entry_one_one hn hsq hodd

/-- Absolute convergence of $\sum_{(m, n) = 1} \mu(m) \cos(2\pi m^*/n) / m^r$ for $n \ge 3$ and
$r \ge 2$. -/
theorem summable_coprime_moebius_mul_cos_div_pow {n r : ℕ} (hn : 3 ≤ n) (hr : 2 ≤ r) :
    Summable (fun m : ℕ ↦
      if 0 < m ∧ Nat.Coprime m n then
        (μ m : ℝ) * Real.cos (2 * Real.pi * (invMod n m : ℝ) / n) / (m : ℝ) ^ r
      else 0) :=
  summable_coprime_moebius_mul_trig_div_pow hn hr Real.cos

/-- For square-free $n \ge 3$ and even $r \ge 2$,
$(-1)^{r/2 - 1}\frac{2\pi^r}{n^r(r-1)!} \sum_{m > 0,\, (m,n)=1}
\mu(m)\frac{\cos(2\pi m^*/n)}{m^r} = \widehat{B}_{1,1}^{(r)}$. -/
theorem tsum_coprime_moebius_mul_cos_div_pow_eq {n r : ℕ} (hn : 3 ≤ n) (hsq : Squarefree n)
    (hr : 2 ≤ r) (heven : Even r) :
    (-1 : ℝ) ^ (r / 2 - 1) * (2 * Real.pi ^ r / ((n : ℝ) ^ r * ((r - 1).factorial : ℝ))) *
        ∑' m : ℕ, (if 0 < m ∧ Nat.Coprime m n then
          (μ m : ℝ) * Real.cos (2 * Real.pi * (invMod n m : ℝ) / n) / (m : ℝ) ^ r
        else 0) =
      (invBernoulliMatrix n r ⟨1, one_mem_halfResidues hn⟩
        ⟨1, one_mem_halfResidues hn⟩ : ℝ) := by
  have : NeZero n := ⟨by omega⟩
  have hg : ∀ u : (ZMod n)ˣ,
      gTrigMod n Real.cos (-(u : ZMod n)) = (-1 : ℂ) ^ r * gTrigMod n Real.cos (u : ZMod n) :=
    fun u ↦ by
      rw [gTrigMod_neg_unit Real.cos u, cos_two_pi_neg_unit hn u⁻¹, gTrigMod_unit Real.cos u,
        heven.neg_one_pow, one_mul]
  rw [tsum_coprime_moebius_mul_trig_div_pow_eq hn hr Real.cos hg,
    ← sum_halfResidues_heckeD_mul_cos_eq hn (by omega) heven]
  exact invCotangentMatrix_mul_cosRootMatrix_entry_one_one hn hsq hr heven

/-! ### Explicit Example (`n = 35, r = 3`) -/

private def half35List : List ℕ := [1, 2, 3, 4, 6, 8, 9, 11, 12, 13, 16, 17]

private def inv35 (k : ℕ) : ℕ :=
  match k with
  | 1 => 1 | 2 => 18 | 3 => 12 | 4 => 9 | 6 => 6 | 8 => 22
  | 9 => 4 | 11 => 16 | 12 => 3 | 13 => 27 | 16 => 11 | 17 => 33
  | _ => 0

private def b3Int (k : ℤ) : ℤ := 2 * k ^ 3 - 105 * k ^ 2 + 1225 * k

private def b35Int (j : ℕ) : ℤ :=
  -4 * (
    (((List.range' 1 34).filter (fun k ↦ k.gcd 35 == 1 && k % 35 == j % 35)).map
      (fun k : ℕ ↦ b3Int k)).sum
    - (((List.range' 1 34).filter (fun k ↦ k.gcd 35 == 5 && k % 7 == j % 7)).map
      (fun k : ℕ ↦ b3Int k)).sum
    - (((List.range' 1 34).filter (fun k ↦ k.gcd 35 == 7 && k % 5 == j % 5)).map
      (fun k : ℕ ↦ b3Int k)).sum)

private def v35Int (j : ℕ) : ℤ :=
  match j with
  | 1 => -4347647145233163511
  | 2 => 6519270975879993817
  | 3 => -18622455658188185497
  | 4 => -28399199351712663319
  | 6 => -21405841708711557161
  | 8 => 22126922999012048953
  | 9 => -15511840608869172439
  | 11 => -3535961294772545911
  | 12 => -14301718164272164153
  | 13 => 25222839067656395303
  | 16 => -28091224465889873911
  | 17 => 9765696385256968967
  | _ => 0

private def checkRow35 (j : ℕ) : ℤ :=
  (half35List.map (fun k ↦ b35Int ((j * inv35 k) % 35) * v35Int k)).sum

private lemma list_map_int_sum_cast (f : ℕ → ℤ) (l : List ℕ) :
    (l.map (fun k ↦ (f k : ℚ))).sum = ((l.map f).sum : ℚ) := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih]

private lemma bernoulli_three_eval (x : ℚ) :
    (Polynomial.bernoulli 3).eval x = x ^ 3 - 3 / 2 * x ^ 2 + 1 / 2 * x := by
  rw [Polynomial.bernoulli_def]
  simp [Finset.sum_range_succ, bernoulli_eq_bernoulli'_of_ne_one]
  ring

private lemma invMod_eq_of_lt {n k r : ℕ} (hn : 2 ≤ n) (hk : Nat.Coprime k n)
    (hr : r < n) (hmul : (k * r) % n = 1) :
    invMod n k = r := by
  have : NeZero n := ⟨by omega⟩
  have hmod := mul_invMod_modEq (n := n) (j := (k : ℤ)) hk.isCoprime
  have hmul_mod : Nat.ModEq n (k * r) 1 := by
    rw [Nat.ModEq, hmul, Nat.mod_eq_of_lt (by omega)]
  have h2 : ((k : ℕ) : ZMod n) * ((r : ℕ) : ZMod n) = 1 := by
    rw [← Nat.cast_mul, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
    exact hmul_mod
  have hinv_z : ((invMod n k : ℕ) : ZMod n) = ((r : ℕ) : ZMod n) := by
    have h1 : ((k : ℕ) : ZMod n) * ((invMod n k : ℕ) : ZMod n) = 1 := by
      simpa [← ZMod.intCast_eq_intCast_iff] using hmod
    calc ((invMod n k : ℕ) : ZMod n)
        = (((r : ℕ) : ZMod n) * ((k : ℕ) : ZMod n)) * ((invMod n k : ℕ) : ZMod n) := by
          rw [mul_comm ((r : ℕ) : ZMod n), h2, one_mul]
      _ = ((r : ℕ) : ZMod n) * (((k : ℕ) : ZMod n) * ((invMod n k : ℕ) : ZMod n)) := by ring
      _ = ((r : ℕ) : ZMod n) := by rw [h1, mul_one]
  have hlt : invMod n k < n := by
    by_contra hge
    have heq : invMod n k = n := by have := (invMod_mem_Icc (n := n) k).2; omega
    rw [heq, ZMod.natCast_self] at hinv_z
    rw [← hinv_z, mul_zero] at h2
    have : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr (by omega)
    exact zero_ne_one h2
  rw [← ZMod.val_natCast_of_lt hlt, hinv_z, ZMod.val_natCast_of_lt hr]

private lemma sum_filter_Icc34_eq_list_sum (d m j : ℕ) :
    (∑ k ∈ (Finset.Icc 1 34).filter (fun k ↦ Nat.gcd k 35 = d ∧ (k : ℤ) ≡ (j : ℤ) [ZMOD m]),
        (b3Int k : ℚ)) =
      ((((List.range' 1 34).filter (fun k ↦ k.gcd 35 == d && k % m == j % m)).map
        (fun k : ℕ ↦ b3Int k)).sum : ℚ) := by
  have hIcc : Finset.Icc 1 34 = (List.range' 1 34).toFinset := by decide
  have hnodup : (List.range' 1 34).Nodup := List.nodup_range'
  let P : ℕ → Bool := fun k ↦ k.gcd 35 == d && k % m == j % m
  have hfilt : ((List.range' 1 34).toFinset).filter
        (fun k ↦ Nat.gcd k 35 = d ∧ (k : ℤ) ≡ (j : ℤ) [ZMOD m]) =
      ((List.range' 1 34).filter P).toFinset := by
    ext k
    simp only [Finset.mem_filter, List.mem_toFinset, List.mem_filter, P, Bool.and_eq_true,
      beq_iff_eq, Int.natCast_modEq_iff]
    rfl
  rw [hIcc, hfilt, List.sum_toFinset _ (hnodup.filter P)]
  exact list_map_int_sum_cast (fun k : ℕ ↦ b3Int k) ((List.range' 1 34).filter P)

private lemma bernoulliTildeCoeff_35_3_eq (j : ℕ) :
    bernoulliTildeCoeff 35 3 j = (b35Int j : ℚ) / 105 := by
  have hdiv35 : (35 : ℕ).divisors = {1, 5, 7, 35} := by decide
  have hmu1 : (μ 1 : ℚ) = 1 := by simp
  have hmu5 : (μ 5 : ℚ) = -1 := by
    rw [ArithmeticFunction.moebius_apply_prime (by decide : Nat.Prime 5)]
    norm_num
  have hmu7 : (μ 7 : ℚ) = -1 := by
    rw [ArithmeticFunction.moebius_apply_prime (by decide : Nat.Prime 7)]
    norm_num
  have h35_empty : (Finset.Icc 1 34).filter
      (fun k ↦ Nat.gcd k 35 = 35 ∧ (k : ℤ) ≡ (j : ℤ) [ZMOD (35 / 35 : ℕ)]) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro k hk ⟨hgcd, _⟩
    have hle : 35 ≤ k := Nat.le_of_dvd (Finset.mem_Icc.mp hk).1 (hgcd ▸ Nat.gcd_dvd_left k 35)
    have hle34 := (Finset.mem_Icc.mp hk).2
    omega
  have hb_eval (k : ℕ) :
      (Polynomial.bernoulli 3).eval ((k : ℚ) / ((35 : ℕ) : ℚ)) =
        (b3Int k : ℚ) * (2 * 35 ^ 3 : ℚ)⁻¹ := by
    rw [Nat.cast_ofNat, bernoulli_three_eval]
    dsimp only [b3Int]
    push_cast
    ring
  rw [bernoulliTildeCoeff_def, bernoulliBound_def, ite_eq_left (by decide : Odd 3), hdiv35]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [hmu1, hmu5, hmu7, h35_empty, Finset.sum_empty, mul_zero, add_zero]
  simp only [hb_eval, ← Finset.sum_mul]
  rw [show (35 / 1 : ℕ) = 35 from rfl, show (35 / 5 : ℕ) = 7 from rfl,
    show (35 / 7 : ℕ) = 5 from rfl]
  rw [sum_filter_Icc34_eq_list_sum 1 35 j, sum_filter_Icc34_eq_list_sum 5 7 j,
    sum_filter_Icc34_eq_list_sum 7 5 j]
  dsimp only [b35Int]
  push_cast
  ring

private lemma modRep_35_mul_invMod {j k : ℕ} (hj : Nat.Coprime j 35) (hk : Nat.Coprime k 35)
    (hr : inv35 k < 35) (hmul : (k * inv35 k) % 35 = 1) :
    modRep 35 ((j : ℤ) * (invMod 35 k : ℤ)) = (j * inv35 k) % 35 := by
  have hinv_k : invMod 35 k = inv35 k := invMod_eq_of_lt (by decide) hk hr hmul
  have hnz : ((j * inv35 k : ℕ) : ZMod 35) ≠ 0 := by
    intro h0
    have h1 := congrArg (· * ((k : ℕ) : ZMod 35)) h0
    rw [zero_mul] at h1
    have hkr : ((inv35 k : ℕ) : ZMod 35) * ((k : ℕ) : ZMod 35) = 1 := by
      rw [← Nat.cast_mul, mul_comm, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
      rw [Nat.ModEq, hmul, Nat.mod_eq_of_lt (by decide)]
    have hmul1 : ((j : ℕ) : ZMod 35) = 0 := by
      calc ((j : ℕ) : ZMod 35)
          = ((j : ℕ) : ZMod 35) * 1 := (mul_one _).symm
        _ = ((j : ℕ) : ZMod 35) * (((inv35 k : ℕ) : ZMod 35) * ((k : ℕ) : ZMod 35)) := by
              rw [hkr]
        _ = ((j * inv35 k : ℕ) : ZMod 35) * ((k : ℕ) : ZMod 35) := by
              rw [Nat.cast_mul]; ring
        _ = 0 := h1
    have hdvd : 35 ∣ j := (ZMod.natCast_eq_zero_iff j 35).mp hmul1
    have hcop : Nat.gcd j 35 = 35 := Nat.gcd_eq_right hdvd
    rw [hj.gcd_eq_one] at hcop
    omega
  have hrem_lt : (j * inv35 k) % 35 < 35 := Nat.mod_lt _ (by decide)
  have hrep_z : ((modRep 35 ((j : ℤ) * (invMod 35 k : ℤ)) : ℕ) : ZMod 35) =
      (((j * inv35 k) % 35 : ℕ) : ZMod 35) := by
    rw [natCast_modRep_zmod, hinv_k]
    push_cast
    rw [← Nat.cast_mul, ZMod.natCast_mod]
  have hrep_lt : modRep 35 ((j : ℤ) * (invMod 35 k : ℤ)) < 35 := by
    by_contra hge
    have heq : modRep 35 ((j : ℤ) * (invMod 35 k : ℤ)) = 35 := by
      have := (modRep_mem_Icc (n := 35) ((j : ℤ) * (invMod 35 k : ℤ))).2
      omega
    rw [heq, ZMod.natCast_self, ZMod.natCast_mod] at hrep_z
    exact hnz hrep_z.symm
  rw [← ZMod.val_natCast_of_lt hrep_lt, hrep_z, ZMod.val_natCast_of_lt hrem_lt]

/-- Explicit entry evaluation for $n = 35, r = 3$:
$\widehat{B}_{1,1}^{(3)} = -\frac{4347647145233163511}{36746725032952512514560}$. -/
theorem invBernoulliMatrix_35_3_entry_one_one :
    invBernoulliMatrix 35 3 ⟨1, one_mem_halfResidues (by decide)⟩
      ⟨1, one_mem_halfResidues (by decide)⟩ =
      -4347647145233163511 / 36746725032952512514560 := by
  have hsq35 : Squarefree 35 :=
    (Nat.squarefree_mul (by decide : Nat.Coprime 5 7)).mpr
      ⟨(by decide : Nat.Prime 5).squarefree, (by decide : Nat.Prime 7).squarefree⟩
  have hR35 : halfResidues 35 = half35List.toFinset := by decide
  have hnodup : half35List.Nodup := by decide
  have hmem_iff (x : ℕ) : x ∈ halfResidues 35 → x ∈ half35List := fun hx ↦
    List.mem_toFinset.mp ((Finset.ext_iff.mp hR35 x).mp hx)
  have hsum_R (g : ℕ → ℚ) : ∑ k ∈ halfResidues 35, g k = (half35List.map g).sum := by
    rw [hR35, List.sum_toFinset _ hnodup]
  have hinv_all : half35List.all (fun k ↦
      decide (Nat.Coprime k 35 ∧ inv35 k < 35 ∧ (k * inv35 k) % 35 = 1)) = true := by
    decide
  have hrows : half35List.all (fun j ↦
      decide (checkRow35 j = if j = 1 then 105 * 36746725032952512514560 else 0)) = true := by
    decide
  let v : halfResidues 35 → ℚ := fun j ↦ (v35Int j.1 : ℚ) / 36746725032952512514560
  have hv : (bernoulliMatrix 35 3) *ᵥ v =
      Pi.single ⟨1, one_mem_halfResidues (by decide)⟩ 1 := by
    ext j
    have hj_mem : j.1 ∈ half35List := hmem_iff j.1 j.2
    have hj_spec := of_decide_eq_true (List.all_eq_true.mp hinv_all j.1 hj_mem)
    rw [Matrix.mulVec, dotProduct]
    have hterm (k : halfResidues 35) :
        bernoulliMatrix 35 3 j k * v k =
          ((b35Int ((j.1 * inv35 k.1) % 35) * v35Int k.1 : ℤ) : ℚ) /
            (105 * 36746725032952512514560) := by
      have hk_mem : k.1 ∈ half35List := hmem_iff k.1 k.2
      have hk_spec := of_decide_eq_true (List.all_eq_true.mp hinv_all k.1 hk_mem)
      have hmod := modRep_35_mul_invMod hj_spec.1 hk_spec.1 hk_spec.2.1 hk_spec.2.2
      rw [bernoulliMatrix_def, Matrix.of_apply, hmod, bernoulliTildeCoeff_35_3_eq]
      dsimp only [v]
      push_cast; ring
    simp_rw [hterm, ← Finset.sum_div]
    rw [Finset.sum_coe_sort (halfResidues 35)
      (fun k ↦ ((b35Int ((j.1 * inv35 k) % 35) * v35Int k : ℤ) : ℚ)),
      hsum_R, list_map_int_sum_cast]
    have hrow_j := of_decide_eq_true (List.all_eq_true.mp hrows j.1 hj_mem)
    change (((checkRow35 j.1 : ℤ) : ℚ) / (105 * 36746725032952512514560)) = _
    rw [hrow_j]
    by_cases hj1 : j = ⟨1, one_mem_halfResidues (by decide)⟩
    · subst hj1
      norm_num
    · have hj1' : j.1 ≠ 1 := fun h ↦ hj1 (Subtype.ext h)
      rw [ite_eq_right hj1', Pi.single_apply, ite_eq_right hj1]
      simp
  rw [invBernoulliMatrix_col_eq_of_mulVec (by decide) hsq35 (by decide)
    ⟨1, one_mem_halfResidues (by decide)⟩ v hv ⟨1, one_mem_halfResidues (by decide)⟩]
  dsimp only [v, v35Int]
  norm_num

/-- Explicit Möbius-sine series evaluation for $n = 35, r = 3$:
$-\frac{\pi^3}{35^3} \sum_{m > 0,\, (m, 35) = 1} \mu(m) \frac{\sin(2\pi m^* / 35)}{m^3} =
-\frac{4347647145233163511}{36746725032952512514560}$. -/
theorem tsum_coprime_moebius_mul_sin_div_cube_35 :
    (-Real.pi ^ 3 / (35 : ℝ) ^ 3) *
        ∑' m : ℕ, (if 0 < m ∧ Nat.Coprime m 35 then
          (μ m : ℝ) * Real.sin (2 * Real.pi * (invMod 35 m : ℝ) / 35) / (m : ℝ) ^ 3
        else 0) =
      -4347647145233163511 / 36746725032952512514560 := by
  have hsq35 : Squarefree 35 :=
    (Nat.squarefree_mul (by decide : Nat.Coprime 5 7)).mpr
      ⟨(by decide : Nat.Prime 5).squarefree, (by decide : Nat.Prime 7).squarefree⟩
  have h54 := tsum_coprime_moebius_mul_sin_div_pow_eq (n := 35) (r := 3)
    (by decide) hsq35 (by decide) (by decide)
  rw [invBernoulliMatrix_35_3_entry_one_one] at h54
  have hpref : (-1 : ℝ) ^ ((3 - 1) / 2) *
        (2 * Real.pi ^ 3 / ((35 : ℝ) ^ 3 * ((3 - 1).factorial : ℝ))) =
      -Real.pi ^ 3 / (35 : ℝ) ^ 3 := by
    norm_num [Nat.factorial]
    ring
  rw [← hpref]
  simpa using h54

end Papers.arxiv_2503_01349
