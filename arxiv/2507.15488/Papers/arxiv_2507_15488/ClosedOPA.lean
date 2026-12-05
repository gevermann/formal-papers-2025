module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramón Orive, Joaquín Sánchez-Lara,
   Daniel Seco, "Optimal polynomial approximants and orthogonal polynomials on the unit circle.
   An electrostatic approach", arXiv:2507.15488, https://arxiv.org/abs/2507.15488. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_15488.InversionEquilibrium
public import TauCeti.Analysis.Contour.Winding.Number.Circle.Basic
public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Closed Formula for Polynomial OPAs and Second-Kind Cauchy Integrals

Formalizes Section 4 (`\label{closedopa}`, Remark 4.1(a)–(c), `\eqref{ExprOPUC}`,
`\label{CorFun2kind}`) and Section 4.2 of `arXiv:2507.15488`:
* **Toeplitz bridge**: `coeff_mul_circleStar_eq_inner`, `inner_polyToHardy_X_pow_eq_coeff`,
  `inner_polyToHardy_X_pow_succ`.
* **Theorem 4.2 & Remark 4.1**: `closedOPA_linear_system`, `isOPA_iff_coeff_mul_circleStar`,
  `closedOPA_eq`, `closedOPA`, `closedOPA_coeff_unique`, `closedOPA_unique`,
  `closedOPA_unique_of_degree_eq`, `closedOPA_real_coeff`, `closedOPA_real_selfStar`,
  `isOPA_eq_zero_of_eval_zero`, `isOPA_inv_eval_zero_mul`.
* **Reversed OPA & second-kind integral**: `opaRev`, `opaRev_mul_f_mul_circleStar_eq`,
  `secondKindCirclePoly`, `corFun2kind`, `closedOPA_witness_one_sub_X`.

## Source correspondence & errata
`Labuena.tex` (L490–538, L671–685). `\eqref{ExprOPUC}` and
`\label{CorFun2kind}` hold for `opaRev μ 1 n = circleStar n (opaPoly μ 1 n)` (`A_n φ_n` in
`\eqref{reversed}`), and `\label{CorFun2kind}` inherits `f(0) = 1` so `u_j` are defined.
-/

public section
noncomputable section

open Finset MeasureTheory Polynomial
open scoped ComplexConjugate

namespace Papers.arxiv_2507_15488

/-! ### Polynomial Inner-Product Toeplitz and Coefficient Bridge -/

private lemma sphere_ne_zero {ζ : ℂ} (hζ : ζ ∈ Metric.sphere (0 : ℂ) 1) : ζ ≠ 0 := by
  rw [Metric.mem_sphere, dist_zero_right] at hζ
  exact norm_ne_zero_iff.mp (by rw [hζ]; exact one_ne_zero)

private lemma sphere_conj_eq_inv {ζ : ℂ} (hζ : ζ ∈ Metric.sphere (0 : ℂ) 1) :
    starRingEnd ℂ ζ = ζ⁻¹ := by
  rw [Metric.mem_sphere, dist_zero_right] at hζ
  rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hζ]; simp

private lemma eval_circleStar_sphere {d : ℕ} {f : ℂ[X]}
    (hf : f.degree ≤ (d : WithBot ℕ)) {ζ : ℂ} (hζ : ζ ∈ Metric.sphere (0 : ℂ) 1) :
    (circleStar d f).eval ζ = ζ ^ d * starRingEnd ℂ (f.eval ζ) := by
  rw [eval_circleStar_eq_pow_mul_conj_eval d hf (sphere_ne_zero hζ),
    sphere_conj_eq_inv hζ, inv_inv]

private lemma circleIntegrable_const_mul_sub_zpow (c : ℂ) (k : ℤ) :
    CircleIntegrable (fun t : ℂ ↦ c * (t - 0) ^ k) 0 1 :=
  (continuous_const.mul ((continuous_circleMap 0 1).sub continuous_const |>.zpow₀ k
    fun _ ↦ by simp)).intervalIntegrable 0 (2 * Real.pi)

private lemma circleAverage_zpow_term (c : ℂ) (e : ℤ) :
    Real.circleAverage (fun ζ : ℂ ↦ c * (ζ - 0) ^ e) 0 1 = if e = 0 then c else 0 := by
  change Real.circleAverage (c • fun ζ : ℂ ↦ (ζ - 0) ^ e) 0 1 = _
  rw [Real.circleAverage_smul, TauCeti.circleAverage_sub_zpow, smul_eq_mul]; split_ifs <;> simp

private lemma poly_eq_sum_range {P : ℂ[X]} {m : ℕ} (hdeg : P.degree ≤ (m : WithBot ℕ)) :
    P = ∑ k ∈ Finset.range (m + 1), C (P.coeff k) * X ^ k := by
  ext r; simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_iff]
  split_ifs with hr
  · rfl
  · exact coeff_eq_zero_of_degree_lt (lt_of_le_of_lt hdeg (by exact_mod_cast Nat.lt_of_not_le hr))

private lemma circleAverage_eval_mul_zpow_neg (Q : ℂ[X]) (m : ℕ) :
    Real.circleAverage (fun ζ : ℂ ↦ Q.eval ζ * (ζ - 0) ^ (-(m : ℤ))) 0 1 = Q.coeff m := by
  have heq : Set.EqOn (fun ζ : ℂ ↦ Q.eval ζ * (ζ - 0) ^ (-(m : ℤ)))
      (fun ζ : ℂ ↦ ∑ k ∈ Finset.range (Q.natDegree + 1),
        Q.coeff k * (ζ - 0) ^ ((k : ℤ) - (m : ℤ))) (Metric.sphere (0 : ℂ) |1|) := by
    intro ζ hζ; rw [abs_one] at hζ; dsimp only
    conv_lhs =>
      rw [poly_eq_sum_range (P := Q) degree_le_natDegree, eval_finsetSum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [eval_mul, eval_C, eval_pow, eval_X]
    rw [mul_assoc, ← zpow_natCast, sub_zero, ← zpow_add₀ (sphere_ne_zero hζ), sub_eq_add_neg]
  rw [Real.circleAverage_congr_sphere heq, Real.circleAverage_fun_sum
    fun k _ ↦ circleIntegrable_const_mul_sub_zpow (Q.coeff k) ((k : ℤ) - (m : ℤ))]
  simp only [circleAverage_zpow_term, sub_eq_zero, Int.natCast_inj, Finset.sum_ite_eq',
    Finset.mem_range]
  split_ifs with hm
  · rfl
  · exact (coeff_eq_zero_of_natDegree_lt (Nat.lt_of_succ_le (not_lt.mp hm))).symm

/-- Coefficient-inner-product identity on `∂𝔻`: when `f.degree ≤ d`,
`(p * f * circleStar d f).coeff (d + j)` equals
`inner ℂ (polyToHardy (f * X ^ j)) (polyToHardy (f * p))`. -/
theorem coeff_mul_circleStar_eq_inner {d : ℕ} {f : ℂ[X]}
    (hf : f.degree ≤ (d : WithBot ℕ)) (p : ℂ[X]) (j : ℕ) :
    (p * f * circleStar d f).coeff (d + j) =
      inner ℂ (polyToHardy (f * X ^ j)) (polyToHardy (f * p)) := by
  rw [inner_polyToHardy_eq_circlePolyInner, circlePolyInner_def]
  have havg := TauCeti.integral_circleDensityMeasure (E := ℂ) (φ := fun _ ↦ (1 : ℝ))
    continuous_const.aestronglyMeasurable (fun _ _ ↦ zero_le_one)
    (fun ζ ↦ (f * p).eval ζ * starRingEnd ℂ ((f * X ^ j).eval ζ))
  simp only [Complex.real_smul, Complex.ofReal_one, one_mul] at havg; rw [havg]
  have heq : Set.EqOn (fun ζ : ℂ ↦ (f * p).eval ζ * starRingEnd ℂ ((f * X ^ j).eval ζ))
      (fun ζ : ℂ ↦ (p * f * circleStar d f).eval ζ * (ζ - 0) ^ (-((d + j : ℕ) : ℤ)))
      (Metric.sphere (0 : ℂ) |1|) := fun ζ hζ ↦ by
    rw [abs_one] at hζ; dsimp only
    simp only [eval_mul, eval_pow, eval_X, map_mul, map_pow, sphere_conj_eq_inv hζ, inv_pow,
      eval_circleStar_sphere hf hζ, sub_zero, zpow_neg, zpow_natCast, pow_add, mul_inv]
    field_simp [pow_ne_zero d (sphere_ne_zero hζ)]
  rw [Real.circleAverage_congr_sphere heq, circleAverage_eval_mul_zpow_neg]

/-- Toeplitz moment entry formula (`\eqref{system}` / Section 4.2): when `f.degree ≤ d`,
`inner ℂ (polyToHardy (f * X ^ j)) (polyToHardy (f * X ^ k))` equals
`(f * circleStar d f).coeff (d + j - k)` when `k ≤ d + j` and `0` otherwise. -/
theorem inner_polyToHardy_X_pow_eq_coeff {d : ℕ} {f : ℂ[X]}
    (hf : f.degree ≤ (d : WithBot ℕ)) (j k : ℕ) :
    inner ℂ (polyToHardy (f * X ^ j)) (polyToHardy (f * X ^ k)) =
      if k ≤ d + j then (f * circleStar d f).coeff (d + j - k) else 0 := by
  rw [← coeff_mul_circleStar_eq_inner hf (X ^ k) j,
    show X ^ k * f * circleStar d f = f * circleStar d f * X ^ k by ring, coeff_mul_X_pow']

/-- Shift invariance of the polynomial Gram matrix in `TauCeti.HardySpace` (Toeplitz property). -/
theorem inner_polyToHardy_X_pow_succ (f : ℂ[X]) (j k : ℕ) :
    inner ℂ (polyToHardy (f * X ^ (j + 1))) (polyToHardy (f * X ^ (k + 1))) =
      inner ℂ (polyToHardy (f * X ^ j)) (polyToHardy (f * X ^ k)) := by
  rw [inner_polyToHardy_mul_eq_circlePolyInner, inner_polyToHardy_mul_eq_circlePolyInner,
    pow_succ', pow_succ', circlePolyInner_X_mul]

/-! ### Closed-Form OPA Formula (Theorem 4.2 and Remark 4.1) -/

/-- Toeplitz linear system characterizing the coefficients of the `n`-th OPA `p_n` to `1 / f`. -/
theorem closedOPA_linear_system {f p_n : ℂ[X]} {n : ℕ}
    (hp : IsOPA (polyToHardy.comp (LinearMap.mulLeft ℂ f)) n p_n) {j : ℕ} (hj : j ≤ n) :
    ∑ k ∈ Finset.range (n + 1),
        p_n.coeff k * inner ℂ (polyToHardy (f * X ^ j)) (polyToHardy (f * X ^ k)) =
      if j = 0 then starRingEnd ℂ (f.eval 0) else 0 := by
  have hp_orth := ((isOPA_iff_orthog _ n p_n).mp hp).2 j hj
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, inner_sub_left, sub_eq_zero,
    inner_hardyBasis_zero_polyToHardy_mul_X_pow] at hp_orth
  have hconj := congrArg (starRingEnd ℂ) hp_orth; rw [inner_conj_symm] at hconj
  have hfp : polyToHardy (f * p_n) =
      ∑ k ∈ Finset.range (n + 1), p_n.coeff k • polyToHardy (f * X ^ k) := by
    conv_lhs =>
      rw [poly_eq_sum_range ((isOPA_iff_orthog _ n p_n).mp hp).1, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← mul_assoc, mul_comm f (C (p_n.coeff k)), mul_assoc, ← smul_eq_C_mul, map_smul]
  have hsmul (k : ℕ) := inner_smul_right (𝕜 := ℂ) (polyToHardy (f * X ^ j))
    (polyToHardy (f * X ^ k)) (p_n.coeff k)
  rw [hfp, inner_sum] at hconj; simp only [hsmul] at hconj; rw [← hconj]; split_ifs <;> simp

/-- Characterization of `IsOPA` when `f.degree ≤ d` and `f(0) = 1`. -/
theorem isOPA_iff_coeff_mul_circleStar {d n : ℕ} {f p_n : ℂ[X]}
    (hfdeg : f.degree ≤ (d : WithBot ℕ)) (hf0 : f.eval 0 = 1) :
    IsOPA (polyToHardy.comp (LinearMap.mulLeft ℂ f)) n p_n ↔
      p_n.degree ≤ (n : WithBot ℕ) ∧ (p_n * f * circleStar d f).coeff d = 1 ∧
        ∀ j, 1 ≤ j → j ≤ n → (p_n * f * circleStar d f).coeff (d + j) = 0 := by
  rw [isOPA_iff_orthog]; constructor
  · rintro ⟨hpdeg, horth⟩
    have hcoeff : ∀ j ≤ n, (p_n * f * circleStar d f).coeff (d + j) =
        if j = 0 then 1 else 0 := fun j hj ↦ by
      have h := horth j hj
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, inner_sub_left, sub_eq_zero,
        inner_hardyBasis_zero_polyToHardy_mul_X_pow] at h
      have hconj := congrArg (starRingEnd ℂ) h; rw [inner_conj_symm] at hconj
      rw [coeff_mul_circleStar_eq_inner hfdeg p_n j, ← hconj]; split_ifs <;> simp [hf0]
    exact ⟨hpdeg, by simpa using hcoeff 0 (Nat.zero_le n),
      fun j hj1 hjn ↦ by simpa [show j ≠ 0 by omega] using hcoeff j hjn⟩
  · rintro ⟨hpdeg, hd, hmid⟩; refine ⟨hpdeg, fun j hj ↦ ?_⟩
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, inner_sub_left, sub_eq_zero]
    have hconj : inner ℂ (polyToHardy (f * X ^ j)) (polyToHardy (f * p_n)) =
        starRingEnd ℂ (inner ℂ (TauCeti.hardyBasis 0) (polyToHardy (f * X ^ j))) := by
      rw [← coeff_mul_circleStar_eq_inner hfdeg p_n j,
        inner_hardyBasis_zero_polyToHardy_mul_X_pow]
      rcases eq_or_ne j 0 with rfl | hj0
      · simp [hd, hf0]
      · simp [hj0, hmid j (Nat.pos_of_ne_zero hj0) hj]
    have hsym := congrArg (starRingEnd ℂ) hconj
    rw [inner_conj_symm, starRingEnd_self_apply] at hsym; exact hsym.symm

private lemma coeff_closed_rhs (d n k : ℕ) (u : ℕ → ℂ) :
    (X ^ d + (∑ i ∈ Finset.range d, C (u i) * X ^ i) +
        ∑ j ∈ Finset.Icc (n + d + 1) (n + 2 * d), C (u j) * X ^ j).coeff k =
      (if k = d then 1 else 0) + (if k < d then u k else 0) +
        (if n + d + 1 ≤ k ∧ k ≤ n + 2 * d then u k else 0) := by
  simp only [coeff_add, coeff_X_pow, finsetSum_coeff, coeff_C_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_range, Finset.mem_Icc]

private lemma poly_split_middle_zero {d n : ℕ} {Q : ℂ[X]}
    (hdeg : Q.degree ≤ ((n + 2 * d : ℕ) : WithBot ℕ)) (hd : Q.coeff d = 1)
    (hmid : ∀ k, d + 1 ≤ k → k ≤ n + d → Q.coeff k = 0) :
    Q = X ^ d + (∑ i ∈ Finset.range d, C (Q.coeff i) * X ^ i) +
      ∑ j ∈ Finset.Icc (n + d + 1) (n + 2 * d), C (Q.coeff j) * X ^ j := by
  ext k; rw [coeff_closed_rhs]
  by_cases hlt : k < d
  · rw [ite_eq_right (by omega), ite_eq_left hlt, ite_eq_right (fun ⟨h, _⟩ ↦ by omega)]; ring
  · by_cases heq : k = d
    · rw [ite_eq_left heq, ite_eq_right hlt, ite_eq_right (fun ⟨h, _⟩ ↦ by omega)]; simp [heq, hd]
    · by_cases hhi : n + d + 1 ≤ k ∧ k ≤ n + 2 * d
      · rw [ite_eq_right heq, ite_eq_right hlt, ite_eq_left hhi]; ring
      · rw [ite_eq_right heq, ite_eq_right hlt, ite_eq_right hhi, add_zero, add_zero]
        by_cases hkn : k ≤ n + d
        · exact hmid k (by omega) hkn
        · exact coeff_eq_zero_of_degree_lt
            (lt_of_le_of_lt hdeg (by exact_mod_cast (by omega : n + 2 * d < k)))

/-- Explicit closed-form expansion for `p_n * f * circleStar d f` when `p_n` is an OPA to
`1 / f` with `f.degree ≤ d` and `f(0) = 1`. -/
theorem closedOPA_eq {d n : ℕ} {f p_n : ℂ[X]}
    (hfdeg : f.degree ≤ (d : WithBot ℕ)) (hf0 : f.eval 0 = 1)
    (hp : IsOPA (polyToHardy.comp (LinearMap.mulLeft ℂ f)) n p_n) :
    p_n * f * circleStar d f =
      X ^ d + (∑ i ∈ Finset.range d, C ((p_n * f * circleStar d f).coeff i) * X ^ i) +
        ∑ j ∈ Finset.Icc (n + d + 1) (n + 2 * d),
          C ((p_n * f * circleStar d f).coeff j) * X ^ j := by
  have hchar := (isOPA_iff_coeff_mul_circleStar hfdeg hf0).mp hp
  have hdeg : (p_n * f * circleStar d f).degree ≤ ((n + 2 * d : ℕ) : WithBot ℕ) :=
    (by norm_cast; omega : (n : WithBot ℕ) + (d : WithBot ℕ) + (d : WithBot ℕ) =
        ((n + 2 * d : ℕ) : WithBot ℕ)) ▸ (degree_mul_le _ _).trans (add_le_add
      ((degree_mul_le _ _).trans (add_le_add hchar.1 hfdeg)) (degree_circleStar_le d f))
  refine poly_split_middle_zero hdeg hchar.2.1 fun k hk1 hk2 ↦ ?_
  rw [show k = d + (k - d) by omega]; exact hchar.2.2 (k - d) (by omega) (by omega)

/-- Theorem 4.2 (`\label{closedopa}`): if `d, n : ℕ`, `f.degree ≤ d`, `f(0) = 1`, and `p_n`
is an OPA of degree `≤ n` to `1 / f`, then there exist `u : ℕ → ℂ` such that
`p_n * f * circleStar d f = X ^ d + ∑_{i<d} u_i X^i + ∑_{j=n+d+1}^{n+2d} u_j X^j`. -/
theorem closedOPA {d n : ℕ} {f p_n : ℂ[X]}
    (hfdeg : f.degree ≤ (d : WithBot ℕ)) (hf0 : f.eval 0 = 1)
    (hp : IsOPA (polyToHardy.comp (LinearMap.mulLeft ℂ f)) n p_n) :
    ∃ u : ℕ → ℂ, p_n * f * circleStar d f = X ^ d + (∑ i ∈ Finset.range d, C (u i) * X ^ i) +
        ∑ j ∈ Finset.Icc (n + d + 1) (n + 2 * d), C (u j) * X ^ j :=
  ⟨_, closedOPA_eq hfdeg hf0 hp⟩

/-- Remark 4.1(a) (coefficient extraction): any `u` realizing the closed-form identity for
`p * f * circleStar d f` agrees with `(p * f * circleStar d f).coeff`. -/
theorem closedOPA_coeff_unique {d n : ℕ} {f p : ℂ[X]} {u : ℕ → ℂ}
    (h : p * f * circleStar d f = X ^ d + (∑ i ∈ Finset.range d, C (u i) * X ^ i) +
        ∑ j ∈ Finset.Icc (n + d + 1) (n + 2 * d), C (u j) * X ^ j) :
    (∀ i < d, u i = (p * f * circleStar d f).coeff i) ∧
      (∀ j ∈ Finset.Icc (n + d + 1) (n + 2 * d), u j = (p * f * circleStar d f).coeff j) := by
  refine ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩
  · have hc := congrArg (fun q : ℂ[X] ↦ q.coeff i) h
    rw [coeff_closed_rhs, ite_eq_right (by omega), ite_eq_left hi,
      ite_eq_right (fun ⟨h, _⟩ ↦ by omega)] at hc; simpa using hc.symm
  · have hc := congrArg (fun q : ℂ[X] ↦ q.coeff j) h; have hj' := Finset.mem_Icc.mp hj
    rw [coeff_closed_rhs, ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left hj'] at hc; simpa using hc.symm

private lemma isOPA_of_mul_closed_rhs {d n : ℕ} {f p : ℂ[X]} {u : ℕ → ℂ}
    (hfdeg : f.degree ≤ (d : WithBot ℕ)) (hf0 : f.eval 0 = 1)
    (hpdeg : p.degree ≤ (n : WithBot ℕ))
    (hp : p * f * circleStar d f = X ^ d + (∑ i ∈ Finset.range d, C (u i) * X ^ i) +
        ∑ j ∈ Finset.Icc (n + d + 1) (n + 2 * d), C (u j) * X ^ j) :
    IsOPA (polyToHardy.comp (LinearMap.mulLeft ℂ f)) n p := by
  rw [isOPA_iff_coeff_mul_circleStar hfdeg hf0]; refine ⟨hpdeg, ?_, fun j hj1 hjn ↦ ?_⟩
  · have hc := congrArg (fun r : ℂ[X] ↦ r.coeff d) hp
    rw [coeff_closed_rhs, ite_eq_left rfl, ite_eq_right (lt_irrefl d),
      ite_eq_right (fun ⟨h, _⟩ ↦ by omega)] at hc; simpa using hc
  · have hc := congrArg (fun r : ℂ[X] ↦ r.coeff (d + j)) hp
    rw [coeff_closed_rhs, ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (fun ⟨h, _⟩ ↦ by omega)] at hc; simpa using hc

/-- Remark 4.1(a) (uniqueness of `(p, u)`): when `f.degree ≤ d` and `f(0) = 1`, any two
degree-`≤ n` solutions `(p, u)` and `(q, v)` agree on `p = q` and `(u_i, u_j)`. -/
theorem closedOPA_unique {d n : ℕ} {f p q : ℂ[X]} {u v : ℕ → ℂ}
    (hfdeg : f.degree ≤ (d : WithBot ℕ)) (hf0 : f.eval 0 = 1)
    (hpdeg : p.degree ≤ (n : WithBot ℕ)) (hqdeg : q.degree ≤ (n : WithBot ℕ))
    (hp : p * f * circleStar d f = X ^ d + (∑ i ∈ Finset.range d, C (u i) * X ^ i) +
        ∑ j ∈ Finset.Icc (n + d + 1) (n + 2 * d), C (u j) * X ^ j)
    (hq : q * f * circleStar d f = X ^ d + (∑ i ∈ Finset.range d, C (v i) * X ^ i) +
        ∑ j ∈ Finset.Icc (n + d + 1) (n + 2 * d), C (v j) * X ^ j) :
    p = q ∧ (∀ i < d, u i = v i) ∧
      (∀ j ∈ Finset.Icc (n + d + 1) (n + 2 * d), u j = v j) := by
  have hpq : p = q := isOPA_unique _ (polyToHardy_mulLeft_injective (fun h ↦ by simp [h] at hf0))
    (isOPA_of_mul_closed_rhs hfdeg hf0 hpdeg hp) (isOPA_of_mul_closed_rhs hfdeg hf0 hqdeg hq)
  subst hpq; have hu := closedOPA_coeff_unique hp; have hv := closedOPA_coeff_unique hq
  exact ⟨rfl, fun i hi ↦ (hu.1 i hi).trans (hv.1 i hi).symm,
    fun j hj ↦ (hu.2 j hj).trans (hv.2 j hj).symm⟩

private lemma degree_le_of_mul_closed_rhs {d n : ℕ} {f p : ℂ[X]} {u : ℕ → ℂ}
    (hfdeg : f.degree = (d : WithBot ℕ)) (hf0 : f.eval 0 = 1)
    (hp : p * f * circleStar d f = X ^ d + (∑ i ∈ Finset.range d, C (u i) * X ^ i) +
        ∑ j ∈ Finset.Icc (n + d + 1) (n + 2 * d), C (u j) * X ^ j) :
    p.degree ≤ (n : WithBot ℕ) := by
  by_cases hp0 : p = 0
  · simp [hp0]
  · have hcs_deg : (circleStar d f).degree = (d : WithBot ℕ) :=
      le_antisymm (degree_circleStar_le d f) (le_degree_of_ne_zero (by
        rw [coeff_circleStar_self, coeff_zero_eq_eval_zero, hf0, map_one]; exact one_ne_zero))
    have hrhs_deg : (p * f * circleStar d f).degree ≤ ((n + 2 * d : ℕ) : WithBot ℕ) := by
      rw [hp]; refine (degree_add_le _ _).trans (max_le ((degree_add_le _ _).trans (max_le
        ((degree_X_pow_le d).trans (by exact_mod_cast (by omega : d ≤ n + 2 * d)))
        ((degree_sum_le _ _).trans (Finset.sup_le fun i hi ↦ (degree_C_mul_X_pow_le i _).trans
          (by exact_mod_cast (by have := Finset.mem_range.mp hi; omega : i ≤ n + 2 * d))))))
        ((degree_sum_le _ _).trans (Finset.sup_le fun j hj ↦
          (degree_C_mul_X_pow_le j _).trans (by exact_mod_cast (Finset.mem_Icc.mp hj).2))))
    rw [mul_assoc, degree_mul, degree_mul, hfdeg, hcs_deg, degree_eq_natDegree hp0] at hrhs_deg
    rw [degree_eq_natDegree hp0]
    have hnat : p.natDegree + (d + d) ≤ n + 2 * d := by exact_mod_cast hrhs_deg
    exact_mod_cast (by omega : p.natDegree ≤ n)

/-- Remark 4.1(a) when `f.degree = d` and `f(0) = 1`: exact divisibility forces `p.degree ≤ n`
and uniquely determines `p` and `(u_i, u_j)`. -/
theorem closedOPA_unique_of_degree_eq {d n : ℕ} {f p q : ℂ[X]} {u v : ℕ → ℂ}
    (hfdeg : f.degree = (d : WithBot ℕ)) (hf0 : f.eval 0 = 1)
    (hp : p * f * circleStar d f = X ^ d + (∑ i ∈ Finset.range d, C (u i) * X ^ i) +
        ∑ j ∈ Finset.Icc (n + d + 1) (n + 2 * d), C (u j) * X ^ j)
    (hq : q * f * circleStar d f = X ^ d + (∑ i ∈ Finset.range d, C (v i) * X ^ i) +
        ∑ j ∈ Finset.Icc (n + d + 1) (n + 2 * d), C (v j) * X ^ j) :
    p = q ∧ (∀ i < d, u i = v i) ∧
      (∀ j ∈ Finset.Icc (n + d + 1) (n + 2 * d), u j = v j) :=
  closedOPA_unique hfdeg.le hf0 (degree_le_of_mul_closed_rhs hfdeg hf0 hp)
    (degree_le_of_mul_closed_rhs hfdeg hf0 hq) hp hq

/-- Remark 4.1(b) (real coefficients): when `f` has real coefficients (`∀ k, (f.coeff k).im = 0`)
and `f(0) = 1`, both `p_n` and `p_n * f * circleStar d f` have real coefficients. -/
theorem closedOPA_real_coeff {d n : ℕ} {f p_n : ℂ[X]}
    (hfdeg : f.degree ≤ (d : WithBot ℕ)) (hf0 : f.eval 0 = 1)
    (hf_real : ∀ k : ℕ, (f.coeff k).im = 0)
    (hp : IsOPA (polyToHardy.comp (LinearMap.mulLeft ℂ f)) n p_n) :
    (∀ k : ℕ, (p_n.coeff k).im = 0) ∧
      (∀ k : ℕ, ((p_n * f * circleStar d f).coeff k).im = 0) := by
  have hf_map : f.map (starRingEnd ℂ) = f := by
    ext k; rw [coeff_map, Complex.conj_eq_iff_im.mpr (hf_real k)]
  have hcs_map : (circleStar d f).map (starRingEnd ℂ) = circleStar d f := by
    ext k; rw [coeff_map, coeff_circleStar]
    split_ifs <;> simp [Complex.conj_eq_iff_im.mpr (hf_real _)]
  let q : ℂ[X] := p_n.map (starRingEnd ℂ)
  have hq_prod : q * f * circleStar d f = (p_n * f * circleStar d f).map (starRingEnd ℂ) := by
    simp only [q, Polynomial.map_mul, hf_map, hcs_map]
  have hchar := (isOPA_iff_coeff_mul_circleStar hfdeg hf0).mp hp
  have hq_opa : IsOPA (polyToHardy.comp (LinearMap.mulLeft ℂ f)) n q := by
    rw [isOPA_iff_coeff_mul_circleStar hfdeg hf0]
    refine ⟨degree_map_le.trans hchar.1, ?_, fun j hj1 hjn ↦ ?_⟩
    · rw [hq_prod, coeff_map, hchar.2.1, map_one]
    · rw [hq_prod, coeff_map, hchar.2.2 j hj1 hjn, map_zero]
  have hqp : q = p_n := isOPA_unique _
    (polyToHardy_mulLeft_injective (fun h ↦ by simp [h] at hf0)) hq_opa hp
  refine ⟨fun k ↦ Complex.conj_eq_iff_im.mp ?_, fun k ↦ Complex.conj_eq_iff_im.mp ?_⟩
  · rw [← coeff_map (starRingEnd ℂ) k]; exact congrArg (fun r : ℂ[X] ↦ r.coeff k) hqp
  · rw [← coeff_map (starRingEnd ℂ) k, ← hq_prod, hqp]

/-- Remark 4.1(b) (self-reciprocal specialization): when `f` has real coefficients, `f(0) = 1`,
and `circleStar d f = f`, `p_n * f ^ 2` expands with real coefficients `u : ℕ → ℝ`. -/
theorem closedOPA_real_selfStar {d n : ℕ} {f p_n : ℂ[X]}
    (hfdeg : f.degree ≤ (d : WithBot ℕ)) (hf0 : f.eval 0 = 1)
    (hf_real : ∀ k : ℕ, (f.coeff k).im = 0) (hf_star : circleStar d f = f)
    (hp : IsOPA (polyToHardy.comp (LinearMap.mulLeft ℂ f)) n p_n) :
    ∃ u : ℕ → ℝ, p_n * f ^ 2 = X ^ d + (∑ i ∈ Finset.range d, C (u i : ℂ) * X ^ i) +
        ∑ j ∈ Finset.Icc (n + d + 1) (n + 2 * d), C (u j : ℂ) * X ^ j := by
  have hex := closedOPA_eq hfdeg hf0 hp
  have hreal := (closedOPA_real_coeff hfdeg hf0 hf_real hp).2
  refine ⟨fun k ↦ ((p_n * f * circleStar d f).coeff k).re, ?_⟩
  have hcoe : ∀ k : ℕ, (((p_n * f * circleStar d f).coeff k).re : ℂ) =
      (p_n * f * circleStar d f).coeff k := fun k ↦ Complex.ext rfl (by simp [hreal k])
  simp_rw [hcoe]; rw [← hex, hf_star, mul_assoc, sq]

/-- Remark 4.1(c) (`f(0) = 0`): when `f ≠ 0` and `f(0) = 0`, every OPA `p_n` to `1 / f` is `0`. -/
theorem isOPA_eq_zero_of_eval_zero {f p_n : ℂ[X]} (hf : f ≠ 0) (hf0 : f.eval 0 = 0) (n : ℕ)
    (hp : IsOPA (polyToHardy.comp (LinearMap.mulLeft ℂ f)) n p_n) : p_n = 0 := by
  rw [(isOPA_polyMul_eq_opaPoly hf n p_n).mp hp, opaPoly_def, hf0]; simp

/-- Remark 4.1(c) (normalization to `f(0) = 1`): when `f(0) ≠ 0`, dividing `f` by `f(0)` produces
the OPA `C (f.eval 0) * p_n`. -/
theorem isOPA_inv_eval_zero_mul {f p_n : ℂ[X]} (hf0 : f.eval 0 ≠ 0) {n : ℕ}
    (hp : IsOPA (polyToHardy.comp (LinearMap.mulLeft ℂ f)) n p_n) :
    IsOPA (polyToHardy.comp (LinearMap.mulLeft ℂ (C (f.eval 0)⁻¹ * f))) n
      (C (f.eval 0) * p_n) := by
  rw [isOPA_def] at hp ⊢
  refine ⟨(degree_mul_le _ _).trans (by simpa using add_le_add degree_C_le hp.1), fun q hq ↦ ?_⟩
  have h1 : C (f.eval 0)⁻¹ * f * (C (f.eval 0) * p_n) = f * p_n := by
    rw [mul_assoc (C (f.eval 0)⁻¹), mul_left_comm f, ← mul_assoc (C (f.eval 0)⁻¹), ← C_mul,
      inv_mul_cancel₀ hf0, C_1, one_mul]
  have h2 : C (f.eval 0)⁻¹ * f * q = f * (C (f.eval 0)⁻¹ * q) := by ring
  have hq' : (C (f.eval 0)⁻¹ * q).degree ≤ (n : WithBot ℕ) :=
    (degree_mul_le _ _).trans (by simpa using add_le_add degree_C_le hq)
  simpa only [LinearMap.comp_apply, LinearMap.mulLeft_apply, h1, h2] using hp.2 _ hq'

/-! ### Reversed OPA (`\eqref{ExprOPUC}`) and Second-Kind Function (`\label{CorFun2kind}`) -/

/-- The `n`-th reversed Optimal Polynomial Approximant `circleStar n (opaPoly μ f0 n)`. -/
def opaRev (μ : Measure Circle) (f0 : ℂ) (n : ℕ) : ℂ[X] := circleStar n (opaPoly μ f0 n)

/-- Definitional unfolding of `opaRev`. -/
theorem opaRev_def (μ : Measure Circle) (f0 : ℂ) (n : ℕ) :
    opaRev μ f0 n = circleStar n (opaPoly μ f0 n) := (rfl)

/-- Explicit relation between `opaRev μ f0 n` and the monic OPUC `opucPhi μ n`. -/
theorem opaRev_eq_C_mul_opucPhi (μ : Measure Circle) (f0 : ℂ) (n : ℕ) :
    opaRev μ f0 n = C (f0 / (opucNormSq μ n : ℂ)) * opucPhi μ n := by
  rw [opaRev_def, opaPoly_def, circleStar_C_mul, map_div₀, starRingEnd_self_apply,
    Complex.conj_ofReal, opucPhiStar_def, circleStar_circleStar (degree_opucPhi μ n).le]

/-- `opaRev μ f0 n` has degree at most `n`. -/
theorem degree_opaRev_le (μ : Measure Circle) (f0 : ℂ) (n : ℕ) :
    (opaRev μ f0 n).degree ≤ (n : WithBot ℕ) := degree_circleStar_le n _

private lemma circleStar_sum {ι : Type*} (m : ℕ) (s : Finset ι) (g : ι → ℂ[X]) :
    circleStar m (∑ i ∈ s, g i) = ∑ i ∈ s, circleStar m (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, circleStar_add, ih, Finset.sum_insert ha]

private lemma circleStar_C_mul_X_pow {m k : ℕ} (hk : k ≤ m) (c : ℂ) :
    circleStar m (C c * X ^ k) = C (starRingEnd ℂ c) * X ^ (m - k) := by
  ext r; rw [coeff_circleStar, coeff_C_mul, coeff_C_mul, coeff_X_pow, coeff_X_pow]
  by_cases hr : r = m - k
  · subst hr; rw [ite_eq_left (Nat.sub_le m k), ite_eq_left (by omega), ite_eq_left rfl]; simp
  · rw [ite_eq_right hr, mul_zero]
    by_cases hm : r ≤ m
    · rw [ite_eq_left hm, ite_eq_right (by omega)]; simp
    · rw [ite_eq_right hm]

/-- Equation `\eqref{ExprOPUC}`: reversing Theorem 4.2 expresses
`opaRev μ 1 n * f * circleStar d f` via conjugates of `u`. -/
theorem opaRev_mul_f_mul_circleStar_eq {d n : ℕ} {f : ℂ[X]}
    (hfdeg : f.degree ≤ (d : WithBot ℕ)) (hf0 : f.eval 0 = 1) :
    let μ := TauCeti.circleDensityMeasure fun z ↦ ‖f.eval z‖ ^ 2
    let u := (opaPoly μ 1 n * f * circleStar d f).coeff
    opaRev μ 1 n * f * circleStar d f =
      (∑ i ∈ Finset.range d, C (starRingEnd ℂ (u i)) * X ^ (n + 2 * d - i)) + X ^ (n + d) +
        ∑ j ∈ Finset.Icc (n + d + 1) (n + 2 * d),
          C (starRingEnd ℂ (u j)) * X ^ (n + 2 * d - j) := by
  intro μ u
  have hp : IsOPA (polyToHardy.comp (LinearMap.mulLeft ℂ f)) n (opaPoly μ 1 n) :=
    (isOPA_polyMul_eq_opaPoly (fun h ↦ by simp [h] at hf0) n (opaPoly μ 1 n)).mpr (by rw [hf0])
  have hex := congrArg (circleStar (n + 2 * d)) (closedOPA_eq hfdeg hf0 hp)
  have hlhs : circleStar (n + 2 * d) (opaPoly μ 1 n * f * circleStar d f) =
      opaRev μ 1 n * f * circleStar d f := by
    have hdeg_ff : (f * circleStar d f).degree ≤ ((2 * d : ℕ) : WithBot ℕ) :=
      (by norm_cast; omega : (d : WithBot ℕ) + (d : WithBot ℕ) = ((2 * d : ℕ) : WithBot ℕ)) ▸
        (degree_mul_le _ _).trans (add_le_add hfdeg (degree_circleStar_le d f))
    rw [mul_assoc, circleStar_add_mul (degree_opaPoly_le μ 1 n) hdeg_ff, ← opaRev_def,
      show 2 * d = d + d by omega, circleStar_add_mul hfdeg (degree_circleStar_le d f),
      circleStar_circleStar hfdeg, mul_comm (circleStar d f) f, mul_assoc]
  rw [hlhs, circleStar_add, circleStar_add, circleStar_sum, circleStar_sum] at hex
  have hd_term : circleStar (n + 2 * d) (X ^ d) = X ^ (n + d) := by
    simpa [show n + 2 * d - d = n + d by omega] using
      circleStar_C_mul_X_pow (m := n + 2 * d) (k := d) (by omega) 1
  rw [hd_term, Finset.sum_congr rfl fun i hi ↦
      circleStar_C_mul_X_pow (by have := Finset.mem_range.mp hi; omega) (u i),
    Finset.sum_congr rfl fun j hj ↦
      circleStar_C_mul_X_pow (Finset.mem_Icc.mp hj).2 (u j), add_comm (X ^ (n + d))] at hex
  exact hex

/-- Cauchy second-kind integral on `∂𝔻` for polynomial `φ`, degree `n`, and weight `‖f‖^2`. -/
def secondKindCirclePoly (f φ : ℂ[X]) (n : ℕ) (z : ℂ) : ℂ :=
  ∮ t in C(0, 1), (t - z)⁻¹ * φ.eval t * (‖f.eval t‖ ^ 2 : ℂ) * t ^ (-(n : ℤ))

/-- Definitional unfolding of `secondKindCirclePoly`. -/
theorem secondKindCirclePoly_def (f φ : ℂ[X]) (n : ℕ) (z : ℂ) :
    secondKindCirclePoly f φ n z =
      ∮ t in C(0, 1), (t - z)⁻¹ * φ.eval t * (‖f.eval t‖ ^ 2 : ℂ) * t ^ (-(n : ℤ)) := (rfl)

private lemma circleIntegrable_const_mul_sub_inv_mul_zpow (c : ℂ) {z : ℂ} (hz : 1 < ‖z‖)
    (k : ℤ) : CircleIntegrable (fun t : ℂ ↦ c * ((t - z)⁻¹ * t ^ k)) 0 1 := by
  refine ContinuousOn.circleIntegrable zero_le_one (continuousOn_const.mul ?_)
  have h1 : ContinuousOn (fun t : ℂ ↦ (t - z)⁻¹) (Metric.sphere (0 : ℂ) 1) :=
    (continuousOn_id.sub continuousOn_const).inv₀ fun t ht ↦ by
      rw [Metric.mem_sphere, dist_zero_right] at ht
      exact sub_ne_zero.mpr fun h ↦ by change t = z at h; rw [h] at ht; linarith
  exact h1.mul (continuousOn_id.zpow₀ k fun t ht ↦ Or.inl (sphere_ne_zero ht))

private lemma circleIntegral_sub_inv_mul_pow_eq_zero {z : ℂ} (hz : 1 < ‖z‖) (m : ℕ) :
    (∮ t in C(0, 1), (t - z)⁻¹ * t ^ m) = 0 := by
  have heq : Set.EqOn (fun t : ℂ ↦ (t - z)⁻¹ * t ^ m)
      (fun t : ℂ ↦ z ^ m * ((t - z)⁻¹ * t ^ (0 : ℤ)) +
        ∑ k ∈ Finset.range m, z ^ (m - 1 - k) * (t - 0) ^ (k : ℤ))
      (Metric.sphere (0 : ℂ) 1) := fun t ht ↦ by
    rw [Metric.mem_sphere, dist_zero_right] at ht
    have htz : t - z ≠ 0 := sub_ne_zero.mpr fun h ↦ by rw [h] at ht; linarith
    dsimp only; apply mul_right_cancel₀ htz
    rw [zpow_zero, mul_one, mul_assoc, mul_left_comm (t - z)⁻¹, inv_mul_cancel₀ htz, mul_one,
      add_mul, mul_assoc, inv_mul_cancel₀ htz, mul_one, Finset.sum_mul]
    simp only [sub_zero, zpow_natCast]
    have hsum : (∑ k ∈ Finset.range m, z ^ (m - 1 - k) * t ^ k * (t - z)) =
        (∑ k ∈ Finset.range m, t ^ k * z ^ (m - 1 - k)) * (t - z) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum, geom_sum₂_mul t z m]; ring
  have hci2 : ∀ k ∈ Finset.range m,
      CircleIntegrable (fun t : ℂ ↦ z ^ (m - 1 - k) * (t - 0) ^ (k : ℤ)) 0 1 :=
    fun k _ ↦ circleIntegrable_const_mul_sub_zpow (z ^ (m - 1 - k)) (k : ℤ)
  rw [circleIntegral.integral_congr zero_le_one heq, circleIntegral.integral_add
    (circleIntegrable_const_mul_sub_inv_mul_zpow (z ^ m) hz 0) (CircleIntegrable.fun_sum _ hci2)]
  simp only [zpow_zero, mul_one, circleIntegral.integral_const_mul]
  rw [TauCeti.Contour.circleIntegral_sub_inv_eq_zero_of_lt_dist zero_le_one
      (by simpa [dist_zero_right] using hz),
    mul_zero, zero_add, circleIntegral.integral_fun_sum hci2]
  exact Finset.sum_eq_zero fun k _ ↦ by
    rw [circleIntegral.integral_const_mul,
      circleIntegral.integral_sub_zpow_of_ne (by omega : (k : ℤ) ≠ -1), mul_zero]

private lemma circleIntegral_sub_inv_mul_zpow_neg {z : ℂ} (hz : 1 < ‖z‖) {M : ℕ} (hM : 1 ≤ M) :
    (∮ t in C(0, 1), (t - z)⁻¹ * t ^ (-(M : ℤ))) =
      -2 * (Real.pi : ℂ) * Complex.I * z ^ (-(M : ℤ)) := by
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have heq : Set.EqOn (fun t : ℂ ↦ (t - z)⁻¹ * t ^ (-(M : ℤ)))
      (fun t : ℂ ↦ (∑ r ∈ Finset.range M, (-z ^ (-((r + 1 : ℕ) : ℤ))) *
        (t - 0) ^ ((r : ℤ) - (M : ℤ))) + z ^ (-(M : ℤ)) * ((t - z)⁻¹ * t ^ (0 : ℤ)))
      (Metric.sphere (0 : ℂ) 1) := fun t ht ↦ by
    have ht0 : t ≠ 0 := sphere_ne_zero ht; rw [Metric.mem_sphere, dist_zero_right] at ht
    have htz : t - z ≠ 0 := sub_ne_zero.mpr fun h ↦ by rw [h] at ht; linarith
    have hgeom : (t - z)⁻¹ = -(∑ r ∈ Finset.range M, z ^ (-((r + 1 : ℕ) : ℤ)) * t ^ r) +
        (t / z) ^ M * (t - z)⁻¹ := by
      apply mul_right_cancel₀ htz
      have hs : (∑ r ∈ Finset.range M, z ^ (-((r + 1 : ℕ) : ℤ)) * t ^ r) =
          (∑ r ∈ Finset.range M, (t * z⁻¹) ^ r) * z⁻¹ := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [zpow_neg, zpow_natCast, pow_succ', mul_inv, mul_pow]; ring
      have h1 : (∑ r ∈ Finset.range M, z ^ (-((r + 1 : ℕ) : ℤ)) * t ^ r) * (t - z) =
          (t / z) ^ M - 1 := by
        rw [hs, mul_assoc, show z⁻¹ * (t - z) = t * z⁻¹ - 1 by field_simp [hz0], div_eq_mul_inv]
        exact geom_sum_mul (t * z⁻¹) M
      rw [inv_mul_cancel₀ htz, add_mul, neg_mul, h1, mul_assoc, inv_mul_cancel₀ htz, mul_one]
      ring
    dsimp only; rw [zpow_zero, mul_one]; conv_lhs => rw [hgeom, add_mul, neg_mul, Finset.sum_mul]
    congr 1
    · rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [sub_zero, zpow_sub₀ ht0, zpow_neg, zpow_natCast, div_eq_mul_inv]; ring
    · rw [div_pow, zpow_neg, zpow_natCast, zpow_neg, zpow_natCast]
      field_simp [ht0, pow_ne_zero M hz0]
  have hci1 : ∀ r ∈ Finset.range M, CircleIntegrable
      (fun t : ℂ ↦ (-z ^ (-((r + 1 : ℕ) : ℤ))) * (t - 0) ^ ((r : ℤ) - (M : ℤ))) 0 1 :=
    fun r _ ↦ circleIntegrable_const_mul_sub_zpow (-z ^ (-((r + 1 : ℕ) : ℤ))) ((r : ℤ) - (M : ℤ))
  rw [circleIntegral.integral_congr zero_le_one heq, circleIntegral.integral_add
    (CircleIntegrable.fun_sum _ hci1) (circleIntegrable_const_mul_sub_inv_mul_zpow _ hz 0)]
  simp only [zpow_zero, mul_one, circleIntegral.integral_const_mul]
  rw [TauCeti.Contour.circleIntegral_sub_inv_eq_zero_of_lt_dist zero_le_one
      (by simpa [dist_zero_right] using hz),
    mul_zero, add_zero, circleIntegral.integral_fun_sum hci1, Finset.sum_eq_single (M - 1)]
  · rw [circleIntegral.integral_const_mul, show M - 1 + 1 = M by omega,
      show ((M - 1 : ℕ) : ℤ) - (M : ℕ) = (-1 : ℤ) by omega]
    simp only [zpow_neg_one, circleIntegral.integral_sub_center_inv 0 one_ne_zero]; ring
  · intro r hr _; have hr_lt : r < M := Finset.mem_range.mp hr
    rw [circleIntegral.integral_const_mul,
      circleIntegral.integral_sub_zpow_of_ne (by omega : (r : ℤ) - (M : ℤ) ≠ -1), mul_zero]
  · intro hmem; exact False.elim (hmem (Finset.mem_range.mpr (by omega)))

/-- Corollary 4.1 (`\label{CorFun2kind}`): when `f.degree ≤ d` and `f(0) = 1`, for `1 < ‖z‖`,
`secondKindCirclePoly f (opaRev μ 1 n) n z = -2πi * ∑_{j=1}^d conj(u_{n+d+j}) * z^{-(n+j)}`. -/
theorem corFun2kind {d n : ℕ} {f : ℂ[X]}
    (hfdeg : f.degree ≤ (d : WithBot ℕ)) (hf0 : f.eval 0 = 1)
    {z : ℂ} (hz : 1 < ‖z‖) :
    let μ := TauCeti.circleDensityMeasure fun ζ ↦ ‖f.eval ζ‖ ^ 2
    let u := (opaPoly μ 1 n * f * circleStar d f).coeff
    secondKindCirclePoly f (opaRev μ 1 n) n z =
      -2 * (Real.pi : ℂ) * Complex.I *
        ∑ j ∈ Finset.Icc 1 d, starRingEnd ℂ (u (n + d + j)) * z ^ (-((n + j : ℕ) : ℤ)) := by
  intro μ u; rw [secondKindCirclePoly_def]
  have hrev := opaRev_mul_f_mul_circleStar_eq (n := n) hfdeg hf0
  let g₁ : ℂ → ℂ := fun t ↦
    ∑ i ∈ Finset.range d, starRingEnd ℂ (u i) * ((t - z)⁻¹ * t ^ ((d - i : ℕ) : ℤ))
  let g₂ : ℂ → ℂ := fun t ↦ (1 : ℂ) * ((t - z)⁻¹ * t ^ (0 : ℤ))
  let g₃ : ℂ → ℂ := fun t ↦
    ∑ j ∈ Finset.Icc 1 d, starRingEnd ℂ (u (n + d + j)) * ((t - z)⁻¹ * t ^ (-((n + j : ℕ) : ℤ)))
  have heq : Set.EqOn
      (fun t : ℂ ↦ (t - z)⁻¹ * (opaRev μ 1 n).eval t * (‖f.eval t‖ ^ 2 : ℂ) * t ^ (-(n : ℤ)))
      (fun t : ℂ ↦ (g₁ t + g₂ t) + g₃ t) (Metric.sphere (0 : ℂ) 1) := fun t ht ↦ by
    have ht0 : t ≠ 0 := sphere_ne_zero ht
    have hnorm : (‖f.eval t‖ ^ 2 : ℂ) = f.eval t * starRingEnd ℂ (f.eval t) := by
      rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    have hprod : (opaRev μ 1 n).eval t * (‖f.eval t‖ ^ 2 : ℂ) * t ^ (-(n : ℤ)) =
        (opaRev μ 1 n * f * circleStar d f).eval t * t ^ (-((n + d : ℕ) : ℤ)) := by
      rw [hnorm, eval_mul, eval_mul, eval_circleStar_sphere hfdeg ht,
        show -((n + d : ℕ) : ℤ) = -(n : ℤ) + -(d : ℤ) by omega, zpow_add₀ ht0]
      simp only [zpow_neg, zpow_natCast]; field_simp [pow_ne_zero d ht0, pow_ne_zero n ht0]
    have hassoc : (t - z)⁻¹ * (opaRev μ 1 n).eval t * (‖f.eval t‖ ^ 2 : ℂ) * t ^ (-(n : ℤ)) =
        (t - z)⁻¹ * ((opaRev μ 1 n).eval t * (‖f.eval t‖ ^ 2 : ℂ) * t ^ (-(n : ℤ))) := by ring
    dsimp only [g₁, g₂, g₃]; rw [hassoc, hprod, hrev]
    simp only [eval_add, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, add_mul,
      Finset.sum_mul, mul_add, Finset.mul_sum]
    have himg : Finset.Icc (n + d + 1) (n + 2 * d) =
        (Finset.Icc 1 d).image (fun j ↦ n + d + j) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_image]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨k - (n + d), ⟨by omega, by omega⟩, by omega⟩,
        fun ⟨j, ⟨h1, h2⟩, hj⟩ ↦ by omega⟩
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi_lt : i < d := Finset.mem_range.mp hi
        rw [mul_assoc, mul_left_comm (t - z)⁻¹, ← zpow_natCast t (n + 2 * d - i),
          ← zpow_add₀ ht0, show ((n + 2 * d - i : ℕ) : ℤ) + -((n + d : ℕ) : ℤ) =
            ((d - i : ℕ) : ℤ) by omega]
      · rw [← zpow_natCast t (n + d), ← zpow_add₀ ht0, add_neg_cancel, zpow_zero, one_mul]
    · rw [himg, Finset.sum_image (fun a _ b _ h ↦ by omega)]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' := Finset.mem_Icc.mp hj
      rw [mul_assoc, mul_left_comm (t - z)⁻¹, ← zpow_natCast t (n + 2 * d - (n + d + j)),
        ← zpow_add₀ ht0, show ((n + 2 * d - (n + d + j) : ℕ) : ℤ) + -((n + d : ℕ) : ℤ) =
          -((n + j : ℕ) : ℤ) by omega]
  have hci1 : ∀ i ∈ Finset.range d, CircleIntegrable
      (fun t : ℂ ↦ starRingEnd ℂ (u i) * ((t - z)⁻¹ * t ^ ((d - i : ℕ) : ℤ))) 0 1 :=
    fun i _ ↦ circleIntegrable_const_mul_sub_inv_mul_zpow _ hz _
  have hci3 : ∀ j ∈ Finset.Icc 1 d, CircleIntegrable
      (fun t : ℂ ↦ starRingEnd ℂ (u (n + d + j)) * ((t - z)⁻¹ * t ^ (-((n + j : ℕ) : ℤ))))
      0 1 := fun j _ ↦ circleIntegrable_const_mul_sub_inv_mul_zpow _ hz _
  have hadd1 := circleIntegral.integral_add ((CircleIntegrable.fun_sum _ hci1).add
    (circleIntegrable_const_mul_sub_inv_mul_zpow 1 hz 0)) (CircleIntegrable.fun_sum _ hci3)
  simp only [Pi.add_apply] at hadd1
  rw [circleIntegral.integral_congr zero_le_one heq, hadd1,
    circleIntegral.integral_add (CircleIntegrable.fun_sum _ hci1)
      (circleIntegrable_const_mul_sub_inv_mul_zpow 1 hz 0),
    circleIntegral.integral_fun_sum hci1, circleIntegral.integral_fun_sum hci3,
    Finset.sum_eq_zero fun i _ ↦ by
      simp only [zpow_natCast, circleIntegral.integral_const_mul,
        circleIntegral_sub_inv_mul_pow_eq_zero hz (d - i), mul_zero],
    show (∮ t in C(0, 1), g₂ t) = 0 by
      simpa only [g₂, one_mul, zpow_zero, mul_one, pow_zero] using
        circleIntegral_sub_inv_mul_pow_eq_zero hz 0,
    zero_add, zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  rw [circleIntegral.integral_const_mul,
    circleIntegral_sub_inv_mul_zpow_neg hz (by omega : 1 ≤ n + j)]; ring

private lemma circlePolyInner_normSq_eq_circleAverage {f p q : ℂ[X]} {g : ℂ → ℂ}
    (hg : Set.EqOn (fun ζ : ℂ ↦ (‖f.eval ζ‖ ^ 2 : ℂ) * (p.eval ζ * starRingEnd ℂ (q.eval ζ)))
      g (Metric.sphere (0 : ℂ) 1)) :
    circlePolyInner (TauCeti.circleDensityMeasure fun ζ ↦ ‖f.eval ζ‖ ^ 2) p q =
      Real.circleAverage g 0 1 := by
  have ha := TauCeti.integral_circleDensityMeasure (E := ℂ) (φ := fun ζ ↦ ‖f.eval ζ‖ ^ 2)
    (((f.continuous.norm).pow 2).comp (continuous_circleMap 0 1)).aestronglyMeasurable
    (fun _ _ ↦ sq_nonneg _) (fun ζ ↦ p.eval ζ * starRingEnd ℂ (q.eval ζ))
  simp only [Complex.real_smul, Complex.ofReal_pow] at ha
  exact ha.trans (Real.circleAverage_congr_sphere (by simpa only [abs_one] using hg))

private lemma circleAverage_three_zpow (a b c : ℂ) (i j k : ℤ) :
    Real.circleAverage (fun ζ : ℂ ↦ a * (ζ - 0) ^ i + b * (ζ - 0) ^ j + c * (ζ - 0) ^ k) 0 1 =
      (if i = 0 then a else 0) + (if j = 0 then b else 0) + (if k = 0 then c else 0) := by
  have hi := circleIntegrable_const_mul_sub_zpow a i
  have hj := circleIntegrable_const_mul_sub_zpow b j
  rw [Real.circleAverage_fun_add (f₁ := fun ζ ↦ a * (ζ - 0) ^ i + b * (ζ - 0) ^ j)
      (hi.add hj) (circleIntegrable_const_mul_sub_zpow c k),
    Real.circleAverage_fun_add hi hj]; simp only [circleAverage_zpow_term]

/-- Non-vacuity witness at `d = 1, f = 1 - X, n = 1`: verifies `opaPoly`, `closedOPA_eq`,
and `corFun2kind` explicitly. -/
theorem closedOPA_witness_one_sub_X {z : ℂ} (hz : 1 < ‖z‖) :
    let f : ℂ[X] := 1 - X
    let μ := TauCeti.circleDensityMeasure fun ζ ↦ ‖f.eval ζ‖ ^ 2
    opaPoly μ 1 1 = C (2 / 3) + C (1 / 3) * X ∧
      opaPoly μ 1 1 * f * circleStar 1 f = C (-(2 / 3)) + X + C (-(1 / 3)) * X ^ 3 ∧
      secondKindCirclePoly f (opaRev μ 1 1) 1 z =
        -2 * (Real.pi : ℂ) * Complex.I * (-(1 / 3 : ℂ) * z ^ (-2 : ℤ)) := by
  let f : ℂ[X] := 1 - X; let μ := TauCeti.circleDensityMeasure fun ζ ↦ ‖f.eval ζ‖ ^ 2
  have : IsFiniteMeasure μ := TauCeti.isFiniteMeasure_circleDensityMeasure
    ((((f.continuous.norm).pow 2).comp (continuous_circleMap 0 1)).intervalIntegrable 0 _)
  have hsupp : μ.support.Infinite := infinite_support_circleDensityMeasure_normSq_eval
    (fun h ↦ by simpa [f] using congrArg (eval 0) h)
  have hnorm_on : ∀ {ζ : ℂ}, ζ ∈ Metric.sphere (0 : ℂ) 1 →
      (‖f.eval ζ‖ ^ 2 : ℂ) = 2 - ζ - ζ⁻¹ := fun {ζ} hζ ↦ by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    simp only [f, eval_sub, eval_one, eval_X, map_sub, map_one, sphere_conj_eq_inv hζ]
    field_simp [sphere_ne_zero hζ]; ring
  have h00 : circlePolyInner μ 1 1 = 2 := by
    rw [circlePolyInner_normSq_eq_circleAverage (g := fun ζ ↦ (2 : ℂ) * (ζ - 0) ^ (0 : ℤ) +
        (-1 : ℂ) * (ζ - 0) ^ (1 : ℤ) + (-1 : ℂ) * (ζ - 0) ^ (-1 : ℤ)) fun ζ hζ ↦ by
      dsimp only; simp only [eval_one, map_one, mul_one, hnorm_on hζ]; simp; ring,
      circleAverage_three_zpow]; norm_num
  have h10 : circlePolyInner μ X 1 = -1 := by
    rw [circlePolyInner_normSq_eq_circleAverage (g := fun ζ ↦ (2 : ℂ) * (ζ - 0) ^ (1 : ℤ) +
        (-1 : ℂ) * (ζ - 0) ^ (2 : ℤ) + (-1 : ℂ) * (ζ - 0) ^ (0 : ℤ)) fun ζ hζ ↦ by
      dsimp only; simp only [eval_X, eval_one, map_one, mul_one, hnorm_on hζ, sub_zero, zpow_one,
        zpow_zero, show (ζ : ℂ) ^ (2 : ℤ) = ζ * ζ by norm_num [sq]]
      field_simp [sphere_ne_zero hζ]; ring,
      circleAverage_three_zpow]; norm_num
  have hphi1 : opucPhi μ 1 = X + C (1 / 2) := by
    refine (opucPhi_unique hsupp (monic_X_add_C (1 / 2)) (by rw [degree_X_add_C]; rfl)
      fun k hk ↦ ?_).symm
    obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
    rw [pow_zero, circlePolyInner_add_left, ← mul_one (C (1 / 2 : ℂ)),
      circlePolyInner_C_mul_left, h10, h00]; norm_num
  have hopa : opaPoly μ 1 1 = C (2 / 3) + C (1 / 3) * X := by
    have hnorm1 : opucNormSq μ 1 = 3 / 2 := by
      rw [opucNormSq_succ hsupp 0, opucNormSq_def, opucPhi_zero, h00, Complex.re_ofNat,
        verblunskyAlpha_def, hphi1]; simp; norm_num
    rw [opaPoly_def, hnorm1, opucPhiStar_def, hphi1]; ext k
    simp only [coeff_C_mul, coeff_circleStar, coeff_add, coeff_X, coeff_C]
    (rcases k with _ | _ | k <;> simp [Complex.conj_ofNat]); norm_num
  have hprod : opaPoly μ 1 1 * f * circleStar 1 f = C (-(2 / 3)) + X + C (-(1 / 3)) * X ^ 3 := by
    have hcs1 : circleStar 1 f = X - 1 := by
      ext k; simp only [f, coeff_circleStar, coeff_sub, coeff_X, coeff_one]
      rcases k with _ | _ | k <;> simp
    rw [hopa, hcs1]; exact Polynomial.funext fun w ↦ by simp [f]; ring
  have hcor := corFun2kind (d := 1) (n := 1)
    ((degree_sub_le _ _).trans (max_le (degree_one_le.trans (by decide)) degree_X_le))
    (by simp) hz
  dsimp only at hcor; rw [Finset.Icc_self, Finset.sum_singleton] at hcor
  refine ⟨hopa, hprod, hcor.trans ?_⟩
  congr 1; rw [hprod]; simp [Complex.conj_ofNat, coeff_X]

end Papers.arxiv_2507_15488
