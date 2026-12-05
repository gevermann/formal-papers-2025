module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. V. Ivanov, "An etude on a
   renormalization", arXiv:2504.12818, https://arxiv.org/abs/2504.12818, DOI:
   https://doi.org/10.1142/S0219025725500092. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_12818.MathApproach
public import Papers.arxiv_2504_12818.WickDiagrams
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Exp

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.MGFAnalytic

/-!
# Perturbative Formal Series and Coefficientwise Renormalization

Section 3 (`34_eng.tex:564-649`, Definitions 12–13, Example 8, Remarks 10–12, and Theorem 3) of
A. V. Ivanov's *An etude on a renormalization* (`arXiv:2504.12818`, DOI
`10.1142/S0219025725500092`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2504_12818.physFunctionalSeries`,
  `Papers.arxiv_2504_12818.physPhiSeries`,
  `Papers.arxiv_2504_12818.physZSeries`: perturbative formal series `34-f-13`–`34-f-16`.
- `Papers.arxiv_2504_12818.wickOp_singleOne_X_pow`,
  `Papers.arxiv_2504_12818.hasSum_physPhiSeries_singleOne_of_abs_lt_one`: 1D convergent
  specialization (`|s| < 1`) matching `Φ_1(s, 1)` (`34-e-1`, `34-f-7`).
- `Papers.arxiv_2504_12818.hubbardStratonovich_coeff_physPhiSeries`,
  `Papers.arxiv_2504_12818.hubbardStratonovich_coeff_renormPhysPhiSeries`: coefficientwise
  Gaussian transformation connecting `Φ`-series to `Z`-series (`34-r-8`).
- `Papers.arxiv_2504_12818.wickOp_sub_C_pow`: tadpole binomial cancellation (`34-f-19`).
- `Papers.arxiv_2504_12818.renormPhysPhiSeries`, `Papers.arxiv_2504_12818.renormPhysZSeries`,
  `Papers.arxiv_2504_12818.wickNoTadpoleLimit`: renormalized formal series (`34-f-17`, `34-f-18`)
  and limiting tadpole-free contraction operator.
- `Papers.arxiv_2504_12818.tendsto_coeff_renormPhysPhiSeries`,
  `Papers.arxiv_2504_12818.tendsto_coeff_renormPhysZSeries`,
  `Papers.arxiv_2504_12818.isAdmissibleRenormShift_physPhi`: Theorem 3 (`34-t-3`).

## Source correspondence & errata

`34_eng.tex:564-649` (`\label{34-d-12,34-e-6,34-r-8,34-r-9,34-r-10,34-d-13,34-t-3}`,
`\eqref{34-f-12}`–`\eqref{34-f-19}`). In `34_eng.tex:612`, the uniform-shift
assumption writes `a_j = \alpha` for `\alpha_j = \alpha`; `actionQuad_add_const_seqProj` formalizes
the intended constant spectral shift `α`.
-/

public section

namespace Papers.arxiv_2504_12818

open MeasureTheory Filter Topology Real Complex Finset
open scoped BigOperators Nat NNReal

/-! ## Formal functional-integral series (`34-d-12`, `34-e-6`) -/

/-- Perturbative functional-integral formal series `∑_j f_j ℍ(S_1^j) X^j` (`34-d-12`,
`34-f-13`). -/
noncomputable def physFunctionalSeries (u : ℕ → ℝ) (fCoeff : ℕ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun j ↦ fCoeff j * wickOp u (Polynomial.X ^ j)

lemma physFunctionalSeries_def (u : ℕ → ℝ) (fCoeff : ℕ → ℂ) :
    physFunctionalSeries u fCoeff = PowerSeries.mk fun j ↦
      fCoeff j * wickOp u (Polynomial.X ^ j) := by rfl

@[simp]
lemma coeff_physFunctionalSeries (u : ℕ → ℝ) (fCoeff : ℕ → ℂ) (j : ℕ) :
    PowerSeries.coeff j (physFunctionalSeries u fCoeff) =
      fCoeff j * wickOp u (Polynomial.X ^ j) := by
  simp [physFunctionalSeries_def]

/-- Physical formal series in `s` for `Φ`: `∑_j (i^j / j!) ℍ(S_1^j) s^j` (`34-f-15`). -/
noncomputable def physPhiSeries (u : ℕ → ℝ) : PowerSeries ℂ :=
  physFunctionalSeries u fun j ↦ Complex.I ^ j / (Nat.factorial j : ℂ)

lemma physPhiSeries_def (u : ℕ → ℝ) :
    physPhiSeries u = physFunctionalSeries u fun j ↦ Complex.I ^ j / (Nat.factorial j : ℂ) := by
  rfl

@[simp]
lemma coeff_physPhiSeries (u : ℕ → ℝ) (j : ℕ) :
    PowerSeries.coeff j (physPhiSeries u) =
      (Complex.I ^ j / (Nat.factorial j : ℂ)) * wickOp u (Polynomial.X ^ j) := by
  simp [physPhiSeries_def]

/-- Physical formal series in `λ` for `Z`: `∑_j ((-1)^j / j!) ℍ(S_1^{2j}) λ^j` (`34-f-16`). -/
noncomputable def physZSeries (u : ℕ → ℝ) : PowerSeries ℂ :=
  PowerSeries.mk fun j ↦
    ((-1 : ℂ) ^ j / (Nat.factorial j : ℂ)) * wickOp u (Polynomial.X ^ (2 * j))

lemma physZSeries_def (u : ℕ → ℝ) :
    physZSeries u = PowerSeries.mk fun j ↦
      ((-1 : ℂ) ^ j / (Nat.factorial j : ℂ)) * wickOp u (Polynomial.X ^ (2 * j)) := by rfl

@[simp]
lemma coeff_physZSeries (u : ℕ → ℝ) (j : ℕ) :
    PowerSeries.coeff j (physZSeries u) =
      ((-1 : ℂ) ^ j / (Nat.factorial j : ℂ)) * wickOp u (Polynomial.X ^ (2 * j)) := by
  simp [physZSeries_def]

lemma coeff_physFunctionalSeries_exp_neg_sq (u : ℕ → ℝ) (j : ℕ) :
    let fExp : ℕ → ℂ := fun m ↦
      if Even m then (-1 : ℂ) ^ (m / 2) / (Nat.factorial (m / 2) : ℂ) else 0
    PowerSeries.coeff (2 * j) (physFunctionalSeries u fExp) =
        PowerSeries.coeff j (physZSeries u) ∧
      PowerSeries.coeff (2 * j + 1) (physFunctionalSeries u fExp) = 0 := by
  refine ⟨?_, ?_⟩
  · simp [Nat.even_mul.mpr (Or.inl ⟨1, rfl⟩)]
  · simp

/-! ## 1D specialization (`34-e-1`, `34-f-7`) -/

private lemma odd_doubleFactorial_div_two_pow : ∀ k : ℕ,
    ((Nat.doubleFactorial (2 * k - 1) : ℂ) / 2 ^ k) =
      (Nat.factorial (2 * k) : ℂ) / ((Nat.factorial k : ℂ) * 2 ^ (2 * k))
  | 0 => by norm_num
  | k + 1 => by
    have hfac := Nat.factorial_eq_mul_doubleFactorial (2 * k + 1)
    rw [show (2 * k + 1) + 1 = 2 * (k + 1) by ring, Nat.doubleFactorial_two_mul] at hfac
    have hcongr := congrArg (Nat.cast (R := ℂ)) hfac
    have hk1 : (Nat.factorial (k + 1) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + 1))
    have h2 : (2 : ℂ) ^ (k + 1) ≠ 0 := pow_ne_zero _ two_ne_zero
    push_cast at hcongr ⊢
    rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, show (2 : ℂ) ^ (2 * (k + 1)) =
      2 ^ (k + 1) * 2 ^ (k + 1) by rw [← pow_add]; ring_nf]
    field_simp [hk1, h2]
    rw [hcongr]
    ring

/-- On the single-mode spectrum `j ↦ if j = 0 then 1 else 0`, `wickOp u (X^k)` reproduces
`(2k)! / (k! 2^(2k))` (`34-e-1`). -/
theorem wickOp_singleOne_X_pow (k : ℕ) :
    wickOp (fun j : ℕ ↦ if j = 0 then (1 : ℝ) else 0) (Polynomial.X ^ k) =
      (Nat.factorial (2 * k) : ℂ) / ((Nat.factorial k : ℂ) * 2 ^ (2 * k)) := by
  let u : ℕ → ℝ := fun j ↦ if j = 0 then 1 else 0
  have hu : ∀ m : ℕ, 1 ≤ m → m ≤ k → Summable (fun j : ℕ ↦ (u j) ^ m) := fun m hm _ ↦
    summable_of_ne_finset_zero (s := {0}) fun j hj ↦ by
      simp [u, Finset.mem_singleton.not.mp hj, Nat.ne_of_gt hm]
  have hP (P : Finpartition (univ : Finset (Fin k × Fin 2))) (hP : P.IsPairing) :
      pairingDiagramVal u P = (2⁻¹ : ℝ) ^ k := by
    rw [(pairingDiagramVal_eq_prod_cycle hP hu).2]
    have hterm : ∀ C ∈ pairingComponents P,
        (2⁻¹ ^ C.card * ∑' j : ℕ, (u j) ^ C.card) = (2⁻¹ : ℝ) ^ C.card := fun C hC ↦ by
      have hc0 : C.card ≠ 0 := Nat.ne_of_gt (one_le_card_of_mem_pairingComponents hC)
      rw [tsum_eq_single 0 (fun j hj ↦ by simp [u, hj, hc0])]; simp [u]
    rw [Finset.prod_congr rfl hterm, Finset.prod_pow_eq_pow_sum, sum_card_pairingComponents P]
  rw [wickOp_X_pow, Finset.sum_congr rfl fun P hP' ↦ congrArg Complex.ofReal
      (hP P (mem_allPairings_iff.mp hP')),
    Finset.sum_const, card_allPairings k, nsmul_eq_mul]
  push_cast; rw [inv_pow, ← div_eq_mul_inv]; exact odd_doubleFactorial_div_two_pow k

/-- For `|s| < 1`, the perturbative series `physPhiSeries` on the 1D unit spectrum converges
to `Φ_1(s, 1)` (`34-e-1`, `34-f-7`). -/
theorem hasSum_physPhiSeries_singleOne_of_abs_lt_one {s : ℝ} (hs : |s| < 1) :
    HasSum (fun k : ℕ ↦
      PowerSeries.coeff k (physPhiSeries (fun j : ℕ ↦ if j = 0 then (1 : ℝ) else 0)) *
        (s : ℂ) ^ k) (phiFin 1 s fun _ ↦ 1) := by
  have hphi : phiFin 1 s (fun _ ↦ 1) = (1 - Complex.I * (s : ℂ)) ^ (-(1 : ℂ) / 2) := by
    rw [phiFin_eq_prod_cpow 1 s (fun _ ↦ zero_lt_one), Finset.prod_range_one]
    simp
  rw [hphi]
  refine (hasSum_binomial_half_neg_one_sub_I_mul hs).congr_fun fun k ↦ ?_
  rw [coeff_physPhiSeries, wickOp_singleOne_X_pow k, mul_pow]
  ring

/-! ## Coefficientwise Hubbard–Stratonovich transform (`34-r-8`) -/

private lemma iteratedDeriv_exp_mul_sq_zero (lam : ℝ) : ∀ k : ℕ,
    iteratedDeriv (2 * k) (fun t : ℝ ↦ Real.exp (lam * t ^ 2)) 0 =
      (Nat.factorial (2 * k) : ℝ) / (Nat.factorial k : ℝ) * lam ^ k
  | 0 => by simp
  | k + 1 => by
    have hstep (m : ℕ) : iteratedDeriv (m + 2) (fun t : ℝ ↦ Real.exp (lam * t ^ 2)) 0 =
        ((m + 1 : ℕ) : ℝ) * (2 * lam) *
          iteratedDeriv m (fun t : ℝ ↦ Real.exp (lam * t ^ 2)) 0 := by
      have hd : deriv (fun t : ℝ ↦ Real.exp (lam * t ^ 2)) =
          (fun t ↦ (2 * lam) * t) * fun t ↦ Real.exp (lam * t ^ 2) := funext fun t ↦ by
        rw [(((hasDerivAt_pow 2 t).const_mul lam).exp).deriv]; simp; ring
      have hid (i) : iteratedDeriv i (fun t : ℝ ↦ (2 * lam) * t) 0 =
          if i = 1 then 2 * lam else 0 := by
        rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_id_zero]; split_ifs <;> simp
      rw [iteratedDeriv_succ', hd, iteratedDeriv_mul (by fun_prop) (by fun_prop),
        Finset.sum_eq_single 1 (fun _ _ hi ↦ by simp [hid, hi])
          (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h)]
      simp [hid]
    have hk : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, hstep, iteratedDeriv_exp_mul_sq_zero lam k,
      Nat.factorial_succ (2 * k + 1), Nat.factorial_succ (2 * k), Nat.factorial_succ k]
    push_cast; field_simp [hk, Nat.cast_add_one_ne_zero k]; ring

private lemma hubbard_gaussian_pdf (lam x : ℝ) :
    ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal (2 * lam)) x =
      (2 * Real.pi * ((Real.toNNReal (2 * lam) : NNReal) : ℝ)) ^ (-(1 : ℝ) / 2) *
        Real.exp (-x ^ 2 / (2 * ((Real.toNNReal (2 * lam) : NNReal) : ℝ))) := by
  rw [ProbabilityTheory.gaussianPDFReal_def]; dsimp only
  rw [sub_zero, Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity),
    show -((1 : ℝ) / 2) = -(1 : ℝ) / 2 by ring]

private lemma hubbard_gaussian_pdf_of_pos {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal (2 * lam)) x =
      (4 * Real.pi * lam) ^ (-(1 : ℝ) / 2) * Real.exp (-x ^ 2 / (4 * lam)) := by
  rw [hubbard_gaussian_pdf, Real.coe_toNNReal _ (by positivity)]
  congr 2 <;> ring

private lemma hubbard_monomial_odd (lam : ℝ) (k : ℕ) :
    (((4 * Real.pi * lam) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) * ∫ s : ℝ,
      Complex.exp (-(s : ℂ) ^ 2 / (4 * (lam : ℂ))) * (s : ℂ) ^ (2 * k + 1) = 0 := by
  have heq : (fun s : ℝ ↦ Complex.exp (-(s : ℂ) ^ 2 / (4 * (lam : ℂ))) * (s : ℂ) ^ (2 * k + 1)) =
      fun s : ℝ ↦ ((Real.exp (-s ^ 2 / (4 * lam)) * s ^ (2 * k + 1) : ℝ) : ℂ) := funext fun s ↦ by
    rw [show -(s : ℂ) ^ 2 / (4 * (lam : ℂ)) = ((-s ^ 2 / (4 * lam) : ℝ) : ℂ) by push_cast; ring,
      ← ofReal_exp, ← ofReal_pow, ← ofReal_mul]
  have hneg := integral_neg_eq_self (fun s : ℝ ↦ Real.exp (-s ^ 2 / (4 * lam)) * s ^ (2 * k + 1))
    volume
  have hodd (s : ℝ) : Real.exp (-(-s) ^ 2 / (4 * lam)) * (-s) ^ (2 * k + 1) =
      -(Real.exp (-s ^ 2 / (4 * lam)) * s ^ (2 * k + 1)) := by
    rw [neg_sq, Odd.neg_pow ⟨k, rfl⟩]; ring
  simp_rw [hodd, integral_neg] at hneg
  rw [heq, integral_complex_ofReal, show ∫ s : ℝ, Real.exp (-s ^ 2 / (4 * lam)) *
    s ^ (2 * k + 1) = 0 by linarith, ofReal_zero, mul_zero]

private lemma hubbard_monomial_even {lam : ℝ} (hlam : 0 < lam) (k : ℕ) :
    (((4 * Real.pi * lam) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) * ∫ s : ℝ,
      Complex.exp (-(s : ℂ) ^ 2 / (4 * (lam : ℂ))) * (s : ℂ) ^ (2 * k) =
      ((Nat.factorial (2 * k) : ℂ) / (Nat.factorial k : ℂ)) * (lam : ℂ) ^ k := by
  have hvar : Real.toNNReal (2 * lam) ≠ 0 :=
    NNReal.coe_ne_zero.mp (by rw [Real.coe_toNNReal _ (by positivity)]; positivity)
  have hid := ProbabilityTheory.iteratedDeriv_mgf_zero (by
    simp [ProbabilityTheory.integrableExpSet_id_gaussianReal] :
      (0 : ℝ) ∈ interior (ProbabilityTheory.integrableExpSet id
        (ProbabilityTheory.gaussianReal 0 (Real.toNNReal (2 * lam))))) (2 * k)
  have hmgf :
      ProbabilityTheory.mgf id (ProbabilityTheory.gaussianReal 0 (Real.toNNReal (2 * lam))) =
      fun t : ℝ ↦ Real.exp (lam * t ^ 2) := funext fun t ↦ by
    rw [ProbabilityTheory.mgf_id_gaussianReal, Real.coe_toNNReal _ (by positivity)]
    exact congrArg Real.exp (by ring)
  rw [hmgf, iteratedDeriv_exp_mul_sq_zero lam k,
    ProbabilityTheory.integral_gaussianReal_eq_integral_smul hvar] at hid
  have hreal : (4 * Real.pi * lam) ^ (-(1 : ℝ) / 2) *
      ∫ s : ℝ, Real.exp (-s ^ 2 / (4 * lam)) * s ^ (2 * k) =
      (Nat.factorial (2 * k) : ℝ) / (Nat.factorial k : ℝ) * lam ^ k := by
    rw [← integral_const_mul, hid]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
    simp only [Pi.pow_apply, id_eq, smul_eq_mul, hubbard_gaussian_pdf_of_pos hlam s]; ring
  have heq : (fun s : ℝ ↦ Complex.exp (-(s : ℂ) ^ 2 / (4 * (lam : ℂ))) * (s : ℂ) ^ (2 * k)) =
      fun s : ℝ ↦ ((Real.exp (-s ^ 2 / (4 * lam)) * s ^ (2 * k) : ℝ) : ℂ) := funext fun s ↦ by
    rw [show -(s : ℂ) ^ 2 / (4 * (lam : ℂ)) = ((-s ^ 2 / (4 * lam) : ℝ) : ℂ) by push_cast; ring,
      ← ofReal_exp, ← ofReal_pow, ← ofReal_mul]
  rw [heq, integral_complex_ofReal, ← ofReal_mul, hreal]
  push_cast; ring

/-- Odd-degree coefficient terms of any `PowerSeries ℂ` vanish under the Hubbard–Stratonovich
Gaussian transform (`34-r-8`). -/
theorem hubbardStratonovich_coeff_odd_eq_zero (S : PowerSeries ℂ) (lam : ℝ) (k : ℕ) :
    (((4 * Real.pi * lam) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) * ∫ s : ℝ,
      Complex.exp (-(s : ℂ) ^ 2 / (4 * (lam : ℂ))) *
        (PowerSeries.coeff (2 * k + 1) S * (s : ℂ) ^ (2 * k + 1)) = 0 := by
  rw [show (fun s : ℝ ↦ Complex.exp (-(s : ℂ) ^ 2 / (4 * (lam : ℂ))) *
      (PowerSeries.coeff (2 * k + 1) S * (s : ℂ) ^ (2 * k + 1))) = fun s : ℝ ↦
      PowerSeries.coeff (2 * k + 1) S * (Complex.exp (-(s : ℂ) ^ 2 / (4 * (lam : ℂ))) *
        (s : ℂ) ^ (2 * k + 1)) from funext fun _ ↦ by ring,
    integral_const_mul, mul_left_comm, hubbard_monomial_odd lam k, mul_zero]

/-- Coefficientwise Hubbard–Stratonovich transform maps the `2k`-th term of `physPhiSeries u`
to the `k`-th term of `physZSeries u` (`34-r-8`). -/
theorem hubbardStratonovich_coeff_physPhiSeries (u : ℕ → ℝ) {lam : ℝ} (hlam : 0 < lam) (k : ℕ) :
    (((4 * Real.pi * lam) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) * ∫ s : ℝ,
      Complex.exp (-(s : ℂ) ^ 2 / (4 * (lam : ℂ))) *
        (PowerSeries.coeff (2 * k) (physPhiSeries u) * (s : ℂ) ^ (2 * k)) =
      PowerSeries.coeff k (physZSeries u) * (lam : ℂ) ^ k := by
  rw [show (fun s : ℝ ↦ Complex.exp (-(s : ℂ) ^ 2 / (4 * (lam : ℂ))) *
      (PowerSeries.coeff (2 * k) (physPhiSeries u) * (s : ℂ) ^ (2 * k))) = fun s : ℝ ↦
      PowerSeries.coeff (2 * k) (physPhiSeries u) * (Complex.exp (-(s : ℂ) ^ 2 / (4 * (lam : ℂ))) *
        (s : ℂ) ^ (2 * k)) from funext fun _ ↦ by ring,
    integral_const_mul, mul_left_comm, hubbard_monomial_even hlam k,
    coeff_physPhiSeries, coeff_physZSeries]
  have h2k : (Nat.factorial (2 * k) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hk : (Nat.factorial k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [pow_mul, Complex.I_sq]; field_simp [h2k, hk]

/-! ## Tadpole binomial cancellation (`34-f-19`) and renormalized formal series -/

private lemma polynomial_X_add_C_pow (a : ℂ) (n : ℕ) :
    (Polynomial.X + Polynomial.C a) ^ n = ∑ i ∈ Finset.range (n + 1),
      ((Nat.choose n i : ℂ) * a ^ (n - i)) • (Polynomial.X ^ i : Polynomial ℂ) := by
  rw [add_pow]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← map_pow, ← Polynomial.C_eq_natCast, Polynomial.smul_eq_C_mul, map_mul]; ring

/-- Tadpole binomial cancellation identity `ℍ((S_1 - ζ)^n) = ℍ₁((S_1 + ξ - ζ)^n)` (`34-f-19`,
`34_eng.tex:639-647`), where `ξ = (∑' j, u j) / 2`. -/
theorem wickOp_sub_C_pow (u : ℕ → ℝ) (ζ : ℂ) (n : ℕ) :
    wickOp u ((Polynomial.X - Polynomial.C ζ) ^ n) = wickOpNoTadpole u
      ((Polynomial.X + Polynomial.C ((((∑' j : ℕ, u j) / 2 : ℝ) : ℂ) - ζ)) ^ n) := by
  let ξ : ℂ := (((∑' j : ℕ, u j) / 2 : ℝ) : ℂ)
  have hsub : Polynomial.X - Polynomial.C ζ = Polynomial.X + Polynomial.C (-ζ) := by
    rw [sub_eq_add_neg, map_neg]
  rw [hsub, polynomial_X_add_C_pow, map_sum]
  simp_rw [map_smul, smul_eq_mul, wickOp_X_pow_eq_sum_wickOpNoTadpole u, Finset.mul_sum]
  have hpad : ∀ j ∈ Finset.range (n + 1), (∑ i ∈ Finset.range (j + 1),
      ((Nat.choose n j : ℂ) * (-ζ) ^ (n - j)) *
        ((Nat.choose j i : ℂ) * wickOpNoTadpole u (Polynomial.X ^ i) * ξ ^ (j - i))) =
      ∑ i ∈ Finset.range (n + 1), ((Nat.choose n j : ℂ) * (-ζ) ^ (n - j)) *
        ((Nat.choose j i : ℂ) * wickOpNoTadpole u (Polynomial.X ^ i) * ξ ^ (j - i)) := by
    intro j hj
    refine Finset.sum_subset
      (Finset.range_mono (Nat.succ_le_succ (Finset.mem_range_succ_iff.mp hj))) fun i _ hi ↦ ?_
    rw [Nat.choose_eq_zero_of_lt (not_lt.mp (Finset.mem_range.not.mp hi))]
    simp
  rw [Finset.sum_congr rfl hpad, Finset.sum_comm]
  rw [polynomial_X_add_C_pow, map_sum]
  simp_rw [map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := Finset.mem_range_succ_iff.mp hi
  have hdrop : ∑ j ∈ Finset.range (n + 1), ((Nat.choose n j : ℂ) * (-ζ) ^ (n - j)) *
      ((Nat.choose j i : ℂ) * wickOpNoTadpole u (Polynomial.X ^ i) * ξ ^ (j - i)) =
      ∑ j ∈ Finset.Ico i (n + 1), ((Nat.choose n j : ℂ) * (-ζ) ^ (n - j)) *
        ((Nat.choose j i : ℂ) * wickOpNoTadpole u (Polynomial.X ^ i) * ξ ^ (j - i)) := by
    refine (Finset.sum_subset (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)
      fun j hj₁ hj₂ ↦ ?_).symm
    rw [Finset.mem_range] at hj₁; rw [Finset.mem_Ico] at hj₂
    have hji : j < i := by omega
    rw [Nat.choose_eq_zero_of_lt hji]; simp
  rw [hdrop, Finset.sum_Ico_eq_sum_range, show n + 1 - i = n - i + 1 by omega]
  have hterm : ∀ k ∈ Finset.range (n - i + 1),
      ((Nat.choose n (i + k) : ℂ) * (-ζ) ^ (n - (i + k))) *
        ((Nat.choose (i + k) i : ℂ) * wickOpNoTadpole u (Polynomial.X ^ i) * ξ ^ (i + k - i)) =
      ((Nat.choose n i : ℂ) * wickOpNoTadpole u (Polynomial.X ^ i)) *
        (ξ ^ k * (-ζ) ^ (n - i - k) * ((Nat.choose (n - i) k : ℂ))) := fun k _ ↦ by
    have hcm := congrArg (Nat.cast (R := ℂ)) (Nat.choose_mul (Nat.le_add_right i k) (n := n))
    rw [Nat.add_sub_cancel_left i k] at hcm
    push_cast at hcm
    rw [show i + k - i = k by omega, show n - (i + k) = n - i - k by omega]
    calc ((Nat.choose n (i + k) : ℂ) * (-ζ) ^ (n - i - k)) *
          ((Nat.choose (i + k) i : ℂ) * wickOpNoTadpole u (Polynomial.X ^ i) * ξ ^ k)
        = ((Nat.choose n (i + k) : ℂ) * (Nat.choose (i + k) i : ℂ)) *
            wickOpNoTadpole u (Polynomial.X ^ i) * ξ ^ k * (-ζ) ^ (n - i - k) := by ring
      _ = ((Nat.choose n i : ℂ) * (Nat.choose (n - i) k : ℂ)) *
            wickOpNoTadpole u (Polynomial.X ^ i) * ξ ^ k * (-ζ) ^ (n - i - k) := by rw [hcm]
      _ = ((Nat.choose n i : ℂ) * wickOpNoTadpole u (Polynomial.X ^ i)) *
            (ξ ^ k * (-ζ) ^ (n - i - k) * (Nat.choose (n - i) k : ℂ)) := by ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← add_pow ξ (-ζ) (n - i), ← sub_eq_add_neg]
  ring

/-- Renormalized physical formal series in `s` (`34-f-17`). -/
noncomputable def renormPhysPhiSeries (β : ℕ → ℝ) (R : RegularizingData β) (θ Λ : ℝ) :
    PowerSeries ℂ := PowerSeries.mk fun j ↦
  (Complex.I ^ j / (Nat.factorial j : ℂ)) *
    wickOp (invRegBeta β R.ρ Λ) ((Polynomial.X - Polynomial.C (((R.r Λ + θ) / 2 : ℝ) : ℂ)) ^ j)

lemma renormPhysPhiSeries_def (β : ℕ → ℝ) (R : RegularizingData β) (θ Λ : ℝ) :
    renormPhysPhiSeries β R θ Λ = PowerSeries.mk fun j ↦
      (Complex.I ^ j / (Nat.factorial j : ℂ)) *
        wickOp (invRegBeta β R.ρ Λ)
          ((Polynomial.X - Polynomial.C (((R.r Λ + θ) / 2 : ℝ) : ℂ)) ^ j) := by rfl

@[simp]
lemma coeff_renormPhysPhiSeries (β : ℕ → ℝ) (R : RegularizingData β) (θ Λ : ℝ) (j : ℕ) :
    PowerSeries.coeff j (renormPhysPhiSeries β R θ Λ) =
      (Complex.I ^ j / (Nat.factorial j : ℂ)) *
        wickOp (invRegBeta β R.ρ Λ)
          ((Polynomial.X - Polynomial.C (((R.r Λ + θ) / 2 : ℝ) : ℂ)) ^ j) := by
  simp [renormPhysPhiSeries_def]

/-- Renormalized physical formal series in `λ` (`34-f-18`). -/
noncomputable def renormPhysZSeries (β : ℕ → ℝ) (R : RegularizingData β) (θ Λ : ℝ) :
    PowerSeries ℂ := PowerSeries.mk fun j ↦
  ((-1 : ℂ) ^ j / (Nat.factorial j : ℂ)) *
    wickOp (invRegBeta β R.ρ Λ)
      ((Polynomial.X - Polynomial.C (((R.r Λ + θ) / 2 : ℝ) : ℂ)) ^ (2 * j))

lemma renormPhysZSeries_def (β : ℕ → ℝ) (R : RegularizingData β) (θ Λ : ℝ) :
    renormPhysZSeries β R θ Λ = PowerSeries.mk fun j ↦
      ((-1 : ℂ) ^ j / (Nat.factorial j : ℂ)) *
        wickOp (invRegBeta β R.ρ Λ)
          ((Polynomial.X - Polynomial.C (((R.r Λ + θ) / 2 : ℝ) : ℂ)) ^ (2 * j)) := by rfl

@[simp]
lemma coeff_renormPhysZSeries (β : ℕ → ℝ) (R : RegularizingData β) (θ Λ : ℝ) (j : ℕ) :
    PowerSeries.coeff j (renormPhysZSeries β R θ Λ) =
      ((-1 : ℂ) ^ j / (Nat.factorial j : ℂ)) *
        wickOp (invRegBeta β R.ρ Λ)
          ((Polynomial.X - Polynomial.C (((R.r Λ + θ) / 2 : ℝ) : ℂ)) ^ (2 * j)) := by
  simp [renormPhysZSeries_def]

/-- Formal power-series phase shift identity `exp(-i s ζ) * physPhiSeries u` (`34-f-17`). -/
theorem exp_mul_physPhiSeries_eq (u : ℕ → ℝ) (ζ : ℂ) :
    PowerSeries.rescale (-Complex.I * ζ) (PowerSeries.exp ℂ) * physPhiSeries u =
      PowerSeries.mk fun j ↦ (Complex.I ^ j / (Nat.factorial j : ℂ)) *
        wickOp u ((Polynomial.X - Polynomial.C ζ) ^ j) := by
  ext n
  rw [mul_comm, PowerSeries.coeff_mul, PowerSeries.coeff_mk,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk, show Polynomial.X - Polynomial.C ζ =
      Polynomial.X + Polynomial.C (-ζ) by rw [sub_eq_add_neg, map_neg],
    polynomial_X_add_C_pow, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Finset.mem_range_succ_iff.mp hj
  have hn0 : (Nat.factorial n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hch := congrArg (Nat.cast (R := ℂ)) (Nat.choose_mul_factorial_mul_factorial hjn)
  push_cast at hch
  simp only [PowerSeries.coeff_rescale, PowerSeries.coeff_exp, coeff_physPhiSeries, map_smul,
    smul_eq_mul, one_div, map_inv₀, map_natCast]
  have hpow : (-Complex.I * ζ) ^ (n - j) * Complex.I ^ j = Complex.I ^ n * (-ζ) ^ (n - j) := by
    rw [show -Complex.I * ζ = Complex.I * (-ζ) by ring, mul_pow, mul_right_comm, ← pow_add,
      Nat.sub_add_cancel hjn]
  have hfac : ((Nat.factorial (n - j) : ℂ)⁻¹ * (Nat.factorial j : ℂ)⁻¹) =
      (Nat.choose n j : ℂ) / (Nat.factorial n : ℂ) := by
    have hj0 : (Nat.factorial j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hnj0 : (Nat.factorial (n - j) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - j))
    field_simp [hn0, hj0, hnj0]; rw [← hch]; ring
  calc (Complex.I ^ j / (Nat.factorial j : ℂ) * wickOp u (Polynomial.X ^ j)) *
        ((-Complex.I * ζ) ^ (n - j) * (Nat.factorial (n - j) : ℂ)⁻¹)
      = ((-Complex.I * ζ) ^ (n - j) * Complex.I ^ j) *
          (((Nat.factorial (n - j) : ℂ)⁻¹ * (Nat.factorial j : ℂ)⁻¹)) *
          wickOp u (Polynomial.X ^ j) := by ring
    _ = (Complex.I ^ n * (-ζ) ^ (n - j)) * ((Nat.choose n j : ℂ) / (Nat.factorial n : ℂ)) *
          wickOp u (Polynomial.X ^ j) := by rw [hpow, hfac]
    _ = (Complex.I ^ n / (Nat.factorial n : ℂ)) *
          (((Nat.choose n j : ℂ) * (-ζ) ^ (n - j)) * wickOp u (Polynomial.X ^ j)) := by ring

/-- Renormalized `Φ` formal series factored as `exp(-i s (r(Λ)+θ)/2) * physPhiSeries`
(`34-f-17`). -/
theorem renormPhysPhiSeries_eq_exp_mul (β : ℕ → ℝ) (R : RegularizingData β) (θ Λ : ℝ) :
    renormPhysPhiSeries β R θ Λ = PowerSeries.rescale
      (-Complex.I * (((R.r Λ + θ) / 2 : ℝ) : ℂ)) (PowerSeries.exp ℂ) *
        physPhiSeries (invRegBeta β R.ρ Λ) :=
  (exp_mul_physPhiSeries_eq (invRegBeta β R.ρ Λ) (((R.r Λ + θ) / 2 : ℝ) : ℂ)).symm

/-- Coefficientwise Hubbard–Stratonovich transform maps the `2k`-th term of `renormPhysPhiSeries`
to the `k`-th term of `renormPhysZSeries` (`34-r-8`). -/
theorem hubbardStratonovich_coeff_renormPhysPhiSeries (β : ℕ → ℝ) (R : RegularizingData β)
    {lam : ℝ} (hlam : 0 < lam) (θ Λ : ℝ) (k : ℕ) :
    (((4 * Real.pi * lam) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) * ∫ s : ℝ,
      Complex.exp (-(s : ℂ) ^ 2 / (4 * (lam : ℂ))) *
        (PowerSeries.coeff (2 * k) (renormPhysPhiSeries β R θ Λ) * (s : ℂ) ^ (2 * k)) =
      PowerSeries.coeff k (renormPhysZSeries β R θ Λ) * (lam : ℂ) ^ k := by
  rw [show (fun s : ℝ ↦ Complex.exp (-(s : ℂ) ^ 2 / (4 * (lam : ℂ))) *
      (PowerSeries.coeff (2 * k) (renormPhysPhiSeries β R θ Λ) * (s : ℂ) ^ (2 * k))) =
      fun s : ℝ ↦ PowerSeries.coeff (2 * k) (renormPhysPhiSeries β R θ Λ) *
        (Complex.exp (-(s : ℂ) ^ 2 / (4 * (lam : ℂ))) * (s : ℂ) ^ (2 * k)) from
      funext fun _ ↦ by ring,
    integral_const_mul, mul_left_comm, hubbard_monomial_even hlam k,
    coeff_renormPhysPhiSeries, coeff_renormPhysZSeries]
  have h2k : (Nat.factorial (2 * k) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hk : (Nat.factorial k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [pow_mul, Complex.I_sq]; field_simp [h2k, hk]

/-! ## Spectral shift quadratic identity (`34-r-10`) -/

/-- Shifting `β` by `α` shifts the finite quadratic action `S_0` by `∑ α_j a_j^2` (`34-r-10`). -/
theorem actionQuad_add_shift_seqProj (n : ℕ) (a b α : ℕ → ℝ) :
    actionQuad (seqProj n a) (fun j ↦ b j + α j) =
      actionQuad (seqProj n a) b + ∑ j ∈ Finset.range n, α j * (a j) ^ 2 := by
  simp_rw [actionQuad_seqProj, add_mul, Finset.sum_add_distrib]

/-- A uniform constant spectral shift `α` shifts `S_0` by `α * S_1` (`34-r-10`). -/
theorem actionQuad_add_const_seqProj (n : ℕ) (a b : ℕ → ℝ) (α : ℝ) :
    actionQuad (seqProj n a) (fun j ↦ b j + α) =
      actionQuad (seqProj n a) b + α * actionNormSq (seqProj n a) := by
  rw [actionQuad_add_shift_seqProj, actionNormSq_seqProj, Finset.mul_sum]

/-- Summable infinite-mode version of the uniform spectral shift identity (`34-r-10`). -/
theorem actionQuad_add_const_tsum {a b : ℕ → ℝ} (hb : Summable fun j ↦ b j * (a j) ^ 2)
    (ha : Summable fun j ↦ (a j) ^ 2) (α : ℝ) :
    actionQuad a (fun j ↦ b j + α) = actionQuad a b + α * actionNormSq a := by
  rw [actionQuad_def, actionQuad_def, actionNormSq_def]
  simp_rw [add_mul]
  rw [hb.tsum_add (ha.mul_left α), tsum_mul_left]

/-! ## Theorem 3 (`34-t-3`, `34-d-13`): Coefficientwise renormalization limit -/

private noncomputable def polyLinearLimitEval (val : ℕ → ℂ) : Polynomial ℂ →ₗ[ℂ] ℂ where
  toFun p := p.sum fun k c ↦ c * val k
  map_add' p q := Polynomial.sum_add_index p q _ (fun _ ↦ zero_mul _) fun _ _ _ ↦ add_mul _ _ _
  map_smul' a p := by
    rw [Polynomial.sum_eq_of_subset _ (fun k ↦ zero_mul (val k)) (Polynomial.support_smul a p)]
    simp [Polynomial.sum_def, Finset.mul_sum, smul_eq_mul, mul_assoc]

/-- Limiting tadpole-free Wick operator `ℍ₁` evaluated at the unregularized spectrum `β`
(`34-t-3`). -/
noncomputable def wickNoTadpoleLimit (β : ℕ → ℝ) : Polynomial ℂ →ₗ[ℂ] ℂ :=
  polyLinearLimitEval fun k ↦ ∑ P ∈ allNoTadpolePairings k,
    ((∏ C ∈ pairingComponents P, (2⁻¹ ^ C.card * bSum C.card β) : ℝ) : ℂ)

lemma wickNoTadpoleLimit_def (β : ℕ → ℝ) (p : Polynomial ℂ) : wickNoTadpoleLimit β p =
    p.sum fun k c ↦ c * ∑ P ∈ allNoTadpolePairings k,
      ((∏ C ∈ pairingComponents P, (2⁻¹ ^ C.card * bSum C.card β) : ℝ) : ℂ) := by rfl

@[simp]
lemma wickNoTadpoleLimit_X_pow (β : ℕ → ℝ) (k : ℕ) :
    wickNoTadpoleLimit β (Polynomial.X ^ k) = ∑ P ∈ allNoTadpolePairings k,
      ((∏ C ∈ pairingComponents P, (2⁻¹ ^ C.card * bSum C.card β) : ℝ) : ℂ) := by
  simp [wickNoTadpoleLimit, polyLinearLimitEval, Polynomial.X_pow_eq_monomial]

@[simp]
lemma wickNoTadpoleLimit_C (β : ℕ → ℝ) (a : ℂ) :
    wickNoTadpoleLimit β (Polynomial.C a) = a := by
  rw [wickNoTadpoleLimit_def,
    show ((Polynomial.C a).sum fun k c ↦ c * ∑ P ∈ allNoTadpolePairings k,
        ((∏ C ∈ pairingComponents P, (2⁻¹ ^ C.card * bSum C.card β) : ℝ) : ℂ)) =
      a * ∑ P ∈ allNoTadpolePairings 0,
        ((∏ C ∈ pairingComponents P, (2⁻¹ ^ C.card * bSum C.card β) : ℝ) : ℂ) from
      Polynomial.sum_C_index (zero_mul _)]
  have h1 : ∑ P ∈ allNoTadpolePairings 0,
      ((∏ C ∈ pairingComponents P, (2⁻¹ ^ C.card * bSum C.card β) : ℝ) : ℂ) = 1 := by
    have h0 : ∀ P ∈ allNoTadpolePairings 0, pairingComponents P = ∅ := fun P _ ↦ by
      by_contra hne
      obtain ⟨C, hC⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have h1 := one_le_card_of_mem_pairingComponents hC
      have hsum := sum_card_pairingComponents P
      rw [← Finset.add_sum_erase _ _ hC] at hsum; omega
    have hsum_eq : ∑ P ∈ allNoTadpolePairings 0,
        ((∏ C ∈ pairingComponents P, (2⁻¹ ^ C.card * bSum C.card β) : ℝ) : ℂ) =
        (#(allNoTadpolePairings 0) : ℂ) := by
      rw [Finset.sum_congr rfl fun P hP ↦ by rw [h0 P hP]]
      simp
    have hcard : #(allNoTadpolePairings 0) = 1 := by
      have hne : (allNoTadpolePairings 0).Nonempty := by
        by_contra hem
        rw [Finset.not_nonempty_iff_eq_empty] at hem
        have := wickOpNoTadpole_one (fun _ ↦ 0)
        rw [← pow_zero (Polynomial.X : Polynomial ℂ), wickOpNoTadpole_X_pow, hem,
          Finset.sum_empty] at this
        exact zero_ne_one this
      refine Finset.card_eq_one.mpr ⟨hne.choose, Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hne.choose_spec, fun P _ ↦ Finpartition.ext
          ((Finset.eq_empty_of_forall_notMem fun B hB ↦
            let ⟨x, _⟩ := P.nonempty_of_mem_parts hB; Fin.elim0 x.1).trans
            (Finset.eq_empty_of_forall_notMem fun B hB ↦
              let ⟨x, _⟩ := hne.choose.nonempty_of_mem_parts hB; Fin.elim0 x.1).symm)⟩⟩
    rw [hsum_eq, hcard, Nat.cast_one]
  rw [h1, mul_one]

@[simp]
lemma wickNoTadpoleLimit_one (β : ℕ → ℝ) : wickNoTadpoleLimit β 1 = 1 := by
  rw [← Polynomial.C_1, wickNoTadpoleLimit_C]

private lemma summable_invRegBeta_pow {β : ℕ → ℝ} (hβ : InBClass 2 β) (R : RegularizingData β)
    (Λ : ℝ) {m : ℕ} (hm : 2 ≤ m) : Summable (fun j ↦ (invRegBeta β R.ρ Λ j) ^ m) :=
  Summable.of_nonneg_of_le (fun j ↦ pow_nonneg (R.invRegBeta_nonneg hβ.pos Λ j) m)
    (fun j ↦ pow_le_pow_left₀ (R.invRegBeta_nonneg hβ.pos Λ j) (R.invRegBeta_le hβ.pos Λ j) m)
    (hβ.mono hm).summable

/-- Convergence of regularized tadpole-free Wick monomials `ℍ₁(S_1^k)` as `Λ → +∞` (`34-t-3`). -/
theorem tendsto_wickOpNoTadpole_invRegBeta {β : ℕ → ℝ} (hβ : InBClass 2 β)
    (R : RegularizingData β) (k : ℕ) :
    Tendsto (fun Λ : ℝ ↦ wickOpNoTadpole (invRegBeta β R.ρ Λ) (Polynomial.X ^ k))
      atTop (𝓝 (wickNoTadpoleLimit β (Polynomial.X ^ k))) := by
  simp_rw [wickOpNoTadpole_X_pow, wickNoTadpoleLimit_X_pow]
  refine tendsto_finsetSum _ fun P hP ↦ ?_
  have hterm : Tendsto (fun Λ : ℝ ↦
      ((∏ C ∈ pairingComponents P, (2⁻¹ ^ C.card *
        ∑' j : ℕ, (invRegBeta β R.ρ Λ j) ^ C.card) : ℝ) : ℂ)) atTop
      (𝓝 ((∏ C ∈ pairingComponents P, (2⁻¹ ^ C.card * bSum C.card β) : ℝ) : ℂ)) :=
    continuous_ofReal.continuousAt.tendsto.comp <| tendsto_finsetProd _ fun C hC ↦
      tendsto_const_nhds.mul <| tendsto_bSum_invRegBeta
        (two_le_card_of_mem_pairingComponents hP hC) hβ R
  refine hterm.congr' (R.summable_invRegBeta.mono fun Λ hΛ₁ ↦ ?_)
  have hu : ∀ m : ℕ, 1 ≤ m → m ≤ k → Summable (fun j : ℕ ↦ (invRegBeta β R.ρ Λ j) ^ m) := by
    intro m hm _
    rcases eq_or_lt_of_le hm with rfl | hm2
    · simpa only [pow_one] using hΛ₁
    · exact summable_invRegBeta_pow hβ R Λ hm2
  dsimp only
  rw [(pairingDiagramVal_eq_prod_cycle (mem_allNoTadpolePairings_iff.mp hP).1 hu).2]

/-- Convergence of counterterm-shifted regularized Wick polynomials `ℍ((S_1 - ζ(Λ))^n)`
as `Λ → +∞` (`34-t-3`). -/
theorem tendsto_wickOp_sub_invRegBeta {β : ℕ → ℝ} (hβ : InBClass 2 β)
    (R : RegularizingData β) (θ : ℝ) (n : ℕ) :
    Tendsto (fun Λ : ℝ ↦ wickOp (invRegBeta β R.ρ Λ)
        ((Polynomial.X - Polynomial.C (((R.r Λ + θ) / 2 : ℝ) : ℂ)) ^ n))
      atTop (𝓝 (wickNoTadpoleLimit β
        ((Polynomial.X + Polynomial.C (((R.κ - θ) / 2 : ℝ) : ℂ)) ^ n))) := by
  have hshift : Tendsto (fun Λ : ℝ ↦
      ((((∑' j : ℕ, invRegBeta β R.ρ Λ j) / 2 : ℝ) : ℂ) -
        (((R.r Λ + θ) / 2 : ℝ) : ℂ))) atTop
      (𝓝 (((R.κ - θ) / 2 : ℝ) : ℂ)) := by
    refine (continuous_ofReal.continuousAt.tendsto.comp
      ((R.tendsto_asymptotic.sub_const θ).div_const 2)).congr fun Λ ↦ by
        dsimp only [Function.comp_apply]; push_cast; ring
  have hpoly_lim : wickNoTadpoleLimit β
      ((Polynomial.X + Polynomial.C (((R.κ - θ) / 2 : ℝ) : ℂ)) ^ n) =
      ∑ i ∈ Finset.range (n + 1), (Nat.choose n i : ℂ) *
        ((((R.κ - θ) / 2 : ℝ) : ℂ) ^ (n - i)) *
        wickNoTadpoleLimit β (Polynomial.X ^ i) := by
    rw [polynomial_X_add_C_pow, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]
  rw [hpoly_lim]
  have hsum : Tendsto (fun Λ : ℝ ↦ ∑ i ∈ Finset.range (n + 1), (Nat.choose n i : ℂ) *
      (((((∑' j : ℕ, invRegBeta β R.ρ Λ j) / 2 : ℝ) : ℂ) -
        (((R.r Λ + θ) / 2 : ℝ) : ℂ)) ^ (n - i)) *
      wickOpNoTadpole (invRegBeta β R.ρ Λ) (Polynomial.X ^ i)) atTop
      (𝓝 (∑ i ∈ Finset.range (n + 1), (Nat.choose n i : ℂ) *
        ((((R.κ - θ) / 2 : ℝ) : ℂ) ^ (n - i)) *
        wickNoTadpoleLimit β (Polynomial.X ^ i))) :=
    tendsto_finsetSum (Finset.range (n + 1)) fun i _ ↦
      (tendsto_const_nhds.mul (hshift.pow (n - i))).mul
        (tendsto_wickOpNoTadpole_invRegBeta hβ R i)
  refine hsum.congr fun Λ ↦ ?_
  rw [wickOp_sub_C_pow, polynomial_X_add_C_pow, map_sum]
  exact (Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]).symm

/-- Theorem 3 (`34-t-3`, `34-f-17`): every `k`-th coefficient of the renormalized formal `Φ`-series
converges as `Λ → +∞` to the finite tadpole-free coefficient. -/
theorem tendsto_coeff_renormPhysPhiSeries {β : ℕ → ℝ} (hβ : InBClass 2 β)
    (R : RegularizingData β) (θ : ℝ) (k : ℕ) :
    Tendsto (fun Λ : ℝ ↦ PowerSeries.coeff k (renormPhysPhiSeries β R θ Λ)) atTop
      (𝓝 ((Complex.I ^ k / (Nat.factorial k : ℂ)) * wickNoTadpoleLimit β
        ((Polynomial.X + Polynomial.C (((R.κ - θ) / 2 : ℝ) : ℂ)) ^ k))) := by
  simp_rw [coeff_renormPhysPhiSeries]
  exact tendsto_const_nhds.mul (tendsto_wickOp_sub_invRegBeta hβ R θ k)

/-- Theorem 3 (`34-t-3`, `34-f-18`): every `k`-th coefficient of the renormalized formal `Z`-series
converges as `Λ → +∞` to the finite tadpole-free coefficient. -/
theorem tendsto_coeff_renormPhysZSeries {β : ℕ → ℝ} (hβ : InBClass 2 β)
    (R : RegularizingData β) (θ : ℝ) (k : ℕ) :
    Tendsto (fun Λ : ℝ ↦ PowerSeries.coeff k (renormPhysZSeries β R θ Λ)) atTop
      (𝓝 (((-1 : ℂ) ^ k / (Nat.factorial k : ℂ)) * wickNoTadpoleLimit β
        ((Polynomial.X + Polynomial.C (((R.κ - θ) / 2 : ℝ) : ℂ)) ^ (2 * k)))) := by
  simp_rw [coeff_renormPhysZSeries]
  exact tendsto_const_nhds.mul (tendsto_wickOp_sub_invRegBeta hβ R θ (2 * k))

/-- Admissibility of the phase counterterm `-s * (r(Λ) + θ) / 2` for `physPhiSeries`
(`34-d-13`, `34-f-17`, `34-t-3`). -/
theorem isAdmissibleRenormShift_physPhi {β : ℕ → ℝ} (R : RegularizingData β) (θ : ℝ) :
    IsAdmissibleRenormShift (fun Λ s : ℝ ↦ -s * (R.r Λ + θ) / 2) := by
  rw [isAdmissibleRenormShift_def]; refine Or.inr ⟨fun s hs ↦ ?_, fun Λ ↦ ?_⟩
  · have heq : (fun Λ : ℝ ↦ |-s * (R.r Λ + θ) / 2|) =
        fun Λ ↦ (|s| / 2) * |R.r Λ + θ| := funext fun Λ ↦ by
      rw [abs_div, abs_mul, abs_neg, abs_of_pos (two_pos : (0 : ℝ) < 2)]; ring
    rw [heq]
    exact (tendsto_abs_atTop_atTop.comp
      (R.tendsto_r_atTop.atTop_add tendsto_const_nhds)).const_mul_atTop
      (div_pos (abs_pos.mpr hs) two_pos)
  · simpa using ((by fun_prop : Continuous fun s : ℝ ↦ -s * (R.r Λ + θ) / 2).continuousAt
      (x := 0)).tendsto

/-- Admissibility of the effective quadratic counterterm `-λ * (r(Λ) + θ)` for `physZSeries`
(`34-d-13`, `34-r-10`, `34-f-18`, `34-t-3`). -/
theorem isAdmissibleRenormShift_physZ {β : ℕ → ℝ} (R : RegularizingData β) (θ : ℝ) :
    IsAdmissibleRenormShift (fun Λ lam : ℝ ↦ -lam * (R.r Λ + θ)) := by
  rw [isAdmissibleRenormShift_def]; refine Or.inr ⟨fun lam hlam ↦ ?_, fun Λ ↦ ?_⟩
  · have heq : (fun Λ : ℝ ↦ |-lam * (R.r Λ + θ)|) = fun Λ ↦ |lam| * |R.r Λ + θ| :=
      funext fun Λ ↦ by rw [abs_mul, abs_neg]
    rw [heq]
    exact (tendsto_abs_atTop_atTop.comp
      (R.tendsto_r_atTop.atTop_add tendsto_const_nhds)).const_mul_atTop (abs_pos.mpr hlam)
  · simpa using ((by fun_prop : Continuous fun lam : ℝ ↦ -lam * (R.r Λ + θ)).continuousAt
      (x := 0)).tendsto

@[simp]
lemma wickNoTadpoleLimit_X (β : ℕ → ℝ) : wickNoTadpoleLimit β Polynomial.X = 0 := by
  rw [← pow_one (Polynomial.X : Polynomial ℂ), wickNoTadpoleLimit_X_pow]
  have hem : allNoTadpolePairings 1 = ∅ := by
    by_contra hne
    obtain ⟨P, hP⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have := wickOpNoTadpole_X (fun _ ↦ 0)
    rw [← pow_one (Polynomial.X : Polynomial ℂ), wickOpNoTadpole_X_pow] at this
    have hpos : ∑ Q ∈ allNoTadpolePairings 1, (pairingDiagramVal (fun _ ↦ 0) Q : ℂ) =
        (#(allNoTadpolePairings 1) : ℂ) := by
      have hterm : ∀ Q ∈ allNoTadpolePairings 1, (pairingDiagramVal (fun _ ↦ 0) Q : ℂ) = 1 :=
        fun Q hQ ↦ by
          have hs : ∀ m : ℕ, 1 ≤ m → m ≤ 1 → Summable (fun _ : ℕ ↦ (0 : ℝ) ^ m) :=
            fun _ hm _ ↦ (summable_zero : Summable (fun _ : ℕ ↦ (0 : ℝ))).congr
              fun _ ↦ (zero_pow (Nat.ne_of_gt hm)).symm
          rw [(pairingDiagramVal_eq_prod_cycle (mem_allNoTadpolePairings_iff.mp hQ).1 hs).2]
          exfalso
          have hsum := sum_card_pairingComponents Q
          rcases (pairingComponents Q).eq_empty_or_nonempty with hemp | ⟨C, hC⟩
          · rw [hemp, Finset.sum_empty] at hsum; omega
          · have h2 := two_le_card_of_mem_pairingComponents hQ hC
            have hle : C.card ≤ ∑ D ∈ pairingComponents Q, D.card :=
              Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hC
            omega
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hpos] at this
    exact (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨P, hP⟩).ne') this
  rw [hem, Finset.sum_empty]

theorem wickNoTadpoleLimit_X_sq {β : ℕ → ℝ} (hβ : InBClass 2 β) (hβ1 : ¬ InBClass 1 β) :
    wickNoTadpoleLimit β (Polynomial.X ^ 2) = ((bSum 2 β / 2 : ℝ) : ℂ) := by
  let R := canonicalRegularizingData hβ hβ1
  have h1 := tendsto_wickOpNoTadpole_invRegBeta hβ R 2
  have h2 : Tendsto (fun Λ : ℝ ↦ wickOpNoTadpole (invRegBeta β R.ρ Λ) (Polynomial.X ^ 2))
      atTop (𝓝 ((bSum 2 β / 2 : ℝ) : ℂ)) := by
    refine (continuous_ofReal.continuousAt.tendsto.comp
      ((tendsto_bSum_invRegBeta (le_refl 2) hβ R).div_const 2)).congr fun Λ ↦ ?_
    dsimp only [Function.comp_apply]
    rw [wickOpNoTadpole_invRegBeta_X_sq, bSum_def]
    simp_rw [regBeta_inv_eq]
  exact tendsto_nhds_unique h1 h2

theorem wickNoTadpoleLimit_X_cube {β : ℕ → ℝ} (hβ : InBClass 2 β) (hβ1 : ¬ InBClass 1 β) :
    wickNoTadpoleLimit β (Polynomial.X ^ 3) = ((bSum 3 β : ℝ) : ℂ) := by
  let R := canonicalRegularizingData hβ hβ1
  have h1 := tendsto_wickOpNoTadpole_invRegBeta hβ R 3
  have h2 : Tendsto (fun Λ : ℝ ↦ wickOpNoTadpole (invRegBeta β R.ρ Λ) (Polynomial.X ^ 3))
      atTop (𝓝 ((bSum 3 β : ℝ) : ℂ)) := by
    refine (continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_bSum_invRegBeta (by decide : 2 ≤ 3) hβ R)).congr fun Λ ↦ ?_
    dsimp only [Function.comp_apply]
    rw [wickOpNoTadpole_invRegBeta_X_cube, bSum_def]
    simp_rw [regBeta_inv_eq]
  exact tendsto_nhds_unique h1 h2

end Papers.arxiv_2504_12818

