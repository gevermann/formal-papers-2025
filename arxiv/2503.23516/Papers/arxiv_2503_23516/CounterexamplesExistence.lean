module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natasha S. Sharma, Giordano Tierra,
   "Unconditionally Energy Stable Second-Order Numerical Scheme for a Microemulsion Model",
   arXiv:2503.23516v1, https://arxiv.org/abs/2503.23516v1, DOI: https://doi.org/10.1137/24m168060x.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_23516.PolyInterval

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Counterexamples and Sharpness Checks for Fully Discrete Existence (Section 3.2)

Explicit Sobolev and polynomial results for Section 3.2 Lemma 3.5 of
`ME_GTCNSS.tex`:
- **Formalization note 3 (`z = σ^{n+1} + σ^n ∈ zeroMeanSubmodule`)**:
  `not_mem_zeroMean_sigmaSum_of_nonzero_mean` and
  `exists_solvesFullyDiscreteStep_sigmaSum_not_mem_zeroMean` refute the source proof's zero-mean
  change of variables when `∫_Ω σ^n ≠ 0`.
- **Hypothesis-necessity sharpness check**: `not_exists_fullyDiscreteStep_polynomials` shows
  that Section 3.1's standing finite-element finite-dimensionality assumption cannot be dropped
  over the full polynomial space `polySubmodule = ℝ[x]`.

Counterexamples to Lemma 3.2 and Corollary 3.3 live in
`Papers.«arxiv-2503.23516».Counterexamples`, and hypothesis-necessity checks for the iterative
algorithm (Lemma 3.6 and Remark 3) live in `Papers.«arxiv-2503.23516».CounterexamplesIterative`.

## Main declarations

All public declarations below live in `namespace Papers.«arxiv-2503.23516»`:
- **Formalization note 3 (Lemma 3.5 `z ∈ zeroMean`)**:
  `not_mem_zeroMean_sigmaSum_of_nonzero_mean`,
  `exists_solvesFullyDiscreteStep_sigmaSum_not_mem_zeroMean`.
- **Finite-dimensionality sharpness check**:
  `not_exists_fullyDiscreteStep_polynomials`.

## Source correspondence

`ME_GTCNSS.tex` (`arXiv:2503.23516`):
- **Section 3.2, Lemma 3.5 (lines 600--880)**:
  `not_mem_zeroMean_sigmaSum_of_nonzero_mean`,
  `exists_solvesFullyDiscreteStep_sigmaSum_not_mem_zeroMean`,
  `not_exists_fullyDiscreteStep_polynomials`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Sobolev.PoincareQuotient TauCeti TopologicalSpace
open scoped ENNReal Gradient InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2503_23516

local instance instIsFiniteMeasureUnitIntervalCounterexamplesExistence :
    IsFiniteMeasure (volume.restrict (unitIntervalOpens : Set ℝ)) :=
  unitIntervalOpens_coe.symm ▸ Real.isFiniteMeasure_restrict_Ioo 0 1

/-! ### Private `unitBox1D` and polynomial degree helpers -/

section Helpers

private lemma unitBox1D_pos_vol :
    0 < volume.real (unitBox1D : Set (EuclideanSpace ℝ (Fin 1))) := by
  have hbd : Bornology.IsBounded (unitBox1D : Set (EuclideanSpace ℝ (Fin 1))) := by
    rw [unitBox1D_def]; exact isBounded_polyhedronBox _ _
  have hfin : volume (unitBox1D : Set (EuclideanSpace ℝ (Fin 1))) < ∞ :=
    (measure_mono subset_closure).trans_lt hbd.isCompact_closure.measure_lt_top
  have hne : (unitBox1D : Set (EuclideanSpace ℝ (Fin 1))).Nonempty := by
    rw [unitBox1D_def]; exact nonempty_polyhedronBox fun _ ↦ zero_lt_one
  exact ENNReal.toReal_pos (unitBox1D.isOpen.measure_pos volume hne).ne' hfin.ne

private lemma unitBox1D_measure_ne_zero :
    volume (unitBox1D : Set (EuclideanSpace ℝ (Fin 1))) ≠ 0 := fun h0 ↦ by
  have hp := unitBox1D_pos_vol
  rw [measureReal_def, h0, ENNReal.toReal_zero] at hp; exact lt_irrefl 0 hp

private lemma unitBox1D_value_const_ae (c : ℝ) :
    ∀ᵐ x ∂volume.restrict (unitBox1D : Set (EuclideanSpace ℝ (Fin 1))),
      W1p.value (W1p.const (mu := volume) (Omega := unitBox1D) (p := 2) c) x = c := by
  rw [W1p.value_const]
  filter_upwards [Lp.coeFn_const 2
    (volume.restrict (unitBox1D : Set (EuclideanSpace ℝ (Fin 1)))) c] with x hx
  rw [hx, Function.const_apply]

private lemma steady_const_step_abstract
    {F : Type*} [MeasurableSpace F] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [BorelSpace F] {mu : Measure F} [mu.IsAddHaarMeasure]
    {Omega : Opens F} [IsFiniteMeasure (mu.restrict (Omega : Set F))]
    (Phi_h M_h Sigma_h : Submodule ℝ (W1p mu Omega 2))
    {c : ℝ} (hc_f0 : f0Deriv 1 c = 0)
    (φc : Phi_h) (hφc : (φc : W1p mu Omega 2) = W1p.const c)
    (σ_n σ_next : Sigma_h) {d : ℝ} (hσn : (σ_n : W1p mu Omega 2) = W1p.const d)
    (hσnext : (σ_next : W1p mu Omega 2) = 0) :
    SolvesFullyDiscreteStep 1 1 1 1 1 1 1 Phi_h M_h Sigma_h φc 0 σ_n φc 0 σ_next := by
  rw [solvesFullyDiscreteStep_def]
  have h0M : ((0 : M_h) : W1p mu Omega 2) = 0 := rfl
  have hc_val : ∀ᵐ x ∂mu.restrict (Omega : Set F), W1p.value (φc : W1p mu Omega 2) x = c := by
    rw [hφc, W1p.value_const]
    filter_upwards [Lp.coeFn_const 2 (mu.restrict (Omega : Set F)) c] with x hx
    rw [hx, Function.const_apply]
  have hc_grad : ∀ᵐ x ∂mu.restrict (Omega : Set F),
      W1p.gradient (φc : W1p mu Omega 2) x = 0 := by
    rw [hφc, W1p.gradient_const]
    filter_upwards [Lp.coeFn_zero F 2 (mu.restrict (Omega : Set F))] with x hx
    rw [hx, Pi.zero_apply]
  refine ⟨fun μbar ↦ ?_, fun φbar ↦ ?_, fun σbar ↦ ?_⟩
  · rw [sub_self, h0M, halfAvg_self, l2Inner_zero_left, l2GradInner_zero_left]; norm_num
  · have hi1 : ∫ x in (Omega : Set F),
        f0Secant 1 (W1p.value (φc : W1p mu Omega 2) x) (W1p.value (φc : W1p mu Omega 2) x) *
          W1p.value (φbar : W1p mu Omega 2) x ∂mu = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hc_val] with x hx; rw [hx, f0Secant_self, hc_f0, zero_mul]; rfl
    have hi2 : ∫ x in (Omega : Set F),
        gCoeffDeriv 1 (W1p.value (halfAvg (φc : W1p mu Omega 2) φc) x) *
          ((‖W1p.gradient (φc : W1p mu Omega 2) x‖ ^ 2 +
            ‖W1p.gradient (φc : W1p mu Omega 2) x‖ ^ 2) / 2) *
          W1p.value (φbar : W1p mu Omega 2) x ∂mu = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hc_grad] with x hx
      rw [hx, norm_zero, zero_pow two_ne_zero, add_zero, zero_div, mul_zero, zero_mul]; rfl
    have hi3 : ∫ x in (Omega : Set F),
        ((gCoeff 1 1 (W1p.value (φc : W1p mu Omega 2) x) +
          gCoeff 1 1 (W1p.value (φc : W1p mu Omega 2) x)) / 2) *
          ⟪W1p.gradient (halfAvg (φc : W1p mu Omega 2) φc) x,
            W1p.gradient (φbar : W1p mu Omega 2) x⟫_ℝ ∂mu = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hc_grad] with x hx; rw [halfAvg_self, hx, inner_zero_left, mul_zero]; rfl
    rw [hi1, hi2, hi3, hσnext, hσn, halfAvg_def, zero_add, l2GradInner_smul_left,
      l2GradInner_const_left, h0M, halfAvg_self, l2Inner_zero_left]; norm_num
  · rw [hσnext, hφc, l2Inner_zero_left, l2GradInner_const_left]

private lemma degree_C_mul_le (a : ℝ) (p : Polynomial ℝ) :
    (Polynomial.C a * p).degree ≤ p.degree := by
  by_cases ha : a = 0 <;> [simp [ha]; rw [Polynomial.degree_C_mul ha]]

private lemma degree_derivative_le_pred {p : Polynomial ℝ} {n : ℕ}
    (hp : p.degree ≤ ((n + 1 : ℕ) : WithBot ℕ)) :
    p.derivative.degree ≤ (n : WithBot ℕ) := by
  rw [Polynomial.degree_le_iff_coeff_zero]
  intro m hm
  rw [Polynomial.coeff_derivative]
  have hm1 : n + 1 < m + 1 := Nat.succ_lt_succ (WithBot.coe_lt_coe.mp hm)
  simp [Polynomial.coeff_eq_zero_of_degree_lt (hp.trans_lt (WithBot.coe_lt_coe.2 hm1))]

private lemma degree_le_add_one_of_derivative_degree_le {p : Polynomial ℝ} {n : ℕ}
    (hp : p.derivative.degree ≤ (n : WithBot ℕ)) :
    p.degree ≤ ((n + 1 : ℕ) : WithBot ℕ) := by
  rw [Polynomial.degree_le_iff_coeff_zero]
  intro m hm
  have hm' : n + 1 < m := WithBot.coe_lt_coe.mp hm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hk : n < k := by omega
  have hdk : p.derivative.coeff k = 0 :=
    Polynomial.coeff_eq_zero_of_degree_lt (hp.trans_lt (WithBot.coe_lt_coe.2 hk))
  rw [Polynomial.coeff_derivative] at hdk
  have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  exact (mul_eq_zero.mp hdk).resolve_right (by simpa using hne)

private lemma degree_mul_le_add_nat {p q : Polynomial ℝ} {a b : ℕ}
    (hp : p.degree ≤ (a : WithBot ℕ)) (hq : q.degree ≤ (b : WithBot ℕ)) :
    (p * q).degree ≤ ((a + b : ℕ) : WithBot ℕ) :=
  (Polynomial.degree_mul_le p q).trans (by simpa only [Nat.cast_add] using add_le_add hp hq)

private lemma degree_pow_le_mul_nat {p : Polynomial ℝ} {a : ℕ}
    (hp : p.degree ≤ (a : WithBot ℕ)) (k : ℕ) :
    (p ^ k).degree ≤ ((k * a : ℕ) : WithBot ℕ) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Nat.succ_mul, add_comm]; exact degree_mul_le_add_nat hp ih

private lemma degree_pow_mul_pow_lt {p q : Polynomial ℝ} {a b : ℕ}
    (hp : p.degree ≤ (a : WithBot ℕ)) (hq : q.degree ≤ (b : WithBot ℕ))
    (i j N : ℕ) (h : i * a + j * b < N) :
    (p ^ i * q ^ j).degree < (N : WithBot ℕ) :=
  (degree_mul_le_add_nat (degree_pow_le_mul_nat hp i)
    (degree_pow_le_mul_nat hq j)).trans_lt (WithBot.coe_lt_coe.2 h)

private lemma degree_add4_lt {a b c d : Polynomial ℝ} {N : WithBot ℕ}
    (ha : a.degree < N) (hb : b.degree < N) (hc : c.degree < N) (hd : d.degree < N) :
    (a + b + c + d).degree < N :=
  (Polynomial.degree_add_le _ _).trans_lt (max_lt
    ((Polynomial.degree_add_le _ _).trans_lt (max_lt
      ((Polynomial.degree_add_le _ _).trans_lt (max_lt ha hb)) hc)) hd)

private lemma coeff_mul_add_of_degree_le {p q : Polynomial ℝ} {m n : ℕ}
    (hp : p.degree ≤ (m : WithBot ℕ)) (hq : q.degree ≤ (n : WithBot ℕ)) :
    (p * q).coeff (m + n) = p.coeff m * q.coeff n := by
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (m, n)]
  · rintro ⟨i, j⟩ hij hne
    rw [Finset.mem_antidiagonal] at hij
    rcases ne_iff_lt_or_gt.mp (show i ≠ m by
      intro him; apply hne; ext <;> [exact him; omega]) with hi | hi
    · have hj : n < j := by omega
      rw [Polynomial.coeff_eq_zero_of_degree_lt (hq.trans_lt (WithBot.coe_lt_coe.2 hj)), mul_zero]
    · rw [Polynomial.coeff_eq_zero_of_degree_lt (hp.trans_lt (WithBot.coe_lt_coe.2 hi)), zero_mul]
  · simp

private lemma p0_poly_props :
    let p0 : Polynomial ℝ := Polynomial.X ^ 2 * (1 - Polynomial.X) ^ 2
    p0.degree = (4 : ℕ) ∧ p0.coeff 4 = 1 ∧
      p0.derivative.eval 0 = 0 ∧ p0.derivative.eval 1 = 0 ∧
      ∫ x in (0 : ℝ)..1, p0.derivative.derivative.eval x = 0 := by
  dsimp only
  let p0 : Polynomial ℝ := Polynomial.X ^ 2 * (1 - Polynomial.X) ^ 2
  have hp0_eq : p0 = Polynomial.X ^ 4 - 2 * Polynomial.X ^ 3 + Polynomial.X ^ 2 := by
    dsimp only [p0]; ring
  have hdeg : p0.degree = (4 : ℕ) := by
    rw [hp0_eq]
    have h3 : (-(2 * Polynomial.X ^ 3 : Polynomial ℝ)).degree < (4 : WithBot ℕ) := by
      rw [Polynomial.degree_neg, show (2 : Polynomial ℝ) = Polynomial.C 2 from rfl]
      exact (degree_C_mul_le _ _).trans_lt
        (by rw [Polynomial.degree_X_pow]; exact WithBot.coe_lt_coe.2 (by decide))
    have h2 : (Polynomial.X ^ 2 : Polynomial ℝ).degree < (4 : WithBot ℕ) := by
      rw [Polynomial.degree_X_pow 2]; exact WithBot.coe_lt_coe.2 (by decide)
    have h1 : (-(2 * Polynomial.X ^ 3 : Polynomial ℝ) + Polynomial.X ^ 2).degree <
        (Polynomial.X ^ 4 : Polynomial ℝ).degree := by
      rw [Polynomial.degree_X_pow 4]; exact (Polynomial.degree_add_le _ _).trans_lt (max_lt h3 h2)
    rw [sub_eq_add_neg, add_assoc, Polynomial.degree_add_eq_left_of_degree_lt h1,
      Polynomial.degree_X_pow 4]
  have hc4 : p0.coeff 4 = 1 := by
    rw [hp0_eq, sub_eq_add_neg, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_neg,
      show (2 : Polynomial ℝ) = Polynomial.C 2 from rfl, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_X_pow, Polynomial.coeff_X_pow]; norm_num
  have hp0d : p0.derivative = Polynomial.C 4 * Polynomial.X ^ 3 -
      Polynomial.C 6 * Polynomial.X ^ 2 + Polynomial.C 2 * Polynomial.X := by
    rw [hp0_eq]
    simp only [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_mul,
      Polynomial.derivative_ofNat, zero_mul, zero_add, Polynomial.derivative_X_pow]
    norm_num
    rw [show (2 : Polynomial ℝ) * (Polynomial.C 3 * Polynomial.X ^ 2) =
        Polynomial.C 6 * Polynomial.X ^ 2 by
      rw [show (2 : Polynomial ℝ) = Polynomial.C 2 from rfl, ← mul_assoc, ← Polynomial.C_mul]
      norm_num]
  have hd0 : p0.derivative.eval 0 = 0 := by rw [hp0d]; simp
  have hd1 : p0.derivative.eval 1 = 0 := by rw [hp0d]; simp; norm_num
  have hint : ∫ x in (0 : ℝ)..1, p0.derivative.derivative.eval x = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ ↦ p0.derivative.eval x)
      (fun x _ ↦ p0.derivative.hasDerivAt x)
      (p0.derivative.derivative.continuous.intervalIntegrable (μ := volume) 0 1),
      hd1, hd0, sub_self]
  exact ⟨hdeg, hc4, hd0, hd1, hint⟩

private abbrev secantPoly (h0 : ℝ) (pφ p0 : Polynomial ℝ) : Polynomial ℝ :=
  pφ ^ 5 + pφ ^ 4 * p0 + pφ ^ 3 * p0 ^ 2 + pφ ^ 2 * p0 ^ 3 + pφ * p0 ^ 4 + p0 ^ 5 +
    Polynomial.C (h0 - 2) * (pφ ^ 3 + pφ ^ 2 * p0 + pφ * p0 ^ 2 + p0 ^ 3) +
    Polynomial.C (1 - 2 * h0) * (pφ + p0)

private abbrev secantRem (g2 g0 lam : ℝ) (pφ p0 pμ : Polynomial ℝ) : Polynomial ℝ :=
  Polynomial.C (g2 / 2 : ℝ) * (Polynomial.C (1 / 2 : ℝ) * (pφ + p0)) *
      (pφ.derivative ^ 2 + p0.derivative ^ 2) -
    (Polynomial.C (1 / 2 : ℝ) *
        (Polynomial.C g2 * (pφ ^ 2 + p0 ^ 2) + Polynomial.C (2 * g0)) *
      (Polynomial.C (1 / 2 : ℝ) * (pφ + p0)).derivative).derivative +
    Polynomial.C lam *
      (Polynomial.C (1 / 2 : ℝ) * (pφ + p0)).derivative.derivative.derivative.derivative -
    Polynomial.C (1 / 2 : ℝ) * pμ

private lemma poly_rem_degree_lt {g2 g0 lam : ℝ} {pφ p0 pμ : Polynomial ℝ}
    {d : ℕ} (hd : 4 ≤ d) (hpφ : pφ.degree ≤ (d : WithBot ℕ))
    (hp0 : p0.degree ≤ (4 : WithBot ℕ)) (hpμ : pμ.degree ≤ ((d + 2 : ℕ) : WithBot ℕ))
    (N : ℕ) (hN1 : 3 * d - 2 < N) (hN2 : d + 2 < N) :
    (secantRem g2 g0 lam pφ p0 pμ).degree < (N : WithBot ℕ) := by
  have hp0d : p0.degree ≤ (d : WithBot ℕ) := hp0.trans (WithBot.coe_le_coe.2 hd)
  have hhalf : (Polynomial.C (1 / 2 : ℝ) * (pφ + p0)).degree ≤ (d : WithBot ℕ) :=
    (degree_C_mul_le _ _).trans ((Polynomial.degree_add_le _ _).trans (max_le hpφ hp0d))
  have hdd : (d : WithBot ℕ) = ((d - 1 + 1 : ℕ) : WithBot ℕ) := congrArg _ (by omega)
  have hpφ' := degree_derivative_le_pred (hpφ.trans_eq hdd)
  have hp0' := degree_derivative_le_pred (hp0d.trans_eq hdd)
  have hhalf' := degree_derivative_le_pred (hhalf.trans_eq hdd)
  have hPg1 : (Polynomial.C (g2 / 2 : ℝ) * (Polynomial.C (1 / 2 : ℝ) * (pφ + p0)) *
      (pφ.derivative ^ 2 + p0.derivative ^ 2)).degree ≤ ((3 * d - 2 : ℕ) : WithBot ℕ) := by
    have hmul := degree_mul_le_add_nat ((degree_C_mul_le (g2 / 2) _).trans hhalf)
      ((Polynomial.degree_add_le _ _).trans (max_le
        (degree_pow_le_mul_nat hpφ' 2) (degree_pow_le_mul_nat hp0' 2)))
    rwa [show d + 2 * (d - 1) = 3 * d - 2 by omega] at hmul
  have hPgc' : (Polynomial.C (1 / 2 : ℝ) *
      (Polynomial.C g2 * (pφ ^ 2 + p0 ^ 2) + Polynomial.C (2 * g0)) *
      (Polynomial.C (1 / 2 : ℝ) * (pφ + p0)).derivative).derivative.degree ≤
      ((3 * d - 2 : ℕ) : WithBot ℕ) := by
    have hsq : (Polynomial.C g2 * (pφ ^ 2 + p0 ^ 2) + Polynomial.C (2 * g0)).degree ≤
        ((2 * d : ℕ) : WithBot ℕ) :=
      (Polynomial.degree_add_le _ _).trans (max_le ((degree_C_mul_le _ _).trans
        ((Polynomial.degree_add_le _ _).trans (max_le (degree_pow_le_mul_nat hpφ 2)
          (degree_pow_le_mul_nat hp0d 2))))
        (Polynomial.degree_C_le.trans (WithBot.coe_le_coe.2 (Nat.zero_le _))))
    have hPgc := degree_mul_le_add_nat ((degree_C_mul_le (1 / 2 : ℝ) _).trans hsq) hhalf'
    rw [show 2 * d + (d - 1) = (3 * d - 2) + 1 by omega] at hPgc
    exact degree_derivative_le_pred hPgc
  have hhalf4 : (Polynomial.C lam *
      (Polynomial.C (1 / 2 : ℝ) * (pφ + p0)).derivative.derivative.derivative.derivative).degree ≤
      ((3 * d - 2 : ℕ) : WithBot ℕ) :=
    (degree_C_mul_le _ _).trans ((Polynomial.degree_derivative_le.trans
      (Polynomial.degree_derivative_le.trans (Polynomial.degree_derivative_le.trans
        (Polynomial.degree_derivative_le.trans hhalf)))).trans
      (WithBot.coe_le_coe.2 (show d ≤ 3 * d - 2 by omega)))
  have hlt1 : ((3 * d - 2 : ℕ) : WithBot ℕ) < (N : WithBot ℕ) := WithBot.coe_lt_coe.2 hN1
  have hlt2 : ((d + 2 : ℕ) : WithBot ℕ) < (N : WithBot ℕ) := WithBot.coe_lt_coe.2 hN2
  exact (Polynomial.degree_sub_le _ _).trans_lt (max_lt
    ((Polynomial.degree_add_le _ _).trans_lt (max_lt ((Polynomial.degree_sub_le _ _).trans_lt
      (max_lt (hPg1.trans_lt hlt1) (hPgc'.trans_lt hlt1))) (hhalf4.trans_lt hlt1)))
    (((degree_C_mul_le _ _).trans hpμ).trans_lt hlt2))

private lemma poly_secant_ode_contradiction {h0 β g2 g0 lam M dt : ℝ}
    (hβ : β ≠ 0) (hM : M ≠ 0) (hdt : dt ≠ 0) {pφ pμ : Polynomial ℝ}
    (hpμ_eq : pφ - Polynomial.X ^ 2 * (1 - Polynomial.X) ^ 2 =
      Polynomial.C ((M * dt) / 2 : ℝ) * pμ.derivative.derivative)
    (hR_zero : Polynomial.C β * secantPoly h0 pφ (Polynomial.X ^ 2 * (1 - Polynomial.X) ^ 2) +
      secantRem g2 g0 lam pφ (Polynomial.X ^ 2 * (1 - Polynomial.X) ^ 2) pμ = 0) :
    False := by
  let p0 : Polynomial ℝ := Polynomial.X ^ 2 * (1 - Polynomial.X) ^ 2
  obtain ⟨hp0_deg, hp0_c4, -, -, -⟩ := p0_poly_props
  have hfact : secantPoly h0 pφ p0 = (pφ + p0) * (pφ ^ 4 + pφ ^ 2 * p0 ^ 2 + p0 ^ 4 +
      Polynomial.C (h0 - 2) * (pφ ^ 2 + p0 ^ 2) + Polynomial.C (1 - 2 * h0)) := by
    dsimp only [secantPoly]; ring
  by_cases hneg : pφ = -p0
  · have hpμH0 : Polynomial.C (1 / 2 : ℝ) * pμ = 0 := by
      have h1 :
          Polynomial.C β * secantPoly h0 pφ p0 + secantRem g2 g0 lam pφ p0 pμ = 0 := hR_zero
      have hadd0 : pφ + p0 = 0 := by rw [hneg, neg_add_cancel]
      have hP0 : secantPoly h0 pφ p0 = 0 := by rw [hfact, hadd0, zero_mul]
      have hrem0 : secantRem g2 g0 lam pφ p0 pμ = -(Polynomial.C (1 / 2 : ℝ) * pμ) := by
        simp only [secantRem, hadd0, mul_zero, zero_mul, Polynomial.derivative_zero, zero_sub]
        ring
      rw [hP0, mul_zero, zero_add, hrem0, neg_eq_zero] at h1; exact h1
    have hpμ0 : pμ = 0 := by
      simpa [← Polynomial.C_mul] using congrArg (Polynomial.C (2 : ℝ) * ·) hpμH0
    rw [hpμ0, Polynomial.derivative_zero, Polynomial.derivative_zero, mul_zero,
      sub_eq_zero] at hpμ_eq
    have hp00 : p0 + p0 = 0 := by
      have h2 : p0 = -p0 := hpμ_eq.symm.trans hneg; nth_rw 2 [h2]; rw [add_neg_cancel]
    have hev := congrArg (Polynomial.eval (1 / 2 : ℝ)) hp00; norm_num [p0] at hev
  · have hpμ_bd {d : ℕ} (hd : 4 ≤ d) (hpφ : pφ.degree ≤ (d : WithBot ℕ)) :
        pμ.degree ≤ ((d + 2 : ℕ) : WithBot ℕ) := by
      have h1 : (pφ - p0).degree ≤ (d : WithBot ℕ) := (Polynomial.degree_sub_le _ _).trans
        (max_le hpφ (hp0_deg.le.trans (WithBot.coe_le_coe.2 hd)))
      have hne : ((M * dt) / 2 : ℝ) ≠ 0 := div_ne_zero (mul_ne_zero hM hdt) two_ne_zero
      rw [show pφ - p0 = Polynomial.C ((M * dt) / 2 : ℝ) * pμ.derivative.derivative from hpμ_eq,
        Polynomial.degree_C_mul hne] at h1
      exact degree_le_add_one_of_derivative_degree_le
        (degree_le_add_one_of_derivative_degree_le h1)
    rcases le_or_gt pφ.degree (4 : WithBot ℕ) with hpφ_le4 | hgt
    · have hrem := poly_rem_degree_lt (g2 := g2) (g0 := g0) (lam := lam) (d := 4) le_rfl
        hpφ_le4 hp0_deg.le (hpμ_bd le_rfl hpφ_le4) 16 (by decide) (by decide)
      let Q_top : Polynomial ℝ := pφ ^ 4 + pφ ^ 2 * p0 ^ 2 + p0 ^ 4
      let Q_low : Polynomial ℝ :=
        Polynomial.C (h0 - 2) * (pφ ^ 2 + p0 ^ 2) + Polynomial.C (1 - 2 * h0)
      let Q : Polynomial ℝ := Q_top + Q_low
      have hQtop_le : Q_top.degree ≤ (16 : WithBot ℕ) :=
        (Polynomial.degree_add_le _ _).trans (max_le ((Polynomial.degree_add_le _ _).trans
          (max_le (degree_pow_le_mul_nat hpφ_le4 4) (degree_mul_le_add_nat
            (degree_pow_le_mul_nat hpφ_le4 2) (degree_pow_le_mul_nat hp0_deg.le 2))))
          (degree_pow_le_mul_nat hp0_deg.le 4))
      have hQtop_c16 : Q_top.coeff 16 = pφ.coeff 4 ^ 4 + pφ.coeff 4 ^ 2 + 1 := by
        have hpφ2 := degree_pow_le_mul_nat hpφ_le4 2
        have hp02 := degree_pow_le_mul_nat hp0_deg.le 2
        have h4φ : (pφ ^ 4).coeff 16 = pφ.coeff 4 ^ 4 := by
          rw [show pφ ^ 4 = (pφ ^ 2) * (pφ ^ 2) by ring, coeff_mul_add_of_degree_le hpφ2 hpφ2,
            show pφ ^ 2 = pφ * pφ by ring, coeff_mul_add_of_degree_le hpφ_le4 hpφ_le4]; ring
        have h22 : (pφ ^ 2 * p0 ^ 2).coeff 16 = pφ.coeff 4 ^ 2 := by
          rw [coeff_mul_add_of_degree_le hpφ2 hp02, show pφ ^ 2 = pφ * pφ by ring,
            coeff_mul_add_of_degree_le hpφ_le4 hpφ_le4, show p0 ^ 2 = p0 * p0 by ring,
            coeff_mul_add_of_degree_le hp0_deg.le hp0_deg.le, hp0_c4]; ring
        have h40 : (p0 ^ 4).coeff 16 = 1 := by
          rw [show p0 ^ 4 = (p0 ^ 2) * (p0 ^ 2) by ring, coeff_mul_add_of_degree_le hp02 hp02,
            show p0 ^ 2 = p0 * p0 by ring,
            coeff_mul_add_of_degree_le hp0_deg.le hp0_deg.le, hp0_c4]; ring
        simp only [Q_top, Polynomial.coeff_add, h4φ, h22, h40]
      have hQtop_deg : Q_top.degree = (16 : WithBot ℕ) :=
        Polynomial.degree_eq_of_le_of_coeff_ne_zero hQtop_le (by rw [hQtop_c16]; positivity)
      have hQlow_deg : Q_low.degree < (16 : WithBot ℕ) :=
        (Polynomial.degree_add_le _ _).trans_lt (max_lt
          ((degree_C_mul_le _ _).trans_lt ((Polynomial.degree_add_le _ _).trans_lt (max_lt
            ((degree_pow_le_mul_nat hpφ_le4 2).trans_lt (WithBot.coe_lt_coe.2 (by decide)))
            ((degree_pow_le_mul_nat hp0_deg.le 2).trans_lt (WithBot.coe_lt_coe.2 (by decide))))))
          (Polynomial.degree_C_le.trans_lt (WithBot.coe_lt_coe.2 (by decide))))
      have hQ_deg : Q.degree = (16 : WithBot ℕ) := by
        rw [show Q = Q_top + Q_low by rfl,
          Polynomial.degree_add_eq_left_of_degree_lt (hQtop_deg ▸ hQlow_deg), hQtop_deg]
      have hPsec_ge16 : (16 : WithBot ℕ) ≤ (Polynomial.C β * secantPoly h0 pφ p0).degree := by
        have hsum_ne : pφ + p0 ≠ 0 := fun h ↦ hneg (eq_neg_of_add_eq_zero_left h)
        rw [Polynomial.degree_C_mul hβ, hfact,
          show pφ ^ 4 + pφ ^ 2 * p0 ^ 2 + p0 ^ 4 +
              Polynomial.C (h0 - 2) * (pφ ^ 2 + p0 ^ 2) + Polynomial.C (1 - 2 * h0) = Q by
            dsimp only [Q, Q_top, Q_low]; ring,
          Polynomial.degree_mul, hQ_deg]
        exact le_add_of_nonneg_left (Polynomial.zero_le_degree_iff.mpr hsum_ne)
      have hR_deg := Polynomial.degree_add_eq_left_of_degree_lt (hrem.trans_le hPsec_ge16)
      have hge16 : (16 : WithBot ℕ) ≤
          (Polynomial.C β * secantPoly h0 pφ p0 + secantRem g2 g0 lam pφ p0 pμ).degree :=
        hR_deg ▸ hPsec_ge16
      rw [hR_zero, Polynomial.degree_zero] at hge16; exact absurd hge16 (by decide)
    · have hpφ0 : pφ ≠ 0 := Polynomial.ne_zero_of_degree_gt hgt
      obtain ⟨d, hd⟩ := WithBot.ne_bot_iff_exists.mp (Polynomial.degree_eq_bot.not.mpr hpφ0)
      have hd_gt4 : 4 < d := WithBot.coe_lt_coe.mp (hd ▸ hgt)
      have hpφ_le : pφ.degree ≤ (d : WithBot ℕ) := hd.symm.le
      have hrem := poly_rem_degree_lt (g2 := g2) (g0 := g0) (lam := lam) (d := d) (by omega)
        hpφ_le hp0_deg.le (hpμ_bd (by omega) hpφ_le) (5 * d) (by omega) (by omega)
      have hpφ5 : (pφ ^ 5).degree = ((5 * d : ℕ) : WithBot ℕ) := by
        rw [Polynomial.degree_pow, ← hd, nsmul_eq_mul, Nat.cast_mul]; rfl
      have hPsec_rest : (secantPoly h0 pφ p0 - pφ ^ 5).degree < ((5 * d : ℕ) : WithBot ℕ) := by
        have hid : secantPoly h0 pφ p0 - pφ ^ 5 =
            (pφ ^ 4 * p0 ^ 1 + pφ ^ 3 * p0 ^ 2 + pφ ^ 2 * p0 ^ 3 +
              pφ ^ 1 * p0 ^ 4 + pφ ^ 0 * p0 ^ 5) +
            (Polynomial.C (h0 - 2) * (pφ ^ 3 * p0 ^ 0 + pφ ^ 2 * p0 ^ 1 +
              pφ ^ 1 * p0 ^ 2 + pφ ^ 0 * p0 ^ 3) + Polynomial.C (1 - 2 * h0) * (pφ + p0)) := by
          dsimp only [secantPoly]; simp only [pow_zero, pow_one, one_mul, mul_one]; ring
        rw [hid]
        have hm (i j : ℕ) (hsum : i * d + j * 4 < 5 * d) :=
          degree_pow_mul_pow_lt hpφ_le hp0_deg.le i j (5 * d) hsum
        refine (Polynomial.degree_add_le _ _).trans_lt (max_lt
          ((Polynomial.degree_add_le _ _).trans_lt (max_lt
            (degree_add4_lt (hm 4 1 (by omega)) (hm 3 2 (by omega)) (hm 2 3 (by omega))
              (hm 1 4 (by omega))) (hm 0 5 (by omega))))
          ((Polynomial.degree_add_le _ _).trans_lt (max_lt
            ((degree_C_mul_le _ _).trans_lt (degree_add4_lt
              (hm 3 0 (by omega)) (hm 2 1 (by omega)) (hm 1 2 (by omega)) (hm 0 3 (by omega))))
            ((degree_C_mul_le _ _).trans_lt ((Polynomial.degree_add_le _ _).trans_lt (max_lt
              (hpφ_le.trans_lt (WithBot.coe_lt_coe.2 (show d < 5 * d by omega)))
              (hp0_deg.le.trans_lt (WithBot.coe_lt_coe.2 (show 4 < 5 * d by omega)))))))))
      have hPsec_deg : (secantPoly h0 pφ p0).degree = ((5 * d : ℕ) : WithBot ℕ) := by
        rw [show secantPoly h0 pφ p0 = pφ ^ 5 + (secantPoly h0 pφ p0 - pφ ^ 5) by ring,
          Polynomial.degree_add_eq_left_of_degree_lt (hpφ5 ▸ hPsec_rest), hpφ5]
      have hR_deg :
          (Polynomial.C β * secantPoly h0 pφ p0 + secantRem g2 g0 lam pφ p0 pμ).degree =
            ((5 * d : ℕ) : WithBot ℕ) := by
        rw [Polynomial.degree_add_eq_left_of_degree_lt
          (by rw [Polynomial.degree_C_mul hβ, hPsec_deg]; exact hrem),
          Polynomial.degree_C_mul hβ, hPsec_deg]
      rw [hR_zero, Polynomial.degree_zero] at hR_deg
      exact absurd hR_deg WithBot.bot_ne_coe

private lemma integral_poly_five_comb {β lam : ℝ} {P1 P2 P3 P4 P5 q : Polynomial ℝ}
    (h : β * (∫ x in (0 : ℝ)..1, (P1 * q).eval x) + (∫ x in (0 : ℝ)..1, (P2 * q).eval x) +
        (-(∫ x in (0 : ℝ)..1, (P3 * q).eval x)) + lam * (∫ x in (0 : ℝ)..1, (P4 * q).eval x) =
      ∫ x in (0 : ℝ)..1, (P5 * q).eval x) :
    ∫ x in (0 : ℝ)..1, ((Polynomial.C β * P1 + P2 - P3 + Polynomial.C lam * P4 - P5) * q).eval x =
      0 := by
  have h0 : β * (∫ x in (0 : ℝ)..1, (P1 * q).eval x) + (∫ x in (0 : ℝ)..1, (P2 * q).eval x) -
      (∫ x in (0 : ℝ)..1, (P3 * q).eval x) + lam * (∫ x in (0 : ℝ)..1, (P4 * q).eval x) -
      (∫ x in (0 : ℝ)..1, (P5 * q).eval x) = 0 := by linarith
  rw [integral_poly_C_mul, integral_poly_C_mul, integral_poly_add, integral_poly_sub,
    integral_poly_add, integral_poly_sub] at h0
  convert h0 using 2; ext x; simp; ring

end Helpers

/-! ### Finite-dimensionality sharpness check (infinite-dimensional polynomial space) -/

section InfiniteDimExistence

/-- **Finite-dimensionality sharpness check for fully discrete existence**:
on `(0, 1) ⊆ ℝ` with the infinite-dimensional polynomial space `Phi_h = M_h = Sigma_h =
polySubmodule` (containing `W1p.const 1` and satisfying `polySubmodule ⊆ L^∞`), the polynomial
initial data `φ_n(x) = x²(1 - x)²`, `μ_n = 0`, `σ_n = -φ_n''` satisfy both zero mean for `σ_n`
and step-`n` compatibility `(σ_n, σbar) = (∇φ_n, ∇σbar)` for all `σbar ∈ polySubmodule`, yet
for all `h0, g2, g0, lam : ℝ` and all `β, M, dt ≠ 0`, there is NO `(φ_next, μ_next, σ_next)`
solving `SolvesFullyDiscreteStep`. This illustrates why the standing conforming finite-element
finite-dimensionality assumption cannot be dropped. -/
theorem not_exists_fullyDiscreteStep_polynomials :
    let p0 : Polynomial ℝ := Polynomial.X ^ 2 * (1 - Polynomial.X) ^ 2
    let φ_n : polySubmodule := ⟨w1pOfPoly p0, w1pOfPoly_mem_polySubmodule _⟩
    let σ_n : polySubmodule :=
      ⟨w1pOfPoly (-p0.derivative.derivative), w1pOfPoly_mem_polySubmodule _⟩
    (W1p.const 1 : W1p volume unitIntervalOpens 2) ∈ polySubmodule ∧
    (∀ u ∈ polySubmodule,
      MemLp (W1p.value u) ∞ (volume.restrict (unitIntervalOpens : Set ℝ))) ∧
    meanL (σ_n : W1p volume unitIntervalOpens 2) = 0 ∧
    (∀ σbar : polySubmodule,
      l2Inner (σ_n : W1p volume unitIntervalOpens 2) σbar =
        l2GradInner (φ_n : W1p volume unitIntervalOpens 2) σbar) ∧
    ∀ {h0 β g2 g0 lam M dt : ℝ}, β ≠ 0 → M ≠ 0 → dt ≠ 0 →
      ¬ ∃ (φ_next μ_next σ_next : polySubmodule),
        SolvesFullyDiscreteStep h0 β g2 g0 lam M dt
          polySubmodule polySubmodule polySubmodule φ_n 0 σ_n φ_next μ_next σ_next := by
  dsimp only
  let p0 : Polynomial ℝ := Polynomial.X ^ 2 * (1 - Polynomial.X) ^ 2
  let q0 : Polynomial ℝ := -p0.derivative.derivative
  let φ_n : polySubmodule := ⟨w1pOfPoly p0, w1pOfPoly_mem_polySubmodule _⟩
  let σ_n : polySubmodule := ⟨w1pOfPoly q0, w1pOfPoly_mem_polySubmodule _⟩
  obtain ⟨-, -, hp0_d0, hp0_d1, hp0_int⟩ := p0_poly_props
  have hmean_σ : meanL (σ_n : W1p volume unitIntervalOpens 2) = 0 := by
    change meanL (w1pOfPoly q0) = 0
    rw [meanL_w1pOfPoly, show ∫ x in (0 : ℝ)..1, q0.eval x =
      -∫ x in (0 : ℝ)..1, p0.derivative.derivative.eval x by
        simp [q0, intervalIntegral.integral_neg], hp0_int, neg_zero]
  have hcompat : ∀ σbar : polySubmodule,
      l2Inner (σ_n : W1p volume unitIntervalOpens 2) σbar =
        l2GradInner (φ_n : W1p volume unitIntervalOpens 2) σbar := fun σbar ↦ by
    obtain ⟨q, hq⟩ := exists_poly_repr_of_mem_polySubmodule σbar.2
    have hσncoe : (σ_n : W1p volume unitIntervalOpens 2) = w1pOfPoly q0 := rfl
    have hφncoe : (φ_n : W1p volume unitIntervalOpens 2) = w1pOfPoly p0 := rfl
    rw [hσncoe, hφncoe, hq, l2Inner_w1pOfPoly, l2GradInner_w1pOfPoly,
      poly_integration_by_parts_general]
    have hb1 : (p0.derivative * q).eval 1 = 0 := by
      rw [Polynomial.eval_mul]; dsimp only [p0]; rw [hp0_d1, zero_mul]
    have hb0 : (p0.derivative * q).eval 0 = 0 := by
      rw [Polynomial.eval_mul]; dsimp only [p0]; rw [hp0_d0, zero_mul]
    rw [hb1, hb0, sub_self, zero_sub, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun x _ ↦ by simp [q0]
  refine ⟨const_mem_polySubmodule 1, polySubmodule_memLp_top, hmean_σ, hcompat, ?_⟩
  rintro h0 β g2 g0 lam M dt hβ hM hdt ⟨φ_next, μ_next, σ_next, hstep⟩
  obtain ⟨hEq1, hEq2, hEq3⟩ := (solvesFullyDiscreteStep_def h0 β g2 g0 lam M dt
    polySubmodule polySubmodule polySubmodule φ_n 0 σ_n φ_next μ_next σ_next).mp hstep
  obtain ⟨pφ, hpφ⟩ := exists_poly_repr_of_mem_polySubmodule φ_next.2
  obtain ⟨pμ, hpμ⟩ := exists_poly_repr_of_mem_polySubmodule μ_next.2
  obtain ⟨pσ, hpσ⟩ := exists_poly_repr_of_mem_polySubmodule σ_next.2
  have hpσ_eq : pσ = -pφ.derivative.derivative := poly_eq3_forces_sigma fun σbar ↦ by
    simpa only [hpσ, hpφ] using hEq3 σbar
  have hpμ_eq : pφ - p0 = Polynomial.C ((M * dt) / 2 : ℝ) * pμ.derivative.derivative :=
    poly_eq1_forces_phi_diff hdt fun μbar ↦ by
      have h0M : ((0 : polySubmodule) : W1p volume unitIntervalOpens 2) = 0 := rfl
      have hφncoe : (φ_n : W1p volume unitIntervalOpens 2) = w1pOfPoly p0 := rfl
      simpa only [hpφ, hpμ, h0M, hφncoe] using hEq1 μbar
  let pφHalf : Polynomial ℝ := Polynomial.C (1 / 2 : ℝ) * (pφ + p0)
  let pμHalf : Polynomial ℝ := Polynomial.C (1 / 2 : ℝ) * pμ
  let P_g1 : Polynomial ℝ :=
    Polynomial.C (g2 / 2 : ℝ) * pφHalf * (pφ.derivative ^ 2 + p0.derivative ^ 2)
  let P_gc : Polynomial ℝ :=
    Polynomial.C (1 / 2 : ℝ) *
      (Polynomial.C g2 * (pφ ^ 2 + p0 ^ 2) + Polynomial.C (2 * g0)) * pφHalf.derivative
  let R : Polynomial ℝ := Polynomial.C β * secantPoly h0 pφ p0 + secantRem g2 g0 lam pφ p0 pμ
  have hR_zero : R = 0 := by
    let q2 : Polynomial ℝ := Polynomial.X * (1 - Polynomial.X) * R
    have h2 := hEq2 ⟨w1pOfPoly q2, w1pOfPoly_mem_polySubmodule q2⟩
    have hφn_coe : (φ_n : W1p volume unitIntervalOpens 2) = w1pOfPoly p0 := rfl
    have hσn_coe : (σ_n : W1p volume unitIntervalOpens 2) = w1pOfPoly q0 := rfl
    have hφHalf : halfAvg (φ_next : W1p volume unitIntervalOpens 2)
        (φ_n : W1p volume unitIntervalOpens 2) = w1pOfPoly pφHalf := by
      rw [halfAvg_def, hpφ, hφn_coe, ← w1pOfPoly_add, ← w1pOfPoly_smul,
        Polynomial.smul_eq_C_mul]
    have hμHalf : halfAvg (μ_next : W1p volume unitIntervalOpens 2)
        ((0 : polySubmodule) : W1p volume unitIntervalOpens 2) = w1pOfPoly pμHalf := by
      have h0M : ((0 : polySubmodule) : W1p volume unitIntervalOpens 2) = 0 := rfl
      rw [h0M, halfAvg_def, add_zero, hpμ, ← w1pOfPoly_smul, Polynomial.smul_eq_C_mul]
    have hσHalf : halfAvg (σ_next : W1p volume unitIntervalOpens 2)
        (σ_n : W1p volume unitIntervalOpens 2) =
        w1pOfPoly (-pφHalf.derivative.derivative) := by
      rw [halfAvg_def, hpσ, hσn_coe, ← w1pOfPoly_add, ← w1pOfPoly_smul,
        Polynomial.smul_eq_C_mul]
      congr 1; dsimp only [pφHalf, q0]
      rw [hpσ_eq, Polynomial.derivative_C_mul, Polynomial.derivative_C_mul,
        Polynomial.derivative_add, Polynomial.derivative_add]; ring
    have ht1 : ∫ x in (unitIntervalOpens : Set ℝ),
        f0Secant h0 (W1p.value (φ_next : W1p volume unitIntervalOpens 2) x)
          (W1p.value (φ_n : W1p volume unitIntervalOpens 2) x) *
          W1p.value (w1pOfPoly q2) x ∂volume =
        ∫ x in (0 : ℝ)..1, (secantPoly h0 pφ p0 * q2).eval x := by
      rw [← integral_unitInterval_eq_intervalIntegral]; refine integral_congr_ae ?_
      rw [hpφ, hφn_coe]
      filter_upwards [value_w1pOfPoly_ae pφ, value_w1pOfPoly_ae p0,
        value_w1pOfPoly_ae q2] with x hxφ hx0 hxq
      rw [hxφ, hx0, hxq, f0Secant_def]; simp [secantPoly]
    have ht2 : (1 / 2 : ℝ) * ∫ x in (unitIntervalOpens : Set ℝ),
        gCoeffDeriv g2 (W1p.value (halfAvg (φ_next : W1p volume unitIntervalOpens 2) φ_n) x) *
          ((‖W1p.gradient (φ_next : W1p volume unitIntervalOpens 2) x‖ ^ 2 +
            ‖W1p.gradient (φ_n : W1p volume unitIntervalOpens 2) x‖ ^ 2) / 2) *
          W1p.value (w1pOfPoly q2) x ∂volume = ∫ x in (0 : ℝ)..1, (P_g1 * q2).eval x := by
      have hae : (fun x ↦ gCoeffDeriv g2 (W1p.value (w1pOfPoly pφHalf) x) *
          ((‖W1p.gradient (φ_next : W1p volume unitIntervalOpens 2) x‖ ^ 2 +
            ‖W1p.gradient (φ_n : W1p volume unitIntervalOpens 2) x‖ ^ 2) / 2) *
          W1p.value (w1pOfPoly q2) x) =ᵐ[volume.restrict (unitIntervalOpens : Set ℝ)]
          fun x ↦ (2 : ℝ) * (P_g1 * q2).eval x := by
        rw [hpφ, hφn_coe]
        filter_upwards [value_w1pOfPoly_ae pφHalf, gradient_w1pOfPoly_ae pφ,
          gradient_w1pOfPoly_ae p0, value_w1pOfPoly_ae q2] with x hxh hgdφ hgd0 hxq
        rw [hxh, hgdφ, hgd0, hxq, gCoeffDeriv_def]; simp [P_g1]; ring
      rw [hφHalf, integral_congr_ae hae, integral_unitInterval_eq_intervalIntegral,
        intervalIntegral.integral_const_mul]; ring
    have ht3 : ∫ x in (unitIntervalOpens : Set ℝ),
        ((gCoeff g2 g0 (W1p.value (φ_next : W1p volume unitIntervalOpens 2) x) +
          gCoeff g2 g0 (W1p.value (φ_n : W1p volume unitIntervalOpens 2) x)) / 2) *
          ⟪W1p.gradient (halfAvg (φ_next : W1p volume unitIntervalOpens 2) φ_n) x,
            W1p.gradient (w1pOfPoly q2) x⟫_ℝ ∂volume =
        -∫ x in (0 : ℝ)..1, (P_gc.derivative * q2).eval x := by
      have hae : (fun x ↦
          ((gCoeff g2 g0 (W1p.value (φ_next : W1p volume unitIntervalOpens 2) x) +
            gCoeff g2 g0 (W1p.value (φ_n : W1p volume unitIntervalOpens 2) x)) / 2) *
            ⟪W1p.gradient (w1pOfPoly pφHalf) x, W1p.gradient (w1pOfPoly q2) x⟫_ℝ) =ᵐ[
          volume.restrict (unitIntervalOpens : Set ℝ)]
          fun x ↦ (P_gc * q2.derivative).eval x := by
        rw [hpφ, hφn_coe]
        filter_upwards [value_w1pOfPoly_ae pφ, value_w1pOfPoly_ae p0,
          gradient_w1pOfPoly_ae pφHalf, gradient_w1pOfPoly_ae q2] with x hxφ hx0 hxh hxq
        rw [hxφ, hx0, hxh, hxq]; dsimp only [P_gc]
        simp only [gCoeff_def, RCLike.inner_apply, conj_trivial, Polynomial.eval_mul,
          Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_pow]; ring
      rw [hφHalf, integral_congr_ae hae, integral_unitInterval_eq_intervalIntegral,
        poly_integration_by_parts_general]
      rw [show (P_gc * q2).eval 1 = 0 by simp [q2], show (P_gc * q2).eval 0 = 0 by simp [q2],
        sub_self, zero_sub]
    have ht4 : lam * l2GradInner (halfAvg (σ_next : W1p volume unitIntervalOpens 2) σ_n)
          (w1pOfPoly q2) =
        lam * ∫ x in (0 : ℝ)..1,
          (pφHalf.derivative.derivative.derivative.derivative * q2).eval x := by
      rw [hσHalf, l2GradInner_w1pOfPoly, poly_integration_by_parts_general,
        show ((-pφHalf.derivative.derivative).derivative * q2).eval 1 = 0 by simp [q2],
        show ((-pφHalf.derivative.derivative).derivative * q2).eval 0 = 0 by simp [q2],
        sub_self, zero_sub, Polynomial.derivative_neg, Polynomial.derivative_neg]
      simp_rw [neg_mul, Polynomial.eval_neg, intervalIntegral.integral_neg, neg_neg]
    have hrhs : l2Inner (halfAvg (μ_next : W1p volume unitIntervalOpens 2)
          ((0 : polySubmodule) : W1p volume unitIntervalOpens 2)) (w1pOfPoly q2) =
        ∫ x in (0 : ℝ)..1, (pμHalf * q2).eval x := by rw [hμHalf, l2Inner_w1pOfPoly]
    change β * ∫ x in (unitIntervalOpens : Set ℝ), _ ∂volume +
        (1 / 2 : ℝ) * ∫ x in (unitIntervalOpens : Set ℝ), _ ∂volume +
        ∫ x in (unitIntervalOpens : Set ℝ), _ ∂volume +
        lam * l2GradInner _ (w1pOfPoly q2) = l2Inner _ (w1pOfPoly q2) at h2
    rw [ht1, ht2, ht3, ht4, hrhs] at h2
    have hcomb := integral_poly_five_comb h2
    rw [show Polynomial.C β * secantPoly h0 pφ p0 + P_g1 - P_gc.derivative +
        Polynomial.C lam * pφHalf.derivative.derivative.derivative.derivative - pμHalf = R by
      dsimp only [R, secantRem, P_g1, P_gc, pφHalf, pμHalf]; ring] at hcomb
    exact poly_eq_zero_of_integral_mul_X_sub_sq_eq_zero hcomb
  exact poly_secant_ode_contradiction hβ hM hdt hpμ_eq hR_zero

end InfiniteDimExistence

/-! ### Erratum 3: Counterexamples to the zero-mean `σ`-sum change of variables -/

section Erratum3

/-- **Counterexample to the zero-mean `σ` change of variables in fully discrete existence**:
on `unitBox1D = (0, 1)`, whenever `W1p.const 1 ∈ Sigma_h`, any next step
`(φ_next, μ_next, σ_next)` solving `SolvesFullyDiscreteStep` from `σ_n = W1p.const 1`
satisfies `(σ_next : W1p volume unitBox1D 2) + W1p.const 1 ∉ zeroMeanSubmodule`. -/
theorem not_mem_zeroMean_sigmaSum_of_nonzero_mean
    {h0 β g2 g0 lam M dt : ℝ}
    {Phi_h M_h Sigma_h : Submodule ℝ (W1p volume unitBox1D 2)}
    (hconst : (W1p.const 1 : W1p volume unitBox1D 2) ∈ Sigma_h)
    {φ_n : Phi_h} {μ_n : M_h} {φ_next : Phi_h} {μ_next : M_h} {σ_next : Sigma_h}
    (hstep : SolvesFullyDiscreteStep h0 β g2 g0 lam M dt Phi_h M_h Sigma_h
      φ_n μ_n ⟨W1p.const 1, hconst⟩ φ_next μ_next σ_next) :
    (σ_next : W1p volume unitBox1D 2) + W1p.const 1 ∉
      zeroMeanSubmodule volume unitBox1D 2 := fun hmem ↦ by
  have hEq3 := ((solvesFullyDiscreteStep_def h0 β g2 g0 lam M dt Phi_h M_h Sigma_h
    φ_n μ_n ⟨W1p.const 1, hconst⟩ φ_next μ_next σ_next).mp hstep).2.2 ⟨W1p.const 1, hconst⟩
  change l2Inner (σ_next : W1p volume unitBox1D 2) (W1p.const 1) =
    l2GradInner (φ_next : W1p volume unitBox1D 2) (W1p.const 1) at hEq3
  rw [l2GradInner_const_right, l2Inner_const_right, one_mul] at hEq3
  have hint1 : ∫ x in (unitBox1D : Set (EuclideanSpace ℝ (Fin 1))),
      W1p.value (W1p.const (mu := volume) (Omega := unitBox1D) (p := 2) 1) x ∂volume =
      volume.real (unitBox1D : Set (EuclideanSpace ℝ (Fin 1))) := by
    rw [integral_congr_ae (unitBox1D_value_const_ae 1), setIntegral_const, smul_eq_mul, mul_one]
  have hint_sum : ∫ x in (unitBox1D : Set (EuclideanSpace ℝ (Fin 1))),
      W1p.value ((σ_next : W1p volume unitBox1D 2) + W1p.const 1) x ∂volume =
      volume.real (unitBox1D : Set (EuclideanSpace ℝ (Fin 1))) := by
    have hadd_ae : W1p.value ((σ_next : W1p volume unitBox1D 2) + W1p.const 1) =ᵐ[
        volume.restrict (unitBox1D : Set (EuclideanSpace ℝ (Fin 1)))]
        fun x ↦ W1p.value (σ_next : W1p volume unitBox1D 2) x +
          W1p.value (W1p.const (mu := volume) (Omega := unitBox1D) (p := 2) 1) x := by
      filter_upwards [W1p.value_add_ae (σ_next : W1p volume unitBox1D 2) (W1p.const 1)]
        with x hx; rw [hx, Pi.add_apply]
    rw [integral_congr_ae hadd_ae, integral_add
      ((Lp.memLp _).integrable one_le_two) ((Lp.memLp _).integrable one_le_two),
      hEq3, zero_add, hint1]
  have hzero := (mem_zeroMeanSubmodule_iff_setIntegral_eq_zero unitBox1D_measure_ne_zero _).mp
    hmem
  rw [hint_sum] at hzero; linarith [unitBox1D_pos_vol]

/-- Active non-vacuity witness for `not_mem_zeroMean_sigmaSum_of_nonzero_mean`: on `unitBox1D`,
the steady state `(φ_n = W1p.const 1, μ_n = 0, σ_n = W1p.const 1)` solves
`SolvesFullyDiscreteStep` with `(φ_next = W1p.const 1, μ_next = 0, σ_next = 0)`, and its sum
`0 + W1p.const 1` does not belong to `zeroMeanSubmodule`. -/
theorem exists_solvesFullyDiscreteStep_sigmaSum_not_mem_zeroMean :
    let S : Submodule ℝ (W1p volume unitBox1D 2) := constSubmodule volume unitBox1D 2
    let c1 : S := ⟨W1p.const 1, const_mem_constSubmodule 1⟩
    SolvesFullyDiscreteStep 1 1 1 1 1 1 1 S S S c1 0 c1 c1 0 0 ∧
      ((0 : S) : W1p volume unitBox1D 2) + W1p.const 1 ∉
        zeroMeanSubmodule volume unitBox1D 2 := by
  intro S c1
  have hstep : SolvesFullyDiscreteStep 1 1 1 1 1 1 1 S S S c1 0 c1 c1 0 0 :=
    steady_const_step_abstract S S S (f0Deriv_one 1) c1 rfl c1 0 rfl rfl
  exact ⟨hstep, not_mem_zeroMean_sigmaSum_of_nonzero_mean (const_mem_constSubmodule 1) hstep⟩

end Erratum3

end Papers.arxiv_2503_23516

end
