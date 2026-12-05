module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengqi Lou, Guy Bresler, Ashwin Pananjady,
   "Efficient reductions from a Gaussian source with applications to statistical-computational
   tradeoffs", arXiv:2510.07250, https://arxiv.org/abs/2510.07250. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_07250.LocationExamples
public import Papers.arxiv_2510_07250.SubmatrixReduction

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Papers.arxiv_2510_07250.SparseGLMLinks

/-!
# Source Discrepancy Counterexamples (`arXiv:2510.07250`)

Compiling counterexamples on genuine canonical carriers (satisfying every standing hypothesis of the
paper) establishing the statement discrepancies recorded in
`Papers/arxiv_2510_07250/README.md` (`## Formalization Notes`):

1. `erratum1_example_bounded_psi` and `erratum1b_example_bounded_psi_normalization`:
   `example:bounded-psi` (`concrete-reduction.tex:254–257`) asserts `M(ψ, n, R) = 2 * M` rather
   than `≤ 2 * M` (`proof-thm-1.tex:391`; disproved on `psiLogistic` at `n = 1, R = 2 * π * e`)
   and omits density integrability/normalization (`disproved on ψ ≡ 0 ∈ ℱ(1)`).
2. `erratum2_aux_derivative_bound_nonlinear`: `lemma:aux-derivative-bound-nonlinear`
   (`proof-thm-2.tex:10, 18`) uses `1/2` rather than `1/√2` in `g(x)` and `h_j(x)`; disproved on
   `f = id` at `n = 1, τ = 1, x = 0, y = 2`.
3. `erratum3_positivity_nonlinear`: `lemma:positivity-nonlinear` (a) (`proof-thm-2.tex:150`) omits
   the square on `(L_f(2N) ∨ 1)` and `τ ≥ 1`; disproved on `f θ = 5000 * θ` at `cLink = 5000,
   cTildeLink = 1, N = 1, x = 0, y = √τ` with `τ = 4 * e^3 * (L_f(2) ⊔ 1)`.
4. `erratum4_parameters_rk_nonlinear`: `proof-thm-2.tex:298, 310` sets `M = 2√(2π)` and asserts
   `2√(2π) * ∑_{k=0}^N 2^{-k} = M`, which fails for all `N ≥ 1`.
5. `erratum5a_lemma_linear_combination` and `erratum5b_appendix_jensen_step`:
   `lemma:linear-combination` (`concrete-reduction.tex:442`) defines `cTildeLink = (∑ |c_l|) * max
   cTilde_k` without assuming `1 ≤ ∑ |c_l|` (disproved at `K = 1, c 0 = 1/10000, g 0 = sin`), and
   `appendix.tex:137` writes `(|c_k| / S)^n` instead of `|c_k| / S` in Jensen's inequality.
6. `erratum6_thm_reduction_ros_bc`: `thm:reduction-ROS-BC` (`applications.tex:286`) writes an
   unbounded `\sup_{μ ∈ ℝ, r, c ∈ S_{n,k}}` for fixed `τ`, contradicting `τ`-truncation whenever
   `1 ≤ k ≤ n`, `0 < δ < 1`, `0 < τ`.
7. `erratum7_monomial_zero_and_four_sup`: `example:monomial` (`concrete-reduction.tex:422`) sets
   `cTildeLink = 4e * 0 = 0` at `B = 0`, and `proof-thm-2.tex:451–454` (alongside downstream `4`-
   quadratic bounds) uses `4 * sup θ^2` instead of `8 * θ^2` (`assump:link`) / `C * sup θ^2`.
8. `erratum8_example_analytical`: `example:analytical` (`concrete-reduction.tex:462`) states
   `C R^2 log^2(C/ε) + 4 sup θ^2 ≤ τ^2`, which fails at small `R` on `f ≡ 0 ∈ ℱ(R), Θ = {0}`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Polynomial ProbabilityTheory Set
open scoped ENNReal NNReal Nat Topology

namespace Papers.arxiv_2510_07250

private lemma ntd_eq (f : ℝ → ℝ) (τ y θ : ℝ) :
    nonlinearTargetDensity f τ y θ =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((y - f (θ / τ)) ^ 2 / 2)) := by
  change ProbabilityTheory.gaussianPDFReal (f (θ / τ)) 1 y = _
  rw [ProbabilityTheory.gaussianPDFReal_def]
  simp [neg_div]

private lemma tsk_eq (N : ℕ) (σ : ℝ) (v : ℝ → ℝ → ℝ) (y x : ℝ) :
    truncSignedKernel N σ v y x = ∑ k ∈ Finset.range (N + 1),
      ((-1 : ℝ) ^ k * σ ^ (2 * k) / (((2 * k)‼ : ℕ) : ℝ)) *
        iteratedDeriv (2 * k) (fun t ↦ v y t) x := rfl

private lemma pHermite_eq (n : ℕ) (x : ℝ) :
    physHermite n x =
      (Real.sqrt 2) ^ n * Polynomial.aeval (x * Real.sqrt 2) (Polynomial.hermite n) := rfl

private lemma gsm_one (θ : ℝ) :
    gaussianSourceMeasure 1 θ = ProbabilityTheory.gaussianReal θ 1 := by
  change ProbabilityTheory.gaussianReal θ (Real.toNNReal ((1 : ℝ) ^ 2)) =
    ProbabilityTheory.gaussianReal θ 1
  simp

private lemma ntm_eq (f : ℝ → ℝ) (τ θ : ℝ) :
    nonlinearTargetMeasure f τ θ = ProbabilityTheory.gaussianReal (f (θ / τ)) 1 := rfl

private lemma srk_eq (n : ℕ) (τ : ℝ) (N T : ℕ) :
    submatrixReductionKernel n τ N T =
      entrywiseMatrixKernel n (nonlinearReductionKernel (fun t : ℝ ↦ t ^ 2) τ N T) := rfl

/-! ### Erratum 1 (`example:bounded-psi`, `concrete-reduction.tex:257`) -/

private lemma psiLogistic_M_pointwise (t : ℝ) :
    Real.exp (-psiLogistic t + psiLogistic (t / 2)) ≤ 1 := by
  rw [psiLogistic_eq, psiLogistic_eq]
  set u : ℝ := Real.exp (t / 4)
  have hu : 0 < u := Real.exp_pos _
  have h1 : Real.exp (-(2 * Real.log (Real.exp (t / 2) + Real.exp (-(t / 2)))) +
      2 * Real.log (Real.exp (t / 2 / 2) + Real.exp (-(t / 2 / 2)))) =
      ((Real.exp (t / 4) + Real.exp (-(t / 4))) /
        (Real.exp (t / 2) + Real.exp (-(t / 2)))) ^ 2 := by
    rw [Real.exp_add, Real.exp_neg,
      show 2 * Real.log (Real.exp (t / 2) + Real.exp (-(t / 2))) =
        ((2 : ℕ) : ℝ) * Real.log (Real.exp (t / 2) + Real.exp (-(t / 2))) by push_cast; ring,
      Real.exp_nat_mul, Real.exp_log (by positivity),
      show t / 2 / 2 = t / 4 by ring,
      show 2 * Real.log (Real.exp (t / 4) + Real.exp (-(t / 4))) =
        ((2 : ℕ) : ℝ) * Real.log (Real.exp (t / 4) + Real.exp (-(t / 4))) by push_cast; ring,
      Real.exp_nat_mul, Real.exp_log (by positivity), div_pow, inv_mul_eq_div]
  have hratio : (u + u⁻¹) / (Real.exp (t / 2) + Real.exp (-(t / 2))) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have h2 : u ^ 2 = Real.exp (t / 2) := by
      dsimp only [u]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have h3 : (u⁻¹) ^ 2 = Real.exp (-(t / 2)) := by
      dsimp only [u]; rw [← Real.exp_neg, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hpoly : (u ^ 2 + u⁻¹ ^ 2) - (u + u⁻¹) =
        (u - 1) ^ 2 * (u ^ 2 + u + 1) / u ^ 2 := by
      field_simp [hu.ne']
      ring
    have hnonneg : 0 ≤ (u - 1) ^ 2 * (u ^ 2 + u + 1) / u ^ 2 := by positivity
    linarith [h2, h3, hpoly]
  rw [h1, show Real.exp (-(t / 4)) = u⁻¹ from Real.exp_neg (t / 4)]
  exact pow_le_one₀ (by positivity) hratio

/-- **Erratum 1** (`concrete-reduction.tex:257`, `proof-thm-1.tex:391`): for the globally analytic
logistic log-density `psiLogistic ∈ globallyAnalyticClass (2 * π * e)`, the exact envelope
constant is `M = 1`, while `envBound psiLogistic 1 (2 * π * e) ≤ 13 / 12 < 2 * M`, refuting the
equality claim `M(ψ, n, R) = 2 * M`. -/
theorem erratum1_example_bounded_psi :
    let ψ := psiLogistic
    let R := 2 * Real.pi * Real.exp 1
    let M : ℝ := sSup ((fun t : ℝ ↦ Real.exp (-ψ t + ψ (t / 2))) '' Set.univ)
    0 < R ∧ ψ ∈ globallyAnalyticClass R ∧
      BddAbove ((fun t : ℝ ↦ Real.exp (-ψ t + ψ (t / 2))) '' Set.univ) ∧
      M = 1 ∧ envBound ψ 1 R ≤ 13 / 12 ∧ envBound ψ 1 R ≠ 2 * M := by
  intro ψ R M
  have hR : 0 < R := by positivity
  have hga : ψ ∈ globallyAnalyticClass R := psiLogistic_mem_globallyAnalyticClass
  have hbdd : BddAbove ((fun t : ℝ ↦ Real.exp (-ψ t + ψ (t / 2))) '' Set.univ) :=
    logistic_M_le_four.1
  have hM_eq : M = 1 := by
    refine le_antisymm (Real.sSup_le ?_ zero_le_one) ?_
    · rintro _ ⟨t, _, rfl⟩
      exact psiLogistic_M_pointwise t
    · exact (by simp : Real.exp (-ψ 0 + ψ (0 / 2)) = 1) ▸
        le_csSup hbdd ⟨0, Set.mem_univ 0, rfl⟩
  have hderiv_le : ∀ t : ℝ, |iteratedDeriv 1 ψ t| ≤ 1 := fun t ↦ by
    have hd1 : HasDerivAt (fun x : ℝ ↦ Real.exp (x / 2)) ((1 / 2 : ℝ) * Real.exp (t / 2)) t := by
      have h := ((hasDerivAt_id t).div_const 2).exp
      simpa [mul_comm] using h
    have hd2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-(x / 2)))
        (-(1 / 2 : ℝ) * Real.exp (-(t / 2))) t := by
      have h := (((hasDerivAt_id t).div_const 2).neg).exp
      simpa [mul_comm] using h
    have hdsum := hd1.add hd2
    have hlog := hdsum.log (by positivity : Real.exp (t / 2) + Real.exp (-(t / 2)) ≠ 0)
    have hpsi : HasDerivAt ψ ((Real.exp (t / 2) - Real.exp (-(t / 2))) /
        (Real.exp (t / 2) + Real.exp (-(t / 2)))) t := by
      refine (hlog.const_mul 2).congr_deriv ?_
      dsimp only [Pi.add_apply]
      ring
    rw [iteratedDeriv_one, hpsi.deriv, abs_div,
      abs_of_pos (by positivity : 0 < Real.exp (t / 2) + Real.exp (-(t / 2))),
      div_le_one (by positivity)]
    have h1 := abs_sub (Real.exp (t / 2)) (Real.exp (-(t / 2)))
    rwa [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)] at h1
  have henv_le : envBound ψ 1 R ≤ 13 / 12 := by
    refine envBound_le_of_forall (by norm_num) fun k hk t ↦ ?_
    rw [Set.mem_Icc] at hk
    have hk1 : k = 1 := by omega
    subst hk1
    have hR12 : (12 : ℝ) ≤ R := by
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hpi : (3 : ℝ) ≤ Real.pi := Real.pi_gt_three.le
      dsimp only [R]
      nlinarith
    have hsum_le : ∑ j ∈ Finset.Icc 1 1, |iteratedDeriv j ψ t| / (R ^ j * (j ! : ℝ)) ≤ 1 / 12 := by
      simp only [Finset.Icc_self, Finset.sum_singleton, pow_one, Nat.factorial_one, Nat.cast_one,
        mul_one]
      exact (div_le_div_of_nonneg_right (hderiv_le t) hR.le).trans
        (div_le_div_of_nonneg_left zero_le_one (by norm_num) hR12)
    have hM_pt := psiLogistic_M_pointwise t
    nlinarith [Real.exp_pos (-ψ t + ψ (t / 2))]
  refine ⟨hR, hga, hbdd, hM_eq, henv_le, ?_⟩
  linarith

/-! ### Erratum 2 (`lemma:aux-derivative-bound-nonlinear`, `proof-thm-2.tex:10, 18`) -/

/-- **Erratum 2** (`proof-thm-2.tex:10, 18`): on the valid linear link `f = id` (satisfying
`LinkAssumptions id 3 (4 * e)`), taking `n = 1, τ = 1, x = 0, y = 2` shows that the paper's
equation `(eq:derivative-gaussian-nonlinear)` using `(f(x/τ) - y)/2` and `h_j(x)/2` yields
`(√(2π))⁻¹ * exp (-1)`, which differs strictly from the true first derivative
`2 * (√(2π))⁻¹ * exp (-2)`. -/
theorem erratum2_aux_derivative_bound_nonlinear :
    LinkAssumptions id 3 (4 * Real.exp 1) ∧
      iteratedDeriv 1 (fun t ↦ nonlinearTargetDensity id 1 2 t) 0 =
        2 * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-2) ∧
      iteratedDeriv 1 (fun t ↦ nonlinearTargetDensity id 1 2 t) 0 ≠
        (4 * Real.exp 1 / 1) ^ 1 * (1 ! : ℝ) *
          ((-1 : ℝ) ^ 1 * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(((-1 : ℝ)) ^ 2))) *
            physHermite 1 (-1) / (1 ! : ℝ)) *
          ((iteratedDeriv 1 id 0 / ((4 * Real.exp 1) ^ 1 * (1 ! : ℝ))) / 2) ^ 1 := by
  have hlink : LinkAssumptions id 3 (4 * Real.exp 1) := by
    have h : LinkAssumptions (fun θ : ℝ ↦ θ ^ 1) (2 * 1 + 1) (4 * Real.exp 1 * ((1 : ℕ) : ℝ)) :=
      linkAssumptions_monomial le_rfl
    have hid : (fun θ : ℝ ↦ θ ^ 1) = id := funext fun θ ↦ pow_one θ
    rw [hid, show (2 * 1 + 1 : ℕ) = 3 by rfl, Nat.cast_one, mul_one] at h
    exact h
  have hderiv : iteratedDeriv 1 (fun t ↦ nonlinearTargetDensity id 1 2 t) 0 =
      2 * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-2) := by
    have hfun : (fun t : ℝ ↦ nonlinearTargetDensity id 1 2 t) =
        fun t ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((2 - t) ^ 2 / 2)) := by
      ext t; rw [ntd_eq]; simp
    have hd_inner : HasDerivAt (fun t : ℝ ↦ -((2 - t) ^ 2 / 2)) (2 - (0 : ℝ)) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ 2 - t) (-1) 0 := (hasDerivAt_id (0 : ℝ)).const_sub 2
      have h2 := h1.pow 2
      have h3 := (h2.div_const 2).neg
      refine h3.congr_deriv ?_
      ring
    have htotal : HasDerivAt (fun t : ℝ ↦ nonlinearTargetDensity id 1 2 t)
        ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (-((2 - 0) ^ 2 / 2)) * (2 - 0))) 0 := by
      rw [hfun]
      exact (hd_inner.exp).const_mul _
    rw [iteratedDeriv_one, htotal.deriv]
    norm_num [mul_comm, mul_assoc]
    ring
  have hH1 : physHermite 1 (-1) = -2 := by
    rw [pHermite_eq]
    simp [pow_one]
  have hid1 : iteratedDeriv 1 (id : ℝ → ℝ) 0 = 1 := by
    rw [iteratedDeriv_one]; simp
  refine ⟨hlink, hderiv, ?_⟩
  rw [hderiv, hH1, hid1]
  have hrhs : (4 * Real.exp 1 / 1) ^ 1 * (1 ! : ℝ) *
      ((-1 : ℝ) ^ 1 * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((-1 : ℝ) ^ 2))) * (-2) /
        (1 ! : ℝ)) *
      ((1 / ((4 * Real.exp 1) ^ 1 * (1 ! : ℝ))) / 2) ^ 1 =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-1) := by
    have he0 : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
    field_simp [he0]
    norm_num
  rw [hrhs]
  intro heq
  have hpi_ne : (Real.sqrt (2 * Real.pi))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne'
  have h1 : 2 * Real.exp (-2) = Real.exp (-1) := by
    apply mul_left_cancel₀ hpi_ne
    linarith [heq]
  have h2 : (2 : ℝ) = Real.exp 1 := by
    have hexp : Real.exp 1 * Real.exp (-2) = Real.exp (-1) := by
      rw [← Real.exp_add]; ring_nf
    have hpos : Real.exp (-2) ≠ 0 := (Real.exp_pos (-2)).ne'
    apply mul_right_cancel₀ hpos
    linarith [h1, hexp]
  linarith [Real.exp_one_gt_d9]

/-! ### Erratum 3 (`lemma:positivity-nonlinear` (a), `proof-thm-2.tex:150`) -/

private lemma five_thousand_pow_le_factorial : ∀ n : ℕ, (5000 : ℝ) ^ n ≤ ((5000 * n)! : ℝ)
  | 0 => by simp
  | n + 1 => by
      have ih := five_thousand_pow_le_factorial n
      have hnat : 5000 * (5000 * n)! ≤ (5000 * (n + 1))! := by
        have heq : 5000 * (n + 1) = (5000 * n + 4999) + 1 := by omega
        rw [heq, Nat.factorial_succ]
        exact Nat.mul_le_mul (by omega) (Nat.factorial_le (by omega))
      have hcast : (5000 : ℝ) * ((5000 * n)! : ℝ) ≤ ((5000 * (n + 1))! : ℝ) := by
        exact_mod_cast hnat
      calc (5000 : ℝ) ^ (n + 1) = 5000 * (5000 : ℝ) ^ n := by ring
        _ ≤ 5000 * ((5000 * n)! : ℝ) := by gcongr
        _ ≤ ((5000 * (n + 1))! : ℝ) := hcast

private lemma linear_link_linkAssumptions :
    LinkAssumptions (fun θ : ℝ ↦ (5000 : ℝ) * θ) 5000 1 := by
  let f : ℝ → ℝ := fun θ ↦ (5000 : ℝ) * θ
  have hsmooth : ContDiff ℝ ⊤ f := contDiff_const.mul contDiff_id
  have hderiv1 : ∀ x : ℝ, iteratedDeriv 1 f x = 5000 := fun x ↦ by
    have hd : HasDerivAt f 5000 x := by
      simpa [f] using (hasDerivAt_id x).const_mul (5000 : ℝ)
    rw [iteratedDeriv_one, hd.deriv]
  have hderiv_step : ∀ m : ℕ, ∀ x : ℝ, iteratedDeriv (m + 2) f x = 0 := by
    intro m
    induction m with
    | zero =>
        intro x
        have h1 : iteratedDeriv 1 f = fun _ : ℝ ↦ (5000 : ℝ) := funext hderiv1
        rw [show (0 + 2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, h1]
        simp
    | succ m' ih =>
        intro x
        have hfun' : iteratedDeriv (m' + 2) f = fun _ : ℝ ↦ 0 := funext ih
        rw [show (m' + 1 + 2 : ℕ) = (m' + 2) + 1 by omega, iteratedDeriv_succ, hfun']
        simp
  have hderiv_ge2 : ∀ j : ℕ, 2 ≤ j → ∀ x : ℝ, iteratedDeriv j f x = 0 := fun j hj x ↦ by
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, j = m + 2 := ⟨j - 2, by omega⟩
    exact hderiv_step m x
  have hsum_eq : ∀ (n : ℕ) (hn : 1 ≤ n) (u : ℝ),
      ∑ j ∈ Finset.Icc 1 n, |iteratedDeriv j f u| / ((1 : ℝ) ^ j * (j ! : ℝ)) = 5000 := by
    intro n hn u
    have hmem : (1 : ℕ) ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, hn⟩
    rw [← Finset.add_sum_erase _ _ hmem]
    have hzero : ∑ j ∈ (Finset.Icc 1 n).erase 1,
        |iteratedDeriv j f u| / ((1 : ℝ) ^ j * (j ! : ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mem_erase, Finset.mem_Icc] at hj
      rw [hderiv_ge2 j (by omega) u, abs_zero, zero_div]
    rw [hzero, add_zero, hderiv1 u]
    norm_num
  have hgauss_int : Integrable (fun x : ℝ ↦ Real.exp (-(x ^ 2 / 2)) / Real.sqrt (2 * Real.pi))
      volume := by
    have hb : (0 : ℝ) < 1 / 2 := by norm_num
    simpa [div_eq_mul_inv, neg_div, mul_comm] using
      (integrable_exp_neg_mul_sq hb).div_const (Real.sqrt (2 * Real.pi))
  have hgauss_one : (∫ x : ℝ, Real.exp (-(x ^ 2 / 2)) / Real.sqrt (2 * Real.pi)) = 1 := by
    have h0 := integral_gaussian (1 / 2 : ℝ)
    have hfn : (fun x : ℝ ↦ Real.exp (-(x ^ 2 / 2))) =
        fun x : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * x ^ 2) := funext fun x ↦ by ring_nf
    have hpi : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
    rw [integral_div, hfn, h0, hpi, div_self (Real.sqrt_pos.mpr (by positivity)).ne']
  refine ⟨one_pos, hsmooth, fun n θ τ hn _ ↦ ?_, fun n θ τ hn _ ↦ ?_⟩
  · have heq : (fun x : ℝ ↦
        (∑ j ∈ Finset.Icc 1 n, |iteratedDeriv j f ((θ + Real.sqrt 2 * x) / τ)| /
          ((1 : ℝ) ^ j * (j ! : ℝ))) ^ n *
          (Real.exp (-(x ^ 2 / 2)) / Real.sqrt (2 * Real.pi))) =
        fun x : ℝ ↦ (5000 : ℝ) ^ n *
          (Real.exp (-(x ^ 2 / 2)) / Real.sqrt (2 * Real.pi)) := funext fun x ↦ by
      rw [hsum_eq n hn]
    rw [heq]
    exact hgauss_int.const_mul _
  · have heq : (fun x : ℝ ↦
        (∑ j ∈ Finset.Icc 1 n, |iteratedDeriv j f ((θ + Real.sqrt 2 * x) / τ)| /
          ((1 : ℝ) ^ j * (j ! : ℝ))) ^ n *
          (Real.exp (-(x ^ 2 / 2)) / Real.sqrt (2 * Real.pi))) =
        fun x : ℝ ↦ (5000 : ℝ) ^ n *
          (Real.exp (-(x ^ 2 / 2)) / Real.sqrt (2 * Real.pi)) := funext fun x ↦ by
      rw [hsum_eq n hn]
    rw [heq, integral_const_mul, hgauss_one, mul_one]
    exact five_thousand_pow_le_factorial n

/-- **Erratum 3** (`proof-thm-2.tex:150`, `appendix.tex:280`): on the valid linear link
`f θ = 5000 * θ` (`LinkAssumptions f 5000 1`), setting `N = 1`,
`τ = 4 * e^3 * (cTildeLink ⊔ 1)^2 * (linkL f cTildeLink (2 * N) ⊔ 1) * N`, `x = 0`, `y = √τ`
satisfies the paper's linear threshold hypothesis and domain bounds `|x| ≤ τ`, `|y - f(x/τ)| ≤ √τ`,
yet `truncSignedKernel N 1 (nonlinearTargetDensity f τ) y x < 0`. -/
theorem erratum3_positivity_nonlinear :
    let f : ℝ → ℝ := fun θ ↦ 5000 * θ
    let cLink : ℕ := 5000
    let cTildeLink : ℝ := 1
    let N : ℕ := 1
    let τ : ℝ := 4 * Real.exp 3 * (cTildeLink ⊔ 1) ^ 2 *
      (linkL f cTildeLink (2 * N) ⊔ 1) * (N : ℝ)
    let x : ℝ := 0
    let y : ℝ := Real.sqrt τ
    LinkAssumptions f cLink cTildeLink ∧ 1 ≤ N ∧
      4 * Real.exp 3 * (cTildeLink ⊔ 1) ^ 2 * (linkL f cTildeLink (2 * N) ⊔ 1) * (N : ℝ) ≤ τ ∧
      |x| ≤ τ ∧ |y - f (x / τ)| ≤ Real.sqrt τ ∧
      truncSignedKernel N 1 (nonlinearTargetDensity f τ) y x < 0 := by
  intro f cLink cTildeLink N τ x y
  have hlink := linear_link_linkAssumptions
  have hderiv1 : ∀ u : ℝ, iteratedDeriv 1 f u = 5000 := fun u ↦ by
    have hd : HasDerivAt f 5000 u := by
      simpa [f] using (hasDerivAt_id u).const_mul (5000 : ℝ)
    rw [iteratedDeriv_one, hd.deriv]
  have hderiv2 : ∀ u : ℝ, iteratedDeriv 2 f u = 0 := fun u ↦ by
    have hfun : iteratedDeriv 1 f = fun _ : ℝ ↦ (5000 : ℝ) := funext hderiv1
    rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, hfun]
    simp
  have hL_val : linkL f 1 2 = 5000 := by
    rw [linkL_def]
    have hpt : ∀ u : ℝ, ∑ j ∈ Finset.Icc 1 2, |iteratedDeriv j f u| / ((1 : ℝ) ^ j * (j ! : ℝ)) =
        5000 := fun u ↦ by
      rw [show Finset.Icc 1 2 = {1, 2} from by decide,
        Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), hderiv1 u, hderiv2 u]
      norm_num
    have himg : (fun u : ℝ ↦ ∑ j ∈ Finset.Icc 1 2,
          |iteratedDeriv j f u| / ((1 : ℝ) ^ j * (j ! : ℝ))) '' Set.Icc (-1 : ℝ) 1 =
        {5000} := by
      ext v
      simp only [Set.mem_image, Set.mem_singleton_iff, hpt]
      exact ⟨by rintro ⟨u, _, rfl⟩; rfl, by rintro rfl; exact ⟨0, by norm_num, rfl⟩⟩
    rw [himg, csSup_singleton]
  have hτ_val : τ = 20000 * Real.exp 3 := by
    dsimp only [τ, N, cTildeLink]
    rw [show 2 * 1 = 2 by rfl, hL_val]
    have hmax1 : (1 : ℝ) ⊔ 1 = 1 := max_self 1
    have hmax2 : (5000 : ℝ) ⊔ 1 = 5000 := max_eq_left (by norm_num)
    rw [hmax1, hmax2]
    push_cast
    ring
  have hτ_pos : 0 < τ := by rw [hτ_val]; positivity
  have hxy1 : |x| ≤ τ := by simp [x, hτ_pos.le]
  have hxy2 : |y - f (x / τ)| ≤ Real.sqrt τ := by
    simp [x, y, f, abs_of_nonneg (Real.sqrt_nonneg τ)]
  have hsecond : iteratedDeriv 2 (fun t ↦ nonlinearTargetDensity f τ y t) 0 =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(y ^ 2 / 2)) *
        ((y ^ 2 - 1) * (5000 / τ) ^ 2) := by
    have hfun : (fun t : ℝ ↦ nonlinearTargetDensity f τ y t) =
        fun t ↦ (Real.sqrt (2 * Real.pi))⁻¹ *
          Real.exp (-((y - (5000 / τ) * t) ^ 2 / 2)) := by
      ext t
      rw [ntd_eq]
      dsimp only [f]
      congr 3
      ring
    have hder1 : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ nonlinearTargetDensity f τ y s)
        ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((y - (5000 / τ) * t) ^ 2 / 2)) *
          ((y - (5000 / τ) * t) * (5000 / τ))) t := fun t ↦ by
      have hu : HasDerivAt (fun s : ℝ ↦ y - (5000 / τ) * s) (-(5000 / τ)) t :=
        (((hasDerivAt_id t).const_mul (5000 / τ)).const_sub y).congr_deriv (by ring)
      have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-((y - (5000 / τ) * s) ^ 2 / 2)))
          (Real.exp (-((y - (5000 / τ) * t) ^ 2 / 2)) * ((y - (5000 / τ) * t) * (5000 / τ)))
          t := by
        refine (((hu.pow 2).div_const 2).neg.exp).congr_deriv ?_
        simp only [Pi.neg_apply, Pi.pow_apply]
        ring
      rw [hfun]
      exact (hexp.const_mul (Real.sqrt (2 * Real.pi))⁻¹).congr_deriv (by ring)
    have hfn1 : deriv (fun t : ℝ ↦ nonlinearTargetDensity f τ y t) =
        fun t ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((y - (5000 / τ) * t) ^ 2 / 2)) *
          ((y - (5000 / τ) * t) * (5000 / τ)) := funext fun t ↦ (hder1 t).deriv
    have hd_a : HasDerivAt (fun t : ℝ ↦ Real.exp (-((y - (5000 / τ) * t) ^ 2 / 2)))
        (Real.exp (-(y ^ 2 / 2)) * (y * (5000 / τ))) 0 := by
      have hu : HasDerivAt (fun s : ℝ ↦ y - (5000 / τ) * s) (-(5000 / τ)) 0 :=
        (((hasDerivAt_id (0 : ℝ)).const_mul (5000 / τ)).const_sub y).congr_deriv (by ring)
      refine (((hu.pow 2).div_const 2).neg.exp).congr_deriv ?_
      simp only [Pi.neg_apply, Pi.pow_apply, mul_zero, sub_zero]
      ring
    have hd_b : HasDerivAt (fun t : ℝ ↦ (y - (5000 / τ) * t) * (5000 / τ))
        (-((5000 / τ) ^ 2)) 0 := by
      have hu : HasDerivAt (fun s : ℝ ↦ y - (5000 / τ) * s) (-(5000 / τ)) 0 :=
        (((hasDerivAt_id (0 : ℝ)).const_mul (5000 / τ)).const_sub y).congr_deriv (by ring)
      refine (hu.mul_const _).congr_deriv ?_
      ring
    have hd2 : HasDerivAt (fun t : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ *
        (Real.exp (-((y - (5000 / τ) * t) ^ 2 / 2)) * ((y - (5000 / τ) * t) * (5000 / τ))))
        ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(y ^ 2 / 2)) *
          ((y ^ 2 - 1) * (5000 / τ) ^ 2)) 0 := by
      refine ((hd_a.mul hd_b).const_mul (Real.sqrt (2 * Real.pi))⁻¹).congr_deriv ?_
      simp only [mul_zero, sub_zero]
      ring
    have hd2' : HasDerivAt (fun t : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ *
        Real.exp (-((y - (5000 / τ) * t) ^ 2 / 2)) * ((y - (5000 / τ) * t) * (5000 / τ)))
        ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(y ^ 2 / 2)) *
          ((y ^ 2 - 1) * (5000 / τ) ^ 2)) 0 := by
      have hcongr : (fun t : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ *
          Real.exp (-((y - (5000 / τ) * t) ^ 2 / 2)) * ((y - (5000 / τ) * t) * (5000 / τ))) =
          fun t : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ *
            (Real.exp (-((y - (5000 / τ) * t) ^ 2 / 2)) * ((y - (5000 / τ) * t) * (5000 / τ))) :=
        funext fun t ↦ mul_assoc _ _ _
      rw [hcongr]
      exact hd2
    rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one, hfn1, hd2'.deriv]
  have htsk : truncSignedKernel N 1 (nonlinearTargetDensity f τ) y x =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(τ / 2)) *
        (1 - (τ - 1) * (5000 / τ) ^ 2 / 2) := by
    rw [tsk_eq]
    simp only [N, x, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      Nat.mul_zero, iteratedDeriv_zero, mul_one]
    have h0d : ((0‼ : ℕ) : ℝ) = 1 := by exact_mod_cast (rfl : 0‼ = 1)
    have h2d : ((2‼ : ℕ) : ℝ) = 2 := by exact_mod_cast (rfl : 2‼ = 2)
    rw [h0d, h2d, div_one, hsecond, ntd_eq]
    have hy2 : y ^ 2 = τ := Real.sq_sqrt hτ_pos.le
    simp only [f, zero_div, mul_zero, sub_zero, hy2]
    ring
  have hneg : 1 - (τ - 1) * (5000 / τ) ^ 2 / 2 < 0 := by
    have he1_ge : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have he1_le : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have he3_ge : (8 : ℝ) ≤ Real.exp 3 := by
      have h : (2 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ zero_le_two he1_ge 3
      rw [← Real.exp_nat_mul] at h; norm_num at h; exact h
    have he3_le : Real.exp 3 ≤ 27 := by
      have h : (Real.exp 1) ^ 3 ≤ (3 : ℝ) ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le he1_le 3
      rw [← Real.exp_nat_mul] at h; norm_num at h; exact h
    have he6_eq : (Real.exp 3) ^ 2 = Real.exp 6 := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num
    have he3_pos : 0 < Real.exp 3 := Real.exp_pos 3
    have htau_ge : 160000 ≤ τ := by rw [hτ_val]; nlinarith
    have hratio : 1 < (τ - 1) * (5000 / τ) ^ 2 / 2 := by
      rw [hτ_val]
      have hden : 0 < 2 * (20000 * Real.exp 3) ^ 2 := by positivity
      have hcalc : (20000 * Real.exp 3 - 1) * (5000 / (20000 * Real.exp 3)) ^ 2 / 2 =
          (20000 * Real.exp 3 - 1) / (32 * (Real.exp 3) ^ 2) := by
        field_simp [he3_pos.ne']
        ring
      rw [hcalc, one_lt_div (by positivity)]
      nlinarith
    linarith
  refine ⟨hlink, le_rfl, le_rfl, hxy1, hxy2, ?_⟩
  rw [htsk]
  exact mul_neg_of_pos_of_neg (by positivity) hneg

/-! ### Erratum 4 (`parameters-rk-nonlinear`, `proof-thm-2.tex:298, 310`) -/

/-- **Erratum 4** (`proof-thm-2.tex:298, 310`): setting `M = 2 * √(2π)` makes the paper's identity
`2 * √(2π) * ∑ k ∈ range (N + 1), (1 / 2) ^ k = M` false for every `N ≥ 1`. -/
theorem erratum4_parameters_rk_nonlinear (N : ℕ) (hN : 1 ≤ N) :
    let M : ℝ := 2 * Real.sqrt (2 * Real.pi)
    M < 2 * Real.sqrt (2 * Real.pi) * ∑ k ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ k ∧
      2 * Real.sqrt (2 * Real.pi) * ∑ k ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ k ≠ M := by
  intro M
  have hsum : (3 / 2 : ℝ) ≤ ∑ k ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ k := by
    have hsub : Finset.range 2 ⊆ Finset.range (N + 1) :=
      Finset.range_mono (by omega)
    have h2 : ∑ k ∈ Finset.range 2, (1 / 2 : ℝ) ^ k = 3 / 2 := by
      norm_num [Finset.sum_range_succ]
    exact h2 ▸ Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
  have hsqrt_pos : 0 < 2 * Real.sqrt (2 * Real.pi) := by positivity
  have hlt : M < 2 * Real.sqrt (2 * Real.pi) * ∑ k ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ k := by
    calc M = 2 * Real.sqrt (2 * Real.pi) * 1 := (mul_one _).symm
      _ < 2 * Real.sqrt (2 * Real.pi) * (3 / 2 : ℝ) :=
          mul_lt_mul_of_pos_left (by norm_num) hsqrt_pos
      _ ≤ 2 * Real.sqrt (2 * Real.pi) * ∑ k ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ k := by gcongr
  exact ⟨hlt, hlt.ne'⟩

/-! ### Erratum 5 (`lemma:linear-combination`, `concrete-reduction.tex:442`, `appendix.tex:137`) -/

/-- **Erratum 5a** (`concrete-reduction.tex:442`): when `0 < ∑ k, |c k| < 1`, setting
`cTildeLink = (∑ k, |c k|) * max_k cTilde k` fails `LinkAssumptions` on the valid analytic link
`K = 1, g 0 = sin, cLink 0 = 0, cTilde 0 = 4, c 0 = 1 / 10000`. -/
theorem erratum5a_lemma_linear_combination :
    let g : Fin 1 → ℝ → ℝ := fun _ ↦ Real.sin
    let cLink : Fin 1 → ℕ := fun _ ↦ 0
    let cTilde : Fin 1 → ℝ := fun _ ↦ 4
    let c : Fin 1 → ℝ := fun _ ↦ 1 / 10000
    (∀ k : Fin 1, LinkAssumptions (g k) (cLink k) (cTilde k)) ∧
      0 < ∑ k : Fin 1, |c k| ∧
      ¬ LinkAssumptions (fun x ↦ ∑ k : Fin 1, c k * g k x)
          (Finset.univ.sup' Finset.univ_nonempty cLink)
          ((∑ k : Fin 1, |c k|) * Finset.univ.sup' Finset.univ_nonempty cTilde) := by
  intro g cLink cTilde c
  have hsin_ga : Real.sin ∈ globallyAnalyticClass 2 := by
    have h := sin_affine_mem_globallyAnalyticClass_of_le (a := 1) 0 zero_lt_two
      (by norm_num : 2 * |(1 : ℝ)| ≤ 2)
    simpa only [one_mul, add_zero] using h
  have hlink0 : LinkAssumptions Real.sin 0 4 := by
    simpa only [show (2 : ℝ) * 2 = 4 by norm_num] using
      linkAssumptions_of_mem_globallyAnalyticClass zero_lt_two hsin_ga
  have hc_pos : 0 < ∑ k : Fin 1, |c k| := by
    simp only [Fin.sum_univ_one, c]
    norm_num
  have hcontra : ¬ LinkAssumptions (fun x ↦ ∑ k : Fin 1, c k * g k x)
      (Finset.univ.sup' Finset.univ_nonempty cLink)
      ((∑ k : Fin 1, |c k|) * Finset.univ.sup' Finset.univ_nonempty cTilde) := by
    intro hbad
    have hsupT : Finset.univ.sup' Finset.univ_nonempty cTilde = 4 := by
      simp [cTilde]
    have hcT_val : (∑ k : Fin 1, |c k|) * Finset.univ.sup' Finset.univ_nonempty cTilde =
        1 / 2500 := by
      simp only [Fin.sum_univ_one, c, hsupT]
      norm_num
    have hcL_val : Finset.univ.sup' Finset.univ_nonempty cLink = 0 := by
      simp [cLink]
    have hf_val : (fun x : ℝ ↦ ∑ k : Fin 1, c k * g k x) =
        fun x : ℝ ↦ (1 / 10000 : ℝ) * Real.sin x :=
      funext fun x ↦ by simp [c, g]
    have hτ_cond : 2 * Real.sqrt 2 * max 1 |(0 : ℝ)| ≤ 2 * Real.sqrt 2 := by
      simp
    have hbd := hbad.derivBound 2 0 (2 * Real.sqrt 2) (by norm_num) hτ_cond
    have hint := hbad.derivIntegrable 2 0 (2 * Real.sqrt 2) (by norm_num) hτ_cond
    rw [hcT_val, hf_val] at hbd hint
    rw [hcL_val] at hbd
    simp only [zero_mul, Nat.factorial_zero, Nat.cast_one] at hbd
    have hderiv2 : ∀ u : ℝ,
        iteratedDeriv 2 (fun x : ℝ ↦ (1 / 10000 : ℝ) * Real.sin x) u =
          -(1 / 10000 : ℝ) * Real.sin u := fun u ↦ by
      rw [iteratedDeriv_const_mul_field, iteratedDeriv_succ, iteratedDeriv_one,
        Real.deriv_sin, Real.deriv_cos]
      ring
    have hintegrand_ge : ∀ x ∈ Set.Icc (Real.pi / 2) Real.pi,
        (66 : ℝ) ≤
          (∑ j ∈ Finset.Icc 1 2,
            |iteratedDeriv j (fun t ↦ (1 / 10000 : ℝ) * Real.sin t)
              ((0 + Real.sqrt 2 * x) / (2 * Real.sqrt 2))| /
              ((1 / 2500 : ℝ) ^ j * (j ! : ℝ))) ^ 2 *
            (Real.exp (-(x ^ 2 / 2)) / Real.sqrt (2 * Real.pi)) := by
      intro x hx
      have harg : (0 + Real.sqrt 2 * x) / (2 * Real.sqrt 2) = x / 2 := by
        have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
        field_simp [hs]
        ring
      rw [harg]
      have hsin_ge : Real.sqrt 2 / 2 ≤ Real.sin (x / 2) := by
        rw [← Real.sin_pi_div_four]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith [Real.pi_pos]) (by linarith [hx.2]) (by linarith [hx.1])
      have hsin_sq : 1 / 2 ≤ (Real.sin (x / 2)) ^ 2 := by
        have h1 : (Real.sqrt 2 / 2) ^ 2 ≤ (Real.sin (x / 2)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hsin_ge 2
        have h2 : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
          rw [div_pow, Real.sq_sqrt zero_le_two]; norm_num
        linarith
      have hsum_ge : (312 : ℝ) * |Real.sin (x / 2)| ≤
          ∑ j ∈ Finset.Icc 1 2,
            |iteratedDeriv j (fun t ↦ (1 / 10000 : ℝ) * Real.sin t) (x / 2)| /
              ((1 / 2500 : ℝ) ^ j * (j ! : ℝ)) := by
        rw [show Finset.Icc 1 2 = {1, 2} from by decide,
          Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), hderiv2 (x / 2)]
        have h1_nn : 0 ≤ |iteratedDeriv 1 (fun t ↦ (1 / 10000 : ℝ) * Real.sin t) (x / 2)| /
            ((1 / 2500 : ℝ) ^ 1 * (1 ! : ℝ)) := by positivity
        have h2_eq : |-(1 / 10000 : ℝ) * Real.sin (x / 2)| / ((1 / 2500 : ℝ) ^ 2 * (2 ! : ℝ)) =
            (625 / 2 : ℝ) * |Real.sin (x / 2)| := by
          rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10000)]
          norm_num
          ring
        rw [h2_eq]
        nlinarith [abs_nonneg (Real.sin (x / 2))]
      have hsq_ge : (48672 : ℝ) ≤
          (∑ j ∈ Finset.Icc 1 2,
            |iteratedDeriv j (fun t ↦ (1 / 10000 : ℝ) * Real.sin t) (x / 2)| /
              ((1 / 2500 : ℝ) ^ j * (j ! : ℝ))) ^ 2 := by
        have h1 := pow_le_pow_left₀ (by positivity) hsum_ge 2
        rw [mul_pow, sq_abs] at h1
        nlinarith
      have hexp_ge : (1 / 243 : ℝ) ≤ Real.exp (-(x ^ 2 / 2)) := by
        have hx2 : x ^ 2 ≤ Real.pi ^ 2 := pow_le_pow_left₀
          (by linarith [Real.pi_pos, hx.1]) hx.2 2
        have hpi2 : Real.pi ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
        have hx2_5 : -(5 : ℝ) ≤ -(x ^ 2 / 2) := by linarith
        have he5_le : Real.exp 5 ≤ 243 := by
          have he1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
          have h := pow_le_pow_left₀ (Real.exp_pos 1).le he1 5
          rw [← Real.exp_nat_mul] at h
          norm_num at h
          exact h
        have hinv : (1 / 243 : ℝ) ≤ Real.exp (-5) := by
          rw [Real.exp_neg, one_div]
          exact inv_anti₀ (Real.exp_pos 5) he5_le
        exact hinv.trans (Real.exp_le_exp.mpr hx2_5)
      have hsqrt_le : Real.sqrt (2 * Real.pi) ≤ 3 :=
        Real.sqrt_le_iff.mpr ⟨by positivity, by linarith [Real.pi_lt_d2]⟩
      have hdens_ge : (1 / 729 : ℝ) ≤ Real.exp (-(x ^ 2 / 2)) / Real.sqrt (2 * Real.pi) :=
        (by norm_num : (1 / 729 : ℝ) = (1 / 243 : ℝ) / 3).symm ▸
          div_le_div₀ (Real.exp_pos _).le hexp_ge (Real.sqrt_pos.mpr (by positivity)) hsqrt_le
      nlinarith
    have hset_le : ∫ x in Set.Icc (Real.pi / 2) Real.pi, (66 : ℝ) ≤
        ∫ x in Set.Icc (Real.pi / 2) Real.pi,
          (∑ j ∈ Finset.Icc 1 2,
            |iteratedDeriv j (fun t ↦ (1 / 10000 : ℝ) * Real.sin t)
              ((0 + Real.sqrt 2 * x) / (2 * Real.sqrt 2))| /
              ((1 / 2500 : ℝ) ^ j * (j ! : ℝ))) ^ 2 *
            (Real.exp (-(x ^ 2 / 2)) / Real.sqrt (2 * Real.pi)) :=
      setIntegral_mono_on (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne))
        hint.integrableOn measurableSet_Icc hintegrand_ge
    have hmono : ∫ x in Set.Icc (Real.pi / 2) Real.pi,
        (∑ j ∈ Finset.Icc 1 2,
          |iteratedDeriv j (fun t ↦ (1 / 10000 : ℝ) * Real.sin t)
            ((0 + Real.sqrt 2 * x) / (2 * Real.sqrt 2))| /
            ((1 / 2500 : ℝ) ^ j * (j ! : ℝ))) ^ 2 *
          (Real.exp (-(x ^ 2 / 2)) / Real.sqrt (2 * Real.pi)) ≤
        ∫ x : ℝ, (∑ j ∈ Finset.Icc 1 2,
          |iteratedDeriv j (fun t ↦ (1 / 10000 : ℝ) * Real.sin t)
            ((0 + Real.sqrt 2 * x) / (2 * Real.sqrt 2))| /
            ((1 / 2500 : ℝ) ^ j * (j ! : ℝ))) ^ 2 *
          (Real.exp (-(x ^ 2 / 2)) / Real.sqrt (2 * Real.pi)) :=
      setIntegral_le_integral hint (ae_of_all _ fun _ ↦ by positivity)
    have hconst_int : (66 : ℝ) * (Real.pi / 2) =
        ∫ x in Set.Icc (Real.pi / 2) Real.pi, (66 : ℝ) := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith [Real.pi_pos])]
      ring
    have hgt : (1 : ℝ) < (66 : ℝ) * (Real.pi / 2) := by nlinarith [Real.pi_gt_three]
    linarith
  exact ⟨fun _ ↦ hlink0, hc_pos, hcontra⟩

/-- **Erratum 5b** (`appendix.tex:137`): the intermediate step `(∑ |c_k| a_k)^n ≤ (∑ |c_l|)^n *
∑ (|c_k| / ∑ |c_l|)^n * a_k^n` drops the factor `(|c_k| / S)` rather than `(|c_k| / S)^n` and fails
for `K = 2, n = 2, c = ![1, 1], a = ![1, 1]`. -/
theorem erratum5b_appendix_jensen_step :
    let n : ℕ := 2
    let c : Fin 2 → ℝ := ![1, 1]
    let a : Fin 2 → ℝ := ![1, 1]
    (∑ l : Fin 2, |c l|) ^ n *
        ∑ k : Fin 2, (|c k| / ∑ l : Fin 2, |c l|) ^ n * a k ^ n <
      (∑ k : Fin 2, |c k| * a k) ^ n := by
  norm_num [Fin.sum_univ_two]

/-! ### Erratum 6 (`thm:reduction-ROS-BC`, `applications.tex:286`) -/

/-- **Erratum 6** (`applications.tex:286`): for any fixed `1 ≤ k ≤ n`, `0 < δ < 1`, `0 < τ`, and
reduction parameters `(N, T)`, taking `r, c ∈ sparseUnitVectors n k` and sufficiently large `μ > 0`
yields `δ < probTvDist ((submatrixModelMeasure n μ r c).bind (submatrixReductionKernel n τ N T))
(submatrixModelMeasure n (μ^2 / (τ^2 * k)) |r| |c|)`, refuting an unbounded `\sup_{μ ∈ ℝ}` at
fixed `τ`. -/
theorem erratum6_thm_reduction_ros_bc {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {δ τ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hτ : 0 < τ) (N T : ℕ) :
    ∃ (μ : ℝ) (r c : EuclideanSpace ℝ (Fin n)),
      0 < μ ∧ r ∈ sparseUnitVectors n k ∧ c ∈ sparseUnitVectors n k ∧
        δ < probTvDist
          ((submatrixModelMeasure n μ r c).bind (submatrixReductionKernel n τ N T))
          (submatrixModelMeasure n (μ ^ 2 / (τ ^ 2 * (k : ℝ)))
            (entrywiseAbs r) (entrywiseAbs c)) := by
  let r₀ : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (fun i : Fin n ↦ if (i : ℕ) < k then 1 / Real.sqrt k else 0)
  have hsqrt_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr (by exact_mod_cast hk)
  have hr₀_mem : r₀ ∈ sparseUnitVectors n k := by
    rw [mem_sparseUnitVectors_iff]
    have hsupp : Finset.univ.filter (fun i : Fin n ↦ r₀ i ≠ 0) =
        Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, r₀]
      split_ifs with hi
      · exact iff_of_true (one_div_ne_zero hsqrt_pos.ne') hi
      · exact iff_of_false (fun h ↦ h rfl) hi
    have hcard : (Finset.univ.filter (fun i : Fin n ↦ r₀ i ≠ 0)).card = k := by
      rw [hsupp]
      have hbij :
          (Finset.range k).card = (Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k)).card :=
        Finset.card_bij (fun m hm ↦ ⟨m, (Finset.mem_range.mp hm).trans_le hkn⟩)
          (fun m hm ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩)
          (fun _ _ _ _ h ↦ Fin.val_eq_of_eq h)
          (fun i hi ↦ ⟨i.1, Finset.mem_range.mpr (Finset.mem_filter.mp hi).2, Fin.eta i _⟩)
      exact hbij.symm.trans (Finset.card_range k)
    refine ⟨?_, hcard, fun i ↦ ?_⟩
    · have hnorm_sq : ‖r₀‖ ^ 2 = 1 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        have hite : ∀ i : Fin n, (r₀ i) ^ 2 =
            if (i : ℕ) < k then (1 / Real.sqrt k) ^ 2 else 0 := fun i ↦ by
          simp only [r₀]; split_ifs <;> simp
        simp_rw [hite, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← hsupp, hcard,
          one_div, inv_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
        exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega))
      nlinarith [norm_nonneg r₀]
    · simp only [r₀]; split_ifs
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
  let i₀ : Fin n := ⟨0, lt_of_lt_of_le hk hkn⟩
  have hr₀_0 : r₀ i₀ = 1 / Real.sqrt k := by
    have hk0 : (0 : ℕ) < k := hk
    simp [r₀, i₀, hk0]
  let t : ℝ := Real.sqrt (2 * Real.log (2 / (1 - δ)))
  have hlog_pos : 0 < 2 * Real.log (2 / (1 - δ)) := by
    have hgt : 1 < 2 / (1 - δ) := by rw [one_lt_div (by linarith)]; linarith
    exact mul_pos two_pos (Real.log_pos hgt)
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have hexp_t : Real.exp (-t ^ 2 / 2) = (1 - δ) / 2 := by
    have ht2 : t ^ 2 = 2 * Real.log (2 / (1 - δ)) := Real.sq_sqrt hlog_pos.le
    rw [ht2, show -(2 * Real.log (2 / (1 - δ))) / 2 = Real.log ((1 - δ) / 2) by
      rw [neg_div, mul_div_cancel_left₀ _ two_ne_zero, ← Real.log_inv, inv_div]]
    exact Real.exp_log (by linarith)
  let μ : ℝ := (τ + t) * (k : ℝ)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hμ_pos : 0 < μ := mul_pos (by linarith) hk_pos
  have hmean : μ * r₀ i₀ * r₀ i₀ = τ + t := by
    rw [hr₀_0]
    have hsq : (Real.sqrt k) ^ 2 = (k : ℝ) := Real.sq_sqrt (Nat.cast_nonneg k)
    dsimp only [μ]
    field_simp [hsqrt_pos.ne']
    rw [hsq]
  refine ⟨μ, r₀, r₀, hμ_pos, hr₀_mem, hr₀_mem, ?_⟩
  let E : Set (Matrix (Fin n) (Fin n) ℝ) := {M | M i₀ i₀ = 0}
  let p₀ : Fin n × Fin n := (i₀, i₀)
  have hE_eq : E = (matrixProdMeasurableEquiv n).symm ⁻¹'
      (Function.eval p₀ ⁻¹' ({0} : Set ℝ)) := by
    ext M
    simp only [E, Set.mem_ofPred_eq, Set.mem_preimage, Function.eval]
    rfl
  have hE_meas : MeasurableSet E := by
    rw [hE_eq]
    exact (measurableSet_singleton (0 : ℝ)).preimage
      ((measurable_pi_apply p₀).comp (matrixProdMeasurableEquiv n).symm.measurable)
  let eMat : (Fin n × Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ :=
    fun g ↦ Matrix.of fun i j ↦ g (i, j)
  have heMat_meas : Measurable eMat := (matrixProdMeasurableEquiv n).measurable
  have hpre_E : eMat ⁻¹' E = Function.eval p₀ ⁻¹' ({0} : Set ℝ) := by
    ext g; simp [E, eMat, p₀, Set.mem_ofPred_eq]
  let νsrc := ((gaussianSourceMeasure 1 (μ * r₀ i₀ * r₀ i₀)).bind
    (nonlinearReductionKernel (fun z : ℝ ↦ z ^ 2) τ N T))
  let νtgt := gaussianSourceMeasure 1
    ((μ ^ 2 / (τ ^ 2 * (k : ℝ))) * entrywiseAbs r₀ i₀ * entrywiseAbs r₀ i₀)
  have hsrc_bind : (submatrixModelMeasure n μ r₀ r₀).bind (submatrixReductionKernel n τ N T) =
      (Measure.pi fun p : Fin n × Fin n ↦
        (gaussianSourceMeasure 1 (μ * r₀ p.1 * r₀ p.2)).bind
          (nonlinearReductionKernel (fun z : ℝ ↦ z ^ 2) τ N T)).map eMat := by
    rw [submatrixModelMeasure_eq_map_pi, srk_eq,
      bind_entrywiseMatrixKernel_map_pi]
  have hprob_comp : ∀ p : Fin n × Fin n,
      IsProbabilityMeasure ((gaussianSourceMeasure 1 (μ * r₀ p.1 * r₀ p.2)).bind
        (nonlinearReductionKernel (fun z : ℝ ↦ z ^ 2) τ N T)) := fun p ↦
    isProbabilityMeasure_bind
      (nonlinearReductionKernel (fun z : ℝ ↦ z ^ 2) τ N T).measurable.aemeasurable
      (ae_of_all _ fun _ ↦ IsMarkovKernel.isProbabilityMeasure _)
  have hsrc_E : ((submatrixModelMeasure n μ r₀ r₀).bind
      (submatrixReductionKernel n τ N T)).real E = νsrc.real ({0} : Set ℝ) := by
    rw [hsrc_bind, measureReal_def, Measure.map_apply heMat_meas hE_meas, hpre_E,
      ← Measure.map_apply (measurable_pi_apply p₀) (measurableSet_singleton 0),
      (MeasureTheory.measurePreserving_eval _ p₀).map_eq]
    rfl
  have htgt_E : (submatrixModelMeasure n (μ ^ 2 / (τ ^ 2 * (k : ℝ)))
      (entrywiseAbs r₀) (entrywiseAbs r₀)).real E = 0 := by
    rw [submatrixModelMeasure_eq_map_pi, measureReal_def, Measure.map_apply heMat_meas hE_meas,
      hpre_E, ← Measure.map_apply (measurable_pi_apply p₀) (measurableSet_singleton 0),
      (MeasureTheory.measurePreserving_eval _ p₀).map_eq]
    change (νtgt {0}).toReal = 0
    have hνtgt_eq := gsm_one
      ((μ ^ 2 / (τ ^ 2 * (k : ℝ))) * entrywiseAbs r₀ i₀ * entrywiseAbs r₀ i₀)
    have hnull := ProbabilityTheory.nullSingletonClass_gaussianReal
      (μ := (μ ^ 2 / (τ ^ 2 * (k : ℝ))) * entrywiseAbs r₀ i₀ * entrywiseAbs r₀ i₀)
      (v := 1) one_ne_zero
    rw [show νtgt = ProbabilityTheory.gaussianReal
        ((μ ^ 2 / (τ ^ 2 * (k : ℝ))) * entrywiseAbs r₀ i₀ * entrywiseAbs r₀ i₀) 1 from hνtgt_eq,
      hnull.measure_singleton 0, ENNReal.toReal_zero]
  have htail_le : (gaussianSourceMeasure 1 (τ + t)).real {z : ℝ | |z| ≤ τ} ≤ (1 - δ) / 2 := by
    have hmap : gaussianSourceMeasure 1 (τ + t) =
        (ProbabilityTheory.gaussianReal 0 1).map (fun z ↦ (τ + t) + z) := by
      rw [gsm_one, ProbabilityTheory.gaussianReal_map_const_add, zero_add]
    have hmeas_le : MeasurableSet {z : ℝ | |z| ≤ τ} :=
      measurableSet_le continuous_abs.measurable measurable_const
    have hsub : (fun z : ℝ ↦ (τ + t) + z) ⁻¹' {z : ℝ | |z| ≤ τ} ⊆ {z : ℝ | t ≤ |z|} := by
      intro z hz
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, abs_le] at hz ⊢
      exact le_abs.mpr (Or.inr (by linarith [hz.1]))
    calc (gaussianSourceMeasure 1 (τ + t)).real {z : ℝ | |z| ≤ τ}
        = (ProbabilityTheory.gaussianReal 0 1).real
            ((fun z : ℝ ↦ (τ + t) + z) ⁻¹' {z : ℝ | |z| ≤ τ}) := by
          rw [hmap, measureReal_def, Measure.map_apply (measurable_const_add _) hmeas_le,
            ← measureReal_def]
      _ ≤ (ProbabilityTheory.gaussianReal 0 1).real {z : ℝ | t ≤ |z|} :=
          measureReal_mono hsub
      _ ≤ Real.exp (-t ^ 2 / 2) := by
          simpa only [show Real.toNNReal ((1 : ℝ) ^ 2) = 1 by norm_num] using
            gaussianReal_abs_ge_le zero_le_one le_rfl ht0
      _ = (1 - δ) / 2 := hexp_t
  have htail_gt : (1 + δ) / 2 ≤ (gaussianSourceMeasure 1 (τ + t)).real {z : ℝ | τ < |z|} := by
    have hmeas_le : MeasurableSet {z : ℝ | |z| ≤ τ} :=
      measurableSet_le continuous_abs.measurable measurable_const
    have hcompl : {z : ℝ | |z| ≤ τ}ᶜ = {z : ℝ | τ < |z|} := by
      ext z; simp [Set.mem_ofPred_eq]
    have hc := measureReal_compl (μ := gaussianSourceMeasure 1 (τ + t)) hmeas_le
    rw [hcompl, probReal_univ] at hc
    linarith
  have hsrc_ge : (1 + δ) / 2 ≤ νsrc.real ({0} : Set ℝ) := by
    have hνeq : νsrc = (gaussianSourceMeasure 1 (τ + t)).bind
        (nonlinearReductionKernel (fun z : ℝ ↦ z ^ 2) τ N T) := by
      dsimp only [νsrc]; rw [hmean]
    have hmeas_gt : MeasurableSet {z : ℝ | τ < |z|} :=
      measurableSet_lt measurable_const continuous_abs.measurable
    have hle_enn : (gaussianSourceMeasure 1 (τ + t)) {z : ℝ | τ < |z|} ≤ νsrc {0} := by
      rw [hνeq, Measure.bind_apply (measurableSet_singleton 0)
        (nonlinearReductionKernel (fun z : ℝ ↦ z ^ 2) τ N T).measurable.aemeasurable]
      calc (gaussianSourceMeasure 1 (τ + t)) {z : ℝ | τ < |z|}
          = ∫⁻ _ in {z : ℝ | τ < |z|}, (1 : ℝ≥0∞) ∂(gaussianSourceMeasure 1 (τ + t)) := by
              rw [setLIntegral_const, one_mul]
        _ = ∫⁻ z in {z : ℝ | τ < |z|},
              nonlinearReductionKernel (fun z : ℝ ↦ z ^ 2) τ N T z {0}
              ∂(gaussianSourceMeasure 1 (τ + t)) := by
              refine setLIntegral_congr_fun hmeas_gt fun z hz ↦ ?_
              rw [nonlinearReductionKernel_apply_of_lt_abs N T hz, Measure.dirac_apply_of_mem rfl]
        _ ≤ ∫⁻ z, nonlinearReductionKernel (fun z : ℝ ↦ z ^ 2) τ N T z {0}
              ∂(gaussianSourceMeasure 1 (τ + t)) := setLIntegral_le_lintegral _ _
    have hνprob : IsProbabilityMeasure νsrc := by
      dsimp only [νsrc]
      exact isProbabilityMeasure_bind
        (nonlinearReductionKernel (fun z : ℝ ↦ z ^ 2) τ N T).measurable.aemeasurable
        (ae_of_all _ fun _ ↦ IsMarkovKernel.isProbabilityMeasure _)
    exact htail_gt.trans (ENNReal.toReal_mono (measure_ne_top νsrc _) hle_enn)
  have hprob_lhs : IsProbabilityMeasure
      ((submatrixModelMeasure n μ r₀ r₀).bind (submatrixReductionKernel n τ N T)) :=
    isProbabilityMeasure_bind (submatrixReductionKernel n τ N T).measurable.aemeasurable
      (ae_of_all _ fun _ ↦ IsMarkovKernel.isProbabilityMeasure _)
  have htv := abs_measureReal_sub_le_probTvDist
    ((submatrixModelMeasure n μ r₀ r₀).bind (submatrixReductionKernel n τ N T))
    (submatrixModelMeasure n (μ ^ 2 / (τ ^ 2 * (k : ℝ)))
      (entrywiseAbs r₀) (entrywiseAbs r₀))
    hE_meas
  rw [hsrc_E, htgt_E, sub_zero, abs_of_nonneg measureReal_nonneg] at htv
  linarith

/-! ### Erratum 1b (`example:bounded-psi` density validity, `concrete-reduction.tex:254`) -/

/-- **Erratum 1b** (`concrete-reduction.tex:254`): `ψ ≡ 0` belongs to `globallyAnalyticClass 1`
and has finite `M = 1` (`BddAbove`), yet `e^{-ψ}` is not integrable and `LogDensityAssumptions`
fails; density integrability/normalization (`∫ e^{-ψ} = 1`, `∫ e^{-2ψ} < ∞`) is an unstated
prerequisite of `example:bounded-psi`. -/
theorem erratum1b_example_bounded_psi_normalization :
    let ψ : ℝ → ℝ := fun _ ↦ 0
    (0 : ℝ) < 1 ∧ ψ ∈ globallyAnalyticClass 1 ∧
      BddAbove ((fun t : ℝ ↦ Real.exp (-ψ t + ψ (t / 2))) '' Set.univ) ∧
      sSup ((fun t : ℝ ↦ Real.exp (-ψ t + ψ (t / 2))) '' Set.univ) = 1 ∧
      ¬ Integrable (fun t : ℝ ↦ Real.exp (-ψ t)) volume ∧
      ¬ Integrable (fun t : ℝ ↦ Real.exp (-2 * ψ t)) volume ∧
      ¬ LogDensityAssumptions ψ 0 1 := by
  intro ψ
  have hga : ψ ∈ globallyAnalyticClass 1 := by
    rw [mem_globallyAnalyticClass_iff]
    refine ⟨contDiff_const, fun x ↦ ?_⟩
    have hzx : ∀ j : ℕ,
        |iteratedDeriv (j + 1) ψ x| / ((1 : ℝ) ^ (j + 1) * ((j + 1)! : ℝ)) = 0 := fun j ↦ by
      simp [ψ]
    simp_rw [hzx]
    exact ⟨summable_zero, by simp⟩
  have hM : BddAbove ((fun t : ℝ ↦ Real.exp (-ψ t + ψ (t / 2))) '' Set.univ) ∧
      sSup ((fun t : ℝ ↦ Real.exp (-ψ t + ψ (t / 2))) '' Set.univ) = 1 := by
    have himg : (fun t : ℝ ↦ Real.exp (-ψ t + ψ (t / 2))) '' Set.univ = {1} := by
      ext y; simp [ψ]
    rw [himg]; exact ⟨bddAbove_singleton, csSup_singleton _⟩
  have hnot : ¬ Integrable (fun t : ℝ ↦ Real.exp (-ψ t)) volume := by
    simp only [ψ, neg_zero, Real.exp_zero]
    rw [integrable_const_iff]
    rintro (h0 | hfin)
    · norm_num at h0
    · have : IsFiniteMeasure (volume : Measure ℝ) := hfin
      have htop : (volume : Measure ℝ) Set.univ < ∞ := measure_lt_top _ _
      simp at htop
  have hnot2 : ¬ Integrable (fun t : ℝ ↦ Real.exp (-2 * ψ t)) volume := by
    simpa [ψ] using hnot
  exact ⟨one_pos, hga, hM.1, hM.2, hnot, hnot2, fun hLog ↦ hnot hLog.integrableExp⟩

/-! ### Erratum 7 (`example:monomial` at `B = 0` and `4 * sup θ^2`, `proof-thm-2.tex:451–454`) -/

/-- **Erratum 7** (`concrete-reduction.tex:422`, `proof-thm-2.tex:451–454`):
(a) At `B = 0`, `cTildeLink = 4 * e * B = 0` violates `LinkAssumptions` (`0 < cTildeLink`).
(b) On `Θ = [-1, 1], τ = 2`, `4 * sup θ^2 ≤ τ^2` holds yet `assump:link`'s `2√2 max 1 |θ| ≤ τ`
fails at `θ = 1`; more generally, for any `A > 0` (`C_B log^{...}`) and `C ≥ 8`, choosing
`θ = √A + 1, τ = √(A + 4 θ^2)` satisfies `A + 4 θ^2 ≤ τ^2` while violating both `2√2 max 1 |θ| ≤ τ`
(`assump:link`) and `C θ^2 ≤ τ^2` (`assump:thm-nonlinear`). -/
theorem erratum7_monomial_zero_and_four_sup :
    (4 * Real.exp 1 * ((0 : ℕ) : ℝ) = 0 ∧
      ¬ LinkAssumptions (fun θ : ℝ ↦ θ ^ 0) (2 * 0 + 1) (4 * Real.exp 1 * ((0 : ℕ) : ℝ))) ∧
    (let Θ : Set ℝ := Set.Icc (-1) 1
     BddAbove ((fun θ : ℝ ↦ θ ^ 2) '' Θ) ∧
     4 * sSup ((fun θ : ℝ ↦ θ ^ 2) '' Θ) ≤ (2 : ℝ) ^ 2 ∧
     ∃ θ ∈ Θ, ¬ (2 * Real.sqrt 2 * max 1 |θ| ≤ (2 : ℝ))) ∧
    ∀ {A C : ℝ}, 0 < A → 8 ≤ C →
      ∃ θ τ : ℝ, 0 < τ ∧
        A + 4 * sSup ((fun x : ℝ ↦ x ^ 2) '' {θ}) ≤ τ ^ 2 ∧
        ¬ (2 * Real.sqrt 2 * max 1 |θ| ≤ τ) ∧
        ¬ (C * sSup ((fun x : ℝ ↦ x ^ 2) '' {θ}) ≤ τ ^ 2) := by
  refine ⟨⟨by simp, fun h ↦ by simpa using h.cTildePos⟩, ?_, ?_⟩
  · intro Θ
    have himg : (fun θ : ℝ ↦ θ ^ 2) '' Θ = Set.Icc 0 1 := by
      ext y; constructor
      · rintro ⟨x, hx, rfl⟩
        dsimp only
        exact ⟨sq_nonneg x,
          by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg x) (abs_le.mpr hx)⟩
      · intro hy
        refine ⟨Real.sqrt y, ?_, Real.sq_sqrt hy.1⟩
        exact ⟨by linarith [Real.sqrt_nonneg y],
          Real.sqrt_le_iff.mpr ⟨zero_le_one, by simpa using hy.2⟩⟩
    have hbdd : BddAbove ((fun θ : ℝ ↦ θ ^ 2) '' Θ) := by rw [himg]; exact bddAbove_Icc
    have hsup : sSup ((fun θ : ℝ ↦ θ ^ 2) '' Θ) = 1 := by
      rw [himg]; exact csSup_Icc zero_le_one
    refine ⟨hbdd, by rw [hsup]; norm_num, ⟨1, ⟨by norm_num, by norm_num⟩, ?_⟩⟩
    intro hle
    have hsq : (2 * Real.sqrt 2 * max 1 |(1 : ℝ)|) ^ 2 ≤ (2 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hle 2
    rw [abs_one, max_self, mul_one, mul_pow, Real.sq_sqrt zero_le_two] at hsq
    norm_num at hsq
  · intro A C hA hC
    let θ : ℝ := Real.sqrt A + 1
    let τ : ℝ := Real.sqrt (A + 4 * θ ^ 2)
    have hθ_sq : A < θ ^ 2 := by
      have h1 : (Real.sqrt A) ^ 2 = A := Real.sq_sqrt hA.le
      have h2 : 0 ≤ Real.sqrt A := Real.sqrt_nonneg A
      dsimp [θ]; nlinarith
    have hτ_pos : 0 < τ := Real.sqrt_pos.mpr (by positivity)
    have hτ_sq : τ ^ 2 = A + 4 * θ ^ 2 := Real.sq_sqrt (by positivity)
    have hsup_eq : sSup ((fun x : ℝ ↦ x ^ 2) '' {θ}) = θ ^ 2 := by
      rw [Set.image_singleton, csSup_singleton]
    refine ⟨θ, τ, hτ_pos, ?_, ?_, ?_⟩
    · rw [hsup_eq, hτ_sq]
    · intro hle
      have hsq : (2 * Real.sqrt 2 * max 1 |θ|) ^ 2 ≤ τ ^ 2 :=
        pow_le_pow_left₀ (by positivity) hle 2
      have h1 : 8 * θ ^ 2 ≤ (2 * Real.sqrt 2 * max 1 |θ|) ^ 2 := by
        calc 8 * θ ^ 2 = (2 * Real.sqrt 2 * |θ|) ^ 2 := by
              rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two, sq_abs]; ring
          _ ≤ (2 * Real.sqrt 2 * max 1 |θ|) ^ 2 := by gcongr; exact le_max_right _ _
      linarith
    · rw [hsup_eq, hτ_sq]
      nlinarith

/-! ### Erratum 8 (`example:analytical`, `concrete-reduction.tex:462`, `proof-thm-2.tex:489–491`) -/

/-- **Erratum 8** (`concrete-reduction.tex:462`, `proof-thm-2.tex:489–491`):
(a) On the valid analytic link `f ≡ 0` (`f ∈ globallyAnalyticClass R` for every `R > 0`) and
`Θ = {0}`, `ε = 1/2`, for EVERY `C > 0` choosing small `R > 0` lets `τ = 1/100` satisfy
`C R^2 log^2(C/ε) + 4 sup θ^2 ≤ τ^2`, yet `nonlinearReductionKernel f τ N T` incurs TV error
`> 1/2` for ALL `N, T`.
(b) Moreover `(C̃_f ∨ 1)^4 N^2 ≥ log^4(C/ε)` even as `R → 0+`, while `C R^2 log^2(C/ε) → 0`. -/
theorem erratum8_example_analytical (C : ℝ) (hC : 0 < C) :
    let f : ℝ → ℝ := fun _ ↦ 0
    let Θ : Set ℝ := {0}
    let ε : ℝ := 1 / 2
    let τ : ℝ := 1 / 100
    let R : ℝ := min 1 (1 / (100 * Real.sqrt C * (|Real.log (C / ε)| + 1)))
    0 < R ∧ f ∈ globallyAnalyticClass R ∧
      C * R ^ 2 * (Real.log (C / ε)) ^ 2 + 4 * sSup ((fun θ : ℝ ↦ θ ^ 2) '' Θ) ≤ τ ^ 2 ∧
      ∀ N T : ℕ, ε < probTvDist
        ((gaussianSourceMeasure 1 0).bind (nonlinearReductionKernel f τ N T))
        (nonlinearTargetMeasure f τ 0) := by
  intro f Θ ε τ R
  have hR_pos : 0 < R := by
    dsimp [R]; positivity
  have hf_ga : f ∈ globallyAnalyticClass R := by
    rw [mem_globallyAnalyticClass_iff]
    refine ⟨contDiff_const, fun x ↦ ?_⟩
    have hzx : ∀ j : ℕ,
        |iteratedDeriv (j + 1) f x| / (R ^ (j + 1) * ((j + 1)! : ℝ)) = 0 := fun j ↦ by
      simp [f]
    simp_rw [hzx]
    exact ⟨summable_zero, by simp⟩
  have hsup0 : sSup ((fun θ : ℝ ↦ θ ^ 2) '' Θ) = 0 := by
    simp [Θ]
  have hR_bd : R ≤ 1 / (100 * Real.sqrt C * (|Real.log (C / ε)| + 1)) := min_le_right _ _
  have hτ_cond : C * R ^ 2 * (Real.log (C / ε)) ^ 2 + 4 * sSup ((fun θ : ℝ ↦ θ ^ 2) '' Θ) ≤
      τ ^ 2 := by
    rw [hsup0, mul_zero, add_zero]
    have hlog_sq : (Real.log (C / ε)) ^ 2 ≤ (|Real.log (C / ε)| + 1) ^ 2 := by
      rw [← sq_abs (Real.log (C / ε))]
      exact pow_le_pow_left₀ (abs_nonneg _) (by linarith [abs_nonneg (Real.log (C / ε))]) 2
    have hR2 : R ^ 2 ≤ (1 / (100 * Real.sqrt C * (|Real.log (C / ε)| + 1))) ^ 2 :=
      pow_le_pow_left₀ hR_pos.le hR_bd 2
    have hinv_eq : (1 / (100 * Real.sqrt C * (|Real.log (C / ε)| + 1))) ^ 2 =
        (1 / 100 : ℝ) ^ 2 / C / (|Real.log (C / ε)| + 1) ^ 2 := by
      rw [div_pow, one_pow, mul_pow, mul_pow, Real.sq_sqrt hC.le]
      field_simp [hC.ne', (by positivity : |Real.log (C / ε)| + 1 ≠ 0)]
    calc C * R ^ 2 * (Real.log (C / ε)) ^ 2
        ≤ C * (1 / (100 * Real.sqrt C * (|Real.log (C / ε)| + 1))) ^ 2 *
            (|Real.log (C / ε)| + 1) ^ 2 := by gcongr
      _ = C * ((1 / 100 : ℝ) ^ 2 / C / (|Real.log (C / ε)| + 1) ^ 2) *
            (|Real.log (C / ε)| + 1) ^ 2 := by rw [hinv_eq]
      _ = (1 / 100 : ℝ) ^ 2 := by
          field_simp [hC.ne', (by positivity : |Real.log (C / ε)| + 1 ≠ 0)]
      _ = τ ^ 2 := by rfl
  refine ⟨hR_pos, hf_ga, hτ_cond, fun N T ↦ ?_⟩
  have hprob_bind : IsProbabilityMeasure
      ((gaussianSourceMeasure 1 0).bind (nonlinearReductionKernel f τ N T)) :=
    isProbabilityMeasure_bind (nonlinearReductionKernel f τ N T).measurable.aemeasurable
      (ae_of_all _ fun _ ↦ IsMarkovKernel.isProbabilityMeasure _)
  have hprob_tgt : IsProbabilityMeasure (nonlinearTargetMeasure f τ 0) := by
    rw [ntm_eq]; exact ProbabilityTheory.instIsProbabilityMeasureGaussianReal _ 1
  have htgt_zero : (nonlinearTargetMeasure f τ 0).real ({0} : Set ℝ) = 0 := by
    rw [ntm_eq, measureReal_def,
      (ProbabilityTheory.nullSingletonClass_gaussianReal (μ := f (0 / τ)) (v := 1)
        one_ne_zero).measure_singleton 0, ENNReal.toReal_zero]
  have hgauss_band : (gaussianSourceMeasure 1 0) (Set.Icc (-τ) τ) ≤ ENNReal.ofReal (1 / 100) := by
    rw [gsm_one, ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero,
      MeasureTheory.withDensity_apply _ measurableSet_Icc]
    have hpdf_le :
        ∀ x : ℝ, ProbabilityTheory.gaussianPDF 0 1 x ≤ ENNReal.ofReal (1 / 2) := fun x ↦ by
      rw [ProbabilityTheory.gaussianPDF_def, ProbabilityTheory.gaussianPDFReal_def]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsqrt2pi : (2 : ℝ) ≤ Real.sqrt (2 * Real.pi) :=
        Real.le_sqrt_of_sq_le (by linarith [Real.pi_gt_three])
      have hinv : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 / 2 := by
        rw [one_div, inv_le_inv₀ (by positivity) two_pos]; exact hsqrt2pi
      have hexp1 : Real.exp (-(x - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) ≤ 1 :=
        Real.exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
      simp only [NNReal.coe_one, mul_one] at hexp1 ⊢
      exact (mul_le_of_le_one_right (by positivity) hexp1).trans hinv
    calc ∫⁻ x in Set.Icc (-τ) τ, ProbabilityTheory.gaussianPDF 0 1 x
        ≤ ∫⁻ _ in Set.Icc (-τ) τ, ENNReal.ofReal (1 / 2) :=
          setLIntegral_mono' measurableSet_Icc fun x _ ↦ hpdf_le x
      _ = ENNReal.ofReal (1 / 2) * volume (Set.Icc (-τ) τ) := setLIntegral_const _ _
      _ = ENNReal.ofReal (1 / 2) * ENNReal.ofReal (τ - (-τ)) := by
          rw [Real.volume_Icc]
      _ = ENNReal.ofReal ((1 / 2 : ℝ) * (2 * τ)) := by
          rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
      _ = ENNReal.ofReal (1 / 100) := by norm_num [τ]
  have htail_gt : (99 / 100 : ℝ) ≤ (gaussianSourceMeasure 1 0).real {x : ℝ | τ < |x|} := by
    have hmeas_le : MeasurableSet (Set.Icc (-τ) τ) := measurableSet_Icc
    have hreal_band : (gaussianSourceMeasure 1 0).real (Set.Icc (-τ) τ) ≤ 1 / 100 := by
      rw [measureReal_def]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hgauss_band).trans_eq
        (ENNReal.toReal_ofReal (by norm_num))
    have hcompl_eq : (Set.Icc (-τ) τ)ᶜ = {x : ℝ | τ < |x|} := by
      ext x
      rw [Set.mem_compl_iff, Set.mem_Icc, Set.mem_ofPred_eq, not_and_or, lt_abs]
      constructor
      · rintro (h | h) <;> [right; left] <;> linarith
      · rintro (h | h) <;> [right; left] <;> linarith
    have hc := measureReal_compl (μ := gaussianSourceMeasure 1 0) hmeas_le
    rw [hcompl_eq, probReal_univ] at hc
    linarith
  have hsrc_ge : (99 / 100 : ℝ) ≤
      ((gaussianSourceMeasure 1 0).bind (nonlinearReductionKernel f τ N T)).real ({0} : Set ℝ) := by
    have hmeas_gt : MeasurableSet {x : ℝ | τ < |x|} :=
      measurableSet_lt measurable_const continuous_abs.measurable
    have hle_enn : (gaussianSourceMeasure 1 0) {x : ℝ | τ < |x|} ≤
        ((gaussianSourceMeasure 1 0).bind (nonlinearReductionKernel f τ N T)) {0} := by
      rw [Measure.bind_apply (measurableSet_singleton 0)
        (nonlinearReductionKernel f τ N T).measurable.aemeasurable]
      calc (gaussianSourceMeasure 1 0) {x : ℝ | τ < |x|}
          = ∫⁻ _ in {x : ℝ | τ < |x|}, (1 : ℝ≥0∞) ∂(gaussianSourceMeasure 1 0) := by
              rw [setLIntegral_const, one_mul]
        _ = ∫⁻ x in {x : ℝ | τ < |x|}, nonlinearReductionKernel f τ N T x {0}
              ∂(gaussianSourceMeasure 1 0) := by
              refine setLIntegral_congr_fun hmeas_gt fun x hx ↦ ?_
              rw [nonlinearReductionKernel_apply_of_lt_abs N T hx, Measure.dirac_apply_of_mem rfl]
        _ ≤ ∫⁻ x, nonlinearReductionKernel f τ N T x {0} ∂(gaussianSourceMeasure 1 0) :=
              setLIntegral_le_lintegral _ _
    exact htail_gt.trans (ENNReal.toReal_mono (measure_ne_top _ _) hle_enn)
  have htv := abs_measureReal_sub_le_probTvDist
    ((gaussianSourceMeasure 1 0).bind (nonlinearReductionKernel f τ N T))
    (nonlinearTargetMeasure f τ 0) (measurableSet_singleton 0)
  rw [htgt_zero, sub_zero, abs_of_nonneg measureReal_nonneg] at htv
  dsimp only [ε]
  linarith

end Papers.arxiv_2510_07250
