module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naokant Deo, Sandeep Kumar, "Durrmeyer type
   operators linked with Boas-Buck type polynomials", arXiv:2503.02243,
   https://arxiv.org/abs/2503.02243. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_02243.Definitions

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Generating-Function Rigidity for Boas-Buck-Goyal Operators

This module proves unconditional rigidity results for the quadratic generating-function component
$\mathcal{T}$ of Boas-Buck-Goyal polynomials under the standing positivity, normalization, and
logarithmic-derivative asymptotic hypotheses, without assuming any sign restriction on the power
series coefficients $r_j$ of $\mathcal{T}(s) = \sum_{j=0}^\infty r_j s^{j+1}$. All results are
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2503_02243.BoasBuckSetup.S_pos_on_Icc` and
  `Papers.arxiv_2503_02243.BoasBuckSetup.ξ_quad_pos_on_Icc`: strict positivity of
  $\mathcal{S}(s)$ and $\xi(y^2 \mathcal{T}(s) + y \mathcal{U}(s) + \mathcal{V}(s))$ for all
  $y \ge 0$ and $s \in [0, 1]$ whenever $p_0 \neq 0$ and $q_0 \neq 0$.
* `Papers.arxiv_2503_02243.BoasBuckSetup.mul_deriv_genFun_div_le`: Chebyshev tilt inequality
  $0 \le a \frac{\partial_s G(y, a)}{G(y, a)} \le \frac{\partial_s G(y, 1)}{G(y, 1)}$ for
  $y \ge 0$ and $a \in [0, 1]$, where $G(y, s) = \mathrm{genFun}(y, s)$.
* `Papers.arxiv_2503_02243.BoasBuckSetup.T_nonpos_on_Icc`: unconditional nonpositivity
  $\mathcal{T}(s) \le 0$ on $[0, 1]$ under $p_0 \neq 0$, $q_0 \neq 0$,
  $\lim_{t \to +\infty} \xi'(t)/\xi(t) = 1$, and
  $\lim_{n \to \infty} \xi'(p_n(x))/\xi(p_n(x)) = 1$.
* `Papers.arxiv_2503_02243.BoasBuckSetup.tendsto_boasBuckPoly_div_pow_two_mul`: high-degree
  rescaling limit $\lim_{y \to +\infty} \Theta_j(y) / y^{2j} = q_0 p_j r_0^j$ for entire $\xi$.
* `Papers.arxiv_2503_02243.BoasBuckSetup.coeffR_zero_eq_zero_of_entire`,
  `Papers.arxiv_2503_02243.BoasBuckSetup.deriv_T_zero_eq_zero_of_entire`, and
  `Papers.arxiv_2503_02243.BoasBuckSetup.not_forall_coeffR_ne_zero_of_entire`: unconditional
  vanishing $r_0 = \mathcal{T}'(0) = 0$ for every entire kernel $\xi$ without any sign hypothesis
  on $r_j$.
* `Papers.arxiv_2503_02243.BoasBuckSetup.T_eq_zero_on_Icc_of_tendsto_neg_zero` and
  `Papers.arxiv_2503_02243.BoasBuckSetup.coeffR_eq_zero_of_tendsto_neg_zero`: full vanishing
  $\mathcal{T} \equiv 0$ on $[0, 1]$ and $r_j = 0$ for all $j \in \mathbb{N}$ whenever
  $\lim_{t \to +\infty} \xi(-t) = 0$.
* `Papers.arxiv_2503_02243.canonicalBoasBuckSetup_rigidity_witness`: joint intended-domain
  satisfiability of all hypotheses on `canonicalBoasBuckSetup`.

## Source correspondence

* Section 1 (lines 55-72) and Section 2 (lines 138-145): generating-function setup
  $\mathcal{S}(s)\,\xi(x^2 \mathcal{T}(s) + x \mathcal{U}(s) + \mathcal{V}(s)) =
  \sum_{j=0}^\infty \Theta_j(x) s^j$ together with $\mathcal{T}'(1) = 0$ and the asymptotic
  logarithmic-derivative conditions $\lim_{t \to +\infty} \xi'(t)/\xi(t) = 1$ and
  $\lim_{n \to \infty} \xi'(p_n(x))/\xi(p_n(x)) = 1$.

## Formalization Notes

* Section 1, line 61 (`arXiv:2503.02243v1`): the requirement $r_j \neq 0$ for all $j \ge 0$ is
  refuted unconditionally for entire $\xi$ at $j = 0$ by
  `BoasBuckSetup.coeffR_zero_eq_zero_of_entire` and
  `BoasBuckSetup.not_forall_coeffR_ne_zero_of_entire` (with no sign restriction on $r_j$), and
  for all $j \ge 0$ under $\lim_{t \to +\infty} \xi(-t) = 0$ by
  `BoasBuckSetup.coeffR_eq_zero_of_tendsto_neg_zero`.
-/

public section

namespace Papers.arxiv_2503_02243

open scoped Topology NNReal Nat
open Filter Set

/-! ### Step 1: Strict Positivity of Generating Factors on $[0, 1]$ -/

private lemma BoasBuckSetup.abs_lt_ρ_of_mem_Icc (B : BoasBuckSetup) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : |s| < B.ρ := by
  rw [abs_of_nonneg hs.1]
  exact hs.2.trans_lt B.one_lt_ρ

private lemma hasDerivAt_re_of_diffOn_ball {f : ℂ → ℂ} {r : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 r)) {s : ℝ} (hs : |s| < r) :
    HasDerivAt (fun u : ℝ ↦ (f u).re) (deriv f s).re s := by
  have hmem : (s : ℂ) ∈ Metric.ball (0 : ℂ) r := by
    simpa [Complex.norm_real, Real.norm_eq_abs] using hs
  exact (hf.differentiableAt (Metric.isOpen_ball.mem_nhds hmem)).hasDerivAt.real_of_complex

private lemma continuousOn_re_of_diffOn_ball {f : ℂ → ℂ} {r : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 r)) :
    ContinuousOn (fun u : ℝ ↦ (f u).re) (Metric.ball 0 r) := fun s hs ↦
  (hasDerivAt_re_of_diffOn_ball hf
    (by simpa [Real.norm_eq_abs] using hs)).continuousAt.continuousWithinAt

private lemma BoasBuckSetup.coeffP_zero_eq (B : BoasBuckSetup) : B.coeffP 0 = B.ξ 0 := by
  simp [BoasBuckSetup.coeffP_def]

private lemma BoasBuckSetup.coeffQ_zero_eq (B : BoasBuckSetup) : B.coeffQ 0 = B.S 0 := by
  simp [BoasBuckSetup.coeffQ_def]

private lemma BoasBuckSetup.T_zero_eq (B : BoasBuckSetup) : B.T 0 = 0 := by simp [B.Tc_zero]
private lemma BoasBuckSetup.U_zero_eq (B : BoasBuckSetup) : B.U 0 = 0 := by simp [B.Uc_zero]
private lemma BoasBuckSetup.V_zero_eq (B : BoasBuckSetup) : B.V 0 = 0 := by simp [B.Vc_zero]

private lemma BoasBuckSetup.boasBuckPoly_zero_eq (B : BoasBuckSetup) (y : ℝ) :
    B.boasBuckPoly 0 y = B.coeffQ 0 * B.coeffP 0 := by
  rw [BoasBuckSetup.boasBuckPoly_def, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one,
    div_one, ← Complex.ofReal_zero, ← B.genFun_eq_re_genFunC y (by simpa using B.ρ_pos),
    BoasBuckSetup.genFun_def, B.T_zero_eq, B.U_zero_eq, B.V_zero_eq]
  simp [B.coeffQ_zero_eq, B.coeffP_zero_eq]

private lemma BoasBuckSetup.coeffP_zero_pos (B : BoasBuckSetup) (hp0 : B.coeffP 0 ≠ 0) :
    0 < B.coeffP 0 := by
  rw [B.coeffP_zero_eq] at hp0 ⊢
  exact lt_of_le_of_ne (B.ξ_nonneg 0) (Ne.symm hp0)

private lemma BoasBuckSetup.coeffQ_zero_pos (B : BoasBuckSetup) (hp0 : B.coeffP 0 ≠ 0)
    (hq0 : B.coeffQ 0 ≠ 0) : 0 < B.coeffQ 0 := by
  have hnn : 0 ≤ B.coeffQ 0 * B.coeffP 0 :=
    B.boasBuckPoly_zero_eq 0 ▸ B.boasBuckPoly_nonneg le_rfl
  exact lt_of_le_of_ne (nonneg_of_mul_nonneg_left hnn (B.coeffP_zero_pos hp0)) (Ne.symm hq0)

private lemma BoasBuckSetup.coeffQ_mul_coeffP_le_genFun (B : BoasBuckSetup) {y : ℝ} (hy : 0 ≤ y)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    B.coeffQ 0 * B.coeffP 0 ≤ B.genFun y s := by
  obtain ⟨r, hr1, hsum⟩ := B.exists_hasSum_boasBuckPoly hy
  have hs_sum := hsum s (by rw [abs_of_nonneg hs.1]; exact hs.2.trans_lt hr1)
  have h0 : B.boasBuckPoly 0 y * s ^ 0 ≤ B.genFun y s :=
    le_hasSum hs_sum 0 fun j _ ↦ mul_nonneg (B.boasBuckPoly_nonneg hy) (pow_nonneg hs.1 j)
  simpa [B.boasBuckPoly_zero_eq y] using h0

private lemma BoasBuckSetup.genFun_pos_on_Icc (B : BoasBuckSetup) (hp0 : B.coeffP 0 ≠ 0)
    (hq0 : B.coeffQ 0 ≠ 0) {y : ℝ} (hy : 0 ≤ y) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    0 < B.genFun y s :=
  (mul_pos (B.coeffQ_zero_pos hp0 hq0) (B.coeffP_zero_pos hp0)).trans_le
    (B.coeffQ_mul_coeffP_le_genFun hy hs)

/-- Strict positivity of $\mathcal{S}(s)$ on $[0, 1]$ whenever $p_0 \neq 0$ and $q_0 \neq 0$. -/
theorem BoasBuckSetup.S_pos_on_Icc (B : BoasBuckSetup) (hp0 : B.coeffP 0 ≠ 0)
    (hq0 : B.coeffQ 0 ≠ 0) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    0 < B.S s := by
  have hne : ∀ u ∈ Icc (0 : ℝ) 1, B.S u ≠ 0 := fun u hu hSu ↦ by
    have hpos := B.genFun_pos_on_Icc hp0 hq0 le_rfl hu
    rw [BoasBuckSetup.genFun_def, hSu, zero_mul] at hpos
    exact lt_irrefl 0 hpos
  by_contra hle
  push Not at hle
  have hlt : B.S s < 0 := lt_of_le_of_ne hle (hne s hs)
  have hcont : ContinuousOn B.S (Icc s 1) :=
    (continuousOn_re_of_diffOn_ball B.diffOn_Sc).mono fun u hu ↦ by
      rw [Metric.mem_ball, dist_zero_right]
      exact B.abs_lt_ρ_of_mem_Icc ⟨hs.1.trans hu.1, hu.2⟩
  rcases intermediate_value_Icc hs.2 hcont ⟨hlt.le, B.S_one_pos.le⟩ with ⟨u, hu, hSu⟩
  exact hne u ⟨hs.1.trans hu.1, hu.2⟩ hSu

/-- Strict positivity of $\xi(y^2 \mathcal{T}(s) + y \mathcal{U}(s) + \mathcal{V}(s))$ for all
$y \ge 0$ and $s \in [0, 1]$ whenever $p_0 \neq 0$ and $q_0 \neq 0$. -/
theorem BoasBuckSetup.ξ_quad_pos_on_Icc (B : BoasBuckSetup) (hp0 : B.coeffP 0 ≠ 0)
    (hq0 : B.coeffQ 0 ≠ 0) {y : ℝ} (hy : 0 ≤ y) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    0 < B.ξ (y ^ 2 * B.T s + y * B.U s + B.V s) := by
  have hgen := B.genFun_pos_on_Icc hp0 hq0 hy hs
  rw [BoasBuckSetup.genFun_def] at hgen
  exact pos_of_mul_pos_right hgen (B.S_pos_on_Icc hp0 hq0 hs).le

/-! ### Step 2: Chebyshev Tilt Inequality on Power Series -/

private lemma chebyshev_tilt_tsum {c : ℕ → ℝ} (hc : ∀ j, 0 ≤ c j)
    (hsum1 : Summable (fun j : ℕ ↦ (j : ℝ) * c j)) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    (∑' j : ℕ, (j : ℝ) * c j * a ^ j) * (∑' k : ℕ, c k) ≤
      (∑' j : ℕ, c j * a ^ j) * (∑' k : ℕ, (k : ℝ) * c k) := by
  have hsum0 : Summable c := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun j ↦ hc (j + 1)) (fun j ↦ ?_)
      ((summable_nat_add_iff 1).mpr hsum1)
    have hj1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
    simpa using mul_le_mul_of_nonneg_right hj1 (hc (j + 1))
  have hapow : ∀ j : ℕ, a ^ j ≤ 1 := fun j ↦ pow_le_one₀ ha.1 ha.2
  have hsum_ca : Summable (fun j : ℕ ↦ c j * a ^ j) :=
    Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (hc j) (pow_nonneg ha.1 j))
      (fun j ↦ mul_le_of_le_one_right (hc j) (hapow j)) hsum0
  have hsum_jca : Summable (fun j : ℕ ↦ (j : ℝ) * c j * a ^ j) :=
    Summable.of_nonneg_of_le
      (fun j ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg j) (hc j)) (pow_nonneg ha.1 j))
      (fun j ↦ mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg j) (hc j)) (hapow j)) hsum1
  have hfin : ∀ N : ℕ,
      (∑ j ∈ Finset.range N, (j : ℝ) * c j * a ^ j) * (∑ k ∈ Finset.range N, c k) ≤
        (∑ j ∈ Finset.range N, c j * a ^ j) * (∑ k ∈ Finset.range N, (k : ℝ) * c k) := by
    intro N
    have hnn : 0 ≤ ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
        c j * c k * ((k : ℝ) - (j : ℝ)) * (a ^ j - a ^ k) := by
      refine Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦ ?_
      have hcc : 0 ≤ c j * c k := mul_nonneg (hc j) (hc k)
      rcases le_total j k with hjk | hkj
      · exact mul_nonneg
          (mul_nonneg hcc (sub_nonneg.mpr (by exact_mod_cast hjk)))
          (sub_nonneg.mpr (pow_le_pow_of_le_one ha.1 ha.2 hjk))
      · exact mul_assoc (c j * c k) ((k : ℝ) - (j : ℝ)) (a ^ j - a ^ k) ▸
          mul_nonneg hcc (mul_nonneg_of_nonpos_of_nonpos
            (sub_nonpos.mpr (by exact_mod_cast hkj))
            (sub_nonpos.mpr (pow_le_pow_of_le_one ha.1 ha.2 hkj)))
    have hid : (∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
        c j * c k * ((k : ℝ) - (j : ℝ)) * (a ^ j - a ^ k)) =
        2 * ((∑ j ∈ Finset.range N, c j * a ^ j) * (∑ k ∈ Finset.range N, (k : ℝ) * c k) -
          (∑ j ∈ Finset.range N, (j : ℝ) * c j * a ^ j) * (∑ k ∈ Finset.range N, c k)) := by
      have hterm : ∀ j k : ℕ, c j * c k * ((k : ℝ) - (j : ℝ)) * (a ^ j - a ^ k) =
          ((c j * a ^ j) * ((k : ℝ) * c k) - ((j : ℝ) * c j * a ^ j) * c k) +
          (((j : ℝ) * c j) * (c k * a ^ k) - c j * ((k : ℝ) * c k * a ^ k)) := by
        intro j k; ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hs1 : (∑ x ∈ Finset.range N, ∑ y ∈ Finset.range N, (c x * a ^ x) * ((y : ℝ) * c y)) =
          (∑ j ∈ Finset.range N, c j * a ^ j) * (∑ k ∈ Finset.range N, (k : ℝ) * c k) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      have hs2 : (∑ x ∈ Finset.range N, ∑ y ∈ Finset.range N, ((x : ℝ) * c x * a ^ x) * c y) =
          (∑ j ∈ Finset.range N, (j : ℝ) * c j * a ^ j) * (∑ k ∈ Finset.range N, c k) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      have hs3 : (∑ x ∈ Finset.range N, ∑ y ∈ Finset.range N, ((x : ℝ) * c x) * (c y * a ^ y)) =
          (∑ j ∈ Finset.range N, c j * a ^ j) * (∑ k ∈ Finset.range N, (k : ℝ) * c k) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; exact mul_comm _ _
      have hs4 : (∑ x ∈ Finset.range N, ∑ y ∈ Finset.range N, c x * ((y : ℝ) * c y * a ^ y)) =
          (∑ j ∈ Finset.range N, (j : ℝ) * c j * a ^ j) * (∑ k ∈ Finset.range N, c k) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; exact mul_comm _ _
      rw [hs1, hs2, hs3, hs4]; ring
    linarith
  exact le_of_tendsto_of_tendsto
    (hsum_jca.hasSum.tendsto_sum_nat.mul hsum0.hasSum.tendsto_sum_nat)
    (hsum_ca.hasSum.tendsto_sum_nat.mul hsum1.hasSum.tendsto_sum_nat)
    (Eventually.of_forall hfin)

private lemma BoasBuckSetup.hasSum_mul_boasBuckPoly_pow (B : BoasBuckSetup) {y : ℝ} (hy : 0 ≤ y)
    {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    HasSum (fun j : ℕ ↦ (j : ℝ) * B.boasBuckPoly j y * a ^ j) (a * deriv (B.genFun y) a) := by
  obtain ⟨r₀, hr₀, hdiff⟩ := B.exists_diffOn_genFunC y hy
  set r := min B.ρ r₀
  have har : |a| < r := by rw [abs_of_nonneg ha.1]; exact ha.2.trans_lt (lt_min B.one_lt_ρ hr₀)
  have hdiff' : DifferentiableOn ℂ (B.genFunC y) (Metric.ball 0 r) :=
    hdiff.mono (Metric.ball_subset_ball (min_le_right _ _))
  have haz : (a : ℂ) ∈ Metric.ball (0 : ℂ) r := by
    simpa [Complex.norm_real, Real.norm_eq_abs] using har
  have hre := Complex.reCLM.hasSum
    ((Complex.hasSum_taylorSeries_on_ball (hdiff'.deriv Metric.isOpen_ball) haz).mul_left (a : ℂ))
  have hd_re := hasDerivAt_re_of_diffOn_ball hdiff' har
  have heq : B.genFun y =ᶠ[𝓝 a] fun u : ℝ ↦ (B.genFunC y u).re := by
    filter_upwards [Metric.isOpen_ball.mem_nhds
      (by rw [Metric.mem_ball, dist_zero_right]; exact B.abs_lt_ρ_of_mem_Icc ha)] with u hu
    exact B.genFun_eq_re_genFunC y (by simpa [Real.norm_eq_abs] using hu)
  have hlim : (Complex.reCLM ((a : ℂ) * deriv (B.genFunC y) a)) = a * deriv (B.genFun y) a := by
    simp only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    rw [heq.deriv_eq, hd_re.deriv]
  rw [hlim] at hre
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
  refine hre.congr_fun fun j ↦ ?_
  simp only [Complex.reCLM_apply, sub_zero, smul_eq_mul]
  have hiter : iteratedDeriv j (deriv (B.genFunC y)) 0 = iteratedDeriv (j + 1) (B.genFunC y) 0 :=
    iteratedDeriv_succ' (n := j) (f := B.genFunC y) ▸ rfl
  have hfact_ne : (((j + 1)! : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hiter_eq : iteratedDeriv (j + 1) (B.genFunC y) 0 =
      (B.boasBuckPoly (j + 1) y : ℂ) * ((j + 1)! : ℂ) :=
    ((eq_div_iff hfact_ne).mp (B.ofReal_boasBuckPoly (j + 1) hy)).symm
  have hterm_c :
      (a : ℂ) * ((j ! : ℂ)⁻¹ * ((a : ℂ) ^ j * iteratedDeriv j (deriv (B.genFunC y)) 0)) =
      Complex.ofReal ((((j + 1 : ℕ) : ℝ) * B.boasBuckPoly (j + 1) y * a ^ (j + 1))) := by
    rw [hiter, hiter_eq, Nat.factorial_succ]
    have hjf : (j ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    push_cast; field_simp [hjf]; ring
  rw [hterm_c, Complex.ofReal_re]

/-- Chebyshev tilt inequality for the Boas-Buck generating function: for all $y \ge 0$ and
$a \in [0, 1]$, assuming $p_0 \neq 0$ and $q_0 \neq 0$,
$$0 \le a \frac{\partial_s \mathrm{genFun}(y, a)}{\mathrm{genFun}(y, a)} \le
  \frac{\partial_s \mathrm{genFun}(y, 1)}{\mathrm{genFun}(y, 1)}.$$ -/
theorem BoasBuckSetup.mul_deriv_genFun_div_le (B : BoasBuckSetup) (hp0 : B.coeffP 0 ≠ 0)
    (hq0 : B.coeffQ 0 ≠ 0) {y : ℝ} (hy : 0 ≤ y) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    0 ≤ a * (deriv (B.genFun y) a / B.genFun y a) ∧
      a * (deriv (B.genFun y) a / B.genFun y a) ≤ deriv (B.genFun y) 1 / B.genFun y 1 := by
  have hga_pos : 0 < B.genFun y a := B.genFun_pos_on_Icc hp0 hq0 hy ha
  have hg1_pos : 0 < B.genFun y 1 := B.genFun_pos_on_Icc hp0 hq0 hy ⟨zero_le_one, le_rfl⟩
  have hsa := B.hasSum_mul_boasBuckPoly_pow hy ha
  have hs0a : HasSum (fun j : ℕ ↦ B.boasBuckPoly j y * a ^ j) (B.genFun y a) := by
    obtain ⟨r, hr1, hsum⟩ := B.exists_hasSum_boasBuckPoly hy
    exact hsum a (by rw [abs_of_nonneg ha.1]; exact ha.2.trans_lt hr1)
  have hs01 : HasSum (fun j : ℕ ↦ B.boasBuckPoly j y) (B.genFun y 1) := by
    simpa [BoasBuckSetup.genFun_def] using B.hasSum_boasBuckPoly_one hy
  have hs11 := B.hasSum_mul_boasBuckPoly_one hy
  have had_nn : 0 ≤ a * deriv (B.genFun y) a :=
    hsa.nonneg fun j ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg j) (B.boasBuckPoly_nonneg hy)) (pow_nonneg ha.1 j)
  refine ⟨by rw [mul_div_assoc']; exact div_nonneg had_nn hga_pos.le, ?_⟩
  have htilt := chebyshev_tilt_tsum (fun j ↦ B.boasBuckPoly_nonneg hy) hs11.summable ha
  rw [hsa.tsum_eq, hs01.tsum_eq, hs0a.tsum_eq, hs11.tsum_eq] at htilt
  rw [mul_div_assoc', div_le_div_iff₀ hga_pos hg1_pos]
  linarith

/-! ### Step 3: Logarithmic Derivative Identity and Normalized Squeeze -/

private lemma BoasBuckSetup.differentiable_ξ (B : BoasBuckSetup) : Differentiable ℝ B.ξ :=
  B.contDiff_ξ.differentiable (by decide)

private lemma BoasBuckSetup.hasDerivAt_genFun (B : BoasBuckSetup) (y : ℝ) {s : ℝ} (hs : |s| < B.ρ) :
    HasDerivAt (B.genFun y)
      (deriv B.S s * B.ξ (y ^ 2 * B.T s + y * B.U s + B.V s) +
        B.S s * (deriv B.ξ (y ^ 2 * B.T s + y * B.U s + B.V s) *
          (y ^ 2 * deriv B.T s + y * deriv B.U s + deriv B.V s))) s := by
  have hdS : HasDerivAt B.S (deriv B.S s) s :=
    (hasDerivAt_re_of_diffOn_ball B.diffOn_Sc hs).differentiableAt.hasDerivAt
  have hdT : HasDerivAt B.T (deriv B.T s) s :=
    (hasDerivAt_re_of_diffOn_ball B.diffOn_Tc hs).differentiableAt.hasDerivAt
  have hdU : HasDerivAt B.U (deriv B.U s) s :=
    (hasDerivAt_re_of_diffOn_ball B.diffOn_Uc hs).differentiableAt.hasDerivAt
  have hdV : HasDerivAt B.V (deriv B.V s) s :=
    (hasDerivAt_re_of_diffOn_ball B.diffOn_Vc hs).differentiableAt.hasDerivAt
  have hdQ : HasDerivAt (fun u : ℝ ↦ y ^ 2 * B.T u + y * B.U u + B.V u)
      (y ^ 2 * deriv B.T s + y * deriv B.U s + deriv B.V s) s :=
    ((hdT.const_mul (y ^ 2)).add (hdU.const_mul y)).add hdV
  have hdcomp : HasDerivAt (fun u : ℝ ↦ B.ξ (y ^ 2 * B.T u + y * B.U u + B.V u))
      (deriv B.ξ (y ^ 2 * B.T s + y * B.U s + B.V s) *
        (y ^ 2 * deriv B.T s + y * deriv B.U s + deriv B.V s)) s :=
    (B.differentiable_ξ _).hasDerivAt.comp s hdQ
  exact hdS.mul hdcomp

/-- Logarithmic derivative formula for `B.genFun y` on $[0, 1]$ when $p_0 \neq 0$ and
$q_0 \neq 0$. -/
theorem BoasBuckSetup.deriv_genFun_div_eq (B : BoasBuckSetup) (hp0 : B.coeffP 0 ≠ 0)
    (hq0 : B.coeffQ 0 ≠ 0) {y : ℝ} (hy : 0 ≤ y) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    deriv (B.genFun y) s / B.genFun y s =
      deriv B.S s / B.S s +
        (deriv B.ξ (y ^ 2 * B.T s + y * B.U s + B.V s) /
          B.ξ (y ^ 2 * B.T s + y * B.U s + B.V s)) *
          (y ^ 2 * deriv B.T s + y * deriv B.U s + deriv B.V s) := by
  have hS_ne : B.S s ≠ 0 := (B.S_pos_on_Icc hp0 hq0 hs).ne'
  have hξ_ne : B.ξ (y ^ 2 * B.T s + y * B.U s + B.V s) ≠ 0 :=
    (B.ξ_quad_pos_on_Icc hp0 hq0 hy hs).ne'
  rw [(B.hasDerivAt_genFun y (B.abs_lt_ρ_of_mem_Icc hs)).deriv, BoasBuckSetup.genFun_def]
  set q := y ^ 2 * B.T s + y * B.U s + B.V s
  field_simp [hS_ne, hξ_ne]

private lemma BoasBuckSetup.tendsto_deriv_genFun_one_div_sq (B : BoasBuckSetup)
    (hp0 : B.coeffP 0 ≠ 0) (hq0 : B.coeffQ 0 ≠ 0)
    (hlim1 : Tendsto (fun n : ℕ ↦ deriv B.ξ (B.quadArg n 1) / B.ξ (B.quadArg n 1)) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ ↦ (deriv (B.genFun n) 1 / B.genFun n 1) / (n : ℝ) ^ 2) atTop (𝓝 0) := by
  have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hinv2 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 0) := by
    simpa [one_div, inv_pow] using hinv.pow 2
  have hlin : Tendsto
      (fun n : ℕ ↦ (deriv B.S 1 / B.S 1) * ((1 : ℝ) / (n : ℝ) ^ 2) +
        (deriv B.ξ (B.quadArg n 1) / B.ξ (B.quadArg n 1)) *
          ((1 : ℝ) / (n : ℝ) + deriv B.V 1 * ((1 : ℝ) / (n : ℝ) ^ 2)))
      atTop (𝓝 0) := by
    have h0 : (deriv B.S 1 / B.S 1) * 0 + 1 * (0 + deriv B.V 1 * 0) = (0 : ℝ) := by ring
    rw [← h0]
    exact (hinv2.const_mul _).add (hlim1.mul (hinv.add (hinv2.const_mul _)))
  refine hlin.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [B.deriv_genFun_div_eq hp0 hq0 (Nat.cast_nonneg n) ⟨zero_le_one, le_rfl⟩]
  have hq : (n : ℝ) ^ 2 * B.T 1 + (n : ℝ) * B.U 1 + B.V 1 = B.quadArg n 1 := by simp
  have hdT1 : deriv B.T 1 = 0 := B.deriv_T_one
  have hdU1 : deriv B.U 1 = 1 := B.deriv_U_one
  rw [hq, hdT1, hdU1]
  field_simp [hn0]; ring

private lemma tendsto_quad_atTop_of_pos {c₂ : ℝ} (hc₂ : 0 < c₂) (c₁ c₀ : ℝ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * c₂ + (n : ℝ) * c₁ + c₀) atTop atTop := by
  have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hinv2 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 0) := by
    simpa [one_div, inv_pow] using hinv.pow 2
  have hcoef : Tendsto
      (fun n : ℕ ↦ c₂ + c₁ * ((1 : ℝ) / (n : ℝ)) + c₀ * ((1 : ℝ) / (n : ℝ) ^ 2))
      atTop (𝓝 c₂) := by
    have h := ((tendsto_const_nhds (x := c₂)).add (hinv.const_mul c₁)).add (hinv2.const_mul c₀)
    simpa using h
  have hsq : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
  refine (hsq.atTop_mul_pos hc₂ hcoef).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hn0]

/-! ### Step 4: Unconditional Nonpositivity $\mathcal{T}(s) \le 0$ on $[0, 1]$ -/

private lemma BoasBuckSetup.continuousOn_T_Icc (B : BoasBuckSetup) : ContinuousOn B.T (Icc 0 1) :=
  (continuousOn_re_of_diffOn_ball B.diffOn_Tc).mono fun _ hu ↦ by
    rw [Metric.mem_ball, dist_zero_right]; exact B.abs_lt_ρ_of_mem_Icc hu

private lemma BoasBuckSetup.differentiableOn_T_Ioo (B : BoasBuckSetup) :
    DifferentiableOn ℝ B.T (Ioo 0 1) := fun _ hu ↦
  (hasDerivAt_re_of_diffOn_ball B.diffOn_Tc
    (B.abs_lt_ρ_of_mem_Icc ⟨hu.1.le, hu.2.le⟩)).differentiableAt.differentiableWithinAt

/-- Unconditional nonpositivity of $\mathcal{T}(s)$ on $[0, 1]$: under $p_0 \neq 0$, $q_0 \neq 0$,
$\lim_{t \to +\infty} \xi'(t)/\xi(t) = 1$, and
$\lim_{n \to \infty} \xi'(p_n(x))/\xi(p_n(x)) = 1$ for $x > 0$, one has $\mathcal{T}(s) \le 0$ for
all $s \in [0, 1]$ (with no entireness assumption on $\xi$ and no sign assumption on $r_j$). -/
theorem BoasBuckSetup.T_nonpos_on_Icc (B : BoasBuckSetup)
    (hp0 : B.coeffP 0 ≠ 0) (hq0 : B.coeffQ 0 ≠ 0)
    (hlim_top : Tendsto (fun t : ℝ ↦ deriv B.ξ t / B.ξ t) atTop (𝓝 1))
    (hlim_quad : ∀ x : ℝ, 0 < x →
      Tendsto (fun n : ℕ ↦ deriv B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)) atTop (𝓝 1)) :
    ∀ s ∈ Icc (0 : ℝ) 1, B.T s ≤ 0 := by
  intro s_in hs_in
  by_contra hs_pos
  push Not at hs_pos
  have hex_Ioo : ∃ s₁ ∈ Ioo (0 : ℝ) 1, 0 < B.T s₁ := by
    rcases lt_or_eq_of_le hs_in.2 with hs1 | rfl
    · refine ⟨s_in, ⟨lt_of_le_of_ne hs_in.1 fun h0 ↦ ?_, hs1⟩, hs_pos⟩
      rw [← h0, B.T_zero_eq] at hs_pos; exact lt_irrefl 0 hs_pos
    · have hcont1 : ContinuousAt B.T 1 :=
        (hasDerivAt_re_of_diffOn_ball B.diffOn_Tc (by simpa using B.one_lt_ρ)).continuousAt
      obtain ⟨δ, hδ, hball⟩ :=
        Metric.eventually_nhds_iff.mp (hcont1.eventually (Ioi_mem_nhds hs_pos))
      set s₁ := max (1 / 2 : ℝ) (1 - δ / 2)
      refine ⟨s₁, ⟨by positivity, max_lt (by norm_num) (by linarith)⟩, hball ?_⟩
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr (max_lt (by norm_num) (by linarith)))]
      linarith [le_max_right (1 / 2 : ℝ) (1 - δ / 2)]
  obtain ⟨s₁, hs₁, hTs₁⟩ := hex_Ioo
  let Z : Set ℝ := {s ∈ Icc 0 s₁ | B.T s ≤ 0}
  have h0Z : (0 : ℝ) ∈ Z := ⟨⟨le_rfl, hs₁.1.le⟩, B.T_zero_eq.le⟩
  have hbddZ : BddAbove Z := ⟨s₁, fun _ hs ↦ hs.1.2⟩
  set s₀ : ℝ := sSup Z
  have hs₀_nonneg : 0 ≤ s₀ := le_csSup hbddZ h0Z
  have hs₀_le : s₀ ≤ s₁ := csSup_le ⟨0, h0Z⟩ fun _ hs ↦ hs.1.2
  have hTs₀ : B.T s₀ ≤ 0 := by
    by_contra hpos₀
    push Not at hpos₀
    have hs₀_pos : 0 < s₀ := by
      refine lt_of_le_of_ne hs₀_nonneg fun h0 ↦ ?_
      rw [← h0, B.T_zero_eq] at hpos₀; exact lt_irrefl 0 hpos₀
    have hcont₀ : ContinuousAt B.T s₀ :=
      (hasDerivAt_re_of_diffOn_ball B.diffOn_Tc
        (B.abs_lt_ρ_of_mem_Icc ⟨hs₀_nonneg, hs₀_le.trans hs₁.2.le⟩)).continuousAt
    obtain ⟨δ, hδ, hball⟩ :=
      Metric.eventually_nhds_iff.mp (hcont₀.eventually (Ioi_mem_nhds hpos₀))
    set u := max 0 (s₀ - δ / 2)
    have hub : ∀ s ∈ Z, s ≤ u := fun s hsZ ↦ by
      by_contra hgt
      push Not at hgt
      have hdist : dist s s₀ < δ := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (le_csSup hbddZ hsZ))]
        linarith [(le_max_right 0 (s₀ - δ / 2)).trans_lt hgt]
      exact not_lt_of_ge hsZ.2 (hball hdist)
    exact not_lt_of_ge (csSup_le ⟨0, h0Z⟩ hub) (max_lt hs₀_pos (by linarith))
  have hs₀_lt : s₀ < s₁ := lt_of_le_of_ne hs₀_le fun h ↦ by linarith [h ▸ hTs₀]
  obtain ⟨a, ha_mem, hderiv_a⟩ := exists_deriv_eq_slope B.T hs₀_lt
    (B.continuousOn_T_Icc.mono (Icc_subset_Icc hs₀_nonneg hs₁.2.le))
    (B.differentiableOn_T_Ioo.mono fun _ hu ↦ ⟨hs₀_nonneg.trans_lt hu.1, hu.2.trans hs₁.2⟩)
  have ha_Ioo : a ∈ Ioo (0 : ℝ) 1 := ⟨hs₀_nonneg.trans_lt ha_mem.1, ha_mem.2.trans hs₁.2⟩
  have hTa_pos : 0 < B.T a := by
    by_contra hle; push Not at hle
    exact not_lt_of_ge (le_csSup hbddZ ⟨⟨ha_Ioo.1.le, ha_mem.2.le⟩, hle⟩) ha_mem.1
  have hdTa_pos : 0 < deriv B.T a := hderiv_a ▸ div_pos (by linarith) (sub_pos.mpr hs₀_lt)
  have hξa_lim := hlim_top.comp (tendsto_quad_atTop_of_pos hTa_pos (B.U a) (B.V a))
  have hg1_lim := B.tendsto_deriv_genFun_one_div_sq hp0 hq0 (hlim_quad 1 zero_lt_one)
  have hga_lim : Tendsto (fun n : ℕ ↦ (deriv (B.genFun n) a / B.genFun n a) / (n : ℝ) ^ 2)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hg1_lim.const_mul (1 / a)) (fun n ↦ ?_) (fun n ↦ ?_)
    · have h0 := (B.mul_deriv_genFun_div_le hp0 hq0 (Nat.cast_nonneg n)
        ⟨ha_Ioo.1.le, ha_Ioo.2.le⟩).1
      exact div_nonneg (nonneg_of_mul_nonneg_right h0 ha_Ioo.1) (sq_nonneg _)
    · have h1 := (B.mul_deriv_genFun_div_le hp0 hq0 (Nat.cast_nonneg n)
        ⟨ha_Ioo.1.le, ha_Ioo.2.le⟩).2
      have hle_a : deriv (B.genFun n) a / B.genFun n a ≤
          (1 / a) * (deriv (B.genFun n) 1 / B.genFun n 1) := by
        rw [one_div_mul_eq_div, le_div_iff₀' ha_Ioo.1]; exact h1
      simpa [mul_div_assoc] using div_le_div_of_nonneg_right hle_a (sq_nonneg _)
  have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hinv2 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 0) := by
    simpa [one_div, inv_pow] using hinv.pow 2
  have hlhs_zero : Tendsto
      (fun n : ℕ ↦ (deriv (B.genFun n) a / B.genFun n a) / (n : ℝ) ^ 2 -
        (deriv B.S a / B.S a) * ((1 : ℝ) / (n : ℝ) ^ 2))
      atTop (𝓝 0) := by
    simpa using hga_lim.sub (hinv2.const_mul (deriv B.S a / B.S a))
  have hrhs_pos : Tendsto
      (fun n : ℕ ↦ (deriv B.ξ ((n : ℝ) ^ 2 * B.T a + (n : ℝ) * B.U a + B.V a) /
          B.ξ ((n : ℝ) ^ 2 * B.T a + (n : ℝ) * B.U a + B.V a)) *
        (deriv B.T a + deriv B.U a * ((1 : ℝ) / (n : ℝ)) +
          deriv B.V a * ((1 : ℝ) / (n : ℝ) ^ 2)))
      atTop (𝓝 (deriv B.T a)) := by
    have hfac := ((tendsto_const_nhds (x := deriv B.T a)).add
      (hinv.const_mul (deriv B.U a))).add (hinv2.const_mul (deriv B.V a))
    simpa using hξa_lim.mul hfac
  have hcongr : (fun n : ℕ ↦ (deriv (B.genFun n) a / B.genFun n a) / (n : ℝ) ^ 2 -
        (deriv B.S a / B.S a) * ((1 : ℝ) / (n : ℝ) ^ 2)) =ᶠ[atTop]
      (fun n : ℕ ↦ (deriv B.ξ ((n : ℝ) ^ 2 * B.T a + (n : ℝ) * B.U a + B.V a) /
          B.ξ ((n : ℝ) ^ 2 * B.T a + (n : ℝ) * B.U a + B.V a)) *
        (deriv B.T a + deriv B.U a * ((1 : ℝ) / (n : ℝ)) +
          deriv B.V a * ((1 : ℝ) / (n : ℝ) ^ 2))) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [B.deriv_genFun_div_eq hp0 hq0 (Nat.cast_nonneg n) ⟨ha_Ioo.1.le, ha_Ioo.2.le⟩]
    field_simp [hn0]; ring
  linarith [tendsto_nhds_unique (hrhs_pos.congr' hcongr.symm) hlhs_zero]

/-! ### Step 5: Rescaling Limit and Unconditional Vanishing $r_0 = \mathcal{T}'(0) = 0$ -/

private lemma BoasBuckSetup.coeffR_zero_eq_deriv_T_zero (B : BoasBuckSetup) :
    B.coeffR 0 = deriv B.T 0 ∧ B.coeffR 0 = (deriv B.Tc 0).re := by
  have hd0 := hasDerivAt_re_of_diffOn_ball B.diffOn_Tc (s := 0) (by simpa using B.ρ_pos)
  rw [Complex.ofReal_zero] at hd0
  have h1 : B.coeffR 0 = (deriv B.Tc 0).re := by simp [BoasBuckSetup.coeffR_def]
  exact ⟨h1.trans hd0.deriv.symm, h1⟩

private lemma BoasBuckSetup.deriv_Tc_zero_eq_ofReal_coeffR_zero (B : BoasBuckSetup) :
    deriv B.Tc 0 = (B.coeffR 0 : ℂ) := by
  let g : ℂ → ℂ := fun z ↦ -Complex.I * B.Tc z
  have hg : DifferentiableOn ℂ g (Metric.ball 0 B.ρ) := B.diffOn_Tc.const_mul (-Complex.I)
  have hd_g := hasDerivAt_re_of_diffOn_ball hg (s := 0) (by simpa using B.ρ_pos)
  rw [Complex.ofReal_zero] at hd_g
  have hloc : (fun u : ℝ ↦ (g u).re) =ᶠ[𝓝 (0 : ℝ)] 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) B.ρ_pos] with u hu
    simp [g, B.im_Tc_ofReal u (by simpa [Real.norm_eq_abs] using hu)]
  have hre0 : (deriv g 0).re = 0 := by rw [← hd_g.deriv, hloc.deriv_eq]; simp
  have hdg : deriv g 0 = -Complex.I * deriv B.Tc 0 :=
    deriv_const_mul (-Complex.I)
      (B.diffOn_Tc.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self B.ρ_pos)))
  rw [hdg] at hre0
  apply Complex.ext
  · simp [B.coeffR_zero_eq_deriv_T_zero.2]
  · simpa using hre0

private lemma iteratedDeriv_comp_const_mul_on_ball {g : ℂ → ℂ} {r : ℝ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 r)) (c : ℂ) :
    ∀ (j : ℕ) {z : ℂ}, ‖c * z‖ < r →
      iteratedDeriv j (fun w : ℂ ↦ g (c * w)) z = c ^ j * iteratedDeriv j g (c * z) := by
  have hdiff_iter : ∀ k : ℕ, DifferentiableOn ℂ (iteratedDeriv k g) (Metric.ball 0 r) := by
    intro k; induction k with
    | zero => simpa using hg
    | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv Metric.isOpen_ball
  intro j; induction j with
  | zero => intro _ _; simp
  | succ j ih =>
    intro z hz
    have hopen : IsOpen {w : ℂ | ‖c * w‖ < r} :=
      isOpen_lt (continuous_const.mul continuous_id).norm continuous_const
    have heq : iteratedDeriv j (fun w : ℂ ↦ g (c * w)) =ᶠ[𝓝 z]
        fun w : ℂ ↦ c ^ j * iteratedDeriv j g (c * w) := by
      filter_upwards [hopen.mem_nhds hz] with w hw; exact ih hw
    have hd_g : HasDerivAt (iteratedDeriv j g) (deriv (iteratedDeriv j g) (c * z)) (c * z) :=
      ((hdiff_iter j).differentiableAt (Metric.isOpen_ball.mem_nhds (by simpa using hz))).hasDerivAt
    have hd_mul : HasDerivAt (fun w : ℂ ↦ c * w) c z := by simpa using (hasDerivAt_id z).const_mul c
    have hd_rhs : HasDerivAt (fun w : ℂ ↦ c ^ j * iteratedDeriv j g (c * w))
        (c ^ (j + 1) * iteratedDeriv (j + 1) g (c * z)) z := by
      refine ((hd_g.comp z hd_mul).const_mul (c ^ j)).congr_deriv ?_
      rw [← iteratedDeriv_succ]; ring
    rw [iteratedDeriv_succ, heq.deriv_eq, hd_rhs.deriv]

private lemma tendstoLocallyUniformlyOn_iteratedDeriv {F : ℝ → ℂ → ℂ} {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hF : ∀ᶠ y : ℝ in atTop, DifferentiableOn ℂ (F y) U)
    (hf : TendstoLocallyUniformlyOn F f atTop U) (j : ℕ) :
    TendstoLocallyUniformlyOn (fun y z ↦ iteratedDeriv j (F y) z) (iteratedDeriv j f) atTop U := by
  induction j with
  | zero => simpa using hf
  | succ j ih =>
    have hFj : ∀ᶠ y : ℝ in atTop, DifferentiableOn ℂ (iteratedDeriv j (F y)) U := by
      filter_upwards [hF] with y hy
      clear hf ih
      induction j with
      | zero => simpa using hy
      | succ k ihk => rw [iteratedDeriv_succ]; exact ihk.deriv hU
    simpa [Function.comp_def, ← iteratedDeriv_succ] using ih.deriv hFj hU

private lemma tendstoUniformlyOn_comp_zero {g : ℂ → ℂ} (hg : ContinuousAt g 0)
    {W : ℝ → ℂ → ℂ} {S : Set ℂ} (hW : TendstoUniformlyOn W 0 atTop S) :
    TendstoUniformlyOn (fun y z ↦ g (W y z)) (fun _ ↦ g 0) atTop S := by
  rw [Metric.tendstoUniformlyOn_iff] at hW ⊢
  intro ε hε
  obtain ⟨δ, hδ, hgδ⟩ := Metric.continuousAt_iff.mp hg ε hε
  filter_upwards [hW δ hδ] with y hy z hz
  simpa [dist_comm] using hgδ (by simpa [dist_comm] using hy z hz)

/-- Rescaling limit for the top-degree coefficient $[y^{2j}]\,\Theta_j(y)$ when $\xi$ is entire:
$$\lim_{y \to +\infty} \frac{\Theta_j(y)}{y^{2j}} = q_0\, p_j\, r_0^j.$$ -/
theorem BoasBuckSetup.tendsto_boasBuckPoly_div_pow_two_mul (B : BoasBuckSetup)
    (hξ_entire : Differentiable ℂ B.ξc) (j : ℕ) :
    Tendsto (fun y : ℝ ↦ B.boasBuckPoly j y / y ^ (2 * j))
      atTop (𝓝 (B.coeffQ 0 * B.coeffP j * (B.coeffR 0) ^ j)) := by
  let F : ℝ → ℂ → ℂ := fun y z ↦ B.genFunC y (z / (y : ℂ) ^ 2)
  let f : ℂ → ℂ := fun z ↦ B.Sc 0 * B.ξc (deriv B.Tc 0 * z)
  let B₂ : Set ℂ := Metric.closedBall 0 2
  let U : Set ℂ := Metric.ball 0 2
  have hnhds0 : Metric.ball (0 : ℂ) B.ρ ∈ 𝓝 (0 : ℂ) :=
    Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self B.ρ_pos)
  have hF_diff : ∀ᶠ y : ℝ in atTop, DifferentiableOn ℂ (F y) U := by
    filter_upwards [eventually_ge_atTop (2 / B.ρ + 1)] with y hy
    have hy1 : 1 ≤ y := by linarith [div_nonneg zero_le_two B.ρ_pos.le]
    have hy_pos : 0 < y := zero_lt_one.trans_le hy1
    have hy2_gt : 2 / B.ρ < y ^ 2 := by nlinarith
    have hdiv_lt : 2 / y ^ 2 < B.ρ :=
      (div_lt_iff₀ (sq_pos_of_pos hy_pos)).mpr (by linarith [(div_lt_iff₀ B.ρ_pos).mp hy2_gt])
    have hmaps : MapsTo (fun z : ℂ ↦ z / (y : ℂ) ^ 2) U (Metric.ball 0 B.ρ) := fun z hz ↦ by
      rw [Metric.mem_ball, dist_zero_right] at hz ⊢
      rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy_pos]
      exact (div_lt_div_of_pos_right hz (sq_pos_of_pos hy_pos)).trans hdiv_lt
    have hw : DifferentiableOn ℂ (fun z : ℂ ↦ z / (y : ℂ) ^ 2) U :=
      (differentiable_id.div_const ((y : ℂ) ^ 2)).differentiableOn
    have hQ : DifferentiableOn ℂ
        (fun z : ℂ ↦ (y : ℂ) ^ 2 * B.Tc (z / (y : ℂ) ^ 2) +
          (y : ℂ) * B.Uc (z / (y : ℂ) ^ 2) + B.Vc (z / (y : ℂ) ^ 2)) U :=
      (((B.diffOn_Tc.comp hw hmaps).const_mul _).add
        ((B.diffOn_Uc.comp hw hmaps).const_mul _)).add (B.diffOn_Vc.comp hw hmaps)
    exact (B.diffOn_Sc.comp hw hmaps).mul (hξ_entire.differentiableOn.comp hQ (mapsTo_univ _ _))
  have hw_unif : TendstoUniformlyOn (fun (y : ℝ) (z : ℂ) ↦ z / (y : ℂ) ^ 2) 0 atTop B₂ := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [eventually_gt_atTop (max 1 (2 / ε))] with y hy z hz
    have hy1 : 1 < y := (le_max_left _ _).trans_lt hy
    have hy0 : 0 < y := zero_lt_one.trans hy1
    have hyε : 2 / ε < y ^ 2 := by nlinarith [(le_max_right 1 (2 / ε)).trans_lt hy]
    have hz2 : ‖z‖ ≤ 2 := by simpa [B₂] using hz
    rw [Pi.zero_apply, dist_zero_left, norm_div, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hy0]
    exact (div_le_div_of_nonneg_right hz2 (sq_pos_of_pos hy0).le).trans_lt
      ((div_lt_iff₀ (sq_pos_of_pos hy0)).mpr (by linarith [(div_lt_iff₀ hε).mp hyε]))
  have hSc_unif :=
    tendstoUniformlyOn_comp_zero (B.diffOn_Sc.differentiableAt hnhds0).continuousAt hw_unif
  have hdT_unif := tendstoUniformlyOn_comp_zero
    (continuousAt_dslope_same.mpr (B.diffOn_Tc.differentiableAt hnhds0)) hw_unif
  have hdU_unif := tendstoUniformlyOn_comp_zero
    (continuousAt_dslope_same.mpr (B.diffOn_Uc.differentiableAt hnhds0)) hw_unif
  have hVc_unif := tendstoUniformlyOn_comp_zero
    (B.diffOn_Vc.differentiableAt hnhds0).continuousAt hw_unif
  rw [dslope_same] at hdT_unif hdU_unif
  rw [B.deriv_Uc_zero] at hdU_unif
  rw [B.Vc_zero] at hVc_unif
  have hQ_unif : TendstoUniformlyOn
      (fun (y : ℝ) (z : ℂ) ↦ (y : ℂ) ^ 2 * B.Tc (z / (y : ℂ) ^ 2) +
        (y : ℂ) * B.Uc (z / (y : ℂ) ^ 2) + B.Vc (z / (y : ℂ) ^ 2))
      (fun z : ℂ ↦ deriv B.Tc 0 * z) atTop B₂ := by
    rw [Metric.tendstoUniformlyOn_iff] at hdT_unif hdU_unif hVc_unif ⊢
    intro ε hε
    filter_upwards [eventually_ge_atTop (1 : ℝ), hdT_unif (ε / 6) (by positivity),
        hdU_unif (ε / 6) (by positivity), hVc_unif (ε / 3) (by positivity)]
      with y hy1 hT_ε hU_ε hV_ε z hz
    have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    have hy20 : (y : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hy0
    have hz2 : ‖z‖ ≤ 2 := by simpa [B₂] using hz
    have hy_norm : 1 ≤ ‖(y : ℂ)‖ := by
      simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < y)] using hy1
    have hT_id : (y : ℂ) ^ 2 * B.Tc (z / (y : ℂ) ^ 2) =
        z * dslope B.Tc 0 (z / (y : ℂ) ^ 2) := by
      have hds := sub_smul_dslope B.Tc 0 (z / (y : ℂ) ^ 2)
      simp only [sub_zero, B.Tc_zero, smul_eq_mul] at hds
      rw [← hds]; field_simp [hy20]
    have hU_id : (y : ℂ) * B.Uc (z / (y : ℂ) ^ 2) =
        (z / (y : ℂ)) * dslope B.Uc 0 (z / (y : ℂ) ^ 2) := by
      have hds := sub_smul_dslope B.Uc 0 (z / (y : ℂ) ^ 2)
      simp only [sub_zero, B.Uc_zero, smul_eq_mul] at hds
      rw [← hds]; field_simp [hy0, hy20]
    rw [dist_eq_norm, hT_id, hU_id]
    have h1 : ‖z * dslope B.Tc 0 (z / (y : ℂ) ^ 2) - deriv B.Tc 0 * z‖ < ε / 3 := by
      have hlt : ‖dslope B.Tc 0 (z / (y : ℂ) ^ 2) - deriv B.Tc 0‖ < ε / 6 := by
        simpa [dist_eq_norm, norm_sub_rev] using hT_ε z hz
      calc ‖z * dslope B.Tc 0 (z / (y : ℂ) ^ 2) - deriv B.Tc 0 * z‖
          = ‖z‖ * ‖dslope B.Tc 0 (z / (y : ℂ) ^ 2) - deriv B.Tc 0‖ := by
              rw [← norm_mul]; congr 1; ring
        _ ≤ 2 * ‖dslope B.Tc 0 (z / (y : ℂ) ^ 2) - deriv B.Tc 0‖ :=
              mul_le_mul_of_nonneg_right hz2 (norm_nonneg _)
        _ < 2 * (ε / 6) := mul_lt_mul_of_pos_left hlt zero_lt_two
        _ = ε / 3 := by ring
    have h2 : ‖(z / (y : ℂ)) * dslope B.Uc 0 (z / (y : ℂ) ^ 2)‖ < ε / 3 := by
      have hlt : ‖dslope B.Uc 0 (z / (y : ℂ) ^ 2)‖ < ε / 6 := by
        simpa [dist_eq_norm] using hU_ε z hz
      have hzy : ‖z / (y : ℂ)‖ ≤ 2 := by
        rw [norm_div]; exact (div_le_self (norm_nonneg z) hy_norm).trans hz2
      calc ‖(z / (y : ℂ)) * dslope B.Uc 0 (z / (y : ℂ) ^ 2)‖
          = ‖z / (y : ℂ)‖ * ‖dslope B.Uc 0 (z / (y : ℂ) ^ 2)‖ := norm_mul _ _
        _ ≤ 2 * ‖dslope B.Uc 0 (z / (y : ℂ) ^ 2)‖ :=
              mul_le_mul_of_nonneg_right hzy (norm_nonneg _)
        _ < 2 * (ε / 6) := mul_lt_mul_of_pos_left hlt zero_lt_two
        _ = ε / 3 := by ring
    have h3 : ‖B.Vc (z / (y : ℂ) ^ 2)‖ < ε / 3 := by simpa [dist_eq_norm] using hV_ε z hz
    have hsplit : deriv B.Tc 0 * z -
        (z * dslope B.Tc 0 (z / (y : ℂ) ^ 2) +
          (z / (y : ℂ)) * dslope B.Uc 0 (z / (y : ℂ) ^ 2) + B.Vc (z / (y : ℂ) ^ 2)) =
        -(z * dslope B.Tc 0 (z / (y : ℂ) ^ 2) - deriv B.Tc 0 * z) -
          (z / (y : ℂ)) * dslope B.Uc 0 (z / (y : ℂ) ^ 2) - B.Vc (z / (y : ℂ) ^ 2) := by ring
    rw [hsplit]
    linarith [norm_sub_le (-(z * dslope B.Tc 0 (z / (y : ℂ) ^ 2) - deriv B.Tc 0 * z) -
        (z / (y : ℂ)) * dslope B.Uc 0 (z / (y : ℂ) ^ 2)) (B.Vc (z / (y : ℂ) ^ 2)),
      norm_sub_le (-(z * dslope B.Tc 0 (z / (y : ℂ) ^ 2) - deriv B.Tc 0 * z))
        ((z / (y : ℂ)) * dslope B.Uc 0 (z / (y : ℂ) ^ 2)),
      norm_neg (z * dslope B.Tc 0 (z / (y : ℂ) ^ 2) - deriv B.Tc 0 * z)]
  set R_ξ : ℝ := 2 * ‖deriv B.Tc 0‖ + 1
  have hξ_uc : UniformContinuousOn B.ξc (Metric.closedBall 0 R_ξ) :=
    (isCompact_closedBall (0 : ℂ) R_ξ).uniformContinuousOn_of_continuous
      hξ_entire.continuous.continuousOn
  have hξQ_unif : TendstoUniformlyOn
      (fun (y : ℝ) (z : ℂ) ↦ B.ξc ((y : ℂ) ^ 2 * B.Tc (z / (y : ℂ) ^ 2) +
        (y : ℂ) * B.Uc (z / (y : ℂ) ^ 2) + B.Vc (z / (y : ℂ) ^ 2)))
      (fun z : ℂ ↦ B.ξc (deriv B.Tc 0 * z)) atTop B₂ := by
    rw [Metric.uniformContinuousOn_iff] at hξ_uc
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨δ, hδ, hξδ⟩ := hξ_uc ε hε
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hQ_unif) (min δ 1) (lt_min hδ zero_lt_one)]
      with y hy z hz
    have hz2 : ‖z‖ ≤ 2 := by simpa [B₂] using hz
    have h2 : ‖deriv B.Tc 0 * z‖ ≤ 2 * ‖deriv B.Tc 0‖ := by
      rw [norm_mul]; linarith [mul_le_mul_of_nonneg_left hz2 (norm_nonneg (deriv B.Tc 0))]
    have hlim_mem : deriv B.Tc 0 * z ∈ Metric.closedBall (0 : ℂ) R_ξ := by
      rw [Metric.mem_closedBall, dist_zero_right]; linarith
    have hQ_mem : ((y : ℂ) ^ 2 * B.Tc (z / (y : ℂ) ^ 2) +
        (y : ℂ) * B.Uc (z / (y : ℂ) ^ 2) + B.Vc (z / (y : ℂ) ^ 2)) ∈
        Metric.closedBall (0 : ℂ) R_ξ := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have h1 : ‖deriv B.Tc 0 * z - ((y : ℂ) ^ 2 * B.Tc (z / (y : ℂ) ^ 2) +
          (y : ℂ) * B.Uc (z / (y : ℂ) ^ 2) + B.Vc (z / (y : ℂ) ^ 2))‖ < 1 := by
        simpa [dist_eq_norm] using (hy z hz).trans_le (min_le_right _ _)
      have htri := norm_le_norm_add_norm_sub'
        ((y : ℂ) ^ 2 * B.Tc (z / (y : ℂ) ^ 2) +
          (y : ℂ) * B.Uc (z / (y : ℂ) ^ 2) + B.Vc (z / (y : ℂ) ^ 2))
        (deriv B.Tc 0 * z)
      rw [norm_sub_rev] at htri; linarith
    exact hξδ _ hlim_mem _ hQ_mem ((hy z hz).trans_le (min_le_left _ _))
  obtain ⟨M_ξ, hM_ξ⟩ := (isCompact_closedBall (0 : ℂ) 2).exists_bound_of_continuousOn
    (hξ_entire.continuous.comp (continuous_const.mul continuous_id)).continuousOn
  have hF_unif : TendstoUniformlyOn F f atTop U := by
    refine (Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_).mono Metric.ball_subset_closedBall
    set C₁ := ‖B.Sc 0‖ + 1
    set C₂ := max M_ξ 1
    have hC₁_pos : 0 < C₁ := by positivity
    have hC₂_pos : 0 < C₂ := by positivity
    filter_upwards [
        (Metric.tendstoUniformlyOn_iff.mp hSc_unif) (min 1 (ε / (2 * C₂))) (by positivity),
        (Metric.tendstoUniformlyOn_iff.mp hξQ_unif) (ε / (2 * C₁)) (by positivity)]
      with y hS_ε hξ_ε z hz
    have hS_lt1 : ‖B.Sc (z / (y : ℂ) ^ 2) - B.Sc 0‖ < 1 := by
      simpa [dist_eq_norm, norm_sub_rev] using (hS_ε z hz).trans_le (min_le_left _ _)
    have hS_bnd : ‖B.Sc (z / (y : ℂ) ^ 2)‖ ≤ C₁ := by
      linarith [norm_le_norm_add_norm_sub' (B.Sc (z / (y : ℂ) ^ 2)) (B.Sc 0)]
    have hS_lt : ‖B.Sc (z / (y : ℂ) ^ 2) - B.Sc 0‖ < ε / (2 * C₂) := by
      simpa [dist_eq_norm, norm_sub_rev] using (hS_ε z hz).trans_le (min_le_right _ _)
    have hξ_lt : ‖B.ξc ((y : ℂ) ^ 2 * B.Tc (z / (y : ℂ) ^ 2) +
        (y : ℂ) * B.Uc (z / (y : ℂ) ^ 2) + B.Vc (z / (y : ℂ) ^ 2)) -
        B.ξc (deriv B.Tc 0 * z)‖ < ε / (2 * C₁) := by
      simpa [dist_eq_norm, norm_sub_rev] using hξ_ε z hz
    have hξ_bnd : ‖B.ξc (deriv B.Tc 0 * z)‖ ≤ C₂ := (hM_ξ z hz).trans (le_max_left _ _)
    rw [dist_eq_norm]
    have hsplit : f z - F y z =
        -(B.Sc (z / (y : ℂ) ^ 2) - B.Sc 0) * B.ξc (deriv B.Tc 0 * z) -
          B.Sc (z / (y : ℂ) ^ 2) *
            (B.ξc ((y : ℂ) ^ 2 * B.Tc (z / (y : ℂ) ^ 2) +
              (y : ℂ) * B.Uc (z / (y : ℂ) ^ 2) + B.Vc (z / (y : ℂ) ^ 2)) -
              B.ξc (deriv B.Tc 0 * z)) := by
      simp only [F, f, BoasBuckSetup.genFunC_apply]; ring
    rw [hsplit]
    have hp1 : ‖-(B.Sc (z / (y : ℂ) ^ 2) - B.Sc 0) * B.ξc (deriv B.Tc 0 * z)‖ < ε / 2 := by
      rw [norm_mul, norm_neg]
      calc ‖B.Sc (z / (y : ℂ) ^ 2) - B.Sc 0‖ * ‖B.ξc (deriv B.Tc 0 * z)‖
          ≤ ‖B.Sc (z / (y : ℂ) ^ 2) - B.Sc 0‖ * C₂ :=
            mul_le_mul_of_nonneg_left hξ_bnd (norm_nonneg _)
        _ < (ε / (2 * C₂)) * C₂ := mul_lt_mul_of_pos_right hS_lt hC₂_pos
        _ = ε / 2 := by field_simp [hC₂_pos.ne']
    have hp2 : ‖B.Sc (z / (y : ℂ) ^ 2) *
        (B.ξc ((y : ℂ) ^ 2 * B.Tc (z / (y : ℂ) ^ 2) +
          (y : ℂ) * B.Uc (z / (y : ℂ) ^ 2) + B.Vc (z / (y : ℂ) ^ 2)) -
          B.ξc (deriv B.Tc 0 * z))‖ < ε / 2 := by
      rw [norm_mul]
      calc ‖B.Sc (z / (y : ℂ) ^ 2)‖ * ‖_‖
          ≤ C₁ * ‖_‖ := mul_le_mul_of_nonneg_right hS_bnd (norm_nonneg _)
        _ < C₁ * (ε / (2 * C₁)) := mul_lt_mul_of_pos_left hξ_lt hC₁_pos
        _ = ε / 2 := by field_simp [hC₁_pos.ne']
    linarith [norm_sub_le (-(B.Sc (z / (y : ℂ) ^ 2) - B.Sc 0) * B.ξc (deriv B.Tc 0 * z))
      (B.Sc (z / (y : ℂ) ^ 2) *
        (B.ξc ((y : ℂ) ^ 2 * B.Tc (z / (y : ℂ) ^ 2) +
          (y : ℂ) * B.Uc (z / (y : ℂ) ^ 2) + B.Vc (z / (y : ℂ) ^ 2)) -
          B.ξc (deriv B.Tc 0 * z)))]
  have hiter_lim : Tendsto (fun y : ℝ ↦ iteratedDeriv j (F y) 0) atTop (𝓝 (iteratedDeriv j f 0)) :=
    (tendstoLocallyUniformlyOn_iteratedDeriv Metric.isOpen_ball hF_diff
      hF_unif.tendstoLocallyUniformlyOn j).tendsto_at (Metric.mem_ball_self zero_lt_two)
  have hre_lim : Tendsto (fun y : ℝ ↦ (iteratedDeriv j (F y) 0 / (j ! : ℂ)).re)
      atTop (𝓝 (iteratedDeriv j f 0 / (j ! : ℂ)).re) :=
    Complex.continuous_re.continuousAt.tendsto.comp (hiter_lim.div_const (j ! : ℂ))
  have hf_val : (iteratedDeriv j f 0 / (j ! : ℂ)).re =
      B.coeffQ 0 * B.coeffP j * (B.coeffR 0) ^ j := by
    have hf_iter : iteratedDeriv j f 0 =
        B.Sc 0 * ((deriv B.Tc 0) ^ j * iteratedDeriv j B.ξc 0) := by
      change iteratedDeriv j (fun z : ℂ ↦ B.Sc 0 * B.ξc (deriv B.Tc 0 * z)) 0 = _
      rw [iteratedDeriv_const_mul_field, congrFun (iteratedDeriv_comp_const_mul
        (hξ_entire.contDiff (n := j)) (deriv B.Tc 0)) 0, mul_zero]
    have hSc0 : B.Sc 0 = (B.coeffQ 0 : ℂ) := by
      rw [B.coeffQ_zero_eq, ← Complex.ofReal_zero, B.ofReal_S (by simpa using B.ρ_pos)]
    rw [hf_iter, hSc0, B.deriv_Tc_zero_eq_ofReal_coeffR_zero]
    have hre_eq : ((B.coeffQ 0 : ℂ) * ((B.coeffR 0 : ℂ) ^ j * iteratedDeriv j B.ξc 0) /
        (j ! : ℂ)).re =
        ((B.coeffQ 0 * (B.coeffR 0) ^ j : ℝ) * (iteratedDeriv j B.ξc 0 / (j ! : ℂ))).re := by
      congr 1; push_cast; ring
    rw [hre_eq, Complex.re_ofReal_mul, ← BoasBuckSetup.coeffP_def]; ring
  rw [hf_val] at hre_lim
  refine hre_lim.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy1
  have hy_pos : 0 < y := zero_lt_one.trans_le hy1
  obtain ⟨r, hr1, hdiff_y⟩ := B.exists_diffOn_genFunC y hy_pos.le
  change DifferentiableOn ℂ (B.genFunC y) (Metric.ball 0 r) at hdiff_y
  have hFy_eq : F y = fun w : ℂ ↦ B.genFunC y ((((y : ℂ) ^ 2)⁻¹) * w) := by
    ext w; simp [F, div_eq_inv_mul]
  have hFy_iter := iteratedDeriv_comp_const_mul_on_ball hdiff_y (((y : ℂ) ^ 2)⁻¹) j
    (z := 0) (by simp [zero_lt_one.trans hr1])
  rw [hFy_eq, hFy_iter, mul_zero, inv_pow, ← pow_mul, ← Complex.ofReal_pow]
  have hcast_div : (((y ^ (2 * j) : ℝ) : ℂ)⁻¹ * iteratedDeriv j (B.genFunC y) 0 / (j ! : ℂ)).re =
      ((1 / y ^ (2 * j) : ℝ) * (iteratedDeriv j (B.genFunC y) 0 / (j ! : ℂ))).re := by
    congr 1; push_cast; ring
  rw [hcast_div, Complex.re_ofReal_mul, ← BoasBuckSetup.boasBuckPoly_def, one_div_mul_eq_div]

private lemma BoasBuckSetup.hasSum_coeffP_of_entire (B : BoasBuckSetup)
    (hξ_entire : Differentiable ℂ B.ξc) (t : ℝ) :
    HasSum (fun j : ℕ ↦ B.coeffP j * t ^ j) (B.ξ t) := by
  have hre := Complex.reCLM.hasSum (Complex.hasSum_taylorSeries_of_entire hξ_entire 0 (t : ℂ))
  simp only [Complex.reCLM_apply] at hre
  rw [← BoasBuckSetup.ξ_def] at hre
  refine hre.congr_fun fun j ↦ ?_
  simp only [sub_zero, smul_eq_mul]
  have hcomm : (j ! : ℂ)⁻¹ * ((t : ℂ) ^ j * iteratedDeriv j B.ξc 0) =
      (iteratedDeriv j B.ξc 0 / (j ! : ℂ)) * ((t ^ j : ℝ) : ℂ) := by push_cast; ring
  rw [hcomm, Complex.re_mul_ofReal, ← BoasBuckSetup.coeffP_def]

private lemma BoasBuckSetup.tendsto_deriv_ξ_neg_div_atTop_zero (B : BoasBuckSetup)
    (hp0 : B.coeffP 0 ≠ 0) (hq0 : B.coeffQ 0 ≠ 0)
    (hlim_quad : ∀ x : ℝ, 0 < x →
      Tendsto (fun n : ℕ ↦ deriv B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)) atTop (𝓝 1))
    (hr0_neg : B.coeffR 0 < 0) :
    Tendsto (fun t : ℝ ↦ deriv B.ξ (-t) / B.ξ (-t)) atTop (𝓝 0) := by
  have hdT0 : deriv B.T 0 = B.coeffR 0 := B.coeffR_zero_eq_deriv_T_zero.1.symm
  have hdT_cont0 : ContinuousAt (deriv B.T) 0 := by
    have heq : deriv B.T =ᶠ[𝓝 (0 : ℝ)] fun u : ℝ ↦ (deriv B.Tc u).re := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) B.ρ_pos] with u hu
      exact (hasDerivAt_re_of_diffOn_ball B.diffOn_Tc
        (by simpa [Real.norm_eq_abs] using hu)).deriv
    exact ContinuousAt.congr
      ((continuousOn_re_of_diffOn_ball (B.diffOn_Tc.deriv Metric.isOpen_ball)).continuousAt
        (Metric.ball_mem_nhds 0 B.ρ_pos)) heq.symm
  have hlt_half : deriv B.T 0 < B.coeffR 0 / 2 := by linarith
  obtain ⟨η, hη, hη_ball⟩ :=
    Metric.eventually_nhds_iff.mp (hdT_cont0.eventually (Iio_mem_nhds hlt_half))
  set δ := min (1 / 2 : ℝ) (η / 2)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_lt1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hdT_le : ∀ s ∈ Icc (0 : ℝ) δ, deriv B.T s ≤ B.coeffR 0 / 2 := fun s hs ↦ by
    have hdist : dist s 0 < η := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      exact hs.2.trans_lt ((min_le_right _ _).trans_lt (by linarith))
    exact le_of_lt (hη_ball hdist)
  have hT_mvt := (convex_Icc (0 : ℝ) δ).image_sub_le_mul_sub_of_deriv_le
    (B.continuousOn_T_Icc.mono (Icc_subset_Icc le_rfl hδ_lt1.le))
    (by rw [interior_Icc]; exact B.differentiableOn_T_Ioo.mono (Ioo_subset_Ioo le_rfl hδ_lt1.le))
    (fun s hs ↦ hdT_le s (interior_subset hs))
  have hT_half_neg : B.T (δ / 2) < 0 := by
    have h1 := hT_mvt 0 ⟨le_rfl, hδ_pos.le⟩ (δ / 2) ⟨by positivity, by linarith⟩ (by positivity)
    rw [B.T_zero_eq, sub_zero, sub_zero] at h1
    linarith [mul_neg_of_neg_of_pos (by linarith : B.coeffR 0 / 2 < 0) (half_pos hδ_pos)]
  have hT_δ_lt : B.T δ < B.T (δ / 2) := by
    have h1 := hT_mvt (δ / 2) ⟨by positivity, by linarith⟩ δ ⟨hδ_pos.le, le_rfl⟩ (by linarith)
    linarith [mul_neg_of_neg_of_pos (by linarith : B.coeffR 0 / 2 < 0)
      (by linarith : 0 < δ - δ / 2)]
  set α := -B.T (δ / 2)
  set β := -B.T δ
  have hα_pos : 0 < α := neg_pos.mpr hT_half_neg
  have hα_lt_β : α < β := neg_lt_neg hT_δ_lt
  let K_δ : Set ℝ := Icc (δ / 2) δ
  have hK_sub : K_δ ⊆ Icc (0 : ℝ) 1 := fun _ hs ↦
    ⟨(by positivity : 0 ≤ δ / 2).trans hs.1, hs.2.trans hδ_lt1.le⟩
  have hK_sub_ρ : K_δ ⊆ Metric.ball (0 : ℝ) B.ρ := fun _ hs ↦ by
    rw [Metric.mem_ball, dist_zero_right]; exact B.abs_lt_ρ_of_mem_Icc (hK_sub hs)
  have hcont_dS : ContinuousOn (fun s : ℝ ↦ deriv B.S s / B.S s) K_δ := by
    have hdS_eq : EqOn (deriv B.S) (fun s : ℝ ↦ (deriv B.Sc s).re) (Metric.ball 0 B.ρ) :=
      fun s hs ↦ (hasDerivAt_re_of_diffOn_ball B.diffOn_Sc
        (by simpa [Real.norm_eq_abs] using hs)).deriv
    exact (((continuousOn_re_of_diffOn_ball (B.diffOn_Sc.deriv Metric.isOpen_ball)).congr
      hdS_eq).mono hK_sub_ρ).div
      ((continuousOn_re_of_diffOn_ball B.diffOn_Sc).mono hK_sub_ρ)
      fun s hs ↦ (B.S_pos_on_Icc hp0 hq0 (hK_sub hs)).ne'
  have hcont_dUV : ContinuousOn (fun s : ℝ ↦ |deriv B.U s| + |deriv B.V s|) K_δ := by
    have hdU_eq : EqOn (deriv B.U) (fun s : ℝ ↦ (deriv B.Uc s).re) (Metric.ball 0 B.ρ) :=
      fun s hs ↦ (hasDerivAt_re_of_diffOn_ball B.diffOn_Uc
        (by simpa [Real.norm_eq_abs] using hs)).deriv
    have hdV_eq : EqOn (deriv B.V) (fun s : ℝ ↦ (deriv B.Vc s).re) (Metric.ball 0 B.ρ) :=
      fun s hs ↦ (hasDerivAt_re_of_diffOn_ball B.diffOn_Vc
        (by simpa [Real.norm_eq_abs] using hs)).deriv
    exact (((continuousOn_re_of_diffOn_ball (B.diffOn_Uc.deriv Metric.isOpen_ball)).congr
      hdU_eq).mono hK_sub_ρ).norm.add
      (((continuousOn_re_of_diffOn_ball (B.diffOn_Vc.deriv Metric.isOpen_ball)).congr
        hdV_eq).mono hK_sub_ρ).norm
  obtain ⟨M_S, hM_S⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_dS
  obtain ⟨M_UV, hM_UV⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_dUV
  let Q : ℕ → ℝ → ℝ := fun n s ↦ (n : ℝ) ^ 2 * B.T s + (n : ℝ) * B.U s + B.V s
  have hξ_unif : ∀ ε > 0, ∃ N₁ : ℕ, ∀ n ≥ N₁, ∀ s ∈ K_δ,
      |deriv B.ξ (Q n s) / B.ξ (Q n s)| < ε := by
    intro ε hε
    set c := -B.coeffR 0 / 2
    have hc_pos : 0 < c := by dsimp [c]; linarith
    have hg1_lim := B.tendsto_deriv_genFun_one_div_sq hp0 hq0 (hlim_quad 1 zero_lt_one)
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hinv2 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 0) := by
      simpa [one_div, inv_pow] using hinv.pow 2
    have hnum_lim : Tendsto
        (fun n : ℕ ↦ (2 / c) * ((2 / δ) * ((deriv (B.genFun n) 1 / B.genFun n 1) / (n : ℝ) ^ 2) +
          |M_S| * ((1 : ℝ) / (n : ℝ) ^ 2)))
        atTop (𝓝 0) := by
      simpa using ((hg1_lim.const_mul (2 / δ)).add (hinv2.const_mul |M_S|)).const_mul (2 / c)
    have hdUV_lim : Tendsto (fun n : ℕ ↦ |M_UV| * ((1 : ℝ) / (n : ℝ))) atTop (𝓝 0) := by
      simpa using hinv.const_mul |M_UV|
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ((eventually_ge_atTop 1).and
      ((hnum_lim.eventually (gt_mem_nhds hε)).and
        (hdUV_lim.eventually (gt_mem_nhds (half_pos hc_pos)))))
    refine ⟨N₁, fun n hn s hs ↦ ?_⟩
    obtain ⟨hn1, hnum_ε, hdUV_c⟩ := hN₁ n hn
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hn_pos : 0 < (n : ℝ) := zero_lt_one.trans_le hn_ge1
    have hn2_pos : 0 < (n : ℝ) ^ 2 := sq_pos_of_pos hn_pos
    have hdUV_s : |deriv B.U s| + |deriv B.V s| ≤ |M_UV| := by
      have h := hM_UV s hs
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h
      exact h.trans (le_abs_self M_UV)
    have htail_le : |deriv B.U s / (n : ℝ) + deriv B.V s / (n : ℝ) ^ 2| < c / 2 := by
      have h1 : |deriv B.U s / (n : ℝ) + deriv B.V s / (n : ℝ) ^ 2| ≤
          (|deriv B.U s| + |deriv B.V s|) * ((1 : ℝ) / (n : ℝ)) := by
        calc |deriv B.U s / (n : ℝ) + deriv B.V s / (n : ℝ) ^ 2|
            ≤ |deriv B.U s / (n : ℝ)| + |deriv B.V s / (n : ℝ) ^ 2| := abs_add_le _ _
          _ = |deriv B.U s| / (n : ℝ) + |deriv B.V s| / (n : ℝ) ^ 2 := by
                rw [abs_div, abs_div, abs_of_pos hn_pos, abs_of_pos hn2_pos]
          _ ≤ |deriv B.U s| / (n : ℝ) + |deriv B.V s| / (n : ℝ) :=
                add_le_add le_rfl (div_le_div_of_nonneg_left (abs_nonneg _) hn_pos (by nlinarith))
          _ = (|deriv B.U s| + |deriv B.V s|) * ((1 : ℝ) / (n : ℝ)) := by ring
      exact (h1.trans (mul_le_mul_of_nonneg_right hdUV_s (by positivity))).trans_lt hdUV_c
    have hdT_s : deriv B.T s ≤ -c := by
      have := hdT_le s ⟨(by positivity : 0 ≤ δ / 2).trans hs.1, hs.2⟩
      dsimp [c]; linarith
    have hden_ge : c / 2 ≤ |deriv B.T s + deriv B.U s / (n : ℝ) + deriv B.V s / (n : ℝ) ^ 2| := by
      rw [add_assoc, abs_of_nonpos (by linarith [(abs_lt.mp htail_le).2])]
      linarith [(abs_lt.mp htail_le).2]
    have hlog_id : (deriv B.ξ (Q n s) / B.ξ (Q n s)) *
        (deriv B.T s + deriv B.U s / (n : ℝ) + deriv B.V s / (n : ℝ) ^ 2) =
        (deriv (B.genFun n) s / B.genFun n s) / (n : ℝ) ^ 2 -
          (deriv B.S s / B.S s) * ((1 : ℝ) / (n : ℝ) ^ 2) := by
      dsimp [Q]
      rw [B.deriv_genFun_div_eq hp0 hq0 (Nat.cast_nonneg n) (hK_sub hs)]
      field_simp [hn_pos.ne']; ring
    have hgs_bnd : |(deriv (B.genFun n) s / B.genFun n s) / (n : ℝ) ^ 2| ≤
        (2 / δ) * ((deriv (B.genFun n) 1 / B.genFun n 1) / (n : ℝ) ^ 2) := by
      have htilt := B.mul_deriv_genFun_div_le hp0 hq0 (Nat.cast_nonneg n) (hK_sub hs)
      have hs_pos : 0 < s := (half_pos hδ_pos).trans_le hs.1
      rw [abs_of_nonneg (div_nonneg (nonneg_of_mul_nonneg_right htilt.1 hs_pos) hn2_pos.le)]
      have h1 : deriv (B.genFun n) s / B.genFun n s ≤
          (2 / δ) * (deriv (B.genFun n) 1 / B.genFun n 1) := by
        have h1s : 1 / s ≤ 2 / δ := by
          calc 1 / s ≤ 1 / (δ / 2) := one_div_le_one_div_of_le (half_pos hδ_pos) hs.1
            _ = 2 / δ := by ring
        calc deriv (B.genFun n) s / B.genFun n s
            ≤ (1 / s) * (deriv (B.genFun n) 1 / B.genFun n 1) := by
                rw [one_div_mul_eq_div, le_div_iff₀' hs_pos]; exact htilt.2
          _ ≤ (2 / δ) * (deriv (B.genFun n) 1 / B.genFun n 1) :=
                mul_le_mul_of_nonneg_right h1s (htilt.1.trans htilt.2)
      simpa [mul_div_assoc] using div_le_div_of_nonneg_right h1 hn2_pos.le
    have hdS_bnd : |(deriv B.S s / B.S s) * ((1 : ℝ) / (n : ℝ) ^ 2)| ≤
        |M_S| * ((1 : ℝ) / (n : ℝ) ^ 2) := by
      have hinv2_nn : 0 ≤ (1 : ℝ) / (n : ℝ) ^ 2 := div_nonneg zero_le_one hn2_pos.le
      have hMs := hM_S s hs
      rw [Real.norm_eq_abs] at hMs
      rw [abs_mul, abs_of_nonneg hinv2_nn]
      exact mul_le_mul_of_nonneg_right (hMs.trans (le_abs_self M_S)) hinv2_nn
    have hprod_le : |deriv B.ξ (Q n s) / B.ξ (Q n s)| * (c / 2) ≤
        (2 / δ) * ((deriv (B.genFun n) 1 / B.genFun n 1) / (n : ℝ) ^ 2) +
          |M_S| * ((1 : ℝ) / (n : ℝ) ^ 2) := by
      calc |deriv B.ξ (Q n s) / B.ξ (Q n s)| * (c / 2)
          ≤ |deriv B.ξ (Q n s) / B.ξ (Q n s)| *
              |deriv B.T s + deriv B.U s / (n : ℝ) + deriv B.V s / (n : ℝ) ^ 2| :=
            mul_le_mul_of_nonneg_left hden_ge (abs_nonneg _)
        _ = |(deriv B.ξ (Q n s) / B.ξ (Q n s)) *
              (deriv B.T s + deriv B.U s / (n : ℝ) + deriv B.V s / (n : ℝ) ^ 2)| :=
            (abs_mul _ _).symm
        _ ≤ _ := hlog_id ▸ (abs_sub _ _).trans (add_le_add hgs_bnd hdS_bnd)
    have hdiv_le : |deriv B.ξ (Q n s) / B.ξ (Q n s)| ≤
        (2 / c) * ((2 / δ) * ((deriv (B.genFun n) 1 / B.genFun n 1) / (n : ℝ) ^ 2) +
          |M_S| * ((1 : ℝ) / (n : ℝ) ^ 2)) := by
      have := (le_div_iff₀ (half_pos hc_pos)).mpr hprod_le
      calc |deriv B.ξ (Q n s) / B.ξ (Q n s)| ≤ _ / (c / 2) := this
        _ = _ := by ring
    exact hdiv_le.trans_lt hnum_ε
  let useq : ℕ → ℝ := fun n ↦ -Q n (δ / 2)
  let vseq : ℕ → ℝ := fun n ↦ -Q n δ
  have hv_top : Tendsto vseq atTop atTop :=
    (tendsto_quad_atTop_of_pos (hα_pos.trans hα_lt_β) (-B.U δ) (-B.V δ)).congr
      fun n ↦ by dsimp [vseq, Q, β]; ring
  have hoverlap : ∀ᶠ n : ℕ in atTop, useq n ≤ vseq n ∧ useq (n + 1) ≤ vseq n := by
    have hdiff1 : Tendsto (fun n : ℕ ↦ vseq n - useq n) atTop atTop :=
      (tendsto_quad_atTop_of_pos (sub_pos.mpr hα_lt_β)
        (B.U (δ / 2) - B.U δ) (B.V (δ / 2) - B.V δ)).congr
        fun n ↦ by dsimp [useq, vseq, Q, α, β]; ring
    have hdiff2 : Tendsto (fun n : ℕ ↦ vseq n - useq (n + 1)) atTop atTop :=
      (tendsto_quad_atTop_of_pos (sub_pos.mpr hα_lt_β)
        (-B.U δ + B.U (δ / 2) - 2 * α) (-B.V δ + B.U (δ / 2) + B.V (δ / 2) - α)).congr
        fun n ↦ by dsimp [useq, vseq, Q, α, β]; push_cast; ring
    filter_upwards [hdiff1.eventually_ge_atTop 0, hdiff2.eventually_ge_atTop 0] with n h1 h2
    exact ⟨by linarith, by linarith⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hoverlap
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hξ_unif ε hε
  set N := max N₀ N₁
  have hcover : ∀ (k : ℕ) {t : ℝ}, t ∈ Icc (useq N) (vseq (N + k)) →
      ∃ m ≥ N, t ∈ Icc (useq m) (vseq m) := by
    intro k; induction k with
    | zero => exact fun ht ↦ ⟨N, le_rfl, ht⟩
    | succ k ih =>
      intro t ht
      rcases le_or_gt t (vseq (N + k)) with hle | hgt
      · exact ih ⟨ht.1, hle⟩
      · refine ⟨N + k + 1, by omega, ⟨?_, ht.2⟩⟩
        exact ((hN₀ (N + k) (le_trans (le_max_left _ _) (Nat.le_add_right N k))).2).trans hgt.le
  refine ⟨useq N, fun t ht ↦ ?_⟩
  obtain ⟨M_idx, hM_idx⟩ := eventually_atTop.mp (hv_top.eventually_ge_atTop t)
  obtain ⟨m, hmN, htm⟩ := hcover M_idx ⟨ht, hM_idx (N + M_idx) (Nat.le_add_left M_idx N)⟩
  have hcont_negQ : ContinuousOn (fun s : ℝ ↦ -Q m s) K_δ :=
    (((continuousOn_const.mul (B.continuousOn_T_Icc.mono hK_sub)).add
      (continuousOn_const.mul ((continuousOn_re_of_diffOn_ball B.diffOn_Uc).mono hK_sub_ρ))).add
      ((continuousOn_re_of_diffOn_ball B.diffOn_Vc).mono hK_sub_ρ)).neg
  rcases intermediate_value_Icc (by linarith : δ / 2 ≤ δ) hcont_negQ htm with ⟨s, hs, hQs⟩
  have hQm_eq : Q m s = -t := by linarith
  rw [Real.dist_eq, sub_zero, ← hQm_eq]
  exact hN₁ m ((le_max_right N₀ N₁).trans hmN) s hs

/-- Unconditional vanishing $r_0 = 0$ for every `BoasBuckSetup` with entire $\xi$: under
$p_0 \neq 0$, $q_0 \neq 0$, $\lim_{t \to +\infty} \xi'(t)/\xi(t) = 1$, and
$\lim_{n \to \infty} \xi'(p_n(x))/\xi(p_n(x)) = 1$ for $x > 0$, the initial power-series
coefficient $r_0$ of $\mathcal{T}(s) = \sum_{j=0}^\infty r_j s^{j+1}$ vanishes, without any sign
restriction on $r_j$. -/
theorem BoasBuckSetup.coeffR_zero_eq_zero_of_entire (B : BoasBuckSetup)
    (hξ_entire : Differentiable ℂ B.ξc)
    (hp0 : B.coeffP 0 ≠ 0) (hq0 : B.coeffQ 0 ≠ 0)
    (hlim_top : Tendsto (fun t : ℝ ↦ deriv B.ξ t / B.ξ t) atTop (𝓝 1))
    (hlim_quad : ∀ x : ℝ, 0 < x →
      Tendsto (fun n : ℕ ↦ deriv B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)) atTop (𝓝 1)) :
    B.coeffR 0 = 0 := by
  have hT_nonpos := B.T_nonpos_on_Icc hp0 hq0 hlim_top hlim_quad
  have hr0_nonpos : B.coeffR 0 ≤ 0 := by
    rw [B.coeffR_zero_eq_deriv_T_zero.1]
    have hd0 : HasDerivAt B.T (deriv B.T 0) 0 :=
      (hasDerivAt_re_of_diffOn_ball B.diffOn_Tc
        (s := 0) (by simpa using B.ρ_pos)).differentiableAt.hasDerivAt
    have hseq : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds),
          Eventually.of_forall fun n ↦ ne_of_gt (by positivity : 0 < (1 : ℝ) / ((n : ℝ) + 2))⟩
    refine le_of_tendsto (hd0.tendsto_slope_zero.comp hseq) (Eventually.of_forall fun n ↦ ?_)
    dsimp only [Function.comp_def]
    rw [smul_eq_mul, zero_add, B.T_zero_eq, sub_zero]
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hmem : (1 : ℝ) / ((n : ℝ) + 2) ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (hT_nonpos _ hmem)
  by_contra hr0_ne
  have hr0_neg : B.coeffR 0 < 0 := lt_of_le_of_ne hr0_nonpos hr0_ne
  have hq0_pos : 0 < B.coeffQ 0 := B.coeffQ_zero_pos hp0 hq0
  have halt_coeffP : ∀ j : ℕ, 0 ≤ (-1 : ℝ) ^ j * B.coeffP j := fun j ↦ by
    have hprod_nn : 0 ≤ B.coeffQ 0 * B.coeffP j * (B.coeffR 0) ^ j := by
      refine ge_of_tendsto (B.tendsto_boasBuckPoly_div_pow_two_mul hξ_entire j) ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
      exact div_nonneg (B.boasBuckPoly_nonneg (zero_le_one.trans hy))
        (pow_nonneg (zero_le_one.trans hy) _)
    have hfac : B.coeffQ 0 * B.coeffP j * (B.coeffR 0) ^ j =
        (B.coeffQ 0 * (-B.coeffR 0) ^ j) * ((-1 : ℝ) ^ j * B.coeffP j) := by
      have : (B.coeffR 0) ^ j = (-1 : ℝ) ^ j * (-B.coeffR 0) ^ j := by rw [← mul_pow]; ring
      rw [this]; ring
    rw [hfac] at hprod_nn
    exact nonneg_of_mul_nonneg_right hprod_nn (mul_pos hq0_pos (pow_pos (neg_pos.mpr hr0_neg) j))
  have hξ_le_neg : ∀ u : ℝ, 0 ≤ u → B.ξ u ≤ B.ξ (-u) := fun u hu ↦ by
    refine hasSum_le (fun j ↦ ?_) (B.hasSum_coeffP_of_entire hξ_entire u)
      (B.hasSum_coeffP_of_entire hξ_entire (-u))
    have habs : |B.coeffP j| = (-1 : ℝ) ^ j * B.coeffP j := by
      have h1 : |(-1 : ℝ) ^ j * B.coeffP j| = |B.coeffP j| := by
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      rw [← h1, abs_of_nonneg (halt_coeffP j)]
    calc B.coeffP j * u ^ j
        ≤ |B.coeffP j| * u ^ j := mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg hu j)
      _ = ((-1 : ℝ) ^ j * B.coeffP j) * u ^ j := by rw [habs]
      _ = B.coeffP j * (-u) ^ j := by
            have : (-u) ^ j = (-1 : ℝ) ^ j * u ^ j := by rw [← mul_pow]; ring
            rw [this]; ring
  have hneg_lim := B.tendsto_deriv_ξ_neg_div_atTop_zero hp0 hq0 hlim_quad hr0_neg
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp ((eventually_ge_atTop (0 : ℝ)).and
    ((hlim_top.eventually (le_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).and
      ((tendsto_zero_iff_norm_tendsto_zero.mp hneg_lim).eventually
        (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))))
  have hT₀_nn : 0 ≤ T₀ := (hT₀ T₀ le_rfl).1
  have hξ_pos_ge : ∀ t ≥ T₀, 0 < B.ξ t := fun t ht ↦ by
    refine lt_of_le_of_ne (B.ξ_nonneg t) fun h0 ↦ ?_
    have hdiv := (hT₀ t ht).2.1
    rw [← h0, div_zero] at hdiv; linarith
  let g₁ : ℝ → ℝ := fun t ↦ Real.exp (-t / 2) * B.ξ t
  let g₂ : ℝ → ℝ := fun t ↦ Real.exp (-t / 4) * B.ξ (-t)
  have hg₁_deriv : ∀ t : ℝ, HasDerivAt g₁
      (Real.exp (-t / 2) * (deriv B.ξ t - (1 / 2) * B.ξ t)) t := fun t ↦ by
    have hd_lin : HasDerivAt (fun u : ℝ ↦ -u / 2) (-1 / 2) t := by
      simpa [neg_div] using (hasDerivAt_id t).neg.div_const (2 : ℝ)
    exact (hd_lin.exp.mul (B.differentiable_ξ t).hasDerivAt).congr_deriv (by ring)
  have hg₂_deriv : ∀ t : ℝ, HasDerivAt g₂
      (Real.exp (-t / 4) * (-deriv B.ξ (-t) - (1 / 4) * B.ξ (-t))) t := fun t ↦ by
    have hd_lin : HasDerivAt (fun u : ℝ ↦ -u / 4) (-1 / 4) t := by
      simpa [neg_div] using (hasDerivAt_id t).neg.div_const (4 : ℝ)
    have hd2 : HasDerivAt (fun u : ℝ ↦ B.ξ (-u)) (deriv B.ξ (-t) * -1) t :=
      (B.differentiable_ξ (-t)).hasDerivAt.comp t (hasDerivAt_id t).neg
    exact (hd_lin.exp.mul hd2).congr_deriv (by ring)
  have hg₁_mono : MonotoneOn g₁ (Ici T₀) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici T₀)
      (fun t _ ↦ (hg₁_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hg₁_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [interior_Ici] at ht
    rw [(hg₁_deriv t).deriv]
    exact mul_nonneg (Real.exp_pos _).le
      (sub_nonneg.mpr ((le_div_iff₀ (hξ_pos_ge t ht.le)).mp (hT₀ t ht.le).2.1))
  have hg₂_anti : AntitoneOn g₂ (Ici T₀) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici T₀)
      (fun t _ ↦ (hg₂_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hg₂_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [interior_Ici] at ht
    rw [(hg₂_deriv t).deriv]
    have hξnt : 0 < B.ξ (-t) := (hξ_pos_ge t ht.le).trans_le (hξ_le_neg t (hT₀_nn.trans ht.le))
    have hlow := (le_div_iff₀ hξnt).mp (abs_le.mp (hT₀ t ht.le).2.2).1
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (by linarith))
  have hc_pos : 0 < g₁ T₀ := mul_pos (Real.exp_pos _) (hξ_pos_ge T₀ le_rfl)
  have hbound : ∀ u ≥ T₀, Real.exp (u / 4) * g₁ T₀ ≤ g₂ T₀ := fun u hu ↦ by
    have hexp_id : Real.exp (u / 4) * Real.exp (-u / 2) = Real.exp (-u / 4) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (u / 4) * g₁ T₀
        ≤ Real.exp (u / 4) * g₁ u :=
            mul_le_mul_of_nonneg_left (hg₁_mono (le_rfl : T₀ ∈ Ici T₀) hu hu) (Real.exp_pos _).le
      _ = Real.exp (-u / 4) * B.ξ u := by dsimp [g₁]; rw [← mul_assoc, hexp_id]
      _ ≤ Real.exp (-u / 4) * B.ξ (-u) :=
            mul_le_mul_of_nonneg_left (hξ_le_neg u (hT₀_nn.trans hu)) (Real.exp_pos _).le
      _ ≤ g₂ T₀ := hg₂_anti (le_rfl : T₀ ∈ Ici T₀) hu hu
  have hexp_top : Tendsto (fun u : ℝ ↦ Real.exp (u / 4) * g₁ T₀) atTop atTop :=
    (Real.tendsto_exp_atTop.comp
      (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 4))).atTop_mul_const hc_pos
  obtain ⟨u, hu⟩ := eventually_atTop.mp
    ((eventually_ge_atTop T₀).and (hexp_top.eventually_gt_atTop (g₂ T₀)))
  linarith [hbound u (hu u le_rfl).1, (hu u le_rfl).2]

/-- Unconditional vanishing $\mathcal{T}'(0) = 0$ for every `BoasBuckSetup` with entire $\xi$. -/
theorem BoasBuckSetup.deriv_T_zero_eq_zero_of_entire (B : BoasBuckSetup)
    (hξ_entire : Differentiable ℂ B.ξc)
    (hp0 : B.coeffP 0 ≠ 0) (hq0 : B.coeffQ 0 ≠ 0)
    (hlim_top : Tendsto (fun t : ℝ ↦ deriv B.ξ t / B.ξ t) atTop (𝓝 1))
    (hlim_quad : ∀ x : ℝ, 0 < x →
      Tendsto (fun n : ℕ ↦ deriv B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)) atTop (𝓝 1)) :
    deriv B.T 0 = 0 :=
  B.coeffR_zero_eq_deriv_T_zero.1 ▸
    B.coeffR_zero_eq_zero_of_entire hξ_entire hp0 hq0 hlim_top hlim_quad

/-- Direct unconditional refutation of $\forall j \in \mathbb{N},\, r_j \neq 0$ for every
`BoasBuckSetup` with entire $\xi$. -/
theorem BoasBuckSetup.not_forall_coeffR_ne_zero_of_entire (B : BoasBuckSetup)
    (hξ_entire : Differentiable ℂ B.ξc)
    (hp0 : B.coeffP 0 ≠ 0) (hq0 : B.coeffQ 0 ≠ 0)
    (hlim_top : Tendsto (fun t : ℝ ↦ deriv B.ξ t / B.ξ t) atTop (𝓝 1))
    (hlim_quad : ∀ x : ℝ, 0 < x →
      Tendsto (fun n : ℕ ↦ deriv B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)) atTop (𝓝 1)) :
    ¬ ∀ j : ℕ, B.coeffR j ≠ 0 :=
  fun hall ↦ hall 0 (B.coeffR_zero_eq_zero_of_entire hξ_entire hp0 hq0 hlim_top hlim_quad)

/-! ### Step 6: Full Vanishing $\mathcal{T} \equiv 0$ and $r_j = 0$ Under Companion Conditions -/

private lemma BoasBuckSetup.coeffR_eq_zero_of_T_eq_zero_on_Icc (B : BoasBuckSetup)
    (hT0 : ∀ s ∈ Icc (0 : ℝ) 1, B.T s = 0) :
    ∀ j : ℕ, B.coeffR j = 0 := by
  have hdiff_iter : ∀ k : ℕ, DifferentiableOn ℂ (iteratedDeriv k B.Tc) (Metric.ball 0 B.ρ) := by
    intro k; induction k with
    | zero => simpa using B.diffOn_Tc
    | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv Metric.isOpen_ball
  have hiter_re : ∀ (k : ℕ) {s : ℝ}, |s| < B.ρ →
      iteratedDeriv k B.T s = (iteratedDeriv k B.Tc s).re := by
    intro k; induction k with
    | zero => intro _ _; simp
    | succ k ih =>
      intro s hs
      have heq : iteratedDeriv k B.T =ᶠ[𝓝 s] fun u : ℝ ↦ (iteratedDeriv k B.Tc u).re := by
        filter_upwards [Metric.isOpen_ball.mem_nhds
          (by rw [Metric.mem_ball, dist_zero_right]; exact hs)] with u hu
        exact ih (by simpa [Real.norm_eq_abs] using hu)
      rw [iteratedDeriv_succ, heq.deriv_eq, (hasDerivAt_re_of_diffOn_ball (hdiff_iter k) hs).deriv,
        ← iteratedDeriv_succ]
  intro j
  have hvanish_Ioo : ∀ s ∈ Ioo (0 : ℝ) 1, (iteratedDeriv (j + 1) B.Tc s).re = 0 := fun s hs ↦ by
    rw [← hiter_re (j + 1) (B.abs_lt_ρ_of_mem_Icc ⟨hs.1.le, hs.2.le⟩)]
    have hloc : B.T =ᶠ[𝓝 s] 0 := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with u hu; exact hT0 u ⟨hu.1.le, hu.2.le⟩
    rw [hloc.iteratedDeriv_eq (j + 1)]; simp
  have hseq : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hcont0 : ContinuousAt (fun s : ℝ ↦ (iteratedDeriv (j + 1) B.Tc s).re) 0 :=
    (continuousOn_re_of_diffOn_ball (hdiff_iter (j + 1))).continuousAt
      (Metric.ball_mem_nhds 0 B.ρ_pos)
  have hlim := hcont0.tendsto.comp hseq
  dsimp only [Function.comp_def] at hlim
  have hz : Tendsto (fun n : ℕ ↦ (iteratedDeriv (j + 1) B.Tc (((1 : ℝ) / ((n : ℝ) + 2) : ℝ))).re)
      atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ ?_)
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hden_pos : 0 < (n : ℝ) + 2 := by positivity
    exact (hvanish_Ioo _ ⟨div_pos zero_lt_one hden_pos,
      (div_lt_one hden_pos).mpr (by linarith)⟩).symm
  have hre0 : (iteratedDeriv (j + 1) B.Tc 0).re = 0 := by
    simpa using tendsto_nhds_unique hlim hz
  rw [BoasBuckSetup.coeffR_def, ← Complex.ofReal_natCast, Complex.div_ofReal_re, hre0, zero_div]

/-- Identical vanishing $\mathcal{T}(s) = 0$ on $[0, 1]$ whenever $\mathcal{T}(s) \ge 0$ on
$[0, 1]$, $p_0 \neq 0$, $q_0 \neq 0$, $\lim_{t \to +\infty} \xi'(t)/\xi(t) = 1$, and
$\lim_{n \to \infty} \xi'(p_n(x))/\xi(p_n(x)) = 1$ for $x > 0$. -/
theorem BoasBuckSetup.T_eq_zero_on_Icc_of_nonneg (B : BoasBuckSetup)
    (hp0 : B.coeffP 0 ≠ 0) (hq0 : B.coeffQ 0 ≠ 0)
    (hlim_top : Tendsto (fun t : ℝ ↦ deriv B.ξ t / B.ξ t) atTop (𝓝 1))
    (hlim_quad : ∀ x : ℝ, 0 < x →
      Tendsto (fun n : ℕ ↦ deriv B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)) atTop (𝓝 1))
    (hT_nn : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ B.T s) :
    ∀ s ∈ Icc (0 : ℝ) 1, B.T s = 0 :=
  fun s hs ↦ le_antisymm (B.T_nonpos_on_Icc hp0 hq0 hlim_top hlim_quad s hs) (hT_nn s hs)

/-- Vanishing $r_j = 0$ for all $j \in \mathbb{N}$ whenever $\mathcal{T}(s) \ge 0$ on $[0, 1]$. -/
theorem BoasBuckSetup.coeffR_eq_zero_of_T_nonneg (B : BoasBuckSetup)
    (hp0 : B.coeffP 0 ≠ 0) (hq0 : B.coeffQ 0 ≠ 0)
    (hlim_top : Tendsto (fun t : ℝ ↦ deriv B.ξ t / B.ξ t) atTop (𝓝 1))
    (hlim_quad : ∀ x : ℝ, 0 < x →
      Tendsto (fun n : ℕ ↦ deriv B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)) atTop (𝓝 1))
    (hT_nn : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ B.T s) :
    ∀ j : ℕ, B.coeffR j = 0 :=
  B.coeffR_eq_zero_of_T_eq_zero_on_Icc
    (B.T_eq_zero_on_Icc_of_nonneg hp0 hq0 hlim_top hlim_quad hT_nn)

/-- Identical vanishing $\mathcal{T}(s) = 0$ on $[0, 1]$ whenever
$\lim_{t \to +\infty} \xi(-t) = 0$ (as holds for $\xi(z) = e^z$, $(1 + z^2)e^z$, and
$(e^z - 1)/z$), under $p_0 \neq 0$, $q_0 \neq 0$, $\lim_{t \to +\infty} \xi'(t)/\xi(t) = 1$, and
$\lim_{n \to \infty} \xi'(p_n(x))/\xi(p_n(x)) = 1$ for $x > 0$. -/
theorem BoasBuckSetup.T_eq_zero_on_Icc_of_tendsto_neg_zero (B : BoasBuckSetup)
    (hp0 : B.coeffP 0 ≠ 0) (hq0 : B.coeffQ 0 ≠ 0)
    (hlim_top : Tendsto (fun t : ℝ ↦ deriv B.ξ t / B.ξ t) atTop (𝓝 1))
    (hlim_quad : ∀ x : ℝ, 0 < x →
      Tendsto (fun n : ℕ ↦ deriv B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)) atTop (𝓝 1))
    (hξ_neg_zero : Tendsto (fun t : ℝ ↦ B.ξ (-t)) atTop (𝓝 0)) :
    ∀ s ∈ Icc (0 : ℝ) 1, B.T s = 0 := by
  refine B.T_eq_zero_on_Icc_of_nonneg hp0 hq0 hlim_top hlim_quad fun s hs ↦ ?_
  by_contra hneg
  push Not at hneg
  have hQ_top : Tendsto (fun n : ℕ ↦ -((n : ℝ) ^ 2 * B.T s + (n : ℝ) * B.U s + B.V s))
      atTop atTop :=
    (tendsto_quad_atTop_of_pos (neg_pos.mpr hneg) (-B.U s) (-B.V s)).congr fun _ ↦ by ring
  have hgen_zero : Tendsto (fun n : ℕ ↦ B.genFun n s) atTop (𝓝 0) := by
    have hmul : Tendsto (fun n : ℕ ↦ B.S s * B.ξ (-(-((n : ℝ) ^ 2 * B.T s +
        (n : ℝ) * B.U s + B.V s)))) atTop (𝓝 (B.S s * 0)) :=
      (hξ_neg_zero.comp hQ_top).const_mul (B.S s)
    simpa [BoasBuckSetup.genFun_def] using hmul
  have hpos : 0 < B.coeffQ 0 * B.coeffP 0 :=
    mul_pos (B.coeffQ_zero_pos hp0 hq0) (B.coeffP_zero_pos hp0)
  have hle : B.coeffQ 0 * B.coeffP 0 ≤ 0 :=
    ge_of_tendsto' hgen_zero fun n ↦ B.coeffQ_mul_coeffP_le_genFun (Nat.cast_nonneg n) hs
  linarith

/-- Vanishing $r_j = 0$ for all $j \in \mathbb{N}$ whenever $\lim_{t \to +\infty} \xi(-t) = 0$. -/
theorem BoasBuckSetup.coeffR_eq_zero_of_tendsto_neg_zero (B : BoasBuckSetup)
    (hp0 : B.coeffP 0 ≠ 0) (hq0 : B.coeffQ 0 ≠ 0)
    (hlim_top : Tendsto (fun t : ℝ ↦ deriv B.ξ t / B.ξ t) atTop (𝓝 1))
    (hlim_quad : ∀ x : ℝ, 0 < x →
      Tendsto (fun n : ℕ ↦ deriv B.ξ (B.quadArg n x) / B.ξ (B.quadArg n x)) atTop (𝓝 1))
    (hξ_neg_zero : Tendsto (fun t : ℝ ↦ B.ξ (-t)) atTop (𝓝 0)) :
    ∀ j : ℕ, B.coeffR j = 0 :=
  B.coeffR_eq_zero_of_T_eq_zero_on_Icc
    (B.T_eq_zero_on_Icc_of_tendsto_neg_zero hp0 hq0 hlim_top hlim_quad hξ_neg_zero)

/-- Joint intended-domain satisfiability witness: `canonicalBoasBuckSetup` simultaneously satisfies
entireness of $\xi$, $p_0 \neq 0$, $q_0 \neq 0$, the logarithmic-derivative limits at $+\infty$ and
along $p_n(x)$, and $\lim_{t \to +\infty} \xi(-t) = 0$. -/
theorem canonicalBoasBuckSetup_rigidity_witness :
    Differentiable ℂ canonicalBoasBuckSetup.ξc ∧
      canonicalBoasBuckSetup.coeffP 0 ≠ 0 ∧
      canonicalBoasBuckSetup.coeffQ 0 ≠ 0 ∧
      Tendsto (fun t : ℝ ↦ deriv canonicalBoasBuckSetup.ξ t / canonicalBoasBuckSetup.ξ t)
        atTop (𝓝 1) ∧
      (∀ x : ℝ, 0 < x → Tendsto (fun n : ℕ ↦
        deriv canonicalBoasBuckSetup.ξ (canonicalBoasBuckSetup.quadArg n x) /
          canonicalBoasBuckSetup.ξ (canonicalBoasBuckSetup.quadArg n x)) atTop (𝓝 1)) ∧
      Tendsto (fun t : ℝ ↦ canonicalBoasBuckSetup.ξ (-t)) atTop (𝓝 0) := by
  have hξ : canonicalBoasBuckSetup.ξ = Real.exp := by
    ext t
    change (Complex.exp t).re = Real.exp t
    rw [← Complex.ofReal_exp, Complex.ofReal_re]
  refine ⟨Complex.differentiable_exp, ?_, ?_, ?_, ?_, ?_⟩
  · rw [BoasBuckSetup.coeffP_zero_eq, hξ, Real.exp_zero]; exact one_ne_zero
  · rw [BoasBuckSetup.coeffQ_zero_eq]
    change (Complex.exp (0 : ℝ)).re ≠ 0; simp
  · rw [hξ, Real.deriv_exp]
    exact tendsto_const_nhds.congr' <| Eventually.of_forall fun t ↦
      (div_self (Real.exp_pos t).ne').symm
  · intro x _
    rw [hξ, Real.deriv_exp]
    exact tendsto_const_nhds.congr' <| Eventually.of_forall fun _ ↦
      (div_self (Real.exp_pos _).ne').symm
  · rw [hξ]
    exact Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot

end Papers.arxiv_2503_02243
