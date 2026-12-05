module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mootta Prangprakhon, Nimit Nimana,
   "Subgradient Splitting Methods for Nonsmooth Fractional Programming with Fixed-Point
   Constraints", arXiv:2509.01151, https://arxiv.org/abs/2509.01151, DOI:
   https://doi.org/10.1007/s10915-026-03367-9. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_01151.SubgradientSplittingStep

import Mathlib.Analysis.PSeries

/-!
# Nonsmooth Fractional Subgradient Splitting: Denominator Lower-Bound Sharpness Counterexamples

Sharpness counterexamples for Section 3.1 of *Subgradient Splitting Methods for Nonsmooth Fractional
Programming with Fixed-Point Constraints* (`arXiv:2509.01151`,
`PN_FSSM_submitted.tex`) demonstrating why a uniform positive lower
bound $g \ge m_g > 0$ on $\mathrm{im}(T)$ is needed in addition to pointwise positivity
$0 < g \le M$ on $\mathrm{im}(T)$:

1. **Diminishing-stepsize sharpness counterexample**:
   `exists_isFSSMSeq_pointwise_pos_g_counterexample`, showing on $\mathbb{R}^1$ that when
   $0 < g \le 2$ holds pointwise on $\mathrm{im}(T)$ with $\inf_{w \in \mathrm{im}(T)} g(w) = 0$,
   a bounded FSSM trajectory with $x_0 \in \mathrm{im}(T)$, $\sum_n \eta_n = \infty$, and
   $\sum_n \eta_n^2 < \infty$ can simultaneously have unbounded combined subgradient norms, violate
   the single-step descent bound for every real constant $B \in \mathbb{R}$, satisfy
   $\liminf_{n \to \infty} f(x_n)/g(x_n) > f(z)/g(z)$, and admit no subsequence converging to
   `fractionalSolSet`.
2. **Polynomial-rate sharpness counterexample**:
   `exists_isFSSMSeq_pointwise_pos_g_rate_counterexample`, showing that under the polynomial
   step-size rule $\eta_n = 1 / (n + 2)^{3/4}$ ($p = 3/4 > 1/2$), the same phenomenon refutes the
   $O(1 / K^{1 - p})$ finite-horizon objective rate bound.

## Main declarations

All declarations reside in `namespace Papers.«arxiv-2509.01151»`:

- `exists_isFSSMSeq_pointwise_pos_g_counterexample`
- `exists_isFSSMSeq_pointwise_pos_g_rate_counterexample`

## Source correspondence

Anchored to `PN_FSSM_submitted.tex` (`arXiv:2509.01151`):

- Section 1, Assumption `(A3)` (`\label{main-FP}`, line 188) and Section 3.1, single-step descent
  (`\label{lm-1-bdd}`, lines 436–464), objective convergence (`\label{thm-1-obj}`, lines 467–538),
  and subsequential convergence (`\label{main-thm-bdd}`, lines 546–645):
  `exists_isFSSMSeq_pointwise_pos_g_counterexample`,
  `exists_isFSSMSeq_pointwise_pos_g_rate_counterexample`.

## Formalization notes

- **Statement discrepancy on denominator positivity over noncompact operator ranges (`(A3)`, line
  188; `\label{lm-1-bdd}`, `\label{thm-1-obj}`(ii)–(iii), `\label{main-thm-bdd}`)**: Assumption
  `(A3)` states $0 < g(x) \le M$ on $\mathrm{im}(T)$, which permits
  $\inf_{w \in \mathrm{im}(T)} g(w) = 0$ even when $\{x^n\}$ is bounded and
  $x^1 \in \mathrm{im}(T)$.
  As witnessed by `exists_isFSSMSeq_pointwise_pos_g_counterexample` and
  `exists_isFSSMSeq_pointwise_pos_g_rate_counterexample`, $\theta_n = f(x^n)/g(x^n)$ can then
  diverge to $+\infty$ with $\sup_n \|f'(x^n) + \theta_n h'(x^n)\|^2 = +\infty$ and
  $x^n \to 0 \notin \mathrm{Fix}(T)$. Imposing a uniform positive lower bound $g(w) \ge m_g > 0$ on
  $\mathrm{im}(T)$ ensures `IsFSSMSeq.bddAbove_range_fssmGradSq` (without requiring
  $x_0 \in \mathrm{im}(T)$) in `Papers.«arxiv-2509.01151».SubgradientSplittingStep`.
-/

public section

namespace Papers.arxiv_2509_01151

open Filter Optimization Set Topology
open scoped BigOperators InnerProductSpace NNReal

/-! ### 1. 1D Euclidean and Step-Size Helpers -/

section E1Helpers

private lemma e1_ext {u v : EuclideanSpace ℝ (Fin 1)} (h : u.ofLp 0 = v.ofLp 0) : u = v := by
  ext i
  rw [Subsingleton.elim i 0]
  exact h

private lemma e1_single_ofLp (a : ℝ) :
    (EuclideanSpace.single (0 : Fin 1) a).ofLp 0 = a := by
  simp [EuclideanSpace.single]

private lemma e1_inner_eq (u v : EuclideanSpace ℝ (Fin 1)) :
    ⟪u, v⟫_ℝ = u.ofLp 0 * v.ofLp 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one]
  simp [mul_comm]

private lemma e1_norm_sq_eq (u : EuclideanSpace ℝ (Fin 1)) :
    ‖u‖ ^ 2 = (u.ofLp 0) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, e1_inner_eq, sq]

private lemma e1_norm_eq (u : EuclideanSpace ℝ (Fin 1)) :
    ‖u‖ = |u.ofLp 0| := by
  have hsq : ‖u‖ ^ 2 = |u.ofLp 0| ^ 2 := by rw [e1_norm_sq_eq, sq_abs]
  have h1 := sq_le_sq.mp hsq.le
  have h2 := sq_le_sq.mp hsq.ge
  rw [abs_of_nonneg (norm_nonneg u), abs_abs] at h1 h2
  exact le_antisymm h1 h2

private lemma continuous_e1_lift {s : ℝ → ℝ} (hs : Continuous s) :
    Continuous
      (fun v : EuclideanSpace ℝ (Fin 1) ↦ EuclideanSpace.single (0 : Fin 1) (s (v.ofLp 0))) := by
  have hproj : Continuous (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) :=
    (continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)
  have hto : Continuous (fun v : EuclideanSpace ℝ (Fin 1) ↦
      WithLp.toLp 2 (fun _ : Fin 1 ↦ s (v.ofLp 0))) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp (continuous_pi fun _ ↦ hs.comp hproj)
  exact hto.congr
    (g := fun v : EuclideanSpace ℝ (Fin 1) ↦ EuclideanSpace.single 0 (s (v.ofLp 0)))
    fun v ↦ e1_ext (e1_single_ofLp _).symm

private lemma concaveOn_e1_coord :
    ConcaveOn ℝ Set.univ (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) := by
  refine ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ ?_⟩
  simp

private noncomputable def etaShiftTwo (n : ℕ) : ℝ := 1 / ((n : ℝ) + 2)

private lemma etaShiftTwo_pos (n : ℕ) : 0 < etaShiftTwo n := by
  rw [etaShiftTwo]; positivity

private lemma not_summable_etaShiftTwo : ¬ Summable etaShiftTwo := by
  intro h
  have hshift : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n + 2 : ℕ) : ℝ)) :=
    h.congr fun n ↦ by simp [etaShiftTwo]
  exact Real.not_summable_one_div_natCast
    ((summable_nat_add_iff (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) 2).mp hshift)

private lemma summable_etaShiftTwo_sq : Summable (fun n ↦ (etaShiftTwo n) ^ 2) := by
  have hsum : Summable (fun n : ℕ ↦ 1 / ((n + 2 : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff 2).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  refine hsum.congr fun n ↦ ?_
  simp [etaShiftTwo]

end E1Helpers

/-! ### 2. Counterexamples Under Pointwise `0 < g ≤ M` on `Set.range T` -/

section Erratum1b

private noncomputable def erratum1bScalar (y : ℝ) : ℝ := 2 / (max y 5 - 4) ^ 3

private noncomputable def erratum1bOp (v : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0 (erratum1bScalar (v.ofLp 0))

private noncomputable def erratum1bF (_ : EuclideanSpace ℝ (Fin 1)) : ℝ := 1

private noncomputable def erratum1bG (v : EuclideanSpace ℝ (Fin 1)) : ℝ := v.ofLp 0

private noncomputable def erratum1bDF (_ : ℕ) : EuclideanSpace ℝ (Fin 1) := 0

private noncomputable def erratum1bDH (_ : ℕ) : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0 (-1)

private noncomputable def erratum1bCoordSeq (η : ℕ → ℝ) : ℕ → ℝ
  | 0 => erratum1bScalar 10
  | n + 1 => erratum1bScalar (erratum1bCoordSeq η n + η n / erratum1bCoordSeq η n)

private noncomputable def erratum1bTraj (η : ℕ → ℝ) (n : ℕ) : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0 (erratum1bCoordSeq η n)

private lemma erratum1bScalar_pos_and_le_two (y : ℝ) :
    0 < erratum1bScalar y ∧ erratum1bScalar y ≤ 2 := by
  rw [erratum1bScalar]
  have h1 : 1 ≤ max y 5 - 4 := by linarith [le_max_right y 5]
  have hpow1 : 1 ≤ (max y 5 - 4) ^ 3 := by
    simpa only [one_pow] using pow_le_pow_left₀ zero_le_one h1 3
  exact ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by linarith)⟩

private lemma erratum1bOp_fixedPoints :
    Function.fixedPoints erratum1bOp = {EuclideanSpace.single 0 2} := by
  ext v
  simp only [Function.mem_fixedPoints, Function.IsFixedPt, Set.mem_singleton_iff]
  refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
  · have h0 : erratum1bScalar (v.ofLp 0) = v.ofLp 0 := by
      have := congrArg (fun w : EuclideanSpace ℝ (Fin 1) ↦ w.ofLp 0) hv
      simpa only [erratum1bOp, e1_single_ofLp] using this
    have hle2 : v.ofLp 0 ≤ 2 := h0 ▸ (erratum1bScalar_pos_and_le_two (v.ofLp 0)).2
    have hs2 : erratum1bScalar (v.ofLp 0) = 2 := by
      rw [erratum1bScalar, max_eq_right (hle2.trans (by norm_num))]
      norm_num
    exact e1_ext (by rw [e1_single_ofLp, ← h0, hs2])
  · rw [hv]
    refine e1_ext ?_
    simp only [erratum1bOp, erratum1bScalar, e1_single_ofLp]
    rw [max_eq_right (by norm_num)]
    norm_num

private lemma isStronglyQuasiNonexpansive_erratum1bOp :
    MonotoneOperator.IsStronglyQuasiNonexpansive (1 / 10) erratum1bOp := by
  rw [MonotoneOperator.isStronglyQuasiNonexpansive_iff, erratum1bOp_fixedPoints]
  intro v z hz
  rw [Set.mem_singleton_iff.mp hz]
  simp only [e1_norm_sq_eq, WithLp.ofLp_sub, Pi.sub_apply, erratum1bOp, e1_single_ofLp]
  set y : ℝ := v.ofLp 0
  set t : ℝ := erratum1bScalar y
  rcases le_total y 5 with hy5 | hy5
  · have ht : t = 2 := by
      dsimp only [t]
      rw [erratum1bScalar, max_eq_right hy5]
      norm_num
    rw [ht]
    nlinarith [sq_nonneg (y - 2)]
  · obtain ⟨ht_pos, ht_le⟩ := erratum1bScalar_pos_and_le_two y
    have ht1 : (t - 2) ^ 2 ≤ 4 := by nlinarith
    have ht2 : (y - t) ^ 2 ≤ y ^ 2 := by nlinarith
    nlinarith

private lemma isDemiclosedAtZero_erratum1bOp :
    MonotoneOperator.IsDemiclosedAtZero erratum1bOp := by
  have hcont : Continuous erratum1bScalar := by
    refine continuous_const.div ?_ fun y ↦ ?_
    · exact ((continuous_id.max continuous_const).sub continuous_const).pow 3
    · have h1 : 1 ≤ max y 5 - 4 := by linarith [le_max_right y 5]
      positivity
  have hcont_op : Continuous erratum1bOp := by
    rw [show erratum1bOp = fun v ↦ EuclideanSpace.single 0 (erratum1bScalar (v.ofLp 0)) from rfl]
    exact continuous_e1_lift hcont
  exact hcont_op.isDemiclosedAtZero

private lemma erratum1bG_range_bounds :
    ∀ w ∈ Set.range erratum1bOp, 0 < erratum1bG w ∧ erratum1bG w ≤ 2 := by
  rintro _ ⟨u, rfl⟩
  simpa only [erratum1bG, erratum1bOp, e1_single_ofLp] using
    erratum1bScalar_pos_and_le_two (u.ofLp 0)

private lemma erratum1b_sol_mem :
    EuclideanSpace.single 0 2 ∈ fractionalSolSet erratum1bOp erratum1bF erratum1bG := by
  refine ⟨by rw [erratum1bOp_fixedPoints]; rfl, fun z hz ↦ ?_⟩
  rw [erratum1bOp_fixedPoints] at hz
  rw [Set.mem_singleton_iff.mp hz]
  exact le_rfl

private lemma erratum1bCoordSeq_pos_and_le {η : ℕ → ℝ} (hη : ∀ n, etaShiftTwo n ≤ η n) (n : ℕ) :
    0 < erratum1bCoordSeq η n ∧ erratum1bCoordSeq η n ≤ 1 / (108 * ((n : ℝ) + 1) ^ 2) := by
  induction n with
  | zero =>
    have hs0 : erratum1bCoordSeq η 0 = 1 / 108 := by
      simp only [erratum1bCoordSeq, erratum1bScalar]
      rw [max_eq_left (by norm_num)]
      norm_num
    rw [hs0]; norm_num
  | succ n ih =>
    obtain ⟨hs_pos, hs_le⟩ := ih
    set s : ℝ := erratum1bCoordSeq η n
    set u : ℝ := s + η n / s
    have hn_nonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
    have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by linarith
    have hη_lb : 1 / ((n : ℝ) + 2) ≤ η n := hη n
    have hinv_lb : 108 * ((n : ℝ) + 1) ^ 2 ≤ 1 / s :=
      (le_one_div (by positivity) hs_pos).mpr hs_le
    have hquot_lb : 54 * ((n : ℝ) + 1) ≤ (1 / ((n : ℝ) + 2)) * (108 * ((n : ℝ) + 1) ^ 2) := by
      rw [one_div_mul_eq_div, le_div_iff₀ hn2_pos]
      nlinarith
    have hu_lb : 54 * ((n : ℝ) + 1) ≤ u := by
      have hmul : (1 / ((n : ℝ) + 2)) * (108 * ((n : ℝ) + 1) ^ 2) ≤ η n * (1 / s) :=
        mul_le_mul hη_lb hinv_lb (by positivity) ((etaShiftTwo_pos n).le.trans (hη n))
      rw [← div_eq_mul_one_div] at hmul
      dsimp only [u]
      linarith
    have hu5 : 5 ≤ u := by linarith
    have hu_sub : 25 * ((n : ℝ) + 2) ≤ u - 4 := by linarith
    have hu_sub_pos : 0 < u - 4 := by linarith
    have hpow_lb : 216 * ((n : ℝ) + 2) ^ 2 ≤ (u - 4) ^ 3 := by
      have h1 : (25 * ((n : ℝ) + 2)) ^ 3 ≤ (u - 4) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hu_sub 3
      nlinarith
    have hstep : erratum1bCoordSeq η (n + 1) = 2 / (u - 4) ^ 3 := by
      simp only [erratum1bCoordSeq, erratum1bScalar]
      rw [max_eq_left hu5]
    rw [hstep]
    refine ⟨div_pos zero_lt_two (pow_pos hu_sub_pos 3), ?_⟩
    rw [Nat.cast_add, Nat.cast_one, show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring,
      div_le_div_iff₀ (pow_pos hu_sub_pos 3) (by positivity)]
    linarith

private lemma erratum1bTraj_spec {η : ℕ → ℝ} (hη : ∀ n, etaShiftTwo n ≤ η n) :
    IsFSSMSeq erratum1bOp erratum1bF erratum1bG η (erratum1bTraj η) erratum1bDF erratum1bDH ∧
      erratum1bTraj η 0 ∈ Set.range erratum1bOp ∧
      Bornology.IsBounded (Set.range (erratum1bTraj η)) ∧
      (∀ n : ℕ, 108 * ((n : ℝ) + 1) ^ 2 ≤
        fractionalRatio erratum1bF erratum1bG (erratum1bTraj η n)) ∧
      Tendsto (erratum1bTraj η) atTop (𝓝 0) := by
  have hη_pos : ∀ n, 0 < η n := fun n ↦ (etaShiftTwo_pos n).trans_le (hη n)
  have hseq :
      IsFSSMSeq erratum1bOp erratum1bF erratum1bG η (erratum1bTraj η) erratum1bDF erratum1bDH := by
    refine ⟨hη_pos, ?_, ?_, ?_, ?_⟩
    · simp only [erratum1bG, erratum1bTraj, e1_single_ofLp]
      exact (erratum1bCoordSeq_pos_and_le hη 0).1
    · intro n
      rw [mem_hilbertSubdiff_iff]
      intro y
      simp [erratum1bF, erratum1bDF]
    · intro n
      rw [mem_hilbertSubdiff_iff]
      intro y
      simp [erratum1bG, erratum1bDH, e1_inner_eq]
    · intro n
      refine e1_ext ?_
      simp only [erratum1bTraj, erratum1bCoordSeq, erratum1bOp, fssmAux_def, erratum1bDF,
        erratum1bDH, erratum1bF, erratum1bG, fractionalRatio_apply, smul_zero, sub_zero,
        WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, e1_single_ofLp]
      congr 1
      ring
  have hx0_mem : erratum1bTraj η 0 ∈ Set.range erratum1bOp :=
    ⟨EuclideanSpace.single 0 10, e1_ext (by simp [erratum1bTraj, erratum1bCoordSeq, erratum1bOp])⟩
  have hx_bdd : Bornology.IsBounded (Set.range (erratum1bTraj η)) := by
    refine (Metric.isBounded_closedBall (x := 0) (r := 1)).subset ?_
    rintro _ ⟨n, rfl⟩
    obtain ⟨hs_pos, hs_le⟩ := erratum1bCoordSeq_pos_and_le hη n
    have h1 : 1 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hs1 : erratum1bCoordSeq η n ≤ 1 :=
      hs_le.trans ((div_le_one (by positivity)).mpr (by nlinarith))
    rw [Metric.mem_closedBall, dist_zero_right, e1_norm_eq, erratum1bTraj, e1_single_ofLp,
      abs_of_pos hs_pos]
    exact hs1
  have hθ_lb : ∀ n : ℕ, 108 * ((n : ℝ) + 1) ^ 2 ≤
      fractionalRatio erratum1bF erratum1bG (erratum1bTraj η n) := fun n ↦ by
    obtain ⟨hs_pos, hs_le⟩ := erratum1bCoordSeq_pos_and_le hη n
    have hn1_pos : (0 : ℝ) < 108 * ((n : ℝ) + 1) ^ 2 := by
      have : (0 : ℝ) < (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      positivity
    simp only [fractionalRatio_apply, erratum1bF, erratum1bG, erratum1bTraj, e1_single_ofLp]
    exact (le_one_div hn1_pos hs_pos).mpr hs_le
  have hlim : Tendsto (erratum1bTraj η) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1))
      (fun n ↦ norm_nonneg _) (fun n ↦ ?_) ?_
    · obtain ⟨hs_pos, hs_le⟩ := erratum1bCoordSeq_pos_and_le hη n
      rw [sub_zero, e1_norm_eq, erratum1bTraj, e1_single_ofLp, abs_of_pos hs_pos]
      have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have h1 : (n : ℝ) + 1 ≤ 108 * ((n : ℝ) + 1) ^ 2 := by nlinarith
      exact hs_le.trans (one_div_le_one_div_of_le hn1_pos h1)
    · exact tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  exact ⟨hseq, hx0_mem, hx_bdd, hθ_lb, hlim⟩

/-- Counterexample showing that pointwise positivity and upper boundedness $0 < g(w) \le 2$ on
$\mathrm{im}(T)$ (without a uniform positive lower bound $g \ge m_g > 0$ on $\mathrm{im}(T)$) fails
even when $x_0 \in \mathrm{im}(T)$ and $\{x_n\}$ is bounded: $T$ is $(1/10)$-strongly
quasi-nonexpansive and demiclosed at zero, $f \ge 0$ is globally convex, $g$ is globally concave,
$z \in \mathrm{fractionalSolSet}(T, f, g)$, $\sum_n \eta_n = \infty$, and
$\sum_n \eta_n^2 < \infty$, yet (a) the squared combined subgradient norms are unbounded above,
(b) for every real constant $B \in \mathbb{R}$ the single-step descent inequality fails at some
step $n$, (c) $\liminf_{n \to \infty} f(x_n)/g(x_n) > f(z)/g(z)$ in $\overline{\mathbb{R}}$, and
(d) no subsequence of $\{x_n\}$ converges to any point of `fractionalSolSet T f g`. -/
theorem exists_isFSSMSeq_pointwise_pos_g_counterexample :
    ∃ (T : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (f g : EuclideanSpace ℝ (Fin 1) → ℝ) (η : ℕ → ℝ)
      (x df dh : ℕ → EuclideanSpace ℝ (Fin 1)) (z : EuclideanSpace ℝ (Fin 1)),
      MonotoneOperator.IsStronglyQuasiNonexpansive (1 / 10) T ∧
      MonotoneOperator.IsDemiclosedAtZero T ∧
      ConvexOn ℝ Set.univ f ∧ (∀ w ∈ Set.range T, 0 ≤ f w) ∧
      ConcaveOn ℝ Set.univ g ∧ (∀ w ∈ Set.range T, 0 < g w ∧ g w ≤ 2) ∧
      z ∈ fractionalSolSet T f g ∧
      ¬ Summable η ∧ Summable (fun n ↦ (η n) ^ 2) ∧
      IsFSSMSeq T f g η x df dh ∧
      x 0 ∈ Set.range T ∧
      Bornology.IsBounded (Set.range x) ∧
      ¬ BddAbove (Set.range fun n ↦ ‖df n + fractionalRatio f g (x n) • dh n‖ ^ 2) ∧
      (∀ B : ℝ, ∃ n : ℕ,
        ‖x (n + 1) - z‖ ^ 2 >
          ‖x n - z‖ ^ 2 +
            2 * g z * η n * (fractionalRatio f g z - fractionalRatio f g (x n)) +
            B * (η n) ^ 2 -
            (1 / 10) * ‖T (fssmAux f g (η n) (x n) (df n) (dh n)) -
              fssmAux f g (η n) (x n) (df n) (dh n)‖ ^ 2) ∧
      Filter.liminf (fun n ↦ ((fractionalRatio f g (x n) : ℝ) : EReal)) atTop >
        (fractionalRatio f g z : EReal) ∧
      ¬ ∃ xStar ∈ fractionalSolSet T f g, ∃ φ : ℕ → ℕ,
        StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 xStar) := by
  obtain ⟨hseq, hx0_mem, hx_bdd, hθ_lb, hx_lim⟩ :=
    erratum1bTraj_spec (η := etaShiftTwo) fun _ ↦ le_rfl
  let z : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 2
  have hz_ratio : fractionalRatio erratum1bF erratum1bG z = 1 / 2 := by
    simp [fractionalRatio_apply, erratum1bF, erratum1bG, z]
  refine ⟨erratum1bOp, erratum1bF, erratum1bG, etaShiftTwo, erratum1bTraj etaShiftTwo,
    erratum1bDF, erratum1bDH, z,
    isStronglyQuasiNonexpansive_erratum1bOp, isDemiclosedAtZero_erratum1bOp,
    convexOn_const 1 convex_univ, fun _ _ ↦ zero_le_one,
    concaveOn_e1_coord, erratum1bG_range_bounds, erratum1b_sol_mem,
    not_summable_etaShiftTwo, summable_etaShiftTwo_sq,
    hseq, hx0_mem, hx_bdd, ?_, ?_, ?_, ?_⟩
  · rintro ⟨M, hM⟩
    obtain ⟨n, hn⟩ := exists_nat_gt M
    have hgrad_n : (108 * ((n : ℝ) + 1) ^ 2) ^ 2 ≤
        ‖erratum1bDF n +
          fractionalRatio erratum1bF erratum1bG (erratum1bTraj etaShiftTwo n) •
            erratum1bDH n‖ ^ 2 := by
      rw [e1_norm_sq_eq]
      simp only [erratum1bDF, erratum1bDH, zero_add, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        e1_single_ofLp, mul_neg, mul_one, neg_sq]
      exact pow_le_pow_left₀ (by positivity) (hθ_lb n) 2
    have hleM : ‖erratum1bDF n +
        fractionalRatio erratum1bF erratum1bG (erratum1bTraj etaShiftTwo n) •
          erratum1bDH n‖ ^ 2 ≤ M := hM ⟨n, rfl⟩
    have hn_le : (n : ℝ) ≤ (108 * ((n : ℝ) + 1) ^ 2) ^ 2 := by
      have h1 : 1 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    linarith
  · intro B
    obtain ⟨n, hn⟩ := exists_nat_gt (6 + max B 0)
    refine ⟨n, ?_⟩
    obtain ⟨hs_pos, hs_le⟩ := erratum1bCoordSeq_pos_and_le (η := etaShiftTwo) (fun _ ↦ le_rfl) n
    have hs2 : erratum1bCoordSeq etaShiftTwo n ≤ 2 := by
      have h1 : 1 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
      have : erratum1bCoordSeq etaShiftTwo n ≤ 1 :=
        hs_le.trans ((div_le_one (by positivity)).mpr (by nlinarith))
      linarith
    have hxn_z : ‖erratum1bTraj etaShiftTwo n - z‖ ^ 2 ≤ 4 := by
      rw [e1_norm_sq_eq]
      simp only [erratum1bTraj, z, WithLp.ofLp_sub, Pi.sub_apply, e1_single_ofLp]
      nlinarith
    have hgz : erratum1bG z = 2 := by simp [erratum1bG, z]
    have hη_le1 : (etaShiftTwo n) ^ 2 ≤ 1 := by
      rw [etaShiftTwo, div_pow, one_pow, div_le_one (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hB_term : B * (etaShiftTwo n) ^ 2 ≤ max B 0 := by
      calc B * (etaShiftTwo n) ^ 2
          ≤ max B 0 * (etaShiftTwo n) ^ 2 :=
            mul_le_mul_of_nonneg_right (le_max_left B 0) (sq_nonneg _)
        _ ≤ max B 0 * 1 := mul_le_mul_of_nonneg_left hη_le1 (le_max_right B 0)
        _ = max B 0 := mul_one _
    have hlin_term :
        2 * erratum1bG z * etaShiftTwo n *
          (fractionalRatio erratum1bF erratum1bG z -
            fractionalRatio erratum1bF erratum1bG (erratum1bTraj etaShiftTwo n)) ≤
          2 - 216 * ((n : ℝ) + 1) := by
      rw [hgz, hz_ratio, etaShiftTwo]
      have hθn := hθ_lb n
      have hfrac : 54 * ((n : ℝ) + 1) ≤ 108 * ((n : ℝ) + 1) ^ 2 / ((n : ℝ) + 2) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      have hsub_le :
          2 * 2 * (1 / ((n : ℝ) + 2)) *
            (1 / 2 - fractionalRatio erratum1bF erratum1bG (erratum1bTraj etaShiftTwo n)) ≤
          4 * (1 / ((n : ℝ) + 2)) * (1 / 2 - 108 * ((n : ℝ) + 1) ^ 2) := by
        have hpos : 0 ≤ 4 * (1 / ((n : ℝ) + 2)) := by positivity
        nlinarith
      have hsimp :
          4 * (1 / ((n : ℝ) + 2)) * (1 / 2 - 108 * ((n : ℝ) + 1) ^ 2) =
            2 / ((n : ℝ) + 2) - 4 * (108 * ((n : ℝ) + 1) ^ 2 / ((n : ℝ) + 2)) := by ring
      have h2_le : 2 / ((n : ℝ) + 2) ≤ 2 :=
        (div_le_iff₀ (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
      linarith
    have hnonneg_lhs : 0 ≤ ‖erratum1bTraj etaShiftTwo (n + 1) - z‖ ^ 2 := sq_nonneg _
    have hnonneg_pen : 0 ≤ (1 / 10 : ℝ) *
        ‖erratum1bOp (fssmAux erratum1bF erratum1bG (etaShiftTwo n)
            (erratum1bTraj etaShiftTwo n) (erratum1bDF n) (erratum1bDH n)) -
          fssmAux erratum1bF erratum1bG (etaShiftTwo n)
            (erratum1bTraj etaShiftTwo n) (erratum1bDF n) (erratum1bDH n)‖ ^ 2 := by positivity
    linarith
  · have h108 : ((108 : ℝ) : EReal) ≤
        Filter.liminf
          (fun n ↦ ((fractionalRatio erratum1bF erratum1bG (erratum1bTraj etaShiftTwo n) : ℝ) :
            EReal)) atTop := by
      refine le_liminf_of_le ?_ (Eventually.of_forall fun n ↦ ?_)
      · exact ⟨⊤, fun _ _ ↦ le_top⟩
      · exact EReal.coe_le_coe_iff.mpr (by nlinarith [hθ_lb n, Nat.cast_nonneg (α := ℝ) n])
    have hlt : (fractionalRatio erratum1bF erratum1bG z : EReal) < ((108 : ℝ) : EReal) := by
      rw [hz_ratio]
      exact EReal.coe_lt_coe_iff.mpr (by norm_num)
    exact hlt.trans_le h108
  · rintro ⟨xStar, hxStar_sol, φ, hφ, hφ_lim⟩
    have hxStar_zero : xStar = 0 :=
      tendsto_nhds_unique hφ_lim (hx_lim.comp hφ.tendsto_atTop)
    have hxStar_fix : xStar = z := by
      have hmem := fractionalSolSet_subset_fixedPoints _ _ _ hxStar_sol
      rwa [erratum1bOp_fixedPoints, Set.mem_singleton_iff] at hmem
    have h02 := congrArg (fun w : EuclideanSpace ℝ (Fin 1) ↦ w.ofLp 0)
      (hxStar_zero.symm.trans hxStar_fix)
    simp only [WithLp.ofLp_zero, Pi.zero_apply, z, e1_single_ofLp] at h02
    norm_num at h02

/-- Counterexample showing that under pointwise positivity and upper boundedness $0 < g(w) \le 2$
on $\mathrm{im}(T)$ (without a uniform positive lower bound $g \ge m_g > 0$ on $\mathrm{im}(T)$),
the polynomial step-size rule $\eta_n = 1 / (n + 2)^{3/4}$ ($p = 3/4 > 1/2$) with
$x_0 \in \mathrm{im}(T)$ and bounded iterates fails the $O(1 / K^{1 - p})$ objective rate bound. -/
theorem exists_isFSSMSeq_pointwise_pos_g_rate_counterexample :
    ∃ (T : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (f g : EuclideanSpace ℝ (Fin 1) → ℝ) (η : ℕ → ℝ)
      (x df dh : ℕ → EuclideanSpace ℝ (Fin 1)) (z : EuclideanSpace ℝ (Fin 1)),
      MonotoneOperator.IsStronglyQuasiNonexpansive (1 / 10) T ∧
      MonotoneOperator.IsDemiclosedAtZero T ∧
      ConvexOn ℝ Set.univ f ∧ (∀ w ∈ Set.range T, 0 ≤ f w) ∧
      ConcaveOn ℝ Set.univ g ∧ (∀ w ∈ Set.range T, 0 < g w ∧ g w ≤ 2) ∧
      z ∈ fractionalSolSet T f g ∧
      (∀ n : ℕ, η n = 1 / ((n : ℝ) + 2) ^ (3 / 4 : ℝ)) ∧
      IsFSSMSeq T f g η x df dh ∧
      x 0 ∈ Set.range T ∧
      Bornology.IsBounded (Set.range x) ∧
      ¬ ∃ C : ℝ, ∀ K : ℕ, (hk : 0 < K) →
        (Finset.range K).inf' (Finset.nonempty_range_iff.mpr hk.ne')
          (fun n ↦ fractionalRatio f g (x n)) - fractionalRatio f g z ≤
          C / (K : ℝ) ^ (1 - (3 / 4 : ℝ)) := by
  let η : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2) ^ (3 / 4 : ℝ)
  have hη_ge : ∀ n, etaShiftTwo n ≤ η n := fun n ↦ by
    dsimp only [etaShiftTwo, η]
    have h1 : 1 ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hrpow : ((n : ℝ) + 2) ^ (3 / 4 : ℝ) ≤ (n : ℝ) + 2 := by
      calc ((n : ℝ) + 2) ^ (3 / 4 : ℝ)
          ≤ ((n : ℝ) + 2) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
        _ = (n : ℝ) + 2 := Real.rpow_one _
    exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by positivity) _) hrpow
  obtain ⟨hseq, hx0_mem, hx_bdd, hθ_lb, -⟩ := erratum1bTraj_spec hη_ge
  let z : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 2
  have hz_ratio : fractionalRatio erratum1bF erratum1bG z = 1 / 2 := by
    simp [fractionalRatio_apply, erratum1bF, erratum1bG, z]
  refine ⟨erratum1bOp, erratum1bF, erratum1bG, η, erratum1bTraj η, erratum1bDF, erratum1bDH, z,
    isStronglyQuasiNonexpansive_erratum1bOp, isDemiclosedAtZero_erratum1bOp,
    convexOn_const 1 convex_univ, fun _ _ ↦ zero_le_one,
    concaveOn_e1_coord, erratum1bG_range_bounds, erratum1b_sol_mem,
    fun _ ↦ rfl, hseq, hx0_mem, hx_bdd, ?_⟩
  rintro ⟨C, hC⟩
  let M : ℕ := Nat.ceil (max C 0) + 1
  let K : ℕ := M ^ 4
  have hM_pos : 0 < M := Nat.succ_pos _
  have hK_pos : 0 < K := pow_pos hM_pos 4
  have hK_rpow : (K : ℝ) ^ (1 - (3 / 4 : ℝ)) = (M : ℝ) := by
    dsimp only [K]
    rw [Nat.cast_pow, ← Real.rpow_natCast (M : ℝ) 4, ← Real.rpow_mul (Nat.cast_nonneg M)]
    norm_num
  have hCK : C / (K : ℝ) ^ (1 - (3 / 4 : ℝ)) ≤ 1 := by
    rw [hK_rpow, div_le_one (by exact_mod_cast hM_pos)]
    have hceil : max C 0 ≤ (Nat.ceil (max C 0) : ℝ) := Nat.le_ceil _
    have hM_val : (M : ℝ) = (Nat.ceil (max C 0) : ℝ) + 1 := by simp [M]
    linarith [le_max_left C 0]
  have hinf_lb : 108 ≤ (Finset.range K).inf' (Finset.nonempty_range_iff.mpr hK_pos.ne')
      (fun n ↦ fractionalRatio erratum1bF erratum1bG (erratum1bTraj η n)) :=
    (Finset.le_inf'_iff _ _).mpr fun n _ ↦ by
      nlinarith [hθ_lb n, Nat.cast_nonneg (α := ℝ) n]
  have hbound := hC K hK_pos
  rw [hz_ratio] at hbound
  linarith

end Erratum1b

end Papers.arxiv_2509_01151
