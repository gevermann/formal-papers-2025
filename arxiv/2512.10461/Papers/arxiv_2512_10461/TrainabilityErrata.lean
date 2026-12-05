module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoyu Zhu, Yao Zhang, Jiashen Ren, Qingchun
   Hou, "T-SKM-Net: Trainable Neural Network Framework for Linear Constraint Satisfaction via
   Sampling Kaczmarz-Motzkin Method", arXiv:2512.10461 (v1), https://arxiv.org/abs/2512.10461v1,
   DOI: https://doi.org/10.1609/aaai.v40i17.38459. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_10461.Trainability

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Data.Rat.Encodable
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Counterexample to Literal Assumption 5 Implying Lemma 3 (`arXiv:2512.10461v1`)

In Appendix A.2.1 (`\label{assump:tie}`, lines 251–254) of `arXiv:2512.10461v1`, Assumption 5 only
requires that for every sampling sequence $\omega$, step $k$, and distinct constraint indices
$i \ne j$, the tie residual difference
$(a_i(x) - a_j(x))^\top W_k(x, \omega) - (b_i(x) - b_j(x))$ and the activation boundary
$a_i(x)^\top W_k(x, \omega) - b_i(x)$ do not vanish identically on any nonempty open subset of
$\mathbb{R}^{n_{\mathrm{in}}}$ (`HasOpenNonVanishingTieEvents`).

In the proof of Lemma 3 (`\label{lem:tie}`, Appendix A.2, lines 294–307), the paper infers from
this hypothesis alone that the tie and boundary loci are finite unions of measure-zero
hypersurfaces. Because a differentiable function with bounded derivative can vanish on a closed
nowhere-dense set of positive Lebesgue measure (such as the complement of a dense union of small
rational intervals), literal Assumption 5 together with Assumptions 1–4 does **not** imply Lemma 3.

This module constructs an explicit counterexample in dimension $n_{\mathrm{in}} = 1$, $p = 2$,
$m = 2$, $\delta = 1 / 2$ using $A(x) = I_2$ and $b(x) = (-(1 + g(x)), -1)^\top$, where $g \in
C^1(\mathbb{R})$ satisfies $0 \le g \le 1/4$, vanishes on a closed nowhere-dense subset of $[0, 1]$
of Lebesgue measure at least $1 / 2$, and is strictly positive on $\mathbb{Q}$.

## Main declarations

- `Papers.arxiv_2512_10461.counterBump`, `Papers.arxiv_2512_10461.counterGap`: smooth,
  uniformly $C^1$-bounded bump and fat-Cantor-type gap function $g$.
- `Papers.arxiv_2512_10461.counterA`, `Papers.arxiv_2512_10461.counterB`: parameterized matrix
  and right-hand side satisfying Assumptions 1–4 and literal Assumption 5 simultaneously.
- `Papers.arxiv_2512_10461.counter_assumptions_1_to_4`,
  `Papers.arxiv_2512_10461.counter_literal_assumption_5`: proof that `(counterA, counterB, 1/2)`
  satisfies all standing and literal regularity hypotheses of `arXiv:2512.10461v1`.
- `Papers.arxiv_2512_10461.counter_tieEventAt_volume_pos`: proof that the Lemma 3 conclusion
  fails with `volume (tieEventAt counterA counterB (1 / 2) (fun _ ↦ Finset.univ) 0) ≠ 0`
  (in fact $\ge 1 / 2$).
- `Papers.arxiv_2512_10461.not_lemma3_from_literal_assumptions`: formal refutation of literal
  Assumptions 1–5 implying Lemma 3.

## Source correspondence

- `appendix/appendix.tex`:
  - Appendix A.2.1, Assumptions 1–5 (`\label{assump:nondeg}`–`\label{assump:tie}`, lines 231–254).
  - Appendix A.2, Lemma 3 (`\label{lem:tie}`, lines 294–307).
-/

@[expose] public section

open Filter InnerProductSpace MeasureTheory Set Topology
open scoped BigOperators Matrix Matrix.Norms.Frobenius RealInnerProductSpace
open scoped Papers.arxiv_2512_10461

namespace Papers.arxiv_2512_10461

section ErrataCounterexample

/-- Auxiliary enumeration $q : \mathbb{N} \to \mathbb{R}$ surjecting onto $\mathbb{Q}$. -/
noncomputable def enumRat (n : ℕ) : ℝ :=
  match Encodable.decode (α := ℚ) n with
  | some q => (q : ℝ)
  | none => 0

private theorem enumRat_surj (q : ℚ) : ∃ n : ℕ, enumRat n = (q : ℝ) :=
  ⟨Encodable.encode q, by simp [enumRat, Encodable.encodek]⟩

/-- Ball radius $r_n = 2^{-(n+3)}$ around the $n$-th rational number. -/
noncomputable def counterRadius (n : ℕ) : ℝ :=
  ((2 : ℝ)⁻¹) ^ (n + 3)

/-- Series weight $w_n = 4^{-(n+3)}$ for the $n$-th bump. -/
noncomputable def counterWeight (n : ℕ) : ℝ :=
  ((4 : ℝ)⁻¹) ^ (n + 3)

private theorem counterRadius_pos (n : ℕ) : 0 < counterRadius n := by
  unfold counterRadius
  positivity

private theorem counterWeight_pos (n : ℕ) : 0 < counterWeight n := by
  unfold counterWeight
  positivity

/-- Smooth $C^1$ bump $\psi(t) = (1 - t^2)^2$ on $|t| < 1$ and $0$ otherwise. -/
noncomputable def counterBump (t : ℝ) : ℝ :=
  if |t| < 1 then (1 - t ^ 2) ^ 2 else 0

/-- Derivative of `counterBump`: $-4 t (1 - t^2)$ on $|t| < 1$ and $0$ otherwise. -/
noncomputable def counterBumpDeriv (t : ℝ) : ℝ :=
  if |t| < 1 then -4 * t * (1 - t ^ 2) else 0

private theorem counterBump_nonneg (t : ℝ) : 0 ≤ counterBump t := by
  unfold counterBump
  split_ifs <;> positivity

private theorem counterBump_le_one (t : ℝ) : counterBump t ≤ 1 := by
  unfold counterBump
  split_ifs with ht
  · have h0 : 0 ≤ 1 - t ^ 2 := by nlinarith [abs_lt.mp ht]
    have h1 : 1 - t ^ 2 ≤ 1 := by nlinarith [sq_nonneg t]
    nlinarith
  · exact zero_le_one

private theorem counterBump_zero : counterBump 0 = 1 := by
  simp [counterBump]

private theorem counterBump_eq_zero_of_le_abs {t : ℝ} (ht : 1 ≤ |t|) : counterBump t = 0 := by
  simp [counterBump, not_lt.mpr ht]

private theorem abs_counterBumpDeriv_le (t : ℝ) : |counterBumpDeriv t| ≤ 4 := by
  unfold counterBumpDeriv
  split_ifs with ht
  · obtain ⟨ht_lo, ht_hi⟩ := abs_lt.mp ht
    have h1t : 0 ≤ 1 - t ^ 2 := by nlinarith
    have h1t_le : 1 - t ^ 2 ≤ 1 := by nlinarith [sq_nonneg t]
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      abs_of_nonneg h1t]
    have ht1 : |t| ≤ 1 := abs_le.mpr ⟨ht_lo.le, ht_hi.le⟩
    nlinarith [abs_nonneg t]
  · simp

private theorem hasDerivAt_counterBump (t : ℝ) :
    HasDerivAt counterBump (counterBumpDeriv t) t := by
  rcases lt_trichotomy |t| 1 with ht | ht | ht
  · have hopen : IsOpen {s : ℝ | |s| < 1} := isOpen_lt continuous_abs continuous_const
    have hev : counterBump =ᶠ[𝓝 t] fun s ↦ (1 - s ^ 2) ^ 2 :=
      Filter.eventually_of_mem (hopen.mem_nhds ht) fun s (hs : |s| < 1) ↦ by
        simp [counterBump, hs]
    have hderiv : HasDerivAt (fun s : ℝ ↦ (1 - s ^ 2) ^ 2) (-4 * t * (1 - t ^ 2)) t := by
      have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2) (-2 * t) t := by
        have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
          simpa using hasDerivAt_pow 2 t
        exact (h2.const_sub 1).congr_deriv (by ring)
      have hsq : HasDerivAt (fun s : ℝ ↦ (1 - s ^ 2) ^ 2)
          (2 * (1 - t ^ 2) ^ 1 * (-2 * t)) t := hsub.pow 2
      exact hsq.congr_deriv (by ring)
    have hEq : counterBumpDeriv t = -4 * t * (1 - t ^ 2) := by
      simp [counterBumpDeriv, ht]
    rw [hEq]
    exact hderiv.congr_of_eventuallyEq hev
  · have hnot : ¬ |t| < 1 := by rw [ht]; exact lt_irrefl 1
    have hgt : counterBumpDeriv t = 0 := by simp [counterBumpDeriv, hnot]
    have hval : counterBump t = 0 := by simp [counterBump, hnot]
    rw [hgt, hasDerivAt_iff_tendsto, hval]
    have hbound : ∀ᶠ s in 𝓝 t, ‖counterBump s - 0 - (s - t) • (0 : ℝ)‖ ≤ 4 * |s - t| ^ 2 := by
      have hnb : {s : ℝ | |s - t| < 1} ∈ 𝓝 t :=
        (isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const))
          continuous_const).mem_nhds (by simp)
      refine Filter.eventually_of_mem hnb fun s _ ↦ ?_
      simp only [sub_zero, smul_zero, Real.norm_eq_abs, abs_of_nonneg (counterBump_nonneg s)]
      unfold counterBump
      split_ifs with hs1
      · have hsq : (1 - s ^ 2) ^ 2 = (1 - s) ^ 2 * (1 + s) ^ 2 := by ring
        rw [hsq]
        have hs_lo : -1 < s := (abs_lt.mp hs1).1
        have hs_hi : s < 1 := (abs_lt.mp hs1).2
        rcases abs_eq zero_le_one |>.mp ht with rfl | rfl
        · have h1ps_le : (1 + s) ^ 2 ≤ 4 := by nlinarith
          have h1ms_eq : (1 - s) ^ 2 = |s - 1| ^ 2 := by rw [sq_abs]; ring
          rw [h1ms_eq]
          nlinarith [sq_nonneg |s - 1|]
        · have h1ms_le : (1 - s) ^ 2 ≤ 4 := by nlinarith
          have h1ps_eq : (1 + s) ^ 2 = |s - (-1)| ^ 2 := by rw [sq_abs]; ring
          rw [h1ps_eq]
          nlinarith [sq_nonneg |s - (-1)|]
      · positivity
    have htend : Tendsto (fun s : ℝ ↦ 4 * |s - t| ^ 2 * ‖s - t‖⁻¹) (𝓝 t) (𝓝 0) := by
      have hsimp : (fun s : ℝ ↦ 4 * |s - t| ^ 2 * ‖s - t‖⁻¹) =ᶠ[𝓝 t] fun s ↦ 4 * |s - t| := by
        rw [Filter.EventuallyEq]
        filter_upwards with s
        by_cases hst : s = t
        · subst hst; simp
        · have hne0 : |s - t| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hst)
          rw [Real.norm_eq_abs, sq, mul_assoc, mul_inv_cancel_right₀ hne0]
      have hlim : Tendsto (fun s : ℝ ↦ 4 * |s - t|) (𝓝 t) (𝓝 (4 * |t - t|)) :=
        (continuous_const.mul (continuous_abs.comp (continuous_id.sub continuous_const))).tendsto t
      simp only [sub_self, abs_zero, mul_zero] at hlim
      exact hlim.congr' hsimp.symm
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend
      (Eventually.of_forall fun _ ↦ by positivity) ?_
    filter_upwards [hbound] with s hs
    simp only [sub_zero, smul_zero, Real.norm_eq_abs] at hs ⊢
    calc |s - t|⁻¹ * |counterBump s|
        = |counterBump s| * |s - t|⁻¹ := mul_comm _ _
      _ ≤ (4 * |s - t| ^ 2) * |s - t|⁻¹ :=
          mul_le_mul_of_nonneg_right hs (inv_nonneg.mpr (abs_nonneg _))
      _ = 4 * |s - t| ^ 2 * |s - t|⁻¹ := by ring
  · have hopen : IsOpen {s : ℝ | 1 < |s|} := isOpen_lt continuous_const continuous_abs
    have hev : counterBump =ᶠ[𝓝 t] fun _ ↦ 0 :=
      Filter.eventually_of_mem (hopen.mem_nhds ht) fun s (hs : 1 < |s|) ↦ by
        simp [counterBump, not_lt.mpr hs.le]
    have hgt : counterBumpDeriv t = 0 := by simp [counterBumpDeriv, not_lt.mpr ht.le]
    rw [hgt]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev

/-- Single summand $4^{-(n+3)} \psi((t - q_n)/r_n)$ of `counterGap`. -/
noncomputable def counterTerm (n : ℕ) (t : ℝ) : ℝ :=
  counterWeight n * counterBump ((t - enumRat n) / counterRadius n)

/-- Exact derivative of `counterTerm n`. -/
noncomputable def counterTermDeriv (n : ℕ) (t : ℝ) : ℝ :=
  (counterWeight n / counterRadius n) * counterBumpDeriv ((t - enumRat n) / counterRadius n)

private theorem hasDerivAt_counterTerm (n : ℕ) (t : ℝ) :
    HasDerivAt (counterTerm n) (counterTermDeriv n t) t := by
  have haff : HasDerivAt (fun s : ℝ ↦ (s - enumRat n) / counterRadius n) (counterRadius n)⁻¹ t := by
    have hsub : HasDerivAt (fun s : ℝ ↦ s - enumRat n) 1 t := (hasDerivAt_id t).sub_const _
    simpa [div_eq_mul_inv] using hsub.div_const (counterRadius n)
  have hcomp : HasDerivAt (counterBump ∘ fun y : ℝ ↦ (y - enumRat n) / counterRadius n)
      (counterBumpDeriv ((t - enumRat n) / counterRadius n) * (counterRadius n)⁻¹) t :=
    (hasDerivAt_counterBump ((t - enumRat n) / counterRadius n)).comp t haff
  have hmul := hcomp.const_mul (counterWeight n)
  have hfn : (fun y : ℝ ↦ counterWeight n *
      (counterBump ∘ fun s : ℝ ↦ (s - enumRat n) / counterRadius n) y) = counterTerm n := by
    ext y
    rfl
  rw [hfn] at hmul
  refine hmul.congr_deriv ?_
  simp only [counterTermDeriv, div_eq_mul_inv]
  ring

private theorem norm_counterTermDeriv_le (n : ℕ) (t : ℝ) :
    ‖counterTermDeriv n t‖ ≤ 4 * ((2 : ℝ)⁻¹) ^ (n + 3) := by
  rw [Real.norm_eq_abs, counterTermDeriv, abs_mul,
    abs_of_pos (div_pos (counterWeight_pos n) (counterRadius_pos n))]
  have hratio : counterWeight n / counterRadius n = ((2 : ℝ)⁻¹) ^ (n + 3) := by
    unfold counterWeight counterRadius
    have h4 : (4 : ℝ)⁻¹ = (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ := by norm_num
    rw [h4, mul_pow, mul_div_cancel_right₀ _ (pow_ne_zero _ (by norm_num))]
  rw [hratio]
  calc ((2 : ℝ)⁻¹) ^ (n + 3) * |counterBumpDeriv ((t - enumRat n) / counterRadius n)|
      ≤ ((2 : ℝ)⁻¹) ^ (n + 3) * 4 :=
        mul_le_mul_of_nonneg_left (abs_counterBumpDeriv_le _) (by positivity)
    _ = 4 * ((2 : ℝ)⁻¹) ^ (n + 3) := mul_comm _ _

private theorem summable_counterTerm_bound : Summable fun n : ℕ ↦ counterWeight n := by
  have hgeom : Summable fun n : ℕ ↦ ((4 : ℝ)⁻¹) ^ n :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hmul : Summable fun n : ℕ ↦ ((4 : ℝ)⁻¹) ^ n * ((4 : ℝ)⁻¹) ^ 3 :=
    hgeom.mul_right (((4 : ℝ)⁻¹) ^ 3)
  refine hmul.congr fun n ↦ ?_
  unfold counterWeight
  rw [pow_add]

private theorem summable_counterTermDeriv_bound :
    Summable fun n : ℕ ↦ 4 * ((2 : ℝ)⁻¹) ^ (n + 3) := by
  have hgeom : Summable fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ n :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hmul : Summable fun n : ℕ ↦ 4 * (((2 : ℝ)⁻¹) ^ n * ((2 : ℝ)⁻¹) ^ 3) :=
    (hgeom.mul_right (((2 : ℝ)⁻¹) ^ 3)).mul_left 4
  refine hmul.congr fun n ↦ ?_
  rw [pow_add]

private theorem summable_counterTerm (t : ℝ) : Summable fun n : ℕ ↦ counterTerm n t := by
  refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (counterWeight_pos n).le
    (counterBump_nonneg _)) (fun n ↦ ?_) summable_counterTerm_bound
  exact mul_le_of_le_one_right (counterWeight_pos n).le (counterBump_le_one _)

/-- Fat-Cantor-type scalar function $g(t) = \sum_{n=0}^\infty 4^{-(n+3)}\,\psi((t - q_n)/r_n)$:
$g \in C^1(\mathbb{R})$ with $0 \le g(t) \le 1/4$, $|g'(t)| \le 1$, $g(q) > 0$ for all $q \in
\mathbb{Q}$, and $g(t) = 0$ for all $t \notin \bigcup_n B(q_n, r_n)$. -/
noncomputable def counterGap (t : ℝ) : ℝ :=
  ∑' n : ℕ, counterTerm n t

private theorem counterGap_nonneg (t : ℝ) : 0 ≤ counterGap t :=
  tsum_nonneg fun n ↦ mul_nonneg (counterWeight_pos n).le (counterBump_nonneg _)

private theorem counterGap_le_quarter (t : ℝ) : counterGap t ≤ 1 / 4 := by
  have hsum_w : ∑' n : ℕ, counterWeight n = 1 / 48 := by
    have hgeom : ∑' n : ℕ, ((4 : ℝ)⁻¹) ^ n = (1 - (4 : ℝ)⁻¹)⁻¹ :=
      tsum_geometric_of_lt_one (by norm_num) (by norm_num)
    calc ∑' n : ℕ, counterWeight n
        = ∑' n : ℕ, ((4 : ℝ)⁻¹) ^ n * ((4 : ℝ)⁻¹) ^ 3 := by
          refine tsum_congr fun n ↦ ?_
          simp [counterWeight, pow_add]
      _ = (∑' n : ℕ, ((4 : ℝ)⁻¹) ^ n) * ((4 : ℝ)⁻¹) ^ 3 := tsum_mul_right
      _ = (1 - (4 : ℝ)⁻¹)⁻¹ * ((4 : ℝ)⁻¹) ^ 3 := by rw [hgeom]
      _ = 1 / 48 := by norm_num
  have hle : counterGap t ≤ ∑' n : ℕ, counterWeight n := by
    refine (summable_counterTerm t).tsum_le_tsum (fun n ↦ ?_) summable_counterTerm_bound
    exact mul_le_of_le_one_right (counterWeight_pos n).le (counterBump_le_one _)
  linarith

private theorem counterGap_pos_at_rat (q : ℚ) : 0 < counterGap (q : ℝ) := by
  obtain ⟨n, hn⟩ := enumRat_surj q
  have hterm_pos : 0 < counterTerm n (q : ℝ) := by
    simp [counterTerm, hn, counterBump_zero, counterWeight_pos n]
  have hle : counterTerm n (q : ℝ) ≤ counterGap (q : ℝ) := by
    unfold counterGap
    exact (summable_counterTerm (q : ℝ)).le_tsum n fun m _ ↦
      mul_nonneg (counterWeight_pos m).le (counterBump_nonneg _)
  exact lt_of_lt_of_le hterm_pos hle

private theorem counterGap_eq_zero_of_not_mem {t : ℝ}
    (ht : t ∉ ⋃ n : ℕ, Metric.ball (enumRat n) (counterRadius n)) :
    counterGap t = 0 := by
  have hzero : ∀ n : ℕ, counterTerm n t = 0 := by
    intro n
    have hnot : t ∉ Metric.ball (enumRat n) (counterRadius n) := fun hmem ↦
      ht (Set.mem_iUnion.mpr ⟨n, hmem⟩)
    rw [Metric.mem_ball, Real.dist_eq, not_lt] at hnot
    have hge1 : 1 ≤ |(t - enumRat n) / counterRadius n| := by
      rw [abs_div, abs_of_pos (counterRadius_pos n), one_le_div (counterRadius_pos n)]
      exact hnot
    simp [counterTerm, counterBump_eq_zero_of_le_abs hge1]
  simp [counterGap, hzero]

private theorem hasDerivAt_counterGap (t : ℝ) :
    HasDerivAt counterGap (∑' n : ℕ, counterTermDeriv n t) t ∧
      |∑' n : ℕ, counterTermDeriv n t| ≤ 1 := by
  have hderiv : HasDerivAt counterGap (∑' n : ℕ, counterTermDeriv n t) t := by
    change HasDerivAt (fun y ↦ ∑' n : ℕ, counterTerm n y) (∑' n : ℕ, counterTermDeriv n t) t
    exact hasDerivAt_tsum summable_counterTermDeriv_bound hasDerivAt_counterTerm
      norm_counterTermDeriv_le (summable_counterTerm 0) t
  have hsum_bd : ∑' n : ℕ, 4 * ((2 : ℝ)⁻¹) ^ (n + 3) = 1 := by
    have hgeom : ∑' n : ℕ, ((2 : ℝ)⁻¹) ^ n = (1 - (2 : ℝ)⁻¹)⁻¹ :=
      tsum_geometric_of_lt_one (by norm_num) (by norm_num)
    calc ∑' n : ℕ, 4 * ((2 : ℝ)⁻¹) ^ (n + 3)
        = 4 * ((∑' n : ℕ, ((2 : ℝ)⁻¹) ^ n) * ((2 : ℝ)⁻¹) ^ 3) := by
          rw [← tsum_mul_right, ← tsum_mul_left]
          refine tsum_congr fun n ↦ ?_
          rw [pow_add]
      _ = 4 * ((1 - (2 : ℝ)⁻¹)⁻¹ * ((2 : ℝ)⁻¹) ^ 3) := by rw [hgeom]
      _ = 1 := by norm_num
  have hsum_td : Summable fun n : ℕ ↦ counterTermDeriv n t :=
    .of_norm_bounded summable_counterTermDeriv_bound fun n ↦ norm_counterTermDeriv_le n t
  have hnorm : |∑' n : ℕ, counterTermDeriv n t| ≤ 1 := by
    calc |∑' n : ℕ, counterTermDeriv n t|
        = ‖∑' n : ℕ, counterTermDeriv n t‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' n : ℕ, ‖counterTermDeriv n t‖ := norm_tsum_le_tsum_norm hsum_td.norm
      _ ≤ ∑' n : ℕ, 4 * ((2 : ℝ)⁻¹) ^ (n + 3) :=
          hsum_td.norm.tsum_le_tsum (fun n ↦ norm_counterTermDeriv_le n t)
            summable_counterTermDeriv_bound
      _ = 1 := hsum_bd
  exact ⟨hderiv, hnorm⟩

/-- Constant $2 \times 2$ identity inequality matrix $A(x) = I_2$ for $x \in \mathbb{R}^1$. -/
def counterA (_x : EuclideanSpace ℝ (Fin 1)) : Matrix (Fin 2) (Fin 2) ℝ :=
  1

/-- Parameterized right-hand side $b(x) = (-(1 + g(x_0)), -1)^\top \in \mathbb{R}^2$. -/
noncomputable def counterB (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-(1 + counterGap (x.ofLp 0)), -1]

private theorem fin2_cases_err (i : Fin 2) : i = 0 ∨ i = 1 := by
  match i with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr rfl

private theorem counterA_mulVec (x : EuclideanSpace ℝ (Fin 1)) (w : EuclideanSpace ℝ (Fin 2)) :
    (counterA x *ᵥ w.ofLp) 0 = w.ofLp 0 ∧ (counterA x *ᵥ w.ofLp) 1 = w.ofLp 1 := by
  simp [counterA, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem counterB_apply (x : EuclideanSpace ℝ (Fin 1)) :
    (counterB x).ofLp 0 = -(1 + counterGap (x.ofLp 0)) ∧ (counterB x).ofLp 1 = -1 := by
  simp [counterB]

private theorem counter_rowVec_norm (i : Fin 2) (x : EuclideanSpace ℝ (Fin 1)) :
    ‖rowVec (counterA x) i‖ = 1 := by
  have hsq : ‖rowVec (counterA x) i‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, rowVec_apply, counterA, Real.norm_eq_abs, sq_abs]
    rcases fin2_cases_err i with rfl | rfl <;>
      simp [Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
        Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]
  have hge0 : 0 ≤ ‖rowVec (counterA x) i‖ := norm_nonneg _
  nlinarith [sq_eq_one_iff.mp hsq]

private theorem counter_iter_formula (ω : ℕ → Finset (Fin 2)) (x : EuclideanSpace ℝ (Fin 1)) :
    ∀ k : ℕ, ∃ k₀ k₁ : ℕ,
      (paramSkmIter counterA counterB (1 / 2) ω k x).ofLp 0 =
        (1 - (1 / 2 : ℝ) ^ k₀) * (-(1 + counterGap (x.ofLp 0))) ∧
      (paramSkmIter counterA counterB (1 / 2) ω k x).ofLp 1 =
        (1 - (1 / 2 : ℝ) ^ k₁) * (-1) := by
  intro k
  induction k with
  | zero => exact ⟨0, 0, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨k₀, k₁, hk₀, hk₁⟩ := ih
    rw [paramSkmIter_succ, skmStep_def]
    split_ifs with hSk
    · set w := paramSkmIter counterA counterB (1 / 2) ω k x
      set iStar := argmaxResidual (counterA x) (counterB x) (ω k) hSk w
      have hmul := counterA_mulVec x w
      have hB := counterB_apply x
      have hg0 : 0 ≤ counterGap (x.ofLp 0) := counterGap_nonneg _
      have hr0 : constraintResidual (counterA x) (counterB x) w 0 =
          (1 / 2 : ℝ) ^ k₀ * (1 + counterGap (x.ofLp 0)) := by
        rw [constraintResidual_def, inner_rowVec_eq_mulVec, hmul.1, hB.1, hk₀]
        ring
      have hr1 : constraintResidual (counterA x) (counterB x) w 1 = (1 / 2 : ℝ) ^ k₁ := by
        rw [constraintResidual_def, inner_rowVec_eq_mulVec, hmul.2, hB.2, hk₁]
        ring
      rcases fin2_cases_err iStar with hi | hi
      · refine ⟨k₀ + 1, k₁, ?_, ?_⟩
        · have hviol : constraintViolation (counterA x) (counterB x) w 0 =
              (1 / 2 : ℝ) ^ k₀ * (1 + counterGap (x.ofLp 0)) := by
            rw [constraintViolation_def, hr0, posPart_of_nonneg (by positivity)]
          rw [skmRowStep_def, hi, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply,
            smul_eq_mul, rowVec_apply, hviol, counter_rowVec_norm, counterA, Matrix.one_apply_eq,
            hk₀]
          norm_num
          rw [pow_succ]
          ring
        · rw [skmRowStep_def, hi, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply,
            smul_eq_mul, rowVec_apply, counterA, Matrix.one_apply_ne (by decide), hk₁]
          ring
      · refine ⟨k₀, k₁ + 1, ?_, ?_⟩
        · rw [skmRowStep_def, hi, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply,
            smul_eq_mul, rowVec_apply, counterA, Matrix.one_apply_ne (by decide), hk₀]
          ring
        · have hviol : constraintViolation (counterA x) (counterB x) w 1 = (1 / 2 : ℝ) ^ k₁ := by
            rw [constraintViolation_def, hr1, posPart_of_nonneg (by positivity)]
          rw [skmRowStep_def, hi, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply,
            smul_eq_mul, rowVec_apply, hviol, counter_rowVec_norm, counterA, Matrix.one_apply_eq,
            hk₁]
          norm_num
          rw [pow_succ]
          ring
    · exact ⟨k₀, k₁, hk₀, hk₁⟩

private theorem counter_residual_pos (ω : ℕ → Finset (Fin 2)) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin 1)) (i : Fin 2) :
    0 < constraintResidual (counterA x) (counterB x)
      (paramSkmIter counterA counterB (1 / 2) ω k x) i := by
  obtain ⟨k₀, k₁, hk₀, hk₁⟩ := counter_iter_formula ω x k
  have hg0 : 0 ≤ counterGap (x.ofLp 0) := counterGap_nonneg _
  have hmul := counterA_mulVec x (paramSkmIter counterA counterB (1 / 2) ω k x)
  have hB := counterB_apply x
  rcases fin2_cases_err i with rfl | rfl
  · rw [constraintResidual_def, inner_rowVec_eq_mulVec, hmul.1, hB.1, hk₀]
    have hpow : 0 < (1 / 2 : ℝ) ^ k₀ * (1 + counterGap (x.ofLp 0)) := by positivity
    linarith
  · rw [constraintResidual_def, inner_rowVec_eq_mulVec, hmul.2, hB.2, hk₁]
    have hpow : 0 < (1 / 2 : ℝ) ^ k₁ := by positivity
    linarith

/-- The counterexample `(counterA, counterB, 1 / 2)` satisfies Assumptions 1–4 simultaneously
with `c = 1`, `L_A = 1`, `L_b = 1`, `M = 2`. -/
theorem counter_assumptions_1_to_4 :
    HasRowNonDegeneracy counterA 1 ∧
    HasBoundedDerivatives counterA counterB 1 1 ∧
    HasUniformBounds counterA counterB 2 ∧
    IsValidStepSize (1 / 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact
      { c_pos := one_pos
        norm_rowVec_ge := fun i x ↦ (counter_rowVec_norm i x).ge }
  · refine
      { L_A_pos := one_pos
        L_b_pos := one_pos
        differentiableAt_A := fun _ ↦ differentiableAt_const _
        norm_fderiv_A_le := fun x ↦ by
          have hf : HasFDerivAt counterA
              (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ) x :=
            hasFDerivAt_const (1 : Matrix (Fin 2) (Fin 2) ℝ) x
          rw [hf.fderiv, norm_zero]
          exact zero_le_one
        differentiableAt_b := fun x ↦ ?_
        norm_fderiv_b_le := fun x ↦ ?_ }
    · have hcoord : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y.ofLp 0) (coordCLM 0) x :=
        (coordCLM 0).hasFDerivAt
      have hb0 : HasFDerivAt (fun y ↦ -(1 + counterGap (y.ofLp 0)))
          ((-∑' n : ℕ, counterTermDeriv n (x.ofLp 0)) • coordCLM 0) x := by
        have hcomp := (((hasDerivAt_counterGap (x.ofLp 0)).1.const_add 1).neg).comp_hasFDerivAt x
          hcoord
        refine hcomp.congr_fderiv ?_
        ext1 v
        rfl
      rw [differentiableAt_euclidean]
      intro i
      rcases fin2_cases_err i with rfl | rfl
      · exact hb0.differentiableAt
      · exact differentiableAt_const _
    · obtain ⟨hg_deriv, hg_norm⟩ := hasDerivAt_counterGap (x.ofLp 0)
      have hcoord : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y.ofLp 0) (coordCLM 0) x :=
        (coordCLM 0).hasFDerivAt
      set d0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
        (-∑' n : ℕ, counterTermDeriv n (x.ofLp 0)) • coordCLM 0
      have hb0 : HasFDerivAt (fun y ↦ -(1 + counterGap (y.ofLp 0))) d0 x := by
        have hcomp := ((hg_deriv.const_add 1).neg).comp_hasFDerivAt x hcoord
        refine hcomp.congr_fderiv ?_
        ext1 v
        rfl
      let b' : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
        ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap).comp
          (ContinuousLinearMap.pi ![d0, 0])
      have hb_fderiv : HasFDerivAt counterB b' x := by
        have hpi : HasFDerivAt (fun y ↦ ![-(1 + counterGap (y.ofLp 0)), (-1 : ℝ)])
            (ContinuousLinearMap.pi ![d0, 0]) x := by
          rw [hasFDerivAt_pi]
          intro i
          rcases fin2_cases_err i with rfl | rfl
          · simpa using hb0
          · simpa using hasFDerivAt_const (-1 : ℝ) x
        exact ((PiLp.continuousLinearEquiv 2 ℝ
          (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap.hasFDerivAt).comp x hpi
      rw [hb_fderiv.fderiv]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
      have hbv : b' v = WithLp.toLp 2 ![d0 v, 0] := by
        ext i
        rcases fin2_cases_err i with rfl | rfl <;> simp [b']
      rw [one_mul, hbv]
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
        sq_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      have hd0 : |d0 v| ≤ ‖v‖ := by
        calc |d0 v|
            = |∑' n : ℕ, counterTermDeriv n (x.ofLp 0)| * |v.ofLp 0| := by
              simp [d0, abs_mul]
          _ ≤ 1 * ‖v‖ := mul_le_mul hg_norm (PiLp.norm_apply_le v 0) (abs_nonneg _) zero_le_one
          _ = ‖v‖ := one_mul _
      have hd0_sq : (d0 v) ^ 2 ≤ ‖v‖ ^ 2 := by
        rw [← sq_abs (d0 v)]
        exact pow_le_pow_left₀ (abs_nonneg _) hd0 2
      exact hd0_sq
  · refine
      { M_pos := two_pos
        norm_A_le := fun x ↦ by
          rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
          refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
          simp only [counterA, Fin.sum_univ_two, Real.rpow_two, Matrix.one_apply_eq,
            Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
            Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]
          norm_num
        norm_b_le := fun x ↦ by
          refine (sq_le_sq₀ (norm_nonneg _) zero_le_two).mp ?_
          rw [counterB, EuclideanSpace.norm_sq_eq]
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
            sq_abs, neg_sq, one_pow]
          have hg0 : 0 ≤ counterGap (x.ofLp 0) := counterGap_nonneg _
          have hg4 : counterGap (x.ofLp 0) ≤ 1 / 4 := counterGap_le_quarter _
          nlinarith }
  · exact
      { delta_pos := by norm_num
        delta_lt_two := by norm_num }

/-- The counterexample `(counterA, counterB, 1 / 2)` satisfies **literal** Assumption 5
(`HasOpenNonVanishingTieEvents`): for every $\omega$, $k$, $i \ne j$, neither the tie residual
difference nor the single-row residual vanishes identically on any nonempty open set $U \subseteq
\mathbb{R}^1$. -/
theorem counter_literal_assumption_5 :
    HasOpenNonVanishingTieEvents counterA counterB (1 / 2) where
  not_identically_zero_tie := by
    intro ω k i j hij U hU_open hU_ne
    obtain ⟨x₀, hx₀⟩ := hU_ne
    have hcont : Continuous fun t : ℝ ↦
        (WithLp.toLp 2 fun _ : Fin 1 ↦ t : EuclideanSpace ℝ (Fin 1)) :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm.continuous.comp
        (continuous_pi fun _ ↦ continuous_id)
    have hV_open : IsOpen ((fun t : ℝ ↦
        (WithLp.toLp 2 fun _ : Fin 1 ↦ t : EuclideanSpace ℝ (Fin 1))) ⁻¹' U) :=
      hU_open.preimage hcont
    have hx₀_mem : x₀.ofLp 0 ∈
        (fun t : ℝ ↦ (WithLp.toLp 2 fun _ : Fin 1 ↦ t : EuclideanSpace ℝ (Fin 1))) ⁻¹' U := by
      have heq : (WithLp.toLp 2 fun _ : Fin 1 ↦ x₀.ofLp 0) = x₀ := by
        ext ⟨idx, hidx⟩
        have h0 : idx = 0 := by omega
        subst h0
        rfl
      simpa [Set.mem_preimage, heq] using hx₀
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV_open (x₀.ofLp 0) hx₀_mem
    obtain ⟨q, hq_lt, hq_gt⟩ := exists_rat_btwn (by linarith : x₀.ofLp 0 - ε < x₀.ofLp 0 + ε)
    have hq_ball : (q : ℝ) ∈ Metric.ball (x₀.ofLp 0) ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith
    let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (q : ℝ)
    have hxU : x ∈ U := hball hq_ball
    refine ⟨x, hxU, ?_⟩
    obtain ⟨k₀, k₁, hk₀, hk₁⟩ := counter_iter_formula ω x k
    have hmul := counterA_mulVec x (paramSkmIter counterA counterB (1 / 2) ω k x)
    have hB := counterB_apply x
    have hr0 : constraintResidual (counterA x) (counterB x)
        (paramSkmIter counterA counterB (1 / 2) ω k x) 0 =
        (1 / 2 : ℝ) ^ k₀ * (1 + counterGap (q : ℝ)) := by
      rw [constraintResidual_def, inner_rowVec_eq_mulVec, hmul.1, hB.1, hk₀]
      have hx0 : x.ofLp 0 = (q : ℝ) := rfl
      rw [hx0]
      ring
    have hr1 : constraintResidual (counterA x) (counterB x)
        (paramSkmIter counterA counterB (1 / 2) ω k x) 1 = (1 / 2 : ℝ) ^ k₁ := by
      rw [constraintResidual_def, inner_rowVec_eq_mulVec, hmul.2, hB.2, hk₁]
      ring
    have hg_pos : 0 < counterGap (q : ℝ) := counterGap_pos_at_rat q
    have hg_le : counterGap (q : ℝ) ≤ 1 / 4 := counterGap_le_quarter (q : ℝ)
    have hne : (1 / 2 : ℝ) ^ k₀ * (1 + counterGap (q : ℝ)) ≠ (1 / 2 : ℝ) ^ k₁ := by
      rcases lt_trichotomy k₀ k₁ with hlt | heq | hgt
      · have hle_step : k₀ + 1 ≤ k₁ := hlt
        have hpow_le : (1 / 2 : ℝ) ^ k₁ ≤ (1 / 2 : ℝ) ^ (k₀ + 1) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hle_step
        have h12 : (1 / 2 : ℝ) ^ (k₀ + 1) = (1 / 2 : ℝ) ^ k₀ * (1 / 2) := by rw [pow_succ]
        have hk0_pos : 0 < (1 / 2 : ℝ) ^ k₀ := by positivity
        have hgt_low : (1 / 2 : ℝ) ^ k₀ * (1 / 2) < (1 / 2 : ℝ) ^ k₀ * (1 + counterGap (q : ℝ)) :=
          by nlinarith
        linarith
      · subst heq
        have hk0_pos : 0 < (1 / 2 : ℝ) ^ k₀ := by positivity
        nlinarith
      · have hle_step : k₁ + 1 ≤ k₀ := hgt
        have hpow_le : (1 / 2 : ℝ) ^ k₀ ≤ (1 / 2 : ℝ) ^ (k₁ + 1) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hle_step
        have h12 : (1 / 2 : ℝ) ^ (k₁ + 1) = (1 / 2 : ℝ) ^ k₁ * (1 / 2) := by rw [pow_succ]
        have hk1_pos : 0 < (1 / 2 : ℝ) ^ k₁ := by positivity
        have h54 : (1 / 2 : ℝ) ^ k₀ * (1 + counterGap (q : ℝ)) ≤
            (1 / 2 : ℝ) ^ k₁ * (1 / 2) * (5 / 4) := by
          nlinarith
        linarith
    rcases fin2_cases_err i with rfl | rfl <;>
      rcases fin2_cases_err j with rfl | rfl
    · exact (hij rfl).elim
    · rw [hr0, hr1]; exact hne
    · rw [hr0, hr1]; exact hne.symm
    · exact (hij rfl).elim
  not_identically_zero_boundary := fun ω k i U _ hU_ne ↦ by
    obtain ⟨x, hx⟩ := hU_ne
    exact ⟨x, hx, (counter_residual_pos ω k x i).ne'⟩

/-- For $\omega \equiv \{0, 1\}$ and step $k = 0$, the tie event $T_0(\omega)$ contains the closed
nowhere-dense set $\{x \in \mathbb{R}^1 : x_0 \in [0, 1] \setminus \bigcup_n B(q_n, r_n)\}$,
whose Lebesgue measure is at least $1 / 2 > 0$. -/
theorem counter_tieEventAt_volume_pos :
    ENNReal.ofReal (1 / 2) ≤
      volume (tieEventAt counterA counterB (1 / 2) (fun _ ↦ Finset.univ) 0) ∧
    volume (tieEventAt counterA counterB (1 / 2) (fun _ ↦ Finset.univ) 0) ≠ 0 := by
  let U1 : Set ℝ := ⋃ n : ℕ, Metric.ball (enumRat n) (counterRadius n)
  let S1 : Set ℝ := Set.Icc (0 : ℝ) 1 \ U1
  let S : Set (EuclideanSpace ℝ (Fin 1)) := {x | x.ofLp 0 ∈ S1}
  have hS_sub : S ⊆ tieEventAt counterA counterB (1 / 2) (fun _ ↦ Finset.univ) 0 := by
    intro x hx
    refine ⟨0, Finset.mem_univ _, 1, Finset.mem_univ _, by decide, ?_⟩
    have hg0 : counterGap (x.ofLp 0) = 0 := counterGap_eq_zero_of_not_mem hx.2
    have hmul := counterA_mulVec x
      (paramSkmIter counterA counterB (1 / 2) (fun _ ↦ Finset.univ) 0 x)
    have hB := counterB_apply x
    rw [paramSkmIter_zero] at hmul ⊢
    rw [constraintResidual_def, inner_rowVec_eq_mulVec, hmul.1, hB.1, hg0,
      constraintResidual_def, inner_rowVec_eq_mulVec, hmul.2, hB.2]
    simp
  have hU1_vol : volume U1 ≤ ENNReal.ofReal (1 / 2) := by
    have hsum_ball : ∑' n : ℕ, volume (Metric.ball (enumRat n) (counterRadius n)) =
        ENNReal.ofReal (1 / 2) := by
      have hterm : ∀ n : ℕ,
          volume (Metric.ball (enumRat n) (counterRadius n)) =
            ENNReal.ofReal (((2 : ℝ)⁻¹) ^ (n + 2)) := by
        intro n
        rw [Real.volume_ball]
        congr 1
        unfold counterRadius
        rw [pow_succ']
        ring
      simp_rw [hterm]
      have hsumm : Summable fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ (n + 2) := by
        have hgeom : Summable fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ n :=
          summable_geometric_of_lt_one (by norm_num) (by norm_num)
        have hmul : Summable fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ n * ((2 : ℝ)⁻¹) ^ 2 :=
          hgeom.mul_right (((2 : ℝ)⁻¹) ^ 2)
        refine hmul.congr fun n ↦ ?_
        rw [pow_add]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsumm]
      congr 1
      have hgeom : ∑' n : ℕ, ((2 : ℝ)⁻¹) ^ n = (1 - (2 : ℝ)⁻¹)⁻¹ :=
        tsum_geometric_of_lt_one (by norm_num) (by norm_num)
      calc ∑' n : ℕ, ((2 : ℝ)⁻¹) ^ (n + 2)
          = (∑' n : ℕ, ((2 : ℝ)⁻¹) ^ n) * ((2 : ℝ)⁻¹) ^ 2 := by
            rw [← tsum_mul_right]
            refine tsum_congr fun n ↦ ?_
            rw [pow_add]
        _ = (1 - (2 : ℝ)⁻¹)⁻¹ * ((2 : ℝ)⁻¹) ^ 2 := by rw [hgeom]
        _ = 1 / 2 := by norm_num
    exact (measure_iUnion_le _).trans hsum_ball.le
  have hU1_meas : MeasurableSet U1 :=
    MeasurableSet.iUnion fun n ↦ measurableSet_ball
  have hIcc_le : volume (Set.Icc (0 : ℝ) 1) ≤ volume S1 + volume U1 := by
    have hsub1 : Set.Icc (0 : ℝ) 1 ⊆ S1 ∪ U1 := fun t ht ↦ by
      by_cases hmem : t ∈ U1
      · exact Or.inr hmem
      · exact Or.inl ⟨ht, hmem⟩
    exact (measure_mono hsub1).trans (measure_union_le S1 U1)
  have hS1_ge : ENNReal.ofReal (1 / 2) ≤ volume S1 := by
    have h12 : ENNReal.ofReal 1 = ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    have hsub_le : volume (Set.Icc (0 : ℝ) 1) ≤ volume S1 + ENNReal.ofReal (1 / 2) :=
      hIcc_le.trans (add_le_add le_rfl hU1_vol)
    rw [Real.volume_Icc, sub_zero, h12] at hsub_le
    exact ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top hsub_le
  have hpres : volume S = volume S1 := by
    have hmp1 : MeasurePreserving (@WithLp.toLp 2 (Fin 1 → ℝ)) :=
      PiLp.volume_preserving_toLp (Fin 1)
    have hmp2 : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ) :=
      volume_preserving_funUnique (Fin 1) ℝ
    have hmeasS : MeasurableSet S := by
      have hmeasS1 : MeasurableSet S1 := measurableSet_Icc.diff hU1_meas
      have hcont0 : Continuous fun x : EuclideanSpace ℝ (Fin 1) ↦ x.ofLp 0 :=
        (continuous_apply 0).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 1 ↦ ℝ))
      exact hmeasS1.preimage hcont0.measurable
    have hmeasS1 : MeasurableSet S1 := measurableSet_Icc.diff hU1_meas
    have hpre : (@WithLp.toLp 2 (Fin 1 → ℝ)) ⁻¹' S =
        (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' S1 := by
      ext f
      rfl
    rw [← hmp1.measure_preimage hmeasS.nullMeasurableSet, hpre,
      hmp2.measure_preimage hmeasS1.nullMeasurableSet]
  have hvol_ge : ENNReal.ofReal (1 / 2) ≤
      volume (tieEventAt counterA counterB (1 / 2) (fun _ ↦ Finset.univ) 0) :=
    hS1_ge.trans (hpres.ge.trans (measure_mono hS_sub))
  have hpos : (0 : ENNReal) < ENNReal.ofReal (1 / 2) := ENNReal.ofReal_pos.mpr (by norm_num)
  exact ⟨hvol_ge, (lt_of_lt_of_le hpos hvol_ge).ne'⟩

/-- Formal refutation of Lemma 3 (`volume (tieEventAt A b δ ω k) = 0`) under Assumptions 1–4 and
literal Assumption 5 (`HasOpenNonVanishingTieEvents`): even for $n_{\mathrm{in}} = 1$, $p = m = 2$,
Assumptions 1–4 plus `HasOpenNonVanishingTieEvents` do not force `tieEventAt` to be
Lebesgue-null. -/
theorem not_lemma3_from_literal_assumptions :
    ¬ (∀ (A : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 2) (Fin 2) ℝ)
        (b : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2))
        (δ c L_A L_b M : ℝ),
        HasRowNonDegeneracy A c →
        HasBoundedDerivatives A b L_A L_b →
        HasUniformBounds A b M →
        IsValidStepSize δ →
        HasOpenNonVanishingTieEvents A b δ →
        ∀ (ω : ℕ → Finset (Fin 2)) (k : ℕ), volume (tieEventAt A b δ ω k) = 0) := by
  intro hclaim
  obtain ⟨h1, h2, h3, h4⟩ := counter_assumptions_1_to_4
  exact counter_tieEventAt_volume_pos.2
    (hclaim counterA counterB (1 / 2) 1 1 1 2 h1 h2 h3 h4 counter_literal_assumption_5
      (fun _ ↦ Finset.univ) 0)

end ErrataCounterexample

end Papers.arxiv_2512_10461
