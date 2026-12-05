module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksandr V. Maslyuchenko, Ziemowit M.
   Wójcicki, "Centered Takagi--van der Waerden functions and their Lipschitz derivatives",
   arXiv:2504.06931 (v1), https://arxiv.org/abs/2504.06931v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_06931.CenteredTW
public import Papers.arxiv_2504_06931.Preliminaries

/-!
# Solution of the $L$–$\mathbb{L}$-Problem via Centered Takagi–van der Waerden Functions

This module formalizes under standard Lean axioms the solution of the $L$–$\mathbb{L}$-problem
on arbitrary metric spaces using centered Takagi–van der Waerden functions of monotone type.

Given a metric space $X$ and a subset $A \subseteq X$:
- First, for any closed subset $A \subseteq X$ and any centered Takagi–van der Waerden function
  $f \colon X \to \mathbb{R}$ of type $(a, b, c)$ with $1 < b < a$ and $0 < c$, every exterior
  point $x \in X \setminus A$ admits an index $n_0 \in \mathbb{N}$ such that
  $x \notin \overline{G_{n_0}}$ and $\mathbb{L}\mathrm{ip}\, f(x) \le b^{n_0} / (b - 1) < \infty$
  (`exists_nat_localLipDeriv_le_of_notMem`, `localLipDeriv_lt_top_of_notMem`), yielding the
  inclusion $\mathbb{L}^\infty(f) \subseteq A$ (`localLipInfSet_subset_of_isCenteredTW`).
- Second, when $A$ contains no isolated points of $X$ ($A \subseteq X^d$), $2 < b < a$, $1 \le c$,
  and $f$ is of monotone type $(a, b, c)$ centered at $A$, a two-case analysis according to whether
  $x \in \bigcup_{n \in \mathbb{N}} S_n$ or $x \notin \bigcup_{n \in \mathbb{N}} S_n$ produces
  punctured sequences converging to $x$ along which difference quotients diverge to $+\infty$,
  establishing $A \subseteq L^\infty(f)$ (`subset_bigLipInfSet_of_isMonotoneCenteredTW`) and hence
  $L^\infty(f) = \mathbb{L}^\infty(f) = A$
  (`bigLipInfSet_eq_and_localLipInfSet_eq_of_isMonotoneCenteredTW`).
- Combining this construction at parameters $(a, b, c) = (4, 3, 1)$ with the closedness and
  non-isolation of $\mathbb{L}^\infty(f)$ characterizes the simultaneous infinity sets
  $L^\infty(f) = \mathbb{L}^\infty(f)$ of continuous real-valued functions on $X$ as precisely the
  closed subsets $A \subseteq X$ without isolated points of $X$
  (`isClosed_and_subset_derivedSet_iff_exists_localLipInfSet_bigLipInfSet`), instantiated
  concretely on $[0, 1] \subseteq \mathbb{R}$
  (`exists_monotoneCenteredTW_bigLipInfSet_unitInterval`).

## Main declarations

- `Papers.arxiv_2504_06931.exists_nat_localLipDeriv_le_of_notMem`,
  `Papers.arxiv_2504_06931.localLipDeriv_lt_top_of_notMem`,
  `Papers.arxiv_2504_06931.localLipInfSet_subset_of_isCenteredTW`: exterior local Lipschitz
  finiteness and the inclusion $\mathbb{L}^\infty(f) \subseteq A$ for centered Takagi–van der
  Waerden functions.
- `Papers.arxiv_2504_06931.subset_bigLipInfSet_of_isMonotoneCenteredTW`,
  `Papers.arxiv_2504_06931.bigLipInfSet_eq_and_localLipInfSet_eq_of_isMonotoneCenteredTW`,
  `Papers.arxiv_2504_06931.bigLipInfSet_eq_localLipInfSet_of_isMonotoneCenteredTW`: divergence of
  $\mathrm{Lip}\, f$ on $A$ and equality $L^\infty(f) = \mathbb{L}^\infty(f) = A$ for monotone
  centered Takagi–van der Waerden functions with $a > b > 2$ and $c \ge 1$.
- `Papers.arxiv_2504_06931.isClosed_and_subset_derivedSet_iff_exists_localLipInfSet_bigLipInfSet`:
  complete characterization of subsets $A \subseteq X$ of the form
  $\mathbb{L}^\infty(f) = L^\infty(f)$ for continuous $f \colon X \to \mathbb{R}$.
- `Papers.arxiv_2504_06931.derivedSet_univ_real`,
  `Papers.arxiv_2504_06931.exists_monotoneCenteredTW_bigLipInfSet_unitInterval`: concrete
  specialization on $\mathbb{R}$ for $A = [0, 1]$.

## Source correspondence

Formalizes Section 4 ("Solution of $L$-$\mathbb{L}$-problem", `centeredTW.tex`, lines 579–729) of
`arXiv:2504.06931v1`:
- Exterior local Lipschitz bound (lines 680–692): `exists_nat_localLipDeriv_le_of_notMem`,
  `localLipDeriv_lt_top_of_notMem`, `localLipInfSet_subset_of_isCenteredTW`.
- `\label{thm:first_problem}` (Theorem 4.1, lines 582–694):
  `subset_bigLipInfSet_of_isMonotoneCenteredTW`,
  `bigLipInfSet_eq_and_localLipInfSet_eq_of_isMonotoneCenteredTW`,
  `bigLipInfSet_eq_localLipInfSet_of_isMonotoneCenteredTW`.
- Theorem 4.2 (lines 700–720):
  `isClosed_and_subset_derivedSet_iff_exists_localLipInfSet_bigLipInfSet`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2504_06931

section MetricSpace

variable {X : Type*} [MetricSpace X]

/-! ### Exterior Local Lipschitz Bound for Centered Takagi–van der Waerden Functions -/

private lemma tendsto_const_div_pow_atTop_nhds_zero {a : ℝ} (ha : 1 < a) (C : ℝ) :
    Tendsto (fun n : ℕ ↦ C / a ^ n) atTop (𝓝 0) := by
  have ha_pos : 0 < a := zero_lt_one.trans ha
  have hinv_nonneg : 0 ≤ a⁻¹ := inv_nonneg.mpr ha_pos.le
  have hinv_lt : a⁻¹ < 1 := inv_lt_one_of_one_lt₀ ha
  have hpow : Tendsto (fun n : ℕ ↦ (a⁻¹) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hinv_nonneg hinv_lt
  have hmul : Tendsto (fun n : ℕ ↦ C * (a⁻¹) ^ n) atTop (𝓝 (C * 0)) := hpow.const_mul C
  rw [mul_zero] at hmul
  refine hmul.congr fun n ↦ ?_
  rw [div_eq_mul_inv, inv_pow]

private lemma exists_notMem_closure_twOpenBall_of_notMem {A : Set X} (hA : IsClosed A) {a : ℝ}
    (ha : 1 < a) (c : ℝ) {x : X} (hx : x ∉ A) :
    ∃ n₀ : ℕ, x ∉ closure (twOpenBall c a A n₀) := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hA.isOpen_compl x hx
  have hlim := tendsto_const_div_pow_atTop_nhds_zero ha c
  obtain ⟨n₀, hn₀⟩ := (hlim.eventually (gt_mem_nhds (half_pos hε))).exists
  refine ⟨n₀, fun hx_cl ↦ ?_⟩
  obtain ⟨u, huG, hux⟩ :=
    Metric.mem_closure_iff.mp hx_cl (ε / 2) (half_pos hε)
  obtain ⟨y, hyA, huy⟩ := mem_twOpenBall_iff.mp huG
  have hy_not_ball : y ∉ Metric.ball x ε := fun hy_b ↦ hball hy_b hyA
  have hε_le : ε ≤ dist y x := not_lt.mp (mt Metric.mem_ball.mpr hy_not_ball)
  have htri : dist y x ≤ dist u y + dist x u := by
    rw [dist_comm u y, dist_comm x u]
    exact dist_triangle y u x
  have hc_lt : c / a ^ n₀ < ε / 2 := hn₀
  linarith

/-- For a closed subset `A ⊆ X`, parameters `1 < b < a` and `0 < c`, any centered Takagi–van der
Waerden function `f` of type `(a, b, c)` centered at `A`, and any point `x ∉ A`, there exists
`n₀ : ℕ` with `x ∉ closure (twOpenBall c a A n₀)` and
`localLipDeriv f x ≤ ENNReal.ofReal (b ^ n₀ / (b - 1))`. -/
theorem exists_nat_localLipDeriv_le_of_notMem {A : Set X} (hA : IsClosed A) {a b c : ℝ}
    (hb : 1 < b) (hab : b < a) (hc : 0 < c) {f : X → ℝ} (hf : IsCenteredTW a b c A f)
    {x : X} (hx : x ∉ A) :
    ∃ n₀ : ℕ, x ∉ closure (twOpenBall c a A n₀) ∧
      localLipDeriv f x ≤ ENNReal.ofReal (b ^ n₀ / (b - 1)) := by
  rcases isCenteredTW_iff.mp hf with ⟨S, hS, rfl⟩
  have ha : 1 < a := hb.trans hab
  obtain ⟨n₀, hx_cl⟩ := exists_notMem_closure_twOpenBall_of_notMem hA ha c hx
  have heq : centeredTWFun a b c A S =ᶠ[𝓝 x] centeredTWPartialSum a b c A S n₀ := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx_cl] with u hu
    have huF : u ∈ twComplBall c a A n₀ := fun huG ↦ hu (subset_closure huG)
    exact centeredTWFun_eq_partialSum_of_mem_twComplBall hb.le hab hc hS huF
  have hlip := lipschitzWith_centeredTWPartialSum (a := a) (c := c) (A := A) (S := S) hb n₀
  have hle := localLipDeriv_le_of_eventuallyEq_lipschitzWith heq hlip
  exact ⟨n₀, hx_cl, hle.trans_eq ENNReal.ofReal_coe_nnreal.symm⟩

/-- Outside a closed centering set `A`, every centered Takagi–van der Waerden function of type
`(a, b, c)` with `1 < b < a` and `0 < c` has finite local Lipschitz derivative. -/
theorem localLipDeriv_lt_top_of_notMem {A : Set X} (hA : IsClosed A) {a b c : ℝ}
    (hb : 1 < b) (hab : b < a) (hc : 0 < c) {f : X → ℝ} (hf : IsCenteredTW a b c A f)
    {x : X} (hx : x ∉ A) :
    localLipDeriv f x < ⊤ := by
  obtain ⟨n₀, -, hle⟩ := exists_nat_localLipDeriv_le_of_notMem hA hb hab hc hf hx
  exact hle.trans_lt ENNReal.ofReal_lt_top

/-- For a closed subset `A ⊆ X` and any centered Takagi–van der Waerden function `f` of type
`(a, b, c)` with `1 < b < a` and `0 < c`, the local Lipschitz infinity set $\mathbb{L}^\infty(f)$
is contained in `A`. -/
theorem localLipInfSet_subset_of_isCenteredTW {A : Set X} (hA : IsClosed A) {a b c : ℝ}
    (hb : 1 < b) (hab : b < a) (hc : 0 < c) {f : X → ℝ} (hf : IsCenteredTW a b c A f) :
    localLipInfSet f ⊆ A := by
  intro x hx
  by_contra hxA
  exact (localLipDeriv_lt_top_of_notMem hA hb hab hc hf hxA).ne (mem_localLipInfSet_iff.mp hx)

/-! ### Divergence of $\mathrm{Lip}\, f$ on $A$ and Solution of the $L$–$\mathbb{L}$-Problem -/

private lemma exists_mem_ball_ne_of_mem_derivedSet_univ {x : X}
    (hx : x ∈ derivedSet (Set.univ : Set X)) {r : ℝ} (hr : 0 < r) :
    ∃ u : X, u ∈ Metric.ball x r ∧ u ≠ x := by
  rw [mem_derivedSet, accPt_iff_nhds] at hx
  obtain ⟨u, ⟨hu_ball, -⟩, hu_ne⟩ := hx (Metric.ball x r) (Metric.ball_mem_nhds x hr)
  exact ⟨u, hu_ball, hu_ne⟩

private lemma infDist_twNodeSet_eq_dist_of_mem_S {A : Set X} {a c : ℝ} (ha : 0 < a) (hc : 1 ≤ c)
    {S : ℕ → Set X} (hS : IsCenteredTWSeq a c A S) {n : ℕ} {x u : X} (hxA : x ∈ A)
    (hxS : x ∈ S n) (hu : dist u x < 1 / (2 * a ^ n)) :
    Metric.infDist u (twNodeSet c a A S n) = dist u x := by
  have hxT : x ∈ twNodeSet c a A S n := subset_twNodeSet_right c a A S n hxS
  refine le_antisymm (Metric.infDist_le_dist_of_mem hxT) ?_
  refine (Metric.le_infDist ⟨x, hxT⟩).mpr fun t ht ↦ ?_
  by_cases htx : t = x
  · rw [htx]
  · have han_pos : 0 < a ^ n := pow_pos ha n
    have hsep : 1 / a ^ n ≤ dist t x := by
      rcases mem_twNodeSet_iff.mp ht with htF | htS
      · have hc_le : 1 / a ^ n ≤ c / a ^ n := div_le_div_of_nonneg_right hc han_pos.le
        exact hc_le.trans (le_dist_of_mem_twComplBall hxA htF)
      · exact (hS n).isSeparatedBy htS hxS htx
    have htri : dist t x ≤ dist u t + dist u x := by
      rw [dist_comm u t]
      exact dist_triangle t u x
    have hhalf : 1 / (2 * a ^ n) + 1 / (2 * a ^ n) = 1 / a ^ n := by
      have han_ne : a ^ n ≠ 0 := han_pos.ne'
      field_simp
      ring
    linarith

private lemma bigLipDeriv_eq_top_of_mem_iUnion {A : Set X} {a b c : ℝ} (hb : 2 < b)
    (hab : b < a) (hc : 1 ≤ c) {S : ℕ → Set X} (hSmono : IsMonotoneCenteredTWSeq a c A S)
    {x : X} (hxA : x ∈ A) (hx_der : x ∈ derivedSet (Set.univ : Set X))
    (hxU : x ∈ ⋃ n : ℕ, S n) :
    bigLipDeriv (centeredTWFun a b c A S) x = ⊤ := by
  have hS : IsCenteredTWSeq a c A S := hSmono.isCenteredTWSeq
  have hmono : Monotone (twNodeSet c a A S) := hSmono.monotone
  have hb1 : 1 < b := by linarith
  have ha1 : 1 < a := hb1.trans hab
  have ha0 : 0 < a := zero_lt_one.trans ha1
  have hc0 : 0 < c := zero_lt_one.trans_le hc
  obtain ⟨n₀, hxn₀⟩ := Set.mem_iUnion.mp hxU
  have hex : ∀ n : ℕ, ∃ u : X, u ∈ Metric.ball x (1 / (2 * a ^ n)) ∧ u ≠ x := fun n ↦
    exists_mem_ball_ne_of_mem_derivedSet_univ hx_der
      (one_div_pos.mpr (mul_pos zero_lt_two (pow_pos ha0 n)))
  choose u hu_ball hu_ne using hex
  have hu_dist : ∀ n : ℕ, dist (u n) x < 1 / (2 * a ^ n) := fun n ↦
    Metric.mem_ball.mp (hu_ball n)
  have hu_lim : Tendsto u atTop (𝓝 x) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hmaj : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) / a ^ n) atTop (𝓝 0) :=
      tendsto_const_div_pow_atTop_nhds_zero ha1 (1 / 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmaj
      (fun n ↦ dist_nonneg) fun n ↦ ?_
    have heq : 1 / (2 * a ^ n) = (1 / 2 : ℝ) / a ^ n := by ring
    exact (hu_dist n).le.trans_eq heq
  have hquot_ge : ∀ᶠ n in atTop,
      (b - 2) / (b - 1) * b ^ n ≤
        |centeredTWFun a b c A S (u n) - centeredTWFun a b c A S x| / dist (u n) x := by
    filter_upwards [eventually_ge_atTop n₀] with n hn
    have hxTn₀ : x ∈ twNodeSet c a A S n₀ := subset_twNodeSet_right c a A S n₀ hxn₀
    have hxTn : x ∈ twNodeSet c a A S n := hmono hn hxTn₀
    have hxGn : x ∈ twOpenBall c a A n := subset_twOpenBall hc0 ha0 A n hxA
    have hxSn : x ∈ S n := by
      rw [← twNodeSet_inter_twOpenBall hS n]
      exact ⟨hxTn, hxGn⟩
    have hφu : Metric.infDist (u n) (twNodeSet c a A S n) = dist (u n) x :=
      infDist_twNodeSet_eq_dist_of_mem_S ha0 hc hS hxA hxSn (hu_dist n)
    have hrx : centeredTWRemainder a b c A S n x = 0 :=
      centeredTWRemainder_eq_zero_of_mem_twNodeSet hmono hxTn
    have hru : b ^ n * dist (u n) x ≤ centeredTWRemainder a b c A S n (u n) := by
      simpa only [hφu] using centeredTWRemainder_ge_term hb1.le hab hS n (u n)
    have hsn := abs_centeredTWPartialSum_sub_le (a := a) (c := c) (A := A) (S := S) hb1 n (u n) x
    have hsn_low : -((b ^ n / (b - 1)) * dist (u n) x) ≤
        centeredTWPartialSum a b c A S n (u n) - centeredTWPartialSum a b c A S n x :=
      neg_le_of_abs_le hsn
    have hf_diff :
        centeredTWFun a b c A S (u n) - centeredTWFun a b c A S x =
          (centeredTWPartialSum a b c A S n (u n) - centeredTWPartialSum a b c A S n x) +
            centeredTWRemainder a b c A S n (u n) := by
      rw [centeredTWFun_eq_partialSum_add_remainder hb1.le hab hS n (u n),
        centeredTWFun_eq_partialSum_add_remainder hb1.le hab hS n x, hrx, add_zero]
      ring
    have halg :
        b ^ n * dist (u n) x - (b ^ n / (b - 1)) * dist (u n) x =
          ((b - 2) / (b - 1) * b ^ n) * dist (u n) x := by
      have hb_sub : b - 1 ≠ 0 := sub_ne_zero.mpr hb1.ne'
      field_simp
      ring
    have hlow : ((b - 2) / (b - 1) * b ^ n) * dist (u n) x ≤
        |centeredTWFun a b c A S (u n) - centeredTWFun a b c A S x| := by
      refine (le_abs_self _).trans' ?_
      rw [hf_diff, ← halg]
      linarith
    exact (le_div_iff₀ (dist_pos.mpr (hu_ne n))).mpr hlow
  have hdiv : Tendsto (fun n : ℕ ↦ (b - 2) / (b - 1) * b ^ n) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (div_pos (sub_pos.mpr hb) (sub_pos.mpr hb1))
      (tendsto_pow_atTop_atTop_of_one_lt hb1)
  exact bigLipDeriv_eq_top_of_tendsto (Eventually.of_forall hu_ne) hu_lim
    (tendsto_atTop_mono' atTop hquot_ge hdiv)

private lemma bigLipDeriv_eq_top_of_notMem_iUnion {A : Set X} {a b c : ℝ} (hb : 2 < b)
    (hab : b < a) (hc : 0 < c) {S : ℕ → Set X} (hSmono : IsMonotoneCenteredTWSeq a c A S)
    {x : X} (hxA : x ∈ A) (hxU : x ∉ ⋃ n : ℕ, S n) :
    bigLipDeriv (centeredTWFun a b c A S) x = ⊤ := by
  have hS : IsCenteredTWSeq a c A S := hSmono.isCenteredTWSeq
  have hmono : Monotone (twNodeSet c a A S) := hSmono.monotone
  have hb1 : 1 < b := by linarith
  have hb0 : 0 < b := by linarith
  have ha1 : 1 < a := hb1.trans hab
  have ha0 : 0 < a := zero_lt_one.trans ha1
  let _ : Nonempty X := ⟨x⟩
  have hxnotT : ∀ n : ℕ, x ∉ twNodeSet c a A S n := by
    intro n hxTn
    rcases mem_twNodeSet_iff.mp hxTn with hxF | hxS
    · exact hxF (subset_twOpenBall hc ha0 A n hxA)
    · exact hxU (Set.mem_iUnion.mpr ⟨n, hxS⟩)
  have hφ_pos : ∀ n : ℕ, 0 < Metric.infDist x (twNodeSet c a A S n) := by
    intro n
    have hTcl : IsClosed (twNodeSet c a A S n) := isClosed_twNodeSet ha0 hS n
    have hTne : (twNodeSet c a A S n).Nonempty := twNodeSet_nonempty ha0 hS n
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hTcl.isOpen_compl x (hxnotT n)
    have hε_le : ε ≤ Metric.infDist x (twNodeSet c a A S n) :=
      (Metric.le_infDist hTne).mpr fun y hy ↦ by
        have hyb : y ∉ Metric.ball x ε := fun hb_mem ↦ hball hb_mem hy
        rw [Metric.mem_ball, dist_comm] at hyb
        exact not_lt.mp hyb
    exact hε.trans_le hε_le
  have hex : ∀ n : ℕ, ∃ t ∈ twNodeSet c a A S n,
      dist t x < (b / 2) * Metric.infDist x (twNodeSet c a A S n) := by
    intro n
    have hTne : (twNodeSet c a A S n).Nonempty := twNodeSet_nonempty ha0 hS n
    have hlt : Metric.infDist x (twNodeSet c a A S n) <
        (b / 2) * Metric.infDist x (twNodeSet c a A S n) := by
      nlinarith [hφ_pos n]
    obtain ⟨t, ht, hxt⟩ := (Metric.infDist_lt_iff hTne).mp hlt
    rw [dist_comm] at hxt
    exact ⟨t, ht, hxt⟩
  choose t ht_mem ht_dist using hex
  have ht_ne : ∀ n : ℕ, t n ≠ x := fun n h ↦ hxnotT n (h ▸ ht_mem n)
  have ht_lim : Tendsto t atTop (𝓝 x) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hmaj : Tendsto (fun n : ℕ ↦ (b / 2) / a ^ n) atTop (𝓝 0) :=
      tendsto_const_div_pow_atTop_nhds_zero ha1 (b / 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmaj
      (fun n ↦ dist_nonneg) fun n ↦ ?_
    have hφ_lt : Metric.infDist x (twNodeSet c a A S n) < 1 / a ^ n :=
      infDist_twNodeSet_lt ha0 hS n x
    have hmul : (b / 2) * Metric.infDist x (twNodeSet c a A S n) < (b / 2) * (1 / a ^ n) :=
      mul_lt_mul_of_pos_left hφ_lt (by linarith)
    have heq : (b / 2) * (1 / a ^ n) = (b / 2) / a ^ n := by ring
    exact (ht_dist n).le.trans (hmul.le.trans_eq heq)
  have hquot_ge : ∀ n : ℕ,
      (b - 2) / (b * (b - 1)) * b ^ n ≤
        |centeredTWFun a b c A S (t n) - centeredTWFun a b c A S x| / dist (t n) x := by
    intro n
    have hrt : centeredTWRemainder a b c A S n (t n) = 0 :=
      centeredTWRemainder_eq_zero_of_mem_twNodeSet hmono (ht_mem n)
    have hφ_ge : (2 / b) * dist (t n) x ≤ Metric.infDist x (twNodeSet c a A S n) := by
      have hmul := mul_le_mul_of_nonneg_left (ht_dist n).le (by positivity : 0 ≤ 2 / b)
      have hid : (2 / b) * ((b / 2) * Metric.infDist x (twNodeSet c a A S n)) =
          Metric.infDist x (twNodeSet c a A S n) := by
        field_simp [hb0.ne']
      exact hmul.trans_eq hid
    have hrx : b ^ n * ((2 / b) * dist (t n) x) ≤ centeredTWRemainder a b c A S n x :=
      (mul_le_mul_of_nonneg_left hφ_ge (pow_nonneg hb0.le n)).trans
        (centeredTWRemainder_ge_term hb1.le hab hS n x)
    have hsn :
        |centeredTWPartialSum a b c A S n x - centeredTWPartialSum a b c A S n (t n)| ≤
          (b ^ n / (b - 1)) * dist (t n) x := by
      simpa only [dist_comm x (t n)] using
        abs_centeredTWPartialSum_sub_le (a := a) (c := c) (A := A) (S := S) hb1 n x (t n)
    have hsn_low : -((b ^ n / (b - 1)) * dist (t n) x) ≤
        centeredTWPartialSum a b c A S n x - centeredTWPartialSum a b c A S n (t n) :=
      neg_le_of_abs_le hsn
    have hf_diff :
        centeredTWFun a b c A S x - centeredTWFun a b c A S (t n) =
          (centeredTWPartialSum a b c A S n x - centeredTWPartialSum a b c A S n (t n)) +
            centeredTWRemainder a b c A S n x := by
      rw [centeredTWFun_eq_partialSum_add_remainder hb1.le hab hS n x,
        centeredTWFun_eq_partialSum_add_remainder hb1.le hab hS n (t n), hrt, add_zero]
      ring
    have halg :
        b ^ n * ((2 / b) * dist (t n) x) - (b ^ n / (b - 1)) * dist (t n) x =
          ((b - 2) / (b * (b - 1)) * b ^ n) * dist (t n) x := by
      have hb_ne : b ≠ 0 := hb0.ne'
      have hb_sub : b - 1 ≠ 0 := sub_ne_zero.mpr hb1.ne'
      field_simp
      ring
    have hlow : ((b - 2) / (b * (b - 1)) * b ^ n) * dist (t n) x ≤
        |centeredTWFun a b c A S (t n) - centeredTWFun a b c A S x| := by
      rw [abs_sub_comm]
      refine (le_abs_self _).trans' ?_
      rw [hf_diff, ← halg]
      linarith
    exact (le_div_iff₀ (dist_pos.mpr (ht_ne n))).mpr hlow
  have hc_pos : 0 < (b - 2) / (b * (b - 1)) :=
    div_pos (sub_pos.mpr hb) (mul_pos hb0 (sub_pos.mpr hb1))
  have hdiv : Tendsto (fun n : ℕ ↦ (b - 2) / (b * (b - 1)) * b ^ n) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hc_pos (tendsto_pow_atTop_atTop_of_one_lt hb1)
  exact bigLipDeriv_eq_top_of_tendsto (Eventually.of_forall ht_ne) ht_lim
    (tendsto_atTop_mono hquot_ge hdiv)

/-- If `A ⊆ derivedSet Set.univ` contains no isolated points of `X`, `2 < b < a`, `1 ≤ c`, and `f`
is a centered Takagi–van der Waerden function of monotone type `(a, b, c)` centered at `A`, then
`A ⊆ bigLipInfSet f`. -/
theorem subset_bigLipInfSet_of_isMonotoneCenteredTW {A : Set X}
    (hA_noniso : A ⊆ derivedSet (Set.univ : Set X)) {a b c : ℝ} (hb : 2 < b) (hab : b < a)
    (hc : 1 ≤ c) {f : X → ℝ} (hf : IsMonotoneCenteredTW a b c A f) :
    A ⊆ bigLipInfSet f := by
  rcases isMonotoneCenteredTW_iff.mp hf with ⟨S, hSmono, rfl⟩
  intro x hxA
  rw [mem_bigLipInfSet_iff]
  by_cases hxU : x ∈ ⋃ n : ℕ, S n
  · exact bigLipDeriv_eq_top_of_mem_iUnion hb hab hc hSmono hxA (hA_noniso hxA) hxU
  · exact bigLipDeriv_eq_top_of_notMem_iUnion hb hab (zero_lt_one.trans_le hc) hSmono hxA hxU

/-- For any closed subset `A ⊆ derivedSet Set.univ` of a metric space `X`, parameters `2 < b < a`
and `1 ≤ c`, and any centered Takagi–van der Waerden function `f` of monotone type `(a, b, c)`
centered at `A`, both $L^\infty(f) = A$ and $\mathbb{L}^\infty(f) = A$ hold. -/
theorem bigLipInfSet_eq_and_localLipInfSet_eq_of_isMonotoneCenteredTW {A : Set X}
    (hA_closed : IsClosed A) (hA_noniso : A ⊆ derivedSet (Set.univ : Set X)) {a b c : ℝ}
    (hb : 2 < b) (hab : b < a) (hc : 1 ≤ c) {f : X → ℝ}
    (hf : IsMonotoneCenteredTW a b c A f) :
    bigLipInfSet f = A ∧ localLipInfSet f = A := by
  have hsub_big : A ⊆ bigLipInfSet f :=
    subset_bigLipInfSet_of_isMonotoneCenteredTW hA_noniso hb hab hc hf
  have hbig_loc : bigLipInfSet f ⊆ localLipInfSet f := bigLipInfSet_subset_localLipInfSet f
  have hloc_sub : localLipInfSet f ⊆ A :=
    localLipInfSet_subset_of_isCenteredTW hA_closed (by linarith) hab (zero_lt_one.trans_le hc)
      hf.isCenteredTW
  exact ⟨Subset.antisymm (hbig_loc.trans hloc_sub) hsub_big,
    Subset.antisymm hloc_sub (hsub_big.trans hbig_loc)⟩

/-- Under the hypotheses of `bigLipInfSet_eq_and_localLipInfSet_eq_of_isMonotoneCenteredTW`, the big
and local Lipschitz infinity sets of `f` coincide. -/
theorem bigLipInfSet_eq_localLipInfSet_of_isMonotoneCenteredTW {A : Set X}
    (hA_closed : IsClosed A) (hA_noniso : A ⊆ derivedSet (Set.univ : Set X)) {a b c : ℝ}
    (hb : 2 < b) (hab : b < a) (hc : 1 ≤ c) {f : X → ℝ}
    (hf : IsMonotoneCenteredTW a b c A f) :
    bigLipInfSet f = localLipInfSet f := by
  obtain ⟨hbig, hloc⟩ :=
    bigLipInfSet_eq_and_localLipInfSet_eq_of_isMonotoneCenteredTW hA_closed hA_noniso hb hab hc hf
  exact hbig.trans hloc.symm

/-- Solution of the $L$–$\mathbb{L}$-problem: a subset `A` of a metric space `X` is closed and free
of isolated points of `X` if and only if there exists a continuous function `f : X → ℝ` with
$\mathbb{L}^\infty(f) = L^\infty(f) = A$. -/
theorem isClosed_and_subset_derivedSet_iff_exists_localLipInfSet_bigLipInfSet (A : Set X) :
    (IsClosed A ∧ A ⊆ derivedSet (Set.univ : Set X)) ↔
      ∃ f : X → ℝ, Continuous f ∧ localLipInfSet f = A ∧ bigLipInfSet f = A := by
  constructor
  · rintro ⟨hA_closed, hA_noniso⟩
    obtain ⟨f, hf⟩ :=
      exists_isMonotoneCenteredTW (a := 4) (b := 3) (c := 1) (by norm_num) (by norm_num) A
    have hcont : Continuous f :=
      continuous_of_isCenteredTW (by norm_num) (by norm_num) hf.isCenteredTW
    obtain ⟨hbig, hloc⟩ :=
      bigLipInfSet_eq_and_localLipInfSet_eq_of_isMonotoneCenteredTW hA_closed hA_noniso
        (by norm_num) (by norm_num) (by norm_num) hf
    exact ⟨f, hcont, hloc, hbig⟩
  · rintro ⟨f, -, hloc, -⟩
    exact ⟨hloc ▸ isClosed_localLipInfSet f, hloc ▸ localLipInfSet_subset_derivedSet f⟩

end MetricSpace

/-! ### Concrete Specialization on $\mathbb{R}$ -/

section RealSpecialization

/-- Every real number is a non-isolated point of `ℝ`, so `derivedSet Set.univ = Set.univ`. -/
theorem derivedSet_univ_real :
    derivedSet (Set.univ : Set ℝ) = Set.univ := by
  refine Subset.antisymm (subset_univ _) fun x _ ↦ ?_
  rw [mem_derivedSet, accPt_iff_nhds]
  intro U hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨x + ε / 2, ⟨hball ?_, trivial⟩, by linarith⟩
  rw [Metric.mem_ball, Real.dist_eq]
  have hdiff : x + ε / 2 - x = ε / 2 := by ring
  rw [hdiff, abs_of_pos (half_pos hε)]
  linarith

/-- Concrete specialization on `ℝ`: there exists a continuous monotone centered Takagi–van der
Waerden function `f : ℝ → ℝ` of type `(4, 3, 1)` centered at `[0, 1]` whose big and local Lipschitz
infinity sets both equal `[0, 1]`. -/
theorem exists_monotoneCenteredTW_bigLipInfSet_unitInterval :
    ∃ f : ℝ → ℝ, IsMonotoneCenteredTW 4 3 1 (Set.Icc 0 1) f ∧
      Continuous f ∧ bigLipInfSet f = Set.Icc 0 1 ∧ localLipInfSet f = Set.Icc 0 1 := by
  obtain ⟨f, hf, hcont, -, -⟩ := exists_monotoneCenteredTW_unitInterval_real
  have hnoniso : Set.Icc (0 : ℝ) 1 ⊆ derivedSet (Set.univ : Set ℝ) := by
    rw [derivedSet_univ_real]
    exact subset_univ _
  obtain ⟨hbig, hloc⟩ :=
    bigLipInfSet_eq_and_localLipInfSet_eq_of_isMonotoneCenteredTW isClosed_Icc hnoniso
      (by norm_num) (by norm_num) (by norm_num) hf
  exact ⟨f, hf, hcont, hbig, hloc⟩

end RealSpecialization

end Papers.arxiv_2504_06931
