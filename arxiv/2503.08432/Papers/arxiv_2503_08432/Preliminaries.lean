module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nam Van Tran, "A
   forward-reflected-anchored-backward splitting algorithm with double inertial effects for
   solving non-monotone inclusion problems", arXiv:2503.08432, https://arxiv.org/abs/2503.08432.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.Cohypomonotone
public import PaperLib.Optimization.MonotoneOperator.Perturbation

import Mathlib.Data.Nat.Nth
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Preliminaries for Double-Inertial FRAB Splitting on Non-Monotone Inclusions

Algebraic inner-product identities, sequence convergence and boundedness criteria (Saejung–Yotkaew
and Maingé lemmas), and calculus of generalized ($\mu$-)monotone and maximally $\mu$-monotone
set-valued operators on real inner product and Hilbert spaces.

## Main declarations

- **Inner-product identities**: `inner_sub_eq_half_norm_sq`, `norm_affine_three_sq`,
  `norm_convex_comb_sq`.
- **Sequence lemmas**: `tendsto_zero_of_saejungYotkaew`, `saejungYotkaew_literal_counterexample`,
  `bddAbove_of_mainge_rec`.
- **Generalized monotonicity & maximal generalized monotonicity**: `IsGenMonotone`,
  `isGenMonotone_def`, `isGenMonotone_iff`, `isGenMonotone_iff_isSetHypomonotone`,
  `isGenMonotone_iff_isSetMonotone_sub_smul_id`, `IsMaximalGenMonotone`,
  `isMaximalGenMonotone_def`, `isMaximalGenMonotone_iff`,
  `isMaximalGenMonotone_iff_isMaximalMonotone_sub_smul_id`,
  `isAtMostSingleValued_setResolvent_of_isGenMonotone`,
  `hasSingleValuedResolvent_of_isMaximalGenMonotone`,
  `IsMaximalGenMonotone.eq_resolvent_iff_mem`, `IsMaximalGenMonotone.sub_resolvent_mem`,
  `operatorRange_setResolvent_eq_effectiveDomain`, `isMaximalGenMonotone_add_ofFun`,
  `isMaximalGenMonotone_iff_maximally_related`.

## Source correspondence

Formalizes Section 2 of `main.tex`
(`arXiv:2503.08432`):
- Lemma 2.1: `norm_affine_three_sq`,
  `inner_sub_eq_half_norm_sq`, `norm_convex_comb_sq`.
- Lemma 2.2: `tendsto_zero_of_saejungYotkaew` (repaired statement) and
  `saejungYotkaew_literal_counterexample` (disproof of the literal misprint in the source).
- Lemma 2.3: `bddAbove_of_mainge_rec`.
- Definitions 2.1–2.3: `IsGenMonotone`, `IsMaximalGenMonotone`, `LipschitzWith`.
- Lemma 2.4:
  `isAtMostSingleValued_setResolvent_of_isGenMonotone`,
  `hasSingleValuedResolvent_of_isMaximalGenMonotone`,
  `operatorRange_setResolvent_eq_effectiveDomain`,
  `isGenMonotone_iff_isSetMonotone_sub_smul_id`,
  `isMaximalGenMonotone_iff_isMaximalMonotone_sub_smul_id`.
- Lemmas 2.5 & 2.6:
  `isMaximalGenMonotone_add_ofFun`.
- Lemma 2.7: `isMaximalGenMonotone_iff_maximally_related`.

## Formalization Notes

Lemma 2.2 (`\label{lm2.1}`, lines 262–268 of `main.tex`) misquotes Saejung–Yotkaew (2012) by
testing subsequences $\{a_{k_i}\}$ satisfying $\liminf_{i\to\infty}(a_{k_i+1} - a_{k_i}) \ge 0$ and
concluding $\lim_{k\to\infty} a_k = 0$. `saejungYotkaew_literal_counterexample` disproves this
literal claim; `tendsto_zero_of_saejungYotkaew` proves the corrected statement (testing
subsequences $\{s_{k_i}\}$ with $\liminf_{i\to\infty}(s_{k_i+1} - s_{k_i}) \ge 0$ and concluding
$\lim_{k\to\infty} s_k = 0$), which is what Theorem 3.1 actually invokes.
-/

public section

-- Rebuild against updated PaperLib
open Bornology Filter Finset MonotoneOperator Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2503_08432

/-! ### 1. Inner-Product Algebraic Identities -/

section InnerIdentities

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Three-point inner-product identity in a real inner product space:
$\langle x - z, y - x \rangle = \frac{1}{2}\|z - y\|^2 - \frac{1}{2}\|x - z\|^2
- \frac{1}{2}\|y - x\|^2$. -/
theorem inner_sub_eq_half_norm_sq (x y z : H) :
    ⟪x - z, y - x⟫_ℝ =
      (1 / 2 : ℝ) * ‖z - y‖ ^ 2 - (1 / 2 : ℝ) * ‖x - z‖ ^ 2 - (1 / 2 : ℝ) * ‖y - x‖ ^ 2 := by
  have h1 : ‖z - y‖ ^ 2 = ‖(z - x) + (x - y)‖ ^ 2 := by congr 1; abel_nf
  rw [h1, norm_add_sq_real, show z - x = -(x - z) by abel, show x - y = -(y - x) by abel,
    norm_neg, norm_neg, inner_neg_left, inner_neg_right, neg_neg]
  ring

/-- Three-vector affine squared-norm identity in a real inner product space:
$\|(1+a)x - (a-b)y - bz\|^2 = (1+a)\|x\|^2 - (a-b)\|y\|^2 - b\|z\|^2
+ (1+a)(a-b)\|x-y\|^2 + b(1+a)\|x-z\|^2 - b(a-b)\|y-z\|^2$. -/
theorem norm_affine_three_sq (x y z : H) (a b : ℝ) :
    ‖(1 + a) • x - (a - b) • y - b • z‖ ^ 2 =
      (1 + a) * ‖x‖ ^ 2 - (a - b) * ‖y‖ ^ 2 - b * ‖z‖ ^ 2 +
        (1 + a) * (a - b) * ‖x - y‖ ^ 2 + b * (1 + a) * ‖x - z‖ ^ 2 -
        b * (a - b) * ‖y - z‖ ^ 2 := by
  have hlin : (1 + a) • x - (a - b) • y - b • z =
      (1 + a) • x + ((-(a - b)) • y + (-b) • z) := by
    rw [neg_smul, neg_smul]; abel_nf
  rw [hlin, norm_add_sq_real, norm_add_sq_real,
    norm_smul, norm_smul, norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow, mul_pow, mul_pow, sq_abs, sq_abs, sq_abs,
    inner_add_right, inner_smul_left, inner_smul_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
  have hxy : ⟪x, y⟫_ℝ = ((1 : ℝ) / 2) * (‖x‖ ^ 2 + ‖y‖ ^ 2 - ‖x - y‖ ^ 2) := by
    rw [norm_sub_sq_real]; ring
  have hxz : ⟪x, z⟫_ℝ = ((1 : ℝ) / 2) * (‖x‖ ^ 2 + ‖z‖ ^ 2 - ‖x - z‖ ^ 2) := by
    rw [norm_sub_sq_real]; ring
  have hyz : ⟪y, z⟫_ℝ = ((1 : ℝ) / 2) * (‖y‖ ^ 2 + ‖z‖ ^ 2 - ‖y - z‖ ^ 2) := by
    rw [norm_sub_sq_real]; ring
  simp only [RCLike.conj_to_real] at *
  rw [hxy, hxz, hyz]
  ring

/-- Two-vector convex-combination squared-norm identity in a real inner product space:
$\|\beta x + (1-\beta)y\|^2 = \beta\|x\|^2 + (1-\beta)\|y\|^2 - \beta(1-\beta)\|x - y\|^2$. -/
theorem norm_convex_comb_sq (x y : H) (β : ℝ) :
    ‖β • x + (1 - β) • y‖ ^ 2 =
      β * ‖x‖ ^ 2 + (1 - β) * ‖y‖ ^ 2 - β * (1 - β) * ‖x - y‖ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow, mul_pow, sq_abs, sq_abs, inner_smul_left, inner_smul_right]
  have hxy : ⟪x, y⟫_ℝ = ((1 : ℝ) / 2) * (‖x‖ ^ 2 + ‖y‖ ^ 2 - ‖x - y‖ ^ 2) := by
    rw [norm_sub_sq_real]; ring
  simp only [RCLike.conj_to_real]
  rw [hxy]
  ring

end InnerIdentities

/-! ### 2. Sequence Convergence and Boundedness Lemmas -/

section SequenceLemmas

private lemma tendsto_zero_of_subseq_strictInc {s lam a : ℕ → ℝ}
    (hs : ∀ k, 0 ≤ s k) (hlam₀ : ∀ k, 0 < lam k) (hlam₁ : ∀ k, lam k < 1)
    (ha_bdd : BddAbove (Set.range a))
    (hrec : ∀ k, s (k + 1) ≤ (1 - lam k) * s k + lam k * a k)
    (hsubseq : ∀ φ : ℕ → ℕ, StrictMono φ →
      0 ≤ liminf (fun i ↦ s (φ i + 1) - s (φ i)) atTop →
      limsup (fun i ↦ a (φ i)) atTop ≤ 0)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (hinc : ∀ i, s (φ i) < s (φ i + 1)) :
    Tendsto (fun i ↦ s (φ i)) atTop (𝓝 0) ∧ Tendsto (fun i ↦ s (φ i + 1)) atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := ha_bdd
  have hs_lt_a : ∀ i, s (φ i) < a (φ i) := fun i ↦ by
    have h1 := hrec (φ i)
    have h2 := hinc i
    nlinarith [hlam₀ (φ i)]
  have ha_ub : IsBoundedUnder (· ≤ ·) atTop (fun i ↦ a (φ i)) :=
    isBoundedUnder_of_eventually_le (Eventually.of_forall fun i ↦ hM ⟨φ i, rfl⟩)
  have ha_limsup : limsup (fun i ↦ a (φ i)) atTop ≤ 0 := by
    refine hsubseq φ hφ ?_
    have hnn : ∀ i, (0 : ℝ) ≤ s (φ i + 1) - s (φ i) := fun i ↦ sub_nonneg.mpr (hinc i).le
    have hub : ∀ i, s (φ i + 1) - s (φ i) ≤ max 0 M := fun i ↦ by
      have h1 := hrec (φ i)
      have haM : a (φ i) ≤ max 0 M := (hM ⟨φ i, rfl⟩).trans (le_max_right 0 M)
      have hsM : s (φ i) ≤ max 0 M := (hs_lt_a i).le.trans haM
      have hlp : 0 ≤ lam (φ i) := (hlam₀ (φ i)).le
      have hl1 : 0 ≤ 1 - lam (φ i) := by linarith [hlam₁ (φ i)]
      have hs0 : 0 ≤ s (φ i) := hs (φ i)
      nlinarith
    exact le_liminf_of_le (isCoboundedUnder_ge_of_eventually_le atTop (Eventually.of_forall hub))
      (Eventually.of_forall hnn)
  have hs_lb : IsCoboundedUnder (· ≤ ·) atTop (fun i ↦ s (φ i)) :=
    isCoboundedUnder_le_of_eventually_le atTop (Eventually.of_forall fun i ↦ hs (φ i))
  have hs_limsup : limsup (fun i ↦ s (φ i)) atTop ≤ 0 :=
    le_trans (limsup_le_limsup (Eventually.of_forall fun i ↦ (hs_lt_a i).le) hs_lb ha_ub)
      ha_limsup
  have hs_ub : IsBoundedUnder (· ≤ ·) atTop (fun i ↦ s (φ i)) :=
    isBoundedUnder_of_eventually_le
      (Eventually.of_forall fun i ↦ (hs_lt_a i).le.trans (hM ⟨φ i, rfl⟩))
  have hs_lim : Tendsto (fun i ↦ s (φ i)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (eventually_lt_of_limsup_lt (lt_of_le_of_lt hs_limsup hε) hs_ub)
    refine ⟨N, fun i hi ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hs (φ i))]
    exact hN i hi
  have hs_succ_lim : Tendsto (fun i ↦ s (φ i + 1)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hε2 : 0 < ε / 2 := by linarith
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
      (eventually_lt_of_limsup_lt (lt_of_le_of_lt hs_limsup hε2) hs_ub)
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
      (eventually_lt_of_limsup_lt (lt_of_le_of_lt ha_limsup hε2) ha_ub)
    refine ⟨max N₁ N₂, fun i hi ↦ ?_⟩
    have h1 : s (φ i) < ε / 2 := hN₁ i (le_of_max_le_left hi)
    have h2 : a (φ i) < ε / 2 := hN₂ i (le_of_max_le_right hi)
    have h3 : s (φ i + 1) ≤ (1 - lam (φ i)) * s (φ i) + lam (φ i) * a (φ i) := hrec (φ i)
    have h4 : (1 - lam (φ i)) * s (φ i) ≤ 1 * s (φ i) :=
      mul_le_mul_of_nonneg_right (by linarith [hlam₀ (φ i)]) (hs (φ i))
    have h5 : lam (φ i) * a (φ i) ≤ lam (φ i) * (ε / 2) :=
      mul_le_mul_of_nonneg_left h2.le (hlam₀ (φ i)).le
    have h6 : lam (φ i) * (ε / 2) ≤ 1 * (ε / 2) :=
      mul_le_mul_of_nonneg_right (hlam₁ (φ i)).le hε2.le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hs (φ i + 1))]
    linarith
  exact ⟨hs_lim, hs_succ_lim⟩

/-- **Saejung–Yotkaew sequence convergence lemma**: if $s_k \ge 0$, $\lambda_k \in (0, 1)$ with
$\sum_{k=0}^\infty \lambda_k = \infty$, $\{a_k\}$ is bounded above,
$s_{k+1} \le (1 - \lambda_k) s_k + \lambda_k a_k$, and every subsequence $\{s_{k_i}\}$ satisfying
$\liminf_{i\to\infty}(s_{k_i+1} - s_{k_i}) \ge 0$ also satisfies
$\limsup_{i\to\infty} a_{k_i} \le 0$, then $\lim_{k\to\infty} s_k = 0$. -/
theorem tendsto_zero_of_saejungYotkaew {s lam a : ℕ → ℝ}
    (hs : ∀ k, 0 ≤ s k) (hlam₀ : ∀ k, 0 < lam k) (hlam₁ : ∀ k, lam k < 1)
    (hlam_sum : ¬ Summable lam) (ha_bdd : BddAbove (Set.range a))
    (hrec : ∀ k, s (k + 1) ≤ (1 - lam k) * s k + lam k * a k)
    (hsubseq : ∀ φ : ℕ → ℕ, StrictMono φ →
      0 ≤ liminf (fun i ↦ s (φ i + 1) - s (φ i)) atTop →
      limsup (fun i ↦ a (φ i)) atTop ≤ 0) :
    Tendsto s atTop (𝓝 0) := by
  by_cases hev_dec : ∃ N : ℕ, ∀ k ≥ N, s (k + 1) ≤ s k
  · obtain ⟨N, hN⟩ := hev_dec
    have hanti : Antitone (fun m ↦ s (N + m)) :=
      antitone_nat_of_succ_le fun m ↦ by
        rw [show N + (m + 1) = (N + m) + 1 by ring]
        exact hN (N + m) (Nat.le_add_right N m)
    have hbdd : BddBelow (Set.range (fun m ↦ s (N + m))) :=
      ⟨0, by rintro _ ⟨m, rfl⟩; exact hs (N + m)⟩
    have hL := tendsto_atTop_ciInf hanti hbdd
    have hs_tendsto : Tendsto s atTop (𝓝 (⨅ m, s (N + m))) := by
      rw [← tendsto_add_atTop_iff_nat N]
      simpa only [Nat.add_comm N] using hL
    have hdiff_tendsto : Tendsto (fun k ↦ s (k + 1) - s k) atTop (𝓝 0) := by
      simpa only [Function.comp_def, sub_self] using
        (hs_tendsto.comp (tendsto_add_atTop_nat 1)).sub hs_tendsto
    have ha_limsup : limsup a atTop ≤ 0 :=
      hsubseq id strictMono_id hdiff_tendsto.liminf_eq.symm.le
    obtain ⟨M, hM⟩ := ha_bdd
    have ha_ub : IsBoundedUnder (· ≤ ·) atTop a :=
      isBoundedUnder_of_eventually_le (Eventually.of_forall fun k ↦ hM ⟨k, rfl⟩)
    have hlam_div : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, lam k) atTop atTop :=
      not_summable_iff_tendsto_nat_atTop_of_nonneg (fun k ↦ (hlam₀ k).le) |>.mp hlam_sum
    exact xu_tendsto_zero_of_eventually_mul
      (Eventually.of_forall hs)
      (Eventually.of_forall fun k ↦ (hlam₀ k).le)
      (Eventually.of_forall fun k ↦ (hlam₁ k).le)
      (Eventually.of_forall hrec)
      hlam_div
      fun δ hδ ↦
        (eventually_lt_of_limsup_lt (lt_of_le_of_lt ha_limsup hδ) ha_ub).mono fun _ h ↦ h.le
  · push Not at hev_dec
    let P : ℕ → Prop := fun k ↦ s k < s (k + 1)
    have hP_inf : {k | P k}.Infinite := Set.infinite_of_forall_exists_gt fun N ↦ by
      obtain ⟨k, hkN, hlt⟩ := hev_dec N
      by_cases hne : k = N
      · subst hne
        obtain ⟨k', hk', hlt'⟩ := hev_dec (k + 1)
        exact ⟨k', hlt', by omega⟩
      · exact ⟨k, hlt, by omega⟩
    let φ : ℕ → ℕ := Nat.nth P
    have hφ_mono : StrictMono φ := Nat.nth_strictMono hP_inf
    have hφ_mem : ∀ i, s (φ i) < s (φ i + 1) := fun i ↦ Nat.nth_mem_of_infinite hP_inf i
    have hφ_succ_lim := (tendsto_zero_of_subseq_strictInc hs hlam₀ hlam₁ ha_bdd hrec hsubseq
      hφ_mono hφ_mem).2
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨I, hI⟩ := Metric.tendsto_atTop.mp hφ_succ_lim ε hε
    refine ⟨φ I + 1, fun n hn ↦ ?_⟩
    classical
    let S_n := (Finset.range (n + 1)).filter (fun m ↦ s m < s (m + 1))
    have hS_ne : S_n.Nonempty := ⟨φ I, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), hφ_mem I⟩⟩
    let m₀ := S_n.max' hS_ne
    have hm₀_mem : m₀ ∈ S_n := Finset.max'_mem S_n hS_ne
    have hm₀_le_n : m₀ ≤ n :=
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hm₀_mem).1)
    have hm₀_P : P m₀ := (Finset.mem_filter.mp hm₀_mem).2
    have hφI_le_m₀ : φ I ≤ m₀ :=
      Finset.le_max' S_n (φ I) (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), hφ_mem I⟩)
    let i₀ := Nat.count P m₀
    have hφ_i₀ : φ i₀ = m₀ := Nat.nth_count hm₀_P
    have hI_le_i₀ : I ≤ i₀ := by
      rw [← hφ_mono.le_iff_le, hφ_i₀]
      exact hφI_le_m₀
    have hchain : ∀ d : ℕ, m₀ + 1 + d ≤ n → s (m₀ + 1 + d) ≤ s (m₀ + 1) := by
      intro d
      induction d with
      | zero => intro _; exact le_rfl
      | succ d ih =>
        intro hd
        have hstep_not : ¬ P (m₀ + 1 + d) := by
          intro hP
          have hmem : m₀ + 1 + d ∈ S_n :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hP⟩
          have hle := Finset.le_max' S_n (m₀ + 1 + d) hmem
          omega
        have hstep : s (m₀ + 1 + d + 1) ≤ s (m₀ + 1 + d) := le_of_not_gt hstep_not
        rw [show m₀ + 1 + (d + 1) = m₀ + 1 + d + 1 by ring]
        exact hstep.trans (ih (by omega))
    have hsn_le : s n ≤ s (m₀ + 1) := by
      rcases eq_or_lt_of_le hm₀_le_n with hm₀_eq | hm₀_lt
      · rw [← hm₀_eq]
        exact hm₀_P.le
      · have hdecomp : m₀ + 1 + (n - (m₀ + 1)) = n := by omega
        have h := hchain (n - (m₀ + 1)) (by omega)
        rwa [hdecomp] at h
    have hsm₀_lt : s (m₀ + 1) < ε := by
      have hi : dist (s (φ i₀ + 1)) 0 < ε := hI i₀ hI_le_i₀
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hs (φ i₀ + 1)), hφ_i₀] at hi
      exact hi
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hs n)]
    exact lt_of_le_of_lt hsn_le hsm₀_lt

/-- Explicit counterexample disproving the literal statement of Lemma 2.2 (`\label{lm2.1}`, lines
262–268 of `main.tex`), where subsequences of `{a_k}` are tested and `a_k → 0` is claimed: with
`s k = 0`, `lam k = 1 / 2`, and `a k = if Odd k then 1 else 0`, all hypotheses of the literal
statement hold, yet `a` oscillates between `0` and `1` and does not converge to `0`. -/
theorem saejungYotkaew_literal_counterexample :
    let s : ℕ → ℝ := fun _ ↦ 0
    let lam : ℕ → ℝ := fun _ ↦ 1 / 2
    let a : ℕ → ℝ := fun k ↦ if Odd k then 1 else 0
    (∀ k, 0 ≤ s k) ∧ (∀ k, 0 < lam k) ∧ (∀ k, lam k < 1) ∧ (¬ Summable lam) ∧
      (∀ k, s (k + 1) ≤ (1 - lam k) * s k + lam k * a k) ∧
      (∀ φ : ℕ → ℕ, StrictMono φ →
        0 ≤ liminf (fun i ↦ a (φ i + 1) - a (φ i)) atTop →
        limsup (fun i ↦ a (φ i)) atTop ≤ 0) ∧
      ¬ Tendsto a atTop (𝓝 0) := by
  intro s lam a
  refine ⟨fun _ ↦ le_rfl, fun _ ↦ by norm_num, fun _ ↦ by norm_num, ?_, fun k ↦ ?_, ?_, ?_⟩
  · intro hsum
    have h0 := hsum.tendsto_atTop_zero
    have hne : Tendsto lam atTop (𝓝 (1 / 2 : ℝ)) := tendsto_const_nhds
    have heq := tendsto_nhds_unique hne h0
    norm_num at heq
  · dsimp only [s, lam, a]
    split_ifs <;> norm_num
  · intro φ _ hliminf
    have hbd : IsBoundedUnder (· ≥ ·) atTop (fun i ↦ a (φ i + 1) - a (φ i)) :=
      isBoundedUnder_of_eventually_ge (a := (-2 : ℝ)) (Eventually.of_forall fun i ↦ by
        dsimp only [a]; split_ifs <;> norm_num)
    have hev_pos : ∀ᶠ i in atTop, -(1 / 2 : ℝ) < a (φ i + 1) - a (φ i) :=
      eventually_lt_of_lt_liminf
        (by linarith : -(1 / 2 : ℝ) < liminf (fun i ↦ a (φ i + 1) - a (φ i)) atTop) hbd
    have ha_zero : ∀ᶠ i in atTop, a (φ i) = 0 := by
      refine hev_pos.mono fun i hi ↦ ?_
      dsimp only [a] at hi ⊢
      by_cases hodd : Odd (φ i)
      · have heven : ¬ Odd (φ i + 1) := by
          obtain ⟨m, hm⟩ := hodd
          rintro ⟨r, hr⟩
          omega
        simp [hodd, heven] at hi
        linarith
      · simp [hodd]
    rw [limsup_congr ha_zero]
    simp
  · intro hlim
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (1 / 2 : ℝ) (by norm_num)
    have hodd : Odd (2 * N + 1) := ⟨N, rfl⟩
    have h1 := hN (2 * N + 1) (by omega)
    dsimp only [a] at h1
    simp only [hodd, ↓reduceIte, Real.dist_eq] at h1
    norm_num at h1

/-- **Maingé's boundedness lemma**: if $s_k \ge 0$, $0 \le a_k \le \lambda_k C$ with $C \ge 0$,
$\lambda_k \in (0, 1)$, $\sum_{k=0}^\infty b_k$ converges in $\mathbb{R}$, and
$s_{k+1} \le (1 - \lambda_k) s_k + a_k + b_k$ for all $k$, then both $\{s_k\}$ and $\{a_k\}$ are
bounded. -/
theorem bddAbove_of_mainge_rec {s lam a b : ℕ → ℝ} {C : ℝ}
    (hs : ∀ k, 0 ≤ s k) (ha : ∀ k, 0 ≤ a k)
    (hlam₀ : ∀ k, 0 < lam k) (hlam₁ : ∀ k, lam k < 1)
    (hb : Summable b) (hC : 0 ≤ C) (haC : ∀ k, a k ≤ lam k * C)
    (hrec : ∀ k, s (k + 1) ≤ (1 - lam k) * s k + a k + b k) :
    Bornology.IsBounded (Set.range s) ∧ Bornology.IsBounded (Set.range a) := by
  let B : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.range n, b k
  have hB_cauchy : CauchySeq B := hb.hasSum.tendsto_sum_nat.cauchySeq
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hB_cauchy.isBounded_range
  have hB_abs : ∀ n, |B n| ≤ M := fun n ↦ by
    simpa [Real.norm_eq_abs] using hM (B n) (mem_range_self n)
  have hM_nonneg : 0 ≤ M := (abs_nonneg (B 0)).trans (hB_abs 0)
  let t : ℕ → ℝ := fun k ↦ s k - B k + M
  have ht_nonneg : ∀ k, 0 ≤ t k := fun k ↦ by
    have := hB_abs k
    have := hs k
    dsimp only [t]
    linarith [le_abs_self (B k)]
  let K : ℝ := max (t 0) (C + 2 * M)
  have ht_le : ∀ k, t k ≤ K := by
    intro k
    induction k with
    | zero => exact le_max_left _ _
    | succ k ih =>
      have hBk : B (k + 1) = B k + b k := Finset.sum_range_succ b k
      have h1 : t (k + 1) ≤ (1 - lam k) * t k + lam k * (C + 2 * M) := by
        have hstep := hrec k
        have hak := haC k
        have hB_lo : -M ≤ B k := by linarith [neg_abs_le (B k), hB_abs k]
        have hlam_pos : 0 ≤ lam k := (hlam₀ k).le
        have hmul : lam k * (-B k + M) ≤ lam k * (2 * M) :=
          mul_le_mul_of_nonneg_left (by linarith) hlam_pos
        dsimp only [t]
        rw [hBk]
        nlinarith
      have h2 : (1 - lam k) * t k ≤ (1 - lam k) * K :=
        mul_le_mul_of_nonneg_left ih (by linarith [hlam₁ k])
      have h3 : lam k * (C + 2 * M) ≤ lam k * K :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) (hlam₀ k).le
      linarith
  refine ⟨isBounded_iff_forall_norm_le.mpr ⟨K + 2 * M, ?_⟩,
    isBounded_iff_forall_norm_le.mpr ⟨C, ?_⟩⟩
  · rintro _ ⟨k, rfl⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (hs k)]
    have htk := ht_le k
    have hBk := (le_abs_self (B k)).trans (hB_abs k)
    dsimp only [t] at htk
    linarith
  · rintro _ ⟨k, rfl⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (ha k)]
    calc a k ≤ lam k * C := haC k
      _ ≤ 1 * C := mul_le_mul_of_nonneg_right (hlam₁ k).le hC
      _ = C := one_mul C

end SequenceLemmas

/-! ### 3. Generalized Monotone and Maximal Generalized Monotone Operators -/

section GeneralizedMonotone

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A set-valued operator $F : H \to \mathcal{P}(H)$ is *$\mu$-monotone* ($\mu \in \mathbb{R}$) if
$\langle x - y, u - v \rangle \ge \mu \|x - y\|^2$ for all $(x, u), (y, v) \in \mathrm{gra}(F)$. -/
def IsGenMonotone (μ : ℝ) (F : H → Set H) : Prop :=
  ∀ ⦃x y u v : H⦄, u ∈ F x → v ∈ F y → μ * ‖x - y‖ ^ 2 ≤ ⟪x - y, u - v⟫_ℝ

/-- Definitional unfolding of `IsGenMonotone`. -/
theorem isGenMonotone_def (μ : ℝ) (F : H → Set H) :
    IsGenMonotone μ F ↔ ∀ ⦃x y u v : H⦄, u ∈ F x → v ∈ F y → μ * ‖x - y‖ ^ 2 ≤ ⟪x - y, u - v⟫_ℝ :=
  Iff.rfl

/-- Unfolding characterization of `IsGenMonotone`. -/
@[simp, grind =]
theorem isGenMonotone_iff {μ : ℝ} {F : H → Set H} :
    IsGenMonotone μ F ↔ ∀ ⦃x y u v : H⦄, u ∈ F x → v ∈ F y → μ * ‖x - y‖ ^ 2 ≤ ⟪x - y, u - v⟫_ℝ :=
  Iff.rfl

/-- $\mu$-monotonicity coincides with $(-\mu)$-hypomonotonicity (`IsSetHypomonotone (-μ) F`). -/
theorem isGenMonotone_iff_isSetHypomonotone {μ : ℝ} {F : H → Set H} :
    IsGenMonotone μ F ↔ IsSetHypomonotone (-μ) F := by
  rw [isGenMonotone_iff, isSetHypomonotone_iff]
  simp only [neg_neg]

/-- $0$-monotonicity coincides with classical monotonicity (`IsSetMonotone F`). -/
theorem isGenMonotone_zero_iff {F : H → Set H} :
    IsGenMonotone 0 F ↔ IsSetMonotone F := by
  rw [isGenMonotone_iff, isSetMonotone_iff]
  simp only [zero_mul]

/-- $F$ is $\mu$-monotone if and only if $F - \mu\,\mathrm{Id}$ is monotone. -/
theorem isGenMonotone_iff_isSetMonotone_sub_smul_id {μ : ℝ} {F : H → Set H} :
    IsGenMonotone μ F ↔ IsSetMonotone (opAdd F (ofFun fun x ↦ -(μ • x))) := by
  simp only [isGenMonotone_iff, isSetMonotone_iff, mem_opAdd_iff, mem_ofFun_iff]
  constructor
  · rintro h x y _ _ ⟨u, hu, _, rfl, rfl⟩ ⟨v, hv, _, rfl, rfl⟩
    have hsub : (u + -(μ • x)) - (v + -(μ • y)) = (u - v) - μ • (x - y) := by
      rw [smul_sub]; abel
    rw [hsub, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    linarith [h hu hv]
  · intro h x y u v hu hv
    have h1 := h ⟨u, hu, -(μ • x), rfl, rfl⟩ ⟨v, hv, -(μ • y), rfl, rfl⟩
    have hsub : (u + -(μ • x)) - (v + -(μ • y)) = (u - v) - μ • (x - y) := by
      rw [smul_sub]; abel
    rw [hsub, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at h1
    linarith

/-- A $\mu$-monotone operator $F : H \to \mathcal{P}(H)$ is *maximally $\mu$-monotone* if no
$\mu$-monotone operator has graph strictly containing $\mathrm{gra}(F)$. -/
def IsMaximalGenMonotone (μ : ℝ) (F : H → Set H) : Prop :=
  IsGenMonotone μ F ∧
    ∀ A : H → Set H, IsGenMonotone μ A → graph F ⊆ graph A → graph A = graph F

/-- Definitional unfolding of `IsMaximalGenMonotone`. -/
theorem isMaximalGenMonotone_def (μ : ℝ) (F : H → Set H) :
    IsMaximalGenMonotone μ F ↔
      IsGenMonotone μ F ∧
        ∀ A : H → Set H, IsGenMonotone μ A → graph F ⊆ graph A → graph A = graph F :=
  Iff.rfl

/-- Unfolding characterization of `IsMaximalGenMonotone`. -/
@[grind =]
theorem isMaximalGenMonotone_iff {μ : ℝ} {F : H → Set H} :
    IsMaximalGenMonotone μ F ↔
      IsGenMonotone μ F ∧
        ∀ A : H → Set H, IsGenMonotone μ A → graph F ⊆ graph A → graph A = graph F :=
  Iff.rfl

/-- Every maximally $\mu$-monotone operator is $\mu$-monotone. -/
theorem IsMaximalGenMonotone.isGenMonotone {μ : ℝ} {F : H → Set H}
    (hF : IsMaximalGenMonotone μ F) : IsGenMonotone μ F := hF.1

/-- Range of the set-valued resolvent equals the effective domain of $F$:
$\mathrm{ran}(J_{\gamma F}) = \mathrm{dom}(F)$. -/
theorem operatorRange_setResolvent_eq_effectiveDomain (γ : ℝ) (F : H → Set H) :
    operatorRange (setResolvent F γ) = effectiveDomain F := by
  ext x
  simp only [mem_operatorRange_iff, setResolvent_def, mem_opInv_iff, mem_opAdd_iff,
    mem_ofFun_iff, id_eq, mem_opSmul_iff, mem_effectiveDomain_iff]
  constructor
  · rintro ⟨y, _, rfl, _, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨u, hu⟩
  · rintro ⟨u, hu⟩
    exact ⟨x + γ • u, x, rfl, γ • u, ⟨u, hu, rfl⟩, rfl⟩

/-- If $F$ is $\mu$-monotone, $\gamma > 0$, and $1 + \gamma\mu > 0$, then the set-valued
resolvent $J_{\gamma F}$ is at most single-valued. -/
theorem isAtMostSingleValued_setResolvent_of_isGenMonotone {μ γ : ℝ} {F : H → Set H}
    (hF : IsGenMonotone μ F) (hγ : 0 < γ) (hγμ : 0 < 1 + γ * μ) :
    IsAtMostSingleValued (setResolvent F γ) := by
  refine isAtMostSingleValued_setResolvent_of_isSetHypomonotone
    (isGenMonotone_iff_isSetHypomonotone.mp hF) hγ.le ?_
  linarith

/-- A $\mu$-monotone operator $F$ is maximally $\mu$-monotone if and only if every pair $(x, u)$
$\mu$-monotonically related to $\mathrm{gra}(F)$ belongs to $F(x)$. -/
theorem isMaximalGenMonotone_iff_maximally_related {μ : ℝ} {F : H → Set H}
    (hF : IsGenMonotone μ F) :
    IsMaximalGenMonotone μ F ↔
      ∀ x u : H, (∀ ⦃y v : H⦄, v ∈ F y → μ * ‖x - y‖ ^ 2 ≤ ⟪x - y, u - v⟫_ℝ) → u ∈ F x := by
  classical
  refine ⟨fun hmax x u hrel ↦ ?_, fun hcrit ↦ ⟨hF, fun A hA hsub ↦ ?_⟩⟩
  · by_contra hu
    let T : H → Set H := fun z ↦ if z = x then F x ∪ {u} else F z
    have hT_gen : IsGenMonotone μ T := by
      intro z₁ z₂ w₁ w₂ hw₁ hw₂
      dsimp only [T] at hw₁ hw₂
      split_ifs at hw₁ hw₂ with hz₁ hz₂ hz₂
      · subst hz₁ hz₂
        simp
      · subst hz₁
        rcases hw₁ with hw₁ | rfl
        · exact hF hw₁ hw₂
        · exact hrel hw₂
      · subst hz₂
        rcases hw₂ with hw₂ | rfl
        · exact hF hw₁ hw₂
        · have h1 := hrel hw₁
          rw [show z₁ - z₂ = -(z₂ - z₁) by abel, show w₁ - w₂ = -(w₂ - w₁) by abel,
            norm_neg, inner_neg_left, inner_neg_right, neg_neg]
          exact h1
      · exact hF hw₁ hw₂
    have hsub : graph F ⊆ graph T := by
      rintro ⟨z, w⟩ hw
      simp only [mem_graph_iff, T] at hw ⊢
      split_ifs with hz
      · subst hz; exact Or.inl hw
      · exact hw
    have heq := hmax.2 T hT_gen hsub
    have huT : (x, u) ∈ graph T := by simp [T]
    rw [heq] at huT
    exact hu huT
  · apply Set.Subset.antisymm _ hsub
    rintro ⟨x, u⟩ huA
    simp only [mem_graph_iff] at huA ⊢
    exact hcrit x u fun y v hvF ↦ hA huA (hsub (show (y, v) ∈ graph F from hvF))

/-- $F$ is maximally $\mu$-monotone if and only if $F - \mu\,\mathrm{Id}$ is maximally monotone. -/
theorem isMaximalGenMonotone_iff_isMaximalMonotone_sub_smul_id {μ : ℝ} {F : H → Set H} :
    IsMaximalGenMonotone μ F ↔
      IsMaximalMonotone (opAdd F (ofFun fun x ↦ -(μ • x))) := by
  let shift : (H → Set H) → (H → Set H) := fun A ↦ opAdd A (ofFun fun x ↦ -(μ • x))
  have hshift_mem : ∀ (A : H → Set H) (x u : H), u ∈ shift A x ↔ u + μ • x ∈ A x := by
    intro A x u
    simp only [shift, mem_opAdd_iff, mem_ofFun_iff]
    exact ⟨fun ⟨w, hw, _, rfl, heq⟩ ↦ by
        have : w = u + μ • x := by rw [← heq]; abel
        rwa [this] at hw,
      fun h ↦ ⟨u + μ • x, h, -(μ • x), rfl, by abel⟩⟩
  constructor
  · intro hF
    refine ⟨isGenMonotone_iff_isSetMonotone_sub_smul_id.mp hF.1, fun x u hrel ↦ ?_⟩
    rw [hshift_mem]
    refine (isMaximalGenMonotone_iff_maximally_related hF.1).mp hF x (u + μ • x) fun y v hv ↦ ?_
    have hv' : v - μ • y ∈ shift F y := by
      rw [hshift_mem]; simpa using hv
    have h1 := hrel hv'
    have hsub : (u + μ • x) - v = (u - (v - μ • y)) + μ • (x - y) := by
      rw [smul_sub]; abel
    rw [hsub, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    linarith
  · intro hF'
    have hF_gen : IsGenMonotone μ F := isGenMonotone_iff_isSetMonotone_sub_smul_id.mpr hF'.1
    refine (isMaximalGenMonotone_iff_maximally_related hF_gen).mpr fun x u hrel ↦ ?_
    have hu' : u - μ • x ∈ shift F x := by
      refine hF'.2 x (u - μ • x) fun y v hv ↦ ?_
      rw [hshift_mem] at hv
      have h1 := hrel hv
      have hsub : (u - μ • x) - v = (u - (v + μ • y)) - μ • (x - y) := by
        rw [smul_sub]; abel
      rw [hsub, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      linarith
    rw [hshift_mem] at hu'
    simpa using hu'

section Hilbert

variable [CompleteSpace H]

/-- If $F$ is maximally $\mu$-monotone on a real Hilbert space, $\gamma > 0$, and
$1 + \gamma\mu > 0$, then $J_{\gamma F}$ is single-valued everywhere on $H$
(`HasSingleValuedResolvent F γ (resolvent F γ)`). -/
theorem hasSingleValuedResolvent_of_isMaximalGenMonotone {μ γ : ℝ} {F : H → Set H}
    (hF : IsMaximalGenMonotone μ F) (hγ : 0 < γ) (hγμ : 0 < 1 + γ * μ) :
    HasSingleValuedResolvent F γ (resolvent F γ) := by
  have hF' : IsMaximalMonotone (opAdd F (ofFun fun x ↦ -(μ • x))) :=
    isMaximalGenMonotone_iff_isMaximalMonotone_sub_smul_id.mp hF
  let α : ℝ := γ / (1 + γ * μ)
  have hα : 0 < α := div_pos hγ hγμ
  have hsing : ∀ y : H, ∃ x : H, setResolvent F γ y = {x} := by
    intro y
    let x : H := resolvent (opAdd F (ofFun fun z ↦ -(μ • z))) α ((1 + γ * μ)⁻¹ • y)
    refine ⟨x, ?_⟩
    apply Set.Subset.antisymm
    · intro z hz
      rw [mem_singleton_iff]
      have hx_mem : x ∈ setResolvent F γ y := by
        rw [setResolvent_def, mem_opInv_iff, mem_opAdd_iff]
        have hu := hF'.sub_resolvent_mem hα ((1 + γ * μ)⁻¹ • y)
        change α⁻¹ • ((1 + γ * μ)⁻¹ • y - x) ∈ opAdd F (ofFun fun z ↦ -(μ • z)) x at hu
        simp only [mem_opAdd_iff, mem_ofFun_iff] at hu
        obtain ⟨v, hv, _, rfl, heq⟩ := hu
        refine ⟨x, rfl, γ • v, ⟨v, hv, rfl⟩, ?_⟩
        have hv_eq : v = α⁻¹ • ((1 + γ * μ)⁻¹ • y - x) + μ • x := by rw [← heq]; abel
        rw [hv_eq, smul_add, smul_smul, smul_sub, smul_smul, smul_smul]
        have h1 : γ * α⁻¹ * (1 + γ * μ)⁻¹ = 1 := by
          dsimp only [α]; field_simp [hγ.ne', hγμ.ne']
        have h2 : γ * α⁻¹ = 1 + γ * μ := by
          dsimp only [α]; field_simp [hγ.ne', hγμ.ne']
        rw [h1, h2, one_smul, add_smul, one_smul]
        abel
      exact isAtMostSingleValued_setResolvent_of_isGenMonotone hF.1 hγ hγμ y hz hx_mem
    · rw [Set.singleton_subset_iff, setResolvent_def, mem_opInv_iff, mem_opAdd_iff]
      have hu := hF'.sub_resolvent_mem hα ((1 + γ * μ)⁻¹ • y)
      change α⁻¹ • ((1 + γ * μ)⁻¹ • y - x) ∈ opAdd F (ofFun fun z ↦ -(μ • z)) x at hu
      simp only [mem_opAdd_iff, mem_ofFun_iff] at hu
      obtain ⟨v, hv, _, rfl, heq⟩ := hu
      refine ⟨x, rfl, γ • v, ⟨v, hv, rfl⟩, ?_⟩
      have hv_eq : v = α⁻¹ • ((1 + γ * μ)⁻¹ • y - x) + μ • x := by rw [← heq]; abel
      rw [hv_eq, smul_add, smul_smul, smul_sub, smul_smul, smul_smul]
      have h1 : γ * α⁻¹ * (1 + γ * μ)⁻¹ = 1 := by
        dsimp only [α]; field_simp [hγ.ne', hγμ.ne']
      have h2 : γ * α⁻¹ = 1 + γ * μ := by
        dsimp only [α]; field_simp [hγ.ne', hγμ.ne']
      rw [h1, h2, one_smul, add_smul, one_smul]
      abel
  rw [hasSingleValuedResolvent_iff]
  intro y
  obtain ⟨x, hx⟩ := hsing y
  have hres : resolvent F γ y = x := by
    rw [resolvent_def]
    split_ifs with hex
    · have hmem : hex.choose ∈ setResolvent F γ y := by
        simp only [setResolvent_def, mem_opInv_iff, mem_opAdd_iff, mem_ofFun_iff, id_eq,
          mem_opSmul_iff, exists_eq_left]
        obtain ⟨u, hu, heq⟩ := hex.choose_spec
        exact ⟨γ • u, ⟨u, hu, rfl⟩, heq⟩
      rwa [hx, mem_singleton_iff] at hmem
    · exfalso
      apply hex
      have hxmem : x ∈ setResolvent F γ y := hx ▸ mem_singleton x
      simp only [setResolvent_def, mem_opInv_iff, mem_opAdd_iff, mem_ofFun_iff, id_eq,
        mem_opSmul_iff, exists_eq_left] at hxmem
      obtain ⟨_, ⟨u, hu, rfl⟩, heq⟩ := hxmem
      exact ⟨x, u, hu, heq⟩
  rwa [hres]

/-- Inclusion characterization of `resolvent F γ y` for maximally $\mu$-monotone $F$ when
$\gamma > 0$ and $1 + \gamma\mu > 0$: $x = J_{\gamma F}(y) \iff \gamma^{-1}(y - x) \in F(x)$. -/
theorem IsMaximalGenMonotone.eq_resolvent_iff_mem {μ γ : ℝ} {F : H → Set H}
    (hF : IsMaximalGenMonotone μ F) (hγ : 0 < γ) (hγμ : 0 < 1 + γ * μ) {x y : H} :
    x = resolvent F γ y ↔ γ⁻¹ • (y - x) ∈ F x :=
  eq_comm.trans ((hasSingleValuedResolvent_of_isMaximalGenMonotone hF hγ hγμ).eq_iff_mem hγ.ne')

/-- Explicit inclusion $\gamma^{-1}(y - J_{\gamma F}(y)) \in F(J_{\gamma F}(y))$ for maximally
$\mu$-monotone $F$ when $\gamma > 0$ and $1 + \gamma\mu > 0$. -/
theorem IsMaximalGenMonotone.sub_resolvent_mem {μ γ : ℝ} {F : H → Set H}
    (hF : IsMaximalGenMonotone μ F) (hγ : 0 < γ) (hγμ : 0 < 1 + γ * μ) (y : H) :
    γ⁻¹ • (y - resolvent F γ y) ∈ F (resolvent F γ y) :=
  (hF.eq_resolvent_iff_mem hγ hγμ).mp rfl

/-- **Sum maximality for generalized monotone operators**: if $F : H \to \mathcal{P}(H)$ is
maximally $\mu_F$-monotone on a real Hilbert space and $G : H \to H$ is $\mu_G$-monotone and
$L$-Lipschitz, then $F + G$ is maximally $(\mu_F + \mu_G)$-monotone. -/
theorem isMaximalGenMonotone_add_ofFun {μ_F μ_G : ℝ} {L : ℝ≥0} {F : H → Set H} {G : H → H}
    (hF : IsMaximalGenMonotone μ_F F) (hG_mono : IsGenMonotone μ_G (ofFun G))
    (hG_lip : LipschitzWith L G) :
    IsMaximalGenMonotone (μ_F + μ_G) (opAdd F (ofFun G)) := by
  let F' : H → Set H := opAdd F (ofFun fun x ↦ -(μ_F • x))
  let G' : H → H := fun x ↦ G x - μ_G • x
  have hF' : IsMaximalMonotone F' :=
    isMaximalGenMonotone_iff_isMaximalMonotone_sub_smul_id.mp hF
  have hG'_mono : IsMonotoneOperator G' := by
    rw [← isSetMonotone_ofFun_iff]
    have h1 := isGenMonotone_iff_isSetMonotone_sub_smul_id.mp hG_mono
    have heq : opAdd (ofFun G) (ofFun fun x ↦ -(μ_G • x)) = ofFun G' := by
      rw [opAdd_ofFun]
      funext x
      simp [G', sub_eq_add_neg]
    rwa [heq] at h1
  have hG'_lip : LipschitzWith (L + Real.toNNReal |μ_G|) G' := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_add, Real.coe_toNNReal _ (abs_nonneg _), add_mul]
    have hsub : G' x - G' y = (G x - G y) - μ_G • (x - y) := by
      dsimp only [G']; rw [smul_sub]; abel
    rw [hsub]
    calc ‖(G x - G y) - μ_G • (x - y)‖ ≤ ‖G x - G y‖ + ‖μ_G • (x - y)‖ := norm_sub_le _ _
      _ ≤ (L : ℝ) * ‖x - y‖ + |μ_G| * ‖x - y‖ := by
        gcongr
        · simpa [dist_eq_norm] using hG_lip.dist_le_mul x y
        · rw [norm_smul, Real.norm_eq_abs]
  have hsum_max : IsMaximalMonotone (opAdd F' (ofFun G')) :=
    hF'.add_ofFun_of_lipschitzWith hG'_mono hG'_lip
  have hop_eq : opAdd F' (ofFun G') =
      opAdd (opAdd F (ofFun G)) (ofFun fun x ↦ -((μ_F + μ_G) • x)) := by
    funext x; ext w
    simp only [F', G', mem_opAdd_iff, mem_ofFun_iff]
    constructor
    · rintro ⟨_, ⟨u, hu, _, rfl, rfl⟩, _, rfl, rfl⟩
      exact ⟨u + G x, ⟨u, hu, G x, rfl, rfl⟩, -((μ_F + μ_G) • x), rfl, by
        rw [add_smul]; abel⟩
    · rintro ⟨_, ⟨u, hu, _, rfl, rfl⟩, _, rfl, rfl⟩
      exact ⟨u + -(μ_F • x), ⟨u, hu, -(μ_F • x), rfl, rfl⟩, G x - μ_G • x, rfl, by
        rw [add_smul]; abel⟩
  rw [hop_eq] at hsum_max
  exact isMaximalGenMonotone_iff_isMaximalMonotone_sub_smul_id.mpr hsum_max

end Hilbert

end GeneralizedMonotone

end Papers.arxiv_2503_08432
