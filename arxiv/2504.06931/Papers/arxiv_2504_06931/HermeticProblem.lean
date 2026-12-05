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

public import Papers.arxiv_2504_06931.BigLocalProblem
public import Papers.arxiv_2504_06931.Hermeticity

/-!
# Solution of the $\ell$–$L$–$\mathbb{L}$-Problem in Hermetic Metric Spaces

This module formalizes under standard Lean axioms the solution of the
$\ell$–$L$–$\mathbb{L}$-problem on hermetic metric spaces using centered Takagi–van der Waerden
functions.

Given a hermetic metric space $X$ ($H(X) > 0$) and a subset $A \subseteq X$:
- Whenever $A \subseteq X^d$ contains no isolated points of $X$, $1 < b < a$, $2 \le c$, and
  $1 / (b - 1) + 2b / (a - b) < H(X) / 8$, every centered Takagi–van der Waerden function
  $f \colon X \to \mathbb{R}$ of type $(a, b, c)$ centered at $A$ satisfies
  $A \subseteq \ell^\infty(f)$ (`subset_littleLipInfSet_of_isCenteredTW_of_lt_hermeticity`); when
  $A$ is also closed, all three Lipschitz infinity sets coincide with $A$:
  $\ell^\infty(f) = L^\infty(f) = \mathbb{L}^\infty(f) = A$
  (`littleLipInfSet_eq_and_bigLipInfSet_eq_and_localLipInfSet_eq_of_isCenteredTW`,
  `exists_pos_forall_isCenteredTW_littleLipInfSet_eq`).
- We also formalize the obstruction (`not_exists_mem_twOpenBall_abs_infDist_sub_ge_of_gt_eight_div`,
  `not_exists_mem_twOpenBall_abs_infDist_sub_ge_real_zero`) showing why the rescaled step
  $\varepsilon_n = \alpha / a^n$ in the proof of Theorem 5.4 (`centeredTW.tex`, lines 868–900)
  cannot apply Lemma 5.3 to the $(1 / a^n)$-separated set $S_n$ once $\alpha > 8 / \lambda$.
- Choosing $b = 1 + 16 / H(X)$, $a = b + 64b / H(X)$, and $c = 2$ ensures
  $1 / (b - 1) + 2b / (a - b) = 3 H(X) / 32 < H(X) / 8$, proving Theorem 5.5 unconditionally: in
  any hermetic metric space $X$, a subset $A \subseteq X$ is closed and free of isolated points of
  $X$ if and only if there exists a continuous function $f \colon X \to \mathbb{R}$ with
  $\ell^\infty(f) = \mathbb{L}^\infty(f) = L^\infty(f) = A$
  (`isClosed_and_subset_derivedSet_iff_exists_littleLipInfSet_localLipInfSet_bigLipInfSet`).
- Specializing to real normed vector spaces (`isHermetic_of_normedSpace`), we deduce the
  normed-space characterization
  (`isClosed_and_subset_derivedSet_iff_exists_littleLipInfSet_eq_of_normedSpace`,
  `isClosed_iff_exists_littleLipInfSet_eq_of_normedSpace`) and exhibit a concrete centered
  Takagi–van der Waerden function of type $(1105, 17, 2)$ on $\mathbb{R}$ centered at $[0, 1]$
  with $\ell^\infty(f) = L^\infty(f) = \mathbb{L}^\infty(f) = [0, 1]$
  (`exists_centeredTW_littleLipInfSet_unitInterval`).

## Main declarations

Inside `namespace Papers.arxiv_2504_06931`:

* `subset_littleLipInfSet_of_isCenteredTW_of_lt_hermeticity`: inclusion $A \subseteq \ell^\infty(f)$
  for centered Takagi–van der Waerden functions on hermetic spaces.
* `littleLipInfSet_eq_and_bigLipInfSet_eq_and_localLipInfSet_eq_of_isCenteredTW` and
  `exists_pos_forall_isCenteredTW_littleLipInfSet_eq`: equality
  $\ell^\infty(f) = L^\infty(f) = \mathbb{L}^\infty(f) = A$ under the sharp parameter bound
  $1 / (b - 1) + 2b / (a - b) < H(X) / 8$.
* `not_exists_mem_twOpenBall_abs_infDist_sub_ge_of_gt_eight_div` and
  `not_exists_mem_twOpenBall_abs_infDist_sub_ge_real_zero`: obstruction to applying Lemma 5.3 to
  $S_n$ at rescaled radius $\alpha / a^n$ when $\alpha > 8 / \lambda$.
* `isClosed_and_subset_derivedSet_iff_exists_littleLipInfSet_localLipInfSet_bigLipInfSet`:
  complete characterization of simultaneous infinity sets $\ell^\infty(f) = \mathbb{L}^\infty(f) =
  L^\infty(f)$ in hermetic metric spaces.
* `isClosed_and_subset_derivedSet_iff_exists_littleLipInfSet_eq_of_normedSpace`,
  `derivedSet_univ_normedSpace`, and `isClosed_iff_exists_littleLipInfSet_eq_of_normedSpace`:
  specializations to real normed vector spaces.
* `exists_centeredTW_littleLipInfSet_unitInterval`: concrete witness on $\mathbb{R}$ centered at
  $[0, 1]$ with parameters $(a, b, c) = (1105, 17, 2)$.

## Source correspondence

* Abstract (line 250) & Introduction (lines 348–349) of `arXiv:2504.06931v1` — normed-space
  corollaries: `isClosed_and_subset_derivedSet_iff_exists_littleLipInfSet_eq_of_normedSpace`,
  `isClosed_iff_exists_littleLipInfSet_eq_of_normedSpace`.
* Theorem 5.4 (`centeredTW.tex`, lines 836–941) —
  `subset_littleLipInfSet_of_isCenteredTW_of_lt_hermeticity`,
  `littleLipInfSet_eq_and_bigLipInfSet_eq_and_localLipInfSet_eq_of_isCenteredTW`,
  `exists_pos_forall_isCenteredTW_littleLipInfSet_eq`,
  `not_exists_mem_twOpenBall_abs_infDist_sub_ge_of_gt_eight_div`.
* Theorem 5.5 (`centeredTW.tex`, lines 943–951) —
  `isClosed_and_subset_derivedSet_iff_exists_littleLipInfSet_localLipInfSet_bigLipInfSet`.

## Formalization Notes

* In the proof of Theorem 5.4 (`centeredTW.tex`, lines 868–900 of `arXiv:2504.06931v1`), the
  authors introduce $\alpha > 0$ satisfying $1 / (b - 1) + 2b / (\alpha (a - b)) < H(X) / 8$, set
  $\varepsilon_n = \alpha / a^n$, and apply Lemma 5.3 to $E = S_n$ at scale
  $\varepsilon = \varepsilon_n$. However, $S_n$ is maximal $(1 / a^n)$-separated in $G_n$ rather
  than maximal $(\alpha / a^n)$-separated: since $S_n$ is $(1 / a^n)$-dense in $G_n$, every
  $u, x \in G_n$ satisfies $|d(u, S_n) - d(x, S_n)| < 1 / a^n$, so no $u \in G_n$ can satisfy
  $|d(u, S_n) - d(x, S_n)| \ge \lambda \varepsilon_n / 8$ once $\alpha > 8 / \lambda$
  (`not_exists_mem_twOpenBall_abs_infDist_sub_ge_of_gt_eight_div`). Restricting Theorem 5.4 to the
  $\alpha = 1$ parameter regime $1 / (b - 1) + 2b / (a - b) < H(X) / 8$ aligns $\varepsilon_n =
  1 / a^n$ with the separation scale of $S_n$ (`exists_pos_forall_isCenteredTW_littleLipInfSet_eq`),
  and Theorem 5.5
  (`isClosed_and_subset_derivedSet_iff_exists_littleLipInfSet_localLipInfSet_bigLipInfSet`)
  holds unconditionally as stated by choosing $b = 1 + 16 / H(X)$ and $a = b + 64b / H(X)$.
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2504_06931

section MetricSpace

variable {X : Type*} [MetricSpace X]

/-! ### Helper Bounds for Node Distances and Scale Selection -/

private lemma infDist_twNodeSet_eq_infDist_S_of_mem_closedBall {A : Set X} {a c : ℝ} (ha : 0 < a)
    (hc : 2 ≤ c) {S : ℕ → Set X} (hS : IsCenteredTWSeq a c A S) {n : ℕ} {x v : X} (hxA : x ∈ A)
    (hv : v ∈ Metric.closedBall x (1 / a ^ n)) :
    Metric.infDist v (twNodeSet c a A S n) = Metric.infDist v (S n) := by
  have hc0 : 0 < c := by linarith
  have han_pos : 0 < a ^ n := pow_pos ha n
  have hv_dist : dist v x ≤ 1 / a ^ n := Metric.mem_closedBall.mp hv
  have hvG : v ∈ twOpenBall c a A n := by
    rw [mem_twOpenBall_iff]
    refine ⟨x, hxA, ?_⟩
    have hlt : 1 / a ^ n < c / a ^ n := div_lt_div_of_pos_right (by linarith) han_pos
    exact hv_dist.trans_lt hlt
  have hv_lt : Metric.infDist v (S n) < 1 / a ^ n := infDist_lt_of_mem_twOpenBall ha hS hvG
  obtain ⟨s₀, hs₀, -⟩ := exists_dist_lt_of_mem_twOpenBall ha hS hvG
  have hSne : (S n).Nonempty := ⟨s₀, hs₀⟩
  let _ : Nonempty X := ⟨x⟩
  refine le_antisymm
    ((Metric.le_infDist hSne).mpr fun s hs ↦
      Metric.infDist_le_dist_of_mem (subset_twNodeSet_right c a A S n hs)) ?_
  refine (Metric.le_infDist (twNodeSet_nonempty ha hS n)).mpr fun t ht ↦ ?_
  rcases mem_twNodeSet_iff.mp ht with htF | htS
  · have htx : c / a ^ n ≤ dist t x := le_dist_of_mem_twComplBall hxA htF
    have h2 : 2 / a ^ n ≤ c / a ^ n := div_le_div_of_nonneg_right hc han_pos.le
    have htri : dist t x ≤ dist v t + dist v x := by
      rw [dist_comm v t]
      exact dist_triangle t v x
    have h1 : 1 / a ^ n ≤ dist v t := by
      have htwo : 2 / a ^ n = 1 / a ^ n + 1 / a ^ n := by ring
      linarith
    exact hv_lt.le.trans h1
  · exact Metric.infDist_le_dist_of_mem htS

private lemma exists_nat_pos_one_div_pow_lt_le {a r : ℝ} (ha : 1 < a) (hr0 : 0 < r) (hr1 : r ≤ 1) :
    ∃ n : ℕ, 1 ≤ n ∧ 1 / a ^ n < r ∧ r ≤ 1 / a ^ (n - 1) := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hinv_nonneg : 0 ≤ a⁻¹ := inv_nonneg.mpr ha0.le
  have hinv_lt : a⁻¹ < 1 := inv_lt_one_of_one_lt₀ ha
  have hlim : Tendsto (fun k : ℕ ↦ 1 / a ^ (k + 1)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun k : ℕ ↦ (a⁻¹) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hinv_nonneg hinv_lt
    have hmul : Tendsto (fun k : ℕ ↦ a⁻¹ * (a⁻¹) ^ k) atTop (𝓝 (a⁻¹ * 0)) :=
      hpow.const_mul a⁻¹
    rw [mul_zero] at hmul
    refine hmul.congr fun k ↦ ?_
    rw [pow_succ', one_div, mul_inv, inv_pow]
  have hex : ∃ k : ℕ, 1 / a ^ (k + 1) < r :=
    (hlim.eventually (gt_mem_nhds hr0)).exists
  classical
  let k : ℕ := Nat.find hex
  refine ⟨k + 1, Nat.succ_le_succ (Nat.zero_le k), Nat.find_spec hex, ?_⟩
  rw [Nat.add_sub_cancel]
  rcases Nat.eq_zero_or_pos k with hk0 | hk
  · rw [hk0]
    simpa using hr1
  · have hnot : ¬ (1 / a ^ ((k - 1) + 1) < r) :=
      Nat.find_min hex (Nat.sub_lt hk zero_lt_one)
    rw [Nat.sub_add_cancel hk] at hnot
    exact not_lt.mp hnot

/-! ### Divergence of $\mathrm{lip}\, f$ on $A$ in Hermetic Metric Spaces -/

/-- If `X` is a hermetic metric space, `A ⊆ derivedSet Set.univ` contains no isolated points of
`X`, `1 < b < a`, `2 ≤ c`, and `1 / (b - 1) + 2 * b / (a - b) < hermeticity X / 8`, then every
centered Takagi–van der Waerden function `f` of type `(a, b, c)` centered at `A` satisfies
`A ⊆ littleLipInfSet f`. -/
theorem subset_littleLipInfSet_of_isCenteredTW_of_lt_hermeticity (hX : IsHermetic X)
    {A : Set X} (hA_noniso : A ⊆ derivedSet (Set.univ : Set X)) {a b c : ℝ} (hb : 1 < b)
    (hab : b < a) (hc : 2 ≤ c)
    (hparam : 1 / (b - 1) + 2 * b / (a - b) < hermeticity X / 8)
    {f : X → ℝ} (hf : IsCenteredTW a b c A f) :
    A ⊆ littleLipInfSet f := by
  rcases isCenteredTW_iff.mp hf with ⟨S, hS, rfl⟩
  have ha1 : 1 < a := hb.trans hab
  have ha0 : 0 < a := zero_lt_one.trans ha1
  have hb0 : 0 < b := zero_lt_one.trans hb
  have hb_sub_pos : 0 < b - 1 := sub_pos.mpr hb
  have hab_pos : 0 < a - b := sub_pos.mpr hab
  have hH_pos : 0 < hermeticity X := isHermetic_iff.mp hX
  set m₀ : ℝ := 1 / (b - 1) + 2 * b / (a - b)
  have hm₀_pos : 0 < m₀ := by positivity
  set lam : ℝ := (8 * m₀ + hermeticity X) / 2
  have hlam0 : 0 < lam := by dsimp [lam]; linarith
  have hlam_lt_H : lam < hermeticity X := by dsimp [lam]; linarith
  set γ : ℝ := lam / 8 - m₀
  have hγ_pos : 0 < γ := by dsimp [γ, lam]; linarith
  intro x hxA
  rw [mem_littleLipInfSet_iff]
  have hx_der : x ∈ derivedSet (Set.univ : Set X) := hA_noniso hxA
  have hlam_at : lam < hermeticityAt X x :=
    hlam_lt_H.trans_le (hermeticity_le_hermeticityAt hx_der)
  set R : ℝ := hermeticRadius X x lam
  have hR_pos : 0 < R := hermeticRadius_pos hlam0 hlam_at
  refine littleLipDeriv_eq_top_of_forall_Ioo fun M ↦ ?_
  have hdiv : Tendsto (fun n : ℕ ↦ (γ / a) * b ^ n) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (div_pos hγ_pos ha0) (tendsto_pow_atTop_atTop_of_one_lt hb)
  obtain ⟨N, hN⟩ := (hdiv.eventually_ge_atTop M).exists
  set δ : ℝ := min (min 1 R) (1 / a ^ N)
  have hδ_pos : 0 < δ := lt_min (lt_min zero_lt_one hR_pos) (one_div_pos.mpr (pow_pos ha0 N))
  refine ⟨δ, hδ_pos, fun r hr ↦ ?_⟩
  have hr0 : 0 < r := hr.1
  have hr_lt_δ : r < δ := hr.2
  have hr_le_one : r ≤ 1 := hr_lt_δ.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hr_lt_R : r < R := hr_lt_δ.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hr_lt_aN : r < 1 / a ^ N := hr_lt_δ.trans_le (min_le_right _ _)
  obtain ⟨n, hn1, hε_lt_r, hr_le_prev⟩ := exists_nat_pos_one_div_pow_lt_le ha1 hr0 hr_le_one
  set ε : ℝ := 1 / a ^ n
  have hε0 : 0 < ε := one_div_pos.mpr (pow_pos ha0 n)
  have hεR : ε ≤ R := (hε_lt_r.trans hr_lt_R).le
  have hsub : Metric.closedBall x ε ⊆ twOpenBall c a A n := by
    intro v hv
    rw [mem_twOpenBall_iff]
    refine ⟨x, hxA, ?_⟩
    have hvx : dist v x ≤ 1 / a ^ n := Metric.mem_closedBall.mp hv
    have hlt : 1 / a ^ n < c / a ^ n := div_lt_div_of_pos_right (by linarith) (pow_pos ha0 n)
    exact hvx.trans_lt hlt
  obtain ⟨u, hu_closed, -, hu_osc⟩ :=
    exists_mem_closedBall_abs_infDist_sub_ge_in hlam0 hlam_at hε0 hεR hsub (hS n)
  have hu_ball : u ∈ Metric.ball x r := by
    rw [Metric.mem_ball]
    exact (Metric.mem_closedBall.mp hu_closed).trans_lt hε_lt_r
  have hφx : Metric.infDist x (twNodeSet c a A S n) = Metric.infDist x (S n) :=
    infDist_twNodeSet_eq_infDist_S_of_mem_closedBall ha0 hc hS hxA
      (Metric.mem_closedBall_self hε0.le)
  have hφu : Metric.infDist u (twNodeSet c a A S n) = Metric.infDist u (S n) :=
    infDist_twNodeSet_eq_infDist_S_of_mem_closedBall ha0 hc hS hxA hu_closed
  have hφ_osc : lam * ε / 8 ≤
      |Metric.infDist u (twNodeSet c a A S n) - Metric.infDist x (twNodeSet c a A S n)| := by
    rwa [hφu, hφx]
  have hsn :
      |centeredTWPartialSum a b c A S n x - centeredTWPartialSum a b c A S n u| ≤
        (1 / (b - 1)) * (b ^ n * ε) := by
    have h1 := abs_centeredTWPartialSum_sub_le (a := a) (c := c) (A := A) (S := S) hb n x u
    have hux : dist x u ≤ ε := by
      rw [dist_comm]
      exact Metric.mem_closedBall.mp hu_closed
    have h2 : (b ^ n / (b - 1)) * dist x u ≤ (b ^ n / (b - 1)) * ε :=
      mul_le_mul_of_nonneg_left hux (div_nonneg (pow_nonneg hb0.le n) hb_sub_pos.le)
    have h3 : (b ^ n / (b - 1)) * ε = (1 / (b - 1)) * (b ^ n * ε) := by ring
    exact h1.trans (h2.trans_eq h3)
  have hrn :
      |centeredTWRemainder a b c A S (n + 1) x - centeredTWRemainder a b c A S (n + 1) u| ≤
        (2 * b / (a - b)) * (b ^ n * ε) := by
    have hrx0 : 0 ≤ centeredTWRemainder a b c A S (n + 1) x :=
      centeredTWRemainder_nonneg hb.le (n + 1) x
    have hru0 : 0 ≤ centeredTWRemainder a b c A S (n + 1) u :=
      centeredTWRemainder_nonneg hb.le (n + 1) u
    have hrx_le : centeredTWRemainder a b c A S (n + 1) x ≤ b ^ (n + 1) / ((a - b) * a ^ n) :=
      centeredTWRemainder_succ_le hb.le hab hS n x
    have hru_le : centeredTWRemainder a b c A S (n + 1) u ≤ b ^ (n + 1) / ((a - b) * a ^ n) :=
      centeredTWRemainder_succ_le hb.le hab hS n u
    have habs :
        |centeredTWRemainder a b c A S (n + 1) x - centeredTWRemainder a b c A S (n + 1) u| ≤
          centeredTWRemainder a b c A S (n + 1) x + centeredTWRemainder a b c A S (n + 1) u := by
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    have halg :
        b ^ (n + 1) / ((a - b) * a ^ n) + b ^ (n + 1) / ((a - b) * a ^ n) =
          (2 * b / (a - b)) * (b ^ n * ε) := by
      dsimp [ε]
      rw [pow_succ']
      have ha_ne : a ^ n ≠ 0 := (pow_pos ha0 n).ne'
      have hab_ne : a - b ≠ 0 := hab_pos.ne'
      field_simp
      ring
    exact habs.trans (by linarith)
  have hf_diff :
      centeredTWFun a b c A S u - centeredTWFun a b c A S x =
        b ^ n * (Metric.infDist u (twNodeSet c a A S n) -
            Metric.infDist x (twNodeSet c a A S n)) -
          (centeredTWPartialSum a b c A S n x - centeredTWPartialSum a b c A S n u) -
          (centeredTWRemainder a b c A S (n + 1) x - centeredTWRemainder a b c A S (n + 1) u) := by
    rw [centeredTWFun_eq_partialSum_add_term_add_remainder_succ hb.le hab hS n u,
      centeredTWFun_eq_partialSum_add_term_add_remainder_succ hb.le hab hS n x]
    ring
  have hterm_ge :
      (lam / 8) * (b ^ n * ε) ≤
        |b ^ n * (Metric.infDist u (twNodeSet c a A S n) -
          Metric.infDist x (twNodeSet c a A S n))| := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg hb0.le n)]
    have halg : (lam / 8) * (b ^ n * ε) = b ^ n * (lam * ε / 8) := by ring
    rw [halg]
    exact mul_le_mul_of_nonneg_left hφ_osc (pow_nonneg hb0.le n)
  have hlow_eps : γ * (b ^ n * ε) ≤ |centeredTWFun a b c A S x - centeredTWFun a b c A S u| := by
    rw [abs_sub_comm]
    have h1 :
        |b ^ n * (Metric.infDist u (twNodeSet c a A S n) -
            Metric.infDist x (twNodeSet c a A S n))| -
          |(centeredTWPartialSum a b c A S n x - centeredTWPartialSum a b c A S n u) +
            (centeredTWRemainder a b c A S (n + 1) x -
              centeredTWRemainder a b c A S (n + 1) u)| ≤
          |centeredTWFun a b c A S u - centeredTWFun a b c A S x| := by
      have h := abs_sub_abs_le_abs_sub
        (b ^ n * (Metric.infDist u (twNodeSet c a A S n) -
          Metric.infDist x (twNodeSet c a A S n)))
        ((centeredTWPartialSum a b c A S n x - centeredTWPartialSum a b c A S n u) +
          (centeredTWRemainder a b c A S (n + 1) x -
            centeredTWRemainder a b c A S (n + 1) u))
      rwa [← sub_sub, ← hf_diff] at h
    have h2 :
        |(centeredTWPartialSum a b c A S n x - centeredTWPartialSum a b c A S n u) +
            (centeredTWRemainder a b c A S (n + 1) x -
              centeredTWRemainder a b c A S (n + 1) u)| ≤
          |centeredTWPartialSum a b c A S n x - centeredTWPartialSum a b c A S n u| +
            |centeredTWRemainder a b c A S (n + 1) x -
              centeredTWRemainder a b c A S (n + 1) u| :=
      abs_add_le _ _
    have halg : γ * (b ^ n * ε) =
        (lam / 8) * (b ^ n * ε) - (1 / (b - 1)) * (b ^ n * ε) -
          (2 * b / (a - b)) * (b ^ n * ε) := by
      dsimp [γ, m₀]
      ring
    linarith
  have hr_div_le : r / a ≤ ε := by
    have hprev : r ≤ a * ε := by
      have hpow : a ^ (n - 1) * a = a ^ n := by
        conv_rhs => rw [← Nat.sub_add_cancel hn1, pow_succ]
      have hmul_eq : a * ε = 1 / a ^ (n - 1) := by
        dsimp [ε]
        rw [← hpow]
        field_simp [ha0.ne']
      exact hr_le_prev.trans_eq hmul_eq.symm
    exact (div_le_iff₀ ha0).mpr (by linarith)
  have hN_lt_n : N ≤ n := by
    by_contra! hn_lt_N
    have hpow : a ^ n ≤ a ^ N := pow_le_pow_right₀ ha1.le hn_lt_N.le
    have hle : 1 / a ^ N ≤ ε := one_div_le_one_div_of_le (pow_pos ha0 n) hpow
    linarith
  have hM_le_n : M ≤ (γ / a) * b ^ n :=
    hN.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb.le hN_lt_n) (div_nonneg hγ_pos.le ha0.le))
  have hMr : M * r ≤ |centeredTWFun a b c A S x - centeredTWFun a b c A S u| := by
    calc
      M * r ≤ ((γ / a) * b ^ n) * r := mul_le_mul_of_nonneg_right hM_le_n hr0.le
      _ = γ * (b ^ n * (r / a)) := by ring
      _ ≤ γ * (b ^ n * ε) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hr_div_le (pow_nonneg hb0.le n)) hγ_pos.le
      _ ≤ |centeredTWFun a b c A S x - centeredTWFun a b c A S u| := hlow_eps
  exact ofReal_le_lipAtScale_of_mem_ball hr0 hu_ball hMr

/-- In a hermetic metric space `X`, for any closed subset `A ⊆ derivedSet Set.univ`, parameters
`1 < b < a` and `2 ≤ c` satisfying `1 / (b - 1) + 2 * b / (a - b) < hermeticity X / 8`, and any
centered Takagi–van der Waerden function `f` of type `(a, b, c)` centered at `A`, all three
Lipschitz infinity sets equal `A`:
`littleLipInfSet f = A ∧ bigLipInfSet f = A ∧ localLipInfSet f = A`. -/
theorem littleLipInfSet_eq_and_bigLipInfSet_eq_and_localLipInfSet_eq_of_isCenteredTW
    (hX : IsHermetic X) {A : Set X} (hA_closed : IsClosed A)
    (hA_noniso : A ⊆ derivedSet (Set.univ : Set X)) {a b c : ℝ} (hb : 1 < b) (hab : b < a)
    (hc : 2 ≤ c) (hparam : 1 / (b - 1) + 2 * b / (a - b) < hermeticity X / 8)
    {f : X → ℝ} (hf : IsCenteredTW a b c A f) :
    littleLipInfSet f = A ∧ bigLipInfSet f = A ∧ localLipInfSet f = A := by
  have hsub_lit : A ⊆ littleLipInfSet f :=
    subset_littleLipInfSet_of_isCenteredTW_of_lt_hermeticity hX hA_noniso hb hab hc hparam hf
  have hlit_big : littleLipInfSet f ⊆ bigLipInfSet f := littleLipInfSet_subset_bigLipInfSet f
  have hbig_loc : bigLipInfSet f ⊆ localLipInfSet f := bigLipInfSet_subset_localLipInfSet f
  have hloc_sub : localLipInfSet f ⊆ A :=
    localLipInfSet_subset_of_isCenteredTW hA_closed hb hab (by linarith) hf
  exact ⟨Subset.antisymm (hlit_big.trans (hbig_loc.trans hloc_sub)) hsub_lit,
    Subset.antisymm (hbig_loc.trans hloc_sub) (hsub_lit.trans hlit_big),
    Subset.antisymm hloc_sub (hsub_lit.trans (hlit_big.trans hbig_loc))⟩

/-- Theorem 5.4 (repaired parameter range `1 / (b - 1) + 2 * b / (a - b) < hermeticity X / 8`):
given a hermetic metric space `X`, a closed subset `A ⊆ derivedSet Set.univ`, and real numbers
`1 < b < a` satisfying `1 / (b - 1) + 2 * b / (a - b) < hermeticity X / 8`, there exists `c > 0`
(namely `c = 2`) such that every centered Takagi–van der Waerden function `f` of type `(a, b, c)`
centered at `A` satisfies `littleLipInfSet f = A ∧ bigLipInfSet f = A ∧ localLipInfSet f = A`. -/
theorem exists_pos_forall_isCenteredTW_littleLipInfSet_eq (hX : IsHermetic X) {A : Set X}
    (hA_closed : IsClosed A) (hA_noniso : A ⊆ derivedSet (Set.univ : Set X)) {a b : ℝ}
    (hb : 1 < b) (hab : b < a)
    (hparam : 1 / (b - 1) + 2 * b / (a - b) < hermeticity X / 8) :
    ∃ c > 0, ∀ f : X → ℝ, IsCenteredTW a b c A f →
      littleLipInfSet f = A ∧ bigLipInfSet f = A ∧ localLipInfSet f = A :=
  ⟨2, zero_lt_two, fun _ hf ↦
    littleLipInfSet_eq_and_bigLipInfSet_eq_and_localLipInfSet_eq_of_isCenteredTW
      hX hA_closed hA_noniso hb hab le_rfl hparam hf⟩

/-! ### Obstruction to the Rescaled $\varepsilon_n = \alpha / a^n$ Step -/

/-- Because `S n` is `(1 / a ^ n)`-dense in `G_n = twOpenBall c a A n`, any two points `x, u ∈ G_n`
satisfy `|Metric.infDist u (S n) - Metric.infDist x (S n)| < 1 / a ^ n`. Consequently, whenever
`8 / lam < α` (with `0 < lam`), no `u ∈ G_n` can satisfy the rescaled lower bound
`lam * (α / a ^ n) / 8 ≤ |Metric.infDist u (S n) - Metric.infDist x (S n)|` written at lines
868–900 of `centeredTW.tex`. -/
theorem not_exists_mem_twOpenBall_abs_infDist_sub_ge_of_gt_eight_div {a c lam α : ℝ}
    (ha : 0 < a) (hlam : 0 < lam) (hα : 8 / lam < α) {A : Set X} {S : ℕ → Set X}
    (hS : IsCenteredTWSeq a c A S) (n : ℕ) {x : X} (hx : x ∈ twOpenBall c a A n) :
    ¬ ∃ u ∈ twOpenBall c a A n,
      lam * (α / a ^ n) / 8 ≤ |Metric.infDist u (S n) - Metric.infDist x (S n)| := by
  rintro ⟨u, hu, hge⟩
  have hxu : Metric.infDist u (S n) < 1 / a ^ n := infDist_lt_of_mem_twOpenBall ha hS hu
  have hxx : Metric.infDist x (S n) < 1 / a ^ n := infDist_lt_of_mem_twOpenBall ha hS hx
  have hnonneg_u : 0 ≤ Metric.infDist u (S n) := Metric.infDist_nonneg
  have hnonneg_x : 0 ≤ Metric.infDist x (S n) := Metric.infDist_nonneg
  have habs_lt : |Metric.infDist u (S n) - Metric.infDist x (S n)| < 1 / a ^ n := by
    rw [abs_lt]
    exact ⟨by linarith, by linarith⟩
  have han_pos : 0 < a ^ n := pow_pos ha n
  have h1_lt : 1 < lam * α / 8 := by
    have hmul : 8 < lam * α := by
      have h := (div_lt_iff₀ hlam).mp hα
      linarith
    linarith
  have hscale_gt : 1 / a ^ n < lam * (α / a ^ n) / 8 := by
    have heq : lam * (α / a ^ n) / 8 = (lam * α / 8) * (1 / a ^ n) := by ring
    rw [heq]
    nlinarith [one_div_pos.mpr han_pos]
  linarith

/-- Concrete instantiation on `ℝ` at `A = [0, 1]`, `n = 0`, `x = 0`, `lam = 1 / 2`, and `α = 17 >
16 = 8 / (1 / 2)` demonstrating that no `u ∈ G_0` satisfies
`lam * (α / a ^ 0) / 8 ≤ |Metric.infDist u (S 0) - Metric.infDist 0 (S 0)|`. -/
theorem not_exists_mem_twOpenBall_abs_infDist_sub_ge_real_zero {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    {S : ℕ → Set ℝ} (hS : IsCenteredTWSeq a c (Set.Icc (0 : ℝ) 1) S) :
    ¬ ∃ u ∈ twOpenBall c a (Set.Icc (0 : ℝ) 1) 0,
      (1 / 2 : ℝ) * (17 / a ^ 0) / 8 ≤ |Metric.infDist u (S 0) - Metric.infDist 0 (S 0)| := by
  have hx0 : (0 : ℝ) ∈ twOpenBall c a (Set.Icc (0 : ℝ) 1) 0 :=
    subset_twOpenBall hc ha (Set.Icc (0 : ℝ) 1) 0 ⟨le_rfl, zero_le_one⟩
  exact not_exists_mem_twOpenBall_abs_infDist_sub_ge_of_gt_eight_div ha (by norm_num) (by norm_num)
    hS 0 hx0

/-! ### Solution of the $\ell$–$L$–$\mathbb{L}$-Problem in Hermetic Spaces (Theorem 5.5) -/

/-- Theorem 5.5: in any hermetic metric space `X`, a subset `A` of `X` is closed and contains no
isolated points of `X` if and only if there exists a continuous function `f : X → ℝ` such that
$\ell^\infty(f) = \mathbb{L}^\infty(f) = L^\infty(f) = A$. -/
theorem isClosed_and_subset_derivedSet_iff_exists_littleLipInfSet_localLipInfSet_bigLipInfSet
    (hX : IsHermetic X) (A : Set X) :
    (IsClosed A ∧ A ⊆ derivedSet (Set.univ : Set X)) ↔
      ∃ f : X → ℝ, Continuous f ∧
        littleLipInfSet f = A ∧ localLipInfSet f = A ∧ bigLipInfSet f = A := by
  constructor
  · rintro ⟨hA_closed, hA_noniso⟩
    have hH : 0 < hermeticity X := isHermetic_iff.mp hX
    set H : ℝ := hermeticity X
    set b : ℝ := 1 + 16 / H
    set a : ℝ := b + 64 * b / H
    have hb : 1 < b := by
      dsimp [b]
      have : 0 < 16 / H := by positivity
      linarith
    have hb0 : 0 < b := zero_lt_one.trans hb
    have hab : b < a := by
      dsimp [a]
      have : 0 < 64 * b / H := by positivity
      linarith
    have hparam : 1 / (b - 1) + 2 * b / (a - b) < H / 8 := by
      have hb_sub : b - 1 = 16 / H := by dsimp [b]; ring
      have hab_sub : a - b = 64 * b / H := by dsimp [a]; ring
      rw [hb_sub, hab_sub]
      have h1 : 1 / (16 / H) = H / 16 := by field_simp [hH.ne']
      have h2 : 2 * b / (64 * b / H) = H / 32 := by
        field_simp [hH.ne', hb0.ne']
        norm_num
      rw [h1, h2]
      linarith
    obtain ⟨f, hf⟩ :=
      exists_isCenteredTW (a := a) (b := b) (c := 2) (hb.le.trans hab.le) zero_le_two A
    have hcont : Continuous f := continuous_of_isCenteredTW hb.le hab hf
    obtain ⟨hlit, hbig, hloc⟩ :=
      littleLipInfSet_eq_and_bigLipInfSet_eq_and_localLipInfSet_eq_of_isCenteredTW
        hX hA_closed hA_noniso hb hab le_rfl hparam hf
    exact ⟨f, hcont, hlit, hloc, hbig⟩
  · rintro ⟨f, -, -, hloc, -⟩
    exact ⟨hloc ▸ isClosed_localLipInfSet f, hloc ▸ localLipInfSet_subset_derivedSet f⟩

end MetricSpace

/-! ### Specializations to Normed Spaces and Concrete Witness on $\mathbb{R}$ -/

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Characterization of simultaneous infinity sets $\ell^\infty(f) = \mathbb{L}^\infty(f) =
L^\infty(f) = A$ in any real normed vector space `E`. -/
theorem isClosed_and_subset_derivedSet_iff_exists_littleLipInfSet_eq_of_normedSpace (A : Set E) :
    (IsClosed A ∧ A ⊆ derivedSet (Set.univ : Set E)) ↔
      ∃ f : E → ℝ, Continuous f ∧
        littleLipInfSet f = A ∧ localLipInfSet f = A ∧ bigLipInfSet f = A :=
  isClosed_and_subset_derivedSet_iff_exists_littleLipInfSet_localLipInfSet_bigLipInfSet
    isHermetic_of_normedSpace A

/-- Every point of a nontrivial real normed vector space `E` is non-isolated. -/
theorem derivedSet_univ_normedSpace [Nontrivial E] :
    derivedSet (Set.univ : Set E) = Set.univ := by
  refine Subset.antisymm (subset_univ _) fun x _ ↦ ?_
  rw [mem_derivedSet_univ_iff_forall_pos]
  intro r hr
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  refine ⟨x + (r / (2 * ‖v‖)) • v, ?_, ?_⟩
  · intro h
    have hsmul : (r / (2 * ‖v‖)) • v = 0 := by
      have h' := congrArg (· - x) h
      simpa using h'
    rcases smul_eq_zero.mp hsmul with hc | hv0
    · have hc_pos : 0 < r / (2 * ‖v‖) := by positivity
      exact hc_pos.ne' hc
    · exact hv hv0
  · rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hmul : r / (2 * ‖v‖) * ‖v‖ = r / 2 := by
      field_simp [hv_pos.ne']
    rw [hmul]
    linarith

/-- In any nontrivial real normed vector space `E`, a subset `A ⊆ E` is closed if and only if there
exists a continuous function `f : E → ℝ` with
$\ell^\infty(f) = \mathbb{L}^\infty(f) = L^\infty(f) = A$. -/
theorem isClosed_iff_exists_littleLipInfSet_eq_of_normedSpace [Nontrivial E] (A : Set E) :
    IsClosed A ↔
      ∃ f : E → ℝ, Continuous f ∧
        littleLipInfSet f = A ∧ localLipInfSet f = A ∧ bigLipInfSet f = A := by
  rw [← isClosed_and_subset_derivedSet_iff_exists_littleLipInfSet_eq_of_normedSpace A,
    derivedSet_univ_normedSpace]
  exact ⟨fun h ↦ ⟨h, subset_univ A⟩, fun h ↦ h.1⟩

end NormedSpace

section RealSpecialization

/-- Concrete intended-domain witness on `ℝ`: there exists a continuous centered Takagi–van der
Waerden function `f : ℝ → ℝ` of type `(1105, 17, 2)` centered at `[0, 1]` whose little, big, and
local Lipschitz infinity sets all equal `[0, 1]`. -/
theorem exists_centeredTW_littleLipInfSet_unitInterval :
    ∃ f : ℝ → ℝ, IsCenteredTW 1105 17 2 (Set.Icc 0 1) f ∧
      Continuous f ∧ littleLipInfSet f = Set.Icc 0 1 ∧
      bigLipInfSet f = Set.Icc 0 1 ∧ localLipInfSet f = Set.Icc 0 1 := by
  obtain ⟨f, hf⟩ := exists_isCenteredTW (X := ℝ) (a := 1105) (b := 17) (c := 2)
    (by norm_num) (by norm_num) (Set.Icc 0 1)
  have hcont : Continuous f := continuous_of_isCenteredTW (by norm_num) (by norm_num) hf
  have hnoniso : Set.Icc (0 : ℝ) 1 ⊆ derivedSet (Set.univ : Set ℝ) := by
    rw [derivedSet_univ_real]
    exact subset_univ _
  have hparam : (1 : ℝ) / (17 - 1) + 2 * 17 / (1105 - 17) < hermeticity ℝ / 8 := by
    rw [hermeticity_eq_one_of_normedSpace]
    norm_num
  obtain ⟨hlit, hbig, hloc⟩ :=
    littleLipInfSet_eq_and_bigLipInfSet_eq_and_localLipInfSet_eq_of_isCenteredTW
      isHermetic_of_normedSpace isClosed_Icc hnoniso (by norm_num) (by norm_num) le_rfl hparam hf
  exact ⟨f, hf, hcont, hlit, hbig, hloc⟩

end RealSpecialization

end Papers.arxiv_2504_06931
