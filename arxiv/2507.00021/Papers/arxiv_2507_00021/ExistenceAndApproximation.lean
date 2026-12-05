module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Villa-Morales, Manuel Ramírez-Aranda,
   "An Application of Fractional Calculus to Column Theory", arXiv:2507.00021 (v1),
   https://arxiv.org/abs/2507.00021. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_00021.GammaMonotonicityAndBounds

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Existence and Polynomial Approximation of the Critical Buckling Eigenvalue

Formalizes Section 3 of José Villa-Morales and Manuel Ramírez-Aranda,
*An Application of Fractional Calculus to Column Theory* (`arXiv:2507.00021v1`):

1. **Canonical root selector and odd-degree root existence**: defines `truncRoot` and proves
   that every odd-degree truncation $p_{2m+1}$ admits a smallest positive root for $\alpha < 3$.
2. **Existence and localization of the first positive root of $p_\infty$ (`Theorem 3.5`)**:
   under `AssumptionA α n₀ r₀` with $\alpha \in (0, 1]$, proves that $p_{n_0 + 1}$ has a smallest
   positive root $r_{n_0 + 1} \in (0, r_{n_0})$, that $p_\infty$ has a smallest positive root
   $s_0 \in (r_{n_0 + 1}, r_{n_0})$, and that $(r_{n_0 + 2n + 1})_{n \ge 0}$ increases strictly
   to $s_0$.
3. **Assumption B and two-sided convergence (`Theorem 3.6`)**: under `AssumptionB α n₀ r₀ r₁`,
   proves that $p'_\infty(s_0) < 0$, every $p_n$ ($n \ge n_0$) has a unique smallest positive
   root $r_n \in (0, r_{n_0}]$, $(r_{n_0 + 2m})_{m \ge 0}$ decreases strictly to $s_0$,
   $\lim_{n \to \infty} (r_{n+1} - r_n) = 0$, and $|r_{\tilde{n}} - r_{\tilde{n}+1}| < \varepsilon$
   implies $|s_0 - r_{\tilde{n}}| < \varepsilon$ (yielding an explicit error bound on the
   critical buckling force $P = EI\,\Gamma(2 - \alpha)\frac{s_0}{l^2}$).

## Main declarations

- `truncRoot`, `truncRoot_isSmallestPosRoot`, `exists_odd_approxPoly_smallestPosRoot`: canonical
  smallest positive root selector $r_n$ and unconditional odd-degree root existence ($\alpha < 3$).
- `exists_odd_root_zero`, `exists_limitSeries_smallestPosRoot`, `tendsto_odd_roots_limitSeries`:
  existence of $r_{n_0 + 1}$, localization $s_0 \in (r_{n_0 + 1}, r_{n_0})$, and convergence
  $r_{n_0 + 2n + 1} \uparrow s_0$.
- `AssumptionB`, `exists_approxPoly_smallestPosRoot_of_ge`, `tendsto_approxPoly_root_diff`,
  `approx_limitSeries_root_error`, `criticalBucklingForce_approx_error`: two-sided convergence
  $r_{n+1} - r_n \to 0$ and guaranteed eigenvalue and critical-load error bounds.

## Source correspondence

- `Vigas2_v2.tex` Section 3: `exists_odd_approxPoly_smallestPosRoot`,
  `exists_odd_root_zero`, `exists_limitSeries_smallestPosRoot`, `tendsto_odd_roots_limitSeries`.
- `Vigas2_v2.tex` Section 3 (`Assumption B`, eqs. `\label{elim}`–`\label{aproot}`):
  `AssumptionB`, `exists_approxPoly_smallestPosRoot_of_ge`, `tendsto_approxPoly_root_diff`,
  `approx_limitSeries_root_error`, `criticalBucklingForce_approx_error`.

-/

@[expose] public section

namespace Papers.arxiv_2507_00021

open Filter Set
open scoped Topology

/-! ### Canonical Truncation Root Selector and Existence of $r_{n_0 + 1}$ -/

/-- Canonical selector for the smallest positive root $r_n$ of $p_n$ in $(0, b]$. -/
noncomputable def truncRoot (α : ℝ) (n : ℕ) (b : ℝ) : ℝ :=
  sInf {x ∈ Icc 0 b | approxPoly α n x = 0}

/-- Whenever $b > 0$ and $p_n(b) \le 0$, `truncRoot α n b` lies in $(0, b]$ and is the unique
smallest positive root of `approxPoly α n`. -/
theorem truncRoot_isSmallestPosRoot {α : ℝ} (n : ℕ) {b : ℝ} (hb : 0 < b)
    (hfb : approxPoly α n b ≤ 0) :
    truncRoot α n b ∈ Ioc 0 b ∧ IsSmallestPosRoot (approxPoly α n) (truncRoot α n b) := by
  obtain ⟨r, hr_mem, hr_root⟩ := exists_isSmallestPosRoot_of_nonpos hb
    (continuous_approxPoly α n).continuousOn (by simp) hfb
  have huniq : truncRoot α n b = r := by
    let Z : Set ℝ := {x ∈ Icc 0 b | approxPoly α n x = 0}
    have hZ_closed : IsClosed Z :=
      isClosed_Icc.inter (isClosed_singleton.preimage (continuous_approxPoly α n))
    have hZ_bdd : BddBelow Z := ⟨0, fun x hx ↦ hx.1.1⟩
    have hsInf_mem : truncRoot α n b ∈ Z :=
      hZ_closed.csInf_mem ⟨r, ⟨hr_mem.1.le, hr_mem.2⟩, hr_root.2.1⟩ hZ_bdd
    refine IsSmallestPosRoot.unique ⟨lt_of_le_of_ne hsInf_mem.1.1 fun heq ↦ ?_, hsInf_mem.2,
      fun x hx0 hxr hfx ↦
        not_lt_of_ge (csInf_le hZ_bdd ⟨⟨hx0.le, hxr.le.trans hsInf_mem.1.2⟩, hfx⟩) hxr⟩ hr_root
    have : approxPoly α n 0 = 0 := by simpa [← heq] using hsInf_mem.2
    simp at this
  rw [huniq]
  exact ⟨hr_mem, hr_root⟩

/-- Unconditional existence of a smallest positive root $r_{2m+1} > 0$ of every odd-degree
truncation $p_{2m+1}$ for $\alpha < 3$ (`Section 3`). -/
theorem exists_odd_approxPoly_smallestPosRoot {α : ℝ} (hα : α < 3) (m : ℕ) :
    ∃ r : ℝ, IsSmallestPosRoot (approxPoly α (2 * m + 1)) r := by
  set S : ℝ := ∑ k ∈ Finset.range (2 * m + 1), seriesCoeff α k
  set a : ℝ := seriesCoeff α (2 * m + 1)
  have ha : 0 < a := seriesCoeff_pos hα (2 * m + 1)
  set b : ℝ := 1 + S / a
  have hb1 : 1 ≤ b := le_add_of_nonneg_right
    (div_nonneg (Finset.sum_nonneg fun k _ ↦ (seriesCoeff_pos hα k).le) ha.le)
  have hp_even : approxPoly α (2 * m) b ≤ S * b ^ (2 * m) := by
    rw [approxPoly_def, Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have h1 : (-1 : ℝ) ^ k * seriesCoeff α k ≤ seriesCoeff α k := by
      rcases neg_one_pow_eq_or ℝ k with h | h <;> simp [h, (seriesCoeff_pos hα k).le]
    exact mul_le_mul h1 (pow_le_pow_right₀ hb1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
      (by positivity) (seriesCoeff_pos hα k).le
  have hab : a * b = a + S := by dsimp [b]; field_simp [ha.ne']
  have hp_odd : approxPoly α (2 * m + 1) b < 0 := by
    rw [approxPoly_succ, Odd.neg_one_pow ⟨m, rfl⟩]
    have hdom : S * b ^ (2 * m) < a * b ^ (2 * m + 1) := by
      rw [show a * b ^ (2 * m + 1) = (a * b) * b ^ (2 * m) by rw [pow_succ']; ring]
      exact mul_lt_mul_of_pos_right (by linarith) (pow_pos (by linarith) (2 * m))
    change approxPoly α (2 * m) b + -1 * a * b ^ (2 * m + 1) < 0
    linarith
  obtain ⟨r, _, hr⟩ := exists_isSmallestPosRoot_of_nonpos (by linarith)
    (continuous_approxPoly α (2 * m + 1)).continuousOn (by simp) hp_odd.le
  exact ⟨r, hr⟩

/-- Existence of the smallest positive root $r_{n_0 + 1} \in (0, r_{n_0})$ of $p_{n_0 + 1}$ under
`AssumptionA α n₀ r₀` for $\alpha \le 1$. -/
theorem exists_odd_root_zero {α : ℝ} (hα1 : α ≤ 1)
    {n₀ : ℕ} {r₀ : ℝ} (hA : AssumptionA α n₀ r₀) :
    truncRoot α (n₀ + 1) r₀ ∈ Ioo 0 r₀ ∧
      IsSmallestPosRoot (approxPoly α (n₀ + 1)) (truncRoot α (n₀ + 1) r₀) := by
  have hodd : Odd (n₀ + 1) := hA.even_n₀.add_one
  have hp_neg : approxPoly α (n₀ + 1) r₀ < 0 := by
    rw [approxPoly_succ, hodd.neg_one_pow, hA.isRoot.2.1]
    have ha : 0 < seriesCoeff α (n₀ + 1) := seriesCoeff_pos (by linarith) _
    have hr : 0 < r₀ ^ (n₀ + 1) := pow_pos hA.isRoot.1 _
    nlinarith
  obtain ⟨hmem, hroot⟩ := truncRoot_isSmallestPosRoot (n₀ + 1) hA.isRoot.1 hp_neg.le
  have hne : truncRoot α (n₀ + 1) r₀ ≠ r₀ := fun h ↦ by
    have : approxPoly α (n₀ + 1) r₀ = 0 := h ▸ hroot.2.1
    linarith
  exact ⟨⟨hmem.1, lt_of_le_of_ne hmem.2 hne⟩, hroot⟩

/-! ### Localization of $s_0$ and Odd-Root Convergence (`Theorem 3.5`) -/

/-- **Existence and localization of the first positive root of $p_\infty$ (`Theorem 3.5`, Part I)**:
under `AssumptionA α n₀ r₀` with $\alpha \in (0, 1]$ and $r_1$ the smallest positive root of
$p_{n_0 + 1}$, $p_\infty$ admits a unique smallest positive root $s_0$, and $s_0 \in (r_1, r_0)$. -/
theorem exists_limitSeries_smallestPosRoot {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {n₀ : ℕ} {r₀ r₁ : ℝ} (hA : AssumptionA α n₀ r₀)
    (hr₁ : IsSmallestPosRoot (approxPoly α (n₀ + 1)) r₁) :
    ∃! s₀ : ℝ, IsSmallestPosRoot (limitSeries α) s₀ ∧ s₀ ∈ Ioo r₁ r₀ := by
  have hlim_r₀ : limitSeries α r₀ < 0 := by
    have hlt := limitSeries_lt_approxPoly_even hα0 hα1 hA 0 hA.isRoot.1 le_rfl
    simpa [hA.isRoot.2.1] using hlt
  obtain ⟨s₀, hs₀_mem, hs₀_root⟩ := exists_isSmallestPosRoot_of_nonpos hA.isRoot.1
    (continuous_limitSeries hα0 hα1).continuousOn (by simp) hlim_r₀.le
  have hs₀_lt_r₀ : s₀ < r₀ := by
    refine lt_of_le_of_ne hs₀_mem.2 fun h ↦ ?_
    have : limitSeries α r₀ = 0 := h ▸ hs₀_root.2.1
    linarith
  have hr₁_lt_s₀ : r₁ < s₀ := by
    by_contra hle
    push Not at hle
    have hp_neg : approxPoly α (n₀ + 1) s₀ < 0 := by
      have hlt := approxPoly_odd_lt_limitSeries hα0 hα1 hA 0 hs₀_root.1 hs₀_mem.2
      simpa [hs₀_root.2.1] using hlt
    rcases eq_or_lt_of_le hle with rfl | hlt
    · linarith [hr₁.2.1]
    · have hp_pos := hr₁.pos_of_lt (continuous_approxPoly α (n₀ + 1)).continuousOn
        (by simp) hs₀_root.1.le hlt
      linarith
  refine ⟨s₀, ⟨hs₀_root, hr₁_lt_s₀, hs₀_lt_r₀⟩, fun s' hs' ↦ hs'.1.unique hs₀_root⟩

private lemma odd_root_props_of_assumptionA {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {n₀ : ℕ} {r₀ s₀ : ℝ} (hA : AssumptionA α n₀ r₀)
    (hs₀ : IsSmallestPosRoot (limitSeries α) s₀) (hs₀_le_r₀ : s₀ ≤ r₀) (n : ℕ) :
    IsSmallestPosRoot (approxPoly α (n₀ + 2 * n + 1)) (truncRoot α (n₀ + 2 * n + 1) r₀) ∧
      truncRoot α (n₀ + 2 * n + 1) r₀ < s₀ := by
  have hp_s₀ : approxPoly α (n₀ + 2 * n + 1) s₀ < 0 := by
    have hlt := approxPoly_odd_lt_limitSeries hα0 hα1 hA n hs₀.1 hs₀_le_r₀
    rwa [hs₀.2.1] at hlt
  obtain ⟨rs, hrs_mem, hrs_root⟩ := exists_isSmallestPosRoot_of_nonpos hs₀.1
    (continuous_approxPoly α (n₀ + 2 * n + 1)).continuousOn (by simp) hp_s₀.le
  have hrs_lt_s₀ : rs < s₀ := lt_of_le_of_ne hrs_mem.2 fun h ↦ by
    have : approxPoly α (n₀ + 2 * n + 1) s₀ = 0 := h ▸ hrs_root.2.1
    linarith
  have hp_r₀_neg : approxPoly α (n₀ + 2 * n + 1) r₀ < 0 := by
    have hlt := approxPoly_odd_lt_limitSeries hα0 hα1 hA n hA.isRoot.1 le_rfl
    have hlim_r₀ := limitSeries_lt_approxPoly_even hα0 hα1 hA 0 hA.isRoot.1 le_rfl
    simp only [mul_zero, add_zero, hA.isRoot.2.1] at hlim_r₀
    exact hlt.trans hlim_r₀
  obtain ⟨_, htr_root⟩ := truncRoot_isSmallestPosRoot (n₀ + 2 * n + 1) hA.isRoot.1 hp_r₀_neg.le
  have heq : truncRoot α (n₀ + 2 * n + 1) r₀ = rs := htr_root.unique hrs_root
  rw [heq]
  exact ⟨hrs_root, hrs_lt_s₀⟩

/-- **Monotone convergence of odd-degree smallest positive roots (`Theorem 3.5`, Part II)**:
under `AssumptionA α n₀ r₀` with $\alpha \in (0, 1]$ and $s_0$ the smallest positive root of
$p_\infty$:
1. for every $n \in \mathbb{N}$, $r_{n_0 + 2n + 1} := \text{truncRoot }\alpha\,(n_0 + 2n + 1)\,r_0$
   is the unique smallest positive root of $p_{n_0 + 2n + 1}$ and satisfies
   $r_{n_0 + 2n + 1} < s_0$;
2. the sequence $n \mapsto r_{n_0 + 2n + 1}$ is strictly increasing;
3. $\lim_{n \to \infty} r_{n_0 + 2n + 1} = s_0$. -/
theorem tendsto_odd_roots_limitSeries {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {n₀ : ℕ} {r₀ s₀ : ℝ} (hA : AssumptionA α n₀ r₀)
    (hs₀ : IsSmallestPosRoot (limitSeries α) s₀) :
    (∀ n : ℕ, IsSmallestPosRoot (approxPoly α (n₀ + 2 * n + 1))
        (truncRoot α (n₀ + 2 * n + 1) r₀) ∧
      truncRoot α (n₀ + 2 * n + 1) r₀ < s₀) ∧
    StrictMono (fun n : ℕ ↦ truncRoot α (n₀ + 2 * n + 1) r₀) ∧
    Tendsto (fun n : ℕ ↦ truncRoot α (n₀ + 2 * n + 1) r₀) atTop (𝓝 s₀) := by
  have hs₀_le_r₀ : s₀ ≤ r₀ := by
    by_contra hgt
    push Not at hgt
    have hlim_r₀ := limitSeries_lt_approxPoly_even hα0 hα1 hA 0 hA.isRoot.1 le_rfl
    have hlim_pos := hs₀.pos_of_lt (continuous_limitSeries hα0 hα1).continuousOn
      (by simp) hA.isRoot.1.le hgt
    simp only [mul_zero, add_zero, hA.isRoot.2.1] at hlim_r₀
    linarith
  have hodd_props := odd_root_props_of_assumptionA hα0 hα1 hA hs₀ hs₀_le_r₀
  have hstrict : StrictMono (fun n : ℕ ↦ truncRoot α (n₀ + 2 * n + 1) r₀) := by
    refine strictMono_nat_of_lt_succ fun n ↦ ?_
    have hrn := (hodd_props n).1
    have hrnext := (hodd_props (n + 1)).1
    have hrnext_le_r₀ : truncRoot α (n₀ + 2 * (n + 1) + 1) r₀ ≤ r₀ :=
      (hodd_props (n + 1)).2.le.trans hs₀_le_r₀
    have hp_lt :
        approxPoly α (n₀ + 2 * n + 1) (truncRoot α (n₀ + 2 * (n + 1) + 1) r₀) < 0 := by
      have hmono := approxPoly_odd_strictMono hα0 hα1 hA
        (by omega : 1 ≤ 2 * n + 1) (by omega : 2 * n + 1 < 2 * (n + 1) + 1)
        ⟨n, rfl⟩ ⟨n + 1, rfl⟩ hrnext.1 hrnext_le_r₀
      rw [← add_assoc, ← add_assoc] at hmono
      rwa [hrnext.2.1] at hmono
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · have : approxPoly α (n₀ + 2 * n + 1) (truncRoot α (n₀ + 2 * (n + 1) + 1) r₀) = 0 :=
        heq ▸ hrn.2.1
      linarith
    · have hp_pos := hrn.pos_of_lt (continuous_approxPoly α (n₀ + 2 * n + 1)).continuousOn
        (by simp) hrnext.1.le hlt
      linarith
  refine ⟨hodd_props, hstrict, ?_⟩
  let u : ℕ → ℝ := fun n ↦ truncRoot α (n₀ + 2 * n + 1) r₀
  have hbdd : BddAbove (range u) := ⟨s₀, by rintro _ ⟨n, rfl⟩; exact (hodd_props n).2.le⟩
  let r : ℝ := ⨆ n : ℕ, u n
  have htend : Tendsto u atTop (𝓝 r) := tendsto_atTop_ciSup hstrict.monotone hbdd
  have hr_le_s₀ : r ≤ s₀ := ciSup_le fun n ↦ (hodd_props n).2.le
  suffices hr_eq : r = s₀ by rwa [hr_eq] at htend
  by_contra hne
  have hr_lt_s₀ : r < s₀ := lt_of_le_of_ne hr_le_s₀ hne
  let rtilde : ℝ := (r + s₀) / 2
  have hr_lt_rtilde : r < rtilde := by dsimp [rtilde]; linarith
  have hrtilde_lt_s₀ : rtilde < s₀ := by dsimp [rtilde]; linarith
  have hu0_le_r : u 0 ≤ r := le_ciSup hbdd 0
  have hne_Icc : (Icc (u 0) rtilde).Nonempty :=
    ⟨u 0, ⟨le_rfl, hu0_le_r.trans hr_lt_rtilde.le⟩⟩
  obtain ⟨z₀, hz₀_mem, hz₀_min⟩ := isCompact_Icc.exists_isMinOn hne_Icc
    (continuous_limitSeries hα0 hα1).continuousOn
  have hm_pos : 0 < limitSeries α z₀ :=
    hs₀.pos_of_lt (continuous_limitSeries hα0 hα1).continuousOn (by simp)
      ((hodd_props 0).1.1.le.trans hz₀_mem.1) (hz₀_mem.2.trans_lt hrtilde_lt_s₀)
  have hunif := tendstoUniformlyOn_approxPoly hα0 hα1 (u 0) rtilde
  rw [Metric.tendstoUniformlyOn_iff] at hunif
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hunif (limitSeries α z₀ / 2) (by linarith))
  have huN_mem : u N ∈ Icc (u 0) rtilde :=
    ⟨hstrict.monotone (Nat.zero_le N), (le_ciSup hbdd N).trans hr_lt_rtilde.le⟩
  have h_err := hN (n₀ + 2 * N + 1) (by omega) (u N) huN_mem
  rw [Real.dist_eq, abs_sub_comm] at h_err
  have hp_zero : approxPoly α (n₀ + 2 * N + 1) (u N) = 0 := (hodd_props N).1.2.1
  have hmin_le : limitSeries α z₀ ≤ limitSeries α (u N) := hz₀_min huN_mem
  have habs_lt : |approxPoly α (n₀ + 2 * N + 1) (u N) - limitSeries α (u N)| <
      limitSeries α z₀ / 2 := h_err
  rw [hp_zero, zero_sub, abs_neg, abs_of_pos (hm_pos.trans_le hmin_le)] at habs_lt
  linarith

/-! ### Assumption B and Two-Sided Convergence (`Theorem 3.6`) -/

/-- **Assumption B**: extends `AssumptionA α n₀ r₀` with the smallest positive root $r_1$ of
$p_{n_0 + 1}$, requiring $p'_{n_0}(x) \le 0$ on $[r_1, r_0]$ and
$\frac{n_0 + 1}{n_0 + 2} \frac{\Gamma(2n_0 + 6)}{\Gamma(2n_0 + 5 - \alpha)} \ge r_0$. -/
structure AssumptionB (α : ℝ) (n₀ : ℕ) (r₀ r₁ : ℝ) : Prop extends AssumptionA α n₀ r₀ where
  isRoot_succ : IsSmallestPosRoot (approxPoly α (n₀ + 1)) r₁
  deriv_nonpos : ∀ x ∈ Icc r₁ r₀, deriv (approxPoly α n₀) x ≤ 0
  weighted_ratio_ge : (((n₀ : ℝ) + 1) / ((n₀ : ℝ) + 2)) *
    (Real.Gamma (2 * (n₀ : ℝ) + 6) / Real.Gamma (2 * (n₀ : ℝ) + 5 - α)) ≥ r₀

private noncomputable def limitSeriesDeriv (α : ℝ) (x : ℝ) : ℝ :=
  ∑' k : ℕ, (-1 : ℝ) ^ (k + 1) * seriesCoeff α (k + 1) * ((k + 1 : ℕ) : ℝ) * x ^ k

private lemma summable_limitSeriesDeriv_bound (R : ℝ) :
    Summable fun k : ℕ ↦ R ^ k / (k.factorial : ℝ) :=
  Real.summable_pow_div_factorial R

private lemma seriesDeriv_term_bound {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (k : ℕ)
    {y R : ℝ} (hyR : |y| ≤ R) :
    ‖(-1 : ℝ) ^ (k + 1) * seriesCoeff α (k + 1) * ((k + 1 : ℕ) : ℝ) * y ^ k‖ ≤
      R ^ k / (k.factorial : ℝ) := by
  simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (seriesCoeff_pos (by linarith : α < 3) (k + 1)), Nat.abs_cast]
  have hfac : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  calc seriesCoeff α (k + 1) * ((k + 1 : ℕ) : ℝ) * |y| ^ k
      ≤ ((k + 1).factorial : ℝ)⁻¹ * ((k + 1 : ℕ) : ℝ) * R ^ k := by
        gcongr
        exact seriesCoeff_le_inv_factorial hα0 hα1 (k + 1)
    _ = R ^ k / (k.factorial : ℝ) := by
        rw [hfac, div_eq_mul_inv]
        have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        field_simp [hk1, hkf]

private lemma hasDerivAt_limitSeries {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (x : ℝ) :
    HasDerivAt (limitSeries α) (limitSeriesDeriv α x) x := by
  set R : ℝ := |x| + 1
  have hx_mem : x ∈ Ioo (-R) R := ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
  have h0_mem : (0 : ℝ) ∈ Ioo (-R) R :=
    ⟨neg_lt_zero.mpr (by dsimp [R]; positivity), by dsimp [R]; positivity⟩
  have htsum := hasDerivAt_tsum_of_isPreconnected
    (g := fun k : ℕ ↦ fun t : ℝ ↦ (-1 : ℝ) ^ k * seriesCoeff α k * t ^ k)
    (g' := fun k : ℕ ↦ fun t : ℝ ↦ (-1 : ℝ) ^ k * seriesCoeff α k * (k : ℝ) * t ^ (k - 1))
    (u := fun k : ℕ ↦ if k = 0 then (0 : ℝ) else R ^ (k - 1) / ((k - 1).factorial : ℝ))
    (by
      rw [← summable_nat_add_iff 1]
      simpa using summable_limitSeriesDeriv_bound R)
    isOpen_Ioo isPreconnected_Ioo
    (fun k y _ ↦ by
      have hp := (hasDerivAt_pow k y).const_mul ((-1 : ℝ) ^ k * seriesCoeff α k)
      convert hp using 1
      ring)
    (fun k y hy ↦ by
      rcases k with _ | k
      · simp
      · simpa using seriesDeriv_term_bound hα0 hα1 k (abs_le.mpr ⟨hy.1.le, hy.2.le⟩))
    h0_mem (summable_limitSeries_term hα0 hα1 0) hx_mem
  have hshift : (∑' k : ℕ, (-1 : ℝ) ^ k * seriesCoeff α k * (k : ℝ) * x ^ (k - 1)) =
      limitSeriesDeriv α x := by
    have hs : Summable fun k : ℕ ↦
        (-1 : ℝ) ^ k * seriesCoeff α k * (k : ℝ) * x ^ (k - 1) := by
      rw [← summable_nat_add_iff 1]
      refine Summable.of_norm_bounded (summable_limitSeriesDeriv_bound R) fun k ↦ ?_
      simpa using seriesDeriv_term_bound hα0 hα1 k (by linarith [le_abs_self x])
    rw [← hs.sum_add_tsum_nat_add 1, Finset.sum_range_one]
    simp [limitSeriesDeriv]
  rwa [hshift] at htsum

private lemma hasDerivAt_approxPoly (α : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (approxPoly α n)
      (∑ k ∈ Finset.range n,
        (-1 : ℝ) ^ (k + 1) * seriesCoeff α (k + 1) * ((k + 1 : ℕ) : ℝ) * x ^ k) x := by
  induction n with
  | zero =>
    have hc : approxPoly α 0 = fun _ : ℝ ↦ (1 : ℝ) := by ext t; rw [approxPoly_def]; simp
    rw [hc, Finset.range_zero, Finset.sum_empty]
    exact hasDerivAt_const x 1
  | succ n ih =>
    have heq : approxPoly α (n + 1) =
        fun t : ℝ ↦ approxPoly α n t +
          (-1 : ℝ) ^ (n + 1) * seriesCoeff α (n + 1) * t ^ (n + 1) := by
      ext t
      exact approxPoly_succ α n t
    rw [heq, Finset.sum_range_succ]
    have hp := (hasDerivAt_pow (n + 1) x).const_mul ((-1 : ℝ) ^ (n + 1) * seriesCoeff α (n + 1))
    convert ih.add hp using 1
    simp only [Nat.add_sub_cancel]
    ring

private lemma deriv_limitSeries_lt_deriv_approxPoly {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {n₀ : ℕ} {r₀ r₁ : ℝ} (hB : AssumptionB α n₀ r₀ r₁) {x : ℝ} (hx0 : 0 < x) (hxr : x ≤ r₀) :
    deriv (limitSeries α) x < deriv (approxPoly α n₀) x := by
  rw [(hasDerivAt_limitSeries hα0 hα1 x).deriv, (hasDerivAt_approxPoly α n₀ x).deriv]
  set R : ℝ := |x| + 1
  have hs_deriv : Summable fun k : ℕ ↦
      (-1 : ℝ) ^ (k + 1) * seriesCoeff α (k + 1) * ((k + 1 : ℕ) : ℝ) * x ^ k :=
    Summable.of_norm_bounded (summable_limitSeriesDeriv_bound R) fun k ↦
      seriesDeriv_term_bound hα0 hα1 k (by linarith [le_abs_self x])
  have hsub : limitSeriesDeriv α x -
      (∑ k ∈ Finset.range n₀,
        (-1 : ℝ) ^ (k + 1) * seriesCoeff α (k + 1) * ((k + 1 : ℕ) : ℝ) * x ^ k) =
      ∑' k : ℕ, (-1 : ℝ) ^ (n₀ + k + 1) * seriesCoeff α (n₀ + k + 1) *
        ((n₀ + k + 1 : ℕ) : ℝ) * x ^ (n₀ + k) := by
    unfold limitSeriesDeriv
    rw [← hs_deriv.sum_add_tsum_nat_add n₀, add_sub_cancel_left]
    refine tsum_congr fun k ↦ ?_
    have hi : k + n₀ + 1 = n₀ + k + 1 := by omega
    have hi2 : k + n₀ = n₀ + k := by omega
    rw [hi, hi2]
  have hs_shift : Summable fun k : ℕ ↦
      (-1 : ℝ) ^ (n₀ + k + 1) * seriesCoeff α (n₀ + k + 1) *
        ((n₀ + k + 1 : ℕ) : ℝ) * x ^ (n₀ + k) := by
    refine ((summable_nat_add_iff n₀).mpr hs_deriv).congr fun k ↦ ?_
    have hi : k + n₀ + 1 = n₀ + k + 1 := by omega
    have hi2 : k + n₀ = n₀ + k := by omega
    rw [hi, hi2]
  obtain ⟨hpair_sum, hpair_eq⟩ := tsum_eq_tsum_even_add_odd hs_shift
  rcases hB.even_n₀ with ⟨k₀, hk₀⟩
  have hpair_term : ∀ j : ℕ,
      ((-1 : ℝ) ^ (n₀ + 2 * j + 1) * seriesCoeff α (n₀ + 2 * j + 1) *
          ((n₀ + 2 * j + 1 : ℕ) : ℝ) * x ^ (n₀ + 2 * j) +
        (-1 : ℝ) ^ (n₀ + (2 * j + 1) + 1) * seriesCoeff α (n₀ + (2 * j + 1) + 1) *
          ((n₀ + (2 * j + 1) + 1 : ℕ) : ℝ) * x ^ (n₀ + (2 * j + 1))) ≤ 0 ∧
      (1 ≤ j →
        ((-1 : ℝ) ^ (n₀ + 2 * j + 1) * seriesCoeff α (n₀ + 2 * j + 1) *
            ((n₀ + 2 * j + 1 : ℕ) : ℝ) * x ^ (n₀ + 2 * j) +
          (-1 : ℝ) ^ (n₀ + (2 * j + 1) + 1) * seriesCoeff α (n₀ + (2 * j + 1) + 1) *
            ((n₀ + (2 * j + 1) + 1 : ℕ) : ℝ) * x ^ (n₀ + (2 * j + 1))) < 0) := by
    intro j
    have hodd : Odd (n₀ + 2 * j + 1) := ⟨k₀ + j, by omega⟩
    have heven : Even (n₀ + (2 * j + 1) + 1) := ⟨k₀ + j + 1, by omega⟩
    have hidx : n₀ + (2 * j + 1) + 1 = (n₀ + 2 * j + 1) + 1 := by omega
    rw [hodd.neg_one_pow, heven.neg_one_pow, hidx, seriesCoeff_succ α (n₀ + 2 * j + 1)]
    have ha_pos : 0 < seriesCoeff α (n₀ + 2 * j + 1) := seriesCoeff_pos (by linarith) _
    have hx_pos : 0 < x ^ (n₀ + 2 * j) := pow_pos hx0 _
    set m : ℕ := n₀ + 2 * j + 1
    have hfac : -1 * seriesCoeff α m * (m : ℝ) * x ^ (n₀ + 2 * j) +
        1 * (seriesCoeff α m * (Real.Gamma (2 * (m : ℝ) + 3 - α) / Real.Gamma (2 * (m : ℝ) + 4))) *
          ((m + 1 : ℕ) : ℝ) * x ^ (n₀ + (2 * j + 1)) =
        seriesCoeff α m * x ^ (n₀ + 2 * j) *
          (((m + 1 : ℕ) : ℝ) *
            (Real.Gamma (2 * (m : ℝ) + 3 - α) / Real.Gamma (2 * (m : ℝ) + 4)) * x - (m : ℝ)) := by
      have hp : n₀ + (2 * j + 1) = (n₀ + 2 * j) + 1 := by omega
      rw [hp, pow_succ]
      ring
    rw [hfac]
    have hg_base : r₀ ≤ gammaRatioG α (n₀ + 1) := by
      rw [gammaRatioG_def]
      push_cast
      have hc1 : 2 * ((n₀ : ℝ) + 1) + 4 = 2 * (n₀ : ℝ) + 6 := by ring
      have hc2 : 2 * ((n₀ : ℝ) + 1) + 3 - α = 2 * (n₀ : ℝ) + 5 - α := by ring
      have hc3 : (n₀ : ℝ) + 1 + 1 = (n₀ : ℝ) + 2 := by ring
      rw [hc1, hc2, hc3]
      exact hB.weighted_ratio_ge
    have hg_le : x ≤ gammaRatioG α m := by
      rcases eq_or_lt_of_le (show n₀ + 1 ≤ m by omega) with heq | hlt
      · exact hxr.trans (heq ▸ hg_base)
      · exact hxr.trans (hg_base.trans (gammaRatioG_strictMono hα0 hα1 (by omega) hlt).le)
    have hG_num : 0 < Real.Gamma (2 * (m : ℝ) + 3 - α) :=
      Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) m])
    have hG_den : 0 < Real.Gamma (2 * (m : ℝ) + 4) :=
      Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) m])
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hbr_le : ((m + 1 : ℕ) : ℝ) *
        (Real.Gamma (2 * (m : ℝ) + 3 - α) / Real.Gamma (2 * (m : ℝ) + 4)) * x - (m : ℝ) ≤ 0 := by
      rw [gammaRatioG_def] at hg_le
      push_cast at hg_le ⊢
      rw [div_mul_div_comm, le_div_iff₀ (mul_pos hm1_pos hG_num)] at hg_le
      rw [sub_nonpos, ← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ hG_den]
      nlinarith
    refine ⟨mul_nonpos_of_nonneg_of_nonpos (mul_pos ha_pos hx_pos).le hbr_le, fun hj ↦ ?_⟩
    have hg_lt : x < gammaRatioG α m :=
      hxr.trans_lt (hg_base.trans_lt (gammaRatioG_strictMono hα0 hα1 (by omega) (by omega)))
    have hbr_lt : ((m + 1 : ℕ) : ℝ) *
        (Real.Gamma (2 * (m : ℝ) + 3 - α) / Real.Gamma (2 * (m : ℝ) + 4)) * x - (m : ℝ) < 0 := by
      rw [gammaRatioG_def] at hg_lt
      push_cast at hg_lt ⊢
      rw [div_mul_div_comm, lt_div_iff₀ (mul_pos hm1_pos hG_num)] at hg_lt
      rw [sub_neg, ← mul_div_assoc, div_mul_eq_mul_div, div_lt_iff₀ hG_den]
      nlinarith
    exact mul_neg_of_pos_of_neg (mul_pos ha_pos hx_pos) hbr_lt
  have hsum_neg : (∑' j : ℕ,
      ((-1 : ℝ) ^ (n₀ + 2 * j + 1) * seriesCoeff α (n₀ + 2 * j + 1) *
          ((n₀ + 2 * j + 1 : ℕ) : ℝ) * x ^ (n₀ + 2 * j) +
        (-1 : ℝ) ^ (n₀ + (2 * j + 1) + 1) * seriesCoeff α (n₀ + (2 * j + 1) + 1) *
          ((n₀ + (2 * j + 1) + 1 : ℕ) : ℝ) * x ^ (n₀ + (2 * j + 1)))) < 0 := by
    have hpos := hpair_sum.neg.tsum_pos
      (fun j ↦ neg_nonneg.mpr (hpair_term j).1) 1
      (neg_pos.mpr ((hpair_term 1).2 le_rfl))
    rw [tsum_neg] at hpos
    exact neg_pos.mp hpos
  rw [hpair_eq] at hsub
  exact sub_neg.mp (hsub.symm ▸ hsum_neg)

/-- **Two-sided root existence and monotone convergence (`Theorem 3.6`, Part I)**: under
`AssumptionB α n₀ r₀ r₁` with $\alpha \in (0, 1]$ and $s_0$ the smallest positive root of
$p_\infty$:
1. for every $n \ge n_0$, `truncRoot α n r₀` is the unique smallest positive root of $p_n$;
2. for every $m \in \mathbb{N}$, $s_0 < \text{truncRoot }\alpha\,(n_0 + 2m)\,r_0$;
3. the even-degree sequence $m \mapsto \text{truncRoot }\alpha\,(n_0 + 2m)\,r_0$ is strictly
   decreasing and converges to $s_0$ as $m \to \infty$. -/
theorem exists_approxPoly_smallestPosRoot_of_ge {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {n₀ : ℕ} {r₀ r₁ s₀ : ℝ} (hB : AssumptionB α n₀ r₀ r₁)
    (hs₀ : IsSmallestPosRoot (limitSeries α) s₀) :
    (∀ n : ℕ, n₀ ≤ n → IsSmallestPosRoot (approxPoly α n) (truncRoot α n r₀)) ∧
    (∀ m : ℕ, s₀ < truncRoot α (n₀ + 2 * m) r₀) ∧
    StrictAnti (fun m : ℕ ↦ truncRoot α (n₀ + 2 * m) r₀) ∧
    Tendsto (fun m : ℕ ↦ truncRoot α (n₀ + 2 * m) r₀) atTop (𝓝 s₀) := by
  have hs₀_loc : s₀ ∈ Ioo r₁ r₀ := by
    obtain ⟨s', hs'_prop, hs'_uniq⟩ := exists_limitSeries_smallestPosRoot hα0 hα1
      hB.toAssumptionA hB.isRoot_succ
    have heq : s₀ = s' := hs'_uniq s₀ ⟨hs₀, by
      by_contra hnot
      have hs'' := hs'_prop.1
      exact hnot (hs₀.unique hs'' ▸ hs'_prop.2)⟩
    rw [heq]
    exact hs'_prop.2
  have heven_props : ∀ m : ℕ,
      IsSmallestPosRoot (approxPoly α (n₀ + 2 * m)) (truncRoot α (n₀ + 2 * m) r₀) ∧
      s₀ < truncRoot α (n₀ + 2 * m) r₀ := by
    intro m
    have hp_r₀ : approxPoly α (n₀ + 2 * m) r₀ ≤ 0 := by
      have hle := approxPoly_even_le_base hα0 hα1 hB.toAssumptionA m hB.isRoot.1 le_rfl
      rwa [hB.isRoot.2.1] at hle
    obtain ⟨_, hroot⟩ := truncRoot_isSmallestPosRoot (n₀ + 2 * m) hB.isRoot.1 hp_r₀
    have hs₀_lt : s₀ < truncRoot α (n₀ + 2 * m) r₀ := by
      have hp_s₀_pos : 0 < approxPoly α (n₀ + 2 * m) s₀ := by
        have hlt := limitSeries_lt_approxPoly_even hα0 hα1 hB.toAssumptionA m hs₀.1 hs₀_loc.2.le
        rwa [hs₀.2.1] at hlt
      by_contra hle
      push Not at hle
      rcases eq_or_lt_of_le hle with heq | hlt
      · have : approxPoly α (n₀ + 2 * m) s₀ = 0 := heq ▸ hroot.2.1
        linarith
      · have htr_le_r₀ : truncRoot α (n₀ + 2 * m) r₀ ≤ r₀ := hlt.le.trans hs₀_loc.2.le
        have hlim_pos := hs₀.pos_of_lt (continuous_limitSeries hα0 hα1).continuousOn
          (by simp) hroot.1.le hlt
        have hlim_lt := limitSeries_lt_approxPoly_even hα0 hα1 hB.toAssumptionA m hroot.1 htr_le_r₀
        rw [hroot.2.1] at hlim_lt
        linarith
    exact ⟨hroot, hs₀_lt⟩
  have hanti : StrictAnti (fun m : ℕ ↦ truncRoot α (n₀ + 2 * m) r₀) := by
    refine strictAnti_nat_of_succ_lt fun m ↦ ?_
    set r_m := truncRoot α (n₀ + 2 * m) r₀
    set r_next := truncRoot α (n₀ + 2 * (m + 1)) r₀
    have hrm := (heven_props m).1
    have hrnext := (heven_props (m + 1)).1
    have hrm_le : r_m ≤ r₀ :=
      (truncRoot_isSmallestPosRoot (n₀ + 2 * m) hB.isRoot.1 (by
        have hle := approxPoly_even_le_base hα0 hα1 hB.toAssumptionA m hB.isRoot.1 le_rfl
        rwa [hB.isRoot.2.1] at hle)).1.2
    have hp_lt : approxPoly α (n₀ + 2 * (m + 1)) r_m < 0 := by
      rcases m with _ | m
      · have hodd : Odd (n₀ + 1) := hB.even_n₀.add_one
        have heven : Even (n₀ + 2) := hB.even_n₀.add ⟨1, rfl⟩
        have hrm0 : approxPoly α n₀ r_m = 0 := by
          convert hrm.2.1 using 2
        have hp_pair := approxPoly_even_le_base hα0 hα1 hB.toAssumptionA 1 hrm.1 hrm_le
        have hp_le0 : approxPoly α (n₀ + 2 * (0 + 1)) r_m ≤ 0 := by
          rw [← hrm0]
          exact hp_pair
        have hne : approxPoly α (n₀ + 2) r_m ≠ approxPoly α n₀ r_m := by
          have hr_eq : r_m = r₀ := hrm.unique hB.isRoot
          rw [show n₀ + 2 = n₀ + 1 + 1 by omega, approxPoly_succ, approxPoly_succ,
            hodd.neg_one_pow, heven.neg_one_pow, seriesCoeff_succ α (n₀ + 1), hr_eq]
          intro heq
          rw [show 2 * ((n₀ + 1 : ℕ) : ℝ) + 3 - α = 2 * (n₀ : ℝ) + 5 - α by push_cast; ring,
            show 2 * ((n₀ + 1 : ℕ) : ℝ) + 4 = 2 * (n₀ : ℝ) + 6 by push_cast; ring] at heq
          set Gn : ℝ := Real.Gamma (2 * (n₀ : ℝ) + 5 - α)
          set Gd : ℝ := Real.Gamma (2 * (n₀ : ℝ) + 6)
          have hnum : 0 < Gn := Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n₀])
          have hden : 0 < Gd := Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n₀])
          have hwt_lt1 : ((n₀ : ℝ) + 1) / ((n₀ : ℝ) + 2) < 1 :=
            (div_lt_one (by positivity)).mpr (by linarith)
          have hr₀_lt : r₀ < Gd / Gn :=
            hB.weighted_ratio_ge.trans_lt (mul_lt_of_lt_one_left (div_pos hden hnum) hwt_lt1)
          have hrat_lt : (Gn / Gd) * r₀ < 1 := by
            rw [lt_div_iff₀ hnum] at hr₀_lt
            rw [div_mul_eq_mul_div, div_lt_one hden]
            linarith
          have hfac : approxPoly α n₀ r₀ + -1 * seriesCoeff α (n₀ + 1) * r₀ ^ (n₀ + 1) +
              1 * (seriesCoeff α (n₀ + 1) * (Gn / Gd)) * r₀ ^ (n₀ + 1 + 1) =
              approxPoly α n₀ r₀ + seriesCoeff α (n₀ + 1) * r₀ ^ (n₀ + 1) *
                ((Gn / Gd) * r₀ - 1) := by rw [pow_succ]; ring
          have hneg : seriesCoeff α (n₀ + 1) * r₀ ^ (n₀ + 1) * ((Gn / Gd) * r₀ - 1) < 0 :=
            mul_neg_of_pos_of_neg (mul_pos (seriesCoeff_pos (by linarith) _)
              (pow_pos hB.isRoot.1 _)) (by linarith)
          linarith
        have hne0 : approxPoly α (n₀ + 2 * (0 + 1)) r_m ≠ 0 := by
          rw [show n₀ + 2 * (0 + 1) = n₀ + 2 by omega, ← hrm0]
          exact hne
        exact lt_of_le_of_ne hp_le0 hne0
      · have hstrict_e := approxPoly_even_strictAnti hα0 hα1 hB.toAssumptionA
          (by omega : 1 ≤ 2 * (m + 1)) (by omega : 2 * (m + 1) < 2 * (m + 1 + 1))
          ⟨m + 1, by omega⟩ ⟨m + 2, by omega⟩ hrm.1 hrm_le
        rwa [hrm.2.1] at hstrict_e
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · have : approxPoly α (n₀ + 2 * (m + 1)) r_m = 0 := heq ▸ hrnext.2.1
      linarith
    · have hp_pos := hrnext.pos_of_lt (continuous_approxPoly α (n₀ + 2 * (m + 1))).continuousOn
        (by simp) hrm.1.le hlt
      linarith
  have hall_roots : ∀ n : ℕ, n₀ ≤ n → IsSmallestPosRoot (approxPoly α n) (truncRoot α n r₀) := by
    intro n hn
    rcases Nat.even_or_odd (n - n₀) with ⟨m, hm⟩ | ⟨m, hm⟩
    · have heq : n = n₀ + 2 * m := by omega
      rw [heq]
      exact (heven_props m).1
    · have heq : n = n₀ + 2 * m + 1 := by omega
      rw [heq]
      exact ((tendsto_odd_roots_limitSeries hα0 hα1 hB.toAssumptionA hs₀).1 m).1
  refine ⟨hall_roots, fun m ↦ (heven_props m).2, hanti, ?_⟩
  let v : ℕ → ℝ := fun m ↦ truncRoot α (n₀ + 2 * m) r₀
  have hbdd : BddBelow (range v) := ⟨s₀, by rintro _ ⟨m, rfl⟩; exact (heven_props m).2.le⟩
  let r : ℝ := ⨅ m : ℕ, v m
  have htend : Tendsto v atTop (𝓝 r) := tendsto_atTop_ciInf hanti.antitone hbdd
  have hs₀_le_r : s₀ ≤ r := le_ciInf fun m ↦ (heven_props m).2.le
  suffices hr_eq : s₀ = r by rwa [← hr_eq] at htend
  by_contra hne
  have hs₀_lt_r : s₀ < r := lt_of_le_of_ne hs₀_le_r hne
  have hderiv_neg : deriv (limitSeries α) s₀ < 0 :=
    (deriv_limitSeries_lt_deriv_approxPoly hα0 hα1 hB hs₀.1 hs₀_loc.2.le).trans_le
      (hB.deriv_nonpos s₀ ⟨hs₀_loc.1.le, hs₀_loc.2.le⟩)
  have hld_neg : limitSeriesDeriv α s₀ < 0 := by
    rwa [← (hasDerivAt_limitSeries hα0 hα1 s₀).deriv]
  have hslope := (hasDerivAt_limitSeries hα0 hα1 s₀).tendsto_slope_zero_right
  have hev := (tendsto_order.mp hslope).2 0 hld_neg
  rw [eventually_nhdsWithin_iff] at hev
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
  let xtilde : ℝ := s₀ + min (δ / 2) ((r - s₀) / 2)
  have ht_pos : 0 < min (δ / 2) ((r - s₀) / 2) := lt_min (by linarith) (by linarith)
  have hlim_neg : limitSeries α xtilde < 0 := by
    have hsl := hδ (by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
      exact (min_le_left _ _).trans_lt (by linarith)) ht_pos
    simp only [smul_eq_mul, hs₀.2.1, sub_zero] at hsl
    exact (mul_neg_iff.mp hsl).resolve_right (fun h ↦ by linarith [inv_pos.mpr ht_pos, h.1]) |>.2
  have hp_tend : Tendsto (fun m : ℕ ↦ approxPoly α (n₀ + 2 * m) xtilde) atTop
      (𝓝 (limitSeries α xtilde)) := by
    have hunif := tendstoUniformlyOn_approxPoly hα0 hα1 xtilde xtilde
    have hpt := hunif.tendsto_at (left_mem_Icc.mpr le_rfl)
    have hidx_tend : Tendsto (fun m : ℕ ↦ n₀ + 2 * m) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ by omega⟩
    exact hpt.comp hidx_tend
  obtain ⟨M, hM⟩ := eventually_atTop.mp ((tendsto_order.mp hp_tend).2 0 hlim_neg)
  have hpM_neg : approxPoly α (n₀ + 2 * M) xtilde < 0 := hM M le_rfl
  obtain ⟨rx, hrx_mem, hrx_root⟩ := exists_isSmallestPosRoot_of_nonpos
    (by linarith [hs₀.1] : 0 < xtilde)
    (continuous_approxPoly α (n₀ + 2 * M)).continuousOn (by simp) hpM_neg.le
  have heq_root : v M = rx := (heven_props M).1.unique hrx_root
  have hr_le_vM : r ≤ v M := ciInf_le hbdd M
  have hxtilde_lt_r : xtilde < r := by
    dsimp [xtilde]
    linarith [min_le_right (δ / 2) ((r - s₀) / 2)]
  linarith [hrx_mem.2]

/-- **Convergence of consecutive root differences (`Theorem 3.6`, eq. `\label{elim}`)**:
under `AssumptionB α n₀ r₀ r₁` with $\alpha \in (0, 1]$,
$\lim_{n \to \infty} (r_{n+1} - r_n) = 0$. -/
theorem tendsto_approxPoly_root_diff {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {n₀ : ℕ} {r₀ r₁ s₀ : ℝ} (hB : AssumptionB α n₀ r₀ r₁)
    (hs₀ : IsSmallestPosRoot (limitSeries α) s₀) :
    Tendsto (fun n : ℕ ↦ truncRoot α (n + 1) r₀ - truncRoot α n r₀) atTop (𝓝 0) := by
  have hodd := (tendsto_odd_roots_limitSeries hα0 hα1 hB.toAssumptionA hs₀).2.2
  have heven := (exists_approxPoly_smallestPosRoot_of_ge hα0 hα1 hB hs₀).2.2.2
  have hall : Tendsto (fun k : ℕ ↦ truncRoot α (n₀ + k) r₀) atTop (𝓝 s₀) := by
    rw [Metric.tendsto_atTop] at hodd heven ⊢
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := hodd ε hε
    obtain ⟨N₂, hN₂⟩ := heven ε hε
    refine ⟨2 * max N₁ N₂ + 2, fun k hk ↦ ?_⟩
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hm : N₂ ≤ m := by omega
      simpa [two_mul] using hN₂ m hm
    · have hm : N₁ ≤ m := by omega
      exact hN₁ m hm
  have hshift : Tendsto (fun n : ℕ ↦ truncRoot α n r₀) atTop (𝓝 s₀) := by
    rw [← tendsto_add_atTop_iff_nat n₀]
    simpa [Nat.add_comm] using hall
  have hnext : Tendsto (fun n : ℕ ↦ truncRoot α (n + 1) r₀) atTop (𝓝 s₀) :=
    hshift.comp (tendsto_add_atTop_nat 1)
  simpa using hnext.sub hshift

/-- **Guaranteed eigenvalue approximation bound (`Theorem 3.6`,
eqs. `\label{apxdif}`–`\label{aproot}`)**:
under `AssumptionB α n₀ r₀ r₁` with $\alpha \in (0, 1]$ and $s_0$ the smallest positive root of
$p_\infty$:
1. for every $n \ge n_0$ and $\varepsilon > 0$, if $|r_n - r_{n+1}| < \varepsilon$ then
   $|s_0 - r_n| < \varepsilon$;
2. for every $\varepsilon > 0$, there exists $\tilde{n} \ge n_0$ such that
   $|r_{\tilde{n}} - r_{\tilde{n}+1}| < \varepsilon$ and $|s_0 - r_{\tilde{n}}| < \varepsilon$. -/
theorem approx_limitSeries_root_error {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {n₀ : ℕ} {r₀ r₁ s₀ : ℝ} (hB : AssumptionB α n₀ r₀ r₁)
    (hs₀ : IsSmallestPosRoot (limitSeries α) s₀) :
    (∀ n : ℕ, n₀ ≤ n → ∀ ε : ℝ,
      |truncRoot α n r₀ - truncRoot α (n + 1) r₀| < ε →
      |s₀ - truncRoot α n r₀| < ε) ∧
    (∀ ε : ℝ, 0 < ε → ∃ n_tilde : ℕ, n₀ ≤ n_tilde ∧
      |truncRoot α n_tilde r₀ - truncRoot α (n_tilde + 1) r₀| < ε ∧
      |s₀ - truncRoot α n_tilde r₀| < ε) := by
  have hodd_lt := (tendsto_odd_roots_limitSeries hα0 hα1 hB.toAssumptionA hs₀).1
  have heven_gt := (exists_approxPoly_smallestPosRoot_of_ge hα0 hα1 hB hs₀).2.1
  have hbound : ∀ n : ℕ, n₀ ≤ n → ∀ ε : ℝ,
      |truncRoot α n r₀ - truncRoot α (n + 1) r₀| < ε →
      |s₀ - truncRoot α n r₀| < ε := by
    intro n hn ε hdiff
    rcases Nat.even_or_odd (n - n₀) with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hn_eq : n = n₀ + 2 * m := by omega
      have hn1_eq : n + 1 = n₀ + 2 * m + 1 := by omega
      have h1 : truncRoot α (n + 1) r₀ < s₀ := hn1_eq ▸ (hodd_lt m).2
      have h2 : s₀ < truncRoot α n r₀ := hn_eq ▸ heven_gt m
      rw [abs_of_pos (by linarith)] at hdiff
      rw [abs_of_neg (by linarith)]
      linarith
    · have hn_eq : n = n₀ + 2 * m + 1 := by omega
      have hn1_eq : n + 1 = n₀ + 2 * (m + 1) := by omega
      have h1 : truncRoot α n r₀ < s₀ := hn_eq ▸ (hodd_lt m).2
      have h2 : s₀ < truncRoot α (n + 1) r₀ := hn1_eq ▸ heven_gt (m + 1)
      rw [abs_of_neg (by linarith)] at hdiff
      rw [abs_of_pos (by linarith)]
      linarith
  refine ⟨hbound, fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_approxPoly_root_diff hα0 hα1 hB hs₀) ε hε
  have hdiffN : |truncRoot α (max n₀ N) r₀ - truncRoot α (max n₀ N + 1) r₀| < ε := by
    simpa [Real.dist_eq, abs_sub_comm] using hN (max n₀ N) (le_max_right _ _)
  exact ⟨max n₀ N, le_max_left _ _, hdiffN, hbound (max n₀ N) (le_max_left _ _) ε hdiffN⟩

/-- **Critical buckling force approximation error bound**: under `AssumptionB α n₀ r₀ r₁` with
$\alpha \in (0, 1]$, $E > 0$, $I > 0$, $l \ne 0$, and $s_0$ the smallest positive root of
$p_\infty$, whenever $n \ge n_0$ satisfies $|r_n - r_{n+1}| < \varepsilon$, the approximate
critical buckling load $P_n := EI\,\Gamma(2 - \alpha)\frac{r_n}{l^2}$ approximates
$P = EI\,\Gamma(2 - \alpha)\frac{s_0}{l^2}$ with error
$|P - P_n| < \frac{EI\,\Gamma(2 - \alpha)}{l^2}\,\varepsilon$. -/
theorem criticalBucklingForce_approx_error {E I l α : ℝ}
    (hE : 0 < E) (hI : 0 < I) (hl : l ≠ 0) (hα0 : 0 < α) (hα1 : α ≤ 1)
    {n₀ : ℕ} {r₀ r₁ s₀ : ℝ} (hB : AssumptionB α n₀ r₀ r₁)
    (hs₀ : IsSmallestPosRoot (limitSeries α) s₀)
    {n : ℕ} (hn : n₀ ≤ n) {ε : ℝ}
    (hdiff : |truncRoot α n r₀ - truncRoot α (n + 1) r₀| < ε) :
    |criticalBucklingForce E I l α s₀ -
        criticalBucklingForce E I l α (truncRoot α n r₀)| <
      (E * I * Real.Gamma (2 - α) / l ^ 2) * ε := by
  have hs_err := (approx_limitSeries_root_error hα0 hα1 hB hs₀).1 n hn ε hdiff
  have hG_pos : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hfac_pos : 0 < E * I * Real.Gamma (2 - α) / l ^ 2 := by positivity
  have hdiff_eq : criticalBucklingForce E I l α s₀ -
      criticalBucklingForce E I l α (truncRoot α n r₀) =
      (E * I * Real.Gamma (2 - α) / l ^ 2) * (s₀ - truncRoot α n r₀) := by
    rw [criticalBucklingForce_def, criticalBucklingForce_def]
    ring
  rw [hdiff_eq, abs_mul, abs_of_pos hfac_pos]
  exact mul_lt_mul_of_pos_left hs_err hfac_pos

/-- **Critical-load first-zero characterization (`Section 1`, eq. `\label{fcpandeo}`)**: when
$P = EI\,\Gamma(2 - \alpha)\frac{s_0}{l^2}$ is the critical buckling force associated with the
smallest positive root $s_0$ of $p_\infty$, for any nontrivial initial slope $b_1 \ne 0$, the beam
length $l > 0$ is the unique smallest positive zero of the deflection profile
$y(x) = b_1 x\,p_\infty(\lambda x^2)$. -/
theorem isSmallestPosRoot_bucklingSol_of_criticalBucklingForce {E I l α b₁ s₀ : ℝ}
    (hE : 0 < E) (hI : 0 < I) (hl : 0 < l) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hb₁ : b₁ ≠ 0) (hs₀ : IsSmallestPosRoot (limitSeries α) s₀) :
    IsSmallestPosRoot
      (bucklingSol α (bucklingParam E I (criticalBucklingForce E I l α s₀) α) b₁) l := by
  have hlam : bucklingParam E I (criticalBucklingForce E I l α s₀) α * l ^ 2 = s₀ :=
    (bucklingParam_mul_sq_eq_iff hE hI hl.ne' (by linarith)).mpr rfl
  refine ⟨hl, ?_, ?_⟩
  · rw [bucklingSol_eq_mul_limitSeries hα0 hα1, hlam, hs₀.2.1, mul_zero]
  · intro x hx0 hxl hyx
    rw [bucklingSol_eq_zero_iff hα0 hα1] at hyx
    rcases hyx with rfl | rfl | hlim
    · exact hb₁ rfl
    · exact hx0.ne' rfl
    · have hG : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
      have hs₀_pos : 0 < s₀ := hs₀.1
      have hlam_pos : 0 < bucklingParam E I (criticalBucklingForce E I l α s₀) α := by
        rw [bucklingParam_def, criticalBucklingForce_def]
        positivity
      exact hs₀.2.2 _ (mul_pos hlam_pos (sq_pos_of_pos hx0))
        ((mul_lt_mul_of_pos_left (sq_lt_sq' (by linarith) hxl) hlam_pos).trans_eq hlam)
        hlim

/-- Equivalence between $l > 0$ being the smallest positive zero of the nontrivial deflection
profile $y(x)$ (`b₁ ≠ 0`) under positive load $P > 0$ and $P$ equaling the critical buckling
force $EI\,\Gamma(2 - \alpha)\frac{s_0}{l^2}$. -/
theorem isSmallestPosRoot_bucklingSol_iff {E I P l α b₁ s₀ : ℝ}
    (hE : 0 < E) (hI : 0 < I) (hP : 0 < P) (hl : 0 < l) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hb₁ : b₁ ≠ 0) (hs₀ : IsSmallestPosRoot (limitSeries α) s₀) :
    IsSmallestPosRoot (bucklingSol α (bucklingParam E I P α) b₁) l ↔
      P = criticalBucklingForce E I l α s₀ := by
  refine ⟨fun hroot ↦ ?_, fun hP_eq ↦ ?_⟩
  · have hyl := hroot.2.1
    rw [bucklingSol_eq_zero_iff hα0 hα1] at hyl
    rcases hyl with rfl | rfl | hlim
    · exact absurd rfl hb₁
    · exact absurd rfl hl.ne'
    · have hG : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
      have hlam_pos : 0 < bucklingParam E I P α := by rw [bucklingParam_def]; positivity
      have heq : bucklingParam E I P α * l ^ 2 = s₀ := by
        rcases lt_trichotomy (bucklingParam E I P α * l ^ 2) s₀ with hlt | heq | hgt
        · exact absurd hlim (hs₀.2.2 _ (mul_pos hlam_pos (sq_pos_of_pos hl)) hlt)
        · exact heq
        · set x : ℝ := Real.sqrt (s₀ / bucklingParam E I P α)
          have hx_pos : 0 < x := Real.sqrt_pos.mpr (div_pos hs₀.1 hlam_pos)
          have hx_sq : x ^ 2 = s₀ / bucklingParam E I P α :=
            Real.sq_sqrt (div_pos hs₀.1 hlam_pos).le
          have hx_lt : x < l := by
            rw [← Real.sqrt_sq hl.le]
            exact Real.sqrt_lt_sqrt (div_pos hs₀.1 hlam_pos).le
              ((div_lt_iff₀' hlam_pos).mpr hgt)
          have hyx : bucklingSol α (bucklingParam E I P α) b₁ x = 0 := by
            rw [bucklingSol_eq_mul_limitSeries hα0 hα1, hx_sq,
              mul_div_cancel₀ _ hlam_pos.ne', hs₀.2.1, mul_zero]
          exact absurd hyx (hroot.2.2 x hx_pos hx_lt)
      exact (bucklingParam_mul_sq_eq_iff hE hI hl.ne' (by linarith)).mp heq
  · subst hP_eq
    exact isSmallestPosRoot_bucklingSol_of_criticalBucklingForce hE hI hl hα0 hα1 hb₁ hs₀

end Papers.arxiv_2507_00021
