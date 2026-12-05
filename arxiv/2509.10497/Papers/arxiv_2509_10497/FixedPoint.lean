module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Md Hasanuzzaman, Abhishikta Das, Sumit Som,
   "Relation-Theoretic Banach Contraction Principle in Topological Spaces with an Application",
   arXiv:2509.10497 (v1), https://arxiv.org/abs/2509.10497, DOI:
   https://doi.org/10.1007/s40995-026-02013-1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_10497.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Relation-Theoretic Banach Contraction Theorems and Metric/Order Corollaries

Proves the repaired main existence, Picard convergence, and uniqueness theorems for topologically
$\mathcal{R}$-preserving contractions together with their topological, metric, and order-theoretic
specializations:

1. **Uniqueness of $g$-limits**: `tendsto_g_unique` establishes uniqueness of $g$-convergent limits
   under the global $g$-metric conditions (g1)–(g3).
2. **Relation-theoretic existence and uniqueness**: `rel_relContraction_main` proves nonemptiness
   of $F(S)$ and $g$-convergence of Picard iterates $\{S^n(r_0)\}$ for every
   $r_0 \in \Omega(S; \mathcal{R})$ under global (g1)–(g3); `rel_relContraction_of_relSep`
   proves the sharp companion variant requiring separation (g1) only on $\mathcal{R}$-related
   pairs when $\Omega(S; \mathcal{R}) = \Omega$ and $S$ is $g$-$\mathcal{R}$-continuous;
   `fixedPoint_unique_of_relSymmConnected` and `rel_relContraction_unique` prove uniqueness of
   the fixed point when $S(\Omega)$ is $\mathcal{R}^s$-connected.
3. **Topological, metric, and partial-order corollaries**: `som_topological_banach_fixedPoint`
   and `corollary_universal_rel_fixedPoint` recover the topological Banach contraction principle
   for universal relations; `alam_imdad_metric_rel_fixedPoint` and
   `alam_imdad_metric_rel_fixedPoint_unique` recover the metric relation-theoretic contraction
   theorems; `ran_reurings_order_rel_fixedPoint` and `ran_reurings_order_rel_fixedPoint_unique`
   recover the partially ordered metric space specializations.

## Main declarations

- `Papers.arxiv_2509_10497.tendsto_g_unique`
- `Papers.arxiv_2509_10497.rel_relContraction_main`
- `Papers.arxiv_2509_10497.rel_relContraction_of_relSep`
- `Papers.arxiv_2509_10497.fixedPoint_unique_of_relSymmConnected`
- `Papers.arxiv_2509_10497.rel_relContraction_unique`
- `Papers.arxiv_2509_10497.som_topological_banach_fixedPoint`
- `Papers.arxiv_2509_10497.corollary_universal_rel_fixedPoint`
- `Papers.arxiv_2509_10497.alam_imdad_metric_rel_fixedPoint`
- `Papers.arxiv_2509_10497.alam_imdad_metric_rel_fixedPoint_unique`
- `Papers.arxiv_2509_10497.ran_reurings_order_rel_fixedPoint`
- `Papers.arxiv_2509_10497.ran_reurings_order_rel_fixedPoint_unique`

## Source correspondence

- `Manuscript_RTTBCP.tex` (`arXiv:2509.10497v1`):
  - Section 2, Lemma 2.6: `tendsto_g_unique`.
  - Section 2, Theorem 2.7: `som_topological_banach_fixedPoint`.
  - Section 3, Theorem 3.2: `rel_relContraction_main`,
    `rel_relContraction_of_relSep`.
  - Section 3, Theorem 3.3: `fixedPoint_unique_of_relSymmConnected`,
    `rel_relContraction_unique`.
  - Section 3, Corollary 3.6: `corollary_universal_rel_fixedPoint`.
  - Section 3, Corollary 3.7: `alam_imdad_metric_rel_fixedPoint`,
    `alam_imdad_metric_rel_fixedPoint_unique`.
  - Section 3, Corollary 3.8: `ran_reurings_order_rel_fixedPoint`,
    `ran_reurings_order_rel_fixedPoint_unique`.

## Formalization notes

- Lemma 2.6: symmetry $|g(r, s)| = |g(s, r)|$ is required and
  included in `IsGMetricCond g`.
- Theorems 3.2 & 3.3: global $g$-metric conditions (g1)–(g3)
  on $\Omega$ are required rather than the relation-restricted conditions.
- Corollary 3.6: the universal-relation hypothesis $\mathcal{R} = \Omega \times \Omega$ and
  nonemptiness of $\Omega$ are included explicitly.
- Corollaries 3.7 & 3.8: existence and Picard convergence hold without connectedness, while
  uniqueness requires $\mathcal{R}^s$-connectedness (respectively $\preceq^s$-connectedness) of
  $S(\Omega)$.
  See `Papers/arxiv_2509_10497/README.md`.
-/

public section

namespace Papers.arxiv_2509_10497

open Filter Topology

section LimitUniqueness

/-- Uniqueness of $g$-convergent limits under the global $g$-metric conditions (g1)–(g3):
if $\{\mu_n\}$ $g$-converges to both $x$ and $y$, then $x = y$. -/
theorem tendsto_g_unique {Ω : Type*} {g : Ω × Ω → ℝ} (hg : IsGMetricCond g)
    {μ : ℕ → Ω} {x y : Ω} (hx : IsGConvergent g μ x) (hy : IsGConvergent g μ y) :
    x = y := by
  apply hg.1 x y
  rw [← abs_eq_zero]
  refine le_antisymm ?_ (abs_nonneg _)
  have hsum : Tendsto (fun n ↦ |g (μ n, x)| + |g (μ n, y)|) atTop (nhds 0) := by
    simpa only [add_zero] using hx.add hy
  refine le_of_tendsto_of_tendsto tendsto_const_nhds hsum (Eventually.of_forall fun n ↦ ?_)
  calc |g (x, y)| ≤ |g (x, μ n)| + |g (μ n, y)| := hg.2.2 x y (μ n)
    _ = |g (μ n, x)| + |g (μ n, y)| := by rw [hg.2.1 x (μ n)]

end LimitUniqueness

section MainFixedPoint

private lemma abs_g_iterate_step_le {Ω : Type*} {R : Ω → Ω → Prop} {g : Ω × Ω → ℝ} {S : Ω → Ω}
    {α : ℝ} (hα : 0 ≤ α) (hclosed : IsMapClosed S R)
    (hcontr : ∀ ⦃μ₁ μ₂ : Ω⦄, R μ₁ μ₂ → |g (S μ₁, S μ₂)| ≤ α * |g (μ₁, μ₂)|)
    {r₀ : Ω} (hr₀ : R r₀ (S r₀)) :
    ∀ n : ℕ, |g (S^[n] r₀, S^[n + 1] r₀)| ≤ α ^ n * |g (r₀, S r₀)|
  | 0 => by simp
  | n + 1 => by
    have hrel : R (S^[n] r₀) (S^[n + 1] r₀) := by
      rw [Function.iterate_succ_apply]
      exact hclosed.iterate n hr₀
    rw [Function.iterate_succ_apply' S n r₀, Function.iterate_succ_apply' S (n + 1) r₀,
      pow_succ', mul_assoc]
    exact (hcontr hrel).trans (mul_le_mul_of_nonneg_left
      (abs_g_iterate_step_le hα hclosed hcontr hr₀ n) hα)

private lemma abs_g_le_sum_steps_succ {Ω : Type*} {g : Ω × Ω → ℝ}
    (htri : ∀ r u t : Ω, |g (r, u)| ≤ |g (r, t)| + |g (t, u)|)
    (r : ℕ → Ω) (m : ℕ) :
    ∀ k : ℕ,
      |g (r m, r (m + (k + 1)))| ≤ ∑ j ∈ Finset.range (k + 1), |g (r (m + j), r (m + j + 1))|
  | 0 => by simp
  | k + 1 => by
    rw [Finset.sum_range_succ, ← add_assoc]
    have hprev := abs_g_le_sum_steps_succ htri r m k
    exact (htri (r m) (r (m + (k + 1) + 1)) (r (m + (k + 1)))).trans (by gcongr)

private lemma abs_g_le_geom_of_step {Ω : Type*} {g : Ω × Ω → ℝ}
    (hsymm : ∀ r u : Ω, |g (r, u)| = |g (u, r)|)
    (htri : ∀ r u t : Ω, |g (r, u)| ≤ |g (r, t)| + |g (t, u)|)
    {r : ℕ → Ω} {α M : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hM : 0 ≤ M)
    (hstep : ∀ n : ℕ, |g (r n, r (n + 1))| ≤ α ^ n * M) (m n : ℕ) :
    |g (r m, r n)| ≤ 2 * α ^ min m n / (1 - α) * M := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hlt_bound : ∀ {a b : ℕ}, a < b → |g (r a, r b)| ≤ 2 * α ^ a / (1 - α) * M := by
    intro a b hab
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, b = a + (k + 1) := ⟨b - a - 1, by omega⟩
    have hsum1 : |g (r a, r (a + (k + 1)))| ≤
        ∑ j ∈ Finset.range (k + 1), α ^ (a + j) * M := by
      refine (abs_g_le_sum_steps_succ htri r a k).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      simpa only [add_assoc] using hstep (a + j)
    have hsum2 : (∑ j ∈ Finset.range (k + 1), α ^ (a + j) * M) =
        α ^ a * (∑ j ∈ Finset.range (k + 1), α ^ j) * M := by
      rw [← Finset.sum_mul, Finset.mul_sum]
      refine congrArg (· * M) (Finset.sum_congr rfl fun j _ ↦ ?_)
      rw [pow_add]
    have hgeom : (∑ j ∈ Finset.range (k + 1), α ^ j) ≤ 1 / (1 - α) := by
      rw [geom_sum_eq hα1.ne]
      have hsub : (α ^ (k + 1) - 1) / (α - 1) = (1 - α ^ (k + 1)) / (1 - α) := by
        have h1 : α - 1 ≠ 0 := sub_ne_zero.mpr hα1.ne
        have h2 : 1 - α ≠ 0 := h1α.ne'
        field_simp [h1, h2]
        ring
      rw [hsub]
      exact div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hα0 (k + 1))) h1α.le
    calc |g (r a, r (a + (k + 1)))|
        ≤ α ^ a * (∑ j ∈ Finset.range (k + 1), α ^ j) * M := hsum1.trans_eq hsum2
      _ ≤ α ^ a * (1 / (1 - α)) * M := by gcongr
      _ = α ^ a / (1 - α) * M := by ring
      _ ≤ 2 * α ^ a / (1 - α) * M := by
          have hnn : 0 ≤ α ^ a / (1 - α) * M := by positivity
          linarith [show 2 * α ^ a / (1 - α) * M = 2 * (α ^ a / (1 - α) * M) by ring]
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · rw [min_eq_left hlt.le]
    exact hlt_bound hlt
  · rw [min_self]
    have h1le : 1 ≤ 1 / (1 - α) := one_le_one_div h1α (by linarith)
    calc |g (r m, r m)|
        ≤ |g (r m, r (m + 1))| + |g (r (m + 1), r m)| := htri (r m) (r m) (r (m + 1))
      _ = 2 * |g (r m, r (m + 1))| := by rw [hsymm (r (m + 1)) (r m)]; ring
      _ ≤ 2 * (α ^ m * M) := by gcongr; exact hstep m
      _ = 2 * α ^ m * 1 * M := by ring
      _ ≤ 2 * α ^ m * (1 / (1 - α)) * M := by gcongr
      _ = 2 * α ^ m / (1 - α) * M := by ring
  · rw [min_eq_right hgt.le, hsymm (r m) (r n)]
    exact hlt_bound hgt

private lemma isGCauchy_of_step_geom {Ω : Type*} {g : Ω × Ω → ℝ}
    (hsymm : ∀ r u : Ω, |g (r, u)| = |g (u, r)|)
    (htri : ∀ r u t : Ω, |g (r, u)| ≤ |g (r, t)| + |g (t, u)|)
    {r : ℕ → Ω} {α M : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hM : 0 ≤ M)
    (hstep : ∀ n : ℕ, |g (r n, r (n + 1))| ≤ α ^ n * M) :
    IsGCauchy g r := by
  rw [isGCauchy_iff]
  have hmin : Tendsto (fun p : ℕ × ℕ ↦ min p.2 p.1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦ ⟨(N, N), fun p hp ↦ le_min hp.2 hp.1⟩
  have hpow : Tendsto (fun p : ℕ × ℕ ↦ α ^ min p.2 p.1) atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hα0 hα1).comp hmin
  have hdom : Tendsto (fun p : ℕ × ℕ ↦ 2 * α ^ min p.2 p.1 / (1 - α) * M) atTop (nhds 0) := by
    have h1 : Tendsto (fun p : ℕ × ℕ ↦ (2 / (1 - α)) * α ^ min p.2 p.1 * M) atTop (nhds 0) := by
      simpa only [mul_zero, zero_mul] using (hpow.const_mul (2 / (1 - α))).mul_const M
    refine h1.congr fun p ↦ ?_
    ring
  exact squeeze_zero (fun _ ↦ abs_nonneg _)
    (fun p ↦ abs_g_le_geom_of_step hsymm htri hα0 hα1 hM hstep p.2 p.1) hdom

private lemma fixedPoint_of_gRelContinuous {Ω : Type*} {R : Ω → Ω → Prop} {g : Ω × Ω → ℝ}
    {S : Ω → Ω} (hg : IsGMetricCond g) (hcont : IsGRelContinuous R g S)
    {r : ℕ → Ω} {rStar : Ω} (hpres : IsRelPreserving R r)
    (hstep : ∀ n : ℕ, r (n + 1) = S (r n)) (hconv : IsGConvergent g r rStar) :
    rStar ∈ fixedPointSet S := by
  have h1 : IsGConvergent g (fun n ↦ S (r n)) (S rStar) := hcont rStar r hpres hconv
  have h2 : IsGConvergent g (fun n ↦ S (r n)) rStar := by
    have hsub := hconv.subseq (strictMono_nat_of_lt_succ fun _ ↦ Nat.lt_succ_self _)
    refine hsub.congr fun n ↦ ?_
    simp [hstep n]
  rw [mem_fixedPointSet]
  exact tendsto_g_unique hg h1 h2

private lemma fixedPoint_of_gSelfClosed {Ω : Type*} {R : Ω → Ω → Prop} {g : Ω × Ω → ℝ}
    {S : Ω → Ω} (hg : IsGMetricCond g) (hself : IsGSelfClosed R g)
    {α : ℝ}
    (hcontr : ∀ ⦃μ₁ μ₂ : Ω⦄, R μ₁ μ₂ → |g (S μ₁, S μ₂)| ≤ α * |g (μ₁, μ₂)|)
    {r : ℕ → Ω} {rStar : Ω} (hpres : IsRelPreserving R r)
    (hstep : ∀ n : ℕ, r (n + 1) = S (r n)) (hconv : IsGConvergent g r rStar) :
    rStar ∈ fixedPointSet S := by
  rcases hself r rStar hpres hconv with ⟨φ, hφ, hφ_rel⟩
  have h1 : IsGConvergent g (fun l ↦ r (φ l + 1)) (S rStar) := by
    rw [isGConvergent_iff]
    have hdom : Tendsto (fun l ↦ α * |g (r (φ l), rStar)|) atTop (nhds 0) := by
      have hsub : Tendsto (fun l ↦ |g (r (φ l), rStar)|) atTop (nhds 0) := hconv.subseq hφ
      simpa only [mul_zero] using hsub.const_mul α
    refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun l ↦ ?_) hdom
    rw [hstep (φ l)]
    exact hcontr (hφ_rel l)
  have h2 : IsGConvergent g (fun l ↦ r (φ l + 1)) rStar :=
    hconv.subseq (hφ.add_const 1)
  rw [mem_fixedPointSet]
  exact tendsto_g_unique hg h1 h2

/-- **Relation-theoretic Banach contraction principle in topological spaces (existence and
Picard convergence)**: under global $g$-metric conditions (g1)–(g3), if $\Omega$ is
$g$-$\mathcal{R}$-complete, $\mathcal{R}$ is $S$-closed, $\Omega(S; \mathcal{R})$ is nonempty,
either $S$ is $g$-$\mathcal{R}$-continuous or $\mathcal{R}$ is $g$-self-closed, and $S$ is a
topologically $\mathcal{R}$-preserving contraction with respect to $g$, then $F(S)$ is nonempty
and for every $r_0 \in \Omega(S; \mathcal{R})$, the Picard sequence $\{S^n(r_0)\}$
$g$-converges to a fixed point of $S$. -/
theorem rel_relContraction_main {Ω : Type*} {R : Ω → Ω → Prop} {g : Ω × Ω → ℝ} {S : Ω → Ω}
    (hg : IsGMetricCond g)
    (hcomp : IsGRelComplete R g)
    (hclosed : IsMapClosed S R)
    (hnonempty : (relSelfSet S R).Nonempty)
    (hreg : IsGRelContinuous R g S ∨ IsGSelfClosed R g)
    (hcontr : IsTopRelContraction R g S) :
    (fixedPointSet S).Nonempty ∧
      ∀ r₀ ∈ relSelfSet S R, ∃ rStar ∈ fixedPointSet S,
        IsGConvergent g (fun n ↦ S^[n] r₀) rStar := by
  rcases hcontr with ⟨α, hα0, hα1, hcontr_le⟩
  have hpicard : ∀ r₀ ∈ relSelfSet S R, ∃ rStar ∈ fixedPointSet S,
      IsGConvergent g (fun n ↦ S^[n] r₀) rStar := by
    intro r₀ hr₀
    have hpres : IsRelPreserving R (fun n ↦ S^[n] r₀) :=
      hclosed.isRelPreserving_iterate hr₀
    have hstep : ∀ n : ℕ, |g (S^[n] r₀, S^[n + 1] r₀)| ≤ α ^ n * |g (r₀, S r₀)| :=
      abs_g_iterate_step_le hα0.le hclosed hcontr_le hr₀
    have hcauchy : IsGCauchy g (fun n ↦ S^[n] r₀) :=
      isGCauchy_of_step_geom hg.2.1 hg.2.2 hα0.le hα1 (abs_nonneg _) hstep
    rcases hcomp (fun n ↦ S^[n] r₀) hpres hcauchy with ⟨rStar, hconv⟩
    refine ⟨rStar, ?_, hconv⟩
    rcases hreg with hcont | hself
    · exact fixedPoint_of_gRelContinuous hg hcont hpres
        (fun n ↦ Function.iterate_succ_apply' S n r₀) hconv
    · exact fixedPoint_of_gSelfClosed hg hself hcontr_le hpres
        (fun n ↦ Function.iterate_succ_apply' S n r₀) hconv
  rcases hnonempty with ⟨r₀, hr₀⟩
  rcases hpicard r₀ hr₀ with ⟨rStar, hfix, _⟩
  exact ⟨⟨rStar, hfix⟩, hpicard⟩

/-- **Sharp relation-restricted separation variant of the relation-theoretic Banach contraction
principle**: if $g$ satisfies global symmetry (g2) and global triangle inequality (g3),
point-separation (g1) on $\mathcal{R}$-related pairs, every point is self-related
($\Omega(S; \mathcal{R}) = \Omega$), $\Omega$ is $g$-$\mathcal{R}$-complete, $\mathcal{R}$ is
$S$-closed, $S$ is $g$-$\mathcal{R}$-continuous, and $S$ is a topologically
$\mathcal{R}$-preserving contraction, then every Picard sequence $\{S^n(r_0)\}$ $g$-converges
to a fixed point of $S$ (in particular $F(S)$ is nonempty whenever $\Omega$ is nonempty). -/
theorem rel_relContraction_of_relSep {Ω : Type*} [Nonempty Ω] {R : Ω → Ω → Prop}
    {g : Ω × Ω → ℝ} {S : Ω → Ω}
    (hsymm : ∀ r u : Ω, |g (r, u)| = |g (u, r)|)
    (htri : ∀ r u t : Ω, |g (r, u)| ≤ |g (r, t)| + |g (t, u)|)
    (hsep : ∀ ⦃r u : Ω⦄, R r u → g (r, u) = 0 → r = u)
    (hself : ∀ x : Ω, R x (S x))
    (hcomp : IsGRelComplete R g)
    (hclosed : IsMapClosed S R)
    (hcont : IsGRelContinuous R g S)
    (hcontr : IsTopRelContraction R g S) :
    (fixedPointSet S).Nonempty ∧
      ∀ r₀ : Ω, ∃ rStar ∈ fixedPointSet S,
        IsGConvergent g (fun n ↦ S^[n] r₀) rStar := by
  rcases hcontr with ⟨α, hα0, hα1, hcontr_le⟩
  have hpicard : ∀ r₀ : Ω, ∃ rStar ∈ fixedPointSet S,
      IsGConvergent g (fun n ↦ S^[n] r₀) rStar := by
    intro r₀
    have hr₀ : R r₀ (S r₀) := hself r₀
    have hpres : IsRelPreserving R (fun n ↦ S^[n] r₀) :=
      hclosed.isRelPreserving_iterate hr₀
    have hstep : ∀ n : ℕ, |g (S^[n] r₀, S^[n + 1] r₀)| ≤ α ^ n * |g (r₀, S r₀)| :=
      abs_g_iterate_step_le hα0.le hclosed hcontr_le hr₀
    have hcauchy : IsGCauchy g (fun n ↦ S^[n] r₀) :=
      isGCauchy_of_step_geom hsymm htri hα0.le hα1 (abs_nonneg _) hstep
    rcases hcomp (fun n ↦ S^[n] r₀) hpres hcauchy with ⟨rStar, hconv⟩
    refine ⟨rStar, ?_, hconv⟩
    have h1 : IsGConvergent g (fun n ↦ S (S^[n] r₀)) (S rStar) :=
      hcont rStar (fun n ↦ S^[n] r₀) hpres hconv
    have h2 : IsGConvergent g (fun n ↦ S (S^[n] r₀)) rStar := by
      have hsub := hconv.subseq (strictMono_nat_of_lt_succ fun _ ↦ Nat.lt_succ_self _)
      refine hsub.congr fun n ↦ ?_
      simp [Function.iterate_succ_apply' S n r₀]
    have hzero : g (rStar, S rStar) = 0 := by
      rw [← abs_eq_zero]
      refine le_antisymm ?_ (abs_nonneg _)
      have hsum : Tendsto
          (fun n ↦ |g (S (S^[n] r₀), rStar)| + |g (S (S^[n] r₀), S rStar)|)
          atTop (nhds 0) := by
        simpa only [add_zero] using h2.add h1
      refine le_of_tendsto_of_tendsto tendsto_const_nhds hsum
        (Eventually.of_forall fun n ↦ ?_)
      calc |g (rStar, S rStar)|
          ≤ |g (rStar, S (S^[n] r₀))| + |g (S (S^[n] r₀), S rStar)| :=
            htri rStar (S rStar) (S (S^[n] r₀))
        _ = |g (S (S^[n] r₀), rStar)| + |g (S (S^[n] r₀), S rStar)| := by
            rw [hsymm rStar (S (S^[n] r₀))]
    rw [mem_fixedPointSet]
    exact (hsep (hself rStar) hzero).symm
  rcases ‹Nonempty Ω› with ⟨r₀⟩
  rcases hpicard r₀ with ⟨rStar, hfix, _⟩
  exact ⟨⟨rStar, hfix⟩, hpicard⟩

private lemma isMapClosed_relSymmClosure {Ω : Type*} {R : Ω → Ω → Prop} {S : Ω → Ω}
    (hclosed : IsMapClosed S R) : IsMapClosed S (relSymmClosure R) := by
  intro r s hrs
  rcases hrs with h | h
  · exact Or.inl (hclosed h)
  · exact Or.inr (hclosed h)

private lemma abs_g_le_sum_path_succ {Ω : Type*} {g : Ω × Ω → ℝ} (hg : IsGMetricCond g) :
    ∀ {k : ℕ} (q : Fin (k + 2) → Ω),
      |g (q 0, q (Fin.last (k + 1)))| ≤ ∑ i : Fin (k + 1), |g (q i.castSucc, q i.succ)|
  | 0, q => by
    rw [Fin.sum_univ_one]
    rfl
  | k + 1, q => by
    rw [Fin.sum_univ_castSucc]
    let q' : Fin (k + 2) → Ω := fun i ↦ q i.castSucc
    have hprev := abs_g_le_sum_path_succ hg q'
    have htri := hg.2.2 (q 0) (q (Fin.last (k + 2))) (q (Fin.last (k + 1)).castSucc)
    refine htri.trans (add_le_add ?_ ?_)
    · simpa [q'] using hprev
    · simp

/-- **Uniqueness of fixed points under $\mathcal{R}^s$-connectedness**: under global $g$-metric
conditions (g1)–(g3), if $\mathcal{R}$ is $S$-closed, $S$ is a topologically
$\mathcal{R}$-preserving contraction, and $S(\Omega)$ is $\mathcal{R}^s$-connected, then any two
fixed points of $S$ are equal. -/
theorem fixedPoint_unique_of_relSymmConnected {Ω : Type*} {R : Ω → Ω → Prop} {g : Ω × Ω → ℝ}
    {S : Ω → Ω} (hg : IsGMetricCond g) (hclosed : IsMapClosed S R)
    (hcontr : IsTopRelContraction R g S)
    (hconn : IsRelConnected (relSymmClosure R) (Set.range S))
    {rStar sStar : Ω} (hr : rStar ∈ fixedPointSet S) (hs : sStar ∈ fixedPointSet S) :
    rStar = sStar := by
  rcases hcontr with ⟨α, hα0, hα1, hcontr_le⟩
  have hsymm_closed : IsMapClosed S (relSymmClosure R) := isMapClosed_relSymmClosure hclosed
  have hsymm_contr : ∀ ⦃x y : Ω⦄, relSymmClosure R x y → |g (S x, S y)| ≤ α * |g (x, y)| := by
    intro x y hxy
    rcases hxy with h | h
    · exact hcontr_le h
    · rw [hg.2.1 (S x) (S y), hg.2.1 x y]
      exact hcontr_le h
  have hr_range : rStar ∈ Set.range S := ⟨rStar, hr⟩
  have hs_range : sStar ∈ Set.range S := ⟨sStar, hs⟩
  rcases hconn hr_range hs_range with ⟨⟨m, p⟩, hm, hp⟩
  dsimp only at hm hp
  rcases hp with ⟨hp0, hplast, hp_step⟩
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 1 := ⟨m - 1, by omega⟩
  let M : ℝ := ∑ i : Fin (k + 1), |g (p i.castSucc, p i.succ)|
  have hiter_edge : ∀ (n : ℕ) (i : Fin (k + 1)),
      |g (S^[n] (p i.castSucc), S^[n] (p i.succ))| ≤ α ^ n * |g (p i.castSucc, p i.succ)| := by
    intro n i
    induction n with
    | zero => simp
    | succ n ih =>
      have hrel : relSymmClosure R (S^[n] (p i.castSucc)) (S^[n] (p i.succ)) :=
        hsymm_closed.iterate n (hp_step i)
      rw [Function.iterate_succ_apply' S n, Function.iterate_succ_apply' S n, pow_succ', mul_assoc]
      exact (hsymm_contr hrel).trans (mul_le_mul_of_nonneg_left ih hα0.le)
  have hbound : ∀ n : ℕ, |g (rStar, sStar)| ≤ α ^ n * M := by
    intro n
    let q : Fin (k + 2) → Ω := fun i ↦ S^[n] (p i)
    have hq0 : q 0 = rStar := by
      dsimp only [q]
      rw [hp0]
      exact Function.iterate_fixed hr n
    have hqlast : q (Fin.last (k + 1)) = sStar := by
      dsimp only [q]
      rw [hplast]
      exact Function.iterate_fixed hs n
    calc |g (rStar, sStar)|
        = |g (q 0, q (Fin.last (k + 1)))| := by rw [hq0, hqlast]
      _ ≤ ∑ i : Fin (k + 1), |g (q i.castSucc, q i.succ)| := abs_g_le_sum_path_succ hg q
      _ ≤ ∑ i : Fin (k + 1), α ^ n * |g (p i.castSucc, p i.succ)| :=
          Finset.sum_le_sum fun i _ ↦ hiter_edge n i
      _ = α ^ n * M := by rw [← Finset.mul_sum]
  apply hg.1 rStar sStar
  rw [← abs_eq_zero]
  refine le_antisymm ?_ (abs_nonneg _)
  have hlim : Tendsto (fun n : ℕ ↦ α ^ n * M) atTop (nhds 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hα0.le hα1).mul_const M
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Eventually.of_forall hbound)

/-- **Relation-theoretic Banach contraction principle in topological spaces (existence and
uniqueness)**: under the hypotheses of `rel_relContraction_main`, if in addition $S(\Omega)$ is
$\mathcal{R}^s$-connected, then $S$ has a unique fixed point in $\Omega$. -/
theorem rel_relContraction_unique {Ω : Type*} {R : Ω → Ω → Prop} {g : Ω × Ω → ℝ} {S : Ω → Ω}
    (hg : IsGMetricCond g)
    (hcomp : IsGRelComplete R g)
    (hclosed : IsMapClosed S R)
    (hnonempty : (relSelfSet S R).Nonempty)
    (hreg : IsGRelContinuous R g S ∨ IsGSelfClosed R g)
    (hcontr : IsTopRelContraction R g S)
    (hconn : IsRelConnected (relSymmClosure R) (Set.range S)) :
    (∃! rStar : Ω, rStar ∈ fixedPointSet S) ∧
      ∀ r₀ ∈ relSelfSet S R, ∃ rStar ∈ fixedPointSet S,
        IsGConvergent g (fun n ↦ S^[n] r₀) rStar := by
  obtain ⟨⟨rStar, hrStar⟩, hpicard⟩ :=
    rel_relContraction_main hg hcomp hclosed hnonempty hreg hcontr
  refine ⟨⟨rStar, hrStar, fun y hy ↦ ?_⟩, hpicard⟩
  exact fixedPoint_unique_of_relSymmConnected hg hclosed hcontr hconn hy hrStar

end MainFixedPoint

section Specializations

/-- **Topological Banach contraction principle (Som et al.)**: on a nonempty $g$-complete
space with global $g$-metric conditions (g1)–(g3), every topologically Banach contraction
$U : \Omega \to \Omega$ has a unique fixed point, and $\{U^n(\eta_0)\}$ $g$-converges to it
for every $\eta_0 \in \Omega$. -/
theorem som_topological_banach_fixedPoint {Ω : Type*} [Nonempty Ω] {g : Ω × Ω → ℝ}
    {U : Ω → Ω} (hg : IsGMetricCond g) (hcomp : IsGComplete g)
    (hcontr : IsTopBanachContraction g U) :
    (∃! rStar : Ω, rStar ∈ fixedPointSet U) ∧
      ∀ η₀ : Ω, ∃ rStar ∈ fixedPointSet U, IsGConvergent g (fun n ↦ U^[n] η₀) rStar := by
  let R : Ω → Ω → Prop := fun _ _ ↦ True
  have hcomp_R : IsGRelComplete R g := hcomp.isGRelComplete R
  have hclosed : IsMapClosed U R := fun _ _ _ ↦ trivial
  have hnonempty : (relSelfSet U R).Nonempty := by
    rcases ‹Nonempty Ω› with ⟨x₀⟩
    exact ⟨x₀, trivial⟩
  have hself : IsGSelfClosed R g := by
    intro μ r _ _
    exact ⟨id, strictMono_id, fun _ ↦ trivial⟩
  have hcontr_R : IsTopRelContraction R g U := (isTopBanachContraction_iff_univ g U).mp hcontr
  have hconn : IsRelConnected (relSymmClosure R) (Set.range U) := by
    rw [isRelConnected_iff_transGen]
    intro r s _ _
    exact Relation.TransGen.single (Or.inl trivial)
  obtain ⟨huniq, hpicard⟩ :=
    rel_relContraction_unique hg hcomp_R hclosed hnonempty (Or.inr hself) hcontr_R hconn
  exact ⟨huniq, fun η₀ ↦ hpicard η₀ trivial⟩

/-- **Universal-relation corollary**: if $\mathcal{R}$ is the universal relation on a nonempty
$g$-complete space with global (g1)–(g3), then every topologically $\mathcal{R}$-preserving
contraction $S : \Omega \to \Omega$ has a unique fixed point to which $\{S^n(r_0)\}$
$g$-converges for every $r_0 \in \Omega$. -/
theorem corollary_universal_rel_fixedPoint {Ω : Type*} [Nonempty Ω] {R : Ω → Ω → Prop}
    {g : Ω × Ω → ℝ} {S : Ω → Ω} (huniv : ∀ u v : Ω, R u v) (hg : IsGMetricCond g)
    (hcomp : IsGComplete g) (hcontr : IsTopRelContraction R g S) :
    (∃! rStar : Ω, rStar ∈ fixedPointSet S) ∧
      ∀ r₀ : Ω, ∃ rStar ∈ fixedPointSet S, IsGConvergent g (fun n ↦ S^[n] r₀) rStar := by
  have hbanach : IsTopBanachContraction g S := by
    rcases hcontr with ⟨α, h0, h1, h⟩
    exact ⟨α, h0, h1, fun μ₁ μ₂ ↦ h (huniv μ₁ μ₂)⟩
  exact som_topological_banach_fixedPoint hg hcomp hbanach

/-- **Metric relation-theoretic contraction theorem (Alam–Imdad, existence)**: on a metric space
$(\Omega, d)$, under conditions (i)–(v) with $g = d$, $F(S)$ is nonempty and $\{S^n(r_0)\}$
converges to a fixed point of $S$ for every $r_0 \in \Omega(S; \mathcal{R})$. -/
theorem alam_imdad_metric_rel_fixedPoint {Ω : Type*} [MetricSpace Ω] {R : Ω → Ω → Prop}
    {S : Ω → Ω}
    (hcomp : IsGRelComplete R (fun p : Ω × Ω ↦ dist p.1 p.2))
    (hclosed : IsMapClosed S R)
    (hnonempty : (relSelfSet S R).Nonempty)
    (hreg : IsGRelContinuous R (fun p : Ω × Ω ↦ dist p.1 p.2) S ∨
      IsGSelfClosed R (fun p : Ω × Ω ↦ dist p.1 p.2))
    (hcontr : IsTopRelContraction R (fun p : Ω × Ω ↦ dist p.1 p.2) S) :
    (fixedPointSet S).Nonempty ∧
      ∀ r₀ ∈ relSelfSet S R, ∃ rStar ∈ fixedPointSet S,
        Tendsto (fun n ↦ S^[n] r₀) atTop (nhds rStar) := by
  obtain ⟨hne, hpic⟩ :=
    rel_relContraction_main isGMetricCond_dist hcomp hclosed hnonempty hreg hcontr
  refine ⟨hne, fun r₀ hr₀ ↦ ?_⟩
  rcases hpic r₀ hr₀ with ⟨rStar, hfix, hconv⟩
  exact ⟨rStar, hfix, (isGConvergent_dist_iff _ _).mp hconv⟩

/-- **Metric relation-theoretic contraction theorem (Alam–Imdad, uniqueness)**: if in addition
$S(\Omega)$ is $\mathcal{R}^s$-connected, then $F(S)$ is a singleton. -/
theorem alam_imdad_metric_rel_fixedPoint_unique {Ω : Type*} [MetricSpace Ω] {R : Ω → Ω → Prop}
    {S : Ω → Ω}
    (hcomp : IsGRelComplete R (fun p : Ω × Ω ↦ dist p.1 p.2))
    (hclosed : IsMapClosed S R)
    (hnonempty : (relSelfSet S R).Nonempty)
    (hreg : IsGRelContinuous R (fun p : Ω × Ω ↦ dist p.1 p.2) S ∨
      IsGSelfClosed R (fun p : Ω × Ω ↦ dist p.1 p.2))
    (hcontr : IsTopRelContraction R (fun p : Ω × Ω ↦ dist p.1 p.2) S)
    (hconn : IsRelConnected (relSymmClosure R) (Set.range S)) :
    (∃! rStar : Ω, rStar ∈ fixedPointSet S) ∧
      ∀ r₀ ∈ relSelfSet S R, ∃ rStar ∈ fixedPointSet S,
        Tendsto (fun n ↦ S^[n] r₀) atTop (nhds rStar) := by
  obtain ⟨huniq, hpic⟩ :=
    rel_relContraction_unique isGMetricCond_dist hcomp hclosed hnonempty hreg hcontr hconn
  refine ⟨huniq, fun r₀ hr₀ ↦ ?_⟩
  rcases hpic r₀ hr₀ with ⟨rStar, hfix, hconv⟩
  exact ⟨rStar, hfix, (isGConvergent_dist_iff _ _).mp hconv⟩

/-- **Partially ordered metric space contraction theorem (Ran–Reurings, existence)**: on a
partially ordered metric space $(\Omega, d, \le)$, under conditions (i)–(v) for
$\mathcal{R} = (\le)$, $F(S)$ is nonempty and $\{S^n(r_0)\}$ converges to a fixed point of $S$
for every $r_0 \in \Omega(S; \le)$. -/
theorem ran_reurings_order_rel_fixedPoint {Ω : Type*} [MetricSpace Ω] [PartialOrder Ω]
    {S : Ω → Ω}
    (hcomp : IsGRelComplete (· ≤ ·) (fun p : Ω × Ω ↦ dist p.1 p.2))
    (hclosed : IsMapClosed S (· ≤ ·))
    (hnonempty : (relSelfSet S (· ≤ ·)).Nonempty)
    (hreg : IsGRelContinuous (· ≤ ·) (fun p : Ω × Ω ↦ dist p.1 p.2) S ∨
      IsGSelfClosed (· ≤ ·) (fun p : Ω × Ω ↦ dist p.1 p.2))
    (hcontr : IsTopRelContraction (· ≤ ·) (fun p : Ω × Ω ↦ dist p.1 p.2) S) :
    (fixedPointSet S).Nonempty ∧
      ∀ r₀ ∈ relSelfSet S (· ≤ ·), ∃ rStar ∈ fixedPointSet S,
        Tendsto (fun n ↦ S^[n] r₀) atTop (nhds rStar) :=
  alam_imdad_metric_rel_fixedPoint hcomp hclosed hnonempty hreg hcontr

/-- **Partially ordered metric space contraction theorem (Ran–Reurings, uniqueness)**: if in
addition $S(\Omega)$ is $(\le)^s$-connected, then $F(S)$ is a singleton. -/
theorem ran_reurings_order_rel_fixedPoint_unique {Ω : Type*} [MetricSpace Ω] [PartialOrder Ω]
    {S : Ω → Ω}
    (hcomp : IsGRelComplete (· ≤ ·) (fun p : Ω × Ω ↦ dist p.1 p.2))
    (hclosed : IsMapClosed S (· ≤ ·))
    (hnonempty : (relSelfSet S (· ≤ ·)).Nonempty)
    (hreg : IsGRelContinuous (· ≤ ·) (fun p : Ω × Ω ↦ dist p.1 p.2) S ∨
      IsGSelfClosed (· ≤ ·) (fun p : Ω × Ω ↦ dist p.1 p.2))
    (hcontr : IsTopRelContraction (· ≤ ·) (fun p : Ω × Ω ↦ dist p.1 p.2) S)
    (hconn : IsRelConnected (relSymmClosure (· ≤ ·)) (Set.range S)) :
    (∃! rStar : Ω, rStar ∈ fixedPointSet S) ∧
      ∀ r₀ ∈ relSelfSet S (· ≤ ·), ∃ rStar ∈ fixedPointSet S,
        Tendsto (fun n ↦ S^[n] r₀) atTop (nhds rStar) :=
  alam_imdad_metric_rel_fixedPoint_unique hcomp hclosed hnonempty hreg hcontr hconn

end Specializations

end Papers.arxiv_2509_10497
