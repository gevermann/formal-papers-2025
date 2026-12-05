module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ioan Trifoi, "Fixed points theorems for
   $b$-enriched multivalued nonexpansive mappings and *-$b$-enriched nonexpansive mappings",
   arXiv:2503.23309, https://arxiv.org/abs/2503.23309. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FormalizedPaper.FejerMonotone
public import Papers.arxiv_2503_23309.Preliminaries

import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Convergence of Krasnoselskii Iterations for $b$-Enriched Multivalued Nonexpansive Mappings

This module formalizes the first part of Section 2 ("Main results") of Ioan Trifoi, *"Fixed points
theorems for $b$-enriched multivalued nonexpansive mappings and \*-\(b\)-enriched nonexpansive
mappings"* (`arXiv:2503.23309`), under standard Lean axioms.

## Main declarations

- `IsEnrichedMultivaluedKrasnoselskiiSeq`: Krasnoselskii iteration sequences
  $x_{n+1} = (1 - \theta) x_n + \theta y_n$ with $y_n \in T(x_n)$.
- `exists_enrichedMultivaluedKrasnoselskiiSeq`: existence of an infinite Krasnoselskii sequence
  on any $T$-invariant nonempty subset.
- `tendsto_infDist_zero_of_enrichedMultivaluedKrasnoselskii`: asymptotic regularity
  $\lim_{n \to \infty} d(x_n, T x_n) = 0$ (and boundedness + $\lim_{n \to \infty} \|x_n - p\|$) for
  `0 < θ < 1 / (b + 1)`.
- `exists_counterexample_convbenm_theta_eq_inv`, `exists_counterexample_convbenm_theta_gt_inv`:
  compact convex counterexamples showing $\theta < 1/(b+1)$ is sharp for `\label{convbenm}`, and
  `\label{weaklyconvbenm}`.
- `exists_fixedPt_tendsto_of_hemicompact`: strong convergence under hemicompactness and
  Hausdorff continuity.
- `exists_fixedPt_tendsto_of_isCompact`: strong convergence on compact convex sets.
- `exists_fixedPt_tendsto_weak_of_weakCompact`: weak convergence on weakly compact convex sets.
- `example_enriched_not_nonexpansive`: analysis of $T(x) = [1/x, 1/x^2]$ on $[1/2, 1]$ (codomain
  in $K([1, 4])$ rather than $K([1/2, 1])$, not nonexpansive, not quasi-nonexpansive,
  $15/2$-enriched multivalued nonexpansive, and failure at $b = 5/2$).
- `exists_witness_enriched_multivalued_hilbert`: joint intended-domain non-vacuity witness on
  `EuclideanSpace ℝ (Fin 2)` with genuine non-singleton compact values, $b = 2$, $F(T) = \{0\}$,
  $T(0) = \{0\}$, Hausdorff continuity, and failure of Hausdorff nonexpansiveness ($b = 0$).

## Source correspondence

- `\label{convbenm}`, `\label{Krasnoselskiibenm}`: `IsEnrichedMultivaluedKrasnoselskiiSeq`,
  `tendsto_infDist_zero_of_enrichedMultivaluedKrasnoselskii`,
  `exists_counterexample_convbenm_theta_eq_inv`, `exists_counterexample_convbenm_theta_gt_inv`
- `\label{strongconvbemnm}`, `\label{Krasnoselskiibenm02}`:
  `exists_fixedPt_tendsto_of_hemicompact`, `exists_counterexample_strongconvbemnm_nonempty`
- `\label{strongconvbemnm01}`, `\label{Krasnoselskiibenm021}`:
  `exists_fixedPt_tendsto_of_isCompact`
- `\label{weaklyconvbenm}`, `\label{Krasnoselskiibenm01}`:
  `exists_fixedPt_tendsto_weak_of_weakCompact`
- Example 1: `example_enriched_not_nonexpansive`

## Formalization Notes

1. In `\label{convbenm}`, and
   `\label{weaklyconvbenm}`, the parameter $\theta$ must satisfy $0 < \theta < \frac{1}{b + 1}$
   (so that $\lambda = (b + 1)\theta \in (0, 1)$), not arbitrary $\theta \in (0, 1)$. For $b = 1$
   on $C = [-1, 1] \subseteq \mathbb{R}$ with $T(x) = \{\max(-1, \min(1, -3x))\}$, $T$ is
   $1$-enriched nonexpansive and Hausdorff continuous with $F(T) = \{0\}$ and $T(0) = \{0\}$, yet
   both $\theta = 1/(b+1) = 1/2$ (`x₀ = 1/3`) and $\theta = 3/4 \in (1/(b+1), 1)$ (`x₀ = 3/5`)
   produce non-convergent period-$2$ oscillations with $d(x_n, T(x_n)) \not\to 0$.
2. In `\label{strongconvbemnm}`, $F(T) \neq \emptyset$ is tacitly invoked from `\label{convbenm}`
   but omitted from the statement; without it, $T(x) = \{x + 1\}$ on $C = [0, \infty)$ is
   $0$-enriched nonexpansive, hemicompact, and Hausdorff continuous with $F(T) = \emptyset$
   (`exists_counterexample_strongconvbemnm_nonempty`). In `\label{strongconvbemnm01}`, compactness
   of $K$ guarantees $F(T) \neq \emptyset$ automatically via `\label{Abbasexistence}`.
3. For $C = [1/2, 1]$ and $T(x) = [1/x, 1/x^2]$, $T(1/2) = [2, 4] \nsubseteq [1/2, 1]$ (so $T$
   takes values in $K([1, 4]) \subset K(\mathbb{R})$ rather than $K(C)$), and near $x = 1/2$ the
   sharp minimal enrichment constant is $b = 15/2$ rather than $b = 5/2$
   (`example_enriched_not_nonexpansive`).
-/

@[expose] public section

open Bornology Filter Set
open scoped InnerProductSpace NNReal Pointwise Topology

namespace Papers.arxiv_2503_23309

/-! ### Krasnoselskii Iteration Sequences for Multivalued Mappings -/

section KrasnoselskiiSeq

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A pair `(x, y)` of sequences in `E` is a Krasnoselskii iteration sequence for `T : E → Set E`
with initial point `x₀ ∈ C` and step size `θ` if `x 0 = x₀`, `y n ∈ T (x n)`, and
`x (n + 1) = (1 - θ) • x n + θ • y n` for all `n : ℕ`. -/
def IsEnrichedMultivaluedKrasnoselskiiSeq (C : Set E) (T : E → Set E) (x₀ : E) (θ : ℝ)
    (x y : ℕ → E) : Prop :=
  x 0 = x₀ ∧ ∀ n : ℕ, x n ∈ C ∧ y n ∈ T (x n) ∧ x (n + 1) = (1 - θ) • x n + θ • y n

/-- Definitional equality for `IsEnrichedMultivaluedKrasnoselskiiSeq`. -/
theorem isEnrichedMultivaluedKrasnoselskiiSeq_def (C : Set E) (T : E → Set E) (x₀ : E) (θ : ℝ)
    (x y : ℕ → E) :
    IsEnrichedMultivaluedKrasnoselskiiSeq C T x₀ θ x y =
      (x 0 = x₀ ∧ ∀ n : ℕ, x n ∈ C ∧ y n ∈ T (x n) ∧ x (n + 1) = (1 - θ) • x n + θ • y n) :=
  rfl

/-- Characterization of `IsEnrichedMultivaluedKrasnoselskiiSeq`. -/
@[simp, grind =]
theorem isEnrichedMultivaluedKrasnoselskiiSeq_iff {C : Set E} {T : E → Set E} {x₀ : E} {θ : ℝ}
    {x y : ℕ → E} :
    IsEnrichedMultivaluedKrasnoselskiiSeq C T x₀ θ x y ↔
      x 0 = x₀ ∧ ∀ n : ℕ, x n ∈ C ∧ y n ∈ T (x n) ∧ x (n + 1) = (1 - θ) • x n + θ • y n :=
  Iff.rfl

/-- Existence of a Krasnoselskii iteration sequence starting at `x₀ ∈ C` whenever `C` is convex,
`θ ∈ [0, 1]`, and `T x` is nonempty and contained in `C` for every `x ∈ C`. -/
theorem exists_enrichedMultivaluedKrasnoselskiiSeq {C : Set E} (hCconv : Convex ℝ C)
    {T : E → Set E} (hT_ne : ∀ x ∈ C, (T x).Nonempty) (hT_sub : ∀ x ∈ C, T x ⊆ C)
    {x₀ : E} (hx₀ : x₀ ∈ C) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    ∃ x y : ℕ → E, IsEnrichedMultivaluedKrasnoselskiiSeq C T x₀ θ x y := by
  classical
  let step : {u : E // u ∈ C} → {u : E // u ∈ C} × E := fun u ↦
    let y := (hT_ne u.1 u.2).some
    let hy : y ∈ T u.1 := (hT_ne u.1 u.2).some_mem
    ⟨⟨(1 - θ) • u.1 + θ • y, hCconv u.2 (hT_sub u.1 u.2 hy) (sub_nonneg.mpr hθ.2) hθ.1
      (sub_add_cancel 1 θ)⟩, y⟩
  let seq : ℕ → {u : E // u ∈ C} := Nat.rec ⟨x₀, hx₀⟩ fun _ u ↦ (step u).1
  refine ⟨fun n ↦ (seq n).1, fun n ↦ (step (seq n)).2, rfl, fun n ↦ ?_⟩
  refine ⟨(seq n).2, (hT_ne (seq n).1 (seq n).2).some_mem, rfl⟩

end KrasnoselskiiSeq

/-! ### Asymptotic Regularity (`convbenm`) -/

section Theorem2

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Let `C` be a convex subset of a real inner product space `H` and `T : C → CB(C)` a
$b$-enriched multivalued nonexpansive mapping with `F(T)` nonempty and `T p = {p}` for all
`p ∈ F(T)`. For any `x₀ ∈ C`, any `θ ∈ (0, 1 / (b + 1))`, and any Krasnoselskii iteration
`(x, y)` given by `x_{n+1} = (1 - θ) x_n + θ y_n` with `y_n ∈ T(x_n)`, the sequence `(x_n)` is
bounded, `‖x_n - p‖` converges for every `p ∈ F(T)`, and `Metric.infDist (x n) (T (x n)) → 0`. -/
theorem tendsto_infDist_zero_of_enrichedMultivaluedKrasnoselskii {C : Set H}
    (hCconv : Convex ℝ C) {b : ℝ} {T : H → Set H}
    (hTcb : IsClosedBoundedValuedOn C T) (hT : IsEnrichedMultivaluedNonexpansiveWithOn b C T)
    (hFne : (multivaluedFixedPtsOn C T).Nonempty)
    (hEnd : ∀ p ∈ multivaluedFixedPtsOn C T, T p = {p})
    {x₀ : H} {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1 / (b + 1))
    {x y : ℕ → H} (hseq : IsEnrichedMultivaluedKrasnoselskiiSeq C T x₀ θ x y) :
    IsBounded (range x) ∧
      (∀ p ∈ multivaluedFixedPtsOn C T, ∃ l ≥ 0, Tendsto (fun n ↦ ‖x n - p‖) atTop (nhds l)) ∧
      Tendsto (fun n ↦ Metric.infDist (x n) (T (x n))) atTop (nhds 0) := by
  have hb₀ : 0 ≤ b := hT.nonneg
  have hb1 : 0 < b + 1 := by linarith
  set μ : ℝ := 1 / (b + 1) with hμ_def
  have hμ₀ : 0 < μ := by positivity
  have hμ₁ : μ ≤ 1 := div_le_one_of_le₀ (by linarith) hb1.le
  set lam : ℝ := (b + 1) * θ with hlam_def
  have hlam₀ : 0 < lam := mul_pos hb1 hθ₀
  have hlam₁ : lam < 1 := by
    calc lam = (b + 1) * θ := rfl
      _ < (b + 1) * (1 / (b + 1)) := mul_lt_mul_of_pos_left hθ₁ hb1
      _ = 1 := mul_one_div_cancel hb1.ne'
  have hθ_eq : θ = lam * μ := by
    simp only [lam, μ]
    field_simp
  let S : H → Set H := averagedSetMap μ T
  have hScb : IsClosedBoundedValuedOn C S :=
    isClosedBoundedValuedOn_averagedSetMap hCconv ⟨hμ₀.le, hμ₁⟩ hμ₀.ne' hTcb
  have hSne : IsMultivaluedNonexpansiveOn C S := hT.isMultivaluedNonexpansiveOn_averagedSetMap
  have hEndS : ∀ p ∈ multivaluedFixedPtsOn C S, S p = {p} := fun p hp ↦ by
    rw [multivaluedFixedPtsOn_averagedSetMap hμ₀.ne'] at hp
    have hTp : T p = {p} := hEnd p hp
    ext z
    simp only [S, averagedSetMap_apply, hTp, mem_image, mem_singleton_iff]
    exact ⟨fun ⟨_, hy, hyz⟩ ↦ by subst hy; rw [← hyz]; module,
      fun h ↦ ⟨p, rfl, by rw [h]; module⟩⟩
  let yμ : ℕ → H := fun n ↦ (1 - μ) • x n + μ • y n
  have hyμ_mem : ∀ n, yμ n ∈ S (x n) := fun n ↦ ⟨y n, (hseq.2 n).2.1, rfl⟩
  have hx_succ : ∀ n, x (n + 1) = (1 - lam) • x n + lam • yμ n := fun n ↦ by
    have hstep := (hseq.2 n).2.2
    rw [hstep, hθ_eq]
    dsimp [yμ]
    have hlamμ : (1 - lam) + lam * (1 - μ) = 1 - lam * μ := by ring
    calc (1 - lam * μ) • x n + (lam * μ) • y n
        = ((1 - lam) + lam * (1 - μ)) • x n + (lam * μ) • y n := by rw [hlamμ]
      _ = (1 - lam) • x n + lam • ((1 - μ) • x n + μ • y n) := by module
  have hy_bound : ∀ p ∈ multivaluedFixedPtsOn C S, ∀ n : ℕ, ‖yμ n - p‖ ≤ ‖x n - p‖ := by
    intro p hp n
    calc ‖yμ n - p‖
        = dist (yμ n) p := (dist_eq_norm _ _).symm
      _ = Metric.infDist (yμ n) (S p) := by rw [hEndS p hp, Metric.infDist_singleton]
      _ ≤ Metric.hausdorffDist (S (x n)) (S p) :=
          (hScb.isClosedBounded (hseq.2 n).1).infDist_le_hausdorffDist_of_mem
            (hScb.isClosedBounded hp.1) (hyμ_mem n)
      _ ≤ ‖x n - p‖ := hSne (hseq.2 n).1 hp.1
  have hfejer : Metric.IsFejerMonotone (multivaluedFixedPtsOn C S) x := by
    intro p hp n
    rw [dist_eq_norm, dist_eq_norm, hx_succ n]
    have hsub : (1 - lam) • x n + lam • yμ n - p =
        (1 - lam) • (x n - p) + lam • (yμ n - p) := by module
    rw [hsub]
    calc ‖(1 - lam) • (x n - p) + lam • (yμ n - p)‖
        ≤ ‖(1 - lam) • (x n - p)‖ + ‖lam • (yμ n - p)‖ := norm_add_le _ _
      _ = (1 - lam) * ‖x n - p‖ + lam * ‖yμ n - p‖ := by
          rw [norm_smul_of_nonneg (sub_nonneg.mpr hlam₁.le), norm_smul_of_nonneg hlam₀.le]
      _ ≤ (1 - lam) * ‖x n - p‖ + lam * ‖x n - p‖ := by
          gcongr; exact hy_bound p hp n
      _ = ‖x n - p‖ := by ring
  have hFSne : (multivaluedFixedPtsOn C S).Nonempty := by
    rwa [multivaluedFixedPtsOn_averagedSetMap hμ₀.ne']
  have hbdd : IsBounded (range x) := hfejer.isBounded_range hFSne
  have hconv_dist : ∀ p ∈ multivaluedFixedPtsOn C T,
      ∃ l ≥ 0, Tendsto (fun n ↦ ‖x n - p‖) atTop (nhds l) := by
    intro p hp
    rw [← multivaluedFixedPtsOn_averagedSetMap hμ₀.ne'] at hp
    obtain ⟨l, hl₀, hlim⟩ := hfejer.exists_tendsto_dist hp
    refine ⟨l, hl₀, ?_⟩
    simpa only [dist_eq_norm] using hlim
  obtain ⟨p₀, hp₀⟩ := hFne
  have hp₀S : p₀ ∈ multivaluedFixedPtsOn C S := by
    rwa [multivaluedFixedPtsOn_averagedSetMap hμ₀.ne']
  have hsq_rec : ∀ n : ℕ, ‖x (n + 1) - p₀‖ ^ 2 ≤
      ‖x n - p₀‖ ^ 2 - lam * (1 - lam) * ‖x n - yμ n‖ ^ 2 := by
    intro n
    rw [hx_succ n]
    have hsub : (1 - lam) • x n + lam • yμ n - p₀ =
        (1 - lam) • (x n - p₀) + lam • (yμ n - p₀) := by module
    have hdiff : (x n - p₀) - (yμ n - p₀) = x n - yμ n := by abel
    rw [hsub, norm_combo_sq lam (x n - p₀) (yμ n - p₀), hdiff]
    have hy_sq : ‖yμ n - p₀‖ ^ 2 ≤ ‖x n - p₀‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hy_bound p₀ hp₀S n) 2
    nlinarith [hlam₀]
  have hb_nonneg : ∀ n : ℕ, 0 ≤ lam * (1 - lam) * ‖x n - yμ n‖ ^ 2 := fun n ↦ by positivity
  have hqf := quasi_fejer_additive (u := fun n ↦ ‖x n - p₀‖ ^ 2)
    (b := fun n ↦ lam * (1 - lam) * ‖x n - yμ n‖ ^ 2) (ε := fun _ ↦ 0)
    (fun _ ↦ sq_nonneg _) hb_nonneg (fun _ ↦ le_rfl)
    (fun n ↦ by simpa only [add_zero] using hsq_rec n) summable_zero
  have htend_sq : Tendsto (fun n ↦ ‖x n - yμ n‖ ^ 2) atTop (nhds 0) := by
    have hpos : 0 < lam * (1 - lam) := mul_pos hlam₀ (sub_pos.mpr hlam₁)
    have hdiv := hqf.2.1.div_const (lam * (1 - lam))
    simpa [mul_div_cancel_left₀ _ hpos.ne', zero_div] using hdiv
  have htend_norm : Tendsto (fun n ↦ ‖x n - yμ n‖) atTop (nhds 0) := by
    have hsqrt := (Continuous.tendsto Real.continuous_sqrt 0).comp htend_sq
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt
  have htend_yn : Tendsto (fun n ↦ ‖x n - y n‖) atTop (nhds 0) := by
    have hrel : ∀ n, ‖x n - y n‖ = μ⁻¹ * ‖x n - yμ n‖ := fun n ↦ by
      have hsub : x n - yμ n = μ • (x n - y n) := by
        dsimp [yμ]; module
      rw [hsub, norm_smul_of_nonneg hμ₀.le, inv_mul_cancel_left₀ hμ₀.ne']
    simp_rw [hrel]
    simpa using htend_norm.const_mul μ⁻¹
  have hinf_le : ∀ n, Metric.infDist (x n) (T (x n)) ≤ ‖x n - y n‖ := fun n ↦ by
    rw [← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem (hseq.2 n).2.1
  have htend_inf : Tendsto (fun n ↦ Metric.infDist (x n) (T (x n))) atTop (nhds 0) :=
    squeeze_zero (fun _ ↦ Metric.infDist_nonneg) hinf_le htend_yn
  exact ⟨hbdd, hconv_dist, htend_inf⟩

private def clampedNegThree (u : ℝ) : ℝ :=
  max (-1) (min 1 (-3 * u))

private lemma clampedNegThree_mem_Icc (u : ℝ) : clampedNegThree u ∈ Set.Icc (-1 : ℝ) 1 := by
  dsimp [clampedNegThree]
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private lemma clampedNegThree_cases (u : ℝ) :
    (u ≤ -1 / 3 ∧ clampedNegThree u = 1) ∨
      (-1 / 3 ≤ u ∧ u ≤ 1 / 3 ∧ clampedNegThree u = -3 * u) ∨
      (1 / 3 ≤ u ∧ clampedNegThree u = -1) := by
  dsimp [clampedNegThree]
  rcases le_total u (-1 / 3) with hu1 | hu1
  · left
    exact ⟨hu1, by rw [min_eq_left (by linarith), max_eq_right (by norm_num)]⟩
  · rcases le_total u (1 / 3) with hu2 | hu2
    · right; left
      exact ⟨hu1, hu2, by rw [min_eq_right (by linarith), max_eq_right (by linarith)]⟩
    · right; right
      exact ⟨hu2, by rw [min_eq_right (by linarith), max_eq_left (by linarith)]⟩

private lemma linear_add_clampedNegThree_abs_sub_le {c K : ℝ}
    (hc1 : |c - 3| ≤ K) (hc2 : |c| ≤ K) (u v : ℝ) :
    |(c * u + clampedNegThree u) - (c * v + clampedNegThree v)| ≤ K * |u - v| := by
  wlog huv : u ≤ v generalizing u v
  · rw [abs_sub_comm (c * u + _) (c * v + _), abs_sub_comm u v]
    exact this v u (le_of_not_ge huv)
  rw [abs_sub_comm u v, abs_of_nonneg (sub_nonneg.mpr huv), abs_le]
  rw [abs_le] at hc1 hc2
  rcases clampedNegThree_cases u with ⟨hu1, hgu⟩ | ⟨hu1, hu2, hgu⟩ | ⟨hu1, hgu⟩ <;>
    rcases clampedNegThree_cases v with ⟨hv1, hgv⟩ | ⟨hv1, hv2, hgv⟩ | ⟨hv1, hgv⟩ <;>
    rw [hgu, hgv] <;>
    constructor <;> nlinarith

private lemma add_clampedNegThree_abs_sub_le (u v : ℝ) :
    |(u + clampedNegThree u) - (v + clampedNegThree v)| ≤ 2 * |u - v| := by
  simpa using
    linear_add_clampedNegThree_abs_sub_le (c := 1) (K := 2) (by norm_num) (by norm_num) u v

private lemma clampedNegThree_abs_sub_le (u v : ℝ) :
    |clampedNegThree u - clampedNegThree v| ≤ 3 * |u - v| := by
  simpa using
    linear_add_clampedNegThree_abs_sub_le (c := 0) (K := 3) (by norm_num) (by norm_num) u v

private lemma two_mul_add_clampedNegThree_abs_sub_le (u v : ℝ) :
    |(2 * u + clampedNegThree u) - (2 * v + clampedNegThree v)| ≤ 2 * |u - v| :=
  linear_add_clampedNegThree_abs_sub_le (c := 2) (K := 2) (by norm_num) (by norm_num) u v

private lemma clampedNegThree_fixedPts :
    multivaluedFixedPtsOn (Set.Icc (-1 : ℝ) 1) (fun u ↦ {clampedNegThree u}) = {0} := by
  ext u
  simp only [mem_multivaluedFixedPtsOn_iff, mem_singleton_iff, mem_Icc]
  constructor
  · rintro ⟨_, h⟩
    rcases lt_trichotomy u 0 with hu | rfl | hu
    · have hmin : 0 < min 1 (-3 * u) := lt_min zero_lt_one (by linarith)
      have hpos : 0 < clampedNegThree u := lt_max_of_lt_right hmin
      linarith
    · rfl
    · have hmin : min 1 (-3 * u) < 0 := min_lt_of_right_lt (by linarith)
      have hneg : clampedNegThree u < 0 := max_lt (by norm_num) hmin
      linarith
  · rintro rfl
    exact ⟨⟨by norm_num, by norm_num⟩, by norm_num [clampedNegThree]⟩

private lemma clampedNegThree_props :
    let C : Set ℝ := Set.Icc (-1 : ℝ) 1
    let T : ℝ → Set ℝ := fun u ↦ {clampedNegThree u}
    C.Nonempty ∧ IsCompact C ∧ Convex ℝ C ∧
      IsCompactValuedOn C T ∧ IsClosedBoundedValuedOn C T ∧
      IsEnrichedMultivaluedNonexpansiveWithOn 1 C T ∧
      (multivaluedFixedPtsOn C T).Nonempty ∧ (∀ p ∈ multivaluedFixedPtsOn C T, T p = {p}) ∧
      (∀ p ∈ C, Tendsto (fun u ↦ Metric.hausdorffDist (T u) (T p)) (nhdsWithin p C) (nhds 0)) := by
  intro C T
  have hcmp : IsCompactValuedOn C T := fun u _ ↦
    ⟨fun _ hz ↦ by
      simp only [T, mem_singleton_iff] at hz
      subst hz
      exact clampedNegThree_mem_Icc u,
      ⟨_, rfl⟩, isCompact_singleton⟩
  have hcb : IsClosedBoundedValuedOn C T := hcmp.isClosedBoundedValuedOn
  have henr : IsEnrichedMultivaluedNonexpansiveWithOn 1 C T := by
    refine ⟨by norm_num, fun u _ v _ ↦ ?_⟩
    simp only [T, Set.image_singleton, smul_eq_mul, one_mul, Metric.hausdorffDist_singleton,
      Real.dist_eq, Real.norm_eq_abs]
    linarith [add_clampedNegThree_abs_sub_le u v]
  have hFne : (multivaluedFixedPtsOn C T).Nonempty := by
    rw [clampedNegThree_fixedPts]
    exact ⟨0, rfl⟩
  have hEnd : ∀ p ∈ multivaluedFixedPtsOn C T, T p = {p} := fun p hp ↦ by
    rw [clampedNegThree_fixedPts, mem_singleton_iff] at hp
    subst hp
    simp [T, clampedNegThree]
  have hCont : ∀ p ∈ C,
      Tendsto (fun u ↦ Metric.hausdorffDist (T u) (T p)) (nhdsWithin p C) (nhds 0) := by
    intro p _
    have hbd : ∀ u, Metric.hausdorffDist (T u) (T p) ≤ 3 * dist u p := fun u ↦ by
      simp only [T, Metric.hausdorffDist_singleton, Real.dist_eq]
      exact clampedNegThree_abs_sub_le u p
    have h0 : Tendsto (fun u ↦ 3 * dist u p) (nhdsWithin p C) (nhds 0) := by
      have hdist : Tendsto (fun u : ℝ ↦ dist u p) (nhdsWithin p C) (nhds 0) :=
        ((continuous_id.dist continuous_const).tendsto' p 0 (dist_self p)).mono_left
          (nhdsWithin_le_nhds (s := C))
      simpa using hdist.const_mul 3
    exact squeeze_zero (fun _ ↦ Metric.hausdorffDist_nonneg) hbd h0
  exact ⟨⟨0, by norm_num [C]⟩, isCompact_Icc, convex_Icc (-1) 1,
    hcmp, hcb, henr, hFne, hEnd, hCont⟩

/-- Boundary counterexample showing why $\theta < 1/(b + 1)$ is sharp for asymptotic regularity
and convergence on compact convex sets: on $C = [-1, 1] \subseteq \mathbb{R}$,
$T(x) = \{\max(-1, \min(1, -3x))\}$ is compact valued, Hausdorff continuous, and $1$-enriched
multivalued nonexpansive with $F(T) = \{0\}$ and $T(0) = \{0\}$, yet at the boundary value
$\theta = 1/(b + 1) = 1/2$ with $x_0 = 1/3$, the Krasnoselskii sequence oscillates as
$(-1)^n / 3$ with $d(x_n, T(x_n)) = 4/3 \not\to 0$ and no weak or strong limit. -/
theorem exists_counterexample_convbenm_theta_eq_inv :
    ∃ (C : Set ℝ) (b : ℝ) (T : ℝ → Set ℝ) (x₀ θ : ℝ) (x y : ℕ → ℝ),
      C.Nonempty ∧ IsCompact C ∧ Convex ℝ C ∧
      IsCompactValuedOn C T ∧ IsEnrichedMultivaluedNonexpansiveWithOn b C T ∧
      (multivaluedFixedPtsOn C T).Nonempty ∧ (∀ p ∈ multivaluedFixedPtsOn C T, T p = {p}) ∧
      (∀ p ∈ C, Tendsto (fun u ↦ Metric.hausdorffDist (T u) (T p)) (nhdsWithin p C) (nhds 0)) ∧
      x₀ ∈ C ∧ θ = 1 / (b + 1) ∧ 0 < θ ∧ θ < 1 ∧
      IsEnrichedMultivaluedKrasnoselskiiSeq C T x₀ θ x y ∧
      ¬ Tendsto (fun n ↦ Metric.infDist (x n) (T (x n))) atTop (nhds 0) ∧
      ¬ ∃ q : ℝ, Tendsto (fun n ↦ toWeakSpace ℝ ℝ (x n)) atTop (nhds (toWeakSpace ℝ ℝ q)) := by
  obtain ⟨hCne, hKc, hCc, hcmp, _, henr, hFne, hEnd, hCont⟩ := clampedNegThree_props
  refine ⟨Set.Icc (-1) 1, 1, fun u ↦ {clampedNegThree u}, 1 / 3, 1 / 2,
    fun n ↦ (-1 : ℝ) ^ n * (1 / 3), fun n ↦ -((-1 : ℝ) ^ n),
    hCne, hKc, hCc, hcmp, henr, hFne, hEnd, hCont,
    by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · refine ⟨by norm_num, fun n ↦ ⟨?_, ?_, ?_⟩⟩
    · have h1 : |(-1 : ℝ) ^ n| = 1 := by simp
      rw [mem_Icc, ← abs_le, abs_mul, h1, one_mul]
      norm_num
    · simp only [mem_singleton_iff]
      rcases neg_one_pow_eq_or ℝ n with hpow | hpow <;>
        norm_num [hpow, clampedNegThree]
    · dsimp only
      rw [pow_succ']
      simp only [smul_eq_mul]
      ring
  · intro hlim
    have hconst : (fun n : ℕ ↦
        Metric.infDist ((-1 : ℝ) ^ n * (1 / 3))
          {clampedNegThree ((-1 : ℝ) ^ n * (1 / 3))}) =
        fun _ ↦ (4 / 3 : ℝ) := by
      ext n
      rcases neg_one_pow_eq_or ℝ n with hpow | hpow <;>
        norm_num [hpow, clampedNegThree, Metric.infDist_singleton, Real.dist_eq]
    rw [hconst] at hlim
    have h0 : (0 : ℝ) = 4 / 3 := tendsto_nhds_unique hlim tendsto_const_nhds
    norm_num at h0
  · rintro ⟨q, hq⟩
    have hev := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hq)
      (ContinuousLinearMap.id ℝ ℝ)
    have hdiff : Tendsto (fun n ↦ (-1 : ℝ) ^ (n + 1) * (1 / 3) - (-1 : ℝ) ^ n * (1 / 3))
        atTop (nhds (q - q)) := (hev.comp (tendsto_add_atTop_nat 1)).sub hev
    rw [sub_self] at hdiff
    have hdist : ∀ n : ℕ, |(-1 : ℝ) ^ (n + 1) * (1 / 3) - (-1 : ℝ) ^ n * (1 / 3)| = 2 / 3 := by
      intro n
      rw [pow_succ']
      have h1 : |(-1 : ℝ) ^ n| = 1 := by simp
      calc |(-1) * (-1 : ℝ) ^ n * (1 / 3) - (-1 : ℝ) ^ n * (1 / 3)|
          = |(-1 : ℝ) ^ n * (-2 / 3)| := by ring_nf
        _ = |(-1 : ℝ) ^ n| * |-2 / 3| := abs_mul _ _
        _ = 2 / 3 := by rw [h1, one_mul]; norm_num
    have habs : Tendsto (fun n ↦ |(-1 : ℝ) ^ (n + 1) * (1 / 3) - (-1 : ℝ) ^ n * (1 / 3)|)
        atTop (nhds 0) := by
      simpa using hdiff.abs
    have h0 : (0 : ℝ) = 2 / 3 :=
      tendsto_nhds_unique habs ((tendsto_congr hdist).mpr tendsto_const_nhds)
    norm_num at h0

/-- Counterexample showing why $\theta \in (0, 1/(b + 1))$ cannot be widened to arbitrary
$\theta \in (0, 1)$ even on a compact convex set with a continuous compact-valued mapping:
on $C = [-1, 1] \subseteq \mathbb{R}$, $T(x) = \{\max(-1, \min(1, -3x))\}$ is $1$-enriched
nonexpansive with $F(T) = \{0\}$ and $T(0) = \{0\}$, yet at $\theta = 3/4 \in (1/(b + 1), 1)$
and $x_0 = 3/5$, the Krasnoselskii sequence oscillates as $(-1)^n \cdot (3/5)$ with
$d(x_n, T(x_n)) = 8/5 \not\to 0$ and no weak or strong limit. -/
theorem exists_counterexample_convbenm_theta_gt_inv :
    ∃ (C : Set ℝ) (b : ℝ) (T : ℝ → Set ℝ) (x₀ θ : ℝ) (x y : ℕ → ℝ),
      C.Nonempty ∧ IsCompact C ∧ Convex ℝ C ∧
      IsCompactValuedOn C T ∧ IsEnrichedMultivaluedNonexpansiveWithOn b C T ∧
      (multivaluedFixedPtsOn C T).Nonempty ∧ (∀ p ∈ multivaluedFixedPtsOn C T, T p = {p}) ∧
      (∀ p ∈ C, Tendsto (fun u ↦ Metric.hausdorffDist (T u) (T p)) (nhdsWithin p C) (nhds 0)) ∧
      x₀ ∈ C ∧ 1 / (b + 1) < θ ∧ θ < 1 ∧
      IsEnrichedMultivaluedKrasnoselskiiSeq C T x₀ θ x y ∧
      ¬ Tendsto (fun n ↦ Metric.infDist (x n) (T (x n))) atTop (nhds 0) ∧
      ¬ ∃ q : ℝ, Tendsto (fun n ↦ toWeakSpace ℝ ℝ (x n)) atTop (nhds (toWeakSpace ℝ ℝ q)) := by
  obtain ⟨hCne, hKc, hCc, hcmp, _, henr, hFne, hEnd, hCont⟩ := clampedNegThree_props
  refine ⟨Set.Icc (-1) 1, 1, fun u ↦ {clampedNegThree u}, 3 / 5, 3 / 4,
    fun n ↦ (-1 : ℝ) ^ n * (3 / 5), fun n ↦ -((-1 : ℝ) ^ n),
    hCne, hKc, hCc, hcmp, henr, hFne, hEnd, hCont,
    by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · refine ⟨by norm_num, fun n ↦ ⟨?_, ?_, ?_⟩⟩
    · have h1 : |(-1 : ℝ) ^ n| = 1 := by simp
      rw [mem_Icc, ← abs_le, abs_mul, h1, one_mul]
      norm_num
    · simp only [mem_singleton_iff]
      rcases neg_one_pow_eq_or ℝ n with hpow | hpow <;>
        norm_num [hpow, clampedNegThree]
    · dsimp only
      rw [pow_succ']
      simp only [smul_eq_mul]
      ring
  · intro hlim
    have hconst : (fun n : ℕ ↦
        Metric.infDist ((-1 : ℝ) ^ n * (3 / 5))
          {clampedNegThree ((-1 : ℝ) ^ n * (3 / 5))}) =
        fun _ ↦ (8 / 5 : ℝ) := by
      ext n
      rcases neg_one_pow_eq_or ℝ n with hpow | hpow <;>
        norm_num [hpow, clampedNegThree, Metric.infDist_singleton, Real.dist_eq]
    rw [hconst] at hlim
    have h0 : (0 : ℝ) = 8 / 5 := tendsto_nhds_unique hlim tendsto_const_nhds
    norm_num at h0
  · rintro ⟨q, hq⟩
    have hev := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hq)
      (ContinuousLinearMap.id ℝ ℝ)
    have hdiff : Tendsto (fun n ↦ (-1 : ℝ) ^ (n + 1) * (3 / 5) - (-1 : ℝ) ^ n * (3 / 5))
        atTop (nhds (q - q)) := (hev.comp (tendsto_add_atTop_nat 1)).sub hev
    rw [sub_self] at hdiff
    have hdist : ∀ n : ℕ, |(-1 : ℝ) ^ (n + 1) * (3 / 5) - (-1 : ℝ) ^ n * (3 / 5)| = 6 / 5 := by
      intro n
      rw [pow_succ']
      have h1 : |(-1 : ℝ) ^ n| = 1 := by simp
      calc |(-1) * (-1 : ℝ) ^ n * (3 / 5) - (-1 : ℝ) ^ n * (3 / 5)|
          = |(-1 : ℝ) ^ n * (-6 / 5)| := by ring_nf
        _ = |(-1 : ℝ) ^ n| * |-6 / 5| := abs_mul _ _
        _ = 6 / 5 := by rw [h1, one_mul]; norm_num
    have habs : Tendsto (fun n ↦ |(-1 : ℝ) ^ (n + 1) * (3 / 5) - (-1 : ℝ) ^ n * (3 / 5)|)
        atTop (nhds 0) := by
      simpa using hdiff.abs
    have h0 : (0 : ℝ) = 6 / 5 :=
      tendsto_nhds_unique habs ((tendsto_congr hdist).mpr tendsto_const_nhds)
    norm_num at h0

end Theorem2

/-! ### Strong Convergence Under Hemicompactness (`strongconvbemnm`, `strongconvbemnm01`) -/

section Theorem3AndCorollary1

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

omit [InnerProductSpace ℝ H] in
private lemma exists_fixedPt_tendsto_of_hemicompact_core {C : Set H}
    {T : H → Set H} (hTcb : IsClosedBoundedValuedOn C T)
    (hHemi : IsMultivaluedHemicompactOn C T)
    (hCont : ∀ p ∈ C, Tendsto (fun u ↦ Metric.hausdorffDist (T u) (T p)) (nhdsWithin p C) (nhds 0))
    {x : ℕ → H} (hxC : ∀ n, x n ∈ C)
    (hinf : Tendsto (fun n ↦ Metric.infDist (x n) (T (x n))) atTop (nhds 0))
    (hdist : ∀ p ∈ multivaluedFixedPtsOn C T,
      ∃ l ≥ 0, Tendsto (fun n ↦ ‖x n - p‖) atTop (nhds l)) :
    ∃ q ∈ multivaluedFixedPtsOn C T, Tendsto x atTop (nhds q) := by
  obtain ⟨q, hqC, φ, hφ, hq_tend⟩ := hHemi x hxC hinf
  have hφ_within : Tendsto (x ∘ φ) atTop (nhdsWithin q C) :=
    tendsto_nhdsWithin_iff.mpr ⟨hq_tend, Eventually.of_forall fun k ↦ hxC (φ k)⟩
  have hH_tend : Tendsto (fun k ↦ Metric.hausdorffDist (T (x (φ k))) (T q)) atTop (nhds 0) :=
    (hCont q hqC).comp hφ_within
  have hinf_sub : Tendsto (fun k ↦ Metric.infDist (x (φ k)) (T (x (φ k)))) atTop (nhds 0) :=
    hinf.comp hφ.tendsto_atTop
  have hdist_q : Tendsto (fun k ↦ dist (x (φ k)) q) atTop (nhds 0) :=
    tendsto_iff_dist_tendsto_zero.mp hq_tend
  have hbound : ∀ k : ℕ, Metric.infDist q (T q) ≤
      dist q (x (φ k)) + Metric.infDist (x (φ k)) (T (x (φ k))) +
        Metric.hausdorffDist (T (x (φ k))) (T q) := fun k ↦ by
    have h1 : Metric.infDist q (T q) ≤ Metric.infDist (x (φ k)) (T q) + dist q (x (φ k)) :=
      Metric.infDist_le_infDist_add_dist
    have h2 : Metric.infDist (x (φ k)) (T q) ≤
        Metric.infDist (x (φ k)) (T (x (φ k))) + Metric.hausdorffDist (T (x (φ k))) (T q) := by
      have hcb_k := hTcb.isClosedBounded (hxC (φ k))
      have hcb_q := hTcb.isClosedBounded hqC
      have he_le := Metric.infEDist_le_infEDist_add_hausdorffEDist
        (x := x (φ k)) (s := T (x (φ k))) (t := T q)
      have h_ne1 : Metric.infEDist (x (φ k)) (T (x (φ k))) ≠ ⊤ :=
        Metric.infEDist_ne_top hcb_k.nonempty
      have h_ne2 : Metric.hausdorffEDist (T (x (φ k))) (T q) ≠ ⊤ :=
        hcb_k.hausdorffEDist_ne_top hcb_q
      rw [← ENNReal.toReal_le_toReal (Metric.infEDist_ne_top hcb_q.nonempty)
        (ENNReal.add_ne_top.mpr ⟨h_ne1, h_ne2⟩), ENNReal.toReal_add h_ne1 h_ne2] at he_le
      simpa only [Metric.infDist, Metric.hausdorffDist] using he_le
    linarith
  have hrhs : Tendsto (fun k ↦ dist q (x (φ k)) +
      Metric.infDist (x (φ k)) (T (x (φ k))) + Metric.hausdorffDist (T (x (φ k))) (T q))
      atTop (nhds (0 + 0 + 0)) := by
    have hdist_q' : Tendsto (fun k ↦ dist q (x (φ k))) atTop (nhds 0) := by
      simpa only [dist_comm] using hdist_q
    exact (hdist_q'.add hinf_sub).add hH_tend
  have hinf_q0 : Metric.infDist q (T q) = 0 := by
    refine le_antisymm ?_ Metric.infDist_nonneg
    have hle : Metric.infDist q (T q) ≤ 0 + 0 + 0 :=
      ge_of_tendsto hrhs (Eventually.of_forall hbound)
    linarith
  have hqF : q ∈ multivaluedFixedPtsOn C T :=
    ⟨hqC, (hTcb.isClosedBounded hqC).mem_iff_infDist_zero.mpr hinf_q0⟩
  obtain ⟨l, _, hl⟩ := hdist q hqF
  have hl_sub : Tendsto (fun k ↦ ‖x (φ k) - q‖) atTop (nhds 0) := by
    simpa only [dist_eq_norm] using hdist_q
  have hl0 : l = 0 := tendsto_nhds_unique (hl.comp hφ.tendsto_atTop) hl_sub
  rw [hl0] at hl
  exact ⟨q, hqF, tendsto_iff_dist_tendsto_zero.mpr (by simpa only [dist_eq_norm] using hl)⟩

/-- Let `C` be a convex subset of a real inner product space `H` and `T : C → CB(C)` a
hemicompact, Hausdorff-continuous $b$-enriched multivalued nonexpansive mapping with `F(T)`
nonempty and `T p = {p}` for all `p ∈ F(T)`. For any `x₀ ∈ C`, `θ ∈ (0, 1 / (b + 1))`, and
Krasnoselskii iteration `(x, y)` (`x_{n+1} = (1 - θ) x_n + θ y_n`, `y_n ∈ T(x_n)`), `(x_n)`
converges strongly to a fixed point of `T`. -/
theorem exists_fixedPt_tendsto_of_hemicompact {C : Set H}
    (hCconv : Convex ℝ C) {b : ℝ} {T : H → Set H}
    (hTcb : IsClosedBoundedValuedOn C T) (hT : IsEnrichedMultivaluedNonexpansiveWithOn b C T)
    (hFne : (multivaluedFixedPtsOn C T).Nonempty)
    (hEnd : ∀ p ∈ multivaluedFixedPtsOn C T, T p = {p})
    (hHemi : IsMultivaluedHemicompactOn C T)
    (hCont : ∀ p ∈ C, Tendsto (fun u ↦ Metric.hausdorffDist (T u) (T p)) (nhdsWithin p C) (nhds 0))
    {x₀ : H} {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1 / (b + 1))
    {x y : ℕ → H} (hseq : IsEnrichedMultivaluedKrasnoselskiiSeq C T x₀ θ x y) :
    ∃ q ∈ multivaluedFixedPtsOn C T, Tendsto x atTop (nhds q) := by
  obtain ⟨_, hdist, hinf⟩ := tendsto_infDist_zero_of_enrichedMultivaluedKrasnoselskii hCconv
    hTcb hT hFne hEnd hθ₀ hθ₁ hseq
  exact exists_fixedPt_tendsto_of_hemicompact_core hTcb hHemi hCont
    (fun n ↦ (hseq.2 n).1) hinf hdist

/-- Witness showing that strong convergence under hemicompactness requires `F(T)` to be nonempty
when `C` is unbounded: on `C = [0, ∞) ⊆ ℝ`, `T(x) = {x + 1}` is $0$-enriched multivalued
nonexpansive, hemicompact, and Hausdorff continuous with `T p = {p}` vacuously for `p ∈ F(T)`,
yet `F(T) = ∅` and no Krasnoselskii sequence converges. -/
theorem exists_counterexample_strongconvbemnm_nonempty :
    ∃ (C : Set ℝ) (T : ℝ → Set ℝ) (x₀ θ : ℝ) (x y : ℕ → ℝ),
      C.Nonempty ∧ IsClosed C ∧ Convex ℝ C ∧
      IsClosedBoundedValuedOn C T ∧ IsEnrichedMultivaluedNonexpansiveWithOn 0 C T ∧
      IsMultivaluedHemicompactOn C T ∧
      (∀ p ∈ C, Tendsto (fun u ↦ Metric.hausdorffDist (T u) (T p)) (nhdsWithin p C) (nhds 0)) ∧
      (∀ p ∈ multivaluedFixedPtsOn C T, T p = {p}) ∧
      x₀ ∈ C ∧ 0 < θ ∧ θ < 1 ∧
      IsEnrichedMultivaluedKrasnoselskiiSeq C T x₀ θ x y ∧
      ¬ ∃ q ∈ multivaluedFixedPtsOn C T, Tendsto x atTop (nhds q) := by
  let C : Set ℝ := Set.Ici (0 : ℝ)
  let T : ℝ → Set ℝ := fun u ↦ {u + 1}
  refine ⟨C, T, 0, 1 / 2, fun n ↦ (n : ℝ) / 2, fun n ↦ (n : ℝ) / 2 + 1,
    ⟨0, by simp [C]⟩, isClosed_Ici, convex_Ici 0, ?_, ?_, ?_, ?_, ?_,
    by simp [C], by norm_num, by norm_num, ?_, ?_⟩
  · intro u hu
    refine ⟨fun z hz ↦ ?_, Metric.isClosedBounded_singleton (u + 1)⟩
    simp only [T, mem_singleton_iff] at hz
    subst hz
    simp only [C, mem_Ici] at hu ⊢
    linarith
  · refine ⟨le_rfl, fun u _ v _ ↦ ?_⟩
    simp only [zero_smul, zero_add, one_mul, T, Set.image_singleton,
      Metric.hausdorffDist_singleton, dist_eq_norm]
    ring_nf; exact le_rfl
  · intro s _ hinf
    exfalso
    have hconst : (fun n ↦ Metric.infDist (s n) (T (s n))) = fun _ ↦ (1 : ℝ) := by
      ext n
      simp only [T, Metric.infDist_singleton, dist_eq_norm]
      norm_num
    rw [hconst] at hinf
    have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hinf
    norm_num at h10
  · intro p _
    have hH : (fun u ↦ Metric.hausdorffDist (T u) (T p)) = fun u ↦ dist u p := by
      ext u
      simp only [T, Metric.hausdorffDist_singleton, dist_eq_norm]
      ring_nf
    rw [hH]
    exact ((continuous_id.dist continuous_const).tendsto' p 0 (dist_self p)).mono_left
      nhdsWithin_le_nhds
  · intro p hp
    exfalso
    rcases hp with ⟨_, hpT⟩
    simp only [T, mem_singleton_iff] at hpT
    linarith
  · refine ⟨by norm_num, fun n ↦ ⟨Set.mem_Ici.mpr (by positivity), ?_, ?_⟩⟩
    · simp [T]
    · push_cast; ring
  · rintro ⟨q, ⟨_, hqT⟩, _⟩
    simp only [T, mem_singleton_iff] at hqT
    linarith

/-- Let `K` be a nonempty compact convex subset of a real Hilbert space `H` and `T : K → CB(K)` a
Hausdorff-continuous $b$-enriched multivalued nonexpansive mapping satisfying `T p = {p}` for all
`p ∈ F(T)`. Then for any `θ ∈ (0, 1 / (b + 1))` and Krasnoselskii sequence `(x, y)` in `K`,
`(x_n)` converges strongly to a fixed point of `T`. -/
theorem exists_fixedPt_tendsto_of_isCompact [CompleteSpace H] {K : Set H}
    (hKne : K.Nonempty) (hKcpt : IsCompact K) (hKconv : Convex ℝ K) {b : ℝ} {T : H → Set H}
    (hTcb : IsClosedBoundedValuedOn K T) (hT : IsEnrichedMultivaluedNonexpansiveWithOn b K T)
    (hEnd : ∀ p ∈ multivaluedFixedPtsOn K T, T p = {p})
    (hCont : ∀ p ∈ K, Tendsto (fun u ↦ Metric.hausdorffDist (T u) (T p)) (nhdsWithin p K) (nhds 0))
    {x₀ : H} {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1 / (b + 1))
    {x y : ℕ → H} (hseq : IsEnrichedMultivaluedKrasnoselskiiSeq K T x₀ θ x y) :
    ∃ q ∈ multivaluedFixedPtsOn K T, Tendsto x atTop (nhds q) := by
  have hKcl : IsClosed K := hKcpt.isClosed
  have hKbdd : IsBounded K := hKcpt.isBounded
  have hTcmp : IsCompactValuedOn K T := isCompactValuedOn_of_isCompact hKcpt hTcb
  have hFne : (multivaluedFixedPtsOn K T).Nonempty :=
    exists_fixedPt_of_isEnrichedMultivaluedNonexpansiveOn hKne hKcl hKconv hKbdd hTcmp hT
  exact exists_fixedPt_tendsto_of_hemicompact hKconv hTcb hT hFne hEnd
    (isMultivaluedHemicompactOn_of_isCompact hKcpt T) hCont hθ₀ hθ₁ hseq

end Theorem3AndCorollary1

/-! ### Weak Convergence on Weakly Compact Convex Sets (`weaklyconvbenm`) -/

section Theorem4

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Let `C` be a weakly compact convex subset of a real Hilbert space `H` and `T : C → K(C)` a
$b$-enriched multivalued nonexpansive mapping with `F(T)` nonempty and `T p = {p}` for every
`p ∈ F(T)`. For any `θ ∈ (0, 1 / (b + 1))` and any Krasnoselskii sequence `(x, y)` in `C`,
`(x_n)` converges weakly to a fixed point of `T`. -/
theorem exists_fixedPt_tendsto_weak_of_weakCompact [CompleteSpace H] {C : Set H}
    (hCwc : IsCompact (toWeakSpace ℝ H '' C)) (hCconv : Convex ℝ C) {b : ℝ} {T : H → Set H}
    (hTcmp : IsCompactValuedOn C T) (hT : IsEnrichedMultivaluedNonexpansiveWithOn b C T)
    (hFne : (multivaluedFixedPtsOn C T).Nonempty)
    (hEnd : ∀ p ∈ multivaluedFixedPtsOn C T, T p = {p})
    {x₀ : H} {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1 / (b + 1))
    {x y : ℕ → H} (hseq : IsEnrichedMultivaluedKrasnoselskiiSeq C T x₀ θ x y) :
    ∃ q ∈ multivaluedFixedPtsOn C T,
      Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (nhds (toWeakSpace ℝ H q)) := by
  have hb₀ : 0 ≤ b := hT.nonneg
  have hb1 : 0 < b + 1 := by linarith
  set μ : ℝ := 1 / (b + 1)
  have hμ₀ : 0 < μ := by positivity
  have hμ₁ : μ ≤ 1 := div_le_one_of_le₀ (by linarith) hb1.le
  set lam : ℝ := (b + 1) * θ
  have hlam₀ : 0 < lam := mul_pos hb1 hθ₀
  have hlam₁ : lam < 1 := by
    calc lam = (b + 1) * θ := rfl
      _ < (b + 1) * (1 / (b + 1)) := mul_lt_mul_of_pos_left hθ₁ hb1
      _ = 1 := mul_one_div_cancel hb1.ne'
  have hθ_eq : θ = lam * μ := by
    simp only [lam, μ]
    field_simp
  let S : H → Set H := averagedSetMap μ T
  have hScmp : IsCompactValuedOn C S :=
    isCompactValuedOn_averagedSetMap hCconv ⟨hμ₀.le, hμ₁⟩ hTcmp
  have hScb : IsClosedBoundedValuedOn C S := hScmp.isClosedBoundedValuedOn
  have hSne : IsMultivaluedNonexpansiveOn C S := hT.isMultivaluedNonexpansiveOn_averagedSetMap
  have hTcb : IsClosedBoundedValuedOn C T := hTcmp.isClosedBoundedValuedOn
  have hEndS : ∀ p ∈ multivaluedFixedPtsOn C S, S p = {p} := fun p hp ↦ by
    rw [multivaluedFixedPtsOn_averagedSetMap hμ₀.ne'] at hp
    have hTp : T p = {p} := hEnd p hp
    ext z
    simp only [S, averagedSetMap_apply, hTp, mem_image, mem_singleton_iff]
    exact ⟨fun ⟨_, hy, hyz⟩ ↦ by subst hy; rw [← hyz]; module,
      fun h ↦ ⟨p, rfl, by rw [h]; module⟩⟩
  let yμ : ℕ → H := fun n ↦ (1 - μ) • x n + μ • y n
  have hyμ_mem : ∀ n, yμ n ∈ S (x n) := fun n ↦ ⟨y n, (hseq.2 n).2.1, rfl⟩
  have hx_succ : ∀ n, x (n + 1) = (1 - lam) • x n + lam • yμ n := fun n ↦ by
    rw [(hseq.2 n).2.2, hθ_eq]
    dsimp [yμ]
    have hlamμ : (1 - lam) + lam * (1 - μ) = 1 - lam * μ := by ring
    calc (1 - lam * μ) • x n + (lam * μ) • y n
        = ((1 - lam) + lam * (1 - μ)) • x n + (lam * μ) • y n := by rw [hlamμ]
      _ = (1 - lam) • x n + lam • ((1 - μ) • x n + μ • y n) := by module
  have hy_bound : ∀ p ∈ multivaluedFixedPtsOn C S, ∀ n : ℕ, ‖yμ n - p‖ ≤ ‖x n - p‖ := by
    intro p hp n
    calc ‖yμ n - p‖
        = dist (yμ n) p := (dist_eq_norm _ _).symm
      _ = Metric.infDist (yμ n) (S p) := by rw [hEndS p hp, Metric.infDist_singleton]
      _ ≤ Metric.hausdorffDist (S (x n)) (S p) :=
          (hScb.isClosedBounded (hseq.2 n).1).infDist_le_hausdorffDist_of_mem
            (hScb.isClosedBounded hp.1) (hyμ_mem n)
      _ ≤ ‖x n - p‖ := hSne (hseq.2 n).1 hp.1
  have hfejer : Metric.IsFejerMonotone (multivaluedFixedPtsOn C S) x := by
    intro p hp n
    rw [dist_eq_norm, dist_eq_norm, hx_succ n]
    have hsub : (1 - lam) • x n + lam • yμ n - p =
        (1 - lam) • (x n - p) + lam • (yμ n - p) := by module
    rw [hsub]
    calc ‖(1 - lam) • (x n - p) + lam • (yμ n - p)‖
        ≤ ‖(1 - lam) • (x n - p)‖ + ‖lam • (yμ n - p)‖ := norm_add_le _ _
      _ = (1 - lam) * ‖x n - p‖ + lam * ‖yμ n - p‖ := by
          rw [norm_smul_of_nonneg (sub_nonneg.mpr hlam₁.le), norm_smul_of_nonneg hlam₀.le]
      _ ≤ (1 - lam) * ‖x n - p‖ + lam * ‖x n - p‖ := by
          gcongr; exact hy_bound p hp n
      _ = ‖x n - p‖ := by ring
  obtain ⟨_, _, hinf_T⟩ := tendsto_infDist_zero_of_enrichedMultivaluedKrasnoselskii hCconv
    hTcb hT hFne hEnd hθ₀ hθ₁ hseq
  have hinf_S : Tendsto (fun n ↦ Metric.infDist (x n) (S (x n))) atTop (nhds 0) := by
    have hinf_eq : ∀ n, Metric.infDist (x n) (S (x n)) = μ * Metric.infDist (x n) (T (x n)) :=
      fun n ↦ infDist_averagedSetMap hμ₀.le T (x n)
    simp_rw [hinf_eq]
    simpa using hinf_T.const_mul μ
  have hcluster : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ p₀ : H,
      Tendsto (fun k ↦ toWeakSpace ℝ H (x (φ k))) atTop (nhds (toWeakSpace ℝ H p₀)) →
      p₀ ∈ multivaluedFixedPtsOn C S := by
    intro φ hφ p₀ hp₀_wlim
    have hp₀C : p₀ ∈ C := by
      have hwcl : IsClosed (toWeakSpace ℝ H '' C) := hCwc.isClosed
      have hmem : toWeakSpace ℝ H p₀ ∈ toWeakSpace ℝ H '' C :=
        hwcl.mem_of_tendsto hp₀_wlim
          (Eventually.of_forall fun k ↦ mem_image_of_mem _ (hseq.2 (φ k)).1)
      rcases hmem with ⟨z, hzC, hzp⟩
      exact (toWeakSpace ℝ H).injective hzp ▸ hzC
    refine ⟨hp₀C, ?_⟩
    by_contra hp₀_not
    have hchoose : ∀ k : ℕ, ∃ yk ∈ S p₀,
        Metric.infDist (x (φ k)) (S p₀) = dist (x (φ k)) yk := fun k ↦
      (hScmp.isCompact hp₀C).exists_infDist_eq_dist (hScmp.nonempty hp₀C) (x (φ k))
    choose yk hykS hyk_dist using hchoose
    obtain ⟨yStar, hyStar_mem, ψ, hψ, hy_tend⟩ := (hScmp.isCompact hp₀C).tendsto_subseq hykS
    have hyStar_ne : yStar ≠ p₀ := fun h ↦ hp₀_not (h ▸ hyStar_mem)
    let τ : ℕ → ℕ := φ ∘ ψ
    have hτ : StrictMono τ := hφ.comp hψ
    have hτ_wlim : Tendsto (fun j ↦ toWeakSpace ℝ H (x (τ j))) atTop
        (nhds (toWeakSpace ℝ H p₀)) :=
      hp₀_wlim.comp hψ.tendsto_atTop
    have hopial := liminf_norm_sub_lt_of_tendsto_toWeakSpace hτ_wlim hyStar_ne
    have hle_ev : ∀ j : ℕ, ‖x (τ j) - yStar‖ ≤
        Metric.infDist (x (τ j)) (S (x (τ j))) + ‖x (τ j) - p₀‖ +
          ‖yk (ψ j) - yStar‖ := fun j ↦ by
      have htri : ‖x (τ j) - yStar‖ ≤ ‖x (τ j) - yk (ψ j)‖ + ‖yk (ψ j) - yStar‖ := by
        calc ‖x (τ j) - yStar‖
            = ‖(x (τ j) - yk (ψ j)) + (yk (ψ j) - yStar)‖ := by congr 1; abel
          _ ≤ ‖x (τ j) - yk (ψ j)‖ + ‖yk (ψ j) - yStar‖ := norm_add_le _ _
      have hmid : ‖x (τ j) - yk (ψ j)‖ ≤
          Metric.infDist (x (τ j)) (S (x (τ j))) + ‖x (τ j) - p₀‖ := by
        calc ‖x (τ j) - yk (ψ j)‖
            = dist (x (τ j)) (yk (ψ j)) := (dist_eq_norm _ _).symm
          _ = Metric.infDist (x (τ j)) (S p₀) := (hyk_dist (ψ j)).symm
          _ ≤ Metric.infDist (x (τ j)) (S (x (τ j))) +
              Metric.hausdorffDist (S (x (τ j))) (S p₀) := by
              have hcb_j := hScb.isClosedBounded (hseq.2 (τ j)).1
              have hcb_p := hScb.isClosedBounded hp₀C
              have he_le := Metric.infEDist_le_infEDist_add_hausdorffEDist
                (x := x (τ j)) (s := S (x (τ j))) (t := S p₀)
              have h_ne1 : Metric.infEDist (x (τ j)) (S (x (τ j))) ≠ ⊤ :=
                Metric.infEDist_ne_top hcb_j.nonempty
              have h_ne2 : Metric.hausdorffEDist (S (x (τ j))) (S p₀) ≠ ⊤ :=
                hcb_j.hausdorffEDist_ne_top hcb_p
              rw [← ENNReal.toReal_le_toReal (Metric.infEDist_ne_top hcb_p.nonempty)
                (ENNReal.add_ne_top.mpr ⟨h_ne1, h_ne2⟩), ENNReal.toReal_add h_ne1 h_ne2] at he_le
              simpa only [Metric.infDist, Metric.hausdorffDist] using he_le
          _ ≤ Metric.infDist (x (τ j)) (S (x (τ j))) + ‖x (τ j) - p₀‖ :=
              add_le_add le_rfl (hSne (hseq.2 (τ j)).1 hp₀C)
      linarith
    have hbdd_range : IsBounded (range (fun j ↦ x (τ j))) :=
      hτ_wlim.isBounded_range_of_toWeakSpace
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hbdd_range
    have herr_tend : Tendsto (fun j ↦
        Metric.infDist (x (τ j)) (S (x (τ j))) + ‖yk (ψ j) - yStar‖) atTop (nhds 0) := by
      have h1 : Tendsto (fun j ↦ Metric.infDist (x (τ j)) (S (x (τ j)))) atTop (nhds 0) :=
        hinf_S.comp hτ.tendsto_atTop
      have h2 : Tendsto (fun j ↦ ‖yk (ψ j) - yStar‖) atTop (nhds 0) := by
        simpa only [Function.comp_def, dist_eq_norm] using
          tendsto_iff_dist_tendsto_zero.mp hy_tend
      simpa using h1.add h2
    have hliminf_le : Filter.liminf (fun j ↦ ‖x (τ j) - yStar‖) atTop ≤
        Filter.liminf (fun j ↦ ‖x (τ j) - p₀‖) atTop := by
      have hbdd_yStar : IsBoundedUnder (· ≥ ·) atTop (fun j ↦ ‖x (τ j) - yStar‖) :=
        isBoundedUnder_of ⟨0, fun j ↦ norm_nonneg _⟩
      have hcobdd_p0 : IsCoboundedUnder (· ≥ ·) atTop (fun j ↦ ‖x (τ j) - p₀‖) :=
        isCoboundedUnder_ge_of_le atTop (fun j ↦
          (norm_sub_le (x (τ j)) p₀).trans (add_le_add (hM _ (mem_range_self j)) le_rfl))
      have hbdd_p0 : IsBoundedUnder (· ≥ ·) atTop (fun j ↦ ‖x (τ j) - p₀‖) :=
        isBoundedUnder_of ⟨0, fun j ↦ norm_nonneg _⟩
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hev_eps : ∀ᶠ j in atTop,
          Metric.infDist (x (τ j)) (S (x (τ j))) + ‖yk (ψ j) - yStar‖ < ε :=
        (tendsto_order.mp herr_tend).2 ε hε
      have hcobdd_add : IsCoboundedUnder (· ≥ ·) atTop (fun j ↦ ‖x (τ j) - p₀‖ + ε) :=
        isCoboundedUnder_ge_of_le atTop (fun j ↦
          add_le_add_left
            ((norm_sub_le (x (τ j)) p₀).trans (add_le_add (hM _ (mem_range_self j)) le_rfl)) ε)
      have h1 : Filter.liminf (fun j ↦ ‖x (τ j) - yStar‖) atTop ≤
          Filter.liminf (fun j ↦ ‖x (τ j) - p₀‖ + ε) atTop :=
        Filter.liminf_le_liminf
          (hev_eps.mono fun j hj ↦ (hle_ev j).trans (by linarith)) hbdd_yStar hcobdd_add
      have h2 : Filter.liminf (fun j ↦ ‖x (τ j) - p₀‖ + ε) atTop =
          Filter.liminf (fun j ↦ ‖x (τ j) - p₀‖) atTop + ε :=
        liminf_add_const atTop (fun j ↦ ‖x (τ j) - p₀‖) ε hcobdd_p0 hbdd_p0
      linarith
    linarith
  have hFSne : (multivaluedFixedPtsOn C S).Nonempty := by
    rwa [multivaluedFixedPtsOn_averagedSetMap hμ₀.ne']
  obtain ⟨q, ⟨hqS, hq_wlim⟩, _⟩ :=
    hfejer.existsUnique_mem_and_tendsto_toWeakSpace hFSne hcluster
  rw [multivaluedFixedPtsOn_averagedSetMap hμ₀.ne'] at hqS
  exact ⟨q, hqS, hq_wlim⟩

end Theorem4

/-! ### Example 1 (`tx = [1/x, 1/x^2]` on `[1/2, 1]`) -/

section Example1

private lemma hausdorffDist_Icc_of_le {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) :
    Metric.hausdorffDist (Set.Icc a₁ b₁) (Set.Icc a₂ b₂) = max |a₁ - a₂| |b₁ - b₂| := by
  refine le_antisymm ?_ ?_
  · refine Metric.hausdorffDist_le_of_mem_dist (le_max_of_le_left (abs_nonneg _)) ?_ ?_
    · intro u hu
      rcases le_total u a₂ with hua | hua
      · exact ⟨a₂, left_mem_Icc.mpr h₂, by
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hua), neg_sub]
          exact le_max_of_le_left (by linarith [hu.1, le_abs_self (a₂ - a₁), abs_sub_comm a₁ a₂])⟩
      · rcases le_total u b₂ with hub | hub
        · exact ⟨u, ⟨hua, hub⟩, by rw [dist_self]; positivity⟩
        · exact ⟨b₂, right_mem_Icc.mpr h₂, by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hub)]
            exact le_max_of_le_right (by linarith [hu.2, le_abs_self (b₁ - b₂)])⟩
    · intro v hv
      rcases le_total v a₁ with hva | hva
      · exact ⟨a₁, left_mem_Icc.mpr h₁, by
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hva), neg_sub]
          exact le_max_of_le_left (by linarith [hv.1, le_abs_self (a₁ - a₂)])⟩
      · rcases le_total v b₁ with hvb | hvb
        · exact ⟨v, ⟨hva, hvb⟩, by rw [dist_self]; positivity⟩
        · exact ⟨b₁, right_mem_Icc.mpr h₁, by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hvb)]
            exact le_max_of_le_right
              (by linarith [hv.2, le_abs_self (b₂ - b₁), abs_sub_comm b₁ b₂])⟩
  · have hcb₁ : Metric.IsClosedBounded (Set.Icc a₁ b₁) :=
      isCompact_Icc.isClosedBounded ⟨a₁, left_mem_Icc.mpr h₁⟩
    have hcb₂ : Metric.IsClosedBounded (Set.Icc a₂ b₂) :=
      isCompact_Icc.isClosedBounded ⟨a₂, left_mem_Icc.mpr h₂⟩
    have ha₁ : a₁ - a₂ ≤ Metric.hausdorffDist (Set.Icc a₁ b₁) (Set.Icc a₂ b₂) := by
      by_cases hle : a₁ ≤ a₂
      · calc a₁ - a₂ ≤ 0 := sub_nonpos.mpr hle
          _ ≤ Metric.hausdorffDist (Set.Icc a₁ b₁) (Set.Icc a₂ b₂) := Metric.hausdorffDist_nonneg
      · have hinf : a₁ - a₂ ≤ Metric.infDist a₂ (Set.Icc a₁ b₁) := by
          refine (Metric.le_infDist ⟨a₁, left_mem_Icc.mpr h₁⟩).mpr fun u hu ↦ ?_
          rw [Real.dist_eq]
          exact (le_abs_self (u - a₂)).trans' (by linarith [hu.1]) |>.trans_eq (abs_sub_comm u a₂)
        exact hinf.trans
          ((hcb₂.infDist_le_hausdorffDist_of_mem hcb₁ (left_mem_Icc.mpr h₂)).trans_eq
            Metric.hausdorffDist_comm)
    have ha₂ : a₂ - a₁ ≤ Metric.hausdorffDist (Set.Icc a₁ b₁) (Set.Icc a₂ b₂) := by
      by_cases hle : a₂ ≤ a₁
      · calc a₂ - a₁ ≤ 0 := sub_nonpos.mpr hle
          _ ≤ Metric.hausdorffDist (Set.Icc a₁ b₁) (Set.Icc a₂ b₂) := Metric.hausdorffDist_nonneg
      · have hinf : a₂ - a₁ ≤ Metric.infDist a₁ (Set.Icc a₂ b₂) := by
          refine (Metric.le_infDist ⟨a₂, left_mem_Icc.mpr h₂⟩).mpr fun v hv ↦ ?_
          rw [Real.dist_eq]
          exact (le_abs_self (v - a₁)).trans' (by linarith [hv.1]) |>.trans_eq (abs_sub_comm v a₁)
        exact hinf.trans (hcb₁.infDist_le_hausdorffDist_of_mem hcb₂ (left_mem_Icc.mpr h₁))
    have hb₁ : b₁ - b₂ ≤ Metric.hausdorffDist (Set.Icc a₁ b₁) (Set.Icc a₂ b₂) := by
      by_cases hle : b₁ ≤ b₂
      · calc b₁ - b₂ ≤ 0 := sub_nonpos.mpr hle
          _ ≤ Metric.hausdorffDist (Set.Icc a₁ b₁) (Set.Icc a₂ b₂) := Metric.hausdorffDist_nonneg
      · have hinf : b₁ - b₂ ≤ Metric.infDist b₁ (Set.Icc a₂ b₂) := by
          refine (Metric.le_infDist ⟨a₂, left_mem_Icc.mpr h₂⟩).mpr fun v hv ↦ ?_
          rw [Real.dist_eq]
          exact (le_abs_self (b₁ - v)).trans' (by linarith [hv.2])
        exact hinf.trans (hcb₁.infDist_le_hausdorffDist_of_mem hcb₂ (right_mem_Icc.mpr h₁))
    have hb₂ : b₂ - b₁ ≤ Metric.hausdorffDist (Set.Icc a₁ b₁) (Set.Icc a₂ b₂) := by
      by_cases hle : b₂ ≤ b₁
      · calc b₂ - b₁ ≤ 0 := sub_nonpos.mpr hle
          _ ≤ Metric.hausdorffDist (Set.Icc a₁ b₁) (Set.Icc a₂ b₂) := Metric.hausdorffDist_nonneg
      · have hinf : b₂ - b₁ ≤ Metric.infDist b₂ (Set.Icc a₁ b₁) := by
          refine (Metric.le_infDist ⟨a₁, left_mem_Icc.mpr h₁⟩).mpr fun u hu ↦ ?_
          rw [Real.dist_eq]
          exact (le_abs_self (b₂ - u)).trans' (by linarith [hu.2])
        exact hinf.trans
          ((hcb₂.infDist_le_hausdorffDist_of_mem hcb₁ (right_mem_Icc.mpr h₂)).trans_eq
            Metric.hausdorffDist_comm)
    exact max_le (abs_le.mpr ⟨by linarith, ha₁⟩) (abs_le.mpr ⟨by linarith, hb₁⟩)

/-- Analysis of $T(x) = [1/x, 1/x^2]$ on $C = [1/2, 1] \subseteq \mathbb{R}$:
1. $T$ does not map into $K(C)$ (since $T(1/2) = [2, 4] \nsubseteq [1/2, 1]$), though it takes
   nonempty compact values contained in $[1, 4]$ and satisfies $1 \in F(T)$;
2. $T$ is neither Hausdorff nonexpansive nor quasi-nonexpansive on $C$
   ($H(T(1/2), T(1)) = 3 > 1/2$);
3. $T$ is $b$-enriched multivalued nonexpansive on $C$ for $b = 15/2$, whereas $b = 5/2$ fails the
   $b$-enriched inequality at $x = 1/2, y = 3/5$. -/
theorem example_enriched_not_nonexpansive :
    let C : Set ℝ := Set.Icc (1 / 2) 1
    let T : ℝ → Set ℝ := fun x ↦ Set.Icc (1 / x) (1 / x ^ 2)
    ¬ IsCompactValuedOn C T ∧
      (∀ x ∈ C, T x ⊆ Set.Icc 1 4 ∧ (T x).Nonempty ∧ IsCompact (T x)) ∧
      (1 : ℝ) ∈ multivaluedFixedPtsOn C T ∧ ¬ IsMultivaluedNonexpansiveOn C T ∧
      (∃ x ∈ C, ∃ p ∈ multivaluedFixedPtsOn C T,
        ¬ Metric.hausdorffDist (T x) (T p) ≤ ‖x - p‖) ∧
      IsEnrichedMultivaluedNonexpansiveWithOn (15 / 2) C T ∧
      ¬ IsEnrichedMultivaluedNonexpansiveWithOn (5 / 2) C T := by
  intro C T
  have hle : ∀ x ∈ C, 1 / x ≤ 1 / x ^ 2 := fun x hx ↦ by
    have hx₀ : 0 < x := by linarith [hx.1]
    have hx_sq : x ^ 2 ≤ x := by nlinarith [hx.1, hx.2]
    exact one_div_le_one_div_of_le (sq_pos_of_pos hx₀) hx_sq
  have hnot_cmp : ¬ IsCompactValuedOn C T := by
    intro hC
    have h2 : (2 : ℝ) ∈ T (1 / 2) := by simp [T]; norm_num
    have hmem := (hC (1 / 2) (by norm_num [C])).1 h2
    norm_num [C] at hmem
  have hcmp_14 : ∀ x ∈ C, T x ⊆ Set.Icc 1 4 ∧ (T x).Nonempty ∧ IsCompact (T x) := fun x hx ↦ by
    have hx₀ : 0 < x := by linarith [hx.1]
    refine ⟨fun z hz ↦ ⟨?_, ?_⟩, ⟨1 / x, left_mem_Icc.mpr (hle x hx)⟩, isCompact_Icc⟩
    · have hz1 : 1 ≤ 1 / x := (one_le_div hx₀).mpr hx.2
      linarith [hz.1]
    · have hx2 : (1 / 4 : ℝ) ≤ x ^ 2 := by nlinarith [hx.1]
      have hz2 : 1 / x ^ 2 ≤ 4 := by
        rw [div_le_iff₀ (sq_pos_of_pos hx₀)]
        linarith
      linarith [hz.2, hx2, hz2]
  have h1F : (1 : ℝ) ∈ multivaluedFixedPtsOn C T := by
    refine ⟨by norm_num [C], ?_⟩
    simp [T]
  have hH_half_1 : Metric.hausdorffDist (T (1 / 2)) (T 1) = 3 := by
    have hT12 : T (1 / 2) = Set.Icc 2 4 := by dsimp [T]; norm_num
    have hT1 : T 1 = Set.Icc 1 1 := by dsimp [T]; norm_num
    rw [hT12, hT1, hausdorffDist_Icc_of_le (by norm_num) (by norm_num)]
    norm_num
  have hnot_qne : ∃ x ∈ C, ∃ p ∈ multivaluedFixedPtsOn C T,
      ¬ Metric.hausdorffDist (T x) (T p) ≤ ‖x - p‖ := by
    refine ⟨1 / 2, by norm_num [C], 1, h1F, ?_⟩
    rw [hH_half_1]
    norm_num
  have hnot_ne : ¬ IsMultivaluedNonexpansiveOn C T := by
    intro hne
    rcases hnot_qne with ⟨x, hx, p, hp, hbad⟩
    exact hbad (hne hx hp.1)
  have henr : IsEnrichedMultivaluedNonexpansiveWithOn (15 / 2) C T := by
    refine ⟨by norm_num, fun x hx y hy ↦ ?_⟩
    have htr : ∀ z : ℝ, (fun u ↦ (15 / 2 : ℝ) • z + u) '' T z =
        Set.Icc ((15 / 2 : ℝ) * z + 1 / z) ((15 / 2 : ℝ) * z + 1 / z ^ 2) := fun z ↦ by
      ext w
      simp only [T, mem_image, mem_Icc, smul_eq_mul]
      exact ⟨fun ⟨u, hu, huw⟩ ↦ ⟨by linarith, by linarith⟩,
        fun hw ↦ ⟨w - (15 / 2 : ℝ) * z, ⟨by linarith, by linarith⟩, by ring⟩⟩
    rw [htr x, htr y, hausdorffDist_Icc_of_le (by linarith [hle x hx]) (by linarith [hle y hy])]
    have hx₀ : 0 < x := by linarith [hx.1]
    have hy₀ : 0 < y := by linarith [hy.1]
    have hx_ge : 1 / 2 ≤ x := hx.1
    have hy_ge : 1 / 2 ≤ y := hy.1
    have hx_le : x ≤ 1 := hx.2
    have hy_le : y ≤ 1 := hy.2
    have hdiff1 : ((15 / 2 : ℝ) * x + 1 / x) - ((15 / 2 : ℝ) * y + 1 / y) =
        (x - y) * (15 / 2 - 1 / (x * y)) := by field_simp; ring
    have hdiff2 : ((15 / 2 : ℝ) * x + 1 / x ^ 2) - ((15 / 2 : ℝ) * y + 1 / y ^ 2) =
        (x - y) * (15 / 2 - (x + y) / (x ^ 2 * y ^ 2)) := by field_simp; ring
    have hxy_pos : 0 < x * y := mul_pos hx₀ hy₀
    have hbd1 : |15 / 2 - 1 / (x * y)| ≤ 15 / 2 + 1 := by
      have h1 : 1 / (x * y) ≤ 4 := by
        rw [div_le_iff₀ hxy_pos]; nlinarith
      have h2 : 0 ≤ 1 / (x * y) := by positivity
      rw [abs_le]
      constructor <;> linarith
    have hbd2 : |15 / 2 - (x + y) / (x ^ 2 * y ^ 2)| ≤ 15 / 2 + 1 := by
      have hxy_sq_pos : 0 < x ^ 2 * y ^ 2 := by positivity
      have h1 : (x + y) / (x ^ 2 * y ^ 2) ≤ 16 := by
        rw [div_le_iff₀ hxy_sq_pos]
        have hxy_min : 1 / 4 ≤ x * y := by nlinarith
        have hsum_le : x + y ≤ 4 * (x * y) := by nlinarith
        nlinarith [sq_nonneg (x * y - 1 / 4)]
      have h2 : 0 ≤ (x + y) / (x ^ 2 * y ^ 2) := by positivity
      rw [abs_le]
      constructor <;> linarith
    rw [Real.norm_eq_abs, hdiff1, hdiff2, abs_mul, abs_mul]
    refine max_le ?_ ?_
    · rw [mul_comm |x - y| _]
      exact mul_le_mul_of_nonneg_right hbd1 (abs_nonneg _)
    · rw [mul_comm |x - y| _]
      exact mul_le_mul_of_nonneg_right hbd2 (abs_nonneg _)
  have hnot_52 : ¬ IsEnrichedMultivaluedNonexpansiveWithOn (5 / 2) C T := by
    intro h52
    have hbad := h52.hausdorffDist_le (x := 1 / 2) (y := 3 / 5)
      (by norm_num [C]) (by norm_num [C])
    have htr : ∀ z : ℝ, (fun u ↦ (5 / 2 : ℝ) • z + u) '' T z =
        Set.Icc ((5 / 2 : ℝ) * z + 1 / z) ((5 / 2 : ℝ) * z + 1 / z ^ 2) := fun z ↦ by
      ext w
      simp only [T, mem_image, mem_Icc, smul_eq_mul]
      exact ⟨fun ⟨u, hu, huw⟩ ↦ ⟨by linarith, by linarith⟩,
        fun hw ↦ ⟨w - (5 / 2 : ℝ) * z, ⟨by linarith, by linarith⟩, by ring⟩⟩
    rw [htr (1 / 2), htr (3 / 5), hausdorffDist_Icc_of_le (by norm_num) (by norm_num)] at hbad
    norm_num at hbad
  exact ⟨hnot_cmp, hcmp_14, h1F, hnot_ne, hnot_qne, henr, hnot_52⟩

end Example1

/-! ### Joint Intended-Domain Non-Vacuity Witness -/

section Witness

private lemma min_one_abs_sub_le (a b : ℝ) : min 1 |a| - min 1 |b| ≤ |a - b| := by
  have hab := abs_sub_abs_le_abs_sub a b
  rcases le_total |a| 1 with ha | ha <;> rcases le_total |b| 1 with hb | hb
  · rw [min_eq_right ha, min_eq_right hb]; exact hab
  · rw [min_eq_right ha, min_eq_left hb]; linarith [abs_nonneg (a - b)]
  · rw [min_eq_left ha, min_eq_right hb]; linarith
  · rw [min_eq_left ha, min_eq_left hb]; simp [abs_nonneg]

/-- Joint intended-domain non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: on the compact
convex ball `C = Metric.closedBall 0 3`, the multivalued mapping
`T(x) = {(clampedNegThree (x 0), t) | t ∈ [0, min 1 |x 0|]}` maps `C → K(C)` with
non-singleton values away from `x 0 = 0`, is Hausdorff continuous, hemicompact, and
$2$-enriched multivalued nonexpansive, fails Hausdorff nonexpansiveness (`b = 0`), and satisfies
`F(T) = {0}` with `T(0) = {0}`. -/
theorem exists_witness_enriched_multivalued_hilbert :
    ∃ (C : Set (EuclideanSpace ℝ (Fin 2)))
      (T : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2))),
      C.Nonempty ∧ IsCompact C ∧ IsClosed C ∧ Convex ℝ C ∧ IsBounded C ∧
      IsCompactValuedOn C T ∧ IsClosedBoundedValuedOn C T ∧
      IsEnrichedMultivaluedNonexpansiveWithOn 2 C T ∧ ¬ IsMultivaluedNonexpansiveOn C T ∧
      IsMultivaluedHemicompactOn C T ∧
      (∀ p ∈ C, Tendsto (fun u ↦ Metric.hausdorffDist (T u) (T p)) (nhdsWithin p C) (nhds 0)) ∧
      (multivaluedFixedPtsOn C T).Nonempty ∧
      (∀ p ∈ multivaluedFixedPtsOn C T, T p = {p}) ∧
      (∃ x ∈ C, ∃ a ∈ T x, ∃ b ∈ T x, a ≠ b) := by
  let C : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 3
  let T : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) :=
    fun x ↦ {y | y 0 = clampedNegThree (x 0) ∧ y 1 ∈ Set.Icc (0 : ℝ) (min 1 |x 0|)}
  have hCball : C = {x : EuclideanSpace ℝ (Fin 2) | ∑ i : Fin 2, x i ^ 2 ≤ 3 ^ 2} :=
    EuclideanSpace.closedBall_zero_eq 3 (by norm_num)
  have hTcmp : IsCompactValuedOn C T := fun x _ ↦ by
    have hsub : T x ⊆ C := fun y hy ↦ by
      rw [hCball, mem_ofPred, Fin.sum_univ_two]
      have hy0_bd : |y 0| ≤ 1 := by
        rw [hy.1]
        have hm := clampedNegThree_mem_Icc (x 0)
        exact abs_le.mpr ⟨hm.1, hm.2⟩
      have hy1_bd : |y 1| ≤ 1 := by
        rw [abs_le]
        exact ⟨by linarith [hy.2.1], hy.2.2.trans (min_le_left _ _)⟩
      have hy0_sq : y 0 ^ 2 ≤ 1 := by nlinarith [sq_abs (y 0), abs_nonneg (y 0)]
      have hy1_sq : y 1 ^ 2 ≤ 1 := by nlinarith [sq_abs (y 1), abs_nonneg (y 1)]
      linarith
    have hne : (T x).Nonempty :=
      ⟨!₂[clampedNegThree (x 0), 0], rfl, le_rfl, le_min zero_le_one (abs_nonneg _)⟩
    have hcl : IsClosed (T x) := by
      have heq : T x = (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) ⁻¹' {clampedNegThree (x 0)} ∩
          (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) ⁻¹' Set.Icc (0 : ℝ) (min 1 |x 0|) := by
        ext y; simp [T]
      rw [heq]
      exact (isClosed_singleton.preimage (PiLp.continuous_apply 2 _ 0)).inter
        (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 1))
    exact ⟨hsub, hne, (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 3).of_isClosed_subset
      hcl hsub⟩
  have hside_gen : ∀ (c K M : ℝ), 0 ≤ K → 0 ≤ M →
      (∀ a b : ℝ, |(c * a + clampedNegThree a) - (c * b + clampedNegThree b)| ≤ K * |a - b|) →
      K ^ 2 + c ^ 2 + 1 ≤ M ^ 2 →
      ∀ x y : EuclideanSpace ℝ (Fin 2), ∀ u ∈ T x,
        ∃ v ∈ T y, dist (c • x + u) (c • y + v) ≤ M * dist x y := by
    intro c K M hK hM hcK hKsq x y u hu
    let v : EuclideanSpace ℝ (Fin 2) := !₂[clampedNegThree (y 0), min (u 1) (min 1 |y 0|)]
    have hv : v ∈ T y := ⟨rfl, le_min hu.2.1 (le_min zero_le_one (abs_nonneg _)), min_le_right _ _⟩
    refine ⟨v, hv, ?_⟩
    rw [← sq_le_sq₀ dist_nonneg (mul_nonneg hM dist_nonneg), mul_pow,
      EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    have hd0 : |((c • x + u) 0) - ((c • y + v) 0)| ≤ K * |x 0 - y 0| := by
      have h0 : ((c • x + u) 0) - ((c • y + v) 0) =
          (c * x 0 + clampedNegThree (x 0)) - (c * y 0 + clampedNegThree (y 0)) := by
        simp [v, hu.1]
      rw [h0]
      exact hcK (x 0) (y 0)
    have hd0_sq : dist ((c • x + u) 0) ((c • y + v) 0) ^ 2 ≤
        K ^ 2 * dist (x 0) (y 0) ^ 2 := by
      have hsq := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hK (abs_nonneg _))).mpr hd0
      simp only [Real.dist_eq, sq_abs, mul_pow] at hsq ⊢
      exact hsq
    have huv1 : |u 1 - v 1| ≤ |x 0 - y 0| := by
      dsimp [v]
      rcases le_total (u 1) (min 1 |y 0|) with hle | hle
      · rw [min_eq_left hle, sub_self, abs_zero]; exact abs_nonneg _
      · rw [min_eq_right hle, abs_of_nonneg (sub_nonneg.mpr hle)]
        linarith [hu.2.2, min_one_abs_sub_le (x 0) (y 0)]
    have hd1 : |((c • x + u) 1) - ((c • y + v) 1)| ≤ |c| * |x 1 - y 1| + |x 0 - y 0| := by
      have h1 : ((c • x + u) 1) - ((c • y + v) 1) = c * (x 1 - y 1) + (u 1 - v 1) := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [h1]
      calc |c * (x 1 - y 1) + (u 1 - v 1)|
          ≤ |c * (x 1 - y 1)| + |u 1 - v 1| := abs_add_le _ _
        _ = |c| * |x 1 - y 1| + |u 1 - v 1| := by rw [abs_mul]
        _ ≤ |c| * |x 1 - y 1| + |x 0 - y 0| := add_le_add le_rfl huv1
    have hd1_sq : dist ((c • x + u) 1) ((c • y + v) 1) ^ 2 ≤
        (c ^ 2 + 1) * (dist (x 0) (y 0) ^ 2 + dist (x 1) (y 1) ^ 2) := by
      have hsq := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hd1
      simp only [Real.dist_eq, sq_abs] at hsq ⊢
      nlinarith [sq_nonneg (|x 1 - y 1| - |c| * |x 0 - y 0|), sq_abs (x 0 - y 0),
        sq_abs (x 1 - y 1), sq_abs c]
    nlinarith [sq_nonneg (dist (x 0) (y 0)), sq_nonneg (dist (x 1) (y 1)), sq_nonneg K]
  have henr2 : IsEnrichedMultivaluedNonexpansiveWithOn 2 C T := by
    refine ⟨by norm_num, fun x _ y _ ↦ ?_⟩
    rw [← dist_eq_norm, show (2 : ℝ) + 1 = 3 by norm_num]
    refine Metric.hausdorffDist_le_of_mem_dist (by positivity) ?_ ?_
    · rintro _ ⟨u, hu, rfl⟩
      obtain ⟨v, hv, hdv⟩ := hside_gen 2 2 3 (by norm_num) (by norm_num)
        two_mul_add_clampedNegThree_abs_sub_le (by norm_num) x y u hu
      exact ⟨(2 : ℝ) • y + v, ⟨v, hv, rfl⟩, hdv⟩
    · rintro _ ⟨v, hv, rfl⟩
      obtain ⟨u, hu, hdu⟩ := hside_gen 2 2 3 (by norm_num) (by norm_num)
        two_mul_add_clampedNegThree_abs_sub_le (by norm_num) y x v hv
      refine ⟨(2 : ℝ) • x + u, ⟨u, hu, rfl⟩, ?_⟩
      simpa [dist_comm] using hdu
  have hnot0 : ¬ IsMultivaluedNonexpansiveOn C T := by
    intro hne
    let x : EuclideanSpace ℝ (Fin 2) := 0
    let y : EuclideanSpace ℝ (Fin 2) := !₂[(1 / 3 : ℝ), 0]
    have hxC : x ∈ C := Metric.mem_closedBall_self (by norm_num)
    have hyC : y ∈ C := by
      rw [hCball, mem_ofPred, Fin.sum_univ_two]; simp [y]; norm_num
    have hbd := hne hyC hxC
    let w : EuclideanSpace ℝ (Fin 2) := !₂[(-1 : ℝ), 0]
    have hw : w ∈ T y := by
      refine ⟨?_, le_rfl, ?_⟩
      · norm_num [w, y, clampedNegThree]
      · norm_num [w, y]
    have hT0 : T x = {0} := by
      ext z
      simp only [T, x, PiLp.zero_apply, abs_zero, min_eq_right zero_le_one, Set.Icc_self,
        mem_singleton_iff, mem_ofPred_eq]
      constructor
      · rintro ⟨hz0, hz1⟩
        ext i
        fin_cases i
        · simpa [clampedNegThree] using hz0
        · simpa using hz1
      · rintro rfl
        norm_num [clampedNegThree]
    have hinf_le : Metric.infDist w (T x) ≤ ‖y - x‖ := by
      calc Metric.infDist w (T x)
          ≤ Metric.hausdorffDist (T y) (T x) :=
            (hTcmp.isClosedBoundedValuedOn.isClosedBounded hyC).infDist_le_hausdorffDist_of_mem
              (hTcmp.isClosedBoundedValuedOn.isClosedBounded hxC) hw
        _ ≤ ‖y - x‖ := hbd
    rw [hT0, Metric.infDist_singleton, ← dist_eq_norm] at hinf_le
    have hsq := (sq_le_sq₀ dist_nonneg dist_nonneg).mpr hinf_le
    rw [EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two] at hsq
    simp only [x, PiLp.zero_apply] at hsq
    have hlhs0 : dist (w 0) 0 ^ 2 = 1 := by simp [w]
    have hrhs0 : dist (y 0) 0 ^ 2 = 1 / 9 := by simp [y]; norm_num
    have hrhs1 : dist (y 1) 0 ^ 2 = 0 := by simp [y]
    rw [hlhs0, hrhs0, hrhs1] at hsq
    nlinarith [sq_nonneg (dist (w 1) 0)]
  have hCont : ∀ p ∈ C,
      Tendsto (fun u ↦ Metric.hausdorffDist (T u) (T p)) (nhdsWithin p C) (nhds 0) := by
    intro p _
    have hbd : ∀ u, Metric.hausdorffDist (T u) (T p) ≤ 4 * dist u p := fun u ↦ by
      refine Metric.hausdorffDist_le_of_mem_dist (by positivity) ?_ ?_
      · intro a ha
        obtain ⟨b, hb, hdb⟩ := hside_gen 0 3 4 (by norm_num) (by norm_num)
          (by simpa using clampedNegThree_abs_sub_le) (by norm_num) u p a ha
        exact ⟨b, hb, by simpa using hdb⟩
      · intro b hb
        obtain ⟨a, ha, hda⟩ := hside_gen 0 3 4 (by norm_num) (by norm_num)
          (by simpa using clampedNegThree_abs_sub_le) (by norm_num) p u b hb
        exact ⟨a, ha, by simpa [dist_comm] using hda⟩
    have h0 : Tendsto (fun u ↦ 4 * dist u p) (nhdsWithin p C) (nhds 0) := by
      have hdist : Tendsto (fun u : EuclideanSpace ℝ (Fin 2) ↦ dist u p)
          (nhdsWithin p C) (nhds 0) :=
        ((continuous_id.dist continuous_const).tendsto' p 0 (dist_self p)).mono_left
          (nhdsWithin_le_nhds (s := C))
      simpa using hdist.const_mul 4
    exact squeeze_zero (fun _ ↦ Metric.hausdorffDist_nonneg) hbd h0
  have h0F : (0 : EuclideanSpace ℝ (Fin 2)) ∈ multivaluedFixedPtsOn C T := by
    refine ⟨Metric.mem_closedBall_self (by norm_num), ?_, ?_⟩
    · norm_num [clampedNegThree]
    · simp
  have hEnd : ∀ p ∈ multivaluedFixedPtsOn C T, T p = {p} := fun p hp ↦ by
    have hp0 : p 0 = 0 := by
      have hp0_eq : p 0 = clampedNegThree (p 0) := hp.2.1
      rcases lt_trichotomy (p 0) 0 with hlt | heq | hlt
      · have hpos : 0 < clampedNegThree (p 0) :=
          lt_max_of_lt_right (lt_min zero_lt_one (by linarith))
        linarith
      · exact heq
      · have hneg : clampedNegThree (p 0) < 0 :=
          max_lt (by norm_num) (min_lt_of_right_lt (by linarith))
        linarith
    have hp1 : p 1 = 0 := by
      have hp1_mem := hp.2.2
      rw [hp0, abs_zero, min_eq_right zero_le_one, Set.Icc_self, mem_singleton_iff] at hp1_mem
      exact hp1_mem
    have hp_eq : p = 0 := by
      ext i
      fin_cases i <;> simp [hp0, hp1]
    subst hp_eq
    ext z
    simp only [T, PiLp.zero_apply, abs_zero, min_eq_right zero_le_one, Set.Icc_self,
      mem_singleton_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨hz0, hz1⟩
      ext i
      fin_cases i
      · simpa [clampedNegThree] using hz0
      · simpa using hz1
    · rintro rfl
      norm_num [clampedNegThree]
  have hnonsing : ∃ x ∈ C, ∃ a ∈ T x, ∃ b ∈ T x, a ≠ b := by
    let x : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 0]
    have hxC : x ∈ C := by rw [hCball, mem_ofPred, Fin.sum_univ_two]; simp [x]
    let a : EuclideanSpace ℝ (Fin 2) := !₂[(-1 : ℝ), 0]
    let b : EuclideanSpace ℝ (Fin 2) := !₂[(-1 : ℝ), 1]
    refine ⟨x, hxC, a, ⟨by norm_num [a, x, clampedNegThree], by simp [a, x]⟩,
      b, ⟨by norm_num [b, x, clampedNegThree], by simp [b, x]⟩, fun h ↦ ?_⟩
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) h
    norm_num [a, b] at h1
  exact ⟨C, T, ⟨0, Metric.mem_closedBall_self (by norm_num)⟩,
    isCompact_closedBall 0 3, Metric.isClosed_closedBall, convex_closedBall 0 3,
    Metric.isBounded_closedBall, hTcmp, hTcmp.isClosedBoundedValuedOn, henr2, hnot0,
    isMultivaluedHemicompactOn_of_isCompact (isCompact_closedBall 0 3) T,
    hCont, ⟨0, h0F⟩, hEnd, hnonsing⟩

end Witness

end Papers.arxiv_2503_23309
