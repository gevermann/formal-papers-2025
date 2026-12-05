module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chifeng Shen, Yuejiao Fu, Xiaoping Shi,
   Michael Chen, "Product Depth for Temporal Point Processes Observed Only Up to the First k
   Events", arXiv:2511.19375 (v1), https://arxiv.org/abs/2511.19375. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_19375.Defs
public import TauCeti.Probability.Distributions.Dirichlet.Basic
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Process.EmpiricalMeasure

import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Dirichlet.Factorization
import TauCeti.Probability.Distributions.Dirichlet.Moments
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Ray Parameterization, Monotonicity Equivalence, Algebraic Inequality, and HPP Laws
(`arXiv:2511.19375v1`)

Ray parameterization `θ + α • (s - θ)` on $\mathbb{S}_k$, Lemma 1 (ray-monotonicity
equivalence), Lemma 2 (convex-combination rational sum inequality), empirical-measure equivalence
for the sample product depth, Homogeneous Poisson Process (HPP) Dirichlet/Erlang laws, and
independence reduction $\Theta_k = \mathbb{E}[\mathbf{S}_k]$.

## Main declarations

- `Papers.arxiv_2511_19375.depthRay`: radial segment $\Theta_k + \alpha(\mathbf{s}_k - \Theta_k)$.
- `Papers.arxiv_2511_19375.rayDepth_antitoneOn_iff`: Lemma 1.
- `Papers.arxiv_2511_19375.two_term_ratio_ineq`,
  `Papers.arxiv_2511_19375.weighted_ratio_sum_le`: Lemma 2.
- `Papers.arxiv_2511_19375.productDepth_empiricalMeasureOfFintype`: equivalence between
  population Product Depth on `TauCeti.Probability.empiricalMeasureOfFintype` and
  `sampleProductDepth`.
- `Papers.arxiv_2511_19375.condDepth_eq_hppCondDepth_of_uniform_relInterval`,
  `Papers.arxiv_2511_19375.hpp_interEvent_dirichlet_and_gamma`: Remark 2 and HPP conditional
  depth.
- `Papers.arxiv_2511_19375.centralPoint_eq_integral_of_indep`,
  `Papers.arxiv_2511_19375.centralPoint_eq_bochnerIntegral_of_indep`,
  `Papers.arxiv_2511_19375.centralPoint_eq_bochnerIntegral_of_indep_ratio_zero`,
  `Papers.arxiv_2511_19375.hpp_centralPoint_eq_bochnerIntegral`: reduction of $\Theta_k$ to
  $\mathbb{E}[\mathbf{S}_k]$ under independence of normalized increments and duration, its literal
  $s_0 = 0$ ratio-independence specialization, and the HPP specialization.

## Source correspondence

- `main.tex` (`\label{def2}`,
  L129–137): `durationMean_empiricalMeasureOfFintype`, `durationVar_empiricalMeasureOfFintype`,
  `expectedRelInterval_empiricalMeasureOfFintype`, `condDepth_empiricalMeasureOfFintype`,
  `productDepth_empiricalMeasureOfFintype`.
- Remark 2 & `\label{eq4}` (L139–148): `condDepth_eq_hppCondDepth_of_uniform_relInterval`,
  `hpp_interEvent_dirichlet_and_gamma`, `hpp_centralPoint_eq_bochnerIntegral`.
- Section 2.2 independence remark (L162–163): `centralPoint_eq_integral_of_indep`,
  `centralPoint_eq_bochnerIntegral_of_indep`, `centralPoint_eq_bochnerIntegral_of_indep_ratio_zero`,
  `hpp_centralPoint_eq_bochnerIntegral`.
- Appendix `\label{lem1}` (L392–448): `depthRay`, `rayDepth_antitoneOn_iff`.
- Appendix `\label{lem2}` (L400–507): `two_term_ratio_ineq`, `weighted_ratio_sum_le`.

## Scope notes

Lemma 1 (`rayDepth_antitoneOn_iff`) matches the universally quantified equivalence `(A.1) ↔ (A.2)`
(`main.tex:410–419`), and Lemma 2 (`weighted_ratio_sum_le`, `weighted_ratio_sum_le_Icc`) includes
the denominator-positivity guards `0 < b i` (and `α < 1` or `0 < a i`) matching `main.tex:455`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped Topology

namespace Papers.arxiv_2511_19375

/-! ### Ray Parameterization and Convexity on $\mathbb{S}_k$ -/

section RayGeometry

/-- Radial point `θ + α • (s - θ)` along the ray from `θ` through `s`. -/
def depthRay {k : ℕ} (θ s : EuclideanSpace ℝ (Fin k)) (α : ℝ) :
    EuclideanSpace ℝ (Fin k) :=
  θ + α • (s - θ)

/-- Definitional expansion of `depthRay`. -/
theorem depthRay_def {k : ℕ} (θ s : EuclideanSpace ℝ (Fin k)) (α : ℝ) :
    depthRay θ s α = θ + α • (s - θ) := by
  rfl

/-- Coordinatewise evaluation of `depthRay`. -/
@[simp]
theorem depthRay_apply {k : ℕ} (θ s : EuclideanSpace ℝ (Fin k)) (α : ℝ) (i : Fin k) :
    depthRay θ s α i = (1 - α) * θ i + α * s i := by
  rw [depthRay_def, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  ring

/-- At `α = 0`, `depthRay θ s 0 = θ`. -/
@[simp]
theorem depthRay_zero {k : ℕ} (θ s : EuclideanSpace ℝ (Fin k)) :
    depthRay θ s 0 = θ := by
  ext i; simp

/-- At `α = 1`, `depthRay θ s 1 = s`. -/
@[simp]
theorem depthRay_one {k : ℕ} (θ s : EuclideanSpace ℝ (Fin k)) :
    depthRay θ s 1 = s := by
  ext i; simp

/-- Ray composition law: `depthRay θ (depthRay θ y α₁) α = depthRay θ y (α₁ * α)`. -/
theorem depthRay_mul {k : ℕ} (θ y : EuclideanSpace ℝ (Fin k)) (α₁ α : ℝ) :
    depthRay θ (depthRay θ y α₁) α = depthRay θ y (α₁ * α) := by
  ext i; simp only [depthRay_apply]; ring

/-- `α ↦ depthRay θ s α` is continuous. -/
@[fun_prop]
theorem continuous_depthRay {k : ℕ} (θ s : EuclideanSpace ℝ (Fin k)) :
    Continuous (depthRay θ s) := by
  have heq : depthRay θ s = fun α ↦ θ + α • (s - θ) := funext (depthRay_def θ s)
  rw [heq]
  exact continuous_const.add (continuous_id.smul continuous_const)

/-- For `θ, s ∈ orderedEventSet k s₀` and `α ∈ [0, 1]`, `depthRay θ s α ∈ orderedEventSet k s₀`. -/
theorem depthRay_mem_orderedEventSet {k : ℕ} {s₀ : ℝ}
    {θ s : EuclideanSpace ℝ (Fin k)} (hθ : θ ∈ orderedEventSet k s₀)
    (hs : s ∈ orderedEventSet k s₀) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    depthRay θ s α ∈ orderedEventSet k s₀ := by
  have heq : depthRay θ s α = (1 - α) • θ + α • s := by
    ext i
    rw [depthRay_apply]
    change (1 - α) * θ i + α * s i = ((1 - α) • θ + α • s) i
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
  rw [heq]
  exact convex_orderedEventSet k s₀ hθ hs (sub_nonneg.mpr hα.2) hα.1 (sub_add_cancel 1 α)

/-- Inter-event increments along `depthRay θ s α` are affine combinations of those at
`θ` and `s`. -/
theorem interEventTime_depthRay {k : ℕ} (s₀ : ℝ) (θ s : EuclideanSpace ℝ (Fin k))
    (α : ℝ) (i : Fin k) :
    interEventTime s₀ (depthRay θ s α) i =
      (1 - α) * interEventTime s₀ θ i + α * interEventTime s₀ s i := by
  by_cases hi : i.1 = 0
  · rw [interEventTime_def, dite_eq_left hi, interEventTime_def, dite_eq_left hi,
      interEventTime_def, dite_eq_left hi, depthRay_apply]
    ring
  · rw [interEventTime_of_ne_zero _ _ hi, interEventTime_of_ne_zero _ _ hi,
      interEventTime_of_ne_zero _ _ hi, depthRay_apply, depthRay_apply]
    ring

/-- Total duration along `depthRay θ s α` is the convex combination of durations at `θ` and `s`. -/
theorem lastEvent_depthRay_sub {k : ℕ} [NeZero k] (s₀ : ℝ)
    (θ s : EuclideanSpace ℝ (Fin k)) (α : ℝ) :
    lastEvent (depthRay θ s α) - s₀ =
      (1 - α) * (lastEvent θ - s₀) + α * (lastEvent s - s₀) := by
  rw [lastEvent_apply, lastEvent_apply, lastEvent_apply, depthRay_apply]
  ring

/-- When `θ` lies in the strict interior `orderedEventSet k s₀ \ boundaryEventSet k s₀`,
`s ∈ orderedEventSet k s₀`, and `0 ≤ α < 1`, `depthRay θ s α` remains in the strict interior. -/
theorem depthRay_mem_interior_of_lt_one {k : ℕ} {s₀ : ℝ}
    {θ s : EuclideanSpace ℝ (Fin k)}
    (hθ : θ ∈ orderedEventSet k s₀ \ boundaryEventSet k s₀)
    (hs : s ∈ orderedEventSet k s₀) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    depthRay θ s α ∈ orderedEventSet k s₀ \ boundaryEventSet k s₀ := by
  rw [mem_orderedEventSet_sdiff_boundary_iff] at hθ ⊢
  have hs_nn := (mem_orderedEventSet_iff_forall_interEventTime_nonneg s₀ s).mp hs
  intro i
  rw [interEventTime_depthRay]
  have h1 : 0 < (1 - α) * interEventTime s₀ θ i := mul_pos (sub_pos.mpr hα1) (hθ i)
  have h2 : 0 ≤ α * interEventTime s₀ s i := mul_nonneg hα0 (hs_nn i)
  linarith

end RayGeometry

/-! ### Lemma 1: Ray-Monotonicity Equivalence -/

section Lemma1

/-- **Lemma 1 (`\label{lem1}`, `main.tex:392–398`)**: for any function `D` on `ℝ^k` and center
`θ ∈ orderedEventSet k s₀`, depth decreases away from `θ` on every ray (`D s ≤ D (depthRay θ s α)`
for all `s ∈ orderedEventSet k s₀` and `α ∈ [0, 1]`) if and only if `α ↦ D (depthRay θ s α)` is
antitone on `[0, 1]` for every `s ∈ orderedEventSet k s₀`. -/
theorem rayDepth_antitoneOn_iff {k : ℕ} {s₀ : ℝ}
    (D : EuclideanSpace ℝ (Fin k) → ℝ) {θ : EuclideanSpace ℝ (Fin k)}
    (hθ : θ ∈ orderedEventSet k s₀) :
    (∀ s ∈ orderedEventSet k s₀, ∀ α ∈ Set.Icc (0 : ℝ) 1, D s ≤ D (depthRay θ s α)) ↔
      ∀ s ∈ orderedEventSet k s₀, AntitoneOn (fun α ↦ D (depthRay θ s α)) (Set.Icc (0 : ℝ) 1) := by
  constructor
  · intro hdec y hy α₁ hα₁ α₂ hα₂ hle
    by_cases hα₂0 : α₂ = 0
    · have hα₁0 : α₁ = 0 := le_antisymm (hα₂0 ▸ hle) hα₁.1
      rw [hα₁0, hα₂0]
    · have hα₂_pos : 0 < α₂ := lt_of_le_of_ne hα₂.1 (Ne.symm hα₂0)
      have hs_mem : depthRay θ y α₂ ∈ orderedEventSet k s₀ :=
        depthRay_mem_orderedEventSet hθ hy hα₂
      have hratio_mem : α₁ / α₂ ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hα₁.1 hα₂_pos.le, (div_le_one hα₂_pos).mpr hle⟩
      have h1 := hdec (depthRay θ y α₂) hs_mem (α₁ / α₂) hratio_mem
      rw [depthRay_mul, mul_div_cancel₀ _ hα₂0] at h1
      exact h1
  · intro hant s hs α hα
    have h1 := hant s hs hα ⟨zero_le_one, le_rfl⟩ hα.2
    dsimp only at h1
    rwa [depthRay_one] at h1

end Lemma1

/-! ### Lemma 2: Weighted Convex-Combination Rational Inequality -/

section Lemma2

/-- Base `k = 2` algebraic identity and inequality from `pol2` (`main.tex:454–496`):
for `a₁, a₂ ≥ 0`, `b₁, b₂ > 0`, and `0 ≤ α < 1`, the two-term rational difference is `≤ 0`. -/
theorem two_term_ratio_ineq {a₁ a₂ b₁ b₂ α : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hα0 : 0 ≤ α) (hα1 : α < 1) :
    (a₁ - b₁) / ((1 - α) + α * (a₁ / b₁)) +
      (a₂ - b₂) / ((1 - α) + α * (a₂ / b₂)) ≤
    ((a₁ + a₂) - (b₁ + b₂)) / ((1 - α) + α * ((a₁ + a₂) / (b₁ + b₂))) := by
  have hb₁₂ : 0 < b₁ + b₂ := add_pos hb₁ hb₂
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  set A₁ : ℝ := (1 - α) * b₁ + α * a₁
  set A₂ : ℝ := (1 - α) * b₂ + α * a₂
  set C : ℝ := (1 - α) * (b₁ + b₂) + α * (a₁ + a₂)
  have hA₁ : 0 < A₁ := by
    have : 0 < (1 - α) * b₁ := mul_pos h1α hb₁
    have : 0 ≤ α * a₁ := mul_nonneg hα0 ha₁
    linarith
  have hA₂ : 0 < A₂ := by
    have : 0 < (1 - α) * b₂ := mul_pos h1α hb₂
    have : 0 ≤ α * a₂ := mul_nonneg hα0 ha₂
    linarith
  have hC : 0 < C := by
    have : 0 < (1 - α) * (b₁ + b₂) := mul_pos h1α hb₁₂
    have : 0 ≤ α * (a₁ + a₂) := mul_nonneg hα0 (add_nonneg ha₁ ha₂)
    linarith
  have hterm₁ : (a₁ - b₁) / ((1 - α) + α * (a₁ / b₁)) = (a₁ - b₁) * b₁ / A₁ := by
    have hden : (1 - α) + α * (a₁ / b₁) = A₁ / b₁ := by
      dsimp [A₁]; field_simp [hb₁.ne']
    rw [hden, div_div_eq_mul_div]
  have hterm₂ : (a₂ - b₂) / ((1 - α) + α * (a₂ / b₂)) = (a₂ - b₂) * b₂ / A₂ := by
    have hden : (1 - α) + α * (a₂ / b₂) = A₂ / b₂ := by
      dsimp [A₂]; field_simp [hb₂.ne']
    rw [hden, div_div_eq_mul_div]
  have hterm₁₂ : ((a₁ + a₂) - (b₁ + b₂)) / ((1 - α) + α * ((a₁ + a₂) / (b₁ + b₂))) =
      ((a₁ + a₂) - (b₁ + b₂)) * (b₁ + b₂) / C := by
    have hden : (1 - α) + α * ((a₁ + a₂) / (b₁ + b₂)) = C / (b₁ + b₂) := by
      dsimp [C]; field_simp [hb₁₂.ne']
    rw [hden, div_div_eq_mul_div]
  rw [hterm₁, hterm₂, hterm₁₂, ← sub_nonpos]
  have hW : (a₁ - b₁) * b₁ / A₁ + (a₂ - b₂) * b₂ / A₂ -
      ((a₁ + a₂) - (b₁ + b₂)) * (b₁ + b₂) / C =
      -(α * (a₁ * b₂ - a₂ * b₁) ^ 2) / (A₁ * A₂ * C) := by
    have hA₁ne : A₁ ≠ 0 := hA₁.ne'
    have hA₂ne : A₂ ≠ 0 := hA₂.ne'
    have hCne : C ≠ 0 := hC.ne'
    rw [div_add_div _ _ hA₁ne hA₂ne, div_sub_div _ _ (mul_ne_zero hA₁ne hA₂ne) hCne,
      div_eq_div_iff (mul_ne_zero (mul_ne_zero hA₁ne hA₂ne) hCne)
        (mul_ne_zero (mul_ne_zero hA₁ne hA₂ne) hCne)]
    dsimp [A₁, A₂, C]
    ring
  rw [hW]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg hα0 (sq_nonneg _)))
    (mul_pos (mul_pos hA₁ hA₂) hC).le

/-- **Lemma 2 (`\label{lem2}`, `main.tex:400–405`)**: for any `k ≥ 1`, `a_i ≥ 0`, `b_i > 0`, and
`α ∈ [0, 1)`,
$$\sum_{i=1}^k \frac{a_i - b_i}{(1 - \alpha) + \alpha \frac{a_i}{b_i}}
  \le \frac{\sum_{i=1}^k a_i - \sum_{i=1}^k b_i}
    {(1 - \alpha) + \alpha \frac{\sum a_i}{\sum b_i}}.$$ -/
theorem weighted_ratio_sum_le : ∀ {k : ℕ} [NeZero k] {a b : Fin k → ℝ},
    (∀ i, 0 ≤ a i) → (∀ i, 0 < b i) → ∀ {α : ℝ}, 0 ≤ α → α < 1 →
    ∑ i : Fin k, (a i - b i) / ((1 - α) + α * (a i / b i)) ≤
      (∑ i : Fin k, a i - ∑ i : Fin k, b i) /
        ((1 - α) + α * ((∑ i : Fin k, a i) / (∑ i : Fin k, b i)))
  | 0, inst, _, _, _, _, _, _, _ => (NeZero.ne (0 : ℕ) rfl).elim
  | 1, _, a, b, _, _, α, _, _ => by
    simp
  | n + 2, _, a, b, ha, hb, α, hα0, hα1 => by
    have ih := weighted_ratio_sum_le (k := n + 1) (a := fun i : Fin (n + 1) ↦ a i.castSucc)
      (b := fun i : Fin (n + 1) ↦ b i.castSucc) (fun i ↦ ha i.castSucc) (fun i ↦ hb i.castSucc)
      hα0 hα1
    rw [Fin.sum_univ_castSucc (n := n + 1), Fin.sum_univ_castSucc (n := n + 1),
      Fin.sum_univ_castSucc (n := n + 1)]
    have hsum_a : 0 ≤ ∑ i : Fin (n + 1), a i.castSucc := Finset.sum_nonneg fun i _ ↦ ha i.castSucc
    have hsum_b : 0 < ∑ i : Fin (n + 1), b i.castSucc :=
      Finset.sum_pos (fun i _ ↦ hb i.castSucc) Finset.univ_nonempty
    have h2 := two_term_ratio_ineq hsum_a (ha (Fin.last (n + 1))) hsum_b (hb (Fin.last (n + 1)))
      hα0 hα1
    exact (add_le_add_left ih _).trans h2

/-- Closed-interval `[0, 1]` version of `two_term_ratio_ineq` when `a₁, a₂, b₁, b₂ > 0`. -/
theorem two_term_ratio_ineq_Icc {a₁ a₂ b₁ b₂ α : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (a₁ - b₁) / ((1 - α) + α * (a₁ / b₁)) +
      (a₂ - b₂) / ((1 - α) + α * (a₂ / b₂)) ≤
    ((a₁ + a₂) - (b₁ + b₂)) / ((1 - α) + α * ((a₁ + a₂) / (b₁ + b₂))) := by
  by_cases hα1 : α = 1
  · subst hα1
    have h1 : (a₁ - b₁) / (1 - 1 + 1 * (a₁ / b₁)) = (a₁ - b₁) * b₁ / a₁ := by
      field_simp [hb₁.ne', ha₁.ne']; ring
    have h2 : (a₂ - b₂) / (1 - 1 + 1 * (a₂ / b₂)) = (a₂ - b₂) * b₂ / a₂ := by
      field_simp [hb₂.ne', ha₂.ne']; ring
    have h12 : (a₁ + a₂ - (b₁ + b₂)) / (1 - 1 + 1 * ((a₁ + a₂) / (b₁ + b₂))) =
        (a₁ + a₂ - (b₁ + b₂)) * (b₁ + b₂) / (a₁ + a₂) := by
      have ha₁₂ : a₁ + a₂ ≠ 0 := (add_pos ha₁ ha₂).ne'
      have hb₁₂ : b₁ + b₂ ≠ 0 := (add_pos hb₁ hb₂).ne'
      field_simp [hb₁₂, ha₁₂]; ring
    rw [h1, h2, h12, ← sub_nonpos]
    have ha₁₂_pos : 0 < a₁ + a₂ := add_pos ha₁ ha₂
    have hW : (a₁ - b₁) * b₁ / a₁ + (a₂ - b₂) * b₂ / a₂ -
        (a₁ + a₂ - (b₁ + b₂)) * (b₁ + b₂) / (a₁ + a₂) =
        -(a₁ * b₂ - a₂ * b₁) ^ 2 / (a₁ * a₂ * (a₁ + a₂)) := by
      have ha₁ne : a₁ ≠ 0 := ha₁.ne'
      have ha₂ne : a₂ ≠ 0 := ha₂.ne'
      have ha₁₂ne : a₁ + a₂ ≠ 0 := ha₁₂_pos.ne'
      rw [div_add_div _ _ ha₁ne ha₂ne, div_sub_div _ _ (mul_ne_zero ha₁ne ha₂ne) ha₁₂ne,
        div_eq_div_iff (mul_ne_zero (mul_ne_zero ha₁ne ha₂ne) ha₁₂ne)
          (mul_ne_zero (mul_ne_zero ha₁ne ha₂ne) ha₁₂ne)]
      ring
    rw [hW]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (mul_pos (mul_pos ha₁ ha₂) ha₁₂_pos).le
  · exact two_term_ratio_ineq ha₁.le ha₂.le hb₁ hb₂ hα.1 (lt_of_le_of_ne hα.2 hα1)

/-- Closed-interval `[0, 1]` version of **Lemma 2 (`\label{lem2}`, `main.tex:400–405`)** when
`a_i > 0` and `b_i > 0`. -/
theorem weighted_ratio_sum_le_Icc : ∀ {k : ℕ} [NeZero k] {a b : Fin k → ℝ},
    (∀ i, 0 < a i) → (∀ i, 0 < b i) → ∀ {α : ℝ}, α ∈ Set.Icc (0 : ℝ) 1 →
    ∑ i : Fin k, (a i - b i) / ((1 - α) + α * (a i / b i)) ≤
      (∑ i : Fin k, a i - ∑ i : Fin k, b i) /
        ((1 - α) + α * ((∑ i : Fin k, a i) / (∑ i : Fin k, b i)))
  | 0, inst, _, _, _, _, _, _ => (NeZero.ne (0 : ℕ) rfl).elim
  | 1, _, a, b, _, _, α, _ => by
    simp
  | n + 2, _, a, b, ha, hb, α, hα => by
    have ih := weighted_ratio_sum_le_Icc (k := n + 1) (a := fun i : Fin (n + 1) ↦ a i.castSucc)
      (b := fun i : Fin (n + 1) ↦ b i.castSucc) (fun i ↦ ha i.castSucc) (fun i ↦ hb i.castSucc)
      hα
    rw [Fin.sum_univ_castSucc (n := n + 1), Fin.sum_univ_castSucc (n := n + 1),
      Fin.sum_univ_castSucc (n := n + 1)]
    have hsum_a : 0 < ∑ i : Fin (n + 1), a i.castSucc :=
      Finset.sum_pos (fun i _ ↦ ha i.castSucc) Finset.univ_nonempty
    have hsum_b : 0 < ∑ i : Fin (n + 1), b i.castSucc :=
      Finset.sum_pos (fun i _ ↦ hb i.castSucc) Finset.univ_nonempty
    have h2 := two_term_ratio_ineq_Icc hsum_a (ha (Fin.last (n + 1))) hsum_b
      (hb (Fin.last (n + 1))) hα
    exact (add_le_add_left ih _).trans h2

end Lemma2

/-! ### Empirical Measure Equivalence for Sample Product Depth -/

section EmpiricalEquivalence

/-- Mean duration under `empiricalMeasureOfFintype X` equals `sampleDurationMean s₀ X`. -/
theorem durationMean_empiricalMeasureOfFintype {n k : ℕ} [NeZero n] [NeZero k] (s₀ : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin k)) :
    durationMean s₀ (empiricalMeasureOfFintype X : Measure (EuclideanSpace ℝ (Fin k))) =
      sampleDurationMean s₀ X := by
  rw [durationMean_def, integral_empiricalMeasureOfFintype
    (f := fun s : EuclideanSpace ℝ (Fin k) ↦ lastEvent s - s₀)
    ((continuous_lastEvent.sub continuous_const).stronglyMeasurable),
    smul_eq_mul, Fintype.card_fin, sampleDurationMean_def]

/-- Empirical duration variance under `empiricalMeasureOfFintype X` equals
`empiricalDurationVar s₀ X`. -/
theorem durationVar_empiricalMeasureOfFintype {n k : ℕ} [NeZero n] [NeZero k] (s₀ : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin k)) :
    durationVar s₀ (empiricalMeasureOfFintype X : Measure (EuclideanSpace ℝ (Fin k))) =
      empiricalDurationVar s₀ X := by
  have hae_meas : AEMeasurable (fun s : EuclideanSpace ℝ (Fin k) ↦ lastEvent s - s₀)
      (empiricalMeasureOfFintype X : Measure (EuclideanSpace ℝ (Fin k))) :=
    (continuous_lastEvent.sub continuous_const).aemeasurable
  rw [durationVar_def, variance_eq_integral hae_meas]
  have hsm : StronglyMeasurable fun s : EuclideanSpace ℝ (Fin k) ↦
      (lastEvent s - s₀ - ∫ y, (lastEvent y - s₀)
        ∂(empiricalMeasureOfFintype X : Measure (EuclideanSpace ℝ (Fin k)))) ^ 2 :=
    ((continuous_lastEvent.sub continuous_const).sub continuous_const).pow 2 |>.stronglyMeasurable
  rw [integral_empiricalMeasureOfFintype hsm, smul_eq_mul, Fintype.card_fin,
    empiricalDurationVar_def]
  have hmean : (∫ y, (lastEvent y - s₀)
      ∂(empiricalMeasureOfFintype X : Measure (EuclideanSpace ℝ (Fin k)))) =
      sampleDurationMean s₀ X := by
    rw [← durationMean_def, durationMean_empiricalMeasureOfFintype]
  simp_rw [hmean]

/-- Expected normalized inter-event time under `empiricalMeasureOfFintype X` equals
`sampleRelIntervalMean s₀ X i`. -/
theorem expectedRelInterval_empiricalMeasureOfFintype {n k : ℕ} [NeZero n] [NeZero k] (s₀ : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin k)) (i : Fin k) :
    expectedRelInterval s₀ (empiricalMeasureOfFintype X : Measure (EuclideanSpace ℝ (Fin k))) i =
      sampleRelIntervalMean s₀ X i := by
  have hmeas : StronglyMeasurable fun s : EuclideanSpace ℝ (Fin k) ↦
      interEventTime s₀ s i / (lastEvent s - s₀) :=
    ((measurable_interEventTime s₀ i).div
      (measurable_lastEvent.sub measurable_const)).stronglyMeasurable
  rw [expectedRelInterval_def, integral_empiricalMeasureOfFintype hmeas, smul_eq_mul,
    Fintype.card_fin, sampleRelIntervalMean_def]

/-- Conditional depth under `empiricalMeasureOfFintype X` equals `sampleCondDepth s₀ X`. -/
theorem condDepth_empiricalMeasureOfFintype {n k : ℕ} [NeZero n] [NeZero k] (s₀ : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin k)) :
    condDepth s₀ (empiricalMeasureOfFintype X : Measure (EuclideanSpace ℝ (Fin k))) =
      sampleCondDepth s₀ X := by
  ext s
  rw [condDepth_def, sampleCondDepth_def]
  simp_rw [expectedRelInterval_empiricalMeasureOfFintype]

/-- Population Product Depth evaluated at the empirical measure `empiricalMeasureOfFintype X`
agrees identically with `sampleProductDepth s₀ (empiricalDurationVar s₀ X) X` whenever `0 < n`. -/
theorem productDepth_empiricalMeasureOfFintype {n k : ℕ} [NeZero n] [NeZero k] (s₀ : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin k)) :
    productDepth s₀ (empiricalMeasureOfFintype X : Measure (EuclideanSpace ℝ (Fin k))) =
      sampleProductDepth s₀ (empiricalDurationVar s₀ X) X := by
  ext s
  rw [productDepth_def, sampleProductDepth_def]
  congr 1
  ext s'
  have hint_emp : Integrable (fun s : EuclideanSpace ℝ (Fin k) ↦ lastEvent s - s₀)
      (empiricalMeasureOfFintype X : Measure (EuclideanSpace ℝ (Fin k))) := by
    rw [empiricalMeasureOfFintype_toMeasure]
    exact integrable_finsetSum_measure.mpr fun j _ ↦
      (integrable_dirac (by simp)).smul_measure (by simp [NeZero.ne n])
  rw [genProductDepth_def, genProductDepth_def, marginalMahalanobisDepth_def,
    sampleMahalanobis1D_def, expectedLastEvent_eq_start_add_durationMean s₀ hint_emp,
    durationMean_empiricalMeasureOfFintype, durationVar_empiricalMeasureOfFintype,
    condDepth_empiricalMeasureOfFintype]

end EmpiricalEquivalence

/-! ### Homogeneous Poisson Process Specialization (`Remark 2`) and Independence -/

section HPPSpecialization

/-- When every expected relative inter-event ratio equals `1 / k`, `condDepth s₀ P` simplifies
algebraically to `hppCondDepth s₀`. -/
theorem condDepth_eq_hppCondDepth_of_uniform_relInterval {k : ℕ} [NeZero k] {s₀ : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin k))}
    (hunif : ∀ i : Fin k, expectedRelInterval s₀ P i = (k : ℝ)⁻¹) :
    condDepth s₀ P = hppCondDepth s₀ := by
  ext s
  by_cases hm : s ∈ activeEventDomain k s₀
  · rw [condDepth_def, Set.indicator_of_mem hm, hppCondDepth_def, Set.indicator_of_mem hm]
    rw [mem_activeEventDomain_iff] at hm
    simp_rw [hunif]
    have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (NeZero.pos k)
    have hkne : (k : ℝ) ≠ 0 := hkpos.ne'
    have hnonneg : ∀ i : Fin k, 0 ≤ interEventTime s₀ s i / (lastEvent s - s₀) := fun i ↦
      div_nonneg ((mem_orderedEventSet_iff_forall_interEventTime_nonneg s₀ s).mp hm.1 i)
        (sub_pos.mpr hm.2).le
    have hfac : ∀ i : Fin k,
        (interEventTime s₀ s i / ((lastEvent s - s₀) * (k : ℝ)⁻¹)) ^ ((k : ℝ)⁻¹) =
          (k : ℝ) ^ ((k : ℝ)⁻¹) *
            (interEventTime s₀ s i / (lastEvent s - s₀)) ^ ((k : ℝ)⁻¹) := by
      intro i
      have hdiv : interEventTime s₀ s i / ((lastEvent s - s₀) * (k : ℝ)⁻¹) =
          (k : ℝ) * (interEventTime s₀ s i / (lastEvent s - s₀)) := by
        field_simp [hkne]
      rw [hdiv, Real.mul_rpow hkpos.le (hnonneg i)]
    simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← Real.rpow_natCast ((k : ℝ) ^ ((k : ℝ)⁻¹)) k,
      ← Real.rpow_mul hkpos.le, inv_mul_cancel₀ hkne, Real.rpow_one]
  · rw [condDepth_def, Set.indicator_of_notMem hm, hppCondDepth_def, Set.indicator_of_notMem hm]

/-- **Remark 2 (`main.tex:139–148`)**: for a Homogeneous Poisson Process observed up to its first
`k` events with inter-arrival times `U_1, ..., U_k` i.i.d. `Exp(r)` (`r > 0`) starting from `s₀`:
1. The total duration $S_k - s_0 = \sum_{i=1}^k U_i$ follows $\mathrm{Gamma}(k, r)$ (Erlang),
   with mean $k / r$ and variance $k / r^2$.
2. The normalized inter-arrival vector $\mathbf{U}_k / (S_k - s_0)$ follows
   $\mathrm{Dirichlet}(1, \dots, 1)$ and is independent of $S_k - s_0$.
3. Every expected relative inter-event time satisfies $\bar{\mu}_i = 1 / k$.
4. The induced event-vector law `P.map S` satisfies `IsPointProcessDist s₀ (P.map S)` and its
   conditional depth `condDepth s₀ (P.map S)` equals `hppCondDepth s₀`. -/
theorem hpp_interEvent_dirichlet_and_gamma {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {k : ℕ} [NeZero k] (s₀ : ℝ) {r : ℝ} (hr : 0 < r)
    {U : Fin k → Ω → ℝ} (hindep : iIndepFun U P)
    (hlaw : ∀ i : Fin k, HasLaw (U i) (expMeasure r) P) :
    let S : Ω → EuclideanSpace ℝ (Fin k) := fun ω ↦
      (EuclideanSpace.equiv (Fin k) ℝ).symm fun i ↦
        s₀ + ∑ j : Fin k, if j ≤ i then U j ω else 0
    HasLaw (fun ω ↦ lastEvent (S ω) - s₀) (gammaMeasure (k : ℝ) r) P ∧
    HasLaw (fun ω ↦ dirichletNormalize (fun i ↦ U i ω))
      (dirichletMeasure (fun _ : Fin k ↦ (1 : ℝ))) P ∧
    IndepFun (fun ω ↦ dirichletNormalize (fun i ↦ U i ω))
      (fun ω ↦ lastEvent (S ω) - s₀) P ∧
    durationMean s₀ (P.map S) = (k : ℝ) / r ∧
    durationVar s₀ (P.map S) = (k : ℝ) / r ^ 2 ∧
    (∀ i : Fin k, expectedRelInterval s₀ (P.map S) i = (k : ℝ)⁻¹) ∧
    IsPointProcessDist s₀ (P.map S) ∧
    condDepth s₀ (P.map S) = hppCondDepth s₀ := by
  intro S
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hGamma1 : ∀ i : Fin k, HasLaw (U i) (gammaMeasure 1 r) P := fun i ↦ hlaw i
  have hU_aemeas : ∀ i : Fin k, AEMeasurable (U i) P := fun i ↦ (hlaw i).aemeasurable
  have hS_aemeas : AEMeasurable S P := by
    refine (EuclideanSpace.equiv (Fin k) ℝ).symm.continuous.measurable.comp_aemeasurable
      (aemeasurable_pi_iff.mpr fun i ↦ ?_)
    refine aemeasurable_const.add
      (Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦ ?_)
    by_cases hji : j ≤ i
    · exact (hU_aemeas j).congr (Filter.Eventually.of_forall fun ω ↦ (ite_eq_left hji).symm)
    · exact aemeasurable_const.congr (Filter.Eventually.of_forall fun ω ↦ (ite_eq_right hji).symm)
  have hS_inter : ∀ ω (i : Fin k), interEventTime s₀ (S ω) i = U i ω := by
    intro ω i
    by_cases hi : i.1 = 0
    · have hi0 : i = 0 := Fin.ext hi
      subst hi0
      rw [interEventTime_zero]
      change ((EuclideanSpace.equiv (Fin k) ℝ) ((EuclideanSpace.equiv (Fin k) ℝ).symm fun i ↦
        s₀ + ∑ j : Fin k, if j ≤ i then U j ω else 0)) 0 - s₀ = U 0 ω
      rw [ContinuousLinearEquiv.apply_symm_apply]
      have hsum : (∑ j : Fin k, if j ≤ (0 : Fin k) then U j ω else 0) = U 0 ω := by
        rw [Finset.sum_eq_single 0]
        · simp
        · intro j _ hj
          by_cases hj0 : j ≤ (0 : Fin k)
          · exact (hj (Fin.ext (Nat.eq_zero_of_le_zero hj0))).elim
          · rw [ite_eq_right hj0]
        · simp
      rw [hsum]; ring
    · rw [interEventTime_of_ne_zero s₀ _ hi]
      let p : Fin k := ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩
      have hev : ∀ idx : Fin k, S ω idx = s₀ + ∑ j : Fin k, if j ≤ idx then U j ω else 0 := by
        intro idx
        change ((EuclideanSpace.equiv (Fin k) ℝ) ((EuclideanSpace.equiv (Fin k) ℝ).symm fun i ↦
          s₀ + ∑ j : Fin k, if j ≤ i then U j ω else 0)) idx = _
        rw [ContinuousLinearEquiv.apply_symm_apply]
      rw [hev i, hev p]
      have hsum : (∑ j : Fin k, if j ≤ i then U j ω else 0) -
          (∑ j : Fin k, if j ≤ p then U j ω else 0) = U i ω := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
        · have hnot : ¬ (i ≤ p) := by change ¬ (i.1 ≤ i.1 - 1); omega
          simp [hnot]
        · intro j _ hj
          have hiff : j ≤ i ↔ j ≤ p := by
            change j.1 ≤ i.1 ↔ j.1 ≤ i.1 - 1
            have hne : j.1 ≠ i.1 := fun h ↦ hj (Fin.ext h)
            omega
          by_cases hjp : j ≤ p
          · simp [hjp, hiff.mpr hjp]
          · simp [hjp, mt hiff.mp hjp]
        · simp
      linarith
  have hS_dur : ∀ ω, lastEvent (S ω) - s₀ = ∑ i : Fin k, U i ω := by
    intro ω
    rw [← sum_interEventTime s₀ (S ω)]
    exact Finset.sum_congr rfl fun i _ ↦ hS_inter ω i
  have hsum_ones : (∑ _ : Fin k, (1 : ℝ)) = (k : ℝ) := by simp
  have hErlang : HasLaw (fun ω ↦ lastEvent (S ω) - s₀) (gammaMeasure (k : ℝ) r) P := by
    have h1 := hindep.hasLaw_sum_gammaMeasure hr Finset.univ_nonempty
      (fun _ _ ↦ zero_lt_one) (fun i _ ↦ hGamma1 i)
    rw [hsum_ones] at h1
    have hfun : (fun ω ↦ ∑ i : Fin k, U i ω) = (fun ω ↦ lastEvent (S ω) - s₀) :=
      funext fun ω ↦ (hS_dur ω).symm
    rwa [hfun] at h1
  have hDir : HasLaw (fun ω ↦ dirichletNormalize (fun i ↦ U i ω))
      (dirichletMeasure (fun _ : Fin k ↦ (1 : ℝ))) P :=
    hasLaw_dirichletNormalize_gammaMeasure_of_iIndepFun (fun _ ↦ zero_lt_one) hr hindep hGamma1
  have hInd : IndepFun (fun ω ↦ dirichletNormalize (fun i ↦ U i ω))
      (fun ω ↦ lastEvent (S ω) - s₀) P := by
    have h1 := indepFun_dirichletNormalize_sum_of_hasLaw_gammaMeasure
      (fun _ ↦ zero_lt_one) hr hindep hGamma1
    have hfun : (fun ω ↦ ∑ i : Fin k, U i ω) = (fun ω ↦ lastEvent (S ω) - s₀) :=
      funext fun ω ↦ (hS_dur ω).symm
    rwa [hfun] at h1
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (NeZero.pos k)
  have hDurMap : HasLaw (fun s : EuclideanSpace ℝ (Fin k) ↦ lastEvent s - s₀)
      (gammaMeasure (k : ℝ) r) (P.map S) := by
    have hg : AEMeasurable (fun s : EuclideanSpace ℝ (Fin k) ↦ lastEvent s - s₀) (P.map S) :=
      (continuous_lastEvent.sub continuous_const).aemeasurable
    refine ⟨hg, ?_⟩
    rw [AEMeasurable.map_map_of_aemeasurable hg hS_aemeas]
    exact hErlang.map_eq
  have hMean : durationMean s₀ (P.map S) = (k : ℝ) / r := by
    have hint_eq : ∫ s, (lastEvent s - s₀) ∂(P.map S) =
        ∫ x, x ∂(gammaMeasure (k : ℝ) r) := hDurMap.integral_eq
    rw [durationMean_def, hint_eq, integral_id_gammaMeasure hkpos hr]
  have hVar : durationVar s₀ (P.map S) = (k : ℝ) / r ^ 2 := by
    have hvar_eq : Var[fun s ↦ lastEvent s - s₀; P.map S] =
        Var[id; (P.map S).map (fun s ↦ lastEvent s - s₀)] :=
      (variance_id_map (X := fun s : EuclideanSpace ℝ (Fin k) ↦ lastEvent s - s₀)
        (continuous_lastEvent.measurable.sub measurable_const).aemeasurable).symm
    rw [durationVar_def, hvar_eq, hDurMap.map_eq, variance_id_gammaMeasure hkpos hr]
  have hU_pos : ∀ᵐ ω ∂P, ∀ i : Fin k, 0 < U i ω := by
    rw [ae_all_iff]
    intro i
    exact ae_pos_of_hasLaw_expMeasure (hlaw i)
  have hae_ordered : ∀ᵐ s ∂(P.map S), s ∈ orderedEventSet k s₀ := by
    rw [ae_map_iff (p := fun s ↦ s ∈ orderedEventSet k s₀) hS_aemeas
      (measurableSet_orderedEventSet k s₀)]
    filter_upwards [hU_pos] with ω hω
    rw [mem_orderedEventSet_iff_forall_interEventTime_nonneg]
    intro i
    rw [hS_inter]
    exact (hω i).le
  have hae_lt : ∀ᵐ s ∂(P.map S), s₀ < lastEvent s := by
    have hset : MeasurableSet {s : EuclideanSpace ℝ (Fin k) | s₀ < lastEvent s} :=
      measurableSet_lt measurable_const measurable_lastEvent
    rw [ae_map_iff (p := fun s ↦ s₀ < lastEvent s) hS_aemeas hset]
    filter_upwards [hU_pos] with ω hω
    rw [← sub_pos, hS_dur]
    exact Finset.sum_pos (fun i _ ↦ hω i) Finset.univ_nonempty
  have hRel : ∀ i : Fin k, expectedRelInterval s₀ (P.map S) i = (k : ℝ)⁻¹ := by
    intro i
    have hmeas_i : StronglyMeasurable fun s : EuclideanSpace ℝ (Fin k) ↦
        interEventTime s₀ s i / (lastEvent s - s₀) :=
      ((measurable_interEventTime s₀ i).div
        (measurable_lastEvent.sub measurable_const)).stronglyMeasurable
    rw [expectedRelInterval_def, integral_map hS_aemeas hmeas_i.aestronglyMeasurable]
    have hcongr : (fun ω ↦ interEventTime s₀ (S ω) i / (lastEvent (S ω) - s₀)) =
        (fun ω ↦ (EuclideanSpace.proj (𝕜 := ℝ) i) (dirichletNormalize (fun j ↦ U j ω))) := by
      ext ω
      rw [hS_inter ω i, hS_dur ω]
      simp [dirichletNormalize_apply]
    have hDir_i : HasLaw (fun ω ↦ (EuclideanSpace.proj (𝕜 := ℝ) i)
        (dirichletNormalize (fun j ↦ U j ω)))
        ((dirichletMeasure (fun _ : Fin k ↦ (1 : ℝ))).map (EuclideanSpace.proj (𝕜 := ℝ) i)) P :=
      HasLaw.comp ⟨(EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.aemeasurable, rfl⟩ hDir
    have hint_dir : ∫ ω, (EuclideanSpace.proj (𝕜 := ℝ) i)
        (dirichletNormalize (fun j ↦ U j ω)) ∂P =
        ∫ x, x i ∂(dirichletMeasure (fun _ : Fin k ↦ (1 : ℝ))) := by
      rw [hDir_i.integral_eq]
      exact integral_map
        (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.aemeasurable
        continuous_id.aestronglyMeasurable
    rw [hcongr, hint_dir, integral_eval_dirichletMeasure (fun _ ↦ zero_lt_one) i,
      hsum_ones, one_div]
  have hMemLp : MemLp (fun s : EuclideanSpace ℝ (Fin k) ↦ lastEvent s - s₀) 2 (P.map S) := by
    have hf : AEStronglyMeasurable (fun s : EuclideanSpace ℝ (Fin k) ↦ lastEvent s - s₀)
        (P.map S) :=
      (continuous_lastEvent.sub continuous_const).aestronglyMeasurable
    rw [memLp_map_measure_iff hf hS_aemeas]
    have hm := memLp_id_gammaMeasure hkpos hr
    rw [← hErlang.map_eq] at hm
    exact (memLp_map_measure_iff hm.aestronglyMeasurable hErlang.aemeasurable).mp hm
  have hDist : IsPointProcessDist s₀ (P.map S) :=
    { ae_mem_ordered := hae_ordered
      ae_lt_lastEvent := hae_lt
      memLp_duration := hMemLp
      variance_pos := by rw [hVar]; positivity
      expectedRelInterval_pos := fun i ↦ by rw [hRel i]; positivity }
  exact ⟨hErlang, hDir, hInd, hMean, hVar, hRel, hDist,
    condDepth_eq_hppCondDepth_of_uniform_relInterval hRel⟩

/-- **Independence reduction (`main.tex:162–163`)**: when the normalized increments
`(S_j - S_{j-1}) / (S_k - S_0)` are independent of the total duration `S_k - S_0` under `P`,
the central point $\Theta_k$ coincides with the componentwise expectation
$\mathbb{E}[\mathbf{S}_k]$. -/
theorem centralPoint_eq_integral_of_indep {k : ℕ} [NeZero k] {s₀ : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin k))} [IsProbabilityMeasure P]
    (hP : IsPointProcessDist s₀ P)
    (hindep : ∀ j : Fin k,
      IndepFun (fun s ↦ interEventTime s₀ s j / (lastEvent s - s₀))
        (fun s ↦ lastEvent s - s₀) P) :
    centralPoint s₀ P = (EuclideanSpace.equiv (Fin k) ℝ).symm fun i ↦ ∫ s, s i ∂P := by
  ext i
  rw [centralPoint_apply]
  change s₀ + durationMean s₀ P *
      ∑ j : Fin k, (if j ≤ i then expectedRelInterval s₀ P j else 0) =
    ((EuclideanSpace.equiv (Fin k) ℝ) ((EuclideanSpace.equiv (Fin k) ℝ).symm
      fun m ↦ ∫ s, s m ∂P)) i
  rw [ContinuousLinearEquiv.apply_symm_apply]
  have hint_dur : Integrable (fun s ↦ lastEvent s - s₀) P :=
    hP.memLp_duration.integrable one_le_two
  have hint_coord : ∀ j : Fin k, Integrable (fun s : EuclideanSpace ℝ (Fin k) ↦ s j) P := by
    intro j
    refine Integrable.mono' ((integrable_const |s₀|).add hint_dur.norm)
      (PiLp.continuous_apply 2 (fun _ : Fin k ↦ ℝ) j).aestronglyMeasurable ?_
    filter_upwards [hP.ae_mem_ordered] with s hs
    obtain ⟨hlo, hhi⟩ := mem_Icc_lastEvent_of_mem_orderedEventSet hs j
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_le]
    refine ⟨?_, ?_⟩
    · have : -|s₀| ≤ s₀ := neg_abs_le s₀
      have : 0 ≤ |lastEvent s - s₀| := abs_nonneg _
      linarith
    · have : s₀ ≤ |s₀| := le_abs_self s₀
      have : lastEvent s - s₀ ≤ |lastEvent s - s₀| := le_abs_self _
      linarith
  have hprod_int : ∀ j : Fin k,
      Integrable (fun s ↦ interEventTime s₀ s j) P := by
    intro j
    by_cases hj : j.1 = 0
    · have h_eq : (fun s : EuclideanSpace ℝ (Fin k) ↦ interEventTime s₀ s j) =
          (fun s ↦ s j - s₀) := by
        ext s; rw [interEventTime_def, dite_eq_left hj]
      exact h_eq ▸ (hint_coord j).sub (integrable_const s₀)
    · have h_eq : (fun s : EuclideanSpace ℝ (Fin k) ↦ interEventTime s₀ s j) =
          (fun s ↦ s j - s ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.2⟩) := by
        ext s; exact interEventTime_of_ne_zero s₀ s hj
      exact h_eq ▸ (hint_coord j).sub (hint_coord _)
  have hterm : ∀ j : Fin k,
      durationMean s₀ P * expectedRelInterval s₀ P j = ∫ s, interEventTime s₀ s j ∂P := by
    intro j
    have hIndj : IndepFun (fun s ↦ interEventTime s₀ s j / (lastEvent s - s₀))
        (fun s ↦ lastEvent s - s₀) P := hindep j
    have hind_int := ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral hIndj
      (integrable_relInterval hP j).aestronglyMeasurable hint_dur.aestronglyMeasurable
    have hae : (fun s ↦ (interEventTime s₀ s j / (lastEvent s - s₀)) * (lastEvent s - s₀)) =ᵐ[P]
        (fun s ↦ interEventTime s₀ s j) := by
      filter_upwards [hP.ae_lt_lastEvent] with s hlt
      exact div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'
    rw [mul_comm, durationMean_def, expectedRelInterval_def, ← hind_int, integral_congr_ae hae]
  have hsum_terms :
      durationMean s₀ P * ∑ j : Fin k, (if j ≤ i then expectedRelInterval s₀ P j else 0) =
        ∑ j : Fin k, if j ≤ i then ∫ s, interEventTime s₀ s j ∂P else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hji : j ≤ i
    · rw [ite_eq_left hji, ite_eq_left hji, hterm j]
    · rw [ite_eq_right hji, ite_eq_right hji, mul_zero]
  have htele : ∀ m (hm : m < k),
      (∑ j : Fin k, if j.1 ≤ m then ∫ s, interEventTime s₀ s j ∂P else 0) =
        ∫ s, (s ⟨m, hm⟩ - s₀) ∂P := by
    intro m hm
    induction m with
    | zero =>
      have hsingle : (∑ j : Fin k, if j.1 ≤ 0 then ∫ s, interEventTime s₀ s j ∂P else 0) =
          ∫ s, interEventTime s₀ s ⟨0, hm⟩ ∂P := by
        rw [Finset.sum_eq_single ⟨0, hm⟩]
        · simp
        · intro j _ hj
          by_cases hj0 : j.1 ≤ 0
          · exact (hj (Fin.ext (Nat.eq_zero_of_le_zero hj0))).elim
          · rw [ite_eq_right hj0]
        · simp
      rw [hsingle]
      refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
      dsimp only
      rw [interEventTime_def, dite_eq_left rfl]
    | succ m ih =>
      have hm' : m < k := Nat.lt_of_succ_lt hm
      have hsingle_succ : (∑ j : Fin k, if j = ⟨m + 1, hm⟩ then
          ∫ s, interEventTime s₀ s j ∂P else 0) = ∫ s, interEventTime s₀ s ⟨m + 1, hm⟩ ∂P := by
        rw [Finset.sum_eq_single ⟨m + 1, hm⟩]
        · simp
        · intro j _ hj; rw [ite_eq_right hj]
        · simp
      have hsplit : (∑ j : Fin k, if j.1 ≤ m + 1 then ∫ s, interEventTime s₀ s j ∂P else 0) =
          (∑ j : Fin k, if j.1 ≤ m then ∫ s, interEventTime s₀ s j ∂P else 0) +
            ∫ s, interEventTime s₀ s ⟨m + 1, hm⟩ ∂P := by
        rw [← hsingle_succ, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj1 : j.1 ≤ m + 1
        · rw [ite_eq_left hj1]
          by_cases hj : j.1 ≤ m
          · have hne : j ≠ ⟨m + 1, hm⟩ := fun h ↦ by
              have hval : j.1 = m + 1 := by simpa using congrArg Fin.val h
              omega
            rw [ite_eq_left hj, ite_eq_right hne, add_zero]
          · have heq : j = ⟨m + 1, hm⟩ := Fin.ext (by dsimp; omega)
            rw [ite_eq_right hj, ite_eq_left heq, zero_add]
        · have hj : ¬ j.1 ≤ m := by omega
          have hne : j ≠ ⟨m + 1, hm⟩ := fun h ↦ by
            have hval : j.1 = m + 1 := by simpa using congrArg Fin.val h
            omega
          rw [ite_eq_right hj1, ite_eq_right hj, ite_eq_right hne, add_zero]
      rw [hsplit, ih hm',
        ← integral_add (f := fun s : EuclideanSpace ℝ (Fin k) ↦ s ⟨m, hm'⟩ - s₀)
          ((hint_coord ⟨m, hm'⟩).sub (integrable_const s₀)) (hprod_int ⟨m + 1, hm⟩)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
      dsimp only
      have hne0 : (⟨m + 1, hm⟩ : Fin k).1 ≠ 0 := Nat.succ_ne_zero m
      rw [interEventTime_of_ne_zero s₀ s hne0]
      simp only [Nat.add_sub_cancel]
      ring
  have hle_iff : (∑ j : Fin k, if j ≤ i then ∫ s, interEventTime s₀ s j ∂P else 0) =
      ∑ j : Fin k, if j.1 ≤ i.1 then ∫ s, interEventTime s₀ s j ∂P else 0 := rfl
  rw [hsum_terms, hle_iff, htele i.1 i.2, integral_sub (hint_coord i) (integrable_const s₀),
    integral_const, probReal_univ, smul_eq_mul, one_mul]
  ring

/-- Bochner-integral form of `centralPoint_eq_integral_of_indep`: under independence of the
normalized inter-event increments and total duration, the central point equals the vector-valued
expectation `∫ s, s ∂P`. -/
theorem centralPoint_eq_bochnerIntegral_of_indep {k : ℕ} [NeZero k] {s₀ : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin k))} [IsProbabilityMeasure P]
    (hP : IsPointProcessDist s₀ P)
    (hindep : ∀ j : Fin k,
      IndepFun (fun s ↦ interEventTime s₀ s j / (lastEvent s - s₀))
        (fun s ↦ lastEvent s - s₀) P) :
    centralPoint s₀ P = ∫ s, s ∂P := by
  have hint_dur : Integrable (fun s ↦ lastEvent s - s₀) P :=
    hP.memLp_duration.integrable one_le_two
  have hint_id : Integrable (fun s : EuclideanSpace ℝ (Fin k) ↦ s) P := by
    refine Integrable.mono'
      (((integrable_const |s₀|).add hint_dur.norm).const_mul (Real.sqrt (k : ℝ)))
      continuous_id.aestronglyMeasurable ?_
    filter_upwards [hP.ae_mem_ordered] with s hs
    have hM_nn : 0 ≤ |s₀| + ‖lastEvent s - s₀‖ := add_nonneg (abs_nonneg _) (norm_nonneg _)
    have hcoord : ∀ j : Fin k, ‖s j‖ ≤ |s₀| + ‖lastEvent s - s₀‖ := by
      intro j
      obtain ⟨hlo, hhi⟩ := mem_Icc_lastEvent_of_mem_orderedEventSet hs j
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_le]
      refine ⟨?_, ?_⟩
      · have : -|s₀| ≤ s₀ := neg_abs_le s₀
        have : 0 ≤ |lastEvent s - s₀| := abs_nonneg _
        linarith
      · have : s₀ ≤ |s₀| := le_abs_self s₀
        have : lastEvent s - s₀ ≤ |lastEvent s - s₀| := le_abs_self _
        linarith
    change ‖s‖ ≤ Real.sqrt (k : ℝ) * (|s₀| + ‖lastEvent s - s₀‖)
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ j : Fin k, ‖s j‖ ^ 2 ≤ (k : ℝ) * (|s₀| + ‖lastEvent s - s₀‖) ^ 2 := by
      calc ∑ j : Fin k, ‖s j‖ ^ 2
          ≤ ∑ _ : Fin k, (|s₀| + ‖lastEvent s - s₀‖) ^ 2 :=
            Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hcoord j) 2
        _ = (k : ℝ) * (|s₀| + ‖lastEvent s - s₀‖) ^ 2 := by simp
    calc Real.sqrt (∑ j : Fin k, ‖s j‖ ^ 2)
        ≤ Real.sqrt ((k : ℝ) * (|s₀| + ‖lastEvent s - s₀‖) ^ 2) := Real.sqrt_le_sqrt hsum
      _ = Real.sqrt (k : ℝ) * Real.sqrt ((|s₀| + ‖lastEvent s - s₀‖) ^ 2) :=
          Real.sqrt_mul (Nat.cast_nonneg k) _
      _ = Real.sqrt (k : ℝ) * (|s₀| + ‖lastEvent s - s₀‖) := by rw [Real.sqrt_sq hM_nn]
  rw [centralPoint_eq_integral_of_indep hP hindep]
  ext i
  change ((EuclideanSpace.equiv (Fin k) ℝ) ((EuclideanSpace.equiv (Fin k) ℝ).symm
    fun m ↦ ∫ s, s m ∂P)) i = (EuclideanSpace.proj (𝕜 := ℝ) i) (∫ s, s ∂P)
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj (𝕜 := ℝ) i) hint_id

/-- Zero-origin specialization of the independence reduction: when the scaled event vector
`(lastEvent s)⁻¹ • s` is independent of the last event time `lastEvent s` under `P`, the central
point `centralPoint 0 P` equals the vector-valued expectation `∫ s, s ∂P`. -/
theorem centralPoint_eq_bochnerIntegral_of_indep_ratio_zero {k : ℕ} [NeZero k]
    {P : Measure (EuclideanSpace ℝ (Fin k))} [IsProbabilityMeasure P]
    (hP : IsPointProcessDist 0 P)
    (hindep : IndepFun (fun s : EuclideanSpace ℝ (Fin k) ↦ (lastEvent s)⁻¹ • s) lastEvent P) :
    centralPoint 0 P = ∫ s, s ∂P := by
  refine centralPoint_eq_bochnerIntegral_of_indep hP fun j ↦ ?_
  have hcomp := hindep.comp (measurable_interEventTime (0 : ℝ) j) measurable_id
  have hleft : (fun s : EuclideanSpace ℝ (Fin k) ↦
      interEventTime 0 ((lastEvent s)⁻¹ • s) j) =
      (fun s ↦ interEventTime 0 s j / (lastEvent s - 0)) := by
    ext s
    rw [sub_zero]
    by_cases hj : j.1 = 0
    · rw [interEventTime_def, dite_eq_left hj, interEventTime_def, dite_eq_left hj,
        PiLp.smul_apply, smul_eq_mul, sub_zero, sub_zero, div_eq_inv_mul]
    · rw [interEventTime_of_ne_zero 0 _ hj, interEventTime_of_ne_zero 0 _ hj,
        PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
        ← mul_sub, div_eq_inv_mul]
  have hright : (id ∘ lastEvent : EuclideanSpace ℝ (Fin k) → ℝ) =
      (fun s ↦ lastEvent s - 0) := by
    ext s; simp
  change IndepFun (fun s ↦ interEventTime 0 ((lastEvent s)⁻¹ • s) j) (id ∘ lastEvent) P at hcomp
  rwa [hleft, hright] at hcomp

/-- For a Homogeneous Poisson Process observed up to its first `k` events with i.i.d. `Exp(r)`
(`r > 0`) inter-arrival times starting from `s₀`, each normalized inter-event time is independent
of the last event time `S_k`, and the central point of `P.map S` equals the Bochner expectation
`∫ s, s ∂(P.map S)`. -/
theorem hpp_centralPoint_eq_bochnerIntegral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {k : ℕ} [NeZero k] (s₀ : ℝ) {r : ℝ} (hr : 0 < r)
    {U : Fin k → Ω → ℝ} (hindep : iIndepFun U P)
    (hlaw : ∀ i : Fin k, HasLaw (U i) (expMeasure r) P) :
    let S : Ω → EuclideanSpace ℝ (Fin k) := fun ω ↦
      (EuclideanSpace.equiv (Fin k) ℝ).symm fun i ↦
        s₀ + ∑ j : Fin k, if j ≤ i then U j ω else 0
    (∀ i : Fin k,
      IndepFun (fun ω ↦ interEventTime s₀ (S ω) i / (lastEvent (S ω) - s₀))
        (fun ω ↦ lastEvent (S ω)) P) ∧
    centralPoint s₀ (P.map S) = ∫ s, s ∂(P.map S) := by
  intro S
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  obtain ⟨_, _, hInd, _, _, _, hDist, _⟩ := hpp_interEvent_dirichlet_and_gamma s₀ hr hindep hlaw
  have hU_aemeas : ∀ i : Fin k, AEMeasurable (U i) P := fun i ↦ (hlaw i).aemeasurable
  have hS_aemeas : AEMeasurable S P := by
    refine (EuclideanSpace.equiv (Fin k) ℝ).symm.continuous.measurable.comp_aemeasurable
      (aemeasurable_pi_iff.mpr fun i ↦ ?_)
    refine aemeasurable_const.add
      (Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦ ?_)
    by_cases hji : j ≤ i
    · simpa [hji] using hU_aemeas j
    · simp [hji]
  have hS_inter : ∀ ω (i : Fin k), interEventTime s₀ (S ω) i = U i ω := by
    intro ω i
    have hev : ∀ idx : Fin k, S ω idx = s₀ + ∑ j : Fin k, if j ≤ idx then U j ω else 0 := by
      intro idx
      change ((EuclideanSpace.equiv (Fin k) ℝ) ((EuclideanSpace.equiv (Fin k) ℝ).symm fun m ↦
        s₀ + ∑ j : Fin k, if j ≤ m then U j ω else 0)) idx = _
      rw [ContinuousLinearEquiv.apply_symm_apply]
    by_cases hi : i.1 = 0
    · have hi0 : i = 0 := Fin.ext hi
      subst hi0
      rw [interEventTime_zero, hev 0]
      have hsum : (∑ j : Fin k, if j ≤ (0 : Fin k) then U j ω else 0) = U 0 ω := by
        rw [Finset.sum_eq_single 0]
        · simp
        · intro j _ hj
          have hnot : ¬ j ≤ (0 : Fin k) := fun hle ↦ hj (Fin.ext (Nat.eq_zero_of_le_zero hle))
          simp [hnot]
        · simp
      rw [hsum]; ring
    · rw [interEventTime_of_ne_zero s₀ _ hi]
      let p : Fin k := ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩
      rw [hev i, hev p]
      have hsum : (∑ j : Fin k, if j ≤ i then U j ω else 0) -
          (∑ j : Fin k, if j ≤ p then U j ω else 0) = U i ω := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
        · have hnot : ¬ i ≤ p := by change ¬ (i.1 ≤ i.1 - 1); omega
          simp [hnot]
        · intro j _ hj
          have hiff : j ≤ i ↔ j ≤ p := by
            change j.1 ≤ i.1 ↔ j.1 ≤ i.1 - 1
            have hne : j.1 ≠ i.1 := fun h ↦ hj (Fin.ext h)
            omega
          by_cases hjp : j ≤ p
          · simp [hjp, hiff.mpr hjp]
          · simp [hjp, mt hiff.mp hjp]
        · simp
      linarith
  have hS_dur : ∀ ω, lastEvent (S ω) - s₀ = ∑ i : Fin k, U i ω := by
    intro ω
    rw [← sum_interEventTime s₀ (S ω)]
    exact Finset.sum_congr rfl fun i _ ↦ hS_inter ω i
  have hcongr : ∀ i : Fin k,
      (fun ω ↦ (EuclideanSpace.proj (𝕜 := ℝ) i) (dirichletNormalize (fun j ↦ U j ω))) =
      (fun ω ↦ interEventTime s₀ (S ω) i / (lastEvent (S ω) - s₀)) := by
    intro i; ext ω
    rw [hS_inter ω i, hS_dur ω]
    simp [dirichletNormalize_apply]
  have hInd_dur : ∀ i : Fin k,
      IndepFun (fun ω ↦ interEventTime s₀ (S ω) i / (lastEvent (S ω) - s₀))
        (fun ω ↦ lastEvent (S ω) - s₀) P := by
    intro i
    have h1 := hInd.comp (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable measurable_id
    change IndepFun (fun ω ↦ (EuclideanSpace.proj (𝕜 := ℝ) i)
      (dirichletNormalize (fun j ↦ U j ω))) (fun ω ↦ lastEvent (S ω) - s₀) P at h1
    rwa [hcongr i] at h1
  have hInd_last : ∀ i : Fin k,
      IndepFun (fun ω ↦ interEventTime s₀ (S ω) i / (lastEvent (S ω) - s₀))
        (fun ω ↦ lastEvent (S ω)) P := by
    intro i
    have h1 := (hInd_dur i).comp measurable_id (measurable_add_const s₀)
    have hadd : ((fun x : ℝ ↦ x + s₀) ∘ fun ω ↦ lastEvent (S ω) - s₀) =
        fun ω ↦ lastEvent (S ω) := by
      ext ω; dsimp; ring
    change IndepFun (fun ω ↦ interEventTime s₀ (S ω) i / (lastEvent (S ω) - s₀))
      ((fun x : ℝ ↦ x + s₀) ∘ fun ω ↦ lastEvent (S ω) - s₀) P at h1
    rwa [hadd] at h1
  refine ⟨hInd_last, ?_⟩
  let _ : IsProbabilityMeasure (P.map S) :=
    (Measure.isProbabilityMeasure_map_iff hS_aemeas).mpr inferInstance
  refine centralPoint_eq_bochnerIntegral_of_indep hDist fun j ↦ ?_
  have hf : Measurable fun s : EuclideanSpace ℝ (Fin k) ↦
      interEventTime s₀ s j / (lastEvent s - s₀) :=
    (measurable_interEventTime s₀ j).div (measurable_lastEvent.sub measurable_const)
  have hg : Measurable fun s : EuclideanSpace ℝ (Fin k) ↦ lastEvent s - s₀ :=
    measurable_lastEvent.sub measurable_const
  rw [indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable,
    AEMeasurable.map_map_of_aemeasurable (hf.prodMk hg).aemeasurable hS_aemeas,
    AEMeasurable.map_map_of_aemeasurable hf.aemeasurable hS_aemeas,
    AEMeasurable.map_map_of_aemeasurable hg.aemeasurable hS_aemeas]
  exact (indepFun_iff_map_prod_eq_prod_map_map
    (hf.comp_aemeasurable hS_aemeas) (hg.comp_aemeasurable hS_aemeas)).mp (hInd_dur j)

end HPPSpecialization

end Papers.arxiv_2511_19375
