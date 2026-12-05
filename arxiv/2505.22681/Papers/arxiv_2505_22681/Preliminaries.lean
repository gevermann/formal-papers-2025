module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bekir Danış, "General contractions in new
   type perturbed metric spaces", arXiv:2505.22681 (v1), https://arxiv.org/abs/2505.22681v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_22681.Defs
public import Papers.arxiv_2505_22681.MainResults

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Preliminary Fixed Point Theorems in New Type Perturbed Metric Spaces

Formalizes the two preliminary fixed point theorems stated in Section 1 of Bekir Danış,
*"General contractions in new type perturbed metric spaces"* (`arXiv:2505.22681v1`):
Danış's Banach contraction principle in complete new type perturbed metric spaces and
Kannan's classical fixed point theorem in complete metric spaces.

## Main declarations

- `Papers.arxiv_2505_22681.newTypePerturbedBanach_existsUnique_fixedPoint`: Banach's fixed
  point theorem in a complete new type perturbed metric space for a $d$-continuous mapping
  satisfying $D(Tx, Ty) \le \alpha D(x, y)$ with $\alpha \in (0, 1)$.
- `Papers.arxiv_2505_22681.kannan_existsUnique_fixedPoint`: Kannan's fixed point theorem
  in a nonempty complete metric space for a mapping satisfying
  $d(Tx, Ty) \le \alpha (d(x, Tx) + d(y, Ty))$ with $0 \le \alpha < 1 / 2$.

## Source correspondence

- `tex.tex` (`arXiv:2505.22681v1`):
  - Section 1, Theorem 1.4 (`tex.tex:78-84`):
    `newTypePerturbedBanach_existsUnique_fixedPoint`.
  - Section 1, Theorem 1.5 (`tex.tex:87-91`):
    `kannan_existsUnique_fixedPoint`.

## Formalization Notes

None for Section 1.
-/

public section

open Filter
open scoped Topology

namespace Papers.arxiv_2505_22681

/-! ### Preliminary Fixed Point Theorems (Section 1, Theorems 1.4 and 1.5) -/

section Preliminaries

/-- **Theorem 1.4** (`tex.tex:78-84`): if $(X, D, P)$ is a complete new type perturbed metric
space and $T : X \to X$ is a new type perturbed continuous map satisfying
$D(Tx, Ty) \le \alpha D(x, y)$ for all $x, y \in X$ with $\alpha \in (0, 1)$, then $T$ admits
a unique fixed point. -/
theorem newTypePerturbedBanach_existsUnique_fixedPoint
    {X : Type*} {D P : X → X → ℝ}
    (h : IsNewTypePerturbedMetric D P) (hcomp : IsNewTypePerturbedComplete h)
    {T : X → X} (hcont : IsNewTypePerturbedContinuous h T)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hT : ∀ x y : X, D (T x) (T y) ≤ α * D x y) :
    ∃! xStar : X, T xStar = xStar := by
  obtain ⟨x₀⟩ := h.nonempty
  obtain ⟨c, hc, hP⟩ := h.exists_lower_bound
  have hD_iter : ∀ n : ℕ, D (T^[n] x₀) (T^[n + 1] x₀) ≤ α ^ n * D x₀ (T x₀) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      have h1 : T^[k + 1] x₀ = T (T^[k] x₀) := Function.iterate_succ_apply' T k x₀
      have h2 : T^[k + 2] x₀ = T (T (T^[k] x₀)) := by
        rw [Function.iterate_succ_apply' T (k + 1) x₀, h1]
      rw [h1, h2]
      calc D (T (T^[k] x₀)) (T (T (T^[k] x₀)))
          ≤ α * D (T^[k] x₀) (T (T^[k] x₀)) := hT _ _
        _ = α * D (T^[k] x₀) (T^[k + 1] x₀) := by rw [← h1]
        _ ≤ α * (α ^ k * D x₀ (T x₀)) := mul_le_mul_of_nonneg_left ih hα₀.le
        _ = α ^ (k + 1) * D x₀ (T x₀) := by ring
  let m : MetricSpace X := h.metricSpace
  have hdist_iter : ∀ n : ℕ, m.dist (T^[n] x₀) (T^[n + 1] x₀) ≤ (D x₀ (T x₀) / c) * α ^ n := by
    intro n
    calc m.dist (T^[n] x₀) (T^[n + 1] x₀)
        ≤ D (T^[n] x₀) (T^[n + 1] x₀) / c := h.dist_le_div hc hP _ _
      _ ≤ (α ^ n * D x₀ (T x₀)) / c := div_le_div_of_nonneg_right (hD_iter n) hc.le
      _ = (D x₀ (T x₀) / c) * α ^ n := by ring
  have hcauchy : @CauchySeq X ℕ m.toUniformSpace _ (fun n ↦ T^[n] x₀) := by
    refine @cauchySeq_of_le_geometric X m.toPseudoMetricSpace α (D x₀ (T x₀) / c)
      (fun n ↦ T^[n] x₀) hα₁ fun n ↦ ?_
    simpa only [Function.iterate_succ_apply' T n x₀] using hdist_iter n
  have hcomp' : @CompleteSpace X m.toUniformSpace := (isNewTypePerturbedComplete_iff h).mp hcomp
  have hcont' : @Continuous X X
      m.toUniformSpace.toTopologicalSpace m.toUniformSpace.toTopologicalSpace T :=
    (isNewTypePerturbedContinuous_iff h T).mp hcont
  obtain ⟨xStar, hxStar⟩ := @cauchySeq_tendsto_of_complete X ℕ m.toUniformSpace _ hcomp' _ hcauchy
  have hT_tendsto : Tendsto (fun n ↦ T (T^[n] x₀)) atTop
      (@nhds X m.toUniformSpace.toTopologicalSpace (T xStar)) :=
    hcont'.continuousAt.tendsto.comp hxStar
  have hsucc_tendsto : Tendsto (fun n ↦ T^[n + 1] x₀) atTop
      (@nhds X m.toUniformSpace.toTopologicalSpace xStar) :=
    (tendsto_add_atTop_iff_nat 1).mpr hxStar
  have hfix : T xStar = xStar := by
    have h1 : Tendsto (fun n ↦ T^[n + 1] x₀) atTop
        (@nhds X m.toUniformSpace.toTopologicalSpace (T xStar)) := by
      simpa only [Function.iterate_succ_apply' T] using hT_tendsto
    refine m.eq_of_dist_eq_zero (le_antisymm ?_ (@dist_nonneg X m.toPseudoMetricSpace _ _))
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hε2 : 0 < ε / 2 := half_pos hε
    obtain ⟨N₁, hN₁⟩ :=
      (@Metric.tendsto_atTop X ℕ m.toPseudoMetricSpace _ _ _ _).mp h1 (ε / 2) hε2
    obtain ⟨N₂, hN₂⟩ :=
      (@Metric.tendsto_atTop X ℕ m.toPseudoMetricSpace _ _ _ _).mp hsucc_tendsto (ε / 2) hε2
    let N := max N₁ N₂
    have htri := @dist_triangle X m.toPseudoMetricSpace (T xStar) (T^[N + 1] x₀) xStar
    have hd1 : m.dist (T xStar) (T^[N + 1] x₀) < ε / 2 := by
      rw [@dist_comm X m.toPseudoMetricSpace]
      exact hN₁ N (le_max_left _ _)
    have hd2 : m.dist (T^[N + 1] x₀) xStar < ε / 2 := hN₂ N (le_max_right _ _)
    linarith
  refine ⟨xStar, hfix, fun y hy ↦ ?_⟩
  have hle : D y xStar ≤ α * D y xStar := by
    simpa [hy, hfix] using hT y xStar
  have hzero : D y xStar = 0 := by
    have hnonneg : 0 ≤ D y xStar := h.D_nonneg y xStar
    nlinarith
  exact (h.D_eq_zero_iff y xStar).mp hzero

/-- **Theorem 1.5** (Kannan's Fixed Point Theorem, `tex.tex:87-91`): let $(X, d)$ be a
nonempty complete metric space and $T : X \to X$ a mapping satisfying
$d(Tx, Ty) \le \alpha (d(x, Tx) + d(y, Ty))$ for all $x, y \in X$ where $0 \le \alpha < 1 / 2$.
Then $T$ has a unique fixed point. -/
theorem kannan_existsUnique_fixedPoint
    {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {T : X → X} {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1 / 2)
    (hT : ∀ x y : X, dist (T x) (T y) ≤ α * (dist x (T x) + dist y (T y))) :
    ∃! xStar : X, T xStar = xStar := by
  let P : X → X → ℝ := fun _ _ ↦ 1
  let h : IsNewTypePerturbedMetric (fun x y ↦ P x y * dist x y) P :=
    IsNewTypePerturbedMetric.ofMetricSpace
      (m := (inferInstance : MetricSpace X)) zero_lt_one (fun _ _ ↦ le_rfl)
  have hm : h.metricSpace = (inferInstance : MetricSpace X) :=
    IsNewTypePerturbedMetric.metricSpace_ofMetricSpace
      (m := (inferInstance : MetricSpace X)) zero_lt_one (fun _ _ ↦ le_rfl)
  have hcomp : IsNewTypePerturbedComplete h := by
    rw [isNewTypePerturbedComplete_iff h, hm]
    infer_instance
  have hK : IsNewTypePerturbedKannan (fun x y ↦ P x y * dist x y) α T :=
    isNewTypePerturbedKannan_iff.mpr ⟨hα₀, hα₁, fun x y ↦ by simpa [P] using hT x y⟩
  have hDcont : ∀ y : X, @Continuous X ℝ
      h.metricSpace.toUniformSpace.toTopologicalSpace _ (fun x ↦ P x y * dist x y) := by
    intro y
    rw [hm]
    simpa [P] using (continuous_id.dist continuous_const)
  exact newTypePerturbedKannan_existsUnique_fixedPoint h hcomp hK hDcont

end Preliminaries

end Papers.arxiv_2505_22681
