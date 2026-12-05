module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Huber, Rolf Clackdoyle, Laurent
   Desbat, "Determination of Range Conditions for General Projection Pair Operators",
   arXiv:2510.07480 (v1), https://arxiv.org/abs/2510.07480, DOI:
   https://doi.org/10.1088/1361-6420/ae4c03. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_07480.FanbeamHalfPlane
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Real-Analytic Non-Separability for Exponential Fanbeam Projections (`arxiv-2510.07480`)

Real-analytic cross-difference non-separability for exponential fanbeam projections on
$\mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`), formalized under standard Lean axioms inside
`namespace Papers.arxiv_2510_07480`:
- Quadruple ray-angle domain `fanbeamQuadDomain`, its openness, convexity, nonemptiness, and
  connectedness (`isOpen_fanbeamQuadDomain`, `convex_fanbeamQuadDomain`,
  `nonempty_fanbeamQuadDomain`, `isConnected_fanbeamQuadDomain`).
- Strict negativity of all four ray-pair denominators
  `inner_perpUnit2_lt_zero_of_mem_fanbeamQuadDomain`.
- Mixed second-difference function `expFanbeamCrossDiff`, real-analyticity
  `analyticOnNhd_expFanbeamCrossDiff`, continuity `continuousOn_expFanbeamCrossDiff`, explicit
  nonvanishing counterexample `expFanbeamCrossDiff_counterexample_ne_zero` at
  `fanbeamCounterexampleTuple`, and almost-everywhere non-vanishing
  `not_ae_eq_zero_expFanbeamCrossDiff`.

## Main declarations
- `Papers.arxiv_2510_07480.fanbeamQuadDomain`,
  `Papers.arxiv_2510_07480.fanbeamCounterexampleTuple`,
  `Papers.arxiv_2510_07480.expFanbeamCrossDiff`,
  `Papers.arxiv_2510_07480.analyticOnNhd_expFanbeamCrossDiff`,
  `Papers.arxiv_2510_07480.expFanbeamCrossDiff_counterexample_ne_zero`,
  `Papers.arxiv_2510_07480.not_ae_eq_zero_expFanbeamCrossDiff`.

## Source correspondence
From `Determination_Range_conditions.tex`
(`\label{equ_proof_non_separable3}`, `\label{equ_no_fanbeam_counterexample_r}`):
`fanbeamQuadDomain`, `expFanbeamCrossDiff`, `analyticOnNhd_expFanbeamCrossDiff`,
`fanbeamCounterexampleTuple`, `expFanbeamCrossDiff_counterexample`,
`expFanbeamCrossDiff_counterexample_ne_zero`, `not_ae_eq_zero_expFanbeamCrossDiff`.

## Formalization Notes
Following `\label{equ_no_fanbeam_counterexample_r}`, the source omits $1/2$ when simplifying
$\frac{(\sqrt{2} - \sqrt{3})/2}{-(\sqrt{6} + \sqrt{2})/4} = \frac{2 + 3\sqrt{2} - 2\sqrt{3} -
\sqrt{6}}{2}$, writing $(-8 - \sqrt{2} + 4\sqrt{3} + \sqrt{6})\,\omega\,\|\Delta_\lambda\|$ instead
of $\frac{-8 - \sqrt{2} + 4\sqrt{3} + \sqrt{6}}{2}\,\omega\,\|\Delta_\lambda\|$. Since $-8 -
\sqrt{2} + 4\sqrt{3} + \sqrt{6} < 0$, nonvanishing is unaffected.
-/

public section

namespace Papers.arxiv_2510_07480

open MeasureTheory InnerProductSpace TopologicalSpace Set
open scoped Topology

/-! ### 4. Real-Analytic Non-Separability -/

section NonSeparability

/-- Open connected quadruple angle domain $\widetilde{\Upsilon}(\theta_0)$ of tuples
$((r_1, \tilde{r}_1), (r_2, \tilde{r}_2))$ in $(\theta_0 + \pi/2, \theta_0 + 3\pi/2)^4$ with
$r_2, \tilde{r}_2 < r_1, \tilde{r}_1$. -/
def fanbeamQuadDomain (θ₀ : ℝ) : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
  {q | q.1.1 ∈ Set.Ioo (θ₀ + Real.pi / 2) (θ₀ + 3 * Real.pi / 2) ∧
    q.1.2 ∈ Set.Ioo (θ₀ + Real.pi / 2) (θ₀ + 3 * Real.pi / 2) ∧
    q.2.1 ∈ Set.Ioo (θ₀ + Real.pi / 2) (θ₀ + 3 * Real.pi / 2) ∧
    q.2.2 ∈ Set.Ioo (θ₀ + Real.pi / 2) (θ₀ + 3 * Real.pi / 2) ∧
    q.2.1 < q.1.1 ∧ q.2.2 < q.1.1 ∧ q.2.1 < q.1.2 ∧ q.2.2 < q.1.2}

lemma fanbeamQuadDomain_def (θ₀ : ℝ) : fanbeamQuadDomain θ₀ =
    {q | q.1.1 ∈ Set.Ioo (θ₀ + Real.pi / 2) (θ₀ + 3 * Real.pi / 2) ∧
      q.1.2 ∈ Set.Ioo (θ₀ + Real.pi / 2) (θ₀ + 3 * Real.pi / 2) ∧
      q.2.1 ∈ Set.Ioo (θ₀ + Real.pi / 2) (θ₀ + 3 * Real.pi / 2) ∧
      q.2.2 ∈ Set.Ioo (θ₀ + Real.pi / 2) (θ₀ + 3 * Real.pi / 2) ∧
      q.2.1 < q.1.1 ∧ q.2.2 < q.1.1 ∧ q.2.1 < q.1.2 ∧ q.2.2 < q.1.2} := by
  unfold fanbeamQuadDomain; rfl

@[simp, grind =] theorem mem_fanbeamQuadDomain_iff {θ₀ : ℝ} {q : (ℝ × ℝ) × (ℝ × ℝ)} :
    q ∈ fanbeamQuadDomain θ₀ ↔
      q.1.1 ∈ Set.Ioo (θ₀ + Real.pi / 2) (θ₀ + 3 * Real.pi / 2) ∧
        q.1.2 ∈ Set.Ioo (θ₀ + Real.pi / 2) (θ₀ + 3 * Real.pi / 2) ∧
        q.2.1 ∈ Set.Ioo (θ₀ + Real.pi / 2) (θ₀ + 3 * Real.pi / 2) ∧
        q.2.2 ∈ Set.Ioo (θ₀ + Real.pi / 2) (θ₀ + 3 * Real.pi / 2) ∧
        q.2.1 < q.1.1 ∧ q.2.2 < q.1.1 ∧ q.2.1 < q.1.2 ∧ q.2.2 < q.1.2 := by
  rw [fanbeamQuadDomain_def]; rfl

/-- `fanbeamQuadDomain θ₀` is open. -/
theorem isOpen_fanbeamQuadDomain (θ₀ : ℝ) : IsOpen (fanbeamQuadDomain θ₀) := by
  rw [fanbeamQuadDomain_def]
  have hIoo : IsOpen (Set.Ioo (θ₀ + Real.pi / 2) (θ₀ + 3 * Real.pi / 2)) := isOpen_Ioo
  exact (hIoo.preimage (continuous_fst.comp continuous_fst)).inter <|
    (hIoo.preimage (continuous_snd.comp continuous_fst)).inter <|
    (hIoo.preimage (continuous_fst.comp continuous_snd)).inter <|
    (hIoo.preimage (continuous_snd.comp continuous_snd)).inter <|
    (isOpen_lt (continuous_fst.comp continuous_snd) (continuous_fst.comp continuous_fst)).inter <|
    (isOpen_lt (continuous_snd.comp continuous_snd) (continuous_fst.comp continuous_fst)).inter <|
    (isOpen_lt (continuous_fst.comp continuous_snd) (continuous_snd.comp continuous_fst)).inter <|
    isOpen_lt (continuous_snd.comp continuous_snd) (continuous_snd.comp continuous_fst)

private lemma convex_lt_comb {a b u₁ v₁ u₂ v₂ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (h1 : u₁ < v₁) (h2 : u₂ < v₂) : a * u₁ + b * u₂ < a * v₁ + b * v₂ := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simpa [show b = 1 by linarith] using h2
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h1 ha_pos)
      (mul_le_mul_of_nonneg_left h2.le hb)

/-- `fanbeamQuadDomain θ₀` is convex. -/
theorem convex_fanbeamQuadDomain (θ₀ : ℝ) : Convex ℝ (fanbeamQuadDomain θ₀) := by
  intro x hx y hy a b ha hb hab
  rw [mem_fanbeamQuadDomain_iff] at hx hy ⊢
  have hc : Convex ℝ (Set.Ioo (θ₀ + Real.pi / 2) (θ₀ + 3 * Real.pi / 2)) := convex_Ioo _ _
  exact ⟨hc hx.1 hy.1 ha hb hab, hc hx.2.1 hy.2.1 ha hb hab, hc hx.2.2.1 hy.2.2.1 ha hb hab,
    hc hx.2.2.2.1 hy.2.2.2.1 ha hb hab,
    convex_lt_comb ha hb hab hx.2.2.2.2.1 hy.2.2.2.2.1,
    convex_lt_comb ha hb hab hx.2.2.2.2.2.1 hy.2.2.2.2.2.1,
    convex_lt_comb ha hb hab hx.2.2.2.2.2.2.1 hy.2.2.2.2.2.2.1,
    convex_lt_comb ha hb hab hx.2.2.2.2.2.2.2 hy.2.2.2.2.2.2.2⟩

/-- Counterexample angle quadruple
$((\theta_0 + \pi + \pi/4, \theta_0 + \pi + \pi/6), (\theta_0 + \pi, \theta_0 + \pi - \pi/6))$. -/
noncomputable def fanbeamCounterexampleTuple (θ₀ : ℝ) : (ℝ × ℝ) × (ℝ × ℝ) :=
  ((θ₀ + Real.pi + Real.pi / 4, θ₀ + Real.pi + Real.pi / 6),
    (θ₀ + Real.pi, θ₀ + Real.pi - Real.pi / 6))

lemma fanbeamCounterexampleTuple_def (θ₀ : ℝ) : fanbeamCounterexampleTuple θ₀ =
    ((θ₀ + Real.pi + Real.pi / 4, θ₀ + Real.pi + Real.pi / 6),
      (θ₀ + Real.pi, θ₀ + Real.pi - Real.pi / 6)) := by
  unfold fanbeamCounterexampleTuple; rfl

/-- `fanbeamCounterexampleTuple θ₀` belongs to `fanbeamQuadDomain θ₀`. -/
theorem fanbeamCounterexampleTuple_mem_quadDomain (θ₀ : ℝ) :
    fanbeamCounterexampleTuple θ₀ ∈ fanbeamQuadDomain θ₀ := by
  rw [fanbeamCounterexampleTuple_def, mem_fanbeamQuadDomain_iff]
  have hpi := Real.pi_pos
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩, by linarith, by linarith, by linarith, by linarith⟩

/-- `fanbeamQuadDomain θ₀` is nonempty. -/
theorem nonempty_fanbeamQuadDomain (θ₀ : ℝ) : (fanbeamQuadDomain θ₀).Nonempty :=
  ⟨fanbeamCounterexampleTuple θ₀, fanbeamCounterexampleTuple_mem_quadDomain θ₀⟩

/-- `fanbeamQuadDomain θ₀` is connected. -/
theorem isConnected_fanbeamQuadDomain (θ₀ : ℝ) : IsConnected (fanbeamQuadDomain θ₀) :=
  ⟨nonempty_fanbeamQuadDomain θ₀, (convex_fanbeamQuadDomain θ₀).isPreconnected⟩

private lemma inner_perpUnit2_lt_zero_of_Ioo_lt {θ₀ r₁ r₂ : ℝ}
    (hr₁ : r₁ ∈ Set.Ioo (θ₀ + Real.pi / 2) (θ₀ + 3 * Real.pi / 2))
    (hr₂ : r₂ ∈ Set.Ioo (θ₀ + Real.pi / 2) (θ₀ + 3 * Real.pi / 2)) (hlt : r₂ < r₁) :
    ⟪perpUnit2 (unitCircleMap r₁).1, (unitCircleMap r₂).1⟫_ℝ < 0 := by
  rw [inner_perpUnit2_unitCircleMap_eq_sin, show r₂ - r₁ = -(r₁ - r₂) by ring, Real.sin_neg,
    neg_lt_zero]
  exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hr₁.2, hr₂.1])

/-- All four ray-pair denominators are strictly negative on `fanbeamQuadDomain θ₀`. -/
theorem inner_perpUnit2_lt_zero_of_mem_fanbeamQuadDomain {θ₀ : ℝ} {q : (ℝ × ℝ) × (ℝ × ℝ)}
    (hq : q ∈ fanbeamQuadDomain θ₀) :
    ⟪perpUnit2 (unitCircleMap q.1.1).1, (unitCircleMap q.2.1).1⟫_ℝ < 0 ∧
      ⟪perpUnit2 (unitCircleMap q.1.2).1, (unitCircleMap q.2.1).1⟫_ℝ < 0 ∧
      ⟪perpUnit2 (unitCircleMap q.1.1).1, (unitCircleMap q.2.2).1⟫_ℝ < 0 ∧
      ⟪perpUnit2 (unitCircleMap q.1.2).1, (unitCircleMap q.2.2).1⟫_ℝ < 0 := by
  rw [mem_fanbeamQuadDomain_iff] at hq
  exact ⟨inner_perpUnit2_lt_zero_of_Ioo_lt hq.1 hq.2.2.1 hq.2.2.2.2.1,
    inner_perpUnit2_lt_zero_of_Ioo_lt hq.2.1 hq.2.2.1 hq.2.2.2.2.2.2.1,
    inner_perpUnit2_lt_zero_of_Ioo_lt hq.1 hq.2.2.2.1 hq.2.2.2.2.2.1,
    inner_perpUnit2_lt_zero_of_Ioo_lt hq.2.1 hq.2.2.2.1 hq.2.2.2.2.2.2.2⟩

/-- Mixed second-difference function $G(r_1, \tilde{r}_1, r_2, \tilde{r}_2)$ measuring the failure
of additive separability of the logarithmic exponential-fanbeam kernel ratio. -/
noncomputable def expFanbeamCrossDiff (ω : ℝ) (Δ : EuclideanSpace ℝ (Fin 2))
    (q : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  ω * ⟪(⟪perpUnit2 (unitCircleMap q.1.1).1, (unitCircleMap q.2.1).1⟫_ℝ)⁻¹ •
        (perpUnit2 (unitCircleMap q.1.1).1 - perpUnit2 (unitCircleMap q.2.1).1) -
      (⟪perpUnit2 (unitCircleMap q.1.2).1, (unitCircleMap q.2.1).1⟫_ℝ)⁻¹ •
        (perpUnit2 (unitCircleMap q.1.2).1 - perpUnit2 (unitCircleMap q.2.1).1) -
      (⟪perpUnit2 (unitCircleMap q.1.1).1, (unitCircleMap q.2.2).1⟫_ℝ)⁻¹ •
        (perpUnit2 (unitCircleMap q.1.1).1 - perpUnit2 (unitCircleMap q.2.2).1) +
      (⟪perpUnit2 (unitCircleMap q.1.2).1, (unitCircleMap q.2.2).1⟫_ℝ)⁻¹ •
        (perpUnit2 (unitCircleMap q.1.2).1 - perpUnit2 (unitCircleMap q.2.2).1), Δ⟫_ℝ

lemma expFanbeamCrossDiff_def (ω : ℝ) (Δ : EuclideanSpace ℝ (Fin 2)) :
    expFanbeamCrossDiff ω Δ = fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦
      ω * ⟪(⟪perpUnit2 (unitCircleMap q.1.1).1, (unitCircleMap q.2.1).1⟫_ℝ)⁻¹ •
            (perpUnit2 (unitCircleMap q.1.1).1 - perpUnit2 (unitCircleMap q.2.1).1) -
          (⟪perpUnit2 (unitCircleMap q.1.2).1, (unitCircleMap q.2.1).1⟫_ℝ)⁻¹ •
            (perpUnit2 (unitCircleMap q.1.2).1 - perpUnit2 (unitCircleMap q.2.1).1) -
          (⟪perpUnit2 (unitCircleMap q.1.1).1, (unitCircleMap q.2.2).1⟫_ℝ)⁻¹ •
            (perpUnit2 (unitCircleMap q.1.1).1 - perpUnit2 (unitCircleMap q.2.2).1) +
          (⟪perpUnit2 (unitCircleMap q.1.2).1, (unitCircleMap q.2.2).1⟫_ℝ)⁻¹ •
            (perpUnit2 (unitCircleMap q.1.2).1 - perpUnit2 (unitCircleMap q.2.2).1), Δ⟫_ℝ := by
  unfold expFanbeamCrossDiff; rfl

@[simp, grind =] theorem expFanbeamCrossDiff_apply (ω : ℝ) (Δ : EuclideanSpace ℝ (Fin 2))
    (q : (ℝ × ℝ) × (ℝ × ℝ)) : expFanbeamCrossDiff ω Δ q =
      ω * ⟪(⟪perpUnit2 (unitCircleMap q.1.1).1, (unitCircleMap q.2.1).1⟫_ℝ)⁻¹ •
            (perpUnit2 (unitCircleMap q.1.1).1 - perpUnit2 (unitCircleMap q.2.1).1) -
          (⟪perpUnit2 (unitCircleMap q.1.2).1, (unitCircleMap q.2.1).1⟫_ℝ)⁻¹ •
            (perpUnit2 (unitCircleMap q.1.2).1 - perpUnit2 (unitCircleMap q.2.1).1) -
          (⟪perpUnit2 (unitCircleMap q.1.1).1, (unitCircleMap q.2.2).1⟫_ℝ)⁻¹ •
            (perpUnit2 (unitCircleMap q.1.1).1 - perpUnit2 (unitCircleMap q.2.2).1) +
          (⟪perpUnit2 (unitCircleMap q.1.2).1, (unitCircleMap q.2.2).1⟫_ℝ)⁻¹ •
            (perpUnit2 (unitCircleMap q.1.2).1 - perpUnit2 (unitCircleMap q.2.2).1), Δ⟫_ℝ := by
  rw [expFanbeamCrossDiff_def]

private lemma contDiff_inner_pair {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {u v : α → EuclideanSpace ℝ (Fin 2)} (hu : ContDiff ℝ ⊤ u) (hv : ContDiff ℝ ⊤ v) :
    ContDiff ℝ ⊤ (fun x ↦ ⟪u x, v x⟫_ℝ) :=
  (innerSL ℝ).isBoundedBilinearMap.contDiff.comp (hu.prodMk hv)

private lemma contDiffOn_fanbeamTerm {θ₀ : ℝ} {f g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ}
    (hf : ContDiff ℝ ⊤ f) (hg : ContDiff ℝ ⊤ g)
    (hne : ∀ q ∈ fanbeamQuadDomain θ₀,
      ⟪perpUnit2 (unitCircleMap (f q)).1, (unitCircleMap (g q)).1⟫_ℝ ≠ 0) :
    ContDiffOn ℝ ⊤
      (fun q ↦ (⟪perpUnit2 (unitCircleMap (f q)).1, (unitCircleMap (g q)).1⟫_ℝ)⁻¹ •
        (perpUnit2 (unitCircleMap (f q)).1 - perpUnit2 (unitCircleMap (g q)).1))
      (fanbeamQuadDomain θ₀) := by
  have hpf := contDiff_perpUnit2.comp (contDiff_unitCircleMap_val.comp hf)
  have hug := contDiff_unitCircleMap_val.comp hg
  exact ((contDiff_inner_pair hpf hug).contDiffOn.inv hne).smul
    (hpf.sub (contDiff_perpUnit2.comp hug)).contDiffOn

private lemma contDiffOn_expFanbeamCrossDiff (ω : ℝ) (Δ : EuclideanSpace ℝ (Fin 2)) (θ₀ : ℝ) :
    ContDiffOn ℝ ⊤ (expFanbeamCrossDiff ω Δ) (fanbeamQuadDomain θ₀) := by
  rw [expFanbeamCrossDiff_def]
  have ht1 := contDiffOn_fanbeamTerm (θ₀ := θ₀) (contDiff_fst.comp contDiff_fst)
    (contDiff_fst.comp contDiff_snd) fun _ hq ↦
      (inner_perpUnit2_lt_zero_of_mem_fanbeamQuadDomain hq).1.ne
  have ht2 := contDiffOn_fanbeamTerm (θ₀ := θ₀) (contDiff_snd.comp contDiff_fst)
    (contDiff_fst.comp contDiff_snd) fun _ hq ↦
      (inner_perpUnit2_lt_zero_of_mem_fanbeamQuadDomain hq).2.1.ne
  have ht3 := contDiffOn_fanbeamTerm (θ₀ := θ₀) (contDiff_fst.comp contDiff_fst)
    (contDiff_snd.comp contDiff_snd) fun _ hq ↦
      (inner_perpUnit2_lt_zero_of_mem_fanbeamQuadDomain hq).2.2.1.ne
  have ht4 := contDiffOn_fanbeamTerm (θ₀ := θ₀) (contDiff_snd.comp contDiff_fst)
    (contDiff_snd.comp contDiff_snd) fun _ hq ↦
      (inner_perpUnit2_lt_zero_of_mem_fanbeamQuadDomain hq).2.2.2.ne
  have hlin : ContDiffOn ℝ ⊤
      (fun q ↦ ⟪(⟪perpUnit2 (unitCircleMap q.1.1).1, (unitCircleMap q.2.1).1⟫_ℝ)⁻¹ •
          (perpUnit2 (unitCircleMap q.1.1).1 - perpUnit2 (unitCircleMap q.2.1).1) -
        (⟪perpUnit2 (unitCircleMap q.1.2).1, (unitCircleMap q.2.1).1⟫_ℝ)⁻¹ •
          (perpUnit2 (unitCircleMap q.1.2).1 - perpUnit2 (unitCircleMap q.2.1).1) -
        (⟪perpUnit2 (unitCircleMap q.1.1).1, (unitCircleMap q.2.2).1⟫_ℝ)⁻¹ •
          (perpUnit2 (unitCircleMap q.1.1).1 - perpUnit2 (unitCircleMap q.2.2).1) +
        (⟪perpUnit2 (unitCircleMap q.1.2).1, (unitCircleMap q.2.2).1⟫_ℝ)⁻¹ •
          (perpUnit2 (unitCircleMap q.1.2).1 - perpUnit2 (unitCircleMap q.2.2).1), Δ⟫_ℝ)
      (fanbeamQuadDomain θ₀) := by
    convert (innerSL ℝ Δ).contDiff.comp_contDiffOn (((ht1.sub ht2).sub ht3).add ht4) using 2
    exact real_inner_comm _ _
  exact (contDiffOn_const (c := ω)).mul hlin

/-- `expFanbeamCrossDiff ω Δ` is real-analytic (`AnalyticOnNhd ℝ`) on `fanbeamQuadDomain θ₀`. -/
theorem analyticOnNhd_expFanbeamCrossDiff (ω : ℝ) (Δ : EuclideanSpace ℝ (Fin 2)) (θ₀ : ℝ) :
    AnalyticOnNhd ℝ (expFanbeamCrossDiff ω Δ) (fanbeamQuadDomain θ₀) := fun q hq ↦
  ((contDiffOn_expFanbeamCrossDiff ω Δ θ₀ q hq).contDiffAt
    ((isOpen_fanbeamQuadDomain θ₀).mem_nhds hq)).analyticAt

/-- `expFanbeamCrossDiff ω Δ` is continuous on `fanbeamQuadDomain θ₀`. -/
theorem continuousOn_expFanbeamCrossDiff (ω : ℝ) (Δ : EuclideanSpace ℝ (Fin 2)) (θ₀ : ℝ) :
    ContinuousOn (expFanbeamCrossDiff ω Δ) (fanbeamQuadDomain θ₀) :=
  (contDiffOn_expFanbeamCrossDiff ω Δ θ₀).continuousOn

private lemma inner_fanbeamTerm_neg_perpUnit2 (r₁ r₂ θ₀ : ℝ) :
    ⟪(⟪perpUnit2 (unitCircleMap r₁).1, (unitCircleMap r₂).1⟫_ℝ)⁻¹ •
        (perpUnit2 (unitCircleMap r₁).1 - perpUnit2 (unitCircleMap r₂).1),
      -perpUnit2 (unitCircleMap θ₀).1⟫_ℝ =
      (Real.cos (r₂ - θ₀) - Real.cos (r₁ - θ₀)) / Real.sin (r₂ - r₁) := by
  rw [inner_neg_right, inner_smul_left, RCLike.conj_to_real, inner_sub_left,
    inner_perpUnit2_perpUnit2, inner_perpUnit2_perpUnit2, inner_unitCircleMap_eq_cos,
    inner_unitCircleMap_eq_cos, inner_perpUnit2_unitCircleMap_eq_sin]; ring

/-- Exact closed-form evaluation of `expFanbeamCrossDiff ω (lam₂ - lam₁)` at
`fanbeamCounterexampleTuple (fanbeamBaseAngle lam₁ lam₂)` for $\lambda_1 \ne \lambda_2$. -/
theorem expFanbeamCrossDiff_counterexample (ω : ℝ) {lam₁ lam₂ : EuclideanSpace ℝ (Fin 2)}
    (hne : lam₁ ≠ lam₂) :
    expFanbeamCrossDiff ω (lam₂ - lam₁)
      (fanbeamCounterexampleTuple (fanbeamBaseAngle lam₁ lam₂)) =
      ((-8 - Real.sqrt 2 + 4 * Real.sqrt 3 + Real.sqrt 6) / 2) * ω * ‖lam₂ - lam₁‖ := by
  let θ₀ := fanbeamBaseAngle lam₁ lam₂
  conv_lhs =>
    rw [expFanbeamCrossDiff_apply, fanbeamCounterexampleTuple_def,
      sub_eq_neg_norm_smul_perpUnit2_fanbeamBaseAngle hne]
  rw [neg_smul, ← smul_neg, inner_smul_right, inner_add_left, inner_sub_left, inner_sub_left,
    inner_fanbeamTerm_neg_perpUnit2, inner_fanbeamTerm_neg_perpUnit2,
    inner_fanbeamTerm_neg_perpUnit2, inner_fanbeamTerm_neg_perpUnit2,
    show θ₀ + Real.pi + Real.pi / 4 - θ₀ = Real.pi / 4 + Real.pi by ring,
    show θ₀ + Real.pi + Real.pi / 6 - θ₀ = Real.pi / 6 + Real.pi by ring,
    show θ₀ + Real.pi - θ₀ = Real.pi by ring,
    show θ₀ + Real.pi - Real.pi / 6 - θ₀ = -(Real.pi / 6) + Real.pi by ring,
    show θ₀ + Real.pi - (θ₀ + Real.pi + Real.pi / 4) = -(Real.pi / 4) by ring,
    show θ₀ + Real.pi - (θ₀ + Real.pi + Real.pi / 6) = -(Real.pi / 6) by ring,
    show θ₀ + Real.pi - Real.pi / 6 - (θ₀ + Real.pi + Real.pi / 4) =
      -(Real.pi / 4 + Real.pi / 6) by ring,
    Real.cos_add_pi, Real.cos_add_pi, Real.cos_add_pi, Real.cos_pi, Real.cos_neg,
    Real.sin_neg, Real.sin_neg, Real.sin_neg, Real.sin_add, Real.cos_pi_div_four,
    Real.sin_pi_div_four, Real.cos_pi_div_six, Real.sin_pi_div_six, sub_self, zero_div, add_zero]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h6 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hf1 : (-1 - -(Real.sqrt 2 / 2)) / -(Real.sqrt 2 / 2) = Real.sqrt 2 - 1 := by
    rw [div_eq_iff (neg_ne_zero.mpr (by positivity))]; nlinarith [hsq2]
  have hf3 : (-(Real.sqrt 3 / 2) - -(Real.sqrt 2 / 2)) /
      -(Real.sqrt 2 / 2 * (Real.sqrt 3 / 2) + Real.sqrt 2 / 2 * (1 / 2)) =
      (2 + 3 * Real.sqrt 2 - 2 * Real.sqrt 3 - Real.sqrt 6) / 2 := by
    rw [div_eq_iff (neg_ne_zero.mpr (by positivity)), h6]
    linear_combination ((2 * Real.sqrt 3 + 3 - Real.sqrt 3 ^ 2) / 8) * hsq2 +
      ((-2 * Real.sqrt 2 - 2) / 8) * hsq3
  rw [hf1, hf3]; ring

private lemma fanbeamCounterexampleConst_lt_zero :
    -8 - Real.sqrt 2 + 4 * Real.sqrt 3 + Real.sqrt 6 < 0 := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h6 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hrt2_lt : 2 * Real.sqrt 2 < 3 := by nlinarith [Real.sqrt_nonneg 2, hsq2]
  have hsq_lt : (4 * Real.sqrt 3 + Real.sqrt 6) ^ 2 < (8 + Real.sqrt 2) ^ 2 := by
    nlinarith [hsq2, hsq3, hsq6, h6, hrt2_lt]
  nlinarith [hsq_lt, show 0 ≤ 8 + Real.sqrt 2 by positivity,
    show 0 ≤ 4 * Real.sqrt 3 + Real.sqrt 6 by positivity]

/-- For $\omega \ne 0$ and $\lambda_1 \ne \lambda_2$, `expFanbeamCrossDiff ω (lam₂ - lam₁)` is
strictly nonzero at `fanbeamCounterexampleTuple (fanbeamBaseAngle lam₁ lam₂)`. -/
theorem expFanbeamCrossDiff_counterexample_ne_zero {ω : ℝ}
    {lam₁ lam₂ : EuclideanSpace ℝ (Fin 2)} (hω : ω ≠ 0) (hne : lam₁ ≠ lam₂) :
    expFanbeamCrossDiff ω (lam₂ - lam₁)
      (fanbeamCounterexampleTuple (fanbeamBaseAngle lam₁ lam₂)) ≠ 0 := by
  rw [expFanbeamCrossDiff_counterexample ω hne]
  exact mul_ne_zero
    (mul_ne_zero (div_ne_zero fanbeamCounterexampleConst_lt_zero.ne two_ne_zero) hω)
    (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne.symm))

/-- Real-analytic non-separability of the exponential fanbeam kernel ratio: for $\lambda_1 \ne
\lambda_2$, $\omega \ne 0$, and any nonempty open subset $U \subseteq
\widetilde{\Upsilon}(\mathrm{fanbeamBaseAngle}(\lambda_1, \lambda_2))$, `expFanbeamCrossDiff`
cannot vanish almost everywhere on $U$. -/
theorem not_ae_eq_zero_expFanbeamCrossDiff {ω : ℝ} {lam₁ lam₂ : EuclideanSpace ℝ (Fin 2)}
    {U : Set ((ℝ × ℝ) × (ℝ × ℝ))} (hne : lam₁ ≠ lam₂) (hω : ω ≠ 0)
    (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    (hU_sub : U ⊆ fanbeamQuadDomain (fanbeamBaseAngle lam₁ lam₂)) :
    ¬ (∀ᵐ q ∂volume.restrict U, expFanbeamCrossDiff ω (lam₂ - lam₁) q = 0) := by
  intro hae
  let θ₀ := fanbeamBaseAngle lam₁ lam₂
  let G := expFanbeamCrossDiff ω (lam₂ - lam₁)
  have hG_cont : ContinuousOn G U :=
    (continuousOn_expFanbeamCrossDiff ω (lam₂ - lam₁) θ₀).mono hU_sub
  have hG_zero_on_U : ∀ x ∈ U, G x = 0 := by
    intro x hx
    by_contra hx_ne
    have hcont_at : ContinuousAt G x := (hG_cont x hx).continuousAt (hU_open.mem_nhds hx)
    have hev : ∀ᶠ q in 𝓝 x, q ∈ U ∧ G q ≠ 0 :=
      Filter.Eventually.and (hU_open.mem_nhds hx) (hcont_at.eventually_ne hx_ne)
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
    have hnull : volume {q | ¬(q ∈ U → G q = 0)} = 0 :=
      ae_iff.mp ((ae_restrict_iff' hU_open.measurableSet).mp hae)
    have hsub : Metric.ball x δ ⊆ {q | ¬(q ∈ U → G q = 0)} := fun q hq hq0 ↦
      (hball q hq).2 (hq0 (hball q hq).1)
    exact Metric.isOpen_ball.measure_ne_zero volume (Metric.nonempty_ball.mpr hδ_pos)
      (measure_mono_null hsub hnull)
  obtain ⟨q₀, hq₀⟩ := hU_ne
  have hev_zero : G =ᶠ[𝓝 q₀] 0 := Filter.eventuallyEq_of_mem (hU_open.mem_nhds hq₀) hG_zero_on_U
  have h_an := analyticOnNhd_expFanbeamCrossDiff ω (lam₂ - lam₁) θ₀
  have hall_zero : Set.EqOn G 0 (fanbeamQuadDomain θ₀) :=
    h_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (isConnected_fanbeamQuadDomain θ₀).isPreconnected (hU_sub hq₀) hev_zero
  exact expFanbeamCrossDiff_counterexample_ne_zero hω hne
    (hall_zero (fanbeamCounterexampleTuple_mem_quadDomain θ₀))

end NonSeparability

end Papers.arxiv_2510_07480
