module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lane P. Hughston, Levent A. Mengütürk,
   "Martingale Projections and Quantum Decoherence", arXiv:2509.19491 (v1),
   https://arxiv.org/abs/2509.19491. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Conditional Cauchy–Schwarz and Conditional Jensen Inequalities

This module establishes the two conditional expectation inequalities used in Section 4 of
Hughston and Mengütürk (`arXiv:2509.19491v1`) on general probability spaces:

1. **Conditional Cauchy–Schwarz inequality** (`condExp_sqrt_mul_sqrt_le`) and its strictness
   characterization (`condExp_sqrt_mul_sqrt_lt_of_not_prop`): for nonnegative integrable random
   variables $X, Y \ge 0$,
   $$\mathbb{E}[\sqrt{XY} \mid \mathcal{G}] \le \sqrt{\mathbb{E}[X \mid \mathcal{G}]}
   \sqrt{\mathbb{E}[Y \mid \mathcal{G}]}$$
   almost surely, with strict inequality on any $\mathcal{G}$-measurable event where $X$ and $Y$
   are not conditionally proportional.
2. **Conditional Jensen inequality for $x \mapsto x \log x$** (`condExp_mul_log_ge`) and its
   strictness characterization (`condExp_mul_log_gt_of_not_measurable`): for a nonnegative
   integrable random variable $X \ge 0$ with $X \log X$ integrable,
   $$\mathbb{E}[X \mid \mathcal{G}] \log(\mathbb{E}[X \mid \mathcal{G}]) \le
   \mathbb{E}[X \log X \mid \mathcal{G}]$$
   almost surely, with strict inequality on any $\mathcal{G}$-measurable event where $X$ is not
   $\mathcal{G}$-measurable almost surely.

## Main declarations

- `condExp_sqrt_mul_sqrt_le`, `ae_prop_of_condExp_sqrt_mul_sqrt_eq`,
  `condExp_sqrt_mul_sqrt_lt_of_not_prop`: conditional Cauchy–Schwarz inequality and strictness
  condition for square roots of nonnegative random variables.
- `mul_log_subgradient_le`, `mul_log_subgradient_lt`: supporting tangent line bound
  $u \log u \ge v \log v + (\log v + 1)(u - v)$ for $u \ge 0$ and $v > 0$, with strict
  inequality for $u \ne v$.
- `condExp_mul_log_ge`, `ae_eq_condExp_of_condExp_mul_log_eq`,
  `condExp_mul_log_gt_of_not_measurable`: conditional Jensen inequality and strictness condition
  for $x \mapsto x \log x$.

## Source correspondence

- `Martingale_Projections_arxiv_revised_3_Feb_2026.tex`, Section 4:
  - Proof of Proposition 4.2 (`\label{mainproposition}`, Equation (57)):
    `condExp_sqrt_mul_sqrt_le`, `condExp_sqrt_mul_sqrt_lt_of_not_prop`.
  - Proof of Proposition 4.3 (`\label{mainpropositiontwo}`, Equation (67)):
    `condExp_mul_log_ge`, `condExp_mul_log_gt_of_not_measurable`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Set Filter Real
open scoped ENNReal

namespace Papers.arxiv_2509_19491

/-! ### Conditional Cauchy–Schwarz Inequality -/

section ConditionalCauchySchwarz

variable {Ω : Type*} [m₀ : MeasurableSpace Ω] {μ : Measure[m₀] Ω} [IsFiniteMeasure μ]

omit [IsFiniteMeasure μ] in
private lemma integrable_sqrt_mul_sqrt {X Y : Ω → ℝ}
    (hX_nonneg : ∀ ω, 0 ≤ X ω) (hY_nonneg : ∀ ω, 0 ≤ Y ω)
    (hX_int : Integrable X μ) (hY_int : Integrable Y μ) :
    Integrable (fun ω ↦ √(X ω * Y ω)) μ := by
  have haes : AEStronglyMeasurable (fun ω ↦ √(X ω * Y ω)) μ :=
    ((hX_int.aemeasurable.mul hY_int.aemeasurable).sqrt).aestronglyMeasurable
  refine ((hX_int.add hY_int).const_mul (1 / 2 : ℝ)).mono' haes ?_
  filter_upwards with ω
  simp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_mul (hX_nonneg ω)]
  have hsq : 0 ≤ (√(X ω) - √(Y ω)) ^ 2 := sq_nonneg _
  have h1 : √(X ω) ^ 2 = X ω := Real.sq_sqrt (hX_nonneg ω)
  have h2 : √(Y ω) ^ 2 = Y ω := Real.sq_sqrt (hY_nonneg ω)
  linarith

omit [IsFiniteMeasure μ] in
private lemma condExp_rat_quad_nonneg (m : MeasurableSpace Ω)
    {X Y : Ω → ℝ} (hX_nonneg : ∀ ω, 0 ≤ X ω) (hY_nonneg : ∀ ω, 0 ≤ Y ω)
    (hX_int : Integrable X μ) (hY_int : Integrable Y μ) :
    ∀ᵐ ω ∂μ, ∀ q : ℚ,
      0 ≤ (q : ℝ) ^ 2 * μ[X | m] ω - 2 * (q : ℝ) * μ[fun ω ↦ √(X ω * Y ω) | m] ω + μ[Y | m] ω := by
  rw [ae_all_iff]
  intro q
  have hXY := integrable_sqrt_mul_sqrt (m₀ := m₀) hX_nonneg hY_nonneg hX_int hY_int
  have hnonneg : (0 : Ω → ℝ) ≤ᵐ[μ]
      fun ω ↦ (q : ℝ) ^ 2 * X ω - 2 * (q : ℝ) * √(X ω * Y ω) + Y ω := by
    filter_upwards with ω
    simp only [Pi.zero_apply]
    have hsq : 0 ≤ ((q : ℝ) * √(X ω) - √(Y ω)) ^ 2 := sq_nonneg _
    rw [Real.sqrt_mul (hX_nonneg ω)]
    have h1 : √(X ω) ^ 2 = X ω := Real.sq_sqrt (hX_nonneg ω)
    have h2 : √(Y ω) ^ 2 = Y ω := Real.sq_sqrt (hY_nonneg ω)
    nlinarith
  have hce_nonneg : (0 : Ω → ℝ) ≤ᵐ[μ]
      μ[fun ω ↦ (q : ℝ) ^ 2 * X ω - 2 * (q : ℝ) * √(X ω * Y ω) + Y ω | m] :=
    condExp_nonneg (μ := μ) hnonneg
  have hlin1 := condExp_add (μ := μ)
    ((hX_int.const_mul ((q : ℝ) ^ 2)).sub (hXY.const_mul (2 * (q : ℝ)))) hY_int m
  have hlin2 := condExp_sub (μ := μ)
    (hX_int.const_mul ((q : ℝ) ^ 2)) (hXY.const_mul (2 * (q : ℝ))) m
  have hsmul1 := condExp_smul (μ := μ) ((q : ℝ) ^ 2) X m
  have hsmul2 := condExp_smul (μ := μ) (2 * (q : ℝ)) (fun ω ↦ √(X ω * Y ω)) m
  filter_upwards [hce_nonneg, hlin1, hlin2, hsmul1, hsmul2] with ω h0 h1 h2 hs1 hs2
  have heq : μ[fun ω ↦ (q : ℝ) ^ 2 * X ω - 2 * (q : ℝ) * √(X ω * Y ω) + Y ω | m] ω =
      (q : ℝ) ^ 2 * μ[X | m] ω - 2 * (q : ℝ) * μ[fun ω ↦ √(X ω * Y ω) | m] ω + μ[Y | m] ω := by
    have hfn : (fun ω ↦ (q : ℝ) ^ 2 * X ω - 2 * (q : ℝ) * √(X ω * Y ω) + Y ω) =
        ((fun x ↦ (q : ℝ) ^ 2 * X x) - fun x ↦ 2 * (q : ℝ) * √(X x * Y x)) + Y := rfl
    have hs1' : μ[fun x ↦ (q : ℝ) ^ 2 * X x | m] ω = (q : ℝ) ^ 2 * μ[X | m] ω := hs1
    have hs2' : μ[fun x ↦ 2 * (q : ℝ) * √(X x * Y x) | m] ω =
        2 * (q : ℝ) * μ[fun ω ↦ √(X ω * Y ω) | m] ω := hs2
    rw [hfn, h1, Pi.add_apply, h2, Pi.sub_apply, hs1', hs2']
  rw [← heq]
  exact h0

private lemma real_quad_nonneg_of_rat {A B C : ℝ}
    (hq : ∀ q : ℚ, 0 ≤ (q : ℝ) ^ 2 * A - 2 * (q : ℝ) * B + C) (t : ℝ) :
    0 ≤ t ^ 2 * A - 2 * t * B + C := by
  have hcont : Continuous (fun x : ℝ ↦ x ^ 2 * A - 2 * x * B + C) := by fun_prop
  have hdense : DenseRange ((↑) : ℚ → ℝ) := Rat.denseRange_cast
  have hclosed : IsClosed {x : ℝ | 0 ≤ x ^ 2 * A - 2 * x * B + C} :=
    isClosed_le continuous_const hcont
  have hsub : range ((↑) : ℚ → ℝ) ⊆ {x : ℝ | 0 ≤ x ^ 2 * A - 2 * x * B + C} := by
    rintro _ ⟨q, rfl⟩
    exact hq q
  exact (hdense.closure_range ▸ hclosed.closure_subset_iff.mpr hsub) (mem_univ t)

private lemma discriminant_le_zero_of_quad_nonneg {A B C : ℝ}
    (hA : 0 ≤ A) (ht : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * B + C) :
    B ^ 2 ≤ A * C := by
  rcases eq_or_lt_of_le hA with rfl | hApos
  · by_contra hB
    push Not at hB
    have hBne : B ≠ 0 := by intro h0; rw [h0] at hB; linarith
    have h := ht ((C + 1) / (2 * B))
    have hcalc : ((C + 1) / (2 * B)) ^ 2 * 0 - 2 * ((C + 1) / (2 * B)) * B + C = -1 := by
      field_simp [hBne]
      ring
    linarith
  · have h := ht (B / A)
    have hcalc : A * ((B / A) ^ 2 * A - 2 * (B / A) * B + C) = A * C - B ^ 2 := by
      field_simp [hApos.ne']
      ring
    have hnonneg : 0 ≤ A * ((B / A) ^ 2 * A - 2 * (B / A) * B + C) :=
      mul_nonneg hApos.le h
    linarith

omit [IsFiniteMeasure μ] in
/-- Conditional Cauchy–Schwarz inequality for square roots of nonnegative integrable random
variables: for $X, Y \ge 0$,
$$\mathbb{E}[\sqrt{XY} \mid m] \le \sqrt{\mathbb{E}[X \mid m]} \sqrt{\mathbb{E}[Y \mid m]}$$
holds $\mu$-almost surely. -/
theorem condExp_sqrt_mul_sqrt_le (m : MeasurableSpace Ω)
    {X Y : Ω → ℝ} (hX_nonneg : ∀ ω, 0 ≤ X ω) (hY_nonneg : ∀ ω, 0 ≤ Y ω)
    (hX_int : Integrable X μ) (hY_int : Integrable Y μ) :
    ∀ᵐ ω ∂μ, μ[fun ω ↦ √(X ω * Y ω) | m] ω ≤ √(μ[X | m] ω) * √(μ[Y | m] ω) := by
  have hX_ce_nn : (0 : Ω → ℝ) ≤ᵐ[μ] μ[X | m] :=
    condExp_nonneg (μ := μ) (Eventually.of_forall hX_nonneg)
  have hY_ce_nn : (0 : Ω → ℝ) ≤ᵐ[μ] μ[Y | m] :=
    condExp_nonneg (μ := μ) (Eventually.of_forall hY_nonneg)
  have hXY_ce_nn : (0 : Ω → ℝ) ≤ᵐ[μ] μ[fun ω ↦ √(X ω * Y ω) | m] :=
    condExp_nonneg (μ := μ) (Eventually.of_forall fun ω ↦ Real.sqrt_nonneg _)
  filter_upwards [condExp_rat_quad_nonneg (m₀ := m₀) (μ := μ) m hX_nonneg hY_nonneg hX_int
    hY_int, hX_ce_nn, hY_ce_nn, hXY_ce_nn] with ω hq hXω hYω hXYω
  simp only [Pi.zero_apply] at hXω hYω hXYω
  have hdisc := discriminant_le_zero_of_quad_nonneg hXω (real_quad_nonneg_of_rat hq)
  have hsq : μ[fun ω ↦ √(X ω * Y ω) | m] ω ^ 2 ≤ (√(μ[X | m] ω) * √(μ[Y | m] ω)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hXω, Real.sq_sqrt hYω]
    exact hdisc
  exact (sq_le_sq₀ hXYω (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp hsq

/-- Strictness of conditional Cauchy–Schwarz on an $m$-measurable event $E$: if equality
$\mathbb{E}[\sqrt{XY} \mid m] = \sqrt{\mathbb{E}[X \mid m]} \sqrt{\mathbb{E}[Y \mid m]}$
holds $\mu$-almost surely on $E$, then $X$ and $Y$ are conditionally linearly dependent on $E$
(there exist $m$-measurable $\alpha, \beta : \Omega \to \mathbb{R}$, not simultaneously zero on
$E$, such that $\alpha(\omega) X(\omega) = \beta(\omega) Y(\omega)$ for $\mu$-a.e.
$\omega \in E$). -/
theorem ae_prop_of_condExp_sqrt_mul_sqrt_eq {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    {X Y : Ω → ℝ} (hX_nonneg : ∀ ω, 0 ≤ X ω) (hY_nonneg : ∀ ω, 0 ≤ Y ω)
    (hX_int : Integrable X μ) (hY_int : Integrable Y μ)
    {E : Set Ω} (hEm : MeasurableSet[m] E)
    (heq : ∀ᵐ ω ∂μ, ω ∈ E →
      μ[fun ω ↦ √(X ω * Y ω) | m] ω = √(μ[X | m] ω) * √(μ[Y | m] ω)) :
    ∃ (α β : Ω → ℝ), Measurable[m] α ∧ Measurable[m] β ∧
      (∀ ω ∈ E, α ω ≠ 0 ∨ β ω ≠ 0) ∧
      (∀ᵐ ω ∂μ, ω ∈ E → α ω * X ω = β ω * Y ω) := by
  let A : Ω → ℝ := μ[X | m]
  let B : Ω → ℝ := μ[fun ω ↦ √(X ω * Y ω) | m]
  let C : Ω → ℝ := μ[Y | m]
  have hAm : Measurable[m] A := stronglyMeasurable_condExp.measurable
  have hBm : Measurable[m] B := stronglyMeasurable_condExp.measurable
  let α : Ω → ℝ := fun ω ↦ if A ω = 0 then 1 else (B ω / A ω) ^ 2
  let β : Ω → ℝ := fun ω ↦ if A ω = 0 then 0 else 1
  have hαm : Measurable[m] α :=
    Measurable.ite (hAm (measurableSet_singleton 0)) measurable_const ((hBm.div hAm).pow_const 2)
  have hβm : Measurable[m] β :=
    Measurable.ite (hAm (measurableSet_singleton 0)) measurable_const measurable_const
  refine ⟨α, β, hαm, hβm, fun ω _ ↦ ?_, ?_⟩
  · dsimp [α, β]
    split_ifs <;> simp
  · have hXY_int := integrable_sqrt_mul_sqrt (m₀ := m₀) hX_nonneg hY_nonneg hX_int hY_int
    have hA_nn : (0 : Ω → ℝ) ≤ᵐ[μ] A := condExp_nonneg (μ := μ) (Eventually.of_forall hX_nonneg)
    have hC_nn : (0 : Ω → ℝ) ≤ᵐ[μ] C := condExp_nonneg (μ := μ) (Eventually.of_forall hY_nonneg)
    have hcase0 : ∀ᵐ ω ∂μ, ω ∈ E → A ω = 0 → X ω = 0 := by
      let E₀ : Set Ω := E ∩ {ω | A ω = 0}
      have hE₀m : MeasurableSet[m] E₀ := hEm.inter (hAm (measurableSet_singleton 0))
      have hint0 : ∫ ω in E₀, X ω ∂μ = 0 := by
        rw [← setIntegral_condExp hm hX_int hE₀m]
        exact setIntegral_eq_zero_of_forall_eq_zero fun ω hω ↦ hω.2
      have hae0 : X =ᵐ[μ.restrict E₀] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hX_nonneg)
          hX_int.integrableOn).1 hint0
      rw [EventuallyEq, ae_restrict_iff' (hm E₀ hE₀m)] at hae0
      filter_upwards [hae0] with ω hω hE hA0
      exact hω ⟨hE, hA0⟩
    have hcasePosK : ∀ (n k : ℕ), ∀ᵐ ω ∂μ,
        ω ∈ E → 1 / ((n : ℝ) + 1) ≤ A ω → A ω ≤ (n : ℝ) + 1 →
        |B ω| ≤ (k : ℝ) + 1 → (B ω / A ω) * √(X ω) = √(Y ω) := by
      intro n k
      let low : ℝ := 1 / ((n : ℝ) + 1)
      let high : ℝ := (n : ℝ) + 1
      let M : ℝ := (k : ℝ) + 1
      let Enk : Set Ω := E ∩ {ω | low ≤ A ω ∧ A ω ≤ high ∧ |B ω| ≤ M}
      have hEnkm : MeasurableSet[m] Enk :=
        hEm.inter ((hAm measurableSet_Ici).inter
          ((hAm measurableSet_Iic).inter (hBm.norm measurableSet_Iic)))
      let Tk : Ω → ℝ := Enk.indicator (fun ω ↦ B ω / A ω)
      have hTkm : Measurable[m] Tk := (hBm.div hAm).indicator hEnkm
      have hTk_bound : ∀ ω, ‖Tk ω‖ ≤ high * M := by
        intro ω
        rw [Real.norm_eq_abs]
        by_cases hω : ω ∈ Enk
        · simp only [Tk, indicator_of_mem hω, abs_div]
          have hA_pos : 0 < A ω := lt_of_lt_of_le (by positivity) hω.2.1
          rw [abs_of_pos hA_pos, div_eq_mul_inv]
          have hinv : (A ω)⁻¹ ≤ high := by
            have h1 : low⁻¹ = high := by simp [low, high]
            rw [← h1]
            exact inv_anti₀ (by positivity) hω.2.1
          have hB_le : |B ω| ≤ M := hω.2.2.2
          calc |B ω| * (A ω)⁻¹ ≤ M * (A ω)⁻¹ :=
                mul_le_mul_of_nonneg_right hB_le (inv_nonneg.2 hA_pos.le)
            _ ≤ M * high := mul_le_mul_of_nonneg_left hinv (by positivity)
            _ = high * M := mul_comm _ _
        · simp only [Tk, indicator_of_notMem hω, abs_zero]
          positivity
      have hTk_str : StronglyMeasurable[m] Tk := hTkm.stronglyMeasurable
      have hTk2_str : StronglyMeasurable[m] (fun ω ↦ Tk ω ^ 2) :=
        (hTkm.pow_const 2).stronglyMeasurable
      have hTk2_bound : ∀ ω, ‖Tk ω ^ 2‖ ≤ (high * M) ^ 2 := by
        intro ω
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hTk_bound ω) 2
      have hint_T2X : Integrable ((fun ω ↦ Tk ω ^ 2) * X) μ :=
        hX_int.bdd_mul ((hTk2_str.mono hm).aestronglyMeasurable) (Eventually.of_forall hTk2_bound)
      have hint_TXY : Integrable (Tk * fun ω ↦ √(X ω * Y ω)) μ :=
        hXY_int.bdd_mul ((hTk_str.mono hm).aestronglyMeasurable) (Eventually.of_forall hTk_bound)
      have heq_fn : (fun ω ↦ (Tk ω * √(X ω) - √(Y ω)) ^ 2) =
          ((fun ω ↦ Tk ω ^ 2) * X - (fun ω ↦ 2 * (Tk * fun ω ↦ √(X ω * Y ω)) ω)) + Y := by
        funext ω
        simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
        rw [Real.sqrt_mul (hX_nonneg ω)]
        have h1 : √(X ω) ^ 2 = X ω := Real.sq_sqrt (hX_nonneg ω)
        have h2 : √(Y ω) ^ 2 = Y ω := Real.sq_sqrt (hY_nonneg ω)
        ring_nf
        rw [h1, h2]
      have hint_quad : Integrable (fun ω ↦ (Tk ω * √(X ω) - √(Y ω)) ^ 2) μ := by
        rw [heq_fn]
        exact (hint_T2X.sub (hint_TXY.const_mul 2)).add hY_int
      have hce_T2X : μ[(fun ω ↦ Tk ω ^ 2) * X | m] =ᵐ[μ] (fun ω ↦ Tk ω ^ 2) * A :=
        condExp_mul_of_stronglyMeasurable_left hTk2_str hint_T2X hX_int
      have hce_TXY : μ[Tk * fun ω ↦ √(X ω * Y ω) | m] =ᵐ[μ] Tk * B :=
        condExp_mul_of_stronglyMeasurable_left hTk_str hint_TXY hXY_int
      have hce_quad : μ[fun ω ↦ (Tk ω * √(X ω) - √(Y ω)) ^ 2 | m] =ᵐ[μ]
          fun ω ↦ Tk ω ^ 2 * A ω - 2 * Tk ω * B ω + C ω := by
        have h1 := condExp_add (μ := μ) (hint_T2X.sub (hint_TXY.const_mul 2)) hY_int m
        have h2 := condExp_sub (μ := μ) hint_T2X (hint_TXY.const_mul 2) m
        have hs := condExp_smul (μ := μ) (2 : ℝ) (Tk * fun ω ↦ √(X ω * Y ω)) m
        filter_upwards [h1, h2, hs, hce_T2X, hce_TXY] with ω ha hb hsm ht1 ht2
        have hsm2 : (fun x ↦ 2 * (Tk * fun ω ↦ √(X ω * Y ω)) x) =
            (2 : ℝ) • (Tk * fun ω ↦ √(X ω * Y ω)) := rfl
        rw [heq_fn, ha, Pi.add_apply, hb, Pi.sub_apply, hsm2, hsm, Pi.smul_apply, smul_eq_mul,
          ht1, ht2]
        simp only [Pi.mul_apply]
        ring
      have hint_set_zero : ∫ ω in Enk, (Tk ω * √(X ω) - √(Y ω)) ^ 2 ∂μ = 0 := by
        rw [← setIntegral_condExp hm hint_quad hEnkm]
        have hae_rhs : (fun ω ↦ Tk ω ^ 2 * A ω - 2 * Tk ω * B ω + C ω) =ᵐ[μ.restrict Enk] 0 := by
          rw [EventuallyEq, ae_restrict_iff' (hm Enk hEnkm)]
          filter_upwards [heq, hA_nn, hC_nn] with ω heqω hAω hCω hω
          have hEω : ω ∈ E := hω.1
          have hA_pos : 0 < A ω := lt_of_lt_of_le (by positivity) hω.2.1
          have hB_eq : B ω = √(A ω) * √(C ω) := heqω hEω
          have hTk_eq : Tk ω = B ω / A ω := indicator_of_mem hω _
          simp only [Pi.zero_apply]
          rw [hTk_eq, hB_eq]
          have hsqA : √(A ω) ^ 2 = A ω := Real.sq_sqrt hAω
          have hsqC : √(C ω) ^ 2 = C ω := Real.sq_sqrt hCω
          field_simp [hA_pos.ne', (Real.sqrt_pos.2 hA_pos).ne']
          nlinarith
        rw [setIntegral_congr_ae (hm Enk hEnkm) (hce_quad.mono fun ω h _ ↦ h)]
        rw [integral_congr_ae hae_rhs]
        simp
      have hae_sq_zero : (fun ω ↦ (Tk ω * √(X ω) - √(Y ω)) ^ 2) =ᵐ[μ.restrict Enk] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
          hint_quad.integrableOn).1 hint_set_zero
      rw [EventuallyEq, ae_restrict_iff' (hm Enk hEnkm)] at hae_sq_zero
      filter_upwards [hae_sq_zero] with ω hω hE hlow hhigh hB
      have hmem : ω ∈ Enk := ⟨hE, hlow, hhigh, hB⟩
      have h0 : (Tk ω * √(X ω) - √(Y ω)) ^ 2 = 0 := hω hmem
      have hsub0 : Tk ω * √(X ω) - √(Y ω) = 0 := sq_eq_zero_iff.mp h0
      have hTk_val : Tk ω = B ω / A ω := indicator_of_mem hmem _
      rw [hTk_val] at hsub0
      exact sub_eq_zero.mp hsub0
    have hcasePosAll : ∀ᵐ ω ∂μ, ∀ (n k : ℕ),
        ω ∈ E → 1 / ((n : ℝ) + 1) ≤ A ω → A ω ≤ (n : ℝ) + 1 →
        |B ω| ≤ (k : ℝ) + 1 → (B ω / A ω) * √(X ω) = √(Y ω) := by
      rw [ae_all_iff]
      intro n
      rw [ae_all_iff]
      exact hcasePosK n
    filter_upwards [hcase0, hcasePosAll, hA_nn] with ω h0 hpos hAω hE
    dsimp [α, β]
    by_cases hA0 : A ω = 0
    · simp only [hA0, ↓reduceIte, one_mul, zero_mul]
      exact h0 hE hA0
    · simp only [hA0, ↓reduceIte, one_mul]
      have hApos : 0 < A ω := lt_of_le_of_ne hAω (Ne.symm hA0)
      obtain ⟨n, hn⟩ := exists_nat_gt (max (A ω) (A ω)⁻¹)
      have hn_high : A ω ≤ (n : ℝ) + 1 :=
        le_trans (le_max_left _ _) (le_trans hn.le (by linarith))
      have hn_low : 1 / ((n : ℝ) + 1) ≤ A ω := by
        have hinv_le : (A ω)⁻¹ ≤ (n : ℝ) + 1 :=
          le_trans (le_max_right _ _) (le_trans hn.le (by linarith))
        rw [one_div]
        exact (inv_le_comm₀ hApos (by positivity)).mp hinv_le
      obtain ⟨k, hk⟩ := exists_nat_gt |B ω|
      have hk_bdd : |B ω| ≤ (k : ℝ) + 1 := le_trans hk.le (by linarith)
      have hrt := hpos n k hE hn_low hn_high hk_bdd
      have hsq : ((B ω / A ω) * √(X ω)) ^ 2 = √(Y ω) ^ 2 := by rw [hrt]
      rw [mul_pow, Real.sq_sqrt (hX_nonneg ω), Real.sq_sqrt (hY_nonneg ω)] at hsq
      exact hsq

/-- Strict conditional Cauchy–Schwarz on an $m$-measurable event $E$ of positive measure where
$X$ and $Y$ are not conditionally proportional. -/
theorem condExp_sqrt_mul_sqrt_lt_of_not_prop {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    {X Y : Ω → ℝ} (hX_nonneg : ∀ ω, 0 ≤ X ω) (hY_nonneg : ∀ ω, 0 ≤ Y ω)
    (hX_int : Integrable X μ) (hY_int : Integrable Y μ)
    {E : Set Ω} (hEm : MeasurableSet[m] E)
    (hnot_prop : ∀ (α β : Ω → ℝ), Measurable[m] α → Measurable[m] β →
      (∀ ω ∈ E, α ω ≠ 0 ∨ β ω ≠ 0) →
      ¬ ∀ᵐ ω ∂μ, ω ∈ E → α ω * X ω = β ω * Y ω) :
    ∃ F : Set Ω, MeasurableSet[m] F ∧ F ⊆ E ∧ 0 < μ F ∧
      ∀ ω ∈ F, μ[fun ω ↦ √(X ω * Y ω) | m] ω < √(μ[X | m] ω) * √(μ[Y | m] ω) := by
  let F : Set Ω := E ∩ {ω | μ[fun ω ↦ √(X ω * Y ω) | m] ω < √(μ[X | m] ω) * √(μ[Y | m] ω)}
  have hAm : Measurable[m] (μ[X | m]) := stronglyMeasurable_condExp.measurable
  have hBm : Measurable[m] (μ[fun ω ↦ √(X ω * Y ω) | m]) := stronglyMeasurable_condExp.measurable
  have hCm : Measurable[m] (μ[Y | m]) := stronglyMeasurable_condExp.measurable
  have hFm : MeasurableSet[m] F :=
    hEm.inter (measurableSet_lt hBm (hAm.sqrt.mul hCm.sqrt))
  refine ⟨F, hFm, inter_subset_left, ?_, fun _ hω ↦ hω.2⟩
  by_contra hμF
  rw [not_lt, nonpos_iff_eq_zero] at hμF
  have hae_notF : ∀ᵐ ω ∂μ, ω ∉ F := by
    rw [ae_iff]
    have hset : {a | ¬a ∉ F} = F := by ext a; simp
    rw [hset]
    exact hμF
  have hae_eq : ∀ᵐ ω ∂μ, ω ∈ E →
      μ[fun ω ↦ √(X ω * Y ω) | m] ω = √(μ[X | m] ω) * √(μ[Y | m] ω) := by
    filter_upwards [condExp_sqrt_mul_sqrt_le (m₀ := m₀) (μ := μ) m hX_nonneg hY_nonneg hX_int
      hY_int, hae_notF] with ω hle hnotF hE
    have hge : √(μ[X | m] ω) * √(μ[Y | m] ω) ≤ μ[fun ω ↦ √(X ω * Y ω) | m] ω := by
      by_contra hlt
      push Not at hlt
      exact hnotF ⟨hE, hlt⟩
    exact le_antisymm hle hge
  obtain ⟨α, β, hαm, hβm, hnz, hrel⟩ :=
    ae_prop_of_condExp_sqrt_mul_sqrt_eq (m₀ := m₀) hm hX_nonneg hY_nonneg hX_int hY_int hEm hae_eq
  exact hnot_prop α β hαm hβm hnz hrel

end ConditionalCauchySchwarz

/-! ### Conditional Strict Jensen Inequality for $x \mapsto x \log x$ -/

section ConditionalJensenMulLog

variable {Ω : Type*} [m₀ : MeasurableSpace Ω] {μ : Measure[m₀] Ω} [IsFiniteMeasure μ]

/-- Tangent supporting line inequality for $u \mapsto u \log u$: for all $u \ge 0$ and $v > 0$,
$$v \log v + (\log v + 1)(u - v) \le u \log u.$$ -/
theorem mul_log_subgradient_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 < v) :
    v * log v + (log v + 1) * (u - v) ≤ u * log u := by
  have h1 := Real.negMulLog_le_one_sub_self (div_nonneg hu hv.le)
  rw [Real.negMulLog_def] at h1
  dsimp only at h1
  rcases eq_or_lt_of_le hu with rfl | hupos
  · simp only [zero_mul, add_mul, one_mul]
    linarith
  · rw [Real.log_div hupos.ne' hv.ne'] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 hv.le
    have hleft : v * (-(u / v) * (log u - log v)) = -(u * (log u - log v)) := by
      field_simp [hv.ne']
    have hright : v * (1 - u / v) = v - u := by
      field_simp [hv.ne']
    rw [hleft, hright] at hmul
    linarith

/-- Strict tangent supporting line inequality for $u \mapsto u \log u$: for $u \ge 0$, $v > 0$,
and $u \ne v$,
$$v \log v + (\log v + 1)(u - v) < u \log u.$$ -/
theorem mul_log_subgradient_lt {u v : ℝ} (hu : 0 ≤ u) (hv : 0 < v) (huv : u ≠ v) :
    v * log v + (log v + 1) * (u - v) < u * log u := by
  have hne1 : u / v ≠ 1 := by
    intro h
    exact huv ((div_eq_one_iff_eq hv.ne').mp h)
  have h1 := Real.negMulLog_lt_one_sub_self (div_nonneg hu hv.le) hne1
  rw [Real.negMulLog_def] at h1
  dsimp only at h1
  rcases eq_or_lt_of_le hu with rfl | hupos
  · simp only [zero_mul, add_mul, one_mul]
    linarith
  · rw [Real.log_div hupos.ne' hv.ne'] at h1
    have hmul := mul_lt_mul_of_pos_left h1 hv
    have hleft : v * (-(u / v) * (log u - log v)) = -(u * (log u - log v)) := by
      field_simp [hv.ne']
    have hright : v * (1 - u / v) = v - u := by
      field_simp [hv.ne']
    rw [hleft, hright] at hmul
    linarith

private lemma condExp_mul_log_eq_zero_of_condExp_eq_zero {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    {X : Ω → ℝ} (hX_nonneg : ∀ ω, 0 ≤ X ω)
    (hX_int : Integrable X μ) (hXlog_int : Integrable (fun ω ↦ X ω * log (X ω)) μ) :
    ∀ᵐ ω ∂μ, μ[X | m] ω = 0 →
      X ω = 0 ∧ μ[fun ω ↦ X ω * log (X ω) | m] ω = 0 := by
  let M : Ω → ℝ := μ[X | m]
  let L : Ω → ℝ := μ[fun ω ↦ X ω * log (X ω) | m]
  have hMm : Measurable[m] M := stronglyMeasurable_condExp.measurable
  have hLm : Measurable[m] L := stronglyMeasurable_condExp.measurable
  let E₀ : Set Ω := {ω | M ω = 0}
  have hE₀m : MeasurableSet[m] E₀ := hMm (measurableSet_singleton 0)
  have hint0 : ∫ ω in E₀, X ω ∂μ = 0 := by
    rw [← setIntegral_condExp hm hX_int hE₀m]
    exact setIntegral_eq_zero_of_forall_eq_zero fun _ hω ↦ hω
  have hae0 : X =ᵐ[μ.restrict E₀] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hX_nonneg)
      hX_int.integrableOn).1 hint0
  have hlog0 : (fun ω ↦ X ω * log (X ω)) =ᵐ[μ.restrict E₀] 0 := by
    filter_upwards [hae0] with ω hω
    simp [hω]
  have hce_int0 : ∀ B : Set Ω, MeasurableSet[m] B → B ⊆ E₀ → ∫ ω in B, L ω ∂μ = 0 := by
    intro B hBm hBE₀
    rw [setIntegral_condExp hm hXlog_int hBm]
    have hB0 : (fun ω ↦ X ω * log (X ω)) =ᵐ[μ.restrict B] 0 :=
      ae_restrict_of_ae_restrict_of_subset hBE₀ hlog0
    rw [integral_congr_ae hB0]
    simp
  have hpos_part : ∀ n : ℕ, μ (E₀ ∩ {ω | 1 / ((n : ℝ) + 1) ≤ L ω}) = 0 := by
    intro n
    let B := E₀ ∩ {ω | 1 / ((n : ℝ) + 1) ≤ L ω}
    have hBm : MeasurableSet[m] B := hE₀m.inter (hLm measurableSet_Ici)
    have h0 := hce_int0 B hBm inter_subset_left
    have hge : (1 / ((n : ℝ) + 1)) * μ.real B ≤ ∫ ω in B, L ω ∂μ := by
      have hconst := setIntegral_const (μ := μ) (s := B) (1 / ((n : ℝ) + 1))
      rw [smul_eq_mul, mul_comm] at hconst
      rw [← hconst]
      exact setIntegral_mono_on (integrableOn_const (measure_ne_top μ B))
        integrable_condExp.integrableOn (hm B hBm) fun _ hω ↦ hω.2
    have hreal0 : μ.real B = 0 := by
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      nlinarith [measureReal_nonneg (μ := μ) (s := B)]
    exact (measureReal_eq_zero_iff (measure_ne_top μ B)).mp hreal0
  have hneg_part : ∀ n : ℕ, μ (E₀ ∩ {ω | L ω ≤ -(1 / ((n : ℝ) + 1))}) = 0 := by
    intro n
    let B := E₀ ∩ {ω | L ω ≤ -(1 / ((n : ℝ) + 1))}
    have hBm : MeasurableSet[m] B := hE₀m.inter (hLm measurableSet_Iic)
    have h0 := hce_int0 B hBm inter_subset_left
    have hle : ∫ ω in B, L ω ∂μ ≤ (-(1 / ((n : ℝ) + 1))) * μ.real B := by
      have hconst := setIntegral_const (μ := μ) (s := B) (-(1 / ((n : ℝ) + 1)))
      rw [smul_eq_mul, mul_comm] at hconst
      rw [← hconst]
      exact setIntegral_mono_on integrable_condExp.integrableOn
        (integrableOn_const (measure_ne_top μ B)) (hm B hBm) fun _ hω ↦ hω.2
    have hreal0 : μ.real B = 0 := by
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      nlinarith [measureReal_nonneg (μ := μ) (s := B)]
    exact (measureReal_eq_zero_iff (measure_ne_top μ B)).mp hreal0
  have hae_X0 : ∀ᵐ ω ∂μ, ω ∈ E₀ → X ω = 0 := by
    rw [EventuallyEq, ae_restrict_iff' (hm E₀ hE₀m)] at hae0
    exact hae0
  have hae_pos : ∀ n : ℕ, ∀ᵐ ω ∂μ, ω ∈ E₀ → L ω < 1 / ((n : ℝ) + 1) := by
    intro n
    have h0 : ∀ᵐ ω ∂μ, ω ∉ E₀ ∩ {ω | 1 / ((n : ℝ) + 1) ≤ L ω} := by
      rw [ae_iff]
      have hset : {a | ¬a ∉ E₀ ∩ {ω | 1 / ((n : ℝ) + 1) ≤ L ω}} =
          E₀ ∩ {ω | 1 / ((n : ℝ) + 1) ≤ L ω} := by
        ext a; simp
      rw [hset]
      exact hpos_part n
    filter_upwards [h0] with ω hω hE
    by_contra hge; push Not at hge; exact hω ⟨hE, hge⟩
  have hae_neg : ∀ n : ℕ, ∀ᵐ ω ∂μ, ω ∈ E₀ → -(1 / ((n : ℝ) + 1)) < L ω := by
    intro n
    have h0 : ∀ᵐ ω ∂μ, ω ∉ E₀ ∩ {ω | L ω ≤ -(1 / ((n : ℝ) + 1))} := by
      rw [ae_iff]
      have hset : {a | ¬a ∉ E₀ ∩ {ω | L ω ≤ -(1 / ((n : ℝ) + 1))}} =
          E₀ ∩ {ω | L ω ≤ -(1 / ((n : ℝ) + 1))} := by
        ext a; simp
      rw [hset]
      exact hneg_part n
    filter_upwards [h0] with ω hω hE
    by_contra hle; push Not at hle; exact hω ⟨hE, hle⟩
  have hae_pos_all : ∀ᵐ ω ∂μ, ∀ n : ℕ, ω ∈ E₀ → L ω < 1 / ((n : ℝ) + 1) :=
    ae_all_iff.mpr hae_pos
  have hae_neg_all : ∀ᵐ ω ∂μ, ∀ n : ℕ, ω ∈ E₀ → -(1 / ((n : ℝ) + 1)) < L ω :=
    ae_all_iff.mpr hae_neg
  filter_upwards [hae_X0, hae_pos_all, hae_neg_all] with ω hX0 hp hn hM0
  refine ⟨hX0 hM0, le_antisymm ?_ ?_⟩
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨n, hn'⟩ := exists_nat_gt ε⁻¹
    have hlt : 1 / ((n : ℝ) + 1) < ε := by
      rw [one_div]; exact inv_lt_of_inv_lt₀ hε (lt_trans hn' (by linarith))
    linarith [hp n hM0]
  · refine le_of_forall_sub_le fun ε hε ↦ ?_
    obtain ⟨n, hn'⟩ := exists_nat_gt ε⁻¹
    have hlt : 1 / ((n : ℝ) + 1) < ε := by
      rw [one_div]; exact inv_lt_of_inv_lt₀ hε (lt_trans hn' (by linarith))
    linarith [hn n hM0]

/-- Nonnegative supporting-tangent gap function on the truncated positive band
`En = {ω | 1 / (n + 1) ≤ M ω ∧ M ω ≤ n + 1}`. -/
private noncomputable def mulLogBandGap {Ω : Type*} (M X : Ω → ℝ) (n : ℕ) : Ω → ℝ :=
  let low : ℝ := 1 / ((n : ℝ) + 1)
  let high : ℝ := (n : ℝ) + 1
  {ω | low ≤ M ω ∧ M ω ≤ high}.indicator
    (fun ω ↦ X ω * log (X ω) - (M ω * log (M ω) + (log (M ω) + 1) * (X ω - M ω)))

private lemma mulLogBandGap_nonneg {Ω : Type*} {M X : Ω → ℝ} (hX_nonneg : ∀ ω, 0 ≤ X ω)
    (n : ℕ) (ω : Ω) :
    0 ≤ mulLogBandGap M X n ω := by
  dsimp [mulLogBandGap]
  by_cases hω : (1 / ((n : ℝ) + 1) ≤ M ω ∧ M ω ≤ (n : ℝ) + 1)
  · rw [indicator_of_mem hω]
    have hM_pos : 0 < M ω := lt_of_lt_of_le (by positivity) hω.1
    linarith [mul_log_subgradient_le (hX_nonneg ω) hM_pos]
  · rw [indicator_of_notMem hω]

private lemma integrable_mulLogBandGap {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    {X : Ω → ℝ} (hX_int : Integrable X μ) (hXlog_int : Integrable (fun ω ↦ X ω * log (X ω)) μ)
    (n : ℕ) :
    Integrable (mulLogBandGap (μ[X | m]) X n) μ := by
  let M : Ω → ℝ := μ[X | m]
  let low : ℝ := 1 / ((n : ℝ) + 1)
  let high : ℝ := (n : ℝ) + 1
  let En : Set Ω := {ω | low ≤ M ω ∧ M ω ≤ high}
  have hMm : Measurable[m] M := stronglyMeasurable_condExp.measurable
  have hEnm : MeasurableSet[m] En := (hMm measurableSet_Ici).inter (hMm measurableSet_Iic)
  let S : Ω → ℝ := En.indicator (fun ω ↦ log (M ω) + 1)
  let C₀ : Ω → ℝ := En.indicator (fun ω ↦ M ω * log (M ω) - (log (M ω) + 1) * M ω)
  have hSm : Measurable[m] S := ((hMm.log).add_const 1).indicator hEnm
  have hC₀m : Measurable[m] C₀ :=
    (((hMm.mul hMm.log).sub ((hMm.log.add_const 1).mul hMm))).indicator hEnm
  let B : ℝ := |log low| + |log high| + 1
  have hlog_bdd : ∀ ω ∈ En, |log (M ω)| ≤ |log low| + |log high| := by
    intro ω hω
    have hM_pos : 0 < M ω := lt_of_lt_of_le (by positivity) hω.1
    have h1 := Real.log_le_log (by positivity) hω.1
    have h2 := Real.log_le_log hM_pos hω.2
    rw [abs_le]
    exact ⟨by linarith [neg_abs_le (log low), abs_nonneg (log high)],
      by linarith [le_abs_self (log high), abs_nonneg (log low)]⟩
  have hS_bdd : ∀ ω, ‖S ω‖ ≤ B := by
    intro ω; rw [Real.norm_eq_abs]
    by_cases hω : ω ∈ En
    · simp only [S, indicator_of_mem hω, B]
      linarith [abs_add_le (log (M ω)) 1, abs_one (α := ℝ), hlog_bdd ω hω]
    · simp only [S, indicator_of_notMem hω, abs_zero, B]; positivity
  have hC₀_bdd : ∀ ω, ‖C₀ ω‖ ≤ high * B + B * high := by
    intro ω; rw [Real.norm_eq_abs]
    by_cases hω : ω ∈ En
    · simp only [C₀, indicator_of_mem hω]
      have hM_pos : 0 < M ω := lt_of_lt_of_le (by positivity) hω.1
      have h1 : |M ω * log (M ω)| ≤ high * B := by
        rw [abs_mul, abs_of_pos hM_pos]
        exact mul_le_mul hω.2 (by linarith [hlog_bdd ω hω]) (abs_nonneg _) (by positivity)
      have h2 : |(log (M ω) + 1) * M ω| ≤ B * high := by
        rw [abs_mul, abs_of_pos hM_pos]
        have h3 : |log (M ω) + 1| ≤ B := by
          linarith [abs_add_le (log (M ω)) 1, abs_one (α := ℝ), hlog_bdd ω hω]
        exact mul_le_mul h3 hω.2 hM_pos.le (by positivity)
      linarith [abs_sub (M ω * log (M ω)) ((log (M ω) + 1) * M ω)]
    · simp only [C₀, indicator_of_notMem hω, abs_zero]; positivity
  have hint_SX : Integrable (S * X) μ :=
    hX_int.bdd_mul ((hSm.stronglyMeasurable.mono hm).aestronglyMeasurable)
      (Eventually.of_forall hS_bdd)
  have hint_C₀ : Integrable C₀ μ :=
    (integrable_const (high * B + B * high)).mono'
      ((hC₀m.stronglyMeasurable.mono hm).aestronglyMeasurable) (Eventually.of_forall hC₀_bdd)
  have hint_ind_Xlog : Integrable (En.indicator (fun ω ↦ X ω * log (X ω))) μ :=
    hXlog_int.indicator (hm En hEnm)
  have heq : mulLogBandGap (μ[X | m]) X n =
      En.indicator (fun ω ↦ X ω * log (X ω)) - S * X - C₀ := by
    funext ω
    simp only [Pi.sub_apply, Pi.mul_apply]
    dsimp [mulLogBandGap, En, S, C₀, low, high, M]
    by_cases hω : (1 / ((n : ℝ) + 1) ≤ μ[X | m] ω ∧ μ[X | m] ω ≤ (n : ℝ) + 1)
    · rw [indicator_of_mem hω, indicator_of_mem hω, indicator_of_mem hω, indicator_of_mem hω]
      ring
    · rw [indicator_of_notMem hω, indicator_of_notMem hω, indicator_of_notMem hω,
        indicator_of_notMem hω]
      ring
  rw [heq]
  exact (hint_ind_Xlog.sub hint_SX).sub hint_C₀

private lemma setIntegral_mulLogBandGap_eq {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    {X : Ω → ℝ} (hX_int : Integrable X μ) (hXlog_int : Integrable (fun ω ↦ X ω * log (X ω)) μ)
    (n : ℕ) {B : Set Ω} (hBm : MeasurableSet[m] B)
    (hBsub : ∀ ω ∈ B, 1 / ((n : ℝ) + 1) ≤ μ[X | m] ω ∧ μ[X | m] ω ≤ (n : ℝ) + 1) :
    ∫ ω in B, mulLogBandGap (μ[X | m]) X n ω ∂μ =
      ∫ ω in B, (μ[fun ω ↦ X ω * log (X ω) | m] ω - μ[X | m] ω * log (μ[X | m] ω)) ∂μ := by
  let M : Ω → ℝ := μ[X | m]
  let low : ℝ := 1 / ((n : ℝ) + 1)
  let high : ℝ := (n : ℝ) + 1
  let En : Set Ω := {ω | low ≤ M ω ∧ M ω ≤ high}
  have hMm : Measurable[m] M := stronglyMeasurable_condExp.measurable
  have hEnm : MeasurableSet[m] En := (hMm measurableSet_Ici).inter (hMm measurableSet_Iic)
  let S : Ω → ℝ := En.indicator (fun ω ↦ log (M ω) + 1)
  let C₀ : Ω → ℝ := En.indicator (fun ω ↦ M ω * log (M ω) - (log (M ω) + 1) * M ω)
  have hSm : Measurable[m] S := ((hMm.log).add_const 1).indicator hEnm
  have hC₀m : Measurable[m] C₀ :=
    (((hMm.mul hMm.log).sub ((hMm.log.add_const 1).mul hMm))).indicator hEnm
  let K : ℝ := |log low| + |log high| + 1
  have hlog_bdd : ∀ ω ∈ En, |log (M ω)| ≤ |log low| + |log high| := by
    intro ω hω
    have hM_pos : 0 < M ω := lt_of_lt_of_le (by positivity) hω.1
    have h1 := Real.log_le_log (by positivity) hω.1
    have h2 := Real.log_le_log hM_pos hω.2
    rw [abs_le]
    exact ⟨by linarith [neg_abs_le (log low), abs_nonneg (log high)],
      by linarith [le_abs_self (log high), abs_nonneg (log low)]⟩
  have hS_bdd : ∀ ω, ‖S ω‖ ≤ K := by
    intro ω; rw [Real.norm_eq_abs]
    by_cases hω : ω ∈ En
    · simp only [S, indicator_of_mem hω, K]
      linarith [abs_add_le (log (M ω)) 1, abs_one (α := ℝ), hlog_bdd ω hω]
    · simp only [S, indicator_of_notMem hω, abs_zero, K]; positivity
  have hC₀_bdd : ∀ ω, ‖C₀ ω‖ ≤ high * K + K * high := by
    intro ω; rw [Real.norm_eq_abs]
    by_cases hω : ω ∈ En
    · simp only [C₀, indicator_of_mem hω]
      have hM_pos : 0 < M ω := lt_of_lt_of_le (by positivity) hω.1
      have h1 : |M ω * log (M ω)| ≤ high * K := by
        rw [abs_mul, abs_of_pos hM_pos]
        exact mul_le_mul hω.2 (by linarith [hlog_bdd ω hω]) (abs_nonneg _) (by positivity)
      have h2 : |(log (M ω) + 1) * M ω| ≤ K * high := by
        rw [abs_mul, abs_of_pos hM_pos]
        have h3 : |log (M ω) + 1| ≤ K := by
          linarith [abs_add_le (log (M ω)) 1, abs_one (α := ℝ), hlog_bdd ω hω]
        exact mul_le_mul h3 hω.2 hM_pos.le (by positivity)
      linarith [abs_sub (M ω * log (M ω)) ((log (M ω) + 1) * M ω)]
    · simp only [C₀, indicator_of_notMem hω, abs_zero]; positivity
  have hint_SX : Integrable (S * X) μ :=
    hX_int.bdd_mul ((hSm.stronglyMeasurable.mono hm).aestronglyMeasurable)
      (Eventually.of_forall hS_bdd)
  have hint_C₀ : Integrable C₀ μ :=
    (integrable_const (high * K + K * high)).mono'
      ((hC₀m.stronglyMeasurable.mono hm).aestronglyMeasurable) (Eventually.of_forall hC₀_bdd)
  have hce_SX : μ[S * X | m] =ᵐ[μ] S * M :=
    condExp_mul_of_stronglyMeasurable_left hSm.stronglyMeasurable hint_SX hX_int
  have heq_on_B : ∀ ω ∈ B, mulLogBandGap M X n ω =
      (((fun ω ↦ X ω * log (X ω)) - S * X) - C₀) ω := by
    intro ω hωB
    have hωEn : ω ∈ En := hBsub ω hωB
    simp only [Pi.sub_apply, Pi.mul_apply]
    dsimp [mulLogBandGap, En, S, C₀, low, high] at hωEn ⊢
    rw [indicator_of_mem hωEn, indicator_of_mem hωEn, indicator_of_mem hωEn]
    ring
  rw [setIntegral_congr_fun (hm B hBm) heq_on_B]
  have hint_Mlog : IntegrableOn (fun ω ↦ M ω * log (M ω)) B μ := by
    refine IntegrableOn.of_bound (measure_lt_top μ B)
      (((hMm.mul hMm.log).mono hm le_rfl).stronglyMeasurable.aestronglyMeasurable)
      (high * K) (ae_restrict_of_forall_mem (hm B hBm) fun ω hωB ↦ ?_)
    have hωEn : ω ∈ En := hBsub ω hωB
    rw [Real.norm_eq_abs, abs_mul]
    have hM_pos : 0 < M ω := lt_of_lt_of_le (by positivity) hωEn.1
    rw [abs_of_pos hM_pos]
    exact mul_le_mul hωEn.2 (by linarith [hlog_bdd ω hωEn]) (abs_nonneg _) (by positivity)
  have hint_SM : IntegrableOn (S * M) B μ := by
    refine IntegrableOn.of_bound (measure_lt_top μ B)
      (((hSm.mul hMm).mono hm le_rfl).stronglyMeasurable.aestronglyMeasurable)
      (K * high) (ae_restrict_of_forall_mem (hm B hBm) fun ω hωB ↦ ?_)
    have hωEn : ω ∈ En := hBsub ω hωB
    simp only [Pi.mul_apply]
    rw [Real.norm_eq_abs, abs_mul]
    have hM_pos : 0 < M ω := lt_of_lt_of_le (by positivity) hωEn.1
    rw [abs_of_pos hM_pos]
    have hSω : |S ω| ≤ K := by simpa [Real.norm_eq_abs] using hS_bdd ω
    exact mul_le_mul hSω hωEn.2 hM_pos.le (by positivity)
  have h1 : ∫ ω in B, (((fun ω ↦ X ω * log (X ω)) - S * X) - C₀) ω ∂μ =
      (∫ ω in B, X ω * log (X ω) ∂μ - ∫ ω in B, (S * X) ω ∂μ) - ∫ ω in B, C₀ ω ∂μ := by
    have h1a := integral_sub (μ := μ.restrict B)
      ((hXlog_int.sub hint_SX).integrableOn) hint_C₀.integrableOn
    have h1b := integral_sub (μ := μ.restrict B) hXlog_int.integrableOn hint_SX.integrableOn
    simpa only [Pi.sub_apply] using h1a.trans (congrArg (· - ∫ ω in B, C₀ ω ∂μ) h1b)
  have h2 : ∫ ω in B, (μ[fun ω ↦ X ω * log (X ω) | m] ω - M ω * log (M ω)) ∂μ =
      (∫ ω in B, μ[fun ω ↦ X ω * log (X ω) | m] ω ∂μ - ∫ ω in B, (S * M) ω ∂μ) -
        ∫ ω in B, C₀ ω ∂μ := by
    have hsub_eq : (fun ω ↦ μ[fun ω ↦ X ω * log (X ω) | m] ω - M ω * log (M ω)) =ᵐ[μ.restrict B]
        ((μ[fun ω ↦ X ω * log (X ω) | m] - S * M) - C₀) := by
      rw [EventuallyEq, ae_restrict_iff' (hm B hBm)]
      filter_upwards with ω hωB
      have hωEn : ω ∈ En := hBsub ω hωB
      simp only [Pi.sub_apply, Pi.mul_apply, S, C₀, indicator_of_mem hωEn]
      ring
    have h2a := integral_sub (μ := μ.restrict B)
      (f := μ[fun ω ↦ X ω * log (X ω) | m] - S * M) (g := C₀)
      (integrable_condExp.integrableOn.sub hint_SM) hint_C₀.integrableOn
    have h2b := integral_sub (μ := μ.restrict B)
      (f := μ[fun ω ↦ X ω * log (X ω) | m]) (g := S * M)
      integrable_condExp.integrableOn hint_SM
    rw [integral_congr_ae hsub_eq]
    simpa only [Pi.sub_apply] using h2a.trans (congrArg (· - ∫ ω in B, C₀ ω ∂μ) h2b)
  rw [h1, h2, ← setIntegral_condExp hm hXlog_int hBm, ← setIntegral_condExp hm hint_SX hBm,
    setIntegral_congr_ae (hm B hBm) (hce_SX.mono fun ω h _ ↦ h)]

/-- Conditional Jensen inequality for $x \mapsto x \log x$: for a nonnegative integrable random
variable $X \ge 0$ with $X \log X$ integrable,
$$\mathbb{E}[X \mid m] \log(\mathbb{E}[X \mid m]) \le \mathbb{E}[X \log X \mid m]$$
holds $\mu$-almost surely. -/
theorem condExp_mul_log_ge {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    {X : Ω → ℝ} (hX_nonneg : ∀ ω, 0 ≤ X ω)
    (hX_int : Integrable X μ) (hXlog_int : Integrable (fun ω ↦ X ω * log (X ω)) μ) :
    ∀ᵐ ω ∂μ, μ[X | m] ω * log (μ[X | m] ω) ≤ μ[fun ω ↦ X ω * log (X ω) | m] ω := by
  let M : Ω → ℝ := μ[X | m]
  let L : Ω → ℝ := μ[fun ω ↦ X ω * log (X ω) | m]
  have hMm : Measurable[m] M := stronglyMeasurable_condExp.measurable
  have hLm : Measurable[m] L := stronglyMeasurable_condExp.measurable
  have hM_nn : (0 : Ω → ℝ) ≤ᵐ[μ] M := condExp_nonneg (μ := μ) (Eventually.of_forall hX_nonneg)
  have hcase0 := condExp_mul_log_eq_zero_of_condExp_eq_zero (m₀ := m₀) hm hX_nonneg hX_int hXlog_int
  have hcasePos : ∀ n : ℕ, ∀ᵐ ω ∂μ,
      1 / ((n : ℝ) + 1) ≤ M ω → M ω ≤ (n : ℝ) + 1 → M ω * log (M ω) ≤ L ω := by
    intro n
    let low : ℝ := 1 / ((n : ℝ) + 1)
    let high : ℝ := (n : ℝ) + 1
    let B : Set Ω := {ω | low ≤ M ω ∧ M ω ≤ high ∧ L ω < M ω * log (M ω)}
    have hBm : MeasurableSet[m] B :=
      (hMm measurableSet_Ici).inter
        ((hMm measurableSet_Iic).inter (measurableSet_lt hLm (hMm.mul hMm.log)))
    have hBsub : ∀ ω ∈ B, low ≤ M ω ∧ M ω ≤ high := fun _ hω ↦ ⟨hω.1, hω.2.1⟩
    have hint_eq := setIntegral_mulLogBandGap_eq (m₀ := m₀) hm hX_int hXlog_int n hBm hBsub
    have hint_nonneg : 0 ≤ ∫ ω in B, mulLogBandGap M X n ω ∂μ :=
      setIntegral_nonneg (hm B hBm) fun ω _ ↦ mulLogBandGap_nonneg hX_nonneg n ω
    have hμB : μ B = 0 := by
      by_contra hne
      have hMlog_bdd : ∀ ω ∈ B, ‖M ω * log (M ω)‖ ≤ high * (|log low| + |log high|) := by
        intro ω hω
        rw [Real.norm_eq_abs, abs_mul]
        have hM_pos : 0 < M ω := lt_of_lt_of_le (by positivity) hω.1
        rw [abs_of_pos hM_pos]
        have h1 := Real.log_le_log (by positivity) hω.1
        have h2 := Real.log_le_log hM_pos hω.2.1
        have habs_log : |log (M ω)| ≤ |log low| + |log high| := by
          rw [abs_le]
          exact ⟨by linarith [neg_abs_le (log low), abs_nonneg (log high)],
            by linarith [le_abs_self (log high), abs_nonneg (log low)]⟩
        exact mul_le_mul hω.2.1 habs_log (abs_nonneg _) (by positivity)
      have hint_Mlog : IntegrableOn (fun ω ↦ M ω * log (M ω)) B μ :=
        IntegrableOn.of_bound (measure_lt_top μ B)
          (((hMm.mul hMm.log).mono hm le_rfl).stronglyMeasurable.aestronglyMeasurable)
          (high * (|log low| + |log high|))
          (ae_restrict_of_forall_mem (hm B hBm) hMlog_bdd)
      have hint_pos_diff : IntegrableOn (fun ω ↦ M ω * log (M ω) - L ω) B μ :=
        hint_Mlog.sub integrable_condExp.integrableOn
      have hsupp : Function.support (fun ω ↦ M ω * log (M ω) - L ω) ∩ B = B := by
        ext ω
        simp only [mem_inter_iff, Function.mem_support, sub_ne_zero, and_iff_right_iff_imp]
        intro hω
        exact hω.2.2.ne'
      have hint_pos : 0 < ∫ ω in B, (M ω * log (M ω) - L ω) ∂μ := by
        rw [setIntegral_pos_iff_support_of_nonneg_ae
          (ae_restrict_of_forall_mem (hm B hBm) fun _ hω ↦ (sub_pos.2 hω.2.2).le)
          hint_pos_diff, hsupp]
        exact pos_iff_ne_zero.2 hne
      have hint_neg : ∫ ω in B, (L ω - M ω * log (M ω)) ∂μ < 0 := by
        have hneg_fn : (fun ω ↦ L ω - M ω * log (M ω)) = fun ω ↦ -(M ω * log (M ω) - L ω) := by
          funext ω; ring
        rw [hneg_fn, integral_neg]
        linarith
      linarith
    have hae_notB : ∀ᵐ ω ∂μ, ω ∉ B := by
      rw [ae_iff]
      have hset : {a | ¬a ∉ B} = B := by ext a; simp
      rw [hset]
      exact hμB
    filter_upwards [hae_notB] with ω hnotB hlow hhigh
    by_contra hlt; push Not at hlt; exact hnotB ⟨hlow, hhigh, hlt⟩
  have hcasePosAll : ∀ᵐ ω ∂μ, ∀ n : ℕ,
      1 / ((n : ℝ) + 1) ≤ M ω → M ω ≤ (n : ℝ) + 1 → M ω * log (M ω) ≤ L ω :=
    ae_all_iff.mpr hcasePos
  filter_upwards [hcase0, hcasePosAll, hM_nn] with ω h0 hpos hMω
  simp only [Pi.zero_apply] at hMω
  by_cases hM0 : M ω = 0
  · rw [show μ[X | m] ω = M ω from rfl, hM0, zero_mul, (h0 hM0).2]
  · have hMpos : 0 < M ω := lt_of_le_of_ne hMω (Ne.symm hM0)
    obtain ⟨n, hn⟩ := exists_nat_gt (max (M ω) (M ω)⁻¹)
    have hn_high : M ω ≤ (n : ℝ) + 1 :=
      le_trans (le_max_left _ _) (le_trans hn.le (by linarith))
    have hn_low : 1 / ((n : ℝ) + 1) ≤ M ω := by
      have hinv_le : (M ω)⁻¹ ≤ (n : ℝ) + 1 :=
        le_trans (le_max_right _ _) (le_trans hn.le (by linarith))
      rw [one_div]
      exact (inv_le_comm₀ hMpos (by positivity)).mp hinv_le
    exact hpos n hn_low hn_high

/-- Equality case of conditional Jensen for $x \mapsto x \log x$: if
$\mathbb{E}[X \mid m] \log(\mathbb{E}[X \mid m]) = \mathbb{E}[X \log X \mid m]$ holds
$\mu$-almost surely on an $m$-measurable event $E$, then $X = \mathbb{E}[X \mid m]$ holds
$\mu$-almost surely on $E$. -/
theorem ae_eq_condExp_of_condExp_mul_log_eq {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    {X : Ω → ℝ} (hX_nonneg : ∀ ω, 0 ≤ X ω)
    (hX_int : Integrable X μ) (hXlog_int : Integrable (fun ω ↦ X ω * log (X ω)) μ)
    {E : Set Ω} (hEm : MeasurableSet[m] E)
    (heq : ∀ᵐ ω ∂μ, ω ∈ E →
      μ[X | m] ω * log (μ[X | m] ω) = μ[fun ω ↦ X ω * log (X ω) | m] ω) :
    ∀ᵐ ω ∂μ, ω ∈ E → X ω = μ[X | m] ω := by
  let M : Ω → ℝ := μ[X | m]
  let L : Ω → ℝ := μ[fun ω ↦ X ω * log (X ω) | m]
  have hMm : Measurable[m] M := stronglyMeasurable_condExp.measurable
  have hM_nn : (0 : Ω → ℝ) ≤ᵐ[μ] M := condExp_nonneg (μ := μ) (Eventually.of_forall hX_nonneg)
  have hcase0 := condExp_mul_log_eq_zero_of_condExp_eq_zero (m₀ := m₀) hm hX_nonneg hX_int hXlog_int
  have hcasePos : ∀ n : ℕ, ∀ᵐ ω ∂μ,
      ω ∈ E → 1 / ((n : ℝ) + 1) ≤ M ω → M ω ≤ (n : ℝ) + 1 → X ω = M ω := by
    intro n
    let low : ℝ := 1 / ((n : ℝ) + 1)
    let high : ℝ := (n : ℝ) + 1
    let En : Set Ω := E ∩ {ω | low ≤ M ω ∧ M ω ≤ high}
    have hEnm : MeasurableSet[m] En :=
      hEm.inter ((hMm measurableSet_Ici).inter (hMm measurableSet_Iic))
    have hgap_int := integrable_mulLogBandGap (m₀ := m₀) hm hX_int hXlog_int n
    have hint_eq := setIntegral_mulLogBandGap_eq (m₀ := m₀) hm hX_int hXlog_int n hEnm
      (fun _ hω ↦ hω.2)
    have hae_rhs : (fun ω ↦ L ω - M ω * log (M ω)) =ᵐ[μ.restrict En] 0 := by
      rw [EventuallyEq, ae_restrict_iff' (hm En hEnm)]
      filter_upwards [heq] with ω heqω hω
      simp only [Pi.zero_apply, sub_eq_zero]
      exact (heqω hω.1).symm
    have hint_zero : ∫ ω in En, mulLogBandGap M X n ω ∂μ = 0 := by
      rw [hint_eq, integral_congr_ae hae_rhs]
      simp
    have hae_gap : mulLogBandGap M X n =ᵐ[μ.restrict En] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (Eventually.of_forall (mulLogBandGap_nonneg hX_nonneg n))
        hgap_int.integrableOn).1 hint_zero
    rw [EventuallyEq, ae_restrict_iff' (hm En hEnm)] at hae_gap
    filter_upwards [hae_gap] with ω hω hE hlow hhigh
    have hmem : ω ∈ En := ⟨hE, hlow, hhigh⟩
    have h0 := hω hmem
    dsimp [mulLogBandGap, low, high] at h0
    rw [indicator_of_mem (s := {ω | low ≤ M ω ∧ M ω ≤ high}) ⟨hlow, hhigh⟩] at h0
    by_contra hne
    have hM_pos : 0 < M ω := lt_of_lt_of_le (by positivity) hlow
    linarith [mul_log_subgradient_lt (hX_nonneg ω) hM_pos hne]
  have hcasePosAll : ∀ᵐ ω ∂μ, ∀ n : ℕ,
      ω ∈ E → 1 / ((n : ℝ) + 1) ≤ M ω → M ω ≤ (n : ℝ) + 1 → X ω = M ω :=
    ae_all_iff.mpr hcasePos
  filter_upwards [hcase0, hcasePosAll, hM_nn] with ω h0 hpos hMω hE
  simp only [Pi.zero_apply] at hMω
  by_cases hM0 : M ω = 0
  · rw [show μ[X | m] ω = M ω from rfl, hM0]; exact (h0 hM0).1
  · have hMpos : 0 < M ω := lt_of_le_of_ne hMω (Ne.symm hM0)
    obtain ⟨n, hn⟩ := exists_nat_gt (max (M ω) (M ω)⁻¹)
    have hn_high : M ω ≤ (n : ℝ) + 1 :=
      le_trans (le_max_left _ _) (le_trans hn.le (by linarith))
    have hn_low : 1 / ((n : ℝ) + 1) ≤ M ω := by
      have hinv_le : (M ω)⁻¹ ≤ (n : ℝ) + 1 :=
        le_trans (le_max_right _ _) (le_trans hn.le (by linarith))
      rw [one_div]
      exact (inv_le_comm₀ hMpos (by positivity)).mp hinv_le
    exact hpos n hE hn_low hn_high

/-- Strict conditional Jensen inequality for $x \mapsto x \log x$ on an $m$-measurable event
$E$ where $X$ does not agree $\mu$-almost surely with $\mathbb{E}[X \mid m]$. -/
theorem condExp_mul_log_gt_of_not_measurable {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    {X : Ω → ℝ} (hX_nonneg : ∀ ω, 0 ≤ X ω)
    (hX_int : Integrable X μ) (hXlog_int : Integrable (fun ω ↦ X ω * log (X ω)) μ)
    {E : Set Ω} (hEm : MeasurableSet[m] E)
    (hnot_const : ¬ ∀ᵐ ω ∂μ, ω ∈ E → X ω = μ[X | m] ω) :
    ∃ F : Set Ω, MeasurableSet[m] F ∧ F ⊆ E ∧ 0 < μ F ∧
      ∀ ω ∈ F, μ[X | m] ω * log (μ[X | m] ω) < μ[fun ω ↦ X ω * log (X ω) | m] ω := by
  let M : Ω → ℝ := μ[X | m]
  let L : Ω → ℝ := μ[fun ω ↦ X ω * log (X ω) | m]
  have hMm : Measurable[m] M := stronglyMeasurable_condExp.measurable
  have hLm : Measurable[m] L := stronglyMeasurable_condExp.measurable
  let F : Set Ω := E ∩ {ω | M ω * log (M ω) < L ω}
  have hFm : MeasurableSet[m] F := hEm.inter (measurableSet_lt (hMm.mul hMm.log) hLm)
  refine ⟨F, hFm, inter_subset_left, ?_, fun _ hω ↦ hω.2⟩
  by_contra hμF
  rw [not_lt, nonpos_iff_eq_zero] at hμF
  have hae_notF : ∀ᵐ ω ∂μ, ω ∉ F := by
    rw [ae_iff]
    have hset : {a | ¬a ∉ F} = F := by ext a; simp
    rw [hset]
    exact hμF
  have hae_eq : ∀ᵐ ω ∂μ, ω ∈ E → M ω * log (M ω) = L ω := by
    filter_upwards [condExp_mul_log_ge (m₀ := m₀) hm hX_nonneg hX_int hXlog_int,
      hae_notF] with ω hle hnotF hE
    have hge : L ω ≤ M ω * log (M ω) := by
      by_contra hlt; push Not at hlt; exact hnotF ⟨hE, hlt⟩
    exact le_antisymm hle hge
  exact hnot_const
    (ae_eq_condExp_of_condExp_mul_log_eq (m₀ := m₀) hm hX_nonneg hX_int hXlog_int hEm hae_eq)

end ConditionalJensenMulLog

end Papers.arxiv_2509_19491
