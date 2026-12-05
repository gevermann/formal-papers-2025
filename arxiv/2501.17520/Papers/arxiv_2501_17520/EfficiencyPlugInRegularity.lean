module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angel Reyero-Lobo, Pierre Neuvial, Bertrand
   Thirion, "Conditional Feature Importance revisited: Double Robustness, Efficiency and
   Inference", arXiv:2501.17520 (v5), https://arxiv.org/abs/2501.17520v5. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_17520.EfficiencyPlugInConditions

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.FactorsThrough

/-!
# Quadratic-Loss Bounded-Density Regularity and `L⁴` Consistency (`arXiv:2501.17520`)

Quadratic-loss weak influence consistency via `L⁴(P₀)` convergence
(`hasWeakInfluenceConsistency_sq_of_tendsto_l4`), conditional-expectation `L²` orthogonality and
Pythagorean identities (`integral_mul_sub_eq_zero_of_condExp`, `integral_sq_sub_eq_of_condExp`),
and bounded-density quadratic-loss regularity (`expectedLoss_sq_withDensity_sub_le`,
`hasContinuousLossGateauxDeriv_sq_withDensity`,
`hasLipschitzRiskMinimizer_sq_withDensity_of_condExp`) for Section 4.1 (`\label{th:asymp_eff}`,
lines 502–520) and Appendix E (`\label{sect:proofTheo}`, lines 1186–1255) of `arXiv:2501.17520v5`.

## Main declarations

- **Weak influence consistency**: `hasWeakInfluenceConsistency_sq_of_tendsto_l4`.
- **Conditional-expectation `L²` identities**: `integral_mul_sub_eq_zero_of_condExp`,
  `integral_sq_sub_eq_of_condExp`.
- **Bounded-density regularity**: `expectedLoss_sq_withDensity_sub_le`,
  `hasContinuousLossGateauxDeriv_sq_withDensity`,
  `hasLipschitzRiskMinimizer_sq_withDensity_of_condExp`.
-/

public section

namespace Papers.arxiv_2501_17520

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-! ### 1. Quadratic-loss regularity and conditional-expectation lemmas -/

section Conditions
variable {α : Type*} [MeasurableSpace α]

private abbrev sqL (a b : ℝ) : ℝ := (a - b) ^ 2
private noncomputable abbrev withD (P₀ : Measure (α × ℝ)) (w : α × ℝ → ℝ≥0) :
    Measure (α × ℝ) := P₀.withDensity fun z ↦ (w z : ℝ≥0∞)
private abbrev comapPi {β : Type*} [MeasurableSpace β] (π : α → β) :
    MeasurableSpace (α × ℝ) :=
  MeasurableSpace.comap (fun z : α × ℝ ↦ π z.1) inferInstance
private lemma measurable_withDensity_sq {P₀ : Measure (α × ℝ)} {w : α × ℝ → ℝ≥0} {B : ℝ≥0}
    (hw : Measurable w) (hwB : ∀ z, w z ≤ B) {g : α × ℝ → ℝ} (hg : Integrable g P₀) :
    Integrable (fun z ↦ (w z : ℝ) * g z) P₀ :=
  (hg.norm.const_mul (B : ℝ)).mono' (hw.coe_nnreal_real.aestronglyMeasurable.mul hg.1)
    (.of_forall fun z ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (NNReal.coe_nonneg _)]
      exact mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (hwB z)) (abs_nonneg _))

/-- Quadratic-loss `HasWeakInfluenceConsistency` via `L⁴(P₀)` predictor convergence to zero. -/
theorem hasWeakInfluenceConsistency_sq_of_tendsto_l4 [MeasurableSingletonClass α]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsFiniteMeasure (P n)] {P₀ : Measure (α × ℝ)} [IsProbabilityMeasure P₀]
    {fHat : ∀ n, Ω n → α → ℝ} {f₀ : α → ℝ} (hfMeas : ∀ n ω, Measurable (fHat n ω))
    (hf₀Meas : Measurable f₀) (hYL2 : MemLp Prod.snd 2 P₀)
    (hf₀L2 : MemLp (fun z ↦ f₀ z.1) 2 P₀) (hr₀4 : Integrable (fun z ↦ (f₀ z.1 - z.2) ^ 4) P₀)
    (hΔL2 : ∀ n ω, MemLp (fun z ↦ fHat n ω z.1 - f₀ z.1) 2 P₀)
    (hΔ4 : ∀ n ω, Integrable (fun z ↦ (fHat n ω z.1 - f₀ z.1) ^ 4) P₀) (hTend4 : ∀ η > 0,
      Tendsto (fun n ↦ (P n).real {ω | η ≤ ∫ z, (fHat n ω z.1 - f₀ z.1) ^ 4 ∂P₀}) atTop (𝓝 0)) :
    HasWeakInfluenceConsistency P (fun a b ↦ (a - b) ^ 2) P₀ fHat f₀ := by
  let U n (ω : Ω n) (z : α × ℝ) := (fHat n ω z.1 - z.2) ^ 2 - (f₀ z.1 - z.2) ^ 2
  have hUM n ω : Measurable (U n ω) := have := hfMeas n ω; by fun_prop
  have hUBnd n ω {t : ℝ} (ht : 0 < t) z :
      U n ω z ^ 2 ≤ (2 + 4 / t) * (fHat n ω z.1 - f₀ z.1) ^ 4 + 4 * t * (f₀ z.1 - z.2) ^ 4 := by
    let d := fHat n ω z.1 - f₀ z.1; let r := f₀ z.1 - z.2
    have hy : 8 * (d ^ 2 * r ^ 2) ≤ (4 / t) * d ^ 4 + 4 * t * r ^ 4 := by
      rw [div_mul_eq_mul_div, div_add' _ _ _ ht.ne', le_div_iff₀ ht]
      nlinarith [sq_nonneg (2 * d ^ 2 - 2 * t * r ^ 2)]
    rw [show U n ω z = d ^ 2 + 2 * d * r by dsimp [U, d, r]; ring]
    nlinarith [sq_nonneg (d ^ 2 - 2 * d * r)]
  have hUL2 n ω : MemLp (U n ω) 2 P₀ := (memLp_two_iff_integrable_sq
    (hUM n ω).aestronglyMeasurable).mpr (((hΔ4 n ω).const_mul (2 + 4 / 1)).add (hr₀4.const_mul 4)
      |>.mono' ((hUM n ω).pow_const 2).aestronglyMeasurable (.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; simpa using hUBnd n ω one_pos z))
  have hDiffEq n ω z : lossInfluenceDiff sqL (fHat n ω) f₀ P₀ z = U n ω z - ∫ w, U n ω w ∂P₀ := by
    have h1 : Integrable (fun z : α × ℝ ↦ (fHat n ω z.1 - z.2) ^ 2) P₀ :=
      (((hΔL2 n ω).add hf₀L2).sub hYL2).integrable_sq.congr (.of_forall fun _ ↦ by dsimp; ring)
    have h0 : Integrable (fun z : α × ℝ ↦ (f₀ z.1 - z.2) ^ 2) P₀ := (hf₀L2.sub hYL2).integrable_sq
    rw [lossInfluenceDiff_def, lossGateauxDeriv_eq _ _ _ z h1, lossGateauxDeriv_eq _ _ _ z h0,
      expectedLoss_def, expectedLoss_def, integral_sub h1 h0]; dsimp [U]; ring
  refine ⟨fun n ω ↦ (funext (hDiffEq n ω)) ▸ (hUL2 n ω).sub (memLp_const _), fun ε hε ↦ ?_⟩
  let R4 := (∫ z, (f₀ z.1 - z.2) ^ 4 ∂P₀) + 1; let t := ε / (8 * R4)
  have hR4 : 0 < R4 := add_pos_of_nonneg_of_pos (integral_nonneg fun _ ↦ by positivity) one_pos
  have ht : 0 < t := by positivity
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hTend4 (ε / (2 * (2 + 4 / t))) (by positivity)) (.of_forall fun _ ↦ measureReal_nonneg)
    (.of_forall fun n ↦ ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun ω hω ↦ ?_))
  change ε ≤ _ at hω; change _ ≤ ∫ z, (fHat n ω z.1 - f₀ z.1) ^ 4 ∂P₀
  have hVar : (∫ z, lossInfluenceDiff sqL (fHat n ω) f₀ P₀ z ^ 2 ∂P₀) ≤ ∫ z, U n ω z ^ 2 ∂P₀ := by
    simp_rw [hDiffEq n ω]; linarith [variance_eq_sub (hUL2 n ω),
      variance_eq_integral (μ := P₀) (hUM n ω).aemeasurable, sq_nonneg (∫ w, U n ω w ∂P₀),
      show ∫ z, (U n ω ^ 2) z ∂P₀ = ∫ z, U n ω z ^ 2 ∂P₀ from rfl]
  have hd1 := (hΔ4 n ω).const_mul (2 + 4 / t); have hd2 := hr₀4.const_mul (4 * t)
  have hIntU := (integral_mono (hUL2 n ω).integrable_sq (hd1.add hd2) (hUBnd n ω ht)).trans_eq
    (by simp only [Pi.add_apply]; rw [integral_add hd1 hd2, integral_const_mul, integral_const_mul])
  have htR : 4 * t * (∫ z, (f₀ z.1 - z.2) ^ 4 ∂P₀) ≤ ε / 2 :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)).trans_eq
      (by dsimp [t, R4]; field_simp [hR4.ne']; ring)
  rw [div_le_iff₀' (by positivity)]; linarith
/-- `L²` orthogonality of an `m`-measurable factor `d` against `r - g` when `μ[r | m] =ᵐ[μ] g`. -/
theorem integral_mul_sub_eq_zero_of_condExp {Ω : Type*} {m m₀ : MeasurableSpace Ω} (hm : m ≤ m₀)
    {μ : @Measure Ω m₀} [@IsFiniteMeasure Ω m₀ μ] {d r g : Ω → ℝ} (hdM : StronglyMeasurable[m] d)
    (hgM : StronglyMeasurable[m] g) (hd2 : MemLp d 2 μ) (hr2 : MemLp r 2 μ) (hg2 : MemLp g 2 μ)
    (hce : μ[r | m] =ᵐ[μ] g) : ∫ z, d z * (r z - g z) ∂μ = 0 := by
  have hce0 : μ[fun z ↦ r z - g z | m] =ᵐ[μ] 0 := (condExp_sub (hr2.integrable one_le_two)
    (hg2.integrable one_le_two) m).trans <| by
    rw [condExp_of_stronglyMeasurable hm hgM (hg2.integrable one_le_two)]
    exact hce.mono fun _ hz ↦ sub_eq_zero.mpr hz
  rw [← integral_condExp hm]; refine integral_eq_zero_of_ae ?_
  filter_upwards [condExp_mul_of_stronglyMeasurable_left hdM (hd2.integrable_mul (hr2.sub hg2))
    ((hr2.sub hg2).integrable one_le_two), hce0] with z hz1 hz2
  exact hz1.trans (by change d z * μ[fun z ↦ r z - g z | m] z = 0; change _ = 0 at hz2; simp [hz2])
/-- Conditional-expectation Pythagorean identity for excess squared error around `gS ∘ π`. -/
theorem integral_sq_sub_eq_of_condExp {β : Type*} [MeasurableSpace β] {μ : Measure (α × ℝ)}
    [IsFiniteMeasure μ] {π : α → β} (hπ : Measurable π) {gS g : β → ℝ} (hgSM : Measurable gS)
    (hgM : Measurable g) (hSMem : MemLp (fun z ↦ gS (π z.1)) 2 μ)
    (hMem : MemLp (fun z ↦ g (π z.1)) 2 μ) (hYμ : MemLp Prod.snd 2 μ)
    (hOpt : μ[Prod.snd | MeasurableSpace.comap (fun z : α × ℝ ↦ π z.1) inferInstance] =ᵐ[μ]
      fun z ↦ gS (π z.1)) :
    (∫ z, (g (π z.1) - z.2) ^ 2 ∂μ) - ∫ z, (gS (π z.1) - z.2) ^ 2 ∂μ =
      ∫ z, (g (π z.1) - gS (π z.1)) ^ 2 ∂μ := by
  have hc0 := integral_mul_sub_eq_zero_of_condExp (hπ.comp measurable_fst).comap_le
    ((hgM.sub hgSM).stronglyMeasurable.comp_measurable (comap_measurable _))
    (hgSM.stronglyMeasurable.comp_measurable (comap_measurable _)) (hMem.sub hSMem) hYμ hSMem hOpt
  have hcI : Integrable (fun z : α × ℝ ↦
      -2 * ((g (π z.1) - gS (π z.1)) * (z.2 - gS (π z.1)))) μ :=
    ((hMem.sub hSMem).integrable_mul (hYμ.sub hSMem)).const_mul (-2 : ℝ)
  have hdSq : Integrable (fun z : α × ℝ ↦ (g (π z.1) - gS (π z.1)) ^ 2) μ :=
    (hMem.sub hSMem).integrable_sq
  have hrSq : Integrable (fun z : α × ℝ ↦ (gS (π z.1) - z.2) ^ 2) μ :=
    (hSMem.sub hYμ).integrable_sq
  have hI123 := integral_add (hdSq.add hcI) hrSq; have hI12 := integral_add hdSq hcI
  simp only [Pi.add_apply] at hI123 hI12
  rw [show (fun z : α × ℝ ↦ (g (π z.1) - z.2) ^ 2) = fun z ↦ ((g (π z.1) - gS (π z.1)) ^ 2 +
      (-2) * ((g (π z.1) - gS (π z.1)) * (z.2 - gS (π z.1)))) + (gS (π z.1) - z.2) ^ 2 by
      ext z; ring, hI123, hI12, integral_const_mul,
    show (∫ z, (g (π z.1) - gS (π z.1)) * (z.2 - gS (π z.1)) ∂μ) = 0 from hc0]; ring
/-- Young-inequality bound on quadratic-loss differences under a bounded density `w ≤ B`. -/
theorem expectedLoss_sq_withDensity_sub_le {P₀ : Measure (α × ℝ)} {f f₀ : α → ℝ}
    (hf : MemLp (fun z ↦ f z.1) 2 P₀) (hf₀ : MemLp (fun z ↦ f₀ z.1) 2 P₀)
    (hYL2 : MemLp Prod.snd 2 P₀) {w : α × ℝ → ℝ≥0} {B : ℝ≥0} (hw : Measurable w)
    (hwB : ∀ z, w z ≤ B) {t : ℝ} (ht : 0 < t) :
    |expectedLoss (fun a b ↦ (a - b) ^ 2) f (P₀.withDensity fun z ↦ (w z : ℝ≥0∞)) -
      expectedLoss (fun a b ↦ (a - b) ^ 2) f₀ (P₀.withDensity fun z ↦ (w z : ℝ≥0∞))| ≤
      (B : ℝ) * ((1 + 1 / t) * l2PredSqDist P₀ f f₀ + t * ∫ z, (f₀ z.1 - z.2) ^ 2 ∂P₀) := by
  have hfI : Integrable (fun z : α × ℝ ↦ (w z : ℝ) * (f z.1 - z.2) ^ 2) P₀ :=
    measurable_withDensity_sq hw hwB (hf.sub hYL2).integrable_sq
  have hf0I : Integrable (fun z : α × ℝ ↦ (w z : ℝ) * (f₀ z.1 - z.2) ^ 2) P₀ :=
    measurable_withDensity_sq hw hwB (hf₀.sub hYL2).integrable_sq
  have hd1 := (hf.sub hf₀).integrable_sq.const_mul (1 + 1 / t)
  have hd2 := (hf₀.sub hYL2).integrable_sq.const_mul t
  rw [expectedLoss_def, expectedLoss_def, integral_withDensity_eq_integral_smul hw,
    integral_withDensity_eq_integral_smul hw]; simp only [NNReal.smul_def, smul_eq_mul]
  rw [← integral_sub hfI hf0I]
  refine abs_integral_le_integral_abs.trans ((integral_mono (hfI.sub hf0I).abs
    ((hd1.add hd2).const_mul (B : ℝ)) fun z ↦ ?_).trans_eq (by
      simp only [Pi.add_apply]; rw [integral_const_mul, integral_add hd1 hd2, integral_const_mul,
        integral_const_mul]; rfl))
  dsimp only [Pi.sub_apply, Pi.add_apply]
  rw [← mul_sub, abs_mul, abs_of_nonneg (NNReal.coe_nonneg _)]
  refine (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (hwB z)) (abs_nonneg _)).trans
    (mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg _))
  set d := f z.1 - f₀ z.1; set r := f₀ z.1 - z.2
  have hy s (h0 : s ^ 2 = 1) : 2 * s * (d * r) ≤ (1 / t) * d ^ 2 + t * r ^ 2 := by
    rw [one_div, inv_mul_eq_div, div_add' _ _ _ ht.ne', le_div_iff₀ ht]
    nlinarith [sq_nonneg (s * d - t * r), h0]
  rw [show (f z.1 - z.2) ^ 2 - (f₀ z.1 - z.2) ^ 2 = d ^ 2 + 2 * d * r by dsimp [d, r]; ring]
  exact abs_le.mpr
    ⟨by linarith [sq_nonneg d, hy (-1) (by norm_num)], by linarith [sq_nonneg d, hy 1 (one_pow 2)]⟩
/-- Continuity of the quadratic-loss directional Gâteaux derivative on bounded-density `M`. -/
theorem hasContinuousLossGateauxDeriv_sq_withDensity {F : Set (α → ℝ)}
    {M : Set (Measure (α × ℝ))} {P₀ : Measure (α × ℝ)} {f₀ : α → ℝ}
    (hfMem : ∀ f ∈ F, MemLp (fun z ↦ f z.1) 2 P₀) (hf₀ : MemLp (fun z ↦ f₀ z.1) 2 P₀)
    (hYL2 : MemLp Prod.snd 2 P₀) (hM : ∀ Q ∈ M, ∃ (w : α × ℝ → ℝ≥0) (B : ℝ≥0),
      Measurable w ∧ (∀ z, w z ≤ B) ∧ Q = P₀.withDensity fun z ↦ (w z : ℝ≥0∞)) :
    HasContinuousLossGateauxDeriv (fun a b ↦ (a - b) ^ 2) F M P₀
      (fun d ↦ l2PredDist P₀ d 0) f₀ := by
  intro h ε hε; have hs0 := h.scale_nonneg; obtain ⟨w₁, B₁, hw₁, hw₁B, hP1⟩ := hM _ h.pos_mem
  obtain ⟨w₂, B₂, hw₂, hw₂B, hP2⟩ := hM _ h.neg_mem
  let C := h.scale * ((B₁ : ℝ) + B₂) + 1; let R0 := (∫ z, (f₀ z.1 - z.2) ^ 2 ∂P₀) + 1
  have hC : 0 < C := by positivity
  have hR0 : 0 < R0 := add_pos_of_nonneg_of_pos (integral_nonneg fun _ ↦ sq_nonneg _) one_pos
  let t := ε / (4 * C * R0); have ht : 0 < t := by positivity
  have hden : 0 < 2 * C * (1 + 1 / t) := by positivity
  refine ⟨√(ε / (2 * C * (1 + 1 / t))), Real.sqrt_pos.mpr (div_pos hε hden), fun f hf hd ↦ ?_⟩
  dsimp only at hd; rw [l2PredDist_sub_zero] at hd
  rw [lossDirGateauxDeriv_eq, lossDirGateauxDeriv_eq, ← mul_sub, hP1, hP2, abs_mul,
    abs_of_nonneg hs0]
  have hdist_sq : l2PredSqDist P₀ f f₀ < ε / (2 * C * (1 + 1 / t)) := by
    rw [← sq_l2PredDist]; nlinarith [l2PredDist_nonneg P₀ f f₀, Real.sq_sqrt (div_pos hε hden).le]
  let S := (1 + 1 / t) * l2PredSqDist P₀ f f₀ + t * ∫ z, (f₀ z.1 - z.2) ^ 2 ∂P₀
  have h1 := expectedLoss_sq_withDensity_sub_le (hfMem f hf) hf₀ hYL2 hw₁ hw₁B ht
  have h2 := expectedLoss_sq_withDensity_sub_le (hfMem f hf) hf₀ hYL2 hw₂ hw₂B ht
  have hab : |(expectedLoss sqL f (withD P₀ w₁) - expectedLoss sqL f (withD P₀ w₂)) -
      (expectedLoss sqL f₀ (withD P₀ w₁) - expectedLoss sqL f₀ (withD P₀ w₂))| ≤
      ((B₁ : ℝ) + B₂) * S := by
    rw [show ∀ a b c d : ℝ, (a - b) - (c - d) = (a - c) - (b - d) from fun _ _ _ _ ↦ by ring]
    exact (abs_sub _ _).trans (by linarith)
  have ht1 : C * ((1 + 1 / t) * l2PredSqDist P₀ f f₀) < ε / 2 := by
    rw [← mul_assoc]; exact (mul_lt_mul_of_pos_left hdist_sq (by positivity)).trans_eq
      (by field_simp [hC.ne', (by positivity : (0 : ℝ) < 1 + 1 / t).ne'])
  have ht2 : C * (t * ∫ z, (f₀ z.1 - z.2) ^ 2 ∂P₀) ≤ ε / 4 := (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) ht.le) hC.le).trans_eq
    (by dsimp [t, R0]; field_simp [hC.ne', hR0.ne'])
  have hS : 0 ≤ S := add_nonneg (mul_nonneg (by positivity) (l2PredSqDist_nonneg P₀ f f₀))
    (mul_nonneg ht.le (integral_nonneg fun z : α × ℝ ↦ sq_nonneg (f₀ z.1 - z.2)))
  nlinarith [(mul_le_mul_of_nonneg_left hab hs0).trans (show h.scale * (((B₁ : ℝ) + B₂) * S) ≤
    C * S from by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hS)]

/-- Lipschitz `L²(P₀)` stability of perturbed quadratic-risk minimizers over a factoring predictor
class `F` and bounded-density measure class `M` under `P₀[Y | π(X)] =ᵐ f₀(X)`. -/
theorem hasLipschitzRiskMinimizer_sq_withDensity_of_condExp {β : Type*} [MeasurableSpace β]
    {F : Set (α → ℝ)} {M : Set (Measure (α × ℝ))} {P₀ : Measure (α × ℝ)} [IsProbabilityMeasure P₀]
    {π : α → β} (hπ : Measurable π) {f₀ : α → ℝ} (hf₀ : MemLp (fun z ↦ f₀ z.1) 2 P₀)
    {g₀ : β → ℝ} (hg₀M : Measurable g₀) (hf₀_eq : f₀ = g₀ ∘ π)
    (hF : ∀ f ∈ F, MemLp (fun z ↦ f z.1) 2 P₀ ∧ ∃ g : β → ℝ, Measurable g ∧ f = g ∘ π)
    (hFMem : ∀ g : β → ℝ, Measurable g → MemLp (fun z ↦ g (π z.1)) 2 P₀ → (g ∘ π) ∈ F)
    (hYL2 : MemLp Prod.snd 2 P₀) (hCE : P₀[Prod.snd | MeasurableSpace.comap
      (fun z : α × ℝ ↦ π z.1) inferInstance] =ᵐ[P₀] fun z ↦ f₀ z.1)
    (hM : ∀ Q ∈ M, ∃ (w : α × ℝ → ℝ≥0) (B : ℝ≥0), Measurable w ∧ (∀ z, w z ≤ B) ∧
      Q = P₀.withDensity fun z ↦ (w z : ℝ≥0∞)) :
    HasLipschitzRiskMinimizer (fun a b ↦ (a - b) ^ 2) F M P₀
      (fun d ↦ l2PredDist P₀ d 0) f₀ := by
  intro h; have hs0 := h.scale_nonneg
  have hmπ := (hπ.comp (measurable_fst : Measurable (Prod.fst : α × ℝ → α))).comap_le
  obtain ⟨w₁, B₁, hw₁, hw₁B, hP1⟩ := hM _ h.pos_mem
  obtain ⟨w₂, B₂, hw₂, hw₂B, hP2⟩ := hM _ h.neg_mem
  have hFinD {w : α × ℝ → ℝ≥0} {B : ℝ≥0} (hwB : ∀ z, w z ≤ B) :
      IsFiniteMeasure (withD P₀ w) := by
    have hLe : withD P₀ w ≤ (B : ℝ≥0∞) • P₀ :=
      (withDensity_mono (.of_forall fun z ↦ ENNReal.coe_le_coe.mpr (hwB z))).trans_eq
        (withDensity_const _)
    exact ⟨lt_of_le_of_lt (hLe Set.univ) (by simp)⟩
  have hPosFin : IsFiniteMeasure h.posMeasure := hP1 ▸ hFinD hw₁B
  have hNegFin : IsFiniteMeasure h.negMeasure := hP2 ▸ hFinD hw₂B
  let MB := h.scale * ((B₁ : ℝ) + B₂) + 1; let δ := 1 / (2 * MB); have hMB : 0 < MB := by positivity
  let W ε z := Real.toNNReal (1 + ε * h.scale * ((w₁ z : ℝ) - (w₂ z : ℝ)))
  have hWM ε : Measurable (W ε) := (measurable_const.add
    (measurable_const.mul (hw₁.coe_nnreal_real.sub hw₂.coe_nnreal_real))).real_toNNReal
  have hWVal {ε : ℝ} (hε : |ε| < δ) z :
      (W ε z : ℝ) = 1 + ε * h.scale * ((w₁ z : ℝ) - (w₂ z : ℝ)) ∧
        1 / 2 ≤ (W ε z : ℝ) ∧ W ε z ≤ (3 / 2 : ℝ≥0) ∧ |(W ε z : ℝ) - 1| ≤ MB * |ε| := by
    have hwa : |(w₁ z : ℝ) - (w₂ z : ℝ)| ≤ (B₁ : ℝ) + B₂ := abs_le.mpr
      ⟨by linarith [NNReal.coe_nonneg (w₁ z), NNReal.coe_nonneg B₁, NNReal.coe_le_coe.mpr (hw₂B z)],
        by linarith [NNReal.coe_nonneg (w₂ z), NNReal.coe_nonneg B₂,
          NNReal.coe_le_coe.mpr (hw₁B z)]⟩
    have hmul : |ε * h.scale * ((w₁ z : ℝ) - (w₂ z : ℝ))| ≤ MB * |ε| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hs0, mul_assoc]
      exact (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hwa hs0).trans
        (le_add_of_nonneg_right zero_le_one)) (abs_nonneg ε)).trans (by rw [mul_comm |ε| MB])
    have hlt : -(1 / 2 : ℝ) < ε * h.scale * ((w₁ z : ℝ) - (w₂ z : ℝ)) ∧
        ε * h.scale * ((w₁ z : ℝ) - (w₂ z : ℝ)) < 1 / 2 := abs_lt.mp <| hmul.trans_lt <|
      (mul_lt_mul_of_pos_left hε hMB).trans_eq (by dsimp [δ]; field_simp [hMB.ne'])
    have hcoe : (W ε z : ℝ) = 1 + ε * h.scale * ((w₁ z : ℝ) - (w₂ z : ℝ)) :=
      Real.coe_toNNReal _ (by linarith [hlt.1])
    exact ⟨hcoe, by linarith [hlt.1], Real.toNNReal_le_iff_le_coe.mpr
      (by push_cast; linarith [hlt.2]), by rwa [hcoe, add_sub_cancel_left]⟩
  let gε ε := (stronglyMeasurable_condExp (μ := withD P₀ (W ε)) (m := comapPi π)
    (f := Prod.snd)).exists_eq_measurable_comp.choose
  refine ⟨4 * MB * √(∫ z, (f₀ z.1 - z.2) ^ 2 ∂P₀), by positivity, δ, by positivity, ?_⟩
  have hLift {ε : ℝ} (hε : |ε| < δ) : let μ := withD P₀ (W ε)
      IsFiniteMeasure μ ∧ μ ≤ (2 : ℝ≥0∞) • P₀ ∧ Measurable (gε ε) ∧
        MemLp (fun z : α × ℝ ↦ gε ε (π z.1)) 2 μ ∧ MemLp (fun z : α × ℝ ↦ gε ε (π z.1)) 2 P₀ ∧
        MemLp Prod.snd 2 μ ∧ μ[Prod.snd | comapPi π] =ᵐ[μ] fun z ↦ gε ε (π z.1) := by
    let μ := withD P₀ (W ε)
    have hHalf : (2⁻¹ : ℝ≥0∞) • P₀ ≤ μ := (withDensity_const (2⁻¹ : ℝ≥0∞)).symm.trans_le
      (withDensity_mono (.of_forall fun z ↦ by
        rw [show (2⁻¹ : ℝ≥0∞) = ((1 / 2 : ℝ≥0) : ℝ≥0∞) by norm_num]; exact ENNReal.coe_le_coe.mpr
          (by rw [← NNReal.coe_le_coe]; push_cast; exact (hWVal hε z).2.1)))
    have hLe : μ ≤ (2 : ℝ≥0∞) • P₀ := (withDensity_mono (.of_forall fun z ↦ ENNReal.coe_le_coe.mpr
      ((hWVal hε z).2.2.1.trans (by rw [← NNReal.coe_le_coe]; push_cast; norm_num)))).trans_eq
        (withDensity_const _)
    have hGe : P₀ ≤ (2 : ℝ≥0∞) • μ := fun s ↦ by
      simpa [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top] using
        mul_le_mul_right (hHalf s) 2
    have _ : IsFiniteMeasure μ := ⟨lt_of_le_of_lt (hLe Set.univ) (by simp)⟩
    have hSM : StronglyMeasurable[comapPi π] (μ[Prod.snd | comapPi π]) := stronglyMeasurable_condExp
    have hYμ := hYL2.of_measure_le_smul ENNReal.ofNat_ne_top hLe
    have hgMμ := (hYμ.condExp one_le_two).ae_eq (.of_eq hSM.exists_eq_measurable_comp.choose_spec.2)
    exact ⟨‹_›, hLe, hSM.exists_eq_measurable_comp.choose_spec.1.measurable, hgMμ,
      hgMμ.of_measure_le_smul ENNReal.ofNat_ne_top hGe, hYμ,
      .of_eq hSM.exists_eq_measurable_comp.choose_spec.2⟩
  intro ε Pε hε hPε
  have hWithP : IsPerturbedMeasure P₀ ε h (withD P₀ (W ε)) :=
    isPerturbedMeasure_withDensity hw₁ hw₂ (hWM ε) (fun z ↦ (hWVal hε z).2.2.1) hP1 hP2
      (fun z ↦ (hWVal hε z).1)
  have hPεEq : Pε = withD P₀ (W ε) := IsPerturbedMeasure.unique hPε hWithP
  subst hPεEq
  obtain ⟨_, hLe, hgεM, hgεMemμ, hgεMem0, hYμε, hCEμ⟩ := hLift hε
  refine ⟨gε ε ∘ π, hFMem (gε ε) hgεM hgεMem0, ⟨fun f hf ↦ ?_, ?_⟩⟩
  · obtain ⟨hfL2, g, hgM, rfl⟩ := hF f hf
    rw [expectedLoss_def, expectedLoss_def]
    dsimp only [Function.comp_apply]
    linarith [integral_sq_sub_eq_of_condExp hπ hgεM hgM hgεMemμ (hfL2.of_measure_le_smul
      ENNReal.ofNat_ne_top hLe) hYμε hCEμ, integral_nonneg (μ := withD P₀ (W ε)) fun z : α × ℝ ↦
        sq_nonneg (g (π z.1) - gε ε (π z.1))]
  · dsimp only; rw [l2PredDist_sub_zero]
    let Δ (z : α × ℝ) := gε ε (π z.1) - f₀ z.1; let r₀ (z : α × ℝ) := z.2 - f₀ z.1
    have hΔ0 := hgεMem0.sub hf₀; have hr0 := hYL2.sub hf₀
    have hf₀Mπ : StronglyMeasurable[comapPi π] (fun z : α × ℝ ↦ f₀ z.1) := (show (fun z : α × ℝ ↦
      f₀ z.1) = g₀ ∘ fun z : α × ℝ ↦ π z.1 from funext fun z ↦ congrFun hf₀_eq z.1) ▸
      hg₀M.stronglyMeasurable.comp_measurable (comap_measurable _)
    have hΔMπ := (hgεM.stronglyMeasurable.comp_measurable (comap_measurable _)).sub hf₀Mπ
    have hCrossμ : ∫ z, (W ε z : ℝ) * (Δ z * (Δ z - r₀ z)) ∂P₀ = 0 := by
      have hc := integral_mul_sub_eq_zero_of_condExp hmπ hΔMπ
        (hgεM.stronglyMeasurable.comp_measurable (comap_measurable _))
        (hΔ0.of_measure_le_smul ENNReal.ofNat_ne_top hLe) hYμε hgεMemμ hCEμ
      rw [integral_withDensity_eq_integral_smul (hWM ε)] at hc; rw [← neg_eq_zero, ← integral_neg]
      exact (integral_congr_ae (.of_forall fun z ↦ by
        dsimp [Δ, r₀, NNReal.smul_def, smul_eq_mul]; ring)).trans hc
    have hp1 : Integrable (fun z ↦ (W ε z : ℝ) * (Δ z * (Δ z - r₀ z))) P₀ :=
      measurable_withDensity_sq (hWM ε) (fun z ↦ (hWVal hε z).2.2.1)
        (hΔ0.integrable_mul (hΔ0.sub hr0))
    have hp2 : Integrable (fun z ↦ Δ z * r₀ z) P₀ := hΔ0.integrable_mul hr0
    have hd1 : Integrable (fun z ↦ (1 / 4 : ℝ) * Δ z ^ 2) P₀ := hΔ0.integrable_sq.const_mul _
    have hd2 : Integrable (fun z ↦ (MB * |ε|) ^ 2 * r₀ z ^ 2) P₀ :=
      hr0.integrable_sq.const_mul _
    have hIntLe : (1 / 4 : ℝ) * (∫ z, Δ z ^ 2 ∂P₀) - (MB * |ε|) ^ 2 * ∫ z, r₀ z ^ 2 ∂P₀ ≤ 0 := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_sub hd1 hd2,
        ← show ∫ z, ((W ε z : ℝ) * (Δ z * (Δ z - r₀ z)) + Δ z * r₀ z) ∂P₀ = 0 by
          rw [integral_add hp1 hp2, hCrossμ, show ∫ z, Δ z * r₀ z ∂P₀ = 0 from
            integral_mul_sub_eq_zero_of_condExp hmπ hΔMπ hf₀Mπ hΔ0 hYL2 hf₀ hCE, add_zero]]
      refine integral_mono (hd1.sub hd2) (hp1.add hp2) fun z ↦ ?_
      have h1 : ((W ε z : ℝ) - 1) * (Δ z * r₀ z) ≤ (MB * |ε|) * (|Δ z| * |r₀ z|) :=
        (le_abs_self _).trans <| by
          rw [abs_mul, abs_mul]; exact mul_le_mul_of_nonneg_right (hWVal hε z).2.2.2 (by positivity)
      change (1 / 4 : ℝ) * Δ z ^ 2 - (MB * |ε|) ^ 2 * r₀ z ^ 2 ≤
        (W ε z : ℝ) * (Δ z * (Δ z - r₀ z)) + Δ z * r₀ z
      nlinarith [sq_nonneg ((1 / 2 : ℝ) * |Δ z| - (MB * |ε|) * |r₀ z|), sq_abs (Δ z),
        sq_abs (r₀ z), mul_le_mul_of_nonneg_right (hWVal hε z).2.1 (sq_nonneg (Δ z))]
    have hR0sq : √(∫ z, (f₀ z.1 - z.2) ^ 2 ∂P₀) ^ 2 = ∫ z, r₀ z ^ 2 ∂P₀ :=
      (Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)).trans
        (integral_congr_ae (.of_forall fun z ↦ by dsimp [r₀]; ring))
    have hSq : l2PredSqDist P₀ (gε ε ∘ π) f₀ ≤
        (4 * MB * √(∫ z, (f₀ z.1 - z.2) ^ 2 ∂P₀) * |ε|) ^ 2 := by
      change ∫ z, Δ z ^ 2 ∂P₀ ≤ _
      nlinarith [hIntLe, hR0sq, sq_nonneg (MB * |ε| * √(∫ z, (f₀ z.1 - z.2) ^ 2 ∂P₀))]
    simpa only [l2PredDist_def] using
      (Real.sqrt_le_sqrt hSq).trans_eq (Real.sqrt_sq (by positivity))
end Conditions

end Papers.arxiv_2501_17520
end
