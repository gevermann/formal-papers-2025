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

public import Papers.arxiv_2501_17520.InfluenceVariance

/-!
# Predictor `L²` Distance, Signed Perturbations, and Regularity/Rate Conditions (`arXiv:2501.17520`)

Predictor `L²(P₀)` pseudometric (`l2PredSqDist`, `l2PredDist`, `l2PredDist_triangle`), signed
perturbations & actual finite-measure realizations (`SignedPerturbation`, `IsPerturbedMeasure`,
`isPerturbedMeasure_mixture`, `isPerturbedMeasure_withDensity`,
`expectedLoss_eq_of_isPerturbedMeasure`, `lossDirGateauxDeriv`, `lossInfluenceDiff`,
`lossGateauxRem`), and norm-parameterized regularity/rate conditions
(`HasSecondOrderLossOptimality`, `HasUniformLossGateauxDiff`,
`hasUniformLossGateauxDiff_of_integrable`, `HasLipschitzRiskMinimizer`,
`HasContinuousLossGateauxDeriv`, `HasQuarterRootRate`, `HasWeakInfluenceConsistency`) for
Section 4.1 (`\label{th:asymp_eff}`, lines 502–520) and Appendix E (`\label{sect:proofTheo}`,
lines 1186–1255) of `arXiv:2501.17520v5`.

## Main declarations

- **Predictor `L²(P₀)` distance**: `l2PredSqDist`, `l2PredDist`, `l2PredDist_triangle`,
  `l2PredDist_sub_zero`.
- **Signed perturbations and Gâteaux differentials**: `SignedPerturbation`,
  `signedPerturbationEval`, `signedPerturbationDist`, `IsPerturbedMeasure`,
  `expectedLoss_eq_of_isPerturbedMeasure`, `isPerturbedMeasure_mixture`,
  `isPerturbedMeasure_withDensity`, `lossDirGateauxDeriv`, `lossInfluenceDiff`, `lossGateauxRem`.
- **Regularity and rate conditions**: `HasSecondOrderLossOptimality`,
  `HasUniformLossGateauxDiff`, `hasUniformLossGateauxDiff_of_integrable`,
  `HasLipschitzRiskMinimizer`, `HasContinuousLossGateauxDeriv`, `HasQuarterRootRate`,
  `HasWeakInfluenceConsistency`.
-/

public section

namespace Papers.arxiv_2501_17520

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-! ### 1. Predictor `L²` distance and regularity/rate conditions -/

section Conditions
variable {α : Type*} [MeasurableSpace α]

/-- Squared `L²(P₀)` distance `∫ z, (f z.1 - g z.1) ^ 2 ∂P₀` between predictors `f, g`. -/
@[expose] noncomputable def l2PredSqDist (P₀ : Measure (α × ℝ)) (f g : α → ℝ) : ℝ :=
  ∫ z, (f z.1 - g z.1) ^ 2 ∂P₀
/-- Definitional equality for `l2PredSqDist`. -/
theorem l2PredSqDist_def (P₀ : Measure (α × ℝ)) (f g : α → ℝ) :
    l2PredSqDist P₀ f g = ∫ z, (f z.1 - g z.1) ^ 2 ∂P₀ := rfl
/-- Nonnegativity of `l2PredSqDist`. -/
theorem l2PredSqDist_nonneg (P₀ : Measure (α × ℝ)) (f g : α → ℝ) :
    0 ≤ l2PredSqDist P₀ f g := integral_nonneg fun _ ↦ sq_nonneg _

/-- Root-mean-square `L²(P₀)` distance between predictors `f, g : α → ℝ`. -/
@[expose] noncomputable def l2PredDist (P₀ : Measure (α × ℝ)) (f g : α → ℝ) : ℝ :=
  √(l2PredSqDist P₀ f g)
/-- Definitional equality for `l2PredDist`. -/
theorem l2PredDist_def (P₀ : Measure (α × ℝ)) (f g : α → ℝ) :
    l2PredDist P₀ f g = √(l2PredSqDist P₀ f g) := rfl
/-- Nonnegativity of `l2PredDist`. -/
theorem l2PredDist_nonneg (P₀ : Measure (α × ℝ)) (f g : α → ℝ) : 0 ≤ l2PredDist P₀ f g :=
  Real.sqrt_nonneg _
/-- Square of `l2PredDist` equals `l2PredSqDist`. -/
@[simp, grind =] theorem sq_l2PredDist (P₀ : Measure (α × ℝ)) (f g : α → ℝ) :
    l2PredDist P₀ f g ^ 2 = l2PredSqDist P₀ f g := Real.sq_sqrt (l2PredSqDist_nonneg P₀ f g)

private lemma eLpNorm_two_eq_ofReal_l2PredDist {P₀ : Measure (α × ℝ)} {f g : α → ℝ}
    (hfg : MemLp (fun z ↦ f z.1 - g z.1) 2 P₀) :
    eLpNorm (fun z ↦ f z.1 - g z.1) 2 P₀ = ENNReal.ofReal (l2PredDist P₀ f g) := by
  rw [hfg.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top, ENNReal.toReal_ofNat,
    show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, l2PredDist, l2PredSqDist]
  congr 2; exact integral_congr_ae (.of_forall fun _ ↦ by
    dsimp only; rw [Real.norm_eq_abs, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      sq_abs])

/-- Triangle inequality for `l2PredDist` on `L²(P₀)` predictor differences. -/
theorem l2PredDist_triangle {P₀ : Measure (α × ℝ)} {f g h : α → ℝ}
    (hfg : MemLp (fun z ↦ f z.1 - g z.1) 2 P₀) (hgh : MemLp (fun z ↦ g z.1 - h z.1) 2 P₀) :
    l2PredDist P₀ f h ≤ l2PredDist P₀ f g + l2PredDist P₀ g h := by
  have heq : (fun z : α × ℝ ↦ f z.1 - h z.1) =
      (fun z ↦ f z.1 - g z.1) + fun z ↦ g z.1 - h z.1 := by ext z; simp
  have hle : eLpNorm (fun z ↦ f z.1 - h z.1) 2 P₀ ≤
      eLpNorm (fun z ↦ f z.1 - g z.1) 2 P₀ + eLpNorm (fun z ↦ g z.1 - h z.1) 2 P₀ :=
    heq ▸ eLpNorm_add_le one_le_two
  rw [eLpNorm_two_eq_ofReal_l2PredDist (heq ▸ hfg.add hgh), eLpNorm_two_eq_ofReal_l2PredDist hfg,
    eLpNorm_two_eq_ofReal_l2PredDist hgh,
    ← ENNReal.ofReal_add (l2PredDist_nonneg P₀ f g) (l2PredDist_nonneg P₀ g h)] at hle
  exact (ENNReal.ofReal_le_ofReal_iff
    (add_nonneg (l2PredDist_nonneg P₀ f g) (l2PredDist_nonneg P₀ g h))).mp hle

/-- Evaluating `l2PredDist P₀ (fun x ↦ f x - g x) 0` equals `l2PredDist P₀ f g`. -/
theorem l2PredDist_sub_zero (P₀ : Measure (α × ℝ)) (f g : α → ℝ) :
    l2PredDist P₀ (fun x ↦ f x - g x) 0 = l2PredDist P₀ f g := by
  simp [l2PredDist, l2PredSqDist]

/-- Finite signed perturbation `c (P₁ - P₂)` (`c ≥ 0`, `P₁, P₂ ∈ M`) generated by `M`. -/
@[ext]
structure SignedPerturbation (M : Set (Measure (α × ℝ))) where
  /-- Nonnegative scaling factor `c`. -/
  scale : ℝ
  /-- Proof that `scale` is nonnegative. -/
  scale_nonneg : 0 ≤ scale
  /-- Positive probability measure component `P₁ ∈ M`. -/
  posMeasure : Measure (α × ℝ)
  /-- Membership of `posMeasure` in `M`. -/
  pos_mem : posMeasure ∈ M
  /-- Negative probability measure component `P₂ ∈ M`. -/
  negMeasure : Measure (α × ℝ)
  /-- Membership of `negMeasure` in `M`. -/
  neg_mem : negMeasure ∈ M

/-- Evaluation of a `SignedPerturbation` on a set `s`. -/
@[expose] noncomputable def signedPerturbationEval {M : Set (Measure (α × ℝ))}
    (h : SignedPerturbation M) (s : Set (α × ℝ)) : ℝ :=
  h.scale * (h.posMeasure.real s - h.negMeasure.real s)

/-- Event-supremum distance between two `SignedPerturbation` directions. -/
@[expose] noncomputable def signedPerturbationDist {M : Set (Measure (α × ℝ))}
    (h₁ h₂ : SignedPerturbation M) : ℝ :=
  ⨆ s : {s : Set (α × ℝ) // MeasurableSet s},
    |signedPerturbationEval h₁ s.1 - signedPerturbationEval h₂ s.1|

/-- Event-supremum distance from a `SignedPerturbation` to itself equals zero. -/
@[simp, grind =] theorem signedPerturbationDist_self {M : Set (Measure (α × ℝ))}
    (h : SignedPerturbation M) : signedPerturbationDist h h = 0 := by
  have : Nonempty {s : Set (α × ℝ) // MeasurableSet s} := ⟨⟨∅, MeasurableSet.empty⟩⟩
  simp [signedPerturbationDist]

/-- Predicate asserting that `Pε` is a finite measure realizing the signed perturbation
`P₀ + ε h` via `Pε + max 0 (-ε c) P₁ + max 0 (ε c) P₂ = P₀ + max 0 (ε c) P₁ + max 0 (-ε c) P₂`.
-/
@[expose] def IsPerturbedMeasure {M : Set (Measure (α × ℝ))} (P₀ : Measure (α × ℝ)) (ε : ℝ)
    (h : SignedPerturbation M) (Pε : Measure (α × ℝ)) : Prop :=
  IsFiniteMeasure Pε ∧
    Pε + ENNReal.ofReal (max 0 (-ε * h.scale)) • h.posMeasure +
        ENNReal.ofReal (max 0 (ε * h.scale)) • h.negMeasure =
      P₀ + ENNReal.ofReal (max 0 (ε * h.scale)) • h.posMeasure +
        ENNReal.ofReal (max 0 (-ε * h.scale)) • h.negMeasure

/-- Definitional equality for `IsPerturbedMeasure`. -/
theorem isPerturbedMeasure_def {M : Set (Measure (α × ℝ))} (P₀ : Measure (α × ℝ)) (ε : ℝ)
    (h : SignedPerturbation M) (Pε : Measure (α × ℝ)) :
    IsPerturbedMeasure P₀ ε h Pε = (IsFiniteMeasure Pε ∧
      Pε + ENNReal.ofReal (max 0 (-ε * h.scale)) • h.posMeasure +
          ENNReal.ofReal (max 0 (ε * h.scale)) • h.negMeasure =
        P₀ + ENNReal.ofReal (max 0 (ε * h.scale)) • h.posMeasure +
          ENNReal.ofReal (max 0 (-ε * h.scale)) • h.negMeasure) := rfl

/-- Characterization of `IsPerturbedMeasure`. -/
@[simp, grind =] theorem isPerturbedMeasure_iff {M : Set (Measure (α × ℝ))} (P₀ : Measure (α × ℝ))
    (ε : ℝ) (h : SignedPerturbation M) (Pε : Measure (α × ℝ)) :
    IsPerturbedMeasure P₀ ε h Pε ↔ IsFiniteMeasure Pε ∧
      Pε + ENNReal.ofReal (max 0 (-ε * h.scale)) • h.posMeasure +
          ENNReal.ofReal (max 0 (ε * h.scale)) • h.negMeasure =
        P₀ + ENNReal.ofReal (max 0 (ε * h.scale)) • h.posMeasure +
          ENNReal.ofReal (max 0 (-ε * h.scale)) • h.negMeasure := Iff.rfl

/-- Uniqueness of a finite measure realizing `P₀ + ε h`. -/
theorem IsPerturbedMeasure.unique {M : Set (Measure (α × ℝ))} {P₀ : Measure (α × ℝ)}
    {ε : ℝ} {h : SignedPerturbation M} {P₁ P₂ : Measure (α × ℝ)}
    [IsFiniteMeasure h.posMeasure] [IsFiniteMeasure h.negMeasure]
    (h₁ : IsPerturbedMeasure P₀ ε h P₁) (h₂ : IsPerturbedMeasure P₀ ε h P₂) : P₁ = P₂ := by
  ext s _
  have heq : (P₁ + ENNReal.ofReal (max 0 (-ε * h.scale)) • h.posMeasure +
      ENNReal.ofReal (max 0 (ε * h.scale)) • h.negMeasure) s =
      (P₂ + ENNReal.ofReal (max 0 (-ε * h.scale)) • h.posMeasure +
        ENNReal.ofReal (max 0 (ε * h.scale)) • h.negMeasure) s := by
    rw [h₁.2, h₂.2]
  simp only [add_apply, smul_apply, smul_eq_mul, add_assoc] at heq
  have hfin : ENNReal.ofReal (max 0 (-ε * h.scale)) * h.posMeasure s +
      ENNReal.ofReal (max 0 (ε * h.scale)) * h.negMeasure s ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _),
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)⟩
  exact (ENNReal.add_left_inj hfin).mp heq

/-- Integrability passes from `P₀`, `h.posMeasure`, and `h.negMeasure` to any `IsPerturbedMeasure`
realization `Pε`. -/
theorem integrable_of_isPerturbedMeasure {M : Set (Measure (α × ℝ))} {P₀ : Measure (α × ℝ)}
    {ε : ℝ} {h : SignedPerturbation M} {Pε : Measure (α × ℝ)}
    (hPε : IsPerturbedMeasure P₀ ε h Pε) {g : α × ℝ → ℝ}
    (hg₀ : Integrable g P₀) (hgPos : Integrable g h.posMeasure)
    (hgNeg : Integrable g h.negMeasure) : Integrable g Pε := by
  have hR : Integrable g (P₀ + ENNReal.ofReal (max 0 (ε * h.scale)) • h.posMeasure +
      ENNReal.ofReal (max 0 (-ε * h.scale)) • h.negMeasure) :=
    (hg₀.add_measure (hgPos.smul_measure ENNReal.ofReal_ne_top)).add_measure
      (hgNeg.smul_measure ENNReal.ofReal_ne_top)
  rw [← hPε.2] at hR
  exact hR.mono_measure ((Measure.le_add_right le_rfl).trans (Measure.le_add_right le_rfl))

/-- Expected loss under any `IsPerturbedMeasure` realization `Pε` of `P₀ + ε h`. -/
theorem expectedLoss_eq_of_isPerturbedMeasure {M : Set (Measure (α × ℝ))}
    (ℓ : ℝ → ℝ → ℝ) (f : α → ℝ) {P₀ : Measure (α × ℝ)} {ε : ℝ}
    {h : SignedPerturbation M} {Pε : Measure (α × ℝ)}
    (hPε : IsPerturbedMeasure P₀ ε h Pε)
    (hInt₀ : Integrable (fun z ↦ ℓ (f z.1) z.2) P₀)
    (hIntPos : Integrable (fun z ↦ ℓ (f z.1) z.2) h.posMeasure)
    (hIntNeg : Integrable (fun z ↦ ℓ (f z.1) z.2) h.negMeasure) :
    expectedLoss ℓ f Pε =
      expectedLoss ℓ f P₀ +
        ε * h.scale * (expectedLoss ℓ f h.posMeasure - expectedLoss ℓ f h.negMeasure) := by
  have hIntε := integrable_of_isPerturbedMeasure hPε hInt₀ hIntPos hIntNeg
  have hEq := congrArg (fun μ : Measure (α × ℝ) ↦ ∫ z, ℓ (f z.1) z.2 ∂μ) hPε.2
  rw [integral_add_measure (hIntε.add_measure (hIntPos.smul_measure ENNReal.ofReal_ne_top))
      (hIntNeg.smul_measure ENNReal.ofReal_ne_top),
    integral_add_measure hIntε (hIntPos.smul_measure ENNReal.ofReal_ne_top),
    integral_add_measure (hInt₀.add_measure (hIntPos.smul_measure ENNReal.ofReal_ne_top))
      (hIntNeg.smul_measure ENNReal.ofReal_ne_top),
    integral_add_measure hInt₀ (hIntPos.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal (le_max_left _ _), ENNReal.toReal_ofReal (le_max_left _ _),
    smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    ← expectedLoss_def, ← expectedLoss_def, ← expectedLoss_def, ← expectedLoss_def] at hEq
  have hMax : max 0 (ε * h.scale) = max 0 (-ε * h.scale) + ε * h.scale := by
    cases le_total 0 (ε * h.scale) with
    | inl h0 => simp [max_eq_right h0, max_eq_left (neg_nonpos.mpr h0)]
    | inr h0 => simp [max_eq_left h0, max_eq_right (neg_nonneg.mpr h0)]
  rw [hMax] at hEq
  linarith

/-- Mixture `(1 - ε) P₀ + ε Q` (`ε ∈ [0, 1]`) satisfies `IsPerturbedMeasure` along `Q - P₀`. -/
theorem isPerturbedMeasure_mixture {M : Set (Measure (α × ℝ))} {P₀ Q : Measure (α × ℝ)}
    (hP₀ : P₀ ∈ M) (hQ : Q ∈ M) [IsFiniteMeasure P₀] [IsFiniteMeasure Q]
    {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    IsPerturbedMeasure P₀ ε ⟨1, zero_le_one, Q, hQ, P₀, hP₀⟩
      (ENNReal.ofReal (1 - ε) • P₀ + ENNReal.ofReal ε • Q) := by
  refine ⟨⟨by
    simp only [add_apply, smul_apply, smul_eq_mul]
    exact ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _),
       ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩⟩, ?_⟩
  have h01 : max 0 (-ε * (1 : ℝ)) = 0 := by simp [hε.1]
  have h02 : max 0 (ε * (1 : ℝ)) = ε := by simp [hε.1]
  ext s _
  simp only [add_apply, smul_apply, smul_eq_mul, h01, h02, ENNReal.ofReal_zero, zero_mul, add_zero]
  have hsum : ENNReal.ofReal (1 - ε) + ENNReal.ofReal ε = 1 := by
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hε.2) hε.1]; norm_num
  calc ENNReal.ofReal (1 - ε) * P₀ s + ENNReal.ofReal ε * Q s + ENNReal.ofReal ε * P₀ s
      = (ENNReal.ofReal (1 - ε) + ENNReal.ofReal ε) * P₀ s + ENNReal.ofReal ε * Q s := by ring
    _ = P₀ s + ENNReal.ofReal ε * Q s := by rw [hsum, one_mul]

/-- Bounded density perturbation `P₀.withDensity w` with `w = 1 + ε c (w₁ - w₂)` satisfies
`IsPerturbedMeasure`. -/
theorem isPerturbedMeasure_withDensity {M : Set (Measure (α × ℝ))} {P₀ : Measure (α × ℝ)}
    [IsFiniteMeasure P₀] {ε : ℝ} {h : SignedPerturbation M} {w₁ w₂ w : α × ℝ → ℝ≥0}
    {B : ℝ≥0} (hw₁ : Measurable w₁) (hw₂ : Measurable w₂) (hw : Measurable w)
    (hwB : ∀ z, w z ≤ B) (hPos : h.posMeasure = P₀.withDensity fun z ↦ (w₁ z : ℝ≥0∞))
    (hNeg : h.negMeasure = P₀.withDensity fun z ↦ (w₂ z : ℝ≥0∞))
    (hwEq : ∀ z, (w z : ℝ) = 1 + ε * h.scale * ((w₁ z : ℝ) - (w₂ z : ℝ))) :
    IsPerturbedMeasure P₀ ε h (P₀.withDensity fun z ↦ (w z : ℝ≥0∞)) := by
  have hFin : IsFiniteMeasure (P₀.withDensity fun z ↦ (w z : ℝ≥0∞)) := by
    have hLe : (P₀.withDensity fun z ↦ (w z : ℝ≥0∞)) ≤ (B : ℝ≥0∞) • P₀ :=
      (withDensity_mono (.of_forall fun z ↦ ENNReal.coe_le_coe.mpr (hwB z))).trans_eq
        (withDensity_const _)
    exact ⟨lt_of_le_of_lt (hLe Set.univ)
      (ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top P₀ Set.univ))⟩
  refine ⟨hFin, ?_⟩
  have hsmul (c : ℝ) (u : α × ℝ → ℝ≥0) (hu : Measurable u) :
      ENNReal.ofReal c • P₀.withDensity (fun z ↦ (u z : ℝ≥0∞)) =
        P₀.withDensity (fun z ↦ ENNReal.ofReal c * (u z : ℝ≥0∞)) :=
    (withDensity_smul (ENNReal.ofReal c) hu.coe_nnreal_ennreal).symm
  have h1fun : (fun _ : α × ℝ ↦ (1 : ℝ≥0∞)) = 1 := rfl
  have hRHS0 : P₀ + ENNReal.ofReal (max 0 (ε * h.scale)) •
        P₀.withDensity (fun z ↦ (w₁ z : ℝ≥0∞)) =
      P₀.withDensity ((fun _ ↦ (1 : ℝ≥0∞)) +
        fun z ↦ ENNReal.ofReal (max 0 (ε * h.scale)) * (w₁ z : ℝ≥0∞)) := by
    conv_lhs => arg 1; rw [← withDensity_one (μ := P₀), ← h1fun]
    rw [hsmul _ w₁ hw₁, ← withDensity_add_left measurable_const]
  have hm1 : Measurable (fun z : α × ℝ ↦
      ENNReal.ofReal (max 0 (-ε * h.scale)) * (w₁ z : ℝ≥0∞)) :=
    measurable_const.mul hw₁.coe_nnreal_ennreal
  have hm2 : Measurable (fun z : α × ℝ ↦
      ENNReal.ofReal (max 0 (ε * h.scale)) * (w₁ z : ℝ≥0∞)) :=
    measurable_const.mul hw₁.coe_nnreal_ennreal
  rw [hPos, hNeg, hsmul _ w₁ hw₁, hsmul _ w₂ hw₂,
    ← withDensity_add_left hw.coe_nnreal_ennreal,
    ← withDensity_add_left (hw.coe_nnreal_ennreal.add hm1),
    hRHS0, hsmul _ w₂ hw₂,
    ← withDensity_add_left (measurable_const.add hm2)]
  congr 1; ext z; dsimp only [Pi.add_apply]
  have hNN : w z + Real.toNNReal (max 0 (-ε * h.scale)) * w₁ z +
        Real.toNNReal (max 0 (ε * h.scale)) * w₂ z =
      1 + Real.toNNReal (max 0 (ε * h.scale)) * w₁ z +
        Real.toNNReal (max 0 (-ε * h.scale)) * w₂ z := by
    rw [← NNReal.coe_inj]; push_cast
    rw [hwEq z, Real.coe_toNNReal _ (le_max_left _ _), Real.coe_toNNReal _ (le_max_left _ _)]
    cases le_total 0 (ε * h.scale) with
    | inl h0 => simp [max_eq_right h0, max_eq_left (neg_nonpos.mpr h0)]; ring
    | inr h0 => simp [max_eq_left h0, max_eq_right (neg_nonneg.mpr h0)]; ring
  change (w z : ℝ≥0∞) + (Real.toNNReal (max 0 (-ε * h.scale)) : ℝ≥0∞) * (w₁ z : ℝ≥0∞) +
      (Real.toNNReal (max 0 (ε * h.scale)) : ℝ≥0∞) * (w₂ z : ℝ≥0∞) =
    1 + (Real.toNNReal (max 0 (ε * h.scale)) : ℝ≥0∞) * (w₁ z : ℝ≥0∞) +
      (Real.toNNReal (max 0 (-ε * h.scale)) : ℝ≥0∞) * (w₂ z : ℝ≥0∞)
  exact_mod_cast hNN

/-- Directional Gâteaux derivative of `P ↦ expectedLoss ℓ f P` along `h = c (P₁ - P₂)`. -/
@[expose] noncomputable def lossDirGateauxDeriv {M : Set (Measure (α × ℝ))} (ℓ : ℝ → ℝ → ℝ)
    (f : α → ℝ) (_P₀ : Measure (α × ℝ)) (h : SignedPerturbation M) : ℝ :=
  h.scale * (expectedLoss ℓ f h.posMeasure - expectedLoss ℓ f h.negMeasure)
/-- Definitional equality for `lossDirGateauxDeriv`. -/
theorem lossDirGateauxDeriv_def {M : Set (Measure (α × ℝ))} (ℓ : ℝ → ℝ → ℝ) (f : α → ℝ)
    (P₀ : Measure (α × ℝ)) (h : SignedPerturbation M) :
    lossDirGateauxDeriv ℓ f P₀ h =
      h.scale * (expectedLoss ℓ f h.posMeasure - expectedLoss ℓ f h.negMeasure) := rfl
/-- Explicit formula for `lossDirGateauxDeriv`. -/
theorem lossDirGateauxDeriv_eq {M : Set (Measure (α × ℝ))} (ℓ : ℝ → ℝ → ℝ) (f : α → ℝ)
    (P₀ : Measure (α × ℝ)) (h : SignedPerturbation M) : lossDirGateauxDeriv ℓ f P₀ h =
      h.scale * (expectedLoss ℓ f h.posMeasure - expectedLoss ℓ f h.negMeasure) := rfl

/-- Integral representation of `lossDirGateauxDeriv` via `lossGateauxDeriv`. -/
theorem lossDirGateauxDeriv_eq_integral_lossGateauxDeriv [MeasurableSingletonClass α]
    {M : Set (Measure (α × ℝ))} (ℓ : ℝ → ℝ → ℝ) (f : α → ℝ) (P₀ : Measure (α × ℝ))
    (h : SignedPerturbation M) [IsProbabilityMeasure h.posMeasure]
    [IsProbabilityMeasure h.negMeasure] (hInt₀ : Integrable (fun z ↦ ℓ (f z.1) z.2) P₀)
    (hIntPos : Integrable (fun z ↦ ℓ (f z.1) z.2) h.posMeasure)
    (hIntNeg : Integrable (fun z ↦ ℓ (f z.1) z.2) h.negMeasure) :
    lossDirGateauxDeriv ℓ f P₀ h = h.scale * ((∫ z, lossGateauxDeriv ℓ f P₀ z ∂h.posMeasure) -
      ∫ z, lossGateauxDeriv ℓ f P₀ z ∂h.negMeasure) := by
  have hfun : (fun z ↦ lossGateauxDeriv ℓ f P₀ z) = fun z ↦ ℓ (f z.1) z.2 - expectedLoss ℓ f P₀ :=
    funext fun z ↦ lossGateauxDeriv_eq _ _ _ z hInt₀
  rw [hfun, integral_sub hIntPos (integrable_const _), integral_sub hIntNeg (integrable_const _),
    integral_const, integral_const, lossDirGateauxDeriv_eq, expectedLoss_def, expectedLoss_def]
  simp only [probReal_univ, one_smul]; ring

/-- Centered influence-function difference `lossGateauxDeriv ℓ f P₀ - lossGateauxDeriv ℓ f₀ P₀`. -/
@[expose] noncomputable def lossInfluenceDiff (ℓ : ℝ → ℝ → ℝ) (f f₀ : α → ℝ)
    (P₀ : Measure (α × ℝ)) (z : α × ℝ) : ℝ :=
  lossGateauxDeriv ℓ f P₀ z - lossGateauxDeriv ℓ f₀ P₀ z
/-- Definitional equality for `lossInfluenceDiff`. -/
theorem lossInfluenceDiff_def (ℓ : ℝ → ℝ → ℝ) (f f₀ : α → ℝ) (P₀ : Measure (α × ℝ))
    (z : α × ℝ) : lossInfluenceDiff ℓ f f₀ P₀ z =
      lossGateauxDeriv ℓ f P₀ z - lossGateauxDeriv ℓ f₀ P₀ z := rfl

section RegConds
variable (ℓ : ℝ → ℝ → ℝ) (F : Set (α → ℝ)) (M : Set (Measure (α × ℝ)))
  (P₀ : Measure (α × ℝ)) (normF : (α → ℝ) → ℝ) (f₀ : α → ℝ)

/-- Second-order loss optimality around `f₀` on `F` with respect to `normF`. -/
@[expose] def HasSecondOrderLossOptimality : Prop := ∃ C > 0, ∃ δ > 0, ∀ f ∈ F,
  normF (fun x ↦ f x - f₀ x) < δ →
    |expectedLoss ℓ f P₀ - expectedLoss ℓ f₀ P₀| ≤ C * normF (fun x ↦ f x - f₀ x) ^ 2
/-- Definitional equality for `HasSecondOrderLossOptimality`. -/
theorem hasSecondOrderLossOptimality_def : HasSecondOrderLossOptimality ℓ F P₀ normF f₀ =
    (∃ C > 0, ∃ δ > 0, ∀ f ∈ F, normF (fun x ↦ f x - f₀ x) < δ →
      |expectedLoss ℓ f P₀ - expectedLoss ℓ f₀ P₀| ≤ C * normF (fun x ↦ f x - f₀ x) ^ 2) := rfl
/-- Characterization of `HasSecondOrderLossOptimality`. -/
@[simp, grind =] theorem hasSecondOrderLossOptimality_iff :
    HasSecondOrderLossOptimality ℓ F P₀ normF f₀ ↔ ∃ C > 0, ∃ δ > 0, ∀ f ∈ F,
      normF (fun x ↦ f x - f₀ x) < δ →
        |expectedLoss ℓ f P₀ - expectedLoss ℓ f₀ P₀| ≤ C * normF (fun x ↦ f x - f₀ x) ^ 2 :=
  Iff.rfl

/-- Equivalence between local-ball and sequential `HasSecondOrderLossOptimality`. -/
theorem hasSecondOrderLossOptimality_iff_seq (hNormNonneg : ∀ g, 0 ≤ normF g) :
    HasSecondOrderLossOptimality ℓ F P₀ normF f₀ ↔
      ∃ C > 0, ∀ fSeq : ℕ → α → ℝ, (∀ n, fSeq n ∈ F) →
        Tendsto (fun n ↦ normF (fun x ↦ fSeq n x - f₀ x)) atTop (𝓝 0) → ∀ᶠ n in atTop,
          |expectedLoss ℓ (fSeq n) P₀ - expectedLoss ℓ f₀ P₀| ≤
            C * normF (fun x ↦ fSeq n x - f₀ x) ^ 2 := by
  refine ⟨fun ⟨C, hC, δ, hδ, hB⟩ ↦ ⟨C, hC, fun fSeq hf ht ↦ ?_⟩, fun ⟨C, hC, hSeq⟩ ↦ ⟨C, hC, ?_⟩⟩
  · filter_upwards [ht.eventually (gt_mem_nhds hδ)] with n hn; exact hB (fSeq n) (hf n) hn
  · by_contra! hbad
    choose fSeq hfF hfDist hfGt using fun n : ℕ ↦ hbad (1 / ((n : ℝ) + 1)) (by positivity)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hSeq fSeq hfF (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds tendsto_one_div_add_atTop_nhds_zero_nat
      (fun n ↦ hNormNonneg _) fun n ↦ (hfDist n).le))
    exact not_lt_of_ge (hN N le_rfl) (hfGt N)

/-- Gâteaux differentiability remainder at an actual perturbed measure `Pε`. -/
@[expose] noncomputable def lossGateauxRem (ε : ℝ) (h : SignedPerturbation M)
    (Pε : Measure (α × ℝ)) (f : α → ℝ) : ℝ :=
  |(expectedLoss ℓ f Pε - expectedLoss ℓ f P₀) / ε - lossDirGateauxDeriv ℓ f P₀ h|
/-- Definitional equality for `lossGateauxRem`. -/
theorem lossGateauxRem_def (ε : ℝ) (h : SignedPerturbation M) (Pε : Measure (α × ℝ)) (f : α → ℝ) :
    lossGateauxRem ℓ M P₀ ε h Pε f =
      |(expectedLoss ℓ f Pε - expectedLoss ℓ f P₀) / ε - lossDirGateauxDeriv ℓ f P₀ h| := rfl

/-- Uniform Gâteaux differentiability of `P ↦ expectedLoss ℓ f P` across `IsPerturbedMeasure`
realizations in a `normF`-ball around `f₀`. -/
@[expose] def HasUniformLossGateauxDiff : Prop :=
  (IsFiniteMeasure P₀ ∧ ∀ Q ∈ M, IsFiniteMeasure Q) ∧
  ∃ δ > 0,
    (∀ f ∈ F, normF (fun x ↦ f x - f₀ x) < δ →
      Integrable (fun z ↦ ℓ (f z.1) z.2) P₀ ∧
        ∀ Q ∈ M, Integrable (fun z ↦ ℓ (f z.1) z.2) Q) ∧
    ∀ (ε : ℕ → ℝ) (h : SignedPerturbation M) (hSeq : ℕ → SignedPerturbation M)
      (PSeq : ℕ → Measure (α × ℝ)),
      (∀ k, ε k ≠ 0) → Tendsto ε atTop (𝓝 0) →
      Tendsto (fun k ↦ signedPerturbationDist (hSeq k) h) atTop (𝓝 0) →
      (∀ᶠ k in atTop, IsPerturbedMeasure P₀ (ε k) (hSeq k) (PSeq k)) →
      ∀ r > 0, ∀ᶠ k in atTop, ∀ f ∈ F, normF (fun x ↦ f x - f₀ x) < δ →
        lossGateauxRem ℓ M P₀ (ε k) (hSeq k) (PSeq k) f < r
/-- Definitional equality for `HasUniformLossGateauxDiff`. -/
theorem hasUniformLossGateauxDiff_def : HasUniformLossGateauxDiff ℓ F M P₀ normF f₀ =
    ((IsFiniteMeasure P₀ ∧ ∀ Q ∈ M, IsFiniteMeasure Q) ∧ ∃ δ > 0,
      (∀ f ∈ F, normF (fun x ↦ f x - f₀ x) < δ →
        Integrable (fun z ↦ ℓ (f z.1) z.2) P₀ ∧
          ∀ Q ∈ M, Integrable (fun z ↦ ℓ (f z.1) z.2) Q) ∧
      ∀ (ε : ℕ → ℝ) (h : SignedPerturbation M) (hSeq : ℕ → SignedPerturbation M)
        (PSeq : ℕ → Measure (α × ℝ)),
        (∀ k, ε k ≠ 0) → Tendsto ε atTop (𝓝 0) →
        Tendsto (fun k ↦ signedPerturbationDist (hSeq k) h) atTop (𝓝 0) →
        (∀ᶠ k in atTop, IsPerturbedMeasure P₀ (ε k) (hSeq k) (PSeq k)) →
        ∀ r > 0, ∀ᶠ k in atTop, ∀ f ∈ F, normF (fun x ↦ f x - f₀ x) < δ →
          lossGateauxRem ℓ M P₀ (ε k) (hSeq k) (PSeq k) f < r) := rfl
/-- Characterization of `HasUniformLossGateauxDiff`. -/
@[simp, grind =] theorem hasUniformLossGateauxDiff_iff :
    HasUniformLossGateauxDiff ℓ F M P₀ normF f₀ ↔
      (IsFiniteMeasure P₀ ∧ ∀ Q ∈ M, IsFiniteMeasure Q) ∧ ∃ δ > 0,
        (∀ f ∈ F, normF (fun x ↦ f x - f₀ x) < δ →
          Integrable (fun z ↦ ℓ (f z.1) z.2) P₀ ∧
            ∀ Q ∈ M, Integrable (fun z ↦ ℓ (f z.1) z.2) Q) ∧
        ∀ (ε : ℕ → ℝ) (h : SignedPerturbation M) (hSeq : ℕ → SignedPerturbation M)
          (PSeq : ℕ → Measure (α × ℝ)),
          (∀ k, ε k ≠ 0) → Tendsto ε atTop (𝓝 0) →
          Tendsto (fun k ↦ signedPerturbationDist (hSeq k) h) atTop (𝓝 0) →
          (∀ᶠ k in atTop, IsPerturbedMeasure P₀ (ε k) (hSeq k) (PSeq k)) →
          ∀ r > 0, ∀ᶠ k in atTop, ∀ f ∈ F, normF (fun x ↦ f x - f₀ x) < δ →
            lossGateauxRem ℓ M P₀ (ε k) (hSeq k) (PSeq k) f < r := Iff.rfl

/-- `HasUniformLossGateauxDiff` holds whenever `P₀` and every `Q ∈ M` are finite and make
`ℓ (f X) Y` integrable in a `normF`-ball around `f₀`. -/
theorem hasUniformLossGateauxDiff_of_integrable
    (hP₀Fin : IsFiniteMeasure P₀) (hMFin : ∀ Q ∈ M, IsFiniteMeasure Q) {δ : ℝ} (hδ : 0 < δ)
    (hInt : ∀ f ∈ F, normF (fun x ↦ f x - f₀ x) < δ →
      Integrable (fun z ↦ ℓ (f z.1) z.2) P₀ ∧ ∀ Q ∈ M, Integrable (fun z ↦ ℓ (f z.1) z.2) Q) :
    HasUniformLossGateauxDiff ℓ F M P₀ normF f₀ := by
  refine ⟨⟨hP₀Fin, hMFin⟩, δ, hδ, hInt, fun ε _ hSeq PSeq hε _ _ hPSeq r hr ↦ ?_⟩
  filter_upwards [hPSeq] with k hk f hf hfδ
  obtain ⟨hI0, hIM⟩ := hInt f hf hfδ
  have hEq := expectedLoss_eq_of_isPerturbedMeasure ℓ f hk hI0
    (hIM _ (hSeq k).pos_mem) (hIM _ (hSeq k).neg_mem)
  rw [lossGateauxRem_def, lossDirGateauxDeriv_eq, hEq, add_sub_cancel_left, mul_assoc,
    mul_div_cancel_left₀ _ (hε k), sub_self, abs_zero]
  exact hr

/-- Continuity of optimization: existence and `O(ε)` `normF`-stability of risk minimizers over
`IsPerturbedMeasure` realizations `Pε` of `P₀ + ε h`. -/
@[expose] def HasLipschitzRiskMinimizer : Prop :=
  ∀ h : SignedPerturbation M, ∃ L ≥ 0, ∃ δ > 0,
    ∀ (ε : ℝ) (Pε : Measure (α × ℝ)), |ε| < δ → IsPerturbedMeasure P₀ ε h Pε →
      ∃ fStar ∈ F, (∀ f ∈ F, expectedLoss ℓ fStar Pε ≤ expectedLoss ℓ f Pε) ∧
        normF (fun x ↦ fStar x - f₀ x) ≤ L * |ε|
/-- Definitional equality for `HasLipschitzRiskMinimizer`. -/
theorem hasLipschitzRiskMinimizer_def : HasLipschitzRiskMinimizer ℓ F M P₀ normF f₀ =
    (∀ h : SignedPerturbation M, ∃ L ≥ 0, ∃ δ > 0,
      ∀ (ε : ℝ) (Pε : Measure (α × ℝ)), |ε| < δ → IsPerturbedMeasure P₀ ε h Pε →
        ∃ fStar ∈ F, (∀ f ∈ F, expectedLoss ℓ fStar Pε ≤ expectedLoss ℓ f Pε) ∧
          normF (fun x ↦ fStar x - f₀ x) ≤ L * |ε|) := rfl
/-- Characterization of `HasLipschitzRiskMinimizer`. -/
@[simp, grind =] theorem hasLipschitzRiskMinimizer_iff :
    HasLipschitzRiskMinimizer ℓ F M P₀ normF f₀ ↔
      ∀ h : SignedPerturbation M, ∃ L ≥ 0, ∃ δ > 0,
        ∀ (ε : ℝ) (Pε : Measure (α × ℝ)), |ε| < δ → IsPerturbedMeasure P₀ ε h Pε →
          ∃ fStar ∈ F, (∀ f ∈ F, expectedLoss ℓ fStar Pε ≤ expectedLoss ℓ f Pε) ∧
            normF (fun x ↦ fStar x - f₀ x) ≤ L * |ε| := Iff.rfl

/-- Continuity of `f ↦ lossDirGateauxDeriv ℓ f P₀ h` at `f₀` relative to `normF`. -/
@[expose] def HasContinuousLossGateauxDeriv : Prop :=
  ∀ h : SignedPerturbation M, ∀ ε > 0, ∃ δ > 0, ∀ f ∈ F, normF (fun x ↦ f x - f₀ x) < δ →
    |lossDirGateauxDeriv ℓ f P₀ h - lossDirGateauxDeriv ℓ f₀ P₀ h| < ε
/-- Definitional equality for `HasContinuousLossGateauxDeriv`. -/
theorem hasContinuousLossGateauxDeriv_def : HasContinuousLossGateauxDeriv ℓ F M P₀ normF f₀ =
    (∀ h : SignedPerturbation M, ∀ ε > 0, ∃ δ > 0, ∀ f ∈ F, normF (fun x ↦ f x - f₀ x) < δ →
      |lossDirGateauxDeriv ℓ f P₀ h - lossDirGateauxDeriv ℓ f₀ P₀ h| < ε) := rfl
/-- Characterization of `HasContinuousLossGateauxDeriv`. -/
@[simp, grind =] theorem hasContinuousLossGateauxDeriv_iff :
    HasContinuousLossGateauxDeriv ℓ F M P₀ normF f₀ ↔
      ∀ h : SignedPerturbation M, ∀ ε > 0, ∃ δ > 0, ∀ f ∈ F, normF (fun x ↦ f x - f₀ x) < δ →
        |lossDirGateauxDeriv ℓ f P₀ h - lossDirGateauxDeriv ℓ f₀ P₀ h| < ε := Iff.rfl
end RegConds

section RateConds
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
  (ℓ : ℝ → ℝ → ℝ) (P₀ : Measure (α × ℝ)) (normF : (α → ℝ) → ℝ)
  (fHat : ∀ n, Ω n → α → ℝ) (f₀ : α → ℝ)

omit [MeasurableSpace α] in
/-- Quarter-root (`o_P(n^{-1/4})`) convergence rate of `fHat n` to `f₀` with respect to `normF`.
-/
@[expose] def HasQuarterRootRate : Prop := ∀ ε > 0, Tendsto
  (fun n : ℕ ↦ (P n).real {ω | ε ≤ ((n : ℝ) ^ (1 / 4 : ℝ)) * normF (fun x ↦ fHat n ω x - f₀ x)})
  atTop (𝓝 0)
omit [MeasurableSpace α] in
/-- Definitional equality for `HasQuarterRootRate`. -/
theorem hasQuarterRootRate_def : HasQuarterRootRate P normF fHat f₀ =
    (∀ ε > 0, Tendsto (fun n : ℕ ↦
      (P n).real {ω | ε ≤ ((n : ℝ) ^ (1 / 4 : ℝ)) * normF (fun x ↦ fHat n ω x - f₀ x)})
      atTop (𝓝 0)) := rfl
omit [MeasurableSpace α] in
/-- Characterization of `HasQuarterRootRate`. -/
@[simp, grind =] theorem hasQuarterRootRate_iff : HasQuarterRootRate P normF fHat f₀ ↔
    ∀ ε > 0, Tendsto (fun n : ℕ ↦
      (P n).real {ω | ε ≤ ((n : ℝ) ^ (1 / 4 : ℝ)) * normF (fun x ↦ fHat n ω x - f₀ x)})
      atTop (𝓝 0) := Iff.rfl

/-- Weak `L²(P₀)` consistency of `lossInfluenceDiff ℓ (fHat n ω) f₀ P₀`. -/
@[expose] def HasWeakInfluenceConsistency : Prop :=
  (∀ n ω, MemLp (lossInfluenceDiff ℓ (fHat n ω) f₀ P₀) 2 P₀) ∧ ∀ ε > 0, Tendsto
    (fun n : ℕ ↦ (P n).real {ω | ε ≤ ∫ z, lossInfluenceDiff ℓ (fHat n ω) f₀ P₀ z ^ 2 ∂P₀})
    atTop (𝓝 0)
/-- Definitional equality for `HasWeakInfluenceConsistency`. -/
theorem hasWeakInfluenceConsistency_def : HasWeakInfluenceConsistency P ℓ P₀ fHat f₀ =
    ((∀ n ω, MemLp (lossInfluenceDiff ℓ (fHat n ω) f₀ P₀) 2 P₀) ∧ ∀ ε > 0, Tendsto
      (fun n : ℕ ↦ (P n).real {ω | ε ≤ ∫ z, lossInfluenceDiff ℓ (fHat n ω) f₀ P₀ z ^ 2 ∂P₀})
      atTop (𝓝 0)) := rfl
/-- Characterization of `HasWeakInfluenceConsistency`. -/
@[simp, grind =] theorem hasWeakInfluenceConsistency_iff :
    HasWeakInfluenceConsistency P ℓ P₀ fHat f₀ ↔
      (∀ n ω, MemLp (lossInfluenceDiff ℓ (fHat n ω) f₀ P₀) 2 P₀) ∧ ∀ ε > 0, Tendsto
        (fun n : ℕ ↦ (P n).real {ω | ε ≤ ∫ z, lossInfluenceDiff ℓ (fHat n ω) f₀ P₀ z ^ 2 ∂P₀})
        atTop (𝓝 0) := Iff.rfl
end RateConds

end Conditions
end Papers.arxiv_2501_17520
end
