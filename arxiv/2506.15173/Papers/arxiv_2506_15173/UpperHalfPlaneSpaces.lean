module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksei Aleksandrov, Vladimir Peller,
   "Analytic Schur multipliers", arXiv:2506.15173, https://arxiv.org/abs/2506.15173. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2506_15173/README.md.
-/

public import PaperLib.Analysis.Complex.RadialPoisson.SeparateAnalytic
public import PaperLib.Analysis.OperatorIdeal.DoubleOperatorIntegral.Basic
public import PaperLib.Analysis.OperatorSpace.HaagerupTensor.Haagerup

/-!
# Section 1: Double Operator Integrals, Haagerup Tensor Products, and Analytic UHP Function Spaces

Formalizes the definitions and preliminary characterizations from Section 1 and
Definition 4 of A. B. Aleksandrov and V. V. Peller,
*"Analytic Schur multipliers"* (`arXiv:2506.15173`):

* Double operator integrals on `S₂(H)`, trace-class Schur multipliers
  `\mathfrak{M}_{E₁, E₂}` (Definition 1), operator duality on `B(H)`, and universal Borel Schur
  multipliers `\mathfrak{M}(\mathbb{R}^2)` and `\mathfrak{M}_{\mathrm{d}}(S \times T)`
  (Definition 4) together with
  `\mathfrak{M}(\mathbb{R}^2) \subseteq \mathfrak{M}_{\mathrm{d}}(\mathbb{R}^2)`.
* Haagerup tensor products `X \otimes_{\mathrm{h}} Y` (Definition 2), Birman--Solomyak sufficiency,
  and the `C_b(\mathbb{R})` and `C(\widehat{\mathbb{R}})` characterizations from `\label{In}`.
* The upper half-plane analytic spaces `H^\infty_{\mathrm{r}}(\mathbb{C}_+^2)`,
  `H^\infty_{\mathrm{r}}(\mathbb{C}_+)`, `\mathrm{C}_{\mathrm{A},\infty}`,
  `\mathrm{C}_{\mathrm{A}}(\mathbb{C}_+)`,
  `\mathrm{C}^{\mathrm{S}}_{\mathrm{A},\infty}(\mathbb{C}_+^2)`,
  `\mathrm{C}^{\mathrm{S}}_{\mathrm{A}}(\mathbb{C}_+^2)`, and
  `\mathfrak{M}_{\mathrm{A}}(\mathbb{C}_+^2)` (Definition 3), together with uniform closedness
  and concrete non-trivial witnesses.

## Main declarations

* `Papers.arxiv_2506_15173.doiHS`, `Papers.arxiv_2506_15173.IsSchurMultiplier`,
  `Papers.arxiv_2506_15173.schurMultiplierNorm`, `Papers.arxiv_2506_15173.doiOp`:
  Hilbert--Schmidt and bounded-operator double operator integrals (`\label{dvopi}`, Def. 1).
* `Papers.arxiv_2506_15173.IsBorelSchurMultiplierReal`,
  `Papers.arxiv_2506_15173.borelSchurNormReal`,
  `Papers.arxiv_2506_15173.isDiscreteSchurMultiplier_and_norm_le_of_borelReal`:
  Borel and matrix Schur multipliers (Def. 4).
* `Papers.arxiv_2506_15173.borelSchur_boundedContinuous_real_mem_haagerup`,
  `Papers.arxiv_2506_15173.borelSchur_continuousLimit_real_mem_haagerup`:
  `C_b(\mathbb{R})` and `C(\widehat{\mathbb{R}})` Haagerup characterizations
  (`AnalMult.tex:205--208`).
* `Papers.arxiv_2506_15173.uhpRadialOneSet`,
  `Papers.arxiv_2506_15173.uhpContBoundaryOneSet`,
  `Papers.arxiv_2506_15173.uhpVanishingOneSet`,
  `Papers.arxiv_2506_15173.IsAnalyticSchurMultiplierUHP`,
  `Papers.arxiv_2506_15173.MemUHPSliceContBoundaryTwo`,
  `Papers.arxiv_2506_15173.MemUHPSliceVanishingTwo`: analytic Schur multiplier and slice
  algebras on `\overline{\mathbb{C}_+}^2` (Def. 3).

## Source correspondence

* `AnalMult.tex`: Section 1 (`\label{In}`, lines 112--285) and
  Definition 4 (lines 302--324).

## Formalization Notes

* `AnalMult.tex:152` states `\Phi \in \mathfrak{M}_{E_2, E_1}` for the bounded-operator duality
  transformer `Q \mapsto \iint \Phi \, dE_1 Q \, dE_2`; the required hypothesis is
  `\Phi^{\mathsf{T}} \in \mathfrak{M}_{E_2, E_1}` (equivalently `\Phi \in \mathfrak{M}_{E_1, E_2}`),
  captured in `Papers.arxiv_2506_15173.doiOp` and
  `Papers.arxiv_2506_15173.isSchurMultiplier_iff_transpose`.
-/

public section

noncomputable section

open Bornology BoundedContinuousFunction Complex DoubleOperatorIntegral Filter HaagerupTensor
  MeasureTheory Metric SchurMultiplier Set Topology
open scoped ENNReal InnerProductSpace lp

namespace Papers.arxiv_2506_15173

/-! ## Section 1.1: Double Operator Integrals and Schur Multipliers -/

section DoubleOperatorIntegrals

/-- The Birman--Solomyak double operator integral on Hilbert--Schmidt operators `S₂(H)`. -/
def doiHS {X Y H : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [StandardBorelSpace Y] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (E₁ : TauCeti.ProjValMeasure X H) (E₂ : TauCeti.ProjValMeasure Y H)
    (Φ : TauCeti.BoundedBorelFunction (X × Y)) :
    HilbertSchmidtSpace H →L[ℂ] HilbertSchmidtSpace H :=
  doubleOpIntegralHS E₁ E₂ Φ

/-- The `S₂` norm estimate for the double operator integral on Hilbert--Schmidt operators. -/
theorem norm_doiHS_apply_le {X Y H : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [StandardBorelSpace Y] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (E₁ : TauCeti.ProjValMeasure X H) (E₂ : TauCeti.ProjValMeasure Y H)
    (Φ : TauCeti.BoundedBorelFunction (X × Y)) (Q : HilbertSchmidtSpace H) :
    ‖doiHS E₁ E₂ Φ Q‖ ≤ ‖Φ‖ * ‖Q‖ :=
  norm_doubleOpIntegralHS_apply_le E₁ E₂ Φ Q

/-- Trace-class (`S₁`) Schur multiplier predicate `\mathfrak{M}_{E₁, E₂}` (Definition 1). -/
abbrev IsSchurMultiplier {X Y H : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [StandardBorelSpace Y] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (E₁ : TauCeti.ProjValMeasure X H) (E₂ : TauCeti.ProjValMeasure Y H)
    (Φ : X → Y → ℂ) : Prop :=
  DoubleOperatorIntegral.IsSchurMultiplier E₁ E₂ Φ

/-- Trace-class Schur multiplier norm `\|\Phi\|_{\mathfrak{M}_{E₁, E₂}}`. -/
abbrev schurMultiplierNorm {X Y H : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [StandardBorelSpace Y] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (E₁ : TauCeti.ProjValMeasure X H) (E₂ : TauCeti.ProjValMeasure Y H)
    (Φ : X → Y → ℂ) : ℝ :=
  DoubleOperatorIntegral.schurMultiplierNorm E₁ E₂ Φ

/-- Transpose duality condition connecting `IsSchurMultiplier E₁ E₂ Φ` and
`\Phi^{\mathsf{T}} \in \mathfrak{M}_{E₂, E₁}` (correcting `AnalMult.tex:152`). -/
theorem isSchurMultiplier_iff_transpose {X Y H : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [StandardBorelSpace Y] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (E₁ : TauCeti.ProjValMeasure X H) (E₂ : TauCeti.ProjValMeasure Y H) (Φ : X → Y → ℂ) :
    IsSchurMultiplier E₁ E₂ Φ ↔ IsSchurMultiplier E₂ E₁ (fun y x ↦ Φ x y) :=
  isSchurMultiplier_swap_iff E₁ E₂ Φ

/-- The bounded linear transformer `B(H) →L[ℂ] B(H)` defined by `(S₁)* ≅ B(H)` duality
when `\Phi^{\mathsf{T}} \in \mathfrak{M}_{E₂, E₁}` (equivalently
`\Phi \in \mathfrak{M}_{E₁, E₂}`). -/
def doiOp {X Y H : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [StandardBorelSpace Y] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (E₁ : TauCeti.ProjValMeasure X H) (E₂ : TauCeti.ProjValMeasure Y H)
    {Φ : X → Y → ℂ} (hΦT : IsSchurMultiplier E₂ E₁ (fun y x ↦ Φ x y)) :
    (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H) :=
  doubleOpIntegralOp E₁ E₂ ((isSchurMultiplier_iff_transpose E₁ E₂ Φ).2 hΦT)

/-- Operator norm of `doiOp` equals `schurMultiplierNorm E₁ E₂ Φ`. -/
theorem norm_doiOp {X Y H : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [StandardBorelSpace Y] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (E₁ : TauCeti.ProjValMeasure X H) (E₂ : TauCeti.ProjValMeasure Y H)
    {Φ : X → Y → ℂ} (hΦT : IsSchurMultiplier E₂ E₁ (fun y x ↦ Φ x y)) :
    ‖doiOp E₁ E₂ hΦT‖ = schurMultiplierNorm E₁ E₂ Φ :=
  norm_doubleOpIntegralOp E₁ E₂ ((isSchurMultiplier_iff_transpose E₁ E₂ Φ).2 hΦT)

/-- Trace duality formula characterizing `doiOp`. -/
theorem operatorTrace_doiOp_comp {X Y H : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [StandardBorelSpace Y] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (E₁ : TauCeti.ProjValMeasure X H) (E₂ : TauCeti.ProjValMeasure Y H)
    {Φ : X → Y → ℂ} (hΦT : IsSchurMultiplier E₂ E₁ (fun y x ↦ Φ x y))
    (Q : H →L[ℂ] H) (R : TraceClassSpace H) :
    ((doiOp E₁ E₂ hΦT Q) ∘L R.toContinuousLinearMap).operatorTrace =
      (Q ∘L (hΦT.s1Op R).toContinuousLinearMap).operatorTrace := by
  simpa only [doiOp] using
    operatorTrace_doubleOpIntegralOp_comp E₁ E₂
      ((isSchurMultiplier_iff_transpose E₁ E₂ Φ).2 hΦT) Q R

/-- Restriction of `doiOp` to Hilbert--Schmidt operators agrees with `doubleOpIntegralHS`. -/
@[simp] theorem doiOp_op_eq {X Y H : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [StandardBorelSpace Y] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (E₁ : TauCeti.ProjValMeasure X H) (E₂ : TauCeti.ProjValMeasure Y H)
    {Φ : X → Y → ℂ} (hΦT : IsSchurMultiplier E₂ E₁ (fun y x ↦ Φ x y))
    (Q : HilbertSchmidtSpace H) :
    doiOp E₁ E₂ hΦT Q.op =
      (doubleOpIntegralHS E₁ E₂
        ((isSchurMultiplier_iff_transpose E₁ E₂ Φ).2 hΦT).symbol Q).op := by
  simpa only [doiOp] using
    doubleOpIntegralOp_op_eq E₁ E₂ ((isSchurMultiplier_iff_transpose E₁ E₂ Φ).2 hΦT) Q

/-- Universal Borel Schur multipliers on `\mathbb{R}^2` (`\mathfrak{M}(\mathbb{R}^2)`). -/
abbrev IsBorelSchurMultiplierReal (Φ : ℝ → ℝ → ℂ) : Prop :=
  IsBorelSchurMultiplier Φ

/-- Universal Borel Schur multiplier norm `\|\Phi\|_{\mathfrak{M}(\mathbb{R}^2)}`. -/
abbrev borelSchurNormReal (Φ : ℝ → ℝ → ℂ) : ℝ :=
  borelSchurNorm Φ

/-- Every universal Borel Schur multiplier on `\mathbb{R}^2` is a discrete Schur multiplier with
contractive norm
`\|\Phi\|_{\mathfrak{M}_{\mathrm{d}}(\mathbb{R}^2)} \le \|\Phi\|_{\mathfrak{M}(\mathbb{R}^2)}`. -/
theorem isDiscreteSchurMultiplier_and_norm_le_of_borelReal {Φ : ℝ → ℝ → ℂ}
    (hΦ : IsBorelSchurMultiplierReal Φ) :
    IsDiscreteSchurMultiplier Φ ∧ discreteSchurNorm Φ ≤ borelSchurNormReal Φ :=
  ⟨hΦ.isDiscreteSchurMultiplier, discreteSchurNorm_le_borelSchurNorm hΦ⟩

end DoubleOperatorIntegrals

/-! ## Section 1.2: Haagerup Tensor Products and Real-Line Regularity Characterizations -/

section HaagerupIntroduction

/-- Haagerup-series sufficiency (`[BSh2]`): a pointwise Haagerup series of measurable square-bounded
columns produces a universal Borel Schur multiplier on `\mathbb{R}^2` with norm at most
`M₁ * M₂`. -/
theorem borelSchur_of_hasSum_mul {φ ψ : ℕ → ℝ → ℂ} {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hφ_meas : ∀ n, Measurable (φ n)) (hψ_meas : ∀ n, Measurable (ψ n))
    (hφ_sum : ∀ x, Summable fun n ↦ ‖φ n x‖ ^ 2) (hψ_sum : ∀ y, Summable fun n ↦ ‖ψ n y‖ ^ 2)
    (hφ_sq : ∀ x, (∑' n, ‖φ n x‖ ^ 2) ≤ M₁ ^ 2) (hψ_sq : ∀ y, (∑' n, ‖ψ n y‖ ^ 2) ≤ M₂ ^ 2)
    {Φ : ℝ → ℝ → ℂ} (hΦ_sum : ∀ x y, HasSum (fun n ↦ φ n x * ψ n y) (Φ x y)) :
    IsBorelSchurMultiplierReal Φ ∧ borelSchurNormReal Φ ≤ M₁ * M₂ :=
  isBorelSchurMultiplier_of_hasSum_mul hM₁ hM₂ hφ_meas hψ_meas hφ_sum hψ_sum hφ_sq hψ_sq hΦ_sum

/-- Real-line `C_b(\mathbb{R})` subspace inside `ℝ → ℂ`. -/
def realBoundedContinuousSet : Set (ℝ → ℂ) :=
  Set.range (DFunLike.coe : (ℝ →ᵇ ℂ) → ℝ → ℂ)

/-- Real-line `C(\widehat{\mathbb{R}})` subspace of continuous functions admitting a finite
limit as `|t| → \infty`. -/
def realContinuousLimitSet : Set (ℝ → ℂ) :=
  { f : ℝ → ℂ | Continuous f ∧ ∃ L : ℂ, Tendsto f (cobounded ℝ) (𝓝 L) }

/-- Specialization (`AnalMult.tex:205--207`): if `\Phi \in \mathfrak{M}(\mathbb{R}^2)` and
every slice `\Phi(\cdot, y)` and `\Phi(x, \cdot)` belongs to `C_b(\mathbb{R})`, then
`\Phi \in C_b(\mathbb{R}) \otimes_{\mathrm{h}} C_b(\mathbb{R})` with
`\|\Phi\|_{C_b \otimes_{\mathrm{h}} C_b} = \|\Phi\|_{\mathfrak{M}_{\mathrm{d}}(\mathbb{R}^2)}
\le \|\Phi\|_{\mathfrak{M}(\mathbb{R}^2)}`. -/
theorem borelSchur_boundedContinuous_real_mem_haagerup {Φ : ℝ → ℝ → ℂ}
    (hΦ : IsBorelSchurMultiplierReal Φ)
    (h₁ : ∀ y, (fun x ↦ Φ x y) ∈ realBoundedContinuousSet)
    (h₂ : ∀ x, (fun y ↦ Φ x y) ∈ realBoundedContinuousSet) :
    MemHaagerupTensor realBoundedContinuousSet realBoundedContinuousSet Φ ∧
      haagerupNorm realBoundedContinuousSet realBoundedContinuousSet Φ = discreteSchurNorm Φ ∧
      haagerupNorm realBoundedContinuousSet realBoundedContinuousSet Φ ≤ borelSchurNormReal Φ := by
  have hc₁ : ∀ y, Continuous fun x ↦ Φ x y := fun y ↦ let ⟨f, hf⟩ := h₁ y; hf ▸ f.continuous
  have hc₂ : ∀ x, Continuous fun y ↦ Φ x y := fun x ↦ let ⟨g, hg⟩ := h₂ x; hg ▸ g.continuous
  have hm : MemHaagerupTensor realBoundedContinuousSet realBoundedContinuousSet Φ :=
    (memHaagerupTensor_boundedContinuousFunction_real_iff Φ).mpr
      ⟨hΦ.isDiscreteSchurMultiplier, hc₁, hc₂⟩
  have hnorm : haagerupNorm realBoundedContinuousSet realBoundedContinuousSet Φ =
      discreteSchurNorm Φ := haagerupNorm_boundedContinuousFunction_real_eq hm
  exact ⟨hm, hnorm, hnorm ▸ discreteSchurNorm_le_borelSchurNorm hΦ⟩

/-- Specialization (`AnalMult.tex:208--209`): if `\Phi \in \mathfrak{M}(\mathbb{R}^2)` and
every slice belongs to `C(\widehat{\mathbb{R}})`, then
`\Phi \in C(\widehat{\mathbb{R}}) \otimes_{\mathrm{h}} C(\widehat{\mathbb{R}})` with
`\|\Phi\|_{C(\widehat{\mathbb{R}}) \otimes_{\mathrm{h}} C(\widehat{\mathbb{R}})} =
\|\Phi\|_{\mathfrak{M}_{\mathrm{d}}(\mathbb{R}^2)} \le \|\Phi\|_{\mathfrak{M}(\mathbb{R}^2)}`. -/
theorem borelSchur_continuousLimit_real_mem_haagerup {Φ : ℝ → ℝ → ℂ}
    (hΦ : IsBorelSchurMultiplierReal Φ)
    (h₁ : ∀ y, (fun x ↦ Φ x y) ∈ realContinuousLimitSet)
    (h₂ : ∀ x, (fun y ↦ Φ x y) ∈ realContinuousLimitSet) :
    MemHaagerupTensor realContinuousLimitSet realContinuousLimitSet Φ ∧
      haagerupNorm realContinuousLimitSet realContinuousLimitSet Φ = discreteSchurNorm Φ ∧
      haagerupNorm realContinuousLimitSet realContinuousLimitSet Φ ≤ borelSchurNormReal Φ := by
  have hm : MemHaagerupTensor realContinuousLimitSet realContinuousLimitSet Φ :=
    (memHaagerupTensor_continuous_cobounded_real_iff Φ).mpr
      ⟨hΦ.isDiscreteSchurMultiplier, h₁, h₂⟩
  have hnorm : haagerupNorm realContinuousLimitSet realContinuousLimitSet Φ =
      discreteSchurNorm Φ := haagerupNorm_continuous_cobounded_real_eq hm
  exact ⟨hm, hnorm, hnorm ▸ discreteSchurNorm_le_borelSchurNorm hΦ⟩

end HaagerupIntroduction

/-! ## Section 1.3: Analytic Upper Half-Plane Spaces and `M_A(C_+^2)` -/

section UpperHalfPlaneSpaces

/-- The one-variable radial-limit Hardy space `H^\infty_{\mathrm{r}}(\mathbb{C}_+)` as a set
of functions on `\overline{\mathbb{C}_+}`. -/
def uhpRadialOneSet : Set (closedUpperHalfPlane → ℂ) :=
  { f : closedUpperHalfPlane → ℂ | MemHalfPlaneRadial f }

@[simp] theorem mem_uhpRadialOneSet_iff {f : closedUpperHalfPlane → ℂ} :
    f ∈ uhpRadialOneSet ↔ MemHalfPlaneRadial f := Iff.rfl

/-- `uhpRadialOneSet` is a uniformly closed subspace of `closedUpperHalfPlane → ℂ`. -/
theorem isUniformlyClosedSubspace_uhpRadialOneSet :
    IsUniformlyClosedSubspace uhpRadialOneSet := by
  rw [isUniformlyClosedSubspace_def]
  refine ⟨memHalfPlaneRadial_zero, fun _ hf _ hg ↦ hf.add hg, fun c _ hf ↦ hf.smul c,
    fun f g hf hunif ↦ ?_⟩
  let F : ℕ → HalfPlaneRadialAlg := fun n ↦ HalfPlaneRadialAlg.of (hf n)
  have hF_apply (n : ℕ) (z : closedUpperHalfPlane) : (F n).1 z = f n z := rfl
  have hF_lim : TendstoUniformly (fun n z ↦ (F n).1 z) g atTop := hunif
  obtain ⟨N, hN⟩ := (Metric.tendstoUniformly_iff.mp hunif 1 one_pos).exists
  have hg_bdd : ∃ B : ℝ, ∀ z : closedUpperHalfPlane, ‖g z‖ ≤ B := by
    refine ⟨‖F N‖ + 1, fun z ↦ ?_⟩
    have hz : ‖g z - (F N).1 z‖ < 1 := by
      simpa only [dist_eq_norm, hF_apply] using hN z
    linarith [norm_sub_norm_le (g z) ((F N).1 z),
      norm_halfPlaneRadialAlg_apply_le (F N) z]
  let G : lp (fun _ : closedUpperHalfPlane ↦ ℂ) ∞ := ⟨g, memℓp_infty ⟨hg_bdd.choose, by
    rintro _ ⟨z, rfl⟩; exact hg_bdd.choose_spec z⟩⟩
  have hconv : Tendsto (fun n ↦ (F n).1) atTop (𝓝 G) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.mp hF_lim (ε / 2) (half_pos hε)] with n hn
    rw [dist_eq_norm]
    refine lt_of_le_of_lt (lp.norm_le_of_forall_le (half_pos hε).le fun z ↦ ?_) (half_lt_self hε)
    rw [lp.coeFn_sub, Pi.sub_apply]
    change ‖(F n).1 z - g z‖ ≤ ε / 2
    rw [← dist_eq_norm, dist_comm]
    exact (hn z).le
  have hmem : G ∈ HalfPlaneRadialAlg :=
    isClosed_halfPlaneRadialAlg.mem_of_tendsto hconv (Eventually.of_forall fun n ↦ (F n).2)
  exact mem_halfPlaneRadialAlg_iff.mp hmem

/-- The boundary-continuous UHP space `\mathrm{C}_{\mathrm{A},\infty}(\mathbb{C}_+)` as a set
of functions on `\overline{\mathbb{C}_+}`. -/
def uhpContBoundaryOneSet : Set (closedUpperHalfPlane → ℂ) :=
  { f : closedUpperHalfPlane → ℂ | ∃ F : HalfPlaneContBoundaryAlg, ∀ z, F.1 z = f z }

@[simp] theorem mem_uhpContBoundaryOneSet_iff {f : closedUpperHalfPlane → ℂ} :
    f ∈ uhpContBoundaryOneSet ↔ ∃ F : HalfPlaneContBoundaryAlg, ∀ z, F.1 z = f z := Iff.rfl

/-- Real-line trace subspace of `\mathrm{C}_{\mathrm{A},\infty}(\mathbb{C}_+)` inside `ℝ → ℂ`. -/
def uhpContBoundaryRealTraceSet : Set (ℝ → ℂ) :=
  Set.range (fun F : HalfPlaneContBoundaryAlg ↦ ⇑(HalfPlaneContBoundaryAlg.toRealBCF F))

/-- Real-line trace of `uhpContBoundaryOneSet` equals `uhpContBoundaryRealTraceSet`. -/
theorem uhpContBoundaryRealTraceSet_iff (g : ℝ → ℂ) :
    g ∈ uhpContBoundaryRealTraceSet ↔
      ∃ F : HalfPlaneContBoundaryAlg, ∀ x : ℝ, F.1 (ofRealClosedUHP x) = g x := by
  simp only [uhpContBoundaryRealTraceSet, Set.mem_range, funext_iff,
    HalfPlaneContBoundaryAlg.toRealBCF_apply]

/-- `uhpContBoundaryOneSet` is a uniformly closed subspace of `closedUpperHalfPlane → ℂ`. -/
theorem isUniformlyClosedSubspace_uhpContBoundaryOneSet :
    IsUniformlyClosedSubspace uhpContBoundaryOneSet := by
  rw [isUniformlyClosedSubspace_def]
  refine ⟨⟨0, fun _ ↦ rfl⟩, ?_, ?_, fun f g hf hunif ↦ ?_⟩
  · rintro _ ⟨F, hF⟩ _ ⟨G, hG⟩; exact ⟨F + G, fun z ↦ by simp [hF z, hG z]⟩
  · rintro c _ ⟨F, hF⟩; exact ⟨c • F, fun z ↦ by simp [hF z]⟩
  · choose F hF using hf
    have hg_cont : Continuous g := hunif.continuous
      ((Eventually.of_forall fun n ↦ by
        rw [show f n = ⇑(F n).1 from funext fun z ↦ (hF n z).symm]
        exact (F n).1.continuous).frequently)
    obtain ⟨N, hN⟩ := (Metric.tendstoUniformly_iff.mp hunif 1 one_pos).exists
    let Gb : closedUpperHalfPlane →ᵇ ℂ :=
      BoundedContinuousFunction.ofNormedAddCommGroup g hg_cont (‖F N‖ + 1) fun z ↦ by
        have hd : ‖g z - f N z‖ < 1 := by simpa only [dist_eq_norm, dist_comm] using hN z
        have hfn : ‖f N z‖ ≤ ‖F N‖ := hF N z ▸ norm_halfPlaneContBoundaryAlg_apply_le (F N) z
        linarith [norm_sub_norm_le (g z) (f N z)]
    have hFG : Tendsto (fun n ↦ (F n).1) atTop (𝓝 Gb) := Metric.tendsto_nhds.mpr fun ε hε ↦ by
      filter_upwards [Metric.tendstoUniformly_iff.mp hunif (ε / 2) (half_pos hε)] with n hn
      refine lt_of_le_of_lt ((BoundedContinuousFunction.dist_le (half_pos hε).le).mpr fun z ↦ ?_)
        (half_lt_self hε)
      change dist ((F n).1 z) (g z) ≤ ε / 2
      rw [hF n z, dist_comm]; exact (hn z).le
    have hmem : Gb ∈ DomainAlg UpperHalfPlane.upperHalfPlaneSet :=
      (isClosed_domainAlg UpperHalfPlane.isOpen_upperHalfPlaneSet).mem_of_tendsto hFG
        (Eventually.of_forall fun n ↦ (F n).2)
    exact ⟨⟨Gb, hmem⟩, fun _ ↦ rfl⟩

/-- `uhpContBoundaryRealTraceSet` is a uniformly closed subspace of `ℝ → ℂ`. -/
theorem isUniformlyClosedSubspace_uhpContBoundaryRealTraceSet :
    IsUniformlyClosedSubspace uhpContBoundaryRealTraceSet := by
  have hclosed : IsClosed
      { g : ℝ →ᵇ ℂ | ∃ F : HalfPlaneContBoundaryAlg, ∀ x : ℝ, F.1 (ofRealClosedUHP x) = g x } :=
    isClosed_range_restrict_halfPlaneContBoundaryAlg
  let S : Submodule ℂ (ℝ →ᵇ ℂ) := HalfPlaneContBoundaryAlg.toRealBCF.toLinearMap.range
  have hS_eq : (S : Set (ℝ →ᵇ ℂ)) =
      { g : ℝ →ᵇ ℂ | ∃ F : HalfPlaneContBoundaryAlg, ∀ x : ℝ, F.1 (ofRealClosedUHP x) = g x } := by
    ext g
    constructor
    · rintro ⟨F, rfl⟩
      exact ⟨F, fun x ↦ by
        rw [AlgHom.toLinearMap_apply, HalfPlaneContBoundaryAlg.toRealBCF_apply]⟩
    · rintro ⟨F, hF⟩
      refine ⟨F, BoundedContinuousFunction.ext fun x ↦ ?_⟩
      rw [AlgHom.toLinearMap_apply, HalfPlaneContBoundaryAlg.toRealBCF_apply, hF x]
  have hS_closed : IsClosed (S : Set (ℝ →ᵇ ℂ)) := hS_eq ▸ hclosed
  have him : DFunLike.coe '' (S : Set (ℝ →ᵇ ℂ)) = uhpContBoundaryRealTraceSet := by
    ext g
    rw [uhpContBoundaryRealTraceSet_iff]
    constructor
    · rintro ⟨G, hGS, rfl⟩; rw [hS_eq] at hGS; exact hGS
    · rintro ⟨F, hF⟩
      exact ⟨HalfPlaneContBoundaryAlg.toRealBCF F, ⟨F, rfl⟩,
        funext fun x ↦ by simpa only [HalfPlaneContBoundaryAlg.toRealBCF_apply] using hF x⟩
  rw [← him]
  exact isUniformlyClosedSubspace_image_closed_boundedContinuousFunction S hS_closed

/-- The vanishing-at-infinity UHP space `\mathrm{C}_{\mathrm{A}}(\mathbb{C}_+)` as a set of
functions on `\overline{\mathbb{C}_+}`. -/
def uhpVanishingOneSet : Set (closedUpperHalfPlane → ℂ) :=
  { f : closedUpperHalfPlane → ℂ | ∃ F : HalfPlaneVanishingAlg, ∀ z, F.1.1 z = f z }

@[simp] theorem mem_uhpVanishingOneSet_iff {f : closedUpperHalfPlane → ℂ} :
    f ∈ uhpVanishingOneSet ↔ ∃ F : HalfPlaneVanishingAlg, ∀ z, F.1.1 z = f z := Iff.rfl

/-- Real-line trace subspace of `\mathrm{C}_{\mathrm{A}}(\mathbb{C}_+)` inside `ℝ → ℂ`. -/
def uhpVanishingRealTraceSet : Set (ℝ → ℂ) :=
  Set.range (fun F : HalfPlaneVanishingAlg ↦ ⇑(HalfPlaneContBoundaryAlg.toRealBCF F.1))

/-- Real-line trace membership equivalence for `uhpVanishingRealTraceSet`. -/
theorem uhpVanishingRealTraceSet_iff (g : ℝ → ℂ) :
    g ∈ uhpVanishingRealTraceSet ↔
      ∃ F : HalfPlaneVanishingAlg, ∀ x : ℝ, F.1.1 (ofRealClosedUHP x) = g x := by
  simp only [uhpVanishingRealTraceSet, Set.mem_range, funext_iff,
    HalfPlaneContBoundaryAlg.toRealBCF_apply]

/-- `uhpVanishingOneSet` is a uniformly closed subspace of `closedUpperHalfPlane → ℂ`. -/
theorem isUniformlyClosedSubspace_uhpVanishingOneSet :
    IsUniformlyClosedSubspace uhpVanishingOneSet := by
  rw [isUniformlyClosedSubspace_def]
  refine ⟨⟨0, fun _ ↦ rfl⟩, ?_, ?_, fun f g hf hunif ↦ ?_⟩
  · rintro _ ⟨F, hF⟩ _ ⟨G, hG⟩; exact ⟨F + G, fun z ↦ by simp [hF z, hG z]⟩
  · rintro c _ ⟨F, hF⟩; exact ⟨c • F, fun z ↦ by simp [hF z]⟩
  · choose F hF using hf
    obtain ⟨G₀, hG₀⟩ := (isUniformlyClosedSubspace_def _ |>.mp
      isUniformlyClosedSubspace_uhpContBoundaryOneSet).2.2.2 f g
      (fun n ↦ ⟨(F n).1, hF n⟩) hunif
    have hfg_lim : Tendsto (fun n ↦ (F n).1) atTop (𝓝 G₀) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [Metric.tendstoUniformly_iff.mp hunif (ε / 2) (half_pos hε)] with n hn
      refine lt_of_le_of_lt ((BoundedContinuousFunction.dist_le (half_pos hε).le).mpr fun z ↦ ?_)
        (half_lt_self hε)
      change dist ((F n).1.1 z) (G₀.1 z) ≤ ε / 2
      rw [hF n z, hG₀ z, dist_comm]; exact (hn z).le
    have hmem : G₀ ∈ HalfPlaneVanishingAlg :=
      isClosed_halfPlaneVanishingAlg.mem_of_tendsto hfg_lim (Eventually.of_forall fun n ↦ (F n).2)
    exact ⟨⟨G₀, hmem⟩, hG₀⟩

/-- `uhpVanishingRealTraceSet` is a uniformly closed subspace of `ℝ → ℂ`. -/
theorem isUniformlyClosedSubspace_uhpVanishingRealTraceSet :
    IsUniformlyClosedSubspace uhpVanishingRealTraceSet := by
  have hclosed : IsClosed
      { g : ℝ →ᵇ ℂ | ∃ F : HalfPlaneVanishingAlg, ∀ x : ℝ, F.1.1 (ofRealClosedUHP x) = g x } :=
    isClosed_range_restrict_halfPlaneVanishingAlg
  let φ : HalfPlaneVanishingAlg →ₗ[ℂ] (ℝ →ᵇ ℂ) :=
    HalfPlaneContBoundaryAlg.toRealBCF.toLinearMap.comp HalfPlaneVanishingAlg.val.toLinearMap
  let S : Submodule ℂ (ℝ →ᵇ ℂ) := φ.range
  have hS_eq : (S : Set (ℝ →ᵇ ℂ)) =
      { g : ℝ →ᵇ ℂ | ∃ F : HalfPlaneVanishingAlg, ∀ x : ℝ, F.1.1 (ofRealClosedUHP x) = g x } := by
    ext g
    constructor
    · rintro ⟨F, rfl⟩
      exact ⟨F, fun x ↦ by
        change F.1.1 (ofRealClosedUHP x) = HalfPlaneContBoundaryAlg.toRealBCF F.1 x
        rw [HalfPlaneContBoundaryAlg.toRealBCF_apply]⟩
    · rintro ⟨F, hF⟩
      refine ⟨F, BoundedContinuousFunction.ext fun x ↦ ?_⟩
      change HalfPlaneContBoundaryAlg.toRealBCF F.1 x = g x
      rw [HalfPlaneContBoundaryAlg.toRealBCF_apply, hF x]
  have hS_closed : IsClosed (S : Set (ℝ →ᵇ ℂ)) := hS_eq ▸ hclosed
  have him : DFunLike.coe '' (S : Set (ℝ →ᵇ ℂ)) = uhpVanishingRealTraceSet := by
    ext g
    rw [uhpVanishingRealTraceSet_iff]
    constructor
    · rintro ⟨G, hGS, rfl⟩; rw [hS_eq] at hGS; exact hGS
    · rintro ⟨F, hF⟩
      exact ⟨HalfPlaneContBoundaryAlg.toRealBCF F.1, ⟨F, rfl⟩,
        funext fun x ↦ by simpa only [HalfPlaneContBoundaryAlg.toRealBCF_apply] using hF x⟩
  rw [← him]
  exact isUniformlyClosedSubspace_image_closed_boundedContinuousFunction S hS_closed

/-- The class `H^\infty_{\mathrm{r}}(\mathbb{C}_+^2)` of bounded holomorphic functions on
`\mathbb{C}_+^2` admitting coordinatewise radial limits everywhere on
`\overline{\mathbb{C}_+}^2`. -/
abbrev MemUHPRadialTwo (Φ : closedUpperHalfPlane × closedUpperHalfPlane → ℂ) : Prop :=
  MemHalfPlaneRadialTwo Φ

/-- The class `\mathrm{C}^{\mathrm{S}}_{\mathrm{A},\infty}(\mathbb{C}_+^2)` of bounded
analytic functions on `\mathbb{C}_+^2` whose coordinate slices lie in
`\mathrm{C}_{\mathrm{A},\infty}(\mathbb{C}_+)`. -/
abbrev MemUHPSliceContBoundaryTwo (Φ : closedUpperHalfPlane × closedUpperHalfPlane → ℂ) : Prop :=
  MemHalfPlaneContBoundaryTwo Φ

/-- Equivalence between `MemUHPSliceContBoundaryTwo` and the paper's characterization: boundedness
on `\overline{\mathbb{C}_+}^2`, separate radial analyticity, and continuous coordinate slices on
`\overline{\mathbb{C}_+}`. -/
theorem memUHPSliceContBoundaryTwo_iff_continuous_slices
    (Φ : closedUpperHalfPlane × closedUpperHalfPlane → ℂ) :
    MemUHPSliceContBoundaryTwo Φ ↔
      MemUHPRadialTwo Φ ∧
        (∀ w : closedUpperHalfPlane, Continuous (fun z : closedUpperHalfPlane ↦ Φ (z, w))) ∧
        (∀ z : closedUpperHalfPlane, Continuous (fun w : closedUpperHalfPlane ↦ Φ (z, w))) :=
  memHalfPlaneContBoundaryTwo_iff_continuous_slices Φ

/-- The class `\mathrm{C}^{\mathrm{S}}_{\mathrm{A}}(\mathbb{C}_+^2)` of bounded analytic functions
on `\mathbb{C}_+^2` whose coordinate slices lie in `\mathrm{C}_{\mathrm{A}}(\mathbb{C}_+)`. -/
abbrev MemUHPSliceVanishingTwo (Φ : closedUpperHalfPlane × closedUpperHalfPlane → ℂ) : Prop :=
  MemHalfPlaneVanishingTwo Φ

/-- Characterization of `MemUHPSliceVanishingTwo` via `MemUHPSliceContBoundaryTwo` and existence
of boundary limits at infinity along `\mathbb{R}` for every slice. -/
theorem memUHPSliceVanishingTwo_iff_tendsto_ofReal
    (Φ : closedUpperHalfPlane × closedUpperHalfPlane → ℂ) :
    MemUHPSliceVanishingTwo Φ ↔
      MemUHPSliceContBoundaryTwo Φ ∧
        (∀ w : closedUpperHalfPlane,
          ∃ L : ℂ, Tendsto (fun x : ℝ ↦ Φ (ofRealClosedUHP x, w)) (cobounded ℝ) (𝓝 L)) ∧
        (∀ z : closedUpperHalfPlane,
          ∃ L : ℂ, Tendsto (fun y : ℝ ↦ Φ (z, ofRealClosedUHP y)) (cobounded ℝ) (𝓝 L)) :=
  memHalfPlaneVanishingTwo_iff_tendsto_ofReal Φ

/-- **Definition 3 (`\mathfrak{M}_{\mathrm{A}}(\mathbb{C}_+^2)`):**
An *analytic Schur multiplier* on `\overline{\mathbb{C}_+}^2` is a function
`\Phi \in H^\infty_{\mathrm{r}}(\mathbb{C}_+^2)` whose real-plane boundary trace
`\Phi|_{\mathbb{R}^2}` is a universal Borel Schur multiplier in `\mathfrak{M}(\mathbb{R}^2)`. -/
def IsAnalyticSchurMultiplierUHP (Φ : closedUpperHalfPlane × closedUpperHalfPlane → ℂ) : Prop :=
  MemUHPRadialTwo Φ ∧
    IsBorelSchurMultiplierReal (fun x y : ℝ ↦ Φ (ofRealClosedUHP x, ofRealClosedUHP y))

/-- Definitional expansion of `IsAnalyticSchurMultiplierUHP`. -/
theorem isAnalyticSchurMultiplierUHP_def
    (Φ : closedUpperHalfPlane × closedUpperHalfPlane → ℂ) :
    IsAnalyticSchurMultiplierUHP Φ ↔
      MemUHPRadialTwo Φ ∧
        IsBorelSchurMultiplierReal (fun x y : ℝ ↦ Φ (ofRealClosedUHP x, ofRealClosedUHP y)) :=
  Iff.rfl

/-- Real-plane Schur norm of an analytic Schur multiplier on `\overline{\mathbb{C}_+}^2`. -/
def analyticSchurNormUHP (Φ : closedUpperHalfPlane × closedUpperHalfPlane → ℂ) : ℝ :=
  borelSchurNormReal (fun x y : ℝ ↦ Φ (ofRealClosedUHP x, ofRealClosedUHP y))

/-- Definitional expansion of `analyticSchurNormUHP`. -/
theorem analyticSchurNormUHP_def
    (Φ : closedUpperHalfPlane × closedUpperHalfPlane → ℂ) :
    analyticSchurNormUHP Φ =
      borelSchurNormReal (fun x y : ℝ ↦ Φ (ofRealClosedUHP x, ofRealClosedUHP y)) := by
  rfl

/-- Every `IsAnalyticSchurMultiplierUHP Φ` has discrete Schur real boundary trace with
`discreteSchurNorm (Φ|_{\mathbb{R}^2}) ≤ analyticSchurNormUHP Φ`. -/
theorem IsAnalyticSchurMultiplierUHP.discreteSchur_real
    {Φ : closedUpperHalfPlane × closedUpperHalfPlane → ℂ}
    (hΦ : IsAnalyticSchurMultiplierUHP Φ) :
    IsDiscreteSchurMultiplier (fun x y : ℝ ↦ Φ (ofRealClosedUHP x, ofRealClosedUHP y)) ∧
      discreteSchurNorm (fun x y : ℝ ↦ Φ (ofRealClosedUHP x, ofRealClosedUHP y)) ≤
        analyticSchurNormUHP Φ :=
  isDiscreteSchurMultiplier_and_norm_le_of_borelReal hΦ.2

/-- Non-trivial positive witness for `IsAnalyticSchurMultiplierUHP`,
`MemUHPSliceVanishingTwo`, and `MemUHPSliceContBoundaryTwo`:
`\Phi(z, w) = (z + i)^{-1} (w + i)^{-1}` is non-constant, vanishes at `\infty`, has `‖\Phi‖ ≤ 1`,
and satisfies `IsAnalyticSchurMultiplierUHP \Phi`. -/
theorem witness_invAddITwoProd_isAnalyticSchurMultiplierUHP :
    IsAnalyticSchurMultiplierUHP (fun p ↦ invAddITwoProd p) ∧
      MemUHPSliceVanishingTwo (fun p ↦ invAddITwoProd p) ∧
      analyticSchurNormUHP (fun p ↦ invAddITwoProd p) ≤ 1 ∧
      invAddITwoProd (ofRealClosedUHP 0, ofRealClosedUHP 0) ≠ 0 := by
  have hvan : MemUHPSliceVanishingTwo (fun p ↦ invAddITwoProd p) :=
    (mem_halfPlaneVanishingTwoAlg_iff.mp invAddITwoProd_mem_halfPlaneVanishingTwoAlg)
  have hrad : MemUHPRadialTwo (fun p ↦ invAddITwoProd p) :=
    hvan.memHalfPlaneContBoundaryTwo.memHalfPlaneRadialTwo
  let φ : ℕ → ℝ → ℂ := fun n x ↦ if n = 0 then (1 : ℂ) / ((x : ℂ) + I) else 0
  let ψ : ℕ → ℝ → ℂ := fun n y ↦ if n = 0 then (1 : ℂ) / ((y : ℂ) + I) else 0
  have hnorm_inv (x : ℝ) : ‖(1 : ℂ) / ((x : ℂ) + I)‖ ≤ 1 := by
    rw [one_div, norm_inv]
    have hge : 1 ≤ ‖(x : ℂ) + I‖ := by
      calc (1 : ℝ) = |((x : ℂ) + I).im| := by simp
        _ ≤ ‖(x : ℂ) + I‖ := Complex.abs_im_le_norm _
    exact inv_le_one_of_one_le₀ hge
  have hφ_meas : ∀ n, Measurable (φ n) := fun n ↦ by
    by_cases hn : n = 0
    · subst hn
      have hc : Continuous (fun x : ℝ ↦ (1 : ℂ) / ((x : ℂ) + I)) :=
        continuous_const.div (Complex.continuous_ofReal.add continuous_const) fun x h ↦ by
          have := congrArg Complex.im h
          simp at this
      have hfun : φ 0 = fun x : ℝ ↦ (1 : ℂ) / ((x : ℂ) + I) := funext fun x ↦ rfl
      exact hfun ▸ hc.measurable
    · simp [φ, hn, measurable_const]
  have hbor := borelSchur_of_hasSum_mul (φ := φ) (ψ := ψ) zero_le_one zero_le_one
    hφ_meas hφ_meas
    (fun x ↦ summable_of_ne_finset_zero (f := fun n ↦ ‖φ n x‖ ^ 2) (s := {0}) fun n hn ↦ by
      simp [φ, Finset.mem_singleton.not.mp hn])
    (fun y ↦ summable_of_ne_finset_zero (f := fun n ↦ ‖ψ n y‖ ^ 2) (s := {0}) fun n hn ↦ by
      simp [ψ, Finset.mem_singleton.not.mp hn])
    (fun x ↦ le_of_eq_of_le (tsum_eq_single 0 fun n hn ↦ by
      simp [φ, hn]) (by simpa [φ] using pow_le_one₀ (norm_nonneg _) (hnorm_inv x)))
    (fun y ↦ le_of_eq_of_le (tsum_eq_single 0 fun n hn ↦ by
      simp [ψ, hn]) (by simpa [ψ] using pow_le_one₀ (norm_nonneg _) (hnorm_inv y)))
    (Φ := fun x y : ℝ ↦ invAddITwoProd (ofRealClosedUHP x, ofRealClosedUHP y))
    fun x y ↦ by
      have h0 : (fun n : ℕ ↦ φ n x * ψ n y) = fun n ↦
          if n = 0 then invAddITwoProd (ofRealClosedUHP x, ofRealClosedUHP y) else 0 := by
        ext n; by_cases hn : n = 0 <;> simp [φ, ψ, hn]
      exact h0 ▸ hasSum_ite_eq 0 _
  refine ⟨⟨hrad, hbor.1⟩, hvan, hbor.2.trans (by norm_num), ?_⟩
  simp [invAddITwoProd_apply]

end UpperHalfPlaneSpaces

end Papers.arxiv_2506_15173
