module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melanie Birke, Tim Greger, "Bias Reduction
   for nonparametric Estimators applied to functional Data Analysis", arXiv:2511.16389 (v1),
   https://arxiv.org/abs/2511.16389. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_16389.EntropyConcentration
public import Papers.arxiv_2511_16389.FunctionalKernelDefs
public import Papers.arxiv_2511_16389.GeneralBiasReduction

/-!
# Bias-Reduced Functional Estimators and Uniform Empirical Net Concentration

This module defines the bias-reduced functional Nadaraya--Watson estimators and uniform regularity
conditions ($B_0$, $B_1$) of Melanie Birke and Tim Greger, *Bias Reduction for nonparametric
Estimators applied to functional Data Analysis* (`arXiv:2511.16389v1`), and establishes the master
uniform empirical concentration bounds over $S_{\mathcal{E}} \times G_n$ and $S_{\mathcal{E}}$ in
Lean with standard axioms:

1. **Bias-reduced functional estimators**: `biasReducedFunctionalEst` ($\widehat{m}_{\Phi,B}$),
   `biasReducedRegEst` ($\widehat{r}_B$), `biasReducedCdfEst`
   ($\widehat{F}_{Y,B}^{\mathcal{X}}$), and `biasReducedDensEst`
   ($\widehat{f}_{Y,B}^{\mathcal{X}}$).
2. **Uniform regularity predicates**: `UniformSmallBallRegularity` ($B_1$, combining
   `UniformSmallBallControl`, annulus Lipschitz control, and scale comparability $\ell(c h)
   \asymp \ell(h)$) and `UniformFunctionalBiasExpansion` ($B_0$, uniform radial conditional
   differences and first-order kernel moment ratio approximation).
3. **Uniform empirical concentration**: `isBigOAlmostCompletely_sSup_prod_empirical_sub` and
   `isBigOAlmostCompletely_sSup_empirical_sub`, discretizing $S_{\mathcal{E}}$ by internal
   $(\log n / n)$-nets with three-way kernel Lipschitz/annulus control and conditional Bernstein
   concentration.

## Main declarations

* `Papers.«arxiv-2511.16389».biasReducedFunctionalEst`,
  `Papers.«arxiv-2511.16389».biasReducedRegEst`,
  `Papers.«arxiv-2511.16389».biasReducedCdfEst`,
  `Papers.«arxiv-2511.16389».biasReducedDensEst`: bias-reduced functional estimators.
* `Papers.«arxiv-2511.16389».UniformSmallBallRegularity`,
  `Papers.«arxiv-2511.16389».UniformFunctionalBiasExpansion`: uniform small-ball regularity
  ($B_1$) and uniform radial bias expansion ($B_0$).
* `Papers.«arxiv-2511.16389».isBigOAlmostCompletely_sSup_prod_empirical_sub`: joint uniform
  empirical concentration over $S_{\mathcal{E}} \times G_n$.
* `Papers.«arxiv-2511.16389».isBigOAlmostCompletely_sSup_empirical_sub`: uniform empirical
  concentration over $S_{\mathcal{E}}$ at fixed $y$.

## Source correspondence

* `biasreduct_check.2_eingereicht.tex`, Section 3.4 (lines 488--607)
  and Section 5.4 (`\label{ProofGKR}`, lines 872--900).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Asymptotics ENNReal NNReal Nat Topology

namespace Papers.arxiv_2511_16389

/-! ### 1. Bias-Reduced Functional Estimators and Uniform Regularity Predicates -/

section Definitions

/-- Bias-reduced functional kernel estimator
$\widehat{m}_{\Phi, B}(\chi) = \sum_{i=1}^B g_i \widehat{m}_{\Phi, C_i h_0}(\chi)$. -/
noncomputable def biasReducedFunctionalEst {B : ℕ} {E Ω : Type*} [PseudoMetricSpace E]
    (K : ℝ → ℝ) (C g : Fin B → ℝ) (h₀ : ℝ) (Φ : ℝ → ℝ) (n : ℕ)
    (X : ℕ → Ω → E) (Y : ℕ → Ω → ℝ) (χ : E) (ω : Ω) : ℝ :=
  ∑ i : Fin B, g i * functionalKernelEst K (C i * h₀) Φ n X Y χ ω

/-- Unfolding lemma for `biasReducedFunctionalEst`. -/
lemma biasReducedFunctionalEst_def {B : ℕ} {E Ω : Type*} [PseudoMetricSpace E]
    (K : ℝ → ℝ) (C g : Fin B → ℝ) (h₀ : ℝ) (Φ : ℝ → ℝ) (n : ℕ)
    (X : ℕ → Ω → E) (Y : ℕ → Ω → ℝ) (χ : E) :
    biasReducedFunctionalEst K C g h₀ Φ n X Y χ = fun ω ↦
      ∑ i : Fin B, g i * functionalKernelEst K (C i * h₀) Φ n X Y χ ω := by rfl

/-- Pointwise evaluation of `biasReducedFunctionalEst`. -/
@[simp, grind =]
lemma biasReducedFunctionalEst_apply {B : ℕ} {E Ω : Type*} [PseudoMetricSpace E]
    (K : ℝ → ℝ) (C g : Fin B → ℝ) (h₀ : ℝ) (Φ : ℝ → ℝ) (n : ℕ)
    (X : ℕ → Ω → E) (Y : ℕ → Ω → ℝ) (χ : E) (ω : Ω) :
    biasReducedFunctionalEst K C g h₀ Φ n X Y χ ω =
      ∑ i : Fin B, g i * functionalKernelEst K (C i * h₀) Φ n X Y χ ω := by rfl

/-- Bias-reduced functional regression estimator $\widehat{r}_B(\chi)$ ($\Phi = \mathrm{id}$). -/
noncomputable def biasReducedRegEst {B : ℕ} {E Ω : Type*} [PseudoMetricSpace E]
    (K : ℝ → ℝ) (C g : Fin B → ℝ) (h₀ : ℝ) (n : ℕ)
    (X : ℕ → Ω → E) (Y : ℕ → Ω → ℝ) (χ : E) (ω : Ω) : ℝ :=
  biasReducedFunctionalEst K C g h₀ id n X Y χ ω

/-- Unfolding lemma for `biasReducedRegEst`. -/
lemma biasReducedRegEst_def {B : ℕ} {E Ω : Type*} [PseudoMetricSpace E]
    (K : ℝ → ℝ) (C g : Fin B → ℝ) (h₀ : ℝ) (n : ℕ)
    (X : ℕ → Ω → E) (Y : ℕ → Ω → ℝ) (χ : E) :
    biasReducedRegEst K C g h₀ n X Y χ = biasReducedFunctionalEst K C g h₀ id n X Y χ := by rfl

/-- Pointwise evaluation of `biasReducedRegEst`. -/
@[simp, grind =]
lemma biasReducedRegEst_apply {B : ℕ} {E Ω : Type*} [PseudoMetricSpace E]
    (K : ℝ → ℝ) (C g : Fin B → ℝ) (h₀ : ℝ) (n : ℕ)
    (X : ℕ → Ω → E) (Y : ℕ → Ω → ℝ) (χ : E) (ω : Ω) :
    biasReducedRegEst K C g h₀ n X Y χ ω =
      biasReducedFunctionalEst K C g h₀ id n X Y χ ω := by rfl

/-- Bias-reduced conditional CDF estimator $\widehat{F}_{Y, B}^{\mathcal{X}}(\chi, y)$
($\Phi = \mathbf{1}_{(-\infty, y]}$). -/
noncomputable def biasReducedCdfEst {B : ℕ} {E Ω : Type*} [PseudoMetricSpace E]
    (K : ℝ → ℝ) (C g : Fin B → ℝ) (h₀ : ℝ) (n : ℕ)
    (X : ℕ → Ω → E) (Y : ℕ → Ω → ℝ) (χ : E) (y : ℝ) (ω : Ω) : ℝ :=
  biasReducedFunctionalEst K C g h₀ ((Set.Iic y).indicator 1) n X Y χ ω

/-- Unfolding lemma for `biasReducedCdfEst`. -/
lemma biasReducedCdfEst_def {B : ℕ} {E Ω : Type*} [PseudoMetricSpace E]
    (K : ℝ → ℝ) (C g : Fin B → ℝ) (h₀ : ℝ) (n : ℕ)
    (X : ℕ → Ω → E) (Y : ℕ → Ω → ℝ) (χ : E) (y : ℝ) :
    biasReducedCdfEst K C g h₀ n X Y χ y =
      biasReducedFunctionalEst K C g h₀ ((Set.Iic y).indicator 1) n X Y χ := by rfl

/-- Pointwise evaluation of `biasReducedCdfEst`. -/
@[simp, grind =]
lemma biasReducedCdfEst_apply {B : ℕ} {E Ω : Type*} [PseudoMetricSpace E]
    (K : ℝ → ℝ) (C g : Fin B → ℝ) (h₀ : ℝ) (n : ℕ)
    (X : ℕ → Ω → E) (Y : ℕ → Ω → ℝ) (χ : E) (y : ℝ) (ω : Ω) :
    biasReducedCdfEst K C g h₀ n X Y χ y ω =
      biasReducedFunctionalEst K C g h₀ ((Set.Iic y).indicator 1) n X Y χ ω := by rfl

/-- Bias-reduced double-kernel conditional density estimator
$\widehat{f}_{Y, B}^{\mathcal{X}}(\chi, y)$ ($\Phi(u) = b^{-1} K_0((y - u) / b)$). -/
noncomputable def biasReducedDensEst {B : ℕ} {E Ω : Type*} [PseudoMetricSpace E]
    (K K₀ : ℝ → ℝ) (C g : Fin B → ℝ) (h₀ b : ℝ) (n : ℕ)
    (X : ℕ → Ω → E) (Y : ℕ → Ω → ℝ) (χ : E) (y : ℝ) (ω : Ω) : ℝ :=
  biasReducedFunctionalEst K C g h₀ (fun u ↦ b⁻¹ * K₀ ((y - u) / b)) n X Y χ ω

/-- Unfolding lemma for `biasReducedDensEst`. -/
lemma biasReducedDensEst_def {B : ℕ} {E Ω : Type*} [PseudoMetricSpace E]
    (K K₀ : ℝ → ℝ) (C g : Fin B → ℝ) (h₀ b : ℝ) (n : ℕ)
    (X : ℕ → Ω → E) (Y : ℕ → Ω → ℝ) (χ : E) (y : ℝ) :
    biasReducedDensEst K K₀ C g h₀ b n X Y χ y =
      biasReducedFunctionalEst K C g h₀ (fun u ↦ b⁻¹ * K₀ ((y - u) / b)) n X Y χ := by rfl

/-- Pointwise evaluation of `biasReducedDensEst`. -/
@[simp, grind =]
lemma biasReducedDensEst_apply {B : ℕ} {E Ω : Type*} [PseudoMetricSpace E]
    (K K₀ : ℝ → ℝ) (C g : Fin B → ℝ) (h₀ b : ℝ) (n : ℕ)
    (X : ℕ → Ω → E) (Y : ℕ → Ω → ℝ) (χ : E) (y : ℝ) (ω : Ω) :
    biasReducedDensEst K K₀ C g h₀ b n X Y χ y ω =
      biasReducedFunctionalEst K C g h₀ (fun u ↦ b⁻¹ * K₀ ((y - u) / b)) n X Y χ ω := by rfl

/-- Uniform small-ball regularity ($B_1$) over $S_{\mathcal{E}}$: `UniformSmallBallControl`,
annulus Lipschitz control $L_\chi(h + \delta) - L_\chi(h - \delta) \le C_{\mathrm{ann}}
(\delta / h) \ell(h)$ for small $h$ and $0 \le \delta \le h / 2$, and uniform comparability
$\ell(c h) \asymp \ell(h)$ for fixed $c > 0$. -/
def UniformSmallBallRegularity {E Ω : Type*} [NormedAddCommGroup E] [MeasurableSpace Ω]
    (P : Measure Ω) (X₀ : Ω → E) (S_E : Set E) (ℓ ν₀ : ℝ → ℝ) (κ₁ κ₂ : ℝ) : Prop :=
  UniformSmallBallControl P X₀ S_E ℓ ν₀ κ₁ κ₂ ∧
    (∃ η_a > 0, ∃ C_ann ≥ 0, ∀ χ ∈ S_E, ∀ h ∈ Set.Ioo (0 : ℝ) η_a,
      ∀ δ ∈ Set.Icc (0 : ℝ) (h / 2),
        smallBallProb P X₀ χ (h + δ) - smallBallProb P X₀ χ (h - δ) ≤
          C_ann * (δ / h) * ℓ h) ∧
    (∀ c > 0, ∃ c_lo > 0, ∃ c_hi > 0, ∃ η_c > 0, ∀ h ∈ Set.Ioo (0 : ℝ) η_c,
      c_lo * ℓ h ≤ ℓ (c * h) ∧ ℓ (c * h) ≤ c_hi * ℓ h)

/-- Unfolding lemma for `UniformSmallBallRegularity`. -/
lemma uniformSmallBallRegularity_def {E Ω : Type*} [NormedAddCommGroup E] [MeasurableSpace Ω]
    (P : Measure Ω) (X₀ : Ω → E) (S_E : Set E) (ℓ ν₀ : ℝ → ℝ) (κ₁ κ₂ : ℝ) :
    UniformSmallBallRegularity P X₀ S_E ℓ ν₀ κ₁ κ₂ =
      (UniformSmallBallControl P X₀ S_E ℓ ν₀ κ₁ κ₂ ∧
        (∃ η_a > 0, ∃ C_ann ≥ 0, ∀ χ ∈ S_E, ∀ h ∈ Set.Ioo (0 : ℝ) η_a,
          ∀ δ ∈ Set.Icc (0 : ℝ) (h / 2),
            smallBallProb P X₀ χ (h + δ) - smallBallProb P X₀ χ (h - δ) ≤
              C_ann * (δ / h) * ℓ h) ∧
        (∀ c > 0, ∃ c_lo > 0, ∃ c_hi > 0, ∃ η_c > 0, ∀ h ∈ Set.Ioo (0 : ℝ) η_c,
          c_lo * ℓ h ≤ ℓ (c * h) ∧ ℓ (c * h) ≤ c_hi * ℓ h)) := by rfl

/-- Characterization of `UniformSmallBallRegularity`. -/
@[simp, grind =]
lemma uniformSmallBallRegularity_iff {E Ω : Type*} [NormedAddCommGroup E] [MeasurableSpace Ω]
    {P : Measure Ω} {X₀ : Ω → E} {S_E : Set E} {ℓ ν₀ : ℝ → ℝ} {κ₁ κ₂ : ℝ} :
    UniformSmallBallRegularity P X₀ S_E ℓ ν₀ κ₁ κ₂ ↔
      UniformSmallBallControl P X₀ S_E ℓ ν₀ κ₁ κ₂ ∧
        (∃ η_a > 0, ∃ C_ann ≥ 0, ∀ χ ∈ S_E, ∀ h ∈ Set.Ioo (0 : ℝ) η_a,
          ∀ δ ∈ Set.Icc (0 : ℝ) (h / 2),
            smallBallProb P X₀ χ (h + δ) - smallBallProb P X₀ χ (h - δ) ≤
              C_ann * (δ / h) * ℓ h) ∧
        (∀ c > 0, ∃ c_lo > 0, ∃ c_hi > 0, ∃ η_c > 0, ∀ h ∈ Set.Ioo (0 : ℝ) η_c,
          c_lo * ℓ h ≤ ℓ (c * h) ∧ ℓ (c * h) ≤ c_hi * ℓ h) := Iff.rfl

/-- Uniform functional radial Taylor expansion ($B_0$) for $m_\Phi$ on $S_{\mathcal{E}}$:
boundedness of $m_\Phi$, radial conditional differences $\varphi_\chi$ with uniformly bounded
first and second Taylor coefficients, and uniform $O(h)$ convergence of the first-order
kernel moment ratio to $M_{0,\chi} / M_{1,\chi}$. -/
def UniformFunctionalBiasExpansion {E Ω : Type*} [NormedAddCommGroup E] [MeasurableSpace Ω]
    (P : Measure Ω) (X₀ : Ω → E) (K : ℝ → ℝ) (S_E : Set E) (mΦ : E → ℝ) : Prop :=
  (∃ M_m ≥ 0, ∀ x, |mΦ x| ≤ M_m) ∧
    ∃ (phi : E → ℝ → ℝ) (phi'₀ : E → ℝ) (τ₀ : E → ℝ → ℝ)
      (δ₀ M_φ1 M_φ2 C_τ η_τ : ℝ),
      0 < δ₀ ∧ 0 ≤ M_φ1 ∧ 0 ≤ M_φ2 ∧ 0 ≤ C_τ ∧ 0 < η_τ ∧
      ∀ χ ∈ S_E,
        IsCondRadialDiff P X₀ mΦ χ (phi χ) ∧
        |phi'₀ χ| ≤ M_φ1 ∧
        (∀ s ∈ Set.Icc (0 : ℝ) δ₀, |phi χ s - phi'₀ χ * s| ≤ M_φ2 * s ^ 2) ∧
        (∀ h ∈ Set.Ioo (0 : ℝ) η_τ,
          |(∫ ω, (‖X₀ ω - χ‖ / h) * K (‖X₀ ω - χ‖ / h) ∂P) /
              (∫ ω, K (‖X₀ ω - χ‖ / h) ∂P) -
            kernelMomentZero K (τ₀ χ) / kernelMomentOne K (τ₀ χ)| ≤ C_τ * h)

/-- Unfolding lemma for `UniformFunctionalBiasExpansion`. -/
lemma uniformFunctionalBiasExpansion_def {E Ω : Type*} [NormedAddCommGroup E]
    [MeasurableSpace Ω] (P : Measure Ω) (X₀ : Ω → E) (K : ℝ → ℝ) (S_E : Set E)
    (mΦ : E → ℝ) :
    UniformFunctionalBiasExpansion P X₀ K S_E mΦ =
      ((∃ M_m ≥ 0, ∀ x, |mΦ x| ≤ M_m) ∧
        ∃ (phi : E → ℝ → ℝ) (phi'₀ : E → ℝ) (τ₀ : E → ℝ → ℝ)
          (δ₀ M_φ1 M_φ2 C_τ η_τ : ℝ),
          0 < δ₀ ∧ 0 ≤ M_φ1 ∧ 0 ≤ M_φ2 ∧ 0 ≤ C_τ ∧ 0 < η_τ ∧
          ∀ χ ∈ S_E,
            IsCondRadialDiff P X₀ mΦ χ (phi χ) ∧
            |phi'₀ χ| ≤ M_φ1 ∧
            (∀ s ∈ Set.Icc (0 : ℝ) δ₀, |phi χ s - phi'₀ χ * s| ≤ M_φ2 * s ^ 2) ∧
            (∀ h ∈ Set.Ioo (0 : ℝ) η_τ,
              |(∫ ω, (‖X₀ ω - χ‖ / h) * K (‖X₀ ω - χ‖ / h) ∂P) /
                  (∫ ω, K (‖X₀ ω - χ‖ / h) ∂P) -
                kernelMomentZero K (τ₀ χ) / kernelMomentOne K (τ₀ χ)| ≤ C_τ * h)) := by rfl

/-- Characterization of `UniformFunctionalBiasExpansion`. -/
@[simp, grind =]
lemma uniformFunctionalBiasExpansion_iff {E Ω : Type*} [NormedAddCommGroup E]
    [MeasurableSpace Ω] {P : Measure Ω} {X₀ : Ω → E} {K : ℝ → ℝ} {S_E : Set E}
    {mΦ : E → ℝ} :
    UniformFunctionalBiasExpansion P X₀ K S_E mΦ ↔
      (∃ M_m ≥ 0, ∀ x, |mΦ x| ≤ M_m) ∧
        ∃ (phi : E → ℝ → ℝ) (phi'₀ : E → ℝ) (τ₀ : E → ℝ → ℝ)
          (δ₀ M_φ1 M_φ2 C_τ η_τ : ℝ),
          0 < δ₀ ∧ 0 ≤ M_φ1 ∧ 0 ≤ M_φ2 ∧ 0 ≤ C_τ ∧ 0 < η_τ ∧
          ∀ χ ∈ S_E,
            IsCondRadialDiff P X₀ mΦ χ (phi χ) ∧
            |phi'₀ χ| ≤ M_φ1 ∧
            (∀ s ∈ Set.Icc (0 : ℝ) δ₀, |phi χ s - phi'₀ χ * s| ≤ M_φ2 * s ^ 2) ∧
            (∀ h ∈ Set.Ioo (0 : ℝ) η_τ,
              |(∫ ω, (‖X₀ ω - χ‖ / h) * K (‖X₀ ω - χ‖ / h) ∂P) /
                  (∫ ω, K (‖X₀ ω - χ‖ / h) ∂P) -
                kernelMomentZero K (τ₀ χ) / kernelMomentOne K (τ₀ χ)| ≤ C_τ * h) := Iff.rfl

end Definitions

/-! ### 2. Uniform Empirical Net Concentration over $S_{\mathcal{E}} \times G_n$ -/

section EmpiricalConcentration

private lemma summable_of_nonneg_of_eventually_le' {f g : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (hle : ∀ᶠ n in atTop, f n ≤ g n) (hg : Summable g) : Summable f := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hle
  exact (summable_nat_add_iff N).mp (Summable.of_nonneg_of_le (fun k ↦ hf (k + N))
    (fun k ↦ hN (k + N) (Nat.le_add_left N k)) ((summable_nat_add_iff N).mpr hg))

private lemma le_fold_max_zero {ι : Type*} (s : Finset ι) (f : ι → ℝ) {r : ι} (hr : r ∈ s) :
    f r ≤ s.fold max 0 f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hr
  | @insert a s ha ih =>
    rw [Finset.fold_insert ha]
    rcases Finset.mem_insert.mp hr with rfl | hrs
    · exact le_max_left _ _
    · exact (ih hrs).trans (le_max_right _ _)

private lemma fold_max_zero_nonneg' {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    0 ≤ s.fold max 0 f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.fold_insert ha]; exact le_max_of_le_right ih

private lemma fold_max_zero_le_mul {ι : Type*} (s : Finset ι) (f g : ι → ℝ) {c : ℝ}
    (hc : 0 ≤ c) (hfg : ∀ r ∈ s, f r ≤ c * g r) :
    s.fold max 0 f ≤ c * s.fold max 0 g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.fold_insert ha, Finset.fold_insert ha, mul_max_of_nonneg _ _ hc]
    exact max_le_max (hfg a (Finset.mem_insert_self a s))
      (ih fun r hr ↦ hfg r (Finset.mem_insert_of_mem hr))

private lemma fold_max_zero_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) {b : ℝ}
    (hb : 0 ≤ b) (hfs : ∀ r ∈ s, f r ≤ b) : s.fold max 0 f ≤ b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hb
  | @insert a s ha ih =>
    rw [Finset.fold_insert ha]
    exact max_le (hfs a (Finset.mem_insert_self a s))
      (ih fun r hr ↦ hfs r (Finset.mem_insert_of_mem hr))

private lemma integrable_abs_of_integrable_abs_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : AEMeasurable Z P)
    (hsq : Integrable (fun ω ↦ |Z ω| ^ 2) P) : Integrable (fun ω ↦ |Z ω|) P :=
  ((integrable_const (1 : ℝ)).add hsq).mono'
    (continuous_abs.measurable.comp_aemeasurable hZ).aestronglyMeasurable
    (.of_forall fun ω ↦ by
      simp only [Real.norm_eq_abs, abs_abs, Pi.add_apply]; nlinarith [sq_nonneg (|Z ω| - 1)])

private lemma abs_kernel_sub_le_of_dist_le {E : Type*} [NormedAddCommGroup E]
    {K : ℝ → ℝ} (hK : IsOneSidedKernel K) {L_K : ℝ≥0}
    (hLip : LipschitzOnWith L_K K (Set.Icc 0 1))
    {x χ c : E} {h ε : ℝ} (hh : 0 < h) (hε : 0 ≤ ε) (hdist : ‖χ - c‖ ≤ ε) :
    |K (‖x - χ‖ / h) - K (‖x - c‖ / h)| ≤
      (L_K : ℝ) * (ε / h) * (Set.Iic (h + ε)).indicator 1 ‖x - c‖ +
        K 0 * (Set.Ioc (h - ε) (h + ε)).indicator 1 ‖x - c‖ := by
  have hdiff_norm : |‖x - χ‖ - ‖x - c‖| ≤ ε := by
    have htri := abs_norm_sub_norm_le (x - χ) (x - c)
    rw [show (x - χ) - (x - c) = -(χ - c) by abel, norm_neg] at htri
    exact htri.trans hdist
  have hterm2_nn : 0 ≤ K 0 * (Set.Ioc (h - ε) (h + ε)).indicator 1 ‖x - c‖ :=
    mul_nonneg hK.pos_zero.le (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
  by_cases h1 : ‖x - c‖ ≤ h - ε
  · have hmem1 : ‖x - c‖ ∈ Set.Iic (h + ε) := by change ‖x - c‖ ≤ h + ε; linarith
    have hc_le : ‖x - c‖ ≤ h := by linarith
    have hχ_le : ‖x - χ‖ ≤ h := by linarith [(abs_le.mp hdiff_norm).2]
    have ht1 : ‖x - χ‖ / h ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (norm_nonneg _) hh.le, (div_le_one hh).mpr hχ_le⟩
    have ht2 : ‖x - c‖ / h ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (norm_nonneg _) hh.le, (div_le_one hh).mpr hc_le⟩
    have hlip := hLip.dist_le_mul _ ht1 _ ht2
    rw [Real.dist_eq, Real.dist_eq, ← sub_div, abs_div, abs_of_pos hh] at hlip
    rw [Set.indicator_of_mem hmem1, Pi.one_apply, mul_one]
    have hstep : (L_K : ℝ) * (|‖x - χ‖ - ‖x - c‖| / h) ≤ (L_K : ℝ) * (ε / h) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hdiff_norm hh.le) L_K.2
    linarith
  · push Not at h1
    by_cases h2 : ‖x - c‖ ≤ h + ε
    · have hmem1 : ‖x - c‖ ∈ Set.Iic (h + ε) := h2
      have hmem2 : ‖x - c‖ ∈ Set.Ioc (h - ε) (h + ε) := ⟨h1, h2⟩
      rw [Set.indicator_of_mem hmem1, Set.indicator_of_mem hmem2, Pi.one_apply, mul_one, mul_one]
      have hdiff_K : |K (‖x - χ‖ / h) - K (‖x - c‖ / h)| ≤ K 0 := by
        rw [abs_le]
        exact ⟨by linarith [hK.nonneg (‖x - χ‖ / h), hK.le_zero (‖x - c‖ / h)],
          by linarith [hK.le_zero (‖x - χ‖ / h), hK.nonneg (‖x - c‖ / h)]⟩
      linarith [show 0 ≤ (L_K : ℝ) * (ε / h) by positivity]
    · push Not at h2
      have hc_gt : ‖x - c‖ / h ∉ Set.Icc (0 : ℝ) 1 := fun hm ↦
        by linarith [(div_le_one hh).mp hm.2]
      have hχ_gt : ‖x - χ‖ / h ∉ Set.Icc (0 : ℝ) 1 := fun hm ↦ by
        linarith [(div_le_one hh).mp hm.2, (abs_le.mp hdiff_norm).1]
      rw [hK.1 _ hc_gt, hK.1 _ hχ_gt, sub_self, abs_zero]
      exact add_nonneg
        (mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))
        hterm2_nn

private lemma integral_mul_comp_le_of_condExp_le {E Ω : Type*} [MeasurableSpace E]
    {mΩ : MeasurableSpace Ω} {P : Measure[mΩ] Ω} [IsFiniteMeasure P] {X₀ : Ω → E}
    (hX₀ : Measurable X₀) {Z : Ω → ℝ} (hZ_int : Integrable Z P) {W : E → ℝ}
    (hW_meas : Measurable W) (hW_nn : ∀ x, 0 ≤ W x) (hW_bdd : ∃ M, ∀ x, W x ≤ M)
    {C : ℝ} (hce : P[Z | MeasurableSpace.comap X₀ inferInstance] ≤ᵐ[P] fun _ ↦ C) :
    Integrable (fun ω ↦ Z ω * W (X₀ ω)) P ∧
      ∫ ω, Z ω * W (X₀ ω) ∂P ≤ C * ∫ ω, W (X₀ ω) ∂P := by
  obtain ⟨M, hM⟩ := hW_bdd
  have hm : MeasurableSpace.comap X₀ inferInstance ≤ mΩ := hX₀.comap_le
  have hWX_meas : Measurable (fun ω ↦ W (X₀ ω)) := hW_meas.comp hX₀
  have hZW_int : Integrable (fun ω ↦ Z ω * W (X₀ ω)) P :=
    (hZ_int.norm.const_mul |M|).mono'
      (hZ_int.aestronglyMeasurable.mul hWX_meas.aestronglyMeasurable)
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hW_nn _), mul_comm]
        exact mul_le_mul_of_nonneg_right ((hM _).trans (le_abs_self M)) (abs_nonneg _))
  have hW_int : Integrable (fun ω ↦ W (X₀ ω)) P :=
    Integrable.of_bound hWX_meas.aestronglyMeasurable |M|
      (.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (hW_nn _)]; exact (hM _).trans (le_abs_self M))
  have hw_sm : StronglyMeasurable[MeasurableSpace.comap X₀ inferInstance] (fun ω ↦ W (X₀ ω)) :=
    hW_meas.stronglyMeasurable.comp_measurable (measurable_iff_comap_le.mpr le_rfl)
  refine ⟨hZW_int, ?_⟩
  rw [← integral_condExp hm (f := fun ω ↦ Z ω * W (X₀ ω)), ← integral_const_mul]
  refine integral_mono_ae integrable_condExp (hW_int.const_mul C) ?_
  filter_upwards [condExp_mul_of_aestronglyMeasurable_right
    hw_sm.aestronglyMeasurable hZW_int hZ_int, hce] with ω h1 h2
  change P[Z * fun ω' ↦ W (X₀ ω') | MeasurableSpace.comap X₀ inferInstance] ω ≤ C * W (X₀ ω)
  rw [h1]
  exact mul_le_mul_of_nonneg_right h2 (hW_nn _)

private lemma integral_indicator_norm_Iic {E Ω : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSpace Ω] {P : Measure Ω}
    {X₀ : Ω → E} (hX₀ : Measurable X₀) (c : E) (r : ℝ) :
    ∫ ω, (Set.Iic r).indicator (1 : ℝ → ℝ) ‖X₀ ω - c‖ ∂P = smallBallProb P X₀ c r := by
  have hm : MeasurableSet {ω | ‖X₀ ω - c‖ ≤ r} :=
    measurableSet_Iic.preimage ((continuous_sub_right c).norm.measurable.comp hX₀)
  have he : (fun ω ↦ (Set.Iic r).indicator (1 : ℝ → ℝ) ‖X₀ ω - c‖) =
      {ω | ‖X₀ ω - c‖ ≤ r}.indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω; simp only [Set.indicator_apply, Set.mem_Iic, Set.mem_ofPred_eq, Pi.one_apply]
  rw [he, integral_indicator hm, setIntegral_const, smul_eq_mul, mul_one, smallBallProb_apply]

private lemma integral_indicator_norm_Ioc {E Ω : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₀ : Ω → E} (hX₀ : Measurable X₀) (c : E) {a b : ℝ} (hab : a ≤ b) :
    ∫ ω, (Set.Ioc a b).indicator (1 : ℝ → ℝ) ‖X₀ ω - c‖ ∂P =
      smallBallProb P X₀ c b - smallBallProb P X₀ c a := by
  have hm0 : MeasurableSet {ω | ‖X₀ ω - c‖ ≤ a} :=
    measurableSet_Iic.preimage ((continuous_sub_right c).norm.measurable.comp hX₀)
  have hm2 : MeasurableSet {ω | a < ‖X₀ ω - c‖ ∧ ‖X₀ ω - c‖ ≤ b} :=
    measurableSet_Ioc.preimage ((continuous_sub_right c).norm.measurable.comp hX₀)
  have hsub : {ω | ‖X₀ ω - c‖ ≤ a} ⊆ {ω | ‖X₀ ω - c‖ ≤ b} := fun _ hω ↦ hω.trans hab
  have hdiff : {ω | ‖X₀ ω - c‖ ≤ b} \ {ω | ‖X₀ ω - c‖ ≤ a} =
      {ω | a < ‖X₀ ω - c‖ ∧ ‖X₀ ω - c‖ ≤ b} := by
    ext ω; simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_le]; exact and_comm
  have he : (fun ω ↦ (Set.Ioc a b).indicator (1 : ℝ → ℝ) ‖X₀ ω - c‖) =
      {ω | a < ‖X₀ ω - c‖ ∧ ‖X₀ ω - c‖ ≤ b}.indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω; simp only [Set.indicator_apply, Set.mem_Ioc, Set.mem_ofPred_eq, Pi.one_apply]
  rw [he, integral_indicator hm2, setIntegral_const, smul_eq_mul, mul_one, ← hdiff,
    measureReal_sdiff hsub hm0, smallBallProb_apply, smallBallProb_apply]

/-- Expectation bound for `|Φ(Y₀)| * |K(‖X₀ - χ‖/h) - K(‖X₀ - c‖/h)|` via small-ball annulus
control. -/
private lemma integral_abs_mul_kernel_sub_le {E Ω : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₀ : Ω → E} {Y₀ : Ω → ℝ}
    (hX₀ : Measurable X₀) (hY₀ : Measurable Y₀)
    {K : ℝ → ℝ} (hK : IsOneSidedKernel K) {L_K : ℝ≥0}
    (hLip : LipschitzOnWith L_K K (Set.Icc 0 1))
    {S_E : Set E} {ℓ ν₀ : ℝ → ℝ} {κ₁ κ₂ : ℝ}
    (hB1_ctrl : UniformSmallBallControl P X₀ S_E ℓ ν₀ κ₁ κ₂)
    {c_hi2 C_ann : ℝ} (_hc_hi2 : 0 < c_hi2) (_hC_ann : 0 ≤ C_ann)
    {h ε : ℝ} (hscale2 : ℓ (2 * h) ≤ c_hi2 * ℓ h)
    (hann : ∀ c ∈ S_E, ∀ δ, 0 ≤ δ → δ ≤ h / 2 →
      smallBallProb P X₀ c (h + δ) - smallBallProb P X₀ c (h - δ) ≤ C_ann * (δ / h) * ℓ h)
    {Φ : ℝ → ℝ} (hΦ_meas : Measurable Φ) (hΦ_int : Integrable (fun ω ↦ |Φ (Y₀ ω)|) P)
    {C_Φ1 : ℝ} (hC_Φ1 : 0 ≤ C_Φ1)
    (hB2_1 : P[fun ω ↦ |Φ (Y₀ ω)| | MeasurableSpace.comap X₀ inferInstance] ≤ᵐ[P] fun _ ↦ C_Φ1)
    {χ c : E} (hc : c ∈ S_E) (hh : 0 < h) (hε0 : 0 ≤ ε) (hεh : ε ≤ h / 2)
    (hdist : ‖χ - c‖ ≤ ε) :
    ∫ ω, |Φ (Y₀ ω)| * |K (‖X₀ ω - χ‖ / h) - K (‖X₀ ω - c‖ / h)| ∂P ≤
      C_Φ1 * ((L_K : ℝ) * κ₂ * c_hi2 + K 0 * C_ann) * (ε / h) * ℓ h := by
  have hκ₁ : 0 < κ₁ := (uniformSmallBallControl_iff.mp hB1_ctrl).1
  have hκ₂ : 0 < κ₂ := hκ₁.trans_le (uniformSmallBallControl_iff.mp hB1_ctrl).2.1
  have hℓ_nn : 0 ≤ ℓ h := (uniformSmallBallControl_iff.mp hB1_ctrl).2.2.2.1 h hh.le
  let W_maj : E → ℝ := fun x ↦
    (L_K : ℝ) * (ε / h) * (Set.Iic (h + ε)).indicator 1 ‖x - c‖ +
      K 0 * (Set.Ioc (h - ε) (h + ε)).indicator 1 ‖x - c‖
  have hm1 : MeasurableSet {x : E | ‖x - c‖ ∈ Set.Iic (h + ε)} :=
    measurableSet_Iic.preimage (continuous_sub_right c).norm.measurable
  have hm2 : MeasurableSet {x : E | ‖x - c‖ ∈ Set.Ioc (h - ε) (h + ε)} :=
    measurableSet_Ioc.preimage (continuous_sub_right c).norm.measurable
  have hW_meas : Measurable W_maj :=
    ((measurable_const.indicator hm1).const_mul _).add
      ((measurable_const.indicator hm2).const_mul _)
  have hW_nn : ∀ x, 0 ≤ W_maj x := fun x ↦
    add_nonneg (mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))
      (mul_nonneg hK.pos_zero.le (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))
  have hW_bdd : ∃ M, ∀ x, W_maj x ≤ M := ⟨(L_K : ℝ) * (ε / h) + K 0, fun x ↦ by
    dsimp [W_maj]
    have i1 : (Set.Iic (h + ε)).indicator (1 : ℝ → ℝ) ‖x - c‖ ≤ 1 := by
      simp only [Set.indicator_apply, Set.mem_Iic, Pi.one_apply]; split_ifs <;> norm_num
    have i2 : (Set.Ioc (h - ε) (h + ε)).indicator (1 : ℝ → ℝ) ‖x - c‖ ≤ 1 := by
      simp only [Set.indicator_apply, Set.mem_Ioc, Pi.one_apply]; split_ifs <;> norm_num
    nlinarith [show (0 : ℝ) ≤ (L_K : ℝ) * (ε / h) by positivity, hK.pos_zero]⟩
  obtain ⟨hint_maj, hle_maj⟩ := integral_mul_comp_le_of_condExp_le hX₀ hΦ_int
    hW_meas hW_nn hW_bdd hB2_1
  have hK_diff_meas : Measurable (fun ω ↦ |K (‖X₀ ω - χ‖ / h) - K (‖X₀ ω - c‖ / h)|) :=
    continuous_abs.measurable.comp
      ((hK.measurable.comp (((continuous_sub_right χ).norm.measurable.comp hX₀).div_const h)).sub
        (hK.measurable.comp (((continuous_sub_right c).norm.measurable.comp hX₀).div_const h)))
  have hint_lhs : Integrable
      (fun ω ↦ |Φ (Y₀ ω)| * |K (‖X₀ ω - χ‖ / h) - K (‖X₀ ω - c‖ / h)|) P :=
    hint_maj.mono'
      ((continuous_abs.measurable.comp (hΦ_meas.comp hY₀)).mul hK_diff_meas).aestronglyMeasurable
      (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
        exact mul_le_mul_of_nonneg_left
          (abs_kernel_sub_le_of_dist_le hK hLip hh hε0 hdist) (abs_nonneg _))
  have hW_int : ∫ ω, W_maj (X₀ ω) ∂P =
      (L_K : ℝ) * (ε / h) * smallBallProb P X₀ c (h + ε) +
        K 0 * (smallBallProb P X₀ c (h + ε) - smallBallProb P X₀ c (h - ε)) := by
    dsimp only [W_maj]
    have hi1 : Integrable
        (fun ω ↦ (L_K : ℝ) * (ε / h) * (Set.Iic (h + ε)).indicator (1 : ℝ → ℝ) ‖X₀ ω - c‖) P :=
      Integrable.const_mul (Integrable.of_bound
        ((measurable_const.indicator measurableSet_Iic).comp
          ((continuous_sub_right c).norm.measurable.comp hX₀)).aestronglyMeasurable 1
        (.of_forall fun ω ↦ by
          dsimp only [Function.comp_apply]
          by_cases hω : ‖X₀ ω - c‖ ∈ Set.Iic (h + ε)
          · rw [Set.indicator_of_mem hω]; exact norm_one.le
          · rw [Set.indicator_of_notMem hω, norm_zero]; exact zero_le_one)) _
    have hi2 : Integrable
        (fun ω ↦ K 0 * (Set.Ioc (h - ε) (h + ε)).indicator (1 : ℝ → ℝ) ‖X₀ ω - c‖) P :=
      Integrable.const_mul (Integrable.of_bound
        ((measurable_const.indicator measurableSet_Ioc).comp
          ((continuous_sub_right c).norm.measurable.comp hX₀)).aestronglyMeasurable 1
        (.of_forall fun ω ↦ by
          dsimp only [Function.comp_apply]
          by_cases hω : ‖X₀ ω - c‖ ∈ Set.Ioc (h - ε) (h + ε)
          · rw [Set.indicator_of_mem hω]; exact norm_one.le
          · rw [Set.indicator_of_notMem hω, norm_zero]; exact zero_le_one)) _
    rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul,
      integral_indicator_norm_Iic hX₀ c (h + ε),
      integral_indicator_norm_Ioc hX₀ c (by linarith)]
  have hball_hi : smallBallProb P X₀ c (h + ε) ≤ κ₂ * c_hi2 * ℓ h := by
    have hb1 : smallBallProb P X₀ c (h + ε) ≤ smallBallProb P X₀ c (2 * h) :=
      smallBallProb_mono P X₀ c (by linarith)
    have hb2 := ((uniformSmallBallControl_iff.mp hB1_ctrl).2.2.2.2.2.1
      c hc (2 * h) (by linarith)).2.le
    rw [← smallBallProb_apply] at hb2
    exact hb1.trans (hb2.trans ((mul_le_mul_of_nonneg_left hscale2 hκ₂.le).trans_eq (by ring)))
  have hann_c := hann c hc ε hε0 hεh
  calc ∫ ω, |Φ (Y₀ ω)| * |K (‖X₀ ω - χ‖ / h) - K (‖X₀ ω - c‖ / h)| ∂P
      ≤ ∫ ω, |Φ (Y₀ ω)| * W_maj (X₀ ω) ∂P :=
        integral_mono hint_lhs hint_maj fun ω ↦
          mul_le_mul_of_nonneg_left
            (abs_kernel_sub_le_of_dist_le hK hLip hh hε0 hdist) (abs_nonneg _)
    _ ≤ C_Φ1 * ∫ ω, W_maj (X₀ ω) ∂P := hle_maj
    _ = C_Φ1 * ((L_K : ℝ) * (ε / h) * smallBallProb P X₀ c (h + ε) +
          K 0 * (smallBallProb P X₀ c (h + ε) - smallBallProb P X₀ c (h - ε))) := by rw [hW_int]
    _ ≤ C_Φ1 * ((L_K : ℝ) * (ε / h) * (κ₂ * c_hi2 * ℓ h) +
          K 0 * (C_ann * (ε / h) * ℓ h)) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left hball_hi (by positivity))
            (mul_le_mul_of_nonneg_left hann_c hK.pos_zero.le)) hC_Φ1
    _ = C_Φ1 * ((L_K : ℝ) * κ₂ * c_hi2 + K 0 * C_ann) * (ε / h) * ℓ h := by ring

/-- Finite-net Bernstein concentration helper for localized kernel-weighted products
`g n r (x, y) = Φ n r y * W n r x` supported inside `{‖x - center n r‖ ≤ 2 * h n}`. -/
private lemma isBigOAlmostCompletely_finset_net_kernel_prod
    {E Ω ι_grid : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → E} {Y : ℕ → Ω → ℝ}
    (hX_meas : ∀ k, Measurable (X k)) (hY_meas : ∀ k, Measurable (Y k))
    (h_indep : iIndepFun (fun k ω ↦ (X k ω, Y k ω)) P)
    (h_id : ∀ k, IdentDistrib (fun ω ↦ (X k ω, Y k ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    {S_E : Set E} (hSE_ne : S_E.Nonempty)
    {ℓ ν₀ : ℝ → ℝ} {κ₁ κ₂ : ℝ} (hB1 : UniformSmallBallRegularity P (X 0) S_E ℓ ν₀ κ₁ κ₂)
    {h₀ h d_n Ψ_n : ℕ → ℝ} (hh₀_pos : ∀ n, 0 < h₀ n) (hh_pos : ∀ n, 0 < h n)
    (hh_tendsto : Tendsto h atTop (𝓝 0))
    {c_ell C_ell : ℝ} (hc_ell : 0 < c_ell)
    (h_ell_comp : ∀ᶠ n : ℕ in atTop, c_ell * ℓ (h₀ n) ≤ ℓ (h n) ∧ ℓ (h n) ≤ C_ell * ℓ (h₀ n))
    (h_rates : ∀ᶠ n : ℕ in atTop, 0 < d_n n ∧ 0 ≤ Ψ_n n)
    (h_ratio : Tendsto (fun n ↦ Ψ_n n / ((n : ℝ) * d_n n * ℓ (h₀ n))) atTop (𝓝 0))
    {I_n : ℕ → Finset ι_grid} {center : ℕ → ι_grid → E}
    (hcenter : ∀ n, ∀ r ∈ I_n n, center n r ∈ S_E)
    (hent : ∀ c : ℝ, 0 < c → ∃ lam : ℝ, 0 < lam ∧
      Summable (fun n ↦ ((I_n n).card : ℝ) * Real.exp (-c * lam ^ 2 * Ψ_n n)))
    {Φ : ℕ → ι_grid → ℝ → ℝ} (hΦ_meas : ∀ n, ∀ r ∈ I_n n, Measurable (Φ n r))
    {M_Φ v_Φ : ℝ} (hM_Φ : 0 ≤ M_Φ) (hv_Φ : 0 < v_Φ)
    (hB2_mom : ∀ᶠ n : ℕ in atTop, ∀ r ∈ I_n n, ∀ m : ℕ, 2 ≤ m →
      Integrable (fun ω ↦ |Φ n r (Y 0 ω)| ^ m) P ∧
      P[fun ω ↦ |Φ n r (Y 0 ω)| ^ m | MeasurableSpace.comap (X 0) inferInstance] ≤ᵐ[P]
        fun _ ↦ (m ! : ℝ) / 2 * (M_Φ / d_n n) ^ (m - 2) * (v_Φ / d_n n))
    {W : ℕ → ι_grid → E → ℝ} (hW_meas : ∀ n, ∀ r ∈ I_n n, Measurable (W n r))
    {M_W : ℝ} (hM_W : 0 < M_W)
    (hW_bound : ∀ n, ∀ r ∈ I_n n, ∀ x,
      0 ≤ W n r x ∧ W n r x ≤ M_W * (Set.Iic (2 * h n)).indicator 1 ‖x - center n r‖) :
    IsBigOAlmostCompletely P
      (fun n ω ↦ (I_n n).fold max 0 (fun r ↦
        |((n : ℝ) * ℓ (h n))⁻¹ *
          (∑ k ∈ Finset.range n,
            (Φ n r (Y k ω) * W n r (X k ω) -
              ∫ ω', Φ n r (Y 0 ω') * W n r (X 0 ω') ∂P))|))
      (fun n ↦ Real.sqrt (Ψ_n n / ((n : ℝ) * d_n n * ℓ (h₀ n)))) := by
  obtain ⟨hB1_ctrl, _, hB1_scale⟩ := uniformSmallBallRegularity_iff.mp hB1
  obtain ⟨_, _, c_hi2, hc_hi2, η_2, hη_2, hscale2⟩ := hB1_scale 2 zero_lt_two
  have hκ₁ : 0 < κ₁ := (uniformSmallBallControl_iff.mp hB1_ctrl).1
  have hκ₂ : 0 < κ₂ := hκ₁.trans_le (uniformSmallBallControl_iff.mp hB1_ctrl).2.1
  have hℓ₀_pos : ∀ n, 0 < ℓ (h₀ n) := fun n ↦ hB1_ctrl.ell_pos hSE_ne (hh₀_pos n)
  have hℓ_pos : ∀ n, 0 < ℓ (h n) := fun n ↦ hB1_ctrl.ell_pos hSE_ne (hh_pos n)
  let g : ℕ → ι_grid → E × ℝ → ℝ := fun n r p ↦ Φ n r p.2 * W n r p.1
  have hg_meas : ∀ n, ∀ r ∈ I_n n, Measurable (g n r) := fun n r hr ↦
    (hΦ_meas n r hr |>.comp measurable_snd).mul ((hW_meas n r hr).comp measurable_fst)
  let v_c : ℝ := v_Φ * M_W ^ 2 * κ₂ * c_hi2 * C_ell
  let M_c : ℝ := max 1 (M_Φ * M_W)
  have hC_ell_pos : 0 < C_ell := by
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h_ell_comp
    have h1 := (hN N le_rfl).1.trans (hN N le_rfl).2
    nlinarith [hℓ₀_pos N]
  have hv_c : 0 < v_c := by dsimp [v_c]; positivity
  have hM_c : 0 ≤ M_c := by dsimp [M_c]; positivity
  have hconc := isBigOAlmostCompletely_finset_sup_abs_empirical_sub P h_indep h_id
    (ℓ_n := fun n ↦ ℓ (h₀ n)) (d_n := d_n) (Ψ_n := Ψ_n)
    (by filter_upwards [h_rates] with n ⟨hd, hΨ⟩; exact ⟨hℓ₀_pos n, hd, hΨ⟩)
    h_ratio hg_meas hv_c hM_c
    (by
      filter_upwards [hB2_mom, h_ell_comp, h_rates,
        eventually_atTop.mpr (Metric.tendsto_atTop.mp hh_tendsto η_2 hη_2)] with
        n hmom_n ⟨_, hc_hi⟩ ⟨hd_pos, _⟩ hh2
      have hh_Ioo : h n ∈ Set.Ioo (0 : ℝ) η_2 := by
        rw [Real.dist_eq, sub_zero, abs_of_pos (hh_pos n)] at hh2
        exact ⟨hh_pos n, hh2⟩
      intro r hr m hm
      obtain ⟨hint_Φ, hce_Φ⟩ := hmom_n r hr m hm
      let W_dom : E → ℝ := fun x ↦ M_W ^ m * (Set.Iic (2 * h n)).indicator 1 ‖x - center n r‖
      have hW_dom_meas : Measurable W_dom :=
        measurable_const.mul ((measurable_const.indicator measurableSet_Iic).comp
          ((continuous_sub_right (center n r)).norm.measurable))
      have hW_dom_nn : ∀ x, 0 ≤ W_dom x := fun x ↦
        mul_nonneg (pow_nonneg hM_W.le m) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
      have hW_dom_bdd : ∃ M, ∀ x, W_dom x ≤ M := ⟨M_W ^ m, fun x ↦ by
        dsimp only [W_dom]
        by_cases hx : ‖x - center n r‖ ∈ Set.Iic (2 * h n)
        · rw [Set.indicator_of_mem hx, Pi.one_apply, mul_one]
        · rw [Set.indicator_of_notMem hx, mul_zero]; positivity⟩
      obtain ⟨hint_prod, hle_prod⟩ := integral_mul_comp_le_of_condExp_le
        (hX_meas 0) hint_Φ hW_dom_meas hW_dom_nn hW_dom_bdd hce_Φ
      have hpw_le : ∀ ω, |g n r (X 0 ω, Y 0 ω)| ^ m ≤ |Φ n r (Y 0 ω)| ^ m * W_dom (X 0 ω) :=
        fun ω ↦ by
          dsimp [g, W_dom]
          rw [abs_mul, mul_pow]
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (abs_nonneg _) m)
          obtain ⟨hW0, hW1⟩ := hW_bound n r hr (X 0 ω)
          rw [abs_of_nonneg hW0]
          calc W n r (X 0 ω) ^ m
              ≤ (M_W * (Set.Iic (2 * h n)).indicator 1 ‖X 0 ω - center n r‖) ^ m :=
                pow_le_pow_left₀ hW0 hW1 m
            _ = M_W ^ m * ((Set.Iic (2 * h n)).indicator 1 ‖X 0 ω - center n r‖) ^ m :=
                mul_pow _ _ _
            _ ≤ M_W ^ m * (Set.Iic (2 * h n)).indicator 1 ‖X 0 ω - center n r‖ := by
                refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hM_W.le m)
                by_cases hx : ‖X 0 ω - center n r‖ ∈ Set.Iic (2 * h n) <;>
                  simp [hx, zero_pow (by omega : m ≠ 0)]
      have hmeas_g : Measurable (fun ω ↦ |g n r (X 0 ω, Y 0 ω)| ^ m) :=
        (continuous_abs.measurable.comp
          ((hg_meas n r hr).comp ((hX_meas 0).prodMk (hY_meas 0)))).pow_const m
      have hint_g : Integrable (fun ω ↦ |g n r (X 0 ω, Y 0 ω)| ^ m) P :=
        hint_prod.mono' hmeas_g.aestronglyMeasurable
          (.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) m)]
            exact hpw_le ω)
      have hball_int : ∫ ω, W_dom (X 0 ω) ∂P =
          M_W ^ m * smallBallProb P (X 0) (center n r) (2 * h n) := by
        dsimp [W_dom]
        rw [integral_const_mul]
        congr 1
        have hmeas_ball : MeasurableSet {ω | ‖X 0 ω - center n r‖ ≤ 2 * h n} :=
          measurableSet_le ((continuous_sub_right (center n r)).norm.measurable.comp (hX_meas 0))
            measurable_const
        have hind_eq : (fun ω ↦ (Set.Iic (2 * h n)).indicator (1 : ℝ → ℝ) ‖X 0 ω - center n r‖) =
            {ω | ‖X 0 ω - center n r‖ ≤ 2 * h n}.indicator (fun _ ↦ (1 : ℝ)) := by
          ext ω; by_cases hω : ‖X 0 ω - center n r‖ ≤ 2 * h n <;> simp [hω]
        rw [hind_eq, integral_indicator hmeas_ball, setIntegral_const, smul_eq_mul, mul_one]
      have hball_le : smallBallProb P (X 0) (center n r) (2 * h n) ≤
          κ₂ * c_hi2 * C_ell * ℓ (h₀ n) := by
        have hb1 := ((uniformSmallBallControl_iff.mp hB1_ctrl).2.2.2.2.2.1
          (center n r) (hcenter n r hr) (2 * h n) (by linarith [hh_pos n])).2.le
        have hb2 := (hscale2 (h n) hh_Ioo).2
        calc smallBallProb P (X 0) (center n r) (2 * h n)
            ≤ κ₂ * ℓ (2 * h n) := hb1
          _ ≤ κ₂ * (c_hi2 * ℓ (h n)) := mul_le_mul_of_nonneg_left hb2 hκ₂.le
          _ ≤ κ₂ * (c_hi2 * (C_ell * ℓ (h₀ n))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc_hi hc_hi2.le) hκ₂.le
          _ = κ₂ * c_hi2 * C_ell * ℓ (h₀ n) := by ring
      have hpow_split : M_W ^ m = M_W ^ (m - 2) * M_W ^ 2 := by
        rw [← pow_add, Nat.sub_add_cancel hm]
      have hM_le : (M_Φ / d_n n) ^ (m - 2) * M_W ^ (m - 2) ≤ (M_c / d_n n) ^ (m - 2) := by
        rw [← mul_pow]
        refine pow_le_pow_left₀ (by positivity) ?_ (m - 2)
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right (le_max_right 1 (M_Φ * M_W)) hd_pos.le
      refine ⟨hint_g, (integral_mono hint_g hint_prod hpw_le).trans (hle_prod.trans ?_)⟩
      rw [hball_int, hpow_split]
      calc ((m ! : ℝ) / 2 * (M_Φ / d_n n) ^ (m - 2) * (v_Φ / d_n n)) *
            (M_W ^ (m - 2) * M_W ^ 2 * smallBallProb P (X 0) (center n r) (2 * h n))
          = (m ! : ℝ) / 2 * ((M_Φ / d_n n) ^ (m - 2) * M_W ^ (m - 2)) *
              (v_Φ * M_W ^ 2 * smallBallProb P (X 0) (center n r) (2 * h n) / d_n n) := by ring
        _ ≤ (m ! : ℝ) / 2 * (M_c / d_n n) ^ (m - 2) *
              (v_Φ * M_W ^ 2 * (κ₂ * c_hi2 * C_ell * ℓ (h₀ n)) / d_n n) := by
            have hℓ0 := hℓ₀_pos n
            refine mul_le_mul (mul_le_mul_of_nonneg_left hM_le (by positivity))
              (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hball_le (by positivity))
                hd_pos.le)
              (div_nonneg (mul_nonneg (mul_nonneg hv_Φ.le (sq_nonneg _))
                (smallBallProb_nonneg _ _ _ _)) hd_pos.le)
              (by positivity)
        _ = (m ! : ℝ) / 2 * (M_c / d_n n) ^ (m - 2) * (v_c * ℓ (h₀ n) / d_n n) := by
            dsimp [v_c]; ring)
    hent
  have hu_nn : ∀ᶠ n : ℕ in atTop, 0 ≤ Real.sqrt (Ψ_n n / ((n : ℝ) * d_n n * ℓ (h₀ n))) :=
    Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _
  refine (hconc.const_mul hu_nn c_ell⁻¹).mono_abs ?_
  filter_upwards [h_ell_comp] with n ⟨hc_lo, _⟩ ω
  have h1 := fold_max_zero_nonneg' (I_n n) (fun r ↦
    |((n : ℝ) * ℓ (h n))⁻¹ *
      (∑ k ∈ Finset.range n,
        (Φ n r (Y k ω) * W n r (X k ω) - ∫ ω', Φ n r (Y 0 ω') * W n r (X 0 ω') ∂P))|)
  have h2 := fold_max_zero_nonneg' (I_n n) (fun r ↦
    |((n : ℝ) * ℓ (h₀ n))⁻¹ *
      (∑ k ∈ Finset.range n, (g n r (X k ω, Y k ω) - ∫ ω', g n r (X 0 ω', Y 0 ω') ∂P))|)
  rw [abs_of_nonneg h1, abs_mul, abs_of_pos (inv_pos.mpr hc_ell), abs_of_nonneg h2]
  by_cases hn0 : n = 0
  · subst hn0
    exact fold_max_zero_le_mul (I_n 0) _ _ (inv_nonneg.mpr hc_ell.le) fun _ _ ↦ by simp
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    have hinv_le : ((n : ℝ) * ℓ (h n))⁻¹ ≤ c_ell⁻¹ * ((n : ℝ) * ℓ (h₀ n))⁻¹ := by
      rw [← mul_inv]
      exact inv_anti₀ (mul_pos hc_ell (mul_pos hn_pos (hℓ₀_pos n))) (by nlinarith [hℓ₀_pos n])
    refine fold_max_zero_le_mul (I_n n) _ _ (inv_nonneg.mpr hc_ell.le) fun r _ ↦ ?_
    dsimp [g]
    rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr (mul_pos hn_pos (hℓ_pos n))),
      abs_of_pos (inv_pos.mpr (mul_pos hn_pos (hℓ₀_pos n))), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hinv_le (abs_nonneg _)

/-- Algebraic point-to-net perturbation bound separating empirical fluctuation from deterministic
net-discretization error. -/
private lemma abs_emp_sub_exp_point_le
    {e_χ e_c μe_χ μe_c μK_χ μK_c ℓ_h c_K C_Φ1 u_n C_den C_num L_K K0 Z1 Z2 Z3 : ℝ}
    (hℓ_pos : 0 < ℓ_h) (hc_K : 0 < c_K) (hu_nn : 0 ≤ u_n) (hu_le1 : u_n ≤ 1)
    (hC_den : 0 ≤ C_den) (hZ1 : 0 ≤ Z1)
    (hμK_χ_lo : c_K * ℓ_h ≤ μK_χ)
    (hμK_diff : |μK_χ - μK_c| / μK_χ ≤ C_den * u_n)
    (hμe_diff : |μe_χ - μe_c| ≤ (C_num + C_den * C_Φ1) * u_n)
    (hec_diff : |e_c - μe_c| ≤ c_K⁻¹ * Z1)
    (he_c_bdd : |e_c| ≤ c_K⁻¹ * Z1 + C_Φ1)
    (heχ_ec : |e_χ - e_c| ≤
      (L_K / c_K) * Z2 + (K0 / c_K) * Z3 + C_num * u_n +
        (|μK_χ - μK_c| / μK_χ) * |e_c|) :
    |e_χ - μe_χ| ≤
      (2 * C_num + 2 * C_den * C_Φ1) * u_n +
        (c_K⁻¹ * Z1 + (L_K / c_K) * Z2 + (K0 / c_K) * Z3 + C_den * c_K⁻¹ * Z1) := by
  have hμK_χ_pos : 0 < μK_χ := (mul_pos hc_K hℓ_pos).trans_le hμK_χ_lo
  have h1 : (|μK_χ - μK_c| / μK_χ) * |e_c| ≤
      (C_den * u_n) * (c_K⁻¹ * Z1 + C_Φ1) :=
    mul_le_mul hμK_diff he_c_bdd (abs_nonneg _) (mul_nonneg hC_den hu_nn)
  have huZ1 : C_den * c_K⁻¹ * (u_n * Z1) ≤ C_den * c_K⁻¹ * Z1 :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hZ1 hu_le1)
      (mul_nonneg hC_den (inv_nonneg.mpr hc_K.le))
  have htri : |e_χ - μe_χ| ≤ |e_χ - e_c| + |e_c - μe_c| + |μe_c - μe_χ| := by
    calc |e_χ - μe_χ| = |(e_χ - e_c) + (e_c - μe_c) + (μe_c - μe_χ)| := by ring_nf
      _ ≤ |(e_χ - e_c) + (e_c - μe_c)| + |μe_c - μe_χ| := abs_add_le _ _
      _ ≤ |e_χ - e_c| + |e_c - μe_c| + |μe_c - μe_χ| :=
          add_le_add (abs_add_le _ _) le_rfl
  rw [abs_sub_comm μe_c μe_χ] at htri
  linarith [show (C_den * u_n) * (c_K⁻¹ * Z1 + C_Φ1) =
    C_den * C_Φ1 * u_n + C_den * c_K⁻¹ * (u_n * Z1) by ring]

private lemma emp_nonneg_avg_le_fold {ι : Type*} (I_n : Finset ι) {r : ι} (hr : r ∈ I_n)
    {n : ℕ} (hn_pos : 0 < (n : ℝ)) {ℓ_h B : ℝ} (hℓ_pos : 0 < ℓ_h)
    {f : ι → ℕ → ℝ} {μ : ι → ℝ} (hμ_le : μ r ≤ B * ℓ_h) :
    ((n : ℝ) * ℓ_h)⁻¹ * ∑ k ∈ Finset.range n, f r k ≤
      I_n.fold max 0
        (fun r' ↦ |((n : ℝ) * ℓ_h)⁻¹ * ∑ k ∈ Finset.range n, (f r' k - μ r')|) + B := by
  have hdecomp : ((n : ℝ) * ℓ_h)⁻¹ * ∑ k ∈ Finset.range n, f r k =
      ((n : ℝ) * ℓ_h)⁻¹ * ∑ k ∈ Finset.range n, (f r k - μ r) + ℓ_h⁻¹ * μ r := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [hn_pos.ne', hℓ_pos.ne']; ring
  rw [hdecomp]
  exact add_le_add ((le_abs_self _).trans
    (le_fold_max_zero I_n
      (fun r' ↦ |((n : ℝ) * ℓ_h)⁻¹ * ∑ k ∈ Finset.range n, (f r' k - μ r')|) hr))
    ((inv_mul_le_iff₀ hℓ_pos).mpr (hμ_le.trans_eq (mul_comm _ _)))

private lemma integral_sub_mul_kernel_le {E Ω : Type*} [NormedAddCommGroup E]
    [MeasurableSpace Ω] {P : Measure Ω}
    {X₀ : Ω → E} {Z : Ω → ℝ} {K : ℝ → ℝ} (_hK : IsOneSidedKernel K)
    {χ c : E} {h : ℝ} (hint1 : Integrable (fun ω ↦ Z ω * K (‖X₀ ω - χ‖ / h)) P)
    (hint2 : Integrable (fun ω ↦ Z ω * K (‖X₀ ω - c‖ / h)) P)
    {B : ℝ} (habs : ∫ ω, |Z ω| * |K (‖X₀ ω - χ‖ / h) - K (‖X₀ ω - c‖ / h)| ∂P ≤ B) :
    |∫ ω, Z ω * K (‖X₀ ω - χ‖ / h) ∂P - ∫ ω, Z ω * K (‖X₀ ω - c‖ / h) ∂P| ≤ B := by
  rw [← integral_sub hint1 hint2]
  calc |∫ ω, (Z ω * K (‖X₀ ω - χ‖ / h) - Z ω * K (‖X₀ ω - c‖ / h)) ∂P|
      ≤ ∫ ω, ‖Z ω * K (‖X₀ ω - χ‖ / h) - Z ω * K (‖X₀ ω - c‖ / h)‖ ∂P :=
        (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
    _ = ∫ ω, |Z ω| * |K (‖X₀ ω - χ‖ / h) - K (‖X₀ ω - c‖ / h)| ∂P :=
        integral_congr_ae (.of_forall fun _ ↦ by
          dsimp only; rw [Real.norm_eq_abs, ← mul_sub, abs_mul])
    _ ≤ B := habs

/-- Point-to-net perturbation bound for the normalized empirical kernel average at `χ ∈ S_E`
approximated by a net center `c ∈ S_E` with `‖χ - c‖ ≤ ε' ≤ h / 2`. -/
private lemma empirical_point_sub_net_le
    {E Ω ι_grid : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → E} {Y : ℕ → Ω → ℝ}
    (hX₀ : Measurable (X 0)) (hY₀ : Measurable (Y 0))
    {K : ℝ → ℝ} (hK : IsOneSidedKernel K) {L_K : ℝ≥0}
    (hLip : LipschitzOnWith L_K K (Set.Icc 0 1))
    {S_E : Set E} {ℓ ν₀ : ℝ → ℝ} {κ₁ κ₂ : ℝ}
    (hB1_ctrl : UniformSmallBallControl P (X 0) S_E ℓ ν₀ κ₁ κ₂)
    {c_hi2 C_ann M_ℓ c_ell : ℝ} (hc_hi2 : 0 < c_hi2) (hC_ann : 0 ≤ C_ann)
    (hM_ℓ : 0 ≤ M_ℓ) (hc_ell : 0 < c_ell)
    {h ε' u_n : ℝ} (hh : 0 < h) (hε'0 : 0 ≤ ε') (hε'h : ε' ≤ h / 2)
    (hu_nn : 0 ≤ u_n) (hu_le1 : u_n ≤ 1)
    (hε'_div : ε' / h ≤ (M_ℓ / c_ell) * u_n) (hε'_div1 : ε' / h ≤ 1)
    (hℓ_pos : 0 < ℓ h) (hscale2 : ℓ (2 * h) ≤ c_hi2 * ℓ h)
    (hann_h : ∀ c' ∈ S_E, ∀ δ, 0 ≤ δ → δ ≤ h / 2 →
      smallBallProb P (X 0) c' (h + δ) - smallBallProb P (X 0) c' (h - δ) ≤
        C_ann * (δ / h) * ℓ h)
    {Φ : ℝ → ℝ} (hΦ_meas : Measurable Φ) (hΦ_abs_int : Integrable (fun ω' ↦ |Φ (Y 0 ω')|) P)
    {C_Φ1 : ℝ} (hC_Φ1 : 0 ≤ C_Φ1)
    (hB2_1 : P[fun ω' ↦ |Φ (Y 0 ω')| | MeasurableSpace.comap (X 0) inferInstance] ≤ᵐ[P]
      fun _ ↦ C_Φ1)
    {I_n : Finset ι_grid} {r : ι_grid} (hr_mem : r ∈ I_n)
    {Φ_g : ι_grid → ℝ → ℝ} {center_g : ι_grid → E}
    {χ c : E} (hχ : χ ∈ S_E) (hc_SE : c ∈ S_E) (hdist' : ‖χ - c‖ ≤ ε')
    (hr_Φ : Φ_g r = Φ) (hr_c : center_g r = c)
    {n : ℕ} (hn_pos : 0 < (n : ℝ)) (ω : Ω) :
    let c_K : ℝ := κ₁ * K 1
    let C_den : ℝ := ((L_K : ℝ) * κ₂ * c_hi2 + K 0 * C_ann) * (M_ℓ / c_ell) / c_K
    let C_num : ℝ := C_Φ1 * C_den
    let C_det : ℝ := 2 * C_num + 2 * C_den * C_Φ1
    |((n : ℝ) * ∫ ω', K (‖X 0 ω' - χ‖ / h) ∂P)⁻¹ *
        (∑ k ∈ Finset.range n, Φ (Y k ω) * K (‖X k ω - χ‖ / h)) -
      (∫ ω', Φ (Y 0 ω') * K (‖X 0 ω' - χ‖ / h) ∂P) /
        (∫ ω', K (‖X 0 ω' - χ‖ / h) ∂P)| ≤
      C_det * u_n +
        ((c_K⁻¹ + C_den * c_K⁻¹) *
          I_n.fold max 0 (fun r' ↦
            |((n : ℝ) * ℓ h)⁻¹ *
              (∑ k ∈ Finset.range n,
                (Φ_g r' (Y k ω) * K (‖X k ω - center_g r'‖ / h) -
                  ∫ ω', Φ_g r' (Y 0 ω') * K (‖X 0 ω' - center_g r'‖ / h) ∂P))|) +
        ((L_K : ℝ) / c_K) *
          I_n.fold max 0 (fun r' ↦
            |((n : ℝ) * ℓ h)⁻¹ *
              (∑ k ∈ Finset.range n,
                (|Φ_g r' (Y k ω)| * (Set.Iic (h + ε')).indicator 1 ‖X k ω - center_g r'‖ -
                  ∫ ω', |Φ_g r' (Y 0 ω')| *
                    (Set.Iic (h + ε')).indicator 1 ‖X 0 ω' - center_g r'‖ ∂P))|) +
        (K 0 / c_K) *
          I_n.fold max 0 (fun r' ↦
            |((n : ℝ) * ℓ h)⁻¹ *
              (∑ k ∈ Finset.range n,
                (|Φ_g r' (Y k ω)| * (Set.Ioc (h - ε') (h + ε')).indicator 1 ‖X k ω - center_g r'‖ -
                  ∫ ω', |Φ_g r' (Y 0 ω')| *
                    (Set.Ioc (h - ε') (h + ε')).indicator 1 ‖X 0 ω' - center_g r'‖ ∂P))|)) := by
  intro c_K C_den C_num C_det
  have hK0_pos : 0 < K 0 := hK.pos_zero
  have hK1_pos : 0 < K 1 := hK.2.2.1
  have hκ₁ : 0 < κ₁ := (uniformSmallBallControl_iff.mp hB1_ctrl).1
  have hκ₂ : 0 < κ₂ := hκ₁.trans_le (uniformSmallBallControl_iff.mp hB1_ctrl).2.1
  have hc_K : 0 < c_K := mul_pos hκ₁ hK1_pos
  have hC_den_nn : 0 ≤ C_den := by dsimp [C_den]; positivity [hK0_pos]
  have hC_num_nn : 0 ≤ C_num := by dsimp [C_num]; positivity
  have hμK_sand : ∀ z ∈ S_E, c_K * ℓ h ≤ ∫ ω', K (‖X 0 ω' - z‖ / h) ∂P ∧
      ∫ ω', K (‖X 0 ω' - z‖ / h) ∂P ≤ (κ₂ * K 0) * ℓ h := fun z hz ↦ by
    obtain ⟨_, hlo, hhi⟩ := hB1_ctrl.integral_kernel_sandwich (c_lo := K 1) (c_hi := K 0)
      hK1_pos (fun t ht ↦ hK.bounds_on_Icc ht) (fun t ht ↦ hK.1 t ht) hK.measurable
      hX₀.aemeasurable hz hh
    exact ⟨hlo.le, hhi.le⟩
  let μK_χ : ℝ := ∫ ω', K (‖X 0 ω' - χ‖ / h) ∂P
  let μK_c : ℝ := ∫ ω', K (‖X 0 ω' - c‖ / h) ∂P
  let μe_χ : ℝ := (∫ ω', Φ (Y 0 ω') * K (‖X 0 ω' - χ‖ / h) ∂P) / μK_χ
  let μe_c : ℝ := (∫ ω', Φ (Y 0 ω') * K (‖X 0 ω' - c‖ / h) ∂P) / μK_c
  let e_χ : ℝ := ((n : ℝ) * μK_χ)⁻¹ * ∑ k ∈ Finset.range n, Φ (Y k ω) * K (‖X k ω - χ‖ / h)
  let e_c : ℝ := ((n : ℝ) * μK_c)⁻¹ * ∑ k ∈ Finset.range n, Φ (Y k ω) * K (‖X k ω - c‖ / h)
  have hμK_χ_pos : 0 < μK_χ := (mul_pos hc_K hℓ_pos).trans_le (hμK_sand χ hχ).1
  have hμK_c_pos : 0 < μK_c := (mul_pos hc_K hℓ_pos).trans_le (hμK_sand c hc_SE).1
  have hK_m : ∀ z : E, Measurable (fun x : E ↦ K (‖x - z‖ / h)) := fun z ↦
    hK.measurable.comp (((continuous_sub_right z).norm.measurable).div_const h)
  have hK_int : ∀ z : E, Integrable (fun ω' ↦ K (‖X 0 ω' - z‖ / h)) P := fun z ↦
    Integrable.of_bound ((hK_m z).comp hX₀).aestronglyMeasurable (K 0)
      (.of_forall fun _ ↦ by rw [Real.norm_of_nonneg (hK.nonneg _)]; exact hK.le_zero _)
  have hint_ΦK : ∀ z : E, Integrable (fun ω' ↦ Φ (Y 0 ω') * K (‖X 0 ω' - z‖ / h)) P :=
    fun z ↦ (integral_mul_comp_le_of_condExp_le hX₀ hΦ_abs_int (hK_m z)
      (fun _ ↦ hK.nonneg _) ⟨K 0, fun _ ↦ hK.le_zero _⟩ hB2_1).1.mono'
      ((hΦ_meas.comp hY₀).mul ((hK_m z).comp hX₀)).aestronglyMeasurable
      (.of_forall fun _ ↦ by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK.nonneg _)])
  have hμK_diff_le : |μK_χ - μK_c| ≤
      ((L_K : ℝ) * κ₂ * c_hi2 + K 0 * C_ann) * (ε' / h) * ℓ h := by
    have h1 := integral_sub_mul_kernel_le hK (Z := fun _ ↦ (1 : ℝ))
      (by simpa using hK_int χ) (by simpa using hK_int c)
      (integral_abs_mul_kernel_sub_le hX₀ hY₀ hK hLip hB1_ctrl hc_hi2 hC_ann
        hscale2 hann_h measurable_const (integrable_const _) zero_le_one
        (by
          simp only [abs_one, condExp_const hX₀.comap_le (1 : ℝ)]
          exact Eventually.of_forall fun _ ↦ le_rfl)
        hc_SE hh hε'0 hε'h hdist')
    simpa [μK_χ, μK_c] using h1
  have hμK_ratio_le : |μK_χ - μK_c| / μK_χ ≤ C_den * u_n := by
    rw [div_le_iff₀ hμK_χ_pos]
    calc |μK_χ - μK_c| ≤ ((L_K : ℝ) * κ₂ * c_hi2 + K 0 * C_ann) * (ε' / h) * ℓ h := hμK_diff_le
      _ ≤ ((L_K : ℝ) * κ₂ * c_hi2 + K 0 * C_ann) * ((M_ℓ / c_ell) * u_n) * ℓ h :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hε'_div (by positivity [hK0_pos])) hℓ_pos.le
      _ = (C_den * u_n) * (c_K * ℓ h) := by dsimp [C_den]; field_simp [hc_K.ne']
      _ ≤ (C_den * u_n) * μK_χ :=
          mul_le_mul_of_nonneg_left (hμK_sand χ hχ).1 (mul_nonneg hC_den_nn hu_nn)
  have hμe_c_bdd : |μe_c| ≤ C_Φ1 := by
    dsimp [μe_c]; rw [abs_div, abs_of_pos hμK_c_pos, div_le_iff₀ hμK_c_pos]
    obtain ⟨_, hle_abs⟩ := integral_mul_comp_le_of_condExp_le hX₀ hΦ_abs_int (hK_m c)
      (fun _ ↦ hK.nonneg _) ⟨K 0, fun _ ↦ hK.le_zero _⟩ hB2_1
    calc |∫ ω', Φ (Y 0 ω') * K (‖X 0 ω' - c‖ / h) ∂P|
        ≤ ∫ ω', ‖Φ (Y 0 ω') * K (‖X 0 ω' - c‖ / h)‖ ∂P :=
          (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
      _ = ∫ ω', |Φ (Y 0 ω')| * K (‖X 0 ω' - c‖ / h) ∂P :=
          integral_congr_ae (.of_forall fun _ ↦ by
            dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK.nonneg _)])
      _ ≤ C_Φ1 * μK_c := hle_abs
  have hμe_diff : |μe_χ - μe_c| ≤ (C_num + C_den * C_Φ1) * u_n := by
    have hnum_diff : |∫ ω', Φ (Y 0 ω') * K (‖X 0 ω' - χ‖ / h) ∂P -
          ∫ ω', Φ (Y 0 ω') * K (‖X 0 ω' - c‖ / h) ∂P| / μK_χ ≤ C_num * u_n := by
      rw [div_le_iff₀ hμK_χ_pos]
      calc |∫ ω', Φ (Y 0 ω') * K (‖X 0 ω' - χ‖ / h) ∂P -
              ∫ ω', Φ (Y 0 ω') * K (‖X 0 ω' - c‖ / h) ∂P|
          ≤ C_Φ1 * ((L_K : ℝ) * κ₂ * c_hi2 + K 0 * C_ann) * (ε' / h) * ℓ h :=
            integral_sub_mul_kernel_le hK (hint_ΦK χ) (hint_ΦK c)
              (integral_abs_mul_kernel_sub_le hX₀ hY₀ hK hLip hB1_ctrl hc_hi2 hC_ann
                hscale2 hann_h hΦ_meas hΦ_abs_int hC_Φ1 hB2_1 hc_SE hh hε'0 hε'h hdist')
        _ ≤ C_Φ1 * ((L_K : ℝ) * κ₂ * c_hi2 + K 0 * C_ann) * ((M_ℓ / c_ell) * u_n) * ℓ h :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hε'_div (by positivity [hK0_pos])) hℓ_pos.le
        _ = (C_num * u_n) * (c_K * ℓ h) := by dsimp [C_num, C_den]; field_simp [hc_K.ne']
        _ ≤ (C_num * u_n) * μK_χ :=
            mul_le_mul_of_nonneg_left (hμK_sand χ hχ).1 (mul_nonneg hC_num_nn hu_nn)
    have hid_alg : μe_χ - μe_c =
        (∫ ω', Φ (Y 0 ω') * K (‖X 0 ω' - χ‖ / h) ∂P -
          ∫ ω', Φ (Y 0 ω') * K (‖X 0 ω' - c‖ / h) ∂P) / μK_χ +
        μe_c * ((μK_c - μK_χ) / μK_χ) := by
      dsimp [μe_χ, μe_c]; field_simp [hμK_χ_pos.ne', hμK_c_pos.ne']; ring
    rw [hid_alg]
    calc |(∫ ω', Φ (Y 0 ω') * K (‖X 0 ω' - χ‖ / h) ∂P -
            ∫ ω', Φ (Y 0 ω') * K (‖X 0 ω' - c‖ / h) ∂P) / μK_χ +
          μe_c * ((μK_c - μK_χ) / μK_χ)|
        ≤ C_num * u_n + C_Φ1 * (C_den * u_n) := by
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_div, abs_of_pos hμK_χ_pos]; exact hnum_diff
          · rw [abs_mul]
            refine mul_le_mul hμe_c_bdd ?_ (abs_nonneg _) hC_Φ1
            rw [abs_div, abs_of_pos hμK_χ_pos, abs_sub_comm μK_c μK_χ]
            exact hμK_ratio_le
      _ = (C_num + C_den * C_Φ1) * u_n := by ring
  set Z1 : ℝ := I_n.fold max 0 (fun r' ↦
    |((n : ℝ) * ℓ h)⁻¹ * (∑ k ∈ Finset.range n,
      (Φ_g r' (Y k ω) * K (‖X k ω - center_g r'‖ / h) -
        ∫ ω', Φ_g r' (Y 0 ω') * K (‖X 0 ω' - center_g r'‖ / h) ∂P))|)
  set Z2 : ℝ := I_n.fold max 0 (fun r' ↦
    |((n : ℝ) * ℓ h)⁻¹ * (∑ k ∈ Finset.range n,
      (|Φ_g r' (Y k ω)| * (Set.Iic (h + ε')).indicator 1 ‖X k ω - center_g r'‖ -
        ∫ ω', |Φ_g r' (Y 0 ω')| *
          (Set.Iic (h + ε')).indicator 1 ‖X 0 ω' - center_g r'‖ ∂P))|)
  set Z3 : ℝ := I_n.fold max 0 (fun r' ↦
    |((n : ℝ) * ℓ h)⁻¹ * (∑ k ∈ Finset.range n,
      (|Φ_g r' (Y k ω)| * (Set.Ioc (h - ε') (h + ε')).indicator 1 ‖X k ω - center_g r'‖ -
        ∫ ω', |Φ_g r' (Y 0 ω')| *
          (Set.Ioc (h - ε') (h + ε')).indicator 1 ‖X 0 ω' - center_g r'‖ ∂P))|)
  have hZ1_nn : 0 ≤ Z1 := fold_max_zero_nonneg' _ _
  have hZ2_nn : 0 ≤ Z2 := fold_max_zero_nonneg' _ _
  have hZ3_nn : 0 ≤ Z3 := fold_max_zero_nonneg' _ _
  have hratio_le : ∀ z ∈ S_E, ℓ h / ∫ ω', K (‖X 0 ω' - z‖ / h) ∂P ≤ c_K⁻¹ := fun z hz ↦ by
    rw [div_le_iff₀ ((mul_pos hc_K hℓ_pos).trans_le (hμK_sand z hz).1)]
    calc ℓ h = c_K⁻¹ * (c_K * ℓ h) := by field_simp [hc_K.ne']
      _ ≤ c_K⁻¹ * ∫ ω', K (‖X 0 ω' - z‖ / h) ∂P :=
          mul_le_mul_of_nonneg_left (hμK_sand z hz).1 (inv_nonneg.mpr hc_K.le)
  have hec_diff : |e_c - μe_c| ≤ c_K⁻¹ * Z1 := by
    have hfactor : e_c - μe_c = (ℓ h / μK_c) * (((n : ℝ) * ℓ h)⁻¹ * ∑ k ∈ Finset.range n,
        (Φ (Y k ω) * K (‖X k ω - c‖ / h) - ∫ ω', Φ (Y 0 ω') * K (‖X 0 ω' - c‖ / h) ∂P)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      dsimp [e_c, μe_c]; field_simp [hn_pos.ne', hℓ_pos.ne', hμK_c_pos.ne']
    rw [hfactor, abs_mul, abs_of_pos (div_pos hℓ_pos hμK_c_pos)]
    have hZ1_le := le_fold_max_zero I_n (fun r' ↦
      |((n : ℝ) * ℓ h)⁻¹ * (∑ k ∈ Finset.range n,
        (Φ_g r' (Y k ω) * K (‖X k ω - center_g r'‖ / h) -
          ∫ ω', Φ_g r' (Y 0 ω') * K (‖X 0 ω' - center_g r'‖ / h) ∂P))|) hr_mem
    rw [hr_Φ, hr_c] at hZ1_le
    exact mul_le_mul (hratio_le c hc_SE) hZ1_le (abs_nonneg _) (inv_nonneg.mpr hc_K.le)
  have he_c_bdd : |e_c| ≤ c_K⁻¹ * Z1 + C_Φ1 := by
    calc |e_c| = |(e_c - μe_c) + μe_c| := by ring_nf
      _ ≤ |e_c - μe_c| + |μe_c| := abs_add_le _ _
      _ ≤ c_K⁻¹ * Z1 + C_Φ1 := add_le_add hec_diff hμe_c_bdd
  have heχ_ec : |e_χ - e_c| ≤
      (L_K / c_K) * Z2 + (K 0 / c_K) * Z3 + C_num * u_n +
        (|μK_χ - μK_c| / μK_χ) * |e_c| := by
    let S_χ : ℝ := ((n : ℝ) * ℓ h)⁻¹ * ∑ k ∈ Finset.range n, Φ (Y k ω) * K (‖X k ω - χ‖ / h)
    let S_c : ℝ := ((n : ℝ) * ℓ h)⁻¹ * ∑ k ∈ Finset.range n, Φ (Y k ω) * K (‖X k ω - c‖ / h)
    have hsplit : e_χ - e_c = (ℓ h / μK_χ) * (S_χ - S_c) + ((μK_c - μK_χ) / μK_χ) * e_c := by
      dsimp [e_χ, e_c, S_χ, S_c]
      field_simp [hn_pos.ne', hℓ_pos.ne', hμK_χ_pos.ne', hμK_c_pos.ne']; ring
    have hμ_Iic : ∫ ω', |Φ (Y 0 ω')| *
        (Set.Iic (h + ε')).indicator 1 ‖X 0 ω' - c‖ ∂P ≤ C_Φ1 * (κ₂ * c_hi2) * ℓ h := by
      obtain ⟨_, hle⟩ := integral_mul_comp_le_of_condExp_le hX₀ hΦ_abs_int
        (W := fun x ↦ (Set.Iic (h + ε')).indicator (1 : ℝ → ℝ) ‖x - c‖)
        ((measurable_const.indicator measurableSet_Iic).comp
          ((continuous_sub_right c).norm.measurable))
        (fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
        ⟨1, fun x ↦ by
          by_cases hx : ‖x - c‖ ∈ Set.Iic (h + ε') <;> simp [hx]⟩ hB2_1
      have hsb : smallBallProb P (X 0) c (h + ε') ≤ κ₂ * c_hi2 * ℓ h := by
        have hb1 : smallBallProb P (X 0) c (h + ε') ≤ smallBallProb P (X 0) c (2 * h) :=
          smallBallProb_mono P (X 0) c (by linarith)
        have hb2 := ((uniformSmallBallControl_iff.mp hB1_ctrl).2.2.2.2.2.1
          c hc_SE (2 * h) (by linarith)).2.le
        rw [← smallBallProb_apply] at hb2
        exact hb1.trans (hb2.trans ((mul_le_mul_of_nonneg_left hscale2 hκ₂.le).trans_eq (by ring)))
      exact hle.trans (by
        rw [integral_indicator_norm_Iic hX₀ c (h + ε')]
        exact (mul_le_mul_of_nonneg_left hsb hC_Φ1).trans_eq (by ring))
    have hμ_Ioc : ∫ ω', |Φ (Y 0 ω')| *
        (Set.Ioc (h - ε') (h + ε')).indicator 1 ‖X 0 ω' - c‖ ∂P ≤
        C_Φ1 * C_ann * (ε' / h) * ℓ h := by
      obtain ⟨_, hle⟩ := integral_mul_comp_le_of_condExp_le hX₀ hΦ_abs_int
        (W := fun x ↦ (Set.Ioc (h - ε') (h + ε')).indicator (1 : ℝ → ℝ) ‖x - c‖)
        ((measurable_const.indicator measurableSet_Ioc).comp
          ((continuous_sub_right c).norm.measurable))
        (fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
        ⟨1, fun x ↦ by
          by_cases hx : ‖x - c‖ ∈ Set.Ioc (h - ε') (h + ε') <;> simp [hx]⟩ hB2_1
      exact hle.trans (by
        rw [integral_indicator_norm_Ioc hX₀ c (by linarith)]
        exact (mul_le_mul_of_nonneg_left (hann_h c hc_SE ε' hε'0 hε'h) hC_Φ1).trans_eq (by ring))
    have hZ2_emp : ((n : ℝ) * ℓ h)⁻¹ *
        (∑ k ∈ Finset.range n, |Φ (Y k ω)| * (Set.Iic (h + ε')).indicator 1 ‖X k ω - c‖) ≤
        Z2 + C_Φ1 * (κ₂ * c_hi2) := by
      have h_app := emp_nonneg_avg_le_fold I_n hr_mem hn_pos hℓ_pos
        (f := fun r' k ↦ |Φ_g r' (Y k ω)| * (Set.Iic (h + ε')).indicator 1 ‖X k ω - center_g r'‖)
        (μ := fun r' ↦ ∫ ω', |Φ_g r' (Y 0 ω')| *
          (Set.Iic (h + ε')).indicator 1 ‖X 0 ω' - center_g r'‖ ∂P)
        (by rw [hr_Φ, hr_c]; exact hμ_Iic)
      rwa [hr_Φ, hr_c] at h_app
    have hZ3_emp : ((n : ℝ) * ℓ h)⁻¹ *
        (∑ k ∈ Finset.range n,
          |Φ (Y k ω)| * (Set.Ioc (h - ε') (h + ε')).indicator 1 ‖X k ω - c‖) ≤
        Z3 + C_Φ1 * C_ann * (ε' / h) := by
      have h_app := emp_nonneg_avg_le_fold I_n hr_mem hn_pos hℓ_pos
        (f := fun r' k ↦
          |Φ_g r' (Y k ω)| * (Set.Ioc (h - ε') (h + ε')).indicator 1 ‖X k ω - center_g r'‖)
        (μ := fun r' ↦ ∫ ω', |Φ_g r' (Y 0 ω')| *
          (Set.Ioc (h - ε') (h + ε')).indicator 1 ‖X 0 ω' - center_g r'‖ ∂P)
        (by rw [hr_Φ, hr_c]; exact hμ_Ioc)
      rwa [hr_Φ, hr_c] at h_app
    have hS_diff : |S_χ - S_c| ≤ (L_K : ℝ) * Z2 + K 0 * Z3 +
        (M_ℓ / c_ell) * C_Φ1 * ((L_K : ℝ) * κ₂ * c_hi2 + K 0 * C_ann) * u_n := by
      have hS_eq : S_χ - S_c = ((n : ℝ) * ℓ h)⁻¹ * ∑ k ∈ Finset.range n,
          (Φ (Y k ω) * K (‖X k ω - χ‖ / h) - Φ (Y k ω) * K (‖X k ω - c‖ / h)) := by
        dsimp [S_χ, S_c]; rw [← mul_sub, Finset.sum_sub_distrib]
      have hsum_le : |∑ k ∈ Finset.range n,
          (Φ (Y k ω) * K (‖X k ω - χ‖ / h) - Φ (Y k ω) * K (‖X k ω - c‖ / h))| ≤
          (L_K : ℝ) * (ε' / h) *
            (∑ k ∈ Finset.range n, |Φ (Y k ω)| * (Set.Iic (h + ε')).indicator 1 ‖X k ω - c‖) +
          K 0 * (∑ k ∈ Finset.range n,
            |Φ (Y k ω)| * (Set.Ioc (h - ε') (h + ε')).indicator 1 ‖X k ω - c‖) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [← mul_sub, abs_mul]
        calc |Φ (Y k ω)| * |K (‖X k ω - χ‖ / h) - K (‖X k ω - c‖ / h)|
            ≤ |Φ (Y k ω)| * ((L_K : ℝ) * (ε' / h) * (Set.Iic (h + ε')).indicator 1 ‖X k ω - c‖ +
                K 0 * (Set.Ioc (h - ε') (h + ε')).indicator 1 ‖X k ω - c‖) :=
              mul_le_mul_of_nonneg_left
                (abs_kernel_sub_le_of_dist_le hK hLip hh hε'0 hdist') (abs_nonneg _)
          _ = (L_K : ℝ) * (ε' / h) * (|Φ (Y k ω)| * (Set.Iic (h + ε')).indicator 1 ‖X k ω - c‖) +
              K 0 * (|Φ (Y k ω)| * (Set.Ioc (h - ε') (h + ε')).indicator 1 ‖X k ω - c‖) := by ring
      rw [hS_eq, abs_mul, abs_of_pos (inv_pos.mpr (mul_pos hn_pos hℓ_pos))]
      have h1 : ((n : ℝ) * ℓ h)⁻¹ * |∑ k ∈ Finset.range n,
            (Φ (Y k ω) * K (‖X k ω - χ‖ / h) - Φ (Y k ω) * K (‖X k ω - c‖ / h))| ≤
          (L_K : ℝ) * (ε' / h) * (Z2 + C_Φ1 * (κ₂ * c_hi2)) +
            K 0 * (Z3 + C_Φ1 * C_ann * (ε' / h)) := by
        calc ((n : ℝ) * ℓ h)⁻¹ * |∑ k ∈ Finset.range n,
              (Φ (Y k ω) * K (‖X k ω - χ‖ / h) - Φ (Y k ω) * K (‖X k ω - c‖ / h))|
            ≤ ((n : ℝ) * ℓ h)⁻¹ * ((L_K : ℝ) * (ε' / h) *
                (∑ k ∈ Finset.range n, |Φ (Y k ω)| * (Set.Iic (h + ε')).indicator 1 ‖X k ω - c‖) +
              K 0 * (∑ k ∈ Finset.range n,
                |Φ (Y k ω)| * (Set.Ioc (h - ε') (h + ε')).indicator 1 ‖X k ω - c‖)) :=
              mul_le_mul_of_nonneg_left hsum_le (by positivity)
          _ = (L_K : ℝ) * (ε' / h) * (((n : ℝ) * ℓ h)⁻¹ * ∑ k ∈ Finset.range n,
                |Φ (Y k ω)| * (Set.Iic (h + ε')).indicator 1 ‖X k ω - c‖) +
              K 0 * (((n : ℝ) * ℓ h)⁻¹ * ∑ k ∈ Finset.range n,
                |Φ (Y k ω)| * (Set.Ioc (h - ε') (h + ε')).indicator 1 ‖X k ω - c‖) := by ring
          _ ≤ (L_K : ℝ) * (ε' / h) * (Z2 + C_Φ1 * (κ₂ * c_hi2)) +
                K 0 * (Z3 + C_Φ1 * C_ann * (ε' / h)) :=
              add_le_add (mul_le_mul_of_nonneg_left hZ2_emp (by positivity))
                (mul_le_mul_of_nonneg_left hZ3_emp hK0_pos.le)
      have hεZ2 : (L_K : ℝ) * (ε' / h) * Z2 ≤ (L_K : ℝ) * 1 * Z2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hε'_div1 L_K.2) hZ2_nn
      have hε_det : (L_K : ℝ) * (ε' / h) * (C_Φ1 * (κ₂ * c_hi2)) +
          K 0 * (C_Φ1 * C_ann * (ε' / h)) ≤
          (M_ℓ / c_ell) * C_Φ1 * ((L_K : ℝ) * κ₂ * c_hi2 + K 0 * C_ann) * u_n := by
        rw [show (L_K : ℝ) * (ε' / h) * (C_Φ1 * (κ₂ * c_hi2)) +
            K 0 * (C_Φ1 * C_ann * (ε' / h)) =
            C_Φ1 * ((L_K : ℝ) * κ₂ * c_hi2 + K 0 * C_ann) * (ε' / h) by ring]
        exact (mul_le_mul_of_nonneg_left hε'_div (by positivity [hK0_pos])).trans_eq (by ring)
      linarith
    rw [hsplit]
    calc |(ℓ h / μK_χ) * (S_χ - S_c) + ((μK_c - μK_χ) / μK_χ) * e_c|
        ≤ (ℓ h / μK_χ) * |S_χ - S_c| + (|μK_χ - μK_c| / μK_χ) * |e_c| := by
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul, abs_of_pos (div_pos hℓ_pos hμK_χ_pos)]
          · rw [abs_mul, abs_div, abs_of_pos hμK_χ_pos, abs_sub_comm μK_c μK_χ]
      _ ≤ c_K⁻¹ * ((L_K : ℝ) * Z2 + K 0 * Z3 +
            (M_ℓ / c_ell) * C_Φ1 * ((L_K : ℝ) * κ₂ * c_hi2 + K 0 * C_ann) * u_n) +
          (|μK_χ - μK_c| / μK_χ) * |e_c| :=
          add_le_add (mul_le_mul (hratio_le χ hχ) hS_diff (abs_nonneg _)
            (inv_nonneg.mpr hc_K.le)) le_rfl
      _ = ((L_K : ℝ) / c_K) * Z2 + (K 0 / c_K) * Z3 + C_num * u_n +
          (|μK_χ - μK_c| / μK_χ) * |e_c| := by
          dsimp [C_num, C_den]; field_simp [hc_K.ne']
  have hpt := abs_emp_sub_exp_point_le (L_K := L_K) (K0 := K 0) (Z2 := Z2) (Z3 := Z3)
    hℓ_pos hc_K hu_nn hu_le1 hC_den_nn hZ1_nn
    (hμK_sand χ hχ).1 hμK_ratio_le hμe_diff hec_diff he_c_bdd heχ_ec
  exact hpt.trans_eq (by dsimp [C_det]; ring)

/-- Master joint uniform functional concentration over `S_E × G_n n` for i.i.d. observations
`(X k, Y k)` and parameter-dependent response transforms `Φ n g_y`. -/
theorem isBigOAlmostCompletely_sSup_prod_empirical_sub
    {E Ω : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → E} {Y : ℕ → Ω → ℝ}
    (hX_meas : ∀ k, Measurable (X k)) (hY_meas : ∀ k, Measurable (Y k))
    (h_indep : iIndepFun (fun k ω ↦ (X k ω, Y k ω)) P)
    (h_id : ∀ k, IdentDistrib (fun ω ↦ (X k ω, Y k ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    {S_E : Set E} (hSE_ne : S_E.Nonempty) (hSE_tb : TotallyBounded S_E)
    {G_n : ℕ → Finset ℝ}
    {K : ℝ → ℝ} (hK : IsOneSidedKernel K)
    {ℓ ν₀ : ℝ → ℝ} {κ₁ κ₂ : ℝ} (hB1 : UniformSmallBallRegularity P (X 0) S_E ℓ ν₀ κ₁ κ₂)
    {h₀ h d_n : ℕ → ℝ} (hh₀_pos : ∀ n, 0 < h₀ n)
    (hh_pos : ∀ n, 0 < h n) (hh_tendsto : Tendsto h atTop (𝓝 0))
    {c_ell C_ell : ℝ} (hc_ell : 0 < c_ell)
    (h_ell_comp : ∀ᶠ n : ℕ in atTop, c_ell * ℓ (h₀ n) ≤ ℓ (h n) ∧ ℓ (h n) ≤ C_ell * ℓ (h₀ n))
    (hd_bds : ∀ᶠ n : ℕ in atTop, 0 < d_n n ∧ d_n n ≤ 1)
    (hent_prod : ∀ c : ℝ, 0 < c → ∃ lam : ℝ, 0 < lam ∧
      Summable (fun n : ℕ ↦ ((G_n n).card : ℝ) *
        Real.exp (kolmogorovEntropy S_E (Real.log n / n)) *
        Real.exp (-c * lam ^ 2 * kolmogorovEntropy S_E (Real.log n / n))))
    (hB3_bounds : ∀ᶠ n : ℕ in atTop,
      (Real.log n) ^ 2 / ((n : ℝ) * d_n n * ℓ (h₀ n)) <
        kolmogorovEntropy S_E (Real.log n / n) ∧
      kolmogorovEntropy S_E (Real.log n / n) <
        (n : ℝ) * d_n n * ℓ (h₀ n) / Real.log n)
    {Φ : ℕ → ℝ → ℝ → ℝ} (hΦ_meas : ∀ n, ∀ g_y ∈ G_n n, Measurable (Φ n g_y))
    {C_Φ1 M_Φ v_Φ : ℝ} (hC_Φ1 : 0 ≤ C_Φ1) (hM_Φ : 0 ≤ M_Φ) (hv_Φ : 0 < v_Φ)
    (hB2_first : ∀ᶠ n : ℕ in atTop, ∀ g_y ∈ G_n n,
      P[fun ω ↦ |Φ n g_y (Y 0 ω)| | MeasurableSpace.comap (X 0) inferInstance] ≤ᵐ[P]
        fun _ ↦ C_Φ1)
    (hB2_mom : ∀ᶠ n : ℕ in atTop, ∀ g_y ∈ G_n n, ∀ m : ℕ, 2 ≤ m →
      Integrable (fun ω ↦ |Φ n g_y (Y 0 ω)| ^ m) P ∧
      P[fun ω ↦ |Φ n g_y (Y 0 ω)| ^ m | MeasurableSpace.comap (X 0) inferInstance] ≤ᵐ[P]
        fun _ ↦ (m ! : ℝ) / 2 * (M_Φ / d_n n) ^ (m - 2) * (v_Φ / d_n n)) :
    IsBigOAlmostCompletely P
      (fun n ω ↦ (G_n n).fold max 0 (fun g_y ↦ sSup ((fun χ ↦
        |((n : ℝ) * ∫ ω', K (‖X 0 ω' - χ‖ / h n) ∂P)⁻¹ *
            (∑ k ∈ Finset.range n, Φ n g_y (Y k ω) * K (‖X k ω - χ‖ / h n)) -
          (∫ ω', Φ n g_y (Y 0 ω') * K (‖X 0 ω' - χ‖ / h n) ∂P) /
            (∫ ω', K (‖X 0 ω' - χ‖ / h n) ∂P)|) '' S_E)))
      (fun n ↦ Real.sqrt (kolmogorovEntropy S_E (Real.log n / n) /
        ((n : ℝ) * d_n n * ℓ (h₀ n)))) := by
  classical
  let Ψ : ℕ → ℝ := fun n ↦ kolmogorovEntropy S_E (Real.log n / n)
  let ε : ℕ → ℝ := fun n ↦ Real.log n / n
  let u : ℕ → ℝ := fun n ↦ Real.sqrt (Ψ n / ((n : ℝ) * d_n n * ℓ (h₀ n)))
  obtain ⟨hB1_ctrl, ⟨η_a, hη_a, C_ann, hC_ann, hann⟩, hB1_scale⟩ :=
    uniformSmallBallRegularity_iff.mp hB1
  obtain ⟨η_ℓ, hη_ℓ, M_ℓ, hM_ℓ, hlin_ℓ⟩ := hB1_ctrl.exists_linear_upper_bound
  obtain ⟨_, _, c_hi2, hc_hi2, η_2, hη_2, hscale2⟩ := hB1_scale 2 zero_lt_two
  obtain ⟨L_K, hLip⟩ := hK.lipschitzOnWith
  have hK0_pos : 0 < K 0 := hK.pos_zero
  have hK1_pos : 0 < K 1 := hK.2.2.1
  have hκ₁ : 0 < κ₁ := (uniformSmallBallControl_iff.mp hB1_ctrl).1
  have hκ₂ : 0 < κ₂ := hκ₁.trans_le (uniformSmallBallControl_iff.mp hB1_ctrl).2.1
  have hΨ_nn : ∀ n, 0 ≤ Ψ n := fun n ↦ kolmogorovEntropy_nonneg S_E (ε n)
  have hℓ₀_pos : ∀ n, 0 < ℓ (h₀ n) := fun n ↦ hB1_ctrl.ell_pos hSE_ne (hh₀_pos n)
  have hℓ_pos : ∀ n, 0 < ℓ (h n) := fun n ↦ hB1_ctrl.ell_pos hSE_ne (hh_pos n)
  have h_ratio : Tendsto (fun n ↦ Ψ n / ((n : ℝ) * d_n n * ℓ (h₀ n))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)) ?_ ?_
    · filter_upwards [hd_bds, eventually_ge_atTop (1 : ℕ)] with n ⟨hd_pos, _⟩ hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      exact div_nonneg (hΨ_nn n) (by positivity [hℓ₀_pos n])
    · filter_upwards [hB3_bounds, hd_bds, eventually_ge_atTop (3 : ℕ)] with
        n ⟨_, hup⟩ ⟨hd_pos, _⟩ hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have hden_pos : 0 < (n : ℝ) * d_n n * ℓ (h₀ n) := by positivity [hℓ₀_pos n]
      rw [div_le_iff₀ hden_pos]
      calc Ψ n ≤ (n : ℝ) * d_n n * ℓ (h₀ n) / Real.log n := hup.le
        _ = (Real.log n)⁻¹ * ((n : ℝ) * d_n n * ℓ (h₀ n)) := by ring
  have hu_tendsto : Tendsto u atTop (𝓝 0) :=
    (Real.continuous_sqrt.tendsto' 0 0 Real.sqrt_zero).comp h_ratio
  have hε_div_h_le_u : ∀ᶠ n : ℕ in atTop, ε n / h n ≤ (M_ℓ / c_ell) * u n := by
    filter_upwards [hB3_bounds, hd_bds, h_ell_comp,
      eventually_atTop.mpr (Metric.tendsto_atTop.mp hh_tendsto η_ℓ hη_ℓ),
      eventually_ge_atTop (Nat.ceil (Real.exp 1) + 3)] with
      n ⟨hlo, _⟩ ⟨hd_pos, hd_le1⟩ ⟨hc_lo, _⟩ hh_small hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hlog_ge1 : 1 ≤ Real.log n := by
      rw [Real.le_log_iff_exp_le hn_pos]
      have hceil : (Nat.ceil (Real.exp 1) : ℝ) ≤ n := by exact_mod_cast (by omega)
      exact (Nat.le_ceil (Real.exp 1)).trans hceil
    have hlog_pos : 0 < Real.log n := zero_lt_one.trans_le hlog_ge1
    have hhh_Ioo : h n ∈ Set.Ioo (0 : ℝ) η_ℓ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (hh_pos n)] at hh_small; exact ⟨hh_pos n, hh_small⟩
    have h1 : ε n / h n ≤ M_ℓ * (Real.log n / ((n : ℝ) * ℓ (h n))) := by
      dsimp [ε]
      rw [div_div, ← mul_div_assoc,
        div_le_div_iff₀ (mul_pos hn_pos (hh_pos n)) (mul_pos hn_pos (hℓ_pos n))]
      have hlin := hlin_ℓ (h n) hhh_Ioo; nlinarith [mul_pos hn_pos hlog_pos]
    have h2 : Real.log n / ((n : ℝ) * ℓ (h n)) ≤
        (1 / c_ell) * (Real.log n / ((n : ℝ) * d_n n * ℓ (h₀ n))) := by
      rw [one_div, inv_mul_eq_div, div_div,
        div_le_div_iff₀ (mul_pos hn_pos (hℓ_pos n)) (by positivity [hℓ₀_pos n])]
      have hd_mul : (n : ℝ) * d_n n * ℓ (h₀ n) ≤ (n : ℝ) * ℓ (h₀ n) :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd_le1 hn_pos.le)
          (hℓ₀_pos n).le).trans_eq (by ring)
      have hc1 : (n : ℝ) * d_n n * ℓ (h₀ n) * c_ell ≤ (n : ℝ) * ℓ (h n) :=
        calc (n : ℝ) * d_n n * ℓ (h₀ n) * c_ell
            ≤ (n : ℝ) * ℓ (h₀ n) * c_ell := mul_le_mul_of_nonneg_right hd_mul hc_ell.le
          _ = (n : ℝ) * (c_ell * ℓ (h₀ n)) := by ring
          _ ≤ (n : ℝ) * ℓ (h n) := mul_le_mul_of_nonneg_left hc_lo hn_pos.le
      exact mul_le_mul_of_nonneg_left hc1 hlog_pos.le
    set D : ℝ := (n : ℝ) * d_n n * ℓ (h₀ n)
    have hD_pos : 0 < D := by dsimp [D]; positivity [hℓ₀_pos n]
    set q : ℝ := Real.log n / D
    have hq_le_u : q ≤ u n := by
      have hq2 : q ^ 2 ≤ Ψ n / D := by
        calc q ^ 2 = ((Real.log n) ^ 2 / D) / D := by dsimp [q]; ring
          _ ≤ Ψ n / D := div_le_div_of_nonneg_right hlo.le hD_pos.le
      calc q = Real.sqrt (q ^ 2) := (Real.sqrt_sq (div_nonneg hlog_pos.le hD_pos.le)).symm
        _ ≤ Real.sqrt (Ψ n / D) := Real.sqrt_le_sqrt hq2
        _ = u n := rfl
    calc ε n / h n ≤ M_ℓ * (Real.log n / ((n : ℝ) * ℓ (h n))) := h1
      _ ≤ M_ℓ * ((1 / c_ell) * q) := mul_le_mul_of_nonneg_left h2 hM_ℓ.le
      _ ≤ M_ℓ * ((1 / c_ell) * u n) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq_le_u (by positivity)) hM_ℓ.le
      _ = (M_ℓ / c_ell) * u n := by ring
  have net_exists : ∀ n : ℕ, ∃ C_n : Finset E, (↑C_n : Set E) ⊆ S_E ∧
      (0 < ε n → ∀ χ ∈ S_E, ∃ c ∈ C_n, dist χ c ≤ ε n) ∧
      C_n.Nonempty ∧ (C_n.card : ℝ) ≤ Real.exp (Ψ n) := fun n ↦ by
    by_cases hεn : 0 < ε n
    · obtain ⟨C_n, hsub, hcov, hne, _, hcard⟩ :=
        exists_finset_cover_card_le_exp_kolmogorovEntropy hSE_tb hSE_ne hεn
      exact ⟨C_n, hsub, fun _ ↦ hcov, hne, hcard⟩
    · obtain ⟨x₀, hx₀⟩ := hSE_ne
      exact ⟨{x₀}, by simp [hx₀], fun h ↦ absurd h hεn, ⟨x₀, Finset.mem_singleton_self x₀⟩, by
        simp only [Finset.card_singleton, Nat.cast_one]; exact Real.one_le_exp (hΨ_nn n)⟩
  let C_net : ℕ → Finset E := fun n ↦ Classical.choose (net_exists n)
  have hC_sub : ∀ n, (↑(C_net n) : Set E) ⊆ S_E := fun n ↦ (Classical.choose_spec (net_exists n)).1
  have hC_cov : ∀ n, 0 < ε n → ∀ χ ∈ S_E, ∃ c ∈ C_net n, dist χ c ≤ ε n :=
    fun n ↦ (Classical.choose_spec (net_exists n)).2.1
  have hC_card : ∀ n, ((C_net n).card : ℝ) ≤ Real.exp (Ψ n) :=
    fun n ↦ (Classical.choose_spec (net_exists n)).2.2.2
  let I_n : ℕ → Finset (E × ℝ) := fun n ↦ (C_net n) ×ˢ (G_n n)
  have hent_I : ∀ c : ℝ, 0 < c → ∃ lam : ℝ, 0 < lam ∧
      Summable (fun n ↦ ((I_n n).card : ℝ) * Real.exp (-c * lam ^ 2 * Ψ n)) := fun c hc ↦ by
    obtain ⟨lam, hlam, hsum⟩ := hent_prod c hc
    refine ⟨lam, hlam, Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hsum⟩
    have hcard : ((I_n n).card : ℝ) ≤ ((G_n n).card : ℝ) * Real.exp (Ψ n) := by
      dsimp [I_n]; rw [Finset.card_product, Nat.cast_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (hC_card n) (Nat.cast_nonneg _)
    calc ((I_n n).card : ℝ) * Real.exp (-c * lam ^ 2 * Ψ n)
        ≤ (((G_n n).card : ℝ) * Real.exp (Ψ n)) * Real.exp (-c * lam ^ 2 * Ψ n) :=
          mul_le_mul_of_nonneg_right hcard (Real.exp_nonneg _)
      _ = ((G_n n).card : ℝ) * Real.exp (Ψ n) * Real.exp (-c * lam ^ 2 * Ψ n) := by ring
  let ε' : ℕ → ℝ := fun n ↦ min (max 0 (ε n)) (h n / 2)
  have hε'_nn : ∀ n, 0 ≤ ε' n := fun n ↦ le_min (le_max_left _ _) (by linarith [hh_pos n])
  have hε'_le_half : ∀ n, ε' n ≤ h n / 2 := fun n ↦ min_le_right _ _
  have hε'_eq : ∀ᶠ n : ℕ in atTop, ε' n = ε n := by
    have ht : Tendsto (fun n ↦ (M_ℓ / c_ell) * u n) atTop (𝓝 0) := by
      simpa [mul_zero] using hu_tendsto.const_mul (M_ℓ / c_ell)
    filter_upwards [hε_div_h_le_u, ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      eventually_ge_atTop (3 : ℕ)] with n hdiv hs hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hεn_pos : 0 < ε n := div_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < n))) hn_pos
    have hεn_le : ε n ≤ h n / 2 := by
      have h1 : ε n / h n ≤ 1 / 2 := hdiv.trans hs.le
      rw [div_le_div_iff₀ (hh_pos n) (by norm_num)] at h1; linarith
    dsimp [ε']; rw [max_eq_right hεn_pos.le, min_eq_left hεn_le]
  let h_rates : ∀ᶠ n : ℕ in atTop, 0 < d_n n ∧ 0 ≤ Ψ n := by
    filter_upwards [hd_bds] with n ⟨hd, _⟩; exact ⟨hd, hΨ_nn n⟩
  let fold1 : ℕ → Ω → ℝ := fun n ω ↦ (I_n n).fold max 0 (fun r ↦
    |((n : ℝ) * ℓ (h n))⁻¹ * ∑ k ∈ Finset.range n,
      (Φ n r.2 (Y k ω) * K (‖X k ω - r.1‖ / h n) -
        ∫ ω', Φ n r.2 (Y 0 ω') * K (‖X 0 ω' - r.1‖ / h n) ∂P)|)
  let fold2 : ℕ → Ω → ℝ := fun n ω ↦ (I_n n).fold max 0 (fun r ↦
    |((n : ℝ) * ℓ (h n))⁻¹ * ∑ k ∈ Finset.range n,
      (|Φ n r.2 (Y k ω)| * (Set.Iic (h n + ε' n)).indicator 1 ‖X k ω - r.1‖ -
        ∫ ω', |Φ n r.2 (Y 0 ω')| * (Set.Iic (h n + ε' n)).indicator 1 ‖X 0 ω' - r.1‖ ∂P)|)
  let fold3 : ℕ → Ω → ℝ := fun n ω ↦ (I_n n).fold max 0 (fun r ↦
    |((n : ℝ) * ℓ (h n))⁻¹ * ∑ k ∈ Finset.range n,
      (|Φ n r.2 (Y k ω)| * (Set.Ioc (h n - ε' n) (h n + ε' n)).indicator 1 ‖X k ω - r.1‖ -
        ∫ ω', |Φ n r.2 (Y 0 ω')| *
          (Set.Ioc (h n - ε' n) (h n + ε' n)).indicator 1 ‖X 0 ω' - r.1‖ ∂P)|)
  have hZ1 : IsBigOAlmostCompletely P fold1 u := by
    dsimp [fold1]
    exact isBigOAlmostCompletely_finset_net_kernel_prod hX_meas hY_meas h_indep h_id hSE_ne
      hB1 hh₀_pos hh_pos hh_tendsto hc_ell h_ell_comp h_rates h_ratio
      (center := fun _ r ↦ r.1) (fun n r hr ↦ hC_sub n (Finset.mem_product.mp hr).1) hent_I
      (Φ := fun n r ↦ Φ n r.2) (fun n r hr ↦ hΦ_meas n r.2 (Finset.mem_product.mp hr).2)
      hM_Φ hv_Φ (by
        filter_upwards [hB2_mom] with n hm
        intro r hr m hm2
        exact hm r.2 (Finset.mem_product.mp hr).2 m hm2)
      (W := fun n r x ↦ K (‖x - r.1‖ / h n))
      (fun n _ _ ↦ hK.measurable.comp (((continuous_sub_right _).norm.measurable).div_const _))
      hK0_pos (fun n r _ x ↦ ⟨hK.nonneg _, by
        by_cases hx : ‖x - r.1‖ ∈ Set.Iic (2 * h n)
        · rw [Set.indicator_of_mem hx, Pi.one_apply, mul_one]; exact hK.le_zero _
        · have hgt : ‖x - r.1‖ / h n ∉ Set.Icc (0 : ℝ) 1 := fun hm ↦ by
            change ¬ ‖x - r.1‖ ≤ 2 * h n at hx; linarith [(div_le_one (hh_pos n)).mp hm.2, hh_pos n]
          rw [hK.1 _ hgt]
          exact mul_nonneg hK0_pos.le (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)⟩)
  have hZ_ind : ∀ (W : ℕ → E × ℝ → E → ℝ), (∀ n, ∀ r ∈ I_n n, Measurable (W n r)) →
      (∀ n, ∀ r ∈ I_n n, ∀ x,
        0 ≤ W n r x ∧ W n r x ≤ 1 * (Set.Iic (2 * h n)).indicator 1 ‖x - r.1‖) →
      IsBigOAlmostCompletely P (fun n ω ↦ (I_n n).fold max 0 (fun r ↦
        |((n : ℝ) * ℓ (h n))⁻¹ * ∑ k ∈ Finset.range n,
          (|Φ n r.2 (Y k ω)| * W n r (X k ω) -
            ∫ ω', |Φ n r.2 (Y 0 ω')| * W n r (X 0 ω') ∂P)|)) u := fun W hWm hWb ↦
    isBigOAlmostCompletely_finset_net_kernel_prod hX_meas hY_meas h_indep h_id hSE_ne
      hB1 hh₀_pos hh_pos hh_tendsto hc_ell h_ell_comp h_rates h_ratio
      (center := fun _ r ↦ r.1) (fun n r hr ↦ hC_sub n (Finset.mem_product.mp hr).1) hent_I
      (Φ := fun n r y ↦ |Φ n r.2 y|)
      (fun n r hr ↦ continuous_abs.measurable.comp (hΦ_meas n r.2 (Finset.mem_product.mp hr).2))
      hM_Φ hv_Φ (by
        filter_upwards [hB2_mom] with n hm
        intro r hr m hm2
        simpa only [abs_abs] using hm r.2 (Finset.mem_product.mp hr).2 m hm2)
      hWm zero_lt_one hWb
  have hZ2 : IsBigOAlmostCompletely P fold2 u := hZ_ind
    (fun n r x ↦ (Set.Iic (h n + ε' n)).indicator 1 ‖x - r.1‖)
    (fun n _ _ ↦ (measurable_const.indicator measurableSet_Iic).comp
      ((continuous_sub_right _).norm.measurable))
    (fun n r _ x ↦ ⟨Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _, by
      rw [one_mul]; by_cases hx : ‖x - r.1‖ ≤ h n + ε' n
      · have hx2 : ‖x - r.1‖ ∈ Set.Iic (2 * h n) := by
          change ‖x - r.1‖ ≤ 2 * h n; linarith [hε'_le_half n, hh_pos n]
        rw [Set.indicator_of_mem (show ‖x - r.1‖ ∈ Set.Iic (h n + ε' n) from hx),
          Set.indicator_of_mem hx2]
      · rw [Set.indicator_of_notMem (show ‖x - r.1‖ ∉ Set.Iic (h n + ε' n) from hx)]
        exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _⟩)
  have hZ3 : IsBigOAlmostCompletely P fold3 u := hZ_ind
    (fun n r x ↦ (Set.Ioc (h n - ε' n) (h n + ε' n)).indicator 1 ‖x - r.1‖)
    (fun n _ _ ↦ (measurable_const.indicator measurableSet_Ioc).comp
      ((continuous_sub_right _).norm.measurable))
    (fun n r _ x ↦ ⟨Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _, by
      rw [one_mul]; by_cases hx : ‖x - r.1‖ ∈ Set.Ioc (h n - ε' n) (h n + ε' n)
      · have hx2 : ‖x - r.1‖ ∈ Set.Iic (2 * h n) := by
          change ‖x - r.1‖ ≤ 2 * h n; linarith [hx.2, hε'_le_half n, hh_pos n]
        rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx2]
      · rw [Set.indicator_of_notMem hx]; exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _⟩)
  let c_K : ℝ := κ₁ * K 1
  have hc_K : 0 < c_K := mul_pos hκ₁ hK1_pos
  let C_den : ℝ := ((L_K : ℝ) * κ₂ * c_hi2 + K 0 * C_ann) * (M_ℓ / c_ell) / c_K
  let C_num : ℝ := C_Φ1 * C_den
  have hC_den_nn : 0 ≤ C_den := by dsimp [C_den]; positivity [hK0_pos]
  have hC_num_nn : 0 ≤ C_num := by dsimp [C_num]; positivity
  let C_det : ℝ := 2 * C_num + 2 * C_den * C_Φ1
  have hC_det_nn : 0 ≤ C_det := by dsimp [C_det]; positivity
  let W_tot : ℕ → Ω → ℝ := fun n ω ↦ C_det * u n +
    ((c_K⁻¹ + C_den * c_K⁻¹) * fold1 n ω + ((L_K : ℝ) / c_K) * fold2 n ω + (K 0 / c_K) * fold3 n ω)
  have hu_nn : ∀ᶠ n : ℕ in atTop, 0 ≤ u n := Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _
  have hW_tot_bigO : IsBigOAlmostCompletely P W_tot u :=
    (IsBigOAlmostCompletely.of_eventually_le hC_det_nn hu_nn (Eventually.of_forall fun n _ ↦ by
      rw [abs_of_nonneg (mul_nonneg hC_det_nn (Real.sqrt_nonneg _))])).add
      (((hZ1.const_mul hu_nn (c_K⁻¹ + C_den * c_K⁻¹)).add
        (hZ2.const_mul hu_nn ((L_K : ℝ) / c_K))).add (hZ3.const_mul hu_nn (K 0 / c_K)))
  have hMℓ_u_small : ∀ᶠ n : ℕ in atTop, (M_ℓ / c_ell) * u n ≤ 1 := by
    have ht : Tendsto (fun n ↦ (M_ℓ / c_ell) * u n) atTop (𝓝 0) := by
      simpa [mul_zero] using hu_tendsto.const_mul (M_ℓ / c_ell)
    exact (ht.eventually (gt_mem_nhds zero_lt_one)).mono fun _ hn ↦ hn.le
  have hu_le1_ev : ∀ᶠ n : ℕ in atTop, u n ≤ 1 :=
    (hu_tendsto.eventually (gt_mem_nhds zero_lt_one)).mono fun _ hn ↦ hn.le
  refine hW_tot_bigO.mono_abs ?_
  filter_upwards [hB2_first, hB2_mom, hε'_eq, hε_div_h_le_u, hMℓ_u_small, hu_le1_ev,
    eventually_atTop.mpr (Metric.tendsto_atTop.mp hh_tendsto η_a hη_a),
    eventually_atTop.mpr (Metric.tendsto_atTop.mp hh_tendsto η_2 hη_2),
    eventually_ge_atTop (3 : ℕ)] with n hB2_1 hB2_m hε'_n hdiv_n hMℓ1 hu1 hha hh2 hn3 ω
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hεn_pos : 0 < ε n := div_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < n))) hn_pos
  have hh_a : h n ∈ Set.Ioo (0 : ℝ) η_a := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (hh_pos n)] at hha; exact ⟨hh_pos n, hha⟩
  have hh_2 : h n ∈ Set.Ioo (0 : ℝ) η_2 := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (hh_pos n)] at hh2; exact ⟨hh_pos n, hh2⟩
  have hW_nonneg : 0 ≤ W_tot n ω := by
    have := fold_max_zero_nonneg' (I_n n) (fun r ↦ |((n : ℝ) * ℓ (h n))⁻¹ * ∑ k ∈ Finset.range n,
      (Φ n r.2 (Y k ω) * K (‖X k ω - r.1‖ / h n) -
        ∫ ω', Φ n r.2 (Y 0 ω') * K (‖X 0 ω' - r.1‖ / h n) ∂P)|)
    have := fold_max_zero_nonneg' (I_n n) (fun r ↦ |((n : ℝ) * ℓ (h n))⁻¹ * ∑ k ∈ Finset.range n,
      (|Φ n r.2 (Y k ω)| * (Set.Iic (h n + ε' n)).indicator 1 ‖X k ω - r.1‖ -
        ∫ ω', |Φ n r.2 (Y 0 ω')| * (Set.Iic (h n + ε' n)).indicator 1 ‖X 0 ω' - r.1‖ ∂P)|)
    have := fold_max_zero_nonneg' (I_n n) (fun r ↦ |((n : ℝ) * ℓ (h n))⁻¹ * ∑ k ∈ Finset.range n,
      (|Φ n r.2 (Y k ω)| * (Set.Ioc (h n - ε' n) (h n + ε' n)).indicator 1 ‖X k ω - r.1‖ -
        ∫ ω', |Φ n r.2 (Y 0 ω')| *
          (Set.Ioc (h n - ε' n) (h n + ε' n)).indicator 1 ‖X 0 ω' - r.1‖ ∂P)|)
    dsimp [W_tot, fold1, fold2, fold3]
    positivity [Real.sqrt_nonneg (Ψ n / ((n : ℝ) * d_n n * ℓ (h₀ n)))]
  rw [abs_of_nonneg hW_nonneg, abs_of_nonneg (fold_max_zero_nonneg' _ _)]
  refine fold_max_zero_le (G_n n) _ hW_nonneg fun g_y hg_y ↦ csSup_le (hSE_ne.image _) ?_
  rintro _ ⟨χ, hχ, rfl⟩
  obtain ⟨c, hc_mem, hdist⟩ := hC_cov n hεn_pos χ hχ
  rw [dist_eq_norm] at hdist
  have hΦ_abs_int : Integrable (fun ω' ↦ |Φ n g_y (Y 0 ω')|) P :=
    integrable_abs_of_integrable_abs_sq
      ((hΦ_meas n g_y hg_y).comp_aemeasurable (hY_meas 0).aemeasurable)
      (hB2_m g_y hg_y 2 le_rfl).1
  exact empirical_point_sub_net_le (hX_meas 0) (hY_meas 0) hK hLip hB1_ctrl hc_hi2 hC_ann
    hM_ℓ.le hc_ell (hh_pos n) (hε'_nn n) (hε'_le_half n) (Real.sqrt_nonneg _) hu1
    (by rw [hε'_n]; exact hdiv_n) (by rw [hε'_n]; exact hdiv_n.trans hMℓ1)
    (hℓ_pos n) (hscale2 (h n) hh_2).2
    (fun c' hc' δ hδ0 hδh ↦ hann c' hc' (h n) hh_a δ ⟨hδ0, hδh⟩)
    (hΦ_meas n g_y hg_y) hΦ_abs_int hC_Φ1 (hB2_1 g_y hg_y)
    (r := (c, g_y)) (Finset.mem_product.mpr ⟨hc_mem, hg_y⟩)
    (Φ_g := fun r' ↦ Φ n r'.2) (center_g := fun r' ↦ r'.1)
    hχ (hC_sub n hc_mem) (hε'_n.symm ▸ hdist) rfl rfl hn_pos ω

/-- Specialization of `isBigOAlmostCompletely_sSup_prod_empirical_sub` to a singleton `y`-grid
`G_n = {0}` for fixed-`y` uniform functional concentration over `S_E`. -/
theorem isBigOAlmostCompletely_sSup_empirical_sub
    {E Ω : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → E} {Y : ℕ → Ω → ℝ}
    (hX_meas : ∀ k, Measurable (X k)) (hY_meas : ∀ k, Measurable (Y k))
    (h_indep : iIndepFun (fun k ω ↦ (X k ω, Y k ω)) P)
    (h_id : ∀ k, IdentDistrib (fun ω ↦ (X k ω, Y k ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    {S_E : Set E} (hSE_ne : S_E.Nonempty) (hSE_tb : TotallyBounded S_E)
    {K : ℝ → ℝ} (hK : IsOneSidedKernel K)
    {ℓ ν₀ : ℝ → ℝ} {κ₁ κ₂ : ℝ} (hB1 : UniformSmallBallRegularity P (X 0) S_E ℓ ν₀ κ₁ κ₂)
    {h₀ h d_n : ℕ → ℝ} (hh₀_pos : ∀ n, 0 < h₀ n)
    (hh_pos : ∀ n, 0 < h n) (hh_tendsto : Tendsto h atTop (𝓝 0))
    {c_ell C_ell : ℝ} (hc_ell : 0 < c_ell)
    (h_ell_comp : ∀ᶠ n : ℕ in atTop, c_ell * ℓ (h₀ n) ≤ ℓ (h n) ∧ ℓ (h n) ≤ C_ell * ℓ (h₀ n))
    (hd_bds : ∀ᶠ n : ℕ in atTop, 0 < d_n n ∧ d_n n ≤ 1)
    {β : ℝ} (hβ : 1 < β)
    (hB3_sum : Summable (fun n : ℕ ↦ Real.exp ((1 - β) * kolmogorovEntropy S_E (Real.log n / n))))
    (hB3_bounds : ∀ᶠ n : ℕ in atTop,
      (Real.log n) ^ 2 / ((n : ℝ) * d_n n * ℓ (h₀ n)) <
        kolmogorovEntropy S_E (Real.log n / n) ∧
      kolmogorovEntropy S_E (Real.log n / n) <
        (n : ℝ) * d_n n * ℓ (h₀ n) / Real.log n)
    {Φ : ℕ → ℝ → ℝ} (hΦ_meas : ∀ n, Measurable (Φ n))
    {C_Φ1 M_Φ v_Φ : ℝ} (hC_Φ1 : 0 ≤ C_Φ1) (hM_Φ : 0 ≤ M_Φ) (hv_Φ : 0 < v_Φ)
    (hB2_first : ∀ᶠ n : ℕ in atTop,
      P[fun ω ↦ |Φ n (Y 0 ω)| | MeasurableSpace.comap (X 0) inferInstance] ≤ᵐ[P]
        fun _ ↦ C_Φ1)
    (hB2_mom : ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, 2 ≤ m →
      Integrable (fun ω ↦ |Φ n (Y 0 ω)| ^ m) P ∧
      P[fun ω ↦ |Φ n (Y 0 ω)| ^ m | MeasurableSpace.comap (X 0) inferInstance] ≤ᵐ[P]
        fun _ ↦ (m ! : ℝ) / 2 * (M_Φ / d_n n) ^ (m - 2) * (v_Φ / d_n n)) :
    IsBigOAlmostCompletely P
      (fun n ω ↦ sSup ((fun χ ↦
        |((n : ℝ) * ∫ ω', K (‖X 0 ω' - χ‖ / h n) ∂P)⁻¹ *
            (∑ k ∈ Finset.range n, Φ n (Y k ω) * K (‖X k ω - χ‖ / h n)) -
          (∫ ω', Φ n (Y 0 ω') * K (‖X 0 ω' - χ‖ / h n) ∂P) /
            (∫ ω', K (‖X 0 ω' - χ‖ / h n) ∂P)|) '' S_E))
      (fun n ↦ Real.sqrt (kolmogorovEntropy S_E (Real.log n / n) /
        ((n : ℝ) * d_n n * ℓ (h₀ n)))) := by
  have hprod := isBigOAlmostCompletely_sSup_prod_empirical_sub hX_meas hY_meas h_indep h_id
    hSE_ne hSE_tb (G_n := fun _ ↦ {(0 : ℝ)})
    hK hB1 hh₀_pos hh_pos hh_tendsto hc_ell h_ell_comp hd_bds
    (fun c hc ↦ by
      obtain ⟨_, lam, hlam, hsum⟩ := summable_exp_entropy_of_B3 hβ
        (Eventually.of_forall fun n ↦ kolmogorovEntropy_nonneg S_E (Real.log n / n)) hB3_sum hc
      refine ⟨lam, hlam, hsum.congr fun n ↦ ?_⟩
      simp)
    hB3_bounds (Φ := fun n _ ↦ Φ n) (fun n _ _ ↦ hΦ_meas n) hC_Φ1 hM_Φ hv_Φ
    (by filter_upwards [hB2_first] with n h; intro _ _; exact h)
    (by filter_upwards [hB2_mom] with n h; intro _ _ m hm; exact h m hm)
  refine hprod.mono_abs ?_
  obtain ⟨χ₀, hχ₀⟩ := hSE_ne
  filter_upwards with n ω
  simp only [Finset.fold_singleton]
  set s := sSup ((fun χ ↦
    |((n : ℝ) * ∫ ω', K (‖X 0 ω' - χ‖ / h n) ∂P)⁻¹ *
        (∑ k ∈ Finset.range n, Φ n (Y k ω) * K (‖X k ω - χ‖ / h n)) -
      (∫ ω', Φ n (Y 0 ω') * K (‖X 0 ω' - χ‖ / h n) ∂P) /
        (∫ ω', K (‖X 0 ω' - χ‖ / h n) ∂P)|) '' S_E)
  have hs_nn : 0 ≤ s := by
    by_cases hbdd : BddAbove ((fun χ ↦
      |((n : ℝ) * ∫ ω', K (‖X 0 ω' - χ‖ / h n) ∂P)⁻¹ *
          (∑ k ∈ Finset.range n, Φ n (Y k ω) * K (‖X k ω - χ‖ / h n)) -
        (∫ ω', Φ n (Y 0 ω') * K (‖X 0 ω' - χ‖ / h n) ∂P) /
          (∫ ω', K (‖X 0 ω' - χ‖ / h n) ∂P)|) '' S_E)
    · exact (abs_nonneg _).trans (le_csSup hbdd (Set.mem_image_of_mem _ hχ₀))
    · exact (Real.sSup_of_not_bddAbove hbdd).ge
  rw [abs_of_nonneg hs_nn, abs_of_nonneg (le_max_of_le_left hs_nn)]
  exact le_max_left s 0

end EmpiricalConcentration

end Papers.arxiv_2511_16389
