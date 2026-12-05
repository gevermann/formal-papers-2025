module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangyu Zhang, Sara Algeri, "A New Class of
   Asymptotically Distribution-Free Smooth Tests", arXiv:2508.01973,
   https://arxiv.org/abs/2508.01973. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.EmpiricalProcess.Basic

/-!
# Smooth Alternative Models, Expansion Coefficients, and Function-Parametric Empirical Processes

Foundational definitions and exact finite-sample properties for smooth goodness-of-fit testing
(Sections 1–2 of Xiangyu Zhang and Sara Algeri, *A New Class of Asymptotically Distribution-Free
Smooth Tests*, `arXiv:2508.01973`): Barton's additive smooth alternative density expansion,
orthogonal expansion coefficients, the composite smooth null hypothesis, Barton's first-order
nonnegativity bounds, and the function-parametric and classical empirical processes together with
their exact finite-sample first and second moments.

## Main declarations

- `Papers.arxiv_2508_01973.smoothAltDensity`,
  `Papers.arxiv_2508_01973.integral_smoothAltDensity_eq_one`,
  `Papers.arxiv_2508_01973.smoothCoeff`,
  `Papers.arxiv_2508_01973.smoothCoeff_eq_integral_density_ratio`,
  `Papers.arxiv_2508_01973.smoothCoeff_smoothAlt`, `Papers.arxiv_2508_01973.IsSmoothNull`,
  `Papers.arxiv_2508_01973.isSmoothNull_of_eq_null`: smooth alternative density, mass
  conservation, orthogonal expansion coefficient recovery, and composite smooth null hypothesis.
- `Papers.arxiv_2508_01973.barton_first_order_nonneg_of_abs_le`,
  `Papers.arxiv_2508_01973.barton_first_order_nonneg_of_abs_lt_inv_three`: sharp and strict
  first-order shifted Legendre nonnegativity bounds.
- `Papers.arxiv_2508_01973.funcEmpiricalProcess`,
  `Papers.arxiv_2508_01973.classicalEmpiricalProcess`,
  `Papers.arxiv_2508_01973.funcEmpiricalProcess_eq_empiricalProcessOfFintype`,
  `Papers.arxiv_2508_01973.funcEmpiricalProcess_indicator_Iic`,
  `Papers.arxiv_2508_01973.integral_funcEmpiricalProcess_eq_zero`,
  `Papers.arxiv_2508_01973.integral_mul_funcEmpiricalProcess`: function-parametric and classical
  empirical processes, `ProbabilityTheory.empiricalProcessOfFintype` bridge, and exact moments.

## Source correspondence

Source: `main.tex` (`arXiv:2508.01973`):

- `\label{sec:1}`, `\eqref{eqn:alter}`: `smoothAltDensity`, `smoothAltDensity_def`,
  `smoothAltDensity_zero_theta`, `smoothAltDensity_zero_order`,
  `barton_first_order_nonneg_of_abs_le`, `barton_first_order_nonneg_of_abs_lt_inv_three`,
  `integral_smoothAltDensity_eq_one`, `smoothCoeff`, `smoothCoeff_def`, `smoothCoeff_zero_fun`,
  `smoothCoeff_const_mul`, `smoothCoeff_add`, `integrable_mul_density_ratio_iff`,
  `smoothCoeff_eq_integral_density_ratio`, `smoothCoeff_smoothAlt`.
- `\eqref{eqn:h0h1}`: `IsSmoothNull`, `isSmoothNull_def`, `isSmoothNull_iff`,
  `isSmoothNull_of_eq_null`.
- `\label{sec:2}`, `\eqref{eqn:2dv}`: `funcEmpiricalProcess`, `funcEmpiricalProcess_def`,
  `funcEmpiricalProcess_zero_samples`, `funcEmpiricalProcess_zero_fun`,
  `funcEmpiricalProcess_eq_empiricalProcessOfFintype`, `funcEmpiricalProcess_const`,
  `funcEmpiricalProcess_add`, `funcEmpiricalProcess_neg`, `funcEmpiricalProcess_sub`,
  `funcEmpiricalProcess_const_mul`, `funcEmpiricalProcess_sum`, `classicalEmpiricalProcess`,
  `classicalEmpiricalProcess_def`, `funcEmpiricalProcess_indicator_Iic`,
  `integral_funcEmpiricalProcess_eq_zero`, `integral_mul_funcEmpiricalProcess`,
  `integral_mul_funcEmpiricalProcess_of_integral_eq_zero`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_01973

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### Section 1: Smooth Alternative Model, Expansion Coefficients, and Smooth Null -/

section SmoothAlternativePlain
variable {𝒳 : Type*}

/-- Barton's order-$m$ additive smooth alternative density
$g(x)(1 + \sum_{j=0}^{m-1} \theta_j h_j(x))$. -/
def smoothAltDensity {m : ℕ} (g : 𝒳 → ℝ) (θ : Fin m → ℝ) (h : Fin m → 𝒳 → ℝ) (x : 𝒳) : ℝ :=
  g x * (1 + ∑ j : Fin m, θ j * h j x)

lemma smoothAltDensity_def {m : ℕ} (g : 𝒳 → ℝ) (θ : Fin m → ℝ) (h : Fin m → 𝒳 → ℝ) (x : 𝒳) :
    smoothAltDensity g θ h x = g x * (1 + ∑ j : Fin m, θ j * h j x) := rfl

@[simp, grind =] theorem smoothAltDensity_zero_theta {m : ℕ} (g : 𝒳 → ℝ) (h : Fin m → 𝒳 → ℝ)
    (x : 𝒳) : smoothAltDensity g 0 h x = g x := by simp [smoothAltDensity_def]

@[simp, grind =] theorem smoothAltDensity_zero_order (g : 𝒳 → ℝ) (θ : Fin 0 → ℝ)
    (h : Fin 0 → 𝒳 → ℝ) (x : 𝒳) : smoothAltDensity g θ h x = g x := by simp [smoothAltDensity_def]

/-- Sharp nonnegativity bound for the first-order shifted Legendre perturbation when
$0 \le g(x)$, $F(x) \in [0, 1]$, and $|\theta_1| \le 1 / \sqrt{3}$. -/
theorem barton_first_order_nonneg_of_abs_le {g F : 𝒳 → ℝ} {θ₁ : ℝ} {x : 𝒳}
    (hg : 0 ≤ g x) (hF : F x ∈ Set.Icc (0 : ℝ) 1) (hθ : |θ₁| ≤ 1 / Real.sqrt 3) :
    0 ≤ g x * (1 + θ₁ * (Real.sqrt 12 * (F x - 1 / 2))) := by
  refine mul_nonneg hg ?_
  have hsqrt12 : Real.sqrt 12 = 2 * Real.sqrt 3 := by
    rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity)]
  have hF_abs : |F x - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hF.1], by linarith [hF.2]⟩
  have hs3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hprod : |θ₁ * (Real.sqrt 12 * (F x - 1 / 2))| ≤ 1 := by
    rw [hsqrt12, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.sqrt 3)]
    calc |θ₁| * (2 * Real.sqrt 3 * |F x - 1 / 2|)
      _ ≤ (1 / Real.sqrt 3) * (2 * Real.sqrt 3 * (1 / 2)) :=
        mul_le_mul hθ (mul_le_mul_of_nonneg_left hF_abs (by positivity))
          (by positivity) (by positivity)
      _ = 1 := by field_simp [hs3.ne']
  linarith [(abs_le.mp hprod).1]

/-- Barton's sufficiency bound when $0 \le g(x)$, $F(x) \in [0, 1]$, and $|\theta_1| < 1 / 3$. -/
theorem barton_first_order_nonneg_of_abs_lt_inv_three {g F : 𝒳 → ℝ} {θ₁ : ℝ} {x : 𝒳}
    (hg : 0 ≤ g x) (hF : F x ∈ Set.Icc (0 : ℝ) 1) (hθ : |θ₁| < 1 / 3) :
    0 ≤ g x * (1 + θ₁ * (Real.sqrt 12 * (F x - 1 / 2))) := by
  refine barton_first_order_nonneg_of_abs_le hg hF (hθ.le.trans ?_)
  have hs3_lt : Real.sqrt 3 < 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by norm_num)) hs3_lt.le

end SmoothAlternativePlain

section SmoothAlternativeMeasure
variable {𝒳 : Type*} [MeasurableSpace 𝒳]

private lemma integral_withDensity_ofReal {ν : Measure 𝒳} {g : 𝒳 → ℝ}
    (hg : AEMeasurable g ν) (hg_nn : 0 ≤ᵐ[ν] g) (f : 𝒳 → ℝ) :
    ∫ x, f x ∂(ν.withDensity (ENNReal.ofReal ∘ g)) = ∫ x, g x * f x ∂ν := by
  rw [integral_withDensity_eq_integral_toReal_smul₀
    (ENNReal.measurable_ofReal.comp_aemeasurable hg) (ae_of_all ν fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (hg_nn.mono fun x hx ↦ ?_)
  have hx' : 0 ≤ g x := hx; simp [ENNReal.toReal_ofReal hx']

private lemma integrable_withDensity_ofReal_iff {ν : Measure 𝒳} {g : 𝒳 → ℝ}
    (hg : AEMeasurable g ν) (hg_nn : 0 ≤ᵐ[ν] g) (f : 𝒳 → ℝ) :
    Integrable f (ν.withDensity (ENNReal.ofReal ∘ g)) ↔ Integrable (fun x ↦ g x * f x) ν := by
  rw [integrable_withDensity_iff_integrable_smul₀'
    (ENNReal.measurable_ofReal.comp_aemeasurable hg) (ae_of_all ν fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integrable_congr (hg_nn.mono fun x hx ↦ ?_)
  have hx' : 0 ≤ g x := hx; simp [ENNReal.toReal_ofReal hx']

/-- Mass conservation: when $G = \nu.\mathrm{withDensity}(g)$ is a probability measure with
$\nu$-a.e. nonnegative measurable density $g$ and every $h_j \in L^1(G)$ has zero $G$-mean,
`smoothAltDensity g θ h` integrates to $1$ with respect to $\nu$. -/
theorem integral_smoothAltDensity_eq_one {m : ℕ} {ν : Measure 𝒳} {g : 𝒳 → ℝ}
    (hg_meas : AEMeasurable g ν) (hg_nn : 0 ≤ᵐ[ν] g)
    [IsProbabilityMeasure (ν.withDensity (ENNReal.ofReal ∘ g))] (θ : Fin m → ℝ)
    {h : Fin m → 𝒳 → ℝ} (h_int : ∀ j, Integrable (h j) (ν.withDensity (ENNReal.ofReal ∘ g)))
    (h_mean : ∀ j, ∫ x, h j x ∂(ν.withDensity (ENNReal.ofReal ∘ g)) = 0) :
    ∫ x, smoothAltDensity g θ h x ∂ν = 1 := by
  change ∫ x, g x * ((1 : ℝ) + ∑ j : Fin m, θ j * h j x) ∂ν = 1
  rw [← integral_withDensity_ofReal hg_meas hg_nn, integral_add (integrable_const (1 : ℝ))
      (integrable_finsetSum Finset.univ fun j _ ↦ (h_int j).const_mul (θ j)),
    integral_const, probReal_univ, smul_eq_mul, mul_one,
    integral_finsetSum Finset.univ fun j _ ↦ (h_int j).const_mul (θ j)]
  simp [integral_const_mul, h_mean]

/-- The orthogonal smooth-model expansion coefficient $\theta(Q, h) = \int h\,\mathrm{d}Q$. -/
noncomputable def smoothCoeff (Q : Measure 𝒳) (h : 𝒳 → ℝ) : ℝ := ∫ x, h x ∂Q

lemma smoothCoeff_def (Q : Measure 𝒳) (h : 𝒳 → ℝ) : smoothCoeff Q h = ∫ x, h x ∂Q := rfl

@[simp, grind =] theorem smoothCoeff_zero_fun (Q : Measure 𝒳) :
    smoothCoeff Q (0 : 𝒳 → ℝ) = 0 := by simp [smoothCoeff_def]

/-- Scalar homogeneity of `smoothCoeff`. -/
theorem smoothCoeff_const_mul (Q : Measure 𝒳) (c : ℝ) (h : 𝒳 → ℝ) :
    smoothCoeff Q (fun x ↦ c * h x) = c * smoothCoeff Q h := integral_const_mul c h

/-- Additivity of `smoothCoeff` on $Q$-integrable functions. -/
theorem smoothCoeff_add {Q : Measure 𝒳} {h₁ h₂ : 𝒳 → ℝ} (hh₁ : Integrable h₁ Q)
    (hh₂ : Integrable h₂ Q) :
    smoothCoeff Q (fun x ↦ h₁ x + h₂ x) = smoothCoeff Q h₁ + smoothCoeff Q h₂ :=
  integral_add hh₁ hh₂

private lemma density_ratio_mul_ae_eq {ν : Measure 𝒳} {q g : 𝒳 → ℝ}
    (hsupp : ∀ᵐ x ∂ν, q x ≠ 0 → 0 < g x) (h : 𝒳 → ℝ) :
    (fun x ↦ g x * (h x * (q x / g x))) =ᵐ[ν] fun x ↦ q x * h x := by
  filter_upwards [hsupp] with x hsx
  rcases eq_or_ne (q x) 0 with hq0 | hq0
  · simp [hq0]
  · rw [show g x * (h x * (q x / g x)) = h x * (g x * (q x / g x)) by ring,
      mul_div_cancel₀ _ (hsx hq0).ne', mul_comm]

/-- Equivalence of $L^1(Q)$ integrability of $h$ and $L^1(G)$ integrability of $h \cdot (q / g)$
when $Q = \nu.\mathrm{withDensity}(q)$, $G = \nu.\mathrm{withDensity}(g)$, $0 \le q, g$ $\nu$-a.e.,
and $q(x) \ne 0 \Rightarrow 0 < g(x)$ $\nu$-a.e. -/
theorem integrable_mul_density_ratio_iff {ν : Measure 𝒳} {q g : 𝒳 → ℝ}
    (hq_meas : AEMeasurable q ν) (hg_meas : AEMeasurable g ν)
    (hq_nn : 0 ≤ᵐ[ν] q) (hg_nn : 0 ≤ᵐ[ν] g) (hsupp : ∀ᵐ x ∂ν, q x ≠ 0 → 0 < g x) (h : 𝒳 → ℝ) :
    Integrable (fun x ↦ h x * (q x / g x)) (ν.withDensity (ENNReal.ofReal ∘ g)) ↔
      Integrable h (ν.withDensity (ENNReal.ofReal ∘ q)) := by
  rw [integrable_withDensity_ofReal_iff hg_meas hg_nn,
    integrable_withDensity_ofReal_iff hq_meas hq_nn]
  exact integrable_congr (density_ratio_mul_ae_eq hsupp h)

/-- Density-ratio identity $\int h(x)\,(q(x)/g(x))\,\mathrm{d}G(x) = \int h\,\mathrm{d}Q$ for
dominated measures $Q = \nu.\mathrm{withDensity}(q)$ and $G = \nu.\mathrm{withDensity}(g)$. -/
theorem smoothCoeff_eq_integral_density_ratio {ν : Measure 𝒳} {q g : 𝒳 → ℝ}
    (hq_meas : AEMeasurable q ν) (hg_meas : AEMeasurable g ν)
    (hq_nn : 0 ≤ᵐ[ν] q) (hg_nn : 0 ≤ᵐ[ν] g) (hsupp : ∀ᵐ x ∂ν, q x ≠ 0 → 0 < g x) (h : 𝒳 → ℝ) :
    ∫ x, h x * (q x / g x) ∂(ν.withDensity (ENNReal.ofReal ∘ g)) =
      smoothCoeff (ν.withDensity (ENNReal.ofReal ∘ q)) h := by
  rw [smoothCoeff_def, integral_withDensity_ofReal hg_meas hg_nn,
    integral_withDensity_ofReal hq_meas hq_nn]
  exact integral_congr_ae (density_ratio_mul_ae_eq hsupp h)

/-- Exact recovery of $\theta_j$ via `smoothCoeff` when $G = \nu.\mathrm{withDensity}(g)$ is a
probability measure, $\{h_i\}_{i < m}$ are zero-mean and $L^2(G)$-orthonormal, and
$Q = \nu.\mathrm{withDensity}(\mathrm{smoothAltDensity}\,g\,\theta\,h)$ has $\nu$-a.e. nonnegative
density. -/
theorem smoothCoeff_smoothAlt {m : ℕ} {ν : Measure 𝒳} {g : 𝒳 → ℝ}
    (hg_meas : AEMeasurable g ν) (hg_nn : 0 ≤ᵐ[ν] g)
    [IsProbabilityMeasure (ν.withDensity (ENNReal.ofReal ∘ g))] {θ : Fin m → ℝ}
    {h : Fin m → 𝒳 → ℝ} (h_alt_nn : 0 ≤ᵐ[ν] smoothAltDensity g θ h)
    (h_mean : ∀ i, ∫ x, h i x ∂(ν.withDensity (ENNReal.ofReal ∘ g)) = 0)
    (h_memLp : ∀ i, MemLp (h i) 2 (ν.withDensity (ENNReal.ofReal ∘ g)))
    (h_ortho : ∀ i k,
      ∫ x, h i x * h k x ∂(ν.withDensity (ENNReal.ofReal ∘ g)) = if i = k then 1 else 0)
    (j : Fin m) :
    smoothCoeff (ν.withDensity (ENNReal.ofReal ∘ smoothAltDensity g θ h)) (h j) = θ j := by
  classical
  let G : Measure 𝒳 := ν.withDensity (ENNReal.ofReal ∘ g)
  let mk : Fin m → 𝒳 → ℝ := fun i ↦ (h_memLp i).aestronglyMeasurable.mk (h i)
  have hmk_meas (i : Fin m) : Measurable (mk i) := (h_memLp i).aestronglyMeasurable.measurable_mk
  have hmk_ae (i : Fin m) : ∀ᵐ x ∂ν, ENNReal.ofReal (g x) ≠ 0 → h i x = mk i x :=
    (ae_withDensity_iff' (ENNReal.measurable_ofReal.comp_aemeasurable hg_meas)).mp
      (h_memLp i).aestronglyMeasurable.ae_eq_mk
  have halt_eq_mk : smoothAltDensity g θ h =ᵐ[ν] smoothAltDensity g θ mk := by
    filter_upwards [hg_nn, eventually_all.mpr hmk_ae] with x hgx hx
    rcases eq_or_lt_of_le (hgx : 0 ≤ g x) with hg0 | hgpos
    · simp [smoothAltDensity_def, ← hg0]
    · simp [smoothAltDensity_def, hx _ (ENNReal.ofReal_pos.mpr hgpos).ne']
  have halt_meas : AEMeasurable (smoothAltDensity g θ h) ν := by
    have hsum : Measurable fun x ↦ ∑ i : Fin m, θ i * mk i x :=
      Finset.measurable_sum Finset.univ fun i _ ↦ (hmk_meas i).const_mul (θ i)
    exact (hg_meas.mul (aemeasurable_const.add hsum.aemeasurable)).congr halt_eq_mk.symm
  rw [smoothCoeff_def, integral_withDensity_ofReal halt_meas h_alt_nn]
  have hmul : (fun x ↦ smoothAltDensity g θ h x * h j x) =
      fun x ↦ g x * (h j x + ∑ i : Fin m, θ i * (h i x * h j x)) := by
    ext x; rw [smoothAltDensity_def, mul_assoc, add_mul, one_mul, Finset.sum_mul]
    simp_rw [mul_assoc]
  rw [hmul, ← integral_withDensity_ofReal hg_meas hg_nn]
  change ∫ x, h j x + ∑ i : Fin m, θ i * (h i x * h j x) ∂G = θ j
  have hij_int (i : Fin m) : Integrable (fun x ↦ θ i * (h i x * h j x)) G :=
    ((h_memLp i).integrable_mul (h_memLp j)).const_mul (θ i)
  have h_orthoG (i k : Fin m) : ∫ x, h i x * h k x ∂G = if i = k then 1 else 0 := h_ortho i k
  rw [integral_add ((h_memLp j).integrable one_le_two)
      (integrable_finsetSum Finset.univ fun i _ ↦ hij_int i),
    h_mean j, zero_add, integral_finsetSum Finset.univ fun i _ ↦ hij_int i]
  simp_rw [integral_const_mul, h_orthoG]; simp

/-- The composite smooth null hypothesis $H_0$: there exists $\beta \in B$ at which all $m$ smooth
expansion coefficients $\int h_{\beta, j}\,\mathrm{d}Q$ vanish. -/
def IsSmoothNull {βType : Type*} {m : ℕ} (B : Set βType) (h : βType → Fin m → 𝒳 → ℝ)
    (Q : Measure 𝒳) : Prop := ∃ β ∈ B, ∀ j : Fin m, smoothCoeff Q (h β j) = 0

lemma isSmoothNull_def {βType : Type*} {m : ℕ} (B : Set βType) (h : βType → Fin m → 𝒳 → ℝ)
    (Q : Measure 𝒳) :
    IsSmoothNull B h Q ↔ ∃ β ∈ B, ∀ j : Fin m, smoothCoeff Q (h β j) = 0 := Iff.rfl

@[simp, grind =] theorem isSmoothNull_iff {βType : Type*} {m : ℕ} {B : Set βType}
    {h : βType → Fin m → 𝒳 → ℝ} {Q : Measure 𝒳} :
    IsSmoothNull B h Q ↔ ∃ β ∈ B, ∀ j : Fin m, smoothCoeff Q (h β j) = 0 := Iff.rfl

/-- Any true member $Q = G(\beta_0)$ ($\beta_0 \in B$) whose smooth basis functions have zero
$G(\beta_0)$-mean satisfies `IsSmoothNull B h Q`. -/
theorem isSmoothNull_of_eq_null {βType : Type*} {m : ℕ} {B : Set βType}
    {G : βType → Measure 𝒳} {h : βType → Fin m → 𝒳 → ℝ} {Q : Measure 𝒳} {β₀ : βType}
    (hQ : Q = G β₀) (hβ₀ : β₀ ∈ B) (hmean : ∀ j : Fin m, ∫ x, h β₀ j x ∂(G β₀) = 0) :
    IsSmoothNull B h Q := ⟨β₀, hβ₀, fun j ↦ by rw [smoothCoeff_def, hQ, hmean j]⟩

end SmoothAlternativeMeasure

/-! ### Section 2: Function-Parametric and Classical Empirical Processes -/

section EmpiricalProcesses
variable {Ω 𝒳 : Type*} [MeasurableSpace 𝒳]

/-- The function-parametric empirical process
$v_{\mu, n}(h)(\omega) = n^{-1/2} \sum_{i=0}^{n-1} (h(X_i(\omega)) - \int h\,\mathrm{d}\mu)$. -/
noncomputable def funcEmpiricalProcess (X : ℕ → Ω → 𝒳) (μ : Measure 𝒳) (n : ℕ) (h : 𝒳 → ℝ)
    (ω : Ω) : ℝ := (Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, (h (X i ω) - ∫ x, h x ∂μ)

lemma funcEmpiricalProcess_def (X : ℕ → Ω → 𝒳) (μ : Measure 𝒳) (n : ℕ) (h : 𝒳 → ℝ) (ω : Ω) :
    funcEmpiricalProcess X μ n h ω =
      (Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, (h (X i ω) - ∫ x, h x ∂μ) := rfl

@[simp, grind =] theorem funcEmpiricalProcess_zero_samples (X : ℕ → Ω → 𝒳) (μ : Measure 𝒳)
    (h : 𝒳 → ℝ) (ω : Ω) : funcEmpiricalProcess X μ 0 h ω = 0 := by simp [funcEmpiricalProcess_def]

@[simp, grind =] theorem funcEmpiricalProcess_zero_fun (X : ℕ → Ω → 𝒳) (μ : Measure 𝒳) (n : ℕ)
    (ω : Ω) : funcEmpiricalProcess X μ n 0 ω = 0 := by simp [funcEmpiricalProcess_def]

/-- Identification of `funcEmpiricalProcess` with `ProbabilityTheory.empiricalProcessOfFintype` on
`Fin n` for every $n \in \mathbb{N}$. -/
theorem funcEmpiricalProcess_eq_empiricalProcessOfFintype (X : ℕ → Ω → 𝒳) (μ : Measure 𝒳)
    (n : ℕ) (h : 𝒳 → ℝ) (ω : Ω) :
    funcEmpiricalProcess X μ n h ω =
      ProbabilityTheory.empiricalProcessOfFintype μ (fun i : Fin n ↦ X i ω) h := by
  rcases eq_or_ne n 0 with rfl | hn; · simp [funcEmpiricalProcess_def]
  rw [funcEmpiricalProcess_def, ProbabilityTheory.empiricalProcessOfFintype_def,
    ProbabilityTheory.empiricalExpectation_def, Fintype.card_fin,
    Fin.sum_univ_eq_sum_range (fun i ↦ h (X i ω)), Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
  calc (Real.sqrt (n : ℝ))⁻¹ * ((∑ x ∈ Finset.range n, h (X x ω)) - (n : ℝ) * ∫ x, h x ∂μ)
    _ = (Real.sqrt (n : ℝ))⁻¹ * (∑ x ∈ Finset.range n, h (X x ω)) -
          ((Real.sqrt (n : ℝ))⁻¹ * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ))) * ∫ x, h x ∂μ := by
      rw [hsq, mul_sub, mul_assoc]
    _ = Real.sqrt (n : ℝ) * ((Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ))⁻¹ *
          (∑ x ∈ Finset.range n, h (X x ω)) - ∫ x, h x ∂μ) := by field_simp [hsqrt_pos.ne']
    _ = Real.sqrt (n : ℝ) * ((n : ℝ)⁻¹ * (∑ x ∈ Finset.range n, h (X x ω)) - ∫ x, h x ∂μ) := by
      rw [hsq]

/-- Under a probability measure $\mu$, `funcEmpiricalProcess` vanishes on constant functions. -/
@[simp] theorem funcEmpiricalProcess_const (X : ℕ → Ω → 𝒳) (μ : Measure 𝒳)
    [IsProbabilityMeasure μ] (n : ℕ) (c : ℝ) (ω : Ω) :
    funcEmpiricalProcess X μ n (fun _ ↦ c) ω = 0 := by
  simp [funcEmpiricalProcess_def, integral_const]

/-- Additivity of `funcEmpiricalProcess` on $\mu$-integrable test functions. -/
theorem funcEmpiricalProcess_add (X : ℕ → Ω → 𝒳) {μ : Measure 𝒳} (n : ℕ) {h₁ h₂ : 𝒳 → ℝ}
    (hh₁ : Integrable h₁ μ) (hh₂ : Integrable h₂ μ) (ω : Ω) :
    funcEmpiricalProcess X μ n (fun x ↦ h₁ x + h₂ x) ω =
      funcEmpiricalProcess X μ n h₁ ω + funcEmpiricalProcess X μ n h₂ ω := by
  simp_rw [funcEmpiricalProcess_eq_empiricalProcessOfFintype]
  exact ProbabilityTheory.empiricalProcessOfFintype_add _ hh₁ hh₂

/-- Negation linearity of `funcEmpiricalProcess`. -/
theorem funcEmpiricalProcess_neg (X : ℕ → Ω → 𝒳) (μ : Measure 𝒳) (n : ℕ) (h : 𝒳 → ℝ) (ω : Ω) :
    funcEmpiricalProcess X μ n (fun x ↦ -h x) ω = -funcEmpiricalProcess X μ n h ω := by
  simp_rw [funcEmpiricalProcess_eq_empiricalProcessOfFintype]
  exact ProbabilityTheory.empiricalProcessOfFintype_neg _ _ _

/-- Subtractivity of `funcEmpiricalProcess` on $\mu$-integrable test functions. -/
theorem funcEmpiricalProcess_sub (X : ℕ → Ω → 𝒳) {μ : Measure 𝒳} (n : ℕ) {h₁ h₂ : 𝒳 → ℝ}
    (hh₁ : Integrable h₁ μ) (hh₂ : Integrable h₂ μ) (ω : Ω) :
    funcEmpiricalProcess X μ n (fun x ↦ h₁ x - h₂ x) ω =
      funcEmpiricalProcess X μ n h₁ ω - funcEmpiricalProcess X μ n h₂ ω := by
  simp_rw [funcEmpiricalProcess_eq_empiricalProcessOfFintype]
  exact ProbabilityTheory.empiricalProcessOfFintype_sub _ hh₁ hh₂

/-- Scalar homogeneity of `funcEmpiricalProcess`. -/
theorem funcEmpiricalProcess_const_mul (X : ℕ → Ω → 𝒳) (μ : Measure 𝒳) (n : ℕ) (c : ℝ)
    (h : 𝒳 → ℝ) (ω : Ω) :
    funcEmpiricalProcess X μ n (fun x ↦ c * h x) ω = c * funcEmpiricalProcess X μ n h ω := by
  simp_rw [funcEmpiricalProcess_eq_empiricalProcessOfFintype]
  exact ProbabilityTheory.empiricalProcessOfFintype_const_mul _ _ _ _

/-- Finite-sum linearity of `funcEmpiricalProcess` on $\mu$-integrable test functions. -/
theorem funcEmpiricalProcess_sum {ι : Type*} (X : ℕ → Ω → 𝒳) {μ : Measure 𝒳} (n : ℕ)
    (s : Finset ι) {h : ι → 𝒳 → ℝ} (hh : ∀ j ∈ s, Integrable (h j) μ) (ω : Ω) :
    funcEmpiricalProcess X μ n (fun x ↦ ∑ j ∈ s, h j x) ω =
      ∑ j ∈ s, funcEmpiricalProcess X μ n (h j) ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact funcEmpiricalProcess_zero_fun X μ n ω
  | insert a s ha ih =>
    have h_head : Integrable (h a) μ := hh a (Finset.mem_insert_self a s)
    have h_tail : ∀ j ∈ s, Integrable (h j) μ := fun j hj ↦ hh j (Finset.mem_insert_of_mem hj)
    have hfn : (fun x ↦ ∑ j ∈ insert a s, h j x) = fun x ↦ h a x + ∑ j ∈ s, h j x :=
      funext fun _ ↦ Finset.sum_insert ha
    rw [hfn, funcEmpiricalProcess_add X n h_head (integrable_finsetSum s h_tail) ω,
      Finset.sum_insert ha, ih h_tail]

end EmpiricalProcesses

section ClassicalEmpiricalProcess
variable {Ω : Type*}

/-- The classical one-dimensional empirical process
$v_{\mu, n}(x)(\omega) = n^{-1/2} \sum_{i=0}^{n-1} (\mathbf{1}_{(-\infty, x]}(X_i(\omega))
- F_\mu(x))$ on $\mathbb{R}$. -/
noncomputable def classicalEmpiricalProcess (X : ℕ → Ω → ℝ) (μ : Measure ℝ) (n : ℕ) (x : ℝ)
    (ω : Ω) : ℝ := (Real.sqrt (n : ℝ))⁻¹ *
  ∑ i ∈ Finset.range n, ((Set.Iic x).indicator (1 : ℝ → ℝ) (X i ω) - ProbabilityTheory.cdf μ x)

lemma classicalEmpiricalProcess_def (X : ℕ → Ω → ℝ) (μ : Measure ℝ) (n : ℕ) (x : ℝ) (ω : Ω) :
    classicalEmpiricalProcess X μ n x ω = (Real.sqrt (n : ℝ))⁻¹ *
      ∑ i ∈ Finset.range n, ((Set.Iic x).indicator (1 : ℝ → ℝ) (X i ω) -
        ProbabilityTheory.cdf μ x) := rfl

/-- Evaluating `funcEmpiricalProcess` on $\mathbf{1}_{(-\infty, x]}$ under a probability measure
$\mu$ on $\mathbb{R}$ recovers `classicalEmpiricalProcess`. -/
theorem funcEmpiricalProcess_indicator_Iic (X : ℕ → Ω → ℝ) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (n : ℕ) (x : ℝ) (ω : Ω) :
    funcEmpiricalProcess X μ n ((Set.Iic x).indicator 1) ω =
      classicalEmpiricalProcess X μ n x ω := by
  rw [funcEmpiricalProcess_def, classicalEmpiricalProcess_def,
    integral_indicator_one measurableSet_Iic, ← ProbabilityTheory.cdf_eq_real]

end ClassicalEmpiricalProcess

section EmpiricalProcessMoments
variable {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure 𝒳} {X : ℕ → Ω → 𝒳}

/-- Exact centering of `funcEmpiricalProcess`: if each $X_i$ has law $\mu$ under $P$ and
$h \in L^1(\mu)$, then $\mathbb{E}_P[v_{\mu, n}(h)] = 0$. -/
theorem integral_funcEmpiricalProcess_eq_zero (hX : ∀ i, HasLaw (X i) μ P) (n : ℕ) {h : 𝒳 → ℝ}
    (hh : Integrable h μ) : ∫ ω, funcEmpiricalProcess X μ n h ω ∂P = 0 := by
  rcases eq_or_ne n 0 with rfl | hn; · simp
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  let X' : Fin n → Ω → 𝒳 := fun i ↦ (hX i).aemeasurable.mk (X i)
  have hX'_meas (i : Fin n) : Measurable (X' i) := (hX i).aemeasurable.measurable_mk
  have hX'_map (i : Fin n) : P.map (X' i) = μ := by
    rw [Measure.map_congr (hX i).aemeasurable.ae_eq_mk.symm, (hX i).map_eq]
  have hae : (fun ω ↦ funcEmpiricalProcess X μ n h ω) =ᵐ[P]
      fun ω ↦ ProbabilityTheory.empiricalProcessOfFintype μ (fun i : Fin n ↦ X' i ω) h := by
    filter_upwards [eventually_all.mpr fun i : Fin n ↦ (hX i).aemeasurable.ae_eq_mk] with ω hω
    rw [funcEmpiricalProcess_eq_empiricalProcessOfFintype, funext hω]
  rw [integral_congr_ae hae]
  exact ProbabilityTheory.integral_empiricalProcessOfFintype hX'_meas hX'_map hh

/-- Exact finite-sample second moment of `funcEmpiricalProcess` under pairwise independent
identically distributed observations ($n \ge 1$). -/
theorem integral_mul_funcEmpiricalProcess (hX : ∀ i, HasLaw (X i) μ P)
    (hindep : Pairwise fun i j ↦ X i ⟂ᵢ[P] X j) {n : ℕ} (hn : 1 ≤ n)
    {h₁ h₂ : 𝒳 → ℝ} (hh₁ : MemLp h₁ 2 μ) (hh₂ : MemLp h₂ 2 μ) :
    ∫ ω, funcEmpiricalProcess X μ n h₁ ω * funcEmpiricalProcess X μ n h₂ ω ∂P =
      (∫ x, h₁ x * h₂ x ∂μ) - (∫ x, h₁ x ∂μ) * (∫ x, h₂ x ∂μ) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have : IsProbabilityMeasure μ := (hX 0).isProbabilityMeasure_iff.mp inferInstance
  let X' : Fin n → Ω → 𝒳 := fun i ↦ (hX i).aemeasurable.mk (X i)
  have hX'_meas (i : Fin n) : Measurable (X' i) := (hX i).aemeasurable.measurable_mk
  have hX'_map (i : Fin n) : P.map (X' i) = μ := by
    rw [Measure.map_congr (hX i).aemeasurable.ae_eq_mk.symm, (hX i).map_eq]
  have hX'_indep : Pairwise fun i j : Fin n ↦ X' i ⟂ᵢ[P] X' j := fun i j hij ↦
    (hindep (Fin.val_ne_of_ne hij)).congr (hX i).aemeasurable.ae_eq_mk (hX j).aemeasurable.ae_eq_mk
  let V₁ : Ω → ℝ := fun ω ↦ ProbabilityTheory.empiricalProcessOfFintype μ (fun i ↦ X' i ω) h₁
  let V₂ : Ω → ℝ := fun ω ↦ ProbabilityTheory.empiricalProcessOfFintype μ (fun i ↦ X' i ω) h₂
  have hae_mul : (fun ω ↦ funcEmpiricalProcess X μ n h₁ ω * funcEmpiricalProcess X μ n h₂ ω) =ᵐ[P]
      fun ω ↦ V₁ ω * V₂ ω := by
    filter_upwards [eventually_all.mpr fun i : Fin n ↦ (hX i).aemeasurable.ae_eq_mk] with ω hω
    dsimp only [V₁, V₂]
    rw [funcEmpiricalProcess_eq_empiricalProcessOfFintype,
      funcEmpiricalProcess_eq_empiricalProcessOfFintype, funext hω]
  have hmean₁ : ∫ ω, V₁ ω ∂P = 0 := ProbabilityTheory.integral_empiricalProcessOfFintype
    hX'_meas hX'_map (hh₁.integrable one_le_two)
  have hmean₂ : ∫ ω, V₂ ω ∂P = 0 := ProbabilityTheory.integral_empiricalProcessOfFintype
    hX'_meas hX'_map (hh₂.integrable one_le_two)
  have hcov_lhs : cov[V₁, V₂; P] = ∫ ω, V₁ ω * V₂ ω ∂P := by
    rw [ProbabilityTheory.covariance, hmean₁, hmean₂]; simp
  rw [integral_congr_ae hae_mul, ← hcov_lhs,
    ProbabilityTheory.covariance_empiricalProcessOfFintype hX'_meas hX'_map hX'_indep hh₁ hh₂,
    ProbabilityTheory.covariance_eq_sub hh₁ hh₂]
  rfl

/-- Specialization of `integral_mul_funcEmpiricalProcess` when $h_1$ or $h_2$ has zero mean. -/
theorem integral_mul_funcEmpiricalProcess_of_integral_eq_zero (hX : ∀ i, HasLaw (X i) μ P)
    (hindep : Pairwise fun i j ↦ X i ⟂ᵢ[P] X j) {n : ℕ} (hn : 1 ≤ n)
    {h₁ h₂ : 𝒳 → ℝ} (hh₁ : MemLp h₁ 2 μ) (hh₂ : MemLp h₂ 2 μ)
    (hzero : (∫ x, h₁ x ∂μ = 0) ∨ (∫ x, h₂ x ∂μ = 0)) :
    ∫ ω, funcEmpiricalProcess X μ n h₁ ω * funcEmpiricalProcess X μ n h₂ ω ∂P =
      ∫ x, h₁ x * h₂ x ∂μ := by
  rw [integral_mul_funcEmpiricalProcess hX hindep hn hh₁ hh₂]
  rcases hzero with h0 | h0 <;> simp [h0]

end EmpiricalProcessMoments

end Papers.arxiv_2508_01973
