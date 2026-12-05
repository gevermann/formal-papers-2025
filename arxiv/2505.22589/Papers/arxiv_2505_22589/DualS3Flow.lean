module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Bychkov, Alexey Litvinov, "On dual
   regime in Yang-Baxter deformed $\mathrm{O}(2N)$ sigma models", arXiv:2505.22589 (v2),
   https://arxiv.org/abs/2505.22589, DOI: https://doi.org/10.1007/JHEP10(2025)080. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Trigonometric
public import Papers.arxiv_2505_22589.GeneralSpheresFlow
public import Papers.arxiv_2505_22589.GeneralizedRicciFlow
public import Papers.arxiv_2505_22589.LaxAndMCYBE
public import Papers.arxiv_2505_22589.O4DualElliptic
public import Papers.arxiv_2505_22589.SphereDeformation

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Exact-Gauge Invariance and $\mathrm{dual}\text{-}\mathbb{S}^3$ Generalized Ricci Flow

This module formalizes $B$-field gauge invariance of the generalized Ricci flow equations and the
$\mathrm{dual}\text{-}\mathbb{S}^3$ solution from Section 3.1 (`S3-S5-S3-dual`, eqs. (3.21)–(3.23))
of Bychkov and Litvinov, *On dual regime in Yang-Baxter deformed $\mathrm{O}(2N)$ sigma models*
(`arXiv:2505.22589v2`), proved under standard Lean axioms:

1. **Gauge-invariance theorems**: `solvesGeneralizedRicciFlowAt_add_closed_const` and
   `solvesGeneralizedRicciFlowAt_add_exact` for adding closed time-independent or exact
   time-dependent 2-forms $d\Lambda$ (shifting $\omega \mapsto \omega - \partial_t\Lambda$).
2. **$\mathrm{dual}\text{-}\mathbb{S}^3$ flow**: `dualS3V`, `dualS3Omega`, `dualS3RegularSet`,
   `dualS3_regularSet_nonempty`, `dualS3_solvesGeneralizedRicciFlowOn`,
   `dualS3Scaled_solvesGeneralizedRicciFlowOn`, and
   `dualS3Scaled_gauge_solvesGeneralizedRicciFlowOn`.
-/

public section

noncomputable section

namespace Papers.arxiv_2505_22589

open Filter Matrix Set
open scoped Topology

private theorem pi_div_four_reg' :
    Real.sin (Real.pi / 4) ≠ 0 ∧ Real.cos (Real.pi / 4) ≠ 0 := by
  rw [Real.sin_pi_div_four, Real.cos_pi_div_four]
  have hsq : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  exact ⟨div_ne_zero hsq (by norm_num), div_ne_zero hsq (by norm_num)⟩

private theorem one_sub_tanh_sq_prod_pos (s a b c : ℝ)
    (ha : a ^ 2 ≤ 1) (hb : b ^ 2 ≤ 1) (hc : c ^ 2 ≤ 1) :
    0 < 1 - Real.tanh s ^ 2 * a ^ 2 * b ^ 2 * c ^ 2 := by
  have hth2 : Real.tanh s ^ 2 < 1 := by
    have h := abs_lt.mp (show |Real.tanh s| < 1 from
      abs_lt.mpr ⟨Real.neg_one_lt_tanh s, Real.tanh_lt_one s⟩)
    nlinarith
  have hab : a ^ 2 * b ^ 2 ≤ 1 := by simpa using mul_le_mul ha hb (sq_nonneg b) zero_le_one
  have habc : a ^ 2 * b ^ 2 * c ^ 2 ≤ 1 := by
    simpa using mul_le_mul hab hc (sq_nonneg c) zero_le_one
  have hprod : Real.tanh s ^ 2 * (a ^ 2 * b ^ 2 * c ^ 2) ≤ Real.tanh s ^ 2 :=
    mul_le_of_le_one_right (sq_nonneg _) habc
  linarith [show Real.tanh s ^ 2 * a ^ 2 * b ^ 2 * c ^ 2 =
    Real.tanh s ^ 2 * (a ^ 2 * b ^ 2 * c ^ 2) by ring]

/-! ### 1. Exact and Closed Gauge Invariance of Generalized Ricci Flow -/

/-- Gauge invariance of `SolvesGeneralizedRicciFlowAt` under adding a time-independent closed 2-form
`C` whose exterior derivative vanishes in a neighborhood of `x`. -/
theorem solvesGeneralizedRicciFlowAt_add_closed_const {n : ℕ} {𝕜 : Type*}
    [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    {G B : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) 𝕜}
    {C : (Fin n → ℝ) → Matrix (Fin n) (Fin n) 𝕜}
    {V omega : ℝ → (Fin n → ℝ) → (Fin n → 𝕜)} {t : ℝ} {x : Fin n → ℝ}
    (hC : ∀ᶠ y in 𝓝 x, ∀ lam mu nu, hForm (fun _ z ↦ C z) t y lam mu nu = 0)
    (hB_diff : ∀ᶠ y in 𝓝 x, ∀ lam mu nu,
      DifferentiableAt ℝ (fun s ↦ B t (Function.update y lam s) mu nu) (y lam))
    (hC_diff : ∀ᶠ y in 𝓝 x, ∀ lam mu nu,
      DifferentiableAt ℝ (fun s ↦ C (Function.update y lam s) mu nu) (y lam))
    (hflow : SolvesGeneralizedRicciFlowAt G B V omega t x) :
    SolvesGeneralizedRicciFlowAt G (fun s y ↦ B s y + C y) V omega t x := by
  have hH_ev : ∀ᶠ y in 𝓝 x, ∀ lam mu nu,
      hForm (fun s z ↦ B s z + C z) t y lam mu nu = hForm B t y lam mu nu := by
    filter_upwards [hC, hB_diff, hC_diff] with y hy hBy hCy lam mu nu
    simp only [hForm_apply, Matrix.add_apply]
    rw [coordDeriv_add lam (hBy lam mu nu) (hCy lam mu nu),
      coordDeriv_add mu (hBy mu nu lam) (hCy mu nu lam),
      coordDeriv_add nu (hBy nu lam mu) (hCy nu lam mu)]
    have hy0 := hy lam mu nu
    simp only [hForm_apply] at hy0
    linear_combination hy0
  have hU1_ev : ∀ᶠ y in 𝓝 x, ∀ lam mu nu,
      hUpper1 G (fun s z ↦ B s z + C z) t y lam mu nu = hUpper1 G B t y lam mu nu := by
    filter_upwards [hH_ev] with y hy lam mu nu
    simp only [hUpper1_apply, hy]
  have hHx := hH_ev.self_of_nhds
  have hU1x := hU1_ev.self_of_nhds
  have hSq : ∀ mu nu,
      hSquared G (fun s z ↦ B s z + C z) t x mu nu = hSquared G B t x mu nu := fun mu nu ↦ by
    simp only [hSquared_apply, hHx]
  have hDiv : ∀ mu nu,
      divH G (fun s z ↦ B s z + C z) t x mu nu = divH G B t x mu nu := fun mu nu ↦ by
    simp only [divH_apply]
    refine Finset.sum_congr rfl fun lam _ ↦ ?_
    rw [coordDeriv_congr_nhds lam (hU1_ev.mono fun y hy ↦ hy lam mu nu)]
    simp only [hU1x]
  rw [solvesGeneralizedRicciFlowAt_iff] at hflow ⊢
  refine ⟨fun mu nu ↦ ?_, fun mu nu ↦ ?_⟩
  · simpa [hSq mu nu] using hflow.1 mu nu
  · have hdt : deriv (fun s ↦ (B s x + C x) mu nu) t = deriv (fun s ↦ B s x mu nu) t := by
      simp only [Matrix.add_apply]; exact deriv_add_const (C x mu nu)
    simpa [hdt, hHx, hDiv mu nu] using hflow.2 mu nu

/-- Gauge invariance of `SolvesGeneralizedRicciFlowAt` under adding a closed time-dependent 2-form
`C` whose time derivative is exact: $\partial_t C = d_x(\mathrm{d}\Lambda)$, compensating by the
gauge-vector shift $\omega \mapsto \omega - \mathrm{d}\Lambda$. -/
theorem solvesGeneralizedRicciFlowAt_add_exact {n : ℕ} {𝕜 : Type*}
    [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    {G B C : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) 𝕜}
    {V omega dΛ : ℝ → (Fin n → ℝ) → (Fin n → 𝕜)} {t : ℝ} {x : Fin n → ℝ}
    (hG_sym : ∀ᶠ y in 𝓝 x, (G t y).IsSymm)
    (hC : ∀ᶠ y in 𝓝 x, ∀ lam mu nu, hForm C t y lam mu nu = 0)
    (hB_diff : ∀ᶠ y in 𝓝 x, ∀ lam mu nu,
      DifferentiableAt ℝ (fun s ↦ B t (Function.update y lam s) mu nu) (y lam))
    (hC_diff : ∀ᶠ y in 𝓝 x, ∀ lam mu nu,
      DifferentiableAt ℝ (fun s ↦ C t (Function.update y lam s) mu nu) (y lam))
    (hB_tdiff : ∀ mu nu, DifferentiableAt ℝ (fun s ↦ B s x mu nu) t)
    (hC_tdiff : ∀ mu nu, DifferentiableAt ℝ (fun s ↦ C s x mu nu) t)
    (homega_diff : ∀ mu nu,
      DifferentiableAt ℝ (fun s ↦ omega t (Function.update x mu s) nu) (x mu))
    (hdΛ_diff : ∀ mu nu,
      DifferentiableAt ℝ (fun s ↦ dΛ t (Function.update x mu s) nu) (x mu))
    (hdtC : ∀ mu nu, deriv (fun s ↦ C s x mu nu) t =
      coordDeriv mu (fun y ↦ dΛ t y nu) x - coordDeriv nu (fun y ↦ dΛ t y mu) x)
    (hflow : SolvesGeneralizedRicciFlowAt G B V omega t x) :
    SolvesGeneralizedRicciFlowAt G (fun s y ↦ B s y + C s y) V
      (fun s y ↦ omega s y - dΛ s y) t x := by
  have hH_ev : ∀ᶠ y in 𝓝 x, ∀ lam mu nu,
      hForm (fun s z ↦ B s z + C s z) t y lam mu nu = hForm B t y lam mu nu := by
    filter_upwards [hC, hB_diff, hC_diff] with y hy hBy hCy lam mu nu
    simp only [hForm_apply, Matrix.add_apply]
    rw [coordDeriv_add lam (hBy lam mu nu) (hCy lam mu nu),
      coordDeriv_add mu (hBy mu nu lam) (hCy mu nu lam),
      coordDeriv_add nu (hBy nu lam mu) (hCy nu lam mu)]
    have hy0 := hy lam mu nu
    simp only [hForm_apply] at hy0
    linear_combination hy0
  have hU1_ev : ∀ᶠ y in 𝓝 x, ∀ lam mu nu,
      hUpper1 G (fun s z ↦ B s z + C s z) t y lam mu nu = hUpper1 G B t y lam mu nu := by
    filter_upwards [hH_ev] with y hy lam mu nu
    simp only [hUpper1_apply, hy]
  have hHx := hH_ev.self_of_nhds
  have hU1x := hU1_ev.self_of_nhds
  have hSq : ∀ mu nu,
      hSquared G (fun s z ↦ B s z + C s z) t x mu nu = hSquared G B t x mu nu := fun mu nu ↦ by
    simp only [hSquared_apply, hHx]
  have hDiv : ∀ mu nu,
      divH G (fun s z ↦ B s z + C s z) t x mu nu = divH G B t x mu nu := fun mu nu ↦ by
    simp only [divH_apply]
    refine Finset.sum_congr rfl fun lam _ ↦ ?_
    rw [coordDeriv_congr_nhds lam (hU1_ev.mono fun y hy ↦ hy lam mu nu)]
    simp only [hU1x]
  have hcov_sub : ∀ a b,
      covDerivCovector G (fun s y ↦ omega s y - dΛ s y) t x a b =
        covDerivCovector G omega t x a b - covDerivCovector G dΛ t x a b := fun a b ↦ by
    simp only [covDerivCovector_apply, Pi.sub_apply]
    rw [coordDeriv_sub a (homega_diff a b) (hdΛ_diff a b)]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  rw [solvesGeneralizedRicciFlowAt_iff] at hflow ⊢
  refine ⟨fun mu nu ↦ ?_, fun mu nu ↦ ?_⟩
  · simpa [hSq mu nu] using hflow.1 mu nu
  · have hdt : deriv (fun s ↦ (B s x + C s x) mu nu) t =
        deriv (fun s ↦ B s x mu nu) t + deriv (fun s ↦ C s x mu nu) t := by
      simp only [Matrix.add_apply]; exact deriv_add (hB_tdiff mu nu) (hC_tdiff mu nu)
    have hcov_diff := covDerivCovector_sub_symm dΛ hG_sym mu nu
    have hfl := hflow.2 mu nu
    rw [hdt, hDiv mu nu, hcov_sub mu nu, hcov_sub nu mu, hdtC mu nu]
    simp_rw [hHx]
    linear_combination hfl + hcov_diff

/-! ### 2. $\mathrm{dual}\text{-}\mathbb{S}^3$ Flows and Exact-Gauge Invariance -/

/-- Dilaton 1-form $V_{\mathrm{dual}\text{-}\mathbb{S}^3}$ in coordinates
$(\theta_1, \theta_2, \chi)$ parameterized by deformation coupling $\kappa$. -/
def dualS3V (κ : ℝ) (θ : Fin 3 → ℝ) (i : Fin 3) : ℂ :=
  let angles : Fin 2 → ℝ := ![θ 0, θ 1]
  if i = 0 then (2 * Real.cot (θ 0) * (sphereF 2 κ angles 1 - sphereF 2 κ angles 0) : ℂ)
  else 0

theorem dualS3V_def (κ : ℝ) (θ : Fin 3 → ℝ) :
    dualS3V κ θ = fun i ↦
      let angles : Fin 2 → ℝ := ![θ 0, θ 1]
      if i = 0 then (2 * Real.cot (θ 0) * (sphereF 2 κ angles 1 - sphereF 2 κ angles 0) : ℂ)
      else 0 := by rfl

@[simp] theorem dualS3V_apply (κ : ℝ) (θ : Fin 3 → ℝ) (i : Fin 3) :
    dualS3V κ θ i =
      let angles : Fin 2 → ℝ := ![θ 0, θ 1]
      if i = 0 then (2 * Real.cot (θ 0) * (sphereF 2 κ angles 1 - sphereF 2 κ angles 0) : ℂ)
      else 0 := by rfl

/-- Gauge 1-form $\omega_{\mathrm{dual}\text{-}\mathbb{S}^3}$ in coordinates
$(\theta_1, \theta_2, \chi)$ parameterized by $\kappa$. -/
def dualS3Omega (κ : ℝ) (θ : Fin 3 → ℝ) (i : Fin 3) : ℂ :=
  let angles : Fin 2 → ℝ := ![θ 0, θ 1]
  if i = 2 then Complex.I * (sphereS 2 κ angles 1 * Real.cos (θ 1) ^ 2 : ℝ) else 0

theorem dualS3Omega_def (κ : ℝ) (θ : Fin 3 → ℝ) :
    dualS3Omega κ θ = fun i ↦
      let angles : Fin 2 → ℝ := ![θ 0, θ 1]
      if i = 2 then Complex.I * (sphereS 2 κ angles 1 * Real.cos (θ 1) ^ 2 : ℝ) else 0 := by rfl

@[simp] theorem dualS3Omega_apply (κ : ℝ) (θ : Fin 3 → ℝ) (i : Fin 3) :
    dualS3Omega κ θ i =
      let angles : Fin 2 → ℝ := ![θ 0, θ 1]
      if i = 2 then Complex.I * (sphereS 2 κ angles 1 * Real.cos (θ 1) ^ 2 : ℝ) else 0 := by rfl

/-- Regular open coordinate chart on $\mathrm{dual}\text{-}\mathbb{S}^3$ where
$\sin\theta_1, \cos\theta_1, \sin\theta_2, \cos\theta_2 \neq 0$. -/
def dualS3RegularSet : Set (Fin 3 → ℝ) :=
  {θ | Real.sin (θ 0) ≠ 0 ∧ Real.cos (θ 0) ≠ 0 ∧ Real.sin (θ 1) ≠ 0 ∧ Real.cos (θ 1) ≠ 0}

theorem dualS3RegularSet_def :
    dualS3RegularSet =
      {θ : Fin 3 → ℝ | Real.sin (θ 0) ≠ 0 ∧ Real.cos (θ 0) ≠ 0 ∧
        Real.sin (θ 1) ≠ 0 ∧ Real.cos (θ 1) ≠ 0} := by rfl

@[simp] theorem mem_dualS3RegularSet_iff (θ : Fin 3 → ℝ) :
    θ ∈ dualS3RegularSet ↔
      Real.sin (θ 0) ≠ 0 ∧ Real.cos (θ 0) ≠ 0 ∧ Real.sin (θ 1) ≠ 0 ∧ Real.cos (θ 1) ≠ 0 :=
  Iff.rfl

/-- Explicit non-emptiness witness for `dualS3RegularSet`. -/
theorem dualS3_regularSet_nonempty : dualS3RegularSet.Nonempty :=
  ⟨fun _ ↦ Real.pi / 4, pi_div_four_reg'.1, pi_div_four_reg'.2, pi_div_four_reg'.1,
    pi_div_four_reg'.2⟩

private theorem dualTheta_one_eq (θ : Fin 3 → ℝ) : dualTheta (m := 1) θ = ![θ 0, θ 1] := by
  ext k; rw [dualTheta_apply]; fin_cases k <;> rfl

private theorem sinProdSq_two_zero (θ : Fin 2 → ℝ) : sinProdSq 2 θ 0 = 1 := by
  rw [sinProdSq_apply]
  have hem : Finset.univ.filter (· < (0 : Fin 2)) = ∅ := by
    ext j; simp
  rw [hem, Finset.prod_empty]

private theorem sinProdSq_two_one (θ : Fin 2 → ℝ) : sinProdSq 2 θ 1 = Real.sin (θ 0) ^ 2 := by
  rw [sinProdSq_apply]
  have hs : Finset.univ.filter (· < (1 : Fin 2)) = {0} := by
    ext j; fin_cases j <;> simp
  rw [hs, Finset.prod_singleton]

private theorem sinProdSq_two_eq (θ : Fin 2 → ℝ) (k : Fin 2) :
    sinProdSq 2 θ k = if k.1 = 0 then 1 else Real.sin (θ 0) ^ 2 := by
  fin_cases k
  · exact sinProdSq_two_zero θ
  · exact sinProdSq_two_one θ

private lemma fin3_cases_or : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide

private lemma fin3_vec_apply {α : Type*} (a b c : α) :
    (![a, b, c] : Fin 3 → α) 0 = a ∧ (![a, b, c] : Fin 3 → α) 1 = b ∧
      (![a, b, c] : Fin 3 → α) 2 = c := ⟨rfl, rfl, rfl⟩

private lemma mat3_row_apply {α : Type*} (r0 r1 r2 : Fin 3 → α) :
    (Matrix.of ![r0, r1, r2] : Matrix (Fin 3) (Fin 3) α) 0 = r0 ∧
      (Matrix.of ![r0, r1, r2] : Matrix (Fin 3) (Fin 3) α) 1 = r1 ∧
      (Matrix.of ![r0, r1, r2] : Matrix (Fin 3) (Fin 3) α) 2 = r2 := ⟨rfl, rfl, rfl⟩

/-- Identification of the `m = 1` general dual odd-sphere data with the explicit
$\mathrm{dual}\text{-}\mathbb{S}^3$ metric, $B$-field, dilaton 1-form, and gauge 1-form. -/
theorem dualOdd_one_eq_dualS3 (t : ℝ) (θ : Fin 3 → ℝ) :
    dualOddMetric 1 t θ = dualS3Metric (kappaRG 2 1 t) θ ∧
      dualOddBField 1 t θ = dualS3BField (kappaRG 2 1 t) θ ∧
      dualOddV 1 t θ = dualS3V (kappaRG 2 1 t) θ ∧
      dualOddOmega 1 t θ = dualS3Omega (kappaRG 2 1 t) θ := by
  have hθ : dualTheta (m := 1) θ = ![θ 0, θ 1] := dualTheta_one_eq θ
  have hv3 : (0 : Fin 3).1 = 0 ∧ (1 : Fin 3).1 = 1 ∧ (2 : Fin 3).1 = 2 := ⟨rfl, rfl, rfl⟩
  have hnat : ((1 : ℕ) + 1) / 2 = 1 ∧ (2 : ℕ) / 2 = 1 ∧ (1 : ℕ) + 1 = 2 ∧
      (2 : ℕ) * 1 = 2 := ⟨rfl, rfl, rfl, rfl⟩
  have hsp : ∀ k : Fin 2, sinProdSq (1 + 1) ![θ 0, θ 1] k =
      if k.1 = 0 then 1 else Real.sin (θ 0) ^ 2 :=
    sinProdSq_two_eq _
  have hcons2 : ∀ (a b : ℝ),
      (![a, b] : Fin 2 → ℝ) 0 = a ∧ (![a, b] : Fin 2 → ℝ) 1 = b := fun _ _ ↦ ⟨rfl, rfl⟩
  have hfin2mk : (⟨0, Nat.succ_pos 1⟩ : Fin 2) = 0 ∧ (⟨1, by omega⟩ : Fin 2) = 1 :=
    ⟨rfl, rfl⟩
  have hv2 : (0 : Fin 2).1 = 0 ∧ (1 : Fin 2).1 = 1 := ⟨rfl, rfl⟩
  have hC : (2 : ℝ) * ((1 : ℕ) : ℝ) = 2 := by norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    rcases eq_or_ne i j with rfl | hij
    · rcases fin3_cases_or i with rfl | rfl | rfl <;>
        simp only [dualOddMetric_apply, dualS3Metric_apply, ↓reduceIte, hθ, hv3, hnat, hC,
          sphereS_apply, sphereF_apply, hsp, Matrix.diagonal_apply_eq,
          fin3_vec_apply, hfin2mk, hv2, hcons2]
      · push_cast; simp only [div_eq_mul_inv]; ring
      · simp only [Nat.one_ne_zero, ↓reduceIte]; push_cast; simp only [div_eq_mul_inv]
      · simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) % 2 = 0 by decide,
          Nat.zero_ne_one, Nat.one_ne_zero, ↓reduceIte]
        push_cast; simp only [div_eq_mul_inv]; ring
    · simp only [dualOddMetric_apply, dualS3Metric_apply, hij, ↓reduceIte,
        Matrix.diagonal_apply_ne _ hij]
  · ext i j
    rcases fin3_cases_or i with rfl | rfl | rfl <;> rcases fin3_cases_or j with rfl | rfl | rfl <;>
      simp only [dualOddBField_apply, dualS3BField_apply, hθ, hv3, hnat, hC, sphereB_apply,
        sphereF_apply, hsp, mat3_row_apply, fin3_vec_apply, hfin2mk, hv2, hcons2,
        ne_eq, not_true_eq_false, and_false, ↓reduceIte,
        show (1 : ℕ) ≠ 0 by decide, show (1 : ℕ) % 2 = 1 by decide,
        show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) % 2 = 0 by decide,
        show (2 : ℕ) % 2 = 1 ↔ False by decide, not_false_eq_true, and_true, and_self]
    all_goals push_cast; simp only [div_eq_mul_inv]; ring
  · ext i
    have hfilt0 : Finset.univ.filter ((0 : Fin 2) < ·) = {1} := by
      ext j; fin_cases j <;> simp
    have hfilt1 : Finset.univ.filter ((1 : Fin 2) < ·) = ∅ := by
      ext j; fin_cases j <;> simp
    rcases fin3_cases_or i with rfl | rfl | rfl <;>
      simp only [dualOddV_apply, dualS3V_apply, hθ, hv3, hnat, hC, sphereF_apply, hsp, hfin2mk]
    · simp only [↓reduceIte, hv2, Nat.one_ne_zero, hcons2, hfilt0, Finset.sum_singleton]
      push_cast; ring
    · simp only [Nat.one_ne_zero, ↓reduceIte, hfilt1, Finset.sum_empty, Fin.reduceEq,
        mul_zero, Complex.ofReal_zero]
    · simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) % 2 = 0 by decide, Nat.zero_ne_one,
        ↓reduceIte, Fin.reduceEq]
  · ext i
    rcases fin3_cases_or i with rfl | rfl | rfl <;>
      simp only [dualOddOmega_apply, dualS3Omega_apply, hθ, hv3, hnat, hC, sphereS_apply,
        sphereF_apply, hsp, hfin2mk, hv2, hcons2]
    · simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, Fin.reduceEq]
    · simp only [show (1 : ℕ) % 2 = 1 by decide, Nat.one_ne_zero, and_false, ↓reduceIte,
        Fin.reduceEq]
    · simp only [show (2 : ℕ) ≠ 0 by decide, Nat.one_ne_zero, ne_eq, not_false_eq_true,
        and_self, ↓reduceIte]
      congr 2; norm_num

/-- **Unscaled $\mathrm{dual}\text{-}\mathbb{S}^3$ generalized Ricci flow**: `dualS3Metric`,
`dualS3BField`, `dualS3V`, and `dualS3Omega` at $\kappa(t) = -\tanh(2t)$ solve generalized Ricci
flow on `{t | t < 0} × dualS3RegularSet`. -/
theorem dualS3_solvesGeneralizedRicciFlowOn :
    SolvesGeneralizedRicciFlowOn {t : ℝ | t < 0} dualS3RegularSet
      (fun t θ ↦ dualS3Metric (kappaRG 2 1 t) θ)
      (fun t θ ↦ dualS3BField (kappaRG 2 1 t) θ)
      (fun t θ ↦ dualS3V (kappaRG 2 1 t) θ)
      (fun t θ ↦ dualS3Omega (kappaRG 2 1 t) θ) := by
  have hflow := dualOdd_solvesGeneralizedRicciFlowOn (m := 1) le_rfl
  have hreg : dualOddRegularSet 1 = dualS3RegularSet := by
    ext θ
    rw [mem_dualOddRegularSet_iff, mem_dualS3RegularSet_iff, dualTheta_one_eq, Fin.forall_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, and_assoc]
  have hG : dualOddMetric 1 = fun t θ ↦ dualS3Metric (kappaRG 2 1 t) θ :=
    funext fun t ↦ funext fun θ ↦ (dualOdd_one_eq_dualS3 t θ).1
  have hB : dualOddBField 1 = fun t θ ↦ dualS3BField (kappaRG 2 1 t) θ :=
    funext fun t ↦ funext fun θ ↦ (dualOdd_one_eq_dualS3 t θ).2.1
  have hV : dualOddV 1 = fun t θ ↦ dualS3V (kappaRG 2 1 t) θ :=
    funext fun t ↦ funext fun θ ↦ (dualOdd_one_eq_dualS3 t θ).2.2.1
  have hW : dualOddOmega 1 = fun t θ ↦ dualS3Omega (kappaRG 2 1 t) θ :=
    funext fun t ↦ funext fun θ ↦ (dualOdd_one_eq_dualS3 t θ).2.2.2
  rwa [← hreg, ← hG, ← hB, ← hV, ← hW]

/-- **$4\times$-scaled $\mathrm{dual}\text{-}\mathbb{S}^3$ generalized Ricci flow** (eq. (3.21)):
`(dualS3MetricScaled (-tanh (t / 2)), dualS3BFieldScaled (-tanh (t / 2)))` with unscaled `dualS3V`
and `dualS3Omega` solves generalized Ricci flow on `{t | t < 0} × dualS3RegularSet`. -/
theorem dualS3Scaled_solvesGeneralizedRicciFlowOn :
    SolvesGeneralizedRicciFlowOn {t : ℝ | t < 0} dualS3RegularSet
      (fun t θ ↦ dualS3MetricScaled (-Real.tanh (t / 2)) θ)
      (fun t θ ↦ dualS3BFieldScaled (-Real.tanh (t / 2)) θ)
      (fun t θ ↦ dualS3V (-Real.tanh (t / 2)) θ)
      (fun t θ ↦ dualS3Omega (-Real.tanh (t / 2)) θ) := by
  have hflow := dualOddScaled_solvesGeneralizedRicciFlowOn (m := 1) le_rfl
  have hreg : dualOddRegularSet 1 = dualS3RegularSet := by
    ext θ
    rw [mem_dualOddRegularSet_iff, mem_dualS3RegularSet_iff, dualTheta_one_eq, Fin.forall_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, and_assoc]
  have hκ : ∀ s : ℝ, kappaRG 2 1 (s / 4) = -Real.tanh (s / 2) := fun s ↦ by
    rw [kappaRG_apply]; congr 2; ring
  have hG : (fun t θ ↦ (4 : ℂ) • dualOddMetric 1 (t / 4) θ) =
      fun t θ ↦ dualS3MetricScaled (-Real.tanh (t / 2)) θ := by
    ext t θ i j
    rw [Matrix.smul_apply, smul_eq_mul, (dualOdd_one_eq_dualS3 (t / 4) θ).1,
      dualS3MetricScaled_apply, hκ t]
  have hB : (fun t θ ↦ (4 : ℂ) • dualOddBField 1 (t / 4) θ) =
      fun t θ ↦ dualS3BFieldScaled (-Real.tanh (t / 2)) θ := by
    ext t θ i j
    rw [Matrix.smul_apply, smul_eq_mul, (dualOdd_one_eq_dualS3 (t / 4) θ).2.1,
      dualS3BFieldScaled_apply, hκ t]
  have hV : (fun t θ ↦ dualOddV 1 (t / 4) θ) = fun t θ ↦ dualS3V (-Real.tanh (t / 2)) θ := by
    ext t θ i
    rw [(dualOdd_one_eq_dualS3 (t / 4) θ).2.2.1, hκ t]
  have hW : (fun t θ ↦ dualOddOmega 1 (t / 4) θ) =
      fun t θ ↦ dualS3Omega (-Real.tanh (t / 2)) θ := by
    ext t θ i
    rw [(dualOdd_one_eq_dualS3 (t / 4) θ).2.2.2, hκ t]
  rwa [← hreg, ← hG, ← hB, ← hV, ← hW]

private theorem dualS3BFieldScaled_diff (t : ℝ) (y : Fin 3 → ℝ) (lam mu nu : Fin 3) :
    DifferentiableAt ℝ (fun s ↦ dualS3BFieldScaled (-Real.tanh (t / 2))
      (Function.update y lam s) mu nu) (y lam) := by
  have hcoord : ∀ idx : Fin 3, Differentiable ℝ (fun s : ℝ ↦ Function.update y lam s idx) := by
    intro idx
    by_cases h : idx = lam
    · subst h; simp
    · simp [Function.update_of_ne h]
  have hsin0 : Differentiable ℝ (fun s : ℝ ↦ (Real.sin (Function.update y lam s 0) : ℂ)) :=
    Complex.ofRealCLM.differentiable.comp (Real.differentiable_sin.comp (hcoord 0))
  have hsin1 : Differentiable ℝ (fun s : ℝ ↦ (Real.sin (Function.update y lam s 1) : ℂ)) :=
    Complex.ofRealCLM.differentiable.comp (Real.differentiable_sin.comp (hcoord 1))
  have hsin2_1 : Differentiable ℝ (fun s : ℝ ↦ (Real.sin (2 * Function.update y lam s 1) : ℂ)) :=
    Complex.ofRealCLM.differentiable.comp
      (Real.differentiable_sin.comp ((differentiable_const 2).mul (hcoord 1)))
  have hden_ne_real : 1 - (-Real.tanh (t / 2)) ^ 2 *
      Real.sin (Function.update y lam (y lam) 0) ^ 4 *
      Real.sin (Function.update y lam (y lam) 1) ^ 2 ≠ 0 := by
    have hs0sq : (Real.sin (Function.update y lam (y lam) 0) ^ 2) ^ 2 ≤ 1 := by
      simpa [sq] using mul_le_mul (Real.sin_sq_le_one _) (Real.sin_sq_le_one _)
        (sq_nonneg _) zero_le_one
    have hpos := one_sub_tanh_sq_prod_pos (t / 2)
      (Real.sin (Function.update y lam (y lam) 0) ^ 2)
      (Real.sin (Function.update y lam (y lam) 1)) 1
      hs0sq (Real.sin_sq_le_one _) (by norm_num)
    linarith
  have hden_ne : (1 : ℂ) - ((-Real.tanh (t / 2) : ℝ) : ℂ) ^ 2 *
      (Real.sin (Function.update y lam (y lam) 0) : ℂ) ^ 4 *
        (Real.sin (Function.update y lam (y lam) 1) : ℂ) ^ 2 ≠ 0 := by
    exact_mod_cast hden_ne_real
  have hofReal : DifferentiableAt ℝ (fun s : ℝ ↦
      (Real.sin (Function.update y lam s 0) : ℂ) ^ 4 *
        (Real.sin (2 * Function.update y lam s 1) : ℂ) /
        ((1 : ℂ) - ((-Real.tanh (t / 2) : ℝ) : ℂ) ^ 2 *
          (Real.sin (Function.update y lam s 0) : ℂ) ^ 4 *
          (Real.sin (Function.update y lam s 1) : ℂ) ^ 2)) (y lam) := by
    refine (((hsin0.pow 4).mul hsin2_1) (y lam)).fun_div ?_ hden_ne
    exact ((differentiable_const (1 : ℂ)).sub
      (((differentiable_const (((-Real.tanh (t / 2) : ℝ) : ℂ) ^ 2)).mul
        (hsin0.pow 4)).mul (hsin1.pow 2))) (y lam)
  rcases fin3_cases_or mu with rfl | rfl | rfl <;>
    rcases fin3_cases_or nu with rfl | rfl | rfl <;>
    simp only [dualS3BFieldScaled_apply, dualS3BField_apply, mat3_row_apply, fin3_vec_apply]
  · exact differentiableAt_const _
  · exact differentiableAt_const _
  · exact differentiableAt_const _
  · exact differentiableAt_const _
  · exact differentiableAt_const _
  · exact (hofReal.const_mul _).const_mul _
  · exact differentiableAt_const _
  · exact ((hofReal.const_mul _).neg).const_mul _
  · exact differentiableAt_const _

private theorem o4ExactGaugeBField_diff {y : Fin 3 → ℝ} (hy : Real.cos (y 1) ≠ 0)
    (lam mu nu : Fin 3) :
    DifferentiableAt ℝ (fun s ↦ o4ExactGaugeBField (Function.update y lam s) mu nu) (y lam) := by
  have htan : DifferentiableAt ℝ (fun s : ℝ ↦ Real.tan (Function.update y lam s 1)) (y lam) := by
    by_cases h : lam = 1
    · subst h
      simpa [Function.update_self, Real.tan_eq_sin_div_cos] using
        (Real.differentiableAt_sin.fun_div Real.differentiableAt_cos hy)
    · simp only [Function.update_of_ne (Ne.symm h)]; exact differentiableAt_const _
  have hofReal : DifferentiableAt ℝ (fun s : ℝ ↦
      (Real.tan (Function.update y lam s 1) : ℂ)) (y lam) :=
    Complex.ofRealCLM.differentiableAt.comp (y lam) htan
  rcases fin3_cases_or mu with rfl | rfl | rfl <;>
    rcases fin3_cases_or nu with rfl | rfl | rfl <;>
    simp only [o4ExactGaugeBField_apply, mat3_row_apply, fin3_vec_apply]
  · exact differentiableAt_const _
  · exact differentiableAt_const _
  · exact differentiableAt_const _
  · exact differentiableAt_const _
  · exact differentiableAt_const _
  · exact hofReal.const_mul _
  · exact differentiableAt_const _
  · exact (hofReal.const_mul _).neg
  · exact differentiableAt_const _

/-- Gauge-complete $4\times$-scaled $\mathrm{dual}\text{-}\mathbb{S}^3$ generalized Ricci flow
(matching the exact pullback target of `o4Dual_coord_pullback`, eq. (3.21)). -/
theorem dualS3Scaled_gauge_solvesGeneralizedRicciFlowOn :
    SolvesGeneralizedRicciFlowOn {t : ℝ | t < 0} dualS3RegularSet
      (fun t θ ↦ dualS3MetricScaled (-Real.tanh (t / 2)) θ)
      (fun t θ ↦ dualS3BFieldScaled (-Real.tanh (t / 2)) θ + o4ExactGaugeBField θ)
      (fun t θ ↦ dualS3V (-Real.tanh (t / 2)) θ)
      (fun t θ ↦ dualS3Omega (-Real.tanh (t / 2)) θ) := by
  rw [solvesGeneralizedRicciFlowOn_iff]; intro t ht θ hθ
  have hflow := (solvesGeneralizedRicciFlowOn_iff _ _ _ _ _ _).mp
    dualS3Scaled_solvesGeneralizedRicciFlowOn t ht θ hθ
  have hcos_open : IsOpen {y : Fin 3 → ℝ | Real.cos (y 1) ≠ 0} :=
    isOpen_ne.preimage (Real.continuous_cos.comp (continuous_apply 1))
  have hcos_ev : ∀ᶠ y in 𝓝 θ, Real.cos (y 1) ≠ 0 :=
    hcos_open.mem_nhds ((mem_dualS3RegularSet_iff θ).mp hθ).2.2.2
  exact solvesGeneralizedRicciFlowAt_add_closed_const
    (Filter.Eventually.of_forall fun y lam mu nu ↦ (hForm_o4ExactGaugeBField t y lam mu nu).1)
    (Filter.Eventually.of_forall fun y lam mu nu ↦ dualS3BFieldScaled_diff t y lam mu nu)
    (hcos_ev.mono fun y hy lam mu nu ↦ o4ExactGaugeBField_diff hy lam mu nu)
    hflow

end Papers.arxiv_2505_22589
