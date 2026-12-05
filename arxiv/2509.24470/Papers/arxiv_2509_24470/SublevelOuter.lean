module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dang Duc Trong, Bui Thanh Duy, Nguyen Dang
   Minh, "A Source Identification Problem for the Bi-Parabolic Equation Containing a
   Poly-harmonic Operator", arXiv:2509.24470 (arXiv:2509.24470v1),
   https://arxiv.org/abs/2509.24470, DOI: https://doi.org/10.1016/j.bulsci.2025.103736.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2509_24470.KernelAsymptotics

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Inner and Outer Frequency Sublevel Sets and Radial Cutoff Sharpness

This module formalizes the inner and outer frequency sublevel sets `B_ψ(ρ)` and `C_ψ(ρ)` associated
with `H_ψ(‖z‖^{2σ})`, their partition and measurability properties, `L¹(0, T)` perturbation
inclusions, the sharp non-strict outer radial lower bound, and a concrete counterexample refuting
the strict inequality `<` in `\label{l1}`(a) under standard Lean axioms for `arXiv:2509.24470v1`.

## Main declarations

- `innerSublevelSet`, `outerSublevelSet`, `outerCutoffConst`,
  `setOf_abs_biParabolicKernel_le_eq_union`, `disjoint_innerSublevelSet_outerSublevelSet`.
- `innerSublevelSet_subset_of_l1DistOnIoo_le`, `outerSublevelSet_subset_of_l1DistOnIoo_le`.
- `outerSublevelSet_subset`, `outerCutoffConst_mul_rpow_lt_norm`,
  `exists_counterexample_outerSublevelSet_strict_gt`.

## Source correspondence

Formalizes the sublevel partition, perturbation inclusions, and outer radial bound from
`arXiv:2509.24470v1` (`DDT-source_bulletin-Duy-04-09-20h30.tex`):
- Sublevel sets and outer bound `\label{l1}`(a) (Section 5, lines 770–815).
- Noisy-kernel perturbation inclusions `\label{B-set}` (Section 5, lines 918–929).

## Formalization notes

- **Non-strict vs. strict radial inequality in Lemma 5.2(a)** (`arXiv:2509.24470v1`,
  `DDT-source_bulletin-Duy-04-09-20h30.tex`, line 796): the statement writes the outer sublevel
  inclusion with strict inequality `|z| > C₁ ρ^{-1/(2σ(2-θ))}`, whereas `C_ψ(ρ)` is defined with
  non-strict `|H_ψ(|z|^{2σ})| ≤ ρ` (line 781) and the proof concludes
  `|z| ≥ C₁ ρ^{-1/(2σ(2-θ))}` (line 814). Equality is attained on admissible data
  (`exists_counterexample_outerSublevelSet_strict_gt`). The sharp non-strict inclusion is
  `outerSublevelSet_subset`.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_24470

open MeasureTheory Set Filter
open scoped Topology ENNReal

section SublevelSets

/-- The inner frequency sublevel set
$B_\psi(\rho) = \{\mathbf{z} \in \mathbb{R}^d : |H_\psi(|\mathbf{z}|^{2\sigma})| \le \rho,\;
|\mathbf{z}|^{2\sigma} \le h_0\}$. -/
def innerSublevelSet (d : ℕ) (σ T : ℝ) (ψ : ℝ → ℝ) (h₀ ρ : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {z | |biParabolicKernel T ψ (‖z‖ ^ (2 * σ))| ≤ ρ ∧ ‖z‖ ^ (2 * σ) ≤ h₀}

/-- Definitional unfolding of `innerSublevelSet`. -/
theorem innerSublevelSet_def (d : ℕ) (σ T : ℝ) (ψ : ℝ → ℝ) (h₀ ρ : ℝ) :
    innerSublevelSet d σ T ψ h₀ ρ =
      {z | |biParabolicKernel T ψ (‖z‖ ^ (2 * σ))| ≤ ρ ∧ ‖z‖ ^ (2 * σ) ≤ h₀} := by
  rfl

/-- Membership characterization for `innerSublevelSet`. -/
@[simp, grind =]
theorem mem_innerSublevelSet_iff (d : ℕ) (σ T : ℝ) (ψ : ℝ → ℝ) (h₀ ρ : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    z ∈ innerSublevelSet d σ T ψ h₀ ρ ↔
      |biParabolicKernel T ψ (‖z‖ ^ (2 * σ))| ≤ ρ ∧ ‖z‖ ^ (2 * σ) ≤ h₀ := by
  rfl

/-- The outer frequency sublevel set
$C_\psi(\rho) = \{\mathbf{z} \in \mathbb{R}^d : |H_\psi(|\mathbf{z}|^{2\sigma})| \le \rho,\;
h_0 < |\mathbf{z}|^{2\sigma}\}$. -/
def outerSublevelSet (d : ℕ) (σ T : ℝ) (ψ : ℝ → ℝ) (h₀ ρ : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {z | |biParabolicKernel T ψ (‖z‖ ^ (2 * σ))| ≤ ρ ∧ h₀ < ‖z‖ ^ (2 * σ)}

/-- Definitional unfolding of `outerSublevelSet`. -/
theorem outerSublevelSet_def (d : ℕ) (σ T : ℝ) (ψ : ℝ → ℝ) (h₀ ρ : ℝ) :
    outerSublevelSet d σ T ψ h₀ ρ =
      {z | |biParabolicKernel T ψ (‖z‖ ^ (2 * σ))| ≤ ρ ∧ h₀ < ‖z‖ ^ (2 * σ)} := by
  rfl

/-- Membership characterization for `outerSublevelSet`. -/
@[simp, grind =]
theorem mem_outerSublevelSet_iff (d : ℕ) (σ T : ℝ) (ψ : ℝ → ℝ) (h₀ ρ : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    z ∈ outerSublevelSet d σ T ψ h₀ ρ ↔
      |biParabolicKernel T ψ (‖z‖ ^ (2 * σ))| ≤ ρ ∧ h₀ < ‖z‖ ^ (2 * σ) := by
  rfl

/-- The outer frequency cutoff constant
$C_1 = \bigl(\tfrac{1}{2}|p_T|\Gamma(2 - \theta)\bigr)^{1 / (2\sigma(2 - \theta))}$. -/
def outerCutoffConst (σ θ p_T : ℝ) : ℝ :=
  ((1 / 2) * |p_T| * Real.Gamma (2 - θ)) ^ (1 / (2 * σ * (2 - θ)))

/-- Definitional unfolding of `outerCutoffConst`. -/
theorem outerCutoffConst_def (σ θ p_T : ℝ) :
    outerCutoffConst σ θ p_T =
      ((1 / 2) * |p_T| * Real.Gamma (2 - θ)) ^ (1 / (2 * σ * (2 - θ))) := by
  rfl

/-- For `θ < 2` and `p_T ≠ 0`, `outerCutoffConst σ θ p_T` is strictly positive. -/
theorem outerCutoffConst_pos {σ θ p_T : ℝ} (hθ : θ < 2) (hp : p_T ≠ 0) :
    0 < outerCutoffConst σ θ p_T := by
  have hbase : 0 < (1 / 2) * |p_T| * Real.Gamma (2 - θ) :=
    mul_pos (mul_pos (by norm_num) (abs_pos.mpr hp)) (Real.Gamma_pos_of_pos (by linarith))
  exact Real.rpow_pos_of_pos hbase _

/-- Raising `outerCutoffConst σ θ p_T` to the power `2 * σ * (2 - θ)` recovers
`(1 / 2) * |p_T| * Real.Gamma (2 - θ)` when `0 < σ` and `θ < 2`. -/
theorem outerCutoffConst_rpow {σ θ p_T : ℝ} (hσ : 0 < σ) (hθ : θ < 2) :
    (outerCutoffConst σ θ p_T) ^ (2 * σ * (2 - θ)) =
      (1 / 2) * |p_T| * Real.Gamma (2 - θ) := by
  have hexp : 0 < 2 * σ * (2 - θ) := mul_pos (by positivity) (by linarith)
  have hbase : 0 ≤ (1 / 2) * |p_T| * Real.Gamma (2 - θ) :=
    mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg p_T))
      (Real.Gamma_pos_of_pos (by linarith)).le
  rw [outerCutoffConst, ← Real.rpow_mul hbase, one_div_mul_cancel hexp.ne', Real.rpow_one]

/-- Partition of the kernel sublevel set `{z | |biParabolicKernel T ψ (‖z‖ ^ (2 * σ))| ≤ ρ}` into
`innerSublevelSet` and `outerSublevelSet`. -/
theorem setOf_abs_biParabolicKernel_le_eq_union (d : ℕ) (σ T : ℝ) (ψ : ℝ → ℝ) (h₀ ρ : ℝ) :
    {z : EuclideanSpace ℝ (Fin d) | |biParabolicKernel T ψ (‖z‖ ^ (2 * σ))| ≤ ρ} =
      innerSublevelSet d σ T ψ h₀ ρ ∪ outerSublevelSet d σ T ψ h₀ ρ := by
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_union, mem_innerSublevelSet_iff, mem_outerSublevelSet_iff,
    ← and_or_left]
  exact (and_iff_left (le_or_gt (‖z‖ ^ (2 * σ)) h₀)).symm

/-- `innerSublevelSet` and `outerSublevelSet` are disjoint. -/
theorem disjoint_innerSublevelSet_outerSublevelSet (d : ℕ) (σ T : ℝ) (ψ : ℝ → ℝ) (h₀ ρ : ℝ) :
    Disjoint (innerSublevelSet d σ T ψ h₀ ρ) (outerSublevelSet d σ T ψ h₀ ρ) :=
  Set.disjoint_left.mpr fun _ hz₁ hz₂ ↦ (not_lt_of_ge hz₁.2) hz₂.2

private lemma continuous_biParabolicKernel_unconditional (T : ℝ) (ψ : ℝ → ℝ) :
    Continuous (biParabolicKernel T ψ) := by
  rcases le_or_gt T 0 with hT | hT
  · have hzero : biParabolicKernel T ψ = fun _ ↦ 0 := by
      ext ν
      rw [biParabolicKernel_def, Set.Ioo_eq_empty_of_le hT, setIntegral_empty]
    rw [hzero]
    exact continuous_const
  · by_cases hφ : IntegrableOn (fun s ↦ (T - s) * ψ s) (Set.Ioo 0 T) volume
    · exact continuous_biParabolicKernel hT hφ
    · have hzero : biParabolicKernel T ψ = fun _ ↦ 0 := by
        ext ν
        rw [biParabolicKernel_def]
        refine integral_undef fun hint ↦ hφ ?_
        have hi : IntervalIntegrable (fun s ↦ Real.exp (-(T - s) * ν) * (T - s) * ψ s)
            volume 0 T :=
          (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr hint
        have hmul : IntervalIntegrable
            (fun s ↦ Real.exp ((T - s) * ν) * (Real.exp (-(T - s) * ν) * (T - s) * ψ s))
            volume 0 T :=
          hi.continuousOn_mul (Continuous.continuousOn (by fun_prop))
        have heq : (fun s ↦ Real.exp ((T - s) * ν) * (Real.exp (-(T - s) * ν) * (T - s) * ψ s)) =
            fun s ↦ (T - s) * ψ s := by
          ext s
          have hexp : Real.exp ((T - s) * ν) * Real.exp (-(T - s) * ν) = 1 := by
            rw [← Real.exp_add, show (T - s) * ν + -(T - s) * ν = 0 by ring, Real.exp_zero]
          calc
            Real.exp ((T - s) * ν) * (Real.exp (-(T - s) * ν) * (T - s) * ψ s)
                = (Real.exp ((T - s) * ν) * Real.exp (-(T - s) * ν)) * ((T - s) * ψ s) := by ring
            _ = (T - s) * ψ s := by rw [hexp, one_mul]
        rw [heq] at hmul
        exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mp hmul
      rw [hzero]
      exact continuous_const

/-- `innerSublevelSet` is Borel measurable on `EuclideanSpace ℝ (Fin d)`. -/
theorem measurableSet_innerSublevelSet (d : ℕ) (σ T : ℝ) (ψ : ℝ → ℝ) (h₀ ρ : ℝ) :
    MeasurableSet (innerSublevelSet d σ T ψ h₀ ρ) := by
  have hpow : Measurable fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ (2 * σ) :=
    continuous_norm.measurable.pow_const (2 * σ)
  have hker : Measurable fun z : EuclideanSpace ℝ (Fin d) ↦
      |biParabolicKernel T ψ (‖z‖ ^ (2 * σ))| :=
    (continuous_biParabolicKernel_unconditional T ψ).abs.measurable.comp hpow
  exact (measurableSet_le hker measurable_const).inter (measurableSet_le hpow measurable_const)

/-- `outerSublevelSet` is Borel measurable on `EuclideanSpace ℝ (Fin d)`. -/
theorem measurableSet_outerSublevelSet (d : ℕ) (σ T : ℝ) (ψ : ℝ → ℝ) (h₀ ρ : ℝ) :
    MeasurableSet (outerSublevelSet d σ T ψ h₀ ρ) := by
  have hpow : Measurable fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ (2 * σ) :=
    continuous_norm.measurable.pow_const (2 * σ)
  have hker : Measurable fun z : EuclideanSpace ℝ (Fin d) ↦
      |biParabolicKernel T ψ (‖z‖ ^ (2 * σ))| :=
    (continuous_biParabolicKernel_unconditional T ψ).abs.measurable.comp hpow
  exact (measurableSet_le hker measurable_const).inter (measurableSet_lt measurable_const hpow)

/-- Monotonicity of `innerSublevelSet` in the threshold `ρ`. -/
theorem innerSublevelSet_mono {d : ℕ} {σ T : ℝ} {ψ : ℝ → ℝ} {h₀ ρ₁ ρ₂ : ℝ} (hρ : ρ₁ ≤ ρ₂) :
    innerSublevelSet d σ T ψ h₀ ρ₁ ⊆ innerSublevelSet d σ T ψ h₀ ρ₂ :=
  fun _ hz ↦ ⟨hz.1.trans hρ, hz.2⟩

/-- Monotonicity of `outerSublevelSet` in the threshold `ρ`. -/
theorem outerSublevelSet_mono {d : ℕ} {σ T : ℝ} {ψ : ℝ → ℝ} {h₀ ρ₁ ρ₂ : ℝ} (hρ : ρ₁ ≤ ρ₂) :
    outerSublevelSet d σ T ψ h₀ ρ₁ ⊆ outerSublevelSet d σ T ψ h₀ ρ₂ :=
  fun _ hz ↦ ⟨hz.1.trans hρ, hz.2⟩

/-- Every point `z` in `innerSublevelSet d σ T ψ h₀ ρ` satisfies
`‖z‖ ≤ h₀ ^ (1 / (2 * σ))` when `0 < σ`. -/
theorem norm_le_of_mem_innerSublevelSet {d : ℕ} {σ T : ℝ} {ψ : ℝ → ℝ} {h₀ ρ : ℝ}
    {z : EuclideanSpace ℝ (Fin d)} (hσ : 0 < σ)
    (hz : z ∈ innerSublevelSet d σ T ψ h₀ ρ) :
    ‖z‖ ≤ h₀ ^ (1 / (2 * σ)) := by
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg z) _) hz.2
    (by positivity : 0 ≤ 1 / (2 * σ))
  rw [← Real.rpow_mul (norm_nonneg z), mul_one_div_cancel (by positivity : 2 * σ ≠ 0),
    Real.rpow_one] at hpow
  exact hpow

/-- Every point `z` in `innerSublevelSet d σ T ψ h₀ ρ` satisfies
`‖z‖ ^ 2 ≤ h₀ ^ (1 / σ)` when `0 < σ`. -/
theorem norm_sq_le_of_mem_innerSublevelSet {d : ℕ} {σ T : ℝ} {ψ : ℝ → ℝ} {h₀ ρ : ℝ}
    {z : EuclideanSpace ℝ (Fin d)} (hσ : 0 < σ)
    (hz : z ∈ innerSublevelSet d σ T ψ h₀ ρ) :
    ‖z‖ ^ 2 ≤ h₀ ^ (1 / σ) := by
  have hh₀ : 0 ≤ h₀ := (Real.rpow_nonneg (norm_nonneg z) _).trans hz.2
  have hle := norm_le_of_mem_innerSublevelSet hσ hz
  calc
    ‖z‖ ^ 2 ≤ (h₀ ^ (1 / (2 * σ))) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg z) hle 2
    _ = h₀ ^ (1 / σ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hh₀]
      congr 1
      push_cast
      field_simp

private lemma abs_biParabolicKernel_le_of_l1DistOnIoo_le {T : ℝ} (hT : 0 < T)
    {ψ ψTilde : ℝ → ℝ} (hψ : IntegrableOn ψ (Set.Ioo 0 T) volume)
    (hψTilde : IntegrableOn ψTilde (Set.Ioo 0 T) volume) {ν α ε : ℝ} (hν : 0 ≤ ν)
    (hdist : l1DistOnIoo T ψ ψTilde ≤ ε) (hker : |biParabolicKernel T ψTilde ν| ≤ α) :
    |biParabolicKernel T ψ ν| ≤ α + ε * T := by
  have hlip := abs_biParabolicKernel_sub_le hT hψ hψTilde hν
  have hmul : T * l1DistOnIoo T ψ ψTilde ≤ ε * T := by nlinarith
  have htri : |biParabolicKernel T ψ ν| ≤
      |biParabolicKernel T ψTilde ν| +
        |biParabolicKernel T ψ ν - biParabolicKernel T ψTilde ν| := by
    have := abs_add_le (biParabolicKernel T ψTilde ν)
      (biParabolicKernel T ψ ν - biParabolicKernel T ψTilde ν)
    simpa only [add_sub_cancel] using this
  linarith

/-- Perturbation inclusion for `innerSublevelSet`: if `0 < T`, `ψ` and `ψTilde` are
integrable on `(0, T)`, and `l1DistOnIoo T ψ ψTilde ≤ ε`, then
`innerSublevelSet d σ T ψTilde h₀ α ⊆ innerSublevelSet d σ T ψ h₀ (α + ε * T)`. -/
theorem innerSublevelSet_subset_of_l1DistOnIoo_le {d : ℕ} {σ T : ℝ} (hT : 0 < T)
    {ψ ψTilde : ℝ → ℝ} (hψ : IntegrableOn ψ (Set.Ioo 0 T) volume)
    (hψTilde : IntegrableOn ψTilde (Set.Ioo 0 T) volume) {h₀ α ε : ℝ}
    (hdist : l1DistOnIoo T ψ ψTilde ≤ ε) :
    innerSublevelSet d σ T ψTilde h₀ α ⊆ innerSublevelSet d σ T ψ h₀ (α + ε * T) :=
  fun z hz ↦ ⟨abs_biParabolicKernel_le_of_l1DistOnIoo_le hT hψ hψTilde
    (Real.rpow_nonneg (norm_nonneg z) _) hdist hz.1, hz.2⟩

/-- Perturbation inclusion for `outerSublevelSet`: if `0 < T`, `ψ` and `ψTilde` are
integrable on `(0, T)`, and `l1DistOnIoo T ψ ψTilde ≤ ε`, then
`outerSublevelSet d σ T ψTilde h₀ α ⊆ outerSublevelSet d σ T ψ h₀ (α + ε * T)`. -/
theorem outerSublevelSet_subset_of_l1DistOnIoo_le {d : ℕ} {σ T : ℝ} (hT : 0 < T)
    {ψ ψTilde : ℝ → ℝ} (hψ : IntegrableOn ψ (Set.Ioo 0 T) volume)
    (hψTilde : IntegrableOn ψTilde (Set.Ioo 0 T) volume) {h₀ α ε : ℝ}
    (hdist : l1DistOnIoo T ψ ψTilde ≤ ε) :
    outerSublevelSet d σ T ψTilde h₀ α ⊆ outerSublevelSet d σ T ψ h₀ (α + ε * T) :=
  fun z hz ↦ ⟨abs_biParabolicKernel_le_of_l1DistOnIoo_le hT hψ hψTilde
    (Real.rpow_nonneg (norm_nonneg z) _) hdist hz.1, hz.2⟩

end SublevelSets

section OuterSublevelBound

private lemma cutoff_base_le_pow_mul {σ θ p_T h₀ : ℝ} {r : ℝ} (hσ : 0 < σ) (hθ : θ < 2)
    (hh₀ : 0 < h₀) (hr : 0 ≤ r) (hgt : h₀ < r ^ (2 * σ)) :
    0 < r ∧
      (1 / 2) * (r ^ (2 * σ)) ^ (θ - 2) * |p_T * Real.Gamma (2 - θ)| *
        r ^ (2 * σ * (2 - θ)) =
      (1 / 2) * |p_T| * Real.Gamma (2 - θ) := by
  have hν_pos : 0 < r ^ (2 * σ) := hh₀.trans hgt
  have hr_pos : 0 < r := by
    refine lt_of_le_of_ne hr fun h0 ↦ ?_
    rw [← h0, Real.zero_rpow (by positivity : 2 * σ ≠ 0)] at hν_pos
    exact lt_irrefl 0 hν_pos
  have hΓ : 0 < Real.Gamma (2 - θ) := Real.Gamma_pos_of_pos (by linarith)
  refine ⟨hr_pos, ?_⟩
  rw [abs_mul, abs_of_pos hΓ, ← Real.rpow_mul hr_pos.le]
  calc
    (1 / 2) * r ^ (2 * σ * (θ - 2)) * (|p_T| * Real.Gamma (2 - θ)) * r ^ (2 * σ * (2 - θ))
        = ((1 / 2) * |p_T| * Real.Gamma (2 - θ)) *
            (r ^ (2 * σ * (θ - 2)) * r ^ (2 * σ * (2 - θ))) := by ring
    _ = (1 / 2) * |p_T| * Real.Gamma (2 - θ) := by
        rw [← Real.rpow_add hr_pos,
          show 2 * σ * (θ - 2) + 2 * σ * (2 - θ) = 0 by ring, Real.rpow_zero, mul_one]

/-- Non-strict radial lower bound on `outerSublevelSet`: if `0 < σ`, `θ < 2`,
`p_T ≠ 0`, `0 < h₀`, `0 < ρ`, and
`(1 / 2) * ν ^ (θ - 2) * |p_T * Real.Gamma (2 - θ)| ≤ |biParabolicKernel T ψ ν|` for all `ν ≥ h₀`,
then every `z ∈ outerSublevelSet d σ T ψ h₀ ρ` satisfies
`outerCutoffConst σ θ p_T * ρ ^ (-1 / (2 * σ * (2 - θ))) ≤ ‖z‖`. -/
theorem outerSublevelSet_subset {d : ℕ} {σ T θ p_T h₀ ρ : ℝ} {ψ : ℝ → ℝ}
    (hσ : 0 < σ) (hθ : θ < 2) (hp : p_T ≠ 0) (hh₀ : 0 < h₀) (hρ : 0 < ρ)
    (hlow : ∀ ν ≥ h₀,
      (1 / 2) * ν ^ (θ - 2) * |p_T * Real.Gamma (2 - θ)| ≤ |biParabolicKernel T ψ ν|) :
    outerSublevelSet d σ T ψ h₀ ρ ⊆
      {z : EuclideanSpace ℝ (Fin d) |
        outerCutoffConst σ θ p_T * ρ ^ (-1 / (2 * σ * (2 - θ))) ≤ ‖z‖} := by
  intro z hz
  rw [Set.mem_ofPred_eq]
  obtain ⟨hz_pos, hbase_eq⟩ := cutoff_base_le_pow_mul (p_T := p_T) hσ hθ hh₀ (norm_nonneg z) hz.2
  let a : ℝ := 2 * σ * (2 - θ)
  have ha : 0 < a := mul_pos (by positivity) (by linarith)
  let K : ℝ := (1 / 2) * |p_T| * Real.Gamma (2 - θ)
  have hK_pos : 0 < K :=
    mul_pos (mul_pos (by norm_num) (abs_pos.mpr hp)) (Real.Gamma_pos_of_pos (by linarith))
  have hK_le : K ≤ ρ * ‖z‖ ^ a := by
    have h1 := (hlow (‖z‖ ^ (2 * σ)) hz.2.le).trans hz.1
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos hz_pos a).le
    rwa [hbase_eq] at hmul
  have hdiv_le : K * ρ⁻¹ ≤ ‖z‖ ^ a := by
    calc
      K * ρ⁻¹ ≤ (ρ * ‖z‖ ^ a) * ρ⁻¹ := mul_le_mul_of_nonneg_right hK_le (inv_nonneg.mpr hρ.le)
      _ = ‖z‖ ^ a := by field_simp [hρ.ne']
  have hrpow := Real.rpow_le_rpow (mul_pos hK_pos (inv_pos.mpr hρ)).le hdiv_le
    (one_div_pos.mpr ha).le
  rw [Real.mul_rpow hK_pos.le (inv_nonneg.mpr hρ.le), ← Real.rpow_neg_one ρ,
    ← Real.rpow_mul hρ.le, neg_one_mul, ← neg_div, ← Real.rpow_mul hz_pos.le,
    mul_one_div_cancel ha.ne', Real.rpow_one] at hrpow
  exact hrpow

/-- Strict radial lower bound under strict kernel inequality: if `0 < σ`, `θ < 2`, `p_T ≠ 0`,
`0 < h₀`, `0 < ρ`, `(1 / 2) * ν ^ (θ - 2) * |p_T * Real.Gamma (2 - θ)| ≤ |biParabolicKernel T ψ ν|`
for all `ν ≥ h₀`, `|biParabolicKernel T ψ (‖z‖ ^ (2 * σ))| < ρ`, and `h₀ < ‖z‖ ^ (2 * σ)`, then
`outerCutoffConst σ θ p_T * ρ ^ (-1 / (2 * σ * (2 - θ))) < ‖z‖`. -/
theorem outerCutoffConst_mul_rpow_lt_norm {d : ℕ} {σ T θ p_T h₀ ρ : ℝ} {ψ : ℝ → ℝ}
    {z : EuclideanSpace ℝ (Fin d)} (hσ : 0 < σ) (hθ : θ < 2) (hp : p_T ≠ 0) (hh₀ : 0 < h₀)
    (hρ : 0 < ρ)
    (hlow : ∀ ν ≥ h₀,
      (1 / 2) * ν ^ (θ - 2) * |p_T * Real.Gamma (2 - θ)| ≤ |biParabolicKernel T ψ ν|)
    (hker : |biParabolicKernel T ψ (‖z‖ ^ (2 * σ))| < ρ) (hgt : h₀ < ‖z‖ ^ (2 * σ)) :
    outerCutoffConst σ θ p_T * ρ ^ (-1 / (2 * σ * (2 - θ))) < ‖z‖ := by
  obtain ⟨hz_pos, hbase_eq⟩ := cutoff_base_le_pow_mul (p_T := p_T) hσ hθ hh₀ (norm_nonneg z) hgt
  let a : ℝ := 2 * σ * (2 - θ)
  have ha : 0 < a := mul_pos (by positivity) (by linarith)
  let K : ℝ := (1 / 2) * |p_T| * Real.Gamma (2 - θ)
  have hK_pos : 0 < K :=
    mul_pos (mul_pos (by norm_num) (abs_pos.mpr hp)) (Real.Gamma_pos_of_pos (by linarith))
  have hK_lt : K < ρ * ‖z‖ ^ a := by
    have h1 := (hlow (‖z‖ ^ (2 * σ)) hgt.le).trans_lt hker
    have hmul := mul_lt_mul_of_pos_right h1 (Real.rpow_pos_of_pos hz_pos a)
    rwa [hbase_eq] at hmul
  have hdiv_lt : K * ρ⁻¹ < ‖z‖ ^ a := by
    calc
      K * ρ⁻¹ < (ρ * ‖z‖ ^ a) * ρ⁻¹ := mul_lt_mul_of_pos_right hK_lt (inv_pos.mpr hρ)
      _ = ‖z‖ ^ a := by field_simp [hρ.ne']
  have hrpow := Real.rpow_lt_rpow (mul_pos hK_pos (inv_pos.mpr hρ)).le hdiv_lt
    (one_div_pos.mpr ha)
  rw [Real.mul_rpow hK_pos.le (inv_nonneg.mpr hρ.le), ← Real.rpow_neg_one ρ,
    ← Real.rpow_mul hρ.le, neg_one_mul, ← neg_div, ← Real.rpow_mul hz_pos.le,
    mul_one_div_cancel ha.ne', Real.rpow_one] at hrpow
  exact hrpow

private def counterexampleInterval : Set ℝ :=
  Set.Ioo (1 - 1 / 32 : ℝ) (1 - 1 / 64)

private def counterexamplePsi (c s : ℝ) : ℝ :=
  1 - c * counterexampleInterval.indicator 1 s

private lemma continuous_integrableOn_counterexampleInterval {f : ℝ → ℝ} (hf : Continuous f) :
    IntegrableOn f counterexampleInterval volume :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mp
    hf.continuousOn.intervalIntegrable

private lemma counterexampleKernel_const (ν : ℝ) :
    ν ^ 2 * biParabolicKernel 1 (fun _ ↦ 1) ν = 1 - (1 + ν) * Real.exp (-ν) := by
  rw [biParabolicKernel_eq_intervalIntegral zero_le_one, ← intervalIntegral.integral_const_mul]
  let g : ℝ → ℝ := fun s ↦ (1 + (1 - s) * ν) * Real.exp (-(1 - s) * ν)
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt g (ν ^ 2 * (Real.exp (-(1 - s) * ν) * (1 - s) * 1)) s := by
    intro s _
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + (1 - t) * ν) (0 + (0 - 1) * ν) s :=
      (hasDerivAt_const s 1).add (((hasDerivAt_const s 1).sub (hasDerivAt_id s)).mul_const ν)
    have h2 : HasDerivAt (fun t : ℝ ↦ -(1 - t) * ν) ((1 - 0) * ν) s := by
      convert (((hasDerivAt_id s).sub (hasDerivAt_const s 1)).mul_const ν) using 1
      ext t
      dsimp
      ring
    convert h1.mul h2.exp using 1
    ring
  have hint : IntervalIntegrable
      (fun s ↦ ν ^ 2 * (Real.exp (-(1 - s) * ν) * (1 - s) * 1)) volume 0 1 :=
    (Continuous.continuousOn (by fun_prop)).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [g]

private lemma exp_two_bounds : 7 ≤ Real.exp 2 ∧ Real.exp 2 < 8 := by
  constructor
  · have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 5
    have hval : (∑ i ∈ Finset.range 5, (2 : ℝ) ^ i / (i.factorial : ℝ)) = 7 := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith
  · have h1 : Real.exp 1 < 2.8 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hpos : 0 < Real.exp 1 := Real.exp_pos 1
    calc
      Real.exp 2 = Real.exp (1 + 1) := by norm_num
      _ = Real.exp 1 * Real.exp 1 := Real.exp_add 1 1
      _ < 2.8 * 2.8 := mul_lt_mul'' h1 h1 hpos.le hpos.le
      _ < 8 := by norm_num

private lemma strictMonoOn_const_kernel :
    StrictMonoOn (fun ν : ℝ ↦ 1 - (1 + ν) * Real.exp (-ν)) (Set.Ici 0) := by
  let f : ℝ → ℝ := fun ν ↦ 1 - (1 + ν) * Real.exp (-ν)
  have hf_cont : ContinuousOn f (Set.Ici 0) := Continuous.continuousOn (by fun_prop)
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) hf_cont fun ν hν ↦ ?_
  rw [interior_Ici, Set.mem_Ioi] at hν
  have hd1 : HasDerivAt (fun t : ℝ ↦ 1 + t) (0 + 1) ν :=
    (hasDerivAt_const ν 1).add (hasDerivAt_id ν)
  have hd2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (Real.exp (-ν) * (-1)) ν :=
    (hasDerivAt_id ν).neg.exp
  have hdf : HasDerivAt f (0 - ((0 + 1) * Real.exp (-ν) + (1 + ν) * (Real.exp (-ν) * (-1)))) ν :=
    (hasDerivAt_const ν 1).sub (hd1.mul hd2)
  rw [hdf.deriv]
  have heq : 0 - ((0 + 1) * Real.exp (-ν) + (1 + ν) * (Real.exp (-ν) * (-1))) =
      ν * Real.exp (-ν) := by ring
  rw [heq]
  exact mul_pos hν (Real.exp_pos (-ν))

private lemma counterexampleB_eq_setIntegral (ν : ℝ) :
    ν ^ 2 * biParabolicKernel 1 (counterexampleInterval.indicator 1) ν =
      ∫ s in counterexampleInterval, ν ^ 2 * (Real.exp (-(1 - s) * ν) * (1 - s)) := by
  rw [biParabolicKernel_def, ← integral_const_mul]
  have hsub : counterexampleInterval ⊆ Set.Ioo 0 1 :=
    Set.Ioo_subset_Ioo (by norm_num) (by norm_num)
  have heq : (fun s ↦ ν ^ 2 * (Real.exp (-(1 - s) * ν) * (1 - s) *
        counterexampleInterval.indicator 1 s)) =
      counterexampleInterval.indicator
        (fun s ↦ ν ^ 2 * (Real.exp (-(1 - s) * ν) * (1 - s))) := by
    ext s
    by_cases hs : s ∈ counterexampleInterval <;> simp [hs]
  have hmeasJ : MeasurableSet counterexampleInterval := measurableSet_Ioo
  rw [heq, integral_indicator hmeasJ, Measure.restrict_restrict hmeasJ,
    Set.inter_eq_self_of_subset_left hsub]

private lemma counterexampleB_nonneg (ν : ℝ) :
    0 ≤ ν ^ 2 * biParabolicKernel 1 (counterexampleInterval.indicator 1) ν := by
  rw [counterexampleB_eq_setIntegral]
  refine setIntegral_nonneg measurableSet_Ioo fun s hs ↦ ?_
  have hs1 : 0 < 1 - s := by linarith [hs.2]
  positivity

private lemma counterexampleB_at_two :
    (2 : ℝ) ^ 2 * biParabolicKernel 1 (counterexampleInterval.indicator 1) 2 ≤ 1 / 512 := by
  rw [counterexampleB_eq_setIntegral]
  have hint := continuous_integrableOn_counterexampleInterval
    (f := fun s ↦ (2 : ℝ) ^ 2 * (Real.exp (-(1 - s) * 2) * (1 - s))) (by fun_prop)
  have hconst := continuous_integrableOn_counterexampleInterval
    (f := fun _ ↦ (1 / 8 : ℝ)) continuous_const
  calc
    (∫ s in counterexampleInterval, (2 : ℝ) ^ 2 * (Real.exp (-(1 - s) * 2) * (1 - s)))
        ≤ ∫ _ in counterexampleInterval, (1 / 8 : ℝ) := by
          refine setIntegral_mono_on hint hconst measurableSet_Ioo fun s hs ↦ ?_
          have hs_hi : 1 - s ≤ 1 / 32 := by linarith [hs.1]
          have hs_lo : 0 ≤ 1 - s := by linarith [hs.2]
          have hexp : Real.exp (-(1 - s) * 2) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by linarith)
          have hprod : Real.exp (-(1 - s) * 2) * (1 - s) ≤ 1 * (1 / 32) :=
            mul_le_mul hexp hs_hi hs_lo zero_le_one
          linarith
    _ = 1 / 512 := by
          rw [setIntegral_const, Measure.real, counterexampleInterval, Real.volume_Ioo,
            ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]
          norm_num

private lemma counterexampleB_at_64 :
    1 / 8 < (64 : ℝ) ^ 2 * biParabolicKernel 1 (counterexampleInterval.indicator 1) 64 := by
  rw [counterexampleB_eq_setIntegral]
  have hint := continuous_integrableOn_counterexampleInterval
    (f := fun s ↦ (64 : ℝ) ^ 2 * (Real.exp (-(1 - s) * 64) * (1 - s))) (by fun_prop)
  have hconst := continuous_integrableOn_counterexampleInterval
    (f := fun _ ↦ 64 * Real.exp (-2)) continuous_const
  have hge : Real.exp (-2) ≤
      ∫ s in counterexampleInterval, (64 : ℝ) ^ 2 * (Real.exp (-(1 - s) * 64) * (1 - s)) := by
    calc
      Real.exp (-2) = ∫ _ in counterexampleInterval, 64 * Real.exp (-2) := by
        rw [setIntegral_const, Measure.real, counterexampleInterval, Real.volume_Ioo,
          ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]
        ring
      _ ≤ ∫ s in counterexampleInterval, (64 : ℝ) ^ 2 * (Real.exp (-(1 - s) * 64) * (1 - s)) := by
        refine setIntegral_mono_on hconst hint measurableSet_Ioo fun s hs ↦ ?_
        have hs_lo : 1 / 64 ≤ 1 - s := by linarith [hs.2]
        have hs_hi : 1 - s ≤ 1 / 32 := by linarith [hs.1]
        have hexp : Real.exp (-2) ≤ Real.exp (-(1 - s) * 64) :=
          Real.exp_le_exp.mpr (by linarith)
        have hprod : Real.exp (-2) * (1 / 64) ≤ Real.exp (-(1 - s) * 64) * (1 - s) :=
          mul_le_mul hexp hs_lo (by norm_num) (Real.exp_pos _).le
        linarith
  have hexp_gt : 1 / 8 < Real.exp (-2) := by
    rw [Real.exp_neg, one_div]
    exact inv_strictAnti₀ (Real.exp_pos 2) exp_two_bounds.2
  exact lt_of_lt_of_le hexp_gt hge

private lemma counterexampleB_le_div {ν : ℝ} (hν : 0 < ν) :
    ν ^ 2 * biParabolicKernel 1 (counterexampleInterval.indicator 1) ν ≤ 384 / ν := by
  rw [counterexampleB_eq_setIntegral]
  have hint := continuous_integrableOn_counterexampleInterval
    (f := fun s ↦ ν ^ 2 * (Real.exp (-(1 - s) * ν) * (1 - s))) (by fun_prop)
  have hconst := continuous_integrableOn_counterexampleInterval
    (f := fun _ ↦ 24576 / ν) continuous_const
  calc
    (∫ s in counterexampleInterval, ν ^ 2 * (Real.exp (-(1 - s) * ν) * (1 - s)))
        ≤ ∫ _ in counterexampleInterval, 24576 / ν := by
          refine setIntegral_mono_on hint hconst measurableSet_Ioo fun s hs ↦ ?_
          have hs_lo : 1 / 64 ≤ 1 - s := by linarith [hs.2]
          have hs_pos : 0 < 1 - s := by linarith
          let y : ℝ := (1 - s) * ν
          have hy_pos : 0 < y := mul_pos hs_pos hν
          have hsum := Real.sum_le_exp_of_nonneg hy_pos.le 4
          have hcub : y ^ 3 / 6 ≤ Real.exp y := by
            have h0 : 0 ≤ y ^ 2 / 2 := by positivity
            have hterms : (∑ i ∈ Finset.range 4, y ^ i / (i.factorial : ℝ)) =
                1 + y + y ^ 2 / 2 + y ^ 3 / 6 := by
              simp [Finset.sum_range_succ, Nat.factorial]
            linarith
          have hexp_le : Real.exp (-y) ≤ 6 / y ^ 3 := by
            rw [Real.exp_neg, le_div_iff₀ (pow_pos hy_pos 3), inv_mul_le_iff₀ (Real.exp_pos y)]
            linarith [hcub]
          have hstep1 : ν ^ 2 * (Real.exp (-(1 - s) * ν) * (1 - s)) ≤
              ν ^ 2 * ((6 / y ^ 3) * (1 - s)) := by
            rw [show -(1 - s) * ν = -y by simp only [y]; ring]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hexp_le hs_pos.le) (sq_nonneg ν)
          have hstep2 : ν ^ 2 * ((6 / y ^ 3) * (1 - s)) = 6 / ((1 - s) ^ 2 * ν) := by
            simp only [y]
            field_simp [hs_pos.ne', hν.ne']
          have hsq : (1 / 64 : ℝ) ^ 2 ≤ (1 - s) ^ 2 :=
            pow_le_pow_left₀ (by norm_num) hs_lo 2
          have hstep3 : 6 / ((1 - s) ^ 2 * ν) ≤ 24576 / ν := by
            have hden : (1 / 4096 : ℝ) * ν ≤ (1 - s) ^ 2 * ν :=
              mul_le_mul_of_nonneg_right (by linarith) hν.le
            calc
              6 / ((1 - s) ^ 2 * ν) ≤ 6 / ((1 / 4096 : ℝ) * ν) :=
                div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
              _ = 24576 / ν := by ring
          exact hstep1.trans (hstep2.le.trans hstep3)
    _ = 384 / ν := by
          rw [setIntegral_const, Measure.real, counterexampleInterval, Real.volume_Ioo,
            ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]
          ring

private lemma exists_counterexample_param :
    ∃ cStar ∈ Set.Icc (0 : ℝ) 4, ∃ ν₁ > (2 : ℝ),
      ν₁ ^ 2 * biParabolicKernel 1 (counterexamplePsi cStar) ν₁ = 1 / 2 ∧
      ∀ ν ≥ 2,
        1 / 2 ≤ ν ^ 2 * biParabolicKernel 1 (counterexamplePsi cStar) ν ∧
        ν ^ 2 * biParabolicKernel 1 (counterexamplePsi cStar) ν ≤ 2 := by
  have hone_int : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioo 0 1) volume :=
    integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have hind_int : IntegrableOn (counterexampleInterval.indicator 1) (Set.Ioo 0 1) volume :=
    hone_int.indicator measurableSet_Ioo
  let A : ℝ → ℝ := fun ν ↦ 1 - (1 + ν) * Real.exp (-ν)
  let B : ℝ → ℝ := fun ν ↦ ν ^ 2 * biParabolicKernel 1 (counterexampleInterval.indicator 1) ν
  have hA_cont : Continuous A := by fun_prop
  have hB_cont : Continuous B :=
    (continuous_pow 2).mul (continuous_biParabolicKernel_of_integrableOn zero_lt_one hind_int)
  have hker_decomp (c ν : ℝ) :
      ν ^ 2 * biParabolicKernel 1 (counterexamplePsi c) ν = A ν - c * B ν := by
    have hpsi_eq : counterexamplePsi c =
        (fun _ : ℝ ↦ (1 : ℝ)) - c • counterexampleInterval.indicator 1 := by
      ext s; simp [counterexamplePsi]
    rw [hpsi_eq, biParabolicKernel_sub zero_lt_one hone_int (hind_int.smul c),
      biParabolicKernel_smul, mul_sub, counterexampleKernel_const]
    simp only [A, B]; ring
  have hA_two : 4 / 7 ≤ A 2 := by
    have hexp : Real.exp (-2) ≤ 1 / 7 := by
      rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) exp_two_bounds.1
    dsimp only [A]; linarith only [hexp]
  have hA_ge {ν : ℝ} (hν : 2 ≤ ν) : 4 / 7 ≤ A ν :=
    hA_two.trans (strictMonoOn_const_kernel.monotoneOn
      (Set.mem_Ici.mpr (by norm_num)) (Set.mem_Ici.mpr (by linarith only [hν])) hν)
  have hA_lt_one {ν : ℝ} (hν : 0 ≤ ν) : A ν < 1 := by
    dsimp only [A]
    have hpos : 0 < (1 + ν) * Real.exp (-ν) := mul_pos (by linarith only [hν]) (Real.exp_pos (-ν))
    linarith only [hpos]
  let K : Set ℝ := Set.Icc (2 : ℝ) 24576
  have hK_ne : K.Nonempty := ⟨2, by norm_num [K]⟩
  let f : ℝ → ℝ → ℝ := fun c ν ↦ A ν - c * B ν
  have hf_cont (c : ℝ) : Continuous (f c) := hA_cont.sub (continuous_const.mul hB_cont)
  let m : ℝ → ℝ := fun c ↦ sInf (f c '' K)
  have hm_attains (c : ℝ) : ∃ ν ∈ K, f c ν = m c ∧ ∀ x ∈ K, m c ≤ f c x := by
    have hcomp : IsCompact (f c '' K) := isCompact_Icc.image (hf_cont c)
    obtain ⟨ν, hνK, hνeq⟩ := hcomp.sInf_mem (hK_ne.image (f c))
    exact ⟨ν, hνK, hνeq, fun x hx ↦ csInf_le hcomp.bddBelow ⟨x, hx, rfl⟩⟩
  have hB_le_K {ν : ℝ} (hν : ν ∈ K) : B ν ≤ 192 :=
    (counterexampleB_le_div (by linarith only [hν.1])).trans
      ((div_le_iff₀ (by linarith only [hν.1])).mpr (by linarith only [hν.1]))
  have hm_step (c₁ c₂ : ℝ) : m c₁ - m c₂ ≤ 192 * |c₁ - c₂| := by
    obtain ⟨ν₂, hν₂, hmin₂, _⟩ := hm_attains c₂
    obtain ⟨_, _, _, hle₁⟩ := hm_attains c₁
    have h1 := hle₁ ν₂ hν₂
    have hdiff : f c₁ ν₂ - f c₂ ν₂ ≤ 192 * |c₁ - c₂| := by
      calc
        f c₁ ν₂ - f c₂ ν₂ = (c₂ - c₁) * B ν₂ := by simp only [f]; ring
        _ ≤ |c₂ - c₁| * B ν₂ :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (counterexampleB_nonneg ν₂)
        _ = B ν₂ * |c₁ - c₂| := by rw [abs_sub_comm, mul_comm]
        _ ≤ 192 * |c₁ - c₂| := mul_le_mul_of_nonneg_right (hB_le_K hν₂) (abs_nonneg _)
    linarith only [hmin₂, h1, hdiff]
  have hm_cont : Continuous m := by
    refine (LipschitzWith.of_dist_le_mul (K := 192) fun c₁ c₂ ↦ ?_).continuous
    rw [NNReal.coe_ofNat, Real.dist_eq, Real.dist_eq, abs_sub_le_iff]
    exact ⟨hm_step c₁ c₂, by simpa only [abs_sub_comm] using hm_step c₂ c₁⟩
  have hm0 : 1 / 2 < m 0 := by
    obtain ⟨ν₀, hν₀, hmin₀, _⟩ := hm_attains 0
    have hge := hA_ge hν₀.1
    have hf0 : f 0 ν₀ = A ν₀ := by simp [f]
    linarith only [hmin₀, hge, hf0]
  have hm4 : m 4 < 1 / 2 := by
    obtain ⟨_, _, _, hle4⟩ := hm_attains 4
    have hle := hle4 64 (by norm_num [K])
    have hA64 : A 64 < 1 := hA_lt_one (by norm_num)
    have hB64 : 1 / 8 < B 64 := counterexampleB_at_64
    have hf4 : f 4 64 = A 64 - 4 * B 64 := rfl
    linarith only [hle, hA64, hB64, hf4]
  obtain ⟨cStar, hcStar_mem, hcStar_eq⟩ :=
    intermediate_value_uIcc (a := (0 : ℝ)) (b := 4) hm_cont.continuousOn
      (Set.mem_uIcc.mpr (Or.inr ⟨hm4.le, hm0.le⟩))
  rw [Set.uIcc_of_le (by norm_num)] at hcStar_mem
  obtain ⟨ν₁, hν₁K, hν₁_eq, hν₁_min⟩ := hm_attains cStar
  have hf_two_gt : 1 / 2 < f cStar 2 := by
    have hcB : cStar * B 2 ≤ 4 * (1 / 512) :=
      mul_le_mul hcStar_mem.2 counterexampleB_at_two (counterexampleB_nonneg 2) (by norm_num)
    have hdef : f cStar 2 = A 2 - cStar * B 2 := rfl
    linarith only [hdef, hA_two, hcB]
  have hν₁_gt : 2 < ν₁ := by
    refine lt_of_le_of_ne hν₁K.1 fun heq ↦ ?_
    have hval : f cStar 2 = 1 / 2 := (congrArg (f cStar) heq).trans (hν₁_eq.trans hcStar_eq)
    linarith only [hf_two_gt, hval]
  refine ⟨cStar, hcStar_mem, ν₁, hν₁_gt, ?_, fun ν hν ↦ ?_⟩
  · rw [hker_decomp]; exact hν₁_eq.trans hcStar_eq
  · rw [hker_decomp]
    have hdef : f cStar ν = A ν - cStar * B ν := rfl
    refine ⟨?_, ?_⟩
    · by_cases hle : ν ≤ 24576
      · have hmin := hν₁_min ν ⟨hν, hle⟩
        linarith only [hdef, hmin, hcStar_eq]
      · push Not at hle
        have hB_far : B ν ≤ 1 / 64 :=
          (counterexampleB_le_div (by linarith only [hν])).trans
            ((div_le_iff₀ (by linarith only [hν])).mpr (by linarith only [hle]))
        have hcB : cStar * B ν ≤ 4 * (1 / 64) :=
          mul_le_mul hcStar_mem.2 hB_far (counterexampleB_nonneg ν) (by norm_num)
        have hAge := hA_ge hν
        linarith only [hdef, hcB, hAge]
    · have hcB : 0 ≤ cStar * B ν := mul_nonneg hcStar_mem.1 (counterexampleB_nonneg ν)
      have hAlt : A ν < 1 := hA_lt_one (by linarith only [hν])
      linarith only [hdef, hcB, hAlt]

/-- Counterexample showing that the strict radial inequality `<` does not hold in general on
`outerSublevelSet` even when all standing integrability, positive-measure support,
endpoint limit, uniform boundedness, and two-sided kernel bounds are satisfied. -/
theorem exists_counterexample_outerSublevelSet_strict_gt :
    ∃ (ψ : ℝ → ℝ) (P h₀ ρ : ℝ),
      0 < P ∧ 0 < h₀ ∧ 0 < ρ ∧
      IntegrableOn ψ (Set.Ioo 0 1) volume ∧
      0 < volume (supportTimeSet 1 ψ) ∧
      Tendsto (fun τ ↦ τ ^ (0 : ℝ) * ψ (1 - τ)) (𝓝[>] 0) (𝓝 1) ∧
      (∀ τ ∈ Set.Ioo 0 1, |τ ^ (0 : ℝ) * ψ (1 - τ)| ≤ P) ∧
      (∀ ν ≥ h₀,
        (1 / 2) * ν ^ ((0 : ℝ) - 2) * |(1 : ℝ) * Real.Gamma (2 - 0)| ≤ |biParabolicKernel 1 ψ ν| ∧
        |biParabolicKernel 1 ψ ν| ≤ 2 * ν ^ ((0 : ℝ) - 2) * |(1 : ℝ) * Real.Gamma (2 - 0)|) ∧
      ¬ (outerSublevelSet 1 1 1 ψ h₀ ρ ⊆
        {z : EuclideanSpace ℝ (Fin 1) |
          outerCutoffConst 1 0 1 * ρ ^ ((-1 : ℝ) / (2 * 1 * (2 - 0))) < ‖z‖}) := by
  obtain ⟨cStar, hcStar_mem, ν₁, hν₁_gt, hρ_eq_raw, hf_all⟩ := exists_counterexample_param
  have hone_int : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioo 0 1) volume :=
    integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have hind_int : IntegrableOn (counterexampleInterval.indicator 1) (Set.Ioo 0 1) volume :=
    hone_int.indicator measurableSet_Ioo
  let ψ : ℝ → ℝ := counterexamplePsi cStar
  let ρ : ℝ := biParabolicKernel 1 ψ ν₁
  have hν₁_pos : 0 < ν₁ := by linarith only [hν₁_gt]
  have hρ_eq : ν₁ ^ 2 * ρ = 1 / 2 := hρ_eq_raw
  have hρ_pos : 0 < ρ := by nlinarith only [hρ_eq, sq_pos_of_pos hν₁_pos]
  have hΓ2 : Real.Gamma (2 - (0 : ℝ)) = 1 := by
    rw [sub_zero, show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one,
      one_mul]
  refine ⟨ψ, 5, 2, ρ, by norm_num, by norm_num, hρ_pos, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hpsi_eq : ψ = (fun _ : ℝ ↦ (1 : ℝ)) - cStar • counterexampleInterval.indicator 1 := by
      ext s; simp [ψ, counterexamplePsi]
    rw [hpsi_eq]
    exact hone_int.sub (hind_int.smul cStar)
  · have hsub : Set.Ioo (0 : ℝ) (1 / 2) ⊆ supportTimeSet 1 ψ := by
      intro s hs
      rw [mem_supportTimeSet_iff]
      refine ⟨hs.1, by linarith only [hs.2], ?_⟩
      have hs_not : s ∉ counterexampleInterval := fun hmem ↦ by
        rw [counterexampleInterval] at hmem; linarith only [hs.2, hmem.1]
      simp [ψ, counterexamplePsi, hs_not]
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (by norm_num)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 64)] with τ hτ
    have hnot : 1 - τ ∉ counterexampleInterval := fun hmem ↦ by
      rw [counterexampleInterval] at hmem; linarith only [hτ.2, hmem.2]
    simp [ψ, counterexamplePsi, hnot]
  · intro τ _
    rw [Real.rpow_zero, one_mul]
    by_cases hmem : 1 - τ ∈ counterexampleInterval
    · simp only [ψ, counterexamplePsi, Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
      rw [abs_le]
      exact ⟨by linarith only [hcStar_mem.2], by linarith only [hcStar_mem.1]⟩
    · simp only [ψ, counterexamplePsi, Set.indicator_of_notMem hmem, mul_zero, sub_zero]
      norm_num
  · intro ν hν
    have hν_pos : 0 < ν := by linarith only [hν]
    obtain ⟨hlo, hhi⟩ := hf_all ν hν
    have hker_pos : 0 < biParabolicKernel 1 ψ ν := by
      nlinarith only [hlo, sq_pos_of_pos hν_pos]
    have hrpow : ν ^ ((0 : ℝ) - 2) = (ν ^ 2)⁻¹ := by
      rw [zero_sub, Real.rpow_neg hν_pos.le, Real.rpow_two]
    rw [hΓ2, mul_one, abs_one, mul_one, hrpow, abs_of_pos hker_pos]
    exact ⟨by simpa [inv_mul_cancel_left₀ (sq_pos_of_pos hν_pos).ne', mul_comm] using
        mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr (sq_nonneg ν)),
      by simpa [inv_mul_cancel_left₀ (sq_pos_of_pos hν_pos).ne', mul_comm] using
        mul_le_mul_of_nonneg_left hhi (inv_nonneg.mpr (sq_nonneg ν))⟩
  · intro hsub_strict
    let z : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ ν₁ ^ (1 / 2 : ℝ))
    have hz_norm : ‖z‖ = ν₁ ^ (1 / 2 : ℝ) := by
      have hr_pos : 0 < ν₁ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hν₁_pos _
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
      change √(‖ν₁ ^ (1 / 2 : ℝ)‖ ^ 2) = ν₁ ^ (1 / 2 : ℝ)
      rw [Real.norm_eq_abs, sq_abs, Real.sqrt_sq hr_pos.le]
    have hz_sq : ‖z‖ ^ (2 * (1 : ℝ)) = ν₁ := by
      rw [hz_norm, ← Real.rpow_mul hν₁_pos.le]; norm_num
    have hz_mem : z ∈ outerSublevelSet 1 1 1 ψ 2 ρ := by
      rw [mem_outerSublevelSet_iff, hz_sq, abs_of_pos hρ_pos]
      exact ⟨le_rfl, hν₁_gt⟩
    have hstrict := hsub_strict hz_mem
    rw [Set.mem_ofPred_eq] at hstrict
    have hρ_val : ρ = (1 / 2) * ν₁ ^ (-2 : ℝ) := by
      rw [Real.rpow_neg hν₁_pos.le, Real.rpow_two]
      field_simp [hν₁_pos.ne']; linarith only [hρ_eq]
    have hcut_val : outerCutoffConst 1 0 1 = (1 / 2 : ℝ) ^ (1 / 4 : ℝ) := by
      rw [outerCutoffConst_def, hΓ2, abs_one, mul_one, mul_one]; norm_num
    have hexp_val : ((-1 : ℝ) / (2 * 1 * (2 - 0))) = -1 / 4 := by norm_num
    have heq_rhs : outerCutoffConst 1 0 1 * ρ ^ ((-1 : ℝ) / (2 * 1 * (2 - 0))) = ‖z‖ := by
      rw [hcut_val, hexp_val, hρ_val, hz_norm,
        Real.mul_rpow (by norm_num) (Real.rpow_nonneg hν₁_pos.le _),
        ← Real.rpow_mul hν₁_pos.le, show (-2 : ℝ) * (-1 / 4) = 1 / 2 by norm_num,
        ← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2),
        show (1 / 4 : ℝ) + (-1 / 4) = 0 by norm_num, Real.rpow_zero, one_mul]
    rw [heq_rhs] at hstrict
    exact lt_irrefl ‖z‖ hstrict

end OuterSublevelBound

end Papers.arxiv_2509_24470

end
