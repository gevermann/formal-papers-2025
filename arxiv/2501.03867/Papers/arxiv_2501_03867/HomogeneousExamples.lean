module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Fournier,
   "On gelation for the Smoluchowski equation", arXiv:2501.03867 (v1),
   https://arxiv.org/abs/2501.03867. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2501_03867.Gelation

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Homogeneous Kernels and Explicit Gelation Examples for the Smoluchowski Equation

This module formalizes Remark `hom` (`\label{hom}`) and Example `ex` (`\label{ex}`) of
Nicolas Fournier, *On gelation for the Smoluchowski equation* (`arXiv:2501.03867v1`), deriving
concrete finite-time gelation criteria under standard Lean axioms from the slab integrability
criterion `HasGelationSlabCondition`:

1. **Continuous homogeneous kernels (`Remark hom`)**: If $K : (0, \infty)^2 \to \mathbb{R}_+$ is
   continuous, $\gamma$-homogeneous ($K(\lambda x, \lambda y) = \lambda^\gamma K(x, y)$) with
   $\gamma > 1$, and $K(1, 1) > 0$, then $H(a) = a^{1+\gamma} \inf_{[1, r]^2} K$ satisfies the
   slab integrability condition `HasGelationSlabCondition K x₀ r` for every $x_0 > 0$ and suitable
   $r > 1$, so every weak solution with $0 < M_1(f_0) < \infty$ gels in finite time.
2. **Explicit comparison kernels (`Example ex`)**: For $\gamma > 1$, $\varepsilon > 0$, and
   $\theta \ge 0$, the four kernels
   * $K_1(x, y) = (x \wedge y)^\gamma (x \wedge y / x \vee y)^\theta$,
   * $K_2(x, y) = (x \wedge y) (x \wedge y / x \vee y)^\theta \log^{2+\varepsilon}(1 + x \wedge y)$,
   * $K_3(x, y) = (x \wedge y)^\gamma (x \wedge y / x \vee y - 1/2)_+^\theta$,
   * $K_4(x, y) = (x \wedge y) (x \wedge y / x \vee y - 1/2)_+^\theta
     \log^{2+\varepsilon}(1 + x \wedge y)$
   satisfy `HasGelationSlabCondition` for every $x_0 > 0$ (with any $r > 1$ for $K_1, K_2$ and
   any $r \in (1, 2)$ for $K_3, K_4$), ensuring finite-time gelation for any measurable symmetric
   kernel dominating one of $K_1, \dots, K_4$.

## Main declarations

* `Papers.«arxiv-2501.03867».IsHomogeneousKernel`,
  `Papers.«arxiv-2501.03867».slabLowerBound_of_isHomogeneousKernel`,
  `Papers.«arxiv-2501.03867».hasGelationSlabCondition_of_continuous_homogeneous`,
  `Papers.«arxiv-2501.03867».IsWeakSolution.isGelling_of_continuous_homogeneous`: positive
  $\gamma$-homogeneity on $(0, \infty)^2$, scaling identity for $H(a)$, slab condition, and
  finite-time gelation for continuous homogeneous kernels of degree $\gamma > 1$.
* `Papers.«arxiv-2501.03867».exampleKernel1`, `Papers.«arxiv-2501.03867».exampleKernel2`,
  `Papers.«arxiv-2501.03867».exampleKernel3`, `Papers.«arxiv-2501.03867».exampleKernel4`: the four
  comparison minorant kernels of Example `ex`, together with their `IsMeasurableSymmKernel`,
  `slabLowerBound`, `HasGelationSlabCondition`, dominated `HasGelationSlabCondition`, and
  `IsWeakSolution.isGelling_of_ge_exampleKernel1..4` theorems.

## Source correspondence

* `main.tex` (`arXiv:2501.03867v1`):
  * Remark `\label{hom}` (lines 268–284): `IsHomogeneousKernel`,
    `slabLowerBound_of_isHomogeneousKernel`, `hasGelationSlabCondition_of_continuous_homogeneous`,
    `IsWeakSolution.isGelling_of_continuous_homogeneous`.
  * Example `\label{ex}` (lines 287–298): `exampleKernel1`–`exampleKernel4`,
    `hasGelationSlabCondition_exampleKernel1`–`hasGelationSlabCondition_exampleKernel4`,
    `hasGelationSlabCondition_of_ge_exampleKernel1`–
    `hasGelationSlabCondition_of_ge_exampleKernel4`,
    `IsWeakSolution.isGelling_of_ge_exampleKernel1`–
    `IsWeakSolution.isGelling_of_ge_exampleKernel4`.
-/

@[expose] public section

namespace Papers.arxiv_2501_03867

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

/-! ### Section 1: Continuous Homogeneous Kernels (Remark `hom`) -/

section Homogeneous

/-- A binary kernel $K : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ is positively
$\gamma$-homogeneous on $(0, \infty)^2$ if $K(\lambda x, \lambda y) = \lambda^\gamma K(x, y)$
for all $\lambda, x, y > 0$. -/
def IsHomogeneousKernel (K : ℝ → ℝ → ℝ) (γ : ℝ) : Prop :=
  ∀ ⦃lam x y : ℝ⦄, 0 < lam → 0 < x → 0 < y → K (lam * x) (lam * y) = lam ^ γ * K x y

/-- Definitional unfolding of `IsHomogeneousKernel`. -/
lemma isHomogeneousKernel_def (K : ℝ → ℝ → ℝ) (γ : ℝ) :
    IsHomogeneousKernel K γ ↔
      ∀ ⦃lam x y : ℝ⦄, 0 < lam → 0 < x → 0 < y → K (lam * x) (lam * y) = lam ^ γ * K x y :=
  Iff.rfl

@[simp, grind =]
lemma isHomogeneousKernel_iff {K : ℝ → ℝ → ℝ} {γ : ℝ} :
    IsHomogeneousKernel K γ ↔
      ∀ ⦃lam x y : ℝ⦄, 0 < lam → 0 < x → 0 < y → K (lam * x) (lam * y) = lam ^ γ * K x y :=
  Iff.rfl

private lemma unit_slab_set_nonempty {K : ℝ → ℝ → ℝ} {r : ℝ} (hr : 1 < r) :
    {z : ℝ | ∃ x ∈ Icc 1 r, ∃ y ∈ Icc 1 r, z = K x y}.Nonempty :=
  ⟨K 1 1, 1, left_mem_Icc.mpr hr.le, 1, left_mem_Icc.mpr hr.le, rfl⟩

private lemma unit_slab_set_bddBelow {K : ℝ → ℝ → ℝ} (hK : IsMeasurableSymmKernel K) {r : ℝ} :
    BddBelow {z : ℝ | ∃ x ∈ Icc 1 r, ∃ y ∈ Icc 1 r, z = K x y} :=
  ⟨0, by
    rintro z ⟨x, hx, y, hy, rfl⟩
    exact hK.nonneg (zero_lt_one.trans_le hx.1) (zero_lt_one.trans_le hy.1)⟩

private lemma aemeasurable_of_eqOn_Ioi {f g : ℝ → ℝ} {x₀ : ℝ}
    (hg : Measurable g) (heq : ∀ a ∈ Ioi x₀, f a = g a) :
    AEMeasurable f (volume.restrict (Ioi x₀)) :=
  hg.aemeasurable.congr
    (ae_restrict_of_forall_mem measurableSet_Ioi fun a ha ↦ (heq a ha).symm)

private lemma invSqrtSlabIntegral_lt_top_of_le_integrableOn {K : ℝ → ℝ → ℝ} {x₀ r : ℝ}
    {g : ℝ → ℝ} (hg_int : IntegrableOn g (Ioi x₀) volume)
    (hg_nn : ∀ a ∈ Ioi x₀, 0 ≤ g a)
    (hH_pos : ∀ a ∈ Ioi x₀, 0 < slabLowerBound K r a)
    (hbound : ∀ a ∈ Ioi x₀, (slabLowerBound K r a) ^ (-(1 / 2 : ℝ)) ≤ g a) :
    invSqrtSlabIntegral K x₀ r < ⊤ := by
  rw [invSqrtSlabIntegral_def]
  calc ∫⁻ a in Ioi x₀, (ENNReal.ofReal (slabLowerBound K r a)) ^ (-(1 / 2 : ℝ))
      ≤ ∫⁻ a in Ioi x₀, ENNReal.ofReal (g a) := by
        refine setLIntegral_mono' measurableSet_Ioi fun a ha ↦ ?_
        have hpos : (ENNReal.ofReal (slabLowerBound K r a)) ^ (-(1 / 2 : ℝ)) =
            ENNReal.ofReal ((slabLowerBound K r a) ^ (-(1 / 2 : ℝ))) :=
          ENNReal.ofReal_rpow_of_pos (hH_pos a ha)
        rw [hpos]
        exact ENNReal.ofReal_le_ofReal (hbound a ha)
    _ = ∫⁻ a in Ioi x₀, ‖g a‖ₑ ∂volume :=
        setLIntegral_congr_fun measurableSet_Ioi
          fun a ha ↦ (Real.eNorm_eq_ofReal (hg_nn a ha)).symm
    _ < ⊤ := hg_int.hasFiniteIntegral

/-- Scaling identity for the slab lower bound of a $\gamma$-homogeneous kernel: for all $r > 1$
and $a > 0$,
$$H(a) = a^{1 + \gamma} \inf\{K(x, y) : x, y \in [1, r]\}.$$ -/
theorem slabLowerBound_of_isHomogeneousKernel {K : ℝ → ℝ → ℝ} {γ r a : ℝ}
    (hK : IsMeasurableSymmKernel K) (hHom : IsHomogeneousKernel K γ)
    (hr : 1 < r) (ha : 0 < a) :
    slabLowerBound K r a =
      a ^ (1 + γ) * sInf {z : ℝ | ∃ x ∈ Icc 1 r, ∃ y ∈ Icc 1 r, z = K x y} := by
  let S₁ : Set ℝ := {z : ℝ | ∃ u ∈ Icc 1 r, ∃ v ∈ Icc 1 r, z = K u v}
  let Sa : Set ℝ := {z : ℝ | ∃ x ∈ Icc a (r * a), ∃ y ∈ Icc a (r * a), z = K x y}
  have hS₁_ne : S₁.Nonempty := unit_slab_set_nonempty hr
  have hS₁_bdd : BddBelow S₁ := unit_slab_set_bddBelow hK
  have hSa_ne : Sa.Nonempty := by
    have har : a ≤ r * a := by nlinarith
    exact ⟨K a a, a, left_mem_Icc.mpr har, a, left_mem_Icc.mpr har, rfl⟩
  have hSa_bdd : BddBelow Sa :=
    ⟨0, by rintro z ⟨x, hx, y, hy, rfl⟩; exact hK.nonneg (ha.trans_le hx.1) (ha.trans_le hy.1)⟩
  have hpow_pos : 0 < a ^ γ := Real.rpow_pos_of_pos ha γ
  have hsInf : sInf Sa = a ^ γ * sInf S₁ := by
    refine le_antisymm ?_ ?_
    · rw [← inv_mul_le_iff₀ hpow_pos]
      refine le_csInf hS₁_ne ?_
      rintro w ⟨u, hu, v, hv, rfl⟩
      rw [inv_mul_le_iff₀ hpow_pos]
      have hu_pos : 0 < u := zero_lt_one.trans_le hu.1
      have hv_pos : 0 < v := zero_lt_one.trans_le hv.1
      have hau : a * u ∈ Icc a (r * a) := ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
      have hav : a * v ∈ Icc a (r * a) := ⟨by nlinarith [hv.1], by nlinarith [hv.2]⟩
      exact csInf_le hSa_bdd ⟨a * u, hau, a * v, hav, (hHom ha hu_pos hv_pos).symm⟩
    · refine le_csInf hSa_ne ?_
      rintro z ⟨x, hx, y, hy, rfl⟩
      have hx_pos : 0 < x := ha.trans_le hx.1
      have hy_pos : 0 < y := ha.trans_le hy.1
      have hu : x / a ∈ Icc 1 r := ⟨(one_le_div ha).mpr hx.1, (div_le_iff₀ ha).mpr hx.2⟩
      have hv : y / a ∈ Icc 1 r := ⟨(one_le_div ha).mpr hy.1, (div_le_iff₀ ha).mpr hy.2⟩
      have hhom_xy : K x y = a ^ γ * K (x / a) (y / a) := by
        have h1 := hHom ha (div_pos hx_pos ha) (div_pos hy_pos ha)
        rwa [mul_div_cancel₀ x ha.ne', mul_div_cancel₀ y ha.ne'] at h1
      rw [hhom_xy]
      exact mul_le_mul_of_nonneg_left (csInf_le hS₁_bdd ⟨x / a, hu, y / a, hv, rfl⟩) hpow_pos.le
  change a * sInf Sa = a ^ (1 + γ) * sInf S₁
  rw [hsInf, ← mul_assoc, Real.rpow_add ha, Real.rpow_one]

/-- Remark `hom`: if $K$ is continuous on $(0, \infty)^2$, $\gamma$-homogeneous with $\gamma > 1$,
and $K(1, 1) > 0$, then for every $x_0 > 0$ there exists $r > 1$ satisfying
`HasGelationSlabCondition K x₀ r`. -/
theorem hasGelationSlabCondition_of_continuous_homogeneous {K : ℝ → ℝ → ℝ} {γ x₀ : ℝ}
    (hK : IsMeasurableSymmKernel K)
    (hcont : Continuous (fun p : Ioi (0 : ℝ) × Ioi (0 : ℝ) ↦ K p.1 p.2))
    (hHom : IsHomogeneousKernel K γ) (hγ : 1 < γ) (hdiag : 0 < K 1 1) (hx₀ : 0 < x₀) :
    ∃ r > 1, HasGelationSlabCondition K x₀ r := by
  let p₁ : Ioi (0 : ℝ) := ⟨1, zero_lt_one⟩
  have hnhds : (fun p : Ioi (0 : ℝ) × Ioi (0 : ℝ) ↦ K p.1 p.2) ⁻¹' Ioi (K 1 1 / 2) ∈
      𝓝 (p₁, p₁) :=
    (hcont.continuousAt (x := (p₁, p₁))).preimage_mem_nhds (Ioi_mem_nhds (half_lt_self hdiag))
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds
  rcases hnhds with ⟨U₁, hU₁, U₂, hU₂, hU⟩
  rw [Metric.mem_nhds_iff] at hU₁ hU₂
  rcases hU₁ with ⟨δ₁, hδ₁, hball₁⟩
  rcases hU₂ with ⟨δ₂, hδ₂, hball₂⟩
  let ε : ℝ := min (min δ₁ δ₂) 1 / 2
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have hε_lt₁ : ε < δ₁ := by
    have : min (min δ₁ δ₂) 1 ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
    dsimp [ε]; linarith
  have hε_lt₂ : ε < δ₂ := by
    have : min (min δ₁ δ₂) 1 ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
    dsimp [ε]; linarith
  refine ⟨1 + ε, by linarith, hx₀, by linarith, ?_, ?_⟩
  · let ρ : ℝ := sInf {z : ℝ | ∃ x ∈ Icc 1 (1 + ε), ∃ y ∈ Icc 1 (1 + ε), z = K x y}
    exact aemeasurable_of_eqOn_Ioi ((measurable_id.pow_const (1 + γ)).mul_const ρ)
      fun a ha ↦ slabLowerBound_of_isHomogeneousKernel hK hHom (by linarith) (hx₀.trans ha)
  · let ρ : ℝ := sInf {z : ℝ | ∃ x ∈ Icc 1 (1 + ε), ∃ y ∈ Icc 1 (1 + ε), z = K x y}
    have hρ_ge : K 1 1 / 2 ≤ ρ := by
      refine le_csInf (unit_slab_set_nonempty (by linarith)) ?_
      rintro z ⟨x, hx, y, hy, rfl⟩
      have hx_pos : 0 < x := zero_lt_one.trans_le hx.1
      have hy_pos : 0 < y := zero_lt_one.trans_le hy.1
      have hx_ball : (⟨x, hx_pos⟩ : Ioi (0 : ℝ)) ∈ Metric.ball p₁ δ₁ := by
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
        linarith [hx.2]
      have hy_ball : (⟨y, hy_pos⟩ : Ioi (0 : ℝ)) ∈ Metric.ball p₁ δ₂ := by
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy.1)]
        linarith [hy.2]
      have hmem : ((⟨x, hx_pos⟩ : Ioi (0 : ℝ)), (⟨y, hy_pos⟩ : Ioi (0 : ℝ))) ∈ U₁ ×ˢ U₂ :=
        ⟨hball₁ hx_ball, hball₂ hy_ball⟩
      have hlt : K 1 1 / 2 < K x y := hU hmem
      exact hlt.le
    have hρ_pos : 0 < ρ := by linarith
    have hint_rpow : IntegrableOn (fun a : ℝ ↦ a ^ (-(1 + γ) / 2)) (Ioi x₀) volume :=
      integrableOn_Ioi_rpow_of_lt (by linarith) hx₀
    have hg_int : IntegrableOn
        (fun a : ℝ ↦ ρ ^ (-(1 / 2 : ℝ)) * a ^ (-(1 + γ) / 2)) (Ioi x₀) volume :=
      hint_rpow.const_mul _
    refine invSqrtSlabIntegral_lt_top_of_le_integrableOn hg_int ?_ ?_ ?_
    · intro a ha
      exact mul_nonneg (Real.rpow_nonneg hρ_pos.le _)
        (Real.rpow_nonneg (hx₀.trans ha).le _)
    · intro a ha
      have ha_pos : 0 < a := hx₀.trans ha
      rw [slabLowerBound_of_isHomogeneousKernel hK hHom (by linarith) ha_pos]
      exact mul_pos (Real.rpow_pos_of_pos ha_pos _) hρ_pos
    · intro a ha
      have ha_pos : 0 < a := hx₀.trans ha
      rw [slabLowerBound_of_isHomogeneousKernel hK hHom (by linarith) ha_pos,
        Real.mul_rpow (Real.rpow_pos_of_pos ha_pos _).le hρ_pos.le,
        ← Real.rpow_mul ha_pos.le, mul_comm (ρ ^ (-(1 / 2 : ℝ)))]
      have hexp : (1 + γ) * -(1 / 2 : ℝ) = -(1 + γ) / 2 := by ring
      rw [hexp]

/-- Finite-time gelation for continuous $\gamma$-homogeneous kernels of degree $\gamma > 1$
satisfying $K(1, 1) > 0$. -/
theorem IsWeakSolution.isGelling_of_continuous_homogeneous {K : ℝ → ℝ → ℝ}
    {f : ℝ → Measure ℝ} {γ : ℝ} (hK : IsMeasurableSymmKernel K)
    (hcont : Continuous (fun p : Ioi (0 : ℝ) × Ioi (0 : ℝ) ↦ K p.1 p.2))
    (hHom : IsHomogeneousKernel K γ) (hγ : 1 < γ) (hdiag : 0 < K 1 1)
    (hf : IsWeakSolution K f) (hm_pos : 0 < moment 1 (f 0)) (hm : moment 1 (f 0) < ⊤) :
    IsGelling f :=
  hf.isGelling_of_minorant_slabCondition hK hK (fun _ _ _ _ ↦ le_rfl)
    (fun _ hx₀ ↦ hasGelationSlabCondition_of_continuous_homogeneous hK hcont hHom hγ hdiag hx₀)
    hm_pos hm

end Homogeneous

/-! ### Section 2: Comparison Kernels and Gelation Criteria (Example `ex`) -/

section Examples

/-- First comparison kernel of Example `ex`:
$K_1(x, y) = (x \wedge y)^\gamma \bigl(\frac{x \wedge y}{x \vee y}\bigr)^\theta$. -/
noncomputable def exampleKernel1 (γ θ x y : ℝ) : ℝ :=
  (min x y) ^ γ * (min x y / max x y) ^ θ

/-- Definitional unfolding of `exampleKernel1`. -/
lemma exampleKernel1_def (γ θ x y : ℝ) :
    exampleKernel1 γ θ x y = (min x y) ^ γ * (min x y / max x y) ^ θ := rfl

@[simp, grind =]
lemma exampleKernel1_apply (γ θ x y : ℝ) :
    exampleKernel1 γ θ x y = (min x y) ^ γ * (min x y / max x y) ^ θ := rfl

/-- Second comparison kernel of Example `ex`:
$K_2(x, y) = (x \wedge y) \bigl(\frac{x \wedge y}{x \vee y}\bigr)^\theta
\log^{2 + \varepsilon}(1 + x \wedge y)$. -/
noncomputable def exampleKernel2 (ε θ x y : ℝ) : ℝ :=
  min x y * (min x y / max x y) ^ θ * (Real.log (1 + min x y)) ^ (2 + ε)

/-- Definitional unfolding of `exampleKernel2`. -/
lemma exampleKernel2_def (ε θ x y : ℝ) :
    exampleKernel2 ε θ x y =
      min x y * (min x y / max x y) ^ θ * (Real.log (1 + min x y)) ^ (2 + ε) := rfl

@[simp, grind =]
lemma exampleKernel2_apply (ε θ x y : ℝ) :
    exampleKernel2 ε θ x y =
      min x y * (min x y / max x y) ^ θ * (Real.log (1 + min x y)) ^ (2 + ε) := rfl

/-- Third comparison kernel of Example `ex`:
$K_3(x, y) = (x \wedge y)^\gamma \bigl(\frac{x \wedge y}{x \vee y} - \frac{1}{2}\bigr)_+^\theta$. -/
noncomputable def exampleKernel3 (γ θ x y : ℝ) : ℝ :=
  (min x y) ^ γ * (max (min x y / max x y - 1 / 2) 0) ^ θ

/-- Definitional unfolding of `exampleKernel3`. -/
lemma exampleKernel3_def (γ θ x y : ℝ) :
    exampleKernel3 γ θ x y =
      (min x y) ^ γ * (max (min x y / max x y - 1 / 2) 0) ^ θ := rfl

@[simp, grind =]
lemma exampleKernel3_apply (γ θ x y : ℝ) :
    exampleKernel3 γ θ x y =
      (min x y) ^ γ * (max (min x y / max x y - 1 / 2) 0) ^ θ := rfl

/-- Fourth comparison kernel of Example `ex`:
$K_4(x, y) = (x \wedge y) \bigl(\frac{x \wedge y}{x \vee y} - \frac{1}{2}\bigr)_+^\theta
\log^{2 + \varepsilon}(1 + x \wedge y)$. -/
noncomputable def exampleKernel4 (ε θ x y : ℝ) : ℝ :=
  min x y * (max (min x y / max x y - 1 / 2) 0) ^ θ * (Real.log (1 + min x y)) ^ (2 + ε)

/-- Definitional unfolding of `exampleKernel4`. -/
lemma exampleKernel4_def (ε θ x y : ℝ) :
    exampleKernel4 ε θ x y =
      min x y * (max (min x y / max x y - 1 / 2) 0) ^ θ *
        (Real.log (1 + min x y)) ^ (2 + ε) := rfl

@[simp, grind =]
lemma exampleKernel4_apply (ε θ x y : ℝ) :
    exampleKernel4 ε θ x y =
      min x y * (max (min x y / max x y - 1 / 2) 0) ^ θ *
        (Real.log (1 + min x y)) ^ (2 + ε) := rfl

/-- Positive $\gamma$-homogeneity of `exampleKernel1 γ θ` on $(0, \infty)^2$. -/
theorem isHomogeneousKernel_exampleKernel1 (γ θ : ℝ) :
    IsHomogeneousKernel (exampleKernel1 γ θ) γ := by
  intro lam x y hlam hx hy
  have hmin : min (lam * x) (lam * y) = lam * min x y := (mul_min_of_nonneg x y hlam.le).symm
  have hmax : max (lam * x) (lam * y) = lam * max x y := (mul_max_of_nonneg x y hlam.le).symm
  simp only [exampleKernel1_apply, hmin, hmax]
  rw [mul_div_mul_left _ _ hlam.ne',
    Real.mul_rpow hlam.le (lt_min hx hy).le, mul_assoc]

private lemma continuous_subtype_min :
    Continuous (fun p : Ioi (0 : ℝ) × Ioi (0 : ℝ) ↦ min (p.1 : ℝ) (p.2 : ℝ)) :=
  (continuous_subtype_val.comp continuous_fst).min (continuous_subtype_val.comp continuous_snd)

private lemma continuous_subtype_max :
    Continuous (fun p : Ioi (0 : ℝ) × Ioi (0 : ℝ) ↦ max (p.1 : ℝ) (p.2 : ℝ)) :=
  (continuous_subtype_val.comp continuous_fst).max (continuous_subtype_val.comp continuous_snd)

private lemma continuous_subtype_ratio :
    Continuous (fun p : Ioi (0 : ℝ) × Ioi (0 : ℝ) ↦
      min (p.1 : ℝ) (p.2 : ℝ) / max (p.1 : ℝ) (p.2 : ℝ)) :=
  continuous_subtype_min.div continuous_subtype_max fun p ↦
    (lt_max_of_lt_left p.1.2).ne'

/-- `exampleKernel1 γ θ` is a measurable symmetric kernel on $(0, \infty)^2$. -/
theorem isMeasurableSymmKernel_exampleKernel1 (γ θ : ℝ) :
    IsMeasurableSymmKernel (exampleKernel1 γ θ) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ((continuous_subtype_min.rpow_const fun p ↦ Or.inl (lt_min p.1.2 p.2.2).ne').mul
      (continuous_subtype_ratio.rpow_const fun p ↦ Or.inl ?_)).measurable
    exact (div_pos (lt_min p.1.2 p.2.2) (lt_max_of_lt_left p.1.2)).ne'
  · intro x y hx hy
    exact mul_nonneg (Real.rpow_nonneg (lt_min hx hy).le _)
      (Real.rpow_nonneg (div_nonneg (lt_min hx hy).le (lt_max_of_lt_left hx).le) _)
  · intro x y _ _
    simp only [exampleKernel1_apply, min_comm, max_comm]

/-- `exampleKernel2 ε θ` is a measurable symmetric kernel on $(0, \infty)^2$. -/
theorem isMeasurableSymmKernel_exampleKernel2 (ε θ : ℝ) :
    IsMeasurableSymmKernel (exampleKernel2 ε θ) := by
  refine ⟨?_, ?_, ?_⟩
  · refine (((continuous_subtype_min.mul
      (continuous_subtype_ratio.rpow_const fun p ↦ Or.inl ?_)).mul
      (((continuous_const.add continuous_subtype_min).log fun p ↦ ?_).rpow_const
        fun p ↦ Or.inl ?_))).measurable
    · exact (div_pos (lt_min p.1.2 p.2.2) (lt_max_of_lt_left p.1.2)).ne'
    · dsimp; have := lt_min p.1.2 p.2.2; positivity
    · dsimp; exact (Real.log_pos (by linarith [lt_min p.1.2 p.2.2])).ne'
  · intro x y hx hy
    have hmin : 0 < min x y := lt_min hx hy
    exact mul_nonneg (mul_nonneg hmin.le
      (Real.rpow_nonneg (div_nonneg hmin.le (lt_max_of_lt_left hx).le) _))
      (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _)
  · intro x y _ _
    simp only [exampleKernel2_apply, min_comm, max_comm]

/-- `exampleKernel3 γ θ` is a measurable symmetric kernel on $(0, \infty)^2$ for $\theta \ge 0$. -/
theorem isMeasurableSymmKernel_exampleKernel3 (γ : ℝ) {θ : ℝ} (hθ : 0 ≤ θ) :
    IsMeasurableSymmKernel (exampleKernel3 γ θ) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ((continuous_subtype_min.rpow_const fun p ↦ Or.inl (lt_min p.1.2 p.2.2).ne').mul
      (((continuous_subtype_ratio.sub continuous_const).max continuous_const).rpow_const
        fun _ ↦ Or.inr hθ)).measurable
  · intro x y hx hy
    exact mul_nonneg (Real.rpow_nonneg (lt_min hx hy).le _)
      (Real.rpow_nonneg (le_max_right _ _) _)
  · intro x y _ _
    simp only [exampleKernel3_apply, min_comm, max_comm]

/-- `exampleKernel4 ε θ` is a measurable symmetric kernel on $(0, \infty)^2$ for $\theta \ge 0$. -/
theorem isMeasurableSymmKernel_exampleKernel4 (ε : ℝ) {θ : ℝ} (hθ : 0 ≤ θ) :
    IsMeasurableSymmKernel (exampleKernel4 ε θ) := by
  refine ⟨?_, ?_, ?_⟩
  · refine (((continuous_subtype_min.mul
      (((continuous_subtype_ratio.sub continuous_const).max continuous_const).rpow_const
        fun _ ↦ Or.inr hθ)).mul
      (((continuous_const.add continuous_subtype_min).log fun p ↦ ?_).rpow_const
        fun p ↦ Or.inl ?_))).measurable
    · dsimp; have := lt_min p.1.2 p.2.2; positivity
    · dsimp; exact (Real.log_pos (by linarith [lt_min p.1.2 p.2.2])).ne'
  · intro x y hx hy
    have hmin : 0 < min x y := lt_min hx hy
    exact mul_nonneg (mul_nonneg hmin.le
      (Real.rpow_nonneg (le_max_right _ _) _))
      (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _)
  · intro x y _ _
    simp only [exampleKernel4_apply, min_comm, max_comm]

private lemma slab_ratio_ge {r a x y : ℝ} (hr : 1 < r) (ha : 0 < a)
    (hx : x ∈ Icc a (r * a)) (hy : y ∈ Icc a (r * a)) :
    1 / r ≤ min x y / max x y := by
  have hmin : a ≤ min x y := le_min hx.1 hy.1
  have hmax_le : max x y ≤ r * a := max_le hx.2 hy.2
  have hmax_pos : 0 < max x y := lt_max_of_lt_left (ha.trans_le hx.1)
  have hra_pos : 0 < r * a := mul_pos (zero_lt_one.trans hr) ha
  calc 1 / r = a / (r * a) := by field_simp [ha.ne', (zero_lt_one.trans hr).ne']
    _ ≤ min x y / (r * a) := div_le_div_of_nonneg_right hmin hra_pos.le
    _ ≤ min x y / max x y := div_le_div_of_nonneg_left (ha.trans_le hmin).le hmax_pos hmax_le

private lemma slab_endpoint_mem {r a : ℝ} (hr : 1 < r) (ha : 0 < a) :
    a ∈ Icc a (r * a) ∧ r * a ∈ Icc a (r * a) := by
  have har : a ≤ r * a := by nlinarith
  exact ⟨left_mem_Icc.mpr har, right_mem_Icc.mpr har⟩

private lemma slab_endpoint_ratio {r a : ℝ} (hr : 1 < r) (ha : 0 < a) :
    min a (r * a) = a ∧ min a (r * a) / max a (r * a) = 1 / r := by
  have har : a ≤ r * a := by nlinarith
  rw [min_eq_left har, max_eq_right har]
  refine ⟨rfl, ?_⟩
  field_simp [ha.ne', (zero_lt_one.trans hr).ne']

/-- Exact slab lower bound for `exampleKernel1 γ θ`:
$H(a) = a^{1 + \gamma} (1 / r)^\theta$ for all $\gamma, \theta \ge 0$, $r > 1$, and $a > 0$. -/
theorem slabLowerBound_exampleKernel1 {γ θ r a : ℝ} (hγ : 0 ≤ γ) (hθ : 0 ≤ θ)
    (hr : 1 < r) (ha : 0 < a) :
    slabLowerBound (exampleKernel1 γ θ) r a = a ^ (1 + γ) * (1 / r) ^ θ := by
  have hK := isMeasurableSymmKernel_exampleKernel1 γ θ
  have hr_pos : 0 < 1 / r := one_div_pos.mpr (zero_lt_one.trans hr)
  have hle : a ^ (1 + γ) * (1 / r) ^ θ ≤ slabLowerBound (exampleKernel1 γ θ) r a := by
    rw [slabLowerBound_def, Real.rpow_add ha, Real.rpow_one, mul_assoc]
    refine mul_le_mul_of_nonneg_left (le_csInf ?_ ?_) ha.le
    · obtain ⟨ha_mem, hra_mem⟩ := slab_endpoint_mem hr ha
      exact ⟨exampleKernel1 γ θ a (r * a), a, ha_mem, r * a, hra_mem, rfl⟩
    · rintro z ⟨x, hx, y, hy, rfl⟩
      rw [exampleKernel1_apply]
      exact mul_le_mul (Real.rpow_le_rpow ha.le (le_min hx.1 hy.1) hγ)
        (Real.rpow_le_rpow hr_pos.le (slab_ratio_ge hr ha hx hy) hθ)
        (Real.rpow_nonneg hr_pos.le _) (Real.rpow_nonneg (ha.trans_le (le_min hx.1 hy.1)).le _)
  have hge : slabLowerBound (exampleKernel1 γ θ) r a ≤ a ^ (1 + γ) * (1 / r) ^ θ := by
    obtain ⟨ha_mem, hra_mem⟩ := slab_endpoint_mem hr ha
    obtain ⟨hmin_ep, hrat_ep⟩ := slab_endpoint_ratio hr ha
    calc slabLowerBound (exampleKernel1 γ θ) r a
        ≤ a * exampleKernel1 γ θ a (r * a) := slabLowerBound_le_mul_kernel hK ha ha_mem hra_mem
      _ = a ^ (1 + γ) * (1 / r) ^ θ := by
          rw [exampleKernel1_apply, hrat_ep, hmin_ep, ← mul_assoc,
            ← Real.rpow_one_add' ha.le (by positivity)]
  exact le_antisymm hge hle

/-- Exact slab lower bound for `exampleKernel2 ε θ`:
$H(a) = a^2 (1 / r)^\theta \log^{2 + \varepsilon}(1 + a)$ for $\varepsilon \ge -2$, $\theta \ge 0$,
$r > 1$, and $a > 0$. -/
theorem slabLowerBound_exampleKernel2 {ε θ r a : ℝ} (hε : -2 ≤ ε) (hθ : 0 ≤ θ)
    (hr : 1 < r) (ha : 0 < a) :
    slabLowerBound (exampleKernel2 ε θ) r a =
      a ^ 2 * (1 / r) ^ θ * (Real.log (1 + a)) ^ (2 + ε) := by
  have hK := isMeasurableSymmKernel_exampleKernel2 ε θ
  have hr_pos : 0 < 1 / r := one_div_pos.mpr (zero_lt_one.trans hr)
  have hlog_pos : 0 < Real.log (1 + a) := Real.log_pos (by linarith)
  have hle : a ^ 2 * (1 / r) ^ θ * (Real.log (1 + a)) ^ (2 + ε) ≤
      slabLowerBound (exampleKernel2 ε θ) r a := by
    have hpow2 : a ^ 2 = a * a := sq a
    rw [slabLowerBound_def, hpow2, mul_assoc a, mul_assoc a]
    refine mul_le_mul_of_nonneg_left (le_csInf ?_ ?_) ha.le
    · obtain ⟨ha_mem, hra_mem⟩ := slab_endpoint_mem hr ha
      exact ⟨exampleKernel2 ε θ a (r * a), a, ha_mem, r * a, hra_mem, rfl⟩
    · rintro z ⟨x, hx, y, hy, rfl⟩
      rw [exampleKernel2_apply]
      have hmin : a ≤ min x y := le_min hx.1 hy.1
      refine mul_le_mul (mul_le_mul hmin
        (Real.rpow_le_rpow hr_pos.le (slab_ratio_ge hr ha hx hy) hθ)
        (Real.rpow_nonneg hr_pos.le _) (ha.trans_le hmin).le) ?_
        (Real.rpow_nonneg hlog_pos.le _)
        (mul_nonneg (ha.trans_le hmin).le
          (Real.rpow_nonneg (div_nonneg (ha.trans_le hmin).le
            (lt_max_of_lt_left (ha.trans_le hx.1)).le) _))
      exact Real.rpow_le_rpow hlog_pos.le
        (Real.log_le_log (by linarith) (by linarith)) (by linarith)
  have hge : slabLowerBound (exampleKernel2 ε θ) r a ≤
      a ^ 2 * (1 / r) ^ θ * (Real.log (1 + a)) ^ (2 + ε) := by
    obtain ⟨ha_mem, hra_mem⟩ := slab_endpoint_mem hr ha
    obtain ⟨hmin_ep, hrat_ep⟩ := slab_endpoint_ratio hr ha
    calc slabLowerBound (exampleKernel2 ε θ) r a
        ≤ a * exampleKernel2 ε θ a (r * a) := slabLowerBound_le_mul_kernel hK ha ha_mem hra_mem
      _ = a ^ 2 * (1 / r) ^ θ * (Real.log (1 + a)) ^ (2 + ε) := by
          rw [exampleKernel2_apply, hrat_ep, hmin_ep, sq a]; ring
  exact le_antisymm hge hle

/-- Exact slab lower bound for `exampleKernel3 γ θ` when $1 < r < 2$:
$H(a) = a^{1 + \gamma} (1 / r - 1 / 2)^\theta$ for $\gamma, \theta \ge 0$, $1 < r < 2$, and
$a > 0$. -/
theorem slabLowerBound_exampleKernel3 {γ θ r a : ℝ} (hγ : 0 ≤ γ) (hθ : 0 ≤ θ)
    (hr1 : 1 < r) (hr2 : r < 2) (ha : 0 < a) :
    slabLowerBound (exampleKernel3 γ θ) r a = a ^ (1 + γ) * (1 / r - 1 / 2) ^ θ := by
  have hK := isMeasurableSymmKernel_exampleKernel3 γ hθ
  have hbase_pos : 0 < 1 / r - 1 / 2 := by
    have : 1 / 2 < 1 / r := one_div_lt_one_div_of_lt (zero_lt_one.trans hr1) hr2
    linarith
  have hle : a ^ (1 + γ) * (1 / r - 1 / 2) ^ θ ≤ slabLowerBound (exampleKernel3 γ θ) r a := by
    rw [slabLowerBound_def, Real.rpow_add ha, Real.rpow_one, mul_assoc]
    refine mul_le_mul_of_nonneg_left (le_csInf ?_ ?_) ha.le
    · obtain ⟨ha_mem, hra_mem⟩ := slab_endpoint_mem hr1 ha
      exact ⟨exampleKernel3 γ θ a (r * a), a, ha_mem, r * a, hra_mem, rfl⟩
    · rintro z ⟨x, hx, y, hy, rfl⟩
      rw [exampleKernel3_apply]
      have hsub : 1 / r - 1 / 2 ≤ max (min x y / max x y - 1 / 2) 0 :=
        le_trans (sub_le_sub_right (slab_ratio_ge hr1 ha hx hy) _) (le_max_left _ _)
      exact mul_le_mul (Real.rpow_le_rpow ha.le (le_min hx.1 hy.1) hγ)
        (Real.rpow_le_rpow hbase_pos.le hsub hθ)
        (Real.rpow_nonneg hbase_pos.le _) (Real.rpow_nonneg (ha.trans_le (le_min hx.1 hy.1)).le _)
  have hge : slabLowerBound (exampleKernel3 γ θ) r a ≤ a ^ (1 + γ) * (1 / r - 1 / 2) ^ θ := by
    obtain ⟨ha_mem, hra_mem⟩ := slab_endpoint_mem hr1 ha
    obtain ⟨hmin_ep, hrat_ep⟩ := slab_endpoint_ratio hr1 ha
    calc slabLowerBound (exampleKernel3 γ θ) r a
        ≤ a * exampleKernel3 γ θ a (r * a) := slabLowerBound_le_mul_kernel hK ha ha_mem hra_mem
      _ = a ^ (1 + γ) * (1 / r - 1 / 2) ^ θ := by
          rw [exampleKernel3_apply, hrat_ep, hmin_ep, max_eq_left hbase_pos.le, ← mul_assoc,
            ← Real.rpow_one_add' ha.le (by positivity)]
  exact le_antisymm hge hle

/-- Exact slab lower bound for `exampleKernel4 ε θ` when $1 < r < 2$:
$H(a) = a^2 (1 / r - 1 / 2)^\theta \log^{2 + \varepsilon}(1 + a)$ for $\varepsilon \ge -2$,
$\theta \ge 0$, $1 < r < 2$, and $a > 0$. -/
theorem slabLowerBound_exampleKernel4 {ε θ r a : ℝ} (hε : -2 ≤ ε) (hθ : 0 ≤ θ)
    (hr1 : 1 < r) (hr2 : r < 2) (ha : 0 < a) :
    slabLowerBound (exampleKernel4 ε θ) r a =
      a ^ 2 * (1 / r - 1 / 2) ^ θ * (Real.log (1 + a)) ^ (2 + ε) := by
  have hK := isMeasurableSymmKernel_exampleKernel4 ε hθ
  have hbase_pos : 0 < 1 / r - 1 / 2 := by
    have : 1 / 2 < 1 / r := one_div_lt_one_div_of_lt (zero_lt_one.trans hr1) hr2
    linarith
  have hlog_pos : 0 < Real.log (1 + a) := Real.log_pos (by linarith)
  have hle : a ^ 2 * (1 / r - 1 / 2) ^ θ * (Real.log (1 + a)) ^ (2 + ε) ≤
      slabLowerBound (exampleKernel4 ε θ) r a := by
    have hpow2 : a ^ 2 = a * a := sq a
    rw [slabLowerBound_def, hpow2, mul_assoc a, mul_assoc a]
    refine mul_le_mul_of_nonneg_left (le_csInf ?_ ?_) ha.le
    · obtain ⟨ha_mem, hra_mem⟩ := slab_endpoint_mem hr1 ha
      exact ⟨exampleKernel4 ε θ a (r * a), a, ha_mem, r * a, hra_mem, rfl⟩
    · rintro z ⟨x, hx, y, hy, rfl⟩
      rw [exampleKernel4_apply]
      have hmin : a ≤ min x y := le_min hx.1 hy.1
      have hsub : 1 / r - 1 / 2 ≤ max (min x y / max x y - 1 / 2) 0 :=
        le_trans (sub_le_sub_right (slab_ratio_ge hr1 ha hx hy) _) (le_max_left _ _)
      refine mul_le_mul (mul_le_mul hmin
        (Real.rpow_le_rpow hbase_pos.le hsub hθ)
        (Real.rpow_nonneg hbase_pos.le _) (ha.trans_le hmin).le) ?_
        (Real.rpow_nonneg hlog_pos.le _)
        (mul_nonneg (ha.trans_le hmin).le (Real.rpow_nonneg (le_max_right _ _) _))
      exact Real.rpow_le_rpow hlog_pos.le
        (Real.log_le_log (by linarith) (by linarith)) (by linarith)
  have hge : slabLowerBound (exampleKernel4 ε θ) r a ≤
      a ^ 2 * (1 / r - 1 / 2) ^ θ * (Real.log (1 + a)) ^ (2 + ε) := by
    obtain ⟨ha_mem, hra_mem⟩ := slab_endpoint_mem hr1 ha
    obtain ⟨hmin_ep, hrat_ep⟩ := slab_endpoint_ratio hr1 ha
    calc slabLowerBound (exampleKernel4 ε θ) r a
        ≤ a * exampleKernel4 ε θ a (r * a) := slabLowerBound_le_mul_kernel hK ha ha_mem hra_mem
      _ = a ^ 2 * (1 / r - 1 / 2) ^ θ * (Real.log (1 + a)) ^ (2 + ε) := by
          rw [exampleKernel4_apply, hrat_ep, hmin_ep, max_eq_left hbase_pos.le, sq a]; ring
  exact le_antisymm hge hle

private lemma invSqrtSlabIntegral_lt_top_of_rpow_formula {K : ℝ → ℝ → ℝ} {γ c x₀ r : ℝ}
    (hγ : 1 < γ) (hc : 0 < c) (hx₀ : 0 < x₀)
    (hH : ∀ a ∈ Ioi x₀, slabLowerBound K r a = a ^ (1 + γ) * c) :
    invSqrtSlabIntegral K x₀ r < ⊤ := by
  have hg_int : IntegrableOn
      (fun a : ℝ ↦ c ^ (-(1 / 2 : ℝ)) * a ^ (-(1 + γ) / 2)) (Ioi x₀) volume :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) hx₀).const_mul _
  refine invSqrtSlabIntegral_lt_top_of_le_integrableOn hg_int ?_ ?_ ?_
  · intro a ha
    exact mul_nonneg (Real.rpow_nonneg hc.le _) (Real.rpow_nonneg (hx₀.trans ha).le _)
  · intro a ha
    rw [hH a ha]
    exact mul_pos (Real.rpow_pos_of_pos (hx₀.trans ha) _) hc
  · intro a ha
    have ha_pos : 0 < a := hx₀.trans ha
    rw [hH a ha, Real.mul_rpow (Real.rpow_pos_of_pos ha_pos _).le hc.le,
      ← Real.rpow_mul ha_pos.le, mul_comm (c ^ (-(1 / 2 : ℝ)))]
    have hexp : (1 + γ) * -(1 / 2 : ℝ) = -(1 + γ) / 2 := by ring
    rw [hexp]

private lemma integrableOn_Ioi_one_add_inv_mul_rpow_log {ε x₀ : ℝ} (hε : 0 < ε) (hx₀ : 0 < x₀) :
    IntegrableOn (fun a : ℝ ↦ (1 + a)⁻¹ * (Real.log (1 + a)) ^ (-(1 + ε / 2))) (Ioi x₀) volume := by
  let g : ℝ → ℝ := fun a ↦ -(2 / ε) * (Real.log (1 + a)) ^ (-(ε / 2))
  let g' : ℝ → ℝ := fun a ↦ (1 + a)⁻¹ * (Real.log (1 + a)) ^ (-(1 + ε / 2))
  have hderiv : ∀ a ∈ Ici x₀, HasDerivAt g (g' a) a := by
    intro a ha
    have ha_pos : 0 < a := hx₀.trans_le ha
    have h1a_pos : 0 < 1 + a := by linarith
    have hlog_pos : 0 < Real.log (1 + a) := Real.log_pos (by linarith)
    have hinner : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) (1 / (1 + a)) a := by
      simpa using ((hasDerivAt_id a).const_add (1 : ℝ)).log h1a_pos.ne'
    have hrpow := hinner.rpow_const (p := -(ε / 2)) (Or.inl hlog_pos.ne')
    convert hrpow.const_mul (-(2 / ε)) using 1
    dsimp [g']
    have hexp : -(ε / 2) - 1 = -(1 + ε / 2) := by ring
    rw [hexp, one_div]
    field_simp [hε.ne']
  have hg'_nonneg : ∀ a ∈ Ioi x₀, 0 ≤ g' a := by
    intro a ha
    have ha_pos : 0 < a := hx₀.trans ha
    exact mul_nonneg (inv_nonneg.mpr (by linarith))
      (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _)
  have htend : Tendsto g atTop (𝓝 0) := by
    have h1 : Tendsto (fun a : ℝ ↦ 1 + a) atTop atTop :=
      tendsto_const_nhds.add_atTop tendsto_id
    have h2 : Tendsto (fun a : ℝ ↦ Real.log (1 + a)) atTop atTop :=
      Real.tendsto_log_atTop.comp h1
    have h3 : Tendsto (fun a : ℝ ↦ (Real.log (1 + a)) ^ (-(ε / 2))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by linarith : (0 : ℝ) < ε / 2)).comp h2
    simpa [g] using h3.const_mul (-(2 / ε))
  exact MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' hderiv hg'_nonneg htend

private lemma invSqrtSlabIntegral_lt_top_of_sq_log_formula {K : ℝ → ℝ → ℝ} {ε c x₀ r : ℝ}
    (hε : 0 < ε) (hc : 0 < c) (hx₀ : 0 < x₀)
    (hH : ∀ a ∈ Ioi x₀, slabLowerBound K r a = a ^ 2 * c * (Real.log (1 + a)) ^ (2 + ε)) :
    invSqrtSlabIntegral K x₀ r < ⊤ := by
  let C : ℝ := c ^ (-(1 / 2 : ℝ)) * (1 + x₀⁻¹)
  have hg_int : IntegrableOn
      (fun a : ℝ ↦ C * ((1 + a)⁻¹ * (Real.log (1 + a)) ^ (-(1 + ε / 2)))) (Ioi x₀) volume :=
    (integrableOn_Ioi_one_add_inv_mul_rpow_log hε hx₀).const_mul C
  refine invSqrtSlabIntegral_lt_top_of_le_integrableOn hg_int ?_ ?_ ?_
  · intro a ha
    have ha_pos : 0 < a := hx₀.trans ha
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hc.le _) (by positivity))
      (mul_nonneg (inv_nonneg.mpr (by linarith))
        (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _))
  · intro a ha
    have ha_pos : 0 < a := hx₀.trans ha
    have hlog_pos : 0 < Real.log (1 + a) := Real.log_pos (by linarith)
    rw [hH a ha]
    exact mul_pos (mul_pos (sq_pos_of_pos ha_pos) hc) (Real.rpow_pos_of_pos hlog_pos _)
  · intro a ha
    have ha_pos : 0 < a := hx₀.trans ha
    have hlog_pos : 0 < Real.log (1 + a) := Real.log_pos (by linarith)
    have hsq_rpow : (a ^ 2) ^ (-(1 / 2 : ℝ)) = a⁻¹ := by
      rw [← Real.rpow_natCast a 2, ← Real.rpow_mul ha_pos.le]
      norm_num [Real.rpow_neg_one]
    have hlog_rpow : ((Real.log (1 + a)) ^ (2 + ε)) ^ (-(1 / 2 : ℝ)) =
        (Real.log (1 + a)) ^ (-(1 + ε / 2)) := by
      rw [← Real.rpow_mul hlog_pos.le]
      congr 1; ring
    have hinv_le : a⁻¹ ≤ (1 + x₀⁻¹) * (1 + a)⁻¹ := by
      have h1a_le : 1 + a ≤ (1 + x₀⁻¹) * a := by
        have hx₀a : x₀⁻¹ * a ≥ 1 := by
          rw [ge_iff_le, one_le_inv₀ hx₀ |> fun _ ↦ inv_mul_eq_div x₀ a, one_le_div hx₀]
          exact le_of_lt ha
        linarith
      rw [← div_eq_mul_inv, le_div_iff₀ (by linarith : 0 < 1 + a)]
      calc a⁻¹ * (1 + a) ≤ a⁻¹ * ((1 + x₀⁻¹) * a) :=
            mul_le_mul_of_nonneg_left h1a_le (inv_nonneg.mpr ha_pos.le)
        _ = 1 + x₀⁻¹ := by field_simp [ha_pos.ne']
    rw [hH a ha,
      Real.mul_rpow (mul_nonneg (sq_nonneg a) hc.le) (Real.rpow_nonneg hlog_pos.le _),
      Real.mul_rpow (sq_nonneg a) hc.le, hsq_rpow, hlog_rpow]
    dsimp [C]
    calc a⁻¹ * c ^ (-(1 / 2 : ℝ)) * (Real.log (1 + a)) ^ (-(1 + ε / 2))
        = c ^ (-(1 / 2 : ℝ)) * (a⁻¹ * (Real.log (1 + a)) ^ (-(1 + ε / 2))) := by ring
      _ ≤ c ^ (-(1 / 2 : ℝ)) *
            (((1 + x₀⁻¹) * (1 + a)⁻¹) * (Real.log (1 + a)) ^ (-(1 + ε / 2))) := by
          gcongr
      _ = c ^ (-(1 / 2 : ℝ)) * (1 + x₀⁻¹) *
            ((1 + a)⁻¹ * (Real.log (1 + a)) ^ (-(1 + ε / 2))) := by ring

/-- Example `ex` (kernel 1): `exampleKernel1 γ θ` satisfies `HasGelationSlabCondition` for every
$\gamma > 1$, $\theta \ge 0$, $x_0 > 0$, and $r > 1$. -/
theorem hasGelationSlabCondition_exampleKernel1 {γ θ x₀ r : ℝ}
    (hγ : 1 < γ) (hθ : 0 ≤ θ) (hx₀ : 0 < x₀) (hr : 1 < r) :
    HasGelationSlabCondition (exampleKernel1 γ θ) x₀ r := by
  have hγ_pos : 0 ≤ γ := by linarith
  have hc_pos : 0 < (1 / r) ^ θ := Real.rpow_pos_of_pos (one_div_pos.mpr (zero_lt_one.trans hr)) _
  refine ⟨hx₀, hr, ?_, ?_⟩
  · exact aemeasurable_of_eqOn_Ioi ((measurable_id.pow_const (1 + γ)).mul_const _)
      fun a ha ↦ slabLowerBound_exampleKernel1 hγ_pos hθ hr (hx₀.trans ha)
  · exact invSqrtSlabIntegral_lt_top_of_rpow_formula hγ hc_pos hx₀
      fun a ha ↦ slabLowerBound_exampleKernel1 hγ_pos hθ hr (hx₀.trans ha)

/-- Example `ex` (kernel 2): `exampleKernel2 ε θ` satisfies `HasGelationSlabCondition` for every
$\varepsilon > 0$, $\theta \ge 0$, $x_0 > 0$, and $r > 1$. -/
theorem hasGelationSlabCondition_exampleKernel2 {ε θ x₀ r : ℝ}
    (hε : 0 < ε) (hθ : 0 ≤ θ) (hx₀ : 0 < x₀) (hr : 1 < r) :
    HasGelationSlabCondition (exampleKernel2 ε θ) x₀ r := by
  have hε_ge : -2 ≤ ε := by linarith
  have hc_pos : 0 < (1 / r) ^ θ := Real.rpow_pos_of_pos (one_div_pos.mpr (zero_lt_one.trans hr)) _
  refine ⟨hx₀, hr, ?_, ?_⟩
  · have hmeas : Measurable (fun a : ℝ ↦ a ^ 2 * (1 / r) ^ θ * (Real.log (1 + a)) ^ (2 + ε)) :=
      ((measurable_id.pow_const 2).mul_const _).mul
        ((Real.measurable_log.comp (measurable_const.add measurable_id)).pow_const _)
    exact aemeasurable_of_eqOn_Ioi hmeas
      fun a ha ↦ slabLowerBound_exampleKernel2 hε_ge hθ hr (hx₀.trans ha)
  · exact invSqrtSlabIntegral_lt_top_of_sq_log_formula hε hc_pos hx₀
      fun a ha ↦ slabLowerBound_exampleKernel2 hε_ge hθ hr (hx₀.trans ha)

/-- Example `ex` (kernel 3): `exampleKernel3 γ θ` satisfies `HasGelationSlabCondition` for every
$\gamma > 1$, $\theta \ge 0$, $x_0 > 0$, and $r \in (1, 2)$. -/
theorem hasGelationSlabCondition_exampleKernel3 {γ θ x₀ r : ℝ}
    (hγ : 1 < γ) (hθ : 0 ≤ θ) (hx₀ : 0 < x₀) (hr1 : 1 < r) (hr2 : r < 2) :
    HasGelationSlabCondition (exampleKernel3 γ θ) x₀ r := by
  have hγ_pos : 0 ≤ γ := by linarith
  have hbase_pos : 0 < 1 / r - 1 / 2 := by
    have : 1 / 2 < 1 / r := one_div_lt_one_div_of_lt (zero_lt_one.trans hr1) hr2
    linarith
  have hc_pos : 0 < (1 / r - 1 / 2) ^ θ := Real.rpow_pos_of_pos hbase_pos _
  refine ⟨hx₀, hr1, ?_, ?_⟩
  · exact aemeasurable_of_eqOn_Ioi ((measurable_id.pow_const (1 + γ)).mul_const _)
      fun a ha ↦ slabLowerBound_exampleKernel3 hγ_pos hθ hr1 hr2 (hx₀.trans ha)
  · exact invSqrtSlabIntegral_lt_top_of_rpow_formula hγ hc_pos hx₀
      fun a ha ↦ slabLowerBound_exampleKernel3 hγ_pos hθ hr1 hr2 (hx₀.trans ha)

/-- Example `ex` (kernel 4): `exampleKernel4 ε θ` satisfies `HasGelationSlabCondition` for every
$\varepsilon > 0$, $\theta \ge 0$, $x_0 > 0$, and $r \in (1, 2)$. -/
theorem hasGelationSlabCondition_exampleKernel4 {ε θ x₀ r : ℝ}
    (hε : 0 < ε) (hθ : 0 ≤ θ) (hx₀ : 0 < x₀) (hr1 : 1 < r) (hr2 : r < 2) :
    HasGelationSlabCondition (exampleKernel4 ε θ) x₀ r := by
  have hε_ge : -2 ≤ ε := by linarith
  have hbase_pos : 0 < 1 / r - 1 / 2 := by
    have : 1 / 2 < 1 / r := one_div_lt_one_div_of_lt (zero_lt_one.trans hr1) hr2
    linarith
  have hc_pos : 0 < (1 / r - 1 / 2) ^ θ := Real.rpow_pos_of_pos hbase_pos _
  refine ⟨hx₀, hr1, ?_, ?_⟩
  · have hmeas : Measurable
        (fun a : ℝ ↦ a ^ 2 * (1 / r - 1 / 2) ^ θ * (Real.log (1 + a)) ^ (2 + ε)) :=
      ((measurable_id.pow_const 2).mul_const _).mul
        ((Real.measurable_log.comp (measurable_const.add measurable_id)).pow_const _)
    exact aemeasurable_of_eqOn_Ioi hmeas
      fun a ha ↦ slabLowerBound_exampleKernel4 hε_ge hθ hr1 hr2 (hx₀.trans ha)
  · exact invSqrtSlabIntegral_lt_top_of_sq_log_formula hε hc_pos hx₀
      fun a ha ↦ slabLowerBound_exampleKernel4 hε_ge hθ hr1 hr2 (hx₀.trans ha)

/-- Monotonicity of `HasGelationSlabCondition`: if $0 \le K_0 \le K$ on $(0, \infty)^2$, $K_0$
satisfies `HasGelationSlabCondition K₀ x₀ r`, and $a \mapsto H_K(a)$ is a.e.-measurable on
$(x_0, \infty)$, then $K$ also satisfies `HasGelationSlabCondition K x₀ r`. -/
theorem hasGelationSlabCondition_of_minorant {K₀ K : ℝ → ℝ → ℝ} {x₀ r : ℝ}
    (hK₀ : IsMeasurableSymmKernel K₀)
    (hK_le : ∀ ⦃x y : ℝ⦄, 0 < x → 0 < y → K₀ x y ≤ K x y)
    (hSlab₀ : HasGelationSlabCondition K₀ x₀ r)
    (hH_meas : AEMeasurable (slabLowerBound K r) (volume.restrict (Ioi x₀))) :
    HasGelationSlabCondition K x₀ r := by
  rcases hSlab₀ with ⟨hx₀, hr, _, hκ₀⟩
  exact ⟨hx₀, hr, hH_meas, (invSqrtSlabIntegral_anti_kernel hK₀ hK_le hx₀ hr).trans_lt hκ₀⟩

/-- Example `ex` (kernel 1, slab condition): any kernel $K \ge K_1$ with a.e.-measurable slab
lower bound satisfies `HasGelationSlabCondition K x₀ r` for every $x_0 > 0$ and $r > 1$. -/
theorem hasGelationSlabCondition_of_ge_exampleKernel1 {K : ℝ → ℝ → ℝ} {γ θ x₀ r : ℝ}
    (hγ : 1 < γ) (hθ : 0 ≤ θ) (hx₀ : 0 < x₀) (hr : 1 < r)
    (hK_le : ∀ ⦃x y : ℝ⦄, 0 < x → 0 < y → exampleKernel1 γ θ x y ≤ K x y)
    (hH_meas : AEMeasurable (slabLowerBound K r) (volume.restrict (Ioi x₀))) :
    HasGelationSlabCondition K x₀ r :=
  hasGelationSlabCondition_of_minorant (isMeasurableSymmKernel_exampleKernel1 γ θ) hK_le
    (hasGelationSlabCondition_exampleKernel1 hγ hθ hx₀ hr) hH_meas

/-- Example `ex` (kernel 2, slab condition): any kernel $K \ge K_2$ with a.e.-measurable slab
lower bound satisfies `HasGelationSlabCondition K x₀ r` for every $x_0 > 0$ and $r > 1$. -/
theorem hasGelationSlabCondition_of_ge_exampleKernel2 {K : ℝ → ℝ → ℝ} {ε θ x₀ r : ℝ}
    (hε : 0 < ε) (hθ : 0 ≤ θ) (hx₀ : 0 < x₀) (hr : 1 < r)
    (hK_le : ∀ ⦃x y : ℝ⦄, 0 < x → 0 < y → exampleKernel2 ε θ x y ≤ K x y)
    (hH_meas : AEMeasurable (slabLowerBound K r) (volume.restrict (Ioi x₀))) :
    HasGelationSlabCondition K x₀ r :=
  hasGelationSlabCondition_of_minorant (isMeasurableSymmKernel_exampleKernel2 ε θ) hK_le
    (hasGelationSlabCondition_exampleKernel2 hε hθ hx₀ hr) hH_meas

/-- Example `ex` (kernel 3, slab condition): any kernel $K \ge K_3$ with a.e.-measurable slab
lower bound satisfies `HasGelationSlabCondition K x₀ r` for every $x_0 > 0$ and $r \in (1, 2)$. -/
theorem hasGelationSlabCondition_of_ge_exampleKernel3 {K : ℝ → ℝ → ℝ} {γ θ x₀ r : ℝ}
    (hγ : 1 < γ) (hθ : 0 ≤ θ) (hx₀ : 0 < x₀) (hr1 : 1 < r) (hr2 : r < 2)
    (hK_le : ∀ ⦃x y : ℝ⦄, 0 < x → 0 < y → exampleKernel3 γ θ x y ≤ K x y)
    (hH_meas : AEMeasurable (slabLowerBound K r) (volume.restrict (Ioi x₀))) :
    HasGelationSlabCondition K x₀ r :=
  hasGelationSlabCondition_of_minorant (isMeasurableSymmKernel_exampleKernel3 γ hθ) hK_le
    (hasGelationSlabCondition_exampleKernel3 hγ hθ hx₀ hr1 hr2) hH_meas

/-- Example `ex` (kernel 4, slab condition): any kernel $K \ge K_4$ with a.e.-measurable slab
lower bound satisfies `HasGelationSlabCondition K x₀ r` for every $x_0 > 0$ and $r \in (1, 2)$. -/
theorem hasGelationSlabCondition_of_ge_exampleKernel4 {K : ℝ → ℝ → ℝ} {ε θ x₀ r : ℝ}
    (hε : 0 < ε) (hθ : 0 ≤ θ) (hx₀ : 0 < x₀) (hr1 : 1 < r) (hr2 : r < 2)
    (hK_le : ∀ ⦃x y : ℝ⦄, 0 < x → 0 < y → exampleKernel4 ε θ x y ≤ K x y)
    (hH_meas : AEMeasurable (slabLowerBound K r) (volume.restrict (Ioi x₀))) :
    HasGelationSlabCondition K x₀ r :=
  hasGelationSlabCondition_of_minorant (isMeasurableSymmKernel_exampleKernel4 ε hθ) hK_le
    (hasGelationSlabCondition_exampleKernel4 hε hθ hx₀ hr1 hr2) hH_meas

/-- Example `ex` (kernel 1, finite-time gelation): any weak solution $(f_t)_{t \ge 0}$ with
$0 < M_1(f_0) < \infty$ for a measurable symmetric kernel $K \ge K_1$ ($\gamma > 1$,
$\theta \ge 0$) gels in finite time. -/
theorem IsWeakSolution.isGelling_of_ge_exampleKernel1 {K : ℝ → ℝ → ℝ} {f : ℝ → Measure ℝ}
    {γ θ : ℝ} (hγ : 1 < γ) (hθ : 0 ≤ θ) (hK : IsMeasurableSymmKernel K)
    (hK_le : ∀ ⦃x y : ℝ⦄, 0 < x → 0 < y → exampleKernel1 γ θ x y ≤ K x y)
    (hf : IsWeakSolution K f) (hm_pos : 0 < moment 1 (f 0)) (hm : moment 1 (f 0) < ⊤) :
    IsGelling f :=
  hf.isGelling_of_minorant_slabCondition (isMeasurableSymmKernel_exampleKernel1 γ θ) hK hK_le
    (fun _ hx₀ ↦ ⟨2, by norm_num, hasGelationSlabCondition_exampleKernel1 hγ hθ hx₀ (by norm_num)⟩)
    hm_pos hm

/-- Example `ex` (kernel 2, finite-time gelation): any weak solution $(f_t)_{t \ge 0}$ with
$0 < M_1(f_0) < \infty$ for a measurable symmetric kernel $K \ge K_2$ ($\varepsilon > 0$,
$\theta \ge 0$) gels in finite time. -/
theorem IsWeakSolution.isGelling_of_ge_exampleKernel2 {K : ℝ → ℝ → ℝ} {f : ℝ → Measure ℝ}
    {ε θ : ℝ} (hε : 0 < ε) (hθ : 0 ≤ θ) (hK : IsMeasurableSymmKernel K)
    (hK_le : ∀ ⦃x y : ℝ⦄, 0 < x → 0 < y → exampleKernel2 ε θ x y ≤ K x y)
    (hf : IsWeakSolution K f) (hm_pos : 0 < moment 1 (f 0)) (hm : moment 1 (f 0) < ⊤) :
    IsGelling f :=
  hf.isGelling_of_minorant_slabCondition (isMeasurableSymmKernel_exampleKernel2 ε θ) hK hK_le
    (fun _ hx₀ ↦ ⟨2, by norm_num, hasGelationSlabCondition_exampleKernel2 hε hθ hx₀ (by norm_num)⟩)
    hm_pos hm

/-- Example `ex` (kernel 3, finite-time gelation): any weak solution $(f_t)_{t \ge 0}$ with
$0 < M_1(f_0) < \infty$ for a measurable symmetric kernel $K \ge K_3$ ($\gamma > 1$,
$\theta \ge 0$) gels in finite time. -/
theorem IsWeakSolution.isGelling_of_ge_exampleKernel3 {K : ℝ → ℝ → ℝ} {f : ℝ → Measure ℝ}
    {γ θ : ℝ} (hγ : 1 < γ) (hθ : 0 ≤ θ) (hK : IsMeasurableSymmKernel K)
    (hK_le : ∀ ⦃x y : ℝ⦄, 0 < x → 0 < y → exampleKernel3 γ θ x y ≤ K x y)
    (hf : IsWeakSolution K f) (hm_pos : 0 < moment 1 (f 0)) (hm : moment 1 (f 0) < ⊤) :
    IsGelling f :=
  hf.isGelling_of_minorant_slabCondition (isMeasurableSymmKernel_exampleKernel3 γ hθ) hK hK_le
    (fun _ hx₀ ↦ ⟨3 / 2, by norm_num,
      hasGelationSlabCondition_exampleKernel3 hγ hθ hx₀ (by norm_num) (by norm_num)⟩)
    hm_pos hm

/-- Example `ex` (kernel 4, finite-time gelation): any weak solution $(f_t)_{t \ge 0}$ with
$0 < M_1(f_0) < \infty$ for a measurable symmetric kernel $K \ge K_4$ ($\varepsilon > 0$,
$\theta \ge 0$) gels in finite time. -/
theorem IsWeakSolution.isGelling_of_ge_exampleKernel4 {K : ℝ → ℝ → ℝ} {f : ℝ → Measure ℝ}
    {ε θ : ℝ} (hε : 0 < ε) (hθ : 0 ≤ θ) (hK : IsMeasurableSymmKernel K)
    (hK_le : ∀ ⦃x y : ℝ⦄, 0 < x → 0 < y → exampleKernel4 ε θ x y ≤ K x y)
    (hf : IsWeakSolution K f) (hm_pos : 0 < moment 1 (f 0)) (hm : moment 1 (f 0) < ⊤) :
    IsGelling f :=
  hf.isGelling_of_minorant_slabCondition (isMeasurableSymmKernel_exampleKernel4 ε hθ) hK hK_le
    (fun _ hx₀ ↦ ⟨3 / 2, by norm_num,
      hasGelationSlabCondition_exampleKernel4 hε hθ hx₀ (by norm_num) (by norm_num)⟩)
    hm_pos hm

end Examples

end Papers.arxiv_2501_03867
