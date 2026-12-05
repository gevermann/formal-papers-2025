module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Razvan C. Fetecau and Hansol Park,
   "Ground states and phase transitions for an aggregation model with fast diffusion on sphere",
   arXiv:2512.18358 (v1), https://arxiv.org/abs/2512.18358v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_18358.ACBranch
public import Papers.arxiv_2512_18358.PhaseTransitions

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Energy Comparisons Along Equilibrium Branches and the Critical Strength `κ_c`

Formalization of Section 4 Steps 1–4 of `arXiv:2512.18358v1` under standard Lean axioms:
energy comparisons between the uniform state `ρ_uni`, the absolutely continuous equilibrium
branch `ρ_κ`, and the single-Dirac mixed equilibrium branches `μ_{α_κ}` and `μ_{α̃_κ}`, together
with existence, uniqueness, and sign-change properties of the fourth critical interaction
strength `κ_c ∈ (κ₃, κ₁)` in Case iii.

## Main declarations

* `Papers.arxiv_2512_18358.g1`, `g2`, `hFun`, `hFun_pos`: auxiliary functions for the AC
  energy difference `E[ρ_uni] - E[ρ_κ]`.
* `Papers.arxiv_2512_18358.sphereFastDiffusionEnergy_eqDensityKappa`,
  `energy_unif_sub_eqDensityKappa`, `hasDerivAt_g1_mul_g2`,
  `hasDerivAt_g1_mul_g2_etaKappa_case_i`, `hasDerivAt_g1_mul_g2_etaKappa_case_ii`,
  `hasDerivAt_g1_mul_g2_etaKappa_case_iii`,
  `hasDerivAt_energy_unif_sub_eqDensityKappa_case_i`,
  `hasDerivAt_energy_unif_sub_eqDensityKappa_case_ii`,
  `hasDerivAt_energy_unif_sub_eqDensityKappa_case_iii`: Step 1 exact energy difference,
  derivatives, strict monotonicity, boundary limits, and comparisons between `E[ρ_κ]` and
  `E[ρ_uni]`.
* `Papers.arxiv_2512_18358.mixedEqEnergyVal`, `sphereFastDiffusionEnergy_mixedEqMeasure`,
  `hasDerivAt_energy_unif_sub_mixedEqKappa_case_ii`,
  `hasDerivAt_energy_unif_sub_mixedEqKappa_case_iii`,
  `hasDerivAt_energy_unif_sub_mixedEqTildeKappa_case_iii`,
  `strictMonoOn_energy_unif_sub_mixedEqKappa_case_ii`,
  `strictMonoOn_energy_unif_sub_mixedEqKappa_case_iii`,
  `strictMonoOn_energy_unif_sub_mixedEqTildeKappa_case_iii`: Step 2 mixed-equilibrium energy
  formula, cancellation identity, derivatives, strict monotonicity, and comparisons with
  `E[ρ_uni]`.
* `Papers.arxiv_2512_18358.hasDerivAt_energy_mixedEqTildeKappa_sub_mixedEqKappa_case_iii`,
  `energy_mixedEqKappa_lt_mixedEqTildeKappa_case_iii`: Step 3 comparison between `μ_{α_κ}` and
  `μ_{α̃_κ}` in Case iii.
* `Papers.arxiv_2512_18358.hasDerivAt_energy_eqDensityKappa_sub_mixedEqKappa_case_iii`,
  `energy_mixedEqKappa_lt_eqDensityKappa_case_iii`,
  `energy_mixedEqKappa_lt_unif_at_kappa1_case_iii`, `kappaC`, `existsUnique_kappaC_case_iii`,
  `kappa3_lt_kappaC`, `kappaC_lt_kappa1`, `energy_unif_eq_mixedEqKappa_at_kappaC`,
  `energy_unif_lt_mixedEqKappa_of_lt_kappaC`, `energy_mixedEqKappa_lt_unif_of_kappaC_lt`: Step 4
  comparison between `ρ_κ` and `μ_{α_κ}` and characterization of `κ_c`.

## Source correspondence

* `Sphere-fast_diffusion_Final.tex` (`arXiv:2512.18358v1`):
  Section 4 Steps 1–4 (`\label{eqn:Ediff-rhok}`–`\label{eqn:Ediff-rhomu}`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_18358

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

local notation3 "E(" d ")" => EuclideanSpace ℝ (Fin (d + 1))
local notation3 "S(" d ")" => sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1
local notation3 "dS(" d ")" => (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere

/-! ### Step 1: Auxiliary functions `g₁`, `g₂`, `h` and comparison of `E[ρ_uni]` with `E[ρ_κ]` -/

/-- First auxiliary factor `g₁(η)` in the AC energy difference `E[ρ_uni] - E[ρ_κ]`. -/
def g1 (d : ℕ) (m η : ℝ) : ℝ :=
  m * thetaIntegral1 d (1 / (m - 1)) η + 2 * thetaIntegral0 d (m / (m - 1)) η

theorem g1_def (d : ℕ) (m η : ℝ) :
    g1 d m η = m * thetaIntegral1 d (1 / (m - 1)) η +
      2 * thetaIntegral0 d (m / (m - 1)) η := by rfl

/-- Second auxiliary factor `g₂(η)` in the AC energy difference `E[ρ_uni] - E[ρ_κ]`. -/
def g2 (d : ℕ) (m η : ℝ) : ℝ :=
  (1 / (2 * (1 - m) * Metric.unitSphereArea d ^ (m - 1))) *
    (1 / thetaIntegral0 d (1 / (m - 1)) η ^ m)

theorem g2_def (d : ℕ) (m η : ℝ) :
    g2 d m η = (1 / (2 * (1 - m) * Metric.unitSphereArea d ^ (m - 1))) *
      (1 / thetaIntegral0 d (1 / (m - 1)) η ^ m) := by rfl

/-- Positive auxiliary function `h(η)` linking `(g₁ g₂)'` to `H' / H`. -/
def hFun (d : ℕ) (m η : ℝ) : ℝ :=
  (m / (2 * (1 - m) ^ 2 * Metric.unitSphereArea d ^ (m - 1))) *
    (thetaIntegral1 d (1 / (m - 1)) η / thetaIntegral0 d (1 / (m - 1)) η ^ m)

theorem hFun_def (d : ℕ) (m η : ℝ) :
    hFun d m η = (m / (2 * (1 - m) ^ 2 * Metric.unitSphereArea d ^ (m - 1))) *
      (thetaIntegral1 d (1 / (m - 1)) η / thetaIntegral0 d (1 / (m - 1)) η ^ m) := by rfl

/-- Scalar energy value of `mixedEqMeasure d m α x₀` (independent of the axis `x₀ ∈ S^d`). -/
def mixedEqEnergyVal (d : ℕ) (m κ α : ℝ) : ℝ :=
  (1 / (m - 1)) * (1 - α) ^ m *
      (Metric.unitSphereArea d ^ (1 - m) * thetaIntegral0 d (1 / (m - 1)) 1 ^ (1 - m) *
        (1 - sBar d m)) +
    (κ / 2) * (1 - (α + (1 - α) * sBar d m) ^ 2)

theorem mixedEqEnergyVal_def (d : ℕ) (m κ α : ℝ) :
    mixedEqEnergyVal d m κ α =
      (1 / (m - 1)) * (1 - α) ^ m *
          (Metric.unitSphereArea d ^ (1 - m) * thetaIntegral0 d (1 / (m - 1)) 1 ^ (1 - m) *
            (1 - sBar d m)) +
        (κ / 2) * (1 - (α + (1 - α) * sBar d m) ^ 2) := by rfl

private lemma m_pos_case_ii {d : ℕ} (hd : 3 ≤ d) {m : ℝ} (hm₁ : 1 - 2 / ((d : ℝ) - 1) < m) :
    0 < m := by
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hle : 2 / ((d : ℝ) - 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  linarith

private lemma m_lt_crit_case_iii {d : ℕ} (hd : 3 ≤ d) {m : ℝ}
    (hm : m < 1 - 2 / ((d : ℝ) - 1)) : m < 1 - 2 / (d : ℝ) := by
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hlt : 2 / (d : ℝ) < 2 / ((d : ℝ) - 1) :=
    div_lt_div_of_pos_left two_pos (by linarith) (by linarith)
  linarith

private lemma m_lt_one_of_lt_crit {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm : m < 1 - 2 / (d : ℝ)) :
    m < 1 := by
  linarith [div_pos two_pos (Nat.cast_pos.mpr hd : (0 : ℝ) < (d : ℝ))]

private lemma neg_d2_lt_p {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm : m < 1 - 2 / (d : ℝ)) :
    -(d : ℝ) / 2 < 1 / (m - 1) := by
  rw [lt_div_iff_of_neg (sub_neg.mpr (m_lt_one_of_lt_crit hd hm))]
  linarith [(div_lt_iff₀ (Nat.cast_pos.mpr hd)).mp (by linarith : 2 / (d : ℝ) < 1 - m)]

private lemma lt_of_strictMonoOn_tendsto_nhdsGT {f : ℝ → ℝ} {a b c x : ℝ}
    (hmono : StrictMonoOn f (Ioo a b)) (hlim : Tendsto f (𝓝[>] a) (𝓝 c))
    (hx : x ∈ Ioo a b) : c < f x := by
  let y := (a + x) / 2
  have hay : a < y := by dsimp only [y]; linarith [hx.1]
  have hyx : y < x := by dsimp only [y]; linarith [hx.1]
  have hle : c ≤ f y := le_of_tendsto hlim
    (eventually_of_mem (Ioo_mem_nhdsGT hay) fun t ht ↦
      (hmono ⟨ht.1, ht.2.trans (hyx.trans hx.2)⟩ ⟨hay, hyx.trans hx.2⟩ ht.2).le)
  exact hle.trans_lt (hmono ⟨hay, hyx.trans hx.2⟩ hx hyx)

private lemma lt_of_strictMonoOn_tendsto_nhdsGT_Ioi {f : ℝ → ℝ} {a c x : ℝ}
    (hmono : StrictMonoOn f (Ioi a)) (hlim : Tendsto f (𝓝[>] a) (𝓝 c))
    (hx : a < x) : c < f x := by
  let y := (a + x) / 2
  have hay : a < y := by dsimp only [y]; linarith
  have hyx : y < x := by dsimp only [y]; linarith
  have hle : c ≤ f y := le_of_tendsto hlim
    (eventually_of_mem (Ioo_mem_nhdsGT hay) fun t ht ↦ (hmono ht.1 hay ht.2).le)
  exact hle.trans_lt (hmono hay hx hyx)

private lemma lt_of_strictMonoOn_tendsto_nhdsLT {f : ℝ → ℝ} {a b c x : ℝ}
    (hmono : StrictMonoOn f (Ioo a b)) (hlim : Tendsto f (𝓝[<] b) (𝓝 c))
    (hx : x ∈ Ioo a b) : f x < c := by
  let y := (x + b) / 2
  have hxy : x < y := by dsimp only [y]; linarith [hx.2]
  have hyb : y < b := by dsimp only [y]; linarith [hx.2]
  have hle : f y ≤ c := ge_of_tendsto hlim
    (eventually_of_mem (Ioo_mem_nhdsLT hyb) fun t ht ↦
      (hmono ⟨hx.1.trans hxy, hyb⟩ ⟨(hx.1.trans hxy).trans ht.1, ht.2⟩ ht.1).le)
  exact (hmono hx ⟨hx.1.trans hxy, hyb⟩ hxy).trans_le hle

private lemma thetaIntegral0_add_one (d : ℕ) (p : ℝ) {η : ℝ} (hη : 1 < η) :
    thetaIntegral0 d (p + 1) η = η * thetaIntegral0 d p η - thetaIntegral1 d p η := by
  have hcont : Continuous fun θ : ℝ ↦ (η - Real.cos θ) ^ p * Real.sin θ ^ (d - 1) :=
    ((continuous_const.sub Real.continuous_cos).rpow_const fun θ ↦
      Or.inl (by linarith [Real.cos_le_one θ] : η - Real.cos θ ≠ 0)).mul (by fun_prop)
  have hi0 := hcont.intervalIntegrable (μ := volume) 0 Real.pi
  have hi1 : IntervalIntegrable
      (fun θ : ℝ ↦ (η - Real.cos θ) ^ p * Real.sin θ ^ (d - 1) * Real.cos θ) volume 0 Real.pi :=
    (hcont.mul Real.continuous_cos).intervalIntegrable (μ := volume) 0 Real.pi
  rw [thetaIntegral0_def, thetaIntegral0_def, thetaIntegral1_def,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub (hi0.const_mul η) hi1]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [Real.rpow_add_one (by linarith [Real.cos_le_one θ] : η - Real.cos θ ≠ 0)]; ring

private lemma g1_eq_linear (d : ℕ) {m η : ℝ} (hm₁ : m < 1) (hη : 1 < η) :
    g1 d m η = 2 * η * thetaIntegral0 d (1 / (m - 1)) η +
      (m - 2) * thetaIntegral1 d (1 / (m - 1)) η := by
  have hrew : thetaIntegral0 d (m / (m - 1)) η =
      η * thetaIntegral0 d (1 / (m - 1)) η - thetaIntegral1 d (1 / (m - 1)) η := by
    rw [show m / (m - 1) = 1 / (m - 1) + 1 by field_simp [(sub_neg.mpr hm₁).ne]; ring]
    exact thetaIntegral0_add_one d (1 / (m - 1)) hη
  rw [g1_def, hrew]; ring

private lemma g1_one_eq_linear {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm : m < 1 - 2 / (d : ℝ)) :
    g1 d m 1 = 2 * thetaIntegral0 d (1 / (m - 1)) 1 +
      (m - 2) * thetaIntegral1 d (1 / (m - 1)) 1 := by
  have hI0 := thetaIntegral0_one_pos hd (neg_d2_lt_p hd hm)
  have hI0' :
      ∫ θ in (0 : ℝ)..Real.pi, (1 - Real.cos θ) ^ (1 / (m - 1)) * Real.sin θ ^ (d - 1) ≠ 0 := by
    rw [← thetaIntegral0_def]; exact hI0.ne'
  have hI1 : thetaIntegral1 d (1 / (m - 1)) 1 = sBar d m * thetaIntegral0 d (1 / (m - 1)) 1 := by
    rw [← sFun_one_eq_sBar hd hm, sFun_def, div_mul_cancel₀ _ hI0.ne']
  have hIm : thetaIntegral0 d (m / (m - 1)) 1 =
      (1 - sBar d m) * thetaIntegral0 d (1 / (m - 1)) 1 := by
    have h := (div_eq_iff hI0').mp (integral_one_sub_cos_rpow_mul_sin_pow_succ_div hd hm)
    rwa [← thetaIntegral0_def, ← thetaIntegral0_def] at h
  rw [g1_def, hI1, hIm]; ring

/-- Strict positivity of `hFun d m η` for `d ≥ 1`, `0 < m < 1`, `1 < η`. -/
theorem hFun_pos {d : ℕ} (hd : 1 ≤ d) {m η : ℝ} (hm₀ : 0 < m) (hm₁ : m < 1) (hη : 1 < η) :
    0 < hFun d m η := by
  rw [hFun_def]
  exact mul_pos
    (div_pos hm₀ (mul_pos (mul_pos two_pos (sq_pos_of_pos (sub_pos.mpr hm₁)))
      (Real.rpow_pos_of_pos (Metric.unitSphereArea_pos hd) _)))
    (div_pos (thetaIntegral1_pos d (div_neg_of_pos_of_neg one_pos (by linarith)) hη)
      (Real.rpow_pos_of_pos (thetaIntegral0_pos d _ hη) _))

private lemma eqDensityKappa_eq_scaled {d : ℕ} (hd : 1 ≤ d) {m κ : ℝ} (hm₀ : 0 < m) (hm₁ : m < 1)
    (hκ : 0 < κ) (hη : 1 < etaKappa d m κ) (hH : HFun d m (etaKappa d m κ) = κ⁻¹) (x₀ x : S(d)) :
    eqDensityKappa d m κ x₀ x =
      (etaKappa d m κ - inner ℝ (x₀ : E(d)) (x : E(d))) ^ (1 / (m - 1)) /
        (Metric.unitSphereArea d * thetaIntegral0 d (1 / (m - 1)) (etaKappa d m κ)) := by
  have hs : 0 < sKappa d m κ := by rw [sKappa_def]; exact sFun_pos d hm₁ hη
  have hks : 0 < κ * sKappa d m κ := mul_pos hκ hs
  let C₀ := (m / (1 - m)) ^ (1 / (1 - m)) * (κ * sKappa d m κ) ^ (1 / (m - 1))
  have hfac : ∀ y : S(d), eqDensityKappa d m κ x₀ y =
      C₀ * (etaKappa d m κ - inner ℝ (x₀ : E(d)) (y : E(d))) ^ (1 / (m - 1)) := fun y ↦ by
    have hle : inner ℝ (x₀ : E(d)) (y : E(d)) ≤ 1 := by
      calc inner ℝ (x₀ : E(d)) (y : E(d)) ≤ ‖(x₀ : E(d))‖ * ‖(y : E(d))‖ :=
            real_inner_le_norm _ _
        _ = 1 := by simp [norm_eq_of_mem_sphere]
    rw [eqDensityKappa_def, acEqDensity_def, lambdaKappa_def, neg_neg,
      show κ * sKappa d m κ * etaKappa d m κ - κ * sKappa d m κ * inner ℝ (x₀ : E(d)) (y : E(d)) =
        (κ * sKappa d m κ) * (etaKappa d m κ - inner ℝ (x₀ : E(d)) (y : E(d))) by ring,
      Real.mul_rpow hks.le (by linarith), mul_assoc]
  have hC₀ :
      C₀ * (Metric.unitSphereArea d * thetaIntegral0 d (1 / (m - 1)) (etaKappa d m κ)) = 1 := by
    have hprob := ((isSphereProbDensity_iff d).mp
      (isSphereProbDensity_eqDensityKappa hd hm₀ hm₁ hκ hη hH x₀)).2.2
    have hcont : ContinuousOn (fun t : ℝ ↦ (etaKappa d m κ - t) ^ (1 / (m - 1))) (Icc (-1 : ℝ) 1) :=
      (continuousOn_const.sub continuousOn_id).rpow_const fun t ht ↦
        Or.inl (by change etaKappa d m κ - t ≠ 0; linarith [ht.2])
    rw [show eqDensityKappa d m κ x₀ = fun y : S(d) ↦
          C₀ * (etaKappa d m κ - inner ℝ (x₀ : E(d)) (y : E(d))) ^ (1 / (m - 1)) from funext hfac,
      integral_const_mul, integral_comp_inner_toSphere_of_continuousOn hd x₀ hcont,
      ← thetaIntegral0_def] at hprob
    exact hprob
  rw [hfac x, eq_inv_of_mul_eq_one_left hC₀, inv_mul_eq_div]

/-- Exact free energy of the AC equilibrium branch `ρ_κ`. -/
theorem sphereFastDiffusionEnergy_eqDensityKappa {d : ℕ} (hd : 1 ≤ d) {m κ : ℝ} (hm₀ : 0 < m)
    (hm₁ : m < 1) (hκ : 0 < κ) (hη : 1 < etaKappa d m κ)
    (hH : HFun d m (etaKappa d m κ) = κ⁻¹) (x₀ : S(d)) :
    sphereFastDiffusionEnergy d m κ (acSphereMeasure d (eqDensityKappa d m κ x₀)) =
      κ / 2 - g1 d m (etaKappa d m κ) * g2 d m (etaKappa d m κ) := by
  have hI₀ := thetaIntegral0_pos d (1 / (m - 1)) hη
  have hI₁ := thetaIntegral1_pos d (div_neg_of_pos_of_neg one_pos (by linarith : m - 1 < 0)) hη
  have hA := Metric.unitSphereArea_pos hd
  have hprob := isSphereProbDensity_eqDensityKappa hd hm₀ hm₁ hκ hη hH x₀
  have hnorm : ‖densityBarycenter d (eqDensityKappa d m κ x₀)‖ ^ 2 =
      (thetaIntegral1 d (1 / (m - 1)) (etaKappa d m κ) /
        thetaIntegral0 d (1 / (m - 1)) (etaKappa d m κ)) ^ 2 := by
    rw [densityBarycenter_eqDensityKappa hd hm₀ hm₁ hκ hη hH x₀, norm_smul,
      norm_eq_of_mem_sphere x₀, mul_one, Real.norm_eq_abs, sq_abs, sKappa_def, sFun_def]
  have hent : ∫ x, eqDensityKappa d m κ x₀ x ^ m ∂dS(d) =
      thetaIntegral0 d (m / (m - 1)) (etaKappa d m κ) /
        (Metric.unitSphereArea d ^ (m - 1) *
          thetaIntegral0 d (1 / (m - 1)) (etaKappa d m κ) ^ m) := by
    have hcont : ContinuousOn (fun t : ℝ ↦ (etaKappa d m κ - t) ^ (m / (m - 1))) (Icc (-1 : ℝ) 1) :=
      (continuousOn_const.sub continuousOn_id).rpow_const fun t ht ↦
        Or.inl (by change etaKappa d m κ - t ≠ 0; linarith [ht.2])
    have hfun : (fun x : S(d) ↦ eqDensityKappa d m κ x₀ x ^ m) = fun x : S(d) ↦
        (etaKappa d m κ - inner ℝ (x₀ : E(d)) (x : E(d))) ^ (m / (m - 1)) /
          (Metric.unitSphereArea d * thetaIntegral0 d (1 / (m - 1)) (etaKappa d m κ)) ^ m := by
      ext x
      have hnn : 0 ≤ etaKappa d m κ - inner ℝ (x₀ : E(d)) (x : E(d)) := by
        have hle : inner ℝ (x₀ : E(d)) (x : E(d)) ≤ 1 := by
          calc inner ℝ (x₀ : E(d)) (x : E(d)) ≤ ‖(x₀ : E(d))‖ * ‖(x : E(d))‖ :=
                real_inner_le_norm _ _
            _ = 1 := by simp [norm_eq_of_mem_sphere]
        linarith
      rw [eqDensityKappa_eq_scaled hd hm₀ hm₁ hκ hη hH x₀ x,
        Real.div_rpow (Real.rpow_nonneg hnn _) (mul_pos hA hI₀).le,
        ← Real.rpow_mul hnn, one_div_mul_eq_div]
    rw [hfun, integral_div, integral_comp_inner_toSphere_of_continuousOn hd x₀ hcont,
      ← thetaIntegral0_def, Real.mul_rpow hA.le hI₀.le,
      show Metric.unitSphereArea d ^ m = Metric.unitSphereArea d * Metric.unitSphereArea d ^ (m - 1)
        by rw [mul_comm, ← Real.rpow_add_one hA.ne', sub_add_cancel]]
    field_simp [hA.ne', (Real.rpow_pos_of_pos hA _).ne', (Real.rpow_pos_of_pos hI₀ _).ne']
  have hI0pow : thetaIntegral0 d (1 / (m - 1)) (etaKappa d m κ) ^ (m - 2) =
      thetaIntegral0 d (1 / (m - 1)) (etaKappa d m κ) ^ m /
        thetaIntegral0 d (1 / (m - 1)) (etaKappa d m κ) ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hI₀.ne'), ← Real.rpow_natCast _ 2, ← Real.rpow_add hI₀]; norm_num
  have hκ_eq : κ = m * thetaIntegral0 d (1 / (m - 1)) (etaKappa d m κ) ^ 2 /
      ((1 - m) * Metric.unitSphereArea d ^ (m - 1) *
        thetaIntegral1 d (1 / (m - 1)) (etaKappa d m κ) *
        thetaIntegral0 d (1 / (m - 1)) (etaKappa d m κ) ^ m) := by
    have hκH : κ * HFun d m (etaKappa d m κ) = 1 := by rw [hH, mul_inv_cancel₀ hκ.ne']
    rw [HFun_def, hI0pow] at hκH
    have hden : (1 - m) * Metric.unitSphereArea d ^ (m - 1) *
        thetaIntegral1 d (1 / (m - 1)) (etaKappa d m κ) *
        thetaIntegral0 d (1 / (m - 1)) (etaKappa d m κ) ^ m ≠ 0 := by positivity
    rw [eq_div_iff hden]
    field_simp [hm₀.ne', hI₀.ne'] at hκH
    linarith
  have hκs : (κ / 2) * (thetaIntegral1 d (1 / (m - 1)) (etaKappa d m κ) /
        thetaIntegral0 d (1 / (m - 1)) (etaKappa d m κ)) ^ 2 =
      m * thetaIntegral1 d (1 / (m - 1)) (etaKappa d m κ) /
        (2 * (1 - m) * Metric.unitSphereArea d ^ (m - 1) *
          thetaIntegral0 d (1 / (m - 1)) (etaKappa d m κ) ^ m) := by
    refine (congrArg (fun x ↦ (x / 2) * (thetaIntegral1 d (1 / (m - 1)) (etaKappa d m κ) /
        thetaIntegral0 d (1 / (m - 1)) (etaKappa d m κ)) ^ 2) hκ_eq).trans ?_
    field_simp [hI₀.ne', hI₁.ne', (by linarith : 1 - m ≠ 0),
      (Real.rpow_pos_of_pos hA _).ne', (Real.rpow_pos_of_pos hI₀ _).ne']
  rw [sphereFastDiffusionEnergy_acSphereMeasure d m κ hprob, hent, hnorm, hκs, g1_def, g2_def]
  field_simp [(by linarith : m - 1 ≠ 0), (by linarith : 1 - m ≠ 0),
    (Real.rpow_pos_of_pos hA _).ne', (Real.rpow_pos_of_pos hI₀ _).ne']
  ring

/-- Energy difference `E[ρ_uni] - E[ρ_κ]` expressed in terms of `g₁(η_κ) g₂(η_κ)`. -/
theorem energy_unif_sub_eqDensityKappa {d : ℕ} (hd : 1 ≤ d) {m κ : ℝ} (hm₀ : 0 < m)
    (hm₁ : m < 1) (hκ : 0 < κ) (hη : 1 < etaKappa d m κ)
    (hH : HFun d m (etaKappa d m κ) = κ⁻¹) (x₀ : S(d)) :
    sphereFastDiffusionEnergy d m κ (TauCeti.Probability.uniformSphereMeasure E(d)) -
        sphereFastDiffusionEnergy d m κ (acSphereMeasure d (eqDensityKappa d m κ x₀)) =
      (1 / (m - 1)) * TauCeti.roundSphereVolume d ^ (1 - m) +
        g1 d m (etaKappa d m κ) * g2 d m (etaKappa d m κ) := by
  rw [sphereFastDiffusionEnergy_uniformSphereMeasure,
    sphereFastDiffusionEnergy_eqDensityKappa hd hm₀ hm₁ hκ hη hH x₀]
  ring

/-- Exact derivative `(g₁ g₂)'(η) = -(1 - m) h(η) (H'(η) / H(η))` for `η > 1`. -/
theorem hasDerivAt_g1_mul_g2 {d : ℕ} (hd : 1 ≤ d) {m η : ℝ} (hm₀ : 0 < m) (hm₁ : m < 1)
    (hη : 1 < η) :
    HasDerivAt (fun t ↦ g1 d m t * g2 d m t)
      (-(1 - m) * hFun d m η * (deriv (HFun d m) η / HFun d m η)) η := by
  have hI₀ := thetaIntegral0_pos d (1 / (m - 1)) hη
  have hI₁ := thetaIntegral1_pos d (div_neg_of_pos_of_neg one_pos (by linarith : m - 1 < 0)) hη
  have hA := Metric.unitSphereArea_pos hd
  have hH_pos := HFun_pos hd hm₀ hm₁ hη
  have hm1_ne : m - 1 ≠ 0 := by linarith
  have h1m_ne : 1 - m ≠ 0 := by linarith
  have hI₀_rel : thetaIntegral0 d (1 / (m - 1)) η =
      η * thetaIntegral0 d (1 / (m - 1) - 1) η - thetaIntegral1 d (1 / (m - 1) - 1) η := by
    simpa [sub_add_cancel] using thetaIntegral0_add_one d (1 / (m - 1) - 1) hη
  have hg1 : HasDerivAt (g1 d m)
      (m * (1 / (m - 1) * thetaIntegral1 d (1 / (m - 1) - 1) η) +
        2 * (m / (m - 1) * thetaIntegral0 d (1 / (m - 1)) η)) η := by
    have h1 := (hasDerivAt_thetaIntegral1 d (1 / (m - 1)) hη).const_mul m
    have h2 := (hasDerivAt_thetaIntegral0 d (m / (m - 1)) hη).const_mul 2
    rw [show m / (m - 1) - 1 = 1 / (m - 1) by field_simp [hm1_ne]; ring] at h2
    exact (h1.add h2).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ (g1_def d m t).symm)
  have hg2 : HasDerivAt (g2 d m)
      ((1 / (2 * (1 - m) * Metric.unitSphereArea d ^ (m - 1))) *
        (-m * thetaIntegral0 d (1 / (m - 1)) η ^ (-m - 1) *
          (1 / (m - 1) * thetaIntegral0 d (1 / (m - 1) - 1) η))) η := by
    have hpow := (Real.hasDerivAt_rpow_const (p := -m) (Or.inl hI₀.ne')).comp η
      (hasDerivAt_thetaIntegral0 d (1 / (m - 1)) hη)
    refine (hpow.const_mul (1 / (2 * (1 - m) * Metric.unitSphereArea d ^ (m - 1)))
      ).congr_of_eventuallyEq (eventually_of_mem (Ioi_mem_nhds hη) fun t ht ↦ ?_)
    have ht0 := thetaIntegral0_pos d (1 / (m - 1)) ht
    rw [g2_def]; simp only [comp_apply]; rw [Real.rpow_neg ht0.le, ← one_div]
  refine (hg1.mul hg2).congr_deriv ?_
  have hpow_neg : thetaIntegral0 d (1 / (m - 1)) η ^ (-m - 1) =
      1 / (thetaIntegral0 d (1 / (m - 1)) η ^ m * thetaIntegral0 d (1 / (m - 1)) η) := by
    rw [show -m - 1 = -(m + 1) by ring, Real.rpow_neg hI₀.le, Real.rpow_add_one hI₀.ne', ← one_div]
  rw [(hasDerivAt_HFun d hm₀ hm₁ hη).deriv, mul_div_cancel_left₀ _ hH_pos.ne',
    g1_eq_linear d hm₁ hη, g2_def, hFun_def, hpow_neg]
  set I0m := thetaIntegral0 d (1 / (m - 1)) η ^ m
  have hI0m_ne : I0m ≠ 0 := (Real.rpow_pos_of_pos hI₀ _).ne'
  rw [hI₀_rel]
  set I0' := thetaIntegral0 d (1 / (m - 1) - 1) η
  set I1' := thetaIntegral1 d (1 / (m - 1) - 1) η
  set I1 := thetaIntegral1 d (1 / (m - 1)) η
  set Am := Metric.unitSphereArea d ^ (m - 1)
  have hI0_ne : η * I0' - I1' ≠ 0 := by rw [← hI₀_rel]; exact hI₀.ne'
  have hAm_ne : Am ≠ 0 := (Real.rpow_pos_of_pos hA _).ne'
  field_simp [hm1_ne, h1m_ne, hI0_ne, hI₁.ne', hAm_ne, hI0m_ne]
  ring

private lemma hasDerivAt_g1_mul_g2_etaKappa_of {d : ℕ} (hd : 1 ≤ d) {m κ : ℝ} (hm₀ : 0 < m)
    (hm₁ : m < 1) (hη : 1 < etaKappa d m κ) (hdH : deriv (HFun d m) (etaKappa d m κ) ≠ 0)
    (hderiv : HasDerivAt (etaKappa d m)
      (-(HFun d m (etaKappa d m κ) ^ 2 / deriv (HFun d m) (etaKappa d m κ))) κ) :
    HasDerivAt (fun t ↦ g1 d m (etaKappa d m t) * g2 d m (etaKappa d m t))
      ((1 / 2) * sKappa d m κ ^ 2) κ := by
  have hI₀ := thetaIntegral0_pos d (1 / (m - 1)) hη
  have hA := Metric.unitSphereArea_pos hd
  have hH_pos := HFun_pos hd hm₀ hm₁ hη
  refine ((hasDerivAt_g1_mul_g2 hd hm₀ hm₁ hη).comp κ hderiv).congr_deriv ?_
  have hprod : (-(1 - m) * hFun d m (etaKappa d m κ) *
        (deriv (HFun d m) (etaKappa d m κ) / HFun d m (etaKappa d m κ))) *
      (-(HFun d m (etaKappa d m κ) ^ 2 / deriv (HFun d m) (etaKappa d m κ))) =
      (1 - m) * hFun d m (etaKappa d m κ) * HFun d m (etaKappa d m κ) := by
    field_simp [hdH, hH_pos.ne']
  have hI0pow : thetaIntegral0 d (1 / (m - 1)) (etaKappa d m κ) ^ (m - 2) =
      thetaIntegral0 d (1 / (m - 1)) (etaKappa d m κ) ^ m /
        thetaIntegral0 d (1 / (m - 1)) (etaKappa d m κ) ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hI₀.ne'), ← Real.rpow_natCast _ 2, ← Real.rpow_add hI₀]; norm_num
  rw [hprod, hFun_def, HFun_def, sKappa_def, sFun_def, hI0pow]
  field_simp [hm₀.ne', (by linarith : 1 - m ≠ 0), (Real.rpow_pos_of_pos hA _).ne',
    (Real.rpow_pos_of_pos hI₀ _).ne', hI₀.ne']

/-- Exact derivative `(d / dκ)(g₁(η_κ) g₂(η_κ)) = (1 / 2) s_κ²` in Case i. -/
theorem hasDerivAt_g1_mul_g2_etaKappa_case_i {d : ℕ} (hd : 1 ≤ d) {m κ : ℝ} (hm₀ : 0 < m)
    (hm_gt : 1 - 2 / (d : ℝ) < m) (hm₁ : m < 1) (hκ : kappa1 d m < κ) :
    HasDerivAt (fun t ↦ g1 d m (etaKappa d m t) * g2 d m (etaKappa d m t))
      ((1 / 2) * sKappa d m κ ^ 2) κ := by
  have hη := one_lt_etaKappa_case_i hd hm₀ hm_gt hm₁ hκ
  have hA : 1 / (m - 1) + ((d : ℝ) - 1) / 2 < 0 := by
    by_cases hd1 : d = 1
    · subst hd1; simp only [Nat.cast_one, sub_self, zero_div, add_zero]
      exact div_neg_of_pos_of_neg one_pos (by linarith)
    · have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 2 ≤ d)
      have hlt : 2 / (d : ℝ) < 2 / ((d : ℝ) - 1) :=
        div_lt_div_of_pos_left two_pos (by linarith) (by linarith)
      have h2 : (1 - m) * ((d : ℝ) - 1) < 2 := (lt_div_iff₀ (by linarith)).mp (by linarith)
      have h3 : 1 / (m - 1) < -(((d : ℝ) - 1) / 2) := by
        rw [div_lt_iff_of_neg (by linarith)]; linarith
      linarith
  exact hasDerivAt_g1_mul_g2_etaKappa_of hd hm₀ hm₁ hη
    (deriv_HFun_pos_of_A_neg hd hm₀ hm₁ hA hη).ne'
    (hasDerivAt_etaKappa_case_i hd hm₀ hm_gt hm₁ hκ)

/-- Exact derivative `(d / dκ)(g₁(η_κ) g₂(η_κ)) = (1 / 2) s_κ²` in Case ii. -/
theorem hasDerivAt_g1_mul_g2_etaKappa_case_ii {d : ℕ} (hd : 3 ≤ d) {m κ : ℝ}
    (hm₁ : 1 - 2 / ((d : ℝ) - 1) < m) (hm₂ : m < 1 - 2 / (d : ℝ))
    (hκ₁ : kappa1 d m < κ) (hκ₂ : κ < kappa2 d m) :
    HasDerivAt (fun t ↦ g1 d m (etaKappa d m t) * g2 d m (etaKappa d m t))
      ((1 / 2) * sKappa d m κ ^ 2) κ := by
  have hd1 : 1 ≤ d := by omega
  have hm₀ := m_pos_case_ii hd hm₁
  have hm_lt1 := m_lt_one_of_lt_crit hd1 hm₂
  have hη := one_lt_etaKappa_case_ii hd hm₁ hm₂ hκ₁ hκ₂
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hA : 1 / (m - 1) + ((d : ℝ) - 1) / 2 < 0 := by
    have h2 : (1 - m) * ((d : ℝ) - 1) < 2 := (lt_div_iff₀ (by linarith)).mp (by linarith)
    have h3 : 1 / (m - 1) < -(((d : ℝ) - 1) / 2) := by
      rw [div_lt_iff_of_neg (by linarith)]; linarith
    linarith
  exact hasDerivAt_g1_mul_g2_etaKappa_of hd1 hm₀ hm_lt1 hη
    (deriv_HFun_pos_of_A_neg hd1 hm₀ hm_lt1 hA hη).ne'
    (hasDerivAt_etaKappa_case_ii hd hm₁ hm₂ hκ₁ hκ₂)

/-- Exact derivative `(d / dκ)(g₁(η_κ) g₂(η_κ)) = (1 / 2) s_κ²` in Case iii. -/
theorem hasDerivAt_g1_mul_g2_etaKappa_case_iii {d : ℕ} (hd : 4 ≤ d) {m κ : ℝ} (hm₀ : 0 < m)
    (hm : m < 1 - 2 / ((d : ℝ) - 1)) (hκ₂ : kappa2 d m < κ) (hκ₁ : κ < kappa1 d m) :
    HasDerivAt (fun t ↦ g1 d m (etaKappa d m t) * g2 d m (etaKappa d m t))
      ((1 / 2) * sKappa d m κ ^ 2) κ := by
  have hd1 : 1 ≤ d := by omega
  have hm_lt1 := m_lt_one_of_lt_crit hd1 (m_lt_crit_case_iii (by omega) hm)
  have hη := one_lt_etaKappa_case_iii hd hm₀ hm hκ₂ hκ₁
  have hd4 : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hA : 0 < 1 / (m - 1) + ((d : ℝ) - 1) / 2 := by
    have h2 : 2 < (1 - m) * ((d : ℝ) - 1) := (div_lt_iff₀ (by linarith)).mp (by linarith)
    have h3 : -(((d : ℝ) - 1) / 2) < 1 / (m - 1) := by
      rw [lt_div_iff_of_neg (by linarith)]; linarith
    linarith
  exact hasDerivAt_g1_mul_g2_etaKappa_of hd1 hm₀ hm_lt1 hη
    (deriv_HFun_neg_of_A_pos hd1 hm₀ hm_lt1 hA hη).ne
    (hasDerivAt_etaKappa_case_iii hd hm₀ hm hκ₂ hκ₁)

/-- Exact derivative of `κ ↦ E[ρ_uni] - E[ρ_κ]` in Case i (`κ > κ₁`). -/
theorem hasDerivAt_energy_unif_sub_eqDensityKappa_case_i {d : ℕ} (hd : 1 ≤ d) {m κ : ℝ}
    (hm₀ : 0 < m) (hm_gt : 1 - 2 / (d : ℝ) < m) (hm₁ : m < 1) (hκ : kappa1 d m < κ) (x₀ : S(d)) :
    HasDerivAt
      (fun t ↦ sphereFastDiffusionEnergy d m t (TauCeti.Probability.uniformSphereMeasure E(d)) -
        sphereFastDiffusionEnergy d m t (acSphereMeasure d (eqDensityKappa d m t x₀)))
      ((1 / 2) * sKappa d m κ ^ 2) κ := by
  refine ((hasDerivAt_g1_mul_g2_etaKappa_case_i hd hm₀ hm_gt hm₁ hκ).const_add
    ((1 / (m - 1)) * TauCeti.roundSphereVolume d ^ (1 - m))).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hκ] with t ht
  exact energy_unif_sub_eqDensityKappa hd hm₀ hm₁ ((kappa1_pos d hm₀).trans ht)
    (one_lt_etaKappa_case_i hd hm₀ hm_gt hm₁ ht) (HFun_etaKappa_case_i hd hm₀ hm_gt hm₁ ht) x₀

/-- Exact derivative of `κ ↦ E[ρ_uni] - E[ρ_κ]` in Case ii (`κ₁ < κ < κ₂`). -/
theorem hasDerivAt_energy_unif_sub_eqDensityKappa_case_ii {d : ℕ} (hd : 3 ≤ d) {m κ : ℝ}
    (hm₁ : 1 - 2 / ((d : ℝ) - 1) < m) (hm₂ : m < 1 - 2 / (d : ℝ))
    (hκ₁ : kappa1 d m < κ) (hκ₂ : κ < kappa2 d m) (x₀ : S(d)) :
    HasDerivAt
      (fun t ↦ sphereFastDiffusionEnergy d m t (TauCeti.Probability.uniformSphereMeasure E(d)) -
        sphereFastDiffusionEnergy d m t (acSphereMeasure d (eqDensityKappa d m t x₀)))
      ((1 / 2) * sKappa d m κ ^ 2) κ := by
  have hd1 : 1 ≤ d := by omega
  have hm₀ := m_pos_case_ii hd hm₁
  have hm_lt1 := m_lt_one_of_lt_crit hd1 hm₂
  refine ((hasDerivAt_g1_mul_g2_etaKappa_case_ii hd hm₁ hm₂ hκ₁ hκ₂).const_add
    ((1 / (m - 1)) * TauCeti.roundSphereVolume d ^ (1 - m))).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hκ₁ hκ₂] with t ht
  exact energy_unif_sub_eqDensityKappa hd1 hm₀ hm_lt1 ((kappa1_pos d hm₀).trans ht.1)
    (one_lt_etaKappa_case_ii hd hm₁ hm₂ ht.1 ht.2) (HFun_etaKappa_case_ii hd hm₁ hm₂ ht.1 ht.2) x₀

/-- Exact derivative of `κ ↦ E[ρ_uni] - E[ρ_κ]` in Case iii (`κ₂ < κ < κ₁`). -/
theorem hasDerivAt_energy_unif_sub_eqDensityKappa_case_iii {d : ℕ} (hd : 4 ≤ d) {m κ : ℝ}
    (hm₀ : 0 < m) (hm : m < 1 - 2 / ((d : ℝ) - 1))
    (hκ₂ : kappa2 d m < κ) (hκ₁ : κ < kappa1 d m) (x₀ : S(d)) :
    HasDerivAt
      (fun t ↦ sphereFastDiffusionEnergy d m t (TauCeti.Probability.uniformSphereMeasure E(d)) -
        sphereFastDiffusionEnergy d m t (acSphereMeasure d (eqDensityKappa d m t x₀)))
      ((1 / 2) * sKappa d m κ ^ 2) κ := by
  have hd1 : 1 ≤ d := by omega
  have hm₂ := m_lt_crit_case_iii (by omega) hm
  have hm_lt1 := m_lt_one_of_lt_crit hd1 hm₂
  refine ((hasDerivAt_g1_mul_g2_etaKappa_case_iii hd hm₀ hm hκ₂ hκ₁).const_add
    ((1 / (m - 1)) * TauCeti.roundSphereVolume d ^ (1 - m))).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hκ₂ hκ₁] with t ht
  exact energy_unif_sub_eqDensityKappa hd1 hm₀ hm_lt1 ((kappa2_pos hd1 hm₀ hm₂).trans ht.1)
    (one_lt_etaKappa_case_iii hd hm₀ hm ht.1 ht.2) (HFun_etaKappa_case_iii hd hm₀ hm ht.1 ht.2) x₀

/-- Strict monotonicity of `κ ↦ E[ρ_uni] - E[ρ_κ]` on `(κ₁, ∞)` in Case i. -/
theorem strictMonoOn_energy_unif_sub_eqDensityKappa_case_i {d : ℕ} (hd : 1 ≤ d) {m : ℝ}
    (hm₀ : 0 < m) (hm_gt : 1 - 2 / (d : ℝ) < m) (hm₁ : m < 1) (x₀ : S(d)) :
    StrictMonoOn
      (fun t ↦ sphereFastDiffusionEnergy d m t (TauCeti.Probability.uniformSphereMeasure E(d)) -
        sphereFastDiffusionEnergy d m t (acSphereMeasure d (eqDensityKappa d m t x₀)))
      (Ioi (kappa1 d m)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi _)
    (fun κ hκ ↦ (hasDerivAt_energy_unif_sub_eqDensityKappa_case_i hd hm₀ hm_gt hm₁ hκ
      x₀).differentiableAt.continuousAt.continuousWithinAt) fun κ hκ ↦ ?_
  rw [interior_Ioi] at hκ
  rw [(hasDerivAt_energy_unif_sub_eqDensityKappa_case_i hd hm₀ hm_gt hm₁ hκ x₀).deriv]
  have hs : 0 < sKappa d m κ := by
    rw [sKappa_def]; exact sFun_pos d hm₁ (one_lt_etaKappa_case_i hd hm₀ hm_gt hm₁ hκ)
  positivity

/-- Strict monotonicity of `κ ↦ E[ρ_uni] - E[ρ_κ]` on `(κ₁, κ₂)` in Case ii. -/
theorem strictMonoOn_energy_unif_sub_eqDensityKappa_case_ii {d : ℕ} (hd : 3 ≤ d) {m : ℝ}
    (hm₁ : 1 - 2 / ((d : ℝ) - 1) < m) (hm₂ : m < 1 - 2 / (d : ℝ)) (x₀ : S(d)) :
    StrictMonoOn
      (fun t ↦ sphereFastDiffusionEnergy d m t (TauCeti.Probability.uniformSphereMeasure E(d)) -
        sphereFastDiffusionEnergy d m t (acSphereMeasure d (eqDensityKappa d m t x₀)))
      (Ioo (kappa1 d m) (kappa2 d m)) := by
  have hm_lt1 := m_lt_one_of_lt_crit (by omega) hm₂
  refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun κ hκ ↦ (hasDerivAt_energy_unif_sub_eqDensityKappa_case_ii hd hm₁ hm₂ hκ.1 hκ.2
      x₀).differentiableAt.continuousAt.continuousWithinAt) fun κ hκ ↦ ?_
  rw [interior_Ioo] at hκ
  rw [(hasDerivAt_energy_unif_sub_eqDensityKappa_case_ii hd hm₁ hm₂ hκ.1 hκ.2 x₀).deriv]
  have hs : 0 < sKappa d m κ := by
    rw [sKappa_def]; exact sFun_pos d hm_lt1 (one_lt_etaKappa_case_ii hd hm₁ hm₂ hκ.1 hκ.2)
  positivity

/-- Strict monotonicity of `κ ↦ E[ρ_uni] - E[ρ_κ]` on `(κ₂, κ₁)` in Case iii. -/
theorem strictMonoOn_energy_unif_sub_eqDensityKappa_case_iii {d : ℕ} (hd : 4 ≤ d) {m : ℝ}
    (hm₀ : 0 < m) (hm : m < 1 - 2 / ((d : ℝ) - 1)) (x₀ : S(d)) :
    StrictMonoOn
      (fun t ↦ sphereFastDiffusionEnergy d m t (TauCeti.Probability.uniformSphereMeasure E(d)) -
        sphereFastDiffusionEnergy d m t (acSphereMeasure d (eqDensityKappa d m t x₀)))
      (Ioo (kappa2 d m) (kappa1 d m)) := by
  have hm_lt1 := m_lt_one_of_lt_crit (by omega) (m_lt_crit_case_iii (by omega) hm)
  refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun κ hκ ↦ (hasDerivAt_energy_unif_sub_eqDensityKappa_case_iii hd hm₀ hm hκ.1 hκ.2
      x₀).differentiableAt.continuousAt.continuousWithinAt) fun κ hκ ↦ ?_
  rw [interior_Ioo] at hκ
  rw [(hasDerivAt_energy_unif_sub_eqDensityKappa_case_iii hd hm₀ hm hκ.1 hκ.2 x₀).deriv]
  have hs : 0 < sKappa d m κ := by
    rw [sKappa_def]; exact sFun_pos d hm_lt1 (one_lt_etaKappa_case_iii hd hm₀ hm hκ.1 hκ.2)
  positivity

/-- Asymptotic limit `lim_{η → ∞} g₁(η) g₂(η) = -(1 / (m - 1)) |S^d|^{1 - m}`. -/
theorem tendsto_g1_mul_g2_atTop {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm₀ : 0 < m) (hm₁ : m < 1) :
    Tendsto (fun η ↦ g1 d m η * g2 d m η) atTop
      (𝓝 (-(1 / (m - 1)) * TauCeti.roundSphereVolume d ^ (1 - m))) := by
  have hrew : ∀ᶠ η : ℝ in atTop, g1 d m η * g2 d m η =
      -(1 / m) * (-(HFun d m η)⁻¹ * sFun d m η * η) +
        ((m - 2) / (2 * m)) * (HFun d m η)⁻¹ * sFun d m η ^ 2 := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with η hη
    have hI₀ := thetaIntegral0_pos d (1 / (m - 1)) hη
    have hI₁ := thetaIntegral1_pos d (div_neg_of_pos_of_neg one_pos (by linarith : m - 1 < 0)) hη
    have hA := Metric.unitSphereArea_pos hd
    have hI0pow : thetaIntegral0 d (1 / (m - 1)) η ^ (m - 2) =
        thetaIntegral0 d (1 / (m - 1)) η ^ m / thetaIntegral0 d (1 / (m - 1)) η ^ 2 := by
      rw [eq_div_iff (pow_ne_zero 2 hI₀.ne'), ← Real.rpow_natCast _ 2, ← Real.rpow_add hI₀]
      norm_num
    rw [g1_eq_linear d hm₁ hη, g2_def, HFun_def, sFun_def, hI0pow]
    field_simp [hm₀.ne', (by linarith : 1 - m ≠ 0), (Real.rpow_pos_of_pos hA _).ne', hI₁.ne',
      (Real.rpow_pos_of_pos hI₀ _).ne', hI₀.ne']
  refine (tendsto_congr' hrew).mpr ?_
  have hsum := ((tendsto_lambda_atTop hd hm₀ hm₁).const_mul (-(1 / m))).add
    (((tendsto_HFun_inv_atTop hd hm₀ hm₁).const_mul ((m - 2) / (2 * m))).mul
      ((tendsto_sFun_atTop hd hm₁).pow 2))
  have hval : -(1 / m) * lambdaUni d m + (m - 2) / (2 * m) * kappa1 d m * 0 ^ 2 =
      -(1 / (m - 1)) * TauCeti.roundSphereVolume d ^ (1 - m) := by
    rw [lambdaUni_def]; field_simp [hm₀.ne', (by linarith : m - 1 ≠ 0)]; ring
  rwa [hval] at hsum

/-- Right-hand limit `lim_{η ↘ 1} g₁(η) g₂(η) = g₁(1) g₂(1)` when `m < 1 - 2 / d`. -/
theorem tendsto_g1_mul_g2_nhdsGT_one {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm : m < 1 - 2 / (d : ℝ)) :
    Tendsto (fun η ↦ g1 d m η * g2 d m η) (𝓝[>] 1) (𝓝 (g1 d m 1 * g2 d m 1)) := by
  have hm₁ := m_lt_one_of_lt_crit hd hm
  have hg1_cont : ContinuousOn (fun η ↦ 2 * η * thetaIntegral0 d (1 / (m - 1)) η +
      (m - 2) * thetaIntegral1 d (1 / (m - 1)) η) (Ici 1) :=
    ((continuousOn_const.mul continuousOn_id).mul (continuousOn_thetaIntegral0_Ici hd hm)).add
      (continuousOn_const.mul (continuousOn_thetaIntegral1_Ici hd hm))
  have hg2_cont : ContinuousOn (g2 d m) (Ici 1) := by
    rw [show g2 d m = fun η ↦ (1 / (2 * (1 - m) * Metric.unitSphereArea d ^ (m - 1))) *
        (1 / thetaIntegral0 d (1 / (m - 1)) η ^ m) from funext fun _ ↦ g2_def d m _]
    refine continuousOn_const.mul (continuousOn_const.div
      ((continuousOn_thetaIntegral0_Ici hd hm).rpow_const fun η hη ↦ Or.inl ?_) fun η hη ↦ ?_)
    · exact (eq_or_lt_of_le (mem_Ici.mp hη)).elim
        (fun h ↦ h ▸ (thetaIntegral0_one_pos hd (neg_d2_lt_p hd hm)).ne')
        (fun h ↦ (thetaIntegral0_pos d _ h).ne')
    · exact (Real.rpow_pos_of_pos ((eq_or_lt_of_le (mem_Ici.mp hη)).elim
        (fun h ↦ h ▸ thetaIntegral0_one_pos hd (neg_d2_lt_p hd hm))
        (fun h ↦ thetaIntegral0_pos d _ h)) _).ne'
  have hlim := ((hg1_cont.mul hg2_cont).continuousWithinAt (mem_Ici.mpr le_rfl)).mono_left
    (nhdsWithin_mono 1 Ioi_subset_Ici_self)
  simp only [Pi.mul_apply] at hlim
  rw [show 2 * (1 : ℝ) * thetaIntegral0 d (1 / (m - 1)) 1 +
      (m - 2) * thetaIntegral1 d (1 / (m - 1)) 1 = g1 d m 1 by
    rw [g1_one_eq_linear hd hm]; ring] at hlim
  exact hlim.congr' (eventually_of_mem self_mem_nhdsWithin fun η hη ↦ by
    dsimp only [Pi.mul_apply]; rw [g1_eq_linear d hm₁ hη])

/-! ### Step 2: Mixed-equilibrium energy formula and boundary matching at `κ₂` -/

/-- Explicit scalar formula for `E[mixedEqMeasure d m α x₀]` (independent of `x₀ ∈ S^d`). -/
theorem sphereFastDiffusionEnergy_mixedEqMeasure {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (κ : ℝ) {α : ℝ}
    (hm : m < 1 - 2 / (d : ℝ)) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (x₀ : S(d)) :
    sphereFastDiffusionEnergy d m κ (mixedEqMeasure d m α x₀) =
      (1 / (m - 1)) * (1 - α) ^ m *
          (Metric.unitSphereArea d ^ (1 - m) * thetaIntegral0 d (1 / (m - 1)) 1 ^ (1 - m) *
            (1 - sBar d m)) +
        (κ / 2) * (1 - (α + (1 - α) * sBar d m) ^ 2) := by
  have hI0 := thetaIntegral0_one_pos hd (neg_d2_lt_p hd hm)
  rw [mixedEqMeasure_def, sphereFastDiffusionEnergy_mixedSphereMeasure_aligned hd m κ hα₀ hα₁ x₀
      (isSphereProbDensity_singRegDensity hd hm x₀) (by
        rw [norm_densityBarycenter_singRegDensity hd hm x₀,
          densityBarycenter_singRegDensity hd hm]),
    integral_const_mul, integral_singRegDensity_rpow hd hm x₀,
    norm_densityBarycenter_singRegDensity hd hm x₀, ← thetaIntegral0_def,
    Real.mul_rpow (Metric.unitSphereArea_pos hd).le hI0.le]
  ring

/-- `E[mixedEqMeasure d m α x₀]` equals the axis-independent scalar `mixedEqEnergyVal d m κ α`. -/
theorem sphereFastDiffusionEnergy_mixedEqMeasure_eq_val {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (κ : ℝ)
    {α : ℝ} (hm : m < 1 - 2 / (d : ℝ)) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (x₀ : S(d)) :
    sphereFastDiffusionEnergy d m κ (mixedEqMeasure d m α x₀) = mixedEqEnergyVal d m κ α := by
  rw [mixedEqEnergyVal_def]; exact sphereFastDiffusionEnergy_mixedEqMeasure hd κ hm hα₀ hα₁ x₀

/-- At `κ = κ₂`, the `η ↘ 1` limit of `E[ρ_uni] - E[ρ_κ]` matches `E[ρ_uni] - E[μ_0]`. -/
theorem energy_unif_sub_mixedEqMeasure_zero_at_kappa2 {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm₀ : 0 < m)
    (hm : m < 1 - 2 / (d : ℝ)) (x₀ : S(d)) :
    sphereFastDiffusionEnergy d m (kappa2 d m) (TauCeti.Probability.uniformSphereMeasure E(d)) -
        sphereFastDiffusionEnergy d m (kappa2 d m) (mixedEqMeasure d m 0 x₀) =
      (1 / (m - 1)) * TauCeti.roundSphereVolume d ^ (1 - m) + g1 d m 1 * g2 d m 1 := by
  have hm₁ := m_lt_one_of_lt_crit hd hm
  have hI₀ := thetaIntegral0_one_pos hd (neg_d2_lt_p hd hm)
  have hA := Metric.unitSphereArea_pos hd
  have hI₁ : thetaIntegral1 d (1 / (m - 1)) 1 = sBar d m * thetaIntegral0 d (1 / (m - 1)) 1 := by
    rw [← sFun_one_eq_sBar hd hm, sFun_def, div_mul_cancel₀ _ hI₀.ne']
  have hAr : Metric.unitSphereArea d ^ (1 - m) = (Metric.unitSphereArea d ^ (m - 1))⁻¹ := by
    rw [← Real.rpow_neg hA.le]; congr 1; ring
  have hIr : thetaIntegral0 d (1 / (m - 1)) 1 ^ (1 - m) =
      thetaIntegral0 d (1 / (m - 1)) 1 / thetaIntegral0 d (1 / (m - 1)) 1 ^ m := by
    rw [Real.rpow_sub hI₀, Real.rpow_one]
  rw [sphereFastDiffusionEnergy_uniformSphereMeasure,
    sphereFastDiffusionEnergy_mixedEqMeasure hd (kappa2 d m) hm le_rfl zero_le_one x₀,
    sub_zero, Real.one_rpow, mul_one, zero_add, one_mul, g1_one_eq_linear hd hm, g2_def, hI₁,
    show (kappa2 d m / 2) * (1 - sBar d m ^ 2) =
      kappa2 d m / 2 - (1 / 2) * (kappa2 d m * sBar d m) * sBar d m by ring,
    kappa2_mul_sBar hd hm₀ hm, hAr, hIr]
  field_simp [(by linarith : m - 1 ≠ 0), (by linarith : 1 - m ≠ 0),
    (Real.rpow_pos_of_pos hA _).ne', (Real.rpow_pos_of_pos hI₀ _).ne']
  ring

/-! ### Step 1 consequences: energy comparisons between `ρ_κ` and `ρ_uni` -/

private lemma tendsto_unif_sub_eqDensityKappa_zero_of {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm₀ : 0 < m)
    (hm₁ : m < 1) {l : Filter ℝ} (hlim : Tendsto (etaKappa d m) l atTop)
    (hev : ∀ᶠ t in l, 0 < t ∧ 1 < etaKappa d m t ∧ HFun d m (etaKappa d m t) = t⁻¹) (x₀ : S(d)) :
    Tendsto
      (fun t ↦ sphereFastDiffusionEnergy d m t (TauCeti.Probability.uniformSphereMeasure E(d)) -
        sphereFastDiffusionEnergy d m t (acSphereMeasure d (eqDensityKappa d m t x₀))) l (𝓝 0) := by
  have h1 := ((tendsto_g1_mul_g2_atTop hd hm₀ hm₁).comp hlim).const_add
    ((1 / (m - 1)) * TauCeti.roundSphereVolume d ^ (1 - m))
  rw [show (1 / (m - 1)) * TauCeti.roundSphereVolume d ^ (1 - m) +
      -(1 / (m - 1)) * TauCeti.roundSphereVolume d ^ (1 - m) = 0 by ring] at h1
  exact h1.congr' (hev.mono fun t ⟨ht0, hη, hH⟩ ↦
    (energy_unif_sub_eqDensityKappa hd hm₀ hm₁ ht0 hη hH x₀).symm)

private lemma tendsto_unif_sub_eqDensityKappa_kappa2_of {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm₀ : 0 < m)
    (hm : m < 1 - 2 / (d : ℝ)) {l : Filter ℝ} (hlim : Tendsto (etaKappa d m) l (𝓝[>] 1))
    (hev : ∀ᶠ t in l, 0 < t ∧ 1 < etaKappa d m t ∧ HFun d m (etaKappa d m t) = t⁻¹) (x₀ : S(d)) :
    Tendsto
      (fun t ↦ sphereFastDiffusionEnergy d m t (TauCeti.Probability.uniformSphereMeasure E(d)) -
        sphereFastDiffusionEnergy d m t (acSphereMeasure d (eqDensityKappa d m t x₀))) l
      (𝓝 (sphereFastDiffusionEnergy d m (kappa2 d m)
          (TauCeti.Probability.uniformSphereMeasure E(d)) -
        sphereFastDiffusionEnergy d m (kappa2 d m) (mixedEqMeasure d m 0 x₀))) := by
  rw [energy_unif_sub_mixedEqMeasure_zero_at_kappa2 hd hm₀ hm x₀]
  exact (((tendsto_g1_mul_g2_nhdsGT_one hd hm).comp hlim).const_add
    ((1 / (m - 1)) * TauCeti.roundSphereVolume d ^ (1 - m))).congr'
    (hev.mono fun t ⟨ht0, hη, hH⟩ ↦
      (energy_unif_sub_eqDensityKappa hd hm₀ (m_lt_one_of_lt_crit hd hm) ht0 hη hH x₀).symm)

/-- In Case i (`κ > κ₁`), the AC equilibrium has strictly lower energy than `ρ_uni`. -/
theorem energy_eqDensityKappa_lt_unif_case_i {d : ℕ} (hd : 1 ≤ d) {m κ : ℝ} (hm₀ : 0 < m)
    (hm_gt : 1 - 2 / (d : ℝ) < m) (hm₁ : m < 1) (hκ : kappa1 d m < κ) (x₀ : S(d)) :
    sphereFastDiffusionEnergy d m κ (acSphereMeasure d (eqDensityKappa d m κ x₀)) <
      sphereFastDiffusionEnergy d m κ (TauCeti.Probability.uniformSphereMeasure E(d)) := by
  have hlim := tendsto_unif_sub_eqDensityKappa_zero_of hd hm₀ hm₁
    (tendsto_etaKappa_nhdsGT_kappa1_case_i hd hm₀ hm_gt hm₁)
    (eventually_of_mem self_mem_nhdsWithin fun t ht ↦
      ⟨(kappa1_pos d hm₀).trans ht, one_lt_etaKappa_case_i hd hm₀ hm_gt hm₁ ht,
        HFun_etaKappa_case_i hd hm₀ hm_gt hm₁ ht⟩) x₀
  have hpos := lt_of_strictMonoOn_tendsto_nhdsGT_Ioi
    (strictMonoOn_energy_unif_sub_eqDensityKappa_case_i hd hm₀ hm_gt hm₁ x₀) hlim hκ
  exact sub_pos.mp hpos

/-- In Case ii (`κ₁ < κ < κ₂`), the AC equilibrium has strictly lower energy than `ρ_uni`. -/
theorem energy_eqDensityKappa_lt_unif_case_ii {d : ℕ} (hd : 3 ≤ d) {m κ : ℝ}
    (hm₁ : 1 - 2 / ((d : ℝ) - 1) < m) (hm₂ : m < 1 - 2 / (d : ℝ))
    (hκ₁ : kappa1 d m < κ) (hκ₂ : κ < kappa2 d m) (x₀ : S(d)) :
    sphereFastDiffusionEnergy d m κ (acSphereMeasure d (eqDensityKappa d m κ x₀)) <
      sphereFastDiffusionEnergy d m κ (TauCeti.Probability.uniformSphereMeasure E(d)) := by
  have hm₀ := m_pos_case_ii hd hm₁
  have hlim := tendsto_unif_sub_eqDensityKappa_zero_of (by omega) hm₀
    (m_lt_one_of_lt_crit (by omega) hm₂) (tendsto_etaKappa_nhdsGT_kappa1_case_ii hd hm₁ hm₂)
    (eventually_of_mem (Ioo_mem_nhdsGT (kappa1_lt_kappa2 hd hm₁ hm₂)) fun t ht ↦
      ⟨(kappa1_pos d hm₀).trans ht.1, one_lt_etaKappa_case_ii hd hm₁ hm₂ ht.1 ht.2,
        HFun_etaKappa_case_ii hd hm₁ hm₂ ht.1 ht.2⟩) x₀
  have hpos := lt_of_strictMonoOn_tendsto_nhdsGT
    (strictMonoOn_energy_unif_sub_eqDensityKappa_case_ii hd hm₁ hm₂ x₀) hlim ⟨hκ₁, hκ₂⟩
  exact sub_pos.mp hpos

/-- In Case ii at `κ = κ₂`, the boundary mixed equilibrium `μ_0` has strictly lower energy
than `ρ_uni`. -/
theorem energy_mixedEqMeasure_zero_lt_unif_at_kappa2_case_ii {d : ℕ} (hd : 3 ≤ d) {m : ℝ}
    (hm₁ : 1 - 2 / ((d : ℝ) - 1) < m) (hm₂ : m < 1 - 2 / (d : ℝ)) (x₀ : S(d)) :
    sphereFastDiffusionEnergy d m (kappa2 d m) (mixedEqMeasure d m 0 x₀) <
      sphereFastDiffusionEnergy d m (kappa2 d m)
        (TauCeti.Probability.uniformSphereMeasure E(d)) := by
  have hm₀ := m_pos_case_ii hd hm₁
  have h12 := kappa1_lt_kappa2 hd hm₁ hm₂
  have hlim := tendsto_unif_sub_eqDensityKappa_kappa2_of (by omega) hm₀ hm₂
    (tendsto_etaKappa_nhdsLT_kappa2_case_ii hd hm₁ hm₂)
    (eventually_of_mem (Ioo_mem_nhdsLT h12) fun t ht ↦
      ⟨(kappa1_pos d hm₀).trans ht.1, one_lt_etaKappa_case_ii hd hm₁ hm₂ ht.1 ht.2,
        HFun_etaKappa_case_ii hd hm₁ hm₂ ht.1 ht.2⟩) x₀
  let κ' := (kappa1 d m + kappa2 d m) / 2
  have hmem : κ' ∈ Ioo (kappa1 d m) (kappa2 d m) := ⟨by dsimp only [κ']; linarith,
    by dsimp only [κ']; linarith⟩
  have h0 : 0 < sphereFastDiffusionEnergy d m κ' (TauCeti.Probability.uniformSphereMeasure E(d)) -
      sphereFastDiffusionEnergy d m κ' (acSphereMeasure d (eqDensityKappa d m κ' x₀)) :=
    sub_pos.mpr (energy_eqDensityKappa_lt_unif_case_ii hd hm₁ hm₂ hmem.1 hmem.2 x₀)
  have hlt := lt_of_strictMonoOn_tendsto_nhdsLT
    (strictMonoOn_energy_unif_sub_eqDensityKappa_case_ii hd hm₁ hm₂ x₀) hlim hmem
  exact sub_pos.mp (h0.trans hlt)

/-- In Case iii (`κ₂ < κ < κ₁`), `ρ_uni` has strictly lower energy than the AC equilibrium `ρ_κ`. -/
theorem energy_unif_lt_eqDensityKappa_case_iii {d : ℕ} (hd : 4 ≤ d) {m κ : ℝ} (hm₀ : 0 < m)
    (hm : m < 1 - 2 / ((d : ℝ) - 1)) (hκ₂ : kappa2 d m < κ) (hκ₁ : κ < kappa1 d m) (x₀ : S(d)) :
    sphereFastDiffusionEnergy d m κ (TauCeti.Probability.uniformSphereMeasure E(d)) <
      sphereFastDiffusionEnergy d m κ (acSphereMeasure d (eqDensityKappa d m κ x₀)) := by
  have hm₂ := m_lt_crit_case_iii (by omega) hm
  have hlim := tendsto_unif_sub_eqDensityKappa_zero_of (by omega) hm₀
    (m_lt_one_of_lt_crit (by omega) hm₂) (tendsto_etaKappa_nhdsLT_kappa1_case_iii hd hm₀ hm)
    (eventually_of_mem (Ioo_mem_nhdsLT (kappa2_lt_kappa1 hd hm₀ hm)) fun t ht ↦
      ⟨(kappa2_pos (by omega) hm₀ hm₂).trans ht.1, one_lt_etaKappa_case_iii hd hm₀ hm ht.1 ht.2,
        HFun_etaKappa_case_iii hd hm₀ hm ht.1 ht.2⟩) x₀
  have hneg := lt_of_strictMonoOn_tendsto_nhdsLT
    (strictMonoOn_energy_unif_sub_eqDensityKappa_case_iii hd hm₀ hm x₀) hlim ⟨hκ₂, hκ₁⟩
  exact sub_neg.mp hneg

/-- In Case iii at `κ = κ₂`, `ρ_uni` has strictly lower energy than the boundary equilibrium
`μ_0`. -/
theorem energy_unif_lt_mixedEqMeasure_zero_at_kappa2_case_iii {d : ℕ} (hd : 4 ≤ d) {m : ℝ}
    (hm₀ : 0 < m) (hm : m < 1 - 2 / ((d : ℝ) - 1)) (x₀ : S(d)) :
    sphereFastDiffusionEnergy d m (kappa2 d m) (TauCeti.Probability.uniformSphereMeasure E(d)) <
      sphereFastDiffusionEnergy d m (kappa2 d m) (mixedEqMeasure d m 0 x₀) := by
  have hm₂ := m_lt_crit_case_iii (by omega) hm
  have h21 := kappa2_lt_kappa1 hd hm₀ hm
  have hlim := tendsto_unif_sub_eqDensityKappa_kappa2_of (by omega) hm₀ hm₂
    (tendsto_etaKappa_nhdsGT_kappa2_case_iii hd hm₀ hm)
    (eventually_of_mem (Ioo_mem_nhdsGT h21) fun t ht ↦
      ⟨(kappa2_pos (by omega) hm₀ hm₂).trans ht.1, one_lt_etaKappa_case_iii hd hm₀ hm ht.1 ht.2,
        HFun_etaKappa_case_iii hd hm₀ hm ht.1 ht.2⟩) x₀
  let κ' := (kappa2 d m + kappa1 d m) / 2
  have hmem : κ' ∈ Ioo (kappa2 d m) (kappa1 d m) := ⟨by dsimp only [κ']; linarith,
    by dsimp only [κ']; linarith⟩
  have hneg : sphereFastDiffusionEnergy d m κ' (TauCeti.Probability.uniformSphereMeasure E(d)) -
      sphereFastDiffusionEnergy d m κ' (acSphereMeasure d (eqDensityKappa d m κ' x₀)) < 0 :=
    sub_neg.mpr (energy_unif_lt_eqDensityKappa_case_iii hd hm₀ hm hmem.1 hmem.2 x₀)
  have hlt := lt_of_strictMonoOn_tendsto_nhdsGT
    (strictMonoOn_energy_unif_sub_eqDensityKappa_case_iii hd hm₀ hm x₀) hlim hmem
  exact sub_neg.mp (hlt.trans hneg)

/-! ### Step 2: Cancellation identity, derivatives, and monotonicity for `μ_{α_κ}` and `μ_{α̃_κ}` -/

/-- Cancellation identity relating the entropy derivative term to the interaction derivative
term whenever `f_κ(α) = g(α)`. -/
theorem mixedEq_entropy_cancel {d : ℕ} (hd : 1 ≤ d) {m κ α : ℝ} (hm₀ : 0 < m)
    (hm : m < 1 - 2 / (d : ℝ)) (heq : fKappa d m κ α = gSing d m α) (x₀ : S(d)) :
    (m / (m - 1)) * (1 - α) ^ (m - 1) * (∫ x, singRegDensity d m x₀ x ^ m ∂dS(d)) =
      -(κ * (1 - sBar d m) * (α + (1 - α) * sBar d m)) := by
  have hm₁ := m_lt_one_of_lt_crit hd hm
  have hI₀ := thetaIntegral0_one_pos hd (neg_d2_lt_p hd hm)
  have hαeq := (alphaEq_iff_fKappa_eq_gSing hd hm₀ hm κ α).mpr heq
  rw [integral_singRegDensity_rpow hd hm x₀, ← thetaIntegral0_def,
    Real.mul_rpow (Metric.unitSphereArea_pos hd).le hI₀.le,
    show -(κ * (1 - sBar d m) * (α + (1 - α) * sBar d m)) =
      -(1 - sBar d m) * (κ * (α + (1 - α) * sBar d m)) by ring, hαeq]
  field_simp [(by linarith : m - 1 ≠ 0), (by linarith : 1 - m ≠ 0)]
  ring

private lemma hasDerivAt_unif_sub_mixedEq_of {d : ℕ} (hd : 1 ≤ d) {m κ α' : ℝ} {α : ℝ → ℝ}
    (hm₀ : 0 < m) (hm : m < 1 - 2 / (d : ℝ)) (hα₁ : α κ < 1)
    (hmem : ∀ᶠ t in 𝓝 κ, α t ∈ Icc (0 : ℝ) 1)
    (heq : fKappa d m κ (α κ) = gSing d m (α κ)) (hderiv : HasDerivAt α α' κ) (x₀ : S(d)) :
    HasDerivAt
      (fun t ↦ sphereFastDiffusionEnergy d m t (TauCeti.Probability.uniformSphereMeasure E(d)) -
        sphereFastDiffusionEnergy d m t (mixedEqMeasure d m (α t) x₀))
      ((1 / 2) * (α κ + (1 - α κ) * sBar d m) ^ 2) κ := by
  set M := Metric.unitSphereArea d ^ (1 - m) * thetaIntegral0 d (1 / (m - 1)) 1 ^ (1 - m) *
    (1 - sBar d m)
  have hM_eq : M = ∫ x, singRegDensity d m x₀ x ^ m ∂dS(d) := by
    rw [integral_singRegDensity_rpow hd hm x₀, ← thetaIntegral0_def,
      Real.mul_rpow (Metric.unitSphereArea_pos hd).le
        (thetaIntegral0_one_pos hd (neg_d2_lt_p hd hm)).le]
    dsimp only [M]; ring
  have h1 : HasDerivAt (fun t : ℝ ↦ (1 - α t) ^ m) (m * (1 - α κ) ^ (m - 1) * (-α')) κ :=
    ((hderiv.const_sub 1).rpow_const (p := m) (Or.inl (sub_pos.mpr hα₁).ne')).congr_deriv (by ring)
  have h2 : HasDerivAt (fun t : ℝ ↦ α t + (1 - α t) * sBar d m) ((1 - sBar d m) * α') κ :=
    (hderiv.add ((hderiv.const_sub 1).mul_const (sBar d m))).congr_deriv (by ring)
  have h3 : HasDerivAt (fun t : ℝ ↦ (t / 2) * (α t + (1 - α t) * sBar d m) ^ 2)
      ((1 / 2) * (α κ + (1 - α κ) * sBar d m) ^ 2 +
        κ * (1 - sBar d m) * (α κ + (1 - α κ) * sBar d m) * α') κ := by
    refine (((hasDerivAt_id κ).div_const 2).mul (h2.pow 2)).congr_deriv ?_
    simp only [id_eq, Pi.pow_apply]; ring
  have htot : HasDerivAt (fun t : ℝ ↦ (1 / (m - 1)) * TauCeti.roundSphereVolume d ^ (1 - m) -
        (1 / (m - 1)) * (1 - α t) ^ m * M + (t / 2) * (α t + (1 - α t) * sBar d m) ^ 2)
      ((1 / 2) * (α κ + (1 - α κ) * sBar d m) ^ 2) κ := by
    refine (((hasDerivAt_const κ ((1 / (m - 1)) * TauCeti.roundSphereVolume d ^ (1 - m))).sub
      ((h1.const_mul (1 / (m - 1))).mul_const M)).add h3).congr_deriv ?_
    have hcancel := mixedEq_entropy_cancel hd hm₀ hm heq x₀
    rw [← hM_eq] at hcancel
    have hterm : -(1 / (m - 1) * (m * (1 - α κ) ^ (m - 1) * -α') * M) =
        ((m / (m - 1)) * (1 - α κ) ^ (m - 1) * M) * α' := by ring
    rw [zero_sub, hterm, hcancel]; ring
  refine htot.congr_of_eventuallyEq ?_
  filter_upwards [hmem] with t ht
  rw [sphereFastDiffusionEnergy_uniformSphereMeasure,
    sphereFastDiffusionEnergy_mixedEqMeasure hd t hm ht.1 ht.2 x₀]
  dsimp only [M]; ring

/-- Exact derivative `(d / dκ)(E[ρ_uni] - E[μ_{α_κ}]) = (1 / 2) (α_κ + (1 - α_κ) s̄)²` in
Case ii (`κ > κ₂`). -/
theorem hasDerivAt_energy_unif_sub_mixedEqKappa_case_ii {d : ℕ} (hd : 3 ≤ d) {m κ : ℝ}
    (hm₁ : 1 - 2 / ((d : ℝ) - 1) < m) (hm₂ : m < 1 - 2 / (d : ℝ)) (hκ : kappa2 d m < κ)
    (x₀ : S(d)) :
    HasDerivAt
      (fun t ↦ sphereFastDiffusionEnergy d m t (TauCeti.Probability.uniformSphereMeasure E(d)) -
        sphereFastDiffusionEnergy d m t (mixedEqKappa d m t x₀))
      ((1 / 2) * (alphaKappa d m κ + (1 - alphaKappa d m κ) * sBar d m) ^ 2) κ := by
  have hmem := alphaKappa_mem_Ioo_case_ii hd hm₁ hm₂ hκ
  exact (hasDerivAt_unif_sub_mixedEq_of (by omega) (m_pos_case_ii hd hm₁) hm₂ hmem.2
    (eventually_of_mem (Ioi_mem_nhds hκ) fun t ht ↦
      let h := alphaKappa_mem_Ioo_case_ii hd hm₁ hm₂ ht; ⟨h.1.le, h.2.le⟩)
    (fKappa_alphaKappa_eq_gSing_case_ii hd hm₁ hm₂ hκ.le)
    (hasDerivAt_alphaKappa_case_ii hd hm₁ hm₂ hκ) x₀).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by dsimp only; rw [mixedEqKappa_def])

/-- Exact derivative `(d / dκ)(E[ρ_uni] - E[μ_{α_κ}]) = (1 / 2) (α_κ + (1 - α_κ) s̄)²` in
Case iii (`κ > κ₃`). -/
theorem hasDerivAt_energy_unif_sub_mixedEqKappa_case_iii {d : ℕ} (hd : 3 ≤ d) {m κ : ℝ}
    (hm₀ : 0 < m) (hm : m < 1 - 2 / ((d : ℝ) - 1)) (hκ : kappa3 d m < κ) (x₀ : S(d)) :
    HasDerivAt
      (fun t ↦ sphereFastDiffusionEnergy d m t (TauCeti.Probability.uniformSphereMeasure E(d)) -
        sphereFastDiffusionEnergy d m t (mixedEqKappa d m t x₀))
      ((1 / 2) * (alphaKappa d m κ + (1 - alphaKappa d m κ) * sBar d m) ^ 2) κ := by
  have hmem := alphaKappa_mem_Ioo_case_iii hd hm₀ hm hκ
  exact (hasDerivAt_unif_sub_mixedEq_of (by omega) hm₀ (m_lt_crit_case_iii hd hm) hmem.2
    (eventually_of_mem (Ioi_mem_nhds hκ) fun t ht ↦
      let h := alphaKappa_mem_Ioo_case_iii hd hm₀ hm ht
      ⟨(alphaBar_pos hd hm).le.trans h.1.le, h.2.le⟩)
    (fKappa_alphaKappa_eq_gSing_case_iii hd hm₀ hm hκ.le)
    (hasDerivAt_alphaKappa_case_iii hd hm₀ hm hκ) x₀).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by dsimp only; rw [mixedEqKappa_def])

/-- Exact derivative `(d / dκ)(E[ρ_uni] - E[μ_{α̃_κ}]) = (1 / 2) (α̃_κ + (1 - α̃_κ) s̄)²` in
Case iii (`κ₃ < κ < κ₂`). -/
theorem hasDerivAt_energy_unif_sub_mixedEqTildeKappa_case_iii {d : ℕ} (hd : 3 ≤ d) {m κ : ℝ}
    (hm₀ : 0 < m) (hm : m < 1 - 2 / ((d : ℝ) - 1)) (hκ₃ : kappa3 d m < κ)
    (hκ₂ : κ < kappa2 d m) (x₀ : S(d)) :
    HasDerivAt
      (fun t ↦ sphereFastDiffusionEnergy d m t (TauCeti.Probability.uniformSphereMeasure E(d)) -
        sphereFastDiffusionEnergy d m t (mixedEqTildeKappa d m t x₀))
      ((1 / 2) * (alphaTildeKappa d m κ + (1 - alphaTildeKappa d m κ) * sBar d m) ^ 2) κ := by
  have hm₂ := m_lt_crit_case_iii hd hm
  have hab1 := alphaBar_lt_one (by omega) hm₂
  have hmem := alphaTildeKappa_mem_Ioo_case_iii hd hm₀ hm hκ₃ hκ₂
  exact (hasDerivAt_unif_sub_mixedEq_of (by omega) hm₀ hm₂ (hmem.2.trans hab1)
    (eventually_of_mem (Ioo_mem_nhds hκ₃ hκ₂) fun t ht ↦
      let h := alphaTildeKappa_mem_Ioo_case_iii hd hm₀ hm ht.1 ht.2
      ⟨h.1.le, (h.2.trans hab1).le⟩)
    (fKappa_alphaTildeKappa_eq_gSing_case_iii hd hm₀ hm hκ₃.le hκ₂.le)
    (hasDerivAt_alphaTildeKappa_case_iii hd hm₀ hm hκ₃ hκ₂) x₀).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by dsimp only; rw [mixedEqTildeKappa_def])

private lemma continuousOn_unif_sub_mixedEq {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm : m < 1 - 2 / (d : ℝ))
    {S : Set ℝ} {α : ℝ → ℝ} (hα_cont : ContinuousOn α S) (hα_mem : ∀ t ∈ S, α t ∈ Ico (0 : ℝ) 1)
    (x₀ : S(d)) :
    ContinuousOn
      (fun t ↦ sphereFastDiffusionEnergy d m t (TauCeti.Probability.uniformSphereMeasure E(d)) -
        sphereFastDiffusionEnergy d m t (mixedEqMeasure d m (α t) x₀)) S := by
  set M := Metric.unitSphereArea d ^ (1 - m) * thetaIntegral0 d (1 / (m - 1)) 1 ^ (1 - m) *
    (1 - sBar d m)
  have hcont : ContinuousOn (fun t : ℝ ↦ (1 / (m - 1)) * TauCeti.roundSphereVolume d ^ (1 - m) -
      (1 / (m - 1)) * (1 - α t) ^ m * M + (t / 2) * (α t + (1 - α t) * sBar d m) ^ 2) S :=
    (continuousOn_const.sub ((continuousOn_const.mul
      ((continuousOn_const.sub hα_cont).rpow_const fun t ht ↦
        Or.inl (sub_pos.mpr (hα_mem t ht).2).ne')).mul continuousOn_const)).add
      ((continuousOn_id.div_const 2).mul
        ((hα_cont.add ((continuousOn_const.sub hα_cont).mul continuousOn_const)).pow 2))
  refine hcont.congr fun t ht ↦ ?_
  rw [sphereFastDiffusionEnergy_uniformSphereMeasure,
    sphereFastDiffusionEnergy_mixedEqMeasure hd t hm (hα_mem t ht).1 (hα_mem t ht).2.le x₀]
  dsimp only [M]; ring

private lemma continuousOn_alphaKappa_Ici_case_ii {d : ℕ} (hd : 3 ≤ d) {m : ℝ}
    (hm₁ : 1 - 2 / ((d : ℝ) - 1) < m) (hm₂ : m < 1 - 2 / (d : ℝ)) :
    ContinuousOn (alphaKappa d m) (Ici (kappa2 d m)) := fun _ hκ ↦
  (mem_Ici.mp hκ).eq_or_lt.elim
    (fun h ↦ by
      rw [← h, ← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt,
        alphaKappa_kappa2_case_ii hd hm₁ hm₂]
      exact tendsto_alphaKappa_nhdsGT_kappa2_case_ii hd hm₁ hm₂)
    (fun hgt ↦ (hasDerivAt_alphaKappa_case_ii hd hm₁ hm₂ hgt
      ).differentiableAt.continuousAt.continuousWithinAt)

private lemma continuousOn_alphaKappa_Ici_case_iii {d : ℕ} (hd : 3 ≤ d) {m : ℝ} (hm₀ : 0 < m)
    (hm : m < 1 - 2 / ((d : ℝ) - 1)) :
    ContinuousOn (alphaKappa d m) (Ici (kappa3 d m)) := fun _ hκ ↦
  (mem_Ici.mp hκ).eq_or_lt.elim
    (fun h ↦ by
      rw [← h, ← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt,
        alphaKappa_kappa3_case_iii hd hm₀ hm]
      exact tendsto_alphaKappa_nhdsGT_kappa3_case_iii hd hm₀ hm)
    (fun hgt ↦ (hasDerivAt_alphaKappa_case_iii hd hm₀ hm hgt
      ).differentiableAt.continuousAt.continuousWithinAt)

private lemma continuousOn_alphaTildeKappa_Icc_case_iii {d : ℕ} (hd : 3 ≤ d) {m : ℝ} (hm₀ : 0 < m)
    (hm : m < 1 - 2 / ((d : ℝ) - 1)) :
    ContinuousOn (alphaTildeKappa d m) (Icc (kappa3 d m) (kappa2 d m)) := by
  intro κ hκ
  rcases hκ.1.eq_or_lt with rfl | hgt
  · refine (continuousWithinAt_Ioi_iff_Ici.mp ?_).mono Icc_subset_Ici_self
    rw [ContinuousWithinAt, alphaTildeKappa_kappa3_case_iii hd hm₀ hm]
    exact tendsto_alphaTildeKappa_nhdsGT_kappa3_case_iii hd hm₀ hm
  · rcases hκ.2.eq_or_lt with rfl | hlt
    · refine (continuousWithinAt_Iio_iff_Iic.mp ?_).mono Icc_subset_Iic_self
      rw [ContinuousWithinAt, alphaTildeKappa_kappa2_case_iii hd hm₀ hm]
      exact tendsto_alphaTildeKappa_nhdsLT_kappa2_case_iii hd hm₀ hm
    · exact (hasDerivAt_alphaTildeKappa_case_iii hd hm₀ hm hgt hlt
        ).differentiableAt.continuousAt.continuousWithinAt

/-- Strict monotonicity of `κ ↦ E[ρ_uni] - E[μ_{α_κ}]` on `[κ₂, ∞)` in Case ii. -/
theorem strictMonoOn_energy_unif_sub_mixedEqKappa_case_ii {d : ℕ} (hd : 3 ≤ d) {m : ℝ}
    (hm₁ : 1 - 2 / ((d : ℝ) - 1) < m) (hm₂ : m < 1 - 2 / (d : ℝ)) (x₀ : S(d)) :
    StrictMonoOn
      (fun t ↦ sphereFastDiffusionEnergy d m t (TauCeti.Probability.uniformSphereMeasure E(d)) -
        sphereFastDiffusionEnergy d m t (mixedEqKappa d m t x₀))
      (Ici (kappa2 d m)) := by
  have hd1 : 1 ≤ d := by omega
  have hcont : ContinuousOn (fun t ↦ sphereFastDiffusionEnergy d m t
      (TauCeti.Probability.uniformSphereMeasure E(d)) -
        sphereFastDiffusionEnergy d m t (mixedEqKappa d m t x₀)) (Ici (kappa2 d m)) := by
    refine (continuousOn_unif_sub_mixedEq hd1 hm₂ (continuousOn_alphaKappa_Ici_case_ii hd hm₁ hm₂)
      (fun t ht ↦ (mem_Ici.mp ht).eq_or_lt.elim
        (fun h ↦ by rw [← h, alphaKappa_kappa2_case_ii hd hm₁ hm₂]; exact ⟨le_rfl, one_pos⟩)
        (fun hgt ↦ let h := alphaKappa_mem_Ioo_case_ii hd hm₁ hm₂ hgt; ⟨h.1.le, h.2⟩))
      x₀).congr fun _ _ ↦ by dsimp only; rw [mixedEqKappa_def]
  refine strictMonoOn_of_deriv_pos (convex_Ici _) hcont fun κ hκ ↦ ?_
  rw [interior_Ici] at hκ
  rw [(hasDerivAt_energy_unif_sub_mixedEqKappa_case_ii hd hm₁ hm₂ hκ x₀).deriv]
  have hα := alphaKappa_mem_Ioo_case_ii hd hm₁ hm₂ hκ
  have hpos : 0 < alphaKappa d m κ + (1 - alphaKappa d m κ) * sBar d m := by
    nlinarith [sBar_pos hd1 hm₂, hα.1, hα.2]
  positivity

/-- Strict monotonicity of `κ ↦ E[ρ_uni] - E[μ_{α_κ}]` on `(κ₂, ∞)` in Case ii. -/
theorem strictMonoOn_energy_unif_sub_mixedEqKappa_Ioi_case_ii {d : ℕ} (hd : 3 ≤ d) {m : ℝ}
    (hm₁ : 1 - 2 / ((d : ℝ) - 1) < m) (hm₂ : m < 1 - 2 / (d : ℝ)) (x₀ : S(d)) :
    StrictMonoOn
      (fun t ↦ sphereFastDiffusionEnergy d m t (TauCeti.Probability.uniformSphereMeasure E(d)) -
        sphereFastDiffusionEnergy d m t (mixedEqKappa d m t x₀))
      (Ioi (kappa2 d m)) :=
  (strictMonoOn_energy_unif_sub_mixedEqKappa_case_ii hd hm₁ hm₂ x₀).mono Ioi_subset_Ici_self

/-- In Case ii, for all `κ ≥ κ₂`, `μ_{α_κ}` has strictly lower energy than `ρ_uni`. -/
theorem energy_mixedEqKappa_lt_unif_case_ii {d : ℕ} (hd : 3 ≤ d) {m κ : ℝ}
    (hm₁ : 1 - 2 / ((d : ℝ) - 1) < m) (hm₂ : m < 1 - 2 / (d : ℝ)) (hκ : kappa2 d m ≤ κ)
    (x₀ : S(d)) :
    sphereFastDiffusionEnergy d m κ (mixedEqKappa d m κ x₀) <
      sphereFastDiffusionEnergy d m κ (TauCeti.Probability.uniformSphereMeasure E(d)) := by
  have h0 : 0 < sphereFastDiffusionEnergy d m (kappa2 d m)
      (TauCeti.Probability.uniformSphereMeasure E(d)) -
      sphereFastDiffusionEnergy d m (kappa2 d m) (mixedEqKappa d m (kappa2 d m) x₀) := by
    rw [mixedEqKappa_def, alphaKappa_kappa2_case_ii hd hm₁ hm₂]
    exact sub_pos.mpr (energy_mixedEqMeasure_zero_lt_unif_at_kappa2_case_ii hd hm₁ hm₂ x₀)
  have hle := (strictMonoOn_energy_unif_sub_mixedEqKappa_case_ii hd hm₁ hm₂ x₀).monotoneOn
    (mem_Ici.mpr le_rfl) hκ hκ
  linarith

/-- Strict monotonicity of `κ ↦ E[ρ_uni] - E[μ_{α_κ}]` on `[κ₃, ∞)` in Case iii. -/
theorem strictMonoOn_energy_unif_sub_mixedEqKappa_case_iii {d : ℕ} (hd : 3 ≤ d) {m : ℝ}
    (hm₀ : 0 < m) (hm : m < 1 - 2 / ((d : ℝ) - 1)) (x₀ : S(d)) :
    StrictMonoOn
      (fun t ↦ sphereFastDiffusionEnergy d m t (TauCeti.Probability.uniformSphereMeasure E(d)) -
        sphereFastDiffusionEnergy d m t (mixedEqKappa d m t x₀))
      (Ici (kappa3 d m)) := by
  have hd1 : 1 ≤ d := by omega
  have hm₂ := m_lt_crit_case_iii hd hm
  have hcont : ContinuousOn (fun t ↦ sphereFastDiffusionEnergy d m t
      (TauCeti.Probability.uniformSphereMeasure E(d)) -
        sphereFastDiffusionEnergy d m t (mixedEqKappa d m t x₀)) (Ici (kappa3 d m)) :=
    (continuousOn_unif_sub_mixedEq hd1 hm₂ (continuousOn_alphaKappa_Ici_case_iii hd hm₀ hm)
      (fun t ht ↦ let h := alphaKappa_mem_Ico_case_iii hd hm₀ hm ht
        ⟨(alphaBar_pos hd hm).le.trans h.1, h.2⟩) x₀).congr fun _ _ ↦ by
      dsimp only; rw [mixedEqKappa_def]
  refine strictMonoOn_of_deriv_pos (convex_Ici _) hcont fun κ hκ ↦ ?_
  rw [interior_Ici] at hκ
  rw [(hasDerivAt_energy_unif_sub_mixedEqKappa_case_iii hd hm₀ hm hκ x₀).deriv]
  have hα := alphaKappa_mem_Ioo_case_iii hd hm₀ hm hκ
  have hpos : 0 < alphaKappa d m κ + (1 - alphaKappa d m κ) * sBar d m := by
    nlinarith [sBar_pos hd1 hm₂, alphaBar_pos hd hm, hα.1, hα.2]
  positivity

/-- Strict monotonicity of `κ ↦ E[ρ_uni] - E[μ_{α_κ}]` on `(κ₃, ∞)` in Case iii. -/
theorem strictMonoOn_energy_unif_sub_mixedEqKappa_Ioi_case_iii {d : ℕ} (hd : 3 ≤ d) {m : ℝ}
    (hm₀ : 0 < m) (hm : m < 1 - 2 / ((d : ℝ) - 1)) (x₀ : S(d)) :
    StrictMonoOn
      (fun t ↦ sphereFastDiffusionEnergy d m t (TauCeti.Probability.uniformSphereMeasure E(d)) -
        sphereFastDiffusionEnergy d m t (mixedEqKappa d m t x₀))
      (Ioi (kappa3 d m)) :=
  (strictMonoOn_energy_unif_sub_mixedEqKappa_case_iii hd hm₀ hm x₀).mono Ioi_subset_Ici_self

/-- Strict monotonicity of `κ ↦ E[ρ_uni] - E[μ_{α̃_κ}]` on `[κ₃, κ₂]` in Case iii. -/
theorem strictMonoOn_energy_unif_sub_mixedEqTildeKappa_case_iii {d : ℕ} (hd : 3 ≤ d) {m : ℝ}
    (hm₀ : 0 < m) (hm : m < 1 - 2 / ((d : ℝ) - 1)) (x₀ : S(d)) :
    StrictMonoOn
      (fun t ↦ sphereFastDiffusionEnergy d m t (TauCeti.Probability.uniformSphereMeasure E(d)) -
        sphereFastDiffusionEnergy d m t (mixedEqTildeKappa d m t x₀))
      (Icc (kappa3 d m) (kappa2 d m)) := by
  have hd1 : 1 ≤ d := by omega
  have hm₂ := m_lt_crit_case_iii hd hm
  have hab1 := alphaBar_lt_one hd1 hm₂
  have hcont : ContinuousOn (fun t ↦ sphereFastDiffusionEnergy d m t
      (TauCeti.Probability.uniformSphereMeasure E(d)) -
        sphereFastDiffusionEnergy d m t (mixedEqTildeKappa d m t x₀))
      (Icc (kappa3 d m) (kappa2 d m)) :=
    (continuousOn_unif_sub_mixedEq hd1 hm₂ (continuousOn_alphaTildeKappa_Icc_case_iii hd hm₀ hm)
      (fun t ht ↦ let h := alphaTildeKappa_mem_Icc_case_iii hd hm₀ hm ht.1 ht.2
        ⟨h.1, h.2.trans_lt hab1⟩) x₀).congr fun _ _ ↦ by dsimp only; rw [mixedEqTildeKappa_def]
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont fun κ hκ ↦ ?_
  rw [interior_Icc] at hκ
  rw [(hasDerivAt_energy_unif_sub_mixedEqTildeKappa_case_iii hd hm₀ hm hκ.1 hκ.2 x₀).deriv]
  have hα := alphaTildeKappa_mem_Ioo_case_iii hd hm₀ hm hκ.1 hκ.2
  have hpos : 0 < alphaTildeKappa d m κ + (1 - alphaTildeKappa d m κ) * sBar d m := by
    nlinarith [sBar_pos hd1 hm₂, hα.1, hα.2.trans hab1]
  positivity

/-- In Case iii, `ρ_uni` has strictly lower energy than `μ_{α̃_κ}` for all `κ ∈ [κ₃, κ₂]`. -/
theorem energy_unif_lt_mixedEqTildeKappa_case_iii {d : ℕ} (hd : 4 ≤ d) {m κ : ℝ} (hm₀ : 0 < m)
    (hm : m < 1 - 2 / ((d : ℝ) - 1)) (hκ₃ : kappa3 d m ≤ κ) (hκ₂ : κ ≤ kappa2 d m) (x₀ : S(d)) :
    sphereFastDiffusionEnergy d m κ (TauCeti.Probability.uniformSphereMeasure E(d)) <
      sphereFastDiffusionEnergy d m κ (mixedEqTildeKappa d m κ x₀) := by
  have hle := (strictMonoOn_energy_unif_sub_mixedEqTildeKappa_case_iii (by omega) hm₀ hm
    x₀).monotoneOn ⟨hκ₃, hκ₂⟩ ⟨(kappa3_lt_kappa2 (by omega) hm₀ hm).le, le_rfl⟩ hκ₂
  have hneg : sphereFastDiffusionEnergy d m (kappa2 d m)
      (TauCeti.Probability.uniformSphereMeasure E(d)) -
      sphereFastDiffusionEnergy d m (kappa2 d m) (mixedEqTildeKappa d m (kappa2 d m) x₀) < 0 := by
    rw [mixedEqTildeKappa_def, alphaTildeKappa_kappa2_case_iii (by omega) hm₀ hm]
    exact sub_neg.mpr (energy_unif_lt_mixedEqMeasure_zero_at_kappa2_case_iii hd hm₀ hm x₀)
  linarith

/-- In Case iii at `κ = κ₃`, `ρ_uni` has strictly lower energy than `μ_{α_{κ₃}}`. -/
theorem energy_unif_lt_mixedEqKappa_at_kappa3_case_iii {d : ℕ} (hd : 4 ≤ d) {m : ℝ} (hm₀ : 0 < m)
    (hm : m < 1 - 2 / ((d : ℝ) - 1)) (x₀ : S(d)) :
    sphereFastDiffusionEnergy d m (kappa3 d m) (TauCeti.Probability.uniformSphereMeasure E(d)) <
      sphereFastDiffusionEnergy d m (kappa3 d m) (mixedEqKappa d m (kappa3 d m) x₀) := by
  rw [mixedEqKappa_def, ← alphaTildeKappa_eq_alphaKappa_at_kappa3_case_iii (by omega) hm₀ hm,
    ← mixedEqTildeKappa_def]
  exact energy_unif_lt_mixedEqTildeKappa_case_iii hd hm₀ hm le_rfl
    (kappa3_lt_kappa2 (by omega) hm₀ hm).le x₀

/-! ### Step 3: Comparison of `E[μ_{α̃_κ}]` and `E[μ_{α_κ}]` in Case iii -/

/-- Exact derivative `(d / dκ)(E[μ_{α̃_κ}] - E[μ_{α_κ}])` on `(κ₃, κ₂)` in Case iii. -/
theorem hasDerivAt_energy_mixedEqTildeKappa_sub_mixedEqKappa_case_iii {d : ℕ} (hd : 3 ≤ d)
    {m κ : ℝ} (hm₀ : 0 < m) (hm : m < 1 - 2 / ((d : ℝ) - 1)) (hκ₃ : kappa3 d m < κ)
    (hκ₂ : κ < kappa2 d m) (x₀ : S(d)) :
    HasDerivAt (fun t ↦ sphereFastDiffusionEnergy d m t (mixedEqTildeKappa d m t x₀) -
        sphereFastDiffusionEnergy d m t (mixedEqKappa d m t x₀))
      ((1 / 2) * (alphaKappa d m κ + (1 - alphaKappa d m κ) * sBar d m) ^ 2 -
        (1 / 2) * (alphaTildeKappa d m κ + (1 - alphaTildeKappa d m κ) * sBar d m) ^ 2) κ :=
  ((hasDerivAt_energy_unif_sub_mixedEqKappa_case_iii hd hm₀ hm hκ₃ x₀).sub
    (hasDerivAt_energy_unif_sub_mixedEqTildeKappa_case_iii hd hm₀ hm hκ₃ hκ₂ x₀)
    ).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by dsimp only [Pi.sub_apply]; ring)

/-- In Case iii, `E[μ_{α_κ}] < E[μ_{α̃_κ}]` for all `κ ∈ (κ₃, κ₂]`. -/
theorem energy_mixedEqKappa_lt_mixedEqTildeKappa_case_iii {d : ℕ} (hd : 3 ≤ d) {m κ : ℝ}
    (hm₀ : 0 < m) (hm : m < 1 - 2 / ((d : ℝ) - 1)) (hκ₃ : kappa3 d m < κ)
    (hκ₂ : κ ≤ kappa2 d m) (x₀ : S(d)) :
    sphereFastDiffusionEnergy d m κ (mixedEqKappa d m κ x₀) <
      sphereFastDiffusionEnergy d m κ (mixedEqTildeKappa d m κ x₀) := by
  have hd1 : 1 ≤ d := by omega
  have hm₂ := m_lt_crit_case_iii hd hm
  have hab1 := alphaBar_lt_one hd1 hm₂
  let g : ℝ → ℝ := fun t ↦ sphereFastDiffusionEnergy d m t (mixedEqTildeKappa d m t x₀) -
    sphereFastDiffusionEnergy d m t (mixedEqKappa d m t x₀)
  have hcont1 : ContinuousOn (fun t ↦ sphereFastDiffusionEnergy d m t
      (TauCeti.Probability.uniformSphereMeasure E(d)) -
        sphereFastDiffusionEnergy d m t (mixedEqKappa d m t x₀))
      (Icc (kappa3 d m) (kappa2 d m)) :=
    ((continuousOn_unif_sub_mixedEq hd1 hm₂ (continuousOn_alphaKappa_Ici_case_iii hd hm₀ hm)
      (fun t ht ↦ let h := alphaKappa_mem_Ico_case_iii hd hm₀ hm ht
        ⟨(alphaBar_pos hd hm).le.trans h.1, h.2⟩) x₀).mono Icc_subset_Ici_self).congr
      fun _ _ ↦ by dsimp only; rw [mixedEqKappa_def]
  have hcont2 : ContinuousOn (fun t ↦ sphereFastDiffusionEnergy d m t
      (TauCeti.Probability.uniformSphereMeasure E(d)) -
        sphereFastDiffusionEnergy d m t (mixedEqTildeKappa d m t x₀))
      (Icc (kappa3 d m) (kappa2 d m)) :=
    (continuousOn_unif_sub_mixedEq hd1 hm₂ (continuousOn_alphaTildeKappa_Icc_case_iii hd hm₀ hm)
      (fun t ht ↦ let h := alphaTildeKappa_mem_Icc_case_iii hd hm₀ hm ht.1 ht.2
        ⟨h.1, h.2.trans_lt hab1⟩) x₀).congr fun _ _ ↦ by dsimp only; rw [mixedEqTildeKappa_def]
  have hmono : StrictMonoOn g (Icc (kappa3 d m) (kappa2 d m)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      ((hcont1.sub hcont2).congr fun _ _ ↦ by dsimp only [g, Pi.sub_apply]; ring) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [(hasDerivAt_energy_mixedEqTildeKappa_sub_mixedEqKappa_case_iii hd hm₀ hm
      ht.1 ht.2 x₀).deriv]
    obtain ⟨h1, h2, h3, h4⟩ :=
      alphaTildeKappa_lt_alphaBar_lt_alphaKappa_case_iii hd hm₀ hm ht.1 ht.2
    have hlo : 0 < alphaTildeKappa d m t + (1 - alphaTildeKappa d m t) * sBar d m := by
      nlinarith [sBar_pos hd1 hm₂, h2.trans hab1]
    have hlt : alphaTildeKappa d m t + (1 - alphaTildeKappa d m t) * sBar d m <
        alphaKappa d m t + (1 - alphaKappa d m t) * sBar d m := by
      nlinarith [sBar_lt_one hd1 hm₂]
    nlinarith
  have hg3 : g (kappa3 d m) = 0 := by
    dsimp only [g]
    rw [mixedEqTildeKappa_def, mixedEqKappa_def,
      alphaTildeKappa_eq_alphaKappa_at_kappa3_case_iii hd hm₀ hm, sub_self]
  have hpos := hmono ⟨le_rfl, (kappa3_lt_kappa2 hd hm₀ hm).le⟩ ⟨hκ₃.le, hκ₂⟩ hκ₃
  rw [hg3] at hpos
  exact sub_pos.mp hpos

/-- In Case iii at `κ = κ₂`, `E[μ_{α_{κ₂}}] < E[μ_0]`. -/
theorem energy_mixedEqKappa_lt_mixedEqMeasure_zero_at_kappa2_case_iii {d : ℕ} (hd : 3 ≤ d)
    {m : ℝ} (hm₀ : 0 < m) (hm : m < 1 - 2 / ((d : ℝ) - 1)) (x₀ : S(d)) :
    sphereFastDiffusionEnergy d m (kappa2 d m) (mixedEqKappa d m (kappa2 d m) x₀) <
      sphereFastDiffusionEnergy d m (kappa2 d m) (mixedEqMeasure d m 0 x₀) := by
  have h := energy_mixedEqKappa_lt_mixedEqTildeKappa_case_iii hd hm₀ hm
    (kappa3_lt_kappa2 hd hm₀ hm) le_rfl x₀
  rwa [mixedEqTildeKappa_def, alphaTildeKappa_kappa2_case_iii hd hm₀ hm] at h

/-! ### Step 4: Comparison of `E[ρ_κ]` and `E[μ_{α_κ}]`, and critical strength `κ_c` -/

/-- Exact derivative `(d / dκ)(E[ρ_κ] - E[μ_{α_κ}])` on `(κ₂, κ₁)` in Case iii. -/
theorem hasDerivAt_energy_eqDensityKappa_sub_mixedEqKappa_case_iii {d : ℕ} (hd : 4 ≤ d) {m κ : ℝ}
    (hm₀ : 0 < m) (hm : m < 1 - 2 / ((d : ℝ) - 1)) (hκ₂ : kappa2 d m < κ)
    (hκ₁ : κ < kappa1 d m) (x₀ : S(d)) :
    HasDerivAt
      (fun t ↦ sphereFastDiffusionEnergy d m t (acSphereMeasure d (eqDensityKappa d m t x₀)) -
        sphereFastDiffusionEnergy d m t (mixedEqKappa d m t x₀))
      ((1 / 2) * (alphaKappa d m κ + (1 - alphaKappa d m κ) * sBar d m) ^ 2 -
        (1 / 2) * sKappa d m κ ^ 2) κ :=
  ((hasDerivAt_energy_unif_sub_mixedEqKappa_case_iii (by omega) hm₀ hm
      ((kappa3_lt_kappa2 (by omega) hm₀ hm).trans hκ₂) x₀).sub
    (hasDerivAt_energy_unif_sub_eqDensityKappa_case_iii hd hm₀ hm hκ₂ hκ₁ x₀)
    ).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by dsimp only [Pi.sub_apply]; ring)

private lemma strictMonoOn_eqDensityKappa_sub_mixedEqKappa_case_iii {d : ℕ} (hd : 4 ≤ d) {m : ℝ}
    (hm₀ : 0 < m) (hm : m < 1 - 2 / ((d : ℝ) - 1)) (x₀ : S(d)) :
    StrictMonoOn (fun t ↦ sphereFastDiffusionEnergy d m t
        (acSphereMeasure d (eqDensityKappa d m t x₀)) -
        sphereFastDiffusionEnergy d m t (mixedEqKappa d m t x₀))
      (Ioo (kappa2 d m) (kappa1 d m)) := by
  have hd1 : 1 ≤ d := by omega
  have hm₂ := m_lt_crit_case_iii (by omega) hm
  refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun κ hκ ↦ (hasDerivAt_energy_eqDensityKappa_sub_mixedEqKappa_case_iii hd hm₀ hm hκ.1 hκ.2
      x₀).differentiableAt.continuousAt.continuousWithinAt) fun κ hκ ↦ ?_
  rw [interior_Ioo] at hκ
  rw [(hasDerivAt_energy_eqDensityKappa_sub_mixedEqKappa_case_iii hd hm₀ hm hκ.1 hκ.2 x₀).deriv]
  have hs0 : 0 < sKappa d m κ := by
    rw [sKappa_def]
    exact sFun_pos d (m_lt_one_of_lt_crit hd1 hm₂) (one_lt_etaKappa_case_iii hd hm₀ hm hκ.1 hκ.2)
  have hs_lt := sKappa_lt_sBar_case_iii hd hm₀ hm hκ.1 hκ.2
  have hα0 : 0 < alphaKappa d m κ := (alphaBar_pos (by omega) hm).trans
    (alphaKappa_mem_Ioo_case_iii (by omega) hm₀ hm
      ((kappa3_lt_kappa2 (by omega) hm₀ hm).trans hκ.1)).1
  have hs_le : sBar d m < alphaKappa d m κ + (1 - alphaKappa d m κ) * sBar d m := by
    nlinarith [sBar_lt_one hd1 hm₂]
  nlinarith

/-- In Case iii, `E[μ_{α_κ}] < E[ρ_κ]` for all `κ ∈ (κ₂, κ₁)`. -/
theorem energy_mixedEqKappa_lt_eqDensityKappa_case_iii {d : ℕ} (hd : 4 ≤ d) {m κ : ℝ}
    (hm₀ : 0 < m) (hm : m < 1 - 2 / ((d : ℝ) - 1)) (hκ₂ : kappa2 d m < κ)
    (hκ₁ : κ < kappa1 d m) (x₀ : S(d)) :
    sphereFastDiffusionEnergy d m κ (mixedEqKappa d m κ x₀) <
      sphereFastDiffusionEnergy d m κ (acSphereMeasure d (eqDensityKappa d m κ x₀)) := by
  have hm₂ := m_lt_crit_case_iii (by omega) hm
  have hlim1 := (hasDerivAt_energy_unif_sub_mixedEqKappa_case_iii (by omega) hm₀ hm
    (kappa3_lt_kappa2 (by omega) hm₀ hm) x₀).differentiableAt.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi (kappa2 d m)))
  have hlim2 := tendsto_unif_sub_eqDensityKappa_kappa2_of (by omega) hm₀ hm₂
    (tendsto_etaKappa_nhdsGT_kappa2_case_iii hd hm₀ hm)
    (eventually_of_mem (Ioo_mem_nhdsGT (kappa2_lt_kappa1 hd hm₀ hm)) fun t ht ↦
      ⟨(kappa2_pos (by omega) hm₀ hm₂).trans ht.1, one_lt_etaKappa_case_iii hd hm₀ hm ht.1 ht.2,
        HFun_etaKappa_case_iii hd hm₀ hm ht.1 ht.2⟩) x₀
  have hlim : Tendsto (fun t ↦ sphereFastDiffusionEnergy d m t
        (acSphereMeasure d (eqDensityKappa d m t x₀)) -
          sphereFastDiffusionEnergy d m t (mixedEqKappa d m t x₀)) (𝓝[>] (kappa2 d m))
      (𝓝 (sphereFastDiffusionEnergy d m (kappa2 d m) (mixedEqMeasure d m 0 x₀) -
        sphereFastDiffusionEnergy d m (kappa2 d m) (mixedEqKappa d m (kappa2 d m) x₀))) := by
    have hsub := (hlim1.sub hlim2).congr (f₂ := fun t ↦ sphereFastDiffusionEnergy d m t
        (acSphereMeasure d (eqDensityKappa d m t x₀)) -
          sphereFastDiffusionEnergy d m t (mixedEqKappa d m t x₀)) fun _ ↦ by ring
    rwa [show (sphereFastDiffusionEnergy d m (kappa2 d m)
        (TauCeti.Probability.uniformSphereMeasure E(d)) -
        sphereFastDiffusionEnergy d m (kappa2 d m) (mixedEqKappa d m (kappa2 d m) x₀)) -
      (sphereFastDiffusionEnergy d m (kappa2 d m)
        (TauCeti.Probability.uniformSphereMeasure E(d)) -
        sphereFastDiffusionEnergy d m (kappa2 d m) (mixedEqMeasure d m 0 x₀)) =
      sphereFastDiffusionEnergy d m (kappa2 d m) (mixedEqMeasure d m 0 x₀) -
        sphereFastDiffusionEnergy d m (kappa2 d m) (mixedEqKappa d m (kappa2 d m) x₀) by ring]
      at hsub
  have hpos0 : 0 < sphereFastDiffusionEnergy d m (kappa2 d m) (mixedEqMeasure d m 0 x₀) -
      sphereFastDiffusionEnergy d m (kappa2 d m) (mixedEqKappa d m (kappa2 d m) x₀) :=
    sub_pos.mpr (energy_mixedEqKappa_lt_mixedEqMeasure_zero_at_kappa2_case_iii (by omega) hm₀ hm x₀)
  have hlt := lt_of_strictMonoOn_tendsto_nhdsGT
    (strictMonoOn_eqDensityKappa_sub_mixedEqKappa_case_iii hd hm₀ hm x₀) hlim ⟨hκ₂, hκ₁⟩
  exact sub_pos.mp (hpos0.trans hlt)

/-- In Case iii at `κ = κ₁`, `E[μ_{α_{κ₁}}] < E[ρ_uni]`. -/
theorem energy_mixedEqKappa_lt_unif_at_kappa1_case_iii {d : ℕ} (hd : 4 ≤ d) {m : ℝ} (hm₀ : 0 < m)
    (hm : m < 1 - 2 / ((d : ℝ) - 1)) (x₀ : S(d)) :
    sphereFastDiffusionEnergy d m (kappa1 d m) (mixedEqKappa d m (kappa1 d m) x₀) <
      sphereFastDiffusionEnergy d m (kappa1 d m)
        (TauCeti.Probability.uniformSphereMeasure E(d)) := by
  have hm₂ := m_lt_crit_case_iii (by omega) hm
  have h21 := kappa2_lt_kappa1 hd hm₀ hm
  have hlim1 := (hasDerivAt_energy_unif_sub_mixedEqKappa_case_iii (by omega) hm₀ hm
    ((kappa3_lt_kappa2 (by omega) hm₀ hm).trans h21)
      x₀).differentiableAt.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Iio (kappa1 d m)))
  have hlim2 := tendsto_unif_sub_eqDensityKappa_zero_of (by omega) hm₀
    (m_lt_one_of_lt_crit (by omega) hm₂) (tendsto_etaKappa_nhdsLT_kappa1_case_iii hd hm₀ hm)
    (eventually_of_mem (Ioo_mem_nhdsLT h21) fun t ht ↦
      ⟨(kappa2_pos (by omega) hm₀ hm₂).trans ht.1, one_lt_etaKappa_case_iii hd hm₀ hm ht.1 ht.2,
        HFun_etaKappa_case_iii hd hm₀ hm ht.1 ht.2⟩) x₀
  have hlim : Tendsto (fun t ↦ sphereFastDiffusionEnergy d m t
        (acSphereMeasure d (eqDensityKappa d m t x₀)) -
          sphereFastDiffusionEnergy d m t (mixedEqKappa d m t x₀)) (𝓝[<] (kappa1 d m))
      (𝓝 (sphereFastDiffusionEnergy d m (kappa1 d m)
          (TauCeti.Probability.uniformSphereMeasure E(d)) -
        sphereFastDiffusionEnergy d m (kappa1 d m) (mixedEqKappa d m (kappa1 d m) x₀))) := by
    have hsub := (hlim1.sub hlim2).congr (f₂ := fun t ↦ sphereFastDiffusionEnergy d m t
        (acSphereMeasure d (eqDensityKappa d m t x₀)) -
          sphereFastDiffusionEnergy d m t (mixedEqKappa d m t x₀)) fun _ ↦ by ring
    rwa [sub_zero] at hsub
  let κ' := (kappa2 d m + kappa1 d m) / 2
  have hmem : κ' ∈ Ioo (kappa2 d m) (kappa1 d m) := ⟨by dsimp only [κ']; linarith,
    by dsimp only [κ']; linarith⟩
  have hpos : 0 < sphereFastDiffusionEnergy d m κ' (acSphereMeasure d (eqDensityKappa d m κ' x₀)) -
      sphereFastDiffusionEnergy d m κ' (mixedEqKappa d m κ' x₀) :=
    sub_pos.mpr (energy_mixedEqKappa_lt_eqDensityKappa_case_iii hd hm₀ hm hmem.1 hmem.2 x₀)
  have hlt := lt_of_strictMonoOn_tendsto_nhdsLT
    (strictMonoOn_eqDensityKappa_sub_mixedEqKappa_case_iii hd hm₀ hm x₀) hlim hmem
  exact sub_pos.mp (hpos.trans hlt)

/-- Fourth critical interaction strength `κ_c ∈ (κ₃, κ₁)` in Case iii where
`E[ρ_uni] = E[μ_{α_κ}]`. -/
def kappaC (d : ℕ) (m : ℝ) : ℝ :=
  Classical.epsilon fun κ ↦ kappa3 d m < κ ∧ κ < kappa1 d m ∧
    sphereFastDiffusionEnergy d m κ (TauCeti.Probability.uniformSphereMeasure E(d)) =
      mixedEqEnergyVal d m κ (alphaKappa d m κ)

theorem kappaC_def (d : ℕ) (m : ℝ) :
    kappaC d m = Classical.epsilon fun κ ↦ kappa3 d m < κ ∧ κ < kappa1 d m ∧
      sphereFastDiffusionEnergy d m κ (TauCeti.Probability.uniformSphereMeasure E(d)) =
        mixedEqEnergyVal d m κ (alphaKappa d m κ) := by rfl

/-- Existence and uniqueness of `κ_c ∈ (κ₃, κ₁)` solving `E[ρ_uni] = E[μ_{α_κ}]` in Case iii. -/
theorem existsUnique_kappaC_case_iii {d : ℕ} (hd : 4 ≤ d) {m : ℝ} (hm₀ : 0 < m)
    (hm : m < 1 - 2 / ((d : ℝ) - 1)) :
    ∃! κ, kappa3 d m < κ ∧ κ < kappa1 d m ∧
      sphereFastDiffusionEnergy d m κ (TauCeti.Probability.uniformSphereMeasure E(d)) =
        mixedEqEnergyVal d m κ (alphaKappa d m κ) := by
  have hd1 : 1 ≤ d := by omega
  have hm₂ := m_lt_crit_case_iii (by omega) hm
  have h31 : kappa3 d m < kappa1 d m :=
    (kappa3_lt_kappa2 (by omega) hm₀ hm).trans (kappa2_lt_kappa1 hd hm₀ hm)
  let x₀ : S(d) := ⟨EuclideanSpace.single (0 : Fin (d + 1)) 1, by simp⟩
  let φ : ℝ → ℝ := fun κ ↦
    sphereFastDiffusionEnergy d m κ (TauCeti.Probability.uniformSphereMeasure E(d)) -
      mixedEqEnergyVal d m κ (alphaKappa d m κ)
  have hφ_eq : ∀ κ ∈ Ici (kappa3 d m), φ κ =
      sphereFastDiffusionEnergy d m κ (TauCeti.Probability.uniformSphereMeasure E(d)) -
        sphereFastDiffusionEnergy d m κ (mixedEqKappa d m κ x₀) := fun κ hκ ↦ by
    have hα := alphaKappa_mem_Ico_case_iii (by omega) hm₀ hm hκ
    dsimp only [φ]
    rw [mixedEqKappa_def, sphereFastDiffusionEnergy_mixedEqMeasure_eq_val hd1 κ hm₂
      ((alphaBar_pos (by omega) hm).le.trans hα.1) hα.2.le x₀]
  have hmono : StrictMonoOn φ (Ici (kappa3 d m)) :=
    (strictMonoOn_energy_unif_sub_mixedEqKappa_case_iii (by omega) hm₀ hm x₀).congr
      fun κ hκ ↦ (hφ_eq κ hκ).symm
  have hcont : ContinuousOn φ (Icc (kappa3 d m) (kappa1 d m)) :=
    (((continuousOn_unif_sub_mixedEq hd1 hm₂
      (continuousOn_alphaKappa_Ici_case_iii (by omega) hm₀ hm)
      (fun t ht ↦ let h := alphaKappa_mem_Ico_case_iii (by omega) hm₀ hm ht
        ⟨(alphaBar_pos (by omega) hm).le.trans h.1, h.2⟩) x₀).congr
      fun _ _ ↦ by rw [mixedEqKappa_def]).mono Icc_subset_Ici_self).congr
      fun κ hκ ↦ hφ_eq κ hκ.1
  have hφ3 : φ (kappa3 d m) < 0 := by
    rw [hφ_eq _ le_rfl]
    exact sub_neg.mpr (energy_unif_lt_mixedEqKappa_at_kappa3_case_iii hd hm₀ hm x₀)
  have hφ1 : 0 < φ (kappa1 d m) := by
    rw [hφ_eq _ h31.le]
    exact sub_pos.mpr (energy_mixedEqKappa_lt_unif_at_kappa1_case_iii hd hm₀ hm x₀)
  obtain ⟨κ, hκ_mem, hκ_eq⟩ := intermediate_value_Ioo h31.le hcont ⟨hφ3, hφ1⟩
  refine ⟨κ, ⟨hκ_mem.1, hκ_mem.2, sub_eq_zero.mp hκ_eq⟩, fun κ' ⟨hκ'3, _, hκ'eq⟩ ↦
    hmono.injOn hκ'3.le hκ_mem.1.le ((sub_eq_zero.mpr hκ'eq).trans hκ_eq.symm)⟩

private lemma kappaC_spec {d : ℕ} (hd : 4 ≤ d) {m : ℝ} (hm₀ : 0 < m)
    (hm : m < 1 - 2 / ((d : ℝ) - 1)) :
    kappa3 d m < kappaC d m ∧ kappaC d m < kappa1 d m ∧
      sphereFastDiffusionEnergy d m (kappaC d m) (TauCeti.Probability.uniformSphereMeasure E(d)) =
        mixedEqEnergyVal d m (kappaC d m) (alphaKappa d m (kappaC d m)) := by
  rw [kappaC_def]; exact Classical.epsilon_spec (existsUnique_kappaC_case_iii hd hm₀ hm).exists

/-- In Case iii, `κ₃ < κ_c`. -/
theorem kappa3_lt_kappaC {d : ℕ} (hd : 4 ≤ d) {m : ℝ} (hm₀ : 0 < m)
    (hm : m < 1 - 2 / ((d : ℝ) - 1)) : kappa3 d m < kappaC d m :=
  (kappaC_spec hd hm₀ hm).1

/-- In Case iii, `κ_c < κ₁`. -/
theorem kappaC_lt_kappa1 {d : ℕ} (hd : 4 ≤ d) {m : ℝ} (hm₀ : 0 < m)
    (hm : m < 1 - 2 / ((d : ℝ) - 1)) : kappaC d m < kappa1 d m :=
  (kappaC_spec hd hm₀ hm).2.1

/-- In Case iii at `κ = κ_c`, `E[ρ_uni] = E[μ_{α_{κ_c}}]` for every axis `x₀ ∈ S^d`. -/
theorem energy_unif_eq_mixedEqKappa_at_kappaC {d : ℕ} (hd : 4 ≤ d) {m : ℝ} (hm₀ : 0 < m)
    (hm : m < 1 - 2 / ((d : ℝ) - 1)) (x₀ : S(d)) :
    sphereFastDiffusionEnergy d m (kappaC d m) (TauCeti.Probability.uniformSphereMeasure E(d)) =
      sphereFastDiffusionEnergy d m (kappaC d m) (mixedEqKappa d m (kappaC d m) x₀) := by
  have hspec := kappaC_spec hd hm₀ hm
  have hα := alphaKappa_mem_Ico_case_iii (by omega) hm₀ hm hspec.1.le
  rw [mixedEqKappa_def, sphereFastDiffusionEnergy_mixedEqMeasure_eq_val (by omega) _
    (m_lt_crit_case_iii (by omega) hm) ((alphaBar_pos (by omega) hm).le.trans hα.1) hα.2.le x₀]
  exact hspec.2.2

/-- In Case iii, for `κ₃ ≤ κ < κ_c`, `ρ_uni` has strictly lower energy than `μ_{α_κ}`. -/
theorem energy_unif_lt_mixedEqKappa_of_lt_kappaC {d : ℕ} (hd : 4 ≤ d) {m κ : ℝ} (hm₀ : 0 < m)
    (hm : m < 1 - 2 / ((d : ℝ) - 1)) (hκ₃ : kappa3 d m ≤ κ) (hκc : κ < kappaC d m) (x₀ : S(d)) :
    sphereFastDiffusionEnergy d m κ (TauCeti.Probability.uniformSphereMeasure E(d)) <
      sphereFastDiffusionEnergy d m κ (mixedEqKappa d m κ x₀) := by
  have hlt := strictMonoOn_energy_unif_sub_mixedEqKappa_case_iii (by omega) hm₀ hm x₀
    hκ₃ (kappa3_lt_kappaC hd hm₀ hm).le hκc
  dsimp only at hlt
  rw [energy_unif_eq_mixedEqKappa_at_kappaC hd hm₀ hm x₀, sub_self] at hlt
  linarith

/-- In Case iii, for `κ_c < κ`, `μ_{α_κ}` has strictly lower energy than `ρ_uni`. -/
theorem energy_mixedEqKappa_lt_unif_of_kappaC_lt {d : ℕ} (hd : 4 ≤ d) {m κ : ℝ} (hm₀ : 0 < m)
    (hm : m < 1 - 2 / ((d : ℝ) - 1)) (hκc : kappaC d m < κ) (x₀ : S(d)) :
    sphereFastDiffusionEnergy d m κ (mixedEqKappa d m κ x₀) <
      sphereFastDiffusionEnergy d m κ (TauCeti.Probability.uniformSphereMeasure E(d)) := by
  have hlt := strictMonoOn_energy_unif_sub_mixedEqKappa_case_iii (by omega) hm₀ hm x₀
    (kappa3_lt_kappaC hd hm₀ hm).le ((kappa3_lt_kappaC hd hm₀ hm).trans hκc).le hκc
  dsimp only at hlt
  rw [energy_unif_eq_mixedEqKappa_at_kappaC hd hm₀ hm x₀, sub_self] at hlt
  linarith

end Papers.arxiv_2512_18358

end
