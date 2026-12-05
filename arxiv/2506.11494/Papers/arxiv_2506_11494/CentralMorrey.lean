module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salman Ashraf and Humberto Rafeiro,
   "Integral Operators on Generalized Weighted Central Morrey Spaces over Local Fields",
   arXiv:2506.11494 (v1), https://arxiv.org/abs/2506.11494. Original paper copyright (c) 2025 the
   authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_11494.LocalFieldHaar

import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Generalized Power-Weighted Central Morrey Spaces over Local Fields

Over a nonarchimedean local field $K$ with residue cardinality $q = \lvert \kappa_K \rvert$,
normalized additive Haar measure $\mu_K$, fractional valuation balls $B^k$, and power weight
$\omega_\alpha(x) = \lvert x \rvert_K^\alpha$ ($\alpha > 0$), a function $\phi : \mathbb{Z} \to
(0, \infty)$ defines the generalized power-weighted central Morrey seminorm
$$\lVert f \rVert_{M_{r,\phi}(\omega_\alpha)}
  = \sup_{k \in \mathbb{Z}} \phi(k)\left(\frac{1}{\mu_K(B^k)} \int_{B^k} \lvert f(y) \rvert^r
    \omega_\alpha(y)\,d\mu_K(y)\right)^{1/r}$$
for $1 \le r < \infty$.

This module establishes the extended and real-valued generalized power-weighted central Morrey
seminorms, the space membership predicate $M_{r,\phi}(\omega_\alpha)$, the Minkowski triangle
inequality, homogeneity, a.e. congruence and monotonicity, the real Bochner-integral
representation on valuation balls, and the identification with the weighted Lebesgue space
$L^r(K, \omega_\alpha\,d\mu_K)$ when $\phi(k) = \mu_K(B^k)^{1/r}$.

## Main declarations

* `Papers.arxiv_2506_11494.eBallWeightedAvg`,
  `Papers.arxiv_2506_11494.eCentralMorreyNorm`,
  `Papers.arxiv_2506_11494.centralMorreyNorm`,
  `Papers.arxiv_2506_11494.MemCentralMorrey`: extended and real-valued generalized
  power-weighted central Morrey norms and space membership predicate $M_{r,\phi}(\omega_\alpha)$.
* `Papers.arxiv_2506_11494.eCentralMorreyNorm_add_le`,
  `Papers.arxiv_2506_11494.centralMorreyNorm_add_le`,
  `Papers.arxiv_2506_11494.eCentralMorreyNorm_smul`,
  `Papers.arxiv_2506_11494.centralMorreyNorm_smul`,
  `Papers.arxiv_2506_11494.MemCentralMorrey.add`,
  `Papers.arxiv_2506_11494.MemCentralMorrey.smul`: Minkowski triangle inequality, homogeneity,
  and vector-space closure properties of $M_{r,\phi}(\omega_\alpha)$.
* `Papers.arxiv_2506_11494.integrableOn_rpow_norm_mul_powerWeight`,
  `Papers.arxiv_2506_11494.MemCentralMorrey.integrableOn_valuationSphere`,
  `Papers.arxiv_2506_11494.eBallWeightedAvg_eq_ofReal`,
  `Papers.arxiv_2506_11494.centralMorreyNorm_eq_iSup`,
  `Papers.arxiv_2506_11494.eCentralMorreyNorm_le_of_forall`,
  `Papers.arxiv_2506_11494.centralMorreyNorm_le_of_forall`,
  `Papers.arxiv_2506_11494.centralMorreyWeight`,
  `Papers.arxiv_2506_11494.eCentralMorreyNorm_centralMorreyWeight_self_eq`,
  `Papers.arxiv_2506_11494.memCentralMorrey_centralMorreyWeight_self_iff`: real Bochner-integral
  bridge, valuation-sphere Haar integrability, special power weights $M^r_t(\omega_\alpha)$, and
  recovery of weighted $L^r(\omega_\alpha)$ (both seminorm and membership) for
  $\phi(k) = \mu_K(B^k)^{1/r}$.

## Source correspondence

* `Central_Morrey_spaces_with_power_weights.tex`
  (`arXiv:2506.11494v1`):
  - Section 3 (`\label{sec:3}`, `\label{Gen_Morrey}`): definition of the generalized
    power-weighted central Morrey space $M_{r,\phi}(\omega_\alpha)$ and special cases
    $M^r_t(\omega_\alpha)$ and $L^r(\omega_\alpha)$.
-/

public section

open Filter Function MeasureTheory Set Topology ValuativeRel
open scoped ENNReal NNRat NNReal Pointwise

namespace Papers.arxiv_2506_11494

open scoped Papers.arxiv_2506_11494

/-! ### 1. Generalized Power-Weighted Central Morrey Spaces $M_{r,\phi}(\omega_\alpha)$ -/

section CentralMorreySpace

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]

/-- Extended-nonnegative-real weighted $L^r$-ball average
$$\left(\frac{1}{\mu_K(B^k)} \int_{B^k}^- \lVert f(y) \rVert_e^r\,
  \mathrm{ofReal}(\omega_\alpha(y))\,d\mu_K(y)\right)^{1/r}.$$ -/
@[expose] noncomputable def eBallWeightedAvg (r α : ℝ) (f : K → ℝ) (k : ℤ) : ℝ≥0∞ :=
  ((TauCeti.localAddHaar K (TauCeti.valuationBall K k))⁻¹ *
    ∫⁻ y in TauCeti.valuationBall K k,
      ‖f y‖ₑ ^ r * ENNReal.ofReal (powerWeight K α y) ∂(TauCeti.localAddHaar K)) ^ (1 / r)

/-- Defining formula for `eBallWeightedAvg`. -/
theorem eBallWeightedAvg_def (r α : ℝ) (f : K → ℝ) (k : ℤ) :
    eBallWeightedAvg K r α f k =
      ((TauCeti.localAddHaar K (TauCeti.valuationBall K k))⁻¹ *
        ∫⁻ y in TauCeti.valuationBall K k,
          ‖f y‖ₑ ^ r * ENNReal.ofReal (powerWeight K α y) ∂(TauCeti.localAddHaar K)) ^ (1 / r) :=
  rfl

/-- Extended-nonnegative-real generalized power-weighted central Morrey seminorm
$$\lVert f \rVert_{M_{r,\phi}(\omega_\alpha)}
  = \sup_{k \in \mathbb{Z}} \mathrm{ofReal}(\phi(k)) \cdot A_{r,\alpha}(f; k).$$ -/
@[expose] noncomputable def eCentralMorreyNorm (r : ℝ) (φ : ℤ → ℝ) (α : ℝ) (f : K → ℝ) : ℝ≥0∞ :=
  ⨆ k : ℤ, ENNReal.ofReal (φ k) * eBallWeightedAvg K r α f k

/-- Defining formula for `eCentralMorreyNorm`. -/
theorem eCentralMorreyNorm_def (r : ℝ) (φ : ℤ → ℝ) (α : ℝ) (f : K → ℝ) :
    eCentralMorreyNorm K r φ α f =
      ⨆ k : ℤ, ENNReal.ofReal (φ k) * eBallWeightedAvg K r α f k := rfl

/-- Real-valued generalized power-weighted central Morrey seminorm
$\lVert f \rVert_{M_{r,\phi}(\omega_\alpha)}$. -/
@[expose] noncomputable def centralMorreyNorm (r : ℝ) (φ : ℤ → ℝ) (α : ℝ) (f : K → ℝ) : ℝ :=
  (eCentralMorreyNorm K r φ α f).toReal

/-- Defining formula for `centralMorreyNorm`. -/
theorem centralMorreyNorm_def (r : ℝ) (φ : ℤ → ℝ) (α : ℝ) (f : K → ℝ) :
    centralMorreyNorm K r φ α f = (eCentralMorreyNorm K r φ α f).toReal := rfl

/-- Membership predicate for the generalized power-weighted central Morrey space
$M_{r,\phi}(\omega_\alpha)$: $f$ is almost-everywhere strongly measurable with respect to
$\mu_K$ and has finite $M_{r,\phi}(\omega_\alpha)$-seminorm. -/
@[expose] def MemCentralMorrey (r : ℝ) (φ : ℤ → ℝ) (α : ℝ) (f : K → ℝ) : Prop :=
  AEStronglyMeasurable f (TauCeti.localAddHaar K) ∧ eCentralMorreyNorm K r φ α f < ∞

/-- Defining formula for `MemCentralMorrey`. -/
theorem memCentralMorrey_def (r : ℝ) (φ : ℤ → ℝ) (α : ℝ) (f : K → ℝ) :
    MemCentralMorrey K r φ α f =
      (AEStronglyMeasurable f (TauCeti.localAddHaar K) ∧ eCentralMorreyNorm K r φ α f < ∞) :=
  rfl

@[simp, grind =] theorem memCentralMorrey_iff {r : ℝ} {φ : ℤ → ℝ} {α : ℝ} {f : K → ℝ} :
    MemCentralMorrey K r φ α f ↔
      AEStronglyMeasurable f (TauCeti.localAddHaar K) ∧ eCentralMorreyNorm K r φ α f < ∞ :=
  Iff.rfl

end CentralMorreySpace

section BasicAPI

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]

private lemma localAddHaar_valuationBall_ne_zero (k : ℤ) :
    TauCeti.localAddHaar K (TauCeti.valuationBall K k) ≠ 0 := by
  rw [TauCeti.localAddHaar_valuationBall]
  exact (ENNReal.zpow_pos (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    (ENNReal.natCast_ne_top _) _).ne'

private lemma localAddHaar_valuationBall_ne_top (k : ℤ) :
    TauCeti.localAddHaar K (TauCeti.valuationBall K k) ≠ ∞ := by
  rw [TauCeti.localAddHaar_valuationBall]
  exact ENNReal.zpow_ne_top (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    (ENNReal.natCast_ne_top _) _

private lemma inv_localAddHaar_valuationBall_eq_ofReal (k : ℤ) :
    (TauCeti.localAddHaar K (TauCeti.valuationBall K k))⁻¹ =
      ENNReal.ofReal (((TauCeti.localAddHaar K).real (TauCeti.valuationBall K k))⁻¹) := by
  rw [ENNReal.ofReal_inv_of_pos (localAddHaar_real_valuationBall_pos k), Measure.real,
    ENNReal.ofReal_toReal (localAddHaar_valuationBall_ne_top k)]

private lemma setLIntegral_valuationBall_withDensity (α : ℝ) (k : ℤ) {g : K → ℝ≥0∞}
    (hg : AEMeasurable g ((TauCeti.localAddHaar K).restrict (TauCeti.valuationBall K k))) :
    ∫⁻ y in TauCeti.valuationBall K k,
      g y * ENNReal.ofReal (powerWeight K α y) ∂(TauCeti.localAddHaar K) =
    ∫⁻ y in TauCeti.valuationBall K k, g y ∂(powerWeightMeasure K α) := by
  rw [powerWeightMeasure_def, restrict_withDensity (measurableSet_valuationBall k),
    lintegral_withDensity_eq_lintegral_mul₀
      (measurable_powerWeight α).ennreal_ofReal.aemeasurable hg]
  refine setLIntegral_congr_fun (measurableSet_valuationBall k) fun y _ ↦ ?_
  simp only [Pi.mul_apply, mul_comm]

/-- `centralMorreyNorm` is always nonnegative. -/
theorem centralMorreyNorm_nonneg (r : ℝ) (φ : ℤ → ℝ) (α : ℝ) (f : K → ℝ) :
    0 ≤ centralMorreyNorm K r φ α f :=
  ENNReal.toReal_nonneg

/-- `ENNReal.ofReal` of `centralMorreyNorm` equals `eCentralMorreyNorm` whenever the latter is
finite. -/
theorem ofReal_centralMorreyNorm {r : ℝ} {φ : ℤ → ℝ} {α : ℝ} {f : K → ℝ}
    (hf : eCentralMorreyNorm K r φ α f < ∞) :
    ENNReal.ofReal (centralMorreyNorm K r φ α f) = eCentralMorreyNorm K r φ α f :=
  ENNReal.ofReal_toReal hf.ne

/-- For $r > 0$, `eBallWeightedAvg K r α 0 k = 0`. -/
@[simp, grind =] theorem eBallWeightedAvg_zero {r : ℝ} (hr : 0 < r) (α : ℝ) (k : ℤ) :
    eBallWeightedAvg K r α (0 : K → ℝ) k = 0 := by
  simp [eBallWeightedAvg_def, hr]

/-- For $r > 0$, `eCentralMorreyNorm K r φ α 0 = 0`. -/
@[simp, grind =] theorem eCentralMorreyNorm_zero {r : ℝ} (hr : 0 < r) (φ : ℤ → ℝ) (α : ℝ) :
    eCentralMorreyNorm K r φ α (0 : K → ℝ) = 0 := by
  simp [eCentralMorreyNorm_def, hr]

/-- For $r > 0$, `centralMorreyNorm K r φ α 0 = 0`. -/
@[simp, grind =] theorem centralMorreyNorm_zero {r : ℝ} (hr : 0 < r) (φ : ℤ → ℝ) (α : ℝ) :
    centralMorreyNorm K r φ α (0 : K → ℝ) = 0 := by
  simp [centralMorreyNorm_def, hr]

/-- The zero function belongs to `MemCentralMorrey K r φ α` whenever $r > 0$. -/
theorem memCentralMorrey_zero {r : ℝ} (hr : 0 < r) (φ : ℤ → ℝ) (α : ℝ) :
    MemCentralMorrey K r φ α (0 : K → ℝ) :=
  ⟨aestronglyMeasurable_zero, by simp [hr]⟩

/-- Almost-everywhere congruence for `eBallWeightedAvg` under `localAddHaar K`. -/
theorem eBallWeightedAvg_congr_ae (r α : ℝ) {f₁ f₂ : K → ℝ}
    (h : f₁ =ᵐ[TauCeti.localAddHaar K] f₂) (k : ℤ) :
    eBallWeightedAvg K r α f₁ k = eBallWeightedAvg K r α f₂ k := by
  rw [eBallWeightedAvg_def, eBallWeightedAvg_def]
  congr 2
  refine lintegral_congr_ae ((ae_restrict_of_ae h).mono fun y hy ↦ ?_)
  dsimp only
  rw [hy]

/-- Almost-everywhere congruence for `eCentralMorreyNorm` under `localAddHaar K`. -/
theorem eCentralMorreyNorm_congr_ae (r : ℝ) (φ : ℤ → ℝ) (α : ℝ) {f₁ f₂ : K → ℝ}
    (h : f₁ =ᵐ[TauCeti.localAddHaar K] f₂) :
    eCentralMorreyNorm K r φ α f₁ = eCentralMorreyNorm K r φ α f₂ := by
  rw [eCentralMorreyNorm_def, eCentralMorreyNorm_def]
  exact iSup_congr fun k ↦ by rw [eBallWeightedAvg_congr_ae r α h k]

/-- Almost-everywhere congruence for `centralMorreyNorm` under `localAddHaar K`. -/
theorem centralMorreyNorm_congr_ae (r : ℝ) (φ : ℤ → ℝ) (α : ℝ) {f₁ f₂ : K → ℝ}
    (h : f₁ =ᵐ[TauCeti.localAddHaar K] f₂) :
    centralMorreyNorm K r φ α f₁ = centralMorreyNorm K r φ α f₂ := by
  rw [centralMorreyNorm_def, centralMorreyNorm_def, eCentralMorreyNorm_congr_ae r φ α h]

/-- Pointwise a.e. domination $\lvert f \rvert \le \lvert g \rvert$ implies monotonicity of
`eBallWeightedAvg` for $r > 0$. -/
theorem eBallWeightedAvg_mono {r : ℝ} (hr : 0 < r) (α : ℝ) {f g : K → ℝ}
    (h : ∀ᵐ y ∂(TauCeti.localAddHaar K), |f y| ≤ |g y|) (k : ℤ) :
    eBallWeightedAvg K r α f k ≤ eBallWeightedAvg K r α g k := by
  rw [eBallWeightedAvg_def, eBallWeightedAvg_def]
  refine ENNReal.rpow_le_rpow (mul_le_mul_of_nonneg_left (lintegral_mono_ae ?_) (by positivity))
    (one_div_nonneg.mpr hr.le)
  refine (ae_restrict_of_ae h).mono fun y hy ↦ ?_
  gcongr
  simpa only [Real.eNorm_eq_ofReal_abs] using ENNReal.ofReal_le_ofReal hy

/-- Pointwise a.e. domination $\lvert f \rvert \le \lvert g \rvert$ implies monotonicity of
`eCentralMorreyNorm` for $r > 0$. -/
theorem eCentralMorreyNorm_mono {r : ℝ} (hr : 0 < r) (φ : ℤ → ℝ) (α : ℝ) {f g : K → ℝ}
    (h : ∀ᵐ y ∂(TauCeti.localAddHaar K), |f y| ≤ |g y|) :
    eCentralMorreyNorm K r φ α f ≤ eCentralMorreyNorm K r φ α g :=
  iSup_mono fun k ↦ mul_le_mul_of_nonneg_left (eBallWeightedAvg_mono hr α h k) (by positivity)

/-- Pointwise a.e. domination implies `MemCentralMorrey` for measurable functions ($r > 0$). -/
theorem MemCentralMorrey.mono {r : ℝ} (hr : 0 < r) {φ : ℤ → ℝ} {α : ℝ} {f g : K → ℝ}
    (hg : MemCentralMorrey K r φ α g)
    (hf_meas : AEStronglyMeasurable f (TauCeti.localAddHaar K))
    (h : ∀ᵐ y ∂(TauCeti.localAddHaar K), |f y| ≤ |g y|) :
    MemCentralMorrey K r φ α f :=
  ⟨hf_meas, (eCentralMorreyNorm_mono hr φ α h).trans_lt hg.2⟩

/-- Pointwise absolute value preserves `eCentralMorreyNorm`. -/
theorem eCentralMorreyNorm_abs (r : ℝ) (φ : ℤ → ℝ) (α : ℝ) (f : K → ℝ) :
    eCentralMorreyNorm K r φ α (fun y ↦ |f y|) = eCentralMorreyNorm K r φ α f := by
  simp [eCentralMorreyNorm_def, eBallWeightedAvg_def]

/-- Pointwise absolute value preserves `centralMorreyNorm`. -/
theorem centralMorreyNorm_abs (r : ℝ) (φ : ℤ → ℝ) (α : ℝ) (f : K → ℝ) :
    centralMorreyNorm K r φ α (fun y ↦ |f y|) = centralMorreyNorm K r φ α f := by
  simp [centralMorreyNorm_def, eCentralMorreyNorm_abs]

/-- Absolute homogeneity of `eBallWeightedAvg` for $r > 0$:
$A_{r,\alpha}(c \cdot f; k) = \lVert c \rVert_e \, A_{r,\alpha}(f; k)$. -/
theorem eBallWeightedAvg_smul {r : ℝ} (hr : 0 < r) (α : ℝ) (c : ℝ) (f : K → ℝ) (k : ℤ) :
    eBallWeightedAvg K r α (c • f) k = ‖c‖ₑ * eBallWeightedAvg K r α f k := by
  rw [eBallWeightedAvg_def, eBallWeightedAvg_def]
  have hcongr : (∫⁻ y in TauCeti.valuationBall K k,
        ‖(c • f) y‖ₑ ^ r * ENNReal.ofReal (powerWeight K α y) ∂(TauCeti.localAddHaar K)) =
      ‖c‖ₑ ^ r * ∫⁻ y in TauCeti.valuationBall K k,
        ‖f y‖ₑ ^ r * ENNReal.ofReal (powerWeight K α y) ∂(TauCeti.localAddHaar K) := by
    rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hr.le eNorm_ne_top)]
    refine setLIntegral_congr_fun (measurableSet_valuationBall k) fun y _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, eNorm_mul]
    rw [ENNReal.mul_rpow_of_nonneg _ _ hr.le, mul_assoc]
  rw [hcongr, mul_left_comm, ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hr.le),
    ← ENNReal.rpow_mul, mul_one_div_cancel hr.ne', ENNReal.rpow_one]

/-- Absolute homogeneity of `eCentralMorreyNorm` for $r > 0$. -/
theorem eCentralMorreyNorm_smul {r : ℝ} (hr : 0 < r) (φ : ℤ → ℝ) (α : ℝ) (c : ℝ) (f : K → ℝ) :
    eCentralMorreyNorm K r φ α (c • f) = ‖c‖ₑ * eCentralMorreyNorm K r φ α f := by
  rw [eCentralMorreyNorm_def, eCentralMorreyNorm_def, ENNReal.mul_iSup]
  refine iSup_congr fun k ↦ ?_
  rw [eBallWeightedAvg_smul hr α c f k, mul_left_comm]

/-- Absolute homogeneity of `centralMorreyNorm` for $r > 0$. -/
theorem centralMorreyNorm_smul {r : ℝ} (hr : 0 < r) (φ : ℤ → ℝ) (α : ℝ) (c : ℝ) (f : K → ℝ) :
    centralMorreyNorm K r φ α (c • f) = |c| * centralMorreyNorm K r φ α f := by
  rw [centralMorreyNorm_def, centralMorreyNorm_def, eCentralMorreyNorm_smul hr φ α c f,
    ENNReal.toReal_mul, toReal_eNorm, Real.norm_eq_abs]

/-- Scalar multiplication preserves `MemCentralMorrey` for $r > 0$. -/
theorem MemCentralMorrey.smul {r : ℝ} (hr : 0 < r) {φ : ℤ → ℝ} {α : ℝ} {f : K → ℝ}
    (hf : MemCentralMorrey K r φ α f) (c : ℝ) :
    MemCentralMorrey K r φ α (c • f) := by
  refine ⟨hf.1.const_smul c, ?_⟩
  rw [eCentralMorreyNorm_smul hr φ α c f]
  exact ENNReal.mul_lt_top eNorm_lt_top hf.2

/-- Minkowski triangle inequality for `eBallWeightedAvg` when $1 \le r$ and $f, g$ are a.e.
strongly measurable. -/
theorem eBallWeightedAvg_add_le {r : ℝ} (hr : 1 ≤ r) (α : ℝ) {f g : K → ℝ}
    (hf : AEStronglyMeasurable f (TauCeti.localAddHaar K))
    (hg : AEStronglyMeasurable g (TauCeti.localAddHaar K)) (k : ℤ) :
    eBallWeightedAvg K r α (f + g) k ≤
      eBallWeightedAvg K r α f k + eBallWeightedAvg K r α g k := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  set μ_w : Measure K := (powerWeightMeasure K α).restrict (TauCeti.valuationBall K k)
  have hac : μ_w ≪ TauCeti.localAddHaar K := by
    dsimp only [μ_w]
    rw [powerWeightMeasure_def]
    exact ((withDensity_absolutelyContinuous _ _).restrict _).trans
      Measure.restrict_le_self.absolutelyContinuous
  have hf_w : AEMeasurable (fun y ↦ ‖f y‖ₑ) μ_w := hf.eNorm.mono_ac hac
  have hg_w : AEMeasurable (fun y ↦ ‖g y‖ₑ) μ_w := hg.eNorm.mono_ac hac
  have hmink : (∫⁻ y, (‖f y‖ₑ + ‖g y‖ₑ) ^ r ∂μ_w) ^ (1 / r) ≤
      (∫⁻ y, ‖f y‖ₑ ^ r ∂μ_w) ^ (1 / r) + (∫⁻ y, ‖g y‖ₑ ^ r ∂μ_w) ^ (1 / r) :=
    ENNReal.lintegral_Lp_add_le hf_w hg_w hr
  have hpt : (∫⁻ y, ‖(f + g) y‖ₑ ^ r ∂μ_w) ^ (1 / r) ≤
      (∫⁻ y, (‖f y‖ₑ + ‖g y‖ₑ) ^ r ∂μ_w) ^ (1 / r) :=
    ENNReal.rpow_le_rpow
      (lintegral_mono fun y ↦ ENNReal.rpow_le_rpow (eNorm_add_le _ _) hr0.le)
      (one_div_nonneg.mpr hr0.le)
  rw [eBallWeightedAvg_def, eBallWeightedAvg_def, eBallWeightedAvg_def,
    setLIntegral_valuationBall_withDensity α k ((hf.add hg).eNorm.pow_const r).restrict,
    setLIntegral_valuationBall_withDensity α k (hf.eNorm.pow_const r).restrict,
    setLIntegral_valuationBall_withDensity α k (hg.eNorm.pow_const r).restrict,
    ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hr0.le),
    ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hr0.le),
    ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hr0.le), ← mul_add]
  exact mul_le_mul_of_nonneg_left (hpt.trans hmink) (by positivity)

/-- Minkowski triangle inequality for `eCentralMorreyNorm` when $1 \le r$. -/
theorem eCentralMorreyNorm_add_le {r : ℝ} (hr : 1 ≤ r) (φ : ℤ → ℝ) (α : ℝ) {f g : K → ℝ}
    (hf : AEStronglyMeasurable f (TauCeti.localAddHaar K))
    (hg : AEStronglyMeasurable g (TauCeti.localAddHaar K)) :
    eCentralMorreyNorm K r φ α (f + g) ≤
      eCentralMorreyNorm K r φ α f + eCentralMorreyNorm K r φ α g := by
  rw [eCentralMorreyNorm_def, eCentralMorreyNorm_def, eCentralMorreyNorm_def]
  refine iSup_le fun k ↦ ?_
  calc ENNReal.ofReal (φ k) * eBallWeightedAvg K r α (f + g) k
      ≤ ENNReal.ofReal (φ k) * (eBallWeightedAvg K r α f k + eBallWeightedAvg K r α g k) :=
        mul_le_mul_of_nonneg_left (eBallWeightedAvg_add_le hr α hf hg k) (by positivity)
    _ = ENNReal.ofReal (φ k) * eBallWeightedAvg K r α f k +
          ENNReal.ofReal (φ k) * eBallWeightedAvg K r α g k := mul_add _ _ _
    _ ≤ (⨆ j : ℤ, ENNReal.ofReal (φ j) * eBallWeightedAvg K r α f j) +
          (⨆ j : ℤ, ENNReal.ofReal (φ j) * eBallWeightedAvg K r α g j) :=
        add_le_add (le_iSup (fun j : ℤ ↦ ENNReal.ofReal (φ j) * eBallWeightedAvg K r α f j) k)
          (le_iSup (fun j : ℤ ↦ ENNReal.ofReal (φ j) * eBallWeightedAvg K r α g j) k)

/-- Minkowski triangle inequality for `centralMorreyNorm` when $1 \le r$ and $f, g \in
M_{r,\phi}(\omega_\alpha)$. -/
theorem centralMorreyNorm_add_le {r : ℝ} (hr : 1 ≤ r) {φ : ℤ → ℝ} {α : ℝ} {f g : K → ℝ}
    (hf : MemCentralMorrey K r φ α f) (hg : MemCentralMorrey K r φ α g) :
    centralMorreyNorm K r φ α (f + g) ≤
      centralMorreyNorm K r φ α f + centralMorreyNorm K r φ α g := by
  rw [centralMorreyNorm_def, centralMorreyNorm_def, centralMorreyNorm_def,
    ← ENNReal.toReal_add hf.2.ne hg.2.ne]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf.2.ne, hg.2.ne⟩)
    (eCentralMorreyNorm_add_le hr φ α hf.1 hg.1)

/-- Addition preserves `MemCentralMorrey` for $1 \le r$. -/
theorem MemCentralMorrey.add {r : ℝ} (hr : 1 ≤ r) {φ : ℤ → ℝ} {α : ℝ} {f g : K → ℝ}
    (hf : MemCentralMorrey K r φ α f) (hg : MemCentralMorrey K r φ α g) :
    MemCentralMorrey K r φ α (f + g) :=
  ⟨hf.1.add hg.1,
    (eCentralMorreyNorm_add_le hr φ α hf.1 hg.1).trans_lt (ENNReal.add_lt_top.mpr ⟨hf.2, hg.2⟩)⟩

/-! ### 2. Bochner Integral Bridge and Special Cases $M^r_t(\omega_\alpha)$, $L^r(\omega_\alpha)$ -/

/-- For $f \in M_{r,\phi}(\omega_\alpha)$ with $r > 0$ and $\phi(k) > 0$, the weighted integrand
$\lvert f(y) \rvert^r \omega_\alpha(y)$ is Bochner integrable on every valuation ball $B^k$. -/
theorem integrableOn_rpow_norm_mul_powerWeight {r : ℝ} (hr : 0 < r) {φ : ℤ → ℝ} {α : ℝ}
    {f : K → ℝ} (hf : MemCentralMorrey K r φ α f) {k : ℤ} (hφk : 0 < φ k) :
    IntegrableOn (fun y ↦ |f y| ^ r * powerWeight K α y)
      (TauCeti.valuationBall K k) (TauCeti.localAddHaar K) := by
  have hterm_lt : ENNReal.ofReal (φ k) * eBallWeightedAvg K r α f k < ∞ :=
    lt_of_le_of_lt (le_iSup (fun j ↦ ENNReal.ofReal (φ j) * eBallWeightedAvg K r α f j) k) hf.2
  have havg_lt : eBallWeightedAvg K r α f k < ∞ := by
    rw [ENNReal.mul_lt_top_iff] at hterm_lt
    rcases hterm_lt with ⟨_, h2⟩ | h0 | h0
    · exact h2
    · exact absurd h0 (ENNReal.ofReal_pos.mpr hφk).ne'
    · simp [h0]
  have hint_lt : ∫⁻ y in TauCeti.valuationBall K k,
      ‖f y‖ₑ ^ r * ENNReal.ofReal (powerWeight K α y) ∂(TauCeti.localAddHaar K) < ∞ := by
    rw [eBallWeightedAvg_def, ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.mpr hr)] at havg_lt
    rw [ENNReal.mul_lt_top_iff] at havg_lt
    rcases havg_lt with ⟨_, h2⟩ | h0 | h0
    · exact h2
    · exact absurd h0 (ENNReal.inv_ne_zero.mpr (localAddHaar_valuationBall_ne_top k))
    · simp [h0]
  refine ⟨((hf.1.norm.aemeasurable.pow_const r).mul
    (measurable_powerWeight α).aemeasurable).aestronglyMeasurable.restrict, ?_⟩
  rw [HasFiniteIntegral]
  refine lt_of_eq_of_lt ?_ hint_lt
  refine setLIntegral_congr_fun (measurableSet_valuationBall k) fun y _ ↦ ?_
  have hnn : 0 ≤ |f y| ^ r * powerWeight K α y :=
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (powerWeight_nonneg α y)
  rw [Real.eNorm_eq_ofReal hnn, ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _),
    ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr.le, Real.eNorm_eq_ofReal_abs]

/-- Real Bochner-integral formula for `eBallWeightedAvg` when $f \in M_{r,\phi}(\omega_\alpha)$,
$r > 0$, and $\phi(k) > 0$. -/
theorem eBallWeightedAvg_eq_ofReal {r : ℝ} (hr : 0 < r) {φ : ℤ → ℝ} {α : ℝ} {f : K → ℝ}
    (hf : MemCentralMorrey K r φ α f) {k : ℤ} (hφk : 0 < φ k) :
    eBallWeightedAvg K r α f k = ENNReal.ofReal
      ((((TauCeti.localAddHaar K).real (TauCeti.valuationBall K k))⁻¹ *
        ∫ y in TauCeti.valuationBall K k, |f y| ^ r * powerWeight K α y
          ∂(TauCeti.localAddHaar K)) ^ (1 / r)) := by
  have hint := integrableOn_rpow_norm_mul_powerWeight hr hf hφk
  have hnonneg : 0 ≤ᵐ[(TauCeti.localAddHaar K).restrict (TauCeti.valuationBall K k)]
      fun y ↦ |f y| ^ r * powerWeight K α y :=
    ae_of_all _ fun y ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (powerWeight_nonneg α y)
  have hlint : ∫⁻ y in TauCeti.valuationBall K k,
        ‖f y‖ₑ ^ r * ENNReal.ofReal (powerWeight K α y) ∂(TauCeti.localAddHaar K) =
      ENNReal.ofReal (∫ y in TauCeti.valuationBall K k, |f y| ^ r * powerWeight K α y
        ∂(TauCeti.localAddHaar K)) := by
    have hlt : ∫⁻ a in TauCeti.valuationBall K k,
        ENNReal.ofReal (|f a| ^ r * powerWeight K α a) ∂(TauCeti.localAddHaar K) ≠ ∞ := by
      refine ne_of_lt (lt_of_eq_of_lt ?_ hint.2)
      refine setLIntegral_congr_fun (measurableSet_valuationBall k) fun y _ ↦ ?_
      exact (Real.eNorm_eq_ofReal (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
        (powerWeight_nonneg α y))).symm
    rw [integral_eq_lintegral_of_nonneg_ae hnonneg hint.1, ENNReal.ofReal_toReal hlt]
    refine setLIntegral_congr_fun (measurableSet_valuationBall k) fun y _ ↦ ?_
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _),
      ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr.le, Real.eNorm_eq_ofReal_abs]
  have hprod_nn : 0 ≤ ((TauCeti.localAddHaar K).real (TauCeti.valuationBall K k))⁻¹ *
      ∫ y in TauCeti.valuationBall K k, |f y| ^ r * powerWeight K α y
        ∂(TauCeti.localAddHaar K) :=
    mul_nonneg (inv_nonneg.mpr (localAddHaar_real_valuationBall_pos k).le)
      (integral_nonneg fun y ↦
        mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (powerWeight_nonneg α y))
  rw [eBallWeightedAvg_def, inv_localAddHaar_valuationBall_eq_ofReal, hlint,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (localAddHaar_real_valuationBall_pos k).le),
    ENNReal.ofReal_rpow_of_nonneg hprod_nn (one_div_nonneg.mpr hr.le)]

/-- Each ball term in the real Morrey norm is bounded above by `centralMorreyNorm`. -/
theorem ball_term_le_centralMorreyNorm {r : ℝ} (hr : 0 < r) {φ : ℤ → ℝ} {α : ℝ} {f : K → ℝ}
    (hf : MemCentralMorrey K r φ α f) {k : ℤ} (hφk : 0 < φ k) :
    φ k * (((TauCeti.localAddHaar K).real (TauCeti.valuationBall K k))⁻¹ *
      ∫ y in TauCeti.valuationBall K k, |f y| ^ r * powerWeight K α y
        ∂(TauCeti.localAddHaar K)) ^ (1 / r) ≤ centralMorreyNorm K r φ α f := by
  have hle : ENNReal.ofReal (φ k) * eBallWeightedAvg K r α f k ≤ eCentralMorreyNorm K r φ α f :=
    le_iSup (fun j ↦ ENNReal.ofReal (φ j) * eBallWeightedAvg K r α f j) k
  rw [eBallWeightedAvg_eq_ofReal hr hf hφk, ← ENNReal.ofReal_mul hφk.le] at hle
  have hnn : 0 ≤ φ k * (((TauCeti.localAddHaar K).real (TauCeti.valuationBall K k))⁻¹ *
      ∫ y in TauCeti.valuationBall K k, |f y| ^ r * powerWeight K α y
        ∂(TauCeti.localAddHaar K)) ^ (1 / r) :=
    mul_nonneg hφk.le (Real.rpow_nonneg (mul_nonneg (inv_nonneg.mpr
      (localAddHaar_real_valuationBall_pos k).le) (integral_nonneg fun y ↦
        mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (powerWeight_nonneg α y))) _)
  rw [centralMorreyNorm_def]
  simpa only [ENNReal.toReal_ofReal hnn] using ENNReal.toReal_mono hf.2.ne hle

/-- Real supremum characterization of `centralMorreyNorm` for $f \in M_{r,\phi}(\omega_\alpha)$
when $r > 0$ and $\phi > 0$. -/
theorem centralMorreyNorm_eq_iSup {r : ℝ} (hr : 0 < r) {φ : ℤ → ℝ} (hφ : ∀ k : ℤ, 0 < φ k)
    {α : ℝ} {f : K → ℝ} (hf : MemCentralMorrey K r φ α f) :
    centralMorreyNorm K r φ α f = ⨆ k : ℤ,
      φ k * (((TauCeti.localAddHaar K).real (TauCeti.valuationBall K k))⁻¹ *
        ∫ y in TauCeti.valuationBall K k, |f y| ^ r * powerWeight K α y
          ∂(TauCeti.localAddHaar K)) ^ (1 / r) := by
  have hbdd : BddAbove (range fun k : ℤ ↦ φ k *
      (((TauCeti.localAddHaar K).real (TauCeti.valuationBall K k))⁻¹ *
        ∫ y in TauCeti.valuationBall K k, |f y| ^ r * powerWeight K α y
          ∂(TauCeti.localAddHaar K)) ^ (1 / r)) :=
    ⟨centralMorreyNorm K r φ α f, by
      rintro _ ⟨k, rfl⟩; exact ball_term_le_centralMorreyNorm hr hf (hφ k)⟩
  refine le_antisymm ?_ (ciSup_le fun k ↦ ball_term_le_centralMorreyNorm hr hf (hφ k))
  have hsup_le : eCentralMorreyNorm K r φ α f ≤ ENNReal.ofReal (⨆ k : ℤ,
      φ k * (((TauCeti.localAddHaar K).real (TauCeti.valuationBall K k))⁻¹ *
        ∫ y in TauCeti.valuationBall K k, |f y| ^ r * powerWeight K α y
          ∂(TauCeti.localAddHaar K)) ^ (1 / r)) := by
    refine iSup_le fun k ↦ ?_
    rw [eBallWeightedAvg_eq_ofReal hr hf (hφ k), ← ENNReal.ofReal_mul (hφ k).le]
    exact ENNReal.ofReal_le_ofReal (le_ciSup hbdd k)
  have hnonneg : 0 ≤ ⨆ k : ℤ, φ k *
      (((TauCeti.localAddHaar K).real (TauCeti.valuationBall K k))⁻¹ *
        ∫ y in TauCeti.valuationBall K k, |f y| ^ r * powerWeight K α y
          ∂(TauCeti.localAddHaar K)) ^ (1 / r) :=
    (mul_nonneg (hφ 0).le (Real.rpow_nonneg (mul_nonneg (inv_nonneg.mpr
      (localAddHaar_real_valuationBall_pos (K := K) 0).le) (integral_nonneg fun y ↦
        mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (powerWeight_nonneg α y))) _)).trans
      (le_ciSup hbdd 0)
  rw [centralMorreyNorm_def]
  simpa only [ENNReal.toReal_ofReal hnonneg] using
    ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hsup_le

/-- Uniform ball-wise upper bound on `eCentralMorreyNorm` and `centralMorreyNorm` from real
Bochner ball averages. -/
theorem eCentralMorreyNorm_le_of_forall {r : ℝ} (hr : 0 < r) {φ : ℤ → ℝ} (hφ : ∀ k : ℤ, 0 < φ k)
    {α : ℝ} {f : K → ℝ}
    (hint : ∀ k : ℤ, IntegrableOn (fun y ↦ |f y| ^ r * powerWeight K α y)
      (TauCeti.valuationBall K k) (TauCeti.localAddHaar K))
    {C : ℝ}
    (hbound : ∀ k : ℤ, φ k * (((TauCeti.localAddHaar K).real (TauCeti.valuationBall K k))⁻¹ *
      ∫ y in TauCeti.valuationBall K k, |f y| ^ r * powerWeight K α y
        ∂(TauCeti.localAddHaar K)) ^ (1 / r) ≤ C) :
    eCentralMorreyNorm K r φ α f ≤ ENNReal.ofReal C := by
  refine iSup_le fun k ↦ ?_
  have hnonneg : 0 ≤ᵐ[(TauCeti.localAddHaar K).restrict (TauCeti.valuationBall K k)]
      fun y ↦ |f y| ^ r * powerWeight K α y :=
    ae_of_all _ fun y ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (powerWeight_nonneg α y)
  have hlint : ∫⁻ y in TauCeti.valuationBall K k,
        ‖f y‖ₑ ^ r * ENNReal.ofReal (powerWeight K α y) ∂(TauCeti.localAddHaar K) =
      ENNReal.ofReal (∫ y in TauCeti.valuationBall K k, |f y| ^ r * powerWeight K α y
        ∂(TauCeti.localAddHaar K)) := by
    have hlt : ∫⁻ a in TauCeti.valuationBall K k,
        ENNReal.ofReal (|f a| ^ r * powerWeight K α a) ∂(TauCeti.localAddHaar K) ≠ ∞ := by
      refine ne_of_lt (lt_of_eq_of_lt ?_ (hint k).2)
      refine setLIntegral_congr_fun (measurableSet_valuationBall k) fun y _ ↦ ?_
      exact (Real.eNorm_eq_ofReal (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
        (powerWeight_nonneg α y))).symm
    rw [integral_eq_lintegral_of_nonneg_ae hnonneg (hint k).1, ENNReal.ofReal_toReal hlt]
    refine setLIntegral_congr_fun (measurableSet_valuationBall k) fun y _ ↦ ?_
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _),
      ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr.le, Real.eNorm_eq_ofReal_abs]
  have hprod_nn : 0 ≤ ((TauCeti.localAddHaar K).real (TauCeti.valuationBall K k))⁻¹ *
      ∫ y in TauCeti.valuationBall K k, |f y| ^ r * powerWeight K α y
        ∂(TauCeti.localAddHaar K) :=
    mul_nonneg (inv_nonneg.mpr (localAddHaar_real_valuationBall_pos k).le)
      (integral_nonneg fun y ↦
        mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (powerWeight_nonneg α y))
  rw [eBallWeightedAvg_def, inv_localAddHaar_valuationBall_eq_ofReal, hlint,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (localAddHaar_real_valuationBall_pos k).le),
    ENNReal.ofReal_rpow_of_nonneg hprod_nn (one_div_nonneg.mpr hr.le),
    ← ENNReal.ofReal_mul (hφ k).le]
  exact ENNReal.ofReal_le_ofReal (hbound k)

/-- Real-valued corollary of `eCentralMorreyNorm_le_of_forall`. -/
theorem centralMorreyNorm_le_of_forall {r : ℝ} (hr : 0 < r) {φ : ℤ → ℝ} (hφ : ∀ k : ℤ, 0 < φ k)
    {α : ℝ} {f : K → ℝ}
    (hint : ∀ k : ℤ, IntegrableOn (fun y ↦ |f y| ^ r * powerWeight K α y)
      (TauCeti.valuationBall K k) (TauCeti.localAddHaar K))
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ k : ℤ, φ k * (((TauCeti.localAddHaar K).real (TauCeti.valuationBall K k))⁻¹ *
      ∫ y in TauCeti.valuationBall K k, |f y| ^ r * powerWeight K α y
        ∂(TauCeti.localAddHaar K)) ^ (1 / r) ≤ C) :
    centralMorreyNorm K r φ α f ≤ C := by
  have hle := eCentralMorreyNorm_le_of_forall hr hφ hint hbound
  simpa only [centralMorreyNorm_def, ENNReal.toReal_ofReal hC] using
    ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hle

variable (K) in
/-- Classical power-weighted central Morrey weight $\phi(k) = \mu_K(B^k)^{1/t}$
($t \in \mathbb{R}$), yielding $M^r_t(\omega_\alpha)$. -/
@[expose] noncomputable def centralMorreyWeight (t : ℝ) (k : ℤ) : ℝ :=
  ((TauCeti.localAddHaar K).real (TauCeti.valuationBall K k)) ^ (1 / t)

/-- Defining formula for `centralMorreyWeight`. -/
theorem centralMorreyWeight_def (t : ℝ) (k : ℤ) :
    centralMorreyWeight K t k =
      ((TauCeti.localAddHaar K).real (TauCeti.valuationBall K k)) ^ (1 / t) := rfl

/-- Explicit power formula `centralMorreyWeight K t k = q ^ (-k / t)`. -/
theorem centralMorreyWeight_eq_rpow (t : ℝ) (k : ℤ) :
    centralMorreyWeight K t k = (Nat.card 𝓀[K] : ℝ) ^ (-(k : ℝ) / t) := by
  rw [centralMorreyWeight_def, localAddHaar_real_valuationBall,
    ← Real.rpow_intCast, Int.cast_neg, ← Real.rpow_mul zero_lt_residueCard_real.le,
    mul_one_div]

/-- Special case $\phi(k) = \mu_K(B^k)^{1/r}$ ($1 \le r < \infty$): the generalized central Morrey
seminorm coincides identically with the $L^r(\omega_\alpha\,d\mu_K)$ seminorm `eLpNorm`. -/
theorem eCentralMorreyNorm_centralMorreyWeight_self_eq {r : ℝ} (hr : 1 ≤ r) (α : ℝ) {f : K → ℝ}
    (hf : AEStronglyMeasurable f (TauCeti.localAddHaar K)) :
    eCentralMorreyNorm K r (centralMorreyWeight K r) α f =
      eLpNorm f (ENNReal.ofReal r) (powerWeightMeasure K α) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hf_w : AEStronglyMeasurable f (powerWeightMeasure K α) := by
    rw [powerWeightMeasure_def]
    exact hf.mono_ac (withDensity_absolutelyContinuous _ _)
  have hterm (k : ℤ) :
      ENNReal.ofReal (centralMorreyWeight K r k) * eBallWeightedAvg K r α f k =
        (∫⁻ y in TauCeti.valuationBall K k, ‖f y‖ₑ ^ r ∂(powerWeightMeasure K α)) ^ (1 / r) := by
    have hφ_eq : ENNReal.ofReal (centralMorreyWeight K r k) =
        (TauCeti.localAddHaar K (TauCeti.valuationBall K k)) ^ (1 / r) := by
      rw [centralMorreyWeight_def, Measure.real,
        ← ENNReal.ofReal_toReal (localAddHaar_valuationBall_ne_top k),
        ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (one_div_nonneg.mpr hr0.le),
        ENNReal.ofReal_toReal (localAddHaar_valuationBall_ne_top k)]
    rw [hφ_eq, eBallWeightedAvg_def,
      setLIntegral_valuationBall_withDensity α k (hf.eNorm.pow_const r).restrict,
      ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hr0.le), ← mul_assoc,
      ← ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hr0.le),
      ENNReal.mul_inv_cancel (localAddHaar_valuationBall_ne_zero k)
        (localAddHaar_valuationBall_ne_top k),
      ENNReal.one_rpow, one_mul]
  rw [eCentralMorreyNorm_def,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hr0).ne'
      ENNReal.ofReal_ne_top hf_w,
    ENNReal.toReal_ofReal hr0.le]
  simp_rw [hterm]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun k ↦ ENNReal.rpow_le_rpow (setLIntegral_le_lintegral _ _)
      (one_div_nonneg.mpr hr0.le)
  · have hmono : ∀ y : K, Monotone fun n : ℕ ↦
        (TauCeti.valuationBall K (-(n : ℤ))).indicator (fun z ↦ ‖f z‖ₑ ^ r) y := by
      intro y m n hmn
      by_cases hy : y ∈ TauCeti.valuationBall K (-(m : ℤ))
      · have hy' : y ∈ TauCeti.valuationBall K (-(n : ℤ)) :=
          valuationBall_antitone (by omega) hy
        simp [hy, hy']
      · simp [hy]
    have hlim : (⨆ n : ℕ, (TauCeti.valuationBall K (-(n : ℤ))).indicator (fun y ↦ ‖f y‖ₑ ^ r)) =
        fun y ↦ ‖f y‖ₑ ^ r := by
      ext y
      have hy : y ∈ ⋃ n : ℕ, TauCeti.valuationBall K (-(n : ℤ)) := by
        rw [iUnion_valuationBall_neg_nat_eq_univ]; trivial
      obtain ⟨n₀, hn₀⟩ := mem_iUnion.mp hy
      rw [iSup_apply]
      refine le_antisymm
        (iSup_le fun n : ℕ ↦ indicator_le_self (TauCeti.valuationBall K (-(n : ℤ)))
          (fun z ↦ ‖f z‖ₑ ^ r) y) ?_
      exact (by simp [hn₀] : ‖f y‖ₑ ^ r =
        (TauCeti.valuationBall K (-(n₀ : ℤ))).indicator (fun z ↦ ‖f z‖ₑ ^ r) y).trans_le
        (le_iSup (fun n : ℕ ↦
          (TauCeti.valuationBall K (-(n : ℤ))).indicator (fun z ↦ ‖f z‖ₑ ^ r) y) n₀)
    have hmeas : ∀ n : ℕ, AEMeasurable
        ((TauCeti.valuationBall K (-(n : ℤ))).indicator (fun y ↦ ‖f y‖ₑ ^ r))
        (powerWeightMeasure K α) := fun n ↦
      (hf_w.eNorm.pow_const r).indicator (measurableSet_valuationBall _)
    have hsup_eq : ∫⁻ y, ‖f y‖ₑ ^ r ∂(powerWeightMeasure K α) =
        ⨆ n : ℕ, ∫⁻ y in TauCeti.valuationBall K (-(n : ℤ)), ‖f y‖ₑ ^ r
          ∂(powerWeightMeasure K α) := by
      conv_lhs => rw [← hlim]
      change ∫⁻ y, (⨆ n : ℕ, (TauCeti.valuationBall K (-(n : ℤ))).indicator
        (fun z ↦ ‖f z‖ₑ ^ r)) y ∂(powerWeightMeasure K α) = _
      simp_rw [iSup_apply]
      rw [lintegral_iSup' hmeas (Filter.Eventually.of_forall hmono)]
      refine iSup_congr fun n ↦ ?_
      rw [lintegral_indicator (measurableSet_valuationBall _)]
    have hr_pos : 0 < 1 / r := one_div_pos.mpr hr0
    have hpow_le : ⨆ n : ℕ, ∫⁻ y in TauCeti.valuationBall K (-(n : ℤ)), ‖f y‖ₑ ^ r
        ∂(powerWeightMeasure K α) ≤
      (⨆ k : ℤ, (∫⁻ y in TauCeti.valuationBall K k, ‖f y‖ₑ ^ r
        ∂(powerWeightMeasure K α)) ^ (1 / r)) ^ r := by
      refine iSup_le fun n ↦ ?_
      calc ∫⁻ y in TauCeti.valuationBall K (-(n : ℤ)), ‖f y‖ₑ ^ r ∂(powerWeightMeasure K α)
          = ((∫⁻ y in TauCeti.valuationBall K (-(n : ℤ)), ‖f y‖ₑ ^ r
              ∂(powerWeightMeasure K α)) ^ (1 / r)) ^ r := by
            rw [← ENNReal.rpow_mul, one_div_mul_cancel hr0.ne', ENNReal.rpow_one]
        _ ≤ (⨆ k : ℤ, (∫⁻ y in TauCeti.valuationBall K k, ‖f y‖ₑ ^ r
              ∂(powerWeightMeasure K α)) ^ (1 / r)) ^ r :=
            ENNReal.rpow_le_rpow (le_iSup (fun k : ℤ ↦
              (∫⁻ y in TauCeti.valuationBall K k, ‖f y‖ₑ ^ r
                ∂(powerWeightMeasure K α)) ^ (1 / r)) (-(n : ℤ))) hr0.le
    calc (∫⁻ y, ‖f y‖ₑ ^ r ∂(powerWeightMeasure K α)) ^ (1 / r)
        = (⨆ n : ℕ, ∫⁻ y in TauCeti.valuationBall K (-(n : ℤ)), ‖f y‖ₑ ^ r
            ∂(powerWeightMeasure K α)) ^ (1 / r) := by rw [hsup_eq]
      _ ≤ ((⨆ k : ℤ, (∫⁻ y in TauCeti.valuationBall K k, ‖f y‖ₑ ^ r
            ∂(powerWeightMeasure K α)) ^ (1 / r)) ^ r) ^ (1 / r) :=
          ENNReal.rpow_le_rpow hpow_le hr_pos.le
      _ = ⨆ k : ℤ, (∫⁻ y in TauCeti.valuationBall K k, ‖f y‖ₑ ^ r
            ∂(powerWeightMeasure K α)) ^ (1 / r) := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hr0.ne', ENNReal.rpow_one]

/-- For $1 \le r < \infty$ and $\phi(k) > 0$, every $f \in M_{r,\phi}(\omega_\alpha)$ is Haar
integrable on the valuation sphere $S^k$. -/
theorem MemCentralMorrey.integrableOn_valuationSphere {r : ℝ} (hr : 1 ≤ r) {φ : ℤ → ℝ}
    {α : ℝ} {f : K → ℝ} (hf : MemCentralMorrey K r φ α f) {k : ℤ} (hφk : 0 < φ k) :
    IntegrableOn f (TauCeti.valuationSphere K k) (TauCeti.localAddHaar K) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  set μS : Measure K := (TauCeti.localAddHaar K).restrict (TauCeti.valuationSphere K k)
  have _ : IsFiniteMeasure μS := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (isCompact_valuationSphere k).measure_lt_top⟩
  have hint : IntegrableOn (fun y ↦ |f y| ^ r * powerWeight K α y)
      (TauCeti.valuationSphere K k) (TauCeti.localAddHaar K) :=
    (integrableOn_rpow_norm_mul_powerWeight hr0 hf hφk).mono_set
      (valuationSphere_subset_valuationBall k)
  set c : ℝ := (Nat.card 𝓀[K] : ℝ) ^ (-(k : ℝ) * α)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos zero_lt_residueCard_real _
  have hlint_eq : ∫⁻ y in TauCeti.valuationSphere K k, ‖f y‖ₑ ^ r ∂(TauCeti.localAddHaar K) =
      (ENNReal.ofReal c)⁻¹ * ∫⁻ y in TauCeti.valuationSphere K k,
        ‖|f y| ^ r * powerWeight K α y‖ₑ ∂(TauCeti.localAddHaar K) := by
    rw [← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hc_pos).ne')]
    refine setLIntegral_congr_fun (measurableSet_valuationSphere k) fun y hy ↦ ?_
    have hnn : 0 ≤ |f y| ^ r * powerWeight K α y :=
      mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (powerWeight_nonneg α y)
    rw [Real.eNorm_eq_ofReal hnn, powerWeight_eq_on_valuationSphere α hy,
      ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _),
      ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr0.le, Real.eNorm_eq_ofReal_abs,
      mul_left_comm,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hc_pos).ne' ENNReal.ofReal_ne_top, mul_one]
  have hlint_lt :
      ∫⁻ y in TauCeti.valuationSphere K k, ‖f y‖ₑ ^ r ∂(TauCeti.localAddHaar K) < ∞ := by
    rw [hlint_eq]
    exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr hc_pos)) hint.2
  have hmemLp : MemLp f (ENNReal.ofReal r) μS := by
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hr0).ne'
      ENNReal.ofReal_ne_top hf.1.restrict, ENNReal.toReal_ofReal hr0.le]
    exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hr0.le) hlint_lt.ne
  exact hmemLp.integrable (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hr)

/-- Special case $\phi(k) = \mu_K(B^k)^{1/r}$ ($1 \le r < \infty$, $\alpha > 0$): membership in
$M_{r,\phi}(\omega_\alpha)$ coincides identically with $L^r(\omega_\alpha\,d\mu_K)$ (`MemLp`). -/
theorem memCentralMorrey_centralMorreyWeight_self_iff {r : ℝ} (hr : 1 ≤ r) {α : ℝ} (hα : 0 < α)
    {f : K → ℝ} :
    MemCentralMorrey K r (centralMorreyWeight K r) α f ↔
      MemLp f (ENNReal.ofReal r) (powerWeightMeasure K α) := by
  have hac_rev : TauCeti.localAddHaar K ≪ powerWeightMeasure K α :=
    Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by
      have hae : ∀ᵐ y ∂(powerWeightMeasure K α), y ∉ s := by
        simpa [ae_iff] using hs
      simpa [ae_iff] using (ae_powerWeightMeasure_iff hα).mp hae
  rw [memCentralMorrey_iff]
  constructor
  · rintro ⟨hf_meas, hnorm⟩
    rw [memLp_iff, ← eCentralMorreyNorm_centralMorreyWeight_self_eq hr α hf_meas]
    exact hnorm
  · intro hf
    have hf_meas : AEStronglyMeasurable f (TauCeti.localAddHaar K) :=
      hf.aestronglyMeasurable.mono_ac hac_rev
    refine ⟨hf_meas, ?_⟩
    rw [eCentralMorreyNorm_centralMorreyWeight_self_eq hr α hf_meas]
    exact hf.eLpNorm_lt_top

end BasicAPI

end Papers.arxiv_2506_11494
