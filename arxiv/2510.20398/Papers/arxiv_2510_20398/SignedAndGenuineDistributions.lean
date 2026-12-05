module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Delporte, Giacomo La Scala, Naoki
   Sasakura, Reiko Toriumi, "Real eigenvalue/vector distributions of random real antisymmetric
   tensors", arXiv:2510.20398 (v1), https://arxiv.org/abs/2510.20398v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_20398.EdgeAndUniversality
public import Papers.arxiv_2510_20398.FourFermiPolynomials
public import Papers.arxiv_2510_20398.GenuineSaddle
public import Papers.arxiv_2510_20398.GrassmannVolume
public import Papers.arxiv_2510_20398.LambdaIntegration
public import Papers.arxiv_2510_20398.ParallelBerezin
public import Papers.arxiv_2510_20398.TensorGaussianIntegration

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Measure.Haar.Unique

/-!
# Finite-`N` Signed & Genuine Eigenvector-Norm Distributions, Injective-Norm Bound, and Synthesis

This module completes the finite-`N` distribution assembly and master synthesis of Delporte,
La Scala, Sasakura, and Toriumi (`arXiv:2510.20398v1`) under the standard Lean axioms:

1. **Bare and rescaled signed densities (§6.1, `eq:unsimple-signed-distribution`,
   `eq:rhotildebare`)**: equivalence via `distribution_prefactor_eq`, together with the
   gauge-stripped density `signedGaugeStrippedDensity` (`eq:gauge-fixes-rho-split`) and orbit
   density `signedOrbitInvariantDensity` (`eq:rho-doublehat-def1`, `eq:rho-doublehat-def2`).
2. **`SO(p)` Haar smearing and gauge-invariant norm distribution (§6.2,
   `eq:inv-signed-density-haar-def`–`eq:analSignedRho`)**: normalized `SO(p)` Haar averaging via
   `TauCeti.orthogonalGroupMeasure` / `TauCeti.specialOrthogonalGroupVolume`, left- and
   right-invariance, orbit reduction to the gauge-fixed representative, exact formula for
   `signedNormDensity`, Bruhat-chart Grassmannian representation, explicit `p = 3, 4` finite-`N`
   evaluations, and propagation of Erratum 2 into `\tilde{ρ}(ν)`.
3. **Genuine bare and norm densities (§8.2, `eq:nrhovbare`, `eq:nrhovzperp`)**: incorporates
   `|Δ|` per Erratum 3 (`erratum3_intpsiparafinal_counterexample`) and proves the sign-flip
   identification `signedNormDensity = -genuineNormDensity` when `Z_⊥` is inserted.
4. **Large-`N` genuine rate, injective-norm bound, Markov tail bound, and §9 universality
   synthesis**: connects `tendsto_genuineEffAction_half_susy`,
   `tendsto_genuine_rate_eq_universalRateC_re`, `injectiveNorm_eq_inv_sInf_norm_pow`,
   `edgeInjectiveBound_of_unitVar`, `tendsto_edgeInjectiveBound_asymptotic`, Markov's inequality
   on `tensorGaussianMeasure`, and universality across `B = p, 1, 2p, 2`.
5. **Joint intended-domain non-vacuity witness** on `detTensor3` / `stdFrame3` (`N = p = 3`) and
   `stdFrame3In4` (`N = 4, p = 3`).

## Main declarations

* `Papers.arxiv_2510_20398.signedBareDensity`,
  `Papers.arxiv_2510_20398.signedBareDensityRescaled`,
  `Papers.arxiv_2510_20398.signedBareDensity_eq_rescaled`.
* `Papers.arxiv_2510_20398.soHaarAvg`,
  `Papers.arxiv_2510_20398.soHaarAvg_orbit_invariance`,
  `Papers.arxiv_2510_20398.soHaarAvg_orbit_representative`.
* `Papers.arxiv_2510_20398.signedNormDensity`,
  `Papers.arxiv_2510_20398.signedNormDensity_eq_analSignedRho`,
  `Papers.arxiv_2510_20398.signedNormDensity_eq_bruhatChart`,
  `Papers.arxiv_2510_20398.erratum2_signedNormDensity_p3_N6_ne_printed`.
* `Papers.arxiv_2510_20398.genuineBareDensity`,
  `Papers.arxiv_2510_20398.genuineNormDensity`,
  `Papers.arxiv_2510_20398.signedNormDensity_eq_neg_genuineNormDensity`.
* `Papers.arxiv_2510_20398.erratum4_qfAbove_ne_printed`,
  `Papers.arxiv_2510_20398.erratum4_qfAbove_half_counterexample`.
* `Papers.arxiv_2510_20398.tendsto_genuineNormDensity_rate`,
  `Papers.arxiv_2510_20398.injectiveNorm_le_edgeInjectiveBound_of_forall_norm_ge`,
  `Papers.arxiv_2510_20398.measure_edgeInjectiveBound_lt_le_integral`,
  `Papers.arxiv_2510_20398.universality_summary`,
  `Papers.arxiv_2510_20398.detTensor3_signedAndGenuine_witness`.

## Source correspondence & errata

* `arXiv:2510.20398v1`, Sections 6.1–6.2 (`main.tex:1012–1140`), Section 8.2 (`main.tex:1572–1609`),
  Section 8.4 (`main.tex:1827–1889`), and Section 9 (`main.tex:1904–2056`).
* Incorporates **Erratum 2** (`main.tex:994`) in `signedNormDensity` at `(p = 3, N = 6)`,
  **Erratum 3** (`main.tex:1554`) via `|Δ|` in `genuineBareDensity`, and **Erratum 4**
  (`main.tex:1739`) via `erratum4_qfAbove_ne_printed`.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_20398

open Filter Matrix MeasureTheory Topology

/-! ### 1. Section 6.1: Bare and Rescaled Signed Densities -/

/-- Unsimplified bare signed density prefactor from combining the parallel and transverse `λ` and
Grassmann integrations together with the delta-rescaling factor `ν^{-p(p-1)} (2 ν)^{-(p-1)}`
(`eq:unsimple-signed-distribution`, `main.tex:1015`). -/
def signedBareDensity (N p : ℕ) (α ν Δ ZPerp : ℝ) : ℝ :=
  -((p : ℝ) - 2) * (2 : ℝ) ^ (p - 1) * Δ *
    ((2 * Real.pi) ^ (p * (N - p)))⁻¹ *
    ((4 * Real.pi * α * (p.factorial : ℝ)) ^ p / (ν ^ 2) ^ (p * (p - 1))) ^
      (((N - p : ℕ) : ℝ) / 2) *
    Real.sqrt (α * (p.factorial : ℝ) / Real.pi) *
    Real.exp (-(α * (p.factorial : ℝ)) / (ν ^ 2) ^ (p - 2)) *
    ZPerp * (ν ^ (-((p * (p - 1) : ℕ) : ℝ)) * (2 * ν) ^ (-((p - 1 : ℕ) : ℝ)))

theorem signedBareDensity_def (N p : ℕ) (α ν Δ ZPerp : ℝ) :
    signedBareDensity N p α ν Δ ZPerp =
      -((p : ℝ) - 2) * (2 : ℝ) ^ (p - 1) * Δ *
        ((2 * Real.pi) ^ (p * (N - p)))⁻¹ *
        ((4 * Real.pi * α * (p.factorial : ℝ)) ^ p / (ν ^ 2) ^ (p * (p - 1))) ^
          (((N - p : ℕ) : ℝ) / 2) *
        Real.sqrt (α * (p.factorial : ℝ) / Real.pi) *
        Real.exp (-(α * (p.factorial : ℝ)) / (ν ^ 2) ^ (p - 2)) *
        ZPerp * (ν ^ (-((p * (p - 1) : ℕ) : ℝ)) * (2 * ν) ^ (-((p - 1 : ℕ) : ℝ))) := by
  rfl

/-- Rescaled bare signed density prefactor after absorbing the `δ(g^{ij})` and
`δ(g^{ii} - g^{i-1,i-1})` Jacobians (`eq:rhotildebare`, `main.tex:1022`). -/
def signedBareDensityRescaled (N p : ℕ) (α ν Δ ZPerp : ℝ) : ℝ :=
  -((p : ℝ) - 2) * Δ *
    ((α * (p.factorial : ℝ) / Real.pi) ^ (((p * (N - p) + 1 : ℕ) : ℝ) / 2)) *
    ν ^ (-((p * (p - 1) * (N - p) : ℕ) : ℝ) - ((p ^ 2 - 1 : ℕ) : ℝ)) *
    Real.exp (-(α * (p.factorial : ℝ)) / ν ^ (2 * (p - 2))) * ZPerp

theorem signedBareDensityRescaled_def (N p : ℕ) (α ν Δ ZPerp : ℝ) :
    signedBareDensityRescaled N p α ν Δ ZPerp =
      -((p : ℝ) - 2) * Δ *
        ((α * (p.factorial : ℝ) / Real.pi) ^ (((p * (N - p) + 1 : ℕ) : ℝ) / 2)) *
        ν ^ (-((p * (p - 1) * (N - p) : ℕ) : ℝ) - ((p ^ 2 - 1 : ℕ) : ℝ)) *
        Real.exp (-(α * (p.factorial : ℝ)) / ν ^ (2 * (p - 2))) * ZPerp := by
  rfl

/-- Exact equality between the unsimplified signed density (`eq:unsimple-signed-distribution`) and
its rescaled form (`eq:rhotildebare`, `main.tex:1015, 1022`). -/
theorem signedBareDensity_eq_rescaled {N p : ℕ} {α ν : ℝ} (hα : 0 < α) (hν : 0 < ν)
    (Δ ZPerp : ℝ) :
    signedBareDensity N p α ν Δ ZPerp = signedBareDensityRescaled N p α ν Δ ZPerp := by
  rw [signedBareDensity_def, signedBareDensityRescaled_def]
  have hpref := distribution_prefactor_eq (N := N) (p := p) hα hν
  calc
    -((p : ℝ) - 2) * (2 : ℝ) ^ (p - 1) * Δ *
        ((2 * Real.pi) ^ (p * (N - p)))⁻¹ *
        ((4 * Real.pi * α * (p.factorial : ℝ)) ^ p / (ν ^ 2) ^ (p * (p - 1))) ^
          (((N - p : ℕ) : ℝ) / 2) *
        Real.sqrt (α * (p.factorial : ℝ) / Real.pi) *
        Real.exp (-(α * (p.factorial : ℝ)) / (ν ^ 2) ^ (p - 2)) *
        ZPerp * (ν ^ (-((p * (p - 1) : ℕ) : ℝ)) * (2 * ν) ^ (-((p - 1 : ℕ) : ℝ)))
      = -(Δ * ZPerp) * (((p : ℝ) - 2) * (2 : ℝ) ^ (p - 1) *
          (((2 * Real.pi) ^ (p * (N - p)))⁻¹ *
            ((4 * Real.pi * α * (p.factorial : ℝ)) ^ p / (ν ^ 2) ^ (p * (p - 1))) ^
              (((N - p : ℕ) : ℝ) / 2)) *
          Real.sqrt (α * (p.factorial : ℝ) / Real.pi) *
          Real.exp (-(α * (p.factorial : ℝ)) / (ν ^ 2) ^ (p - 2)) *
          (ν ^ (-((p * (p - 1) : ℕ) : ℝ)) * (2 * ν) ^ (-((p - 1 : ℕ) : ℝ)))) := by ring
    _ = -(Δ * ZPerp) * (((p : ℝ) - 2) *
          (α * (p.factorial : ℝ) / Real.pi) ^ (((p * (N - p) + 1 : ℕ) : ℝ) / 2) *
          ν ^ (-((p * (p - 1) * (N - p) : ℕ) : ℝ) - ((p ^ 2 - 1 : ℕ) : ℝ)) *
          Real.exp (-(α * (p.factorial : ℝ)) / ν ^ (2 * (p - 2)))) := by rw [hpref]
    _ = -((p : ℝ) - 2) * Δ *
          ((α * (p.factorial : ℝ) / Real.pi) ^ (((p * (N - p) + 1 : ℕ) : ℝ) / 2)) *
          ν ^ (-((p * (p - 1) * (N - p) : ℕ) : ℝ) - ((p ^ 2 - 1 : ℕ) : ℝ)) *
          Real.exp (-(α * (p.factorial : ℝ)) / ν ^ (2 * (p - 2))) * ZPerp := by ring

/-- Gauge-invariant orbit density `\hat{\hat{\rho}}` (`eq:rho-doublehat-def1`,
`eq:rho-doublehat-def2`, `main.tex:1090–1091`), obtained after dividing `signedBareDensityRescaled`
by the Faddeev–Popov determinant `Δ`. -/
def signedOrbitDensity (N p : ℕ) (α ν ZPerp : ℝ) : ℝ :=
  signedBareDensityRescaled N p α ν 1 ZPerp

theorem signedOrbitDensity_def (N p : ℕ) (α ν ZPerp : ℝ) :
    signedOrbitDensity N p α ν ZPerp = signedBareDensityRescaled N p α ν 1 ZPerp := by rfl

theorem signedBareDensityRescaled_eq_fpDet_mul (N p : ℕ) (α ν Δ ZPerp : ℝ) :
    signedBareDensityRescaled N p α ν Δ ZPerp = Δ * signedOrbitDensity N p α ν ZPerp := by
  rw [signedOrbitDensity_def, signedBareDensityRescaled_def, signedBareDensityRescaled_def]
  ring

/-! ### 2. Section 6.2: `SO(p)` Haar Smearing and Signed Norm Distribution -/

/-- The `SO(p)` subset `{g ∈ O(p) | g ∈ SO(p)}` inside `Matrix.orthogonalGroup (Fin p) ℝ`. -/
def soSet (p : ℕ) : Set (Matrix.orthogonalGroup (Fin p) ℝ) :=
  {g | (g : Matrix (Fin p) (Fin p) ℝ) ∈ Matrix.specialOrthogonalGroup (Fin p) ℝ}

theorem soSet_def (p : ℕ) :
    soSet p = {g : Matrix.orthogonalGroup (Fin p) ℝ |
      (g : Matrix (Fin p) (Fin p) ℝ) ∈ Matrix.specialOrthogonalGroup (Fin p) ℝ} := by rfl

/-- Measurability of `soSet p` in `Matrix.orthogonalGroup (Fin p) ℝ`. -/
theorem measurableSet_soSet (p : ℕ) : MeasurableSet (soSet p) := by
  have hdet : Measurable fun g : Matrix.orthogonalGroup (Fin p) ℝ ↦
      (g : Matrix (Fin p) (Fin p) ℝ).det :=
    (Continuous.matrix_det continuous_id).measurable.comp measurable_subtype_coe
  have heq : soSet p =
      (fun g : Matrix.orthogonalGroup (Fin p) ℝ ↦ (g : Matrix (Fin p) (Fin p) ℝ).det) ⁻¹' {1} := by
    ext g
    simp only [soSet, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff,
      Matrix.mem_specialOrthogonalGroup_iff]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨g.2, h⟩⟩
  rw [heq]
  exact hdet (MeasurableSet.singleton 1)

/-- Canonical embedding `SO(p) → O(p)`. -/
def soToOrthogonalGroup {p : ℕ} (Ω : Matrix.specialOrthogonalGroup (Fin p) ℝ) :
    Matrix.orthogonalGroup (Fin p) ℝ :=
  ⟨Ω.1, Ω.2.1⟩

private lemma soToOrthogonalGroup_injective {p : ℕ} :
    Function.Injective (@soToOrthogonalGroup p) := fun _ _ h ↦
  Subtype.ext (congrArg
    (fun g : Matrix.orthogonalGroup (Fin p) ℝ ↦ (g : Matrix (Fin p) (Fin p) ℝ)) h)

private lemma coe_mul_left_mem_soSet {p : ℕ}
    (Ω₀ : Matrix.specialOrthogonalGroup (Fin p) ℝ) (g : Matrix.orthogonalGroup (Fin p) ℝ) :
    soToOrthogonalGroup Ω₀ * g ∈ soSet p ↔ g ∈ soSet p := by
  simp only [soSet, Set.mem_ofPred_eq, Matrix.mem_specialOrthogonalGroup_iff]
  have hdet0 : Ω₀.1.det = 1 := Ω₀.2.2
  have h1 : ((soToOrthogonalGroup Ω₀ * g : Matrix.orthogonalGroup (Fin p) ℝ) :
      Matrix (Fin p) (Fin p) ℝ).det = (g : Matrix (Fin p) (Fin p) ℝ).det := by
    change (Ω₀.1 * g.1).det = g.1.det
    rw [Matrix.det_mul, hdet0, one_mul]
  exact ⟨fun h ↦ ⟨g.2, h1 ▸ h.2⟩, fun h ↦ ⟨(soToOrthogonalGroup Ω₀ * g).2, h1.trans h.2⟩⟩

private lemma coe_mul_right_mem_soSet {p : ℕ}
    (Ω₀ : Matrix.specialOrthogonalGroup (Fin p) ℝ) (g : Matrix.orthogonalGroup (Fin p) ℝ) :
    g * soToOrthogonalGroup Ω₀ ∈ soSet p ↔ g ∈ soSet p := by
  simp only [soSet, Set.mem_ofPred_eq, Matrix.mem_specialOrthogonalGroup_iff]
  have hdet0 : Ω₀.1.det = 1 := Ω₀.2.2
  have h1 : ((g * soToOrthogonalGroup Ω₀ : Matrix.orthogonalGroup (Fin p) ℝ) :
      Matrix (Fin p) (Fin p) ℝ).det = (g : Matrix (Fin p) (Fin p) ℝ).det := by
    change (g.1 * Ω₀.1).det = g.1.det
    rw [Matrix.det_mul, hdet0, mul_one]
  exact ⟨fun h ↦ ⟨g.2, h1 ▸ h.2⟩, fun h ↦ ⟨(g * soToOrthogonalGroup Ω₀).2, h1.trans h.2⟩⟩

/-- Normalized `SO(p)` Haar average `(1 / |SO(p)|) ∫_{SO(p)} f(Ω) dΩ`
(`eq:inv-signed-density-haar-def`, `main.tex:1033`). -/
def soHaarAvg (p : ℕ) (f : Matrix.specialOrthogonalGroup (Fin p) ℝ → ℝ) : ℝ :=
  (TauCeti.specialOrthogonalGroupVolume p)⁻¹ *
    ∫ g in soSet p, Function.extend (@soToOrthogonalGroup p) f (fun _ ↦ 0) g
      ∂TauCeti.orthogonalGroupMeasure p

theorem soHaarAvg_def (p : ℕ) (f : Matrix.specialOrthogonalGroup (Fin p) ℝ → ℝ) :
    soHaarAvg p f =
      (TauCeti.specialOrthogonalGroupVolume p)⁻¹ *
        ∫ g in soSet p, Function.extend (@soToOrthogonalGroup p) f (fun _ ↦ 0) g
          ∂TauCeti.orthogonalGroupMeasure p := by
  rfl

/-- Normalized `SO(p)` Haar average of any constant equals that constant. -/
theorem soHaarAvg_const (p : ℕ) (c : ℝ) : soHaarAvg p (fun _ ↦ c) = c := by
  rw [soHaarAvg_def]
  have hcongr : Set.EqOn
      (Function.extend (@soToOrthogonalGroup p) (fun _ ↦ c) (fun _ ↦ 0))
      (fun _ ↦ c) (soSet p) := fun g hg ↦ by
    rw [soSet_def] at hg
    have hg' : g = soToOrthogonalGroup ⟨g.1, hg⟩ := rfl
    rw [hg', soToOrthogonalGroup_injective.extend_apply]
  rw [MeasureTheory.setIntegral_congr_fun (measurableSet_soSet p) hcongr,
    MeasureTheory.setIntegral_const, smul_eq_mul, soSet_def,
    ← TauCeti.specialOrthogonalGroupVolume_def, ← mul_assoc,
    inv_mul_cancel₀ (specialOrthogonalGroupVolume_pos p).ne', one_mul]

/-- Left invariance of `soHaarAvg` under `Ω ↦ Ω₀ * Ω` for `Ω₀ ∈ SO(p)`. -/
theorem soHaarAvg_mul_left (p : ℕ) (f : Matrix.specialOrthogonalGroup (Fin p) ℝ → ℝ)
    (Ω₀ : Matrix.specialOrthogonalGroup (Fin p) ℝ) :
    soHaarAvg p (fun Ω ↦ f (Ω₀ * Ω)) = soHaarAvg p f := by
  rw [soHaarAvg_def, soHaarAvg_def]
  congr 1
  rw [← MeasureTheory.integral_indicator (measurableSet_soSet p),
    ← MeasureTheory.integral_indicator (measurableSet_soSet p)]
  let F : Matrix.orthogonalGroup (Fin p) ℝ → ℝ :=
    Set.indicator (soSet p) (Function.extend (@soToOrthogonalGroup p) f (fun _ ↦ 0))
  have hshift :
      Set.indicator (soSet p)
          (Function.extend (@soToOrthogonalGroup p) (fun Ω ↦ f (Ω₀ * Ω)) (fun _ ↦ 0)) =
        fun g ↦ F (soToOrthogonalGroup Ω₀ * g) := by
    ext g
    dsimp only [F]
    by_cases hg : g ∈ soSet p
    · have hg' : soToOrthogonalGroup Ω₀ * g ∈ soSet p := (coe_mul_left_mem_soSet Ω₀ g).mpr hg
      rw [Set.indicator_of_mem hg, Set.indicator_of_mem hg']
      rw [soSet_def] at hg
      let Ω : Matrix.specialOrthogonalGroup (Fin p) ℝ := ⟨g.1, hg⟩
      have hg_eq : g = soToOrthogonalGroup Ω := rfl
      have hmul_eq : soToOrthogonalGroup Ω₀ * soToOrthogonalGroup Ω =
          soToOrthogonalGroup (Ω₀ * Ω) := rfl
      rw [hg_eq, soToOrthogonalGroup_injective.extend_apply, hmul_eq,
        soToOrthogonalGroup_injective.extend_apply]
    · have hg' : soToOrthogonalGroup Ω₀ * g ∉ soSet p := by
        simpa [coe_mul_left_mem_soSet Ω₀ g] using hg
      rw [Set.indicator_of_notMem hg, Set.indicator_of_notMem hg']
  change (∫ g, _ ∂TauCeti.orthogonalGroupMeasure p) = ∫ g, F g ∂TauCeti.orthogonalGroupMeasure p
  rw [hshift]
  exact MeasureTheory.integral_mul_left_eq_self (μ := TauCeti.orthogonalGroupMeasure p) F
    (soToOrthogonalGroup Ω₀)

/-- Right invariance of `soHaarAvg` under `Ω ↦ Ω * Ω₀` for `Ω₀ ∈ SO(p)` (`main.tex:1055`),
deduced from unimodularity of the compact orthogonal group `O(p)`. -/
theorem soHaarAvg_mul_right (p : ℕ) (f : Matrix.specialOrthogonalGroup (Fin p) ℝ → ℝ)
    (Ω₀ : Matrix.specialOrthogonalGroup (Fin p) ℝ) :
    soHaarAvg p (fun Ω ↦ f (Ω * Ω₀)) = soHaarAvg p f := by
  have : (TauCeti.orthogonalGroupMeasure p).IsMulRightInvariant :=
    MeasureTheory.Measure.isMulRightInvariant_of_isHaarMeasure_of_isFiniteMeasure
      (TauCeti.orthogonalGroupMeasure p)
  rw [soHaarAvg_def, soHaarAvg_def]
  congr 1
  rw [← MeasureTheory.integral_indicator (measurableSet_soSet p),
    ← MeasureTheory.integral_indicator (measurableSet_soSet p)]
  let F : Matrix.orthogonalGroup (Fin p) ℝ → ℝ :=
    Set.indicator (soSet p) (Function.extend (@soToOrthogonalGroup p) f (fun _ ↦ 0))
  have hshift :
      Set.indicator (soSet p)
          (Function.extend (@soToOrthogonalGroup p) (fun Ω ↦ f (Ω * Ω₀)) (fun _ ↦ 0)) =
        fun g ↦ F (g * soToOrthogonalGroup Ω₀) := by
    ext g
    dsimp only [F]
    by_cases hg : g ∈ soSet p
    · have hg' : g * soToOrthogonalGroup Ω₀ ∈ soSet p := (coe_mul_right_mem_soSet Ω₀ g).mpr hg
      rw [Set.indicator_of_mem hg, Set.indicator_of_mem hg']
      rw [soSet_def] at hg
      let Ω : Matrix.specialOrthogonalGroup (Fin p) ℝ := ⟨g.1, hg⟩
      have hg_eq : g = soToOrthogonalGroup Ω := rfl
      have hmul_eq : soToOrthogonalGroup Ω * soToOrthogonalGroup Ω₀ =
          soToOrthogonalGroup (Ω * Ω₀) := rfl
      rw [hg_eq, soToOrthogonalGroup_injective.extend_apply, hmul_eq,
        soToOrthogonalGroup_injective.extend_apply]
    · have hg' : g * soToOrthogonalGroup Ω₀ ∉ soSet p := by
        simpa [coe_mul_right_mem_soSet Ω₀ g] using hg
      rw [Set.indicator_of_notMem hg, Set.indicator_of_notMem hg']
  change (∫ g, _ ∂TauCeti.orthogonalGroupMeasure p) = ∫ g, F g ∂TauCeti.orthogonalGroupMeasure p
  rw [hshift]
  exact MeasureTheory.integral_mul_right_eq_self (μ := TauCeti.orthogonalGroupMeasure p) F
    (soToOrthogonalGroup Ω₀)

/-- `SO(p)` invariance of the Haar-smeared density `\tilde{\rho}_{inv}(\Omega_0 \{v\}) =
\tilde{\rho}_{inv}(\{v\})` (`main.tex:1042`). -/
theorem soHaarAvg_orbit_invariance {N p : ℕ}
    (Φ : (Fin p → EuclideanSpace ℝ (Fin N)) → ℝ)
    (Ω₀ : Matrix.specialOrthogonalGroup (Fin p) ℝ) (v : Fin p → EuclideanSpace ℝ (Fin N)) :
    soHaarAvg p (fun Ω ↦ Φ (soAction Ω (soAction Ω₀ v))) =
      soHaarAvg p (fun Ω ↦ Φ (soAction Ω v)) := by
  have heq : (fun Ω : Matrix.specialOrthogonalGroup (Fin p) ℝ ↦ Φ (soAction Ω (soAction Ω₀ v))) =
      fun Ω ↦ Φ (soAction (Ω * Ω₀) v) := by
    ext Ω
    rw [soAction_mul]
  rw [heq]
  exact soHaarAvg_mul_right p (fun Ω ↦ Φ (soAction Ω v)) Ω₀

/-- Orbit representative reduction (`eq:rho-inv-mid`, `main.tex:1054–1056`): if
`v = soAction Ω₀ v₀` with `v₀` gauge-fixed (`IsStrictTriangularGauge v₀`), the Haar average over
`v` equals that over `v₀` (and `orbitFpDet G v₀ = fpDet G v₀` by `orbitFpDet_eq_fpDet`). -/
theorem soHaarAvg_orbit_representative {N p : ℕ}
    (Φ : (Fin p → EuclideanSpace ℝ (Fin N)) → ℝ)
    {Ω₀ : Matrix.specialOrthogonalGroup (Fin p) ℝ}
    {v v₀ : Fin p → EuclideanSpace ℝ (Fin N)} (hv : v = soAction Ω₀ v₀) :
    soHaarAvg p (fun Ω ↦ Φ (soAction Ω v)) = soHaarAvg p (fun Ω ↦ Φ (soAction Ω v₀)) := by
  rw [hv]
  exact soHaarAvg_orbit_invariance Φ Ω₀ v₀

/-- Finite-`N` signed eigenvector-norm distribution `\tilde{ρ}(ν)` (`eq:analSignedRho`,
`main.tex:1136–1139`): `-normDensityPrefactor N p α ν * Z_⊥(ν^2, N)`. -/
def signedNormDensity (N p : ℕ) (α ν : ℝ) : ℝ :=
  -(normDensityPrefactor N p α ν) *
    transPartitionFn p (N - p) (ν ^ (2 * (p - 2)) / (4 * α * (p.factorial : ℝ)))

theorem signedNormDensity_def (N p : ℕ) (α ν : ℝ) :
    signedNormDensity N p α ν =
      -(normDensityPrefactor N p α ν) *
        transPartitionFn p (N - p) (ν ^ (2 * (p - 2)) / (4 * α * (p.factorial : ℝ))) := by rfl

/-- Closed-form identity matching `signedNormDensity` with `eq:analSignedRho`
(`main.tex:1096, 1136–1139`), expanding `|SO(p)|_θ = 2^{p-1} π^{p(p+1)/4} / ∏_{k=1}^p Γ(k/2)`
and `S_{N-i} = 2 π^{(N - i + 1) / 2} / Γ((N - i + 1) / 2)`. -/
theorem signedNormDensity_eq_analSignedRho {N p : ℕ} (hp : 1 ≤ p) (α ν : ℝ) :
    signedNormDensity N p α ν =
      -((∏ i ∈ Finset.Icc 1 p,
          2 * Real.pi ^ ((((N - i : ℕ) : ℝ) + 1) / 2) /
            Real.Gamma ((((N - i : ℕ) : ℝ) + 1) / 2)) /
        (2 ^ (p - 1) * Real.pi ^ ((p : ℝ) * ((p : ℝ) + 1) / 4) /
          ∏ k ∈ Finset.Icc 1 p, Real.Gamma ((k : ℝ) / 2))) *
        ((p : ℝ) - 2) *
        ((α * (p.factorial : ℝ) / Real.pi) ^ (((p * (N - p) + 1 : ℕ) : ℝ) / 2)) *
        ν ^ (-((p * (p - 1) * (N - p) : ℕ) : ℝ) - ((p ^ 2 - 1 : ℕ) : ℝ) +
          ((p * (N - 1) : ℕ) : ℝ)) *
        Real.exp (-(α * (p.factorial : ℝ)) / ν ^ (2 * (p - 2))) *
        transPartitionFn p (N - p) (ν ^ (2 * (p - 2)) / (4 * α * (p.factorial : ℝ))) := by
  have hs : ∀ i ∈ Finset.Icc 1 p, TauCeti.roundSphereVolume (N - i) =
      2 * Real.pi ^ ((((N - i : ℕ) : ℝ) + 1) / 2) /
        Real.Gamma ((((N - i : ℕ) : ℝ) + 1) / 2) := fun i _ ↦
    TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma (N - i)
  rw [signedNormDensity_def, normDensityPrefactor_def, specialOrthogonalGroupVolume_eq_formula hp,
    Finset.prod_congr rfl hs]
  ring

/-- Bruhat-chart oriented-Grassmannian representation of `signedNormDensity` (`1 ≤ p ≤ N`),
replacing `(∏_{i=1}^p S_{N-i}) / |SO(p)|` by
`2 * ∫ X : Matrix (Fin p) (Fin (N - p)) ℝ, ((1 + X * Xᵀ).det) ^ (-N / 2)` via
`two_mul_grassmannChartVolume_eq`. -/
theorem signedNormDensity_eq_bruhatChart {N p : ℕ} (hp : 1 ≤ p) (hpN : p ≤ N) (α ν : ℝ) :
    signedNormDensity N p α ν =
      -(2 * ∫ X : Matrix (Fin p) (Fin (N - p)) ℝ,
          ((1 + X * Xᵀ).det) ^ (-((N : ℝ) / 2))) *
        ((p : ℝ) - 2) *
        ((α * (p.factorial : ℝ) / Real.pi) ^ (((p * (N - p) + 1 : ℕ) : ℝ) / 2)) *
        ν ^ (-((p * (p - 1) * (N - p) : ℕ) : ℝ) - ((p ^ 2 - 1 : ℕ) : ℝ) +
          ((p * (N - 1) : ℕ) : ℝ)) *
        Real.exp (-(α * (p.factorial : ℝ)) / ν ^ (2 * (p - 2))) *
        transPartitionFn p (N - p) (ν ^ (2 * (p - 2)) / (4 * α * (p.factorial : ℝ))) := by
  rw [signedNormDensity_def, normDensityPrefactor_def,
    ← two_mul_grassmannChartVolume_eq hp hpN]
  ring

/-- Exact finite-`N` signed norm density at `p = 3, N = 4, α = 1`. -/
theorem signedNormDensity_p3_N4 (ν : ℝ) :
    signedNormDensity 4 3 1 ν = -(normDensityPrefactor 4 3 1 ν) := by
  rw [signedNormDensity_def, transPartitionFn_p3_N4]; ring

/-- Exact finite-`N` signed norm density at `p = 3, N = 5, α = 1`. -/
theorem signedNormDensity_p3_N5 (ν : ℝ) :
    signedNormDensity 5 3 1 ν =
      -(normDensityPrefactor 5 3 1 ν) * (1 - (1 / 2) * ν ^ 2 + (5 / 48) * ν ^ 4) := by
  rw [signedNormDensity_def, transPartitionFn_p3_N5]

/-- Exact (Erratum 2 repaired) finite-`N` signed norm density at `p = 3, N = 6, α = 1`. -/
theorem signedNormDensity_p3_N6 (ν : ℝ) :
    signedNormDensity 6 3 1 ν =
      -(normDensityPrefactor 6 3 1 ν) *
        (1 - (3 / 2) * ν ^ 2 + (13 / 16) * ν ^ 4 - (5 / 36) * ν ^ 6 + (5 / 1152) * ν ^ 8) := by
  rw [signedNormDensity_def, transPartitionFn_p3_N6]

/-- Exact finite-`N` signed norm density at `p = 3, N = 7, α = 1`. -/
theorem signedNormDensity_p3_N7 (ν : ℝ) :
    signedNormDensity 7 3 1 ν =
      -(normDensityPrefactor 7 3 1 ν) *
        (1 - 3 * ν ^ 2 + (27 / 8) * ν ^ 4 - (79 / 48) * ν ^ 6 + (85 / 256) * ν ^ 8 -
          (25 / 1152) * ν ^ 10 + (5 / 13824) * ν ^ 12) := by
  rw [signedNormDensity_def, transPartitionFn_p3_N7]

/-- Exact finite-`N` signed norm density at `p = 4, N = 5, α = 1`. -/
theorem signedNormDensity_p4_N5 (ν : ℝ) :
    signedNormDensity 5 4 1 ν = -(normDensityPrefactor 5 4 1 ν) := by
  rw [signedNormDensity_def, transPartitionFn_p4_N5]; ring

/-- Exact finite-`N` signed norm density at `p = 4, N = 6, α = 1`. -/
theorem signedNormDensity_p4_N6 (ν : ℝ) :
    signedNormDensity 6 4 1 ν =
      -(normDensityPrefactor 6 4 1 ν) *
        (1 - (1 / 4) * ν ^ 4 + (3 / 128) * ν ^ 8 - (5 / 9216) * ν ^ 12 +
          (5 / 589824) * ν ^ 16) := by
  rw [signedNormDensity_def, transPartitionFn_p4_N6]

/-- Exact finite-`N` signed norm density at `p = 4, N = 7, α = 1`. -/
theorem signedNormDensity_p4_N7 (ν : ℝ) :
    signedNormDensity 7 4 1 ν =
      -(normDensityPrefactor 7 4 1 ν) *
        (1 - (3 / 4) * ν ^ 4 + (27 / 128) * ν ^ 8 - (79 / 3072) * ν ^ 12 +
          (85 / 65536) * ν ^ 16 - (25 / 1179648) * ν ^ 20 + (5 / 56623104) * ν ^ 24) := by
  rw [signedNormDensity_def, transPartitionFn_p4_N7]

/-- Propagation of **Erratum 2 (`main.tex:994`)** into the `(p = 3, N = 6, α = 1)` signed norm
density `signedNormDensity 6 3 1 ν`: for every `ν > 0`, `signedNormDensity 6 3 1 ν` differs from
evaluating `eq:analSignedRho` with the printed `-6/36 ν^6` coefficient. -/
theorem erratum2_signedNormDensity_p3_N6_ne_printed {ν : ℝ} (hν : 0 < ν) :
    signedNormDensity 6 3 1 ν ≠
      -(normDensityPrefactor 6 3 1 ν) *
        (1 - (3 / 2) * ν ^ 2 + (13 / 16) * ν ^ 4 - (6 / 36) * ν ^ 6 +
          (5 / 1152) * ν ^ 8) := by
  rw [signedNormDensity_def]
  have hpref : (normDensityPrefactor 6 3 1 ν) ≠ 0 :=
    (normDensityPrefactor_pos 6 (by omega) one_pos hν).ne'
  intro heq
  have hneg : -(normDensityPrefactor 6 3 1 ν) ≠ 0 := neg_ne_zero.mpr hpref
  exact erratum2_p3_N6_ne_printed hν.ne' (mul_left_cancel₀ hneg heq)

/-- At `p = 3, N = 4, α = 1` (`Z_⊥ = 1`), the signed norm density `signedNormDensity 4 3 1 ν` is
strictly negative for all `ν > 0`. -/
theorem signedNormDensity_p3_N4_neg {ν : ℝ} (hν : 0 < ν) : signedNormDensity 4 3 1 ν < 0 := by
  rw [signedNormDensity_p3_N4]
  exact neg_lt_zero.mpr (normDensityPrefactor_pos 4 (by omega) one_pos hν)

/-! ### 3. Section 8.2: Genuine Bare and Norm Distributions -/

/-- Rescaled genuine bare eigenvector density `ρ({v})` (`eq:nrhovbare`, `main.tex:1572`),
carrying `|Δ|` per **Erratum 3** (`main.tex:1554`) and overall `+1` sign. -/
def genuineBareDensity (N p : ℕ) (α ν Δ ZPerp : ℝ) : ℝ :=
  ((p : ℝ) - 2) * |Δ| *
    ((α * (p.factorial : ℝ) / Real.pi) ^ (((p * (N - p) + 1 : ℕ) : ℝ) / 2)) *
    ν ^ (-((p * (p - 1) * (N - p) : ℕ) : ℝ) - ((p ^ 2 - 1 : ℕ) : ℝ)) *
    Real.exp (-(α * (p.factorial : ℝ)) / ν ^ (2 * (p - 2))) * ZPerp

theorem genuineBareDensity_def (N p : ℕ) (α ν Δ ZPerp : ℝ) :
    genuineBareDensity N p α ν Δ ZPerp =
      ((p : ℝ) - 2) * |Δ| *
        ((α * (p.factorial : ℝ) / Real.pi) ^ (((p * (N - p) + 1 : ℕ) : ℝ) / 2)) *
        ν ^ (-((p * (p - 1) * (N - p) : ℕ) : ℝ) - ((p ^ 2 - 1 : ℕ) : ℝ)) *
        Real.exp (-(α * (p.factorial : ℝ)) / ν ^ (2 * (p - 2))) * ZPerp := by rfl

/-- Finite-`N` genuine eigenvector-norm distribution `ρ(ν)` (`eq:nrhovzperp`,
`main.tex:1604–1605`) evaluated at transverse genuine partition function `ZPerp`. -/
def genuineNormDensity (N p : ℕ) (α ν ZPerp : ℝ) : ℝ :=
  normDensityPrefactor N p α ν * ZPerp

theorem genuineNormDensity_def (N p : ℕ) (α ν ZPerp : ℝ) :
    genuineNormDensity N p α ν ZPerp = normDensityPrefactor N p α ν * ZPerp := by rfl

/-- Exact sign/modulus comparison between `genuineBareDensity` and `signedBareDensityRescaled`:
`genuineBareDensity` carries `+ |Δ|` whereas `signedBareDensityRescaled` carries `- Δ`
(reflecting Erratum 3 at `main.tex:1554`). -/
theorem genuineBareDensity_eq_neg_signed_of_nonpos {N p : ℕ} (α ν : ℝ) {Δ : ℝ} (hΔ : Δ ≤ 0)
    (ZPerp : ℝ) :
    genuineBareDensity N p α ν Δ ZPerp = signedBareDensityRescaled N p α ν Δ ZPerp := by
  rw [genuineBareDensity_def, signedBareDensityRescaled_def, abs_of_nonpos hΔ]
  ring

/-- Structural identity (`main.tex:1609`): `signedNormDensity N p α ν` equals
`-genuineNormDensity N p α ν Z_⊥^{signed}` for the exact four-fermion `Z_⊥`. -/
theorem signedNormDensity_eq_neg_genuineNormDensity (N p : ℕ) (α ν : ℝ) :
    signedNormDensity N p α ν =
      -genuineNormDensity N p α ν
        (transPartitionFn p (N - p) (ν ^ (2 * (p - 2)) / (4 * α * (p.factorial : ℝ)))) := by
  rw [signedNormDensity_def, genuineNormDensity_def]
  ring

/-- Non-negativity of `genuineNormDensity` whenever `ZPerp ≥ 0` (`p ≥ 3, α > 0, ν > 0`). -/
theorem genuineNormDensity_nonneg {N p : ℕ} (hp : 3 ≤ p) {α ν ZPerp : ℝ} (hα : 0 < α)
    (hν : 0 < ν) (hZ : 0 ≤ ZPerp) :
    0 ≤ genuineNormDensity N p α ν ZPerp :=
  mul_nonneg (normDensityPrefactor_pos N hp hα hν).le hZ

/-! ### 4. Section 8.4 & Section 9: Large-`N` Rate, Injective-Norm Bound, Markov, Universality -/

/-- Master large-`N` saddle-point rate theorem (`eq:nrhofinal`, `eq:nh`, `eq:nhb`,
`main.tex:1790–1828`): combining the half-supersymmetry limit of `genuineEffAction`
(`tendsto_genuineEffAction_half_susy`) with `genuineNormDensity` yields the universal rate
`(universalRateC p (4 ξ)).re`, negative below `spectralEdge p` and positive above it. -/
theorem tendsto_genuineNormDensity_rate {p : ℕ} (hp : 3 ≤ p) {α νtilde : ℝ}
    (hα : 0 < α) (hν : 0 < νtilde) :
    let ξ := νtilde ^ (2 * (p - 2)) / (2 * α * (p : ℝ) * ((p - 2).factorial : ℝ))
    let x := 4 * ξ
    (∀ N : ℕ, 0 < N →
      Tendsto
        (fun r : ℝ × ℝ ↦
          (genuineEffAction N p ξ r.1 r.2 (bosonQB1Reg ξ r.1) (bosonQB2Reg ξ r.1)
              (bosonQB3Reg ξ r.1) (fermiSaddleReg 0 ξ r.2) (fermiSaddleReg 1 ξ r.2) -
            genuineEffActionZero N p) / ((N : ℂ) * (p : ℂ)))
        (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 (((signedEffAction ξ (signedSaddle ξ)).re : ℝ) : ℂ))) ∧
      Tendsto
        (fun N : ℕ ↦
          Real.log (genuineNormDensity N p α
            (νtilde / (N : ℝ) ^ (1 / (2 * ((p : ℝ) - 2))))
            (Real.exp ((N : ℝ) * (p : ℝ) * (signedEffAction ξ (signedSaddle ξ)).re))) /
            ((N : ℝ) * (p : ℝ)))
        atTop (𝓝 (universalRateC p x).re) ∧
      (x < spectralEdge p → (universalRateC p x).re < 0) ∧
      (spectralEdge p < x → 0 < (universalRateC p x).re) := by
  intro ξ x
  have hξ : 0 < ξ := by
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
    have hfac_pos : 0 < ((p - 2).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_pos (p - 2)
    dsimp [ξ]
    positivity
  have hx_pos : 0 < x := by dsimp [x]; positivity
  refine ⟨fun N hN ↦ tendsto_genuineEffAction_half_susy hN (by omega) hξ, ?_,
    fun hx ↦ universalRateC_re_neg_of_lt_spectralEdge hp hx_pos hx,
    fun hx ↦ universalRateC_re_pos_of_spectralEdge_lt hp hx⟩
  simpa [genuineNormDensity_def] using tendsto_genuine_rate_eq_universalRateC_re hp hα hν

/-- Deterministic edge injective-norm upper bound (`main.tex:1870, 1879`): for `3 ≤ p`, `α > 0`,
`0 < N`, and nonzero `T : AntisymTensor N p`, if every nonzero solution `v` of
`eigenResidual T v = 0` with common norm `ν` satisfies `edgeNormPow p α N ≤ ν ^ (2 * (p - 2))`,
then `injectiveNorm T ≤ edgeInjectiveBound p α N`. -/
theorem injectiveNorm_le_edgeInjectiveBound_of_forall_norm_ge {N p : ℕ} (hp : 3 ≤ p)
    (hN : 0 < N) {α : ℝ} (hα : 0 < α) {T : AntisymTensor N p} (hT : T ≠ 0)
    (hmin : ∀ (ν : ℝ) (v : Fin p → EuclideanSpace ℝ (Fin N)),
      0 < ν → eigenResidual T v = 0 → (∀ i, ‖v i‖ = ν) →
        edgeNormPow p α N ≤ ν ^ (2 * (p - 2))) :
    injectiveNorm T ≤ edgeInjectiveBound p α N := by
  have hp1 : 1 ≤ p := by omega
  have hE_pos : 0 < edgeNormPow p α N := by
    rw [edgeNormPow_def]
    exact mul_pos (spectralEdge_pos hp) (criticalNormPow_pos hp1 hN hα)
  have hN1 : 1 ≤ N := hN
  have hT_pos : 0 < injectiveNorm T := (injectiveNorm_pos_iff hp1 T).mpr hT
  obtain ⟨w₀, hw₀_norm, hw₀_eq⟩ := exists_attains_injectiveNorm hN1 T
  have hw₀_eig := isUnitEigenpair_of_attains_injectiveNorm hp1 hw₀_norm hw₀_eq
  obtain ⟨hν₀_pos, hv₀_res, hv₀_norm, hM_eq⟩ :=
    eigenResidual_eq_zero_of_isUnitEigenpair hp hw₀_eig hT_pos
  set ν₀ : ℝ := injectiveNorm T ^ (-(1 : ℝ) / ((p : ℝ) - 2))
  have hle_pow : edgeNormPow p α N ≤ (ν₀ ^ (p - 2)) ^ 2 := by
    rw [← pow_mul, mul_comm (p - 2) 2]
    exact hmin ν₀ (ν₀ • w₀) hν₀_pos hv₀_res hv₀_norm
  have hνp_pos : 0 < ν₀ ^ (p - 2) := pow_pos hν₀_pos (p - 2)
  have hE_sqrt : Real.sqrt (edgeNormPow p α N) ≤ ν₀ ^ (p - 2) := by
    rw [← Real.sqrt_sq hνp_pos.le]
    exact Real.sqrt_le_sqrt hle_pow
  have hinv_le : (ν₀ ^ (p - 2))⁻¹ ≤ (Real.sqrt (edgeNormPow p α N))⁻¹ :=
    inv_anti₀ (Real.sqrt_pos.mpr hE_pos) hE_sqrt
  have hedge_eq : edgeInjectiveBound p α N = (Real.sqrt (edgeNormPow p α N))⁻¹ := by
    rw [edgeInjectiveBound_def, neg_div, Real.rpow_neg hE_pos.le, ← Real.sqrt_eq_rpow]
  rw [hM_eq, hedge_eq]
  exact hinv_le

/-- Markov tail inequality on `tensorGaussianMeasure N p α` (`main.tex:1881–1889`): for any
nonnegative integrable counting function `countSmall : AntisymTensor N p → ℝ` that is at least `1`
whenever `edgeInjectiveBound p α N < injectiveNorm T`, the probability of exceeding
`edgeInjectiveBound p α N` is at most the expected count `∫ T, countSmall T ∂tensorGaussianMeasure`.
Together with exponential decay of `countSmall` below the spectral edge
(`universalRateC_re_neg_of_lt_spectralEdge`), this suppresses large-`N` tail violations. -/
theorem measure_edgeInjectiveBound_lt_le_integral (N p : ℕ) (α : ℝ)
    {countSmall : AntisymTensor N p → ℝ}
    (hnn : ∀ T, 0 ≤ countSmall T)
    (hint : @MeasureTheory.Integrable _ _ _ _
      (antisymTensorMeasurableSpace N p) countSmall (tensorGaussianMeasure N p α))
    (hbound : ∀ T, edgeInjectiveBound p α N < injectiveNorm T → 1 ≤ countSmall T) :
    @MeasureTheory.Measure.real (AntisymTensor N p) (antisymTensorMeasurableSpace N p)
        (tensorGaussianMeasure N p α) {T | edgeInjectiveBound p α N < injectiveNorm T} ≤
      @MeasureTheory.integral (AntisymTensor N p) ℝ _ _ (antisymTensorMeasurableSpace N p)
        (tensorGaussianMeasure N p α) countSmall := by
  let _ : MeasurableSpace (AntisymTensor N p) := antisymTensorMeasurableSpace N p
  let μ := tensorGaussianMeasure N p α
  have : IsProbabilityMeasure μ := isProbabilityMeasure_tensorGaussianMeasure N p α
  have hmarkov := MeasureTheory.mul_meas_ge_le_integral_of_nonneg (μ := μ)
    (Filter.Eventually.of_forall hnn) hint 1
  rw [one_mul] at hmarkov
  have hsub : {T : AntisymTensor N p | edgeInjectiveBound p α N < injectiveNorm T} ⊆
      {T : AntisymTensor N p | 1 ≤ countSmall T} := fun T hT ↦ hbound T hT
  exact (MeasureTheory.measureReal_mono hsub).trans hmarkov

/-- **Section 9 Universality & Edge Scaling Summary** (`arXiv:2510.20398v1`, §§8.4, 9):
unites the `p = 3` edge bracket `0.9712 < x^edge_3 < 0.9713`, the asymptotic injective-norm
scaling `2 √((p - 1) / (x^edge_p N^{p - 1}))`, and exact coincidence with `universalRate p x`
across real symmetric (`B = 1`), complex independent (`B = 2 p`), and `p = 3` complex symmetric
(`B = 2`) random tensor ensembles. -/
theorem universality_summary {p : ℕ} (hp : 3 ≤ p) {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    ((9712 / 10000 : ℝ) < spectralEdge 3 ∧ spectralEdge 3 < (9713 / 10000 : ℝ)) ∧
      Tendsto
        (fun N : ℕ ↦ (N : ℝ) ^ (((p : ℝ) - 2) / 2) *
          (edgeInjectiveBound p ((Nat.choose N p : ℝ) / 2) N -
            2 * Real.sqrt (((p : ℝ) - 1) / (spectralEdge p * (N : ℝ) ^ (p - 1)))))
        atTop (𝓝 0) ∧
      realSymRate p (-realSymThreshold p / Real.sqrt x) = universalRate p x ∧
      complexIndepRate p (((p : ℝ) / (4 * ((p : ℝ) - 1))) * x) = 2 * universalRate p x ∧
      complexSymRate (x / 4) (complexSymL (x / 4)) = 2 * universalRate 3 x :=
  ⟨spectralEdge_three_bounds, tendsto_edgeInjectiveBound_asymptotic hp,
    realSymRate_eq_universalRate hp hx0 hx1,
    complexIndepRate_eq_two_mul_universalRate hp hx0 hx1,
    complexSymRate_eq_two_mul_universalRate_three hx0 hx1⟩

/-- **Erratum 4 (`arXiv:2510.20398v1`, `main.tex:1739`, `eq:QFabove`)**: for every `ξ > 1 / 4`,
under `s₁ = +1` (`κ = 0`), `s₂ = -1` (`κ = 1`), and the negative-real square-root branch cut
(`main.tex:1731`), `fermiSaddleReg 0 ξ ε̃` does not converge to `(1 + i √(4 ξ - 1)) / (2 ξ)` and
`fermiSaddleReg 1 ξ ε̃` does not converge to `(1 - i √(4 ξ - 1)) / (2 ξ)` as `ε̃ → 0⁺`; the
printed `Q^F_1, Q^F_2` labels in `eq:QFabove` are swapped. -/
theorem erratum4_qfAbove_ne_printed {ξ : ℝ} (hξ : 1 / 4 < ξ) :
    ¬ Tendsto (fun epsTilde : ℝ ↦ fermiSaddleReg 0 ξ epsTilde) (𝓝[>] 0)
        (𝓝 ((1 + Complex.I * (Real.sqrt (4 * ξ - 1) : ℂ)) / (2 * (ξ : ℂ)))) ∧
      ¬ Tendsto (fun epsTilde : ℝ ↦ fermiSaddleReg 1 ξ epsTilde) (𝓝[>] 0)
        (𝓝 ((1 - Complex.I * (Real.sqrt (4 * ξ - 1) : ℂ)) / (2 * (ξ : ℂ)))) := by
  have hξ0 : (ξ : ℝ) ≠ 0 := by linarith
  have hsq : 0 < Real.sqrt (4 * ξ - 1) := Real.sqrt_pos.mpr (by linarith)
  have hc : (2 * (ξ : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hξ0)
  constructor
  · intro hbad
    have heq := tendsto_nhds_unique (tendsto_fermiSaddleReg_supercritical 0 hξ) hbad
    simp only [↓reduceIte] at heq
    have hmul := congrArg (fun z : ℂ ↦ (z * (2 * (ξ : ℂ))).im) heq
    simp only [div_mul_cancel₀ _ hc, Complex.add_im, Complex.sub_im, Complex.one_im,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, one_mul, zero_sub, zero_add] at hmul
    linarith
  · intro hbad
    have hne : (1 : Fin 2) ≠ 0 := by decide
    have heq := tendsto_nhds_unique (tendsto_fermiSaddleReg_supercritical 1 hξ) hbad
    simp only [hne, ↓reduceIte] at heq
    have hmul := congrArg (fun z : ℂ ↦ (z * (2 * (ξ : ℂ))).im) heq
    simp only [div_mul_cancel₀ _ hc, Complex.add_im, Complex.sub_im, Complex.one_im,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, one_mul, zero_sub, zero_add] at hmul
    linarith

/-- Concrete Erratum 4 counterexample at `ξ = 1 / 2`: `fermiSaddleReg 0 (1 / 2) ε̃ → 1 - i` and
`fermiSaddleReg 1 (1 / 2) ε̃ → 1 + i`, rather than `1 + i` and `1 - i`. -/
theorem erratum4_qfAbove_half_counterexample :
    Tendsto (fun epsTilde : ℝ ↦ fermiSaddleReg 0 (1 / 2) epsTilde) (𝓝[>] 0) (𝓝 (1 - Complex.I)) ∧
      Tendsto (fun epsTilde : ℝ ↦ fermiSaddleReg 1 (1 / 2) epsTilde) (𝓝[>] 0)
        (𝓝 (1 + Complex.I)) ∧
      ¬ Tendsto (fun epsTilde : ℝ ↦ fermiSaddleReg 0 (1 / 2) epsTilde) (𝓝[>] 0)
        (𝓝 (1 + Complex.I)) ∧
      ¬ Tendsto (fun epsTilde : ℝ ↦ fermiSaddleReg 1 (1 / 2) epsTilde) (𝓝[>] 0)
        (𝓝 (1 - Complex.I)) := by
  have hξ : (1 / 4 : ℝ) < 1 / 2 := by norm_num
  have h0 := tendsto_fermiSaddleReg_supercritical 0 hξ
  have h1 := tendsto_fermiSaddleReg_supercritical 1 hξ
  have hne : (1 : Fin 2) ≠ 0 := by decide
  have hsq : Real.sqrt (4 * (1 / 2 : ℝ) - 1) = 1 := by norm_num
  have hdiv0 : (1 - Complex.I * ((Real.sqrt (4 * (1 / 2 : ℝ) - 1) : ℝ) : ℂ)) /
      (2 * ((1 / 2 : ℝ) : ℂ)) = 1 - Complex.I := by
    rw [hsq]; push_cast; ring
  have hdiv1 : (1 + Complex.I * ((Real.sqrt (4 * (1 / 2 : ℝ) - 1) : ℝ) : ℂ)) /
      (2 * ((1 / 2 : ℝ) : ℂ)) = 1 + Complex.I := by
    rw [hsq]; push_cast; ring
  simp only [↓reduceIte, hdiv0] at h0
  simp only [hne, ↓reduceIte, hdiv1] at h1
  obtain ⟨hn0, hn1⟩ := erratum4_qfAbove_ne_printed hξ
  rw [hdiv1] at hn0
  rw [hdiv0] at hn1
  exact ⟨h0, h1, hn0, hn1⟩

/-! ### 5. Joint Intended-Domain Non-Vacuity Witness -/

/-- Joint intended-domain non-vacuity witness on `detTensor3` / `stdFrame3` (`N = p = 3`) and
`stdFrame3In4` (`N = 4, p = 3`): verifies non-degeneracy of the unit eigenpair, injective norm `1`,
Kac–Rice Jacobian `4` and Faddeev–Popov determinant `-1`, unit-variance Gaussian tensor second
moment, positivity of `normDensityPrefactor`, exact values of `signedNormDensity 4 3 1 1` and
`genuineNormDensity 4 3 1 1 1`, Erratum 2 at `(N = 6, p = 3)`, and the spectral edge. -/
theorem detTensor3_signedAndGenuine_witness :
    detTensor3 ≠ 0 ∧ IsUnitEigenpair detTensor3 1 stdFrame3 ∧ injectiveNorm detTensor3 = 1 ∧
      (fderiv ℝ (gaugeResidualE detTensor3 (linearGauge (le_refl 3) 1))
        (frameEuclideanEquiv 3 3 stdFrame3)).det = 4 ∧
      fpDet (linearGauge (le_refl 3) 1) stdFrame3 = -1 ∧
      (@MeasureTheory.integral (AntisymTensor 3 3) ℝ _ _ (antisymTensorMeasurableSpace 3 3)
          (tensorGaussianMeasure 3 3 ((Nat.choose 3 3 : ℝ) / 2))
          (fun T ↦ ∑ f : Fin 3 → Fin 3, (T (fun k ↦ EuclideanSpace.single (f k) 1)) ^ 2) = 1) ∧
      0 < normDensityPrefactor 4 3 1 1 ∧
      signedNormDensity 4 3 1 1 = -(normDensityPrefactor 4 3 1 1) ∧
      genuineNormDensity 4 3 1 1 1 = normDensityPrefactor 4 3 1 1 ∧
      signedNormDensity 4 3 1 1 = -genuineNormDensity 4 3 1 1
        (transPartitionFn 3 (4 - 3) (1 ^ (2 * (3 - 2)) / (4 * 1 * (Nat.factorial 3 : ℝ)))) ∧
      transPartitionFn 3 (6 - 3) (1 ^ (2 * (3 - 2)) / (4 * 1 * (Nat.factorial 3 : ℝ))) =
        205 / 1152 ∧
      ((9712 / 10000 : ℝ) < spectralEdge 3 ∧ spectralEdge 3 < (9713 / 10000 : ℝ)) := by
  have hdet := detTensor3_unitEigenpair_and_injectiveNorm
  have hkr := detTensor3_kacRice_nondegenerate
  have hsm :
      (@MeasureTheory.integral (AntisymTensor 3 3) ℝ _ _ (antisymTensorMeasurableSpace 3 3)
          (tensorGaussianMeasure 3 3 ((Nat.choose 3 3 : ℝ) / 2))
          (fun T ↦ ∑ f : Fin 3 → Fin 3, (T (fun k ↦ EuclideanSpace.single (f k) 1)) ^ 2) = 1) :=
    tensorGaussianMeasure_unitVar_secondMoment (by decide : 3 ≤ 3)
  refine ⟨hdet.1, hdet.2.1, hdet.2.2.2, hkr.2.2.2.1, hkr.2.2.2.2, hsm,
    normDensityPrefactor_pos 4 (by omega) one_pos one_pos,
    signedNormDensity_p3_N4 1, by simp [genuineNormDensity_def], ?_, ?_,
    spectralEdge_three_bounds⟩
  · rw [signedNormDensity_eq_neg_genuineNormDensity, transPartitionFn_p3_N4]
  · simpa using erratum2_p3_N6_polynomial_counterexample.1

end Papers.arxiv_2510_20398
