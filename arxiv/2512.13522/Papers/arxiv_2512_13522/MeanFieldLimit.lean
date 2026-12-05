module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Frédéric Blondeel, Lorenzo Pareschi, and Giovanni Samaey, "Collective Annealing by Switching
Temperatures: a Boltzmann-type framework", arXiv:2512.13522, https://arxiv.org/abs/2512.13522.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2512_13522.MeanFieldMarginals
public import TauCeti.Analysis.Calculus.Taylor.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Grazing-Collision Mean-Field Limit and Temperature Fokker–Planck Equation

This module formalizes Section 3.2.3 ("Mean-field scaling of the temperature exchange",
Eqs. (3.21)–(3.30)) of Blondeel, Pareschi, and Samaey
(*Collective Annealing by Switching Temperatures: a Boltzmann-type framework*,
`arXiv:2512.13522v2`), building on the marginals in
`Papers/arxiv-2512.13522/MeanFieldMarginals.lean`:

1. **Grazing-collision scaling (Eqs. (3.21)–(3.25))**:
   rescaled temperature update `Papers.«arxiv-2512.13522».scaledTempUpdateLeft` and exact
   increment decomposition `Papers.«arxiv-2512.13522».scaledTempUpdateLeft_sub_eq`, rescaled weak
   operator `Papers.«arxiv-2512.13522».rescaledBoltzmannPovznerWeak`, limiting weak Fokker–Planck
   operator `Papers.«arxiv-2512.13522».tempFPWeakOperator`, and rigorous convergence
   `Papers.«arxiv-2512.13522».tendsto_rescaledBoltzmannPovznerWeak` as $\varepsilon \to 0^+$.
2. **Fokker–Planck drift and diffusion coefficients (Eqs. (3.28)–(3.30))**:
   drift coefficients `Papers.«arxiv-2512.13522».tempFPDriftCoeff` and
   `Papers.«arxiv-2512.13522».tempFPWarmDriftCoeff`, diffusion coefficient
   `Papers.«arxiv-2512.13522».tempFPDiffusionCoeff`, separable drift reduction
   `Papers.«arxiv-2512.13522».tempFPDriftWeak_separable`, and multiplicative-noise diffusion
   evaluation `Papers.«arxiv-2512.13522».tempFPDiffusionCoeff_multTempNoise_eq_sq` ($D = T^2$).

## Source correspondence

* `main.tex` (`arXiv:2512.13522v2`, Section 3.2.3, Eqs. (3.21)–(3.30)):
  `Papers.«arxiv-2512.13522».scaledTempUpdateLeft`,
  `Papers.«arxiv-2512.13522».scaledTempUpdateLeft_sub_eq`,
  `Papers.«arxiv-2512.13522».rescaledBoltzmannPovznerWeak`,
  `Papers.«arxiv-2512.13522».tempFPWeakOperator`,
  `Papers.«arxiv-2512.13522».tendsto_rescaledBoltzmannPovznerWeak`,
  `Papers.«arxiv-2512.13522».tempFPDriftCoeff`, `Papers.«arxiv-2512.13522».tempFPWarmDriftCoeff`,
  `Papers.«arxiv-2512.13522».tempFPDiffusionCoeff`,
  `Papers.«arxiv-2512.13522».tempFPDriftWeak_separable`,
  `Papers.«arxiv-2512.13522».tempFPDiffusionCoeff_multTempNoise_eq_sq`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2512_13522

/-! ### Internal Fubini and algebraic helpers -/

private abbrev PhasePair (d : ℕ) := (EuclideanSpace ℝ (Fin d) × ℝ) × (EuclideanSpace ℝ (Fin d) × ℝ)
private abbrev omegaProd (d : ℕ) := omegaPhase d ×ˢ omegaPhase d
private abbrev pairDensity {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (q : PhasePair d) : ℝ :=
  f q.1.1 q.1.2 * f q.2.1 q.2.2

private def phaseSepEquiv (d : ℕ) :
    PhasePair d ≃ᵐ ((EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × (ℝ × ℝ)) :=
  let X := EuclideanSpace ℝ (Fin d)
  let e1 : (X × ℝ) × (X × ℝ) ≃ᵐ X × (ℝ × (X × ℝ)) := MeasurableEquiv.prodAssoc
  let e2 : X × (ℝ × (X × ℝ)) ≃ᵐ X × ((ℝ × X) × ℝ) :=
    (MeasurableEquiv.refl X).prodCongr MeasurableEquiv.prodAssoc.symm
  let e3 : X × ((ℝ × X) × ℝ) ≃ᵐ X × ((X × ℝ) × ℝ) :=
    (MeasurableEquiv.refl X).prodCongr
      (MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl ℝ))
  let e4 : X × ((X × ℝ) × ℝ) ≃ᵐ (X × (X × ℝ)) × ℝ := MeasurableEquiv.prodAssoc.symm
  let e5 : (X × (X × ℝ)) × ℝ ≃ᵐ ((X × X) × ℝ) × ℝ :=
    MeasurableEquiv.prodAssoc.symm.prodCongr (MeasurableEquiv.refl ℝ)
  let e6 : ((X × X) × ℝ) × ℝ ≃ᵐ (X × X) × (ℝ × ℝ) := MeasurableEquiv.prodAssoc
  e1.trans (e2.trans (e3.trans (e4.trans (e5.trans e6))))

private lemma phaseSepEquiv_apply (d : ℕ) (q : PhasePair d) :
    phaseSepEquiv d q = ((q.1.1, q.2.1), (q.1.2, q.2.2)) := rfl

private lemma phaseSepEquiv_measurePreserving (d : ℕ) :
    MeasurePreserving (phaseSepEquiv d) (volume.prod volume)
      ((volume.prod volume).prod (volume.prod volume)) := by
  dsimp only [phaseSepEquiv]
  exact (measurePreserving_prodAssoc _ _ _).trans <|
    ((MeasurePreserving.id volume).prod (measurePreserving_prodAssoc _ _ _).symm).trans <|
    ((MeasurePreserving.id volume).prod
      (Measure.measurePreserving_swap.prod (MeasurePreserving.id volume))).trans <|
    (measurePreserving_prodAssoc _ _ _).symm.trans <|
    ((measurePreserving_prodAssoc _ _ _).symm.prod (MeasurePreserving.id volume)).trans
      (measurePreserving_prodAssoc _ _ _)

private lemma phaseSepEquiv_preimage_omegaProd (d : ℕ) :
    (phaseSepEquiv d) ⁻¹' (Set.univ ×ˢ (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))) = omegaProd d := by
  ext q
  simp only [Set.mem_preimage, phaseSepEquiv_apply, Set.mem_prod, Set.mem_univ, true_and,
    mem_omegaPhase_iff]
  tauto

private lemma phaseSepEquiv_map_omegaProd (d : ℕ) :
    Measure.map (phaseSepEquiv d) ((volume.prod volume).restrict (omegaProd d)) =
      ((volume.prod volume).prod (volume.prod volume)).restrict
        (Set.univ ×ˢ (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))) := by
  let e := phaseSepEquiv d
  rw [← phaseSepEquiv_preimage_omegaProd d,
    ← e.restrict_map (volume.prod volume) (Set.univ ×ˢ (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))),
    (phaseSepEquiv_measurePreserving d).map_eq]

private lemma phaseProd_measure_map_prodComm (d : ℕ) :
    Measure.map (MeasurableEquiv.prodComm : PhasePair d ≃ᵐ PhasePair d)
      ((volume.prod volume).restrict (omegaProd d)) =
    (volume.prod volume).restrict (omegaProd d) := by
  let e : PhasePair d ≃ᵐ PhasePair d := MeasurableEquiv.prodComm
  have hpre : e ⁻¹' (omegaProd d) = omegaProd d := by ext q; exact and_comm
  have hswap : Measure.map e (volume.prod volume) = volume.prod volume := by
    have hfn : (⇑e : PhasePair d → PhasePair d) = Prod.swap := rfl
    rw [hfn]
    exact Measure.prod_swap
  calc Measure.map e ((volume.prod volume).restrict (omegaProd d))
      = Measure.map e ((volume.prod volume).restrict (e ⁻¹' (omegaProd d))) := by rw [hpre]
    _ = (Measure.map e (volume.prod volume)).restrict (omegaProd d) :=
        (e.restrict_map (volume.prod volume) (omegaProd d)).symm
    _ = (volume.prod volume).restrict (omegaProd d) := by rw [hswap]

private lemma integrableOn_omegaProd_swap {d : ℕ} {h : PhasePair d → ℝ}
    (hint : IntegrableOn h (omegaProd d)) :
    IntegrableOn (fun q ↦ h q.swap) (omegaProd d) := by
  let e : PhasePair d ≃ᵐ PhasePair d := MeasurableEquiv.prodComm
  change Integrable (h ∘ e) ((volume.prod volume).restrict (omegaProd d))
  rw [← e.measurableEmbedding.integrable_map_iff, phaseProd_measure_map_prodComm]
  exact hint

private lemma setIntegral_omegaProd_swap {d : ℕ} (h : PhasePair d → ℝ) :
    ∫ q in omegaProd d, h q.swap = ∫ q in omegaProd d, h q := by
  let e : PhasePair d ≃ᵐ PhasePair d := MeasurableEquiv.prodComm
  change ∫ q in omegaProd d, h (e q) = _
  rw [Measure.volume_eq_prod, ← e.measurableEmbedding.integral_map h,
    phaseProd_measure_map_prodComm]

private lemma setIntegral_omegaProd_sep {d : ℕ}
    (Kx : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (Kt : ℝ → ℝ → ℝ) :
    (∫ q in omegaProd d, Kx q.1.1 q.2.1 * Kt q.1.2 q.2.2) =
      (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), Kx p.1 p.2) *
        (∫ r in Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ), Kt r.1 r.2) := by
  let e := phaseSepEquiv d
  have hcongr : ∀ q : PhasePair d, Kx q.1.1 q.2.1 * Kt q.1.2 q.2.2 =
      (fun z : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × (ℝ × ℝ) ↦
        Kx z.1.1 z.1.2 * Kt z.2.1 z.2.2) (e q) := fun q ↦ by simp [e, phaseSepEquiv_apply]
  simp_rw [hcongr]
  rw [← e.measurableEmbedding.integral_map
      (fun z : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × (ℝ × ℝ) ↦
        Kx z.1.1 z.1.2 * Kt z.2.1 z.2.2),
    Measure.volume_eq_prod, phaseSepEquiv_map_omegaProd, ← Measure.prod_restrict,
    Measure.restrict_univ,
    integral_prod_mul
      (f := fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ Kx p.1 p.2)
      (g := fun r : ℝ × ℝ ↦ Kt r.1 r.2),
    ← Measure.volume_eq_prod, ← Measure.volume_eq_prod]

private lemma integrableOn_omegaProd_sep {d : ℕ}
    {Kx : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {Kt : ℝ → ℝ → ℝ}
    (hx : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ Kx p.1 p.2))
    (ht : IntegrableOn (fun r : ℝ × ℝ ↦ Kt r.1 r.2) (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))) :
    IntegrableOn (fun q : PhasePair d ↦ Kx q.1.1 q.2.1 * Kt q.1.2 q.2.2) (omegaProd d) := by
  let e := phaseSepEquiv d
  have hcongr : ∀ q : PhasePair d, Kx q.1.1 q.2.1 * Kt q.1.2 q.2.2 =
      ((fun z : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × (ℝ × ℝ) ↦
        Kx z.1.1 z.1.2 * Kt z.2.1 z.2.2) ∘ e) q := fun q ↦ by simp [e, phaseSepEquiv_apply]
  simp_rw [hcongr]
  rw [IntegrableOn, Measure.volume_eq_prod, ← e.measurableEmbedding.integrable_map_iff,
    phaseSepEquiv_map_omegaProd, ← Measure.prod_restrict, Measure.restrict_univ]
  have ht' : Integrable (fun r : ℝ × ℝ ↦ Kt r.1 r.2)
      ((volume.prod volume).restrict (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))) := by
    rwa [IntegrableOn, Measure.volume_eq_prod] at ht
  exact hx.mul_prod ht'

private lemma integrableOn_omegaProd_of_bound {d : ℕ} {g M : PhasePair d → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hf_nonneg : ∀ p ∈ omegaPhase d, 0 ≤ f p.1 p.2)
    (hf_meas : AEStronglyMeasurable (pairDensity f)
      ((volume.prod volume).restrict (omegaProd d)))
    (hg_meas : AEStronglyMeasurable g ((volume.prod volume).restrict (omegaProd d)))
    (hM_int : IntegrableOn (fun q : PhasePair d ↦ M q * pairDensity f q) (omegaProd d))
    (hbound : ∀ q ∈ omegaProd d, |g q| ≤ M q) :
    IntegrableOn (fun q : PhasePair d ↦ g q * pairDensity f q) (omegaProd d) := by
  refine hM_int.mono' (hg_meas.mul hf_meas) ?_
  filter_upwards [ae_restrict_mem ((measurableSet_omegaPhase d).prod (measurableSet_omegaPhase d))]
    with q hq
  rcases Set.mem_prod.mp hq with ⟨hq1, hq2⟩
  have hP : 0 ≤ pairDensity f q := mul_nonneg (hf_nonneg q.1 hq1) (hf_nonneg q.2 hq2)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hP]
  exact mul_le_mul_of_nonneg_right (hbound q hq) hP

private lemma abs_le_one_add_abs_cube (x : ℝ) : |x| ≤ 1 + |x| ^ 3 := by
  by_cases hx : |x| ≤ 1
  · linarith [pow_nonneg (abs_nonneg x) 3]
  · push Not at hx
    have h1 : |x| ≤ |x| * |x| := by nlinarith [abs_nonneg x]
    have h2 : |x| * |x| ≤ |x| * |x| * |x| := by nlinarith [abs_nonneg x]
    have h3 : |x| ^ 3 = |x| * |x| * |x| := by ring
    linarith

private lemma sq_le_one_add_abs_cube (x : ℝ) : x ^ 2 ≤ 1 + |x| ^ 3 := by
  by_cases hx : |x| ≤ 1
  · have hsq : x ^ 2 ≤ 1 := by
      have : |x| ^ 2 ≤ 1 ^ 2 := by nlinarith [abs_nonneg x]
      simpa [sq_abs] using this
    linarith [pow_nonneg (abs_nonneg x) 3]
  · push Not at hx
    have h1 : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
    have h2 : |x| ^ 2 ≤ |x| ^ 3 := by
      calc |x| ^ 2 = |x| ^ 2 * 1 := (mul_one _).symm
        _ ≤ |x| ^ 2 * |x| := mul_le_mul_of_nonneg_left hx.le (sq_nonneg _)
        _ = |x| ^ 3 := by ring
    linarith

private lemma add_cube_le_four_mul_sum_cubes {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u + v) ^ 3 ≤ 4 * (u ^ 3 + v ^ 3) := by
  have hnonneg : 0 ≤ 3 * (u + v) * (u - v) ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) (add_nonneg hu hv)) (sq_nonneg _)
  linarith [show 4 * (u ^ 3 + v ^ 3) - (u + v) ^ 3 = 3 * (u + v) * (u - v) ^ 2 by ring]

/-! ### Grazing-collision scaling and temperature Fokker–Planck limit (Section 3.2.3) -/

section GrazingCollisionFokkerPlanck

/-- Grazing-collision rescaled left temperature update $T'_\varepsilon$ under the scaling
$\lambda \mapsto \varepsilon\lambda$, $\mu \mapsto \varepsilon\mu$,
$\sigma \mapsto \sqrt{\varepsilon}\sigma$ (Section 3.2.3). -/
@[expose] def scaledTempUpdateLeft {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) (lam mu eps : ℝ)
    (σ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ)
    (x x' : EuclideanSpace ℝ (Fin d)) (T T' xi : ℝ) : ℝ :=
  tempUpdateLeft F (eps * lam) (eps * mu) (fun u v s s' ↦ Real.sqrt eps * σ u v s s')
    x x' T T' xi

/-- Definitional unfolding of `Papers.«arxiv-2512.13522».scaledTempUpdateLeft`. -/
theorem scaledTempUpdateLeft_def {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) (lam mu eps : ℝ)
    (σ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ)
    (x x' : EuclideanSpace ℝ (Fin d)) (T T' xi : ℝ) :
    scaledTempUpdateLeft F lam mu eps σ x x' T T' xi =
      tempUpdateLeft F (eps * lam) (eps * mu) (fun u v s s' ↦ Real.sqrt eps * σ u v s s')
        x x' T T' xi := rfl

/-- Exact grazing-collision temperature increment $T'_\varepsilon - T$ (Section 3.2.3, matching
Eq. (2.7)). -/
theorem scaledTempUpdateLeft_sub_eq {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) (lam mu eps : ℝ)
    (σ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ)
    (x x' : EuclideanSpace ℝ (Fin d)) (T T' xi : ℝ) :
    scaledTempUpdateLeft F lam mu eps σ x x' T T' xi - T =
      eps * (-lam * (T - T') * castChi F x x' T T' -
        mu * (T - T') * castChi F x' x T' T) +
      Real.sqrt eps * σ x x' T T' * xi := by
  rw [scaledTempUpdateLeft_def, tempUpdateLeft_def]
  ring

/-- Time-rescaled weak Boltzmann–Povzner operator $\varepsilon^{-1}\langle Q_\varepsilon(f, f),
\varphi \rangle$ under $t \mapsto t/\varepsilon$, $\lambda \mapsto \varepsilon\lambda$,
$\mu \mapsto \varepsilon\mu$, $\sigma \mapsto \sqrt{\varepsilon}\sigma$. -/
@[expose] def rescaledBoltzmannPovznerWeak {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (lam mu eps : ℝ)
    (σ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ)
    (νξ : Measure (ℝ × ℝ)) (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (φ : ℝ → ℝ) : ℝ :=
  eps⁻¹ * boltzmannPovznerWeak F (eps * lam) (eps * mu)
    (fun u v s s' ↦ Real.sqrt eps * σ u v s s') νξ f (fun _ T ↦ φ T)

/-- Definitional unfolding of `Papers.«arxiv-2512.13522».rescaledBoltzmannPovznerWeak`. -/
theorem rescaledBoltzmannPovznerWeak_def {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (lam mu eps : ℝ)
    (σ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ)
    (νξ : Measure (ℝ × ℝ)) (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (φ : ℝ → ℝ) :
    rescaledBoltzmannPovznerWeak F lam mu eps σ νξ f φ =
      eps⁻¹ * boltzmannPovznerWeak F (eps * lam) (eps * mu)
        (fun u v s s' ↦ Real.sqrt eps * σ u v s s') νξ f (fun _ T ↦ φ T) := rfl

/-- Limiting weak Fokker–Planck operator for the temperature marginal (Section 3.2.3, Eqs.
(3.22)–(3.30), preserving the exact $\mu\,\varphi'(T_*) - \lambda\,\varphi'(T)$ test pairing from
the unsymmetrized weak collision form). -/
@[expose] def tempFPWeakOperator {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) (lam mu : ℝ)
    (σ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ)
    (νξ : Measure (ℝ × ℝ)) (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (φ : ℝ → ℝ) : ℝ :=
  (∫ q in omegaPhase d ×ˢ omegaPhase d,
    (q.1.2 - q.2.2) * castChi F q.1.1 q.2.1 q.1.2 q.2.2 *
      (mu * deriv φ q.2.2 - lam * deriv φ q.1.2) *
      (f q.1.1 q.1.2 * f q.2.1 q.2.2)) +
  (1 / 2 : ℝ) * (∫ ξ, ξ ^ 2 ∂(νξ.map Prod.fst)) *
    ∫ q in omegaPhase d ×ˢ omegaPhase d,
      (σ q.1.1 q.2.1 q.1.2 q.2.2) ^ 2 * deriv (deriv φ) q.1.2 *
        (f q.1.1 q.1.2 * f q.2.1 q.2.2)

/-- Definitional unfolding of `Papers.«arxiv-2512.13522».tempFPWeakOperator`. -/
theorem tempFPWeakOperator_def {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) (lam mu : ℝ)
    (σ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ)
    (νξ : Measure (ℝ × ℝ)) (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (φ : ℝ → ℝ) :
    tempFPWeakOperator F lam mu σ νξ f φ =
      (∫ q in omegaPhase d ×ˢ omegaPhase d,
        (q.1.2 - q.2.2) * castChi F q.1.1 q.2.1 q.1.2 q.2.2 *
          (mu * deriv φ q.2.2 - lam * deriv φ q.1.2) *
          (f q.1.1 q.1.2 * f q.2.1 q.2.2)) +
      (1 / 2 : ℝ) * (∫ ξ, ξ ^ 2 ∂(νξ.map Prod.fst)) *
        ∫ q in omegaPhase d ×ˢ omegaPhase d,
          (σ q.1.1 q.2.1 q.1.2 q.2.2) ^ 2 * deriv (deriv φ) q.1.2 *
            (f q.1.1 q.1.2 * f q.2.1 q.2.2) := rfl

private def fpDriftKernel {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) (lam mu : ℝ)
    (q : PhasePair d) : ℝ :=
  -lam * (q.1.2 - q.2.2) * castChi F q.1.1 q.2.1 q.1.2 q.2.2 -
    mu * (q.1.2 - q.2.2) * castChi F q.2.1 q.1.1 q.2.2 q.1.2

private lemma measurable_castChi_omegaProd {d : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : Measurable F) :
    Measurable (fun q : PhasePair d ↦ castChi F q.1.1 q.2.1 q.1.2 q.2.2) := by
  have hcomp :
      (fun q : PhasePair d ↦ castChi F q.1.1 q.2.1 q.1.2 q.2.2) =
      (fun z : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × (ℝ × ℝ) ↦
        castChi F z.1.1 z.1.2 z.2.1 z.2.2) ∘ phaseSepEquiv d := by
    ext q; simp [phaseSepEquiv_apply]
  rw [hcomp]
  exact (measurable_castChi hF).comp (phaseSepEquiv d).measurable

private lemma measurable_fpDriftKernel {d : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : Measurable F) (lam mu : ℝ) :
    Measurable (fpDriftKernel F lam mu) := by
  have hχ := measurable_castChi_omegaProd hF
  have hT : Measurable (fun q : PhasePair d ↦ q.1.2 - q.2.2) :=
    (measurable_snd.comp measurable_fst).sub (measurable_snd.comp measurable_snd)
  unfold fpDriftKernel
  exact ((measurable_const.mul hT).mul hχ).sub
    ((measurable_const.mul hT).mul (hχ.comp measurable_swap))

private lemma abs_fpDriftKernel_le {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) (lam mu : ℝ)
    (q : PhasePair d) :
    |fpDriftKernel F lam mu q| ≤ (|lam| + |mu|) * |q.1.2 - q.2.2| := by
  have hc1 : |castChi F q.1.1 q.2.1 q.1.2 q.2.2| ≤ 1 := by
    rw [abs_of_nonneg (castChi_nonneg _ _ _ _ _)]
    exact castChi_le_one _ _ _ _ _
  have hc2 : |castChi F q.2.1 q.1.1 q.2.2 q.1.2| ≤ 1 := by
    rw [abs_of_nonneg (castChi_nonneg _ _ _ _ _)]
    exact castChi_le_one _ _ _ _ _
  calc |-lam * (q.1.2 - q.2.2) * castChi F q.1.1 q.2.1 q.1.2 q.2.2 -
          mu * (q.1.2 - q.2.2) * castChi F q.2.1 q.1.1 q.2.2 q.1.2|
      ≤ |-lam * (q.1.2 - q.2.2) * castChi F q.1.1 q.2.1 q.1.2 q.2.2| +
          |mu * (q.1.2 - q.2.2) * castChi F q.2.1 q.1.1 q.2.2 q.1.2| := abs_sub _ _
    _ = |lam| * |q.1.2 - q.2.2| * |castChi F q.1.1 q.2.1 q.1.2 q.2.2| +
          |mu| * |q.1.2 - q.2.2| * |castChi F q.2.1 q.1.1 q.2.2 q.1.2| := by
        rw [abs_mul, abs_mul, abs_neg, abs_mul, abs_mul]
    _ ≤ |lam| * |q.1.2 - q.2.2| * 1 + |mu| * |q.1.2 - q.2.2| * 1 := by gcongr
    _ = (|lam| + |mu|) * |q.1.2 - q.2.2| := by ring

private lemma fp_taylor_pointwise_decomp {φ : ℝ → ℝ} {T0 eps a b ξ p : ℝ}
    (heps : 0 ≤ eps) :
    let T1 : ℝ := T0 + (eps * a + Real.sqrt eps * b * ξ)
    let R : ℝ := φ T1 - taylorWithinEval φ 2 univ T0 T1
    (φ T1 - φ T0) * p =
      eps * (a * deriv φ T0 * p) +
      (Real.sqrt eps * ξ) * (b * deriv φ T0 * p) +
      ((1 / 2 : ℝ) * eps * ξ ^ 2) * (b ^ 2 * deriv (deriv φ) T0 * p) +
      (eps * Real.sqrt eps * ξ) * (a * b * deriv (deriv φ) T0 * p) +
      ((1 / 2 : ℝ) * eps ^ 2) * (a ^ 2 * deriv (deriv φ) T0 * p) +
      R * p := by
  dsimp only
  rw [TauCeti.taylorWithinEval_univ_two, add_sub_cancel_left]
  have hsq : Real.sqrt eps ^ 2 = eps := Real.sq_sqrt heps
  calc (φ (T0 + (eps * a + Real.sqrt eps * b * ξ)) - φ T0) * p
      = eps * (a * deriv φ T0 * p) +
        (Real.sqrt eps * ξ) * (b * deriv φ T0 * p) +
        ((1 / 2 : ℝ) * (Real.sqrt eps ^ 2) * ξ ^ 2) * (b ^ 2 * deriv (deriv φ) T0 * p) +
        (eps * Real.sqrt eps * ξ) * (a * b * deriv (deriv φ) T0 * p) +
        ((1 / 2 : ℝ) * eps ^ 2) * (a ^ 2 * deriv (deriv φ) T0 * p) +
        (φ (T0 + (eps * a + Real.sqrt eps * b * ξ)) -
          (φ T0 + deriv φ T0 * (eps * a + Real.sqrt eps * b * ξ) +
            1 / 2 * deriv (deriv φ) T0 * (eps * a + Real.sqrt eps * b * ξ) ^ 2)) * p := by ring
    _ = _ := by rw [hsq]

private lemma fp_taylor_remainder_cube_bound {φ : ℝ → ℝ} {M3 : ℝ}
    (hφ : ContDiff ℝ 3 φ) (hM3 : ∀ T, |iteratedDeriv 3 φ T| ≤ M3)
    {eps a b ξ : ℝ} (heps_pos : 0 < eps) (heps_le : eps ≤ 1) (T0 : ℝ) :
    let T1 : ℝ := T0 + (eps * a + Real.sqrt eps * b * ξ)
    |φ T1 - taylorWithinEval φ 2 univ T0 T1| ≤
      (2 * M3 / 3) * (eps * Real.sqrt eps) * (|a| ^ 3 + |ξ| ^ 3 * |b| ^ 3) := by
  dsimp only
  have hM3_nn : 0 ≤ M3 := (abs_nonneg _).trans (hM3 0)
  have hsqrt_pos : 0 < Real.sqrt eps := Real.sqrt_pos.mpr heps_pos
  have hsqrt_sq : Real.sqrt eps ^ 2 = eps := Real.sq_sqrt heps_pos.le
  have hsqrt_le_one : Real.sqrt eps ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt heps_le
  have heps_le_sqrt : eps ≤ Real.sqrt eps := by
    calc eps = Real.sqrt eps * Real.sqrt eps := (Real.mul_self_sqrt heps_pos.le).symm
      _ ≤ Real.sqrt eps * 1 := mul_le_mul_of_nonneg_left hsqrt_le_one hsqrt_pos.le
      _ = Real.sqrt eps := mul_one _
  have h1 := TauCeti.abs_sub_taylorWithinEval_le
    (f := φ) (n := 2) (M := M3) (x₀ := T0)
    (x := T0 + (eps * a + Real.sqrt eps * b * ξ))
    (fun t _ ↦ hφ.contDiffAt) (fun t _ ↦ hM3 t)
  rw [add_sub_cancel_left, show (2 + 1 : ℕ) = 3 from rfl,
    show ((Nat.factorial 3 : ℕ) : ℝ) = 6 from by norm_num] at h1
  have hlin : |eps * a + Real.sqrt eps * b * ξ| ≤ Real.sqrt eps * (|a| + |ξ| * |b|) := by
    calc |eps * a + Real.sqrt eps * b * ξ|
        ≤ |eps * a| + |Real.sqrt eps * b * ξ| := abs_add_le _ _
      _ = eps * |a| + Real.sqrt eps * |b| * |ξ| := by
          rw [abs_mul, abs_of_pos heps_pos, abs_mul, abs_mul, abs_of_pos hsqrt_pos]
      _ ≤ Real.sqrt eps * |a| + Real.sqrt eps * |b| * |ξ| := by gcongr
      _ = Real.sqrt eps * (|a| + |ξ| * |b|) := by ring
  have hcub : |eps * a + Real.sqrt eps * b * ξ| ^ 3 ≤
      4 * (eps * Real.sqrt eps) * (|a| ^ 3 + |ξ| ^ 3 * |b| ^ 3) := by
    calc |eps * a + Real.sqrt eps * b * ξ| ^ 3
        ≤ (Real.sqrt eps * (|a| + |ξ| * |b|)) ^ 3 :=
          pow_le_pow_left₀ (abs_nonneg _) hlin 3
      _ = (Real.sqrt eps ^ 2 * Real.sqrt eps) * (|a| + |ξ| * |b|) ^ 3 := by ring
      _ = (eps * Real.sqrt eps) * (|a| + |ξ| * |b|) ^ 3 := by rw [hsqrt_sq]
      _ ≤ (eps * Real.sqrt eps) * (4 * (|a| ^ 3 + (|ξ| * |b|) ^ 3)) := by
          gcongr
          exact add_cube_le_four_mul_sum_cubes (abs_nonneg _)
            (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = 4 * (eps * Real.sqrt eps) * (|a| ^ 3 + |ξ| ^ 3 * |b| ^ 3) := by ring
  calc |φ (T0 + (eps * a + Real.sqrt eps * b * ξ)) -
          taylorWithinEval φ 2 univ T0 (T0 + (eps * a + Real.sqrt eps * b * ξ))|
      ≤ M3 * |eps * a + Real.sqrt eps * b * ξ| ^ 3 / 6 := h1
    _ ≤ M3 * (4 * (eps * Real.sqrt eps) * (|a| ^ 3 + |ξ| ^ 3 * |b| ^ 3)) / 6 := by gcongr
    _ = (2 * M3 / 3) * (eps * Real.sqrt eps) * (|a| ^ 3 + |ξ| ^ 3 * |b| ^ 3) := by ring

private lemma fp_drift_integral_swap {d : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (lam mu : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (φ : ℝ → ℝ)
    (hfwd : IntegrableOn (fun q : PhasePair d ↦
      (q.1.2 - q.2.2) * castChi F q.1.1 q.2.1 q.1.2 q.2.2 * deriv φ q.1.2 *
        (f q.1.1 q.1.2 * f q.2.1 q.2.2)) (omegaPhase d ×ˢ omegaPhase d))
    (hrev : IntegrableOn (fun q : PhasePair d ↦
      (q.1.2 - q.2.2) * castChi F q.2.1 q.1.1 q.2.2 q.1.2 * deriv φ q.1.2 *
        (f q.1.1 q.1.2 * f q.2.1 q.2.2)) (omegaPhase d ×ˢ omegaPhase d)) :
    (∫ q in omegaPhase d ×ˢ omegaPhase d,
      fpDriftKernel F lam mu q * deriv φ q.1.2 * (f q.1.1 q.1.2 * f q.2.1 q.2.2)) =
    ∫ q in omegaPhase d ×ˢ omegaPhase d,
      (q.1.2 - q.2.2) * castChi F q.1.1 q.2.1 q.1.2 q.2.2 *
        (mu * deriv φ q.2.2 - lam * deriv φ q.1.2) *
        (f q.1.1 q.1.2 * f q.2.1 q.2.2) := by
  have hΩ : MeasurableSet (omegaPhase d ×ˢ omegaPhase d) :=
    (measurableSet_omegaPhase d).prod (measurableSet_omegaPhase d)
  have hwarm : IntegrableOn (fun q : PhasePair d ↦
      (q.1.2 - q.2.2) * castChi F q.1.1 q.2.1 q.1.2 q.2.2 * deriv φ q.2.2 *
        (f q.1.1 q.1.2 * f q.2.1 q.2.2)) (omegaPhase d ×ˢ omegaPhase d) := by
    refine (integrableOn_omegaProd_swap hrev).neg.congr_fun (fun q _ ↦ ?_) hΩ
    dsimp only [Pi.neg_apply, Prod.swap]; ring
  have hsplit : ∀ q : PhasePair d,
      fpDriftKernel F lam mu q * deriv φ q.1.2 * (f q.1.1 q.1.2 * f q.2.1 q.2.2) =
      (-lam) * ((q.1.2 - q.2.2) * castChi F q.1.1 q.2.1 q.1.2 q.2.2 * deriv φ q.1.2 *
          (f q.1.1 q.1.2 * f q.2.1 q.2.2)) +
        (-mu) * ((q.1.2 - q.2.2) * castChi F q.2.1 q.1.1 q.2.2 q.1.2 * deriv φ q.1.2 *
          (f q.1.1 q.1.2 * f q.2.1 q.2.2)) := fun q ↦ by
    dsimp only [fpDriftKernel]; ring
  have hrev_eq :
      (∫ q in omegaPhase d ×ˢ omegaPhase d,
        (q.1.2 - q.2.2) * castChi F q.2.1 q.1.1 q.2.2 q.1.2 * deriv φ q.1.2 *
          (f q.1.1 q.1.2 * f q.2.1 q.2.2)) =
      -(∫ q in omegaPhase d ×ˢ omegaPhase d,
        (q.1.2 - q.2.2) * castChi F q.1.1 q.2.1 q.1.2 q.2.2 * deriv φ q.2.2 *
          (f q.1.1 q.1.2 * f q.2.1 q.2.2)) := by
    have hrew : ∀ q : PhasePair d,
        (q.1.2 - q.2.2) * castChi F q.2.1 q.1.1 q.2.2 q.1.2 * deriv φ q.1.2 *
            (f q.1.1 q.1.2 * f q.2.1 q.2.2) =
          -((q.swap.1.2 - q.swap.2.2) * castChi F q.swap.1.1 q.swap.2.1 q.swap.1.2 q.swap.2.2 *
            deriv φ q.swap.2.2 * (f q.swap.1.1 q.swap.1.2 * f q.swap.2.1 q.swap.2.2)) := fun q ↦ by
      dsimp only [Prod.swap]; ring
    simp_rw [hrew, integral_neg]
    rw [setIntegral_omegaProd_swap
      (fun q ↦ (q.1.2 - q.2.2) * castChi F q.1.1 q.2.1 q.1.2 q.2.2 *
        deriv φ q.2.2 * (f q.1.1 q.1.2 * f q.2.1 q.2.2))]
  have hcomb : ∀ q : PhasePair d,
      (q.1.2 - q.2.2) * castChi F q.1.1 q.2.1 q.1.2 q.2.2 *
          (mu * deriv φ q.2.2 - lam * deriv φ q.1.2) *
          (f q.1.1 q.1.2 * f q.2.1 q.2.2) =
        mu * ((q.1.2 - q.2.2) * castChi F q.1.1 q.2.1 q.1.2 q.2.2 * deriv φ q.2.2 *
            (f q.1.1 q.1.2 * f q.2.1 q.2.2)) +
          (-lam) * ((q.1.2 - q.2.2) * castChi F q.1.1 q.2.1 q.1.2 q.2.2 * deriv φ q.1.2 *
            (f q.1.1 q.1.2 * f q.2.1 q.2.2)) := fun q ↦ by ring
  simp_rw [hsplit]
  rw [integral_add (hfwd.const_mul (-lam)) (hrev.const_mul (-mu)),
    integral_const_mul, integral_const_mul, hrev_eq]
  simp_rw [hcomb]
  rw [integral_add (hwarm.const_mul mu) (hfwd.const_mul (-lam)),
    integral_const_mul, integral_const_mul]
  ring

private lemma fp_rescaled_error_le {d : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : Measurable F) (lam mu : ℝ)
    {σ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ}
    (hσ_meas : Measurable (fun q : PhasePair d ↦ σ q.1.1 q.2.1 q.1.2 q.2.2))
    (νξ : Measure (ℝ × ℝ)) [IsProbabilityMeasure νξ]
    (hξ_id : Integrable (fun ξp : ℝ × ℝ ↦ ξp.1) νξ)
    (hξ_id_mean : ∫ ξp : ℝ × ℝ, ξp.1 ∂νξ = 0)
    (hξ2 : Integrable (fun ξp : ℝ × ℝ ↦ ξp.1 ^ 2) νξ)
    (hξ3 : Integrable (fun ξp : ℝ × ℝ ↦ |ξp.1| ^ 3) νξ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hf_nonneg : ∀ p ∈ omegaPhase d, 0 ≤ f p.1 p.2)
    (hf_meas : AEStronglyMeasurable
      (fun q : PhasePair d ↦ f q.1.1 q.1.2 * f q.2.1 q.2.2)
      ((volume.prod volume).restrict (omegaPhase d ×ˢ omegaPhase d)))
    (hA3_int : IntegrableOn
      (fun q : PhasePair d ↦ |fpDriftKernel F lam mu q| ^ 3 * (f q.1.1 q.1.2 * f q.2.1 q.2.2))
      (omegaPhase d ×ˢ omegaPhase d))
    (hS3 : IntegrableOn (fun q : PhasePair d ↦
      |σ q.1.1 q.2.1 q.1.2 q.2.2| ^ 3 * (f q.1.1 q.1.2 * f q.2.1 q.2.2))
      (omegaPhase d ×ˢ omegaPhase d))
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 3 φ)
    (hAdφ1_int : IntegrableOn (fun q : PhasePair d ↦
      fpDriftKernel F lam mu q * deriv φ q.1.2 * (f q.1.1 q.1.2 * f q.2.1 q.2.2))
      (omegaPhase d ×ˢ omegaPhase d))
    (hBdφ1_int : IntegrableOn (fun q : PhasePair d ↦
      σ q.1.1 q.2.1 q.1.2 q.2.2 * deriv φ q.1.2 * (f q.1.1 q.1.2 * f q.2.1 q.2.2))
      (omegaPhase d ×ˢ omegaPhase d))
    (hB2dφ2_int : IntegrableOn (fun q : PhasePair d ↦
      (σ q.1.1 q.2.1 q.1.2 q.2.2) ^ 2 * deriv (deriv φ) q.1.2 *
        (f q.1.1 q.1.2 * f q.2.1 q.2.2))
      (omegaPhase d ×ˢ omegaPhase d))
    (hABdφ2_int : IntegrableOn (fun q : PhasePair d ↦
      fpDriftKernel F lam mu q * σ q.1.1 q.2.1 q.1.2 q.2.2 * deriv (deriv φ) q.1.2 *
        (f q.1.1 q.1.2 * f q.2.1 q.2.2))
      (omegaPhase d ×ˢ omegaPhase d))
    (hA2dφ2_int : IntegrableOn (fun q : PhasePair d ↦
      (fpDriftKernel F lam mu q) ^ 2 * deriv (deriv φ) q.1.2 *
        (f q.1.1 q.1.2 * f q.2.1 q.2.2))
      (omegaPhase d ×ˢ omegaPhase d))
    (hAdφ1_eq : (∫ q in omegaPhase d ×ˢ omegaPhase d,
        fpDriftKernel F lam mu q * deriv φ q.1.2 * (f q.1.1 q.1.2 * f q.2.1 q.2.2)) =
      ∫ q in omegaPhase d ×ˢ omegaPhase d,
        (q.1.2 - q.2.2) * castChi F q.1.1 q.2.1 q.1.2 q.2.2 *
          (mu * deriv φ q.2.2 - lam * deriv φ q.1.2) *
          (f q.1.1 q.1.2 * f q.2.1 q.2.2))
    {M3 : ℝ} (hM3 : ∀ T, |iteratedDeriv 3 φ T| ≤ M3)
    {eps : ℝ} (heps_pos : 0 < eps) (heps_le : eps ≤ 1) :
    |rescaledBoltzmannPovznerWeak F lam mu eps σ νξ f φ -
      tempFPWeakOperator F lam mu σ νξ f φ| ≤
      ((2 * M3 / 3) *
        ((∫ q in omegaPhase d ×ˢ omegaPhase d,
            |fpDriftKernel F lam mu q| ^ 3 * (f q.1.1 q.1.2 * f q.2.1 q.2.2)) +
          (∫ ξ, |ξ| ^ 3 ∂(νξ.map Prod.fst)) *
            (∫ q in omegaPhase d ×ˢ omegaPhase d,
              |σ q.1.1 q.2.1 q.1.2 q.2.2| ^ 3 * (f q.1.1 q.1.2 * f q.2.1 q.2.2)))) *
        Real.sqrt eps +
      ((1 / 2 : ℝ) * ∫ q in omegaPhase d ×ˢ omegaPhase d,
        |(fpDriftKernel F lam mu q) ^ 2 * deriv (deriv φ) q.1.2 *
          (f q.1.1 q.1.2 * f q.2.1 q.2.2)|) * eps := by
  let μΩ : Measure (PhasePair d) :=
    (volume.prod volume).restrict (omegaPhase d ×ˢ omegaPhase d)
  have hΩ_meas : MeasurableSet (omegaPhase d ×ˢ omegaPhase d) :=
    (measurableSet_omegaPhase d).prod (measurableSet_omegaPhase d)
  have hP_ae_nn : ∀ᵐ q ∂μΩ, 0 ≤ f q.1.1 q.1.2 * f q.2.1 q.2.2 := by
    filter_upwards [ae_restrict_mem hΩ_meas] with q hq
    rcases Set.mem_prod.mp hq with ⟨hq1, hq2⟩
    exact mul_nonneg (hf_nonneg q.1 hq1) (hf_nonneg q.2 hq2)
  have hA_meas := measurable_fpDriftKernel hF lam mu
  have hdφ1_cont : Continuous (deriv φ) :=
    (hφ.continuous_deriv (by decide)).congr fun _ ↦ rfl
  have hdφ2_cont : Continuous (deriv (deriv φ)) := by
    have h2 : ContDiff ℝ 2 (deriv φ) := by
      rw [show (3 : WithTop ℕ∞) = 2 + 1 from rfl] at hφ
      exact (contDiff_succ_iff_deriv.mp hφ).2.2
    exact h2.continuous_deriv (by decide)
  have hdφ1_meas : Measurable (fun q : PhasePair d ↦ deriv φ q.1.2) :=
    hdφ1_cont.measurable.comp (measurable_snd.comp measurable_fst)
  have hdφ2_meas : Measurable (fun q : PhasePair d ↦ deriv (deriv φ) q.1.2) :=
    hdφ2_cont.measurable.comp (measurable_snd.comp measurable_fst)
  let R : PhasePair d → ℝ → ℝ := fun q ξ ↦
    φ (q.1.2 + (eps * fpDriftKernel F lam mu q + Real.sqrt eps * σ q.1.1 q.2.1 q.1.2 q.2.2 * ξ)) -
      taylorWithinEval φ 2 univ q.1.2
        (q.1.2 + (eps * fpDriftKernel F lam mu q + Real.sqrt eps * σ q.1.1 q.2.1 q.1.2 q.2.2 * ξ))
  let R_int : ℝ → ℝ := fun ξ ↦
    ∫ q in omegaPhase d ×ˢ omegaPhase d, R q ξ * (f q.1.1 q.1.2 * f q.2.1 q.2.2)
  let J_A3 := ∫ q in omegaPhase d ×ˢ omegaPhase d,
    |fpDriftKernel F lam mu q| ^ 3 * (f q.1.1 q.1.2 * f q.2.1 q.2.2)
  let J_S3 := ∫ q in omegaPhase d ×ˢ omegaPhase d,
    |σ q.1.1 q.2.1 q.1.2 q.2.2| ^ 3 * (f q.1.1 q.1.2 * f q.2.1 q.2.2)
  let M_rest := (2 * M3 / 3) * (eps * Real.sqrt eps)
  have hT1_eq : ∀ q ξ,
      scaledTempUpdateLeft F lam mu eps σ q.1.1 q.2.1 q.1.2 q.2.2 ξ =
        q.1.2 + (eps * fpDriftKernel F lam mu q + Real.sqrt eps * σ q.1.1 q.2.1 q.1.2 q.2.2 * ξ) :=
    fun q ξ ↦ by
      dsimp only [fpDriftKernel]
      linarith [scaledTempUpdateLeft_sub_eq F lam mu eps σ q.1.1 q.2.1 q.1.2 q.2.2 ξ]
  have hR_int : ∀ ξ : ℝ, Integrable (fun q ↦ R q ξ * (f q.1.1 q.1.2 * f q.2.1 q.2.2)) μΩ := by
    intro ξ
    have hT1_meas : Measurable (fun q : PhasePair d ↦
        q.1.2 + (eps * fpDriftKernel F lam mu q + Real.sqrt eps * σ q.1.1 q.2.1 q.1.2 q.2.2 * ξ)) :=
      (measurable_snd.comp measurable_fst).add
        ((measurable_const.mul hA_meas).add ((measurable_const.mul hσ_meas).mul measurable_const))
    have hR_meas : Measurable (fun q ↦ R q ξ) := by
      dsimp only [R]
      simp_rw [TauCeti.taylorWithinEval_univ_two]
      exact (hφ.continuous.measurable.comp hT1_meas).sub
        (((hφ.continuous.measurable.comp (measurable_snd.comp measurable_fst)).add
          (hdφ1_meas.mul (hT1_meas.sub (measurable_snd.comp measurable_fst)))).add
          ((measurable_const.mul hdφ2_meas).mul
            ((hT1_meas.sub (measurable_snd.comp measurable_fst)).pow_const 2)))
    have hdom_R : IntegrableOn (fun q : PhasePair d ↦
        (M_rest * (|fpDriftKernel F lam mu q| ^ 3 + |ξ| ^ 3 * |σ q.1.1 q.2.1 q.1.2 q.2.2| ^ 3)) *
          pairDensity f q) (omegaProd d) := by
      have hsum : IntegrableOn (fun q : PhasePair d ↦
          M_rest * (|fpDriftKernel F lam mu q| ^ 3 * (f q.1.1 q.1.2 * f q.2.1 q.2.2) +
            |ξ| ^ 3 * (|σ q.1.1 q.2.1 q.1.2 q.2.2| ^ 3 * (f q.1.1 q.1.2 * f q.2.1 q.2.2))))
          (omegaProd d) :=
        (hA3_int.add (hS3.const_mul (|ξ| ^ 3))).const_mul M_rest
      refine hsum.congr_fun (fun q _ ↦ ?_) hΩ_meas
      dsimp only [pairDensity]
      ring
    refine integrableOn_omegaProd_of_bound
      (M := fun q : PhasePair d ↦
        M_rest * (|fpDriftKernel F lam mu q| ^ 3 + |ξ| ^ 3 * |σ q.1.1 q.2.1 q.1.2 q.2.2| ^ 3))
      hf_nonneg hf_meas hR_meas.aestronglyMeasurable
      hdom_R fun q _ ↦ ?_
    exact fp_taylor_remainder_cube_bound hφ hM3 heps_pos heps_le q.1.2
  let I_A1 := ∫ q in omegaPhase d ×ˢ omegaPhase d,
    fpDriftKernel F lam mu q * deriv φ q.1.2 * (f q.1.1 q.1.2 * f q.2.1 q.2.2)
  let I_B1 := ∫ q in omegaPhase d ×ˢ omegaPhase d,
    σ q.1.1 q.2.1 q.1.2 q.2.2 * deriv φ q.1.2 * (f q.1.1 q.1.2 * f q.2.1 q.2.2)
  let I_B2 := ∫ q in omegaPhase d ×ˢ omegaPhase d,
    (σ q.1.1 q.2.1 q.1.2 q.2.2) ^ 2 * deriv (deriv φ) q.1.2 * (f q.1.1 q.1.2 * f q.2.1 q.2.2)
  let I_AB2 := ∫ q in omegaPhase d ×ˢ omegaPhase d,
    fpDriftKernel F lam mu q * σ q.1.1 q.2.1 q.1.2 q.2.2 * deriv (deriv φ) q.1.2 *
      (f q.1.1 q.1.2 * f q.2.1 q.2.2)
  let I_A2 := ∫ q in omegaPhase d ×ˢ omegaPhase d,
    (fpDriftKernel F lam mu q) ^ 2 * deriv (deriv φ) q.1.2 * (f q.1.1 q.1.2 * f q.2.1 q.2.2)
  have hinner_int : ∀ ξ : ℝ,
      (∫ q in omegaPhase d ×ˢ omegaPhase d,
        (φ (scaledTempUpdateLeft F lam mu eps σ q.1.1 q.2.1 q.1.2 q.2.2 ξ) - φ q.1.2) *
          (f q.1.1 q.1.2 * f q.2.1 q.2.2)) =
      eps * I_A1 + (Real.sqrt eps * ξ) * I_B1 + ((1 / 2 : ℝ) * eps * ξ ^ 2) * I_B2 +
        (eps * Real.sqrt eps * ξ) * I_AB2 + ((1 / 2 : ℝ) * eps ^ 2) * I_A2 + R_int ξ := by
    intro ξ
    simp_rw [hT1_eq _ ξ, fp_taylor_pointwise_decomp heps_pos.le]
    have h1 := hAdφ1_int.const_mul eps
    have h2 := hBdφ1_int.const_mul (Real.sqrt eps * ξ)
    have h3 := hB2dφ2_int.const_mul ((1 / 2 : ℝ) * eps * ξ ^ 2)
    have h4 := hABdφ2_int.const_mul (eps * Real.sqrt eps * ξ)
    have h5 := hA2dφ2_int.const_mul ((1 / 2 : ℝ) * eps ^ 2)
    have h12 : Integrable (fun q : PhasePair d ↦
        eps * (fpDriftKernel F lam mu q * deriv φ q.1.2 * (f q.1.1 q.1.2 * f q.2.1 q.2.2)) +
        (Real.sqrt eps * ξ) * (σ q.1.1 q.2.1 q.1.2 q.2.2 * deriv φ q.1.2 *
          (f q.1.1 q.1.2 * f q.2.1 q.2.2))) μΩ := h1.add h2
    have h123 : Integrable (fun q : PhasePair d ↦
        eps * (fpDriftKernel F lam mu q * deriv φ q.1.2 * (f q.1.1 q.1.2 * f q.2.1 q.2.2)) +
        (Real.sqrt eps * ξ) * (σ q.1.1 q.2.1 q.1.2 q.2.2 * deriv φ q.1.2 *
          (f q.1.1 q.1.2 * f q.2.1 q.2.2)) +
        ((1 / 2 : ℝ) * eps * ξ ^ 2) * (σ q.1.1 q.2.1 q.1.2 q.2.2 ^ 2 * deriv (deriv φ) q.1.2 *
          (f q.1.1 q.1.2 * f q.2.1 q.2.2))) μΩ := h12.add h3
    have h1234 : Integrable (fun q : PhasePair d ↦
        eps * (fpDriftKernel F lam mu q * deriv φ q.1.2 * (f q.1.1 q.1.2 * f q.2.1 q.2.2)) +
        (Real.sqrt eps * ξ) * (σ q.1.1 q.2.1 q.1.2 q.2.2 * deriv φ q.1.2 *
          (f q.1.1 q.1.2 * f q.2.1 q.2.2)) +
        ((1 / 2 : ℝ) * eps * ξ ^ 2) * (σ q.1.1 q.2.1 q.1.2 q.2.2 ^ 2 * deriv (deriv φ) q.1.2 *
          (f q.1.1 q.1.2 * f q.2.1 q.2.2)) +
        (eps * Real.sqrt eps * ξ) * (fpDriftKernel F lam mu q * σ q.1.1 q.2.1 q.1.2 q.2.2 *
          deriv (deriv φ) q.1.2 * (f q.1.1 q.1.2 * f q.2.1 q.2.2))) μΩ := h123.add h4
    have h12345 : Integrable (fun q : PhasePair d ↦
        eps * (fpDriftKernel F lam mu q * deriv φ q.1.2 * (f q.1.1 q.1.2 * f q.2.1 q.2.2)) +
        (Real.sqrt eps * ξ) * (σ q.1.1 q.2.1 q.1.2 q.2.2 * deriv φ q.1.2 *
          (f q.1.1 q.1.2 * f q.2.1 q.2.2)) +
        ((1 / 2 : ℝ) * eps * ξ ^ 2) * (σ q.1.1 q.2.1 q.1.2 q.2.2 ^ 2 * deriv (deriv φ) q.1.2 *
          (f q.1.1 q.1.2 * f q.2.1 q.2.2)) +
        (eps * Real.sqrt eps * ξ) * (fpDriftKernel F lam mu q * σ q.1.1 q.2.1 q.1.2 q.2.2 *
          deriv (deriv φ) q.1.2 * (f q.1.1 q.1.2 * f q.2.1 q.2.2)) +
        ((1 / 2 : ℝ) * eps ^ 2) * ((fpDriftKernel F lam mu q) ^ 2 * deriv (deriv φ) q.1.2 *
          (f q.1.1 q.1.2 * f q.2.1 q.2.2))) μΩ := h1234.add h5
    have hR_u : Integrable (fun q : PhasePair d ↦
        (φ (q.1.2 + (eps * fpDriftKernel F lam mu q +
          Real.sqrt eps * σ q.1.1 q.2.1 q.1.2 q.2.2 * ξ)) -
          taylorWithinEval φ 2 univ q.1.2
            (q.1.2 + (eps * fpDriftKernel F lam mu q +
              Real.sqrt eps * σ q.1.1 q.2.1 q.1.2 q.2.2 * ξ))) *
          (f q.1.1 q.1.2 * f q.2.1 q.2.2)) μΩ := hR_int ξ
    have hsplit : (∫ q,
        eps * (fpDriftKernel F lam mu q * deriv φ q.1.2 * (f q.1.1 q.1.2 * f q.2.1 q.2.2)) +
        (Real.sqrt eps * ξ) * (σ q.1.1 q.2.1 q.1.2 q.2.2 * deriv φ q.1.2 *
          (f q.1.1 q.1.2 * f q.2.1 q.2.2)) +
        ((1 / 2 : ℝ) * eps * ξ ^ 2) * (σ q.1.1 q.2.1 q.1.2 q.2.2 ^ 2 * deriv (deriv φ) q.1.2 *
          (f q.1.1 q.1.2 * f q.2.1 q.2.2)) +
        (eps * Real.sqrt eps * ξ) * (fpDriftKernel F lam mu q * σ q.1.1 q.2.1 q.1.2 q.2.2 *
          deriv (deriv φ) q.1.2 * (f q.1.1 q.1.2 * f q.2.1 q.2.2)) +
        ((1 / 2 : ℝ) * eps ^ 2) * ((fpDriftKernel F lam mu q) ^ 2 * deriv (deriv φ) q.1.2 *
          (f q.1.1 q.1.2 * f q.2.1 q.2.2)) +
        (φ (q.1.2 +
            (eps * fpDriftKernel F lam mu q + Real.sqrt eps * σ q.1.1 q.2.1 q.1.2 q.2.2 * ξ)) -
          taylorWithinEval φ 2 univ q.1.2
            (q.1.2 + (eps * fpDriftKernel F lam mu q +
              Real.sqrt eps * σ q.1.1 q.2.1 q.1.2 q.2.2 * ξ))) *
          (f q.1.1 q.1.2 * f q.2.1 q.2.2) ∂μΩ) =
        eps * I_A1 + (Real.sqrt eps * ξ) * I_B1 + ((1 / 2 : ℝ) * eps * ξ ^ 2) * I_B2 +
          (eps * Real.sqrt eps * ξ) * I_AB2 + ((1 / 2 : ℝ) * eps ^ 2) * I_A2 + R_int ξ := by
      have h1' : Integrable (fun q : PhasePair d ↦
          eps * (fpDriftKernel F lam mu q * deriv φ q.1.2 *
            (f q.1.1 q.1.2 * f q.2.1 q.2.2))) μΩ := h1
      have h2' : Integrable (fun q : PhasePair d ↦
          (Real.sqrt eps * ξ) * (σ q.1.1 q.2.1 q.1.2 q.2.2 * deriv φ q.1.2 *
            (f q.1.1 q.1.2 * f q.2.1 q.2.2))) μΩ := h2
      rw [integral_add h12345 hR_u, integral_add h1234 h5, integral_add h123 h4,
        integral_add h12 h3, integral_add h1' h2',
        integral_const_mul, integral_const_mul, integral_const_mul,
        integral_const_mul, integral_const_mul]
      rfl
    exact hsplit
  have hR_inner_le : ∀ ξ : ℝ, |R_int ξ| ≤ M_rest * (J_A3 + |ξ| ^ 3 * J_S3) := by
    intro ξ
    calc |R_int ξ|
        = ‖R_int ξ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ q in omegaPhase d ×ˢ omegaPhase d, ‖R q ξ * (f q.1.1 q.1.2 * f q.2.1 q.2.2)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ q in omegaPhase d ×ˢ omegaPhase d, M_rest *
            (|fpDriftKernel F lam mu q| ^ 3 * (f q.1.1 q.1.2 * f q.2.1 q.2.2) +
              |ξ| ^ 3 * (|σ q.1.1 q.2.1 q.1.2 q.2.2| ^ 3 * (f q.1.1 q.1.2 * f q.2.1 q.2.2))) := by
          refine integral_mono_ae (hR_int ξ).norm
            ((hA3_int.add (hS3.const_mul (|ξ| ^ 3))).const_mul M_rest) ?_
          filter_upwards [hP_ae_nn] with q hPq
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hPq]
          have hrc := fp_taylor_remainder_cube_bound hφ hM3 heps_pos heps_le q.1.2
            (a := fpDriftKernel F lam mu q) (b := σ q.1.1 q.2.1 q.1.2 q.2.2) (ξ := ξ)
          calc |R q ξ| * (f q.1.1 q.1.2 * f q.2.1 q.2.2)
              ≤ (M_rest * (|fpDriftKernel F lam mu q| ^ 3 +
                  |ξ| ^ 3 * |σ q.1.1 q.2.1 q.1.2 q.2.2| ^ 3)) *
                  (f q.1.1 q.1.2 * f q.2.1 q.2.2) := mul_le_mul_of_nonneg_right hrc hPq
            _ = M_rest * (|fpDriftKernel F lam mu q| ^ 3 * (f q.1.1 q.1.2 * f q.2.1 q.2.2) +
                  |ξ| ^ 3 * (|σ q.1.1 q.2.1 q.1.2 q.2.2| ^ 3 *
                    (f q.1.1 q.1.2 * f q.2.1 q.2.2))) := by ring
      _ = M_rest * (J_A3 + |ξ| ^ 3 * J_S3) := by
          rw [integral_const_mul, integral_add hA3_int (hS3.const_mul (|ξ| ^ 3)),
            integral_const_mul]
  have hR_nu_int : Integrable (fun ξp : ℝ × ℝ ↦ R_int ξp.1) νξ := by
    have hdom := ((integrable_const J_A3).add (hξ3.mul_const J_S3)).const_mul M_rest
    refine hdom.mono' ?_ (Filter.Eventually.of_forall fun ξp ↦ ?_)
    · have hT1_prod : Measurable (fun p : (ℝ × ℝ) × PhasePair d ↦
          p.2.1.2 + (eps * fpDriftKernel F lam mu p.2 +
            Real.sqrt eps * σ p.2.1.1 p.2.2.1 p.2.1.2 p.2.2.2 * p.1.1)) :=
        (measurable_snd.comp (measurable_fst.comp measurable_snd)).add
          ((measurable_const.mul (hA_meas.comp measurable_snd)).add
            ((measurable_const.mul (hσ_meas.comp measurable_snd)).mul
              (measurable_fst.comp measurable_fst)))
      have hR_prod : Measurable (fun p : (ℝ × ℝ) × PhasePair d ↦ R p.2 p.1.1) := by
        dsimp only [R]
        simp_rw [TauCeti.taylorWithinEval_univ_two]
        exact (hφ.continuous.measurable.comp hT1_prod).sub
          (((hφ.continuous.measurable.comp
              (measurable_snd.comp (measurable_fst.comp measurable_snd))).add
            ((hdφ1_meas.comp measurable_snd).mul
              (hT1_prod.sub (measurable_snd.comp (measurable_fst.comp measurable_snd))))).add
            ((measurable_const.mul (hdφ2_meas.comp measurable_snd)).mul
              ((hT1_prod.sub
                (measurable_snd.comp (measurable_fst.comp measurable_snd))).pow_const 2)))
      exact (hR_prod.aestronglyMeasurable.mul hf_meas.comp_snd).integral_prod_right'
    · rw [Real.norm_eq_abs]
      exact hR_inner_le ξp.1
  have hξ2_eq : ∫ ξp : ℝ × ℝ, ξp.1 ^ 2 ∂νξ = ∫ ξ, ξ ^ 2 ∂(νξ.map Prod.fst) :=
    (integral_map measurable_fst.aemeasurable
      ((continuous_pow 2).measurable.aestronglyMeasurable)).symm
  have hxi3_eq : ∫ ξp : ℝ × ℝ, |ξp.1| ^ 3 ∂νξ = ∫ ξ, |ξ| ^ 3 ∂(νξ.map Prod.fst) :=
    (integral_map measurable_fst.aemeasurable
      ((continuous_abs.pow 3).measurable.aestronglyMeasurable)).symm
  have hweak_eq :
      boltzmannPovznerWeak F (eps * lam) (eps * mu)
          (fun u v s s' ↦ Real.sqrt eps * σ u v s s') νξ f (fun _ T ↦ φ T) =
        eps * I_A1 + ((1 / 2 : ℝ) * eps * (∫ ξ, ξ ^ 2 ∂(νξ.map Prod.fst))) * I_B2 +
          ((1 / 2 : ℝ) * eps ^ 2) * I_A2 + ∫ ξp, R_int ξp.1 ∂νξ := by
    rw [boltzmannPovznerWeak_def]
    have hrew_outer : ∀ ξp : ℝ × ℝ,
        (∫ q in omegaPhase d ×ˢ omegaPhase d,
          (φ (tempUpdateLeft F (eps * lam) (eps * mu)
            (fun u v s s' ↦ Real.sqrt eps * σ u v s s') q.1.1 q.2.1 q.1.2 q.2.2 ξp.1) -
            φ q.1.2) * (f q.1.1 q.1.2 * f q.2.1 q.2.2)) =
        eps * I_A1 + (Real.sqrt eps * ξp.1) * I_B1 + ((1 / 2 : ℝ) * eps * ξp.1 ^ 2) * I_B2 +
          (eps * Real.sqrt eps * ξp.1) * I_AB2 + ((1 / 2 : ℝ) * eps ^ 2) * I_A2 + R_int ξp.1 :=
      fun ξp ↦ hinner_int ξp.1
    simp_rw [hrew_outer]
    have h1 : Integrable (fun _ : ℝ × ℝ ↦ eps * I_A1) νξ := integrable_const _
    have h2 : Integrable (fun ξp : ℝ × ℝ ↦ (Real.sqrt eps * ξp.1) * I_B1) νξ :=
      (hξ_id.const_mul (Real.sqrt eps)).mul_const I_B1
    have h3 : Integrable (fun ξp : ℝ × ℝ ↦ ((1 / 2 : ℝ) * eps * ξp.1 ^ 2) * I_B2) νξ :=
      (hξ2.const_mul ((1 / 2 : ℝ) * eps)).mul_const I_B2
    have h4 : Integrable (fun ξp : ℝ × ℝ ↦ (eps * Real.sqrt eps * ξp.1) * I_AB2) νξ :=
      (hξ_id.const_mul (eps * Real.sqrt eps)).mul_const I_AB2
    have h5 : Integrable (fun _ : ℝ × ℝ ↦ ((1 / 2 : ℝ) * eps ^ 2) * I_A2) νξ :=
      integrable_const _
    have h12 : Integrable (fun ξp : ℝ × ℝ ↦ eps * I_A1 + (Real.sqrt eps * ξp.1) * I_B1) νξ :=
      h1.add h2
    have h123 : Integrable (fun ξp : ℝ × ℝ ↦
        eps * I_A1 + (Real.sqrt eps * ξp.1) * I_B1 + ((1 / 2 : ℝ) * eps * ξp.1 ^ 2) * I_B2)
        νξ := h12.add h3
    have h1234 : Integrable (fun ξp : ℝ × ℝ ↦
        eps * I_A1 + (Real.sqrt eps * ξp.1) * I_B1 + ((1 / 2 : ℝ) * eps * ξp.1 ^ 2) * I_B2 +
          (eps * Real.sqrt eps * ξp.1) * I_AB2) νξ := h123.add h4
    have h12345 : Integrable (fun ξp : ℝ × ℝ ↦
        eps * I_A1 + (Real.sqrt eps * ξp.1) * I_B1 + ((1 / 2 : ℝ) * eps * ξp.1 ^ 2) * I_B2 +
          (eps * Real.sqrt eps * ξp.1) * I_AB2 + ((1 / 2 : ℝ) * eps ^ 2) * I_A2) νξ :=
      h1234.add h5
    rw [integral_add h12345 hR_nu_int, integral_add h1234 h5, integral_add h123 h4,
      integral_add h12 h3, integral_add h1 h2,
      integral_const, probReal_univ, one_smul, integral_const, probReal_univ, one_smul]
    have hi2 : ∫ ξp : ℝ × ℝ, (Real.sqrt eps * ξp.1) * I_B1 ∂νξ = 0 := by
      have hrew : ∀ ξp : ℝ × ℝ,
          (Real.sqrt eps * ξp.1) * I_B1 = ξp.1 * (Real.sqrt eps * I_B1) := fun _ ↦ by ring
      simp_rw [hrew]
      rw [integral_mul_const, hξ_id_mean, zero_mul]
    have hi4 : ∫ ξp : ℝ × ℝ, (eps * Real.sqrt eps * ξp.1) * I_AB2 ∂νξ = 0 := by
      have hrew : ∀ ξp : ℝ × ℝ,
          (eps * Real.sqrt eps * ξp.1) * I_AB2 = ξp.1 * (eps * Real.sqrt eps * I_AB2) :=
        fun _ ↦ by ring
      simp_rw [hrew]
      rw [integral_mul_const, hξ_id_mean, zero_mul]
    have hi3 : ∫ ξp : ℝ × ℝ, ((1 / 2 : ℝ) * eps * ξp.1 ^ 2) * I_B2 ∂νξ =
        ((1 / 2 : ℝ) * eps * (∫ ξ, ξ ^ 2 ∂(νξ.map Prod.fst))) * I_B2 := by
      rw [integral_mul_const, integral_const_mul, hξ2_eq]
    rw [hi2, hi3, hi4]; ring
  have hdiff_eq :
      rescaledBoltzmannPovznerWeak F lam mu eps σ νξ f φ -
        tempFPWeakOperator F lam mu σ νξ f φ =
      eps * ((1 / 2 : ℝ) * I_A2) + eps⁻¹ * ∫ ξp, R_int ξp.1 ∂νξ := by
    rw [rescaledBoltzmannPovznerWeak_def, hweak_eq, tempFPWeakOperator_def]
    have hfp : tempFPWeakOperator F lam mu σ νξ f φ =
        I_A1 + (1 / 2 : ℝ) * (∫ ξ, ξ ^ 2 ∂(νξ.map Prod.fst)) * I_B2 := by
      dsimp only [I_A1, I_B2]; rw [hAdφ1_eq, tempFPWeakOperator_def]
    rw [← tempFPWeakOperator_def, hfp]
    calc eps⁻¹ * (eps * I_A1 +
            ((1 / 2 : ℝ) * eps * (∫ ξ, ξ ^ 2 ∂(νξ.map Prod.fst))) * I_B2 +
            ((1 / 2 : ℝ) * eps ^ 2) * I_A2 + ∫ ξp, R_int ξp.1 ∂νξ) -
          (I_A1 + (1 / 2 : ℝ) * (∫ ξ, ξ ^ 2 ∂(νξ.map Prod.fst)) * I_B2)
        = (eps⁻¹ * eps) * I_A1 +
            (eps⁻¹ * eps) * ((1 / 2 : ℝ) * (∫ ξ, ξ ^ 2 ∂(νξ.map Prod.fst)) * I_B2) +
            (eps⁻¹ * eps) * (eps * ((1 / 2 : ℝ) * I_A2)) +
            eps⁻¹ * (∫ ξp, R_int ξp.1 ∂νξ) -
            (I_A1 + (1 / 2 : ℝ) * (∫ ξ, ξ ^ 2 ∂(νξ.map Prod.fst)) * I_B2) := by ring
      _ = eps * ((1 / 2 : ℝ) * I_A2) + eps⁻¹ * ∫ ξp, R_int ξp.1 ∂νξ := by
          rw [inv_mul_cancel₀ heps_pos.ne']; ring
  let C1 := (2 * M3 / 3) * (J_A3 + (∫ ξ, |ξ| ^ 3 ∂(νξ.map Prod.fst)) * J_S3)
  let C2 := (1 / 2 : ℝ) * ∫ q in omegaPhase d ×ˢ omegaPhase d,
    |(fpDriftKernel F lam mu q) ^ 2 * deriv (deriv φ) q.1.2 * (f q.1.1 q.1.2 * f q.2.1 q.2.2)|
  have hint_le : |∫ ξp, R_int ξp.1 ∂νξ| ≤
    M_rest * (J_A3 + (∫ ξ, |ξ| ^ 3 ∂(νξ.map Prod.fst)) * J_S3) := by
    calc |∫ ξp, R_int ξp.1 ∂νξ|
        = ‖∫ ξp, R_int ξp.1 ∂νξ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ ξp, ‖R_int ξp.1‖ ∂νξ := norm_integral_le_integral_norm _
      _ ≤ ∫ ξp : ℝ × ℝ, M_rest * (J_A3 + |ξp.1| ^ 3 * J_S3) ∂νξ := by
          refine integral_mono_ae hR_nu_int.norm
            (((integrable_const J_A3).add (hξ3.mul_const J_S3)).const_mul M_rest)
            (Filter.Eventually.of_forall fun ξp ↦ ?_)
          dsimp only
          rw [Real.norm_eq_abs]; exact hR_inner_le ξp.1
      _ = M_rest * (J_A3 + (∫ ξ, |ξ| ^ 3 ∂(νξ.map Prod.fst)) * J_S3) := by
          rw [integral_const_mul, integral_add (integrable_const J_A3) (hξ3.mul_const J_S3),
            integral_const, probReal_univ, one_smul, integral_mul_const, hxi3_eq]
  have hR_nu_le : |eps⁻¹ * ∫ ξp, R_int ξp.1 ∂νξ| ≤ C1 * Real.sqrt eps := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr heps_pos)]
    calc eps⁻¹ * |∫ ξp, R_int ξp.1 ∂νξ|
        ≤ eps⁻¹ * (M_rest * (J_A3 + (∫ ξ, |ξ| ^ 3 ∂(νξ.map Prod.fst)) * J_S3)) :=
          mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr heps_pos.le)
      _ = (eps⁻¹ * eps) * (C1 * Real.sqrt eps) := by dsimp only [C1, M_rest]; ring
      _ = C1 * Real.sqrt eps := by rw [inv_mul_cancel₀ heps_pos.ne', one_mul]
  have hA2_le : |eps * ((1 / 2 : ℝ) * I_A2)| ≤ C2 * eps := by
    rw [abs_mul, abs_of_pos heps_pos, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hIA2 : |I_A2| ≤ ∫ q in omegaPhase d ×ˢ omegaPhase d,
        |(fpDriftKernel F lam mu q) ^ 2 * deriv (deriv φ) q.1.2 *
          (f q.1.1 q.1.2 * f q.2.1 q.2.2)| := by
      rw [← Real.norm_eq_abs]
      exact norm_integral_le_integral_norm _
    calc eps * ((1 / 2 : ℝ) * |I_A2|)
        ≤ eps * ((1 / 2 : ℝ) * ∫ q in omegaPhase d ×ˢ omegaPhase d,
            |(fpDriftKernel F lam mu q) ^ 2 * deriv (deriv φ) q.1.2 *
              (f q.1.1 q.1.2 * f q.2.1 q.2.2)|) := by gcongr
      _ = C2 * eps := by dsimp only [C2]; ring
  rw [hdiff_eq]
  calc |eps * ((1 / 2 : ℝ) * I_A2) + eps⁻¹ * ∫ ξp, R_int ξp.1 ∂νξ|
      ≤ |eps * ((1 / 2 : ℝ) * I_A2)| + |eps⁻¹ * ∫ ξp, R_int ξp.1 ∂νξ| := abs_add_le _ _
    _ ≤ C2 * eps + C1 * Real.sqrt eps := add_le_add hA2_le hR_nu_le
    _ = C1 * Real.sqrt eps + C2 * eps := add_comm _ _

/-- **Grazing-collision Fokker–Planck limit (Section 3.2.3, Eqs. (3.22)–(3.25))**:
for any test function $\varphi \in C^3_b(\mathbb{R})$ with bounded derivatives up to order $3$,
zero-mean finite-third-moment noise ($\mathbb{E}[\xi] = 0$, $\mathbb{E}[|\xi|^3] < \infty$), and
a nonnegative density $f$ on $\Omega$ with finite third temperature-difference and noise-amplitude
moments against $f \otimes f$, the rescaled weak Boltzmann–Povzner operator converges to the
weak Fokker–Planck operator `Papers.«arxiv-2512.13522».tempFPWeakOperator` as
$\varepsilon \to 0^+$. -/
theorem tendsto_rescaledBoltzmannPovznerWeak {d : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : Measurable F) (lam mu : ℝ)
    {σ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ}
    (hσ_meas : Measurable
      (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
        σ q.1.1 q.2.1 q.1.2 q.2.2))
    (νξ : Measure (ℝ × ℝ)) [IsProbabilityMeasure νξ]
    (hξ_mean : ∫ ξ, ξ ∂(νξ.map Prod.fst) = 0)
    (hξ_cube : Integrable (fun ξ : ℝ ↦ |ξ| ^ 3) (νξ.map Prod.fst))
    {f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hf_nonneg : ∀ p ∈ omegaPhase d, 0 ≤ f p.1 p.2)
    (hf_meas : AEStronglyMeasurable
      (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
        f q.1.1 q.1.2 * f q.2.1 q.2.2)
      ((volume.prod volume).restrict (omegaPhase d ×ˢ omegaPhase d)))
    (hint_T : ∀ k ∈ ({1, 2, 3} : Finset ℕ), IntegrableOn
      (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
        |q.1.2 - q.2.2| ^ k * (f q.1.1 q.1.2 * f q.2.1 q.2.2))
      (omegaPhase d ×ˢ omegaPhase d))
    (hint_σ : ∀ k ∈ ({1, 2, 3} : Finset ℕ), IntegrableOn
      (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
        |σ q.1.1 q.2.1 q.1.2 q.2.2| ^ k * (f q.1.1 q.1.2 * f q.2.1 q.2.2))
      (omegaPhase d ×ˢ omegaPhase d))
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 3 φ)
    (hφ1 : ∃ M1 : ℝ, ∀ T, |deriv φ T| ≤ M1)
    (hφ2 : ∃ M2 : ℝ, ∀ T, |deriv (deriv φ) T| ≤ M2)
    (hφ3 : ∃ M3 : ℝ, ∀ T, |iteratedDeriv 3 φ T| ≤ M3) :
    Tendsto (fun eps ↦ rescaledBoltzmannPovznerWeak F lam mu eps σ νξ f φ)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (tempFPWeakOperator F lam mu σ νξ f φ)) := by
  obtain ⟨M1_raw, hM1_raw⟩ := hφ1
  obtain ⟨M2_raw, hM2_raw⟩ := hφ2
  obtain ⟨M3_raw, hM3_raw⟩ := hφ3
  let M1 : ℝ := max M1_raw 0
  let M2 : ℝ := max M2_raw 0
  let M3 : ℝ := max M3_raw 0
  have hM1 : ∀ T, |deriv φ T| ≤ M1 := fun T ↦ (hM1_raw T).trans (le_max_left _ _)
  have hM2 : ∀ T, |deriv (deriv φ) T| ≤ M2 := fun T ↦ (hM2_raw T).trans (le_max_left _ _)
  have hM3 : ∀ T, |iteratedDeriv 3 φ T| ≤ M3 := fun T ↦ (hM3_raw T).trans (le_max_left _ _)
  have hT1 : IntegrableOn (fun q : PhasePair d ↦ |q.1.2 - q.2.2| * (f q.1.1 q.1.2 * f q.2.1 q.2.2))
      (omegaPhase d ×ˢ omegaPhase d) := by
    simpa only [pow_one] using hint_T 1 (by simp)
  have hT2 := hint_T 2 (by simp)
  have hT3 := hint_T 3 (by simp)
  have hS1 : IntegrableOn
      (fun q : PhasePair d ↦ |σ q.1.1 q.2.1 q.1.2 q.2.2| * (f q.1.1 q.1.2 * f q.2.1 q.2.2))
      (omegaPhase d ×ˢ omegaPhase d) := by
    simpa only [pow_one] using hint_σ 1 (by simp)
  have hS2 := hint_σ 2 (by simp)
  have hS3 := hint_σ 3 (by simp)
  have hξ1_map : Integrable (fun ξ : ℝ ↦ |ξ|) (νξ.map Prod.fst) :=
    ((integrable_const (1 : ℝ)).add hξ_cube).mono' continuous_abs.measurable.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ ↦ by
        rw [Real.norm_eq_abs, abs_abs]; exact abs_le_one_add_abs_cube ξ)
  have hξ2_map : Integrable (fun ξ : ℝ ↦ ξ ^ 2) (νξ.map Prod.fst) :=
    ((integrable_const (1 : ℝ)).add hξ_cube).mono'
      (measurable_id.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ξ)]; exact sq_le_one_add_abs_cube ξ)
  have hξ_id_map : Integrable (fun ξ : ℝ ↦ ξ) (νξ.map Prod.fst) :=
    hξ1_map.mono' measurable_id.aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ ↦ by rw [Real.norm_eq_abs])
  have hξ2 : Integrable (fun ξp : ℝ × ℝ ↦ ξp.1 ^ 2) νξ :=
    (integrable_map_measure (measurable_id.pow_const 2).aestronglyMeasurable
      measurable_fst.aemeasurable).mp hξ2_map
  have hξ3 : Integrable (fun ξp : ℝ × ℝ ↦ |ξp.1| ^ 3) νξ :=
    (integrable_map_measure (continuous_abs.measurable.pow_const 3).aestronglyMeasurable
      measurable_fst.aemeasurable).mp hξ_cube
  have hξ_id : Integrable (fun ξp : ℝ × ℝ ↦ ξp.1) νξ :=
    (integrable_map_measure measurable_id.aestronglyMeasurable
      measurable_fst.aemeasurable).mp hξ_id_map
  have hξ_id_mean : ∫ ξp : ℝ × ℝ, ξp.1 ∂νξ = 0 := by
    change ∫ ξp : ℝ × ℝ, id ξp.1 ∂νξ = 0
    rw [← integral_map measurable_fst.aemeasurable aestronglyMeasurable_id]
    exact hξ_mean
  have hA_meas := measurable_fpDriftKernel hF lam mu
  have hA_abs_meas : Measurable (fun q : PhasePair d ↦ |fpDriftKernel F lam mu q|) :=
    continuous_abs.measurable.comp hA_meas
  have hσ_abs_meas : Measurable (fun q : PhasePair d ↦ |σ q.1.1 q.2.1 q.1.2 q.2.2|) :=
    continuous_abs.measurable.comp hσ_meas
  have hχ_meas := measurable_castChi_omegaProd hF
  have hTdiff_meas : Measurable (fun q : PhasePair d ↦ q.1.2 - q.2.2) :=
    (measurable_snd.comp measurable_fst).sub (measurable_snd.comp measurable_snd)
  have hdφ1_cont : Continuous (deriv φ) :=
    (hφ.continuous_deriv (by decide)).congr fun _ ↦ rfl
  have hdφ2_cont : Continuous (deriv (deriv φ)) := by
    have h2 : ContDiff ℝ 2 (deriv φ) := by
      rw [show (3 : WithTop ℕ∞) = 2 + 1 from rfl] at hφ
      exact (contDiff_succ_iff_deriv.mp hφ).2.2
    exact h2.continuous_deriv (by decide)
  have hdφ1_meas : Measurable (fun q : PhasePair d ↦ deriv φ q.1.2) :=
    hdφ1_cont.measurable.comp (measurable_snd.comp measurable_fst)
  have hdφ2_meas : Measurable (fun q : PhasePair d ↦ deriv (deriv φ) q.1.2) :=
    hdφ2_cont.measurable.comp (measurable_snd.comp measurable_fst)
  let cLM : ℝ := |lam| + |mu|
  have hΩ_meas : MeasurableSet (omegaProd d) :=
    (measurableSet_omegaPhase d).prod (measurableSet_omegaPhase d)
  have hA1_int := integrableOn_omegaProd_of_bound (g := fun q ↦ |fpDriftKernel F lam mu q|)
    (M := fun q ↦ cLM * |q.1.2 - q.2.2|)
    hf_nonneg hf_meas hA_abs_meas.aestronglyMeasurable
    (IntegrableOn.congr_fun (hT1.const_mul cLM)
      (fun q _ ↦ by dsimp only [pairDensity]; ring) hΩ_meas)
    fun q _ ↦ by rw [abs_abs]; exact abs_fpDriftKernel_le F lam mu q
  have hA2_int := integrableOn_omegaProd_of_bound
    (g := fun q ↦ (fpDriftKernel F lam mu q) ^ 2)
    (M := fun q ↦ cLM ^ 2 * |q.1.2 - q.2.2| ^ 2)
    hf_nonneg hf_meas (hA_meas.pow_const 2).aestronglyMeasurable
    (IntegrableOn.congr_fun (hT2.const_mul (cLM ^ 2))
      (fun q _ ↦ by dsimp only [pairDensity]; ring) hΩ_meas)
    fun q _ ↦ by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs (fpDriftKernel F lam mu q)]
      calc |fpDriftKernel F lam mu q| ^ 2
          ≤ (cLM * |q.1.2 - q.2.2|) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) (abs_fpDriftKernel_le F lam mu q) 2
        _ = cLM ^ 2 * |q.1.2 - q.2.2| ^ 2 := by ring
  have hA3_int := integrableOn_omegaProd_of_bound (g := fun q ↦ |fpDriftKernel F lam mu q| ^ 3)
    (M := fun q ↦ cLM ^ 3 * |q.1.2 - q.2.2| ^ 3)
    hf_nonneg hf_meas (hA_abs_meas.pow_const 3).aestronglyMeasurable
    (IntegrableOn.congr_fun (hT3.const_mul (cLM ^ 3))
      (fun q _ ↦ by dsimp only [pairDensity]; ring) hΩ_meas)
    fun q _ ↦ by
      rw [abs_of_nonneg (pow_nonneg (abs_nonneg _) 3)]
      calc |fpDriftKernel F lam mu q| ^ 3
          ≤ (cLM * |q.1.2 - q.2.2|) ^ 3 :=
            pow_le_pow_left₀ (abs_nonneg _) (abs_fpDriftKernel_le F lam mu q) 3
        _ = cLM ^ 3 * |q.1.2 - q.2.2| ^ 3 := by ring
  have hAB_dom : IntegrableOn
      (fun q : PhasePair d ↦
        ((1 / 2 : ℝ) * ((fpDriftKernel F lam mu q) ^ 2 + |σ q.1.1 q.2.1 q.1.2 q.2.2| ^ 2)) *
          pairDensity f q)
      (omegaProd d) := by
    have hsum := (hA2_int.add hS2).const_mul (1 / 2 : ℝ)
    refine IntegrableOn.congr_fun hsum (fun q _ ↦ ?_) hΩ_meas
    dsimp only [pairDensity, Pi.add_apply]
    ring
  have hAB_int := integrableOn_omegaProd_of_bound
    (g := fun q ↦ |fpDriftKernel F lam mu q| * |σ q.1.1 q.2.1 q.1.2 q.2.2|)
    (M := fun q ↦
      (1 / 2 : ℝ) * ((fpDriftKernel F lam mu q) ^ 2 + |σ q.1.1 q.2.1 q.1.2 q.2.2| ^ 2))
    hf_nonneg hf_meas (hA_abs_meas.mul hσ_abs_meas).aestronglyMeasurable
    hAB_dom fun q _ ↦ by
      rw [abs_mul, abs_abs, abs_abs]
      have : 0 ≤ (|fpDriftKernel F lam mu q| - |σ q.1.1 q.2.1 q.1.2 q.2.2|) ^ 2 := sq_nonneg _
      have hsqA : |fpDriftKernel F lam mu q| ^ 2 = (fpDriftKernel F lam mu q) ^ 2 := sq_abs _
      linarith
  have hAdφ1_int := integrableOn_omegaProd_of_bound
    (g := fun q ↦ fpDriftKernel F lam mu q * deriv φ q.1.2)
    (M := fun q ↦ M1 * |fpDriftKernel F lam mu q|)
    hf_nonneg hf_meas (hA_meas.mul hdφ1_meas).aestronglyMeasurable
    (IntegrableOn.congr_fun (hA1_int.const_mul M1)
      (fun q _ ↦ by dsimp only [pairDensity]; ring) hΩ_meas)
    fun q _ ↦ by
      rw [abs_mul, mul_comm M1]
      exact mul_le_mul_of_nonneg_left (hM1 q.1.2) (abs_nonneg _)
  have hBdφ1_int := integrableOn_omegaProd_of_bound
    (g := fun q ↦ σ q.1.1 q.2.1 q.1.2 q.2.2 * deriv φ q.1.2)
    (M := fun q ↦ M1 * |σ q.1.1 q.2.1 q.1.2 q.2.2|)
    hf_nonneg hf_meas (hσ_meas.mul hdφ1_meas).aestronglyMeasurable
    (IntegrableOn.congr_fun (hS1.const_mul M1)
      (fun q _ ↦ by dsimp only [pairDensity]; ring) hΩ_meas)
    fun q _ ↦ by
      rw [abs_mul, mul_comm M1]
      exact mul_le_mul_of_nonneg_left (hM1 q.1.2) (abs_nonneg _)
  have hB2dφ2_int := integrableOn_omegaProd_of_bound
    (g := fun q ↦ (σ q.1.1 q.2.1 q.1.2 q.2.2) ^ 2 * deriv (deriv φ) q.1.2)
    (M := fun q ↦ M2 * |σ q.1.1 q.2.1 q.1.2 q.2.2| ^ 2)
    hf_nonneg hf_meas ((hσ_meas.pow_const 2).mul hdφ2_meas).aestronglyMeasurable
    (IntegrableOn.congr_fun (hS2.const_mul M2)
      (fun q _ ↦ by dsimp only [pairDensity]; ring) hΩ_meas)
    fun q _ ↦ by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _), ← sq_abs (σ q.1.1 q.2.1 q.1.2 q.2.2), mul_comm M2]
      exact mul_le_mul_of_nonneg_left (hM2 q.1.2) (sq_nonneg _)
  have hABdφ2_int := integrableOn_omegaProd_of_bound
    (g := fun q ↦ fpDriftKernel F lam mu q * σ q.1.1 q.2.1 q.1.2 q.2.2 * deriv (deriv φ) q.1.2)
    (M := fun q ↦ M2 * (|fpDriftKernel F lam mu q| * |σ q.1.1 q.2.1 q.1.2 q.2.2|))
    hf_nonneg hf_meas ((hA_meas.mul hσ_meas).mul hdφ2_meas).aestronglyMeasurable
    (IntegrableOn.congr_fun (hAB_int.const_mul M2)
      (fun q _ ↦ by dsimp only [pairDensity]; ring) hΩ_meas)
    fun q _ ↦ by
      rw [abs_mul, abs_mul, mul_comm M2]
      exact mul_le_mul_of_nonneg_left (hM2 q.1.2) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hA2dφ2_int := integrableOn_omegaProd_of_bound
    (g := fun q ↦ (fpDriftKernel F lam mu q) ^ 2 * deriv (deriv φ) q.1.2)
    (M := fun q ↦ M2 * (fpDriftKernel F lam mu q) ^ 2)
    hf_nonneg hf_meas ((hA_meas.pow_const 2).mul hdφ2_meas).aestronglyMeasurable
    (IntegrableOn.congr_fun (hA2_int.const_mul M2)
      (fun q _ ↦ by dsimp only [pairDensity]; ring) hΩ_meas)
    fun q _ ↦ by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _), mul_comm M2]
      exact mul_le_mul_of_nonneg_left (hM2 q.1.2) (sq_nonneg _)
  have hdrift_fwd_int := integrableOn_omegaProd_of_bound
    (g := fun q ↦ (q.1.2 - q.2.2) * castChi F q.1.1 q.2.1 q.1.2 q.2.2 * deriv φ q.1.2)
    (M := fun q ↦ M1 * |q.1.2 - q.2.2|)
    hf_nonneg hf_meas ((hTdiff_meas.mul hχ_meas).mul hdφ1_meas).aestronglyMeasurable
    (IntegrableOn.congr_fun (hT1.const_mul M1)
      (fun q _ ↦ by dsimp only [pairDensity]; ring) hΩ_meas)
    fun q _ ↦ by
      rw [abs_mul, abs_mul, abs_of_nonneg (castChi_nonneg _ _ _ _ _)]
      calc |q.1.2 - q.2.2| * castChi F q.1.1 q.2.1 q.1.2 q.2.2 * |deriv φ q.1.2|
          ≤ |q.1.2 - q.2.2| * 1 * M1 := by
            gcongr
            · exact castChi_le_one _ _ _ _ _
            · exact hM1 q.1.2
        _ = M1 * |q.1.2 - q.2.2| := by ring
  have hdrift_rev_int := integrableOn_omegaProd_of_bound
    (g := fun q ↦ (q.1.2 - q.2.2) * castChi F q.2.1 q.1.1 q.2.2 q.1.2 * deriv φ q.1.2)
    (M := fun q ↦ M1 * |q.1.2 - q.2.2|)
    hf_nonneg hf_meas
    ((hTdiff_meas.mul (hχ_meas.comp measurable_swap)).mul hdφ1_meas).aestronglyMeasurable
    (IntegrableOn.congr_fun (hT1.const_mul M1)
      (fun q _ ↦ by dsimp only [pairDensity]; ring) hΩ_meas)
    fun q _ ↦ by
      rw [abs_mul, abs_mul, abs_of_nonneg (castChi_nonneg _ _ _ _ _)]
      calc |q.1.2 - q.2.2| * castChi F q.2.1 q.1.1 q.2.2 q.1.2 * |deriv φ q.1.2|
          ≤ |q.1.2 - q.2.2| * 1 * M1 := by
            gcongr
            · exact castChi_le_one _ _ _ _ _
            · exact hM1 q.1.2
        _ = M1 * |q.1.2 - q.2.2| := by ring
  have hAdφ1_eq := fp_drift_integral_swap F lam mu f φ hdrift_fwd_int hdrift_rev_int
  let C1 := (2 * M3 / 3) *
    ((∫ q in omegaPhase d ×ˢ omegaPhase d,
        |fpDriftKernel F lam mu q| ^ 3 * (f q.1.1 q.1.2 * f q.2.1 q.2.2)) +
      (∫ ξ, |ξ| ^ 3 ∂(νξ.map Prod.fst)) *
        (∫ q in omegaPhase d ×ˢ omegaPhase d,
          |σ q.1.1 q.2.1 q.1.2 q.2.2| ^ 3 * (f q.1.1 q.1.2 * f q.2.1 q.2.2)))
  let C2 := (1 / 2 : ℝ) * ∫ q in omegaPhase d ×ˢ omegaPhase d,
    |(fpDriftKernel F lam mu q) ^ 2 * deriv (deriv φ) q.1.2 * (f q.1.1 q.1.2 * f q.2.1 q.2.2)|
  have hlim_bound : Tendsto (fun eps : ℝ ↦ C1 * Real.sqrt eps + C2 * eps)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hsqrt_tendsto : Tendsto Real.sqrt (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hc : ContinuousAt Real.sqrt 0 := Real.continuous_sqrt.continuousAt
      rw [ContinuousAt, Real.sqrt_zero] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    have hid_tendsto : Tendsto (fun eps : ℝ ↦ eps) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [mul_zero, add_zero] using
      (hsqrt_tendsto.const_mul C1).add (hid_tendsto.const_mul C2)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' ?_ ?_ hlim_bound
  · exact Filter.Eventually.of_forall fun _ ↦ norm_nonneg _
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with eps heps
    rw [Real.norm_eq_abs]
    exact fp_rescaled_error_le hF lam mu hσ_meas νξ hξ_id hξ_id_mean hξ2 hξ3
      hf_nonneg hf_meas hA3_int hS3 hφ hAdφ1_int hBdφ1_int hB2dφ2_int hABdφ2_int hA2dφ2_int
      hAdφ1_eq hM3 heps.1 heps.2.le

/-- Cooling Fokker–Planck drift coefficient $B[f](T) = \frac{1}{2}\int_{0 < T_* < T}
(T - T_*)\,F(T_*)\,dT_*$ (cf. Eq. (3.28)). -/
@[expose] def tempFPDriftCoeff {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (T : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ T' in Set.Ioo (0 : ℝ) T, (T - T') * tempMarginal f T'

/-- Definitional unfolding of `Papers.«arxiv-2512.13522».tempFPDriftCoeff`. -/
theorem tempFPDriftCoeff_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (T : ℝ) :
    tempFPDriftCoeff f T =
      (1 / 2 : ℝ) * ∫ T' in Set.Ioo (0 : ℝ) T, (T - T') * tempMarginal f T' := rfl

/-- Warming Fokker–Planck drift coefficient $\widetilde{B}[f](T) = \frac{1}{2}\int_{T_* > T}
(T_* - T)\,F(T_*)\,dT_*$ governing interactions with warmer particles $T_* > T$. -/
@[expose] def tempFPWarmDriftCoeff {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (T : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ T' in Set.Ioi T, (T' - T) * tempMarginal f T'

/-- Definitional unfolding of `Papers.«arxiv-2512.13522».tempFPWarmDriftCoeff`. -/
theorem tempFPWarmDriftCoeff_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (T : ℝ) :
    tempFPWarmDriftCoeff f T =
      (1 / 2 : ℝ) * ∫ T' in Set.Ioi T, (T' - T) * tempMarginal f T' := rfl

/-- Fokker–Planck temperature diffusion coefficient
$D[f](T) = F(T)^{-1} \int_{\mathbb{R}^+} \iint_{\mathbb{R}^d \times \mathbb{R}^d}
\sigma(x, x_*, T, T_*)^2\,f(x, T)\,f(x_*, T_*)\,dx\,dx_*\,dT_*$ (cf. Eq. (3.29)). -/
@[expose] def tempFPDiffusionCoeff {d : ℕ}
    (σ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (T : ℝ) : ℝ :=
  (tempMarginal f T)⁻¹ * ∫ T' in Set.Ioi (0 : ℝ),
    ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      (σ p.1 p.2 T T') ^ 2 * (f p.1 T * f p.2 T')

/-- Definitional unfolding of `Papers.«arxiv-2512.13522».tempFPDiffusionCoeff`. -/
theorem tempFPDiffusionCoeff_def {d : ℕ}
    (σ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (T : ℝ) :
    tempFPDiffusionCoeff σ f T =
      (tempMarginal f T)⁻¹ * ∫ T' in Set.Ioi (0 : ℝ),
        ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          (σ p.1 p.2 T T') ^ 2 * (f p.1 T * f p.2 T') := rfl

private lemma tempFP_cool_sec_integral (G : ℝ → ℝ) (dφ T : ℝ) :
    (∫ T' in Set.Ioi (0 : ℝ),
      Set.indicator {r : ℝ × ℝ | r.2 < r.1}
        (fun p ↦ (p.1 - p.2) * dφ * (G p.1 * G p.2)) (T, T')) =
    dφ * ((∫ T' in Set.Ioo (0 : ℝ) T, (T - T') * G T') * G T) := by
  have hsec : ∀ T' : ℝ,
      Set.indicator {r : ℝ × ℝ | r.2 < r.1}
        (fun p ↦ (p.1 - p.2) * dφ * (G p.1 * G p.2)) (T, T') =
      (dφ * G T) * Set.indicator (Set.Iio T) (fun s ↦ (T - s) * G s) T' := by
    intro T'
    by_cases hlt : T' < T
    · rw [Set.indicator_of_mem (show (T, T') ∈ {r : ℝ × ℝ | r.2 < r.1} from hlt),
        Set.indicator_of_mem (show T' ∈ Set.Iio T from hlt)]
      ring
    · rw [Set.indicator_of_notMem (show (T, T') ∉ {r : ℝ × ℝ | r.2 < r.1} from hlt),
        Set.indicator_of_notMem (show T' ∉ Set.Iio T from hlt), mul_zero]
  simp_rw [hsec]
  rw [integral_const_mul, setIntegral_indicator measurableSet_Iio, Set.Ioi_inter_Iio]
  ring

private lemma tempFP_warm_sec_integral (G : ℝ → ℝ) (dφ : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    (∫ T' in Set.Ioi (0 : ℝ),
      Set.indicator {r : ℝ × ℝ | r.2 < r.1}
        (fun p ↦ (p.1 - p.2) * dφ * (G p.1 * G p.2)) (T', T)) =
    dφ * ((∫ T' in Set.Ioi T, (T' - T) * G T') * G T) := by
  have hsec : ∀ T' : ℝ,
      Set.indicator {r : ℝ × ℝ | r.2 < r.1}
        (fun p ↦ (p.1 - p.2) * dφ * (G p.1 * G p.2)) (T', T) =
      (dφ * G T) * Set.indicator (Set.Ioi T) (fun s ↦ (s - T) * G s) T' := by
    intro T'
    by_cases hlt : T < T'
    · rw [Set.indicator_of_mem (show (T', T) ∈ {r : ℝ × ℝ | r.2 < r.1} from hlt),
        Set.indicator_of_mem (show T' ∈ Set.Ioi T from hlt)]
      ring
    · rw [Set.indicator_of_notMem (show (T', T) ∉ {r : ℝ × ℝ | r.2 < r.1} from hlt),
        Set.indicator_of_notMem (show T' ∉ Set.Ioi T from hlt), mul_zero]
  simp_rw [hsec]
  rw [integral_const_mul, setIntegral_indicator measurableSet_Ioi,
    Set.Ioi_inter_Ioi, sup_eq_right.mpr hT]
  ring

/-- **Separable tie-free reduction of the weak temperature Fokker–Planck drift (Section 3.2.3)**:
for a separable density $f(x, T) = \rho(x)\,G(T)$ with $\int_{\mathbb{R}^d} \rho(x)\,dx = 1$
and zero objective tie mass $\iint_{\{\mathcal{F}(x) = \mathcal{F}(x_*)\}} \rho(x)\,\rho(x_*)
\,dx\,dx_* = 0$, the weak Fokker–Planck drift integral reduces to
$$\int_0^\infty \varphi'(T)\,\bigl(\mu\,\widetilde{B}[f](T) - \lambda\,B[f](T)\bigr)\,
F(T)\,dT,$$
specializing at $\mu = 0$ to $-\lambda\int_0^\infty \varphi'(T)\,B[f](T)\,F(T)\,dT$. -/
theorem tempFPDriftWeak_separable {d : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : Measurable F) (lam mu : ℝ)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} {G : ℝ → ℝ}
    (hρ_nonneg : ∀ x, 0 ≤ ρ x) (hρ_int : Integrable ρ) (hρ_mass : ∫ x, ρ x = 1)
    (hρ_tie : ∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      Set.indicator {p | F p.1 = F p.2} (fun p ↦ ρ p.1 * ρ p.2) q = 0)
    (hG_nonneg : ∀ T ∈ Set.Ioi (0 : ℝ), 0 ≤ G T)
    (hG0 : IntegrableOn G (Set.Ioi (0 : ℝ)))
    (hG1 : IntegrableOn (fun T : ℝ ↦ T * G T) (Set.Ioi (0 : ℝ)))
    {φ : ℝ → ℝ} (hφ_meas : Measurable (deriv φ))
    (hφ1 : ∃ M1 : ℝ, ∀ T, |deriv φ T| ≤ M1) :
    let f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ := fun x T ↦ ρ x * G T
    (∫ q in omegaPhase d ×ˢ omegaPhase d,
      (q.1.2 - q.2.2) * castChi F q.1.1 q.2.1 q.1.2 q.2.2 *
        (mu * deriv φ q.2.2 - lam * deriv φ q.1.2) *
        (f q.1.1 q.1.2 * f q.2.1 q.2.2)) =
    ∫ T in Set.Ioi (0 : ℝ),
      deriv φ T * ((mu * tempFPWarmDriftCoeff f T - lam * tempFPDriftCoeff f T) *
        tempMarginal f T) := by
  dsimp only
  obtain ⟨M1_raw, hM1_raw⟩ := hφ1
  let M1 : ℝ := max M1_raw 0
  have hM1 : ∀ T, |deriv φ T| ≤ M1 := fun T ↦ (hM1_raw T).trans (le_max_left _ _)
  let μIoi : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  have hae_mem : ∀ᵐ r : ℝ × ℝ ∂(μIoi.prod μIoi),
      r ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) := by
    dsimp only [μIoi]
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)
  have hF_marg : ∀ T, tempMarginal (fun x S ↦ ρ x * G S) T = G T := fun T ↦ by
    rw [tempMarginal_separable, hρ_mass, one_mul]
  have hspatial_half :
      (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        Set.indicator {q | F q.1 < F q.2} (fun q ↦ ρ q.1 * ρ q.2) p) = 1 / 2 := by
    rw [(integral_indicator_lt_bounds hρ_nonneg hρ_int hF).2.mpr hρ_tie,
      Measure.volume_eq_prod, MeasureTheory.integral_prod_mul, hρ_mass]
    ring
  have hG_abs_prod : Integrable
      (fun r : ℝ × ℝ ↦ |r.1 - r.2| * (G r.1 * G r.2)) (μIoi.prod μIoi) := by
    have h10 : Integrable (fun r : ℝ × ℝ ↦ (r.1 * G r.1) * G r.2) (μIoi.prod μIoi) :=
      hG1.mul_prod hG0
    have h01 : Integrable (fun r : ℝ × ℝ ↦ G r.1 * (r.2 * G r.2)) (μIoi.prod μIoi) :=
      hG0.mul_prod hG1
    refine (h10.add h01).mono'
      (((continuous_fst.sub continuous_snd).abs.measurable.aestronglyMeasurable).mul
        (hG0.mul_prod hG0).aestronglyMeasurable) ?_
    filter_upwards [hae_mem] with r hr
    rcases hr with ⟨hr1, hr2⟩
    have hG1_nn : 0 ≤ G r.1 := hG_nonneg r.1 hr1
    have hG2_nn : 0 ≤ G r.2 := hG_nonneg r.2 hr2
    rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (mul_nonneg hG1_nn hG2_nn)]
    have habs : |r.1 - r.2| ≤ r.1 + r.2 := by
      calc |r.1 - r.2| ≤ |r.1| + |r.2| := abs_sub r.1 r.2
        _ = r.1 + r.2 := by rw [abs_of_nonneg hr1.out.le, abs_of_nonneg hr2.out.le]
    calc |r.1 - r.2| * (G r.1 * G r.2)
        ≤ (r.1 + r.2) * (G r.1 * G r.2) :=
          mul_le_mul_of_nonneg_right habs (mul_nonneg hG1_nn hG2_nn)
      _ = (r.1 * G r.1) * G r.2 + G r.1 * (r.2 * G r.2) := by ring
  let S_lt : Set (ℝ × ℝ) := {r : ℝ × ℝ | r.2 < r.1}
  have hS_lt : MeasurableSet S_lt := measurableSet_lt measurable_snd measurable_fst
  have hK1_prod : Integrable
      (fun r : ℝ × ℝ ↦ Set.indicator S_lt
        (fun p ↦ (p.1 - p.2) * deriv φ p.1 * (G p.1 * G p.2)) r) (μIoi.prod μIoi) := by
    refine (hG_abs_prod.const_mul M1).mono' ?_ ?_
    · refine AEStronglyMeasurable.indicator ?_ hS_lt
      exact (((continuous_fst.sub continuous_snd).measurable.mul
        (hφ_meas.comp measurable_fst)).aestronglyMeasurable).mul
        (hG0.mul_prod hG0).aestronglyMeasurable
    · filter_upwards [hae_mem] with r hr
      rcases hr with ⟨hr1, hr2⟩
      have hG_nn : 0 ≤ G r.1 * G r.2 := mul_nonneg (hG_nonneg r.1 hr1) (hG_nonneg r.2 hr2)
      rw [Real.norm_eq_abs]
      by_cases hrS : r ∈ S_lt
      · rw [Set.indicator_of_mem hrS, abs_mul, abs_mul, abs_of_nonneg hG_nn]
        calc |r.1 - r.2| * |deriv φ r.1| * (G r.1 * G r.2)
            ≤ |r.1 - r.2| * M1 * (G r.1 * G r.2) := by gcongr; exact hM1 r.1
          _ = M1 * (|r.1 - r.2| * (G r.1 * G r.2)) := by ring
      · rw [Set.indicator_of_notMem hrS, abs_zero]
        exact mul_nonneg (by positivity) (mul_nonneg (abs_nonneg _) hG_nn)
  have hK2_prod : Integrable
      (fun r : ℝ × ℝ ↦ Set.indicator S_lt
        (fun p ↦ (p.1 - p.2) * deriv φ p.2 * (G p.1 * G p.2)) r) (μIoi.prod μIoi) := by
    refine (hG_abs_prod.const_mul M1).mono' ?_ ?_
    · refine AEStronglyMeasurable.indicator ?_ hS_lt
      exact (((continuous_fst.sub continuous_snd).measurable.mul
        (hφ_meas.comp measurable_snd)).aestronglyMeasurable).mul
        (hG0.mul_prod hG0).aestronglyMeasurable
    · filter_upwards [hae_mem] with r hr
      rcases hr with ⟨hr1, hr2⟩
      have hG_nn : 0 ≤ G r.1 * G r.2 := mul_nonneg (hG_nonneg r.1 hr1) (hG_nonneg r.2 hr2)
      rw [Real.norm_eq_abs]
      by_cases hrS : r ∈ S_lt
      · rw [Set.indicator_of_mem hrS, abs_mul, abs_mul, abs_of_nonneg hG_nn]
        calc |r.1 - r.2| * |deriv φ r.2| * (G r.1 * G r.2)
            ≤ |r.1 - r.2| * M1 * (G r.1 * G r.2) := by gcongr; exact hM1 r.2
          _ = M1 * (|r.1 - r.2| * (G r.1 * G r.2)) := by ring
      · rw [Set.indicator_of_notMem hrS, abs_zero]
        exact mul_nonneg (by positivity) (mul_nonneg (abs_nonneg _) hG_nn)
  have h_cool_fubini :
      (∫ r in Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ),
        Set.indicator S_lt (fun p ↦ (p.1 - p.2) * deriv φ p.1 * (G p.1 * G p.2)) r) =
      ∫ T in Set.Ioi (0 : ℝ),
        deriv φ T * ((∫ T' in Set.Ioo (0 : ℝ) T, (T - T') * G T') * G T) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
      MeasureTheory.integral_prod _ hK1_prod]
    exact setIntegral_congr_fun measurableSet_Ioi fun T _ ↦
      tempFP_cool_sec_integral G (deriv φ T) T
  have h_warm_fubini :
      (∫ r in Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ),
        Set.indicator S_lt (fun p ↦ (p.1 - p.2) * deriv φ p.2 * (G p.1 * G p.2)) r) =
      ∫ T in Set.Ioi (0 : ℝ),
        deriv φ T * ((∫ T' in Set.Ioi T, (T' - T) * G T') * G T) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
      MeasureTheory.integral_prod _ hK2_prod, MeasureTheory.integral_integral_swap hK2_prod]
    exact setIntegral_congr_fun measurableSet_Ioi fun T hT ↦
      tempFP_warm_sec_integral G (deriv φ T) hT.out.le
  have hfac : ∀ q : PhasePair d,
      (q.1.2 - q.2.2) * castChi F q.1.1 q.2.1 q.1.2 q.2.2 *
          (mu * deriv φ q.2.2 - lam * deriv φ q.1.2) *
          ((ρ q.1.1 * G q.1.2) * (ρ q.2.1 * G q.2.2)) =
        mu * ((Set.indicator {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
              F p.1 < F p.2} (fun p ↦ ρ p.1 * ρ p.2) (q.1.1, q.2.1)) *
            (Set.indicator S_lt
              (fun p ↦ (p.1 - p.2) * deriv φ p.2 * (G p.1 * G p.2)) (q.1.2, q.2.2))) +
          (-lam) * ((Set.indicator {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
              F p.1 < F p.2} (fun p ↦ ρ p.1 * ρ p.2) (q.1.1, q.2.1)) *
            (Set.indicator S_lt
              (fun p ↦ (p.1 - p.2) * deriv φ p.1 * (G p.1 * G p.2)) (q.1.2, q.2.2))) := by
    intro q
    rw [castChi_def]
    split_ifs with hcond
    · rcases hcond with ⟨hFlt, hTlt⟩
      have h1 : (q.1.1, q.2.1) ∈ {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
          F p.1 < F p.2} := hFlt
      have h2 : (q.1.2, q.2.2) ∈ S_lt := hTlt
      simp only [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
      ring
    · push Not at hcond
      by_cases hFlt : F q.1.1 < F q.2.1
      · have h2 : (q.1.2, q.2.2) ∉ S_lt := not_lt.mpr (hcond hFlt)
        simp [Set.indicator_of_notMem h2]
      · have h1 : (q.1.1, q.2.1) ∉ {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
            F p.1 < F p.2} := hFlt
        simp [Set.indicator_of_notMem h1]
  have hint_x_ind : Integrable
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        Set.indicator {q | F q.1 < F q.2} (fun q ↦ ρ q.1 * ρ q.2) (p.1, p.2)) :=
    (hρ_int.mul_prod hρ_int).indicator
      (measurableSet_lt (hF.comp measurable_fst) (hF.comp measurable_snd))
  have hint_prod1 := integrableOn_omegaProd_sep
    (Kx := fun x x' ↦ Set.indicator {q | F q.1 < F q.2} (fun q ↦ ρ q.1 * ρ q.2) (x, x'))
    (Kt := fun T T' ↦ Set.indicator S_lt
      (fun p ↦ (p.1 - p.2) * deriv φ p.2 * (G p.1 * G p.2)) (T, T'))
    hint_x_ind
    (by rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]; exact hK2_prod)
  have hint_prod2 := integrableOn_omegaProd_sep
    (Kx := fun x x' ↦ Set.indicator {q | F q.1 < F q.2} (fun q ↦ ρ q.1 * ρ q.2) (x, x'))
    (Kt := fun T T' ↦ Set.indicator S_lt
      (fun p ↦ (p.1 - p.2) * deriv φ p.1 * (G p.1 * G p.2)) (T, T'))
    hint_x_ind
    (by rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]; exact hK1_prod)
  have hint_rhs1 : IntegrableOn
      (fun T : ℝ ↦ deriv φ T * ((∫ T' in Set.Ioi T, (T' - T) * G T') * G T))
      (Set.Ioi (0 : ℝ)) := by
    refine hK2_prod.integral_prod_right.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with T hT
    exact tempFP_warm_sec_integral G (deriv φ T) hT.out.le
  have hint_rhs2 : IntegrableOn
      (fun T : ℝ ↦ deriv φ T * ((∫ T' in Set.Ioo (0 : ℝ) T, (T - T') * G T') * G T))
      (Set.Ioi (0 : ℝ)) := by
    refine hK1_prod.integral_prod_left.congr ?_
    exact Filter.Eventually.of_forall fun T ↦ tempFP_cool_sec_integral G (deriv φ T) T
  simp_rw [hfac]
  rw [integral_add (hint_prod1.const_mul mu) (hint_prod2.const_mul (-lam)),
    integral_const_mul, integral_const_mul,
    setIntegral_omegaProd_sep
      (Kx := fun x x' ↦ Set.indicator {p | F p.1 < F p.2} (fun p ↦ ρ p.1 * ρ p.2) (x, x'))
      (Kt := fun T T' ↦ Set.indicator S_lt
        (fun p ↦ (p.1 - p.2) * deriv φ p.2 * (G p.1 * G p.2)) (T, T')),
    setIntegral_omegaProd_sep
      (Kx := fun x x' ↦ Set.indicator {p | F p.1 < F p.2} (fun p ↦ ρ p.1 * ρ p.2) (x, x'))
      (Kt := fun T T' ↦ Set.indicator S_lt
        (fun p ↦ (p.1 - p.2) * deriv φ p.1 * (G p.1 * G p.2)) (T, T')),
    hspatial_half, h_warm_fubini, h_cool_fubini]
  have hpt : ∀ T : ℝ,
      deriv φ T * ((mu * tempFPWarmDriftCoeff (fun x S ↦ ρ x * G S) T -
        lam * tempFPDriftCoeff (fun x S ↦ ρ x * G S) T) *
        tempMarginal (fun x S ↦ ρ x * G S) T) =
      (mu * (1 / 2 : ℝ)) *
          (deriv φ T * ((∫ T' in Set.Ioi T, (T' - T) * G T') * G T)) +
        (-lam * (1 / 2 : ℝ)) *
          (deriv φ T * ((∫ T' in Set.Ioo (0 : ℝ) T, (T - T') * G T') * G T)) := by
    intro T
    rw [tempFPWarmDriftCoeff_def, tempFPDriftCoeff_def]
    simp_rw [hF_marg]
    ring
  simp_rw [hpt]
  rw [integral_add (hint_rhs1.const_mul (mu * (1 / 2 : ℝ)))
      (hint_rhs2.const_mul (-lam * (1 / 2 : ℝ))),
    integral_const_mul, integral_const_mul]
  ring

/-- **Multiplicative-noise Fokker–Planck diffusion coefficient (Section 3.2.3, Eq. (3.29))**:
when $\sigma(x, x_*, T, T_*) = T$, $F(T) \ne 0$, and the density $f$ has unit total mass
$\int_0^\infty F(T_*)\,dT_* = 1$, the diffusion coefficient evaluates to $D[f](T) = T^2$. -/
theorem tempFPDiffusionCoeff_multTempNoise_eq_sq {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {T : ℝ}
    (hF : tempMarginal f T ≠ 0)
    (hf_T : Integrable (fun x ↦ f x T))
    (hf_T' : ∀ T' ∈ Set.Ioi (0 : ℝ), Integrable (fun x ↦ f x T'))
    (hf_mass : ∫ T' in Set.Ioi (0 : ℝ), tempMarginal f T' = 1) :
    tempFPDiffusionCoeff (fun _ _ S _ ↦ S) f T = T ^ 2 := by
  rw [tempFPDiffusionCoeff_def]
  have hinner : ∀ T' ∈ Set.Ioi (0 : ℝ),
      (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        T ^ 2 * (f p.1 T * f p.2 T')) =
      (T ^ 2 * tempMarginal f T) * tempMarginal f T' := by
    intro T' hT'
    have hT1 := hf_T
    have hT2 := hf_T' T' hT'
    rw [integral_const_mul, Measure.volume_eq_prod,
      MeasureTheory.integral_prod_mul (f := fun x ↦ f x T) (g := fun x' ↦ f x' T'),
      ← tempMarginal_def, ← tempMarginal_def]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_const_mul, hf_mass, mul_one]
  calc (tempMarginal f T)⁻¹ * (T ^ 2 * tempMarginal f T)
      = ((tempMarginal f T)⁻¹ * tempMarginal f T) * T ^ 2 := by ring
    _ = 1 * T ^ 2 := by rw [inv_mul_cancel₀ hF]
    _ = T ^ 2 := one_mul _

end GrazingCollisionFokkerPlanck

end Papers.arxiv_2512_13522

end
