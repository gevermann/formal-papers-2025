module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Frédéric Blondeel, Lorenzo Pareschi, and Giovanni Samaey, "Collective Annealing by Switching
Temperatures: a Boltzmann-type framework", arXiv:2512.13522, https://arxiv.org/abs/2512.13522.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2512_13522.MomentEvolution

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Spatial and Temperature Marginals for Collective Annealing

This module formalizes Sections 3.2.1–3.2.2 ("Temperature averaged case" and
"Space averaged case") of Blondeel, Pareschi, and Samaey
(*Collective Annealing by Switching Temperatures: a Boltzmann-type framework*,
`arXiv:2512.13522v2`):

1. **Spatial and temperature marginals (Eqs. (2.13), (3.11))**:
   the spatial marginal `Papers.«arxiv-2512.13522».spaceMarginal`
   ($\rho(x) = \int_0^\infty f(x, T)\,dT$) and temperature marginal
   `Papers.«arxiv-2512.13522».tempMarginal` ($F(T) = \int_{\mathbb{R}^d} f(x, T)\,dx$),
   nonnegativity, and Fubini total-mass identities
   `Papers.«arxiv-2512.13522».integral_spaceMarginal_eq` and
   `Papers.«arxiv-2512.13522».integral_tempMarginal_eq`.
2. **Temperature-averaged dynamics (Section 3.2.1, Eqs. (3.13)–(3.17))**:
   exact vanishing of the weak Boltzmann–Povzner operator against purely spatial test functions
   (`Papers.«arxiv-2512.13522».boltzmannPovznerWeak_spatial_test_eq_zero`), strong mass
   conservation $\int_0^\infty Q(f, f)(x, T)\,dT = 0$ via the Jacobian determinant
   $|1 - \lambda - \mu|$ (`Papers.«arxiv-2512.13522».integral_Ioi_boltzmannPovznerOp_eq_zero`),
   local mean temperature `Papers.«arxiv-2512.13522».localMeanTemp`, and the product-rule flux
   identities `Papers.«arxiv-2512.13522».spatialFokkerPlanckFlux_fderiv_eq` and
   `Papers.«arxiv-2512.13522».spatialFokkerPlanckFlux_deriv_eq` for Eq. (3.16).
3. **Space-averaged dynamics (Section 3.2.2, Eqs. (3.19)–(3.20))**:
   vanishing of the spatial integral $\int_{\mathbb{R}^d} \mathcal{L}(f)(x, T)\,dx = 0$ under
   proposal symmetry (`Papers.«arxiv-2512.13522».integral_explorationOp_space_eq_zero`), weak
   vanishing against purely temperature-dependent test functions
   (`Papers.«arxiv-2512.13522».explorationWeak_temp_test_eq_zero`), and the iterated weak
   Boltzmann–Povzner representation `Papers.«arxiv-2512.13522».boltzmannPovznerWeak_temp_test_eq`.

## Source correspondence

* `main.tex` (`arXiv:2512.13522v2`, Section 3.2):
  * Eqs. (2.13), (3.11): `Papers.«arxiv-2512.13522».spaceMarginal`,
    `Papers.«arxiv-2512.13522».tempMarginal`,
    `Papers.«arxiv-2512.13522».integral_spaceMarginal_eq`,
    `Papers.«arxiv-2512.13522».integral_tempMarginal_eq`.
  * Eqs. (3.13)–(3.17):
    `Papers.«arxiv-2512.13522».boltzmannPovznerWeak_spatial_test_eq_zero`,
    `Papers.«arxiv-2512.13522».integral_Ioi_boltzmannPovznerOp_eq_zero`,
    `Papers.«arxiv-2512.13522».localTempFirstMoment`, `Papers.«arxiv-2512.13522».localMeanTemp`,
    `Papers.«arxiv-2512.13522».spatialFokkerPlanckFlux_fderiv_eq`,
    `Papers.«arxiv-2512.13522».spatialFokkerPlanckFlux_deriv_eq`.
  * Eqs. (3.19)–(3.20):
    `Papers.«arxiv-2512.13522».integral_explorationOp_space_eq_zero`,
    `Papers.«arxiv-2512.13522».explorationWeak_temp_test_eq_zero`,
    `Papers.«arxiv-2512.13522».boltzmannPovznerWeak_temp_test_eq`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2512_13522

/-! ### Internal Fubini equivalence -/

private abbrev PhasePairM (d : ℕ) :=
  (EuclideanSpace ℝ (Fin d) × ℝ) × (EuclideanSpace ℝ (Fin d) × ℝ)

private def phaseSepEquivM (d : ℕ) :
    PhasePairM d ≃ᵐ ((EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × (ℝ × ℝ)) :=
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

private lemma phaseSepEquivM_apply (d : ℕ) (q : PhasePairM d) :
    phaseSepEquivM d q = ((q.1.1, q.2.1), (q.1.2, q.2.2)) := rfl

private lemma phaseSepEquivM_measurePreserving (d : ℕ) :
    MeasurePreserving (phaseSepEquivM d) (volume.prod volume)
      ((volume.prod volume).prod (volume.prod volume)) := by
  dsimp only [phaseSepEquivM]
  exact (measurePreserving_prodAssoc _ _ _).trans <|
    ((MeasurePreserving.id volume).prod (measurePreserving_prodAssoc _ _ _).symm).trans <|
    ((MeasurePreserving.id volume).prod
      (Measure.measurePreserving_swap.prod (MeasurePreserving.id volume))).trans <|
    (measurePreserving_prodAssoc _ _ _).symm.trans <|
    ((measurePreserving_prodAssoc _ _ _).symm.prod (MeasurePreserving.id volume)).trans
      (measurePreserving_prodAssoc _ _ _)

private lemma phaseSepEquivM_preimage_omegaProd (d : ℕ) :
    (phaseSepEquivM d) ⁻¹' (Set.univ ×ˢ (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))) =
      omegaPhase d ×ˢ omegaPhase d := by
  ext q
  simp only [Set.mem_preimage, phaseSepEquivM_apply, Set.mem_prod, Set.mem_univ, true_and,
    mem_omegaPhase_iff]
  tauto

private lemma phaseSepEquivM_map_omegaProd (d : ℕ) :
    Measure.map (phaseSepEquivM d) ((volume.prod volume).restrict (omegaPhase d ×ˢ omegaPhase d)) =
      ((volume.prod volume).prod (volume.prod volume)).restrict
        (Set.univ ×ˢ (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))) := by
  let e := phaseSepEquivM d
  rw [← phaseSepEquivM_preimage_omegaProd d,
    ← e.restrict_map (volume.prod volume) (Set.univ ×ˢ (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))),
    (phaseSepEquivM_measurePreserving d).map_eq]

/-! ### Spatial and temperature marginals -/

section Marginals

/-- Spatial marginal density $\rho(x) = \int_{\mathbb{R}^+} f(x, T)\,dT$ (Eq. (3.11)). -/
@[expose] def spaceMarginal {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ T in Set.Ioi (0 : ℝ), f x T

/-- Definitional unfolding of `Papers.«arxiv-2512.13522».spaceMarginal`. -/
theorem spaceMarginal_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    spaceMarginal f x = ∫ T in Set.Ioi (0 : ℝ), f x T := rfl

/-- Temperature marginal density $F(T) = \int_{\mathbb{R}^d} f(x, T)\,dx$ (Eq. (2.13)). -/
@[expose] def tempMarginal {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (T : ℝ) : ℝ :=
  ∫ x, f x T

/-- Definitional unfolding of `Papers.«arxiv-2512.13522».tempMarginal`. -/
theorem tempMarginal_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (T : ℝ) :
    tempMarginal f T = ∫ x, f x T := rfl

/-- Nonnegativity of `Papers.«arxiv-2512.13522».spaceMarginal` for nonnegative densities on
$\Omega$. -/
theorem spaceMarginal_nonneg {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hf : ∀ p ∈ omegaPhase d, 0 ≤ f p.1 p.2) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ spaceMarginal f x := by
  rw [spaceMarginal_def]
  refine setIntegral_nonneg measurableSet_Ioi fun T hT ↦ ?_
  exact hf (x, T) ((mem_omegaPhase_iff (x, T)).mpr hT)

/-- Nonnegativity of `Papers.«arxiv-2512.13522».tempMarginal` at positive temperatures $T > 0$
for nonnegative densities on $\Omega$. -/
theorem tempMarginal_nonneg {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hf : ∀ p ∈ omegaPhase d, 0 ≤ f p.1 p.2) {T : ℝ} (hT : 0 < T) :
    0 ≤ tempMarginal f T := by
  rw [tempMarginal_def]
  refine integral_nonneg fun x ↦ ?_
  exact hf (x, T) ((mem_omegaPhase_iff (x, T)).mpr hT)

/-- Total mass of `Papers.«arxiv-2512.13522».spaceMarginal` over $\mathbb{R}^d$ equals the total
phase-space mass $\int_{\Omega} f(x, T)\,d\Omega$ by Fubini's theorem. -/
theorem integral_spaceMarginal_eq {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hf : IntegrableOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ f p.1 p.2) (omegaPhase d)) :
    ∫ x, spaceMarginal f x = ∫ p in omegaPhase d, f p.1 p.2 := by
  have hf_prod : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ f p.1 p.2)
      (volume.prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
    have h := hf
    rw [IntegrableOn, omegaPhase_def, Measure.volume_eq_prod, ← Measure.prod_restrict,
      Measure.restrict_univ] at h
    exact h
  rw [omegaPhase_def, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  simpa only [spaceMarginal_def] using
    (MeasureTheory.integral_prod (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ f p.1 p.2) hf_prod).symm

/-- Total mass of `Papers.«arxiv-2512.13522».tempMarginal` over $\mathbb{R}^+$ equals the total
phase-space mass $\int_{\Omega} f(x, T)\,d\Omega$ by Fubini's theorem. -/
theorem integral_tempMarginal_eq {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hf : IntegrableOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ f p.1 p.2) (omegaPhase d)) :
    ∫ T in Set.Ioi (0 : ℝ), tempMarginal f T = ∫ p in omegaPhase d, f p.1 p.2 := by
  have hf_prod : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ f p.1 p.2)
      (volume.prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
    have h := hf
    rw [IntegrableOn, omegaPhase_def, Measure.volume_eq_prod, ← Measure.prod_restrict,
      Measure.restrict_univ] at h
    exact h
  rw [← integral_spaceMarginal_eq hf]
  simp_rw [spaceMarginal_def, tempMarginal_def]
  exact (MeasureTheory.integral_integral_swap hf_prod).symm

/-- Evaluation of `Papers.«arxiv-2512.13522».tempMarginal` on a separable density
$f(x, T) = \rho(x)\,G(T)$. -/
theorem tempMarginal_separable {d : ℕ} (ρ : EuclideanSpace ℝ (Fin d) → ℝ) (G : ℝ → ℝ) (T : ℝ) :
    tempMarginal (fun x S ↦ ρ x * G S) T = (∫ x, ρ x) * G T := by
  rw [tempMarginal_def, integral_mul_const]

end Marginals

/-! ### Temperature-averaged case (Eq. (3.13) and local mean temperature) -/

section TemperatureAveragedCase

/-- **Weak spatial conservation of the Boltzmann–Povzner operator (Eq. (3.13))**:
because binary temperature interactions preserve the spatial coordinates $x$ and $x_*$, pairing
`Papers.«arxiv-2512.13522».boltzmannPovznerWeak` with any purely spatial test function
$\varphi(x, T) = \psi(x)$ yields $0$. -/
theorem boltzmannPovznerWeak_spatial_test_eq_zero {d : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (lam mu : ℝ)
    (σ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ)
    (νξ : Measure (ℝ × ℝ)) (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) :
    boltzmannPovznerWeak F lam mu σ νξ f (fun x _ ↦ ψ x) = 0 := by
  simp [boltzmannPovznerWeak_def]

/-- Inverse of `Papers.«arxiv-2512.13522».activeTempLinear` when $\lambda + \mu \ne 1$. -/
@[expose] def activeTempLinearInv (lam mu : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (((1 - mu) * z.1 - lam * z.2) / (1 - lam - mu),
   (-mu * z.1 + (1 - lam) * z.2) / (1 - lam - mu))

/-- Definitional unfolding of `Papers.«arxiv-2512.13522».activeTempLinearInv`. -/
theorem activeTempLinearInv_def (lam mu : ℝ) (z : ℝ × ℝ) :
    activeTempLinearInv lam mu z =
      (((1 - mu) * z.1 - lam * z.2) / (1 - lam - mu),
       (-mu * z.1 + (1 - lam) * z.2) / (1 - lam - mu)) := rfl

private lemma activeTempLinearInv_activeTempLinear {lam mu : ℝ} (hne : 1 - lam - mu ≠ 0)
    (w : ℝ × ℝ) :
    activeTempLinearInv lam mu (activeTempLinear lam mu w) = w := by
  simp only [activeTempLinear_apply, activeTempLinearInv]
  refine Prod.ext ?_ ?_
  · field_simp [hne]
    ring
  · field_simp [hne]
    ring

private lemma setIntegral_activeTempLinear_inv_image {lam mu : ℝ} (hne : 1 - lam - mu ≠ 0)
    {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) (h : ℝ × ℝ → ℝ) :
    ∫ z in (activeTempLinear lam mu) '' S,
      h (activeTempLinearInv lam mu z) * |1 - lam - mu|⁻¹ =
    ∫ w in S, h w := by
  rw [setIntegral_activeTempLinear_image hne hS]
  refine setIntegral_congr_fun hS fun w _ ↦ ?_
  rw [activeTempLinearInv_activeTempLinear hne w]
  have habs : |1 - lam - mu| ≠ 0 := abs_ne_zero.mpr hne
  calc |1 - lam - mu| * (h w * |1 - lam - mu|⁻¹)
      = h w * (|1 - lam - mu| * |1 - lam - mu|⁻¹) := by ring
    _ = h w * 1 := by rw [mul_inv_cancel₀ habs]
    _ = h w := mul_one _

/-- **Strong temperature-averaged conservation $\int_{\mathbb{R}^+} Q(f, f)(x, T)\,dT = 0$
(Section 3.2.1)**: at $\sigma \equiv 0$ and $\lambda + \mu \ne 1$, when the pre-collisional
gain integral over $(T, T_*) \in \mathbb{R}^+ \times \mathbb{R}^+$ transforms by the active
linear temperature map `Papers.«arxiv-2512.13522».activeTempLinear` with Jacobian determinant
$|1 - \lambda - \mu|$ and $f$ has unit total mass $\int_\Omega f = 1$, the temperature integral
of `Papers.«arxiv-2512.13522».boltzmannPovznerOp` vanishes at every $x \in \mathbb{R}^d$. -/
theorem integral_Ioi_boltzmannPovznerOp_eq_zero {d : ℕ}
    {lam mu : ℝ} (hne : 1 - lam - mu ≠ 0)
    (invLeft invRight : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      ℝ → ℝ → ℝ → ℝ → ℝ)
    (jacDet : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      ℝ → ℝ → ℝ → ℝ → ℝ)
    (νξ : Measure (ℝ × ℝ)) [IsProbabilityMeasure νξ]
    (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d))
    (hpre_cov : ∀ (x' : EuclideanSpace ℝ (Fin d)) (ξp : ℝ × ℝ),
      (∫ r in Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ),
        f x (invLeft x x' r.1 r.2 ξp.1 ξp.2) * f x' (invRight x x' r.1 r.2 ξp.1 ξp.2) *
          (jacDet x x' r.1 r.2 ξp.1 ξp.2)⁻¹) =
      ∫ z in (activeTempLinear lam mu) '' (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)),
        f x (activeTempLinearInv lam mu z).1 * f x' (activeTempLinearInv lam mu z).2 *
          |1 - lam - mu|⁻¹)
    (hgain_fubini : ∀ ξp : ℝ × ℝ,
      (∫ T in Set.Ioi (0 : ℝ), ∫ p in omegaPhase d,
        f x (invLeft x p.1 T p.2 ξp.1 ξp.2) * f p.1 (invRight x p.1 T p.2 ξp.1 ξp.2) *
          (jacDet x p.1 T p.2 ξp.1 ξp.2)⁻¹) =
      ∫ x', ∫ r in Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ),
        f x (invLeft x x' r.1 r.2 ξp.1 ξp.2) * f x' (invRight x x' r.1 r.2 ξp.1 ξp.2) *
          (jacDet x x' r.1 r.2 ξp.1 ξp.2)⁻¹)
    (hgain_nu : ∫ ξp, (∫ T in Set.Ioi (0 : ℝ), ∫ p in omegaPhase d,
        f x (invLeft x p.1 T p.2 ξp.1 ξp.2) * f p.1 (invRight x p.1 T p.2 ξp.1 ξp.2) *
          (jacDet x p.1 T p.2 ξp.1 ξp.2)⁻¹) ∂νξ =
      ∫ T in Set.Ioi (0 : ℝ), ∫ ξp, (∫ p in omegaPhase d,
        f x (invLeft x p.1 T p.2 ξp.1 ξp.2) * f p.1 (invRight x p.1 T p.2 ξp.1 ξp.2) *
          (jacDet x p.1 T p.2 ξp.1 ξp.2)⁻¹) ∂νξ)
    (hgain_int : IntegrableOn (boltzmannGainOp invLeft invRight jacDet νξ f x) (Set.Ioi (0 : ℝ)))
    (hloss_int : IntegrableOn (boltzmannLossOp f x) (Set.Ioi (0 : ℝ)))
    (hf_prod : IntegrableOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ f p.1 p.2) (omegaPhase d))
    (hf_mass : ∫ p in omegaPhase d, f p.1 p.2 = 1) :
    ∫ T in Set.Ioi (0 : ℝ), boltzmannPovznerOp invLeft invRight jacDet νξ f x T = 0 := by
  have hS : MeasurableSet (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) :=
    measurableSet_Ioi.prod measurableSet_Ioi
  have hgain_inner : ∀ ξp : ℝ × ℝ,
      (∫ T in Set.Ioi (0 : ℝ), ∫ p in omegaPhase d,
        f x (invLeft x p.1 T p.2 ξp.1 ξp.2) * f p.1 (invRight x p.1 T p.2 ξp.1 ξp.2) *
          (jacDet x p.1 T p.2 ξp.1 ξp.2)⁻¹) =
      ∫ T in Set.Ioi (0 : ℝ), f x T := by
    intro ξp
    rw [hgain_fubini ξp]
    have hx' : ∀ x' : EuclideanSpace ℝ (Fin d),
        (∫ r in Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ),
          f x (invLeft x x' r.1 r.2 ξp.1 ξp.2) * f x' (invRight x x' r.1 r.2 ξp.1 ξp.2) *
            (jacDet x x' r.1 r.2 ξp.1 ξp.2)⁻¹) =
        (∫ T in Set.Ioi (0 : ℝ), f x T) * spaceMarginal f x' := by
      intro x'
      rw [hpre_cov x' ξp, setIntegral_activeTempLinear_inv_image hne hS
        (fun w : ℝ × ℝ ↦ f x w.1 * f x' w.2),
        Measure.volume_eq_prod, ← Measure.prod_restrict,
        integral_prod_mul (f := fun T ↦ f x T) (g := fun T' ↦ f x' T')]
      rfl
    simp_rw [hx', integral_const_mul, integral_spaceMarginal_eq hf_prod, hf_mass, mul_one]
  have hgain_eq : ∫ T in Set.Ioi (0 : ℝ), boltzmannGainOp invLeft invRight jacDet νξ f x T =
      ∫ T in Set.Ioi (0 : ℝ), f x T := by
    simp_rw [boltzmannGainOp_def]
    rw [← hgain_nu]
    simp_rw [hgain_inner]
    rw [integral_const, probReal_univ, one_smul]
  have hloss_eq : ∫ T in Set.Ioi (0 : ℝ), boltzmannLossOp f x T =
      ∫ T in Set.Ioi (0 : ℝ), f x T := by
    simp_rw [boltzmannLossOp_eq_self_of_integral_one hf_mass]
  simp_rw [boltzmannPovznerOp_def]
  rw [integral_sub hgain_int hloss_int, hgain_eq, hloss_eq, sub_self]

/-- Local first temperature moment $M_1^{\mathrm{loc}}(x) = \int_{\mathbb{R}^+} T\,f(x, T)\,dT$
at spatial position $x \in \mathbb{R}^d$ (Eq. (3.14)). -/
@[expose] def localTempFirstMoment {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ T in Set.Ioi (0 : ℝ), T * f x T

/-- Definitional unfolding of `Papers.«arxiv-2512.13522».localTempFirstMoment`. -/
theorem localTempFirstMoment_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    localTempFirstMoment f x = ∫ T in Set.Ioi (0 : ℝ), T * f x T := rfl

/-- Local average temperature $\bar{T}(x) = M_1^{\mathrm{loc}}(x) / \rho(x)$ at spatial
position $x \in \mathbb{R}^d$ (Eq. (3.14)). -/
@[expose] def localMeanTemp {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  localTempFirstMoment f x / spaceMarginal f x

/-- Definitional unfolding of `Papers.«arxiv-2512.13522».localMeanTemp`. -/
theorem localMeanTemp_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    localMeanTemp f x = localTempFirstMoment f x / spaceMarginal f x := rfl

/-- Wherever $\rho(x) \ne 0$, the local first temperature moment factors as
$M_1^{\mathrm{loc}}(x) = \bar{T}(x)\,\rho(x)$ (Eq. (3.14)). -/
theorem localTempFirstMoment_eq_localMeanTemp_mul {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) {x : EuclideanSpace ℝ (Fin d)}
    (hρ : spaceMarginal f x ≠ 0) :
    localTempFirstMoment f x = localMeanTemp f x * spaceMarginal f x := by
  rw [localMeanTemp_def, div_mul_cancel₀ _ hρ]

/-- **Multidimensional spatial Fokker–Planck flux identity (Eq. (3.16))**: for
differentiable $\rho, \bar{T} : \mathbb{R}^d \to \mathbb{R}$ and any drift vector field
$\nabla \mathcal{F} : \mathbb{R}^d \to \mathbb{R}^d$,
$$\rho(x)\nabla_x\mathcal{F}(x) + \nabla_x\bigl(\bar{T}(x)\rho(x)\bigr) =
\bigl(\rho(x)\nabla_x\mathcal{F}(x) + \bar{T}(x)\nabla_x\rho(x)\bigr) +
\rho(x)\nabla_x\bar{T}(x).$$ -/
theorem spatialFokkerPlanckFlux_fderiv_eq {d : ℕ}
    (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ Tbar : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d))
    (hρ : DifferentiableAt ℝ ρ x) (hTbar : DifferentiableAt ℝ Tbar x) :
    ρ x • innerSL ℝ (gradF x) + fderiv ℝ (fun y ↦ Tbar y * ρ y) x =
      (ρ x • innerSL ℝ (gradF x) + Tbar x • fderiv ℝ ρ x) + ρ x • fderiv ℝ Tbar x := by
  have hprod : HasFDerivAt (fun y ↦ Tbar y * ρ y)
      (Tbar x • fderiv ℝ ρ x + ρ x • fderiv ℝ Tbar x) x :=
    hTbar.hasFDerivAt.fun_mul hρ.hasFDerivAt
  rw [hprod.fderiv]
  abel

/-- **One-dimensional spatial Fokker–Planck flux identity (Eq. (3.16))**: for
differentiable $\rho, \bar{T} : \mathbb{R} \to \mathbb{R}$ and $d\mathcal{F} : \mathbb{R} \to
\mathbb{R}$,
$$\rho(x)\,d\mathcal{F}(x) + \frac{d}{dx}\bigl(\bar{T}(x)\rho(x)\bigr) =
\bigl(\rho(x)\,d\mathcal{F}(x) + \bar{T}(x)\,\rho'(x)\bigr) + \rho(x)\,\bar{T}'(x).$$ -/
theorem spatialFokkerPlanckFlux_deriv_eq (dF ρ Tbar : ℝ → ℝ) (x : ℝ)
    (hρ : DifferentiableAt ℝ ρ x) (hTbar : DifferentiableAt ℝ Tbar x) :
    ρ x * dF x + deriv (fun y ↦ Tbar y * ρ y) x =
      (ρ x * dF x + Tbar x * deriv ρ x) + ρ x * deriv Tbar x := by
  have hprod : HasDerivAt (fun y ↦ Tbar y * ρ y)
      (deriv Tbar x * ρ x + Tbar x * deriv ρ x) x :=
    hTbar.hasDerivAt.mul hρ.hasDerivAt
  rw [hprod.deriv]
  ring

end TemperatureAveragedCase

/-! ### Space-averaged case (Eqs. (3.19)–(3.20)) -/

section SpaceAveragedCase

/-- **Spatial integral conservation of the linear exploration operator (Eq. (3.19))**:
under central symmetry of the proposal distribution
$(\nu_T).\mathrm{map}(-\cdot) = \nu_T$ and product integrability of the gain and loss terms on
$\mathbb{R}^d \times \mathbb{R}^d$, $\int_{\mathbb{R}^d} \mathcal{L}(f)(x, T)\,dx = 0$. -/
theorem integral_explorationOp_space_eq_zero {d : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ → ℝ)
    (ν : ℝ → Measure (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (T : ℝ) [SFinite (ν T)]
    (hν : (ν T).map Neg.neg = ν T)
    (hgain_prod : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      castAcceptProb F T (explorationCandidate q.1 T η q.2) q.1 *
        f (explorationCandidate q.1 T η q.2) T) (volume.prod (ν T)))
    (hloss_prod : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      castAcceptProb F T q.1 (explorationCandidate q.1 T η q.2) *
        f q.1 T) (volume.prod (ν T))) :
    ∫ x, explorationOp F η ν f x T = 0 := by
  have hgain_x : Integrable (fun x ↦ explorationGainOp F η ν f x T) volume :=
    hgain_prod.integral_prod_left
  have hloss_x : Integrable (fun x ↦ explorationLossOp F η ν f x T) volume :=
    hloss_prod.integral_prod_left
  have hgain_eq : (∫ x, explorationGainOp F η ν f x T) =
      ∫ x, explorationLossOp F η ν f x T := by
    simp_rw [explorationGainOp_def, explorationLossOp_def]
    rw [MeasureTheory.integral_integral_swap hgain_prod]
    simp_rw [explorationCandidate_apply]
    rw [symm_proposal_integral_swap hν (η T) (fun u v ↦ castAcceptProb F T u v * f u T)]
    exact (MeasureTheory.integral_integral_swap hloss_prod).symm
  simp_rw [explorationOp_def]
  rw [integral_sub hgain_x hloss_x, hgain_eq, sub_self]

/-- **Weak temperature conservation of the linear exploration operator (Eq. (3.19))**:
under proposal symmetry and product integrability at every $T > 0$, pairing
`Papers.«arxiv-2512.13522».explorationWeak` with any purely temperature-dependent test function
$\varphi(x, T) = \psi(T)$ yields $0$. -/
theorem explorationWeak_temp_test_eq_zero {d : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ → ℝ)
    (ν : ℝ → Measure (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (φ : ℝ → ℝ)
    (hsf : ∀ T > 0, SFinite (ν T))
    (hν : ∀ T > 0, (ν T).map Neg.neg = ν T)
    (hgain : ∀ T > 0, Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      castAcceptProb F T (explorationCandidate q.1 T η q.2) q.1 *
        f (explorationCandidate q.1 T η q.2) T) (volume.prod (ν T)))
    (hloss : ∀ T > 0, Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      castAcceptProb F T q.1 (explorationCandidate q.1 T η q.2) *
        f q.1 T) (volume.prod (ν T))) :
    explorationWeak F η ν f (fun _ T ↦ φ T) = 0 := by
  rw [explorationWeak_def]
  refine setIntegral_eq_zero_of_forall_eq_zero fun T hT ↦ ?_
  have := hsf T hT
  rw [integral_mul_const,
    integral_explorationOp_space_eq_zero F η ν f T (hν T hT) (hgain T hT) (hloss T hT),
    zero_mul]

/-- **Iterated weak Boltzmann–Povzner form for temperature test functions (Eq. (3.20))**:
for any purely temperature-dependent test function $\varphi : \mathbb{R} \to
\mathbb{R}$,
$$\langle Q(f, f), \varphi \rangle = \mathbb{E}\left[\int_{\mathbb{R}^+ \times \mathbb{R}^+}
\left[\int_{\mathbb{R}^d \times \mathbb{R}^d} \bigl(\varphi(T') - \varphi(T)\bigr)\,
f(x, T)\,f(x_*, T_*)\,dx\,dx_*\right]\,dT\,dT_*\right].$$ -/
theorem boltzmannPovznerWeak_temp_test_eq {d : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (lam mu : ℝ)
    (σ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ)
    (νξ : Measure (ℝ × ℝ)) (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (φ : ℝ → ℝ)
    (hint : ∀ ξp : ℝ × ℝ, IntegrableOn
      (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
        (φ (tempUpdateLeft F lam mu σ q.1.1 q.2.1 q.1.2 q.2.2 ξp.1) - φ q.1.2) *
          (f q.1.1 q.1.2 * f q.2.1 q.2.2))
      (omegaPhase d ×ˢ omegaPhase d)) :
    boltzmannPovznerWeak F lam mu σ νξ f (fun _ T ↦ φ T) =
      ∫ ξp, (∫ pT in Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ),
        ∫ px : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          (φ (tempUpdateLeft F lam mu σ px.1 px.2 pT.1 pT.2 ξp.1) - φ pT.1) *
            (f px.1 pT.1 * f px.2 pT.2)) ∂νξ := by
  rw [boltzmannPovznerWeak_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξp ↦ ?_)
  dsimp only
  let e := phaseSepEquivM d
  let g : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × (ℝ × ℝ) → ℝ :=
    fun z ↦ (φ (tempUpdateLeft F lam mu σ z.1.1 z.1.2 z.2.1 z.2.2 ξp.1) - φ z.2.1) *
      (f z.1.1 z.2.1 * f z.1.2 z.2.2)
  have hcongr : ∀ q : (EuclideanSpace ℝ (Fin d) × ℝ) × (EuclideanSpace ℝ (Fin d) × ℝ),
      (φ (tempUpdateLeft F lam mu σ q.1.1 q.2.1 q.1.2 q.2.2 ξp.1) - φ q.1.2) *
        (f q.1.1 q.1.2 * f q.2.1 q.2.2) = g (e q) := fun q ↦ by
    simp [g, e, phaseSepEquivM_apply]
  have hg_int : Integrable g
      ((volume.prod volume).prod
        ((volume.prod volume).restrict (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)))) := by
    have h1 : Integrable (g ∘ e)
        ((volume.prod volume).restrict (omegaPhase d ×ˢ omegaPhase d)) := by
      have h0 := hint ξp
      rw [IntegrableOn, Measure.volume_eq_prod] at h0
      exact h0.congr (Filter.Eventually.of_forall fun q ↦ hcongr q)
    rw [← e.measurableEmbedding.integrable_map_iff, phaseSepEquivM_map_omegaProd,
      ← Measure.prod_restrict, Measure.restrict_univ] at h1
    exact h1
  simp_rw [hcongr]
  rw [← e.measurableEmbedding.integral_map g, Measure.volume_eq_prod,
    phaseSepEquivM_map_omegaProd, ← Measure.prod_restrict, Measure.restrict_univ,
    MeasureTheory.integral_prod g hg_int, MeasureTheory.integral_integral_swap hg_int]
  simp_rw [← Measure.volume_eq_prod]
  rfl

end SpaceAveragedCase

end Papers.arxiv_2512_13522

end
