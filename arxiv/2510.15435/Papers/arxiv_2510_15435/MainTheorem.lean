module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luo Long, Coralia Cartis, Paz Fink Shustin,
   "Nonlinear Dimensionality Reduction Techniques for Bayesian Optimization", arXiv:2510.15435,
   https://arxiv.org/abs/2510.15435. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Bayesian.ExpectedImprovementRate
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2510_15435.PacBayesCertificate
public import Papers.arxiv_2510_15435.RepresentationGap

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Main Fixed-Representation BO–VAE Theorem and Corollaries

This module formalizes the main fixed-representation convergence theorem and its two corollaries
from Section 3.2 and Appendix C.3 of Luo Long, Coralia Cartis, and Paz Fink Shustin,
*Nonlinear Dimensionality Reduction Techniques for Bayesian Optimization* (`arXiv:2510.15435`),
entirely under standard Lean axioms by combining the PAC–Bayes population reconstruction
certificate (`Papers.arxiv_2510_15435.PacBayesCertificate`), the certified representation-gap
bound (`Papers.arxiv_2510_15435.RepresentationGap`), and the fixed-prior Matérn-$5/2$ Expected
Improvement rate (`PaperLib.Statistics.Bayesian.ExpectedImprovementRate`).

## Main declarations

* Expected ambient simple regret API: `expectedAmbientSimpleRegret`,
  `expectedAmbientSimpleRegret_def`, `expectedAmbientSimpleRegret_zero`,
  `expectedAmbientSimpleRegret_of_pos`,
  `expectedAmbientSimpleRegret_eq_latent_add_representationGap`.
* Main fixed-representation convergence theorem: `fixed_representation_latent_ei_rate`,
  `fixed_representation_bovae_on_event`, `fixed_representation_bovae`,
  `fixed_representation_bovae_toReal`.
* Fixed-representation asymptote and exact-representation corollaries:
  `fixed_representation_asymptote`, `fixed_exact_representation_rate`,
  `fixed_exact_representation_isBigO`, `representationGap_eq_zero_of_cert_zero`.

## Source correspondence

Formalizes Section 3.2 and Appendix C.3 of `sn-article.tex`
(`arXiv:2510.15435`):

* `\label{thm:fixed-representation-bovae}`: `fixed_representation_latent_ei_rate`,
  `fixed_representation_bovae_on_event`, `fixed_representation_bovae`,
  `fixed_representation_bovae_toReal`.
* `\label{cor:fixed-representation-floor}`:
  `fixed_representation_asymptote`.
* `\label{cor:fixed-exact-representation}`: `fixed_exact_representation_rate`,
  `fixed_exact_representation_isBigO`, `representationGap_eq_zero_of_cert_zero`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2510_15435

/-! ### 1. Expected Ambient Simple Regret -/

section ExpectedRegret

variable {D d : ℕ}

/-- Expected ambient simple regret `E_EI[min_{0 ≤ i < n} f(r(z_i)) - f_Ω^*]` after `n` BO
evaluations (taking `0` at the vacuous budget `n = 0`). -/
noncomputable def expectedAmbientSimpleRegret
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (Ω : Set (EuclideanSpace ℝ (Fin D)))
    (r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D))
    {R₀ : Set (EuclideanSpace ℝ (Fin d))}
    {Ω_EI : Type*} [MeasurableSpace Ω_EI] (P_EI : Measure Ω_EI)
    (z : Ω_EI → ℕ → ↥R₀) (n : ℕ) : ℝ :=
  if hn : 1 ≤ n then
    ∫ ω, (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
      (fun i : Fin n ↦ f (r (z ω i.1).1)) - ambientInfimum f Ω) ∂P_EI
  else 0

/-- Definitional unfolding of `expectedAmbientSimpleRegret`. -/
theorem expectedAmbientSimpleRegret_def
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (Ω : Set (EuclideanSpace ℝ (Fin D)))
    (r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D))
    {R₀ : Set (EuclideanSpace ℝ (Fin d))}
    {Ω_EI : Type*} [MeasurableSpace Ω_EI] (P_EI : Measure Ω_EI)
    (z : Ω_EI → ℕ → ↥R₀) (n : ℕ) :
    expectedAmbientSimpleRegret f Ω r P_EI z n =
      if hn : 1 ≤ n then
        ∫ ω, (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
          (fun i : Fin n ↦ f (r (z ω i.1).1)) - ambientInfimum f Ω) ∂P_EI
      else 0 :=
  (rfl)

/-- At the vacuous budget `n = 0`, `expectedAmbientSimpleRegret` evaluates to `0`. -/
@[simp]
theorem expectedAmbientSimpleRegret_zero
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (Ω : Set (EuclideanSpace ℝ (Fin D)))
    (r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D))
    {R₀ : Set (EuclideanSpace ℝ (Fin d))}
    {Ω_EI : Type*} [MeasurableSpace Ω_EI] (P_EI : Measure Ω_EI)
    (z : Ω_EI → ℕ → ↥R₀) :
    expectedAmbientSimpleRegret f Ω r P_EI z 0 = 0 := by
  simp [expectedAmbientSimpleRegret_def]

/-- For every positive budget `1 ≤ n`, `expectedAmbientSimpleRegret` equals the Bochner integral
of the ambient simple regret over `P_EI`. -/
theorem expectedAmbientSimpleRegret_of_pos
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (Ω : Set (EuclideanSpace ℝ (Fin D)))
    (r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D))
    {R₀ : Set (EuclideanSpace ℝ (Fin d))}
    {Ω_EI : Type*} [MeasurableSpace Ω_EI] (P_EI : Measure Ω_EI)
    (z : Ω_EI → ℕ → ↥R₀) {n : ℕ} (hn : 1 ≤ n) :
    expectedAmbientSimpleRegret f Ω r P_EI z n =
      ∫ ω, (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
        (fun i : Fin n ↦ f (r (z ω i.1).1)) - ambientInfimum f Ω) ∂P_EI := by
  simp only [expectedAmbientSimpleRegret_def, hn, ↓reduceDIte]

/-- When `Δ_X = 0` and the latent simple regret is `P_EI`-integrable, the expected ambient simple
regret splits into the expected latent optimization error plus the deterministic representation
gap `Δ_rep`. -/
theorem expectedAmbientSimpleRegret_eq_latent_add_representationGap
    {f : EuclideanSpace ℝ (Fin D) → ℝ} {Ω X : Set (EuclideanSpace ℝ (Fin D))}
    {r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D)}
    {R₀ : Set (EuclideanSpace ℝ (Fin d))}
    {Ω_EI : Type*} [MeasurableSpace Ω_EI] {P_EI : Measure Ω_EI} [IsProbabilityMeasure P_EI]
    {z : Ω_EI → ℕ → ↥R₀} {n : ℕ} (hn : 1 ≤ n)
    (hgap : domainRestrictionGap f Ω X = 0)
    (hint : Integrable
      (fun ω ↦ Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
        (fun i : Fin n ↦ latentObjective f r (z ω i.1).1) - latentInfimum f r R₀) P_EI) :
    expectedAmbientSimpleRegret f Ω r P_EI z n =
      (∫ ω, (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
          (fun i : Fin n ↦ latentObjective f r (z ω i.1).1) -
        latentInfimum f r R₀) ∂P_EI) +
      representationGap f X r R₀ := by
  rw [expectedAmbientSimpleRegret_of_pos f Ω r P_EI z hn]
  have hfun :
      (fun ω ↦ Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
          (fun i : Fin n ↦ f (r (z ω i.1).1)) - ambientInfimum f Ω) =
      fun ω ↦ (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
          (fun i : Fin n ↦ latentObjective f r (z ω i.1).1) - latentInfimum f r R₀) +
        representationGap f X r R₀ := by
    funext ω
    exact ambientSimpleRegret_eq_add_representationGap f Ω X r R₀
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) (fun i : Fin n ↦ (z ω i.1).1) hgap
  rw [hfun, integral_add hint (integrable_const _)]
  simp

end ExpectedRegret

/-! ### 2. Fixed-Representation BO–VAE Main Theorem and Corollaries -/

section FixedRepresentationTheory

variable {D d : ℕ}

private lemma abs_apply_le_norm_maternFiveHalves {R₀ : Set (EuclideanSpace ℝ (Fin d))}
    {ℓ : Fin d → ℝ} (g : MaternFiveHalvesRKHS R₀ ℓ) (x : ↥R₀) :
    |g x| ≤ ‖g‖ := by
  let k : MaternFiveHalvesRKHS R₀ ℓ := RKHS.kerFun (MaternFiveHalvesRKHS R₀ ℓ) x 1
  have hrep : g x = inner ℝ k g := by
    dsimp only [k]
    rw [RKHS.kerFun_inner]
    simp
  have hk_val : k x = 1 := by
    simp only [k, RKHS.kerFun_apply, kernel_maternFiveHalvesRKHS_one, maternFiveHalvesKernel_self]
  have hkn : ‖k‖ = 1 := by
    have hsq : ‖k‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      dsimp only [k]
      rw [RKHS.kerFun_inner]
      change inner ℝ (1 : ℝ) (k x) = 1
      rw [hk_val]
      simp
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg k])
  rw [hrep]
  calc
    |inner ℝ k g| ≤ ‖k‖ * ‖g‖ := abs_real_inner_le_norm k g
    _ = ‖g‖ := by rw [hkn, one_mul]

private lemma integrable_latentRegret_of_rkhs
    {f : EuclideanSpace ℝ (Fin D) → ℝ}
    {r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D)}
    {R₀ : Set (EuclideanSpace ℝ (Fin d))} (hR₀_ne : R₀.Nonempty)
    {ℓ : Fin d → ℝ} (g : MaternFiveHalvesRKHS R₀ ℓ)
    (hg_eq : ∀ z : ↥R₀, g z = latentObjective f r z.1)
    {Ω_EI : Type*} [MeasurableSpace Ω_EI] {P_EI : Measure Ω_EI} [IsProbabilityMeasure P_EI]
    {z : Ω_EI → ℕ → ↥R₀} {n : ℕ} (hn : 1 ≤ n)
    (hmeas : AEStronglyMeasurable
      (fun ω ↦ Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
        (fun i : Fin n ↦ f (r (z ω i.1).1))) P_EI) :
    Integrable
      (fun ω ↦ Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
        (fun i : Fin n ↦ latentObjective f r (z ω i.1).1) - latentInfimum f r R₀) P_EI := by
  have hg_abs : ∀ x : ↥R₀, |g x| ≤ ‖g‖ := abs_apply_le_norm_maternFiveHalves g
  have hlat_eq : latentInfimum f r R₀ = sInf (Set.range (g : ↥R₀ → ℝ)) := by
    rw [latentInfimum_eq_sInf_range]
    congr 1
    ext y
    simp only [Set.mem_range]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, (hg_eq x).trans hx⟩, fun ⟨x, hx⟩ ↦ ⟨x, (hg_eq x).symm.trans hx⟩⟩
  have hsInf_abs : |latentInfimum f r R₀| ≤ ‖g‖ := by
    rw [hlat_eq]
    obtain ⟨x₀, hx₀⟩ := hR₀_ne
    have hne : (Set.range (g : ↥R₀ → ℝ)).Nonempty := ⟨g ⟨x₀, hx₀⟩, _, rfl⟩
    have hbdd : BddBelow (Set.range (g : ↥R₀ → ℝ)) :=
      ⟨-‖g‖, by rintro _ ⟨x, rfl⟩; exact neg_le_of_abs_le (hg_abs x)⟩
    have hge : -‖g‖ ≤ sInf (Set.range (g : ↥R₀ → ℝ)) :=
      le_csInf hne (by rintro _ ⟨x, rfl⟩; exact neg_le_of_abs_le (hg_abs x))
    have hle : sInf (Set.range (g : ↥R₀ → ℝ)) ≤ ‖g‖ :=
      (csInf_le hbdd ⟨⟨x₀, hx₀⟩, rfl⟩).trans ((le_abs_self _).trans (hg_abs _))
    exact abs_le.mpr ⟨hge, hle⟩
  have hmeas_lat : AEStronglyMeasurable
      (fun ω ↦ Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
        (fun i : Fin n ↦ latentObjective f r (z ω i.1).1)) P_EI := by
    simpa only [latentObjective_apply] using hmeas
  refine (integrable_const (2 * ‖g‖)).mono'
    (hmeas_lat.sub aestronglyMeasurable_const) (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hinf_abs : |Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
      (fun i : Fin n ↦ latentObjective f r (z ω i.1).1)| ≤ ‖g‖ := by
    refine abs_le.mpr ⟨?_, ?_⟩
    · refine Finset.le_inf' _ _ fun i _ ↦ ?_
      rw [← hg_eq (z ω i.1)]
      exact neg_le_of_abs_le (hg_abs (z ω i.1))
    · refine (Finset.inf'_le (fun i : Fin n ↦ latentObjective f r (z ω i.1).1)
        (Finset.mem_univ ⟨0, by omega⟩)).trans ?_
      rw [← hg_eq (z ω 0)]
      exact (le_abs_self _).trans (hg_abs (z ω 0))
  rw [Real.norm_eq_abs]
  calc
    |Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
        (fun i : Fin n ↦ latentObjective f r (z ω i.1).1) - latentInfimum f r R₀|
        ≤ |Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
            (fun i : Fin n ↦ latentObjective f r (z ω i.1).1)| + |latentInfimum f r R₀| :=
          abs_sub _ _
    _ ≤ ‖g‖ + ‖g‖ := add_le_add hinf_abs hsInf_abs
    _ = 2 * ‖g‖ := by ring

/-- Optimization–representation separation under Bull's fixed-prior Matérn-$5/2$ EI assumptions:
whenever `Δ_X = 0` and `g = f ∘ r` lies in `MaternFiveHalvesRKHS R₀ ℓ` (with finite RKHS norm
`‖g‖`), there exist constants `C_EI ≥ 0` and `n₀ ≥ 1` (independent of the BO budget `n`) such that
for every `n ≥ n₀`, the expected ambient simple regret lies in
`[Δ_rep, C_EI * n ^ (-1 / d) + Δ_rep]`. -/
theorem fixed_representation_latent_ei_rate
    (hd : 0 < d) {f : EuclideanSpace ℝ (Fin D) → ℝ}
    {Ω X : Set (EuclideanSpace ℝ (Fin D))}
    {r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D)}
    {R₀ : Set (EuclideanSpace ℝ (Fin d))}
    {L_f : NNReal}
    (_hXΩ : X ⊆ Ω) (_hX : IsCompact X) (_hXne : X.Nonempty) (_hΩne : Ω.Nonempty)
    (hXbdd : BddBelow (f '' X)) (_hΩbdd : BddBelow (f '' Ω))
    (_hf : LipschitzOnWith L_f f X) (hrX : ∀ z ∈ R₀, r z ∈ X)
    (hgap : domainRestrictionGap f Ω X = 0)
    (hR₀ : IsCompact R₀) (hR₀_int : (interior R₀).Nonempty)
    {ℓ : Fin d → ℝ} (hℓ : ∀ j, 0 < ℓ j)
    (m₀ : MaternFiveHalvesRKHS R₀ ℓ) {σ : ℝ} (hσ : 0 < σ)
    {k₀ : ℕ} (hk₀ : 1 ≤ k₀)
    (g : MaternFiveHalvesRKHS R₀ ℓ)
    (hg_eq : ∀ z : ↥R₀, g z = latentObjective f r z.1)
    {Ω_EI : Type*} [MeasurableSpace Ω_EI] (P_EI : Measure Ω_EI) [IsProbabilityMeasure P_EI]
    (z : Ω_EI → ℕ → ↥R₀)
    (htraj : ∀ᵐ ω ∂P_EI, IsFixedPriorEITrajectory (MaternFiveHalvesRKHS R₀ ℓ) m₀ σ g k₀ (z ω))
    (hmeas : ∀ n (hn : 1 ≤ n), AEStronglyMeasurable
      (fun ω ↦ Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
        (fun i : Fin n ↦ f (r (z ω i.1).1))) P_EI) :
    ∃ C_EI ≥ 0, ∃ n₀ : ℕ, ∃ (_hn₀ : 1 ≤ n₀),
      ∀ n, n₀ ≤ n →
        representationGap f X r R₀ ≤ expectedAmbientSimpleRegret f Ω r P_EI z n ∧
          expectedAmbientSimpleRegret f Ω r P_EI z n ≤
            C_EI * (n : ℝ) ^ (-(1 / (d : ℝ))) + representationGap f X r R₀ := by
  obtain ⟨C_EI, hCEI_nn, n₀, hn₀, hbull⟩ :=
    fixedPriorEI_expected_regret_le hd hR₀ hR₀_int hℓ
      (kernel_maternFiveHalvesRKHS_one R₀ ℓ) m₀ hσ (norm_nonneg g) hk₀ P_EI
  have hR₀_ne : R₀.Nonempty := hR₀_int.mono interior_subset
  have hmeas_g : ∀ n (hn : 1 ≤ n), AEStronglyMeasurable
      (fun ω ↦ Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
        (fun i : Fin n ↦ g (z ω i.1))) P_EI := by
    intro n hn
    have hfun :
        (fun ω ↦ Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
          (fun i : Fin n ↦ g (z ω i.1))) =
        (fun ω ↦ Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
          (fun i : Fin n ↦ f (r (z ω i.1).1))) := by
      funext ω
      congr 1
      funext i
      exact (hg_eq (z ω i.1)).trans (latentObjective_apply f r _)
    rw [hfun]
    exact hmeas n hn
  have hlat_eq : latentInfimum f r R₀ = sInf (Set.range (g : ↥R₀ → ℝ)) := by
    rw [latentInfimum_eq_sInf_range]
    congr 1
    ext y
    simp only [Set.mem_range]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, (hg_eq x).trans hx⟩, fun ⟨x, hx⟩ ↦ ⟨x, (hg_eq x).symm.trans hx⟩⟩
  have hbdd_lat : BddBelow (latentObjective f r '' R₀) :=
    bddBelow_latentObjective_image hrX hXbdd
  refine ⟨C_EI, hCEI_nn, n₀, hn₀, fun n hn ↦ ?_⟩
  have hn_pos : 1 ≤ n := hn₀.trans hn
  have hint := integrable_latentRegret_of_rkhs hR₀_ne g hg_eq hn_pos (hmeas n hn_pos)
  have hsplit := expectedAmbientSimpleRegret_eq_latent_add_representationGap hn_pos hgap hint
  have hnonneg :
      0 ≤ ∫ ω, (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
          (fun i : Fin n ↦ latentObjective f r (z ω i.1).1) -
        latentInfimum f r R₀) ∂P_EI := by
    refine integral_nonneg fun ω ↦ sub_nonneg.mpr ?_
    refine Finset.le_inf' _ _ fun i _ ↦ ?_
    rw [latentObjective_apply]
    exact latentInfimum_le hbdd_lat (z ω i.1).2
  have hrate :
      ∫ ω, (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
          (fun i : Fin n ↦ latentObjective f r (z ω i.1).1) -
        latentInfimum f r R₀) ∂P_EI ≤
        C_EI * (n : ℝ) ^ (-(1 / (d : ℝ))) := by
    have hfun :
        (fun ω ↦ Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
            (fun i : Fin n ↦ latentObjective f r (z ω i.1).1) - latentInfimum f r R₀) =
        fun ω ↦ Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
            (fun i : Fin n ↦ g (z ω i.1)) - sInf (Set.range (g : ↥R₀ → ℝ)) := by
      funext ω
      rw [hlat_eq]
      congr 1
      congr 1
      funext i
      exact (hg_eq (z ω i.1)).symm
    rw [hfun]
    exact hbull g le_rfl z htraj hmeas_g n hn
  constructor <;> linarith

/-- Event-level form of Theorem 1 (`thm:fixed-representation-bovae`): for any certificate sample
`X_sample` in the PAC–Bayes event `pacBayesCertEvent`, both inequalities in the fixed-representation
ambient simple-regret bound hold for every `n ≥ n₀`. -/
theorem fixed_representation_bovae_on_event
    (hd : 0 < d) {f : EuclideanSpace ℝ (Fin D) → ℝ}
    {Ω X M : Set (EuclideanSpace ℝ (Fin D))}
    {r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D)}
    {m s : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin d)}
    {μ : Measure (EuclideanSpace ℝ (Fin D))} [IsFiniteMeasure μ]
    {R₀ : Set (EuclideanSpace ℝ (Fin d))}
    {L_f K_θ : NNReal} {K_φ c_μ m_dim ρ₀ β₀ lam η : ℝ} {N : ℕ}
    (hXΩ : X ⊆ Ω) (hX : IsCompact X) (hXne : X.Nonempty)
    (hΩne : Ω.Nonempty) (hΩbdd : BddBelow (f '' Ω))
    (hf : LipschitzOnWith L_f f X)
    (hgap : domainRestrictionGap f Ω X = 0)
    (hMX : M ⊆ X) (hM : IsCompact M) (hMne : M.Nonempty)
    (hr : LipschitzWith K_θ r) (hrX : ∀ z, r z ∈ X)
    (hs : ∀ x j, 0 < s x j) (hKφ : 0 ≤ K_φ)
    (hEnc : ∀ x y, Real.sqrt (‖m x - m y‖ ^ 2 + ‖s x - s y‖ ^ 2) ≤ K_φ * ‖x - y‖)
    (hc : 0 < c_μ) (_hm_dim : 0 < m_dim) (hρ₀ : 0 < ρ₀)
    (hmass : ∀ x ∈ M, ∀ ρ ∈ Set.Ioc 0 ρ₀,
      ENNReal.ofReal (c_μ * ρ ^ m_dim) ≤ μ (Metric.ball x ρ ∩ M))
    (hR₀ : IsCompact R₀) (hR₀_int : (interior R₀).Nonempty)
    (hβ₀ : 0 < β₀)
    (hR₀_mass : ∀ x ∈ M, ENNReal.ofReal β₀ ≤ diagGaussian (m x) (s x) R₀)
    (_hN : 0 < N) (_hlam : 0 < lam) (_hη : 0 < η) (_hη1 : η < 1)
    {ℓ : Fin d → ℝ} (hℓ : ∀ j, 0 < ℓ j)
    (m₀ : MaternFiveHalvesRKHS R₀ ℓ) {σ : ℝ} (hσ : 0 < σ)
    {k₀ : ℕ} (hk₀ : 1 ≤ k₀)
    (g : MaternFiveHalvesRKHS R₀ ℓ)
    (hg_eq : ∀ z : ↥R₀, g z = latentObjective f r z.1)
    {Ω_EI : Type*} [MeasurableSpace Ω_EI] (P_EI : Measure Ω_EI) [IsProbabilityMeasure P_EI]
    (z : Ω_EI → ℕ → ↥R₀)
    (htraj : ∀ᵐ ω ∂P_EI, IsFixedPriorEITrajectory (MaternFiveHalvesRKHS R₀ ℓ) m₀ σ g k₀ (z ω))
    (hmeas : ∀ n (hn : 1 ≤ n), AEStronglyMeasurable
      (fun ω ↦ Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
        (fun i : Fin n ↦ f (r (z ω i.1).1))) P_EI) :
    ∃ C_EI ≥ 0, ∃ n₀ : ℕ, ∃ (_hn₀ : 1 ≤ n₀),
      ∀ X_sample ∈ pacBayesCertEvent r m s μ M (Metric.diam X) K_φ (K_θ : ℝ) lam η N,
        ∀ n, n₀ ≤ n →
          expectedAmbientSimpleRegret f Ω r P_EI z n ≤
              C_EI * (n : ℝ) ^ (-(1 / (d : ℝ))) + representationGap f X r R₀ ∧
            C_EI * (n : ℝ) ^ (-(1 / (d : ℝ))) + representationGap f X r R₀ ≤
              C_EI * (n : ℝ) ^ (-(1 / (d : ℝ))) +
                (L_f : ℝ) *
                  (setDist M (ambientMinimizers f X) +
                    uniformReconCert (Metric.diam X) β₀ K_φ (K_θ : ℝ) c_μ m_dim ρ₀
                      (truncPacBayesBound r m s (Metric.diam X) K_φ (K_θ : ℝ) lam η
                        X_sample)) := by
  obtain ⟨C_EI, hCEI_nn, n₀, hn₀, hrate⟩ :=
    fixed_representation_latent_ei_rate hd hXΩ hX hXne hΩne
      (hX.image_of_continuousOn hf.continuousOn).bddBelow hΩbdd hf
      (fun z _ ↦ hrX z) hgap hR₀ hR₀_int hℓ m₀ hσ hk₀ g hg_eq
      P_EI z htraj hmeas
  refine ⟨C_EI, hCEI_nn, n₀, hn₀, fun X_sample hX_mem n hn ↦ ?_⟩
  have hcert := (certified_representation_gap hX hXne hf hMX hM hMne hr hrX hs hKφ hEnc
    hc hρ₀ hmass hR₀ hβ₀ hR₀_mass ((mem_pacBayesCertEvent_iff ..).mp hX_mem)).2
  exact ⟨(hrate n hn).2, add_le_add_right hcert _⟩

/-- **Main Theorem (Fixed-representation BO–VAE)**: under the reconstruction-certificate and
fixed-prior Matérn-$5/2$ EI assumptions, there exist constants `C_EI ≥ 0` and `n₀ ≥ 1` (independent
of the BO budget `n` and the certificate sample) such that with probability at least `1 - η` over
the independent certificate sample `D_cert ~ μ^{\otimes N}`, every `n ≥ n₀` satisfies the two-stage
bound `E_EI[min_{1 ≤ i ≤ n} f(r(z_i)) - f_Ω^*] ≤ C_EI * n ^ (-1 / d) + Δ_rep` and
`C_EI * n ^ (-1 / d) + Δ_rep ≤ C_EI * n ^ (-1 / d) + L_f * (δ_M + ε_N^{cert})`. -/
theorem fixed_representation_bovae
    (hd : 0 < d) {f : EuclideanSpace ℝ (Fin D) → ℝ}
    {Ω X M : Set (EuclideanSpace ℝ (Fin D))}
    {r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D)}
    {m s : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin d)}
    {μ : Measure (EuclideanSpace ℝ (Fin D))} [IsProbabilityMeasure μ]
    {R₀ : Set (EuclideanSpace ℝ (Fin d))}
    {L_f K_θ : NNReal} {K_φ c_μ m_dim ρ₀ β₀ lam η : ℝ} {N : ℕ}
    (hXΩ : X ⊆ Ω) (hX : IsCompact X) (hXne : X.Nonempty)
    (hΩne : Ω.Nonempty) (hΩbdd : BddBelow (f '' Ω))
    (hf : LipschitzOnWith L_f f X)
    (hgap : domainRestrictionGap f Ω X = 0)
    (hμM : μ Mᶜ = 0) (hMX : M ⊆ X) (hM : IsCompact M) (hMne : M.Nonempty)
    (hr : LipschitzWith K_θ r) (hrX : ∀ z, r z ∈ X)
    (hs : ∀ x j, 0 < s x j) (hKφ : 0 ≤ K_φ)
    (hEnc : ∀ x y, Real.sqrt (‖m x - m y‖ ^ 2 + ‖s x - s y‖ ^ 2) ≤ K_φ * ‖x - y‖)
    (hc : 0 < c_μ) (hm_dim : 0 < m_dim) (hρ₀ : 0 < ρ₀)
    (hmass : ∀ x ∈ M, ∀ ρ ∈ Set.Ioc 0 ρ₀,
      ENNReal.ofReal (c_μ * ρ ^ m_dim) ≤ μ (Metric.ball x ρ ∩ M))
    (hR₀ : IsCompact R₀) (hR₀_int : (interior R₀).Nonempty)
    (hβ₀ : 0 < β₀)
    (hR₀_mass : ∀ x ∈ M, ENNReal.ofReal β₀ ≤ diagGaussian (m x) (s x) R₀)
    (hN : 0 < N) (hlam : 0 < lam) (hη : 0 < η) (hη1 : η < 1)
    {ℓ : Fin d → ℝ} (hℓ : ∀ j, 0 < ℓ j)
    (m₀ : MaternFiveHalvesRKHS R₀ ℓ) {σ : ℝ} (hσ : 0 < σ)
    {k₀ : ℕ} (hk₀ : 1 ≤ k₀)
    (g : MaternFiveHalvesRKHS R₀ ℓ)
    (hg_eq : ∀ z : ↥R₀, g z = latentObjective f r z.1)
    {Ω_EI : Type*} [MeasurableSpace Ω_EI] (P_EI : Measure Ω_EI) [IsProbabilityMeasure P_EI]
    (z : Ω_EI → ℕ → ↥R₀)
    (htraj : ∀ᵐ ω ∂P_EI, IsFixedPriorEITrajectory (MaternFiveHalvesRKHS R₀ ℓ) m₀ σ g k₀ (z ω))
    (hmeas : ∀ n (hn : 1 ≤ n), AEStronglyMeasurable
      (fun ω ↦ Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
        (fun i : Fin n ↦ f (r (z ω i.1).1))) P_EI) :
    ∃ C_EI ≥ 0, ∃ n₀ : ℕ, ∃ (_hn₀ : 1 ≤ n₀),
      ENNReal.ofReal (1 - η) ≤
        (Measure.pi fun _ : Fin N ↦ μ)
          {X_sample |
            ∀ n, n₀ ≤ n →
              expectedAmbientSimpleRegret f Ω r P_EI z n ≤
                  C_EI * (n : ℝ) ^ (-(1 / (d : ℝ))) + representationGap f X r R₀ ∧
                C_EI * (n : ℝ) ^ (-(1 / (d : ℝ))) + representationGap f X r R₀ ≤
                  C_EI * (n : ℝ) ^ (-(1 / (d : ℝ))) +
                    (L_f : ℝ) *
                      (setDist M (ambientMinimizers f X) +
                        uniformReconCert (Metric.diam X) β₀ K_φ (K_θ : ℝ) c_μ m_dim ρ₀
                          (truncPacBayesBound r m s (Metric.diam X) K_φ (K_θ : ℝ) lam η
                            X_sample))} := by
  obtain ⟨C_EI, hCEI_nn, n₀, hn₀, hevent⟩ :=
    fixed_representation_bovae_on_event hd hXΩ hX hXne hΩne hΩbdd hf hgap hMX hM hMne hr hrX
      hs hKφ hEnc hc hm_dim hρ₀ hmass hR₀ hR₀_int hβ₀ hR₀_mass hN hlam hη hη1 hℓ m₀ hσ hk₀ g
      hg_eq P_EI z htraj hmeas
  refine ⟨C_EI, hCEI_nn, n₀, hn₀, ?_⟩
  have hpb := pacBayes_population_certificate hμM hMX hX.isBounded hr hrX hs hEnc hKφ hN hlam hη
  exact hpb.trans (measure_mono fun X_sample hX_mem ↦ hevent X_sample hX_mem)

/-- Real-valued probability form of the main fixed-representation BO–VAE theorem. -/
theorem fixed_representation_bovae_toReal
    (hd : 0 < d) {f : EuclideanSpace ℝ (Fin D) → ℝ}
    {Ω X M : Set (EuclideanSpace ℝ (Fin D))}
    {r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D)}
    {m s : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin d)}
    {μ : Measure (EuclideanSpace ℝ (Fin D))} [IsProbabilityMeasure μ]
    {R₀ : Set (EuclideanSpace ℝ (Fin d))}
    {L_f K_θ : NNReal} {K_φ c_μ m_dim ρ₀ β₀ lam η : ℝ} {N : ℕ}
    (hXΩ : X ⊆ Ω) (hX : IsCompact X) (hXne : X.Nonempty)
    (hΩne : Ω.Nonempty) (hΩbdd : BddBelow (f '' Ω))
    (hf : LipschitzOnWith L_f f X)
    (hgap : domainRestrictionGap f Ω X = 0)
    (hμM : μ Mᶜ = 0) (hMX : M ⊆ X) (hM : IsCompact M) (hMne : M.Nonempty)
    (hr : LipschitzWith K_θ r) (hrX : ∀ z, r z ∈ X)
    (hs : ∀ x j, 0 < s x j) (hKφ : 0 ≤ K_φ)
    (hEnc : ∀ x y, Real.sqrt (‖m x - m y‖ ^ 2 + ‖s x - s y‖ ^ 2) ≤ K_φ * ‖x - y‖)
    (hc : 0 < c_μ) (hm_dim : 0 < m_dim) (hρ₀ : 0 < ρ₀)
    (hmass : ∀ x ∈ M, ∀ ρ ∈ Set.Ioc 0 ρ₀,
      ENNReal.ofReal (c_μ * ρ ^ m_dim) ≤ μ (Metric.ball x ρ ∩ M))
    (hR₀ : IsCompact R₀) (hR₀_int : (interior R₀).Nonempty)
    (hβ₀ : 0 < β₀)
    (hR₀_mass : ∀ x ∈ M, ENNReal.ofReal β₀ ≤ diagGaussian (m x) (s x) R₀)
    (hN : 0 < N) (hlam : 0 < lam) (hη : 0 < η) (hη1 : η < 1)
    {ℓ : Fin d → ℝ} (hℓ : ∀ j, 0 < ℓ j)
    (m₀ : MaternFiveHalvesRKHS R₀ ℓ) {σ : ℝ} (hσ : 0 < σ)
    {k₀ : ℕ} (hk₀ : 1 ≤ k₀)
    (g : MaternFiveHalvesRKHS R₀ ℓ)
    (hg_eq : ∀ z : ↥R₀, g z = latentObjective f r z.1)
    {Ω_EI : Type*} [MeasurableSpace Ω_EI] (P_EI : Measure Ω_EI) [IsProbabilityMeasure P_EI]
    (z : Ω_EI → ℕ → ↥R₀)
    (htraj : ∀ᵐ ω ∂P_EI, IsFixedPriorEITrajectory (MaternFiveHalvesRKHS R₀ ℓ) m₀ σ g k₀ (z ω))
    (hmeas : ∀ n (hn : 1 ≤ n), AEStronglyMeasurable
      (fun ω ↦ Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
        (fun i : Fin n ↦ f (r (z ω i.1).1))) P_EI) :
    ∃ C_EI ≥ 0, ∃ n₀ : ℕ, ∃ (_hn₀ : 1 ≤ n₀),
      1 - η ≤
        ((Measure.pi fun _ : Fin N ↦ μ)
          {X_sample |
            ∀ n, n₀ ≤ n →
              expectedAmbientSimpleRegret f Ω r P_EI z n ≤
                  C_EI * (n : ℝ) ^ (-(1 / (d : ℝ))) + representationGap f X r R₀ ∧
                C_EI * (n : ℝ) ^ (-(1 / (d : ℝ))) + representationGap f X r R₀ ≤
                  C_EI * (n : ℝ) ^ (-(1 / (d : ℝ))) +
                    (L_f : ℝ) *
                      (setDist M (ambientMinimizers f X) +
                        uniformReconCert (Metric.diam X) β₀ K_φ (K_θ : ℝ) c_μ m_dim ρ₀
                          (truncPacBayesBound r m s (Metric.diam X) K_φ (K_θ : ℝ) lam η
                            X_sample))}).toReal := by
  obtain ⟨C_EI, hCEI_nn, n₀, hn₀, hprob⟩ :=
    fixed_representation_bovae hd hXΩ hX hXne hΩne hΩbdd hf hgap hμM hMX hM hMne hr hrX hs
      hKφ hEnc hc hm_dim hρ₀ hmass hR₀ hR₀_int hβ₀ hR₀_mass hN hlam hη hη1 hℓ m₀ hσ hk₀ g
      hg_eq P_EI z htraj hmeas
  exact ⟨C_EI, hCEI_nn, n₀, hn₀,
    (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp hprob⟩

/-- **Fixed-representation asymptote**: under the fixed-prior Matérn-$5/2$ EI assumptions with
`Δ_X = 0`, the expected ambient simple regret converges to the fixed-VAE representation gap `Δ_rep`
as the BO evaluation budget `n → ∞`. -/
theorem fixed_representation_asymptote
    (hd : 0 < d) {f : EuclideanSpace ℝ (Fin D) → ℝ}
    {Ω X : Set (EuclideanSpace ℝ (Fin D))}
    {r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D)}
    {R₀ : Set (EuclideanSpace ℝ (Fin d))}
    {L_f : NNReal}
    (hXΩ : X ⊆ Ω) (hX : IsCompact X) (hXne : X.Nonempty) (hΩne : Ω.Nonempty)
    (hXbdd : BddBelow (f '' X)) (hΩbdd : BddBelow (f '' Ω))
    (hf : LipschitzOnWith L_f f X) (hrX : ∀ z ∈ R₀, r z ∈ X)
    (hgap : domainRestrictionGap f Ω X = 0)
    (hR₀ : IsCompact R₀) (hR₀_int : (interior R₀).Nonempty)
    {ℓ : Fin d → ℝ} (hℓ : ∀ j, 0 < ℓ j)
    (m₀ : MaternFiveHalvesRKHS R₀ ℓ) {σ : ℝ} (hσ : 0 < σ)
    {k₀ : ℕ} (hk₀ : 1 ≤ k₀)
    (g : MaternFiveHalvesRKHS R₀ ℓ)
    (hg_eq : ∀ z : ↥R₀, g z = latentObjective f r z.1)
    {Ω_EI : Type*} [MeasurableSpace Ω_EI] (P_EI : Measure Ω_EI) [IsProbabilityMeasure P_EI]
    (z : Ω_EI → ℕ → ↥R₀)
    (htraj : ∀ᵐ ω ∂P_EI, IsFixedPriorEITrajectory (MaternFiveHalvesRKHS R₀ ℓ) m₀ σ g k₀ (z ω))
    (hmeas : ∀ n (hn : 1 ≤ n), AEStronglyMeasurable
      (fun ω ↦ Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
        (fun i : Fin n ↦ f (r (z ω i.1).1))) P_EI) :
    Filter.Tendsto (expectedAmbientSimpleRegret f Ω r P_EI z) Filter.atTop
      (nhds (representationGap f X r R₀)) := by
  obtain ⟨C_EI, _, n₀, _, hrate⟩ :=
    fixed_representation_latent_ei_rate hd hXΩ hX hXne hΩne hXbdd hΩbdd hf hrX hgap
      hR₀ hR₀_int hℓ m₀ hσ hk₀ g hg_eq P_EI z htraj hmeas
  have hinv_pos : (0 : ℝ) < 1 / (d : ℝ) := by positivity
  have hrpow : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / (d : ℝ)))) Filter.atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop hinv_pos).comp tendsto_natCast_atTop_atTop
  have hup : Filter.Tendsto
      (fun n : ℕ ↦ C_EI * (n : ℝ) ^ (-(1 / (d : ℝ))) + representationGap f X r R₀)
      Filter.atTop (nhds (representationGap f X r R₀)) := by
    simpa only [mul_zero, zero_add] using (tendsto_const_nhds.mul hrpow).add tendsto_const_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · exact Filter.eventually_atTop.mpr ⟨n₀, fun n hn ↦ (hrate n hn).1⟩
  · exact Filter.eventually_atTop.mpr ⟨n₀, fun n hn ↦ (hrate n hn).2⟩

/-- **Exact-representation rate**: if `Δ_X = 0` and `Δ_rep = 0`, then the expected ambient simple
regret decays at rate `C_EI * n ^ (-1 / d)` for all `n ≥ n₀`. -/
theorem fixed_exact_representation_rate
    (hd : 0 < d) {f : EuclideanSpace ℝ (Fin D) → ℝ}
    {Ω X : Set (EuclideanSpace ℝ (Fin D))}
    {r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D)}
    {R₀ : Set (EuclideanSpace ℝ (Fin d))}
    {L_f : NNReal}
    (hXΩ : X ⊆ Ω) (hX : IsCompact X) (hXne : X.Nonempty) (hΩne : Ω.Nonempty)
    (hXbdd : BddBelow (f '' X)) (hΩbdd : BddBelow (f '' Ω))
    (hf : LipschitzOnWith L_f f X) (hrX : ∀ z ∈ R₀, r z ∈ X)
    (hgap : domainRestrictionGap f Ω X = 0)
    (hrep : representationGap f X r R₀ = 0)
    (hR₀ : IsCompact R₀) (hR₀_int : (interior R₀).Nonempty)
    {ℓ : Fin d → ℝ} (hℓ : ∀ j, 0 < ℓ j)
    (m₀ : MaternFiveHalvesRKHS R₀ ℓ) {σ : ℝ} (hσ : 0 < σ)
    {k₀ : ℕ} (hk₀ : 1 ≤ k₀)
    (g : MaternFiveHalvesRKHS R₀ ℓ)
    (hg_eq : ∀ z : ↥R₀, g z = latentObjective f r z.1)
    {Ω_EI : Type*} [MeasurableSpace Ω_EI] (P_EI : Measure Ω_EI) [IsProbabilityMeasure P_EI]
    (z : Ω_EI → ℕ → ↥R₀)
    (htraj : ∀ᵐ ω ∂P_EI, IsFixedPriorEITrajectory (MaternFiveHalvesRKHS R₀ ℓ) m₀ σ g k₀ (z ω))
    (hmeas : ∀ n (hn : 1 ≤ n), AEStronglyMeasurable
      (fun ω ↦ Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
        (fun i : Fin n ↦ f (r (z ω i.1).1))) P_EI) :
    ∃ C_EI ≥ 0, ∃ n₀ : ℕ, ∃ (_hn₀ : 1 ≤ n₀),
      ∀ n, n₀ ≤ n →
        0 ≤ expectedAmbientSimpleRegret f Ω r P_EI z n ∧
          expectedAmbientSimpleRegret f Ω r P_EI z n ≤ C_EI * (n : ℝ) ^ (-(1 / (d : ℝ))) := by
  obtain ⟨C_EI, hCEI_nn, n₀, hn₀, hrate⟩ :=
    fixed_representation_latent_ei_rate hd hXΩ hX hXne hΩne hXbdd hΩbdd hf hrX hgap
      hR₀ hR₀_int hℓ m₀ hσ hk₀ g hg_eq P_EI z htraj hmeas
  refine ⟨C_EI, hCEI_nn, n₀, hn₀, fun n hn ↦ ?_⟩
  simpa only [hrep, add_zero] using hrate n hn

/-- **Exact-representation big-$O$ bound**: if `Δ_X = 0` and `Δ_rep = 0`, then the expected ambient
simple regret is `O(n ^ (-1 / d))` as `n → ∞`. -/
theorem fixed_exact_representation_isBigO
    (hd : 0 < d) {f : EuclideanSpace ℝ (Fin D) → ℝ}
    {Ω X : Set (EuclideanSpace ℝ (Fin D))}
    {r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D)}
    {R₀ : Set (EuclideanSpace ℝ (Fin d))}
    {L_f : NNReal}
    (hXΩ : X ⊆ Ω) (hX : IsCompact X) (hXne : X.Nonempty) (hΩne : Ω.Nonempty)
    (hXbdd : BddBelow (f '' X)) (hΩbdd : BddBelow (f '' Ω))
    (hf : LipschitzOnWith L_f f X) (hrX : ∀ z ∈ R₀, r z ∈ X)
    (hgap : domainRestrictionGap f Ω X = 0)
    (hrep : representationGap f X r R₀ = 0)
    (hR₀ : IsCompact R₀) (hR₀_int : (interior R₀).Nonempty)
    {ℓ : Fin d → ℝ} (hℓ : ∀ j, 0 < ℓ j)
    (m₀ : MaternFiveHalvesRKHS R₀ ℓ) {σ : ℝ} (hσ : 0 < σ)
    {k₀ : ℕ} (hk₀ : 1 ≤ k₀)
    (g : MaternFiveHalvesRKHS R₀ ℓ)
    (hg_eq : ∀ z : ↥R₀, g z = latentObjective f r z.1)
    {Ω_EI : Type*} [MeasurableSpace Ω_EI] (P_EI : Measure Ω_EI) [IsProbabilityMeasure P_EI]
    (z : Ω_EI → ℕ → ↥R₀)
    (htraj : ∀ᵐ ω ∂P_EI, IsFixedPriorEITrajectory (MaternFiveHalvesRKHS R₀ ℓ) m₀ σ g k₀ (z ω))
    (hmeas : ∀ n (hn : 1 ≤ n), AEStronglyMeasurable
      (fun ω ↦ Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
        (fun i : Fin n ↦ f (r (z ω i.1).1))) P_EI) :
    (expectedAmbientSimpleRegret f Ω r P_EI z) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / (d : ℝ)))) := by
  obtain ⟨C_EI, _, n₀, _, hrate⟩ :=
    fixed_exact_representation_rate hd hXΩ hX hXne hΩne hXbdd hΩbdd hf hrX hgap hrep
      hR₀ hR₀_int hℓ m₀ hσ hk₀ g hg_eq P_EI z htraj hmeas
  rw [Asymptotics.isBigO_iff]
  refine ⟨C_EI, Filter.eventually_atTop.mpr ⟨n₀, fun n hn ↦ ?_⟩⟩
  obtain ⟨h0, hle⟩ := hrate n hn
  rw [Real.norm_of_nonneg h0, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  exact hle

/-- Sufficient certificate condition for exact representation: on the population reconstruction
event, vanishing support distance `δ_M = 0` and vanishing uniform reconstruction certificate
`ε_N^{cert} = 0` force `Δ_rep = 0`. -/
theorem representationGap_eq_zero_of_cert_zero
    {f : EuclideanSpace ℝ (Fin D) → ℝ}
    {X M : Set (EuclideanSpace ℝ (Fin D))}
    {r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D)}
    {m s : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin d)}
    {μ : Measure (EuclideanSpace ℝ (Fin D))} [IsFiniteMeasure μ]
    {R₀ : Set (EuclideanSpace ℝ (Fin d))}
    {L_f K_θ : NNReal} {K_φ c_μ m_dim ρ₀ ε_bar β₀ : ℝ}
    (hX : IsCompact X) (hXne : X.Nonempty) (hf : LipschitzOnWith L_f f X)
    (hMX : M ⊆ X) (hM : IsCompact M) (hMne : M.Nonempty)
    (hr : LipschitzWith K_θ r) (hrX : ∀ z, r z ∈ X)
    (hs : ∀ x j, 0 < s x j) (hKφ : 0 ≤ K_φ)
    (hEnc : ∀ x y, Real.sqrt (‖m x - m y‖ ^ 2 + ‖s x - s y‖ ^ 2) ≤ K_φ * ‖x - y‖)
    (hc : 0 < c_μ) (hρ₀ : 0 < ρ₀)
    (hmass : ∀ x ∈ M, ∀ ρ ∈ Set.Ioc 0 ρ₀,
      ENNReal.ofReal (c_μ * ρ ^ m_dim) ≤ μ (Metric.ball x ρ ∩ M))
    (hR₀ : IsCompact R₀) (hβ₀ : 0 < β₀)
    (hR₀_mass : ∀ x ∈ M, ENNReal.ofReal β₀ ≤ diagGaussian (m x) (s x) R₀)
    (hint_le : ∫ x in M, popReconLoss r m s x ∂μ ≤ ε_bar)
    (hδ : setDist M (ambientMinimizers f X) = 0)
    (hε : uniformReconCert (Metric.diam X) β₀ K_φ (K_θ : ℝ) c_μ m_dim ρ₀ ε_bar = 0) :
    representationGap f X r R₀ = 0 := by
  obtain ⟨h0, hle⟩ := certified_representation_gap hX hXne hf hMX hM hMne hr hrX hs hKφ hEnc
    hc hρ₀ hmass hR₀ hβ₀ hR₀_mass hint_le
  rw [hδ, hε, add_zero, mul_zero] at hle
  exact le_antisymm hle h0

end FixedRepresentationTheory

end Papers.arxiv_2510_15435
