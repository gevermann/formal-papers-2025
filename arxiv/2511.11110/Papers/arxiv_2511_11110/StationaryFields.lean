module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko Voutilainen, Pauliina Ilmonen, Lauri
   Viitasaari, "Characterization of continuous stationary fields as generalized
   Ornstein-Uhlenbeck fields via multi-parameter Langevin equation and multiple
   Riemann-Stieltjes integration", arXiv:2511.11110, https://arxiv.org/abs/2511.11110. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_11110.BijectionMTheta

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Characterization of Continuous Stationary Fields via Multi-Parameter Langevin Equations

This module proves Theorems 4.5, 4.6, Lemma 4.8, Remark 4.9, and Theorem 4.10 of
`versio6.tex`, together with joint non-vacuity verification of the main theorems on the concrete
smooth stationary field `harmonicStationaryField N` on `(AddCircle (2 * π), haarAddCircle)`, under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2511_11110.isStationaryField_satisfiesLangevin_mTheta`:
  every continuous stationary field `X` satisfies the multi-parameter Langevin equation driven by
  `G = (𝓜_Θ ∘ 𝓛_Θ)(X) ∈ 𝓖_{Θ,0}` (`Theorem 4.5`).
* `Papers.arxiv_2511_11110.SatisfiesLangevin.congr_left`,
  `Papers.arxiv_2511_11110.SatisfiesLangevin.of_gThetaZeroEquiv`, and
  `Papers.arxiv_2511_11110.SatisfiesLangevin.lampertiTransform_isImproperExpRSIntegral`:
  invariance of `SatisfiesLangevin` and improper exponential RS integral property of `𝓛_Θ X` for
  stationary Langevin solutions.
* `Papers.arxiv_2511_11110.memGTheta_exists_unique_stationary_langevin` and
  `Papers.arxiv_2511_11110.memGTheta_exists_unique_stationary_langevin_dimOne`:
  for any `G ∈ 𝓖_Θ` admitting a path-continuous improper exponential RS integral (and
  unconditionally in dimension `N = 1`), `X = (𝓛_Θ⁻¹ ∘ 𝓜_Θ⁻¹)(G)` is the unique continuous
  stationary solution to the Langevin equation driven by `G` up to `P`-indistinguishability
  (`Theorem 4.6`).
* `Papers.arxiv_2511_11110.langevin_unique_thetaEquivalent`:
  uniqueness of general Langevin solutions up to `ThetaEquivalent Θ · · P` (`Lemma 4.8`).
* `Papers.arxiv_2511_11110.langevin_unique_two_dim_boundary` and
  `Papers.arxiv_2511_11110.langevin_unique_one_dim`:
  two-dimensional boundary reduction (`X(0, t₂) =ᵐ Y(0, t₂)`) and one-dimensional classical
  uniqueness (`X(0) =ᵐ Y(0)`) (`Remark 4.9`).
* `Papers.arxiv_2511_11110.IsUniqueLangevinBoundarySolution`,
  `Papers.arxiv_2511_11110.characterization_stationary_langevin`, and
  `Papers.arxiv_2511_11110.langevin_driving_gThetaZero_unique`:
  unconditional biconditional characterization of continuous stationary fields as unique
  boundary-value solutions to the Langevin equation driven by `G ∈ 𝓖_{Θ,0}`, plus
  `GThetaZeroEquiv`-uniqueness of the driving noise `G` (`Theorem 4.10`).
* `Papers.arxiv_2511_11110.harmonicStationaryField_main_theorems_nonvacuous`:
  joint non-vacuity verification instantiating Theorems 4.3, 4.5, 4.6, and 4.10 simultaneously on
  `harmonicStationaryField N` for all `N ≥ 1` and `Θ ∈ (0, ∞)^N`.

## Source correspondence

* Theorem 4.5 (`\label{theorem:1}`, lines 1291–1317):
  `isStationaryField_satisfiesLangevin_mTheta`.
* Theorem 4.6 (`\label{theorem:2}`, lines 1392–1401):
  `memGTheta_exists_unique_stationary_langevin`,
  `memGTheta_exists_unique_stationary_langevin_dimOne`.
* Lemma 4.8 (`\label{lemma:uniqueness}`, lines 1462–1483):
  `langevin_unique_thetaEquivalent`.
* Remark 4.9 (`versio6.tex`, lines 1486–1496):
  `langevin_unique_two_dim_boundary`, `langevin_unique_one_dim`.
* Theorem 4.10 (`\label{theorem:supreme}`, lines 1524–1571):
  `IsUniqueLangevinBoundarySolution`, `characterization_stationary_langevin`,
  `langevin_driving_gThetaZero_unique`.

## Formalization notes

* **Path continuity of the improper exponential integral (`Theorem 4.6`,
  `versio6.tex:1392–1401`)**: `Definition 2.26` (`IsImproperExpRSIntegral`) defines `𝓜_Θ⁻¹ G` as
  a limit in `P`-measure, whereas `SatisfiesLangevin` requires almost-sure sample-path continuity.
  Consequently, `memGTheta_exists_unique_stationary_langevin` takes an explicit
  `HasContImproperExpRSIntegral Θ G P` hypothesis for general `N ≥ 1`, while
  `memGTheta_exists_unique_stationary_langevin_dimOne` recovers the unconditional statement in
  dimension `N = 1` via `MemGTheta.hasContImproperExpRSIntegral_dimOne`. In contrast, Theorem 4.10
  (`characterization_stationary_langevin`, `langevin_driving_gThetaZero_unique`) remains
  unconditional for raw `MemGThetaZero Θ G P`, because any boundary-value Langevin solution `X`
  forces `𝓛_Θ X` to be a path-continuous improper exponential integral witness for `G`. See
  `Papers/arxiv_2511_11110/README.md` (`## Formalization Notes`), as well as
  `RiemannStieltjesIBP.lean`, `Variations.lean`, `RiemannStieltjesRadon.lean`,
  `DifferentialCalculus.lean`, `HypertriangleIntegral.lean`, `MThetaInverse.lean`,
  `BijectionMTheta.lean`, and `MixedRegularityErrata.lean` for the Section 2–4 regularity and
  restricted-integral notes (`[NeZero N]` standing convention).
-/

open MeasureTheory Set Filter
open scoped Topology

public section

namespace Papers.arxiv_2511_11110

section StationaryFields

variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private theorem continuous_finset_sum_aux {ι X : Type*} [TopologicalSpace X] (I : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ I, Continuous (f i)) : Continuous fun x ↦ ∑ i ∈ I, f i x := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a I ha ih =>
      have hsum : (fun x ↦ ∑ i ∈ insert a I, f i x) = fun x ↦ f a x + ∑ i ∈ I, f i x :=
        funext fun _ ↦ Finset.sum_insert ha
      rw [hsum]
      exact (hf a (Finset.mem_insert_self a I)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem continuousOn_finset_sum_aux {ι X : Type*} [TopologicalSpace X] (I : Finset ι)
    {F : ι → X → ℝ} {U : Set X} (hF : ∀ k ∈ I, ContinuousOn (F k) U) :
    ContinuousOn (fun x ↦ ∑ k ∈ I, F k x) U := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a I ha ih =>
      have ha_cont := hF a (Finset.mem_insert_self a I)
      have hI_cont := ih fun k hk ↦ hF k (Finset.mem_insert_of_mem hk)
      have hfun : (fun x ↦ ∑ k ∈ insert a I, F k x) = fun x ↦ F a x + ∑ k ∈ I, F k x :=
        funext fun _ ↦ Finset.sum_insert ha
      rw [hfun]
      exact ha_cont.add hI_cont

private theorem continuousOn_subRectIncrement_sf {v : Finset (Fin N)} {g : (Fin N → ℝ) → ℝ}
    {s t a b : Fin N → ℝ} (hg : ContinuousOn g (hyperrect s t))
    (ha : a ∈ hyperrect s t) (hb : b ∈ hyperrect s t) :
    ContinuousOn (fun z ↦ subRectIncrement v g a b z) (hyperrect s t) := by
  classical
  simp only [subRectIncrement_def]
  refine continuousOn_finset_sum_aux v.powerset fun q _ ↦ continuousOn_const.mul ?_
  refine hg.comp ?_ fun z hz ↦ coordSplice_mem_hyperrect v (coordSplice_mem_hyperrect q ha hb) hz
  refine Continuous.continuousOn (continuous_pi fun i ↦ ?_)
  have hcoord : (fun z : Fin N → ℝ ↦ coordSplice v (coordSplice q a b) z i) =
      fun z ↦ if i ∈ v then coordSplice q a b i else z i := by
    ext z; by_cases hiv : i ∈ v <;> simp [hiv]
  rw [hcoord]
  by_cases hiv : i ∈ v
  · simp only [hiv, ↓reduceIte]; exact continuous_const
  · simp only [hiv, ↓reduceIte]; exact continuous_apply i

/-! ### Theorem 4.5: Stationary fields satisfy the Langevin equation -/

/-- Deterministic product-rule identity underlying the Langevin differential equation: for smooth
`f(r) = exp(Θ · r)` and continuous `fX : (Fin N → ℝ) → ℝ`, the integrated Langevin operator
`∑ u, (∏_{i ∈ u} Θ_i) ∫_0^t d_{-u} fX(r) dr_u` equals `∫_0^t exp(-Θ · r) d(exp(Θ · r) fX(r))`. -/
theorem langevinLHS_det_eq_rsIntegral (Θ : Fin N → ℝ)
    {fX : (Fin N → ℝ) → ℝ} (hfX : Continuous fX) (t : Fin N → ℝ) :
    (∑ u : Finset (Fin N), (∏ i ∈ u, Θ i) * mixedRSIntegral u (fun _ ↦ 1) fX 0 t) =
      rsIntegral (fun r ↦ Real.exp (-∑ i, Θ i * r i))
        (fun r ↦ Real.exp (∑ i, Θ i * r i) * fX r) 0 t := by
  let fPos : (Fin N → ℝ) → ℝ := fun r ↦ Real.exp (∑ i, Θ i * r i)
  let fNeg : (Fin N → ℝ) → ℝ := fun r ↦ Real.exp (-∑ i, Θ i * r i)
  have hfPos_smooth : HasContMixedPartialsOn Finset.univ fPos (hyperrect (0 ⊓ t) (0 ⊔ t)) :=
    hasContMixedPartialsOn_exp_linear Finset.univ Θ _
  have hfNeg_smooth : HasContMixedPartialsOn Finset.univ fNeg (hyperrect (0 ⊓ t) (0 ⊔ t)) := by
    have heq : fNeg = fun r ↦ Real.exp (∑ i, (-Θ) i * r i) := by
      ext r; simp [fNeg, Finset.sum_neg_distrib]
    rw [heq]
    exact hasContMixedPartialsOn_exp_linear Finset.univ (-Θ) _
  have hprod := (rsIntegral_mul_eq_sum_mixedRSIntegral hfPos_smooth hfX.continuousOn
    hfNeg_smooth).2.2
  rw [hprod]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hfun_u : (fun r ↦ fNeg r * mixedPartial u fPos r) = fun _ ↦ ∏ i ∈ u, Θ i := by
    ext r
    have hexp1 : fNeg r * fPos r = 1 := by
      dsimp only [fPos, fNeg]; rw [← Real.exp_add]; simp
    rw [mixedPartial_exp_linear u Θ r]
    calc
      fNeg r * ((∏ i ∈ u, Θ i) * fPos r) = (∏ i ∈ u, Θ i) * (fNeg r * fPos r) := by ring
      _ = ∏ i ∈ u, Θ i := by rw [hexp1, mul_one]
  rw [hfun_u, mixedRSIntegral_def, mixedRSIntegral_def, orientedSubBoxIntegral_def,
    orientedSubBoxIntegral_def, subBoxSetIntegral_def, subBoxSetIntegral_def]
  have hin : ∀ p ∈ subBoxIcc u (0 ⊓ t) (0 ⊔ t),
      subRSIntegral uᶜ (fun _ ↦ ∏ i ∈ u, Θ i) fX 0 t (subBoxSplice u t p) =
        (∏ i ∈ u, Θ i) * subRSIntegral uᶜ (fun _ ↦ 1) fX 0 t (subBoxSplice u t p) := fun p _ ↦ by
    have hI := hasOrientedSubRSIntegral_one uᶜ fX 0 t (subBoxSplice u t p)
    have hc : (fun _ : Fin N → ℝ ↦ ∏ i ∈ u, Θ i) = fun _ ↦ (∏ i ∈ u, Θ i) * 1 :=
      funext fun _ ↦ (mul_one _).symm
    rw [hc, (hI.const_mul_left (∏ i ∈ u, Θ i)).subRSIntegral_eq, hI.subRSIntegral_eq]
  have hmeas : MeasurableSet (subBoxIcc u (0 ⊓ t) (0 ⊔ t)) := by
    rw [subBoxIcc_def]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  rw [setIntegral_congr_fun hmeas hin, integral_const_mul]; ring

/-- For `[NeZero N]`, `[IsFiniteMeasure P]`, `Θ ∈ (0, ∞)^N`, and any a.e. path-continuous
stationary field `X`, `G = mTheta Θ (lampertiTransform Θ X)` belongs to `𝓖_{Θ,0}` and `X`
satisfies the multi-parameter Langevin equation driven by `G`. -/
theorem isStationaryField_satisfiesLangevin_mTheta [NeZero N] [IsFiniteMeasure P]
    {Θ : Fin N → ℝ} (hΘ : IsPosParam Θ) {X : (Fin N → ℝ) → Ω → ℝ}
    (hX : IsStationaryField X P) (hXcont : HasAEContinuousPaths X P) :
    MemGThetaZero Θ (mTheta Θ (lampertiTransform Θ X)) P ∧
      SatisfiesLangevin Θ X (mTheta Θ (lampertiTransform Θ X)) P := by
  let G := mTheta Θ (lampertiTransform Θ X)
  have hG_mem : MemGThetaZero Θ G P := mTheta_lampertiTransform_memGThetaZero hΘ hX hXcont
  refine ⟨hG_mem, ?_⟩
  rw [satisfiesLangevin_def]
  refine ⟨hXcont, hG_mem.memGTheta.hasAEContinuousPaths, fun t ↦ ?_⟩
  have hdG := mTheta_ae_rsIntegral_eq Θ (hXcont.lampertiTransform Θ)
  filter_upwards [hXcont.ae_continuous, hdG] with ω hXω hdGω
  have hLHS := langevinLHS_det_eq_rsIntegral Θ hXω t
  have hZ : (fun r : Fin N → ℝ ↦ Real.exp (∑ i, Θ i * r i) * X r ω) =
      fun r ↦ lampertiTransform Θ X (expPos r) ω := by
    ext r; simp [lampertiTransform_apply]
  have hg1 : HasContMixedPartialsOn Finset.univ (fun _ : Fin N → ℝ ↦ (1 : ℝ))
      (hyperrect (0 ⊓ t) (0 ⊔ t)) :=
    hasContMixedPartialsOn_const Finset.univ 1 _
  have hdG_t := hdGω 0 t hg1
  simp only [one_mul] at hdG_t
  rw [langevinLHS_def, hLHS, hZ, ← hdG_t,
    (hasOrientedRSIntegral_one (fun r ↦ G r ω) 0 t).rsIntegral_eq]

/-! ### Invariance of `SatisfiesLangevin` and Theorem 4.6 -/

/-- `SatisfiesLangevin Θ · G P` is invariant under `FieldsIndistinguishable` in `X`. -/
theorem SatisfiesLangevin.congr_left {Θ : Fin N → ℝ} {X₁ X₂ G : (Fin N → ℝ) → Ω → ℝ}
    (hL : SatisfiesLangevin Θ X₁ G P) (hX : FieldsIndistinguishable X₁ X₂ P) :
    SatisfiesLangevin Θ X₂ G P := by
  rw [satisfiesLangevin_def] at hL ⊢
  refine ⟨hL.1.of_indistinguishable hX, hL.2.1, fun t ↦ ?_⟩
  rw [fieldsIndistinguishable_def] at hX
  filter_upwards [hL.2.2 t, hX] with ω hω hXω
  have hfun : (fun r ↦ X₂ r ω) = fun r ↦ X₁ r ω := funext fun r ↦ (hXω r).symm
  simpa [langevinLHS_def, hfun] using hω

/-- `SatisfiesLangevin Θ X · P` is invariant under `GThetaZeroEquiv` when the new driving field
has a.e. continuous paths. -/
theorem SatisfiesLangevin.of_gThetaZeroEquiv {Θ : Fin N → ℝ} {X G₁ G₂ : (Fin N → ℝ) → Ω → ℝ}
    (hL : SatisfiesLangevin Θ X G₁ P) (hG₂ : HasAEContinuousPaths G₂ P)
    (heq : GThetaZeroEquiv G₁ G₂ P) :
    SatisfiesLangevin Θ X G₂ P := by
  rw [satisfiesLangevin_def] at hL ⊢
  refine ⟨hL.1, hG₂, fun t ↦ ?_⟩
  rw [gThetaZeroEquiv_def] at heq
  filter_upwards [hL.2.2 t, heq] with ω hω ⟨hF, _⟩
  have h0 := rectIncrement_eq_zero_iff_isProperCoordDecomp.mpr hF.isProperCoordDecomp 0 t
  have hsplit : (fun r ↦ G₂ r ω) = fun r ↦ G₁ r ω + (G₂ r ω - G₁ r ω) := funext fun _ ↦ by ring
  change langevinLHS Θ X t ω = rectIncrement (fun r ↦ G₂ r ω) 0 t
  rw [hsplit, rectIncrement_add, h0, add_zero]
  exact hω

/-- For `[NeZero N]`, `[IsFiniteMeasure P]`, `Θ ∈ (0, ∞)^N`, and any stationary solution `X` of
`SatisfiesLangevin Θ X G P`, `lampertiTransform Θ X` is an improper exponential
Riemann-Stieltjes integral of `G`. -/
theorem SatisfiesLangevin.lampertiTransform_isImproperExpRSIntegral [NeZero N] [IsFiniteMeasure P]
    {Θ : Fin N → ℝ} (hΘ : IsPosParam Θ) {X G : (Fin N → ℝ) → Ω → ℝ}
    (hX : IsStationaryField X P) (hL : SatisfiesLangevin Θ X G P) :
    IsImproperExpRSIntegral Θ G (lampertiTransform Θ X) P := by
  have hX_cont : HasAEContinuousPaths X P := (satisfiesLangevin_def Θ X G P ▸ hL).1
  let G' := mTheta Θ (lampertiTransform Θ X)
  obtain ⟨_, hG'_sol⟩ := isStationaryField_satisfiesLangevin_mTheta hΘ hX hX_cont
  have hdG_eq : ∀ (u : ℝ) (t : Fin N → ℝ),
      expRSApprox Θ G' u t =ᵐ[P] expRSApprox Θ G u t := fun u t ↦ by
    have hdiff1 := hG'_sol.ae_rsIntegral_eq
    have hdiff2 := hL.ae_rsIntegral_eq
    filter_upwards [hdiff1, hdiff2] with ω h1 h2
    have hgExp := hasContMixedPartialsOn_exp_linear Finset.univ Θ
      (hyperrect ((fun _ ↦ -u) ⊓ t) ((fun _ ↦ -u) ⊔ t))
    rw [expRSApprox_def, expRSApprox_def, ← h1 (fun _ ↦ -u) t hgExp,
      ← h2 (fun _ ↦ -u) t hgExp]
  have hbase := mTheta_isImproperExpRSIntegral hΘ (hX.lampertiTransform Θ)
    (hX_cont.lampertiTransform Θ)
  rw [isImproperExpRSIntegral_def] at hbase ⊢
  refine ⟨hbase.1, fun t ↦ ?_⟩
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  refine ((tendstoInMeasure_iff_norm.mp (hbase.2 t)) ε hε).congr fun u ↦ measure_congr ?_
  filter_upwards [hdG_eq u t] with ω hω
  simp [G', hω]

/-- For `[NeZero N]`, `[IsFiniteMeasure P]`, `Θ ∈ (0, ∞)^N`, and any `G ∈ 𝓖_Θ` admitting a
path-continuous improper exponential Riemann-Stieltjes integral, the field
`X = lampertiInv Θ (mThetaInv Θ G P)` is an a.e. path-continuous stationary solution of
`SatisfiesLangevin Θ X G P`, and every a.e. path-continuous stationary solution `X'` is
`P`-indistinguishable from `X`. -/
theorem memGTheta_exists_unique_stationary_langevin [NeZero N] [IsFiniteMeasure P]
    {Θ : Fin N → ℝ} (hΘ : IsPosParam Θ) {G : (Fin N → ℝ) → Ω → ℝ}
    (hG : MemGTheta Θ G P) (hGc : HasContImproperExpRSIntegral Θ G P) :
    let X := lampertiInv Θ (mThetaInv Θ G P)
    IsStationaryField X P ∧ HasAEContinuousPaths X P ∧ SatisfiesLangevin Θ X G P ∧
      ∀ X' : (Fin N → ℝ) → Ω → ℝ,
        IsStationaryField X' P → SatisfiesLangevin Θ X' G P →
          FieldsIndistinguishable X' X P := by
  intro X
  obtain ⟨hX_stat, hX_cont⟩ := lampertiInv_mThetaInv_isStationary hΘ hG hGc
  let Y := mThetaInv Θ G P
  have hLY : lampertiTransform Θ X = Y := lampertiTransform_lampertiInv Θ Y
  have hGtilde_sol := (isStationaryField_satisfiesLangevin_mTheta hΘ hX_stat hX_cont).2
  have hdY := mThetaInv_ae_rsIntegral_eq hG hGc
  have hdGt := mTheta_ae_rsIntegral_eq Θ (mThetaInv_hasAEContinuousPosPaths hGc)
  have hX_sol : SatisfiesLangevin Θ X G P := by
    rw [satisfiesLangevin_def] at hGtilde_sol ⊢
    refine ⟨hX_cont, hG.hasAEContinuousPaths, fun t ↦ ?_⟩
    filter_upwards [hGtilde_sol.2.2 t, hdY, hdGt] with ω hω_t hdYω hdGtω
    have hg1 : HasContMixedPartialsOn Finset.univ (fun _ : Fin N → ℝ ↦ (1 : ℝ))
        (hyperrect (0 ⊓ t) (0 ⊔ t)) :=
      hasContMixedPartialsOn_const Finset.univ 1 _
    have hgNeg : HasContMixedPartialsOn Finset.univ (fun r : Fin N → ℝ ↦ Real.exp (-∑ i, Θ i * r i))
        (hyperrect (0 ⊓ t) (0 ⊔ t)) := by
      have heq : (fun r : Fin N → ℝ ↦ Real.exp (-∑ i, Θ i * r i)) =
          fun r ↦ Real.exp (∑ i, (-Θ) i * r i) := by ext r; simp [Finset.sum_neg_distrib]
      rw [heq]; exact hasContMixedPartialsOn_exp_linear Finset.univ (-Θ) _
    have h1 := hdGtω 0 t hg1
    simp only [one_mul] at h1
    have h2 := hdYω 0 t hgNeg
    have hexp_cancel : (fun r : Fin N → ℝ ↦
        Real.exp (-∑ i, Θ i * r i) * Real.exp (∑ i, Θ i * r i)) = fun _ ↦ 1 := by
      ext r; rw [← Real.exp_add]; simp
    rw [hexp_cancel] at h2
    have hGt_inc : rectIncrement (fun r ↦ mTheta Θ (lampertiTransform Θ X) r ω) 0 t =
        rectIncrement (fun r ↦ G r ω) 0 t := by
      rw [hLY, ← (hasOrientedRSIntegral_one (fun r ↦ mTheta Θ Y r ω) 0 t).rsIntegral_eq,
        ← (hasOrientedRSIntegral_one (fun r ↦ G r ω) 0 t).rsIntegral_eq, h1]
      exact h2
    change langevinLHS Θ X t ω = rectIncrement (fun r ↦ G r ω) 0 t
    have hω_t' : langevinLHS Θ X t ω =
        rectIncrement (fun r ↦ mTheta Θ (lampertiTransform Θ X) r ω) 0 t := hω_t
    exact hω_t'.trans hGt_inc
  refine ⟨hX_stat, hX_cont, hX_sol, fun X' hX'_stat hX'_sol ↦ ?_⟩
  have hX'_cont : HasAEContinuousPaths X' P := (satisfiesLangevin_def Θ X' G P ▸ hX'_sol).1
  have hY' : IsImproperExpRSIntegral Θ G (lampertiTransform Θ X') P :=
    hX'_sol.lampertiTransform_isImproperExpRSIntegral hΘ hX'_stat
  have hindY : FieldsIndistinguishable (lampertiTransform Θ X') Y P :=
    hY'.indistinguishable_mThetaInv (hX'_cont.lampertiTransform Θ)
  rw [fieldsIndistinguishable_def] at hindY ⊢
  filter_upwards [hindY] with ω hω t
  have hX'_inv : X' t ω = lampertiInv Θ (lampertiTransform Θ X') t ω := by
    rw [lampertiInv_lampertiTransform]
  rw [hX'_inv, lampertiInv_apply, hω (expPos t), ← lampertiInv_apply]

/-- In dimension `N = 1`, `memGTheta_exists_unique_stationary_langevin` holds unconditionally for
every `G ∈ 𝓖_Θ`. -/
theorem memGTheta_exists_unique_stationary_langevin_dimOne [IsFiniteMeasure P]
    {Θ : Fin 1 → ℝ} (hΘ : IsPosParam Θ) {G : (Fin 1 → ℝ) → Ω → ℝ}
    (hG : MemGTheta Θ G P) :
    let X := lampertiInv Θ (mThetaInv Θ G P)
    IsStationaryField X P ∧ HasAEContinuousPaths X P ∧ SatisfiesLangevin Θ X G P ∧
      ∀ X' : (Fin 1 → ℝ) → Ω → ℝ,
        IsStationaryField X' P → SatisfiesLangevin Θ X' G P →
          FieldsIndistinguishable X' X P :=
  memGTheta_exists_unique_stationary_langevin hΘ hG hG.hasContImproperExpRSIntegral_dimOne

/-! ### Lemma 4.8 and Remark 4.9: General uniqueness up to `Θ`-equivalence and boundary cases -/

/-- Any two solutions `X` and `X'` of the multi-parameter Langevin equation
`SatisfiesLangevin Θ · G P` with the same driving field `G` are `Θ`-equivalent
(`ThetaEquivalent Θ X X' P`). -/
theorem langevin_unique_thetaEquivalent {Θ : Fin N → ℝ} {X X' G : (Fin N → ℝ) → Ω → ℝ}
    (hX : SatisfiesLangevin Θ X G P) (hX' : SatisfiesLangevin Θ X' G P) :
    ThetaEquivalent Θ X X' P := by
  have hX_cont : HasAEContinuousPaths X P := (satisfiesLangevin_def Θ X G P ▸ hX).1
  have hX'_cont : HasAEContinuousPaths X' P := (satisfiesLangevin_def Θ X' G P ▸ hX').1
  rw [thetaEquivalent_def]
  intro s t
  filter_upwards [hX_cont.ae_continuous, hX'_cont.ae_continuous,
    hX.ae_rsIntegral_eq, hX'.ae_rsIntegral_eq] with ω hXω hX'ω h1 h2
  let Z : (Fin N → ℝ) → ℝ := fun r ↦ X r ω - X' r ω
  have hZ_cont : Continuous Z := hXω.sub hX'ω
  let fPos : (Fin N → ℝ) → ℝ := fun r ↦ Real.exp (∑ i, Θ i * r i)
  have hfPos_smooth : HasContMixedPartialsOn Finset.univ fPos (hyperrect (s ⊓ t) (s ⊔ t)) :=
    hasContMixedPartialsOn_exp_linear Finset.univ Θ _
  have hg1 : HasContMixedPartialsOn Finset.univ (fun _ : Fin N → ℝ ↦ (1 : ℝ))
      (hyperrect (s ⊓ t) (s ⊔ t)) :=
    hasContMixedPartialsOn_const Finset.univ 1 _
  have hprod := (rsIntegral_mul_eq_sum_mixedRSIntegral hfPos_smooth hZ_cont.continuousOn hg1).2.2
  rw [← (hasOrientedRSIntegral_one (fun r ↦ fPos r * Z r) s t).rsIntegral_eq, hprod]
  have hdiff_sum : (∑ u : Finset (Fin N),
        mixedRSIntegral u (fun r ↦ 1 * mixedPartial u fPos r) Z s t) =
      (∑ u : Finset (Fin N), (∏ i ∈ u, Θ i) * mixedRSIntegral u fPos (fun r ↦ X r ω) s t) -
        ∑ u : Finset (Fin N), (∏ i ∈ u, Θ i) * mixedRSIntegral u fPos (fun r ↦ X' r ω) s t := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hfun_u : (fun r ↦ 1 * mixedPartial u fPos r) = fun r ↦ (∏ i ∈ u, Θ i) * fPos r := by
      ext r; simp [fPos, mixedPartial_exp_linear u Θ r]
    rw [hfun_u, mixedRSIntegral_def, mixedRSIntegral_def, mixedRSIntegral_def,
      orientedSubBoxIntegral_def, orientedSubBoxIntegral_def, orientedSubBoxIntegral_def,
      subBoxSetIntegral_def, subBoxSetIntegral_def, subBoxSetIntegral_def]
    have hin : ∀ p ∈ subBoxIcc u (s ⊓ t) (s ⊔ t),
        subRSIntegral uᶜ (fun r ↦ (∏ i ∈ u, Θ i) * fPos r) Z s t (subBoxSplice u t p) =
          (∏ i ∈ u, Θ i) * (subRSIntegral uᶜ fPos (fun r ↦ X r ω) s t (subBoxSplice u t p) -
            subRSIntegral uᶜ fPos (fun r ↦ X' r ω) s t (subBoxSplice u t p)) := by
      intro p hp
      have hz_mem : subBoxSplice u t p ∈ hyperrect (s ⊓ t) (s ⊔ t) :=
        subBoxSplice_mem_hyperrect (right_mem_hyperrect_inf_sup s t)
          (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) hp
      have hIX := hasOrientedSubRSIntegral_of_cont_smooth (u := uᶜ)
        hXω.continuousOn (hfPos_smooth.mono_finset (Finset.subset_univ _)) hz_mem
      have hIX' := hasOrientedSubRSIntegral_of_cont_smooth (u := uᶜ)
        hX'ω.continuousOn (hfPos_smooth.mono_finset (Finset.subset_univ _)) hz_mem
      have hIZ : HasOrientedSubRSIntegral uᶜ fPos Z s t (subBoxSplice u t p)
          ((∑ q ∈ uᶜ.powerset, (-1 : ℝ) ^ q.card *
              subRectIncrement (uᶜ \ q)
                (fun r ↦ orientedSubBoxIntegral q
                  (fun x ↦ X x ω * mixedPartial q fPos x) s t r) s t (subBoxSplice u t p)) +
            (-1 : ℝ) * (∑ q ∈ uᶜ.powerset, (-1 : ℝ) ^ q.card *
              subRectIncrement (uᶜ \ q)
                (fun r ↦ orientedSubBoxIntegral q
                  (fun x ↦ X' x ω * mixedPartial q fPos x) s t r) s t (subBoxSplice u t p))) := by
        have hsub : (fun r ↦ X r ω + (-1 : ℝ) * X' r ω) = Z := funext fun r ↦ by dsimp [Z]; ring
        rw [← hsub]
        exact hIX.add_right (hIX'.const_mul_right (-1))
      rw [(hIZ.const_mul_left (∏ i ∈ u, Θ i)).subRSIntegral_eq, hIX.subRSIntegral_eq,
        hIX'.subRSIntegral_eq]
      ring
    have hmeas : MeasurableSet (subBoxIcc u (s ⊓ t) (s ⊔ t)) := by
      rw [subBoxIcc_def]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
    have hintX : IntegrableOn
        (fun p : u → ℝ ↦ subRSIntegral uᶜ fPos (fun r ↦ X r ω) s t (subBoxSplice u t p))
        (subBoxIcc u (s ⊓ t) (s ⊔ t)) := by
      have hcont_z : ContinuousOn (fun z ↦ subRSIntegral uᶜ fPos (fun r ↦ X r ω) s t z)
          (hyperrect (s ⊓ t) (s ⊔ t)) := by
        have heq_on : Set.EqOn (fun z ↦ subRSIntegral uᶜ fPos (fun r ↦ X r ω) s t z)
            (fun z ↦ ∑ q ∈ uᶜ.powerset, (-1 : ℝ) ^ q.card *
              subRectIncrement (uᶜ \ q)
                (fun r ↦ orientedSubBoxIntegral q
                  (fun x ↦ X x ω * mixedPartial q fPos x) s t r) s t z)
            (hyperrect (s ⊓ t) (s ⊔ t)) := fun z hz ↦
          (hasOrientedSubRSIntegral_of_cont_smooth hXω.continuousOn
            (hfPos_smooth.mono_finset (Finset.subset_univ _)) hz).subRSIntegral_eq
        refine ContinuousOn.congr ?_ heq_on
        refine continuousOn_finset_sum_aux uᶜ.powerset fun q _ ↦ continuousOn_const.mul ?_
        refine continuousOn_subRectIncrement_sf ?_ (left_mem_hyperrect_inf_sup s t)
          (right_mem_hyperrect_inf_sup s t)
        have hcq : Continuous fun x ↦ X x ω * mixedPartial q fPos x := by
          have hm : mixedPartial q fPos = fun x ↦ (∏ i ∈ q, Θ i) * fPos x :=
            funext (mixedPartial_exp_linear q Θ)
          rw [hm]; exact hXω.mul (continuous_const.mul (by fun_prop))
        rw [show (fun r ↦ orientedSubBoxIntegral q
            (fun x ↦ X x ω * mixedPartial q fPos x) s t r) =
          fun r ↦ orientationSign q s t *
            ∫ p' in subBoxIcc q (s ⊓ t) (s ⊔ t),
              (X (subBoxSplice q r p') ω * mixedPartial q fPos (subBoxSplice q r p')) from
          funext fun r ↦ by rw [orientedSubBoxIntegral_def, subBoxSetIntegral_def]]
        refine continuousOn_const.mul ?_
        have hjoint : Continuous fun rp : (Fin N → ℝ) × (q → ℝ) ↦
            X (subBoxSplice q rp.1 rp.2) ω * mixedPartial q fPos (subBoxSplice q rp.1 rp.2) :=
          hcq.comp (continuous_pi fun j ↦ by
            by_cases hj : j ∈ q
            · simp only [subBoxSplice_def, hj, ↓reduceDIte]
              exact (continuous_apply (⟨j, hj⟩ : q)).comp continuous_snd
            · simp only [subBoxSplice_def, hj, ↓reduceDIte]
              exact (continuous_apply j).comp continuous_fst)
        exact (continuous_parametric_integral_of_continuous
          (f := fun r (p' : q → ℝ) ↦
            X (subBoxSplice q r p') ω * mixedPartial q fPos (subBoxSplice q r p'))
          hjoint (isCompact_subBoxIcc q (s ⊓ t) (s ⊔ t))).continuousOn
      have hsp_cont : Continuous fun p : u → ℝ ↦ subBoxSplice u t p :=
        continuous_pi fun j ↦ by
          by_cases hj : j ∈ u
          · simp only [subBoxSplice_def, hj, ↓reduceDIte]
            exact continuous_apply (⟨j, hj⟩ : ↥u)
          · simp only [subBoxSplice_def, hj, ↓reduceDIte]; exact continuous_const
      exact (hcont_z.comp hsp_cont.continuousOn fun p hp ↦
        subBoxSplice_mem_hyperrect (right_mem_hyperrect_inf_sup s t)
          (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) hp).integrableOn_compact
          (isCompact_subBoxIcc u (s ⊓ t) (s ⊔ t))
    have hintX' : IntegrableOn
        (fun p : u → ℝ ↦ subRSIntegral uᶜ fPos (fun r ↦ X' r ω) s t (subBoxSplice u t p))
        (subBoxIcc u (s ⊓ t) (s ⊔ t)) := by
      have hcont_z : ContinuousOn (fun z ↦ subRSIntegral uᶜ fPos (fun r ↦ X' r ω) s t z)
          (hyperrect (s ⊓ t) (s ⊔ t)) := by
        have heq_on : Set.EqOn (fun z ↦ subRSIntegral uᶜ fPos (fun r ↦ X' r ω) s t z)
            (fun z ↦ ∑ q ∈ uᶜ.powerset, (-1 : ℝ) ^ q.card *
              subRectIncrement (uᶜ \ q)
                (fun r ↦ orientedSubBoxIntegral q
                  (fun x ↦ X' x ω * mixedPartial q fPos x) s t r) s t z)
            (hyperrect (s ⊓ t) (s ⊔ t)) := fun z hz ↦
          (hasOrientedSubRSIntegral_of_cont_smooth hX'ω.continuousOn
            (hfPos_smooth.mono_finset (Finset.subset_univ _)) hz).subRSIntegral_eq
        refine ContinuousOn.congr ?_ heq_on
        refine continuousOn_finset_sum_aux uᶜ.powerset fun q _ ↦ continuousOn_const.mul ?_
        refine continuousOn_subRectIncrement_sf ?_ (left_mem_hyperrect_inf_sup s t)
          (right_mem_hyperrect_inf_sup s t)
        have hcq : Continuous fun x ↦ X' x ω * mixedPartial q fPos x := by
          have hm : mixedPartial q fPos = fun x ↦ (∏ i ∈ q, Θ i) * fPos x :=
            funext (mixedPartial_exp_linear q Θ)
          rw [hm]; exact hX'ω.mul (continuous_const.mul (by fun_prop))
        rw [show (fun r ↦ orientedSubBoxIntegral q
            (fun x ↦ X' x ω * mixedPartial q fPos x) s t r) =
          fun r ↦ orientationSign q s t *
            ∫ p' in subBoxIcc q (s ⊓ t) (s ⊔ t),
              (X' (subBoxSplice q r p') ω * mixedPartial q fPos (subBoxSplice q r p')) from
          funext fun r ↦ by rw [orientedSubBoxIntegral_def, subBoxSetIntegral_def]]
        refine continuousOn_const.mul ?_
        have hjoint : Continuous fun rp : (Fin N → ℝ) × (q → ℝ) ↦
            X' (subBoxSplice q rp.1 rp.2) ω * mixedPartial q fPos (subBoxSplice q rp.1 rp.2) :=
          hcq.comp (continuous_pi fun j ↦ by
            by_cases hj : j ∈ q
            · simp only [subBoxSplice_def, hj, ↓reduceDIte]
              exact (continuous_apply (⟨j, hj⟩ : q)).comp continuous_snd
            · simp only [subBoxSplice_def, hj, ↓reduceDIte]
              exact (continuous_apply j).comp continuous_fst)
        exact (continuous_parametric_integral_of_continuous
          (f := fun r (p' : q → ℝ) ↦
            X' (subBoxSplice q r p') ω * mixedPartial q fPos (subBoxSplice q r p'))
          hjoint (isCompact_subBoxIcc q (s ⊓ t) (s ⊔ t))).continuousOn
      have hsp_cont : Continuous fun p : u → ℝ ↦ subBoxSplice u t p :=
        continuous_pi fun j ↦ by
          by_cases hj : j ∈ u
          · simp only [subBoxSplice_def, hj, ↓reduceDIte]
            exact continuous_apply (⟨j, hj⟩ : ↥u)
          · simp only [subBoxSplice_def, hj, ↓reduceDIte]; exact continuous_const
      exact (hcont_z.comp hsp_cont.continuousOn fun p hp ↦
        subBoxSplice_mem_hyperrect (right_mem_hyperrect_inf_sup s t)
          (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) hp).integrableOn_compact
          (isCompact_subBoxIcc u (s ⊓ t) (s ⊔ t))
    rw [setIntegral_congr_fun hmeas hin, integral_const_mul, integral_sub hintX hintX']
    ring
  rw [hdiff_sum, h1 s t hfPos_smooth, h2 s t hfPos_smooth, sub_self]
  rfl

/-- Two-dimensional boundary reduction: if two `2`-parameter Langevin solutions `X` and `Y`
agree `P`-almost surely along the `t₁ = 0` axis (`X(0, t₂) =ᵐ Y(0, t₂)` for all `t₂`), then for
`P`-almost every `ω` there exists a single-variable function `H₁ : ℝ → ℝ` (absorbing `H₁(0)`) such
that `X(t₁, t₂) = Y(t₁, t₂) + exp(-Θ · t) * (H₁(t₁) - H₁(0))` for all `t : Fin 2 → ℝ`. -/
theorem langevin_unique_two_dim_boundary {Θ : Fin 2 → ℝ} {X Y G : (Fin 2 → ℝ) → Ω → ℝ}
    (hX : SatisfiesLangevin Θ X G P) (hY : SatisfiesLangevin Θ Y G P)
    (hbd : ∀ t₂ : ℝ, X ![0, t₂] =ᵐ[P] Y ![0, t₂]) :
    ∀ᵐ ω ∂P, ∃ H₁ : ℝ → ℝ, ∀ t : Fin 2 → ℝ,
      X t ω = Y t ω + Real.exp (-∑ i : Fin 2, Θ i * t i) * (H₁ (t 0) - H₁ 0) := by
  have hX_cont : HasAEContinuousPaths X P := (satisfiesLangevin_def Θ X G P ▸ hX).1
  have hY_cont : HasAEContinuousPaths Y P := (satisfiesLangevin_def Θ Y G P ▸ hY).1
  have hXY := langevin_unique_thetaEquivalent hX hY
  have hrat : ∀ q : ℚ, X ![0, (q : ℝ)] =ᵐ[P] Y ![0, (q : ℝ)] := fun q ↦ hbd (q : ℝ)
  filter_upwards [hX_cont.ae_continuous, hY_cont.ae_continuous,
    (thetaEquivalent_iff_ae_isProperCoordDecomp hX_cont hY_cont).mp hXY,
    MeasureTheory.ae_all_iff.mpr hrat] with ω hXω hYω hW hq
  have hbd_ω : ∀ t₂ : ℝ, X ![0, t₂] ω = Y ![0, t₂] ω := by
    have hcX : Continuous fun t₂ : ℝ ↦ X ![0, t₂] ω :=
      hXω.comp (continuous_pi fun i ↦ by
        fin_cases i <;> [exact continuous_const; exact continuous_id])
    have hcY : Continuous fun t₂ : ℝ ↦ Y ![0, t₂] ω :=
      hYω.comp (continuous_pi fun i ↦ by
        fin_cases i <;> [exact continuous_const; exact continuous_id])
    exact congrFun (Rat.denseRange_cast.equalizer hcX hcY (funext hq))
  let W : (Fin 2 → ℝ) → ℝ := fun t ↦ Real.exp (∑ i : Fin 2, Θ i * t i) * (X t ω - Y t ω)
  have hrect0 : ∀ t : Fin 2 → ℝ, rectIncrement W 0 t = 0 :=
    fun t ↦ rectIncrement_eq_zero_iff_isProperCoordDecomp.mpr hW 0 t
  refine ⟨fun t₁ ↦ W ![t₁, 0], fun t ↦ ?_⟩
  have hr := hrect0 t
  have huniv : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by decide
  rw [rectIncrement_def, huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton] at hr
  have hsp_empty : coordSplice (∅ : Finset (Fin 2)) 0 t = t := by simp
  have hsp_0 : coordSplice ({0} : Finset (Fin 2)) 0 t = ![0, t 1] := by
    ext i; fin_cases i <;> simp
  have hsp_1 : coordSplice ({1} : Finset (Fin 2)) 0 t = ![t 0, 0] := by
    ext i; fin_cases i <;> simp
  have hsp_01 : coordSplice ({0, 1} : Finset (Fin 2)) 0 t = ![0, 0] := by
    ext i; fin_cases i <;> simp
  rw [hsp_empty, hsp_0, hsp_1, hsp_01] at hr
  simp only [Finset.card_empty, pow_zero, one_mul, Finset.card_singleton, pow_one,
    Finset.card_pair (by decide : (0 : Fin 2) ≠ 1)] at hr
  have hW0_t2 : W ![0, t 1] = 0 := by dsimp [W]; simp [hbd_ω (t 1)]
  have hW0_0 : W ![0, 0] = 0 := by dsimp [W]; simp [hbd_ω 0]
  have hW_eq : W t = W ![t 0, 0] - W ![0, 0] := by linarith
  have hexp_inv : Real.exp (-∑ i : Fin 2, Θ i * t i) * Real.exp (∑ i : Fin 2, Θ i * t i) = 1 := by
    rw [← Real.exp_add]; simp
  have hmul := congrArg (Real.exp (-∑ i : Fin 2, Θ i * t i) * ·) hW_eq
  dsimp only [W] at hmul
  linarith [hmul, show Real.exp (-∑ i : Fin 2, Θ i * t i) *
      (Real.exp (∑ i : Fin 2, Θ i * t i) * (X t ω - Y t ω)) = X t ω - Y t ω by
    rw [← mul_assoc, hexp_inv, one_mul]]

/-- One-dimensional classical uniqueness: if two `1`-parameter Langevin solutions `X` and `Y`
satisfy `X 0 =ᵐ[P] Y 0`, then `X` and `Y` are `P`-indistinguishable. -/
theorem langevin_unique_one_dim {Θ : Fin 1 → ℝ} {X Y G : (Fin 1 → ℝ) → Ω → ℝ}
    (hX : SatisfiesLangevin Θ X G P) (hY : SatisfiesLangevin Θ Y G P)
    (h0 : X 0 =ᵐ[P] Y 0) :
    FieldsIndistinguishable X Y P :=
  fieldsIndistinguishable_of_thetaEquivalent_one
    (satisfiesLangevin_def Θ X G P ▸ hX).1
    (satisfiesLangevin_def Θ Y G P ▸ hY).1
    h0 (langevin_unique_thetaEquivalent hX hY)

/-! ### Theorem 4.10: Supreme characterization of continuous stationary fields -/

/-- Boundary-value Langevin solution predicate: `X` solves `SatisfiesLangevin Θ X G P`, satisfies
the coordinate-hyperplane boundary condition `X(t) =ᵐ (𝓛_Θ⁻¹ ∘ 𝓜_Θ⁻¹)(G)(t)` whenever
`∃ l, t l = 0`, and every field `X'` satisfying the same Langevin equation and boundary condition
is `P`-indistinguishable from `X`. -/
def IsUniqueLangevinBoundarySolution (Θ : Fin N → ℝ) (X G : (Fin N → ℝ) → Ω → ℝ)
    (P : Measure Ω) : Prop :=
  SatisfiesLangevin Θ X G P ∧
    (∀ t : Fin N → ℝ, (∃ l, t l = 0) →
      X t =ᵐ[P] lampertiInv Θ (mThetaInv Θ G P) t) ∧
    ∀ X' : (Fin N → ℝ) → Ω → ℝ,
      SatisfiesLangevin Θ X' G P →
      (∀ t : Fin N → ℝ, (∃ l, t l = 0) →
        X' t =ᵐ[P] lampertiInv Θ (mThetaInv Θ G P) t) →
      FieldsIndistinguishable X' X P

theorem isUniqueLangevinBoundarySolution_def (Θ : Fin N → ℝ) (X G : (Fin N → ℝ) → Ω → ℝ)
    (P : Measure Ω) :
    IsUniqueLangevinBoundarySolution Θ X G P =
      (SatisfiesLangevin Θ X G P ∧
        (∀ t : Fin N → ℝ, (∃ l, t l = 0) →
          X t =ᵐ[P] lampertiInv Θ (mThetaInv Θ G P) t) ∧
        ∀ X' : (Fin N → ℝ) → Ω → ℝ,
          SatisfiesLangevin Θ X' G P →
          (∀ t : Fin N → ℝ, (∃ l, t l = 0) →
            X' t =ᵐ[P] lampertiInv Θ (mThetaInv Θ G P) t) →
          FieldsIndistinguishable X' X P) := by rfl

private theorem rectIncrement_exp_mul_eq_sum_mixedRSIntegral (Θ : Fin N → ℝ)
    {f : (Fin N → ℝ) → ℝ} (hf : Continuous f) (s t : Fin N → ℝ) :
    rectIncrement (fun r ↦ Real.exp (∑ i, Θ i * r i) * f r) s t =
      ∑ u : Finset (Fin N),
        (∏ i ∈ u, Θ i) * mixedRSIntegral u (fun r ↦ Real.exp (∑ i, Θ i * r i)) f s t := by
  let fPos : (Fin N → ℝ) → ℝ := fun r ↦ Real.exp (∑ i, Θ i * r i)
  have hfPos_smooth : HasContMixedPartialsOn Finset.univ fPos (hyperrect (s ⊓ t) (s ⊔ t)) :=
    hasContMixedPartialsOn_exp_linear Finset.univ Θ _
  have hg1 : HasContMixedPartialsOn Finset.univ (fun _ : Fin N → ℝ ↦ (1 : ℝ))
      (hyperrect (s ⊓ t) (s ⊔ t)) :=
    hasContMixedPartialsOn_const Finset.univ 1 _
  have hprod := (rsIntegral_mul_eq_sum_mixedRSIntegral hfPos_smooth hf.continuousOn hg1).2.2
  rw [← (hasOrientedRSIntegral_one (fun r ↦ fPos r * f r) s t).rsIntegral_eq, hprod]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hfun_u : (fun r ↦ 1 * mixedPartial u fPos r) = fun r ↦ (∏ i ∈ u, Θ i) * fPos r := by
    ext r; simp [fPos, mixedPartial_exp_linear u Θ r]
  rw [hfun_u, mixedRSIntegral_def, mixedRSIntegral_def, orientedSubBoxIntegral_def,
    orientedSubBoxIntegral_def, subBoxSetIntegral_def, subBoxSetIntegral_def]
  have hin : ∀ p ∈ subBoxIcc u (s ⊓ t) (s ⊔ t),
      subRSIntegral uᶜ (fun r ↦ (∏ i ∈ u, Θ i) * fPos r) f s t (subBoxSplice u t p) =
        (∏ i ∈ u, Θ i) * subRSIntegral uᶜ fPos f s t (subBoxSplice u t p) := fun p hp ↦ by
    have hz_mem : subBoxSplice u t p ∈ hyperrect (s ⊓ t) (s ⊔ t) :=
      subBoxSplice_mem_hyperrect (right_mem_hyperrect_inf_sup s t)
        (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) hp
    have hI := hasOrientedSubRSIntegral_of_cont_smooth (u := uᶜ)
      hf.continuousOn (hfPos_smooth.mono_finset (Finset.subset_univ _)) hz_mem
    rw [(hI.const_mul_left (∏ i ∈ u, Θ i)).subRSIntegral_eq, hI.subRSIntegral_eq]
  have hmeas : MeasurableSet (subBoxIcc u (s ⊓ t) (s ⊔ t)) := by
    rw [subBoxIcc_def]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  rw [setIntegral_congr_fun hmeas hin, integral_const_mul]; ring

/-- Uniqueness of the driving noise `G ∈ 𝓖_{Θ,0}`: if an a.e. continuous stationary field `X`
satisfies the Langevin equation for both `G₁ ∈ 𝓖_{Θ,0}` and `G₂ ∈ 𝓖_{Θ,0}`, then
`GThetaZeroEquiv G₁ G₂ P` and both are equivalent to `mTheta Θ (lampertiTransform Θ X)`. -/
theorem langevin_driving_gThetaZero_unique [NeZero N] [IsFiniteMeasure P]
    {Θ : Fin N → ℝ} (hΘ : IsPosParam Θ) {X G₁ G₂ : (Fin N → ℝ) → Ω → ℝ}
    (hX : IsStationaryField X P)
    (hG₁ : MemGThetaZero Θ G₁ P) (hL₁ : SatisfiesLangevin Θ X G₁ P)
    (hG₂ : MemGThetaZero Θ G₂ P) (hL₂ : SatisfiesLangevin Θ X G₂ P) :
    GThetaZeroEquiv G₁ (mTheta Θ (lampertiTransform Θ X)) P ∧
      GThetaZeroEquiv G₁ G₂ P := by
  have hY_cont : HasAEContinuousPosPaths (lampertiTransform Θ X) P :=
    (satisfiesLangevin_def Θ X G₁ P ▸ hL₁).1.lampertiTransform Θ
  have h1 : GThetaZeroEquiv G₁ (mTheta Θ (lampertiTransform Θ X)) P := by
    have hI₁ := hL₁.lampertiTransform_isImproperExpRSIntegral hΘ hX
    have hGc₁ : HasContImproperExpRSIntegral Θ G₁ P :=
      hI₁.hasContImproperExpRSIntegral hY_cont
    have hindY₁ := hI₁.indistinguishable_mThetaInv hY_cont
    exact (mTheta_mThetaInv_equiv hΘ hG₁ hGc₁).trans
      (mTheta_indist_of_indist hindY₁.symm).gThetaZeroEquiv
  have h2 : GThetaZeroEquiv G₂ (mTheta Θ (lampertiTransform Θ X)) P := by
    have hI₂ := hL₂.lampertiTransform_isImproperExpRSIntegral hΘ hX
    have hGc₂ : HasContImproperExpRSIntegral Θ G₂ P :=
      hI₂.hasContImproperExpRSIntegral hY_cont
    have hindY₂ := hI₂.indistinguishable_mThetaInv hY_cont
    exact (mTheta_mThetaInv_equiv hΘ hG₂ hGc₂).trans
      (mTheta_indist_of_indist hindY₂.symm).gThetaZeroEquiv
  exact ⟨h1, h1.trans h2.symm⟩

/-- Characterization of continuous stationary fields: for `[NeZero N]`, `[IsFiniteMeasure P]`, and
`Θ ∈ (0, ∞)^N`, a random field `X` is a.e. path-continuous and stationary if and only if there
exists `G ∈ 𝓖_{Θ,0}` for which `X` is the unique boundary-value solution to the multi-parameter
Langevin equation (`IsUniqueLangevinBoundarySolution Θ X G P`); moreover, every such `X` satisfies
`FieldsIndistinguishable X (lampertiInv Θ (mThetaInv Θ G P)) P`, and `G` is unique up to
`GThetaZeroEquiv` with `GThetaZeroEquiv G (mTheta Θ (lampertiTransform Θ X)) P`. -/
theorem characterization_stationary_langevin [NeZero N] [IsFiniteMeasure P]
    {Θ : Fin N → ℝ} (hΘ : IsPosParam Θ) (X : (Fin N → ℝ) → Ω → ℝ) :
    ((IsStationaryField X P ∧ HasAEContinuousPaths X P) ↔
      ∃ G : (Fin N → ℝ) → Ω → ℝ,
        MemGThetaZero Θ G P ∧ IsUniqueLangevinBoundarySolution Θ X G P) ∧
    ∀ G : (Fin N → ℝ) → Ω → ℝ,
      MemGThetaZero Θ G P → IsUniqueLangevinBoundarySolution Θ X G P →
        FieldsIndistinguishable X (lampertiInv Θ (mThetaInv Θ G P)) P ∧
          GThetaZeroEquiv G (mTheta Θ (lampertiTransform Θ X)) P := by
  have hrep : ∀ G : (Fin N → ℝ) → Ω → ℝ,
      MemGThetaZero Θ G P → IsUniqueLangevinBoundarySolution Θ X G P →
        IsStationaryField X P ∧ HasAEContinuousPaths X P ∧
          FieldsIndistinguishable X (lampertiInv Θ (mThetaInv Θ G P)) P ∧
          GThetaZeroEquiv G (mTheta Θ (lampertiTransform Θ X)) P := by
    intro G hG hU
    rw [isUniqueLangevinBoundarySolution_def] at hU
    obtain ⟨hL_X, hbd_X, _⟩ := hU
    have hX_cont : HasAEContinuousPaths X P := (satisfiesLangevin_def Θ X G P ▸ hL_X).1
    let Y := lampertiTransform Θ X
    have hY_cont : HasAEContinuousPosPaths Y P := hX_cont.lampertiTransform Θ
    let Y₀ := mThetaInv Θ G P
    have hY₀ : IsImproperExpRSIntegral Θ G Y₀ P :=
      mThetaInv_isImproperExpRSIntegral hG.memGTheta
    have hY_ae_eq : ∀ t : Fin N → ℝ, Y (expPos t) =ᵐ[P] Y₀ (expPos t) := fun t ↦ by
      have hinc_Y : (fun ω ↦ rectIncrement (fun r ↦ Y (expPos r) ω) 0 t) =ᵐ[P]
          fun ω ↦ rsIntegral (fun r ↦ Real.exp (∑ i, Θ i * r i)) (fun r ↦ G r ω) 0 t := by
        filter_upwards [hX_cont.ae_continuous, hL_X.ae_rsIntegral_eq] with ω hXω hLω
        have hgExp := hasContMixedPartialsOn_exp_linear Finset.univ Θ
          (hyperrect ((0 : Fin N → ℝ) ⊓ t) ((0 : Fin N → ℝ) ⊔ t))
        have hYfn : (fun r ↦ Y (expPos r) ω) =
            fun r ↦ Real.exp (∑ i, Θ i * r i) * X r ω := by
          ext r; exact lampertiTransform_expPos Θ X r ω
        rw [hYfn, rectIncrement_exp_mul_eq_sum_mixedRSIntegral Θ hXω 0 t]
        exact hLω 0 t hgExp
      have hinc_Y₀ : (fun ω ↦ rectIncrement (fun r ↦ Y₀ (expPos r) ω) 0 t) =ᵐ[P]
          fun ω ↦ rsIntegral (fun r ↦ Real.exp (∑ i, Θ i * r i)) (fun r ↦ G r ω) 0 t :=
        hY₀.ae_rectIncrement_eq_rsIntegral_any hG.memGTheta.hasAEContinuousPaths 0 t
      have hbd_v :
          ∀ v : {v : Finset (Fin N) // v ∈ (Finset.univ : Finset (Finset (Fin N))).erase ∅},
          (fun ω ↦ Y (expPos (coordSplice v.1 0 t)) ω) =ᵐ[P]
            fun ω ↦ Y₀ (expPos (coordSplice v.1 0 t)) ω := fun ⟨v, hv⟩ ↦ by
        obtain ⟨l, hlv⟩ := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hv).1
        have h0l : coordSplice v 0 t l = 0 := by simp [hlv]
        filter_upwards [hbd_X (coordSplice v 0 t) ⟨l, h0l⟩] with ω hω
        have h1 : X (coordSplice v 0 t) ω =
            Real.exp (-∑ i, Θ i * coordSplice v 0 t i) *
              Y₀ (expPos (coordSplice v 0 t)) ω := by
          simpa [Y₀, lampertiInv_apply] using hω
        rw [show Y (expPos (coordSplice v 0 t)) ω =
            Real.exp (∑ i, Θ i * coordSplice v 0 t i) * X (coordSplice v 0 t) ω from
          lampertiTransform_expPos Θ X _ ω, h1, ← mul_assoc, ← Real.exp_add, add_neg_cancel,
          Real.exp_zero, one_mul]
      filter_upwards [hinc_Y, hinc_Y₀, MeasureTheory.ae_all_iff.mpr hbd_v] with ω h1 h2 h3
      have hrect_eq : rectIncrement (fun r ↦ Y (expPos r) ω) 0 t =
          rectIncrement (fun r ↦ Y₀ (expPos r) ω) 0 t := h1.trans h2.symm
      rw [rectIncrement_def, ← Finset.add_sum_erase Finset.univ _
          (Finset.mem_univ (∅ : Finset (Fin N))),
        rectIncrement_def, ← Finset.add_sum_erase Finset.univ _
          (Finset.mem_univ (∅ : Finset (Fin N)))] at hrect_eq
      simp only [Finset.card_empty, pow_zero, one_mul, coordSplice_empty] at hrect_eq
      have hsum_eq :
          ∑ v ∈ (Finset.univ : Finset (Finset (Fin N))).erase ∅,
              (-1 : ℝ) ^ v.card * Y (expPos (coordSplice v 0 t)) ω =
            ∑ v ∈ (Finset.univ : Finset (Finset (Fin N))).erase ∅,
              (-1 : ℝ) ^ v.card * Y₀ (expPos (coordSplice v 0 t)) ω :=
        Finset.sum_congr rfl fun v hv ↦ by rw [h3 ⟨v, hv⟩]
      linarith
    have hIY : IsImproperExpRSIntegral Θ G Y P := by
      rw [isImproperExpRSIntegral_def]
      refine ⟨(hasAEContinuousPosPaths_def Y P ▸ hY_cont).1, fun t ↦ ?_⟩
      have hbase := hY₀.tendstoInMeasure t
      rw [tendstoInMeasure_iff_norm] at hbase ⊢
      intro ε hε
      refine (hbase ε hε).congr fun s ↦ measure_congr ?_
      filter_upwards [hY_ae_eq t] with ω hω
      simp [hω]
    have hGc : HasContImproperExpRSIntegral Θ G P :=
      hIY.hasContImproperExpRSIntegral hY_cont
    obtain ⟨hS_stat, hS_cont, hS_sol, _⟩ :=
      memGTheta_exists_unique_stationary_langevin hΘ hG.memGTheta hGc
    let X₀ := lampertiInv Θ (mThetaInv Θ G P)
    have hind : FieldsIndistinguishable X X₀ P :=
      fieldsIndistinguishable_of_thetaEquivalent_of_boundary_ae_eq hX_cont hS_cont
        (langevin_unique_thetaEquivalent hL_X hS_sol) hbd_X
    have hX_stat : IsStationaryField X P := hS_stat.of_indistinguishable hind.symm
    have hG_eq := (langevin_driving_gThetaZero_unique hΘ hX_stat hG hL_X hG hL_X).1
    exact ⟨hX_stat, hX_cont, hind, hG_eq⟩
  refine ⟨⟨?_, fun ⟨G, hG, hU⟩ ↦ ⟨(hrep G hG hU).1, (hrep G hG hU).2.1⟩⟩,
    fun G hG hU ↦ (hrep G hG hU).2.2⟩
  rintro ⟨hX_stat, hX_cont⟩
  let G := mTheta Θ (lampertiTransform Θ X)
  obtain ⟨hG_mem, hX_sol⟩ := isStationaryField_satisfiesLangevin_mTheta hΘ hX_stat hX_cont
  refine ⟨G, hG_mem, ?_⟩
  rw [isUniqueLangevinBoundarySolution_def]
  have hind_Y : FieldsIndistinguishable (mThetaInv Θ G P) (lampertiTransform Θ X) P :=
    mThetaInv_mTheta_indist hΘ (hX_stat.lampertiTransform Θ) (hX_cont.lampertiTransform Θ)
  have hind_X : FieldsIndistinguishable X (lampertiInv Θ (mThetaInv Θ G P)) P := by
    rw [fieldsIndistinguishable_def] at hind_Y ⊢
    filter_upwards [hind_Y] with ω hω t
    have h1 : X t ω = lampertiInv Θ (lampertiTransform Θ X) t ω := by
      rw [lampertiInv_lampertiTransform]
    rw [h1, lampertiInv_apply, ← hω (expPos t), ← lampertiInv_apply]
  refine ⟨hX_sol, fun t _ ↦ hind_X.ae_eq t, fun X' hL_X' hbd_X' ↦ ?_⟩
  have hX'_cont : HasAEContinuousPaths X' P := (satisfiesLangevin_def Θ X' G P ▸ hL_X').1
  have hbd_pair : ∀ t : Fin N → ℝ, (∃ l, t l = 0) → X' t =ᵐ[P] X t :=
    fun t ht ↦ (hbd_X' t ht).trans (hind_X.ae_eq t).symm
  exact fieldsIndistinguishable_of_thetaEquivalent_of_boundary_ae_eq hX'_cont hX_cont
    (langevin_unique_thetaEquivalent hL_X' hX_sol) hbd_pair

private theorem cos_add_nat_mul_pi_sf (φ : ℝ) :
    ∀ k : ℕ, Real.cos (φ + (k : ℝ) * Real.pi) = (-1 : ℝ) ^ k * Real.cos φ
  | 0 => by simp
  | k + 1 => by
      have hsplit : φ + ((k + 1 : ℕ) : ℝ) * Real.pi = φ + (k : ℝ) * Real.pi + Real.pi := by
        push_cast; ring
      rw [hsplit, Real.cos_add_pi, cos_add_nat_mul_pi_sf φ k, pow_succ]; ring

private theorem continuous_mixedRSIntegral_harmonic (N : ℕ) (u : Finset (Fin N)) :
    Continuous fun ω : AddCircle (2 * Real.pi) ↦
      mixedRSIntegral u (fun _ ↦ 1) (fun r ↦ harmonicStationaryField N r ω) 0
        (fun _ ↦ Real.pi) := by
  let tPi : Fin N → ℝ := fun _ ↦ Real.pi
  have h0pi : ∀ i : Fin N, (0 : Fin N → ℝ) i ≤ tPi i := fun _ ↦ Real.pi_nonneg
  have hrew : (fun ω : AddCircle (2 * Real.pi) ↦
        mixedRSIntegral u (fun _ ↦ 1) (fun r ↦ harmonicStationaryField N r ω) 0 tPi) =
      fun ω ↦ ∫ p in subBoxIcc u 0 tPi,
        ∑ w ∈ uᶜ.powerset, (-1 : ℝ) ^ w.card *
          harmonicStationaryField N (coordSplice (uᶜ ∩ w) 0 (subBoxSplice u tPi p)) ω := by
    ext ω
    rw [mixedRSIntegral_of_le u _ _ h0pi, subBoxSetIntegral_def]
    refine setIntegral_congr_fun
      (by rw [subBoxIcc_def]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)
      fun p _ ↦ ?_
    rw [(hasOrientedSubRSIntegral_one uᶜ (fun r ↦ harmonicStationaryField N r ω) 0 tPi
      (subBoxSplice u tPi p)).subRSIntegral_eq, subRectIncrement_def]
    refine Finset.sum_congr rfl fun w _ ↦
      congrArg ((-1 : ℝ) ^ w.card * harmonicStationaryField N · ω) ?_
    ext i
    by_cases hiu : i ∈ u
    · have hiuc : i ∉ uᶜ := Finset.notMem_compl.mpr hiu
      have hi_inter : i ∉ uᶜ ∩ w := fun h ↦ hiuc (Finset.mem_inter.mp h).1
      rw [coordSplice_of_notMem _ _ hiuc, coordSplice_of_notMem _ _ hi_inter]
    · have hiuc : i ∈ uᶜ := Finset.mem_compl.mpr hiu
      rw [coordSplice_of_mem _ _ hiuc]
      by_cases hiw : i ∈ w
      · have hi_inter : i ∈ uᶜ ∩ w := Finset.mem_inter.mpr ⟨hiuc, hiw⟩
        simp [hiw, hi_inter]
      · have hi_inter : i ∉ uᶜ ∩ w := fun h ↦ hiw (Finset.mem_inter.mp h).2
        rw [coordSplice_of_notMem _ _ hiw, coordSplice_of_notMem _ _ hi_inter, subBoxSplice_def]
        simp [hiu]
  rw [hrew]
  refine continuous_parametric_integral_of_continuous ?_ (isCompact_subBoxIcc u 0 tPi)
  refine continuous_finset_sum_aux uᶜ.powerset fun w _ ↦ continuous_const.mul ?_
  have hsp : Continuous fun p : u → ℝ ↦ coordSplice (uᶜ ∩ w) 0 (subBoxSplice u tPi p) :=
    continuous_coordSplice _ continuous_const (continuous_subBoxSplice u tPi)
  exact (continuous_harmonicStationaryField N).comp
    ((hsp.comp continuous_snd).prodMk continuous_fst)

private theorem subBoxSetIntegral_insert_zero_pi {j : Fin N} {w : Finset (Fin N)} (hj : j ∉ w)
    {g : (Fin N → ℝ) → ℝ} (hg : Continuous g) (z : Fin N → ℝ) :
    subBoxSetIntegral (insert j w) g 0 (fun _ ↦ Real.pi) z =
      ∫ x in Set.Icc (0 : ℝ) Real.pi,
        subBoxSetIntegral w g 0 (fun _ ↦ Real.pi) (Function.update z j x) := by
  let tPi : Fin N → ℝ := fun _ ↦ Real.pi
  let _ : Unique {m : ↥(insert j w) // m.1 = j} :=
    { default := ⟨⟨j, Finset.mem_insert_self j w⟩, rfl⟩
      uniq := fun ⟨⟨_, _⟩, hk⟩ ↦ Subtype.ext (Subtype.ext hk) }
  let eW : {m : ↥(insert j w) // ¬ m.1 = j} ≃ w :=
    { toFun := fun q ↦ ⟨q.1.1, (Finset.mem_insert.mp q.1.2).resolve_left q.2⟩
      invFun := fun m ↦ ⟨⟨m.1, Finset.mem_insert_of_mem m.2⟩, fun h ↦ hj (h ▸ m.2)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let e1 : ℝ ≃ᵐ ({m : ↥(insert j w) // m.1 = j} → ℝ) :=
    (MeasurableEquiv.funUnique {m : ↥(insert j w) // m.1 = j} ℝ).symm
  let e2 : (w → ℝ) ≃ᵐ ({m : ↥(insert j w) // ¬ m.1 = j} → ℝ) :=
    (MeasurableEquiv.piCongrLeft (fun _ : w ↦ ℝ) eW).symm
  let eSplit : (({m : ↥(insert j w) // m.1 = j} → ℝ) ×
      ({m : ↥(insert j w) // ¬ m.1 = j} → ℝ)) ≃ᵐ (↥(insert j w) → ℝ) :=
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ↥(insert j w) ↦ ℝ) (fun m ↦ m.1 = j)).symm
  let e : (ℝ × (w → ℝ)) ≃ᵐ (↥(insert j w) → ℝ) := (e1.prodCongr e2).trans eSplit
  have hmp12 : MeasurePreserving (e1.prodCongr e2) volume volume := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    convert (((volume_preserving_funUnique {m : ↥(insert j w) // m.1 = j} ℝ).symm).prod
      ((volume_measurePreserving_piCongrLeft (fun _ : w ↦ ℝ) eW).symm))
    rfl
  have hmp : MeasurePreserving e volume volume :=
    hmp12.trans ((volume_preserving_piEquivPiSubtypeProd (fun _ : ↥(insert j w) ↦ ℝ)
      (fun m ↦ m.1 = j)).symm)
  have he_eval : ∀ (x : ℝ) (u : w → ℝ) (m : ↥(insert j w)),
      e (x, u) m = if hm : m.1 = j then x
        else u ⟨m.1, (Finset.mem_insert.mp m.2).resolve_left hm⟩ := fun _ _ _ ↦ rfl
  have hpre : e ⁻¹' subBoxIcc (insert j w) 0 tPi =
      Set.Icc (0 : ℝ) Real.pi ×ˢ subBoxIcc w 0 tPi := by
    ext ⟨x, u⟩
    simp only [Set.mem_preimage, subBoxIcc_def, Set.mem_pi, Set.mem_univ, forall_true_left,
      Set.mem_prod, he_eval, Pi.zero_apply]
    constructor
    · intro h
      refine ⟨by simpa using h ⟨j, Finset.mem_insert_self j w⟩, fun m ↦ ?_⟩
      have hmj : m.1 ≠ j := fun hEq ↦ hj (hEq ▸ m.2)
      simpa [hmj] using h ⟨m.1, Finset.mem_insert_of_mem m.2⟩
    · rintro ⟨hx, hu⟩ ⟨i, hi⟩
      by_cases hij : i = j
      · subst hij; simpa using hx
      · simp only [hij, ↓reduceDIte]
        exact hu ⟨i, (Finset.mem_insert.mp hi).resolve_left hij⟩
  have hsp : ∀ (x : ℝ) (u : w → ℝ),
      subBoxSplice (insert j w) z (e (x, u)) = subBoxSplice w (Function.update z j x) u := by
    intro x u; ext i; rw [subBoxSplice_def, subBoxSplice_def]
    by_cases hij : i = j
    · subst hij; simp [he_eval, hj]
    · by_cases hiw : i ∈ w
      · have hins : i ∈ insert j w := Finset.mem_insert_of_mem hiw
        simp [hins, hiw, he_eval, hij]
      · have hnins : i ∉ insert j w := by simp [hij, hiw]
        simp [hnins, hiw, Function.update, hij]
  have hcont_sp : Continuous fun p : ℝ × (w → ℝ) ↦
      subBoxSplice w (Function.update z j p.1) p.2 :=
    continuous_pi fun i ↦ by
      simp_rw [subBoxSplice_def]; split_ifs with hiw
      · exact (continuous_apply (⟨i, hiw⟩ : w)).comp continuous_snd
      · by_cases hij : i = j
        · subst hij; simpa using continuous_fst
        · simpa [Function.update, hij] using continuous_const
  have hint : IntegrableOn (fun p : ℝ × (w → ℝ) ↦ g (subBoxSplice w (Function.update z j p.1) p.2))
      (Set.Icc (0 : ℝ) Real.pi ×ˢ subBoxIcc w 0 tPi) :=
    (hg.comp hcont_sp).continuousOn.integrableOn_compact
      (isCompact_Icc.prod (isCompact_subBoxIcc w 0 tPi))
  rw [subBoxSetIntegral_def, ← hmp.setIntegral_preimage_emb e.measurableEmbedding, hpre]
  have hfun : (fun p : ℝ × (w → ℝ) ↦ g (subBoxSplice (insert j w) z (e p))) =
      fun p ↦ g (subBoxSplice w (Function.update z j p.1) p.2) :=
    funext fun ⟨x, u⟩ ↦ congrArg g (hsp x u)
  rw [hfun, Measure.volume_eq_prod]
  rw [Measure.volume_eq_prod] at hint
  simp_rw [subBoxSetIntegral_def]
  exact MeasureTheory.setIntegral_prod _ hint

private theorem subBoxSetIntegral_cos_sin_zero_pi (w : Finset (Fin N)) (α : ℝ) :
    subBoxSetIntegral w (fun r ↦ Real.cos (α + ∑ i ∈ w, r i)) 0 (fun _ ↦ Real.pi) 0 =
        (Complex.exp (Complex.I * α) * (2 * Complex.I) ^ w.card).re ∧
      subBoxSetIntegral w (fun r ↦ Real.sin (α + ∑ i ∈ w, r i)) 0 (fun _ ↦ Real.pi) 0 =
        (Complex.exp (Complex.I * α) * (2 * Complex.I) ^ w.card).im := by
  induction w using Finset.induction_on generalizing α with
  | empty =>
      simp only [Finset.sum_empty, add_zero, subBoxSetIntegral_empty, Finset.card_empty, pow_zero,
        mul_one]
      have hexp : Complex.exp (Complex.I * (α : ℂ)) = Real.cos α + Real.sin α * Complex.I := by
        rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      rw [hexp]
      simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  | @insert j w hj ih =>
      have hcont_cos : Continuous fun r : Fin N → ℝ ↦ Real.cos (α + ∑ i ∈ insert j w, r i) :=
        Real.continuous_cos.comp
          (continuous_const.add (continuous_finset_sum_aux _ fun i _ ↦ continuous_apply i))
      have hcont_sin : Continuous fun r : Fin N → ℝ ↦ Real.sin (α + ∑ i ∈ insert j w, r i) :=
        Real.continuous_sin.comp
          (continuous_const.add (continuous_finset_sum_aux _ fun i _ ↦ continuous_apply i))
      have hmeas_w : MeasurableSet (subBoxIcc w (0 : Fin N → ℝ) (fun _ ↦ Real.pi)) := by
        rw [subBoxIcc_def]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
      have hsub_cos : ∀ x : ℝ,
          subBoxSetIntegral w (fun r ↦ Real.cos (α + ∑ i ∈ insert j w, r i)) 0
              (fun _ ↦ Real.pi) (Function.update 0 j x) =
            subBoxSetIntegral w (fun r ↦ Real.cos ((α + x) + ∑ i ∈ w, r i)) 0
              (fun _ ↦ Real.pi) 0 :=
        fun x ↦ by
          rw [subBoxSetIntegral_def, subBoxSetIntegral_def]
          refine setIntegral_congr_fun hmeas_w fun u _ ↦ ?_
          have hrj : subBoxSplice w (Function.update 0 j x) u j = x := by
            rw [subBoxSplice_def]; simp [hj]
          have hsum : (∑ i ∈ insert j w, subBoxSplice w (Function.update 0 j x) u i) =
              x + ∑ i ∈ w, subBoxSplice w 0 u i := by
            rw [Finset.sum_insert hj, hrj]
            congr 1
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            rw [subBoxSplice_def, subBoxSplice_def]; simp [hi]
          rw [hsum, add_assoc]
      have hsub_sin : ∀ x : ℝ,
          subBoxSetIntegral w (fun r ↦ Real.sin (α + ∑ i ∈ insert j w, r i)) 0
              (fun _ ↦ Real.pi) (Function.update 0 j x) =
            subBoxSetIntegral w (fun r ↦ Real.sin ((α + x) + ∑ i ∈ w, r i)) 0
              (fun _ ↦ Real.pi) 0 :=
        fun x ↦ by
          rw [subBoxSetIntegral_def, subBoxSetIntegral_def]
          refine setIntegral_congr_fun hmeas_w fun u _ ↦ ?_
          have hrj : subBoxSplice w (Function.update 0 j x) u j = x := by
            rw [subBoxSplice_def]; simp [hj]
          have hsum : (∑ i ∈ insert j w, subBoxSplice w (Function.update 0 j x) u i) =
              x + ∑ i ∈ w, subBoxSplice w 0 u i := by
            rw [Finset.sum_insert hj, hrj]
            congr 1
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            rw [subBoxSplice_def, subBoxSplice_def]; simp [hi]
          rw [hsum, add_assoc]
      let Z : ℂ := Complex.exp (Complex.I * α) * (2 * Complex.I) ^ w.card
      have hmul_I : ∀ x : ℝ,
          Complex.exp (Complex.I * ((α + x : ℝ) : ℂ)) * (2 * Complex.I) ^ w.card =
            Z * (Real.cos x + Real.sin x * Complex.I) := fun x ↦ by
        have hadd : Complex.I * ((α + x : ℝ) : ℂ) =
            Complex.I * (α : ℂ) + (x : ℂ) * Complex.I := by push_cast; ring
        have hexp_x : Complex.exp ((x : ℂ) * Complex.I) = Real.cos x + Real.sin x * Complex.I := by
          rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        rw [hadd, Complex.exp_add, hexp_x]
        dsimp only [Z]
        ring
      have hcos_int : ∫ x in (0 : ℝ)..Real.pi, Real.cos x = 0 := by
        simpa [Real.sin_pi, Real.sin_zero] using
          intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ Real.hasDerivAt_sin x)
            (Real.continuous_cos.intervalIntegrable 0 Real.pi)
      have hsin_int : ∫ x in (0 : ℝ)..Real.pi, Real.sin x = 2 := by
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun x _ ↦ (Real.hasDerivAt_cos x).neg.congr_deriv (neg_neg (Real.sin x)))
          (Real.continuous_sin.intervalIntegrable 0 Real.pi)
        simp only [Pi.neg_apply, Real.cos_pi, Real.cos_zero] at h; linarith
      have hZ_pow : Complex.exp (Complex.I * α) * (2 * Complex.I) ^ (insert j w).card =
          Z * (2 * Complex.I) := by
        rw [Finset.card_insert_of_notMem hj, pow_succ]
        dsimp only [Z]
        ring
      have hmeas_Icc : MeasurableSet (Set.Icc (0 : ℝ) Real.pi) := measurableSet_Icc
      constructor
      · rw [subBoxSetIntegral_insert_zero_pi hj hcont_cos 0]
        have hcongr_c : ∫ x in Set.Icc (0 : ℝ) Real.pi,
              subBoxSetIntegral w (fun r ↦ Real.cos (α + ∑ i ∈ insert j w, r i)) 0
                (fun _ ↦ Real.pi) (Function.update 0 j x) =
            ∫ x in Set.Icc (0 : ℝ) Real.pi, (Z.re * Real.cos x - Z.im * Real.sin x) := by
          refine setIntegral_congr_fun hmeas_Icc fun x _ ↦ ?_
          rw [hsub_cos x, (ih (α + x)).1, hmul_I x]
          simp [Complex.mul_re, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
        rw [hcongr_c, integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le Real.pi_nonneg,
          intervalIntegral.integral_sub
            ((Real.continuous_cos.intervalIntegrable 0 Real.pi).const_mul Z.re)
            ((Real.continuous_sin.intervalIntegrable 0 Real.pi).const_mul Z.im),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          hcos_int, hsin_int, hZ_pow]
        simp [Complex.mul_re]
      · rw [subBoxSetIntegral_insert_zero_pi hj hcont_sin 0]
        have hcongr_s : ∫ x in Set.Icc (0 : ℝ) Real.pi,
              subBoxSetIntegral w (fun r ↦ Real.sin (α + ∑ i ∈ insert j w, r i)) 0
                (fun _ ↦ Real.pi) (Function.update 0 j x) =
            ∫ x in Set.Icc (0 : ℝ) Real.pi, (Z.im * Real.cos x + Z.re * Real.sin x) := by
          refine setIntegral_congr_fun hmeas_Icc fun x _ ↦ ?_
          rw [hsub_sin x, (ih (α + x)).2, hmul_I x]
          simp [Complex.mul_im, Complex.cos_ofReal_re, Complex.sin_ofReal_re, add_comm]
        rw [hcongr_s, integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le Real.pi_nonneg,
          intervalIntegral.integral_add
            ((Real.continuous_cos.intervalIntegrable 0 Real.pi).const_mul Z.im)
            ((Real.continuous_sin.intervalIntegrable 0 Real.pi).const_mul Z.re),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          hcos_int, hsin_int, hZ_pow]
        simp [Complex.mul_im]

private theorem mixedRSIntegral_harmonic_zero_pi (u : Finset (Fin N)) (φ : ℝ) :
    mixedRSIntegral u (fun _ ↦ 1)
        (fun r ↦ harmonicStationaryField N r (φ : AddCircle (2 * Real.pi))) 0 (fun _ ↦ Real.pi) =
      (Complex.exp (Complex.I * φ) * (-2 : ℂ) ^ uᶜ.card * (2 * Complex.I) ^ u.card).re := by
  let tPi : Fin N → ℝ := fun _ ↦ Real.pi
  have h0pi : ∀ i : Fin N, (0 : Fin N → ℝ) i ≤ tPi i := fun _ ↦ Real.pi_nonneg
  rw [mixedRSIntegral_of_le u _ _ h0pi, subBoxSetIntegral_def]
  have hin : ∀ p ∈ subBoxIcc u 0 tPi,
      subRSIntegral uᶜ (fun _ ↦ 1)
          (fun r ↦ harmonicStationaryField N r (φ : AddCircle (2 * Real.pi))) 0 tPi
          (subBoxSplice u tPi p) =
        (-2 : ℝ) ^ uᶜ.card *
          Real.cos (φ + ∑ i ∈ u, subBoxSplice u 0 p i) := fun p _ ↦ by
    rw [(hasOrientedSubRSIntegral_one uᶜ _ 0 tPi _).subRSIntegral_eq, subRectIncrement_def]
    have hterm : ∀ w ∈ uᶜ.powerset, (-1 : ℝ) ^ w.card *
        harmonicStationaryField N (coordSplice uᶜ (coordSplice w 0 tPi) (subBoxSplice u tPi p))
          (φ : AddCircle (2 * Real.pi)) =
        (-1 : ℝ) ^ uᶜ.card * Real.cos (φ + ∑ i ∈ u, subBoxSplice u 0 p i) := fun w hw ↦ by
      have hwu : w ⊆ uᶜ := Finset.mem_powerset.mp hw
      rw [harmonicStationaryField_coe]
      have hsum_split : (∑ i : Fin N,
          coordSplice uᶜ (coordSplice w 0 tPi) (subBoxSplice u tPi p) i) =
          (∑ i ∈ u, subBoxSplice u 0 p i) + ((uᶜ \ w).card : ℝ) * Real.pi := by
        rw [← Finset.sum_add_sum_compl u]
        congr 1
        · refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hiuc : i ∉ uᶜ := Finset.notMem_compl.mpr hi
          rw [coordSplice_of_notMem _ _ hiuc, subBoxSplice_def, subBoxSplice_def]
          simp [hi]
        · have hite : (∑ i ∈ uᶜ, coordSplice uᶜ (coordSplice w 0 tPi) (subBoxSplice u tPi p) i) =
              ∑ i ∈ uᶜ \ w, Real.pi := by
            rw [← Finset.sum_sdiff hwu]
            have h0 : ∑ i ∈ w, coordSplice uᶜ (coordSplice w 0 tPi) (subBoxSplice u tPi p) i =
                0 := Finset.sum_eq_zero fun i hi ↦ by
              have hiuc : i ∈ uᶜ := hwu hi
              simp [hiuc, hi]
            have hpi : ∑ i ∈ uᶜ \ w,
                coordSplice uᶜ (coordSplice w 0 tPi) (subBoxSplice u tPi p) i =
                ∑ _ ∈ uᶜ \ w, Real.pi := Finset.sum_congr rfl fun i hi ↦ by
              have hiuc : i ∈ uᶜ := (Finset.mem_sdiff.mp hi).1
              have hiw : i ∉ w := (Finset.mem_sdiff.mp hi).2
              rw [coordSplice_of_mem _ _ hiuc, coordSplice_of_notMem _ _ hiw]
            rw [hpi, h0, add_zero]
          rw [hite, Finset.sum_const, nsmul_eq_mul]
      have hcard : w.card + (uᶜ \ w).card = uᶜ.card := by
        rw [add_comm]
        exact Finset.card_sdiff_add_card_eq_card hwu
      rw [hsum_split, ← add_assoc, cos_add_nat_mul_pi_sf, ← mul_assoc, ← pow_add, hcard]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powerset, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc, ← mul_pow]
    ring
  rw [setIntegral_congr_fun
    (by rw [subBoxIcc_def]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) hin,
    MeasureTheory.integral_const_mul]
  rw [← subBoxSetIntegral_def u (fun r ↦ Real.cos (φ + ∑ i ∈ u, r i)) 0 (fun _ ↦ Real.pi) 0,
    (subBoxSetIntegral_cos_sin_zero_pi u φ).1]
  have hmul_re : ∀ z : ℂ, (-2 : ℝ) ^ uᶜ.card * z.re = ((-2 : ℂ) ^ uᶜ.card * z).re := fun z ↦ by
    rw [← Complex.re_ofReal_mul]; push_cast; rfl
  rw [hmul_re]
  congr 1
  ring

private theorem langevinLHS_harmonic_zero_pi (Θ : Fin N → ℝ) (φ : ℝ) :
    langevinLHS Θ (harmonicStationaryField N) (fun _ ↦ Real.pi) (φ : AddCircle (2 * Real.pi)) =
      (Complex.exp (Complex.I * φ) * ∏ i : Fin N, ((-2 : ℂ) + 2 * Complex.I * (Θ i : ℂ))).re := by
  rw [langevinLHS_def]
  have hterm : ∀ u : Finset (Fin N),
      (∏ i ∈ u, Θ i) *
          mixedRSIntegral u (fun _ ↦ 1)
            (fun r ↦ harmonicStationaryField N r (φ : AddCircle (2 * Real.pi))) 0
            (fun _ ↦ Real.pi) =
        (Complex.exp (Complex.I * φ) *
          ((∏ i ∈ u, (2 * Complex.I * (Θ i : ℂ))) * (∏ i ∈ uᶜ, (-2 : ℂ)))).re := fun u ↦ by
    rw [mixedRSIntegral_harmonic_zero_pi]
    have hreal_prod : ((∏ i ∈ u, Θ i : ℝ) : ℂ) = ∏ i ∈ u, (Θ i : ℂ) := by push_cast; rfl
    rw [← Complex.re_ofReal_mul, hreal_prod, Finset.prod_const, Finset.card_compl,
      Finset.prod_mul_distrib, Finset.prod_const]
    congr 1
    ring
  rw [Finset.sum_congr rfl fun u _ ↦ hterm u, ← Complex.re_sum, ← Finset.mul_sum]
  have hprod : (∏ i : Fin N, ((-2 : ℂ) + 2 * Complex.I * (Θ i : ℂ))) =
      ∑ u ∈ (Finset.univ : Finset (Fin N)).powerset,
        (∏ i ∈ u, (2 * Complex.I * (Θ i : ℂ))) * (∏ i ∈ Finset.univ \ u, (-2 : ℂ)) := by
    simp_rw [add_comm (-2 : ℂ)]
    exact Finset.prod_add (fun i ↦ 2 * Complex.I * (Θ i : ℂ)) (fun _ ↦ (-2 : ℂ)) Finset.univ
  simp_rw [Finset.powerset_univ, Finset.sdiff_eq_inter_compl, Finset.univ_inter] at hprod
  rw [hprod]

/-! ### Joint non-vacuity verification on `harmonicStationaryField N` -/

/-- Joint non-vacuity verification instantiating the bijection, representation, uniqueness, and
characterization results simultaneously on the smooth stationary random field
`harmonicStationaryField N` on `(AddCircle (2 * π), AddCircle.haarAddCircle)` for every positive
dimension `N` (`[NeZero N]`) and positive parameter `Θ ∈ (0, ∞)^N`:
1. `harmonicStationaryField N` is stationary, path-continuous, and has non-constant sample paths;
2. `G = mTheta Θ (lampertiTransform Θ (harmonicStationaryField N))` belongs to `𝓖_{Θ,0}`,
   admits a path-continuous improper exponential RS integral (`HasContImproperExpRSIntegral`),
   and has non-zero rectangular increment on `[0, π]^N`;
3. `harmonicStationaryField N` is the unique boundary-value solution to the Langevin equation
   driven by `G`, and `(𝓛_Θ⁻¹ ∘ 𝓜_Θ⁻¹)(G)` recovers `harmonicStationaryField N` up to
   indistinguishability. -/
theorem harmonicStationaryField_main_theorems_nonvacuous (N : ℕ) [NeZero N]
    {Θ : Fin N → ℝ} (hΘ : IsPosParam Θ) :
    let P₀ := (AddCircle.haarAddCircle : Measure (AddCircle (2 * Real.pi)))
    let X := harmonicStationaryField N
    let G := mTheta Θ (lampertiTransform Θ X)
    IsStationaryField X P₀ ∧
      HasAEContinuousPaths X P₀ ∧
      (∀ ω, ¬ ∀ t s : Fin N → ℝ, X t ω = X s ω) ∧
      MemGThetaZero Θ G P₀ ∧
      HasContImproperExpRSIntegral Θ G P₀ ∧
      IsUniqueLangevinBoundarySolution Θ X G P₀ ∧
      FieldsIndistinguishable X (lampertiInv Θ (mThetaInv Θ G P₀)) P₀ ∧
      ¬ (fieldRectIncrement G 0 (fun _ ↦ Real.pi) =ᵐ[P₀] 0) := by
  intro P₀ X G
  have hX_stat : IsStationaryField X P₀ := isStationaryField_harmonicStationaryField N
  have hX_cont : HasAEContinuousPaths X P₀ := hasAEContinuousPaths_harmonicStationaryField N
  obtain ⟨hG_mem, hX_sol⟩ := isStationaryField_satisfiesLangevin_mTheta hΘ hX_stat hX_cont
  have hG_cont : HasContImproperExpRSIntegral Θ G P₀ :=
    mTheta_hasContImproperExpRSIntegral hΘ (hX_stat.lampertiTransform Θ)
      (hX_cont.lampertiTransform Θ)
  obtain ⟨⟨hmp, _⟩, hrep⟩ := characterization_stationary_langevin (P := P₀) hΘ X
  obtain ⟨G', hG'_mem, hU'⟩ := hmp ⟨hX_stat, hX_cont⟩
  obtain ⟨_, hG'_eq⟩ := hrep G' hG'_mem hU'
  have hU_G : IsUniqueLangevinBoundarySolution Θ X G P₀ := by
    rw [isUniqueLangevinBoundarySolution_def]
    have hind_Y : FieldsIndistinguishable (mThetaInv Θ G P₀) (lampertiTransform Θ X) P₀ :=
      mThetaInv_mTheta_indist hΘ (hX_stat.lampertiTransform Θ) (hX_cont.lampertiTransform Θ)
    have hind_X : FieldsIndistinguishable X (lampertiInv Θ (mThetaInv Θ G P₀)) P₀ := by
      rw [fieldsIndistinguishable_def] at hind_Y ⊢
      filter_upwards [hind_Y] with ω hω t
      have h1 : X t ω = lampertiInv Θ (lampertiTransform Θ X) t ω := by
        rw [lampertiInv_lampertiTransform]
      rw [h1, lampertiInv_apply, ← hω (expPos t), ← lampertiInv_apply]
    refine ⟨hX_sol, fun t _ ↦ hind_X.ae_eq t, fun X' hL_X' hbd_X' ↦ ?_⟩
    have hX'_cont : HasAEContinuousPaths X' P₀ := (satisfiesLangevin_def Θ X' G P₀ ▸ hL_X').1
    exact fieldsIndistinguishable_of_thetaEquivalent_of_boundary_ae_eq hX'_cont hX_cont
      (langevin_unique_thetaEquivalent hL_X' hX_sol)
      fun t ht ↦ (hbd_X' t ht).trans (hind_X.ae_eq t).symm
  have hind_rec := (hrep G hG_mem hU_G).1
  refine ⟨hX_stat, hX_cont, harmonicStationaryField_not_const_paths N, hG_mem, hG_cont, hU_G,
    hind_rec, ?_⟩
  intro hG_zero
  have hL_ae : (fun ω ↦ langevinLHS Θ X (fun _ ↦ Real.pi) ω) =ᵐ[P₀] 0 := by
    have hEq := (satisfiesLangevin_def Θ X G P₀ ▸ hX_sol).2.2 (fun _ ↦ Real.pi)
    filter_upwards [hEq, hG_zero] with ω hω1 hω2
    have hω2' : rectIncrement (fun r ↦ G r ω) 0 (fun _ ↦ Real.pi) = 0 := by
      simpa [fieldRectIncrement_apply] using hω2
    exact hω1.trans hω2'
  have hL_cont : Continuous (fun ω : AddCircle (2 * Real.pi) ↦
      langevinLHS Θ X (fun _ ↦ Real.pi) ω) := by
    simp_rw [langevinLHS_def]
    exact continuous_finset_sum_aux Finset.univ fun u _ ↦
      continuous_const.mul (continuous_mixedRSIntegral_harmonic N u)
  have hL_all : ∀ ω : AddCircle (2 * Real.pi),
      langevinLHS Θ X (fun _ ↦ Real.pi) ω = 0 :=
    congrFun ((hL_cont.ae_eq_iff_eq P₀ continuous_const).mp hL_ae)
  let Z : ℂ := ∏ i : Fin N, ((-2 : ℂ) + 2 * Complex.I * (Θ i : ℂ))
  have h0 := hL_all ((0 : ℝ) : AddCircle (2 * Real.pi))
  have hpi2 := hL_all ((-Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi))
  rw [langevinLHS_harmonic_zero_pi] at h0 hpi2
  have hre : Z.re = 0 := by simpa [Z] using h0
  have him : Z.im = 0 := by
    have hexp_neg_half_pi : Complex.exp (Complex.I * ((-Real.pi / 2 : ℝ) : ℂ)) = -Complex.I := by
      have harg : Complex.I * ((-Real.pi / 2 : ℝ) : ℂ) = -((Real.pi : ℂ) / 2 * Complex.I) := by
        push_cast; ring
      rw [harg, Complex.exp_neg, Complex.exp_pi_div_two_mul_I]
      exact inv_eq_of_mul_eq_one_left (by simp)
    change (Complex.exp (Complex.I * ((-Real.pi / 2 : ℝ) : ℂ)) * Z).re = 0 at hpi2
    rw [hexp_neg_half_pi] at hpi2
    simpa [Complex.mul_re] using hpi2
  have hZ_zero : Z = 0 := Complex.ext hre him
  have hZ_ne : Z ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ hfac ↦ by
    have hfac_re := congrArg Complex.re hfac
    simp at hfac_re
  exact hZ_ne hZ_zero

end StationaryFields

end Papers.arxiv_2511_11110

end
