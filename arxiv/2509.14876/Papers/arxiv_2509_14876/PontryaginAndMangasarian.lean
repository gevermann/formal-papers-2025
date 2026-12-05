module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zihan Wang, Vladimir Shikhman, "Ramsey
   model of optimal growth with Allee effect", arXiv:2509.14876v1,
   https://arxiv.org/abs/2509.14876v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_14876.Defs
public import Papers.arxiv_2509_14876.ProductionAndSteadyStates
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# CRRA Utility, Allee Population Calculus, Pontryagin Extremals, and Mangasarian Sufficiency

Calculus of the isoelastic CRRA utility and Allee population growth rate, Pontryagin first-order
optimality conditions for the discounted Ramsey–Allee optimal growth problem, derivation of the
3-dimensional Ramsey–Allee ODE system, and discounted Mangasarian sufficiency under transversality
for Wang and Shikhman, *"Ramsey model of optimal growth with Allee effect"* (`arXiv:2509.14876v1`,
Section 2, eqs. –), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2509_14876.hasDerivAt_crraUtility`,
  `Papers.arxiv_2509_14876.strictConcaveOn_crraUtility`
- `Papers.arxiv_2509_14876.alleeGrowthRate_eq_neg_mul`,
  `Papers.arxiv_2509_14876.hasDerivAt_alleeGrowthRate`,
  `Papers.arxiv_2509_14876.isAlleePopulationOn_of_hasDerivAt`
- `Papers.arxiv_2509_14876.hasDerivAt_ramseyHamiltonian_c`,
  `Papers.arxiv_2509_14876.hasDerivAt_ramseyHamiltonian_k`,
  `Papers.arxiv_2509_14876.hasDerivAt_ramseyHamiltonian_lam`,
  `Papers.arxiv_2509_14876.isPontryaginExtremalOn_iff_hamiltonian_foc`,
  `Papers.arxiv_2509_14876.isRamseyAlleeSolOn_of_isPontryaginExtremalOn`
- `Papers.arxiv_2509_14876.ramsey_mangasarian_sufficiency`,
  `Papers.arxiv_2509_14876.ramsey_mangasarian_sufficiency_tendsto`
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped intervalIntegral Topology

namespace Papers.arxiv_2509_14876

/-! ## CRRA Utility and Allee Growth Rate Calculus -/

/-- Marginal utility `u'(c) = c ^ (-1 / σ)` for `σ > 0`, `σ ≠ 1`, and `c > 0`. -/
theorem hasDerivAt_crraUtility {σ c : ℝ} (hσ : 0 < σ) (hσ1 : σ ≠ 1) (hc : 0 < c) :
    HasDerivAt (crraUtility σ) (c ^ (-1 / σ)) c := by
  have hne : 1 - 1 / σ ≠ 0 := by
    intro h
    have h1 : (1 : ℝ) / σ = 1 := by linarith
    rw [div_eq_iff hσ.ne', one_mul] at h1
    exact hσ1 h1.symm
  have hpow : HasDerivAt (fun x : ℝ ↦ x ^ (1 - 1 / σ)) ((1 - 1 / σ) * c ^ (1 - 1 / σ - 1)) c :=
    hasDerivAt_rpow_const (Or.inl hc.ne')
  have hsub : HasDerivAt (fun x : ℝ ↦ (x ^ (1 - 1 / σ) - 1) / (1 - 1 / σ))
      ((1 - 1 / σ) * c ^ (1 - 1 / σ - 1) / (1 - 1 / σ)) c :=
    (hpow.sub_const 1).div_const (1 - 1 / σ)
  refine hsub.congr_deriv ?_
  rw [mul_div_cancel_left₀ _ hne]
  ring_nf

/-- Strict concavity of `crraUtility σ` on `(0, ∞)` for `σ > 0`, `σ ≠ 1`. -/
theorem strictConcaveOn_crraUtility {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≠ 1) :
    StrictConcaveOn ℝ (Ioi 0) (crraUtility σ) := by
  have hcont : ContinuousOn (crraUtility σ) (Ioi 0) :=
    fun c hc ↦ (hasDerivAt_crraUtility hσ hσ1 hc).continuousAt.continuousWithinAt
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ioi (0 : ℝ)) hcont
    fun c₁ hc₁ c₂ hc₂ hlt ↦ ?_
  rw [interior_Ioi] at hc₁ hc₂
  rw [(hasDerivAt_crraUtility hσ hσ1 hc₁).deriv, (hasDerivAt_crraUtility hσ hσ1 hc₂).deriv,
    show (-1 : ℝ) / σ = -(1 / σ) by ring, rpow_neg hc₁.le, rpow_neg hc₂.le]
  exact inv_strictAnti₀ (rpow_pos_of_pos hc₁ _) (rpow_lt_rpow hc₁.le hlt (one_div_pos.mpr hσ))

/-- Polynomial factor form `-(r / (M * N)) * (L - N) * (L - M)` of `alleeGrowthRate`. -/
theorem alleeGrowthRate_eq_neg_mul (A : AlleeParams) (L : ℝ) :
    alleeGrowthRate A L = -(A.r / (A.M * A.N)) * (L - A.N) * (L - A.M) := by
  rw [alleeGrowthRate_apply]
  have hM : A.M ≠ 0 := (A.N_pos.trans A.N_lt_M).ne'
  have hN : A.N ≠ 0 := A.N_pos.ne'
  field_simp [hM, hN]
  ring

/-- Derivative of `alleeGrowthRate A` with respect to `L`:
`n'(L) = -(r / (M * N)) * (2 * L - N - M)`. -/
theorem hasDerivAt_alleeGrowthRate (A : AlleeParams) (L : ℝ) :
    HasDerivAt (alleeGrowthRate A) (-(A.r / (A.M * A.N)) * (2 * L - A.N - A.M)) L := by
  have hfn : alleeGrowthRate A = fun x ↦ -(A.r / (A.M * A.N)) * ((x - A.N) * (x - A.M)) := by
    ext x
    rw [alleeGrowthRate_eq_neg_mul]
    ring
  rw [hfn]
  have hd : HasDerivAt (fun x : ℝ ↦ (x - A.N) * (x - A.M))
      (1 * (L - A.M) + (L - A.N) * 1) L :=
    ((hasDerivAt_id L).sub_const A.N).mul ((hasDerivAt_id L).sub_const A.M)
  refine (hd.const_mul (-(A.r / (A.M * A.N)))).congr_deriv ?_
  ring

/-- Constructor for `IsAlleePopulationOn` from global `HasDerivAt` and positivity. -/
theorem isAlleePopulationOn_of_hasDerivAt {A : AlleeParams} {L : ℝ → ℝ} (t₀ : ℝ)
    (hd : ∀ t, HasDerivAt L (L t * alleeGrowthRate A (L t)) t)
    (hpos : ∀ t ≥ t₀, 0 < L t) :
    IsAlleePopulationOn A L t₀ :=
  (isAlleePopulationOn_iff A L t₀).mpr
    ⟨(continuous_iff_continuousAt.mpr fun x ↦ (hd x).differentiableAt.continuousAt).continuousOn,
     fun t _ ↦ hd t, fun t ht ↦ hpos t ht⟩

/-! ## Hamiltonian Partial Derivatives and Pontryagin First-Order Conditions -/

/-- Partial derivative `∂H/∂c = exp (-ρ * t) * c ^ (-1 / σ) - lam` of the Pontryagin Hamiltonian
with respect to consumption `c > 0` for `σ ≠ 1`. -/
theorem hasDerivAt_ramseyHamiltonian_c (P : NeoclassicalProduction) (R : RamseyParams)
    (n t k c lam : ℝ) (hσ1 : R.σ ≠ 1) (hc : 0 < c) :
    HasDerivAt (fun x ↦ ramseyHamiltonian P R n t k x lam)
      (Real.exp (-R.ρ * t) * c ^ (-1 / R.σ) - lam) c := by
  simp only [ramseyHamiltonian_apply]
  have h1 : HasDerivAt (fun x ↦ Real.exp (-R.ρ * t) * crraUtility R.σ x)
      (Real.exp (-R.ρ * t) * c ^ (-1 / R.σ)) c :=
    (hasDerivAt_crraUtility R.σ_pos hσ1 hc).const_mul (Real.exp (-R.ρ * t))
  have h2 : HasDerivAt (fun x ↦ lam * (perCapitaOutput P k - x - (R.δ + n) * k))
      (lam * (0 - 1)) c :=
    (((hasDerivAt_const c (perCapitaOutput P k)).sub (hasDerivAt_id c)).sub_const
      ((R.δ + n) * k)).const_mul lam
  exact (h1.add h2).congr_deriv (by ring)

/-- Partial derivative `∂H/∂k = lam * (f'(k) - (δ + n))` of the Pontryagin Hamiltonian with
respect to capital `k > 0`. -/
theorem hasDerivAt_ramseyHamiltonian_k (P : NeoclassicalProduction) (R : RamseyParams)
    (n t k c lam : ℝ) (hk : 0 < k) :
    HasDerivAt (fun x ↦ ramseyHamiltonian P R n t x c lam)
      (lam * (deriv (perCapitaOutput P) k - (R.δ + n))) k := by
  simp only [ramseyHamiltonian_apply]
  have h1 : HasDerivAt (fun _ : ℝ ↦ Real.exp (-R.ρ * t) * crraUtility R.σ c) 0 k :=
    hasDerivAt_const k _
  have h2 : HasDerivAt (fun x ↦ lam * (perCapitaOutput P x - c - (R.δ + n) * x))
      (lam * (deriv (perCapitaOutput P) k - (R.δ + n) * 1)) k :=
    (((hasDerivAt_perCapitaOutput P hk).sub_const c).sub
      ((hasDerivAt_id k).const_mul (R.δ + n))).const_mul lam
  exact (h1.add h2).congr_deriv (by ring)

/-- Partial derivative `∂H/∂lam = f(k) - c - (δ + n) * k` of the Pontryagin Hamiltonian with
respect to the costate variable `lam`. -/
theorem hasDerivAt_ramseyHamiltonian_lam (P : NeoclassicalProduction) (R : RamseyParams)
    (n t k c lam : ℝ) :
    HasDerivAt (fun x ↦ ramseyHamiltonian P R n t k c x)
      (perCapitaOutput P k - c - (R.δ + n) * k) lam := by
  simp only [ramseyHamiltonian_apply]
  have h1 : HasDerivAt (fun x ↦ Real.exp (-R.ρ * t) * crraUtility R.σ c +
      x * (perCapitaOutput P k - c - (R.δ + n) * k))
      (1 * (perCapitaOutput P k - c - (R.δ + n) * k)) lam :=
    ((hasDerivAt_id lam).mul_const (perCapitaOutput P k - c - (R.δ + n) * k)).const_add _
  exact h1.congr_deriv (by ring)

/-- Characterization of `IsPontryaginExtremalOn` for `σ ≠ 1` directly in terms of the partial
derivatives of the Pontryagin Hamiltonian `ramseyHamiltonian`:
`∂H/∂c = 0`, `lam' = -∂H/∂k`, and `k' = ∂H/∂lam`. -/
theorem isPontryaginExtremalOn_iff_hamiltonian_foc (P : NeoclassicalProduction)
    (R : RamseyParams) (A : AlleeParams) (k c lam L : ℝ → ℝ) (t₀ : ℝ) (hσ1 : R.σ ≠ 1) :
    IsPontryaginExtremalOn P R A k c lam L t₀ ↔
      IsAlleePopulationOn A L t₀ ∧
      ContinuousOn k (Ici t₀) ∧
      ContinuousOn c (Ici t₀) ∧
      (∀ t ∈ Ici t₀, 0 < k t) ∧
      (∀ t ∈ Ici t₀, 0 < c t) ∧
      (∀ t ∈ Ici t₀,
        deriv (fun x ↦ ramseyHamiltonian P R (alleeGrowthRate A (L t)) t (k t) x (lam t))
          (c t) = 0) ∧
      (∀ t ∈ Ioi t₀, HasDerivAt lam
        (-deriv (fun x ↦ ramseyHamiltonian P R (alleeGrowthRate A (L t)) t x (c t) (lam t))
          (k t)) t) ∧
      (∀ t ∈ Ioi t₀, HasDerivAt k
        (deriv (fun x ↦ ramseyHamiltonian P R (alleeGrowthRate A (L t)) t (k t) (c t) x)
          (lam t)) t) := by
  rw [isPontryaginExtremalOn_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun hkpos ↦ and_congr_right fun hcpos ↦ ?_
  refine and_congr (forall₂_congr fun t ht ↦ ?_)
    (and_congr (forall₂_congr fun t ht ↦ ?_) (forall₂_congr fun t ht ↦ ?_))
  · rw [(hasDerivAt_ramseyHamiltonian_c P R (alleeGrowthRate A (L t)) t (k t) (c t) (lam t)
      hσ1 (hcpos t ht)).deriv, sub_eq_zero, eq_comm]
  · rw [(hasDerivAt_ramseyHamiltonian_k P R (alleeGrowthRate A (L t)) t (k t) (c t) (lam t)
      (hkpos t ht.le)).deriv]
    have hring : -lam t * (deriv (perCapitaOutput P) (k t) - R.δ - alleeGrowthRate A (L t)) =
        -(lam t * (deriv (perCapitaOutput P) (k t) - (R.δ + alleeGrowthRate A (L t)))) := by ring
    rw [hring]
  · rw [(hasDerivAt_ramseyHamiltonian_lam P R (alleeGrowthRate A (L t)) t (k t) (c t)
      (lam t)).deriv]
    have hring : perCapitaOutput P (k t) - (R.δ + alleeGrowthRate A (L t)) * k t - c t =
        perCapitaOutput P (k t) - c t - (R.δ + alleeGrowthRate A (L t)) * k t := by ring
    rw [hring]

/-- Pontryagin first-order stationarity implies the reduced Ramsey–Allee ODE system. -/
theorem isRamseyAlleeSolOn_of_isPontryaginExtremalOn {P : NeoclassicalProduction}
    {R : RamseyParams} {A : AlleeParams} {k c lam L : ℝ → ℝ} {t₀ : ℝ}
    (hext : IsPontryaginExtremalOn P R A k c lam L t₀) :
    IsRamseyAlleeSolOn P R A k c L t₀ := by
  rcases (isPontryaginExtremalOn_iff P R A k c lam L t₀).mp hext with
    ⟨hL, hkC, hcC, hkpos, hcpos, hlam, hlam', hk'⟩
  refine (isRamseyAlleeSolOn_iff P R A k c L t₀).mpr
    ⟨hL, hkC, hcC, hkpos, fun t ht ↦ (hcpos t ht).le, hk', fun t ht ↦ ?_⟩
  have hct : 0 < c t := hcpos t ht.le
  have hlam_pos : 0 < lam t := by
    rw [hlam t ht.le]
    exact mul_pos (Real.exp_pos _) (rpow_pos_of_pos hct _)
  have hpow_eq : ∀ s ∈ Ici t₀, c s = Real.exp (-R.ρ * R.σ * s) * (lam s) ^ (-R.σ) := by
    intro s hs
    have hcs : 0 < c s := hcpos s hs
    rw [hlam s hs, mul_rpow (Real.exp_pos _).le (rpow_pos_of_pos hcs _).le,
      ← Real.exp_mul, ← rpow_mul hcs.le]
    have hexp1 : (-1 / R.σ) * (-R.σ) = 1 := by
      have hne : R.σ ≠ 0 := R.σ_pos.ne'
      field_simp [hne]
    rw [hexp1, rpow_one, ← mul_assoc, ← Real.exp_add]
    have hexp2 : -R.ρ * R.σ * s + -R.ρ * s * -R.σ = 0 := by ring
    rw [hexp2, Real.exp_zero, one_mul]
  have hexp_d : HasDerivAt (fun s : ℝ ↦ Real.exp (-R.ρ * R.σ * s))
      ((-R.ρ * R.σ) * Real.exp (-R.ρ * R.σ * t)) t := by
    refine ((hasDerivAt_id t).const_mul (-R.ρ * R.σ)).exp.congr_deriv ?_
    rw [id_eq]
    ring
  have hpow_d : HasDerivAt (fun s : ℝ ↦ (lam s) ^ (-R.σ))
      ((-lam t * (deriv (perCapitaOutput P) (k t) - R.δ - alleeGrowthRate A (L t))) *
        (-R.σ) * (lam t) ^ (-R.σ - 1)) t :=
    (hlam' t ht).rpow_const (Or.inl hlam_pos.ne')
  have hprod_d := hexp_d.mul hpow_d
  have hcongr : c =ᶠ[𝓝 t] fun s ↦ Real.exp (-R.ρ * R.σ * s) * (lam s) ^ (-R.σ) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact hpow_eq s hs.le
  refine (hprod_d.congr_of_eventuallyEq hcongr).congr_deriv ?_
  have hlam_split : (lam t) ^ (-R.σ - 1) * lam t = (lam t) ^ (-R.σ) := by
    rw [show -R.σ - 1 = -R.σ + (-1 : ℝ) by ring, rpow_add hlam_pos, rpow_neg_one,
      mul_assoc, inv_mul_cancel₀ hlam_pos.ne', mul_one]
  have hct_eq := hpow_eq t ht.le
  calc
    (-R.ρ * R.σ) * Real.exp (-R.ρ * R.σ * t) * (lam t) ^ (-R.σ) +
        Real.exp (-R.ρ * R.σ * t) *
          ((-lam t * (deriv (perCapitaOutput P) (k t) - R.δ - alleeGrowthRate A (L t))) *
            (-R.σ) * (lam t) ^ (-R.σ - 1))
      = R.σ * (Real.exp (-R.ρ * R.σ * t) * (lam t) ^ (-R.σ)) * (-R.ρ) +
        R.σ * Real.exp (-R.ρ * R.σ * t) * ((lam t) ^ (-R.σ - 1) * lam t) *
          (deriv (perCapitaOutput P) (k t) - R.δ - alleeGrowthRate A (L t)) := by ring
    _ = R.σ * c t * (-R.ρ) + R.σ * c t *
          (deriv (perCapitaOutput P) (k t) - R.δ - alleeGrowthRate A (L t)) := by
      rw [hlam_split, hct_eq]
      ring
    _ = R.σ * c t * (deriv (perCapitaOutput P) (k t) - R.ρ - R.δ - alleeGrowthRate A (L t)) := by
      ring

/-! ## Discounted Mangasarian Sufficiency -/

/-- Tangent upper bound `g y - g x ≤ deriv g x * (y - x)` for a differentiable function on
`(0, ∞)` with strictly antitone derivative. -/
private theorem tangent_sub_le_of_strictAntiOn {g : ℝ → ℝ}
    (hanti : StrictAntiOn (deriv g) (Ioi 0))
    (hg' : ∀ x ∈ Ioi 0, HasDerivAt g (deriv g x) x) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    g y - g x ≤ deriv g x * (y - x) := by
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · have hcont : ContinuousOn g (Icc x y) :=
      fun z hz ↦ (hg' z (lt_of_lt_of_le hx hz.1)).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ g (Ioo x y) :=
      fun z hz ↦ (hg' z (hx.trans hz.1)).differentiableAt.differentiableWithinAt
    obtain ⟨c, hc, hsc⟩ := exists_deriv_eq_slope g hxy hcont hdiff
    have hlt := hanti hx (hx.trans hc.1) hc.1
    rw [hsc, div_lt_iff₀ (sub_pos.mpr hxy)] at hlt
    linarith
  · simp
  · have hcont : ContinuousOn g (Icc y x) :=
      fun z hz ↦ (hg' z (lt_of_lt_of_le hy hz.1)).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ g (Ioo y x) :=
      fun z hz ↦ (hg' z (hy.trans hz.1)).differentiableAt.differentiableWithinAt
    obtain ⟨c, hc, hsc⟩ := exists_deriv_eq_slope g hyx hcont hdiff
    have hlt := hanti (hy.trans hc.1) hx hc.2
    rw [hsc, lt_div_iff₀ (sub_pos.mpr hyx)] at hlt
    linarith

/-- Discounted Mangasarian sufficiency for the Ramsey optimal growth problem: if
`(kStar, cStar, lam)` is an interior Pontryagin extremal on `[0, ∞)` with `σ ≠ 1` and `(k, c)`
is any admissible path starting at `k 0 = kStar 0` with `k t > 0` and `c t > 0` satisfying
`lim_{t → ∞} exp (-ρ * t) * cStar(t) ^ (-1 / σ) * kStar(t) = 0`, then the discounted utility
integral of `cStar` asymptotically dominates that of `c`. -/
theorem ramsey_mangasarian_sufficiency {P : NeoclassicalProduction} {R : RamseyParams}
    {A : AlleeParams} (hσ1 : R.σ ≠ 1) {kStar cStar lam k c L : ℝ → ℝ}
    (hext : IsPontryaginExtremalOn P R A kStar cStar lam L 0)
    (hk0 : k 0 = kStar 0)
    (hkC : ContinuousOn k (Ici 0))
    (hcC : ContinuousOn c (Ici 0))
    (hk_pos : ∀ t ∈ Ici 0, 0 < k t)
    (hc_pos : ∀ t ∈ Ici 0, 0 < c t)
    (hk' : ∀ t ∈ Ioi 0, HasDerivAt k
      (perCapitaOutput P (k t) - (R.δ + alleeGrowthRate A (L t)) * k t - c t) t)
    (htrans_star : SatisfiesTransversality R kStar cStar) :
    ∀ ε : ℝ, 0 < ε → ∃ T ≥ (0 : ℝ), ∀ t ≥ T,
      ∫ s in (0 : ℝ)..t, Real.exp (-R.ρ * s) * crraUtility R.σ (c s) ≤
        (∫ s in (0 : ℝ)..t, Real.exp (-R.ρ * s) * crraUtility R.σ (cStar s)) + ε := by
  rcases (isPontryaginExtremalOn_iff P R A kStar cStar lam L 0).mp hext with
    ⟨_, hkStarC, hcStarC, hkStar_pos, hcStar_pos, hlam, hlam', hkStar'⟩
  have hu_anti : StrictAntiOn (deriv (crraUtility R.σ)) (Ioi 0) := by
    intro c₁ hc₁ c₂ hc₂ hlt
    rw [(hasDerivAt_crraUtility R.σ_pos hσ1 hc₁).deriv,
      (hasDerivAt_crraUtility R.σ_pos hσ1 hc₂).deriv,
      show (-1 : ℝ) / R.σ = -(1 / R.σ) by ring, rpow_neg hc₁.le, rpow_neg hc₂.le]
    exact inv_strictAnti₀ (rpow_pos_of_pos hc₁ _)
      (rpow_lt_rpow hc₁.le hlt (one_div_pos.mpr R.σ_pos))
  have hlamC : ContinuousOn lam (Ici 0) := by
    have hcont_rhs : ContinuousOn
        (fun s ↦ Real.exp (-R.ρ * s) * (cStar s) ^ (-1 / R.σ)) (Ici 0) :=
      (continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        (hcStarC.rpow_const fun s hs ↦ Or.inl (hcStar_pos s hs).ne')
    exact hcont_rhs.congr fun s hs ↦ hlam s hs
  let g : ℝ → ℝ := fun s ↦ Real.exp (-R.ρ * s) * (crraUtility R.σ (c s) - crraUtility R.σ (cStar s))
  have hgC : ContinuousOn g (Ici 0) := by
    refine (continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul ?_
    refine ContinuousOn.sub ?_ ?_
    · exact fun s hs ↦
        (hasDerivAt_crraUtility R.σ_pos hσ1 (hc_pos s hs)).continuousAt.comp_continuousWithinAt
          (hcC s hs)
    · exact fun s hs ↦
        (hasDerivAt_crraUtility R.σ_pos hσ1
          (hcStar_pos s hs)).continuousAt.comp_continuousWithinAt (hcStarC s hs)
  have h_finite_bound : ∀ t ≥ (0 : ℝ),
      ∫ s in (0 : ℝ)..t, g s ≤ Real.exp (-R.ρ * t) * (cStar t) ^ (-1 / R.σ) * kStar t := by
    intro t ht
    let ψ : ℝ → ℝ := fun s ↦ (∫ τ in (0 : ℝ)..s, g τ) + lam s * (k s - kStar s)
    let ψ' : ℝ → ℝ := fun s ↦
      g s +
        ((-lam s * (deriv (perCapitaOutput P) (kStar s) - R.δ - alleeGrowthRate A (L s))) *
          (k s - kStar s) +
        lam s * ((perCapitaOutput P (k s) - (R.δ + alleeGrowthRate A (L s)) * k s - c s) -
          (perCapitaOutput P (kStar s) - (R.δ + alleeGrowthRate A (L s)) * kStar s - cStar s)))
    have hIcc : Icc 0 t ⊆ Ici 0 := fun _ hx ↦ hx.1
    have hgInt : IntervalIntegrable g volume 0 t :=
      ContinuousOn.intervalIntegrable (by rw [uIcc_of_le ht]; exact hgC.mono hIcc)
    have hψC : ContinuousOn ψ (Icc 0 t) := by
      have hintC : ContinuousOn (fun s ↦ ∫ τ in (0 : ℝ)..s, g τ) (Icc 0 t) := by
        simpa only [uIcc_of_le ht] using
          (intervalIntegral.continuousOn_primitive_interval' hgInt left_mem_uIcc)
      exact hintC.add ((hlamC.mono hIcc).mul ((hkC.mono hIcc).sub (hkStarC.mono hIcc)))
    have hψ_deriv : ∀ s ∈ interior (Icc 0 t),
        HasDerivWithinAt ψ (ψ' s) (interior (Icc 0 t)) s := by
      intro s hs
      rw [interior_Icc] at hs
      have hint_d : HasDerivAt (fun r ↦ ∫ τ in (0 : ℝ)..r, g τ) (g s) s := by
        apply intervalIntegral.integral_hasDerivAt_right
        · exact hgInt.mono_set
            (uIcc_subset_uIcc_left (by rw [uIcc_of_le ht]; exact ⟨hs.1.le, hs.2.le⟩))
        · exact ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo
            (hgC.mono fun _ (hx : _ ∈ Ioo 0 t) ↦ hx.1.le) s ⟨hs.1, hs.2⟩
        · exact (hgC.mono fun _ (hx : _ ∈ Ioi 0) ↦ hx.le).continuousAt (Ioi_mem_nhds hs.1)
      have hφ_d := (hlam' s hs.1).mul ((hk' s hs.1).sub (hkStar' s hs.1))
      exact (hint_d.add hφ_d).hasDerivWithinAt
    have hψ_nonpos : ∀ s ∈ interior (Icc 0 t), ψ' s ≤ 0 := by
      intro s hs
      rw [interior_Icc] at hs
      have hlam_pos : 0 < lam s := by
        rw [hlam s hs.1.le]
        exact mul_pos (Real.exp_pos _) (rpow_pos_of_pos (hcStar_pos s hs.1.le) _)
      have hf_conc := tangent_sub_le_of_strictAntiOn (strictAntiOn_deriv_perCapitaOutput P)
        (fun x hx ↦ hasDerivAt_perCapitaOutput P hx) (hkStar_pos s hs.1.le) (hk_pos s hs.1.le)
      have hu_conc := tangent_sub_le_of_strictAntiOn hu_anti
        (fun x hx ↦ (hasDerivAt_crraUtility R.σ_pos hσ1 hx).congr_deriv
          (hasDerivAt_crraUtility R.σ_pos hσ1 hx).deriv.symm)
        (hcStar_pos s hs.1.le) (hc_pos s hs.1.le)
      rw [(hasDerivAt_crraUtility R.σ_pos hσ1 (hcStar_pos s hs.1.le)).deriv] at hu_conc
      have h1 : g s ≤ lam s * (c s - cStar s) := by
        dsimp [g]
        rw [hlam s hs.1.le, mul_assoc]
        exact mul_le_mul_of_nonneg_left hu_conc (Real.exp_pos _).le
      have h2 : ψ' s = g s +
          lam s * (perCapitaOutput P (k s) - perCapitaOutput P (kStar s) -
            deriv (perCapitaOutput P) (kStar s) * (k s - kStar s)) -
          lam s * (c s - cStar s) := by
        dsimp [ψ']
        ring
      have h3 : lam s * (perCapitaOutput P (k s) - perCapitaOutput P (kStar s) -
          deriv (perCapitaOutput P) (kStar s) * (k s - kStar s)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hlam_pos.le (sub_nonpos.mpr hf_conc)
      linarith
    have hψ_anti : AntitoneOn ψ (Icc 0 t) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t) hψC hψ_deriv hψ_nonpos
    have hψ_le := hψ_anti (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
    have hψ0 : ψ 0 = 0 := by simp [ψ, hk0]
    rw [hψ0] at hψ_le
    have hlam_t : 0 < lam t := by
      rw [hlam t ht]
      exact mul_pos (Real.exp_pos _) (rpow_pos_of_pos (hcStar_pos t ht) _)
    have hkt_pos : 0 < k t := hk_pos t ht
    have hφ_ge : -lam t * kStar t ≤ lam t * (k t - kStar t) := by
      nlinarith
    rw [← hlam t ht]
    linarith
  intro ε hε
  obtain ⟨T₀, hT₀⟩ :=
    (Metric.tendsto_atTop.mp ((satisfiesTransversality_iff R kStar cStar).mp htrans_star)) ε hε
  refine ⟨max T₀ 0, le_max_right _ _, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := le_trans (le_max_right _ _) ht
  have htT : T₀ ≤ t := le_trans (le_max_left _ _) ht
  have hmem := hT₀ t htT
  rw [Real.dist_eq, sub_zero] at hmem
  have hpos_rhs : 0 ≤ Real.exp (-R.ρ * t) * (cStar t) ^ (-1 / R.σ) * kStar t :=
    mul_nonneg (mul_nonneg (Real.exp_pos _).le (rpow_nonneg (hcStar_pos t ht0).le _))
      (hkStar_pos t ht0).le
  rw [abs_of_nonneg hpos_rhs] at hmem
  have hint_sub : ∫ s in (0 : ℝ)..t, g s =
      (∫ s in (0 : ℝ)..t, Real.exp (-R.ρ * s) * crraUtility R.σ (c s)) -
        (∫ s in (0 : ℝ)..t, Real.exp (-R.ρ * s) * crraUtility R.σ (cStar s)) := by
    have h1 : IntervalIntegrable
        (fun s ↦ Real.exp (-R.ρ * s) * crraUtility R.σ (c s)) volume 0 t := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le ht0]
      refine (continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul ?_
      exact fun s hs ↦
        (hasDerivAt_crraUtility R.σ_pos hσ1 (hc_pos s hs.1)).continuousAt.comp_continuousWithinAt
          ((hcC.mono fun _ (hx : _ ∈ Icc 0 t) ↦ hx.1) s hs)
    have h2 : IntervalIntegrable
        (fun s ↦ Real.exp (-R.ρ * s) * crraUtility R.σ (cStar s)) volume 0 t := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le ht0]
      refine (continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul ?_
      exact fun s hs ↦
        (hasDerivAt_crraUtility R.σ_pos hσ1
          (hcStar_pos s hs.1)).continuousAt.comp_continuousWithinAt
          ((hcStarC.mono fun _ (hx : _ ∈ Icc 0 t) ↦ hx.1) s hs)
    have hcongr : ∀ s, g s = Real.exp (-R.ρ * s) * crraUtility R.σ (c s) -
        Real.exp (-R.ρ * s) * crraUtility R.σ (cStar s) := fun s ↦ by dsimp [g]; ring
    simp_rw [hcongr]
    exact intervalIntegral.integral_sub h1 h2
  linarith [h_finite_bound t ht0]

/-- Improper-integral form of Mangasarian sufficiency corresponding to `(eq:utility)`: when the
discounted welfare integrals converge to `W` and `WStar` as `t → ∞`, the Pontryagin extremal path
achieves welfare `W ≤ WStar`. -/
theorem ramsey_mangasarian_sufficiency_tendsto {P : NeoclassicalProduction} {R : RamseyParams}
    {A : AlleeParams} (hσ1 : R.σ ≠ 1) {kStar cStar lam k c L : ℝ → ℝ}
    (hext : IsPontryaginExtremalOn P R A kStar cStar lam L 0)
    (hk0 : k 0 = kStar 0)
    (hkC : ContinuousOn k (Ici 0))
    (hcC : ContinuousOn c (Ici 0))
    (hk_pos : ∀ t ∈ Ici 0, 0 < k t)
    (hc_pos : ∀ t ∈ Ici 0, 0 < c t)
    (hk' : ∀ t ∈ Ioi 0, HasDerivAt k
      (perCapitaOutput P (k t) - (R.δ + alleeGrowthRate A (L t)) * k t - c t) t)
    (htrans_star : SatisfiesTransversality R kStar cStar)
    {W WStar : ℝ}
    (hW : Tendsto (fun t ↦ ∫ s in (0 : ℝ)..t, Real.exp (-R.ρ * s) * crraUtility R.σ (c s))
      atTop (𝓝 W))
    (hWStar : Tendsto
      (fun t ↦ ∫ s in (0 : ℝ)..t, Real.exp (-R.ρ * s) * crraUtility R.σ (cStar s))
      atTop (𝓝 WStar)) :
    W ≤ WStar := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨T, -, hT⟩ := ramsey_mangasarian_sufficiency hσ1 hext hk0 hkC hcC hk_pos hc_pos hk'
    htrans_star ε hε
  exact le_of_tendsto_of_tendsto hW (hWStar.add_const ε) (eventually_atTop.mpr ⟨T, hT⟩)

end Papers.arxiv_2509_14876

end
