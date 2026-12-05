module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fan Xu, Wenhai Lai, Kaiming Shen,
   "Intelligent Surface Assisted Radar Stealth Against Unauthorized ISAC", arXiv:2501.15536
   (v1), https://arxiv.org/abs/2501.15536v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_15536.FeasibleRegion

/-!
# Closed-Form Geometric Beamforming Solver for IS Radar Stealth

This module formalizes the quadratic reformulation of the inner-product utility problem, the
seven explicit closed-form candidate solutions `ν₁, ..., ν₇`, the candidate-filtering beamforming
algorithm, and its global optimality theorem over all feasible IS phase-shift configurations,
proved under standard Lean axioms.

## Main declarations

- `quadCoeffA`, `quadCoeffB`, `quadObjectiveNu`, `innerProductUtilityNu_sq_eq`: quadratic
  coefficients `a, b` and exact expansion of the squared inner-product utility in `ν`.
- `isMinOn_quadObjectiveNu_of_distSq`, `isMinOn_innerProductUtilityNu_iff_quad`: reduction of
  inner-product utility minimization to Euclidean distance minimization from `-b / a`.
- `paperCandidate1` .. `paperCandidate7`, `paperCandidateFinset`, `feasibleCandidateFinset`:
  closed-form geometric candidates `ν₁, ..., ν₇` and feasibility-filtered candidate finset.
- `paperCandidateFinset_eq_geomCandidateSet`, `exists_paperCandidate_isMinOn`,
  `feasibleCandidateFinset_nonempty`, `isMinOn_feasibleCandidateFinset_iff`: exact equivalence
  between minimizing over the finite candidate set and minimizing over `nuFeasibleSet`.
- `algorithm1Nu`, `algorithm1PhaseShift`, `algorithm1_nu_optimal`,
  `algorithm1_phaseShift_optimal`: closed-form IS beamforming algorithm and global optimality over
  all unit-modulus phase shifts satisfying the communication SNR constraint.

## Source correspondence

Corresponds to the quadratic reformulation, candidate list, and Algorithm 1 in Section IV-B of
`IS_edited.tex`:
- Quadratic objective expansion: `quadCoeffA`, `quadCoeffB`, `quadObjectiveNu`, and
  `innerProductUtilityNu_sq_eq`.
- Seven closed-form candidates and geometric projection: `paperCandidate1` through
  `paperCandidate7`, `paperCandidateFinset`, `paperCandidateFinset_eq_geomCandidateSet`, and
  `exists_paperCandidate_isMinOn`.
- Closed-form IS beamforming algorithm and global optimality: `feasibleCandidateFinset`,
  `algorithm1Nu`, `algorithm1PhaseShift`, `algorithm1_nu_optimal`, and
  `algorithm1_phaseShift_optimal`.

## Formalization Notes

- The prose introducing the closed-form candidates refers to "6 candidates" immediately before
  listing all seven expressions `ν₁, ..., ν₇`; `paperCandidateFinset` includes all seven.
- When `quadCoeffA p = 0` (orthogonal steering vectors `ξR(ψ₅AoA)` and `ξR(ψ₄AoA)`), `quadCoeffB p`
  also vanishes and `quadObjectiveNu p` is identically zero; using `c = -b / a` (`0` in Lean when
  `a = 0`), `feasibleCandidateFinset` still contains a global minimizer whenever `nuFeasibleSet` is
  nonempty.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2501_15536

section QuadraticReformulation

/-- Nonnegative quadratic coefficient `a = ‖ξR(ψ₅AoA)ᴴ ξR(ψ₄AoA)‖ ^ 2`. -/
def quadCoeffA {M N : ℕ} (p : LoSChannelParams M N) : ℝ :=
  ‖∑ m : Fin M, star (p.ξR p.ψ₅AoA m) * p.ξR p.ψ₄AoA m‖ ^ 2

/-- Definitional unfolding of `quadCoeffA`. -/
theorem quadCoeffA_def {M N : ℕ} (p : LoSChannelParams M N) :
    quadCoeffA p = ‖∑ m : Fin M, star (p.ξR p.ψ₅AoA m) * p.ξR p.ψ₄AoA m‖ ^ 2 :=
  rfl

/-- `quadCoeffA p` is always nonnegative. -/
theorem quadCoeffA_nonneg {M N : ℕ} (p : LoSChannelParams M N) : 0 ≤ quadCoeffA p :=
  sq_nonneg _

/-- Complex linear coefficient `b = α₁ ξ₄ M ξ₅* (ξR(ψ₅AoA)ᴴ ξR(ψ₄AoA))`. -/
def quadCoeffB {M N : ℕ} (p : LoSChannelParams M N) : ℂ :=
  (p.α₁ : ℂ) * p.ξ₄ * (M : ℂ) * star p.ξ₅ *
    (∑ m : Fin M, star (p.ξR p.ψ₅AoA m) * p.ξR p.ψ₄AoA m)

/-- Definitional unfolding of `quadCoeffB`. -/
theorem quadCoeffB_def {M N : ℕ} (p : LoSChannelParams M N) :
    quadCoeffB p =
      (p.α₁ : ℂ) * p.ξ₄ * (M : ℂ) * star p.ξ₅ *
        (∑ m : Fin M, star (p.ξR p.ψ₅AoA m) * p.ξR p.ψ₄AoA m) :=
  rfl

/-- Quadratic objective `a ‖ν‖ ^ 2 + 2 Re(b* ν)` in the reflected-channel variable `ν`. -/
def quadObjectiveNu {M N : ℕ} (p : LoSChannelParams M N) (ν : ℂ) : ℝ :=
  quadCoeffA p * ‖ν‖ ^ 2 + 2 * (star (quadCoeffB p) * ν).re

/-- Definitional unfolding of `quadObjectiveNu`. -/
theorem quadObjectiveNu_def {M N : ℕ} (p : LoSChannelParams M N) (ν : ℂ) :
    quadObjectiveNu p ν = quadCoeffA p * ‖ν‖ ^ 2 + 2 * (star (quadCoeffB p) * ν).re :=
  rfl

private lemma complex_norm_add_sq (u v : ℂ) :
    ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 + 2 * (u * star v).re := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

/-- Exact quadratic expansion of the squared inner-product utility:
`innerProductUtilityNu p ν ^ 2 = quadObjectiveNu p ν + p.α₁ ^ 2 * M ^ 2`. -/
theorem innerProductUtilityNu_sq_eq {M N : ℕ} {p : LoSChannelParams M N}
    (hp : IsRegularLoSParams p) (ν : ℂ) :
    innerProductUtilityNu p ν ^ 2 = quadObjectiveNu p ν + p.α₁ ^ 2 * (M : ℝ) ^ 2 := by
  let s : ℂ := ∑ m : Fin M, star (p.ξR p.ψ₅AoA m) * p.ξR p.ψ₄AoA m
  let u : ℂ := (p.α₁ : ℂ) * star p.ξ₄ * (M : ℂ)
  let v : ℂ := star p.ξ₅ * star ν * s
  have hsum :
      (∑ m : Fin M, star (p.h₄ m + p.ξ₅ * p.ξR p.ψ₅AoA m * ν) * p.ξR p.ψ₄AoA m) = u + v := by
    have hterm : ∀ m : Fin M,
        star (p.h₄ m + p.ξ₅ * p.ξR p.ψ₅AoA m * ν) * p.ξR p.ψ₄AoA m =
          (p.α₁ : ℂ) * star p.ξ₄ +
            star p.ξ₅ * star ν * (star (p.ξR p.ψ₅AoA m) * p.ξR p.ψ₄AoA m) := by
      intro m
      have hunit4 : star (p.ξR p.ψ₄AoA m) * p.ξR p.ψ₄AoA m = 1 :=
        star_mul_of_isUnitModulus (hp.ξR_unit p.ψ₄AoA m)
      simp only [LoSChannelParams.h₄_apply, star_add, star_mul, Complex.star_def,
        Complex.conj_ofReal]
      calc
        (star (p.ξR p.ψ₄AoA m) * (star p.ξ₄ * (p.α₁ : ℂ)) +
            star ν * (star (p.ξR p.ψ₅AoA m) * star p.ξ₅)) * p.ξR p.ψ₄AoA m
            = (p.α₁ : ℂ) * star p.ξ₄ * (star (p.ξR p.ψ₄AoA m) * p.ξR p.ψ₄AoA m) +
                star p.ξ₅ * star ν * (star (p.ξR p.ψ₅AoA m) * p.ξR p.ψ₄AoA m) := by ring
        _ = (p.α₁ : ℂ) * star p.ξ₄ +
              star p.ξ₅ * star ν * (star (p.ξR p.ψ₅AoA m) * p.ξR p.ψ₄AoA m) := by
            rw [hunit4, mul_one]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    dsimp [u, v, s]
    ring
  rw [innerProductUtilityNu_def, hsum, complex_norm_add_sq]
  have hu_sq : ‖u‖ ^ 2 = p.α₁ ^ 2 * (M : ℝ) ^ 2 := by
    dsimp [u]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, RCLike.norm_conj,
      norm_eq_one_of_isUnitModulus hp.xi₄_unit, mul_one, Complex.norm_natCast, mul_pow, sq_abs]
  have hv_sq : ‖v‖ ^ 2 = quadCoeffA p * ‖ν‖ ^ 2 := by
    dsimp [v]
    rw [norm_mul, norm_mul, RCLike.norm_conj, norm_eq_one_of_isUnitModulus hp.xi₅_unit,
      one_mul, RCLike.norm_conj, mul_pow, quadCoeffA_def]
    dsimp [s]
    ring
  have huv : u * star v = star (quadCoeffB p) * ν := by
    dsimp [u, v]
    rw [quadCoeffB_def]
    dsimp [s]
    change u * (starRingEnd ℂ) ((starRingEnd ℂ) p.ξ₅ * (starRingEnd ℂ) ν * s) =
      (starRingEnd ℂ) ((p.α₁ : ℂ) * p.ξ₄ * (M : ℂ) * (starRingEnd ℂ) p.ξ₅ * s) * ν
    simp only [map_mul, starRingEnd_self_apply, Complex.conj_ofReal, Complex.conj_natCast]
    dsimp [u]
    ring
  rw [hu_sq, hv_sq, huv, quadObjectiveNu_def]
  ring

/-- Equivalence between minimizing `innerProductUtilityNu p` and minimizing `quadObjectiveNu p`
over any set `S : Set ℂ`. -/
theorem isMinOn_innerProductUtilityNu_iff_quad {M N : ℕ} {p : LoSChannelParams M N}
    (hp : IsRegularLoSParams p) (S : Set ℂ) (νOpt : ℂ) :
    IsMinOn (innerProductUtilityNu p) S νOpt ↔ IsMinOn (quadObjectiveNu p) S νOpt := by
  simp only [IsMinOn, IsMinFilter, Filter.eventually_principal]
  refine forall₂_congr fun ν _ ↦ ?_
  have h1 : 0 ≤ innerProductUtilityNu p νOpt := norm_nonneg _
  have h2 : 0 ≤ innerProductUtilityNu p ν := norm_nonneg _
  have hsq :
      innerProductUtilityNu p νOpt ≤ innerProductUtilityNu p ν ↔
        innerProductUtilityNu p νOpt ^ 2 ≤ innerProductUtilityNu p ν ^ 2 :=
    (sq_le_sq₀ h1 h2).symm
  rw [hsq, innerProductUtilityNu_sq_eq hp νOpt, innerProductUtilityNu_sq_eq hp ν,
    add_le_add_iff_right]

private lemma quadObjectiveNu_eq_zero_of_quadCoeffA_eq_zero {M N : ℕ} (p : LoSChannelParams M N)
    (hA : quadCoeffA p = 0) (ν : ℂ) :
    quadObjectiveNu p ν = 0 := by
  rw [quadCoeffA_def, sq_eq_zero_iff, norm_eq_zero] at hA
  rw [quadObjectiveNu_def, quadCoeffA_def, quadCoeffB_def, hA]
  simp

/-- Completing the square when `quadCoeffA p ≠ 0`:
`quadCoeffA p * ‖ν - (-quadCoeffB p / quadCoeffA p)‖ ^ 2 =`
`quadObjectiveNu p ν + ‖quadCoeffB p‖ ^ 2 / quadCoeffA p`. -/
theorem quadCoeffA_mul_distSq_eq {M N : ℕ} (p : LoSChannelParams M N)
    (hA : quadCoeffA p ≠ 0) (ν : ℂ) :
    quadCoeffA p * ‖ν - (-quadCoeffB p / (quadCoeffA p : ℂ))‖ ^ 2 =
      quadObjectiveNu p ν + ‖quadCoeffB p‖ ^ 2 / quadCoeffA p := by
  have hA_pos : 0 < quadCoeffA p := lt_of_le_of_ne (quadCoeffA_nonneg p) (Ne.symm hA)
  have hAc_ne : (quadCoeffA p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA
  let c : ℂ := -quadCoeffB p / (quadCoeffA p : ℂ)
  have hsub : ν - c = ν + quadCoeffB p / (quadCoeffA p : ℂ) := by
    dsimp [c]
    ring
  rw [hsub, complex_norm_add_sq]
  have hnorm_div : ‖quadCoeffB p / (quadCoeffA p : ℂ)‖ ^ 2 =
      ‖quadCoeffB p‖ ^ 2 / quadCoeffA p ^ 2 := by
    rw [norm_div, Complex.norm_of_nonneg hA_pos.le, div_pow]
  have hcross :
      (ν * star (quadCoeffB p / (quadCoeffA p : ℂ))).re =
        (star (quadCoeffB p) * ν).re / quadCoeffA p := by
    have h1 : ν * star (quadCoeffB p / (quadCoeffA p : ℂ)) =
        (star (quadCoeffB p) * ν) * ((quadCoeffA p)⁻¹ : ℝ) := by
      simp only [star_div₀, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_inv]
      ring
    rw [h1, Complex.re_mul_ofReal, div_eq_mul_inv]
  rw [hnorm_div, hcross, quadObjectiveNu_def]
  field_simp
  ring

/-- Minimizing the squared distance to `-quadCoeffB p / quadCoeffA p` over `S` implies minimizing
`quadObjectiveNu p` over `S`. -/
theorem isMinOn_quadObjectiveNu_of_distSq {M N : ℕ} (p : LoSChannelParams M N)
    (S : Set ℂ) (νOpt : ℂ)
    (hmin : IsMinOn (fun ν ↦ ‖ν - (-quadCoeffB p / (quadCoeffA p : ℂ))‖ ^ 2) S νOpt) :
    IsMinOn (quadObjectiveNu p) S νOpt := by
  by_cases hA : quadCoeffA p = 0
  · intro ν _
    simp only [Set.mem_ofPred_eq]
    rw [quadObjectiveNu_eq_zero_of_quadCoeffA_eq_zero p hA νOpt,
      quadObjectiveNu_eq_zero_of_quadCoeffA_eq_zero p hA ν]
  · have hA_pos : 0 < quadCoeffA p := lt_of_le_of_ne (quadCoeffA_nonneg p) (Ne.symm hA)
    intro ν hν
    have hdist :
        ‖νOpt - (-quadCoeffB p / (quadCoeffA p : ℂ))‖ ^ 2 ≤
          ‖ν - (-quadCoeffB p / (quadCoeffA p : ℂ))‖ ^ 2 :=
      hmin hν
    have hmul :
        quadCoeffA p * ‖νOpt - (-quadCoeffB p / (quadCoeffA p : ℂ))‖ ^ 2 ≤
          quadCoeffA p * ‖ν - (-quadCoeffB p / (quadCoeffA p : ℂ))‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hdist hA_pos.le
    rw [quadCoeffA_mul_distSq_eq p hA νOpt, quadCoeffA_mul_distSq_eq p hA ν] at hmul
    exact le_of_add_le_add_right hmul

end QuadraticReformulation

section ClosedFormCandidates

/-- First closed-form candidate `ν₁ = -b / a`. -/
def paperCandidate1 {M N : ℕ} (p : LoSChannelParams M N) (_P _σSq _η : ℝ) : ℂ :=
  -quadCoeffB p / (quadCoeffA p : ℂ)

/-- Second closed-form candidate `ν₂` at the first intersection of the outer disk circle and
the SNR circle. -/
def paperCandidate2 {M N : ℕ} (p : LoSChannelParams M N) (P σSq η : ℝ) : ℂ :=
  let R₁ : ℝ := (N : ℝ) * p.α₂ * p.α₃
  R₁ * Complex.exp (↑((p.h₁ * star p.ξ₂).arg +
    Real.arccos ((η * σSq / P - R₁ ^ 2 - ‖p.h₁‖ ^ 2) / (2 * R₁ * ‖p.h₁‖))) * Complex.I)

/-- Third closed-form candidate `ν₃` at the second intersection of the outer disk circle and
the SNR circle. -/
def paperCandidate3 {M N : ℕ} (p : LoSChannelParams M N) (P σSq η : ℝ) : ℂ :=
  let R₁ : ℝ := (N : ℝ) * p.α₂ * p.α₃
  R₁ * Complex.exp (↑((p.h₁ * star p.ξ₂).arg -
    Real.arccos ((η * σSq / P - R₁ ^ 2 - ‖p.h₁‖ ^ 2) / (2 * R₁ * ‖p.h₁‖))) * Complex.I)

/-- Fourth closed-form candidate `ν₄` on the SNR circle along the ray from `-h₁ ξ₂*` toward
`-b / a`. -/
def paperCandidate4 {M N : ℕ} (p : LoSChannelParams M N) (P σSq η : ℝ) : ℂ :=
  Real.sqrt σSq * Real.sqrt (η / P) *
    Complex.exp (↑(-quadCoeffB p / (quadCoeffA p : ℂ) + p.h₁ * star p.ξ₂).arg * Complex.I) -
    p.h₁ * star p.ξ₂

/-- Fifth closed-form candidate `ν₅` on the SNR circle opposite to `-b / a` across `-h₁ ξ₂*`. -/
def paperCandidate5 {M N : ℕ} (p : LoSChannelParams M N) (P σSq η : ℝ) : ℂ :=
  -Real.sqrt σSq * Real.sqrt (η / P) *
    Complex.exp (↑(-quadCoeffB p / (quadCoeffA p : ℂ) + p.h₁ * star p.ξ₂).arg * Complex.I) -
    p.h₁ * star p.ξ₂

/-- Sixth closed-form candidate `ν₆` on the outer circle `‖ν‖ = N α₂ α₃` in the direction of
`-b / a`. -/
def paperCandidate6 {M N : ℕ} (p : LoSChannelParams M N) (_P _σSq _η : ℝ) : ℂ :=
  ((N : ℝ) * p.α₂ * p.α₃) *
    Complex.exp (↑(-quadCoeffB p / (quadCoeffA p : ℂ)).arg * Complex.I)

/-- Seventh closed-form candidate `ν₇` on the outer circle `‖ν‖ = N α₂ α₃` opposite to
`-b / a`. -/
def paperCandidate7 {M N : ℕ} (p : LoSChannelParams M N) (_P _σSq _η : ℝ) : ℂ :=
  -((N : ℝ) * p.α₂ * p.α₃) *
    Complex.exp (↑(-quadCoeffB p / (quadCoeffA p : ℂ)).arg * Complex.I)

/-- Finite set `{ν₁, ..., ν₇}` of all seven closed-form geometric candidate points. -/
def paperCandidateFinset {M N : ℕ} (p : LoSChannelParams M N) (P σSq η : ℝ) : Finset ℂ :=
  {paperCandidate1 p P σSq η, paperCandidate2 p P σSq η, paperCandidate3 p P σSq η,
   paperCandidate4 p P σSq η, paperCandidate5 p P σSq η, paperCandidate6 p P σSq η,
   paperCandidate7 p P σSq η}

/-- Definitional unfolding of `paperCandidateFinset`. -/
theorem paperCandidateFinset_def {M N : ℕ} (p : LoSChannelParams M N) (P σSq η : ℝ) :
    paperCandidateFinset p P σSq η =
      {paperCandidate1 p P σSq η, paperCandidate2 p P σSq η, paperCandidate3 p P σSq η,
       paperCandidate4 p P σSq η, paperCandidate5 p P σSq η, paperCandidate6 p P σSq η,
       paperCandidate7 p P σSq η} :=
  rfl

/-- Exact equality between `paperCandidateFinset p P σSq η` and `geomCandidateSet` with center
`-b / a`, inner disk center `-h₁ ξ₂*`, outer radius `N α₂ α₃`, and inner radius
`Real.sqrt (η * σSq / P)`. -/
theorem paperCandidateFinset_eq_geomCandidateSet {M N : ℕ} {p : LoSChannelParams M N}
    (hp : IsRegularLoSParams p) {P σSq η : ℝ} (hP : 0 < P) (hσ : 0 < σSq) (hη : 0 ≤ η) :
    paperCandidateFinset p P σSq η =
      geomCandidateSet (-quadCoeffB p / (quadCoeffA p : ℂ)) (-p.h₁ * star p.ξ₂)
        ((N : ℝ) * p.α₂ * p.α₃) (Real.sqrt (η * σSq / P)) := by
  let c : ℂ := -quadCoeffB p / (quadCoeffA p : ℂ)
  let z₀ : ℂ := -p.h₁ * star p.ξ₂
  let R₁ : ℝ := (N : ℝ) * p.α₂ * p.α₃
  let R₂ : ℝ := Real.sqrt (η * σSq / P)
  have hz₀_neg : -z₀ = p.h₁ * star p.ξ₂ := by
    dsimp [z₀]
    ring
  have hz₀_norm : ‖z₀‖ = ‖p.h₁‖ := by
    dsimp [z₀]
    rw [norm_mul, norm_neg, RCLike.norm_conj, norm_eq_one_of_isUnitModulus hp.xi₂_unit, mul_one]
  have hR₂_sq : R₂ ^ 2 = η * σSq / P := Real.sq_sqrt (by positivity)
  have hR₂_eq : Real.sqrt σSq * Real.sqrt (η / P) = R₂ := by
    dsimp [R₂]
    rw [← Real.sqrt_mul hσ.le (η / P)]
    congr 1
    ring
  have hc_sub : c - z₀ = c + p.h₁ * star p.ξ₂ := by
    dsimp [z₀]
    ring
  have h1 : paperCandidate1 p P σSq η = geomCand1 c z₀ R₁ R₂ := by
    rw [geomCand1_def]
    rfl
  have h2 : paperCandidate2 p P σSq η = geomCand2 c z₀ R₁ R₂ := by
    rw [geomCand2_def, hz₀_neg, hz₀_norm, hR₂_sq]
    rfl
  have h3 : paperCandidate3 p P σSq η = geomCand3 c z₀ R₁ R₂ := by
    rw [geomCand3_def, hz₀_neg, hz₀_norm, hR₂_sq]
    rfl
  have h4 : paperCandidate4 p P σSq η = geomCand4 c z₀ R₁ R₂ := by
    rw [geomCand4_def, hc_sub, ← hR₂_eq]
    dsimp [paperCandidate4, z₀, c]
    push_cast
    ring
  have h5 : paperCandidate5 p P σSq η = geomCand5 c z₀ R₁ R₂ := by
    rw [geomCand5_def, hc_sub, ← hR₂_eq]
    dsimp [paperCandidate5, z₀, c]
    push_cast
    ring
  have h6 : paperCandidate6 p P σSq η = geomCand6 c z₀ R₁ R₂ := by
    rw [geomCand6_def]
    dsimp [paperCandidate6, R₁, c]
    push_cast
    rfl
  have h7 : paperCandidate7 p P σSq η = geomCand7 c z₀ R₁ R₂ := by
    rw [geomCand7_def]
    dsimp [paperCandidate7, R₁, c]
    push_cast
    rfl
  rw [paperCandidateFinset_def, geomCandidateSet_def, h1, h2, h3, h4, h5, h6, h7]

end ClosedFormCandidates

section AlgorithmAndOptimality

/-- Feasibility-filtered finite candidate set `S = {ν ∈ paperCandidateFinset | ν ∈ V}` constructed
by Algorithm 1. -/
def feasibleCandidateFinset {M N : ℕ} (p : LoSChannelParams M N) (P σSq η : ℝ) : Finset ℂ :=
  by
    classical
    exact (paperCandidateFinset p P σSq η).filter
      (fun ν ↦ (P / σSq) * ‖p.h₁ + p.ξ₂ * ν‖ ^ 2 ≥ η ∧ ‖ν‖ ≤ (N : ℝ) * p.α₂ * p.α₃)

/-- Membership characterization for `feasibleCandidateFinset`. -/
@[simp, grind =]
theorem mem_feasibleCandidateFinset_iff {M N : ℕ} (p : LoSChannelParams M N) (P σSq η : ℝ)
    (ν : ℂ) :
    ν ∈ feasibleCandidateFinset p P σSq η ↔
      ν ∈ paperCandidateFinset p P σSq η ∧ ν ∈ nuFeasibleSet p P σSq η := by
  classical
  rw [feasibleCandidateFinset, Finset.mem_filter, mem_nuFeasibleSet_iff]

/-- Existence of a feasible geometric candidate minimizing `innerProductUtilityNu p` over the
entire continuous feasible region `nuFeasibleSet p P σSq η`. -/
theorem exists_paperCandidate_isMinOn {M N : ℕ} {p : LoSChannelParams M N}
    (hp : IsRegularLoSParams p) {P σSq η : ℝ} (hP : 0 < P) (hσ : 0 < σSq) (hη : 0 ≤ η)
    (hne : (nuFeasibleSet p P σSq η).Nonempty) :
    ∃ νOpt ∈ feasibleCandidateFinset p P σSq η,
      IsMinOn (innerProductUtilityNu p) (nuFeasibleSet p P σSq η) νOpt := by
  let c : ℂ := -quadCoeffB p / (quadCoeffA p : ℂ)
  let z₀ : ℂ := -p.h₁ * star p.ξ₂
  let R₁ : ℝ := (N : ℝ) * p.α₂ * p.α₃
  let R₂ : ℝ := Real.sqrt (η * σSq / P)
  have hR₁ : 0 ≤ R₁ := by
    have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    exact mul_nonneg (mul_nonneg hN hp.alpha₂_nonneg) hp.alpha₃_nonneg
  have hR₂ : 0 ≤ R₂ := Real.sqrt_nonneg _
  have hV_eq : nuFeasibleSet p P σSq η = annularLuneSet z₀ R₁ R₂ :=
    nuFeasibleSet_eq_annularLuneSet hp hP hσ hη
  have hne' : (annularLuneSet z₀ R₁ R₂).Nonempty := hV_eq ▸ hne
  obtain ⟨νOpt, hcand, hmem, hmin_dist⟩ := exists_geomCand_isMinOn c z₀ hR₁ hR₂ hne'
  rw [← hV_eq] at hmem hmin_dist
  rw [← paperCandidateFinset_eq_geomCandidateSet hp hP hσ hη] at hcand
  refine ⟨νOpt, (mem_feasibleCandidateFinset_iff p P σSq η νOpt).2 ⟨hcand, hmem⟩, ?_⟩
  rw [isMinOn_innerProductUtilityNu_iff_quad hp]
  exact isMinOn_quadObjectiveNu_of_distSq p (nuFeasibleSet p P σSq η) νOpt hmin_dist

/-- Whenever `nuFeasibleSet p P σSq η` is nonempty, `feasibleCandidateFinset p P σSq η` is
nonempty. -/
theorem feasibleCandidateFinset_nonempty {M N : ℕ} {p : LoSChannelParams M N}
    (hp : IsRegularLoSParams p) {P σSq η : ℝ} (hP : 0 < P) (hσ : 0 < σSq) (hη : 0 ≤ η)
    (hne : (nuFeasibleSet p P σSq η).Nonempty) :
    (feasibleCandidateFinset p P σSq η).Nonempty := by
  obtain ⟨νOpt, hmem, _⟩ := exists_paperCandidate_isMinOn hp hP hσ hη hne
  exact ⟨νOpt, hmem⟩

/-- Minimizing `innerProductUtilityNu p` over the finite set `feasibleCandidateFinset p P σSq η`
is equivalent to globally minimizing `innerProductUtilityNu p` over the entire continuous feasible
region `nuFeasibleSet p P σSq η`. -/
theorem isMinOn_feasibleCandidateFinset_iff {M N : ℕ} {p : LoSChannelParams M N}
    (hp : IsRegularLoSParams p) {P σSq η : ℝ} (hP : 0 < P) (hσ : 0 < σSq) (hη : 0 ≤ η)
    {νOpt : ℂ} (hνOpt : νOpt ∈ feasibleCandidateFinset p P σSq η) :
    IsMinOn (innerProductUtilityNu p) (feasibleCandidateFinset p P σSq η : Set ℂ) νOpt ↔
      IsMinOn (innerProductUtilityNu p) (nuFeasibleSet p P σSq η) νOpt := by
  have hsub : (feasibleCandidateFinset p P σSq η : Set ℂ) ⊆ nuFeasibleSet p P σSq η := by
    intro ν hν
    exact ((mem_feasibleCandidateFinset_iff p P σSq η ν).1 hν).2
  constructor
  · intro hmin_fin
    have hne : (nuFeasibleSet p P σSq η).Nonempty := ⟨νOpt, hsub hνOpt⟩
    obtain ⟨νStar, hνStar_fin, hνStar_min⟩ := exists_paperCandidate_isMinOn hp hP hσ hη hne
    have hle1 : innerProductUtilityNu p νOpt ≤ innerProductUtilityNu p νStar :=
      hmin_fin hνStar_fin
    intro ν hν
    exact le_trans hle1 (hνStar_min hν)
  · intro hmin_all ν hν
    exact hmin_all (hsub hν)

/-- Closed-form reflected-channel value `ν_opt` selected by Algorithm 1 as a minimizer of
`innerProductUtilityNu p` over `feasibleCandidateFinset p P σSq η`. -/
def algorithm1Nu {M N : ℕ} (p : LoSChannelParams M N) (P σSq η : ℝ) : ℂ :=
  if hne : (feasibleCandidateFinset p P σSq η).Nonempty then
    Classical.choose (Finset.exists_min_image (feasibleCandidateFinset p P σSq η)
      (innerProductUtilityNu p) hne)
  else
    0

/-- Closed-form IS phase-shift vector `θ_opt = synthesizePhaseShift p (algorithm1Nu p P σSq η)`
returned by Algorithm 1. -/
def algorithm1PhaseShift {M N : ℕ} (p : LoSChannelParams M N) (P σSq η : ℝ) : Fin N → ℂ :=
  synthesizePhaseShift p (algorithm1Nu p P σSq η)

/-- Global optimality of `algorithm1Nu p P σSq η` over `nuFeasibleSet p P σSq η` whenever the
feasible region is nonempty. -/
theorem algorithm1_nu_optimal {M N : ℕ} {p : LoSChannelParams M N}
    (hp : IsRegularLoSParams p) {P σSq η : ℝ} (hP : 0 < P) (hσ : 0 < σSq) (hη : 0 ≤ η)
    (hne : (nuFeasibleSet p P σSq η).Nonempty) :
    algorithm1Nu p P σSq η ∈ nuFeasibleSet p P σSq η ∧
      IsMinOn (innerProductUtilityNu p) (nuFeasibleSet p P σSq η) (algorithm1Nu p P σSq η) := by
  have hne_fin : (feasibleCandidateFinset p P σSq η).Nonempty :=
    feasibleCandidateFinset_nonempty hp hP hσ hη hne
  have hspec := Classical.choose_spec
    (Finset.exists_min_image (feasibleCandidateFinset p P σSq η)
      (innerProductUtilityNu p) hne_fin)
  have hEq : algorithm1Nu p P σSq η =
      Classical.choose (Finset.exists_min_image (feasibleCandidateFinset p P σSq η)
        (innerProductUtilityNu p) hne_fin) := by
    simp [algorithm1Nu, hne_fin]
  rw [hEq]
  have hmem :
      Classical.choose (Finset.exists_min_image (feasibleCandidateFinset p P σSq η)
        (innerProductUtilityNu p) hne_fin) ∈ feasibleCandidateFinset p P σSq η :=
    hspec.1
  refine ⟨((mem_feasibleCandidateFinset_iff p P σSq η _).1 hmem).2, ?_⟩
  rw [← isMinOn_feasibleCandidateFinset_iff hp hP hσ hη hmem]
  intro ν hν
  exact hspec.2 ν hν

/-- End-to-end global optimality of Algorithm 1 (`algorithm1PhaseShift p P σSq η`) for `N ≥ 2`:
whenever at least one feasible phase-shift configuration exists, `algorithm1PhaseShift` is
feasible (`IsUnitModulus` and `commSNR ≥ η`) and globally minimizes `innerProductUtility` over all
feasible phase-shift configurations. -/
theorem algorithm1_phaseShift_optimal {M N : ℕ} (hN : 2 ≤ N)
    {p : LoSChannelParams M N} (hp : IsRegularLoSParams p) {P σSq η : ℝ}
    (hP : 0 < P) (hσ : 0 < σSq) (hη : 0 ≤ η)
    (hfeas : ∃ θ : Fin N → ℂ, IsFeasiblePhaseShift P σSq η p.h₁ p.h₂ p.h₃ θ) :
    IsFeasiblePhaseShift P σSq η p.h₁ p.h₂ p.h₃ (algorithm1PhaseShift p P σSq η) ∧
      IsMinOn (innerProductUtility p.h₄ p.H₅ p.h₃ p.ξR p.ψ₄AoA)
        {θ | IsFeasiblePhaseShift P σSq η p.h₁ p.h₂ p.h₃ θ}
        (algorithm1PhaseShift p P σSq η) := by
  obtain ⟨θ₀, hθ₀⟩ := hfeas
  have hne : (nuFeasibleSet p P σSq η).Nonempty :=
    ⟨reflectedChannelVar p θ₀, reflectedChannelVar_mem_nuFeasibleSet hp hθ₀⟩
  obtain ⟨hν_mem, hν_min⟩ := algorithm1_nu_optimal hp hP hσ hη hne
  have hθOpt : IsFeasiblePhaseShift P σSq η p.h₁ p.h₂ p.h₃ (algorithm1PhaseShift p P σSq η) :=
    synthesizePhaseShift_isFeasible hN hp hν_mem
  refine ⟨hθOpt, ?_⟩
  rw [isMinOn_innerProductUtility_iff_nu hN hp hθOpt]
  have hν_norm : ‖algorithm1Nu p P σSq η‖ ≤ (N : ℝ) * p.α₂ * p.α₃ :=
    (mem_nuFeasibleSet_iff p P σSq η _).1 hν_mem |>.2
  rw [algorithm1PhaseShift, reflectedChannelVar_synthesizePhaseShift hN hp hν_norm]
  exact hν_min

end AlgorithmAndOptimality

end Papers.arxiv_2501_15536
