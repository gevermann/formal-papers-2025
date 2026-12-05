module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Y. Alfakih, "A note on Global
   Positioning System (GPS) and Euclidean distance matrices", arXiv:2507.04358 (v1),
   https://arxiv.org/abs/2507.04358. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_04358.Defs
public import Papers.arxiv_2507_04358.EuclideanDistanceMatrix
public import Papers.arxiv_2507_04358.FourSatellites
public import Papers.arxiv_2507_04358.MultiSatelliteReduction
public import Papers.arxiv_2507_04358.FiveOrMoreSatellites
public import Papers.arxiv_2507_04358.ReceiverPosition

/-!
# GPS Localization and Euclidean Distance Matrices (`arXiv:2507.04358v1`)

This module exports the complete formalization of A. Y. Alfakih,
*"A Note on Global Positioning System (GPS) and Euclidean Distance Matrices"*
(`arXiv:2507.04358v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Given `n` satellite positions `p : Fin n → EuclideanSpace ℝ (Fin r)` affinely spanning `ℝ^r`
(origin-centered at their centroid, with `r = 3` for physical GPS) and measured squared
pseudoranges `dm : EuclideanSpace ℝ (Fin n)`, the GPS localization problem minimizes `‖y - dm‖²`
over self-consistent vectors `y` for which `augmentedEDM D y` remains a Euclidean distance matrix
(EDM) of embedding dimension `r`, and then recovers the receiver coordinates
`q : EuclideanSpace ℝ (Fin r)`.

## Module overview

- `Papers.«arxiv-2507.04358».Defs`: core EDM, Gram, Helmert, Gale, `κ_n`, and optimization
  definitions together with definitional and `@[simp]` coordinate APIs.
- `Papers.«arxiv-2507.04358».EuclideanDistanceMatrix`: Sections 1–2 and general-`n` Section 3
  (Schoenberg–Young–Householder Helmert and bordered EDM characterizations, double centering,
  Moore–Penrose identities, Gale space dimension and duality, general Helmert-bordered reduction,
  and equivalence with unconstrained nonlinear least squares).
- `Papers.«arxiv-2507.04358».FourSatellites`: Section 3.1 (`n = 4, r = 3` Schur-complement
  trichotomy, constant clock-bias recovery `δ = (1 / 4) κ_4(dm)`, spectral QCQP reduction, KKT
  and LICQ calculus, secular root trichotomy for `g(λ)`, unique global optimality, and joint
  non-vacuity witness).
- `Papers.«arxiv-2507.04358».MultiSatelliteReduction`: Section 4.1–4.2 (projected Gram eigenbasis
  congruence `[W  U]`, Gale-and-`κ_n` characterization, column-space parameterization, and
  equivalences with the unconstrained quartic, nonlinear least-squares, and QCQP formulations).
- `Papers.«arxiv-2507.04358».FiveOrMoreSatellites`: Section 4.3–4.4 (`n ≥ 5, r = 3` spectral
  basis of `Pᵀ P`, eigenvalue reciprocity with `B†`, KKT and global completion-of-squares
  identities, secular root trichotomy for `f(λ)`, unique global optimality, five-satellite
  `κ_5(dm) = 0` Gale counterexample, and joint non-vacuity witness).
- `Papers.«arxiv-2507.04358».ReceiverPosition`: Section 5 (augmented `(n + 1) × (n + 1)` Gram
  and EDM identities, fundamental receiver equation `2 P q = ‖q‖² e + b - y*`, column-space
  condition `(*)`, closed-form recovery `q = (1 / 2) (Pᵀ P)⁻¹ Pᵀ (b - y*)`, norm consistency,
  exact distance reconstruction, and concrete 3D `n = 4` and `n = 5` benchmarks).

## Main declarations

- `Papers.«arxiv-2507.04358».isOptimalGPS_self_iff_isSelfConsistent`: self-consistency of `dm` is
  equivalent to `dm` itself solving `IsOptimalGPS (distMatrix p) r dm`.
- `Papers.«arxiv-2507.04358».eq_self_of_isOptimalGPS_of_isSelfConsistent`: any global optimal
  solution of `IsOptimalGPS D r dm` coincides with `dm` whenever `dm` is self-consistent.
- `Papers.«arxiv-2507.04358».isOptimalNLP_receiverPos_optimalY5_of_secularF_eq_zero`: end-to-end
  multi-satellite (`n ≥ 5, r = 3`) receiver optimality and strict uniqueness connecting
  `optimalY5` at a secular root `lamStar < ν 2` with `receiverPos` and `IsOptimalNLP`.

## Source correspondence

Formalizes Sections 1–5 (`\label{defD}` through `\label{feq2}`) of
`gps.tex` (`arXiv:2507.04358v1`); see each submodule header and
`Papers/arxiv-2507.04358/README.md` for the detailed theorem-by-theorem mapping.
-/

public section

namespace Papers.arxiv_2507_04358

/-- A squared-pseudorange vector `dm` is already a global optimal solution to `IsOptimalGPS D r dm`
if and only if `dm` is self-consistent for `(D, r)`. -/
theorem isOptimalGPS_self_iff_isSelfConsistent {n r : ℕ}
    (D : Matrix (Fin n) (Fin n) ℝ) (dm : EuclideanSpace ℝ (Fin n)) :
    IsOptimalGPS D r dm dm ↔ IsSelfConsistent D r dm := by
  rw [isOptimalGPS_iff]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun y _ ↦ ?_⟩⟩
  rw [gpsObjective_def, gpsObjective_def, sub_self, norm_zero, zero_pow two_ne_zero]
  exact sq_nonneg ‖y - dm‖

/-- Whenever `dm` is self-consistent for `(D, r)`, every global optimal solution `yStar` of
`IsOptimalGPS D r dm` equals `dm`. -/
theorem eq_self_of_isOptimalGPS_of_isSelfConsistent {n r : ℕ}
    {D : Matrix (Fin n) (Fin n) ℝ} {dm yStar : EuclideanSpace ℝ (Fin n)}
    (hdm : IsSelfConsistent D r dm) (hopt : IsOptimalGPS D r dm yStar) :
    yStar = dm := by
  have hle : gpsObjective dm yStar ≤ gpsObjective dm dm :=
    (isOptimalGPS_iff.mp hopt).2 dm hdm
  rw [gpsObjective_def, gpsObjective_def, sub_self, norm_zero, zero_pow two_ne_zero] at hle
  have h0 : ‖yStar - dm‖ = 0 := by nlinarith [norm_nonneg (yStar - dm)]
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

/-- **End-to-end multi-satellite receiver optimality and strict uniqueness (`r = 3`).** Under
`IsCenteredSpanningConfig p`, an ordered spectral basis `(S', ν)` of `Pᵀ P`, and a secular root
`lamStar < ν 2` of `secularF`, `receiverPos` applied to `optimalY5` is the strictly unique global
minimizer of `nlpObjective p dm`. -/
theorem isOptimalNLP_receiverPos_optimalY5_of_secularF_eq_zero {n : ℕ}
    {p : Fin n → EuclideanSpace ℝ (Fin 3)} (hp : IsCenteredSpanningConfig p)
    {S' : Matrix (Fin 3) (Fin 3) ℝ} {ν : Fin 3 → ℝ}
    (hSpec : IsGramSpectralBasis3 (configMatrix p) S' ν)
    (dm : EuclideanSpace ℝ (Fin n)) {lamStar : ℝ} (hlam : lamStar < ν 2)
    (hroot :
      secularF (gramMatrix p) ν (secularW (configMatrix p) (gramMatrix p) S' dm) dm lamStar = 0) :
    let yStar := optimalY5 (configMatrix p) (gramMatrix p) dm lamStar
    let qStar := receiverPos (configMatrix p) (gramMatrix p) yStar
    IsOptimalNLP p dm qStar ∧
      ∀ q : EuclideanSpace ℝ (Fin 3),
        q ≠ qStar → nlpObjective p dm qStar < nlpObjective p dm q := by
  intro yStar qStar
  obtain ⟨hopt, huniq⟩ := isOptimalGPS_optimalY5_of_secularF_eq_zero hp hSpec dm hlam hroot
  have hstrict : ∀ y : EuclideanSpace ℝ (Fin n),
      IsSelfConsistent (distMatrix p) 3 y → y ≠ yStar →
        gpsObjective dm yStar < gpsObjective dm y := by
    intro y hy hne
    have hle : gpsObjective dm yStar ≤ gpsObjective dm y := (isOptimalGPS_iff.mp hopt).2 y hy
    refine lt_of_le_of_ne hle fun heq ↦ hne (huniq y ?_)
    rw [isOptimalGPS_iff]
    refine ⟨hy, fun y' hy' ↦ ?_⟩
    rw [← heq]
    exact (isOptimalGPS_iff.mp hopt).2 y' hy'
  exact ⟨isOptimalNLP_receiverPos_of_isOptimalGPS hp hopt,
    fun _ hne ↦ nlpObjective_receiverPos_lt_of_unique_isOptimalGPS hp hopt hstrict hne⟩

end Papers.arxiv_2507_04358
