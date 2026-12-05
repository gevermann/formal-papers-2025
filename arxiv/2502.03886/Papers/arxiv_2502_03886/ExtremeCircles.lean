module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vladislav A. Yastrebov and Camille Noûs, "Adaptive Cross Approximation with a Geometrical Pivot
Choice: ACA-GP Method", arXiv:2502.03886 (v1, 2025-02-06), https://arxiv.org/abs/2502.03886.
Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements,
algorithms, and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Circumcenter
public import Mathlib.Geometry.Euclidean.Sphere.OrthRadius

/-!
# Central Subsets and Planar Extreme Circles for ACA-GP

This module formalizes the geometric constructions of Section 2.4 of Vladislav A. Yastrebov and
Camille Noûs, *Adaptive Cross Approximation with a Geometrical Pivot Choice: ACA-GP Method*
(`arXiv:2502.03886v1`):

1. **Central subsets and multiplicative radius expansion**: the closed-ball index filter
   `centralSubset` around a first pivot `i₁` and the `1.1`-multiplicative radius
   expansion procedure (`centralExpansionSteps`,
   `selectCentralSubsetRadius`, `selectCentralSubset`), together
   with unconditional termination, cardinality, monotonicity, and stopping-step minimality theorems.
2. **Closed-form point-to-sphere distance**:
   `infDist_sphere_eq_abs_dist_sub_radius`, expressing
   `Metric.infDist y (s : Set V)` as `|dist y s.center - s.radius|` for any sphere of nonnegative
   radius in a nontrivial real normed space.
3. **Planar extreme circle and conjugate orthogonal circles**: the circumscribed circle
   `extremeCircle2` passing through three affinely independent points in `ℝ²`, the
   four-condition orthogonality and orientation predicate
   `IsConjugateOrthogonalCircle`, the 2D quarter-turn operator
   `perpVec2D`, the canonical constructor
   `conjugateOrthogonalCircle`, center-distance `√2 * r`, uniqueness away from the
   diameter locus, Thales's right-angle diameter criterion, the two-sphere dichotomy on the diameter
   locus, the named rank-2 and rank-3 extreme circles with role-exchange identities, and concrete
   non-degenerate planar witnesses.

## Main declarations

- `centralSubset`: indices within relative distance `ε_r * diamX` of `x i₁`.
- `centralExpansionSteps`, `selectCentralSubsetRadius`,
  `selectCentralSubset`: multiplicative `11 / 10` radius expansion for central
  subset selection, with `le_card_selectCentralSubset`,
  `le_card_selectCentralSubset_add_offset`,
  `le_selectCentralSubsetRadius`, and
  `card_lt_of_lt_centralExpansionSteps`.
- `infDist_sphere_eq_abs_dist_sub_radius`: closed-form formula
  `Metric.infDist y (s : Set V) = |dist y s.center - s.radius|`.
- `perpVec2D`: planar quarter-turn rotation `(v₀, v₁) ↦ (-v₁, v₀)` and
  `eq_smul_perpVec2D_of_inner_eq_zero`.
- `extremeCircle2`, `IsConjugateOrthogonalCircle`,
  `conjugateOrthogonalCircle`: the planar extreme circle `𝒞₂` and its conjugate
  orthogonal circle `𝒞₂^⊥`, together with
  `isConjugateOrthogonalCircle_conjugateOrthogonalCircle`,
  `dist_centers_of_isConjugateOrthogonalCircle`,
  `eq_conjugateOrthogonalCircle_of_inner_perpVec2D_ne_zero`,
  `inner_perpVec2D_ne_zero_iff_not_isDiameter`,
  `extremeCircle2_not_isDiameter_iff_inner_ne_zero`,
  `existsUnique_isConjugateOrthogonalCircle_extremeCircle2`, and
  `isConjugateOrthogonalCircle_iff_or_of_isDiameter`.
- `rank2MinExtremeCircle`, `rank2MaxExtremeCircle`,
  `rank3MaxExtremeCircle`, `rank3MinExtremeCircle`,
  `rank3RowConjugateCircle`: named rank-2 and rank-3 extreme circles and their
  role-exchange identities `rank3MaxExtremeCircle_eq_rank2MinExtremeCircle` and
  `rank3MinExtremeCircle_eq_rank2MaxExtremeCircle`.

## Source correspondence

- `\label{sec:central_subsets}`, `\label{eq:central_subsets}` (`arxiv_article.tex`, lines 392–406):
  `centralSubset`, `pivot_mem_centralSubset`,
  `centralSubset_mono`, `centralSubset_eq_univ`.
- `\label{alg:central_subset}` (`arxiv_article.tex`, Algorithm 2, lines 407–423):
  `centralExpansionSteps`, `selectCentralSubsetRadius`,
  `selectCentralSubset`, `le_card_selectCentralSubset`,
  `le_card_selectCentralSubset_add_offset`,
  `le_selectCentralSubsetRadius`,
  `selectCentralSubsetRadius_eq_pow_mul`,
  `card_lt_of_lt_centralExpansionSteps`.
- `\label{alg:rank2_selection}`, `\label{alg:rank3_selection}` (`arxiv_article.tex`, lines 432–460,
  477–525): `infDist_sphere_eq_abs_dist_sub_radius`,
  `extremeCircle2`, `IsConjugateOrthogonalCircle`,
  `conjugateOrthogonalCircle`,
  `existsUnique_isConjugateOrthogonalCircle_extremeCircle2`,
  `isConjugateOrthogonalCircle_iff_or_of_isDiameter`,
  `rank2MinExtremeCircle`, `rank2MaxExtremeCircle`,
  `rank3MaxExtremeCircle`, `rank3MinExtremeCircle`,
  `rank3RowConjugateCircle`,
  `rank3MaxExtremeCircle_eq_rank2MinExtremeCircle`,
  `rank3MinExtremeCircle_eq_rank2MaxExtremeCircle`,
  `isConjugateOrthogonalCircle_rank3RowConjugateCircle`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2502_03886

open Matrix EuclideanGeometry

noncomputable section

open scoped InnerProductSpace


/-! ### Central subsets and multiplicative radius expansion -/

section CentralSubsets

variable {N : Type*} [Fintype N] {d : ℕ}

/-- The central subset of a finite point cloud `x : N → EuclideanSpace ℝ (Fin d)` around a
reference pivot index `i₁ : N` at relative radius fraction `ε_r` with respect to a cloud diameter
bound `diamX`, consisting of all indices `i` satisfying `‖x i - x i₁‖ ≤ ε_r * diamX`. -/
def centralSubset (x : N → EuclideanSpace ℝ (Fin d)) (i₁ : N) (diamX ε_r : ℝ) : Finset N :=
  Finset.univ.filter (fun i ↦ ‖x i - x i₁‖ ≤ ε_r * diamX)

theorem centralSubset_def (x : N → EuclideanSpace ℝ (Fin d)) (i₁ : N) (diamX ε_r : ℝ) :
    centralSubset x i₁ diamX ε_r = Finset.univ.filter (fun i ↦ ‖x i - x i₁‖ ≤ ε_r * diamX) :=
  rfl

@[simp, grind =]
theorem mem_centralSubset_iff {x : N → EuclideanSpace ℝ (Fin d)} {i₁ : N} {diamX ε_r : ℝ}
    {i : N} :
    i ∈ centralSubset x i₁ diamX ε_r ↔ ‖x i - x i₁‖ ≤ ε_r * diamX := by
  simp [centralSubset]

/-- The reference pivot `i₁` belongs to `centralSubset x i₁ diamX ε_r` whenever `0 ≤ ε_r` and
`0 ≤ diamX`. -/
theorem pivot_mem_centralSubset {x : N → EuclideanSpace ℝ (Fin d)} {i₁ : N} {diamX ε_r : ℝ}
    (hε : 0 ≤ ε_r) (hdiam : 0 ≤ diamX) :
    i₁ ∈ centralSubset x i₁ diamX ε_r := by
  rw [mem_centralSubset_iff, sub_self, norm_zero]
  exact mul_nonneg hε hdiam

/-- The central subset grows monotonically with the relative radius parameter when `0 ≤ diamX`. -/
theorem centralSubset_mono {x : N → EuclideanSpace ℝ (Fin d)} {i₁ : N} {diamX ε₁ ε₂ : ℝ}
    (hdiam : 0 ≤ diamX) (hε : ε₁ ≤ ε₂) :
    centralSubset x i₁ diamX ε₁ ⊆ centralSubset x i₁ diamX ε₂ := by
  intro i hi
  rw [mem_centralSubset_iff] at hi ⊢
  exact hi.trans (mul_le_mul_of_nonneg_right hε hdiam)

/-- When `1 ≤ ε_r`, `0 ≤ diamX`, and every point of the cloud lies within distance `diamX` of the
pivot `x i₁`, the central subset equals the entire index set `Finset.univ`. -/
theorem centralSubset_eq_univ {x : N → EuclideanSpace ℝ (Fin d)} {i₁ : N} {diamX ε_r : ℝ}
    (hε : 1 ≤ ε_r) (hdiam : 0 ≤ diamX) (hx : ∀ i, ‖x i - x i₁‖ ≤ diamX) :
    centralSubset x i₁ diamX ε_r = Finset.univ := by
  ext i
  simp only [mem_centralSubset_iff, Finset.mem_univ, iff_true]
  exact (hx i).trans (le_mul_of_one_le_left hdiam hε)

/-- For any positive initial fraction `0 < ε_r`, nonnegative cloud bound `0 ≤ diamX` covering all
points around `x i₁`, and target cardinality `targetCard ≤ Fintype.card N`, repeated multiplication
of `ε_r` by `11 / 10` eventually produces a central subset of cardinality at least `targetCard`. -/
theorem exists_le_card_centralSubset_pow {x : N → EuclideanSpace ℝ (Fin d)} {i₁ : N}
    {diamX ε_r : ℝ} {targetCard : ℕ} (hε : 0 < ε_r) (hdiam : 0 ≤ diamX)
    (hx : ∀ i, ‖x i - x i₁‖ ≤ diamX) (htarget : targetCard ≤ Fintype.card N) :
    ∃ t : ℕ, targetCard ≤ (centralSubset x i₁ diamX ((11 / 10 : ℝ) ^ t * ε_r)).card := by
  obtain ⟨t, ht⟩ := pow_unbounded_of_one_lt (1 / ε_r) (by norm_num : (1 : ℝ) < 11 / 10)
  refine ⟨t, ?_⟩
  have h1 : 1 ≤ (11 / 10 : ℝ) ^ t * ε_r := by
    have hlt : 1 < (11 / 10 : ℝ) ^ t * ε_r := (div_lt_iff₀ hε).mp ht
    exact hlt.le
  rw [centralSubset_eq_univ h1 hdiam hx, Finset.card_univ]
  exact htarget

/-- The minimal number of multiplicative `11 / 10`-expansion steps required for the central subset
around `i₁` to reach cardinality at least `targetCard` (defaulting to `0` if the set of valid step
counts is empty, which cannot occur under valid cloud parameters). -/
def centralExpansionSteps (x : N → EuclideanSpace ℝ (Fin d)) (i₁ : N) (diamX ε_r : ℝ)
    (targetCard : ℕ) : ℕ :=
  sInf {t : ℕ | targetCard ≤ (centralSubset x i₁ diamX ((11 / 10 : ℝ) ^ t * ε_r)).card}

theorem centralExpansionSteps_def (x : N → EuclideanSpace ℝ (Fin d)) (i₁ : N) (diamX ε_r : ℝ)
    (targetCard : ℕ) :
    centralExpansionSteps x i₁ diamX ε_r targetCard =
      sInf {t : ℕ | targetCard ≤ (centralSubset x i₁ diamX ((11 / 10 : ℝ) ^ t * ε_r)).card} := rfl

/-- The expanded relative radius `(11 / 10) ^ t * ε_r` obtained after `centralExpansionSteps`
iterations of the central-subset expansion loop. -/
def selectCentralSubsetRadius (x : N → EuclideanSpace ℝ (Fin d)) (i₁ : N) (diamX ε_r : ℝ)
    (targetCard : ℕ) : ℝ :=
  (11 / 10 : ℝ) ^ centralExpansionSteps x i₁ diamX ε_r targetCard * ε_r

theorem selectCentralSubsetRadius_def (x : N → EuclideanSpace ℝ (Fin d)) (i₁ : N) (diamX ε_r : ℝ)
    (targetCard : ℕ) :
    selectCentralSubsetRadius x i₁ diamX ε_r targetCard =
      (11 / 10 : ℝ) ^ centralExpansionSteps x i₁ diamX ε_r targetCard * ε_r := rfl

/-- The final relative radius produced by central-subset selection equals `(11 / 10) ^ t * ε_r`
where `t = centralExpansionSteps x i₁ diamX ε_r targetCard`. -/
@[simp, grind =]
theorem selectCentralSubsetRadius_eq_pow_mul (x : N → EuclideanSpace ℝ (Fin d)) (i₁ : N)
    (diamX ε_r : ℝ) (targetCard : ℕ) :
    selectCentralSubsetRadius x i₁ diamX ε_r targetCard =
      (11 / 10 : ℝ) ^ centralExpansionSteps x i₁ diamX ε_r targetCard * ε_r := rfl

/-- The central subset selected by iteratively scaling `ε_r` by `11 / 10` until at least
`targetCard` cloud indices lie within the scaled threshold around `x i₁`. -/
def selectCentralSubset (x : N → EuclideanSpace ℝ (Fin d)) (i₁ : N) (diamX ε_r : ℝ)
    (targetCard : ℕ) : Finset N :=
  centralSubset x i₁ diamX (selectCentralSubsetRadius x i₁ diamX ε_r targetCard)

theorem selectCentralSubset_def (x : N → EuclideanSpace ℝ (Fin d)) (i₁ : N) (diamX ε_r : ℝ)
    (targetCard : ℕ) :
    selectCentralSubset x i₁ diamX ε_r targetCard =
      centralSubset x i₁ diamX (selectCentralSubsetRadius x i₁ diamX ε_r targetCard) := rfl

/-- The selected central subset is the central subset at radius fraction
`selectCentralSubsetRadius x i₁ diamX ε_r targetCard`. -/
theorem selectCentralSubset_eq_centralSubset (x : N → EuclideanSpace ℝ (Fin d)) (i₁ : N)
    (diamX ε_r : ℝ) (targetCard : ℕ) :
    selectCentralSubset x i₁ diamX ε_r targetCard =
      centralSubset x i₁ diamX (selectCentralSubsetRadius x i₁ diamX ε_r targetCard) := rfl

@[simp, grind =]
theorem mem_selectCentralSubset_iff {x : N → EuclideanSpace ℝ (Fin d)} {i₁ : N} {diamX ε_r : ℝ}
    {targetCard : ℕ} {i : N} :
    i ∈ selectCentralSubset x i₁ diamX ε_r targetCard ↔
      ‖x i - x i₁‖ ≤ selectCentralSubsetRadius x i₁ diamX ε_r targetCard * diamX := by
  simp [selectCentralSubset]

/-- Unconditional cardinality correctness of central-subset selection: whenever `0 < ε_r`,
`0 ≤ diamX`, all points satisfy `‖x i - x i₁‖ ≤ diamX`, and `targetCard ≤ Fintype.card N`, the
selected central subset contains at least `targetCard` indices. -/
theorem le_card_selectCentralSubset {x : N → EuclideanSpace ℝ (Fin d)} {i₁ : N} {diamX ε_r : ℝ}
    {targetCard : ℕ} (hε : 0 < ε_r) (hdiam : 0 ≤ diamX) (hx : ∀ i, ‖x i - x i₁‖ ≤ diamX)
    (htarget : targetCard ≤ Fintype.card N) :
    targetCard ≤ (selectCentralSubset x i₁ diamX ε_r targetCard).card := by
  have hex :
      {t : ℕ | targetCard ≤ (centralSubset x i₁ diamX ((11 / 10 : ℝ) ^ t * ε_r)).card}.Nonempty :=
    exists_le_card_centralSubset_pow hε hdiam hx htarget
  exact Nat.sInf_mem hex

/-- Specialization of `le_card_selectCentralSubset` to a maximal target rank `k_max` plus offset
`Δ`, ensuring `k_max + Δ ≤ (selectCentralSubset x i₁ diamX ε_r (k_max + Δ)).card`. -/
theorem le_card_selectCentralSubset_add_offset {x : N → EuclideanSpace ℝ (Fin d)} {i₁ : N}
    {diamX ε_r : ℝ} {k_max Δ : ℕ} (hε : 0 < ε_r) (hdiam : 0 ≤ diamX)
    (hx : ∀ i, ‖x i - x i₁‖ ≤ diamX) (htarget : k_max + Δ ≤ Fintype.card N) :
    k_max + Δ ≤ (selectCentralSubset x i₁ diamX ε_r (k_max + Δ)).card :=
  le_card_selectCentralSubset hε hdiam hx htarget

/-- When `0 ≤ ε_r`, the selected central-subset radius fraction is at least the initial `ε_r`. -/
theorem le_selectCentralSubsetRadius {x : N → EuclideanSpace ℝ (Fin d)} {i₁ : N} {diamX ε_r : ℝ}
    {targetCard : ℕ} (hε : 0 ≤ ε_r) :
    ε_r ≤ selectCentralSubsetRadius x i₁ diamX ε_r targetCard := by
  rw [selectCentralSubsetRadius_def]
  exact le_mul_of_one_le_left hε (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 11 / 10))

/-- Minimality of the stopping step `centralExpansionSteps`: every strictly earlier step
`s < centralExpansionSteps x i₁ diamX ε_r targetCard` yields fewer than `targetCard` indices. -/
theorem card_lt_of_lt_centralExpansionSteps {x : N → EuclideanSpace ℝ (Fin d)} {i₁ : N}
    {diamX ε_r : ℝ} {targetCard s : ℕ}
    (hs : s < centralExpansionSteps x i₁ diamX ε_r targetCard) :
    (centralSubset x i₁ diamX ((11 / 10 : ℝ) ^ s * ε_r)).card < targetCard :=
  not_le.mp (Nat.notMem_of_lt_sInf hs)

/-- If the initial central subset already has cardinality at least `targetCard`, zero expansion
steps are taken. -/
theorem centralExpansionSteps_eq_zero_of_le_card {x : N → EuclideanSpace ℝ (Fin d)} {i₁ : N}
    {diamX ε_r : ℝ} {targetCard : ℕ} (hcard : targetCard ≤ (centralSubset x i₁ diamX ε_r).card) :
    centralExpansionSteps x i₁ diamX ε_r targetCard = 0 := by
  rw [centralExpansionSteps_def, Nat.sInf_eq_zero]
  left
  simpa using hcard

/-- One-step loop unfolding for `centralExpansionSteps`: when `(centralSubset x i₁ diamX ε_r).card`
is strictly below `targetCard` under valid cloud bounds, the step count equals one plus the step
count starting from `(11 / 10) * ε_r`. -/
theorem centralExpansionSteps_eq_succ_of_card_lt {x : N → EuclideanSpace ℝ (Fin d)} {i₁ : N}
    {diamX ε_r : ℝ} {targetCard : ℕ} (hε : 0 < ε_r) (hdiam : 0 ≤ diamX)
    (hx : ∀ i, ‖x i - x i₁‖ ≤ diamX) (htarget : targetCard ≤ Fintype.card N)
    (hlt : (centralSubset x i₁ diamX ε_r).card < targetCard) :
    centralExpansionSteps x i₁ diamX ε_r targetCard =
      centralExpansionSteps x i₁ diamX ((11 / 10 : ℝ) * ε_r) targetCard + 1 := by
  have hε' : 0 < (11 / 10 : ℝ) * ε_r := mul_pos (by norm_num) hε
  let k := centralExpansionSteps x i₁ diamX ((11 / 10 : ℝ) * ε_r) targetCard
  let m := centralExpansionSteps x i₁ diamX ε_r targetCard
  change m = k + 1
  refine le_antisymm ?_ ?_
  · refine Nat.sInf_le ?_
    have hk : targetCard ≤
        (centralSubset x i₁ diamX ((11 / 10 : ℝ) ^ k * ((11 / 10 : ℝ) * ε_r))).card :=
      le_card_selectCentralSubset hε' hdiam hx htarget
    have hpow :
        (11 / 10 : ℝ) ^ (k + 1) * ε_r = (11 / 10 : ℝ) ^ k * ((11 / 10 : ℝ) * ε_r) := by
      rw [pow_succ, mul_assoc]
    simpa [hpow] using hk
  · have hm : targetCard ≤ (centralSubset x i₁ diamX ((11 / 10 : ℝ) ^ m * ε_r)).card :=
      le_card_selectCentralSubset hε hdiam hx htarget
    rcases m with _ | m'
    · simp only [pow_zero, one_mul] at hm
      exact absurd hm (not_le_of_gt hlt)
    · refine Nat.succ_le_succ (Nat.sInf_le ?_)
      have hpow :
          (11 / 10 : ℝ) ^ (m' + 1) * ε_r = (11 / 10 : ℝ) ^ m' * ((11 / 10 : ℝ) * ε_r) := by
        rw [pow_succ, mul_assoc]
      simpa [hpow] using hm

end CentralSubsets

/-! ### Closed-form point-to-sphere distance -/

section InfDistSphere

/-- In any nontrivial real normed space, the minimal distance `Metric.infDist y (s : Set V)` from a
point `y` to a sphere `s` of nonnegative radius equals `|dist y s.center - s.radius|`. -/
theorem infDist_sphere_eq_abs_dist_sub_radius {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Nontrivial V] (s : Sphere V) (hr : 0 ≤ s.radius) (y : V) :
    Metric.infDist y (s : Set V) = |dist y s.center - s.radius| := by
  have hs_ne : (s : Set V).Nonempty := Sphere.nonempty_iff.mpr hr
  refine le_antisymm ?_ ?_
  · by_cases hy : y = s.center
    · obtain ⟨z, hz⟩ := hs_ne
      calc
        Metric.infDist y (s : Set V) ≤ dist y z := Metric.infDist_le_dist_of_mem hz
        _ = s.radius := by rw [hy, dist_comm, mem_sphere.mp hz]
        _ = |dist y s.center - s.radius| := by
          rw [hy, dist_self, zero_sub, abs_neg, abs_of_nonneg hr]
    · let u : V := y - s.center
      have hu_ne : u ≠ 0 := sub_ne_zero.mpr hy
      have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
      let z : V := s.center + (s.radius / ‖u‖) • u
      have hz_mem : z ∈ (s : Set V) := by
        rw [Sphere.mem_coe, mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_eq_abs, abs_of_nonneg (div_nonneg hr hu_pos.le), div_mul_cancel₀ _ hu_pos.ne']
      calc
        Metric.infDist y (s : Set V) ≤ dist y z := Metric.infDist_le_dist_of_mem hz_mem
        _ = |dist y s.center - s.radius| := by
          have hyz : y - z = (1 - s.radius / ‖u‖) • u := by
            dsimp [z, u]
            rw [sub_smul, one_smul]
            abel
          have hmul : (1 - s.radius / ‖u‖) * ‖u‖ = ‖u‖ - s.radius := by
            rw [sub_mul, one_mul, div_mul_cancel₀ _ hu_pos.ne']
          calc
            dist y z = ‖(1 - s.radius / ‖u‖) • u‖ := by rw [dist_eq_norm, hyz]
            _ = |1 - s.radius / ‖u‖| * ‖u‖ := by rw [norm_smul, Real.norm_eq_abs]
            _ = |1 - s.radius / ‖u‖| * |‖u‖| := by rw [abs_of_pos hu_pos]
            _ = |(1 - s.radius / ‖u‖) * ‖u‖| := (abs_mul _ _).symm
            _ = |dist y s.center - s.radius| := by rw [hmul, dist_eq_norm]
  · refine (Metric.le_infDist hs_ne).mpr fun z hz ↦ ?_
    have hz_rad : dist z s.center = s.radius := mem_sphere.mp hz
    rw [← hz_rad]
    exact abs_dist_sub_le y z s.center

end InfDistSphere

/-! ### Planar quarter-turn rotation -/

section PerpVec2D

/-- Counterclockwise quarter-turn rotation `(v₀, v₁) ↦ (-v₁, v₀)` on `EuclideanSpace ℝ (Fin 2)`. -/
def perpVec2D (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-v 1, v 0]

theorem perpVec2D_def (v : EuclideanSpace ℝ (Fin 2)) : perpVec2D v = WithLp.toLp 2 ![-v 1, v 0] :=
  rfl

@[simp, grind =]
theorem perpVec2D_apply_zero (v : EuclideanSpace ℝ (Fin 2)) : perpVec2D v 0 = -v 1 := rfl

@[simp, grind =]
theorem perpVec2D_apply_one (v : EuclideanSpace ℝ (Fin 2)) : perpVec2D v 1 = v 0 := rfl

@[simp, grind =]
theorem perpVec2D_zero : perpVec2D 0 = 0 := by ext i; fin_cases i <;> simp

@[simp, grind =]
theorem perpVec2D_neg (v : EuclideanSpace ℝ (Fin 2)) : perpVec2D (-v) = -perpVec2D v := by
  ext i; fin_cases i <;> simp

@[simp, grind =]
theorem perpVec2D_perpVec2D (v : EuclideanSpace ℝ (Fin 2)) : perpVec2D (perpVec2D v) = -v := by
  ext i; fin_cases i <;> simp

theorem perpVec2D_smul (c : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    perpVec2D (c • v) = c • perpVec2D v := by
  ext i; fin_cases i <;> simp [mul_neg]

/-- The planar quarter-turn `perpVec2D` preserves the Euclidean norm. -/
@[simp]
theorem norm_perpVec2D (v : EuclideanSpace ℝ (Fin 2)) : ‖perpVec2D v‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [add_comm]

@[simp]
theorem perpVec2D_eq_zero_iff {v : EuclideanSpace ℝ (Fin 2)} : perpVec2D v = 0 ↔ v = 0 := by
  rw [← norm_eq_zero, norm_perpVec2D, norm_eq_zero]

/-- Every vector in `ℝ²` is orthogonal to its quarter-turn `perpVec2D v`. -/
@[simp]
theorem inner_perpVec2D_self (v : EuclideanSpace ℝ (Fin 2)) : ⟪perpVec2D v, v⟫_ℝ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [perpVec2D_apply_zero, perpVec2D_apply_one, RCLike.inner_apply, conj_trivial]
  ring

@[simp]
theorem inner_self_perpVec2D (v : EuclideanSpace ℝ (Fin 2)) : ⟪v, perpVec2D v⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_perpVec2D_self]

/-- Characterization of the orthogonal complement of a nonzero vector `v` in `ℝ²`: any vector `w`
satisfying `⟪w, v⟫_ℝ = 0` is a scalar multiple of `perpVec2D v`. -/
theorem eq_smul_perpVec2D_of_inner_eq_zero {v w : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0)
    (h : ⟪w, v⟫_ℝ = 0) :
    ∃ t : ℝ, w = t • perpVec2D v := by
  have hsum : v 0 * w 0 + v 1 * w 1 = 0 := by
    simpa [PiLp.inner_apply, Fin.sum_univ_two] using h
  by_cases hv0 : v 0 = 0
  · have hv1 : v 1 ≠ 0 := by
      intro hv1
      apply hv
      ext i
      fin_cases i <;> simp [hv0, hv1]
    have hw1 : w 1 = 0 := by
      rw [hv0, zero_mul, zero_add, mul_eq_zero] at hsum
      exact hsum.resolve_left hv1
    refine ⟨-w 0 / v 1, ?_⟩
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, PiLp.smul_apply, perpVec2D_apply_zero, smul_eq_mul]
      field_simp [hv1]
    · simp [hv0, hw1]
  · refine ⟨w 1 / v 0, ?_⟩
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, PiLp.smul_apply, perpVec2D_apply_zero, smul_eq_mul]
      apply mul_left_cancel₀ hv0
      have hmul : v 0 * (w 1 / v 0 * -v 1) = -(v 1 * w 1) := by
        field_simp [hv0]
      linarith
    · simp only [Fin.mk_one, PiLp.smul_apply, perpVec2D_apply_one, smul_eq_mul]
      exact (div_mul_cancel₀ (w 1) hv0).symm

/-- If `w` is orthogonal to `v` in `ℝ²` and has the same norm `‖w‖ = ‖v‖`, then `w` equals either
`perpVec2D v` or `-perpVec2D v`. -/
theorem eq_perpVec2D_or_eq_neg_of_inner_eq_zero_of_norm_eq {v w : EuclideanSpace ℝ (Fin 2)}
    (h_inner : ⟪w, v⟫_ℝ = 0) (h_norm : ‖w‖ = ‖v‖) :
    w = perpVec2D v ∨ w = -perpVec2D v := by
  by_cases hv : v = 0
  · subst hv
    rw [norm_zero, norm_eq_zero] at h_norm
    exact .inl (by simp [h_norm])
  · obtain ⟨t, rfl⟩ := eq_smul_perpVec2D_of_inner_eq_zero hv h_inner
    have hv_norm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    rw [norm_smul, Real.norm_eq_abs, norm_perpVec2D] at h_norm
    have ht_abs : |t| = 1 := mul_right_cancel₀ hv_norm (h_norm.trans (one_mul ‖v‖).symm)
    rcases abs_eq (zero_le_one' ℝ) |>.mp ht_abs with rfl | rfl
    · exact .inl (one_smul ℝ _)
    · exact .inr (neg_one_smul ℝ _)

end PerpVec2D

/-! ### Extreme circle `𝒞₂` and conjugate orthogonal circles `𝒞₂^⊥` -/

section ExtremeCircles

/-- The planar extreme circle `𝒞₂` passing through three affinely independent points `p, q, z` in
`EuclideanSpace ℝ (Fin 2)`, defined as the circumsphere of the triangle `![p, q, z]`. -/
def extremeCircle2 (p q z : EuclideanSpace ℝ (Fin 2)) (h : AffineIndependent ℝ ![p, q, z]) :
    Sphere (EuclideanSpace ℝ (Fin 2)) :=
  (⟨![p, q, z], h⟩ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))).circumsphere

theorem extremeCircle2_def (p q z : EuclideanSpace ℝ (Fin 2))
    (h : AffineIndependent ℝ ![p, q, z]) :
    extremeCircle2 p q z h =
      (⟨![p, q, z], h⟩ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))).circumsphere :=
  rfl

/-- The first point `p` lies on `extremeCircle2 p q z h`. -/
@[simp]
theorem mem_extremeCircle2_first (p q z : EuclideanSpace ℝ (Fin 2))
    (h : AffineIndependent ℝ ![p, q, z]) :
    p ∈ extremeCircle2 p q z h :=
  (⟨![p, q, z], h⟩ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))).mem_circumsphere 0

/-- The second point `q` lies on `extremeCircle2 p q z h`. -/
@[simp]
theorem mem_extremeCircle2_second (p q z : EuclideanSpace ℝ (Fin 2))
    (h : AffineIndependent ℝ ![p, q, z]) :
    q ∈ extremeCircle2 p q z h :=
  (⟨![p, q, z], h⟩ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))).mem_circumsphere 1

/-- The third point `z` lies on `extremeCircle2 p q z h`. -/
@[simp]
theorem mem_extremeCircle2_third (p q z : EuclideanSpace ℝ (Fin 2))
    (h : AffineIndependent ℝ ![p, q, z]) :
    z ∈ extremeCircle2 p q z h :=
  (⟨![p, q, z], h⟩ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))).mem_circumsphere 2

/-- The circumradius of `extremeCircle2 p q z h` is strictly positive. -/
theorem extremeCircle2_radius_pos (p q z : EuclideanSpace ℝ (Fin 2))
    (h : AffineIndependent ℝ ![p, q, z]) :
    0 < (extremeCircle2 p q z h).radius :=
  (⟨![p, q, z], h⟩ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))).circumradius_pos

/-- Predicate characterizing when `c_conj` is a conjugate orthogonal circle to `s` passing through
`q` with orientation reference point `p`: `q` lies on `c_conj`, `c_conj` has the same radius as
`s`, the center of `c_conj` lies on the tangent affine subspace `s.orthRadius q`, and
`0 ≤ ⟪c_conj.center -ᵥ q, p -ᵥ q⟫_ℝ`. -/
def IsConjugateOrthogonalCircle (s c_conj : Sphere (EuclideanSpace ℝ (Fin 2)))
    (q p : EuclideanSpace ℝ (Fin 2)) : Prop :=
  q ∈ c_conj ∧ c_conj.radius = s.radius ∧ c_conj.center ∈ s.orthRadius q ∧
    0 ≤ ⟪c_conj.center -ᵥ q, p -ᵥ q⟫_ℝ

theorem isConjugateOrthogonalCircle_def (s c_conj : Sphere (EuclideanSpace ℝ (Fin 2)))
    (q p : EuclideanSpace ℝ (Fin 2)) :
    IsConjugateOrthogonalCircle s c_conj q p =
      (q ∈ c_conj ∧ c_conj.radius = s.radius ∧ c_conj.center ∈ s.orthRadius q ∧
        0 ≤ ⟪c_conj.center -ᵥ q, p -ᵥ q⟫_ℝ) :=
  rfl

@[simp, grind =]
theorem isConjugateOrthogonalCircle_iff {s c_conj : Sphere (EuclideanSpace ℝ (Fin 2))}
    {q p : EuclideanSpace ℝ (Fin 2)} :
    IsConjugateOrthogonalCircle s c_conj q p ↔
      q ∈ c_conj ∧ c_conj.radius = s.radius ∧ c_conj.center ∈ s.orthRadius q ∧
        0 ≤ ⟪c_conj.center -ᵥ q, p -ᵥ q⟫_ℝ :=
  Iff.rfl

/-- Canonical constructor for a conjugate orthogonal circle to `s` passing through `q` with
orientation reference point `p`, placing the center at `q +ᵥ ±perpVec2D (s.center -ᵥ q)` according
to the sign of `⟪perpVec2D (s.center -ᵥ q), p -ᵥ q⟫_ℝ`. -/
def conjugateOrthogonalCircle (s : Sphere (EuclideanSpace ℝ (Fin 2)))
    (q p : EuclideanSpace ℝ (Fin 2)) : Sphere (EuclideanSpace ℝ (Fin 2)) :=
  ⟨q +ᵥ (if 0 ≤ ⟪perpVec2D (s.center -ᵥ q), p -ᵥ q⟫_ℝ then
      perpVec2D (s.center -ᵥ q)
    else
      -perpVec2D (s.center -ᵥ q)),
   s.radius⟩

theorem conjugateOrthogonalCircle_def (s : Sphere (EuclideanSpace ℝ (Fin 2)))
    (q p : EuclideanSpace ℝ (Fin 2)) :
    conjugateOrthogonalCircle s q p =
      ⟨q +ᵥ (if 0 ≤ ⟪perpVec2D (s.center -ᵥ q), p -ᵥ q⟫_ℝ then
          perpVec2D (s.center -ᵥ q)
        else
          -perpVec2D (s.center -ᵥ q)),
       s.radius⟩ :=
  rfl

@[simp, grind =]
theorem conjugateOrthogonalCircle_center (s : Sphere (EuclideanSpace ℝ (Fin 2)))
    (q p : EuclideanSpace ℝ (Fin 2)) :
    (conjugateOrthogonalCircle s q p).center =
      q +ᵥ (if 0 ≤ ⟪perpVec2D (s.center -ᵥ q), p -ᵥ q⟫_ℝ then
          perpVec2D (s.center -ᵥ q)
        else
          -perpVec2D (s.center -ᵥ q)) :=
  rfl

@[simp, grind =]
theorem conjugateOrthogonalCircle_radius (s : Sphere (EuclideanSpace ℝ (Fin 2)))
    (q p : EuclideanSpace ℝ (Fin 2)) :
    (conjugateOrthogonalCircle s q p).radius = s.radius :=
  rfl

/-- Whenever `q ∈ s`, `conjugateOrthogonalCircle s q p` satisfies all four conditions of
`IsConjugateOrthogonalCircle s · q p`. -/
theorem isConjugateOrthogonalCircle_conjugateOrthogonalCircle
    {s : Sphere (EuclideanSpace ℝ (Fin 2))} {q p : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ s) :
    IsConjugateOrthogonalCircle s (conjugateOrthogonalCircle s q p) q p := by
  have hrad : ‖s.center -ᵥ q‖ = s.radius := by
    rw [← dist_eq_norm_vsub]
    exact mem_sphere'.mp hq
  rw [isConjugateOrthogonalCircle_iff]
  refine ⟨?_, rfl, ?_, ?_⟩
  · rw [mem_sphere', conjugateOrthogonalCircle_center, conjugateOrthogonalCircle_radius,
      dist_eq_norm_vsub, vadd_eq_add, vsub_eq_sub, add_sub_cancel_left]
    split_ifs <;> simpa using hrad
  · rw [Sphere.mem_orthRadius_iff_inner_left, conjugateOrthogonalCircle_center, vadd_eq_add,
      vsub_eq_sub, add_sub_cancel_left, ← neg_vsub_eq_vsub_rev s.center q, inner_neg_right]
    split_ifs <;> simp
  · rw [conjugateOrthogonalCircle_center, vadd_eq_add, vsub_eq_sub, add_sub_cancel_left]
    split_ifs with hsign
    · exact hsign
    · rw [inner_neg_left, Left.nonneg_neg_iff]
      exact le_of_not_ge hsign

/-- For any conjugate orthogonal circle `c_conj` to `s` at `q ∈ s`, the Euclidean distance between
their centers equals `√2 * s.radius`. -/
theorem dist_centers_of_isConjugateOrthogonalCircle
    {s c_conj : Sphere (EuclideanSpace ℝ (Fin 2))} {q p : EuclideanSpace ℝ (Fin 2)}
    (hq : q ∈ s) (hconj : IsConjugateOrthogonalCircle s c_conj q p) :
    dist s.center c_conj.center = Real.sqrt 2 * s.radius := by
  rcases hconj with ⟨hq_conj, hrad_eq, horth, -⟩
  have hr_nonneg : 0 ≤ s.radius := Sphere.radius_nonneg_of_mem hq
  have hsq := Sphere.dist_sq_eq_of_mem_orthRadius horth
  rw [mem_sphere.mp hq, dist_comm c_conj.center q, mem_sphere.mp hq_conj, hrad_eq] at hsq
  have hsq' : dist s.center c_conj.center ^ 2 = (Real.sqrt 2 * s.radius) ^ 2 := by
    rw [dist_comm, hsq, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  exact (sq_eq_sq₀ dist_nonneg (mul_nonneg (Real.sqrt_nonneg 2) hr_nonneg)).mp hsq'

/-- Uniqueness of the conjugate orthogonal circle when `⟪perpVec2D (s.center -ᵥ q), p -ᵥ q⟫_ℝ ≠ 0`:
any `c_conj` satisfying `IsConjugateOrthogonalCircle s c_conj q p` with `q ∈ s` equals
`conjugateOrthogonalCircle s q p`. -/
theorem eq_conjugateOrthogonalCircle_of_inner_perpVec2D_ne_zero
    {s c_conj : Sphere (EuclideanSpace ℝ (Fin 2))} {q p : EuclideanSpace ℝ (Fin 2)}
    (hq : q ∈ s) (hinner : ⟪perpVec2D (s.center -ᵥ q), p -ᵥ q⟫_ℝ ≠ 0)
    (hconj : IsConjugateOrthogonalCircle s c_conj q p) :
    c_conj = conjugateOrthogonalCircle s q p := by
  rcases hconj with ⟨hq_conj, hrad_eq, horth, horient⟩
  have hv_norm : ‖s.center -ᵥ q‖ = s.radius := by
    rw [← dist_eq_norm_vsub]
    exact mem_sphere'.mp hq
  have hw_norm : ‖c_conj.center -ᵥ q‖ = ‖s.center -ᵥ q‖ := by
    rw [← dist_eq_norm_vsub, mem_sphere'.mp hq_conj, hrad_eq, hv_norm]
  have hw_orth : ⟪c_conj.center -ᵥ q, s.center -ᵥ q⟫_ℝ = 0 := by
    have h1 := Sphere.mem_orthRadius_iff_inner_left.mp horth
    rwa [← neg_vsub_eq_vsub_rev s.center q, inner_neg_right, neg_eq_zero] at h1
  have hcases := eq_perpVec2D_or_eq_neg_of_inner_eq_zero_of_norm_eq hw_orth hw_norm
  ext : 1
  · rw [conjugateOrthogonalCircle_center]
    split_ifs with hsign
    · have hpos : 0 < ⟪perpVec2D (s.center -ᵥ q), p -ᵥ q⟫_ℝ :=
        lt_of_le_of_ne hsign hinner.symm
      rcases hcases with hw | hw
      · rw [vsub_eq_sub] at hw
        rw [vadd_eq_add, ← hw, add_sub_cancel]
      · rw [hw, inner_neg_left] at horient
        linarith
    · have hneg : ⟪perpVec2D (s.center -ᵥ q), p -ᵥ q⟫_ℝ < 0 := lt_of_not_ge hsign
      rcases hcases with hw | hw
      · rw [hw] at horient
        linarith
      · rw [vsub_eq_sub] at hw
        rw [vadd_eq_add, ← hw, add_sub_cancel]
  · exact hrad_eq

/-- For two distinct points `p ≠ q` on a planar circle `s`, the inner product
`⟪perpVec2D (s.center -ᵥ q), p -ᵥ q⟫_ℝ` is nonzero if and only if `p` and `q` do not form a
diameter of `s`. -/
theorem inner_perpVec2D_ne_zero_iff_not_isDiameter
    {s : Sphere (EuclideanSpace ℝ (Fin 2))} {p q : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ s) (hq : q ∈ s) (hpq : p ≠ q) :
    ⟪perpVec2D (s.center -ᵥ q), p -ᵥ q⟫_ℝ ≠ 0 ↔ ¬ s.IsDiameter p q := by
  refine not_iff_not.mpr ⟨fun hzero ↦ ?_, fun hd ↦ ?_⟩
  · have hqc : q ≠ s.center := Sphere.ne_center_of_mem_of_mem_of_ne hq hp hpq.symm
    have hu_ne : s.center -ᵥ q ≠ 0 := vsub_ne_zero.mpr hqc.symm
    have hpu_ne : perpVec2D (s.center -ᵥ q) ≠ 0 := perpVec2D_eq_zero_iff.not.mpr hu_ne
    have hzero' : ⟪p -ᵥ q, perpVec2D (s.center -ᵥ q)⟫_ℝ = 0 := by
      rwa [real_inner_comm]
    obtain ⟨c, hc⟩ := eq_smul_perpVec2D_of_inner_eq_zero hpu_ne hzero'
    rw [perpVec2D_perpVec2D, smul_neg, ← neg_smul] at hc
    set t : ℝ := -c
    have hrad_q : ‖s.center -ᵥ q‖ = s.radius := by
      rw [← dist_eq_norm_vsub]
      exact mem_sphere'.mp hq
    have hrad_p : ‖p -ᵥ s.center‖ = s.radius := norm_vsub_center_eq_radius hp
    have hp_sub : p -ᵥ s.center = (t - 1) • (s.center -ᵥ q) := by
      rw [vsub_eq_sub, vsub_eq_sub, sub_smul, one_smul]
      have hc' : p - q = t • (s.center - q) := hc
      calc
        p - s.center = (p - q) - (s.center - q) := by abel
        _ = t • (s.center - q) - (s.center - q) := by rw [hc']
    have hnorm_eq : |t - 1| * ‖s.center -ᵥ q‖ = 1 * ‖s.center -ᵥ q‖ := by
      rw [one_mul, ← Real.norm_eq_abs, ← norm_smul, ← hp_sub, hrad_p, hrad_q]
    have habs : |t - 1| = 1 := mul_right_cancel₀ (norm_ne_zero_iff.mpr hu_ne) hnorm_eq
    rcases abs_eq (zero_le_one' ℝ) |>.mp habs with ht1 | ht1
    · have ht2 : t = 2 := by linarith
      refine ⟨hp, ?_⟩
      rw [midpoint_eq_smul_add, invOf_eq_inv]
      have hc' : p - q = (2 : ℝ) • (s.center - q) := by simpa [ht2] using hc
      ext i
      have hci := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) hc'
      simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul] at hci ⊢
      linarith
    · have ht0 : t = 0 := by linarith
      rw [ht0, zero_smul, vsub_eq_zero_iff_eq] at hc
      exact absurd hc hpq
  · have hmid : midpoint ℝ p q = s.center := hd.midpoint_eq_center
    have hpq_eq : p -ᵥ q = (2 : ℝ) • (s.center -ᵥ q) := by
      rw [← hmid, midpoint_eq_smul_add, invOf_eq_inv, vsub_eq_sub, vsub_eq_sub]
      ext i
      simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
      ring
    rw [hpq_eq, inner_smul_right, inner_perpVec2D_self, mul_zero]

/-- Thales's right-angle diameter criterion for `extremeCircle2 p q z h`: the chord `p, q` is a
diameter of `extremeCircle2 p q z h` if and only if `⟪p -ᵥ z, q -ᵥ z⟫_ℝ = 0`. -/
theorem extremeCircle2_isDiameter_iff_inner_eq_zero
    (p q z : EuclideanSpace ℝ (Fin 2)) (h : AffineIndependent ℝ ![p, q, z]) :
    (extremeCircle2 p q z h).IsDiameter p q ↔ ⟪p -ᵥ z, q -ᵥ z⟫_ℝ = 0 := by
  let m : EuclideanSpace ℝ (Fin 2) := midpoint ℝ p q
  let a : EuclideanSpace ℝ (Fin 2) := z - m
  let b : EuclideanSpace ℝ (Fin 2) := (2⁻¹ : ℝ) • (p - q)
  have hpm : p - z = b - a := by
    ext i
    simp only [a, b, m, midpoint_eq_smul_add, invOf_eq_inv, PiLp.sub_apply, PiLp.smul_apply,
      PiLp.add_apply, smul_eq_mul]
    ring
  have hqm : q - z = -b - a := by
    ext i
    simp only [a, b, m, midpoint_eq_smul_add, invOf_eq_inv, PiLp.sub_apply, PiLp.neg_apply,
      PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    ring
  have hquad : ∀ x y : EuclideanSpace ℝ (Fin 2), ⟪y - x, -y - x⟫_ℝ = ‖x‖ ^ 2 - ‖y‖ ^ 2 := by
    intro x y
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_neg_right, inner_neg_right,
      real_inner_comm y x, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    ring
  have hinner_id : ⟪p -ᵥ z, q -ᵥ z⟫_ℝ = ‖a‖ ^ 2 - ‖b‖ ^ 2 := by
    rw [vsub_eq_sub, vsub_eq_sub, hpm, hqm]
    exact hquad a b
  constructor
  · intro hd
    have hm_eq : m = (extremeCircle2 p q z h).center := hd.midpoint_eq_center
    have ha_norm : ‖a‖ = (extremeCircle2 p q z h).radius := by
      dsimp [a]
      rw [hm_eq, ← vsub_eq_sub]
      exact norm_vsub_center_eq_radius (mem_extremeCircle2_third p q z h)
    have hb_norm : ‖b‖ = (extremeCircle2 p q z h).radius := by
      have hpm_center : p - m = b := by
        ext i
        simp only [b, m, midpoint_eq_smul_add, invOf_eq_inv, PiLp.sub_apply, PiLp.smul_apply,
          PiLp.add_apply, smul_eq_mul]
        ring
      rw [← hpm_center, hm_eq, ← vsub_eq_sub]
      exact norm_vsub_center_eq_radius (mem_extremeCircle2_first p q z h)
    rw [hinner_id, ha_norm, hb_norm, sub_self]
  · intro hzero
    rw [hinner_id, sub_eq_zero] at hzero
    have hab_norm : ‖a‖ = ‖b‖ := (sq_eq_sq₀ (norm_nonneg a) (norm_nonneg b)).mp hzero
    let T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) := ⟨![p, q, z], h⟩
    have hm_span : m ∈ affineSpan ℝ (Set.range T.points) := by
      refine affineSpan_mono ℝ ?_ (wbtw_midpoint ℝ p q).mem_affineSpan
      rintro x (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
    have hm_dist : ∀ i : Fin 3, dist (T.points i) m = ‖b‖ := by
      intro i
      fin_cases i
      · simp only [T, Fin.zero_eta, Matrix.cons_val_zero, dist_eq_norm]
        congr 1
        ext j
        simp only [b, m, midpoint_eq_smul_add, invOf_eq_inv, PiLp.sub_apply, PiLp.smul_apply,
          PiLp.add_apply, smul_eq_mul]
        ring
      · simp only [T, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, dist_eq_norm]
        have hqm' : q - m = -b := by
          ext j
          simp only [b, m, midpoint_eq_smul_add, invOf_eq_inv, PiLp.sub_apply, PiLp.neg_apply,
            PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
          ring
        rw [hqm', norm_neg]
      · simpa [T, a, dist_eq_norm] using hab_norm
    refine ⟨mem_extremeCircle2_first p q z h, ?_⟩
    exact T.eq_circumcenter_of_dist_eq hm_span hm_dist

/-- Negated form of Thales's criterion: `p, q` is not a diameter of `extremeCircle2 p q z h` if and
only if `⟪p -ᵥ z, q -ᵥ z⟫_ℝ ≠ 0`. -/
theorem extremeCircle2_not_isDiameter_iff_inner_ne_zero
    (p q z : EuclideanSpace ℝ (Fin 2)) (h : AffineIndependent ℝ ![p, q, z]) :
    ¬ (extremeCircle2 p q z h).IsDiameter p q ↔ ⟪p -ᵥ z, q -ᵥ z⟫_ℝ ≠ 0 :=
  (extremeCircle2_isDiameter_iff_inner_eq_zero p q z h).not

/-- Whenever the angle at `z` is not a right angle (`⟪p -ᵥ z, q -ᵥ z⟫_ℝ ≠ 0`), there exists a
unique conjugate orthogonal circle to `extremeCircle2 p q z h` passing through `q` with reference
point `p`. -/
theorem existsUnique_isConjugateOrthogonalCircle_extremeCircle2
    (p q z : EuclideanSpace ℝ (Fin 2)) (h : AffineIndependent ℝ ![p, q, z])
    (hright : ⟪p -ᵥ z, q -ᵥ z⟫_ℝ ≠ 0) :
    ∃! c_conj : Sphere (EuclideanSpace ℝ (Fin 2)),
      IsConjugateOrthogonalCircle (extremeCircle2 p q z h) c_conj q p := by
  have hp : p ∈ extremeCircle2 p q z h := mem_extremeCircle2_first p q z h
  have hq : q ∈ extremeCircle2 p q z h := mem_extremeCircle2_second p q z h
  have hpq : p ≠ q := by
    have hinj := h.injective.ne (by decide : (0 : Fin 3) ≠ 1)
    simpa using hinj
  have hnot_diam : ¬ (extremeCircle2 p q z h).IsDiameter p q :=
    (extremeCircle2_not_isDiameter_iff_inner_ne_zero p q z h).mpr hright
  have hinner : ⟪perpVec2D ((extremeCircle2 p q z h).center -ᵥ q), p -ᵥ q⟫_ℝ ≠ 0 :=
    (inner_perpVec2D_ne_zero_iff_not_isDiameter hp hq hpq).mpr hnot_diam
  refine ⟨conjugateOrthogonalCircle (extremeCircle2 p q z h) q p,
    isConjugateOrthogonalCircle_conjugateOrthogonalCircle hq, fun c_conj hc ↦ ?_⟩
  exact eq_conjugateOrthogonalCircle_of_inner_perpVec2D_ne_zero hq hinner hc

/-- Diameter boundary dichotomy: when `s.IsDiameter p q`, a circle `c_conj` satisfies
`IsConjugateOrthogonalCircle s c_conj q p` if and only if it is one of the two perpendicular-radius
circles centered at `q +ᵥ perpVec2D (s.center -ᵥ q)` or `q +ᵥ (-perpVec2D (s.center -ᵥ q))`. -/
theorem isConjugateOrthogonalCircle_iff_or_of_isDiameter
    {s c_conj : Sphere (EuclideanSpace ℝ (Fin 2))} {p q : EuclideanSpace ℝ (Fin 2)}
    (hd : s.IsDiameter p q) :
    IsConjugateOrthogonalCircle s c_conj q p ↔
      c_conj = ⟨q +ᵥ perpVec2D (s.center -ᵥ q), s.radius⟩ ∨
        c_conj = ⟨q +ᵥ (-perpVec2D (s.center -ᵥ q)), s.radius⟩ := by
  have hq : q ∈ s := hd.right_mem
  have hv_norm : ‖s.center -ᵥ q‖ = s.radius := by
    rw [← dist_eq_norm_vsub]
    exact mem_sphere'.mp hq
  have hpq_eq : p -ᵥ q = (2 : ℝ) • (s.center -ᵥ q) := by
    rw [← hd.midpoint_eq_center, midpoint_eq_smul_add, invOf_eq_inv, vsub_eq_sub, vsub_eq_sub]
    ext i
    simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    ring
  constructor
  · rintro ⟨hq_conj, hrad_eq, horth, -⟩
    have hw_norm : ‖c_conj.center -ᵥ q‖ = ‖s.center -ᵥ q‖ := by
      rw [← dist_eq_norm_vsub, mem_sphere'.mp hq_conj, hrad_eq, hv_norm]
    have hw_orth : ⟪c_conj.center -ᵥ q, s.center -ᵥ q⟫_ℝ = 0 := by
      have h1 := Sphere.mem_orthRadius_iff_inner_left.mp horth
      rwa [← neg_vsub_eq_vsub_rev s.center q, inner_neg_right, neg_eq_zero] at h1
    rcases eq_perpVec2D_or_eq_neg_of_inner_eq_zero_of_norm_eq hw_orth hw_norm with hw | hw
    · left
      ext : 1
      · rw [vsub_eq_sub] at hw
        rw [Sphere.mk_center, vadd_eq_add, ← hw, add_sub_cancel]
      · exact hrad_eq
    · right
      ext : 1
      · rw [vsub_eq_sub] at hw
        rw [Sphere.mk_center, vadd_eq_add, ← hw, add_sub_cancel]
      · exact hrad_eq
  · rintro (rfl | rfl)
    · rw [isConjugateOrthogonalCircle_iff]
      refine ⟨?_, rfl, ?_, ?_⟩
      · rw [mem_sphere', Sphere.mk_center, Sphere.mk_radius, dist_eq_norm_vsub, vadd_eq_add,
          vsub_eq_sub, add_sub_cancel_left, norm_perpVec2D, hv_norm]
      · rw [Sphere.mem_orthRadius_iff_inner_left, Sphere.mk_center, vadd_eq_add,
          ← neg_vsub_eq_vsub_rev s.center q, vsub_eq_sub (q + _), add_sub_cancel_left,
          inner_neg_right, inner_perpVec2D_self, neg_zero]
      · rw [Sphere.mk_center, vadd_eq_add, vsub_eq_sub (q + _), add_sub_cancel_left, hpq_eq,
          inner_smul_right, inner_perpVec2D_self, mul_zero]
    · rw [isConjugateOrthogonalCircle_iff]
      refine ⟨?_, rfl, ?_, ?_⟩
      · rw [mem_sphere', Sphere.mk_center, Sphere.mk_radius, dist_eq_norm_vsub, vadd_eq_add,
          vsub_eq_sub, add_sub_cancel_left, norm_neg, norm_perpVec2D, hv_norm]
      · rw [Sphere.mem_orthRadius_iff_inner_left, Sphere.mk_center, vadd_eq_add,
          ← neg_vsub_eq_vsub_rev s.center q, vsub_eq_sub (q + _), add_sub_cancel_left,
          inner_neg_left, inner_neg_right, inner_perpVec2D_self, neg_zero, neg_zero]
      · rw [Sphere.mk_center, vadd_eq_add, vsub_eq_sub (q + _), add_sub_cancel_left, hpq_eq,
          inner_neg_left, inner_smul_right, inner_perpVec2D_self, mul_zero, neg_zero]

/-- On a non-degenerate diameter `s.IsDiameter p q` with `p ≠ q`, the two conjugate orthogonal
circles `⟨q +ᵥ perpVec2D (s.center -ᵥ q), s.radius⟩` and
`⟨q +ᵥ (-perpVec2D (s.center -ᵥ q)), s.radius⟩` are distinct. -/
theorem diameter_conjugate_spheres_ne
    {s : Sphere (EuclideanSpace ℝ (Fin 2))} {p q : EuclideanSpace ℝ (Fin 2)}
    (hd : s.IsDiameter p q) (hpq : p ≠ q) :
    (⟨q +ᵥ perpVec2D (s.center -ᵥ q), s.radius⟩ : Sphere (EuclideanSpace ℝ (Fin 2))) ≠
      ⟨q +ᵥ (-perpVec2D (s.center -ᵥ q)), s.radius⟩ := by
  intro heq
  have hcenter : q +ᵥ perpVec2D (s.center -ᵥ q) = q +ᵥ (-perpVec2D (s.center -ᵥ q)) :=
    congr_arg Sphere.center heq
  have hvec : perpVec2D (s.center -ᵥ q) = -perpVec2D (s.center -ᵥ q) := by
    simpa [vadd_eq_add] using hcenter
  have hzero : perpVec2D (s.center -ᵥ q) = 0 := by
    ext i
    have hi := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) hvec
    simp only [PiLp.neg_apply, PiLp.zero_apply] at hi ⊢
    linarith
  have hcq : s.center = q := vsub_eq_zero_iff_eq.mp (perpVec2D_eq_zero_iff.mp hzero)
  have hrad0 : s.radius = 0 := Sphere.center_mem_iff.mp (hcq ▸ hd.right_mem)
  exact hpq (hd.left_eq_right_iff.mpr hrad0)

/-- Sharpness of the non-diameter condition for conjugate-circle uniqueness: when `s.IsDiameter p q`
and `p ≠ q`, `IsConjugateOrthogonalCircle s · q p` has two distinct solutions and therefore fails
uniqueness. -/
theorem not_existsUnique_isConjugateOrthogonalCircle_of_isDiameter
    {s : Sphere (EuclideanSpace ℝ (Fin 2))} {p q : EuclideanSpace ℝ (Fin 2)}
    (hd : s.IsDiameter p q) (hpq : p ≠ q) :
    ¬ ∃! c_conj : Sphere (EuclideanSpace ℝ (Fin 2)),
        IsConjugateOrthogonalCircle s c_conj q p := by
  rintro ⟨c₀, -, huniq⟩
  let c₁ : Sphere (EuclideanSpace ℝ (Fin 2)) := ⟨q +ᵥ perpVec2D (s.center -ᵥ q), s.radius⟩
  let c₂ : Sphere (EuclideanSpace ℝ (Fin 2)) := ⟨q +ᵥ (-perpVec2D (s.center -ᵥ q)), s.radius⟩
  have hc₁ : IsConjugateOrthogonalCircle s c₁ q p :=
    (isConjugateOrthogonalCircle_iff_or_of_isDiameter hd).mpr (.inl rfl)
  have hc₂ : IsConjugateOrthogonalCircle s c₂ q p :=
    (isConjugateOrthogonalCircle_iff_or_of_isDiameter hd).mpr (.inr rfl)
  exact diameter_conjugate_spheres_ne hd hpq ((huniq c₁ hc₁).trans (huniq c₂ hc₂).symm)

/-! ### Rank 2 and Rank 3 extreme curves and role exchange -/

/-- The rank-2 minimal-error extreme circle `ℰ₂^{min}(i₂) = 𝒞₂(i₂)` passing through the optimal
rank-1 pivot points `p, q` and the second row candidate `z`. -/
def rank2MinExtremeCircle (p q z : EuclideanSpace ℝ (Fin 2))
    (h : AffineIndependent ℝ ![p, q, z]) : Sphere (EuclideanSpace ℝ (Fin 2)) :=
  extremeCircle2 p q z h

theorem rank2MinExtremeCircle_def (p q z : EuclideanSpace ℝ (Fin 2))
    (h : AffineIndependent ℝ ![p, q, z]) :
    rank2MinExtremeCircle p q z h = extremeCircle2 p q z h := rfl

/-- The rank-2 maximal-error extreme circle `ℰ₂^{max}(i₂) = 𝒞₂^⊥(y_{j₁*})`, constructed as the
conjugate orthogonal circle to `extremeCircle2 p q z h` passing through `q` with reference `p`. -/
def rank2MaxExtremeCircle (p q z : EuclideanSpace ℝ (Fin 2))
    (h : AffineIndependent ℝ ![p, q, z]) : Sphere (EuclideanSpace ℝ (Fin 2)) :=
  conjugateOrthogonalCircle (extremeCircle2 p q z h) q p

theorem rank2MaxExtremeCircle_def (p q z : EuclideanSpace ℝ (Fin 2))
    (h : AffineIndependent ℝ ![p, q, z]) :
    rank2MaxExtremeCircle p q z h = conjugateOrthogonalCircle (extremeCircle2 p q z h) q p := rfl

/-- `rank2MaxExtremeCircle p q z h` is a conjugate orthogonal circle to `extremeCircle2 p q z h` at
`q` with orientation reference `p`. -/
theorem isConjugateOrthogonalCircle_rank2MaxExtremeCircle (p q z : EuclideanSpace ℝ (Fin 2))
    (h : AffineIndependent ℝ ![p, q, z]) :
    IsConjugateOrthogonalCircle (extremeCircle2 p q z h) (rank2MaxExtremeCircle p q z h) q p :=
  isConjugateOrthogonalCircle_conjugateOrthogonalCircle (mem_extremeCircle2_second p q z h)

/-- The rank-3 maximal-error extreme circle `ℰ₃^{max} = 𝒞₂(i₂*)` passing through `p, q, z`. -/
def rank3MaxExtremeCircle (p q z : EuclideanSpace ℝ (Fin 2))
    (h : AffineIndependent ℝ ![p, q, z]) : Sphere (EuclideanSpace ℝ (Fin 2)) :=
  extremeCircle2 p q z h

theorem rank3MaxExtremeCircle_def (p q z : EuclideanSpace ℝ (Fin 2))
    (h : AffineIndependent ℝ ![p, q, z]) :
    rank3MaxExtremeCircle p q z h = extremeCircle2 p q z h := rfl

/-- The rank-3 minimal-error extreme circle `ℰ₃^{min} = 𝒞₂^⊥(y_{j₁*})` for column selection in
cloud `Y`. -/
def rank3MinExtremeCircle (p q z : EuclideanSpace ℝ (Fin 2))
    (h : AffineIndependent ℝ ![p, q, z]) : Sphere (EuclideanSpace ℝ (Fin 2)) :=
  conjugateOrthogonalCircle (extremeCircle2 p q z h) q p

theorem rank3MinExtremeCircle_def (p q z : EuclideanSpace ℝ (Fin 2))
    (h : AffineIndependent ℝ ![p, q, z]) :
    rank3MinExtremeCircle p q z h = conjugateOrthogonalCircle (extremeCircle2 p q z h) q p := rfl

/-- The rank-3 row-selection conjugate circle `𝒞₂^⊥(x_{i₁*})`, passing through `p` orthogonally to
`extremeCircle2 p q z h` with orientation reference `q`. -/
def rank3RowConjugateCircle (p q z : EuclideanSpace ℝ (Fin 2))
    (h : AffineIndependent ℝ ![p, q, z]) : Sphere (EuclideanSpace ℝ (Fin 2)) :=
  conjugateOrthogonalCircle (extremeCircle2 p q z h) p q

theorem rank3RowConjugateCircle_def (p q z : EuclideanSpace ℝ (Fin 2))
    (h : AffineIndependent ℝ ![p, q, z]) :
    rank3RowConjugateCircle p q z h = conjugateOrthogonalCircle (extremeCircle2 p q z h) p q := rfl

/-- Role exchange from rank 2 to rank 3: the rank-3 maximal-error circle coincides with the rank-2
minimal-error circle `𝒞₂`. -/
@[simp, grind =]
theorem rank3MaxExtremeCircle_eq_rank2MinExtremeCircle (p q z : EuclideanSpace ℝ (Fin 2))
    (h : AffineIndependent ℝ ![p, q, z]) :
    rank3MaxExtremeCircle p q z h = rank2MinExtremeCircle p q z h := rfl

/-- Role exchange from rank 2 to rank 3: the rank-3 minimal-error circle coincides with the rank-2
maximal-error conjugate circle `𝒞₂^⊥(y_{j₁*})`. -/
@[simp, grind =]
theorem rank3MinExtremeCircle_eq_rank2MaxExtremeCircle (p q z : EuclideanSpace ℝ (Fin 2))
    (h : AffineIndependent ℝ ![p, q, z]) :
    rank3MinExtremeCircle p q z h = rank2MaxExtremeCircle p q z h := rfl

/-- The rank-3 row-selection circle `rank3RowConjugateCircle p q z h` is a conjugate orthogonal
circle to `extremeCircle2 p q z h` passing through `p` with orientation reference `q`. -/
theorem isConjugateOrthogonalCircle_rank3RowConjugateCircle (p q z : EuclideanSpace ℝ (Fin 2))
    (h : AffineIndependent ℝ ![p, q, z]) :
    IsConjugateOrthogonalCircle (extremeCircle2 p q z h) (rank3RowConjugateCircle p q z h) p q :=
  isConjugateOrthogonalCircle_conjugateOrthogonalCircle (mem_extremeCircle2_first p q z h)

end ExtremeCircles

/-! ### Concrete non-degenerate planar witnesses -/

section PlanarWitness

/-- First reference pivot `p = (0, 0)` of the concrete planar witness in `ℝ²`. -/
def planarWitnessP : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]

theorem planarWitnessP_def : planarWitnessP = WithLp.toLp 2 ![0, 0] := rfl

@[simp, grind =]
theorem planarWitnessP_apply (i : Fin 2) : planarWitnessP i = (![0, 0] : Fin 2 → ℝ) i := rfl

/-- Second reference pivot `q = (2, 0)` of the concrete planar witness in `ℝ²`. -/
def planarWitnessQ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]

theorem planarWitnessQ_def : planarWitnessQ = WithLp.toLp 2 ![2, 0] := rfl

@[simp, grind =]
theorem planarWitnessQ_apply (i : Fin 2) : planarWitnessQ i = (![2, 0] : Fin 2 → ℝ) i := rfl

/-- Non-collinear, non-right-angled third point `z = (1, 2)` of the concrete planar witness in
`ℝ²`. -/
def planarWitnessZ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]

theorem planarWitnessZ_def : planarWitnessZ = WithLp.toLp 2 ![1, 2] := rfl

@[simp, grind =]
theorem planarWitnessZ_apply (i : Fin 2) : planarWitnessZ i = (![1, 2] : Fin 2 → ℝ) i := rfl

/-- The planar witness triple `![planarWitnessP, planarWitnessQ, planarWitnessZ]` is affinely
independent over `ℝ`. -/
theorem planarWitness_affineIndependent :
    AffineIndependent ℝ ![planarWitnessP, planarWitnessQ, planarWitnessZ] := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 3)]
  refine Fintype.linearIndependent_iff.mpr fun g hg i ↦ ?_
  have huniv :
      (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) = {⟨1, by decide⟩, ⟨2, by decide⟩} := by
    ext ⟨j, hj⟩
    fin_cases j <;> simp at hj ⊢
  rw [huniv, Finset.sum_pair (by decide)] at hg
  have hg0 : g ⟨1, by decide⟩ * 2 + g ⟨2, by decide⟩ * 1 = 0 := by
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hg
    simpa [planarWitnessP, planarWitnessQ, planarWitnessZ] using h0
  have hg1 : g ⟨1, by decide⟩ * 0 + g ⟨2, by decide⟩ * 2 = 0 := by
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hg
    simpa [planarWitnessP, planarWitnessQ, planarWitnessZ] using h1
  rcases i with ⟨idx, hne⟩
  fin_cases idx
  · exact absurd rfl hne
  · change g ⟨1, by decide⟩ = 0; linarith
  · change g ⟨2, by decide⟩ = 0; linarith

/-- The planar witness satisfies `⟪p -ᵥ z, q -ᵥ z⟫_ℝ = 3 ≠ 0`, inhabiting the non-diameter regime
where the conjugate orthogonal circle is unique. -/
theorem planarWitness_inner_ne_zero :
    ⟪planarWitnessP -ᵥ planarWitnessZ, planarWitnessQ -ᵥ planarWitnessZ⟫_ℝ ≠ 0 := by
  rw [vsub_eq_sub, vsub_eq_sub, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [planarWitnessP_apply, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    RCLike.inner_apply, conj_trivial]
  norm_num

/-- Non-vacuity witness: `planarWitnessP`, `planarWitnessQ`, `planarWitnessZ` jointly satisfy affine
independence and the non-right-angle condition, admitting a unique conjugate orthogonal circle of
strictly positive radius. -/
theorem existsUnique_isConjugateOrthogonalCircle_planarWitness :
    0 < (extremeCircle2 planarWitnessP planarWitnessQ planarWitnessZ
          planarWitness_affineIndependent).radius ∧
      ∃! c_conj : Sphere (EuclideanSpace ℝ (Fin 2)),
        IsConjugateOrthogonalCircle
          (extremeCircle2 planarWitnessP planarWitnessQ planarWitnessZ
            planarWitness_affineIndependent)
          c_conj planarWitnessQ planarWitnessP :=
  ⟨extremeCircle2_radius_pos _ _ _ planarWitness_affineIndependent,
   existsUnique_isConjugateOrthogonalCircle_extremeCircle2 _ _ _
     planarWitness_affineIndependent planarWitness_inner_ne_zero⟩

/-- Four-point planar cloud witness `{(0, 0), (1 / 10, 0), (1, 0), (0, 1)}` exercising non-zero
expansion steps in `selectCentralSubset`. -/
def planarCloudWitness : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![0, 0]
  | 1 => WithLp.toLp 2 ![1 / 10, 0]
  | 2 => WithLp.toLp 2 ![1, 0]
  | 3 => WithLp.toLp 2 ![0, 1]

theorem planarCloudWitness_def (i : Fin 4) :
    planarCloudWitness i =
      match i with
      | 0 => WithLp.toLp 2 ![0, 0]
      | 1 => WithLp.toLp 2 ![1 / 10, 0]
      | 2 => WithLp.toLp 2 ![1, 0]
      | 3 => WithLp.toLp 2 ![0, 1] := rfl

@[simp, grind =]
theorem planarCloudWitness_zero : planarCloudWitness 0 = WithLp.toLp 2 ![0, 0] := rfl

@[simp, grind =]
theorem planarCloudWitness_one : planarCloudWitness 1 = WithLp.toLp 2 ![1 / 10, 0] := rfl

@[simp, grind =]
theorem planarCloudWitness_two : planarCloudWitness 2 = WithLp.toLp 2 ![1, 0] := rfl

@[simp, grind =]
theorem planarCloudWitness_three : planarCloudWitness 3 = WithLp.toLp 2 ![0, 1] := rfl

/-- Every point of `planarCloudWitness` lies within distance `2` of pivot `0`, and starting from
`ε_r = 1 / 4` with `targetCard = 3` requires at least one `11 / 10`-expansion step while
terminating with at least `3` selected central indices. -/
theorem planarCloudWitness_selectCentralSubset_spec :
    0 < centralExpansionSteps planarCloudWitness 0 2 (1 / 4) 3 ∧
      3 ≤ (selectCentralSubset planarCloudWitness 0 2 (1 / 4) 3).card := by
  have hbound : ∀ i : Fin 4, ‖planarCloudWitness i - planarCloudWitness 0‖ ≤ 2 := by
    intro i
    fin_cases i
    · simp
    · rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_le_left (by norm_num)]
      simp only [Fin.mk_one, planarCloudWitness_one, planarCloudWitness_zero, PiLp.sub_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs]
      norm_num
    · rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp [planarCloudWitness]
    · rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp [planarCloudWitness]
  have hcard3 : 3 ≤ (selectCentralSubset planarCloudWitness 0 2 (1 / 4) 3).card :=
    le_card_selectCentralSubset (by norm_num) (by norm_num) hbound (by decide)
  refine ⟨Nat.pos_of_ne_zero fun h0 ↦ ?_, hcard3⟩
  have h2_not : (2 : Fin 4) ∉ centralSubset planarCloudWitness 0 2 (1 / 4) := by
    rw [mem_centralSubset_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [planarCloudWitness_two, planarCloudWitness_zero, PiLp.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs]
    norm_num
  have h3_not : (3 : Fin 4) ∉ centralSubset planarCloudWitness 0 2 (1 / 4) := by
    rw [mem_centralSubset_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [planarCloudWitness_three, planarCloudWitness_zero, PiLp.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs]
    norm_num
  have hsub : centralSubset planarCloudWitness 0 2 (1 / 4) ⊆ ({0, 1} : Finset (Fin 4)) := by
    intro i hi
    fin_cases i
    · simp
    · simp
    · exact absurd hi h2_not
    · exact absurd hi h3_not
  have hcard_init : (centralSubset planarCloudWitness 0 2 (1 / 4)).card ≤ 2 :=
    (Finset.card_le_card hsub).trans (by decide)
  have hsel_eq :
      selectCentralSubset planarCloudWitness 0 2 (1 / 4) 3 =
        centralSubset planarCloudWitness 0 2 (1 / 4) := by
    rw [selectCentralSubset_def, selectCentralSubsetRadius_def, h0, pow_zero, one_mul]
  rw [hsel_eq] at hcard3
  lia

end PlanarWitness

end

end Papers.arxiv_2502_03886
