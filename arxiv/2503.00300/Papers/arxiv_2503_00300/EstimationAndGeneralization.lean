module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunyang Liao, Deanna Needell, Hayden
   Schaeffer, "Cauchy Random Features for Operator Learning in Sobolev Space", arXiv:2503.00300
   (v2), https://arxiv.org/abs/2503.00300. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_00300.CauchyFeatureSpace
public import Papers.arxiv_2503_00300.ApproximationError
public import Papers.arxiv_2503_00300.MatrixConcentration

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Fill-In Distance, Estimation Error, and Generalization Error Bounds

Formalizes Section 3.2, Lemma 3.6, Theorem 3.6, and Theorem 3.1 of Chunyang Liao, Deanna Needell,
and Hayden Schaeffer, *Cauchy Random Features for Operator Learning in Sobolev Space*
(`arXiv:2503.00300v2`). All results are proved under standard Lean axioms.

1. **Fill-in distance**: `fillInDistance` defines `h_X = sup_{x ∈ D} min_{j ∈ [m]} ‖x - x_j‖₂`
   on compact domains `D ⊆ ℝ^d`, with nonnegativity and nearest-neighbor attainment.
2. **Voronoi domain partition and Lemma 3.6**: `voronoiCell` partitions `D` into tie-broken
   nearest-neighbor cells bounded in volume by `euclideanUnitBallVol d * h_X^d`, proving the
   deterministic `L²(D)` estimation error bound
   `lintegral_norm_bestRFModel_sub_trainedRFModel_sq_le` with dimensional prefactor
   `C = 2 * euclideanUnitBallVol d = 2 * π^{d/2} / Γ(d/2 + 1)`.
3. **Estimation error bound (Theorem 3.6)**: combines the deterministic Moore–Penrose error
   decomposition `euclidVecNormSqℂ_sub_minNormInterpolant_le` with Gram concentration, coefficient
   `ℓ²` decay, and collocation-point approximation error to establish high-probability bounds on
   `∫_{D} ‖f^*(x) - f^\sharp(x)‖² dx`.
4. **Generalization error bound (Theorem 3.1)**: balances truncation bias and variance at
   `T = ‖f‖_ρ √N` and combines the approximation and estimation error bounds to prove both exact
   and simplified `O(1/N + h_X² + h_X^d)` generalization bounds on `∫_{D} ‖f(x) - f^\sharp(x)‖² dx`.

## Main declarations

- `Papers.arxiv_2503_00300.fillInDistance`,
  `Papers.arxiv_2503_00300.fillInDistance_nonneg`,
  `Papers.arxiv_2503_00300.exists_euclidVecNorm_sub_le_fillInDistance`
- `Papers.arxiv_2503_00300.voronoiCell`,
  `Papers.arxiv_2503_00300.pairwiseDisjoint_voronoiCell`,
  `Papers.arxiv_2503_00300.iUnion_voronoiCell`,
  `Papers.arxiv_2503_00300.euclideanUnitBallVol`,
  `Papers.arxiv_2503_00300.volume_real_voronoiCell_le`,
  `Papers.arxiv_2503_00300.trainedRFModel`,
  `Papers.arxiv_2503_00300.minNormInterpolant`,
  `Papers.arxiv_2503_00300.mulVec_minNormInterpolant_eq`,
  `Papers.arxiv_2503_00300.euclidVecNormSqℂ_minNormInterpolant_le`,
  `Papers.arxiv_2503_00300.euclidVecNormℂ_minNormInterpolant_le`,
  `Papers.arxiv_2503_00300.IsLipschitzOnSet`,
  `Papers.arxiv_2503_00300.lintegral_norm_bestRFModel_sub_trainedRFModel_sq_le`
- `Papers.arxiv_2503_00300.euclidVecNormSqℂ`,
  `Papers.arxiv_2503_00300.euclidVecNormℂ`,
  `Papers.arxiv_2503_00300.bestRFCoeffVec`,
  `Papers.arxiv_2503_00300.euclidVecNormSqℂ_sub_minNormInterpolant_le`,
  `Papers.arxiv_2503_00300.approxErrBound`,
  `Papers.arxiv_2503_00300.coeffDecayBound`,
  `Papers.arxiv_2503_00300.probReal_lintegral_norm_bestRFModel_sub_minNorm_sq_gt_le_on_event`
- `Papers.arxiv_2503_00300.approxErrBound_sqrt_mul_le`,
  `Papers.arxiv_2503_00300.coeffDecayBound_sqrt_mul_le`,
  `Papers.arxiv_2503_00300.probReal_lintegral_norm_sub_minNorm_sq_gt_le_on_event`,
  `Papers.arxiv_2503_00300.probReal_lintegral_norm_sub_minNorm_sq_gt_le_simplified_on_event`

## Source correspondence

- `main.tex` (`arXiv:2503.00300v2`), Section `\ref{Sec:RF}`:
  - Eq. (4), (6), and (9) min-norm interpolation optimality: `minNormInterpolant`,
    `mulVec_minNormInterpolant_eq`, `euclidVecNormSqℂ_minNormInterpolant_le`,
    `euclidVecNormℂ_minNormInterpolant_le`.
  - Definition (Fill-in Distance): `fillInDistance`, `fillInDistance_nonneg`,
    `exists_euclidVecNorm_sub_le_fillInDistance`.
  - Assumption `\ref{Assmps:Lipschitz_RF}`: `IsLipschitzOnSet`.
  - Lemma `\ref{lem_second_term}`: `voronoiCell`, `euclideanUnitBallVol`,
    `volume_real_voronoiCell_le`, `lintegral_norm_bestRFModel_sub_trainedRFModel_sq_le`.
  - Theorem `\ref{rf_term2}`: `euclidVecNormSqℂ_sub_minNormInterpolant_le`,
    `probReal_lintegral_norm_bestRFModel_sub_minNorm_sq_gt_le_on_event`.
  - Theorem `\ref{main_RF}`: `approxErrBound_sqrt_mul_le`, `coeffDecayBound_sqrt_mul_le`,
    `probReal_lintegral_norm_sub_minNorm_sq_gt_le_on_event`,
    `probReal_lintegral_norm_sub_minNorm_sq_gt_le_simplified_on_event`.

## Formalization notes

- In `arXiv:2503.00300v2`, Theorem `\ref{main_RF}` (line 335) updates the log factor to
  `log(2 m / δ)` (while Theorem `\ref{rf_term2}` line 519 still writes `log(m / (2 δ))` and
  `η, δ > 0`, and Theorem `\ref{main_RF}` line 338 still writes `δ, η ∈ (0, 1)`). Both still
  require `η ∈ (0, 1 / 2)` and `δ ∈ (0, 1)` so that `1 - 2 η > 0` in the pseudoinverse
  denominator `2 m / (1 - 2 η)` and `log(2 / δ) > 0`; the Lean formalization uses `C = 56` and
  `log(2 m / δ)` across all `0 < m` (dropping the `9 ≤ m` restriction). Applying Hilbert-space
  Bernstein concentration in `EuclideanSpace ℂ (Fin m)`
  (`probReal_sum_norm_sub_bestRFModel_sq_gt_le`) controls the collocation residual in a single
  `δ`-tail event without `m`-point union bounds, establishing Theorems `\ref{rf_term2}` and
  `\ref{main_RF}` with failure probabilities `3 δ ≤ 4 δ` and `4 δ ≤ 5 δ`, respectively.
- In Lemma `\ref{lem_second_term}` (`arXiv:2503.00300v2`, line 573), the remark updates `ω₁ = 2`
  and `ω₃ = 4 π / 3` for `vol(D_j) ≤ ω_d h_X^d`, while Eq. `\eqref{riemann_error}` replaces
  `2 vol(D_j)` with `C h_X^d`, which requires `C = 2 ω_d = 2 π^{d/2} / Γ(d/2 + 1)` (`C = 4` for
  `d = 1`, `C = 2 π` for `d = 2`, `C = 8 π / 3` for `d = 3`). See
  `Papers/arxiv_2503_00300/README.md#formalization-notes`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal Matrix

namespace Papers.arxiv_2503_00300

/-! ### Fill-in distance -/

section FillInDistance

private noncomputable def minPointDist {d m : ℕ} (hm : 0 < m) (xs : Fin m → Fin d → ℝ)
    (x : Fin d → ℝ) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) fun j ↦ euclidVecNorm (x - xs j)

private lemma minPointDist_nonneg {d m : ℕ} (hm : 0 < m) (xs : Fin m → Fin d → ℝ)
    (x : Fin d → ℝ) : 0 ≤ minPointDist hm xs x := by
  rw [minPointDist, Finset.le_inf'_iff]
  intro j _
  exact euclidVecNorm_nonneg _

private lemma continuous_euclidVecNorm (d : ℕ) :
    Continuous (euclidVecNorm : (Fin d → ℝ) → ℝ) := by
  have hfn : (euclidVecNorm : (Fin d → ℝ) → ℝ) = fun x ↦ Real.sqrt (∑ j : Fin d, (x j) ^ 2) := by
    ext x
    rw [euclidVecNorm_def, euclidVecNormSq_def]
  rw [hfn]
  fun_prop

private lemma continuous_minPointDist {d m : ℕ} (hm : 0 < m) (xs : Fin m → Fin d → ℝ) :
    Continuous (minPointDist hm xs) := by
  have hcont_fn : ∀ j : Fin m, Continuous (fun x : Fin d → ℝ ↦ euclidVecNorm (x - xs j)) :=
    fun j ↦ (continuous_euclidVecNorm d).comp (continuous_id.sub continuous_const)
  have hgen : ∀ (s : Finset (Fin m)) (hs : s.Nonempty),
      Continuous (fun x : Fin d → ℝ ↦ s.inf' hs fun j ↦ euclidVecNorm (x - xs j)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro hs; simp at hs
    | insert a t ha ih =>
      intro _
      rcases t.eq_empty_or_nonempty with rfl | ht
      · simpa using hcont_fn a
      · have heq :
            (fun x : Fin d → ℝ ↦ (insert a t).inf' (insert_nonempty a t) fun j ↦
              euclidVecNorm (x - xs j)) =
            fun x ↦ min (euclidVecNorm (x - xs a))
              (t.inf' ht fun j ↦ euclidVecNorm (x - xs j)) := by
          ext x
          exact Finset.inf'_insert (f := fun j ↦ euclidVecNorm (x - xs j)) ht
        rw [heq]
        exact (hcont_fn a).min (ih ht)
  exact hgen Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩)

private lemma bddAbove_minPointDist_image {d m : ℕ} {D : Set (Fin d → ℝ)} (hD : IsCompact D)
    (hm : 0 < m) (xs : Fin m → Fin d → ℝ) : BddAbove (minPointDist hm xs '' D) :=
  (hD.image (continuous_minPointDist hm xs)).bddAbove

/-- Fill-in distance `h_X = sup_{x ∈ D} min_{j : Fin m} ‖x - xs j‖₂` of collocation points `xs`
in domain `D` (`0` when `m = 0`). -/
noncomputable def fillInDistance {d m : ℕ} (D : Set (Fin d → ℝ)) (xs : Fin m → Fin d → ℝ) : ℝ :=
  if hm : 0 < m then
    sSup ((fun x ↦ Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) fun j ↦
      euclidVecNorm (x - xs j)) '' D)
  else 0

/-- Definitional expansion of `fillInDistance`. -/
theorem fillInDistance_def {d m : ℕ} (D : Set (Fin d → ℝ)) (xs : Fin m → Fin d → ℝ) :
    fillInDistance D xs =
      if hm : 0 < m then
        sSup ((fun x ↦ Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) fun j ↦
          euclidVecNorm (x - xs j)) '' D)
      else 0 := rfl

/-- Nonnegativity of `fillInDistance`. -/
theorem fillInDistance_nonneg {d m : ℕ} (D : Set (Fin d → ℝ)) (xs : Fin m → Fin d → ℝ) :
    0 ≤ fillInDistance D xs := by
  rw [fillInDistance_def]
  split_ifs with hm
  · refine Real.sSup_nonneg ?_
    rintro _ ⟨x, _, rfl⟩
    exact minPointDist_nonneg hm xs x
  · exact le_rfl

/-- On a compact domain `D`, every point `x ∈ D` lies within Euclidean distance
`fillInDistance D xs` of at least one collocation point `xs j`. -/
theorem exists_euclidVecNorm_sub_le_fillInDistance {d m : ℕ} {D : Set (Fin d → ℝ)}
    (hD : IsCompact D) {xs : Fin m → Fin d → ℝ} (hm : 0 < m) {x : Fin d → ℝ} (hx : x ∈ D) :
    ∃ j : Fin m, euclidVecNorm (x - xs j) ≤ fillInDistance D xs := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ
    (fun k : Fin m ↦ euclidVecNorm (x - xs k)) hne
  refine ⟨j, ?_⟩
  have hmin : euclidVecNorm (x - xs j) ≤ minPointDist hm xs x := by
    rw [minPointDist, Finset.le_inf'_iff]
    intro k _
    exact hj k (Finset.mem_univ k)
  refine hmin.trans ?_
  rw [fillInDistance_def]
  split_ifs
  exact le_csSup (bddAbove_minPointDist_image hD hm xs) ⟨x, hx, rfl⟩

end FillInDistance

/-! ### Voronoi domain partition and Lemma 3.6 -/

section VoronoiAndLemma36

/-- Tie-broken Voronoi cell `D_j ⊆ D` of the `j`-th collocation point `xs j`: points `x ∈ D`
closest to `xs j` in Euclidean distance, breaking ties in favor of the smallest index `j`. -/
noncomputable def voronoiCell {d m : ℕ} (D : Set (Fin d → ℝ)) (xs : Fin m → Fin d → ℝ)
    (j : Fin m) : Set (Fin d → ℝ) :=
  {x ∈ D | (∀ k : Fin m, euclidVecNorm (x - xs j) ≤ euclidVecNorm (x - xs k)) ∧
    (∀ k : Fin m, k < j → euclidVecNorm (x - xs j) < euclidVecNorm (x - xs k))}

/-- Definitional expansion of `voronoiCell`. -/
theorem voronoiCell_def {d m : ℕ} (D : Set (Fin d → ℝ)) (xs : Fin m → Fin d → ℝ)
    (j : Fin m) :
    voronoiCell D xs j =
      {x ∈ D | (∀ k : Fin m, euclidVecNorm (x - xs j) ≤ euclidVecNorm (x - xs k)) ∧
        (∀ k : Fin m, k < j → euclidVecNorm (x - xs j) < euclidVecNorm (x - xs k))} := rfl

/-- Membership characterization for `voronoiCell`. -/
@[simp, grind =]
theorem mem_voronoiCell_iff {d m : ℕ} {D : Set (Fin d → ℝ)} {xs : Fin m → Fin d → ℝ}
    {j : Fin m} {x : Fin d → ℝ} :
    x ∈ voronoiCell D xs j ↔ x ∈ D ∧
      (∀ k : Fin m, euclidVecNorm (x - xs j) ≤ euclidVecNorm (x - xs k)) ∧
      (∀ k : Fin m, k < j → euclidVecNorm (x - xs j) < euclidVecNorm (x - xs k)) :=
  Iff.rfl

/-- Distinct Voronoi cells `voronoiCell D xs j₁` and `voronoiCell D xs j₂` (`j₁ ≠ j₂`) are
disjoint. -/
theorem pairwiseDisjoint_voronoiCell {d m : ℕ} (D : Set (Fin d → ℝ)) (xs : Fin m → Fin d → ℝ) :
    Set.PairwiseDisjoint Set.univ (voronoiCell D xs) := by
  intro j₁ _ j₂ _ hne
  change Disjoint (voronoiCell D xs j₁) (voronoiCell D xs j₂)
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact not_lt_of_ge (hx₁.2.1 j₂) (hx₂.2.2 j₁ hlt)
  · exact not_lt_of_ge (hx₂.2.1 j₁) (hx₁.2.2 j₂ hgt)

/-- For nonempty index set (`0 < m`), the Voronoi cells `voronoiCell D xs j` (`j : Fin m`) cover
`D`. -/
theorem iUnion_voronoiCell {d m : ℕ} (hm : 0 < m) (D : Set (Fin d → ℝ))
    (xs : Fin m → Fin d → ℝ) :
    (⋃ j : Fin m, voronoiCell D xs j) = D := by
  ext x
  simp only [Set.mem_iUnion, mem_voronoiCell_iff]
  refine ⟨fun ⟨_, hxD, _⟩ ↦ hxD, fun hxD ↦ ?_⟩
  let S : Finset (Fin m) :=
    Finset.univ.filter fun j ↦ ∀ k : Fin m, euclidVecNorm (x - xs j) ≤ euclidVecNorm (x - xs k)
  have hne_univ : (Finset.univ : Finset (Fin m)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_min_image Finset.univ
    (fun k : Fin m ↦ euclidVecNorm (x - xs k)) hne_univ
  have hS_ne : S.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, fun k ↦
    hj₀ k (Finset.mem_univ k)⟩⟩
  let j : Fin m := S.min' hS_ne
  have hj_mem : j ∈ S := Finset.min'_mem S hS_ne
  have hj_min : ∀ k : Fin m, euclidVecNorm (x - xs j) ≤ euclidVecNorm (x - xs k) :=
    (Finset.mem_filter.mp hj_mem).2
  refine ⟨j, hxD, hj_min, fun k hkj ↦ ?_⟩
  refine lt_of_le_of_ne (hj_min k) ?_
  intro heq
  have hk_mem : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, fun l ↦
    heq.symm.le.trans (hj_min l)⟩
  exact absurd hkj (not_lt_of_ge (Finset.min'_le S k hk_mem))

/-- Measurability of each Voronoi cell `voronoiCell D xs j` when `D` is measurable. -/
theorem measurableSet_voronoiCell {d m : ℕ} {D : Set (Fin d → ℝ)} (hD : MeasurableSet D)
    (xs : Fin m → Fin d → ℝ) (j : Fin m) :
    MeasurableSet (voronoiCell D xs j) := by
  have hcont : ∀ k : Fin m, Continuous (fun x : Fin d → ℝ ↦ euclidVecNorm (x - xs k)) :=
    fun k ↦ (continuous_euclidVecNorm d).comp (continuous_id.sub continuous_const)
  have hm1 : MeasurableSet (⋂ k : Fin m,
      {x : Fin d → ℝ | euclidVecNorm (x - xs j) ≤ euclidVecNorm (x - xs k)}) :=
    MeasurableSet.iInter fun k ↦ measurableSet_le (hcont j).measurable (hcont k).measurable
  have hm2 : MeasurableSet (⋂ k : Fin m, ⋂ (_ : k < j),
      {x : Fin d → ℝ | euclidVecNorm (x - xs j) < euclidVecNorm (x - xs k)}) :=
    MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_lt (hcont j).measurable (hcont k).measurable
  have hset : voronoiCell D xs j = D ∩
      ((⋂ k : Fin m, {x : Fin d → ℝ | euclidVecNorm (x - xs j) ≤ euclidVecNorm (x - xs k)}) ∩
       (⋂ k : Fin m, ⋂ (_ : k < j),
         {x : Fin d → ℝ | euclidVecNorm (x - xs j) < euclidVecNorm (x - xs k)})) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, voronoiCell_def]
  rw [hset]
  exact hD.inter (hm1.inter hm2)

/-- Every point `x ∈ voronoiCell D xs j` on a compact domain `D` satisfies
`euclidVecNorm (x - xs j) ≤ fillInDistance D xs`. -/
theorem voronoiCell_subset_closedBall_euclid {d m : ℕ} {D : Set (Fin d → ℝ)} (hD : IsCompact D)
    {xs : Fin m → Fin d → ℝ} {j : Fin m} {x : Fin d → ℝ} (hx : x ∈ voronoiCell D xs j) :
    euclidVecNorm (x - xs j) ≤ fillInDistance D xs := by
  have hm : 0 < m := Fin.pos j
  obtain ⟨k, hk⟩ := exists_euclidVecNorm_sub_le_fillInDistance hD hm hx.1
  exact (hx.2.1 k).trans hk

/-- Volume `ω_d = π^{d/2} / Γ(d/2 + 1)` of the `d`-dimensional Euclidean unit ball. -/
noncomputable def euclideanUnitBallVol (d : ℕ) : ℝ :=
  Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)

/-- Definitional expansion of `euclideanUnitBallVol`. -/
theorem euclideanUnitBallVol_def (d : ℕ) :
    euclideanUnitBallVol d = Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1) := rfl

/-- Positivity of `euclideanUnitBallVol d` for every dimension `d : ℕ`. -/
theorem euclideanUnitBallVol_pos (d : ℕ) : 0 < euclideanUnitBallVol d := by
  rw [euclideanUnitBallVol_def]
  exact div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) d)
    (Real.Gamma_pos_of_pos (by positivity))

private lemma norm_toLp_sub_toLp_eq_euclidVecNorm {d : ℕ} (x y : Fin d → ℝ) :
    ‖WithLp.toLp 2 x - WithLp.toLp 2 y‖ = euclidVecNorm (x - y) := by
  rw [euclidVecNorm_def, euclidVecNormSq_def]
  refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
  rw [PiLp.norm_sq_eq_of_L2, Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)]
  refine sum_congr rfl fun r _ ↦ ?_
  simp [Real.norm_eq_abs, sq_abs]

/-- Lebesgue measure upper bound `volume.real (voronoiCell D xs j) ≤ euclideanUnitBallVol d * h_X^d`
on each Voronoi cell of a compact domain `D ⊆ ℝ^d`. -/
theorem volume_real_voronoiCell_le {d m : ℕ} {D : Set (Fin d → ℝ)} (hD : IsCompact D)
    (xs : Fin m → Fin d → ℝ) (j : Fin m) :
    volume.real (voronoiCell D xs j) ≤ euclideanUnitBallVol d * fillInDistance D xs ^ d := by
  have hsub : voronoiCell D xs j ⊆
      (@WithLp.toLp 2 (Fin d → ℝ)) ⁻¹'
        Metric.closedBall (WithLp.toLp 2 (xs j)) (fillInDistance D xs) := by
    intro x hx
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm,
      norm_toLp_sub_toLp_eq_euclidVecNorm]
    exact voronoiCell_subset_closedBall_euclid hD hx
  have hmp : MeasurePreserving (@WithLp.toLp 2 (Fin d → ℝ)) volume volume :=
    PiLp.volume_preserving_toLp (ι := Fin d)
  have hball_meas : NullMeasurableSet
      (Metric.closedBall (WithLp.toLp 2 (xs j)) (fillInDistance D xs)) volume :=
    measurableSet_closedBall.nullMeasurableSet
  have hpre : volume ((@WithLp.toLp 2 (Fin d → ℝ)) ⁻¹'
      Metric.closedBall (WithLp.toLp 2 (xs j)) (fillInDistance D xs)) =
      ENNReal.ofReal (fillInDistance D xs) ^ d * ENNReal.ofReal (euclideanUnitBallVol d) := by
    rcases eq_or_ne d 0 with rfl | hd
    · have huniv : Metric.closedBall (WithLp.toLp 2 (xs j)) (fillInDistance D xs) = Set.univ := by
        ext y
        simp only [Metric.mem_closedBall, Set.mem_univ, iff_true]
        have hy : y = WithLp.toLp 2 (xs j) := Subsingleton.elim y (WithLp.toLp 2 (xs j))
        rw [hy, dist_self]
        exact fillInDistance_nonneg D xs
      rw [huniv, Set.preimage_univ, volume_pi, Measure.pi_univ, Finset.univ_eq_empty,
        Finset.prod_empty, pow_zero, one_mul, euclideanUnitBallVol_def]
      simp [Real.Gamma_one]
    · have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
      rw [hmp.measure_preimage hball_meas, EuclideanSpace.volume_closedBall,
        Fintype.card_fin, euclideanUnitBallVol_def]
  have hle_enn : volume (voronoiCell D xs j) ≤
      ENNReal.ofReal (euclideanUnitBallVol d * fillInDistance D xs ^ d) := by
    refine (measure_mono hsub).trans_eq ?_
    rw [hpre, ENNReal.ofReal_mul (euclideanUnitBallVol_pos d).le,
      ENNReal.ofReal_pow (fillInDistance_nonneg D xs), mul_comm]
  rw [Measure.real]
  exact ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg (euclideanUnitBallVol_pos d).le (pow_nonneg (fillInDistance_nonneg D xs) d))
    hle_enn

/-- Trained random feature model `f^\sharp(x) = ∑ k : Fin N, c k * exp(i ⟨ωs k, x⟩)`. -/
noncomputable def trainedRFModel {d N : ℕ} (ωs : Fin N → Fin d → ℝ) (c : Fin N → ℂ)
    (x : Fin d → ℝ) : ℂ :=
  ∑ k : Fin N, c k * Complex.exp (Complex.I * ∑ j : Fin d, (ωs k j : ℂ) * (x j : ℂ))

/-- Unapplied definitional expansion of `trainedRFModel`. -/
theorem trainedRFModel_def {d N : ℕ} (ωs : Fin N → Fin d → ℝ) (c : Fin N → ℂ) :
    trainedRFModel ωs c = fun x ↦
      ∑ k : Fin N, c k * Complex.exp (Complex.I * ∑ j : Fin d, (ωs k j : ℂ) * (x j : ℂ)) := rfl

/-- Pointwise evaluation of `trainedRFModel`. -/
@[simp, grind =]
theorem trainedRFModel_apply {d N : ℕ} (ωs : Fin N → Fin d → ℝ) (c : Fin N → ℂ)
    (x : Fin d → ℝ) :
    trainedRFModel ωs c x =
      ∑ k : Fin N, c k * Complex.exp (Complex.I * ∑ j : Fin d, (ωs k j : ℂ) * (x j : ℂ)) := rfl

/-- Continuity of `trainedRFModel ωs c`. -/
@[fun_prop]
theorem continuous_trainedRFModel {d N : ℕ} (ωs : Fin N → Fin d → ℝ) (c : Fin N → ℂ) :
    Continuous (trainedRFModel ωs c) := by
  rw [trainedRFModel_def]
  fun_prop

/-- At any collocation point `xs j`, `trainedRFModel ωs c (xs j)` equals the `j`-th entry of the
matrix-vector product `(randomFeatureMatrix xs ωs) *ᵥ c`. -/
theorem trainedRFModel_collocation_eq {d m N : ℕ} (xs : Fin m → Fin d → ℝ)
    (ωs : Fin N → Fin d → ℝ) (c : Fin N → ℂ) (j : Fin m) :
    trainedRFModel ωs c (xs j) = (randomFeatureMatrix xs ωs *ᵥ c) j := by
  rw [trainedRFModel_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [randomFeatureMatrix_apply, mul_comm]

/-- Minimum-norm interpolant `c^\sharp = moorePenroseMatrix A *ᵥ y = A* (A A*)⁻¹ *ᵥ y`. -/
noncomputable def minNormInterpolant {m N : ℕ} (A : Matrix (Fin m) (Fin N) ℂ)
    (y : Fin m → ℂ) : Fin N → ℂ :=
  moorePenroseMatrix A *ᵥ y

/-- Definitional expansion of `minNormInterpolant`. -/
theorem minNormInterpolant_def {m N : ℕ} (A : Matrix (Fin m) (Fin N) ℂ) (y : Fin m → ℂ) :
    minNormInterpolant A y = moorePenroseMatrix A *ᵥ y := rfl

/-- When `A * Aᴴ` is invertible, `minNormInterpolant A y` solves `A *ᵥ c = y`. -/
theorem mulVec_minNormInterpolant_eq_of_isUnit {m N : ℕ} (A : Matrix (Fin m) (Fin N) ℂ)
    (y : Fin m → ℂ) (hunit : IsUnit (A * Aᴴ)) :
    A *ᵥ minNormInterpolant A y = y := by
  have hdet : IsUnit (A * Aᴴ).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  rw [minNormInterpolant_def, Matrix.mulVec_mulVec, moorePenroseMatrix_def, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- Under Gram concentration `‖N⁻¹ A A* - I_m‖₂ ≤ 2 η < 1`, `minNormInterpolant A y` solves
`A *ᵥ c = y` (Eq. (4), (6), (9)). -/
theorem mulVec_minNormInterpolant_eq {m N : ℕ} (A : Matrix (Fin m) (Fin N) ℂ) (y : Fin m → ℂ)
    {η : ℝ} (hη1 : 2 * η < 1)
    (hgram : matrixL2Norm ((N : ℂ)⁻¹ • (A * Aᴴ) - 1) ≤ 2 * η) :
    A *ᵥ minNormInterpolant A y = y :=
  mulVec_minNormInterpolant_eq_of_isUnit A y (isUnit_mul_conjTranspose_of_gram_close hη1 hgram)

/-- Lipschitz continuity of a complex-valued function `g` on domain `D ⊆ ℝ^d` with constant `L`
in the Euclidean norm (Assumption 3.1). -/
def IsLipschitzOnSet {d : ℕ} (D : Set (Fin d → ℝ)) (L : ℝ) (g : (Fin d → ℝ) → ℂ) : Prop :=
  ∀ x₁ ∈ D, ∀ x₂ ∈ D, ‖g x₁ - g x₂‖ ≤ L * euclidVecNorm (x₁ - x₂)

/-- Unapplied definitional expansion of `IsLipschitzOnSet`. -/
theorem isLipschitzOnSet_def {d : ℕ} (D : Set (Fin d → ℝ)) (L : ℝ) :
    IsLipschitzOnSet D L =
      fun g ↦ ∀ x₁ ∈ D, ∀ x₂ ∈ D, ‖g x₁ - g x₂‖ ≤ L * euclidVecNorm (x₁ - x₂) := rfl

/-- Characterization of `IsLipschitzOnSet`. -/
@[simp, grind =]
theorem isLipschitzOnSet_iff {d : ℕ} {D : Set (Fin d → ℝ)} {L : ℝ}
    {g : (Fin d → ℝ) → ℂ} :
    IsLipschitzOnSet D L g ↔
      ∀ x₁ ∈ D, ∀ x₂ ∈ D, ‖g x₁ - g x₂‖ ≤ L * euclidVecNorm (x₁ - x₂) := Iff.rfl

/-- Squared Euclidean `ℓ²` norm `∑ k, ‖v k‖²` of a complex vector `v : Fin n → ℂ`. -/
noncomputable def euclidVecNormSqℂ {n : ℕ} (v : Fin n → ℂ) : ℝ := ∑ k : Fin n, ‖v k‖ ^ 2

/-- Definitional expansion of `euclidVecNormSqℂ`. -/
theorem euclidVecNormSqℂ_def {n : ℕ} (v : Fin n → ℂ) :
    euclidVecNormSqℂ v = ∑ k : Fin n, ‖v k‖ ^ 2 := rfl

/-- Nonnegativity of `euclidVecNormSqℂ`. -/
theorem euclidVecNormSqℂ_nonneg {n : ℕ} (v : Fin n → ℂ) : 0 ≤ euclidVecNormSqℂ v :=
  sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Euclidean `ℓ²` norm `√(∑ k, ‖v k‖²)` of a complex vector `v : Fin n → ℂ`. -/
noncomputable def euclidVecNormℂ {n : ℕ} (v : Fin n → ℂ) : ℝ :=
  Real.sqrt (euclidVecNormSqℂ v)

/-- Definitional expansion of `euclidVecNormℂ`. -/
theorem euclidVecNormℂ_def {n : ℕ} (v : Fin n → ℂ) :
    euclidVecNormℂ v = Real.sqrt (euclidVecNormSqℂ v) := rfl

/-- Nonnegativity of `euclidVecNormℂ`. -/
theorem euclidVecNormℂ_nonneg {n : ℕ} (v : Fin n → ℂ) : 0 ≤ euclidVecNormℂ v :=
  Real.sqrt_nonneg _

/-- Squaring `euclidVecNormℂ` recovers `euclidVecNormSqℂ`. -/
@[simp, grind =]
theorem euclidVecNormℂ_sq {n : ℕ} (v : Fin n → ℂ) :
    euclidVecNormℂ v ^ 2 = euclidVecNormSqℂ v :=
  Real.sq_sqrt (euclidVecNormSqℂ_nonneg v)

/-- **Minimum-norm optimality (`IsUnit` form):** when `A * Aᴴ` is invertible, every `c` satisfying
`A *ᵥ c = y` satisfies `‖minNormInterpolant A y‖₂² ≤ ‖c‖₂²`. -/
theorem euclidVecNormSqℂ_minNormInterpolant_le_of_isUnit {m N : ℕ} (A : Matrix (Fin m) (Fin N) ℂ)
    (y : Fin m → ℂ) (hunit : IsUnit (A * Aᴴ)) {c : Fin N → ℂ} (hc : A *ᵥ c = y) :
    euclidVecNormSqℂ (minNormInterpolant A y) ≤ euclidVecNormSqℂ c := by
  set cSharp := minNormInterpolant A y
  set z : Fin m → ℂ := (A * Aᴴ)⁻¹ *ᵥ y
  set d : Fin N → ℂ := c - cSharp
  have hcSharp_eq : cSharp = Aᴴ *ᵥ z := by
    rw [show cSharp = moorePenroseMatrix A *ᵥ y from rfl, moorePenroseMatrix_def,
      Matrix.mulVec_mulVec]
  have hd_ker : A *ᵥ d = 0 := by
    rw [show d = c - cSharp from rfl, Matrix.mulVec_sub, hc,
      mulVec_minNormInterpolant_eq_of_isUnit A y hunit, sub_self]
  have horth : ∑ k : Fin N, star (cSharp k) * d k = 0 := by
    have hcs : ∀ k : Fin N, star (cSharp k) = ∑ j : Fin m, A j k * star (z j) := fun k ↦ by
      rw [hcSharp_eq, Matrix.mulVec, dotProduct, star_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [star_mul', Matrix.conjTranspose_apply, star_star, mul_comm]
    simp_rw [hcs, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hfac : (∑ k : Fin N, A j k * star (z j) * d k) = star (z j) * (A *ᵥ d) j := by
      simp_rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hfac, hd_ker, Pi.zero_apply, mul_zero]
  have hnorm_add : ∀ a b : ℂ, ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * (star a * b).re :=
    fun a b ↦ by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp [Complex.normSq_apply]
      ring
  have hsq_eq : euclidVecNormSqℂ c = euclidVecNormSqℂ cSharp + euclidVecNormSqℂ d := by
    have hc_eq : ∀ k : Fin N, c k = cSharp k + d k := fun k ↦ by simp [d]
    rw [euclidVecNormSqℂ_def, euclidVecNormSqℂ_def, euclidVecNormSqℂ_def]
    simp_rw [hc_eq, hnorm_add, Finset.sum_add_distrib, ← Finset.mul_sum, ← Complex.re_sum, horth,
      Complex.zero_re, mul_zero, add_zero]
  have hd_nn : 0 ≤ euclidVecNormSqℂ d := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

/-- **Minimum-norm optimality (Eq. (4), (6), (9)):** under `‖N⁻¹ A A* - I_m‖₂ ≤ 2 η < 1`,
`minNormInterpolant A y = A† y` minimizes `‖c‖₂²` among all solutions of `A *ᵥ c = y`. -/
theorem euclidVecNormSqℂ_minNormInterpolant_le {m N : ℕ} (A : Matrix (Fin m) (Fin N) ℂ)
    (y : Fin m → ℂ) {η : ℝ} (hη1 : 2 * η < 1)
    (hgram : matrixL2Norm ((N : ℂ)⁻¹ • (A * Aᴴ) - 1) ≤ 2 * η) {c : Fin N → ℂ}
    (hc : A *ᵥ c = y) :
    euclidVecNormSqℂ (minNormInterpolant A y) ≤ euclidVecNormSqℂ c :=
  euclidVecNormSqℂ_minNormInterpolant_le_of_isUnit A y
    (isUnit_mul_conjTranspose_of_gram_close hη1 hgram) hc

/-- **Minimum-norm optimality (`ℓ²` norm, Eq. (4), (6), (9)):** under `‖N⁻¹ A A* - I_m‖₂ ≤ 2 η < 1`,
`euclidVecNormℂ (minNormInterpolant A y) ≤ euclidVecNormℂ c` whenever `A *ᵥ c = y`. -/
theorem euclidVecNormℂ_minNormInterpolant_le {m N : ℕ} (A : Matrix (Fin m) (Fin N) ℂ)
    (y : Fin m → ℂ) {η : ℝ} (hη1 : 2 * η < 1)
    (hgram : matrixL2Norm ((N : ℂ)⁻¹ • (A * Aᴴ) - 1) ≤ 2 * η) {c : Fin N → ℂ}
    (hc : A *ᵥ c = y) :
    euclidVecNormℂ (minNormInterpolant A y) ≤ euclidVecNormℂ c :=
  Real.sqrt_le_sqrt (euclidVecNormSqℂ_minNormInterpolant_le A y hη1 hgram hc)

private lemma norm_toLp_ℂ_sq_eq {n : ℕ} (v : Fin n → ℂ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = euclidVecNormSqℂ v := by
  rw [EuclideanSpace.norm_sq_eq, euclidVecNormSqℂ_def]

private lemma euclidVecNormSqℂ_mulVec_le {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ)
    (v : Fin n → ℂ) :
    euclidVecNormSqℂ (M *ᵥ v) ≤ matrixL2Norm M ^ 2 * euclidVecNormSqℂ v := by
  rw [← norm_toLp_ℂ_sq_eq, ← norm_toLp_ℂ_sq_eq]
  have hlin : Matrix.toEuclideanLin M (WithLp.toLp 2 v) = WithLp.toLp 2 (M *ᵥ v) := by
    rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp]
  have hle : ‖WithLp.toLp 2 (M *ᵥ v)‖ ≤ matrixL2Norm M * ‖WithLp.toLp 2 v‖ := by
    rw [← hlin]
    exact norm_toEuclideanLin_le_matrixL2Norm M (WithLp.toLp 2 v)
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hle 2

/-- Coefficient vector `c^* = (bestRFCoeff d γ fHat T N (ωs k))_{k : Fin N}` of `bestRFModel`. -/
noncomputable def bestRFCoeffVec (d : ℕ) (γ : ℝ≥0) (fHat : (Fin d → ℝ) → ℂ) (T : ℝ)
    (N : ℕ) (ωs : Fin N → Fin d → ℝ) : Fin N → ℂ :=
  fun k ↦ bestRFCoeff d γ fHat T N (ωs k)

/-- Definitional expansion of `bestRFCoeffVec`. -/
theorem bestRFCoeffVec_def (d : ℕ) (γ : ℝ≥0) (fHat : (Fin d → ℝ) → ℂ) (T : ℝ)
    (N : ℕ) (ωs : Fin N → Fin d → ℝ) :
    bestRFCoeffVec d γ fHat T N ωs = fun k ↦ bestRFCoeff d γ fHat T N (ωs k) := rfl

/-- Componentwise evaluation of `bestRFCoeffVec`. -/
@[simp, grind =]
theorem bestRFCoeffVec_apply (d : ℕ) (γ : ℝ≥0) (fHat : (Fin d → ℝ) → ℂ) (T : ℝ)
    (N : ℕ) (ωs : Fin N → Fin d → ℝ) (k : Fin N) :
    bestRFCoeffVec d γ fHat T N ωs k = bestRFCoeff d γ fHat T N (ωs k) := rfl

/-- Continuity of `bestRFModel d γ fHat T N ωs`. -/
@[fun_prop]
theorem continuous_bestRFModel (d : ℕ) (γ : ℝ≥0) (fHat : (Fin d → ℝ) → ℂ) (T : ℝ)
    (N : ℕ) (ωs : Fin N → Fin d → ℝ) :
    Continuous (bestRFModel d γ fHat T N ωs) := by
  rw [bestRFModel_def]
  fun_prop

/-- At any collocation point `xs j`, `bestRFModel` equals the `j`-th entry of
`randomFeatureMatrix xs ωs *ᵥ bestRFCoeffVec d γ fHat T N ωs`. -/
theorem bestRFModel_collocation_eq {d m N : ℕ} (γ : ℝ≥0) (fHat : (Fin d → ℝ) → ℂ) (T : ℝ)
    (xs : Fin m → Fin d → ℝ) (ωs : Fin N → Fin d → ℝ) (j : Fin m) :
    bestRFModel d γ fHat T N ωs (xs j) =
      (randomFeatureMatrix xs ωs *ᵥ bestRFCoeffVec d γ fHat T N ωs) j := by
  rw [bestRFModel_eq_sum_bestRFCoeff, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [randomFeatureMatrix_apply, bestRFCoeffVec_apply, mul_comm]

/-- **Lemma 3.6 (`lem_second_term`)**: deterministic `L²(D)` estimation error bound in terms of
the fill-in distance `h_X = fillInDistance D xs`, Lipschitz constant `L_f`, and coefficient
error `‖c^* - c^\sharp‖₂²`, with explicit geometric constant `2 * euclideanUnitBallVol d`. -/
theorem lintegral_norm_bestRFModel_sub_trainedRFModel_sq_le
    {d m N : ℕ} {γ : ℝ≥0} (fHat : (Fin d → ℝ) → ℂ) (T : ℝ)
    {D : Set (Fin d → ℝ)} (hD : IsCompact D) (hD_meas : MeasurableSet D)
    (hm : 0 < m) (xs : Fin m → Fin d → ℝ) (hxs : ∀ j : Fin m, xs j ∈ D)
    (ωs : Fin N → Fin d → ℝ) (c : Fin N → ℂ) {L_f : ℝ} (hL_f : 0 ≤ L_f)
    (hlip : IsLipschitzOnSet D L_f
      (fun x ↦ bestRFModel d γ fHat T N ωs x - trainedRFModel ωs c x)) :
    (∫ x in D, ‖bestRFModel d γ fHat T N ωs x - trainedRFModel ωs c x‖ ^ 2) ≤
      2 * L_f ^ 2 * fillInDistance D xs ^ 2 * volume.real D +
        (2 * euclideanUnitBallVol d) * fillInDistance D xs ^ d *
          matrixL2Norm (randomFeatureMatrix xs ωs) ^ 2 *
          euclidVecNormSqℂ (bestRFCoeffVec d γ fHat T N ωs - c) := by
  let g : (Fin d → ℝ) → ℝ :=
    fun x ↦ ‖bestRFModel d γ fHat T N ωs x - trainedRFModel ωs c x‖ ^ 2
  have hg_cont : Continuous g :=
    (((continuous_bestRFModel d γ fHat T N ωs).sub
      (continuous_trainedRFModel ωs c)).norm).pow 2
  have hg_intD : IntegrableOn g D :=
    hg_cont.continuousOn.integrableOn_compact' hD hD_meas
  have hcell_sub : ∀ j : Fin m, voronoiCell D xs j ⊆ D := fun j _ hx ↦ hx.1
  have hg_intCell : ∀ j : Fin m, IntegrableOn g (voronoiCell D xs j) :=
    fun j ↦ hg_intD.mono_set (hcell_sub j)
  have hpart : ∫ x in D, g x = ∑ j : Fin m, ∫ x in voronoiCell D xs j, g x := by
    have hD_eq : D = ⋃ j : Fin m, voronoiCell D xs j := (iUnion_voronoiCell hm D xs).symm
    conv_lhs => rw [hD_eq]
    exact integral_iUnion_fintype (fun j ↦ measurableSet_voronoiCell hD_meas xs j)
      (fun j₁ j₂ hne ↦ pairwiseDisjoint_voronoiCell D xs (Set.mem_univ j₁)
        (Set.mem_univ j₂) hne)
      hg_intCell
  have hcell_bd : ∀ j : Fin m, (∫ x in voronoiCell D xs j, g x) ≤
      2 * L_f ^ 2 * fillInDistance D xs ^ 2 * volume.real (voronoiCell D xs j) +
        2 * volume.real (voronoiCell D xs j) *
          ‖bestRFModel d γ fHat T N ωs (xs j) - trainedRFModel ωs c (xs j)‖ ^ 2 := by
    intro j
    let rhs : (Fin d → ℝ) → ℝ := fun _ ↦
      2 * L_f ^ 2 * fillInDistance D xs ^ 2 +
        2 * ‖bestRFModel d γ fHat T N ωs (xs j) - trainedRFModel ωs c (xs j)‖ ^ 2
    have hcell_fin : volume (voronoiCell D xs j) < ⊤ :=
      (measure_mono (hcell_sub j)).trans_lt hD.measure_lt_top
    have hmono : (∫ x in voronoiCell D xs j, g x) ≤
        ∫ x in voronoiCell D xs j, rhs x := by
      refine setIntegral_mono_on (hg_intCell j)
        (integrableOn_const (C := 2 * L_f ^ 2 * fillInDistance D xs ^ 2 +
          2 * ‖bestRFModel d γ fHat T N ωs (xs j) - trainedRFModel ωs c (xs j)‖ ^ 2)
          hcell_fin.ne)
        (measurableSet_voronoiCell hD_meas xs j) fun x hx ↦ ?_
      have hlip_x : ‖(bestRFModel d γ fHat T N ωs x - trainedRFModel ωs c x) -
          (bestRFModel d γ fHat T N ωs (xs j) - trainedRFModel ωs c (xs j))‖ ≤
          L_f * euclidVecNorm (x - xs j) :=
        hlip x hx.1 (xs j) (hxs j)
      have hdist_x : euclidVecNorm (x - xs j) ≤ fillInDistance D xs :=
        voronoiCell_subset_closedBall_euclid hD hx
      have htri : ‖bestRFModel d γ fHat T N ωs x - trainedRFModel ωs c x‖ ≤
          L_f * fillInDistance D xs +
            ‖bestRFModel d γ fHat T N ωs (xs j) - trainedRFModel ωs c (xs j)‖ := by
        have h1 := norm_le_norm_sub_add
          (bestRFModel d γ fHat T N ωs x - trainedRFModel ωs c x)
          (bestRFModel d γ fHat T N ωs (xs j) - trainedRFModel ωs c (xs j))
        have h2 : L_f * euclidVecNorm (x - xs j) ≤ L_f * fillInDistance D xs :=
          mul_le_mul_of_nonneg_left hdist_x hL_f
        linarith
      have hsq : g x ≤ (L_f * fillInDistance D xs +
          ‖bestRFModel d γ fHat T N ωs (xs j) - trainedRFModel ωs c (xs j)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      have h2ab : (L_f * fillInDistance D xs +
          ‖bestRFModel d γ fHat T N ωs (xs j) - trainedRFModel ωs c (xs j)‖) ^ 2 ≤
          2 * (L_f * fillInDistance D xs) ^ 2 +
            2 * ‖bestRFModel d γ fHat T N ωs (xs j) - trainedRFModel ωs c (xs j)‖ ^ 2 := by
        nlinarith [sq_nonneg (L_f * fillInDistance D xs -
          ‖bestRFModel d γ fHat T N ωs (xs j) - trainedRFModel ωs c (xs j)‖)]
      dsimp only [rhs]
      nlinarith [hsq, h2ab]
    refine hmono.trans_eq ?_
    rw [setIntegral_const, smul_eq_mul]
    ring
  have hsum_vol : ∑ j : Fin m, volume.real (voronoiCell D xs j) = volume.real D := by
    rw [← measureReal_iUnion_fintype
        (fun j₁ j₂ hne ↦ pairwiseDisjoint_voronoiCell D xs (Set.mem_univ j₁)
          (Set.mem_univ j₂) hne)
        (fun j ↦ measurableSet_voronoiCell hD_meas xs j)
        (fun j ↦ ((measure_mono (hcell_sub j)).trans_lt hD.measure_lt_top).ne),
      iUnion_voronoiCell hm D xs]
  have hsum_pts : ∑ j : Fin m,
      ‖bestRFModel d γ fHat T N ωs (xs j) - trainedRFModel ωs c (xs j)‖ ^ 2 =
      euclidVecNormSqℂ (randomFeatureMatrix xs ωs *ᵥ (bestRFCoeffVec d γ fHat T N ωs - c)) := by
    rw [euclidVecNormSqℂ_def]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [bestRFModel_collocation_eq, trainedRFModel_collocation_eq, ← Pi.sub_apply,
      ← Matrix.mulVec_sub]
  calc
    (∫ x in D, g x) = ∑ j : Fin m, ∫ x in voronoiCell D xs j, g x := hpart
    _ ≤ ∑ j : Fin m, (2 * L_f ^ 2 * fillInDistance D xs ^ 2 * volume.real (voronoiCell D xs j) +
          2 * volume.real (voronoiCell D xs j) *
            ‖bestRFModel d γ fHat T N ωs (xs j) - trainedRFModel ωs c (xs j)‖ ^ 2) :=
        sum_le_sum fun j _ ↦ hcell_bd j
    _ = 2 * L_f ^ 2 * fillInDistance D xs ^ 2 * (∑ j : Fin m, volume.real (voronoiCell D xs j)) +
          ∑ j : Fin m, 2 * volume.real (voronoiCell D xs j) *
            ‖bestRFModel d γ fHat T N ωs (xs j) - trainedRFModel ωs c (xs j)‖ ^ 2 := by
        rw [sum_add_distrib, ← Finset.mul_sum]
    _ ≤ 2 * L_f ^ 2 * fillInDistance D xs ^ 2 * volume.real D +
          ∑ j : Fin m, (2 * euclideanUnitBallVol d * fillInDistance D xs ^ d) *
            ‖bestRFModel d γ fHat T N ωs (xs j) - trainedRFModel ωs c (xs j)‖ ^ 2 := by
        rw [hsum_vol]
        have hsum2 : ∑ j : Fin m, 2 * volume.real (voronoiCell D xs j) *
            ‖bestRFModel d γ fHat T N ωs (xs j) - trainedRFModel ωs c (xs j)‖ ^ 2 ≤
            ∑ j : Fin m, (2 * euclideanUnitBallVol d * fillInDistance D xs ^ d) *
              ‖bestRFModel d γ fHat T N ωs (xs j) - trainedRFModel ωs c (xs j)‖ ^ 2 := by
          refine sum_le_sum fun j _ ↦ ?_
          have hv : 2 * volume.real (voronoiCell D xs j) ≤
              2 * euclideanUnitBallVol d * fillInDistance D xs ^ d := by
            linarith [volume_real_voronoiCell_le hD xs j]
          exact mul_le_mul_of_nonneg_right hv (sq_nonneg _)
        linarith
    _ = 2 * L_f ^ 2 * fillInDistance D xs ^ 2 * volume.real D +
          2 * euclideanUnitBallVol d * fillInDistance D xs ^ d *
            (∑ j : Fin m,
              ‖bestRFModel d γ fHat T N ωs (xs j) - trainedRFModel ωs c (xs j)‖ ^ 2) := by
        rw [← Finset.mul_sum]
    _ = 2 * L_f ^ 2 * fillInDistance D xs ^ 2 * volume.real D +
          2 * euclideanUnitBallVol d * fillInDistance D xs ^ d *
            euclidVecNormSqℂ
              (randomFeatureMatrix xs ωs *ᵥ (bestRFCoeffVec d γ fHat T N ωs - c)) := by
        rw [hsum_pts]
    _ ≤ 2 * L_f ^ 2 * fillInDistance D xs ^ 2 * volume.real D +
          2 * euclideanUnitBallVol d * fillInDistance D xs ^ d *
            (matrixL2Norm (randomFeatureMatrix xs ωs) ^ 2 *
              euclidVecNormSqℂ (bestRFCoeffVec d γ fHat T N ωs - c)) := by
        have hgeom_nn : 0 ≤ 2 * euclideanUnitBallVol d * fillInDistance D xs ^ d :=
          mul_nonneg (mul_nonneg zero_le_two (euclideanUnitBallVol_pos d).le)
            (pow_nonneg (fillInDistance_nonneg D xs) d)
        have hmul2 := mul_le_mul_of_nonneg_left
          (euclidVecNormSqℂ_mulVec_le (randomFeatureMatrix xs ωs)
            (bestRFCoeffVec d γ fHat T N ωs - c)) hgeom_nn
        linarith
    _ = 2 * L_f ^ 2 * fillInDistance D xs ^ 2 * volume.real D +
          (2 * euclideanUnitBallVol d) * fillInDistance D xs ^ d *
            matrixL2Norm (randomFeatureMatrix xs ωs) ^ 2 *
            euclidVecNormSqℂ (bestRFCoeffVec d γ fHat T N ωs - c) := by
        ring

end VoronoiAndLemma36

/-! ### Estimation error bound (Theorem 3.6) -/

section Theorem36

/-- Deterministic pseudoinverse coefficient error split:
`‖c^* - A† y‖₂² ≤ 2 ‖A†‖₂² ‖A c^* - y‖₂² + 2 ‖A† A - I_N‖₂² ‖c^*‖₂²`. -/
theorem euclidVecNormSqℂ_sub_minNormInterpolant_le {m N : ℕ} (A : Matrix (Fin m) (Fin N) ℂ)
    (cStar : Fin N → ℂ) (y : Fin m → ℂ) :
    euclidVecNormSqℂ (cStar - minNormInterpolant A y) ≤
      2 * matrixL2Norm (moorePenroseMatrix A) ^ 2 * euclidVecNormSqℂ (A *ᵥ cStar - y) +
        2 * matrixL2Norm (moorePenroseMatrix A * A - 1) ^ 2 * euclidVecNormSqℂ cStar := by
  have hsplit : cStar - minNormInterpolant A y =
      moorePenroseMatrix A *ᵥ (A *ᵥ cStar - y) - (moorePenroseMatrix A * A - 1) *ᵥ cStar := by
    rw [minNormInterpolant_def, Matrix.mulVec_sub, Matrix.sub_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_mulVec]
    abel
  have htri : euclidVecNormSqℂ (cStar - minNormInterpolant A y) ≤
      2 * euclidVecNormSqℂ (moorePenroseMatrix A *ᵥ (A *ᵥ cStar - y)) +
        2 * euclidVecNormSqℂ ((moorePenroseMatrix A * A - 1) *ᵥ cStar) := by
    rw [hsplit, euclidVecNormSqℂ_def, euclidVecNormSqℂ_def, euclidVecNormSqℂ_def,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    simp only [Pi.sub_apply]
    have hnorm : ‖(moorePenroseMatrix A *ᵥ (A *ᵥ cStar - y)) k -
        ((moorePenroseMatrix A * A - 1) *ᵥ cStar) k‖ ≤
        ‖(moorePenroseMatrix A *ᵥ (A *ᵥ cStar - y)) k‖ +
          ‖((moorePenroseMatrix A * A - 1) *ᵥ cStar) k‖ := norm_sub_le _ _
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    nlinarith [sq_nonneg (‖(moorePenroseMatrix A *ᵥ (A *ᵥ cStar - y)) k‖ -
      ‖((moorePenroseMatrix A * A - 1) *ᵥ cStar) k‖)]
  have h1 := mul_le_mul_of_nonneg_left
    (euclidVecNormSqℂ_mulVec_le (moorePenroseMatrix A) (A *ᵥ cStar - y)) zero_le_two
  have h2 := mul_le_mul_of_nonneg_left
    (euclidVecNormSqℂ_mulVec_le (moorePenroseMatrix A * A - 1) cStar) zero_le_two
  linarith

/-- Approximation error quantity `I_1(‖f‖_ρ, T, N, δ)` from Theorems 3.2 and 3.6. -/
noncomputable def approxErrBound (rhoSq T : ℝ) (N : ℕ) (δ : ℝ) : ℝ :=
  2 * rhoSq ^ 2 / T ^ 2 + 32 * T ^ 2 * Real.log (2 / δ) ^ 2 / (N : ℝ) ^ 2 +
    4 * rhoSq * Real.log (2 / δ) / (N : ℝ)

/-- Definitional expansion of `approxErrBound`. -/
theorem approxErrBound_def (rhoSq T : ℝ) (N : ℕ) (δ : ℝ) :
    approxErrBound rhoSq T N δ =
      2 * rhoSq ^ 2 / T ^ 2 + 32 * T ^ 2 * Real.log (2 / δ) ^ 2 / (N : ℝ) ^ 2 +
        4 * rhoSq * Real.log (2 / δ) / (N : ℝ) := rfl

/-- Nonnegativity of `approxErrBound` for `0 ≤ rhoSq` and `δ ∈ (0, 1)`. -/
theorem approxErrBound_nonneg {rhoSq T : ℝ} (hrho : 0 ≤ rhoSq) (N : ℕ) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) : 0 ≤ approxErrBound rhoSq T N δ := by
  have hlog : 0 < Real.log (2 / δ) := Real.log_pos (by rw [one_lt_div hδ0]; linarith)
  rw [approxErrBound_def]
  positivity

/-- Coefficient `ℓ²` decay quantity `I_2(‖f‖_ρ, T, N, δ)` from Lemma 3.7 and Theorem 3.6. -/
noncomputable def coeffDecayBound (rhoSq T : ℝ) (N : ℕ) (δ : ℝ) : ℝ :=
  rhoSq + 4 * T ^ 2 * Real.log (2 / δ) / (N : ℝ) +
    Real.sqrt (2 * T ^ 2 * rhoSq * Real.log (2 / δ) / (N : ℝ))

/-- Definitional expansion of `coeffDecayBound`. -/
theorem coeffDecayBound_def (rhoSq T : ℝ) (N : ℕ) (δ : ℝ) :
    coeffDecayBound rhoSq T N δ =
      rhoSq + 4 * T ^ 2 * Real.log (2 / δ) / (N : ℝ) +
        Real.sqrt (2 * T ^ 2 * rhoSq * Real.log (2 / δ) / (N : ℝ)) := rfl

/-- Nonnegativity of `coeffDecayBound` for `0 ≤ rhoSq` and `δ ∈ (0, 1)`. -/
theorem coeffDecayBound_nonneg {rhoSq T : ℝ} (hrho : 0 ≤ rhoSq) (N : ℕ) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) : 0 ≤ coeffDecayBound rhoSq T N δ := by
  have hlog : 0 < Real.log (2 / δ) := Real.log_pos (by rw [one_lt_div hδ0]; linarith)
  rw [coeffDecayBound_def]
  positivity

private lemma lintegral_bestRFModel_sub_minNorm_deterministic
    {d m N : ℕ} {γ : ℝ≥0} (f : CauchyFeatureSpec d γ) {T η δ_pt δ_c : ℝ}
    (hm : 0 < m) (hN : 0 < N) (hη0 : 0 < η) (hη1 : 2 * η < 1)
    {D : Set (Fin d → ℝ)} (hD : IsCompact D) (hD_meas : MeasurableSet D)
    (xs : Fin m → Fin d → ℝ) (hxs : ∀ j : Fin m, xs j ∈ D)
    (ωs : Fin N → Fin d → ℝ) {L_f : ℝ} (hL_f : 0 ≤ L_f)
    (hlip : IsLipschitzOnSet D L_f
      (fun x ↦ bestRFModel d γ f.fourierDensity T N ωs x -
        trainedRFModel ωs (minNormInterpolant (randomFeatureMatrix xs ωs) (fun j ↦ f (xs j))) x))
    (hgram : matrixL2Norm ((N : ℂ)⁻¹ •
      (randomFeatureMatrix xs ωs * (randomFeatureMatrix xs ωs).conjTranspose) - 1) ≤ 2 * η)
    (hdecay : ∑ k : Fin N, ‖bestRFCoeff d γ f.fourierDensity T N (ωs k)‖ ^ 2 ≤
      (N : ℝ)⁻¹ * coeffDecayBound (rhoNormSq d γ f.fourierDensity) T N δ_c)
    (hcolloc : ∑ j : Fin m,
      ‖f (xs j) - bestRFModel d γ f.fourierDensity T N ωs (xs j)‖ ^ 2 ≤
      (m : ℝ) * approxErrBound (rhoNormSq d γ f.fourierDensity) T N δ_pt)
    (hδpt0 : 0 < δ_pt) (hδpt1 : δ_pt < 1) :
    (∫ x in D, ‖bestRFModel d γ f.fourierDensity T N ωs x -
      trainedRFModel ωs
        (minNormInterpolant (randomFeatureMatrix xs ωs) (fun j ↦ f (xs j))) x‖ ^ 2) ≤
      2 * L_f ^ 2 * fillInDistance D xs ^ 2 * volume.real D +
        (2 * euclideanUnitBallVol d) * fillInDistance D xs ^ d * (1 + 2 * η) *
          (2 * (m : ℝ) / (1 - 2 * η) *
            approxErrBound (rhoNormSq d γ f.fourierDensity) T N δ_pt +
            2 * coeffDecayBound (rhoNormSq d γ f.fourierDensity) T N δ_c) := by
  set A := randomFeatureMatrix xs ωs
  set y : Fin m → ℂ := fun j ↦ f (xs j)
  set cSharp := minNormInterpolant A y
  set cStar := bestRFCoeffVec d γ f.fourierDensity T N ωs
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h1m2η_pos : 0 < 1 - 2 * η := sub_pos.mpr hη1
  have hA_sq : matrixL2Norm A ^ 2 ≤ (N : ℝ) * (1 + 2 * η) :=
    matrixL2Norm_sq_le_of_gram_close hη0.le hη1 hgram
  have hAdag_sq : matrixL2Norm (moorePenroseMatrix A) ^ 2 ≤ ((N : ℝ) * (1 - 2 * η))⁻¹ :=
    matrixL2Norm_moorePenroseMatrix_sq_le hη1 hgram
  have hproj : matrixL2Norm (moorePenroseMatrix A * A - 1) ^ 2 ≤ 1 := by
    have h1 := matrixL2Norm_moorePenroseMatrix_mul_sub_one_le A
    have h0 := matrixL2Norm_nonneg (moorePenroseMatrix A * A - 1)
    nlinarith
  have hres : euclidVecNormSqℂ (A *ᵥ cStar - y) ≤
      (m : ℝ) * approxErrBound (rhoNormSq d γ f.fourierDensity) T N δ_pt := by
    refine le_trans ?_ hcolloc
    rw [euclidVecNormSqℂ_def]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    simp only [Pi.sub_apply, y]
    rw [← bestRFModel_collocation_eq γ f.fourierDensity T xs ωs j, norm_sub_rev]
  have hcstar_sq : euclidVecNormSqℂ cStar ≤
      (N : ℝ)⁻¹ * coeffDecayBound (rhoNormSq d γ f.fourierDensity) T N δ_c := by
    simpa [euclidVecNormSqℂ_def, cStar, bestRFCoeffVec_apply] using hdecay
  have hc_diff : euclidVecNormSqℂ (cStar - cSharp) ≤
      ((N : ℝ) * (1 - 2 * η))⁻¹ *
        (2 * (m : ℝ) * approxErrBound (rhoNormSq d γ f.fourierDensity) T N δ_pt) +
        (N : ℝ)⁻¹ * (2 * coeffDecayBound (rhoNormSq d γ f.fourierDensity) T N δ_c) := by
    have hsplit := euclidVecNormSqℂ_sub_minNormInterpolant_le A cStar y
    have hterm1 : 2 * matrixL2Norm (moorePenroseMatrix A) ^ 2 * euclidVecNormSqℂ (A *ᵥ cStar - y) ≤
        ((N : ℝ) * (1 - 2 * η))⁻¹ *
          (2 * (m : ℝ) * approxErrBound (rhoNormSq d γ f.fourierDensity) T N δ_pt) := by
      have hnonneg : 0 ≤ (m : ℝ) * approxErrBound (rhoNormSq d γ f.fourierDensity) T N δ_pt :=
        mul_nonneg (Nat.cast_nonneg m)
          (approxErrBound_nonneg (rhoNormSq_nonneg d γ f.fourierDensity) N hδpt0 hδpt1)
      have hmul := mul_le_mul hAdag_sq hres (euclidVecNormSqℂ_nonneg _)
        (inv_nonneg.mpr (mul_nonneg hN_pos.le h1m2η_pos.le))
      linarith
    have hterm2 : 2 * matrixL2Norm (moorePenroseMatrix A * A - 1) ^ 2 * euclidVecNormSqℂ cStar ≤
        (N : ℝ)⁻¹ * (2 * coeffDecayBound (rhoNormSq d γ f.fourierDensity) T N δ_c) := by
      have hmul := mul_le_mul hproj hcstar_sq (euclidVecNormSqℂ_nonneg _) zero_le_one
      linarith
    linarith
  have hAc_mul : matrixL2Norm A ^ 2 * euclidVecNormSqℂ (cStar - cSharp) ≤
      (1 + 2 * η) * (2 * (m : ℝ) / (1 - 2 * η) *
        approxErrBound (rhoNormSq d γ f.fourierDensity) T N δ_pt +
        2 * coeffDecayBound (rhoNormSq d γ f.fourierDensity) T N δ_c) := by
    have hmul1 : matrixL2Norm A ^ 2 * euclidVecNormSqℂ (cStar - cSharp) ≤
        ((N : ℝ) * (1 + 2 * η)) * (((N : ℝ) * (1 - 2 * η))⁻¹ *
          (2 * (m : ℝ) * approxErrBound (rhoNormSq d γ f.fourierDensity) T N δ_pt) +
          (N : ℝ)⁻¹ * (2 * coeffDecayBound (rhoNormSq d γ f.fourierDensity) T N δ_c)) :=
      mul_le_mul hA_sq hc_diff (euclidVecNormSqℂ_nonneg _) (mul_nonneg hN_pos.le (by linarith))
    refine hmul1.trans_eq ?_
    field_simp [hN_pos.ne', h1m2η_pos.ne']
  have hL36 := lintegral_norm_bestRFModel_sub_trainedRFModel_sq_le f.fourierDensity T hD hD_meas
    hm xs hxs ωs cSharp hL_f hlip
  have hgeom_nn : 0 ≤ (2 * euclideanUnitBallVol d) * fillInDistance D xs ^ d :=
    mul_nonneg (mul_nonneg zero_le_two (euclideanUnitBallVol_pos d).le)
      (pow_nonneg (fillInDistance_nonneg D xs) d)
  have hstep := mul_le_mul_of_nonneg_left hAc_mul hgeom_nn
  linarith

/-- **Theorem 3.6 (`rf_term2`, exact `I_1(δ), I_2(δ)` form on the Lipschitz event)**: with
`0 < m`, `56 η⁻² m log(2m/δ) ≤ N`, `K⁻¹ log(m/η) ≤ γ`, `η ∈ (0, 1/2)`, `δ ∈ (0, 1)`, and Lipschitz
constant `L_f ≥ 0`, the joint event that `‖f^* - f^\sharp‖²_{L²(D)}` exceeds
`2 L_f² h_X² vol(D) + (2 ω_d) h_X^d (1 + 2 η) (2 m / (1 - 2 η) * I_1(δ) + 2 I_2(δ))` and
`f^* - f^\sharp` is `L_f`-Lipschitz on `D` has probability at most `3 * δ ≤ 4 * δ`. -/
theorem probReal_lintegral_norm_bestRFModel_sub_minNorm_sq_gt_le_on_event
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d m N : ℕ} {γ : ℝ≥0} (f : CauchyFeatureSpec d γ) {T K δ η L_f : ℝ}
    {D : Set (Fin d → ℝ)} (hD : IsCompact D) (hD_meas : MeasurableSet D)
    (hm : 0 < m) (hN : 0 < N) (hK : 0 < K) (hγ : γ ≠ 0) (hT : 0 < T)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hη0 : 0 < η) (hη1 : 2 * η < 1)
    (hL_f : 0 ≤ L_f) (xs : Fin m → Fin d → ℝ) (hxs : ∀ j : Fin m, xs j ∈ D)
    (hsep : IsSeparatedPoints K xs)
    (hcondN : 56 * η⁻¹ ^ 2 * (m : ℝ) * Real.log (2 * (m : ℝ) / δ) ≤ (N : ℝ))
    (hcondγ : K⁻¹ * Real.log ((m : ℝ) / η) ≤ (γ : ℝ))
    {ωs : Fin N → Ω → Fin d → ℝ}
    (h_indep : iIndepFun ωs P) (h_law : ∀ k : Fin N, HasLaw (ωs k) (tensorCauchyMeasure d γ) P) :
    P.real {ω | 2 * L_f ^ 2 * fillInDistance D xs ^ 2 * volume.real D +
        (2 * euclideanUnitBallVol d) * fillInDistance D xs ^ d * (1 + 2 * η) *
          (2 * (m : ℝ) / (1 - 2 * η) *
            approxErrBound (rhoNormSq d γ f.fourierDensity) T N δ +
            2 * coeffDecayBound (rhoNormSq d γ f.fourierDensity) T N δ) <
      ∫ x in D, ‖bestRFModel d γ f.fourierDensity T N (fun k ↦ ωs k ω) x -
        trainedRFModel (fun k ↦ ωs k ω)
          (minNormInterpolant (randomFeatureMatrix xs (fun k ↦ ωs k ω))
            (fun j ↦ f (xs j))) x‖ ^ 2 ∧
      IsLipschitzOnSet D L_f (fun x ↦
        bestRFModel d γ f.fourierDensity T N (fun k ↦ ωs k ω) x -
        trainedRFModel (fun k ↦ ωs k ω)
          (minNormInterpolant (randomFeatureMatrix xs (fun k ↦ ωs k ω))
            (fun j ↦ f (xs j))) x)} ≤ 3 * δ := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have hη_lt1 : η < 1 := by linarith
  let E_gram : Set Ω := {ω | 2 * η < matrixL2Norm ((N : ℂ)⁻¹ •
    (randomFeatureMatrix xs (fun k ↦ ωs k ω) *
      (randomFeatureMatrix xs (fun k ↦ ωs k ω)).conjTranspose) - 1)}
  let E_decay : Set Ω := {ω | (N : ℝ)⁻¹ * coeffDecayBound (rhoNormSq d γ f.fourierDensity) T N δ <
    ∑ k : Fin N, ‖bestRFCoeff d γ f.fourierDensity T N (ωs k ω)‖ ^ 2}
  let E_colloc : Set Ω := {ω | (m : ℝ) * approxErrBound (rhoNormSq d γ f.fourierDensity) T N δ <
    ∑ j : Fin m,
      ‖f (xs j) - bestRFModel d γ f.fourierDensity T N (fun k ↦ ωs k ω) (xs j)‖ ^ 2}
  have hsub : {ω | 2 * L_f ^ 2 * fillInDistance D xs ^ 2 * volume.real D +
      (2 * euclideanUnitBallVol d) * fillInDistance D xs ^ d * (1 + 2 * η) *
        (2 * (m : ℝ) / (1 - 2 * η) *
          approxErrBound (rhoNormSq d γ f.fourierDensity) T N δ +
          2 * coeffDecayBound (rhoNormSq d γ f.fourierDensity) T N δ) <
      ∫ x in D, ‖bestRFModel d γ f.fourierDensity T N (fun k ↦ ωs k ω) x -
        trainedRFModel (fun k ↦ ωs k ω)
          (minNormInterpolant (randomFeatureMatrix xs (fun k ↦ ωs k ω))
            (fun j ↦ f (xs j))) x‖ ^ 2 ∧
      IsLipschitzOnSet D L_f (fun x ↦
        bestRFModel d γ f.fourierDensity T N (fun k ↦ ωs k ω) x -
        trainedRFModel (fun k ↦ ωs k ω)
          (minNormInterpolant (randomFeatureMatrix xs (fun k ↦ ωs k ω))
            (fun j ↦ f (xs j))) x)} ⊆
      E_gram ∪ (E_decay ∪ E_colloc) := by
    intro ω ⟨hω, hlip_ω⟩
    by_contra hnot
    simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_lt, E_gram, E_decay, E_colloc] at hnot
    rcases hnot with ⟨hgram, hdecay, hcolloc⟩
    have hdet := lintegral_bestRFModel_sub_minNorm_deterministic f hm hN hη0 hη1 hD hD_meas
      xs hxs (fun k ↦ ωs k ω) hL_f hlip_ω hgram hdecay hcolloc hδ0 hδ1
    exact absurd hω (not_lt_of_ge hdet)
  have hP_gram : P.real E_gram ≤ δ :=
    probReal_randomFeatureGram_sub_one_gt_le_of_fiftySix hN hK hγ hδ0 hδ1 hη0 hη_lt1
      hsep hcondN hcondγ h_indep h_law
  have hP_decay : P.real E_decay ≤ δ := by
    simpa only [E_decay, coeffDecayBound_def] using
      probReal_sum_norm_bestRFCoeff_sq_gt_le f hT hN hδ0 hδ1 h_indep h_law
  have hP_colloc : P.real E_colloc ≤ δ := by
    simpa only [E_colloc, approxErrBound_def] using
      probReal_sum_norm_sub_bestRFModel_sq_gt_le f hT hN hδ0 hδ1 xs h_indep h_law
  have hu1 : P.real (E_gram ∪ (E_decay ∪ E_colloc)) ≤
      P.real E_gram + P.real (E_decay ∪ E_colloc) := measureReal_union_le _ _
  have hu2 : P.real (E_decay ∪ E_colloc) ≤ P.real E_decay + P.real E_colloc :=
    measureReal_union_le _ _
  have hmono := measureReal_mono (μ := P) hsub
  linarith

end Theorem36

/-! ### Generalization error bound (Theorem 3.1) -/

section Theorem31

private lemma one_half_lt_log_two_div {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (1 / 2 : ℝ) < Real.log (2 / δ) := by
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hle : Real.log 2 ≤ Real.log (2 / δ) :=
    Real.log_le_log zero_lt_two ((le_div_iff₀ hδ0).mpr (by linarith))
  exact hlog2.trans_le hle

private lemma log_div_le_four_mul_log_div_sq {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Real.log (2 / δ) ≤ 2 * Real.log (2 / δ) ^ 2 := by
  have h := one_half_lt_log_two_div hδ0 hδ1
  nlinarith

/-- Simplification of `approxErrBound` at `T = ‖f‖_ρ √N`:
`I_1 = 2‖f‖_ρ² / N + 32‖f‖_ρ² log(2/δ)² / N + 4‖f‖_ρ² log(2/δ) / N ≤ 96 ‖f‖_ρ² log(2/δ)² / N`. -/
theorem approxErrBound_sqrt_mul_le {rhoSq : ℝ} (hrho : 0 ≤ rhoSq) {N : ℕ} (hN : 0 < N)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    approxErrBound rhoSq (Real.sqrt rhoSq * Real.sqrt N) N δ =
      (2 * rhoSq + 32 * rhoSq * Real.log (2 / δ) ^ 2 + 4 * rhoSq * Real.log (2 / δ)) / (N : ℝ) ∧
    approxErrBound rhoSq (Real.sqrt rhoSq * Real.sqrt N) N δ ≤
      96 * rhoSq * Real.log (2 / δ) ^ 2 / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hT_sq : (Real.sqrt rhoSq * Real.sqrt N) ^ 2 = rhoSq * (N : ℝ) := by
    rw [mul_pow, Real.sq_sqrt hrho, Real.sq_sqrt hN_pos.le]
  have hhalf : (1 / 2 : ℝ) < Real.log (2 / δ) := one_half_lt_log_two_div hδ0 hδ1
  have h1 : (1 : ℝ) ≤ 4 * Real.log (2 / δ) ^ 2 := by nlinarith
  have h2 : Real.log (2 / δ) ≤ 2 * Real.log (2 / δ) ^ 2 := by nlinarith
  rcases hrho.eq_or_lt with rfl | hrho_pos
  · simp [approxErrBound_def]
  · have hT_sq_ne : (Real.sqrt rhoSq * Real.sqrt N) ^ 2 ≠ 0 := by
      rw [hT_sq]; exact (mul_pos hrho_pos hN_pos).ne'
    have heq : approxErrBound rhoSq (Real.sqrt rhoSq * Real.sqrt N) N δ =
        (2 * rhoSq + 32 * rhoSq * Real.log (2 / δ) ^ 2 +
          4 * rhoSq * Real.log (2 / δ)) / (N : ℝ) := by
      rw [approxErrBound_def, hT_sq]
      field_simp [hN_pos.ne', hrho_pos.ne']
    refine ⟨heq, ?_⟩
    rw [heq]
    refine div_le_div_of_nonneg_right ?_ hN_pos.le
    nlinarith [mul_le_mul_of_nonneg_left h1 hrho, mul_le_mul_of_nonneg_left h2 hrho]

/-- Simplification of `coeffDecayBound` at `T = ‖f‖_ρ √N`:
`I_2 = ‖f‖_ρ² + 4‖f‖_ρ² log(2/δ) + √(2 log(2/δ)) ‖f‖_ρ² ≤ 12 log(2/δ) ‖f‖_ρ²`. -/
theorem coeffDecayBound_sqrt_mul_le {rhoSq : ℝ} (hrho : 0 ≤ rhoSq) {N : ℕ} (hN : 0 < N)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    coeffDecayBound rhoSq (Real.sqrt rhoSq * Real.sqrt N) N δ =
      rhoSq + 4 * rhoSq * Real.log (2 / δ) + Real.sqrt (2 * Real.log (2 / δ)) * rhoSq ∧
    coeffDecayBound rhoSq (Real.sqrt rhoSq * Real.sqrt N) N δ ≤
      12 * Real.log (2 / δ) * rhoSq := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hT_sq : (Real.sqrt rhoSq * Real.sqrt N) ^ 2 = rhoSq * (N : ℝ) := by
    rw [mul_pow, Real.sq_sqrt hrho, Real.sq_sqrt hN_pos.le]
  have hhalf : (1 / 2 : ℝ) < Real.log (2 / δ) := one_half_lt_log_two_div hδ0 hδ1
  have hsqrt : Real.sqrt (2 * Real.log (2 / δ)) ≤ 6 * Real.log (2 / δ) := by
    have h_nn : 0 ≤ 6 * Real.log (2 / δ) := by linarith
    refine (Real.sqrt_le_iff).mpr ⟨h_nn, ?_⟩
    nlinarith
  have heq : coeffDecayBound rhoSq (Real.sqrt rhoSq * Real.sqrt N) N δ =
      rhoSq + 4 * rhoSq * Real.log (2 / δ) + Real.sqrt (2 * Real.log (2 / δ)) * rhoSq := by
    rw [coeffDecayBound_def, hT_sq]
    have hterm1 : 4 * (rhoSq * (N : ℝ)) * Real.log (2 / δ) / (N : ℝ) =
        4 * rhoSq * Real.log (2 / δ) := by
      field_simp [hN_pos.ne']
    have hterm2 : Real.sqrt (2 * (rhoSq * (N : ℝ)) * rhoSq * Real.log (2 / δ) / (N : ℝ)) =
        Real.sqrt (2 * Real.log (2 / δ)) * rhoSq := by
      rw [show 2 * (rhoSq * (N : ℝ)) * rhoSq * Real.log (2 / δ) / (N : ℝ) =
          (2 * Real.log (2 / δ)) * rhoSq ^ 2 by field_simp [hN_pos.ne'],
        Real.sqrt_mul (by linarith), Real.sqrt_sq hrho]
    rw [hterm1, hterm2]
  refine ⟨heq, ?_⟩
  rw [heq]
  nlinarith [mul_le_mul_of_nonneg_right hsqrt hrho]

private lemma lintegral_norm_sub_trainedRFModel_sq_le_two_mul
    {d N : ℕ} {γ : ℝ≥0} (f : CauchyFeatureSpec d γ) (T : ℝ)
    {D : Set (Fin d → ℝ)} (hD : IsCompact D) (hD_meas : MeasurableSet D)
    (ωs : Fin N → Fin d → ℝ) (c : Fin N → ℂ) :
    (∫ x in D, ‖f x - trainedRFModel ωs c x‖ ^ 2) ≤
      2 * (∫ x in D, ‖f x - bestRFModel d γ f.fourierDensity T N ωs x‖ ^ 2) +
        2 * (∫ x in D,
          ‖bestRFModel d γ f.fourierDensity T N ωs x - trainedRFModel ωs c x‖ ^ 2) := by
  have hf_cont : Continuous f := by
    have hfn : (f : (Fin d → ℝ) → ℂ) = fun x ↦ ∫ ξ, featureRatio d γ f.fourierDensity ξ *
        Complex.exp (Complex.I * ∑ j : Fin d, (ξ j : ℂ) * (x j : ℂ)) ∂tensorCauchyMeasure d γ :=
      funext f.repr_eq
    rw [hfn]
    refine MeasureTheory.continuous_of_dominated
      (fun x ↦ ((measurable_featureRatio f).mul
        (Continuous.measurable (by fun_prop))).aestronglyMeasurable)
      (fun x ↦ Filter.Eventually.of_forall fun ξ ↦ ?_)
      (integrable_featureRatio f).norm
      (Filter.Eventually.of_forall fun ξ ↦ continuous_const.mul (by fun_prop))
    have hnorm1 : ‖Complex.exp (Complex.I * ∑ j : Fin d, (ξ j : ℂ) * (x j : ℂ))‖ = 1 := by
      have hcast : (∑ j : Fin d, (ξ j : ℂ) * (x j : ℂ)) =
          ((∑ j : Fin d, ξ j * x j : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.norm_exp_I_mul_ofReal]
    rw [norm_mul, hnorm1, mul_one]
  have h1_int : IntegrableOn (fun x ↦ ‖f x - bestRFModel d γ f.fourierDensity T N ωs x‖ ^ 2) D :=
    ((hf_cont.sub (continuous_bestRFModel d γ f.fourierDensity T N ωs)).norm.pow
      2).continuousOn.integrableOn_compact' hD hD_meas
  have h2_int : IntegrableOn
      (fun x ↦ ‖bestRFModel d γ f.fourierDensity T N ωs x - trainedRFModel ωs c x‖ ^ 2) D :=
    (((continuous_bestRFModel d γ f.fourierDensity T N ωs).sub
      (continuous_trainedRFModel ωs c)).norm.pow 2).continuousOn.integrableOn_compact' hD hD_meas
  have h0_int : IntegrableOn (fun x ↦ ‖f x - trainedRFModel ωs c x‖ ^ 2) D :=
    ((hf_cont.sub (continuous_trainedRFModel ωs c)).norm.pow
      2).continuousOn.integrableOn_compact' hD hD_meas
  have hpt : ∀ x ∈ D, ‖f x - trainedRFModel ωs c x‖ ^ 2 ≤
      2 * ‖f x - bestRFModel d γ f.fourierDensity T N ωs x‖ ^ 2 +
        2 * ‖bestRFModel d γ f.fourierDensity T N ωs x - trainedRFModel ωs c x‖ ^ 2 := by
    intro x _
    have htri : ‖f x - trainedRFModel ωs c x‖ ≤
        ‖f x - bestRFModel d γ f.fourierDensity T N ωs x‖ +
          ‖bestRFModel d γ f.fourierDensity T N ωs x - trainedRFModel ωs c x‖ := by
      have h1 := norm_add_le (f x - bestRFModel d γ f.fourierDensity T N ωs x)
        (bestRFModel d γ f.fourierDensity T N ωs x - trainedRFModel ωs c x)
      simpa only [sub_add_sub_cancel] using h1
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖f x - bestRFModel d γ f.fourierDensity T N ωs x‖ -
      ‖bestRFModel d γ f.fourierDensity T N ωs x - trainedRFModel ωs c x‖)]
  have hmono := setIntegral_mono_on h0_int ((h1_int.const_mul 2).add (h2_int.const_mul 2))
    hD_meas hpt
  simp only [Pi.add_apply] at hmono
  rw [integral_add (h1_int.const_mul 2) (h2_int.const_mul 2),
    integral_const_mul, integral_const_mul] at hmono
  exact hmono

/-- **Theorem 3.1 (`main_RF`, exact `I_1, I_2` form at `T = ‖f‖_ρ √N`, on the Lipschitz event)**:
when `0 < m`, `0 < N`, `0 < K`, `γ ≠ 0`, `δ ∈ (0, 1)`, `η ∈ (0, 1/2)`, `56 η⁻² m log(2m/δ) ≤ N`,
`K⁻¹ log(m/η) ≤ γ`, and `L_f ≥ 0`, the joint event that the squared generalization error
`‖f - f^\sharp‖²_{L²(D)}` exceeds
`2 vol(D) I_1 + 4 L_f² h_X² vol(D) + 2 (2 ω_d) h_X^d (1 + 2 η) (2 m / (1 - 2 η) I_1 + 2 I_2)`
and `f^* - f^\sharp` is `L_f`-Lipschitz on `D` has probability at most `4 * δ ≤ 5 * δ`. -/
theorem probReal_lintegral_norm_sub_minNorm_sq_gt_le_on_event
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d m N : ℕ} {γ : ℝ≥0} (f : CauchyFeatureSpec d γ) {K δ η L_f : ℝ}
    {D : Set (Fin d → ℝ)} (hD : IsCompact D) (hD_meas : MeasurableSet D)
    (hm : 0 < m) (hN : 0 < N) (hK : 0 < K) (hγ : γ ≠ 0)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hη0 : 0 < η) (hη1 : 2 * η < 1)
    (hL_f : 0 ≤ L_f) (xs : Fin m → Fin d → ℝ) (hxs : ∀ j : Fin m, xs j ∈ D)
    (hsep : IsSeparatedPoints K xs)
    (hcondN : 56 * η⁻¹ ^ 2 * (m : ℝ) * Real.log (2 * (m : ℝ) / δ) ≤ (N : ℝ))
    (hcondγ : K⁻¹ * Real.log ((m : ℝ) / η) ≤ (γ : ℝ))
    {ωs : Fin N → Ω → Fin d → ℝ}
    (h_indep : iIndepFun ωs P) (h_law : ∀ k : Fin N, HasLaw (ωs k) (tensorCauchyMeasure d γ) P) :
    let T := Real.sqrt (rhoNormSq d γ f.fourierDensity) * Real.sqrt N
    let I₁ := approxErrBound (rhoNormSq d γ f.fourierDensity) T N δ
    let I₂ := coeffDecayBound (rhoNormSq d γ f.fourierDensity) T N δ
    P.real {ω | 2 * volume.real D * I₁ +
        4 * L_f ^ 2 * fillInDistance D xs ^ 2 * volume.real D +
        2 * (2 * euclideanUnitBallVol d) * fillInDistance D xs ^ d * (1 + 2 * η) *
          (2 * (m : ℝ) / (1 - 2 * η) * I₁ + 2 * I₂) <
      ∫ x in D, ‖f x - trainedRFModel (fun k ↦ ωs k ω)
        (minNormInterpolant (randomFeatureMatrix xs (fun k ↦ ωs k ω))
          (fun j ↦ f (xs j))) x‖ ^ 2 ∧
      IsLipschitzOnSet D L_f (fun x ↦
        bestRFModel d γ f.fourierDensity
          (Real.sqrt (rhoNormSq d γ f.fourierDensity) * Real.sqrt N) N (fun k ↦ ωs k ω) x -
        trainedRFModel (fun k ↦ ωs k ω)
          (minNormInterpolant (randomFeatureMatrix xs (fun k ↦ ωs k ω))
            (fun j ↦ f (xs j))) x)} ≤ 4 * δ := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  set T := Real.sqrt (rhoNormSq d γ f.fourierDensity) * Real.sqrt N
  set I₁ := approxErrBound (rhoNormSq d γ f.fourierDensity) T N δ
  set I₂ := coeffDecayBound (rhoNormSq d γ f.fourierDensity) T N δ
  rcases (rhoNormSq_nonneg d γ f.fourierDensity).eq_or_lt with hrho0 | hrho
  · have hae_sq :
        (fun ω ↦ ‖featureRatio d γ f.fourierDensity ω‖ ^ 2) =ᵐ[tensorCauchyMeasure d γ] 0 :=
      (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) f.integrable_ratio_sq).mp
        (by rw [← rhoNormSq_def, ← hrho0])
    have hae : featureRatio d γ f.fourierDensity =ᵐ[tensorCauchyMeasure d γ] 0 := by
      filter_upwards [hae_sq] with ω hω
      simpa using hω
    have hf_zero : ∀ x : Fin d → ℝ, f x = 0 := fun x ↦ by
      rw [f.repr_eq x]
      have hcongr : (fun ω : Fin d → ℝ ↦ featureRatio d γ f.fourierDensity ω *
          Complex.exp (Complex.I * ∑ j : Fin d, (ω j : ℂ) * (x j : ℂ)))
          =ᵐ[tensorCauchyMeasure d γ] fun _ ↦ 0 := by
        filter_upwards [hae] with ω hω
        simp [hω]
      rw [MeasureTheory.integral_congr_ae hcongr, MeasureTheory.integral_zero]
    have hI1_nn : 0 ≤ I₁ :=
      approxErrBound_nonneg (rhoNormSq_nonneg d γ f.fourierDensity) N hδ0 hδ1
    have hI2_nn : 0 ≤ I₂ :=
      coeffDecayBound_nonneg (rhoNormSq_nonneg d γ f.fourierDensity) N hδ0 hδ1
    have h1m2η_pos : 0 < 1 - 2 * η := sub_pos.mpr hη1
    have hgeom_nn : 0 ≤ 2 * (2 * euclideanUnitBallVol d) * fillInDistance D xs ^ d *
        (1 + 2 * η) :=
      mul_nonneg (mul_nonneg (mul_nonneg zero_le_two
        (mul_nonneg zero_le_two (euclideanUnitBallVol_pos d).le))
        (pow_nonneg (fillInDistance_nonneg D xs) d)) (by linarith)
    have hrhs_nn : 0 ≤ 2 * volume.real D * I₁ +
        4 * L_f ^ 2 * fillInDistance D xs ^ 2 * volume.real D +
        2 * (2 * euclideanUnitBallVol d) * fillInDistance D xs ^ d * (1 + 2 * η) *
          (2 * (m : ℝ) / (1 - 2 * η) * I₁ + 2 * I₂) := by
      have ht1 : 0 ≤ 2 * volume.real D * I₁ :=
        mul_nonneg (mul_nonneg zero_le_two measureReal_nonneg) hI1_nn
      have ht2 : 0 ≤ 4 * L_f ^ 2 * fillInDistance D xs ^ 2 * volume.real D :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg L_f))
          (sq_nonneg (fillInDistance D xs))) measureReal_nonneg
      have ht3 : 0 ≤ 2 * (m : ℝ) / (1 - 2 * η) * I₁ + 2 * I₂ :=
        add_nonneg (mul_nonneg (div_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg m))
          h1m2η_pos.le) hI1_nn) (mul_nonneg zero_le_two hI2_nn)
      linarith [mul_nonneg hgeom_nn ht3]
    have hempty : {ω | 2 * volume.real D * I₁ +
        4 * L_f ^ 2 * fillInDistance D xs ^ 2 * volume.real D +
        2 * (2 * euclideanUnitBallVol d) * fillInDistance D xs ^ d * (1 + 2 * η) *
          (2 * (m : ℝ) / (1 - 2 * η) * I₁ + 2 * I₂) <
        ∫ x in D, ‖f x - trainedRFModel (fun k ↦ ωs k ω)
          (minNormInterpolant (randomFeatureMatrix xs (fun k ↦ ωs k ω))
            (fun j ↦ f (xs j))) x‖ ^ 2 ∧
        IsLipschitzOnSet D L_f (fun x ↦
          bestRFModel d γ f.fourierDensity
            (Real.sqrt (rhoNormSq d γ f.fourierDensity) * Real.sqrt N) N (fun k ↦ ωs k ω) x -
          trainedRFModel (fun k ↦ ωs k ω)
            (minNormInterpolant (randomFeatureMatrix xs (fun k ↦ ωs k ω))
              (fun j ↦ f (xs j))) x)} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun ω ⟨hω, _⟩ ↦ ?_
      have hy0 : (fun j : Fin m ↦ f (xs j)) = 0 := funext fun j ↦ hf_zero (xs j)
      have hc0 : minNormInterpolant (randomFeatureMatrix xs (fun k ↦ ωs k ω))
          (fun j ↦ f (xs j)) = 0 := by
        rw [hy0, minNormInterpolant_def, Matrix.mulVec_zero]
      have hint0 : (∫ x in D, ‖f x - trainedRFModel (fun k ↦ ωs k ω)
          (minNormInterpolant (randomFeatureMatrix xs (fun k ↦ ωs k ω))
            (fun j ↦ f (xs j))) x‖ ^ 2) = 0 := by
        simp_rw [hc0, hf_zero, trainedRFModel_apply]
        simp
      rw [hint0] at hω
      exact not_lt_of_ge hrhs_nn hω
    refine (measureReal_mono hempty.subset).trans ?_
    rw [measureReal_empty]
    linarith
  · have hT : 0 < T :=
      mul_pos (Real.sqrt_pos.mpr hrho) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN))
    let E_approx : Set Ω := {ω | I₁ * volume.real D <
      ∫ x in D, ‖f x - bestRFModel d γ f.fourierDensity T N (fun k ↦ ωs k ω) x‖ ^ 2}
    let E_est : Set Ω := {ω | 2 * L_f ^ 2 * fillInDistance D xs ^ 2 * volume.real D +
        (2 * euclideanUnitBallVol d) * fillInDistance D xs ^ d * (1 + 2 * η) *
          (2 * (m : ℝ) / (1 - 2 * η) * I₁ + 2 * I₂) <
      ∫ x in D, ‖bestRFModel d γ f.fourierDensity T N (fun k ↦ ωs k ω) x -
        trainedRFModel (fun k ↦ ωs k ω)
          (minNormInterpolant (randomFeatureMatrix xs (fun k ↦ ωs k ω))
            (fun j ↦ f (xs j))) x‖ ^ 2 ∧
      IsLipschitzOnSet D L_f (fun x ↦
        bestRFModel d γ f.fourierDensity T N (fun k ↦ ωs k ω) x -
        trainedRFModel (fun k ↦ ωs k ω)
          (minNormInterpolant (randomFeatureMatrix xs (fun k ↦ ωs k ω))
            (fun j ↦ f (xs j))) x)}
    have hsub : {ω | 2 * volume.real D * I₁ +
        4 * L_f ^ 2 * fillInDistance D xs ^ 2 * volume.real D +
        2 * (2 * euclideanUnitBallVol d) * fillInDistance D xs ^ d * (1 + 2 * η) *
          (2 * (m : ℝ) / (1 - 2 * η) * I₁ + 2 * I₂) <
        ∫ x in D, ‖f x - trainedRFModel (fun k ↦ ωs k ω)
          (minNormInterpolant (randomFeatureMatrix xs (fun k ↦ ωs k ω))
            (fun j ↦ f (xs j))) x‖ ^ 2 ∧
        IsLipschitzOnSet D L_f (fun x ↦
          bestRFModel d γ f.fourierDensity
            (Real.sqrt (rhoNormSq d γ f.fourierDensity) * Real.sqrt N) N (fun k ↦ ωs k ω) x -
          trainedRFModel (fun k ↦ ωs k ω)
            (minNormInterpolant (randomFeatureMatrix xs (fun k ↦ ωs k ω))
              (fun j ↦ f (xs j))) x)} ⊆ E_approx ∪ E_est := by
      intro ω ⟨hω, hlip_ω⟩
      by_contra hnot
      simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_lt, E_approx, E_est] at hnot
      rcases hnot with ⟨h1, h2⟩
      have h2' : ∫ x in D, ‖bestRFModel d γ f.fourierDensity T N (fun k ↦ ωs k ω) x -
          trainedRFModel (fun k ↦ ωs k ω)
            (minNormInterpolant (randomFeatureMatrix xs (fun k ↦ ωs k ω))
              (fun j ↦ f (xs j))) x‖ ^ 2 ≤
          2 * L_f ^ 2 * fillInDistance D xs ^ 2 * volume.real D +
            (2 * euclideanUnitBallVol d) * fillInDistance D xs ^ d * (1 + 2 * η) *
              (2 * (m : ℝ) / (1 - 2 * η) * I₁ + 2 * I₂) :=
        not_lt.mp fun hlt ↦ h2 ⟨hlt, hlip_ω⟩
      have htri := lintegral_norm_sub_trainedRFModel_sq_le_two_mul f T hD hD_meas
        (fun k ↦ ωs k ω)
        (minNormInterpolant (randomFeatureMatrix xs (fun k ↦ ωs k ω)) (fun j ↦ f (xs j)))
      have hlt : ∫ x in D, ‖f x - trainedRFModel (fun k ↦ ωs k ω)
          (minNormInterpolant (randomFeatureMatrix xs (fun k ↦ ωs k ω))
            (fun j ↦ f (xs j))) x‖ ^ 2 ≤
          2 * volume.real D * I₁ +
          4 * L_f ^ 2 * fillInDistance D xs ^ 2 * volume.real D +
          2 * (2 * euclideanUnitBallVol d) * fillInDistance D xs ^ d * (1 + 2 * η) *
            (2 * (m : ℝ) / (1 - 2 * η) * I₁ + 2 * I₂) := by
        linarith
      exact absurd hω (not_lt_of_ge hlt)
    have hP_approx : P.real E_approx ≤ δ := by
      simpa only [E_approx, I₁, approxErrBound_def] using
        probReal_lintegral_norm_sub_bestRFModel_sq_gt_le f hT hN hδ0 hδ1
          hD.measure_lt_top.ne h_indep h_law
    have hP_est : P.real E_est ≤ 3 * δ :=
      probReal_lintegral_norm_bestRFModel_sub_minNorm_sq_gt_le_on_event f hD hD_meas hm hN hK hγ
        hT hδ0 hδ1 hη0 hη1 hL_f xs hxs hsep hcondN hcondγ h_indep h_law
    refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
    linarith

/-- **Theorem 3.1 (`main_RF`, simplified `96 / 12` rate bound on the Lipschitz event)**: for
`0 < m` and `56 η⁻² m log(2m/δ) ≤ N`, substituting `I₁ ≤ 96 ‖f‖_ρ² log(2/δ)² / N` and
`I₂ ≤ 12 log(2/δ) ‖f‖_ρ²` into Theorem 3.1 bounds the joint probability of exceeding the
explicit `O(1/N + h_X² + h_X^d)` bound while `f^* - f^\sharp` is `L_f`-Lipschitz on `D` by
`4 * δ ≤ 5 * δ`. -/
theorem probReal_lintegral_norm_sub_minNorm_sq_gt_le_simplified_on_event
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d m N : ℕ} {γ : ℝ≥0} (f : CauchyFeatureSpec d γ) {K δ η L_f : ℝ}
    {D : Set (Fin d → ℝ)} (hD : IsCompact D) (hD_meas : MeasurableSet D)
    (hm : 0 < m) (hN : 0 < N) (hK : 0 < K) (hγ : γ ≠ 0)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hη0 : 0 < η) (hη1 : 2 * η < 1)
    (hL_f : 0 ≤ L_f) (xs : Fin m → Fin d → ℝ) (hxs : ∀ j : Fin m, xs j ∈ D)
    (hsep : IsSeparatedPoints K xs)
    (hcondN : 56 * η⁻¹ ^ 2 * (m : ℝ) * Real.log (2 * (m : ℝ) / δ) ≤ (N : ℝ))
    (hcondγ : K⁻¹ * Real.log ((m : ℝ) / η) ≤ (γ : ℝ))
    {ωs : Fin N → Ω → Fin d → ℝ}
    (h_indep : iIndepFun ωs P) (h_law : ∀ k : Fin N, HasLaw (ωs k) (tensorCauchyMeasure d γ) P) :
    let I₁s := 96 * rhoNormSq d γ f.fourierDensity * Real.log (2 / δ) ^ 2 / (N : ℝ)
    let I₂s := 12 * Real.log (2 / δ) * rhoNormSq d γ f.fourierDensity
    P.real {ω | 2 * volume.real D * I₁s +
        4 * L_f ^ 2 * fillInDistance D xs ^ 2 * volume.real D +
        2 * (2 * euclideanUnitBallVol d) * fillInDistance D xs ^ d * (1 + 2 * η) *
          (2 * (m : ℝ) / (1 - 2 * η) * I₁s + 2 * I₂s) <
      ∫ x in D, ‖f x - trainedRFModel (fun k ↦ ωs k ω)
        (minNormInterpolant (randomFeatureMatrix xs (fun k ↦ ωs k ω))
          (fun j ↦ f (xs j))) x‖ ^ 2 ∧
      IsLipschitzOnSet D L_f (fun x ↦
        bestRFModel d γ f.fourierDensity
          (Real.sqrt (rhoNormSq d γ f.fourierDensity) * Real.sqrt N) N (fun k ↦ ωs k ω) x -
        trainedRFModel (fun k ↦ ωs k ω)
          (minNormInterpolant (randomFeatureMatrix xs (fun k ↦ ωs k ω))
            (fun j ↦ f (xs j))) x)} ≤ 4 * δ := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have hI1 := (approxErrBound_sqrt_mul_le (rhoNormSq_nonneg d γ f.fourierDensity) hN hδ0 hδ1).2
  have hI2 := (coeffDecayBound_sqrt_mul_le (rhoNormSq_nonneg d γ f.fourierDensity) hN hδ0 hδ1).2
  have h1m2η_pos : 0 < 1 - 2 * η := sub_pos.mpr hη1
  have hgeom_nn : 0 ≤ 2 * (2 * euclideanUnitBallVol d) * fillInDistance D xs ^ d * (1 + 2 * η) :=
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_two
      (mul_nonneg zero_le_two (euclideanUnitBallVol_pos d).le))
      (pow_nonneg (fillInDistance_nonneg D xs) d)) (by linarith)
  have hmono : ∀ _ω : Ω,
      2 * volume.real D *
          approxErrBound (rhoNormSq d γ f.fourierDensity)
            (Real.sqrt (rhoNormSq d γ f.fourierDensity) * Real.sqrt N) N δ +
        4 * L_f ^ 2 * fillInDistance D xs ^ 2 * volume.real D +
        2 * (2 * euclideanUnitBallVol d) * fillInDistance D xs ^ d * (1 + 2 * η) *
          (2 * (m : ℝ) / (1 - 2 * η) *
            approxErrBound (rhoNormSq d γ f.fourierDensity)
              (Real.sqrt (rhoNormSq d γ f.fourierDensity) * Real.sqrt N) N δ +
            2 * coeffDecayBound (rhoNormSq d γ f.fourierDensity)
              (Real.sqrt (rhoNormSq d γ f.fourierDensity) * Real.sqrt N) N δ) ≤
      2 * volume.real D *
          (96 * rhoNormSq d γ f.fourierDensity * Real.log (2 / δ) ^ 2 / (N : ℝ)) +
        4 * L_f ^ 2 * fillInDistance D xs ^ 2 * volume.real D +
        2 * (2 * euclideanUnitBallVol d) * fillInDistance D xs ^ d * (1 + 2 * η) *
          (2 * (m : ℝ) / (1 - 2 * η) *
            (96 * rhoNormSq d γ f.fourierDensity * Real.log (2 / δ) ^ 2 / (N : ℝ)) +
            2 * (12 * Real.log (2 / δ) * rhoNormSq d γ f.fourierDensity)) := by
    intro ω
    have ht1 : 2 * volume.real D *
        approxErrBound (rhoNormSq d γ f.fourierDensity)
          (Real.sqrt (rhoNormSq d γ f.fourierDensity) * Real.sqrt N) N δ ≤
        2 * volume.real D *
          (96 * rhoNormSq d γ f.fourierDensity * Real.log (2 / δ) ^ 2 / (N : ℝ)) :=
      mul_le_mul_of_nonneg_left hI1 (mul_nonneg zero_le_two measureReal_nonneg)
    have ht2 : 2 * (m : ℝ) / (1 - 2 * η) *
        approxErrBound (rhoNormSq d γ f.fourierDensity)
          (Real.sqrt (rhoNormSq d γ f.fourierDensity) * Real.sqrt N) N δ +
        2 * coeffDecayBound (rhoNormSq d γ f.fourierDensity)
          (Real.sqrt (rhoNormSq d γ f.fourierDensity) * Real.sqrt N) N δ ≤
        2 * (m : ℝ) / (1 - 2 * η) *
          (96 * rhoNormSq d γ f.fourierDensity * Real.log (2 / δ) ^ 2 / (N : ℝ)) +
          2 * (12 * Real.log (2 / δ) * rhoNormSq d γ f.fourierDensity) :=
      add_le_add
        (mul_le_mul_of_nonneg_left hI1 (div_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg m))
          h1m2η_pos.le))
        (mul_le_mul_of_nonneg_left hI2 zero_le_two)
    linarith [mul_le_mul_of_nonneg_left ht2 hgeom_nn]
  refine (measureReal_mono fun ω hω ↦ ?_).trans
    (probReal_lintegral_norm_sub_minNorm_sq_gt_le_on_event f hD hD_meas hm hN hK hγ
      hδ0 hδ1 hη0 hη1 hL_f xs hxs hsep hcondN hcondγ h_indep h_law)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  exact ⟨(hmono ω).trans_lt hω.1, hω.2⟩

end Theorem31

end Papers.arxiv_2503_00300
