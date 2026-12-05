module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu. Sachkov, "Families of Lorentzian
   problems on the Heisenberg group", arXiv:2511.19140, https://arxiv.org/abs/2511.19140.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Basic
public import Papers.arxiv_2511_19140.FirstOptimality
public import Papers.arxiv_2511_19140.SecondFamily
public import Papers.arxiv_2511_19140.ZeroEpsilonLimit

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Topology.Order.IntermediateValue

/-!
# Lorentzian Distance, Spheres, and Formal Errata Disproofs

Formalization of Section 2.9 ("Spheres and distance", Theorems 7 and 8: `\label{th:d}` and
`\label{th:S}`) of Yu. Sachkov, *Families of Lorentzian problems on the Heisenberg group*
(`arXiv:2511.19140`), together with formal `sorry`-free counterexamples witnessing genuine statement
discrepancies in `lor_heis2.tex`, under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Papers.arxiv_2511_19140.firstDistance`: Lorentzian distance `d(q₁)` from `q₀ = (0, 0, 0)` as
  the supremum of `firstLength` over admissible trajectories from `q₀` to `q₁`.
- `Papers.arxiv_2511_19140.firstSphere`: Lorentzian sphere `S(r) = {q ∈ 𝒜 | d(q) = r}`.
- **Theorem 7 (`th:d`)**: `firstDistance_eq_zero_of_mem_frontier`,
  `firstDistance_pos_of_mem_interior`, `firstDistance_eq_sqrt_of_snd_snd_eq_zero`, and
  `contDiffOn_firstDistance`.
- **Theorem 8 (`th:S`)**: `firstSphere_zero_eq_frontier`, `firstSphere_subset_interior`,
  `firstSphere_inter_z_zero_eq`, `firstSphere_eq_firstExpSphere`,
  `kuratowskiLowerSemicontinuous_firstSphere`, `isEmbeddedSubmanifold_firstSphere`,
  `exists_inducedManifold_smoothEmbedding_firstSphere`, and `not_isCompact_firstSphere`.
- **Source discrepancy counterexamples**: `erratum_th_attain_past_counterexample` (Theorem 3,
  line 484),
  `erratum_th_d_part2_counterexample` (Theorem 7(2), line 592),
  `erratum_th_S_part2_counterexample` (Theorem 8(2), line 618), and
  `erratum_second_conj_preim_counterexample` (Section 3.6, eqs. `conj_preim`/`conj_im` and
  Proposition 6, lines 942–952).

## Source correspondence

- `lor_heis2.tex` (`arXiv:2511.19140`):
  - Section 2.9, Theorem 7: `firstDistance_eq_zero_of_mem_frontier`,
    `firstDistance_pos_of_mem_interior`, `firstDistance_eq_sqrt_of_snd_snd_eq_zero`,
    `contDiffOn_firstDistance`.
  - Section 2.9, Theorem 8: `firstSphere_zero_eq_frontier`,
    `firstSphere_subset_interior`, `firstSphere_inter_z_zero_eq`,
    `isEmbeddedSubmanifold_firstSphere`, `exists_inducedManifold_smoothEmbedding_firstSphere`,
    `not_isCompact_firstSphere`.

## Formalization Notes

- In `lor_heis2.tex` (Section 2.6, line 484), Theorem 3 prints `x ≤ y`
  instead of `x ≤ -|y|` (equivalently `|y| ≤ -x`), refuted at `(2, 2, 0)` in
  `erratum_th_attain_past_counterexample`.
- In `lor_heis2.tex` (Section 2.9, line 592), Theorem `\label{th:d}` part (2) states
  `d(q) = √(x² - y²)` for all `q = (x, y, 0) ∈ M`, omitting the reachability hypothesis `|y| ≤ x`
  (`q ∈ 𝒜`), refuted at `(-2, 0, 0)` in `erratum_th_d_part2_counterexample`.
- In `lor_heis2.tex` (Section 2.9, line 618), Theorem `\label{th:S}` part (2) prints
  `x = √(y² + z²)` instead of `x = √(y² + r²)`, refuted at `(1, 0, 0) ∈ S(1) ∩ {z = 0}` in
  `erratum_th_S_part2_counterexample`.
- In `lor_heis2.tex` (Section 3.6, lines 941–953), eqs. `conj_preim`/`conj_im` and Proposition
  `\label{prop:conj2}` omit the `θ ≠ 0` conjugate locus `f(θ, τ) = 0` (occurring already at
  `θ = 1` and `0 < t < 2π / |h₃|` off `{x = y = 0}`) and restrict `θ = 0` to `τ = 2πn`, refuted
  in `erratum_second_conj_preim_counterexample`.
- `firstSphere ε r` filters by `q ∈ firstAttainableSet ε` so that outside `𝒜` (where `sup ∅ = -∞`
  mathematically while `Real.sSup ∅ = 0` in Lean), unattained points do not spuriously enter `S(0)`.
-/

public section

open Filter Manifold MeasureTheory Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace Papers.arxiv_2511_19140

/-! ### 1. Lorentzian Distance `firstDistance` and Theorem 7 (`th:d`) -/

/-- Lorentzian distance `d(q₁)` from `q₀ = heisOne` in problem `P_ε`, defined as the supremum of
`firstLength T u` over all admissible trajectories `(q, u)` from `heisOne` to `q₁` (returning the
default `0` when `q₁ ∉ firstAttainableSet ε`). -/
def firstDistance (ε : ℝ) (q₁ : HeisVec) : ℝ :=
  sSup {L : ℝ | ∃ T q u, IsAdmissibleTrajectory ε firstControlSet T q u ∧
    q 0 = heisOne ∧ q T = q₁ ∧ firstLength T u = L}

/-- Definitional unfolding of `firstDistance`. -/
lemma firstDistance_def (ε : ℝ) (q₁ : HeisVec) :
    firstDistance ε q₁ =
      sSup {L : ℝ | ∃ T q u, IsAdmissibleTrajectory ε firstControlSet T q u ∧
        q 0 = heisOne ∧ q T = q₁ ∧ firstLength T u = L} := by
  unfold firstDistance; rfl

/-- Outside `firstAttainableSet ε`, the set of trajectory lengths is empty, so `firstDistance`
takes the Lean `Real.sSup ∅ = 0` default. -/
lemma firstDistance_eq_zero_of_not_mem (ε : ℝ) {q₁ : HeisVec} (hq : q₁ ∉ firstAttainableSet ε) :
    firstDistance ε q₁ = 0 := by
  rw [firstDistance_def]
  have hempty :
      {L : ℝ | ∃ T q u, IsAdmissibleTrajectory ε firstControlSet T q u ∧
        q 0 = heisOne ∧ q T = q₁ ∧ firstLength T u = L} = ∅ := by
    ext L
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨T, q, u, hadm, hq0, hqT, _⟩
    exact hq ⟨T, q, u, hadm, hq0, hqT⟩
  rw [hempty, Real.sSup_empty]

/-- For any optimal trajectory `(q_star, u_star)` from `heisOne` to `q₁`, the Lorentzian distance
`firstDistance ε q₁` equals `firstLength T_star u_star`. -/
theorem firstDistance_eq_of_isFirstOptimal {ε T_star : ℝ} {q₁ : HeisVec}
    {q_star u_star : ℝ → HeisVec} (hopt : IsFirstOptimal ε q₁ T_star q_star u_star) :
    firstDistance ε q₁ = firstLength T_star u_star := by
  rcases hopt with ⟨hadm, hq0, hqT, hmax⟩
  rw [firstDistance_def]
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨firstLength T_star u_star, T_star, q_star, u_star, hadm, hq0, hqT, rfl⟩ ?_
    rintro L ⟨T, q, u, hadm', hq0', hqT', rfl⟩
    exact hmax T q u hadm' hq0' hqT'
  · exact le_csSup ⟨firstLength T_star u_star, by
        rintro L ⟨T, q, u, hadm', hq0', hqT', rfl⟩
        exact hmax T q u hadm' hq0' hqT'⟩
      ⟨T_star, q_star, u_star, hadm, hq0, hqT, rfl⟩

/-- Along any Cartesian normal extremal `firstCartExp ε h₂₀ h₃ t` (`0 < ε`, `0 ≤ t`),
`firstDistance ε (firstCartExp ε h₂₀ h₃ t) = t`. -/
theorem firstDistance_firstCartExp {ε h₂₀ h₃ t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t) :
    firstDistance ε (firstCartExp ε h₂₀ h₃ t) = t := by
  obtain ⟨u, hopt, hlen⟩ := isFirstOptimal_firstCartExp hε h₂₀ h₃ ht
  rw [firstDistance_eq_of_isFirstOptimal hopt, hlen]

/-- Along any polar normal extremal `firstExp ε θ φ t` (`0 < ε`, `0 ≤ t`),
`firstDistance ε (firstExp ε θ φ t) = t`. -/
theorem firstDistance_firstExp {ε θ φ t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t) :
    firstDistance ε (firstExp ε θ φ t) = t := by
  obtain ⟨u, hopt, hlen⟩ := isFirstOptimal_firstExp hε θ φ ht
  rw [firstDistance_eq_of_isFirstOptimal hopt, hlen]

/-- On `interior (firstInvariantDomain ε)` (`0 < ε`), `firstDistance ε` agrees identically with
the smooth arrival-time coordinate `firstInteriorTime ε`. -/
theorem firstDistance_eq_firstInteriorTime {ε : ℝ} (hε : 0 < ε) {q : HeisVec}
    (hq : q ∈ interior (firstInvariantDomain ε)) :
    firstDistance ε q = firstInteriorTime ε q := by
  obtain ⟨p, hp, hp_eq⟩ := (firstCartExp_bijOn hε).surjOn hq
  have hp_pos : 0 < p.2.2 := hp.2.2
  rw [← hp_eq, firstDistance_firstCartExp hε hp_pos.le,
    firstInteriorTime_firstCartExp hε hp_pos]

/-- **Theorem 7(1) (`th:d`, boundary part)**: for `0 < ε`, `firstDistance ε q = 0` at every
point `q ∈ frontier (firstAttainableSet ε)`. -/
theorem firstDistance_eq_zero_of_mem_frontier {ε : ℝ} (hε : 0 < ε) {q : HeisVec}
    (hq : q ∈ frontier (firstAttainableSet ε)) :
    firstDistance ε q = 0 := by
  have hsurf : q ∈ firstBoundarySurface ε := by
    rwa [← frontier_firstAttainableSet_eq hε]
  have hatt : q ∈ firstAttainableSet ε := by
    rw [firstAttainableSet_eq_domain hε]
    exact firstBoundarySurface_subset_firstInvariantDomain ε hsurf
  obtain ⟨T, q_cur, u, hadm, hq0, hqT⟩ := hatt
  obtain ⟨hopt, hlen⟩ := isFirstOptimal_of_mem_boundarySurface hε hadm hq0 (hqT.symm ▸ hsurf)
  rw [firstDistance_eq_of_isFirstOptimal (hqT ▸ hopt), hlen]

/-- **Theorem 7(1) (`th:d`, interior positivity)**: for `0 < ε`, `0 < firstDistance ε q` at every
point `q ∈ interior (firstAttainableSet ε)`. -/
theorem firstDistance_pos_of_mem_interior {ε : ℝ} (hε : 0 < ε) {q : HeisVec}
    (hq : q ∈ interior (firstAttainableSet ε)) :
    0 < firstDistance ε q := by
  have hq_dom : q ∈ interior (firstInvariantDomain ε) := by
    rwa [← firstAttainableSet_eq_domain hε]
  obtain ⟨p, hp, hp_eq⟩ := (firstCartExp_bijOn hε).surjOn hq_dom
  have hp_pos : 0 < p.2.2 := hp.2.2
  rw [← hp_eq, firstDistance_firstCartExp hε hp_pos.le]
  exact hp_pos

/-- **Theorem 7(2) (`th:d`, repaired)**: for `0 < ε` and `q = (x, y, 0)` inside the causal cone
`|y| ≤ x` (equivalently `q ∈ firstAttainableSet ε`), `firstDistance ε q = √(x² - y²)`. -/
theorem firstDistance_eq_sqrt_of_snd_snd_eq_zero {ε : ℝ} (hε : 0 < ε) {q : HeisVec}
    (hxy : |q.2.1| ≤ q.1) (hz : q.2.2 = 0) :
    firstDistance ε q = √(q.1 ^ 2 - q.2.1 ^ 2) := by
  rcases hxy.eq_or_lt with hedge | hstrict
  · have hsurf : q ∈ firstBoundarySurface ε := by
      rw [mem_firstBoundarySurface_iff]
      refine ⟨hxy, ?_⟩
      rw [hz, abs_zero, ← hedge, firstBoundaryProfile_self_eq_zero]
    have hfr : q ∈ frontier (firstAttainableSet ε) := by
      rwa [frontier_firstAttainableSet_eq hε]
    rw [firstDistance_eq_zero_of_mem_frontier hε hfr]
    have hdiff : q.1 ^ 2 - q.2.1 ^ 2 = 0 := by rw [← hedge, sq_abs, sub_self]
    rw [hdiff, Real.sqrt_zero]
  · have hdiff_pos : 0 < q.1 ^ 2 - q.2.1 ^ 2 := by
      rw [← sq_abs q.2.1]
      nlinarith [abs_nonneg q.2.1]
    set t := √(q.1 ^ 2 - q.2.1 ^ 2)
    have ht_pos : 0 < t := Real.sqrt_pos.mpr hdiff_pos
    have ht_sq : t ^ 2 = q.1 ^ 2 - q.2.1 ^ 2 := Real.sq_sqrt hdiff_pos.le
    have hx_pos : 0 < q.1 := (abs_nonneg q.2.1).trans_lt hstrict
    have hcart : firstCartExp ε (q.2.1 / t) 0 t = q := by
      rw [firstCartExp_h3_zero]
      have hrad : √(1 + (q.2.1 / t) ^ 2) = q.1 / t := by
        have hid : 1 + (q.2.1 / t) ^ 2 = (q.1 / t) ^ 2 := by
          field_simp [ht_pos.ne']
          linarith
        rw [hid, Real.sqrt_sq (div_nonneg hx_pos.le ht_pos.le)]
      rw [hrad]
      ext
      · exact mul_div_cancel₀ q.1 ht_pos.ne'
      · exact mul_div_cancel₀ q.2.1 ht_pos.ne'
      · exact hz.symm
    rw [← hcart]
    exact firstDistance_firstCartExp hε ht_pos.le

/-- **Theorem 7(3) (`th:d`, real-analyticity)**: for `0 < ε`, the restriction of `firstDistance ε`
to `interior (firstAttainableSet ε)` is real-analytic (`ContDiffOn ℝ ω`). -/
theorem contDiffOn_firstDistance {ε : ℝ} (hε : 0 < ε) :
    ContDiffOn ℝ ω (firstDistance ε) (interior (firstAttainableSet ε)) := by
  rw [firstAttainableSet_eq_domain hε]
  exact (contDiffOn_firstInteriorTime hε).congr fun q hq ↦
    firstDistance_eq_firstInteriorTime hε hq

/-! ### 2. Lorentzian Spheres `firstSphere` and Theorem 8 (`th:S`) -/

/-- Lorentzian sphere `S(r) = {q ∈ 𝒜 | d(q) = r}` of radius `r` centered at `q₀ = heisOne`.
Filtering by `firstAttainableSet ε` prevents points outside `𝒜` (where `sup ∅ = -∞`
mathematically while `Real.sSup ∅ = 0` in Lean) from entering `firstSphere ε 0`. -/
def firstSphere (ε r : ℝ) : Set HeisVec :=
  {q ∈ firstAttainableSet ε | firstDistance ε q = r}

/-- Definitional unfolding of `firstSphere`. -/
lemma firstSphere_def (ε r : ℝ) :
    firstSphere ε r = {q ∈ firstAttainableSet ε | firstDistance ε q = r} := by
  unfold firstSphere; rfl

@[simp] lemma mem_firstSphere_iff {ε r : ℝ} {q : HeisVec} :
    q ∈ firstSphere ε r ↔ q ∈ firstAttainableSet ε ∧ firstDistance ε q = r := by
  unfold firstSphere; rfl

/-- For strictly positive radius `0 < r`, `firstSphere ε r = {q | firstDistance ε q = r}`. -/
lemma firstSphere_eq_of_pos (ε : ℝ) {r : ℝ} (hr : 0 < r) :
    firstSphere ε r = {q | firstDistance ε q = r} := by
  ext q
  simp only [mem_firstSphere_iff, mem_ofPred_eq, and_iff_right_iff_imp]
  intro hd
  by_contra hnot
  rw [firstDistance_eq_zero_of_not_mem ε hnot] at hd
  linarith

/-- **Theorem 8(1a) (`th:S`)**: for `0 < ε`, the zero-radius sphere `firstSphere ε 0` equals the
boundary `frontier (firstAttainableSet ε)` (and `firstBoundarySurface ε`). -/
theorem firstSphere_zero_eq_frontier {ε : ℝ} (hε : 0 < ε) :
    firstSphere ε 0 = frontier (firstAttainableSet ε) := by
  have hclosed : IsClosed (firstAttainableSet ε) := by
    rw [firstAttainableSet_eq_domain hε]
    exact isClosed_firstInvariantDomain ε
  ext q
  rw [mem_firstSphere_iff, hclosed.frontier_eq]
  constructor
  · rintro ⟨hq, hd⟩
    refine ⟨hq, fun hq_int ↦ ?_⟩
    exact (firstDistance_pos_of_mem_interior hε hq_int).ne' hd
  · rintro ⟨hq, hnot_int⟩
    refine ⟨hq, firstDistance_eq_zero_of_mem_frontier hε ?_⟩
    rw [hclosed.frontier_eq]
    exact ⟨hq, hnot_int⟩

/-- **Theorem 8(1b) (`th:S`)**: for `0 < ε` and `0 < r`, `firstSphere ε r ⊆ interior 𝒜`. -/
theorem firstSphere_subset_interior {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) :
    firstSphere ε r ⊆ interior (firstAttainableSet ε) := by
  have hclosed : IsClosed (firstAttainableSet ε) := by
    rw [firstAttainableSet_eq_domain hε]
    exact isClosed_firstInvariantDomain ε
  intro q hq
  rw [mem_firstSphere_iff] at hq
  by_contra hnot_int
  have hfr : q ∈ frontier (firstAttainableSet ε) := by
    rw [hclosed.frontier_eq]
    exact ⟨hq.1, hnot_int⟩
  have hzero := firstDistance_eq_zero_of_mem_frontier hε hfr
  linarith [hq.2]

/-- **Theorem 8(2) (`th:S`, repaired)**: for `0 < ε` and `0 ≤ r`, the horizontal section of the
Lorentzian sphere is
`firstSphere ε r ∩ {q | q.2.2 = 0} = {q | q.2.2 = 0 ∧ q.1 = √(q.2.1² + r²)}`. -/
theorem firstSphere_inter_z_zero_eq {ε r : ℝ} (hε : 0 < ε) (hr : 0 ≤ r) :
    firstSphere ε r ∩ {q : HeisVec | q.2.2 = 0} =
      {q : HeisVec | q.2.2 = 0 ∧ q.1 = √(q.2.1 ^ 2 + r ^ 2)} := by
  ext q
  simp only [mem_inter_iff, mem_firstSphere_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hq_att, hd⟩, hz⟩
    refine ⟨hz, ?_⟩
    have hq_dom : q ∈ firstInvariantDomain ε := by
      rwa [← firstAttainableSet_eq_domain hε]
    have hxy : |q.2.1| ≤ q.1 := (mem_firstInvariantDomain_iff.mp hq_dom).1
    have hx0 : 0 ≤ q.1 := (abs_nonneg q.2.1).trans hxy
    have hdist := firstDistance_eq_sqrt_of_snd_snd_eq_zero hε hxy hz
    have hsq_r : q.1 ^ 2 - q.2.1 ^ 2 = r ^ 2 := by
      have h1 : √(q.1 ^ 2 - q.2.1 ^ 2) = r := hdist.symm.trans hd
      have h2 := congrArg (· ^ 2) h1
      have hsub_nonneg : 0 ≤ q.1 ^ 2 - q.2.1 ^ 2 := by
        rw [← sq_abs q.2.1]; nlinarith [abs_nonneg q.2.1]
      rwa [Real.sq_sqrt hsub_nonneg] at h2
    have hsq_x : q.1 ^ 2 = q.2.1 ^ 2 + r ^ 2 := by linarith
    rw [← Real.sqrt_sq hx0]
    exact congrArg Real.sqrt hsq_x
  · rintro ⟨hz, hx⟩
    have hxy : |q.2.1| ≤ q.1 := by
      rw [hx, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg r])
    have hq_att : q ∈ firstAttainableSet ε := by
      rw [firstAttainableSet_eq_domain hε, mem_firstInvariantDomain_iff]
      refine ⟨hxy, ?_⟩
      rw [hz, abs_zero]
      exact firstBoundaryProfile_nonneg ε hxy
    refine ⟨⟨hq_att, ?_⟩, hz⟩
    rw [firstDistance_eq_sqrt_of_snd_snd_eq_zero hε hxy hz, hx,
      Real.sq_sqrt (by positivity), add_sub_cancel_left, Real.sqrt_sq hr]

private lemma firstCartExp_polar_sphere {ε : ℝ} (hε : 0 < ε) (θ φ t : ℝ) :
    firstCartExp ε (Real.sinh θ * Real.cos φ) (Real.sinh θ * Real.sin φ / ε) t =
      firstExp ε θ φ t := by
  have hrad : √(1 + (Real.sinh θ * Real.cos φ) ^ 2 +
      ε ^ 2 * (Real.sinh θ * Real.sin φ / ε) ^ 2) = Real.cosh θ := by
    have hid : 1 + (Real.sinh θ * Real.cos φ) ^ 2 +
        ε ^ 2 * (Real.sinh θ * Real.sin φ / ε) ^ 2 = Real.cosh θ ^ 2 := by
      rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hε.ne')]
      linear_combination -Real.cosh_sq_sub_sinh_sq θ +
        Real.sinh θ ^ 2 * Real.sin_sq_add_cos_sq φ
    rw [hid, Real.sqrt_sq (Real.cosh_pos θ).le]
  by_cases hb : Real.sinh θ * Real.sin φ ≠ 0
  · rw [firstCartExp_of_h3_ne_zero (div_ne_zero hb hε.ne'), firstExp_of_mul_ne_zero hb, hrad]
  · have hb0 : Real.sinh θ * Real.sin φ = 0 := not_ne_iff.mp hb
    have hh₃ : Real.sinh θ * Real.sin φ / ε = 0 := by simp [hb0]
    rw [hh₃, firstCartExp_h3_zero, firstExp_of_mul_eq_zero hb0, firstFlatExtremal_def]
    have hrad0 : √(1 + (Real.sinh θ * Real.cos φ) ^ 2) = Real.cosh θ := by
      simpa [hb0] using hrad
    rw [hrad0]
    ext <;> dsimp only <;> ring

private lemma exists_polar_of_cart_sphere {ε : ℝ} (hε : 0 < ε) (h₂₀ h₃ : ℝ) :
    ∃ θ φ : ℝ,
      Real.sinh θ * Real.cos φ = h₂₀ ∧ Real.sinh θ * Real.sin φ / ε = h₃ := by
  let rad := √(h₂₀ ^ 2 + (ε * h₃) ^ 2)
  let θ := Real.arsinh rad
  have hrad_nonneg : 0 ≤ rad := Real.sqrt_nonneg _
  have hsinh_θ : Real.sinh θ = rad := Real.sinh_arsinh rad
  rcases hrad_nonneg.eq_or_lt with hrad0 | _
  · have hsum0 : h₂₀ ^ 2 + (ε * h₃) ^ 2 = 0 := by
      have hsq : rad ^ 2 = 0 := by rw [← hrad0]; norm_num
      rwa [Real.sq_sqrt (by positivity)] at hsq
    have hh20 : h₂₀ = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (ε * h₃)])
    have hh3 : h₃ = 0 :=
      (mul_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg h₂₀]))).resolve_left hε.ne'
    exact ⟨0, 0, by simp [hh20], by simp [hh3]⟩
  · let z : ℂ := (h₂₀ : ℂ) + ((ε * h₃ : ℝ) : ℂ) * Complex.I
    have hnorm_z : ‖z‖ = rad := by simpa [z, rad] using Complex.norm_add_mul_I h₂₀ (ε * h₃)
    refine ⟨θ, Complex.arg z, ?_, ?_⟩
    · rw [hsinh_θ, ← hnorm_z]
      simp [z]
    · rw [hsinh_θ, ← hnorm_z]
      have hsin := Complex.norm_mul_sin_arg z
      simp only [z, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, mul_zero, Complex.I_im, mul_one, zero_add, add_zero] at hsin
      rw [hsin]
      exact mul_div_cancel_left₀ h₃ hε.ne'

/-- For `0 < ε` and `0 < r`, the Lorentzian sphere `firstSphere ε r` coincides with the image
`firstExpSphere ε r` of the exponential mapping at radius `r`. -/
theorem firstSphere_eq_firstExpSphere {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) :
    firstSphere ε r = firstExpSphere ε r := by
  ext q
  rw [mem_firstSphere_iff, mem_firstExpSphere_iff]
  constructor
  · rintro ⟨hq_att, hd⟩
    have hq_int : q ∈ interior (firstInvariantDomain ε) := by
      rw [← firstAttainableSet_eq_domain hε]
      exact firstSphere_subset_interior hε hr (mem_firstSphere_iff.mpr ⟨hq_att, hd⟩)
    obtain ⟨p, hp, hp_eq⟩ := (firstCartExp_bijOn hε).surjOn hq_int
    have hp_pos : 0 < p.2.2 := hp.2.2
    have hpr : p.2.2 = r := by
      have hdist : firstDistance ε q = p.2.2 := by
        rw [← hp_eq]
        exact firstDistance_firstCartExp hε hp_pos.le
      exact hdist.symm.trans hd
    obtain ⟨θ, φ, h2, h3⟩ := exists_polar_of_cart_sphere hε p.1 p.2.1
    refine ⟨θ, φ, ?_⟩
    rw [← hp_eq]
    dsimp only
    rw [hpr, ← h2, ← h3, firstCartExp_polar_sphere hε]
  · rintro ⟨θ, φ, rfl⟩
    obtain ⟨u, hopt, hlen⟩ := isFirstOptimal_firstExp hε θ φ hr.le
    refine ⟨?_, ?_⟩
    · rcases hopt with ⟨hadm, hq0, hqT, _⟩
      exact ⟨r, fun t ↦ firstExp ε θ φ t, u, hadm, hq0, hqT⟩
    · rw [firstDistance_eq_of_isFirstOptimal hopt, hlen]

/-- **Theorem 12(2) (`th:Se`) for genuine metric spheres**: for `0 < r`, `firstSphere ε r` is
Kuratowski lower semicontinuous at `subLorentzSphere r` as `ε → 0⁺`. -/
theorem kuratowskiLowerSemicontinuous_firstSphere {r : ℝ} (hr : 0 < r) :
    IsKuratowskiLowerSemicontinuous (subLorentzSphere r) (fun ε ↦ firstSphere ε r) := by
  rw [isKuratowskiLowerSemicontinuous_def]
  intro q hq
  have hlim := (isKuratowskiLowerSemicontinuous_def _ _).mp
    (kuratowskiLowerSemicontinuous_firstExpSphere r) hq
  rw [mem_kuratowskiLiminf_iff] at hlim ⊢
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [firstSphere_eq_firstExpSphere hε hr]

/-- **Theorem 8(3) (`th:S`, embedded submanifold part)**: for `0 < ε` and `0 < r`,
`firstSphere ε r` is a 2-dimensional real-analytic (`ContDiff ℝ ω`) embedded submanifold of
`HeisVec = ℝ³`. -/
theorem isEmbeddedSubmanifold_firstSphere {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, HeisVec) ω 2 (firstSphere ε r) := by
  have hfin : Module.finrank ℝ HeisVec = 3 := by
    simp only [Module.finrank_prod, Module.finrank_self]
  refine Manifold.isEmbeddedSubmanifold_of_local_submersion
    (I := 𝓘(ℝ, HeisVec)) (r := ω) le_top (by omega) fun y hy ↦ ?_
  let k := Module.finrank ℝ HeisVec - 2
  have hk1 : k = 1 := by omega
  let U : Set HeisVec := interior (firstInvariantDomain ε)
  let g : HeisVec → (Fin k → ℝ) := fun q _ ↦ firstInteriorTime ε q - r
  have hyU : y ∈ U := by
    dsimp only [U]
    rw [← firstAttainableSet_eq_domain hε]
    exact firstSphere_subset_interior hε hr hy
  have hg_cd : ContDiffOn ℝ ω g U :=
    contDiffOn_pi.mpr fun _ ↦ (contDiffOn_firstInteriorTime hε).sub contDiffOn_const
  have hZU : firstSphere ε r ∩ U = {z ∈ U | g z = 0} := by
    ext z
    simp only [mem_inter_iff, mem_firstSphere_iff, mem_ofPred_eq, funext_iff, Pi.zero_apply, g]
    constructor
    · rintro ⟨⟨_, hd⟩, hzU⟩
      refine ⟨hzU, fun _ ↦ ?_⟩
      rw [← firstDistance_eq_firstInteriorTime hε hzU, hd, sub_self]
    · rintro ⟨hzU, hg0⟩
      refine ⟨⟨?_, ?_⟩, hzU⟩
      · rw [firstAttainableSet_eq_domain hε]
        exact interior_subset hzU
      · have h0 := hg0 ⟨0, by omega⟩
        rw [firstDistance_eq_firstInteriorTime hε hzU]
        linarith
  have hT_diff : DifferentiableAt ℝ (firstInteriorTime ε) y :=
    ((contDiffOn_firstInteriorTime hε).contDiffAt (isOpen_interior.mem_nhds hyU)).differentiableAt
      (by simp)
  have hg_fderiv :
      HasFDerivAt g (ContinuousLinearMap.pi fun _ : Fin k ↦ fderiv ℝ (firstInteriorTime ε) y) y :=
    hasFDerivAt_pi.mpr fun _ ↦ hT_diff.hasFDerivAt.sub_const r
  have hsurj : Function.Surjective
      (mfderiv 𝓘(ℝ, HeisVec) 𝓘(ℝ, Fin k → ℝ) g y) := by
    rw [hg_fderiv.hasMFDerivAt.mfderiv]
    have hL_ne : fderiv ℝ (firstInteriorTime ε) y ≠ 0 :=
      fderiv_firstInteriorTime_ne_zero hε hyU
    obtain ⟨v, hv⟩ : ∃ v : HeisVec, fderiv ℝ (firstInteriorTime ε) y v ≠ 0 := by
      by_contra hzero
      push Not at hzero
      exact hL_ne (ContinuousLinearMap.ext hzero)
    intro w
    let i₀ : Fin k := ⟨0, by omega⟩
    refine ⟨(w i₀ / fderiv ℝ (firstInteriorTime ε) y v) • v, ?_⟩
    funext j
    have hji : j = i₀ := Fin.ext (by omega)
    subst hji
    change ((ContinuousLinearMap.pi fun _ : Fin k ↦ fderiv ℝ (firstInteriorTime ε) y)
      ((w i₀ / fderiv ℝ (firstInteriorTime ε) y v) • v)) i₀ = w i₀
    rw [ContinuousLinearMap.pi_apply, map_smul, smul_eq_mul]
    exact div_mul_cancel₀ (w i₀) hv
  exact ⟨U, g, isOpen_interior, hyU, hg_cd.contMDiffOn, hZU, hsurj⟩

/-- **Theorem 8(3) (`th:S`, intrinsic real-analytic manifold structure)**: for `0 < ε` and
`0 < r`, `firstSphere ε r` admits a 2-dimensional real-analytic (`ContDiff ℝ ω`) manifold
structure for which the inclusion `Subtype.val : firstSphere ε r → HeisVec` is a real-analytic
embedding. -/
theorem exists_inducedManifold_smoothEmbedding_firstSphere {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) :
    ∃ C : ChartedSpace (Fin 2 → ℝ) (firstSphere ε r),
      let _ := C
      IsManifold 𝓘(ℝ, Fin 2 → ℝ) ω (firstSphere ε r) ∧
      Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, HeisVec) ω
        (Subtype.val : firstSphere ε r → HeisVec) :=
  (isEmbeddedSubmanifold_firstSphere hε hr).exists_inducedManifold_smoothEmbedding

/-- **Theorem 8(3) (`th:S`, noncompactness)**: for `0 < ε` and `0 < r`, the Lorentzian sphere
`firstSphere ε r` is not compact (and is nonempty, e.g. containing `(r, 0, 0)`). -/
theorem not_isCompact_firstSphere {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) :
    ¬ IsCompact (firstSphere ε r) := by
  intro hcomp
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hcomp.isBounded
  let y : ℝ := |C| + 1
  let q : HeisVec := (√(y ^ 2 + r ^ 2), y, 0)
  have hq_mem : q ∈ firstSphere ε r := by
    have hq_inter : q ∈ firstSphere ε r ∩ {p : HeisVec | p.2.2 = 0} := by
      rw [firstSphere_inter_z_zero_eq hε hr.le, mem_ofPred_eq]
      exact ⟨rfl, rfl⟩
    exact hq_inter.1
  have hnorm_y : |y| ≤ ‖q‖ := by
    simp [q, Real.norm_eq_abs]
  have hle : |y| ≤ C := hnorm_y.trans (hC q hq_mem)
  have hy_pos : 0 < y := by dsimp only [y]; positivity
  rw [abs_of_pos hy_pos] at hle
  linarith [le_abs_self C]

/-! ### 3. Source Discrepancy Counterexamples (`sorry`-Free Disproofs) -/

/-- **Erratum counterexample (Theorem 3, `lor_heis2.tex` line 484)**:
the printed inequality `x ≤ y` fails to characterize `𝒜⁻` (`firstPastAttainableSet ε`).
At `(2, 2, 0)` with `ε = 1`, the printed conditions `x ≤ y` and `|z| ≤ φ₁(2, 2)` hold cleanly
(`2^2 - 2^2 = 0`, in the natural domain of `arcosh`), yet `(2, 2, 0) ∉ firstPastAttainableSet 1`
(the true condition is `|y| ≤ -x`, equivalently `x ≤ -|y|`). -/
theorem erratum_th_attain_past_counterexample :
    (2 : ℝ) ≤ 2 ∧ |(0 : ℝ)| ≤ firstBoundaryProfile 1 2 2 ∧
      (2, 2, 0) ∉ firstPastAttainableSet 1 := by
  refine ⟨le_rfl, ?_, ?_⟩
  · have hprof : firstBoundaryProfile 1 2 2 = 0 := by
      simp
    rw [hprof, abs_zero]
  · rw [firstPastAttainableSet_eq zero_lt_one, mem_ofPred_eq]
    intro h
    linarith [h.1, abs_nonneg (2 : ℝ)]

/-- **Erratum counterexample (Theorem 7(2), `lor_heis2.tex` line 592)**:
the printed claim "`q = (x, y, 0) ∈ M → d(q) = √(x² - y²)`" omits the reachability hypothesis
`|y| ≤ x` (`q ∈ 𝒜`). At `q = (-2, 0, 0)`, `q.2.2 = 0` and `0 < x² - y² = 4` (so `√(x² - y²) = 2`
is genuinely positive without `sqrt` totalization), yet `q ∉ firstAttainableSet 1` and
`firstDistance 1 q ≠ √(q.1² - q.2.1²)`. -/
theorem erratum_th_d_part2_counterexample :
    let q : HeisVec := (-2, 0, 0)
    q.2.2 = 0 ∧ 0 < q.1 ^ 2 - q.2.1 ^ 2 ∧ q ∉ firstAttainableSet 1 ∧
      firstDistance 1 q ≠ √(q.1 ^ 2 - q.2.1 ^ 2) := by
  intro q
  have hnot : q ∉ firstAttainableSet 1 := by
    rw [firstAttainableSet_eq_domain zero_lt_one, mem_firstInvariantDomain_iff]
    intro h
    dsimp only [q] at h
    norm_num at h
  refine ⟨rfl, by norm_num [q], hnot, ?_⟩
  rw [firstDistance_eq_zero_of_not_mem 1 hnot]
  have hsqrt : √(q.1 ^ 2 - q.2.1 ^ 2) = 2 := by
    dsimp only [q]
    rw [show (-2 : ℝ) ^ 2 - (0 : ℝ) ^ 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt]
  norm_num

/-- **Erratum counterexample (Theorem 8(2), `lor_heis2.tex` line 618)**:
the printed identity `S(r) ∩ {z = 0} = {(x, y, z) | z = 0, x = √(y² + z²)}` erroneously writes
`z²` instead of `r²`. For `ε = 1, r = 1`, the point `q = (1, 0, 0)` belongs to
`firstSphere 1 1 ∩ {z = 0}` yet `q.1 ≠ √(q.2.1² + q.2.2²)`. -/
theorem erratum_th_S_part2_counterexample :
    let q : HeisVec := (1, 0, 0)
    q ∈ firstSphere 1 1 ∩ {p : HeisVec | p.2.2 = 0} ∧
      q.1 ≠ √(q.2.1 ^ 2 + q.2.2 ^ 2) := by
  intro q
  refine ⟨?_, by norm_num [q]⟩
  rw [firstSphere_inter_z_zero_eq zero_lt_one zero_le_one, mem_ofPred_eq]
  exact ⟨rfl, by norm_num [q]⟩

/-- **Erratum counterexample (Section 3.6, eqs. `conj_preim`/`conj_im` and Proposition 6,
`lor_heis2.tex` lines 942–952)**: for the second Lorentzian family (`ε = 1`), the Jacobian factor
`secondJacFactor θ τ` also vanishes at non-vertical parameters `θ ≠ 0` (already at `θ = 1`) and
positive forward time `0 < t < 2π / |h₃|` (`τ = h₃ t ∈ (-3π/2, -π)`), where the `3×3` Jacobian
determinant `det (∂(x, y, z)/∂(θ, φ, τ))` vanishes and the corresponding conjugate point lies off
the vertical axis `{x = y = 0}`. (Moreover, at `θ = 0`, `secondExpJacobian 1 0 τ = 0` holds for
every `τ`, e.g. `τ = -1`.) -/
theorem erratum_second_conj_preim_counterexample :
    (secondExpJacobian 1 0 (-1) = 0 ∧ Matrix.det (secondExpJacobianMatrix 1 0 0 (-1)) = 0 ∧
      ¬ ∃ n : ℤ, (-1 : ℝ) = 2 * Real.pi * n) ∧
    ∃ τ < 0,
      let h₃ := -Real.cosh 1 / 1
      let t := -τ / Real.cosh 1
      h₃ * t = τ ∧ 0 < t ∧ t < 2 * Real.pi / |h₃| ∧
      (1 : ℝ) ≠ 0 ∧ secondExpJacobian 1 1 τ = 0 ∧
      (∀ φ : ℝ, Matrix.det (secondExpJacobianMatrix 1 1 φ τ) = 0) ∧
      (∀ φ : ℝ, (secondExp 1 1 φ τ).1 ^ 2 + (secondExp 1 1 φ τ).2.1 ^ 2 ≠ 0) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · simp [secondExpJacobian_def]
  · rw [secondExpJacobian_eq]; simp [secondExpJacobian_def]
  · rintro ⟨n, hn⟩
    rcases le_or_gt n 0 with hn0 | hn0
    · rcases lt_or_eq_of_le hn0 with hn_neg | rfl
      · have hn_le : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hn_neg
        nlinarith [Real.pi_gt_three]
      · rw [Int.cast_zero, mul_zero] at hn; norm_num at hn
    · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
      nlinarith [Real.pi_gt_three]
  · have hcosh_pos : 0 < Real.cosh 1 := Real.cosh_pos 1
    have hcosh_ne : Real.cosh 1 ≠ 0 := hcosh_pos.ne'
    have hexp_ge : (5 / 2 : ℝ) ≤ Real.exp 1 := by
      have hsum := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 3
      simpa [Finset.sum_range_succ, Nat.factorial] using by linarith
    have hexp_neg_le : Real.exp (-1) ≤ 2 / 5 := by
      rw [Real.exp_neg]
      have := inv_anti₀ (by norm_num : (0 : ℝ) < 5 / 2) hexp_ge
      linarith
    have hsinh_gt_one : 1 < Real.sinh 1 := by
      rw [Real.sinh_eq]
      linarith
    have hf_cont : Continuous (fun s : ℝ ↦ secondJacFactor 1 s) := by
      simp only [secondJacFactor_def]
      exact ((continuous_const.mul (continuous_const.sub Real.continuous_cos)).div_const _).add
        ((continuous_id.mul Real.continuous_sin).mul continuous_const)
    have hf_pi : 0 < secondJacFactor 1 Real.pi := by
      rw [secondJacFactor_def, Real.cos_pi, Real.sin_pi]
      positivity
    have hf_3pi2 : secondJacFactor 1 (3 * Real.pi / 2) < 0 := by
      have hcos : Real.cos (3 * Real.pi / 2) = 0 := by
        rw [show (3 * Real.pi / 2 : ℝ) = Real.pi + Real.pi / 2 by ring,
          Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]
        norm_num
      have hsin : Real.sin (3 * Real.pi / 2) = -1 := by
        rw [show (3 * Real.pi / 2 : ℝ) = Real.pi + Real.pi / 2 by ring,
          Real.sin_add, Real.sin_pi, Real.cos_pi, Real.sin_pi_div_two]
        norm_num
      rw [secondJacFactor_def, hcos, hsin, Real.tanh_eq_sinh_div_cosh]
      have hnum : 2 - (3 * Real.pi / 2) * Real.sinh 1 ^ 2 < 0 := by
        have hsinh_sq : 1 < Real.sinh 1 ^ 2 := by nlinarith
        nlinarith [Real.pi_gt_three]
      have hrewrite :
          2 * (1 - 0) / Real.cosh 1 ^ 2 +
            (3 * Real.pi / 2) * (-1) * (Real.sinh 1 / Real.cosh 1) ^ 2 =
            (2 - (3 * Real.pi / 2) * Real.sinh 1 ^ 2) / Real.cosh 1 ^ 2 := by
        ring
      rw [hrewrite]
      exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos hcosh_pos)
    have hpi_le : Real.pi ≤ 3 * Real.pi / 2 := by linarith [Real.pi_pos]
    obtain ⟨τ₀, hτ₀_mem, hτ₀_zero⟩ :=
      intermediate_value_Icc' hpi_le hf_cont.continuousOn
        ⟨hf_3pi2.le, hf_pi.le⟩
    refine ⟨-τ₀, by linarith [Real.pi_pos, hτ₀_mem.1], ?_⟩
    dsimp only
    have hτ₀_pos : 0 < τ₀ := Real.pi_pos.trans_le hτ₀_mem.1
    have hfac_neg : secondJacFactor 1 (-τ₀) = 0 := by
      rw [secondJacFactor_def, Real.cos_neg, Real.sin_neg]
      simpa [secondJacFactor_def] using hτ₀_zero
    have hdet_zero : ∀ φ : ℝ, Matrix.det (secondExpJacobianMatrix 1 1 φ (-τ₀)) = 0 := fun φ ↦ by
      rw [secondExpJacobian_eq, secondExpJacobian_def, hfac_neg]
      simp
    have hcos_nonpos : Real.cos (-τ₀) ≤ 0 := by
      rw [Real.cos_neg]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le
        (by linarith [Real.pi_pos, hτ₀_mem.1]) (by linarith [hτ₀_mem.2])
    have hoff_axis : ∀ φ : ℝ,
        (secondExp 1 1 φ (-τ₀)).1 ^ 2 + (secondExp 1 1 φ (-τ₀)).2.1 ^ 2 ≠ 0 := by
      intro φ
      rw [secondExp_def]
      dsimp only
      have hid : (-1 * Real.tanh 1 * (Real.cos φ * Real.sin (-τ₀) +
            Real.sin φ * (Real.cos (-τ₀) - 1))) ^ 2 +
          (-1 * Real.tanh 1 * (Real.sin φ * Real.sin (-τ₀) -
            Real.cos φ * (Real.cos (-τ₀) - 1))) ^ 2 =
          Real.tanh 1 ^ 2 * 2 * (1 - Real.cos (-τ₀)) := by
        have h1 := Real.sin_sq_add_cos_sq φ
        have h2 := Real.sin_sq_add_cos_sq (-τ₀)
        linear_combination (Real.tanh 1 ^ 2 * (Real.sin (-τ₀) ^ 2 + (Real.cos (-τ₀) - 1) ^ 2)) *
          h1 + Real.tanh 1 ^ 2 * h2
      rw [hid]
      have htanh_ne : Real.tanh 1 ≠ 0 := by
        rw [Real.tanh_eq_sinh_div_cosh]
        exact div_ne_zero (by linarith) hcosh_ne
      have h1m : 0 < 1 - Real.cos (-τ₀) := by linarith
      positivity
    refine ⟨?_, ?_, ?_, one_ne_zero, ?_, hdet_zero, hoff_axis⟩
    · field_simp [hcosh_ne]
    · exact div_pos (by linarith) hcosh_pos
    · have habs : |-Real.cosh 1 / 1| = Real.cosh 1 := by
        rw [div_one, abs_neg, abs_of_pos hcosh_pos]
      rw [habs, div_lt_div_iff_of_pos_right hcosh_pos]
      linarith [hτ₀_mem.2, Real.pi_pos]
    · rw [secondExpJacobian_def, hfac_neg, mul_zero]

end Papers.arxiv_2511_19140
