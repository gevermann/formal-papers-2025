module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feng Chen, Kegan Li, Yiran Meng, Zhiyi
   Xiao, Pengqi Wu, "BIAN: A Deep Learning Method to Solve Inverse Problems Using Only Boundary
   Information", arXiv:2501.08006 (v1), https://arxiv.org/abs/2501.08006. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_08006.ConvergenceTheorem
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Intended-Domain Non-Vacuity Witness and Additional Errata Verification

This module constructs a concrete two-dimensional intended-domain witness on the unit square
$U = [0, 1]^2 \subset \mathbb{R}^2$ and boundary segment $\Gamma = [0, 1] \times \{0\}$
equipped with uniform Lebesgue probability measures, proving that all hypotheses of
`BianConvergenceAssumptions` (Assumption 3.1) and `theorem1_bian_convergence_bound`
(Theorem 1) are jointly satisfiable. It also records a numerical counterexample for the
interior-constant typographical substitution in `README.md#formalization-notes`.

## Main declarations

* `Papers.«arxiv-2501.08006».unitSquare2D`, `Papers.«arxiv-2501.08006».unitBottomEdge2D`:
  the two-dimensional unit square $[0, 1]^2$ and bottom boundary edge $[0, 1] \times \{0\}$.
* `Papers.«arxiv-2501.08006».unitBoundaryMeasure2D`,
  `Papers.«arxiv-2501.08006».unitInteriorMeasure2D`:
  uniform Lebesgue probability measures concentrated on $\Gamma$ and $U$.
* `Papers.«arxiv-2501.08006».unitSquareSegmentAssumptions_nonempty`:
  constructive proof that `BianConvergenceAssumptions unitSquare2D unitBottomEdge2D
  unitBoundaryMeasure2D unitInteriorMeasure2D (1 / 2) 2 (1 / 4) 4 1 1` holds.
* `Papers.«arxiv-2501.08006».erratum_interior_constant_mismatch`:
  numerical verification that replacing $c_i$ by $c_b$ in $C_{\max}$ (`\label{eq4_4}`)
  underestimates the constant when $c_i \ll c_b$.

## Source correspondence

* `article.tex` (`arXiv:2501.08006v1`):
  Section 3, Assumption 3.1 (`\label{as_1}`), Theorem 1 (`\label{th_1}`, `\label{eq4_4}`),
  and Section 4.1 (`\label{sec4_1}`, unit-square domain $(0, 1)^2$).
-/

public section

open scoped NNReal ENNReal BigOperators
open MeasureTheory Set Metric

namespace Papers.arxiv_2501_08006

/-- The two-dimensional unit square $U = [0, 1]^2 \subset \mathbb{R}^2$. -/
def unitSquare2D : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Icc 0 1 ∧ x 1 ∈ Set.Icc 0 1}

/-- The bottom boundary edge $\Gamma = [0, 1] \times \{0\} \subset \partial U$. -/
def unitBottomEdge2D : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Icc 0 1 ∧ x 1 = 0}

/-- Isometric embedding of $t \in \mathbb{R}$ as $(t, 0) \in \mathbb{R}^2$. -/
noncomputable def embedBottom (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![t, 0]

/-- Isometric embedding of $(x, y) \in \mathbb{R}^2$ into `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def embedSquare (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![p.1, p.2]

private lemma embedBottom_apply_zero (t : ℝ) : (embedBottom t) 0 = t := rfl

private lemma embedBottom_apply_one (t : ℝ) : (embedBottom t) 1 = 0 := rfl

private lemma embedSquare_apply_zero (p : ℝ × ℝ) : (embedSquare p) 0 = p.1 := rfl

private lemma embedSquare_apply_one (p : ℝ × ℝ) : (embedSquare p) 1 = p.2 := rfl

private lemma injective_embedBottom : Function.Injective embedBottom := by
  intro t₁ t₂ h
  have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  simpa [embedBottom_apply_zero] using this

private lemma injective_embedSquare : Function.Injective embedSquare := by
  intro p₁ p₂ h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
  simp only [embedSquare_apply_zero, embedSquare_apply_one] at h0 h1
  exact Prod.ext h0 h1

private lemma measurableEmbedding_embedBottom : MeasurableEmbedding embedBottom := by
  refine Topology.IsClosedEmbedding.measurableEmbedding ?_
  refine Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap ?_ injective_embedBottom ?_
  · refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact continuous_id
    · exact continuous_const
  · intro s hs
    have himg : embedBottom '' s =
        {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ s ∧ x 1 = 0} := by
      ext x
      simp only [Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨ht, rfl⟩
      · rintro ⟨hx0, hx1⟩
        refine ⟨x 0, hx0, ?_⟩
        ext i
        fin_cases i
        · rfl
        · simp [embedBottom_apply_one, hx1]
    rw [himg, Set.ofPred_and]
    exact (hs.preimage ((continuous_apply (0 : Fin 2)).comp
      (PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ)))).inter
      (isClosed_singleton.preimage ((continuous_apply (1 : Fin 2)).comp
        (PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ))))

private lemma measurableEmbedding_embedSquare : MeasurableEmbedding embedSquare := by
  refine Topology.IsClosedEmbedding.measurableEmbedding ?_
  refine Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap ?_ injective_embedSquare ?_
  · refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd
  · intro s hs
    have himg : embedSquare '' s =
        {x : EuclideanSpace ℝ (Fin 2) | (x 0, x 1) ∈ s} := by
      ext x
      simp only [Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact hp
      · intro hx
        refine ⟨(x 0, x 1), hx, ?_⟩
        ext i
        fin_cases i <;> rfl
    rw [himg]
    have hcont : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0, x 1) :=
      Continuous.prodMk
        ((continuous_apply (0 : Fin 2)).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ)))
        ((continuous_apply (1 : Fin 2)).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ)))
    exact hs.preimage hcont

/-- Uniform Lebesgue probability measure on $[0, 1]$. -/
noncomputable def unitIntervalMeasure : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) 1)

/-- Uniform probability measure $\mu_b$ supported on $\Gamma = [0, 1] \times \{0\}$. -/
noncomputable def unitBoundaryMeasure2D : Measure (EuclideanSpace ℝ (Fin 2)) :=
  unitIntervalMeasure.map embedBottom

/-- Uniform probability measure $\mu_i$ supported on $U = [0, 1]^2$. -/
noncomputable def unitInteriorMeasure2D : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (unitIntervalMeasure.prod unitIntervalMeasure).map embedSquare

theorem measurableSet_unitSquare2D : MeasurableSet unitSquare2D := by
  unfold unitSquare2D
  rw [Set.ofPred_and]
  refine MeasurableSet.inter ?_ ?_
  · exact measurableSet_Icc.preimage ((continuous_apply (0 : Fin 2)).comp
      (PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ))).measurable
  · exact measurableSet_Icc.preimage ((continuous_apply (1 : Fin 2)).comp
      (PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ))).measurable

theorem measurableSet_unitBottomEdge2D : MeasurableSet unitBottomEdge2D := by
  unfold unitBottomEdge2D
  rw [Set.ofPred_and]
  refine MeasurableSet.inter ?_ ?_
  · exact measurableSet_Icc.preimage ((continuous_apply (0 : Fin 2)).comp
      (PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ))).measurable
  · exact (measurableSet_singleton 0).preimage ((continuous_apply (1 : Fin 2)).comp
      (PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ))).measurable

private instance instIsProbabilityMeasure_unitIntervalMeasure :
    IsProbabilityMeasure unitIntervalMeasure := by
  refine ⟨?_⟩
  simp [unitIntervalMeasure]

private noncomputable def unitSubIcc (N : ℕ) (k : Fin N) : Set ℝ :=
  if k.1 + 1 = N then Set.Icc ((k : ℝ) / N) 1
  else Set.Ico ((k : ℝ) / N) (((k : ℝ) + 1) / N)

private lemma measurableSet_unitSubIcc (N : ℕ) (k : Fin N) :
    MeasurableSet (unitSubIcc N k) := by
  unfold unitSubIcc
  split_ifs
  · exact measurableSet_Icc
  · exact measurableSet_Ico

private lemma pairwiseDisjoint_unitSubIcc (N : ℕ) :
    Pairwise fun j k : Fin N ↦ Disjoint (unitSubIcc N j) (unitSubIcc N k) := by
  intro j k hjk
  rw [Set.disjoint_left]
  intro t htj htk
  unfold unitSubIcc at htj htk
  rcases lt_trichotomy j.1 k.1 with hlt | heq | hgt
  · have hj_ne : j.1 + 1 ≠ N := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj_ne] at htj
    have hle : ((j : ℝ) + 1) / N ≤ (k : ℝ) / N := by
      gcongr
      exact_mod_cast Nat.succ_le_of_lt hlt
    split_ifs at htk
    · linarith [htj.2, htk.1]
    · linarith [htj.2, htk.1]
  · exact hjk (Fin.ext heq)
  · have hk_ne : k.1 + 1 ≠ N := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk_ne] at htk
    have hle : ((k : ℝ) + 1) / N ≤ (j : ℝ) / N := by
      gcongr
      exact_mod_cast Nat.succ_le_of_lt hgt
    split_ifs at htj
    · linarith [htk.2, htj.1]
    · linarith [htk.2, htj.1]

private lemma iUnion_unitSubIcc {N : ℕ} (hN : 1 ≤ N) :
    (⋃ k : Fin N, unitSubIcc N k) = Set.Icc (0 : ℝ) 1 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  ext t
  simp only [Set.mem_iUnion, Set.mem_Icc]
  constructor
  · rintro ⟨k, htk⟩
    unfold unitSubIcc at htk
    split_ifs at htk with hk
    · refine ⟨le_trans (by positivity) htk.1, htk.2⟩
    · refine ⟨le_trans (by positivity) htk.1, ?_⟩
      have hle1 : ((k : ℝ) + 1) / N ≤ 1 := by
        rw [div_le_one hN_pos]
        exact_mod_cast Nat.succ_le_of_lt k.2
      exact le_trans htk.2.le hle1
  · rintro ⟨ht0, ht1⟩
    by_cases htop : ((N : ℝ) - 1) / N ≤ t
    · refine ⟨⟨N - 1, by omega⟩, ?_⟩
      unfold unitSubIcc
      have hlast : N - 1 + 1 = N := by omega
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hlast h]
      have hcast : (((⟨N - 1, by omega⟩ : Fin N) : ℕ) : ℝ) = (N : ℝ) - 1 := by
        simp only [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
      rw [hcast]
      exact ⟨htop, ht1⟩
    · push Not at htop
      let m := Nat.floor (t * N)
      have hm_lt : m < N - 1 := by
        rw [Nat.floor_lt (mul_nonneg ht0 hN_pos.le)]
        have : t * (N : ℝ) < (N : ℝ) - 1 := (lt_div_iff₀ hN_pos).mp htop
        rwa [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
      refine ⟨⟨m, by omega⟩, ?_⟩
      unfold unitSubIcc
      have hm_ne : m + 1 ≠ N := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm_ne]
      refine ⟨?_, ?_⟩
      · rw [div_le_iff₀ hN_pos]
        exact Nat.floor_le (mul_nonneg ht0 hN_pos.le)
      · rw [lt_div_iff₀ hN_pos]
        exact Nat.lt_floor_add_one (t * N)

private lemma volume_unitSubIcc {N : ℕ} (hN : 1 ≤ N) (k : Fin N) :
    unitIntervalMeasure (unitSubIcc N k) = ENNReal.ofReal (1 / (N : ℝ)) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hsub : unitSubIcc N k ⊆ Set.Icc (0 : ℝ) 1 := by
    rw [← iUnion_unitSubIcc hN]
    exact Set.subset_iUnion _ k
  unfold unitIntervalMeasure
  rw [Measure.restrict_apply (measurableSet_unitSubIcc N k), Set.inter_eq_left.mpr hsub]
  unfold unitSubIcc
  split_ifs with hk
  · rw [Real.volume_Icc]
    congr 1
    have hkN : (k : ℝ) + 1 = N := by exact_mod_cast hk
    field_simp [hN_pos.ne']
    linarith
  · rw [Real.volume_Ico]
    congr 1
    field_simp [hN_pos.ne']
    ring

private lemma unitSubIcc_dist_center {N : ℕ} (hN : 1 ≤ N) (k : Fin N) {t : ℝ}
    (ht : t ∈ unitSubIcc N k) :
    |t - (2 * (k : ℝ) + 1) / (2 * (N : ℝ))| ≤ 1 / (2 * (N : ℝ)) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  unfold unitSubIcc at ht
  rw [abs_le]
  split_ifs at ht with hk
  · have hkN : (k : ℝ) + 1 = N := by exact_mod_cast hk
    constructor
    · have : ((k : ℝ) / N) - (2 * (k : ℝ) + 1) / (2 * (N : ℝ)) = -(1 / (2 * (N : ℝ))) := by
        field_simp [hN_pos.ne']
        ring
      linarith [ht.1]
    · have : 1 - (2 * (k : ℝ) + 1) / (2 * (N : ℝ)) = 1 / (2 * (N : ℝ)) := by
        field_simp [hN_pos.ne']
        linarith
      linarith [ht.2]
  · constructor
    · have : ((k : ℝ) / N) - (2 * (k : ℝ) + 1) / (2 * (N : ℝ)) = -(1 / (2 * (N : ℝ))) := by
        field_simp [hN_pos.ne']
        ring
      linarith [ht.1]
    · have : (((k : ℝ) + 1) / N) - (2 * (k : ℝ) + 1) / (2 * (N : ℝ)) = 1 / (2 * (N : ℝ)) := by
        field_simp [hN_pos.ne']
        ring
      linarith [ht.2.le]

/-- **Intended-Domain Non-Vacuity Theorem**:
The unit square $U = [0, 1]^2 \subset \mathbb{R}^2$ and bottom boundary edge
$\Gamma = [0, 1] \times \{0\}$ equipped with uniform Lebesgue probability measures
`unitBoundaryMeasure2D` and `unitInteriorMeasure2D` jointly satisfy all hypotheses of
Assumption 3.1 (`BianConvergenceAssumptions`) with constants
$c_b = 1/2$, $C_b = 2$, $c_i = 1/4$, $C_i = 4$, and scale thresholds $\varepsilon_{b,0} =
\varepsilon_{i,0} = 1$. -/
theorem unitSquareSegmentAssumptions_nonempty :
    BianConvergenceAssumptions unitSquare2D unitBottomEdge2D
      unitBoundaryMeasure2D unitInteriorMeasure2D (1 / 2) 2 (1 / 4) 4 1 1 := by
  have hprob_b : IsProbabilityMeasure unitBoundaryMeasure2D := by
    refine ⟨?_⟩
    unfold unitBoundaryMeasure2D
    rw [measurableEmbedding_embedBottom.map_apply, Set.preimage_univ, measure_univ]
  have hprob_i : IsProbabilityMeasure unitInteriorMeasure2D := by
    refine ⟨?_⟩
    unfold unitInteriorMeasure2D
    rw [measurableEmbedding_embedSquare.map_apply, Set.preimage_univ, measure_univ]
  have hμb_set : unitBoundaryMeasure2D unitBottomEdge2D = 1 := by
    unfold unitBoundaryMeasure2D
    rw [measurableEmbedding_embedBottom.map_apply]
    have hpre : embedBottom ⁻¹' unitBottomEdge2D = Set.Icc (0 : ℝ) 1 := by
      ext t
      simp [unitBottomEdge2D, embedBottom_apply_zero, embedBottom_apply_one]
    rw [hpre]
    simp [unitIntervalMeasure]
  have hμi_set : unitInteriorMeasure2D unitSquare2D = 1 := by
    unfold unitInteriorMeasure2D
    rw [measurableEmbedding_embedSquare.map_apply]
    have hpre : embedSquare ⁻¹' unitSquare2D = Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
      ext ⟨x, y⟩
      simp only [Set.mem_preimage, unitSquare2D, Set.mem_ofPred_eq, embedSquare_apply_zero,
        embedSquare_apply_one, Set.mem_prod, Set.mem_Icc]
    rw [hpre, Measure.prod_prod]
    simp [unitIntervalMeasure]
  refine ⟨hprob_b, hprob_i, hμb_set, hμi_set, by norm_num, by norm_num, by norm_num, by norm_num,
    ?_, ?_, ?_, ?_⟩
  · -- `CubePartitionHypothesis` on `Γ`
    rw [cubePartitionHypothesis_def]
    refine ⟨zero_lt_one, fun ε hε0 hε1 ↦ ?_⟩
    let N := Nat.ceil (1 / ε)
    have h1_le_inv : 1 ≤ 1 / ε := one_le_one_div hε0 hε1
    have h1_le_N : 1 ≤ N := Nat.one_le_ceil_iff.mpr (by positivity)
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hinv_le_N : 1 / ε ≤ (N : ℝ) := Nat.le_ceil _
    have hN_lt : (N : ℝ) < 1 / ε + 1 := Nat.ceil_lt_add_one (by positivity)
    have hcell_len_le : 1 / (N : ℝ) ≤ ε := by
      rw [div_le_iff₀ hN_pos]
      have := (div_le_iff₀ hε0).mp hinv_le_N
      linarith
    have hhalf_eps_le : ε / 2 ≤ 1 / (N : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) hN_pos]
      have hN_le_two_div : (N : ℝ) ≤ 2 / ε := by
        have h2 : 1 / ε + 1 ≤ 1 / ε + 1 / ε := add_le_add_right h1_le_inv _
        have h3 : 1 / ε + 1 / ε = 2 / ε := by ring
        linarith
      have := (le_div_iff₀ hε0).mp hN_le_two_div
      linarith
    refine ⟨N, fun k ↦ embedBottom '' unitSubIcc N k,
      fun k ↦ embedBottom ((2 * (k : ℝ) + 1) / (2 * (N : ℝ))), ?_, ?_, ?_, ?_, ?_⟩
    · intro k
      exact measurableEmbedding_embedBottom.measurableSet_image.mpr (measurableSet_unitSubIcc N k)
    · intro j k hjk
      exact (pairwiseDisjoint_unitSubIcc N hjk).image injective_embedBottom.injOn
        (Set.subset_univ _) (Set.subset_univ _)
    · rw [← Set.image_iUnion, iUnion_unitSubIcc h1_le_N]
      ext x
      simp only [Set.mem_image, unitBottomEdge2D, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨ht, rfl⟩
      · rintro ⟨hx0, hx1⟩
        refine ⟨x 0, hx0, ?_⟩
        ext i
        fin_cases i
        · rfl
        · simp [embedBottom_apply_one, hx1]
    · intro k x hxk
      rcases hxk with ⟨t, ht, rfl⟩
      rw [mem_hypercube_iff]
      intro r
      fin_cases r
      · have hd := unitSubIcc_dist_center h1_le_N k ht
        have hdiv : 1 / (2 * (N : ℝ)) = (1 / (N : ℝ)) / 2 := by ring
        change |t - (2 * (k : ℝ) + 1) / (2 * (N : ℝ))| ≤ ε / 2
        linarith
      · change |(0 : ℝ) - 0| ≤ ε / 2
        simp only [sub_self, abs_zero]
        positivity
    · intro k
      unfold unitBoundaryMeasure2D
      rw [measurableEmbedding_embedBottom.map_apply,
        Set.preimage_image_eq _ injective_embedBottom, volume_unitSubIcc h1_le_N k]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [one_div] at hhalf_eps_le
      norm_num
      linarith
  · -- `CubePartitionHypothesis` on `U`
    rw [cubePartitionHypothesis_def]
    refine ⟨zero_lt_one, fun ε hε0 hε1 ↦ ?_⟩
    let N := Nat.ceil (1 / ε)
    have h1_le_inv : 1 ≤ 1 / ε := one_le_one_div hε0 hε1
    have h1_le_N : 1 ≤ N := Nat.one_le_ceil_iff.mpr (by positivity)
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hinv_le_N : 1 / ε ≤ (N : ℝ) := Nat.le_ceil _
    have hN_lt : (N : ℝ) < 1 / ε + 1 := Nat.ceil_lt_add_one (by positivity)
    have hcell_len_le : 1 / (N : ℝ) ≤ ε := by
      rw [div_le_iff₀ hN_pos]
      have := (div_le_iff₀ hε0).mp hinv_le_N
      linarith
    have hhalf_eps_le : ε / 2 ≤ 1 / (N : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) hN_pos]
      have hN_le_two_div : (N : ℝ) ≤ 2 / ε := by
        have h2 : 1 / ε + 1 ≤ 1 / ε + 1 / ε := add_le_add_right h1_le_inv _
        have h3 : 1 / ε + 1 / ε = 2 / ε := by ring
        linarith
      have := (le_div_iff₀ hε0).mp hN_le_two_div
      linarith
    let rect2D : Fin (N * N) → Set (ℝ × ℝ) := fun idx ↦
      let p := finProdFinEquiv.symm idx
      unitSubIcc N p.1 ×ˢ unitSubIcc N p.2
    refine ⟨N * N, fun idx ↦ embedSquare '' rect2D idx,
      fun idx ↦
        let p := finProdFinEquiv.symm idx
        embedSquare ((2 * (p.1 : ℝ) + 1) / (2 * (N : ℝ)), (2 * (p.2 : ℝ) + 1) / (2 * (N : ℝ))),
      ?_, ?_, ?_, ?_, ?_⟩
    · intro idx
      exact measurableEmbedding_embedSquare.measurableSet_image.mpr
        ((measurableSet_unitSubIcc N _).prod (measurableSet_unitSubIcc N _))
    · intro idx₁ idx₂ hne
      have hdisj_rect : Disjoint (rect2D idx₁) (rect2D idx₂) := by
        rw [Set.disjoint_prod]
        have hp_ne : finProdFinEquiv.symm idx₁ ≠ finProdFinEquiv.symm idx₂ :=
          fun h ↦ hne (finProdFinEquiv.symm.injective h)
        by_cases h1 : (finProdFinEquiv.symm idx₁).1 = (finProdFinEquiv.symm idx₂).1
        · right
          have h2 : (finProdFinEquiv.symm idx₁).2 ≠ (finProdFinEquiv.symm idx₂).2 :=
            fun h2 ↦ hp_ne (Prod.ext h1 h2)
          exact pairwiseDisjoint_unitSubIcc N h2
        · left
          exact pairwiseDisjoint_unitSubIcc N h1
      exact hdisj_rect.image injective_embedSquare.injOn (Set.subset_univ _) (Set.subset_univ _)
    · rw [← Set.image_iUnion]
      have hunion_sq : (⋃ idx : Fin (N * N), rect2D idx) =
          Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
        ext ⟨x, y⟩
        simp only [rect2D, Set.mem_iUnion, Set.mem_prod]
        constructor
        · rintro ⟨idx, hx, hy⟩
          refine ⟨?_, ?_⟩
          · rw [← iUnion_unitSubIcc h1_le_N]; exact Set.mem_iUnion.mpr ⟨_, hx⟩
          · rw [← iUnion_unitSubIcc h1_le_N]; exact Set.mem_iUnion.mpr ⟨_, hy⟩
        · rintro ⟨hx, hy⟩
          rw [← iUnion_unitSubIcc h1_le_N, Set.mem_iUnion] at hx hy
          rcases hx with ⟨k, hxk⟩
          rcases hy with ⟨l, hyl⟩
          refine ⟨finProdFinEquiv (k, l), ?_⟩
          simpa using And.intro hxk hyl
      rw [hunion_sq]
      ext x
      simp only [Set.mem_image, Set.mem_prod, unitSquare2D, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
        exact ⟨ha, hb⟩
      · rintro ⟨hx0, hx1⟩
        refine ⟨(x 0, x 1), ⟨hx0, hx1⟩, ?_⟩
        ext i
        fin_cases i <;> rfl
    · intro idx x hxk
      rcases hxk with ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
      rw [mem_hypercube_iff]
      intro r
      have hdiv : 1 / (2 * (N : ℝ)) = (1 / (N : ℝ)) / 2 := by ring
      fin_cases r
      · have hd := unitSubIcc_dist_center h1_le_N _ ha
        change |a - (2 * ((finProdFinEquiv.symm idx).1 : ℝ) + 1) / (2 * (N : ℝ))| ≤ ε / 2
        linarith
      · have hd := unitSubIcc_dist_center h1_le_N _ hb
        change |b - (2 * ((finProdFinEquiv.symm idx).2 : ℝ) + 1) / (2 * (N : ℝ))| ≤ ε / 2
        linarith
    · intro idx
      unfold unitInteriorMeasure2D
      rw [measurableEmbedding_embedSquare.map_apply,
        Set.preimage_image_eq _ injective_embedSquare]
      dsimp [rect2D]
      rw [Measure.prod_prod, volume_unitSubIcc h1_le_N _, volume_unitSubIcc h1_le_N _,
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.rpow_two, sq]
      nlinarith
  · -- `BallUpperBoundHypothesis` on `Γ`
    rw [ballUpperBoundHypothesis_def]
    intro ε x hε hx
    unfold unitBoundaryMeasure2D
    rw [measurableEmbedding_embedBottom.map_apply]
    have hsub : embedBottom ⁻¹' (Metric.closedBall x ε ∩ unitBottomEdge2D) ⊆
        Set.Icc (x 0 - ε) (x 0 + ε) := by
      intro t ht
      rw [Set.mem_preimage, Set.mem_inter_iff, Metric.mem_closedBall, dist_eq_norm] at ht
      have h0 : |t - x 0| ≤ ε := by
        have hle := PiLp.norm_apply_le (embedBottom t - x) (0 : Fin 2)
        have hval : ‖(embedBottom t - x) (0 : Fin 2)‖ = |t - x 0| := by
          simp [embedBottom_apply_zero, Real.norm_eq_abs]
        rw [hval] at hle
        exact hle.trans ht.1
      rw [abs_le] at h0
      exact ⟨by linarith, by linarith⟩
    calc
      unitIntervalMeasure (embedBottom ⁻¹' (Metric.closedBall x ε ∩ unitBottomEdge2D))
        ≤ unitIntervalMeasure (Set.Icc (x 0 - ε) (x 0 + ε)) := measure_mono hsub
      _ ≤ volume (Set.Icc (x 0 - ε) (x 0 + ε)) := Measure.restrict_apply_le _ _
      _ = ENNReal.ofReal (2 * ε ^ ((2 : ℕ) - 1 : ℝ)) := by
          rw [Real.volume_Icc]
          congr 1
          norm_num
          ring
  · -- `BallUpperBoundHypothesis` on `U`
    rw [ballUpperBoundHypothesis_def]
    intro ε x hε hx
    unfold unitInteriorMeasure2D
    rw [measurableEmbedding_embedSquare.map_apply]
    have hsub : embedSquare ⁻¹' (Metric.closedBall x ε ∩ unitSquare2D) ⊆
        Set.Icc (x 0 - ε) (x 0 + ε) ×ˢ Set.Icc (x 1 - ε) (x 1 + ε) := by
      intro ⟨a, b⟩ ht
      rw [Set.mem_preimage, Set.mem_inter_iff, Metric.mem_closedBall, dist_eq_norm] at ht
      have ha : |a - x 0| ≤ ε := by
        have hle := PiLp.norm_apply_le (embedSquare (a, b) - x) (0 : Fin 2)
        have hval : ‖(embedSquare (a, b) - x) (0 : Fin 2)‖ = |a - x 0| := by
          simp [embedSquare_apply_zero, Real.norm_eq_abs]
        rw [hval] at hle
        exact hle.trans ht.1
      have hb : |b - x 1| ≤ ε := by
        have hle := PiLp.norm_apply_le (embedSquare (a, b) - x) (1 : Fin 2)
        have hval : ‖(embedSquare (a, b) - x) (1 : Fin 2)‖ = |b - x 1| := by
          simp [embedSquare_apply_one, Real.norm_eq_abs]
        rw [hval] at hle
        exact hle.trans ht.1
      rw [abs_le] at ha hb
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    calc
      (unitIntervalMeasure.prod unitIntervalMeasure)
          (embedSquare ⁻¹' (Metric.closedBall x ε ∩ unitSquare2D))
        ≤ (unitIntervalMeasure.prod unitIntervalMeasure)
            (Set.Icc (x 0 - ε) (x 0 + ε) ×ˢ Set.Icc (x 1 - ε) (x 1 + ε)) := measure_mono hsub
      _ = unitIntervalMeasure (Set.Icc (x 0 - ε) (x 0 + ε)) *
            unitIntervalMeasure (Set.Icc (x 1 - ε) (x 1 + ε)) := Measure.prod_prod _ _
      _ ≤ volume (Set.Icc (x 0 - ε) (x 0 + ε)) *
            volume (Set.Icc (x 1 - ε) (x 1 + ε)) :=
          mul_le_mul' (Measure.restrict_apply_le _ _) (Measure.restrict_apply_le _ _)
      _ = ENNReal.ofReal (4 * ε ^ (2 : ℝ)) := by
          rw [Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_mul (by linarith)]
          congr 1
          rw [Real.rpow_two, sq]
          ring

/-- **Errata Counterexample** (`README.md#formalization-notes`):
In Theorem 1 (`\label{eq4_4}`, line 376) and `\label{eq6_13}` (line 711), `article.tex`
prints $c_b^{-(2a+d)/d}$ instead of $c_i^{-(2a+d)/d}$ in the second branch of $C_{\max}$.
When $d = 2$, $a = 1$, $L_A = 1$, $c_b = 1$, and $c_i = 1/100$, the expression with $c_b$
gives $6$ whereas the true coefficient with $c_i$ is $60{,}000$. -/
theorem erratum_interior_constant_mismatch :
    let d : ℝ := 2
    let a : ℝ := 1
    let L_A : ℝ := 1
    let cb : ℝ := 1
    let ci : ℝ := 1 / 100
    3 * L_A ^ 2 * d ^ a * cb ^ (-(2 * a / d)) <
      3 * L_A ^ 2 * d ^ a * ci ^ (-(2 * a / d)) := by
  norm_num

end Papers.arxiv_2501_08006
