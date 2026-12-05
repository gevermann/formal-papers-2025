module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Haslebacher, Jonas Lill, Patrick
   Schnider, Simon Weber, "Query-Efficient Fixpoints of $\ell_p$-Contractions",
   arXiv:2503.16089, https://arxiv.org/abs/2503.16089, DOI:
   https://doi.org/10.46298/theoretics.26.17. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_16089.Centerpoint
public import Papers.arxiv_2503_16089.Defs

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Papers.arxiv_2503_16089.ContractionStep
import Papers.arxiv_2503_16089.HalfspaceGeometry

/-!
# Bounding-Box Containment, $\ell_1$ Dyadic Rounding, and Centerpoint Tightness

Axis-aligned bounding-box containment for $\ell_p$-centerpoints ($1 \le p < \infty$), $\ell_1$
dyadic-grid centerpoint rounding, and discrete and continuous tightness of the $1 / (d + 1)$
centerpoint fraction ($1 < p < \infty$, $0 < d$), following *Query-Efficient Fixpoints of
$\ell_p$-Contractions* (Haslebacher, Lill, Schnider, Weber, TheoretiCS 2026).

## Main declarations

* `Papers.arxiv_2503_16089.axisBox`, `Papers.arxiv_2503_16089.axisBox_def`,
  `Papers.arxiv_2503_16089.mem_axisBox_iff`,
  `Papers.arxiv_2503_16089.not_mem_unitCube_of_isMassCenterpoint_zero`,
  `Papers.arxiv_2503_16089.not_mem_unitCube_of_isDiscreteCenterpoint_empty`,
  `Papers.arxiv_2503_16089.mem_axisBox_of_isMassCenterpoint`,
  `Papers.arxiv_2503_16089.mem_unitCube_of_isMassCenterpoint`,
  `Papers.arxiv_2503_16089.mem_axisBox_of_isDiscreteCenterpoint`,
  `Papers.arxiv_2503_16089.mem_unitCube_of_isDiscreteCenterpoint`,
  `Papers.arxiv_2503_16089.exists_mem_unitCube_isMassCenterpoint`.
* `Papers.arxiv_2503_16089.exists_mem_dyadicGrid_isDiscreteCenterpoint_one`.
* `Papers.arxiv_2503_16089.not_tightness_zero_dim`,
  `Papers.arxiv_2503_16089.simplexFinset`, `Papers.arxiv_2503_16089.simplexFinset_def`,
  `Papers.arxiv_2503_16089.card_simplexFinset`,
  `Papers.arxiv_2503_16089.simplexFinset_subset_unitCube`,
  `Papers.arxiv_2503_16089.simplexFinset_nonempty`,
  `Papers.arxiv_2503_16089.exists_finset_subset_unitCube_centerpoint_tight`,
  `Papers.arxiv_2503_16089.exists_massDistribution_centerpoint_tight`.

## Source correspondence

`paper.tex` (`arXiv:2503.16089`), Sec. 3.4 & 4.2:
Lemma 3.19,
Tightness Lemma (Section 3.4, lines 457–463), and
Lemma 4.4.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace Pointwise

namespace Papers.arxiv_2503_16089

/-! ### 1. Axis-Aligned Bounding Boxes and Empty-Support Counterexamples -/

section BoundingBox

/-- The closed axis-aligned bounding box $\prod_i [a_i, b_i] \subseteq \mathbb{R}^d$. -/
def axisBox {d : ℕ} (a b : Fin d → ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x.ofLp i ∈ Set.Icc (a i) (b i)}

lemma axisBox_def {d : ℕ} (a b : Fin d → ℝ) :
    axisBox a b = {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x.ofLp i ∈ Set.Icc (a i) (b i)} := by
  rfl

lemma mem_axisBox_iff {d : ℕ} {a b : Fin d → ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ axisBox a b ↔ ∀ i : Fin d, x.ofLp i ∈ Set.Icc (a i) (b i) := by
  rfl

private lemma unitCube_eq_axisBox (d : ℕ) :
    unitCube d = axisBox (fun _ : Fin d ↦ (0 : ℝ)) (fun _ : Fin d ↦ (1 : ℝ)) := by
  ext x; simp [mem_unitCube_iff, mem_axisBox_iff]

/-- Counterexample refuting bounding-box containment without `0 < μ.real Set.univ`: at `d = 1`,
`μ = 0` is a mass distribution supported in `unitCube 1`, yet `2 • EuclideanSpace.single 0 1 ∉
unitCube 1` is an $\ell_p$-centerpoint of `0`. -/
theorem not_mem_unitCube_of_isMassCenterpoint_zero :
    ¬ ∀ (d : ℕ) (p : ℝ≥0∞) (μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d)))
      (c : EuclideanSpace ℝ (Fin d)),
      1 ≤ p → p ≠ ⊤ → IsMassDistribution μ → μ (unitCube d)ᶜ = 0 →
        IsMassCenterpoint p μ c → c ∈ unitCube d := by
  intro h; let c : EuclideanSpace ℝ (Fin 1) := (2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)
  have hμ : IsMassDistribution (0 : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 1))) :=
    isMassDistribution_iff.mpr ⟨Measure.AbsolutelyContinuous.zero _, by simp⟩
  have h0 := (mem_unitCube_iff.mp (h 1 2 0 c one_le_two (by norm_num) hμ (by simp)
    (fun _ _ ↦ by simp)) 0).2
  linarith [show c.ofLp 0 = 2 by simp [c]]

/-- Counterexample refuting bounding-box containment without `P.Nonempty`: at `d = 1`, `P = ∅`
lies in `unitCube 1`, yet `2 • EuclideanSpace.single 0 1 ∉ unitCube 1` is a discrete
$\ell_p$-centerpoint of `∅`. -/
theorem not_mem_unitCube_of_isDiscreteCenterpoint_empty :
    ¬ ∀ (d : ℕ) (p : ℝ≥0∞) (P : Finset (EuclideanSpace ℝ (Fin d)))
      (c : EuclideanSpace ℝ (Fin d)),
      1 ≤ p → p ≠ ⊤ → (P : Set (EuclideanSpace ℝ (Fin d))) ⊆ unitCube d →
        IsDiscreteCenterpoint p P c → c ∈ unitCube d := by
  intro h; let c : EuclideanSpace ℝ (Fin 1) := (2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)
  have h0 := (mem_unitCube_iff.mp (h 1 2 ∅ c one_le_two (by norm_num) (by simp)
    (fun _ _ ↦ by simp)) 0).2
  linarith [show c.ofLp 0 = 2 by simp [c]]

private lemma exists_axis_halfspace_disjoint_axisBox {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    {d : ℕ} {a b : Fin d → ℝ} {c : EuclideanSpace ℝ (Fin d)} (hc : c ∉ axisBox a b) :
    ∃ v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      limitHalfspace p c v ⊆ (axisBox a b)ᶜ := by
  rw [mem_axisBox_iff] at hc; push Not at hc; obtain ⟨i, hi⟩ := hc
  rcases not_and_or.mp hi with hlt | hgt
  · have hlt' : c.ofLp i < a i := lt_of_not_ge hlt
    refine ⟨(-1 : ℝ) • EuclideanSpace.single i (1 : ℝ),
      by rw [mem_sphere_zero_iff_norm]; simp [PiLp.norm_single], fun z hz hzb ↦ ?_⟩
    have hzi := ((mem_limitHalfspace_single_iff hp hp_top (by norm_num : (-1 : ℝ) ≠ 0)).mp hz).2
      (by norm_num)
    linarith [(mem_axisBox_iff.mp hzb i).1]
  · have hgt' : b i < c.ofLp i := lt_of_not_ge hgt
    refine ⟨(1 : ℝ) • EuclideanSpace.single i (1 : ℝ),
      by rw [mem_sphere_zero_iff_norm]; simp [PiLp.norm_single], fun z hz hzb ↦ ?_⟩
    have hzi := ((mem_limitHalfspace_single_iff hp hp_top (by norm_num : (1 : ℝ) ≠ 0)).mp hz).1
      zero_lt_one
    linarith [(mem_axisBox_iff.mp hzb i).2]

/-- Repaired bounding-box containment for mass distributions: when `1 ≤ p < ⊤`, `0 < μ.real
Set.univ`, and `μ` is supported in `axisBox a b`, every $\ell_p$-centerpoint of `μ` lies in
`axisBox a b`. -/
theorem mem_axisBox_of_isMassCenterpoint {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    {d : ℕ} {a b : Fin d → ℝ} {μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))}
    (hμ_pos : 0 < μ.real Set.univ) (hsupp : μ (axisBox a b)ᶜ = 0)
    {c : EuclideanSpace ℝ (Fin d)} (hc : IsMassCenterpoint p μ c) : c ∈ axisBox a b := by
  by_contra hc_not; obtain ⟨v, hv, hsub⟩ := exists_axis_halfspace_disjoint_axisBox hp hp_top hc_not
  have hmeas0 : μ (limitHalfspace p c v) = 0 := measure_mono_null hsub hsupp
  have hle := isMassCenterpoint_iff.mp hc v hv
  simp only [MeasureTheory.measureReal_def, hmeas0, ENNReal.toReal_zero] at hle
  rw [← MeasureTheory.measureReal_def] at hle
  linarith [show 0 < (1 / ((d : ℝ) + 1)) * μ.real Set.univ by positivity]

/-- Specialization of `mem_axisBox_of_isMassCenterpoint` to `unitCube d`. -/
theorem mem_unitCube_of_isMassCenterpoint {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    {d : ℕ} {μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))}
    (hμ_pos : 0 < μ.real Set.univ) (hsupp : μ (unitCube d)ᶜ = 0)
    {c : EuclideanSpace ℝ (Fin d)} (hc : IsMassCenterpoint p μ c) : c ∈ unitCube d := by
  rw [unitCube_eq_axisBox] at hsupp ⊢
  exact mem_axisBox_of_isMassCenterpoint hp hp_top hμ_pos hsupp hc

/-- Repaired bounding-box containment for finite point sets: when `1 ≤ p < ⊤`, `P.Nonempty`,
and `(P : Set _) ⊆ axisBox a b`, every discrete $\ell_p$-centerpoint of `P` lies in
`axisBox a b`. -/
theorem mem_axisBox_of_isDiscreteCenterpoint {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    {d : ℕ} {a b : Fin d → ℝ} {P : Finset (EuclideanSpace ℝ (Fin d))}
    (hP_ne : P.Nonempty) (hP_sub : (P : Set (EuclideanSpace ℝ (Fin d))) ⊆ axisBox a b)
    {c : EuclideanSpace ℝ (Fin d)} (hc : IsDiscreteCenterpoint p P c) : c ∈ axisBox a b := by
  classical
  by_contra hc_not; obtain ⟨v, hv, hsub⟩ := exists_axis_halfspace_disjoint_axisBox hp hp_top hc_not
  have hfilt_empty : @Finset.filter _ (· ∈ limitHalfspace p c v) (Classical.decPred _) P = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun z hz ↦
      (hsub (Finset.mem_filter.mp hz).2) (hP_sub (Finset.mem_coe.mpr (Finset.mem_filter.mp hz).1))
  have hle := isDiscreteCenterpoint_iff.mp hc v hv
  rw [hfilt_empty, Finset.card_empty, Nat.cast_zero] at hle
  linarith [div_pos (Nat.cast_pos.mpr hP_ne.card_pos) (by positivity : (0 : ℝ) < (d : ℝ) + 1)]

/-- Specialization of `mem_axisBox_of_isDiscreteCenterpoint` to `unitCube d`. -/
theorem mem_unitCube_of_isDiscreteCenterpoint {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    {d : ℕ} {P : Finset (EuclideanSpace ℝ (Fin d))}
    (hP_ne : P.Nonempty) (hP_sub : (P : Set (EuclideanSpace ℝ (Fin d))) ⊆ unitCube d)
    {c : EuclideanSpace ℝ (Fin d)} (hc : IsDiscreteCenterpoint p P c) : c ∈ unitCube d := by
  rw [unitCube_eq_axisBox] at hP_sub ⊢
  exact mem_axisBox_of_isDiscreteCenterpoint hp hp_top hP_ne hP_sub hc

/-- For `1 ≤ p < ⊤`, every nontrivial mass distribution `μ` (`0 < μ.real Set.univ`) supported
in `unitCube d` admits an $\ell_p$-centerpoint inside `unitCube d`. -/
theorem exists_mem_unitCube_isMassCenterpoint {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    {d : ℕ} {μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : IsMassDistribution μ) (hμ_pos : 0 < μ.real Set.univ) (hsupp : μ (unitCube d)ᶜ = 0) :
    ∃ c ∈ unitCube d, IsMassCenterpoint p μ c := by
  obtain ⟨c, _, hc⟩ := exists_mem_closedBall_isMassCenterpoint_of_unitCube hp hμ hsupp
  exact ⟨c, mem_unitCube_of_isMassCenterpoint hp hp_top hμ_pos hsupp hc, hc⟩

end BoundingBox

/-! ### 2. $\ell_1$ Dyadic-Grid Centerpoint Rounding -/

section L1Rounding

/-- Every subset `P ⊆ dyadicGrid d b` admits a discrete $\ell_1$-centerpoint `c' ∈ dyadicGrid d b`.
-/
theorem exists_mem_dyadicGrid_isDiscreteCenterpoint_one {d b : ℕ}
    {P : Finset (EuclideanSpace ℝ (Fin d))}
    (hP : (P : Set (EuclideanSpace ℝ (Fin d))) ⊆ dyadicGrid d b) :
    ∃ c' ∈ dyadicGrid d b, IsDiscreteCenterpoint 1 P c' := by
  classical
  rcases P.eq_empty_or_nonempty with rfl | hP_ne
  · exact ⟨0, zero_mem_dyadicGrid d b, fun _ _ ↦ by simp⟩
  obtain ⟨c, hc⟩ := exists_isDiscreteCenterpoint (le_rfl : (1 : ℝ≥0∞) ≤ 1) P
  have hc_cube : c ∈ unitCube d := mem_unitCube_of_isDiscreteCenterpoint (le_rfl : (1 : ℝ≥0∞) ≤ 1)
    ENNReal.one_ne_top hP_ne (hP.trans (dyadicGrid_subset_unitCube d b)) hc
  let c' : EuclideanSpace ℝ (Fin d) := roundToDyadicGrid d b c
  refine ⟨c', roundToDyadicGrid_mem d b c, fun v hv ↦ ?_⟩
  have hfilt_sub : @Finset.filter _ (· ∈ limitHalfspace 1 c v) (Classical.decPred _) P ⊆
      @Finset.filter _ (· ∈ limitHalfspace 1 c' v) (Classical.decPred _) P := fun z hz ↦ by
    obtain ⟨hzP, hzH⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨hzP, mem_limitHalfspace_one_of_sign_mono
      (roundToDyadicGrid_sign_mono hc_cube (hP (Finset.mem_coe.mpr hzP))) hzH⟩
  exact (isDiscreteCenterpoint_iff.mp hc v hv).trans
    (Nat.cast_le.mpr (Finset.card_le_card hfilt_sub))

end L1Rounding

/-! ### 3. Tightness of the $1 / (d + 1)$ Centerpoint Fraction ($1 < p < \infty$, $0 < d$) -/

section Tightness

/-- Counterexample refuting unrestricted `d : ℕ` tightness at `d = 0`: the sphere `S^{-1}` in
$\mathbb{R}^0$ is empty, so no `v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1` exists. -/
theorem not_tightness_zero_dim :
    ¬ ∀ (d : ℕ) (p : ℝ≥0∞), 1 < p → p ≠ ⊤ →
      ∃ P : Finset (EuclideanSpace ℝ (Fin d)),
        (P : Set (EuclideanSpace ℝ (Fin d))) ⊆ unitCube d ∧
          ∀ c : EuclideanSpace ℝ (Fin d),
            ∃ v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
              ((@Finset.filter _ (· ∈ limitHalfspace p c v) (Classical.decPred _) P).card : ℝ) ≤
                (P.card : ℝ) / ((d : ℝ) + 1) := by
  intro h; obtain ⟨_, _, hc⟩ := h 0 2 (by norm_num : (1 : ℝ≥0∞) < 2) (by norm_num)
  obtain ⟨v, hv, _⟩ := hc 0
  rw [mem_sphere_zero_iff_norm, Subsingleton.elim v 0, norm_zero] at hv; norm_num at hv

/-- The standard `d`-simplex vertex finset `{0, e_0, ..., e_{d-1}} ⊆ unitCube d`. -/
def simplexFinset (d : ℕ) : Finset (EuclideanSpace ℝ (Fin d)) :=
  insert 0 (Finset.univ.image fun i : Fin d ↦ EuclideanSpace.single i (1 : ℝ))

lemma simplexFinset_def (d : ℕ) :
    simplexFinset d =
      insert 0 (Finset.univ.image fun i : Fin d ↦ EuclideanSpace.single i (1 : ℝ)) := by rfl

lemma zero_mem_simplexFinset (d : ℕ) : (0 : EuclideanSpace ℝ (Fin d)) ∈ simplexFinset d := by
  rw [simplexFinset_def]; exact Finset.mem_insert_self _ _

lemma single_mem_simplexFinset {d : ℕ} (i : Fin d) :
    EuclideanSpace.single i (1 : ℝ) ∈ simplexFinset d := by
  rw [simplexFinset_def]
  exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))

lemma simplexFinset_nonempty (d : ℕ) : (simplexFinset d).Nonempty := ⟨0, zero_mem_simplexFinset d⟩

lemma simplexFinset_subset_unitCube (d : ℕ) :
    (simplexFinset d : Set (EuclideanSpace ℝ (Fin d))) ⊆ unitCube d := by
  intro z hz; rw [Finset.mem_coe, simplexFinset_def, Finset.mem_insert, Finset.mem_image] at hz
  rcases hz with rfl | ⟨i, _, rfl⟩
  · exact zero_mem_unitCube d
  · rw [mem_unitCube_iff]; intro j
    simp only [Set.mem_Icc, EuclideanSpace.single, PiLp.single_apply]
    split_ifs <;> norm_num

lemma card_simplexFinset (d : ℕ) : (simplexFinset d).card = d + 1 := by
  rw [simplexFinset_def]
  have h0_not : (0 : EuclideanSpace ℝ (Fin d)) ∉
      Finset.univ.image (fun i : Fin d ↦ EuclideanSpace.single i (1 : ℝ)) := by
    rw [Finset.mem_image]; rintro ⟨i, _, hi⟩
    have hcoord := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp i) hi
    simp [EuclideanSpace.single] at hcoord
  have hinj : Function.Injective (fun i : Fin d ↦ EuclideanSpace.single i (1 : ℝ)) :=
    fun i j hij ↦ by
      by_contra hne; have hcoord := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp i) hij
      simp [EuclideanSpace.single, hne] at hcoord
  rw [Finset.card_insert_of_notMem h0_not, Finset.card_image_of_injective _ hinj, Finset.card_fin]

private lemma sum_single_ofLp {d : ℕ} (j : Fin d) :
    (∑ i : Fin d, EuclideanSpace.single i (1 : ℝ)).ofLp j = 1 := by
  rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single j
    (fun i _ hij ↦ by simp [EuclideanSpace.single, hij.symm])
    (fun hj ↦ absurd (Finset.mem_univ j) hj)]
  simp [EuclideanSpace.single]

private lemma diagUnitVec_mem_sphere {d : ℕ} (hd : 0 < d) :
    (-(1 / Real.sqrt d) • ∑ i : Fin d, EuclideanSpace.single i (1 : ℝ)) ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
  rw [mem_sphere_zero_iff_norm, neg_smul, norm_neg, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < 1 / Real.sqrt d)]
  have hsum_norm : ‖∑ i : Fin d, EuclideanSpace.single i (1 : ℝ)‖ = Real.sqrt d := by
    rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq]
    simp [show ∀ j : Fin d, (∑ i : Fin d, EuclideanSpace.single i (1 : ℝ)) j = 1 from
      fun j ↦ sum_single_ofLp j]
  rw [hsum_norm, one_div_mul_cancel (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hd))]

private lemma single_notMem_limitHalfspace_diag {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ⊤)
    {d : ℕ} (hd : 0 < d) (j : Fin d) :
    EuclideanSpace.single j (1 : ℝ) ∉ limitHalfspace p 0
      (-(1 / Real.sqrt d) • ∑ i : Fin d, EuclideanSpace.single i (1 : ℝ)) := by
  have hej_norm : lpNorm p (EuclideanSpace.single j (1 : ℝ)) = 1 := by
    rw [lpNorm_eq_sum_rpow hp.le hp_top]
    have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp).ne' hp_top
    rw [Finset.sum_eq_single j (fun i _ hij ↦ by
      simp [EuclideanSpace.single, hij, Real.zero_rpow hp_pos.ne'])
      (fun hj ↦ absurd (Finset.mem_univ j) hj)]; simp [EuclideanSpace.single]
  have hgrad : lpNormGrad p (EuclideanSpace.single j (1 : ℝ)) =
      EuclideanSpace.single j (1 : ℝ) := by
    apply PiLp.ext; intro i; rw [lpNormGrad_apply]
    have hpm1 : 0 < p.toReal - 1 :=
      sub_pos.mpr (by simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).mpr hp)
    simp only [EuclideanSpace.single, PiLp.single_apply]
    split_ifs <;> simp [Real.zero_rpow hpm1.ne']
  rw [mem_limitHalfspace_iff_exists_mem_lpNormSubdiff hp.le, sub_zero,
    lpNormSubdiff_of_one_lt_lt_top_eq_singleton hp hp_top hej_norm]
  rintro ⟨u, hu, huv⟩; rw [Set.mem_singleton_iff.mp hu, hgrad] at huv
  have hinner : ⟪EuclideanSpace.single j (1 : ℝ),
      -(1 / Real.sqrt d) • ∑ i : Fin d, EuclideanSpace.single i (1 : ℝ)⟫_ℝ =
      -(1 / Real.sqrt d) := by
    rw [neg_smul, inner_neg_right, real_inner_smul_right, EuclideanSpace.inner_single_left,
      starRingEnd_apply, star_one, one_mul, show (∑ i : Fin d, EuclideanSpace.single i (1 : ℝ)) j =
        (∑ i : Fin d, EuclideanSpace.single i (1 : ℝ)).ofLp j from rfl,
      sum_single_ofLp j, mul_one]
  rw [hinner] at huv; linarith [one_div_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd))]

/-- Discrete tightness of the `1 / (d + 1)` centerpoint fraction for all `0 < d` and
`1 < p < ⊤`: `simplexFinset d ⊆ unitCube d` satisfies that every `c` has a unit direction `v`
with at most `1 = P.card / (d + 1)` points in `limitHalfspace p c v`. -/
theorem exists_finset_subset_unitCube_centerpoint_tight {d : ℕ} (hd : 0 < d) {p : ℝ≥0∞}
    (hp : 1 < p) (hp_top : p ≠ ⊤) :
    ∃ P : Finset (EuclideanSpace ℝ (Fin d)),
      (P : Set (EuclideanSpace ℝ (Fin d))) ⊆ unitCube d ∧ P.Nonempty ∧
        ∀ c : EuclideanSpace ℝ (Fin d),
          ∃ v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
            ((@Finset.filter _ (· ∈ limitHalfspace p c v) (Classical.decPred _) P).card : ℝ) ≤
              (P.card : ℝ) / ((d : ℝ) + 1) := by
  classical
  refine ⟨simplexFinset d, simplexFinset_subset_unitCube d, simplexFinset_nonempty d, fun c ↦ ?_⟩
  rw [card_simplexFinset, show ((d + 1 : ℕ) : ℝ) / ((d : ℝ) + 1) = 1 by
    push_cast; exact div_self (by positivity)]
  by_cases hc : c = 0
  · subst hc; refine ⟨_, diagUnitVec_mem_sphere hd, ?_⟩
    have hsub : @Finset.filter _ (· ∈ limitHalfspace p 0
        (-(1 / Real.sqrt d) • ∑ i : Fin d, EuclideanSpace.single i (1 : ℝ)))
        (Classical.decPred _) (simplexFinset d) ⊆ {0} := fun z hz ↦ by
      obtain ⟨hzP, hzH⟩ := Finset.mem_filter.mp hz
      rw [simplexFinset_def, Finset.mem_insert, Finset.mem_image] at hzP
      rcases hzP with rfl | ⟨j, _, rfl⟩
      · exact Finset.mem_singleton_self 0
      · exact absurd hzH (single_notMem_limitHalfspace_diag hp hp_top hd j)
    exact_mod_cast (Finset.card_le_card hsub).trans (by simp)
  · obtain ⟨i, hi⟩ : ∃ i : Fin d, c.ofLp i ≠ 0 := by
      by_contra hnone; push Not at hnone; exact hc (PiLp.ext hnone)
    rcases lt_or_gt_of_ne hi with hc_neg | hc_pos
    · refine ⟨(-1 : ℝ) • EuclideanSpace.single i (1 : ℝ),
        by rw [mem_sphere_zero_iff_norm]; simp [PiLp.norm_single], ?_⟩
      have hem : @Finset.filter _ (· ∈ limitHalfspace p c
          ((-1 : ℝ) • EuclideanSpace.single i (1 : ℝ)))
          (Classical.decPred _) (simplexFinset d) = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun z hz ↦ by
          obtain ⟨hzP, hzH⟩ := Finset.mem_filter.mp hz
          have hzi := ((mem_limitHalfspace_single_iff hp.le hp_top
            (by norm_num : (-1 : ℝ) ≠ 0)).mp hzH).2 (by norm_num)
          linarith [(mem_unitCube_iff.mp
            (simplexFinset_subset_unitCube d (Finset.mem_coe.mpr hzP)) i).1]
      rw [hem, Finset.card_empty, Nat.cast_zero]; exact zero_le_one
    · refine ⟨(1 : ℝ) • EuclideanSpace.single i (1 : ℝ),
        by rw [mem_sphere_zero_iff_norm]; simp [PiLp.norm_single], ?_⟩
      have hsub : @Finset.filter _ (· ∈ limitHalfspace p c
          ((1 : ℝ) • EuclideanSpace.single i (1 : ℝ)))
          (Classical.decPred _) (simplexFinset d) ⊆ {EuclideanSpace.single i (1 : ℝ)} :=
        fun z hz ↦ by
          obtain ⟨hzP, hzH⟩ := Finset.mem_filter.mp hz
          have hzi := ((mem_limitHalfspace_single_iff hp.le hp_top
            (by norm_num : (1 : ℝ) ≠ 0)).mp hzH).1 zero_lt_one
          rw [simplexFinset_def, Finset.mem_insert, Finset.mem_image] at hzP
          rcases hzP with rfl | ⟨j, _, rfl⟩
          · simp only [PiLp.zero_apply] at hzi; linarith
          · by_cases hji : j = i
            · subst hji; exact Finset.mem_singleton_self _
            · have hc : (EuclideanSpace.single j (1 : ℝ)).ofLp i = 0 := by
                simp [EuclideanSpace.single, Ne.symm hji]
              linarith
      exact_mod_cast (Finset.card_le_card hsub).trans (by simp)

private lemma simplexFinset_pairwiseDisjoint_ball {d : ℕ} {r : ℝ} (hr : r ≤ 1 / 4) :
    (simplexFinset d : Set (EuclideanSpace ℝ (Fin d))).PairwiseDisjoint
      (fun z ↦ Metric.ball z r) := by
  intro z₁ hz₁ z₂ hz₂ hne; rw [Function.onFun, Set.disjoint_left]; intro y hy₁ hy₂
  rw [Metric.mem_ball] at hy₁ hy₂
  have hdist_ge : 1 ≤ dist z₁ z₂ := by
    rw [Finset.mem_coe, simplexFinset_def, Finset.mem_insert, Finset.mem_image] at hz₁ hz₂
    rcases hz₁ with rfl | ⟨i, _, rfl⟩ <;> rcases hz₂ with rfl | ⟨j, _, rfl⟩
    · exact absurd rfl hne
    · simp [dist_eq_norm, PiLp.norm_single]
    · simp [dist_eq_norm, PiLp.norm_single]
    · have hij : i ≠ j := fun h ↦ hne (by subst h; rfl)
      rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq]
      refine Real.le_sqrt_of_sq_le ?_
      have hterm : ((EuclideanSpace.single i (1 : ℝ) -
          EuclideanSpace.single j (1 : ℝ)) i) ^ 2 = 1 := by
        simp [PiLp.sub_apply, EuclideanSpace.single, hij]
      rw [one_pow]; exact le_trans hterm.symm.le
        (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
  rw [dist_comm y z₁] at hy₁; linarith [dist_triangle z₁ y z₂]

private lemma ball_not_mem_diag_halfspace {p : ℝ≥0∞} (hp : 1 ≤ p) {d : ℕ} (hd : 0 < d)
    {j : Fin d} {vDiag c₀ y : EuclideanSpace ℝ (Fin d)} {eps gap r₀ : ℝ} (heps : 0 < eps)
    (hr₀ : 0 < r₀) (hgap : lpNorm p (0 - eps • vDiag - EuclideanSpace.single j (1 : ℝ)) + gap <
      lpNorm p (0 - EuclideanSpace.single j (1 : ℝ))) (hr_gap : 5 * (d : ℝ) * r₀ ≤ gap)
    (htop : lpNorm ⊤ c₀ < r₀) (hyB : y ∈ Metric.ball (EuclideanSpace.single j (1 : ℝ)) r₀) :
    y ∉ limitHalfspace p c₀ vDiag := by
  rw [Metric.mem_ball, dist_eq_norm] at hyB
  have hdiff_bd : lpNorm p (c₀ - (y - EuclideanSpace.single j (1 : ℝ))) < 2 * (d : ℝ) * r₀ := by
    have h1 : lpNorm p c₀ < (d : ℝ) * r₀ := (lpNorm_le_card_mul_lpNorm_top hp c₀).trans_lt
      (by gcongr)
    have h2 : lpNorm p (y - EuclideanSpace.single j (1 : ℝ)) < (d : ℝ) * r₀ :=
      (lpNorm_le_card_mul_norm hp _).trans_lt (by gcongr)
    exact (lpNorm_sub_le hp c₀ _).trans_lt (by linarith)
  have h1 : lpNorm p (0 - EuclideanSpace.single j (1 : ℝ)) - lpNorm p (c₀ - y) ≤ 2 * (d : ℝ) * r₀ :=
    (le_abs_self _).trans ((abs_lpNorm_sub_lpNorm_le hp _ _).trans (by
      rw [← lpNorm_neg, show -((0 - EuclideanSpace.single j (1 : ℝ)) - (c₀ - y)) =
        c₀ - (y - EuclideanSpace.single j (1 : ℝ)) by abel]; exact hdiff_bd.le))
  have h2 : lpNorm p (c₀ - eps • vDiag - y) -
      lpNorm p (0 - eps • vDiag - EuclideanSpace.single j (1 : ℝ)) ≤ 2 * (d : ℝ) * r₀ :=
    (le_abs_self _).trans ((abs_lpNorm_sub_lpNorm_le hp _ _).trans (by
      rw [show (c₀ - eps • vDiag - y) - (0 - eps • vDiag - EuclideanSpace.single j (1 : ℝ)) =
        c₀ - (y - EuclideanSpace.single j (1 : ℝ)) by abel]; exact hdiff_bd.le))
  have hdr_pos : 0 < (d : ℝ) * r₀ := mul_pos (Nat.cast_pos.mpr hd) hr₀
  intro hyH; have hhalf := mem_limitHalfspace_iff.mp hyH eps heps; linarith

/-- Continuous tightness of the `1 / (d + 1)` centerpoint fraction for all `0 < d`, `1 < p < ⊤`,
and `0 < δ`: placing small disjoint balls around `simplexFinset d` (affinely scaled into
`unitCube d`) yields a nontrivial mass distribution `μ` supported in `unitCube d` for which every
point `c` has a unit direction `v` with `μ.real (limitHalfspace p c v) ≤ (1 / (d + 1) + δ) *
μ.real Set.univ`. -/
theorem exists_massDistribution_centerpoint_tight {d : ℕ} (hd : 0 < d) {p : ℝ≥0∞}
    (hp : 1 < p) (hp_top : p ≠ ⊤) {δ : ℝ} (hδ : 0 < δ) :
    ∃ μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d)),
      IsMassDistribution μ ∧ 0 < μ.real Set.univ ∧ μ (unitCube d)ᶜ = 0 ∧
        ∀ c : EuclideanSpace ℝ (Fin d), ∃ v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          μ.real (limitHalfspace p c v) ≤ (1 / ((d : ℝ) + 1) + δ) * μ.real Set.univ := by
  let vDiag : EuclideanSpace ℝ (Fin d) :=
    -(1 / Real.sqrt d) • ∑ i : Fin d, EuclideanSpace.single i (1 : ℝ)
  have hdiag : ∀ j : Fin d, ∃ eps gap : ℝ, 0 < eps ∧ 0 < gap ∧
      lpNorm p (0 - eps • vDiag - EuclideanSpace.single j (1 : ℝ)) + gap <
        lpNorm p (0 - EuclideanSpace.single j (1 : ℝ)) := fun j ↦ by
    obtain ⟨eps, heps, hlt⟩ : ∃ eps : ℝ, 0 < eps ∧ lpNorm p (0 - eps • vDiag -
        EuclideanSpace.single j (1 : ℝ)) < lpNorm p (0 - EuclideanSpace.single j (1 : ℝ)) := by
      by_contra hno; push Not at hno
      exact single_notMem_limitHalfspace_diag hp hp_top hd j (mem_limitHalfspace_iff.mpr hno)
    exact ⟨eps, (lpNorm p (0 - EuclideanSpace.single j (1 : ℝ)) -
        lpNorm p (0 - eps • vDiag - EuclideanSpace.single j (1 : ℝ))) / 2, heps,
      half_pos (sub_pos.mpr hlt), by linarith⟩
  choose eps gap heps_pos hgap_pos hgap_lt using hdiag
  let minGap : ℝ := Finset.univ.inf' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ gap
  have hminGap : 0 < minGap := (Finset.lt_inf'_iff _).mpr fun j _ ↦ hgap_pos j
  let r₀ : ℝ := min (1 / 4 : ℝ) (minGap / (5 * (d : ℝ)))
  have hr₀_pos : 0 < r₀ := lt_min (by norm_num) (by positivity)
  let Pballs : Set (EuclideanSpace ℝ (Fin d)) := ⋃ z ∈ simplexFinset d, Metric.ball z r₀
  have hPballs_meas : MeasurableSet Pballs :=
    (isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball).measurableSet
  have hballs_disj := simplexFinset_pairwiseDisjoint_ball (d := d) (r := r₀) (min_le_left _ _)
  have hPballs_bdd : Bornology.IsBounded Pballs :=
    (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin d))) (r := 2)).subset
      fun y hy ↦ by
        simp only [Pballs, Set.mem_iUnion, exists_prop] at hy; obtain ⟨z, hzP, hyz⟩ := hy
        have hz_norm : ‖z‖ ≤ 1 := by
          rw [simplexFinset_def, Finset.mem_insert, Finset.mem_image] at hzP
          rcases hzP with rfl | ⟨i, _, rfl⟩ <;> simp [PiLp.norm_single]
        rw [Metric.mem_closedBall, dist_zero_right]
        have hy_norm : ‖y‖ ≤ ‖y - z‖ + ‖z‖ := by
          simpa [sub_add_cancel] using norm_add_le (y - z) z
        have hyz' : ‖y - z‖ < r₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hyz
        linarith [min_le_left (1 / 4 : ℝ) (minGap / (5 * (d : ℝ)))]
  let μ₀ := MeasureTheory.volume.restrict Pballs
  let a₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ ↦ (1 / 4 : ℝ))
  let φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦ a₀ + (1 / 2 : ℝ) • x
  have hφ_meas : Measurable φ := (by dsimp only [φ]; fun_prop : Continuous φ).measurable
  have hcoord_ball : ∀ {y z : EuclideanSpace ℝ (Fin d)} (hyB : y ∈ Metric.ball z r₀) (i : Fin d),
      |y.ofLp i - z.ofLp i| < r₀ := fun {y z} hyB i ↦
    ((abs_ofLp_le_lpNorm one_le_two (y - z) i).trans (by simp [lpNorm_two_eq_norm])).trans_lt
      (by simpa [Metric.mem_ball, dist_eq_norm] using hyB : ‖y - z‖ < r₀)
  have hPballs_sub : Pballs ⊆ φ ⁻¹' unitCube d := fun y hy ↦ by
    simp only [Pballs, Set.mem_iUnion, exists_prop] at hy; obtain ⟨z, hzP, hyz⟩ := hy
    rw [Set.mem_preimage, mem_unitCube_iff]; intro i
    have hzi := mem_unitCube_iff.mp (simplexFinset_subset_unitCube d hzP) i
    rw [show (φ y).ofLp i = 1 / 4 + y.ofLp i / 2 by
      change (1 / 4 : ℝ) + (1 / 2 : ℝ) * y.ofLp i = _; ring]
    have hr₀_q : r₀ ≤ 1 / 4 := min_le_left _ _
    exact ⟨by linarith [(abs_lt.mp (hcoord_ball hyz i)).1, hzi.1],
      by linarith [(abs_lt.mp (hcoord_ball hyz i)).2, hzi.2]⟩
  let μ := μ₀.map φ; let Bvol := volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r₀)
  have hBvol_eq : ∀ z, MeasureTheory.volume (Metric.ball z r₀) = Bvol :=
    fun z ↦ Measure.addHaar_ball_center volume z r₀
  have hμ_univ : μ.real Set.univ = ((d : ℝ) + 1) * Bvol.toReal := by
    have hmap : μ Set.univ = μ₀ Set.univ := by
      dsimp only [μ]; rw [Measure.map_apply hφ_meas MeasurableSet.univ, Set.preimage_univ]
    have hPvol : μ₀ Set.univ = (((d + 1 : ℕ) : ℝ≥0∞)) * Bvol := by
      dsimp only [μ₀, Pballs]; rw [Measure.restrict_apply_univ,
        measure_biUnion_finset hballs_disj (fun _ _ ↦ measurableSet_ball)]
      simp [hBvol_eq, card_simplexFinset]
    rw [Measure.real, hmap, hPvol, ENNReal.toReal_mul, ENNReal.toReal_natCast]; push_cast; rfl
  have hμ_pos : 0 < μ.real Set.univ := by
    rw [hμ_univ]; exact mul_pos (by positivity)
      (ENNReal.toReal_pos (Metric.measure_ball_pos _ _ hr₀_pos).ne' measure_ball_lt_top.ne)
  refine ⟨μ, isMassDistribution_map_affine (isMassDistribution_volume_restrict_of_lt_top
    hPballs_bdd.measure_lt_top) a₀ (by norm_num), hμ_pos, ?_, fun c ↦ ?_⟩
  · dsimp only [μ]; rw [Measure.map_apply hφ_meas (measurableSet_unitCube d).compl]
    exact measure_mono_null (fun y hy ↦ show y ∈ Pballsᶜ from fun hyP ↦ hy (hPballs_sub hyP))
      (by dsimp only [μ₀]; rw [Measure.restrict_apply hPballs_meas.compl, Set.compl_inter_self,
        measure_empty])
  · let c₀ : EuclideanSpace ℝ (Fin d) := (2 : ℝ) • (c - a₀)
    have hφ_c₀ : a₀ + (1 / 2 : ℝ) • c₀ = c := by
      dsimp only [c₀]
      rw [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul, add_sub_cancel]
    have hbound : ∀ {z₀ v : EuclideanSpace ℝ (Fin d)},
        Pballs ∩ limitHalfspace p c₀ v ⊆ Metric.ball z₀ r₀ →
        μ.real (limitHalfspace p c v) ≤ (1 / ((d : ℝ) + 1) + δ) * μ.real Set.univ :=
      fun {z₀ v} hsub ↦ by
        have hmeq : μ.real (limitHalfspace p c v) = μ₀.real (limitHalfspace p c₀ v) := by
          have hpre : φ ⁻¹' limitHalfspace p c v = limitHalfspace p c₀ v := by
            have h1 := preimage_limitHalfspace_affine hp.le a₀ c₀ v (by norm_num : (0 : ℝ) < 1 / 2)
            rwa [hφ_c₀] at h1
          dsimp only [μ]
          rw [Measure.real, Measure.map_apply hφ_meas (measurableSet_limitHalfspace hp.le c v),
            hpre, ← Measure.real]
        have hsharp : μ₀.real (limitHalfspace p c₀ v) ≤ (1 / ((d : ℝ) + 1)) * μ.real Set.univ := by
          rw [hμ_univ, show (1 / ((d : ℝ) + 1)) * (((d : ℝ) + 1) * Bvol.toReal) = Bvol.toReal by
            field_simp [show (d : ℝ) + 1 ≠ 0 by positivity]]
          refine ENNReal.toReal_mono measure_ball_lt_top.ne ?_
          dsimp only [μ₀]; rw [Measure.restrict_apply (measurableSet_limitHalfspace hp.le c₀ v),
            Set.inter_comm]; exact (measure_mono hsub).trans_eq (hBvol_eq z₀)
        rw [hmeq]; nlinarith [hμ_pos, hδ]
    by_cases htop : r₀ ≤ lpNorm ⊤ c₀
    · rw [lpNorm_top_eq_sup' hd] at htop
      obtain ⟨i₀, _, hi₀_eq⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩
        (fun i : Fin d ↦ |c₀.ofLp i|)
      have hi₀_ge : r₀ ≤ |c₀.ofLp i₀| := htop.trans_eq hi₀_eq
      rcases le_or_gt 0 (c₀.ofLp i₀) with hc₀_nn | hc₀_neg
      · have hc₀_ge : r₀ ≤ c₀.ofLp i₀ := by rwa [abs_of_nonneg hc₀_nn] at hi₀_ge
        refine ⟨(1 : ℝ) • EuclideanSpace.single i₀ (1 : ℝ),
          by rw [mem_sphere_zero_iff_norm]; simp [PiLp.norm_single],
          hbound (z₀ := EuclideanSpace.single i₀ (1 : ℝ)) fun y ⟨hyP, hyH⟩ ↦ ?_⟩
        simp only [Pballs, Set.mem_iUnion, exists_prop] at hyP; obtain ⟨z, hzP, hyB⟩ := hyP
        have hzi := ((mem_limitHalfspace_single_iff hp.le hp_top (by norm_num : (1 : ℝ) ≠ 0)).mp
          hyH).1 zero_lt_one
        have hy_diff := hcoord_ball hyB i₀
        rw [simplexFinset_def, Finset.mem_insert, Finset.mem_image] at hzP
        rcases hzP with rfl | ⟨j, _, rfl⟩
        · simp only [PiLp.zero_apply, sub_zero] at hy_diff; linarith [(abs_lt.mp hy_diff).2]
        · by_cases hji : j = i₀
          · subst hji; exact hyB
          · have hc : (EuclideanSpace.single j (1 : ℝ)).ofLp i₀ = 0 := by
              simp [EuclideanSpace.single, Ne.symm hji]
            linarith [(abs_lt.mp hy_diff).2]
      · have hc₀_le : c₀.ofLp i₀ ≤ -r₀ := by rw [abs_of_neg hc₀_neg] at hi₀_ge; linarith
        refine ⟨(-1 : ℝ) • EuclideanSpace.single i₀ (1 : ℝ),
          by rw [mem_sphere_zero_iff_norm]; simp [PiLp.norm_single],
          hbound (z₀ := 0) fun y ⟨hyP, hyH⟩ ↦ ?_⟩
        exfalso; simp only [Pballs, Set.mem_iUnion, exists_prop] at hyP; obtain ⟨z, hzP, hyB⟩ := hyP
        have hzi := ((mem_limitHalfspace_single_iff hp.le hp_top (by norm_num : (-1 : ℝ) ≠ 0)).mp
          hyH).2 (by norm_num)
        linarith [(abs_lt.mp (hcoord_ball hyB i₀)).1,
          (mem_unitCube_iff.mp (simplexFinset_subset_unitCube d hzP) i₀).1]
    · rw [not_le] at htop
      refine ⟨vDiag, diagUnitVec_mem_sphere hd, hbound (z₀ := 0) fun y ⟨hyP, hyH⟩ ↦ ?_⟩
      simp only [Pballs, Set.mem_iUnion, exists_prop] at hyP; obtain ⟨z, hzP, hyB⟩ := hyP
      rw [simplexFinset_def, Finset.mem_insert, Finset.mem_image] at hzP
      rcases hzP with rfl | ⟨j, _, rfl⟩
      · exact hyB
      · exact False.elim (ball_not_mem_diag_halfspace hp.le hd (heps_pos j) hr₀_pos (hgap_lt j)
          (((le_div_iff₀' (by positivity : 0 < 5 * (d : ℝ))).mp (min_le_right _ _)).trans
            (Finset.inf'_le gap (Finset.mem_univ j))) htop hyB hyH)

end Tightness

end Papers.arxiv_2503_16089
