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

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Foundations for Query-Efficient Fixpoints of $\ell_p$-Contractions

Foundational definitions and API for *Query-Efficient Fixpoints of $\ell_p$-Contractions*
(Haslebacher, Lill, Schnider, Weber, TheoretiCS 2026):

1. **Ambient $\ell_p$-norm (`toPiLp`, `toPiLpCLE`, `lpNorm`)**: equivalences between
   `EuclideanSpace ℝ (Fin d)` and `PiLp p (fun _ : Fin d ↦ ℝ)`, `lpNorm`, closed forms for
   $p \in [1, \infty]$, `lpNorm_antitone`, coordinate bounds, and continuity.
2. **$\ell_p$-balls (`lpClosedBall`, `lpOpenBall`)**: closedness, openness, convexity,
   compactness, and `interior (lpClosedBall p x r) = lpOpenBall p x r` ($1 \le p$, $0 < d$).
3. **Unit cube and dyadic grid (`unitCube`, `dyadicGrid`, `dyadicGridFinset`)**: $[0, 1]^d$ of
   volume $1$ and $\ell_p$-diameter $\le d$, $G^d_b$ of cardinality $(2^b + 1)^d$, and
   `convexHull ℝ (dyadicGrid d b) = unitCube d`.
4. **Contractions, Banach fixpoint, and Lemma 2.9**: `IsContractionMapWith`, `IsContractionMap`,
   `IsApproxFixpoint`, `existsUnique_fixedPoint_of_isContractionMap`,
   `dist_fixedPoint_le_of_isApproxFixpoint`, `IsLpContraction`, `IsCubeLpContraction`,
   `IsCubeLpApproxFixpoint`, `cubeFixedPoint`, `IsGridLpContraction`, `IsGridLpApproxFixpoint`,
   and `exists_gridLpApproxFixpoint_of_logb_le`.
5. **Bisector/limit $\ell_p$-halfspaces and mass distributions**: `bisectorHalfspace`,
   `limitHalfspace`, `openRayFrom`, `mem_limitHalfspace_two_iff`, Obs. 3.3–3.4, and
   `IsMassDistribution`.

## Main declarations

* `Papers.arxiv_2503_16089.toPiLp`, `Papers.arxiv_2503_16089.toPiLpCLE`,
  `Papers.arxiv_2503_16089.lpNorm`, `Papers.arxiv_2503_16089.lpClosedBall`,
  `Papers.arxiv_2503_16089.lpOpenBall`, `Papers.arxiv_2503_16089.interior_lpClosedBall`.
* `Papers.arxiv_2503_16089.unitCube`, `Papers.arxiv_2503_16089.volume_unitCube`,
  `Papers.arxiv_2503_16089.dyadicGrid`, `Papers.arxiv_2503_16089.dyadicGridFinset`,
  `Papers.arxiv_2503_16089.convexHull_dyadicGrid`.
* `Papers.arxiv_2503_16089.IsContractionMapWith`,
  `Papers.arxiv_2503_16089.IsContractionMap`,
  `Papers.arxiv_2503_16089.IsApproxFixpoint`,
  `Papers.arxiv_2503_16089.existsUnique_fixedPoint_of_isContractionMap`,
  `Papers.arxiv_2503_16089.dist_fixedPoint_le_of_isApproxFixpoint`,
  `Papers.arxiv_2503_16089.IsLpContraction`,
  `Papers.arxiv_2503_16089.IsCubeLpContraction`,
  `Papers.arxiv_2503_16089.IsCubeLpApproxFixpoint`,
  `Papers.arxiv_2503_16089.cubeFixedPoint`,
  `Papers.arxiv_2503_16089.IsGridLpContraction`,
  `Papers.arxiv_2503_16089.IsGridLpApproxFixpoint`,
  `Papers.arxiv_2503_16089.exists_gridLpApproxFixpoint_of_logb_le`.
* `Papers.arxiv_2503_16089.bisectorHalfspace`, `Papers.arxiv_2503_16089.limitHalfspace`,
  `Papers.arxiv_2503_16089.openRayFrom`,
  `Papers.arxiv_2503_16089.mem_limitHalfspace_iff_openRayFrom_inter_interior_eq_empty`,
  `Papers.arxiv_2503_16089.limitHalfspace_eq_iInter_bisectorHalfspace`,
  `Papers.arxiv_2503_16089.IsMassDistribution`.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2503.16089`), Sections 2 and 3.1:
Def. 2.1 (`IsContractionMapWith`, `IsContractionMap`); Thm. 2.2
(`existsUnique_fixedPoint_of_isContractionMapWith`, `existsUnique_fixedPoint_of_isContractionMap`);
Def. 2.3 (`toPiLp`, `toPiLpCLE`, `lpNorm`, `lpClosedBall`, `lpOpenBall`);
Def. 2.4 (`IsApproxFixpoint`, `dist_fixedPoint_le_of_isApproxFixpoint`);
Def. 2.5 (`unitCube`, `IsCubeLpContraction`, `IsCubeLpApproxFixpoint`);
Defs. 2.6–2.8 (`dyadicGrid`, `dyadicGridFinset`, `IsGridLpContraction`, `IsGridLpApproxFixpoint`);
Lemma 2.9 (`\label{lemma:lower_bound_b}`: `exists_mem_dyadicGrid_lpNorm_top_sub_le`,
`exists_gridLpApproxFixpoint_of_logb_le`); Def. 3.1 (`bisectorHalfspace`);
Def. 3.2 (`limitHalfspace`, `mem_limitHalfspace_two_iff`);
Obs. 3.3 (`\label{obs:characterization_containment}`: `openRayFrom`,
`sInf_lpClosedBall_containing_eq`, `mem_limitHalfspace_iff_openRayFrom_inter_interior_eq_empty`);
Obs. 3.4 (`\label{obs:bisectorSubsetLimit}`: `limitHalfspace_eq_iInter_bisectorHalfspace`,
`limitHalfspace_subset_bisectorHalfspace`); Def. 3.9 (`IsMassDistribution`).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2503_16089

/-! ### 1. Ambient $\ell_p$-Norm and Linear Equivalences -/

section LpNorm

/-- Linear equivalence from `EuclideanSpace ℝ (Fin d)` to `PiLp p (fun _ : Fin d ↦ ℝ)`. -/
def toPiLp (p : ℝ≥0∞) (d : ℕ) : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] PiLp p (fun _ : Fin d ↦ ℝ) :=
  (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).trans (WithLp.linearEquiv p ℝ (Fin d → ℝ)).symm

lemma toPiLp_def (p : ℝ≥0∞) (d : ℕ) :
    toPiLp p d =
      (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).trans (WithLp.linearEquiv p ℝ (Fin d → ℝ)).symm := by rfl

@[simp, grind =] lemma toPiLp_ofLp (p : ℝ≥0∞) (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    (toPiLp p d x).ofLp = x.ofLp := by rfl
@[simp, grind =] lemma toPiLp_symm_ofLp (p : ℝ≥0∞) (d : ℕ) (x : PiLp p (fun _ : Fin d ↦ ℝ)) :
    ((toPiLp p d).symm x).ofLp = x.ofLp := by rfl
lemma toPiLp_apply (p : ℝ≥0∞) (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    toPiLp p d x i = x i := by rfl
lemma toPiLp_symm_apply (p : ℝ≥0∞) (d : ℕ) (x : PiLp p (fun _ : Fin d ↦ ℝ)) (i : Fin d) :
    (toPiLp p d).symm x i = x i := by rfl
lemma toPiLp_two (d : ℕ) : toPiLp 2 d = LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin d)) := by
  ext x i; rfl

/-- Continuous linear equivalence from `EuclideanSpace ℝ (Fin d)` to
`PiLp p (fun _ : Fin d ↦ ℝ)` when `1 ≤ p`. -/
def toPiLpCLE (p : ℝ≥0∞) [Fact (1 ≤ p)] (d : ℕ) :
    EuclideanSpace ℝ (Fin d) ≃L[ℝ] PiLp p (fun _ : Fin d ↦ ℝ) :=
  (toPiLp p d).toContinuousLinearEquiv

lemma toPiLpCLE_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (d : ℕ) :
    toPiLpCLE p d = (toPiLp p d).toContinuousLinearEquiv := by rfl
@[simp, grind =] lemma toPiLpCLE_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (d : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) : toPiLpCLE p d x = toPiLp p d x := by rfl
@[simp, grind =] lemma toPiLpCLE_symm_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (d : ℕ)
    (x : PiLp p (fun _ : Fin d ↦ ℝ)) : (toPiLpCLE p d).symm x = (toPiLp p d).symm x := by rfl
lemma toPiLpCLE_toLinearEquiv (p : ℝ≥0∞) [Fact (1 ≤ p)] (d : ℕ) :
    (toPiLpCLE p d).toLinearEquiv = toPiLp p d := by rfl

/-- The $\ell_p$-norm on `EuclideanSpace ℝ (Fin d)` for any `p : ℝ≥0∞`. -/
def lpNorm (p : ℝ≥0∞) {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : ℝ := ‖toPiLp p d x‖

lemma lpNorm_def (p : ℝ≥0∞) {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    lpNorm p x = ‖toPiLp p d x‖ := by rfl

@[simp, grind =] lemma lpNorm_zero (p : ℝ≥0∞) (d : ℕ) :
    lpNorm p (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  rw [lpNorm_def, map_zero]
  rcases p.trichotomy with rfl | rfl | hp
  · simp [PiLp.norm_eq_card]
  · simp
  · rw [PiLp.norm_eq_sum hp]
    simp [Real.zero_rpow hp.ne', Real.zero_rpow (inv_ne_zero hp.ne')]

@[simp, grind =] lemma lpNorm_neg (p : ℝ≥0∞) {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    lpNorm p (-x) = lpNorm p x := by
  rw [lpNorm_def, lpNorm_def, map_neg]
  rcases p.trichotomy with rfl | rfl | hp
  · simp [PiLp.norm_eq_card]
  · simp [PiLp.norm_eq_ciSup]
  · simp [PiLp.norm_eq_sum hp]

lemma lpNorm_sub_comm (p : ℝ≥0∞) {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    lpNorm p (x - y) = lpNorm p (y - x) := by rw [← neg_sub y x, lpNorm_neg]

lemma lpNorm_nonneg (p : ℝ≥0∞) {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ lpNorm p x := by
  rw [lpNorm_def]
  rcases p.trichotomy with rfl | rfl | hp
  · rw [PiLp.norm_eq_card]; exact Nat.cast_nonneg _
  · rw [PiLp.norm_eq_ciSup]; exact Real.iSup_nonneg fun _ ↦ norm_nonneg _
  · rw [PiLp.norm_eq_sum hp]
    exact Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _

lemma lpNorm_eq_zero_iff {p : ℝ≥0∞} (hp : 1 ≤ p) {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    lpNorm p x = 0 ↔ x = 0 := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  rw [lpNorm_def, norm_eq_zero, LinearEquiv.map_eq_zero_iff]

lemma lpNorm_pos_iff {p : ℝ≥0∞} (hp : 1 ≤ p) {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    0 < lpNorm p x ↔ x ≠ 0 := by
  rw [lt_iff_le_and_ne, ne_comm]; simp only [ne_eq, lpNorm_eq_zero_iff hp]
  exact and_iff_right (lpNorm_nonneg p x)

lemma lpNorm_smul {p : ℝ≥0∞} (hp : 1 ≤ p) {d : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    lpNorm p (c • x) = |c| * lpNorm p x := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  rw [lpNorm_def, lpNorm_def, map_smul, norm_smul, Real.norm_eq_abs]

lemma lpNorm_add_le {p : ℝ≥0∞} (hp : 1 ≤ p) {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    lpNorm p (x + y) ≤ lpNorm p x + lpNorm p y := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  simpa only [lpNorm_def, map_add] using norm_add_le (toPiLp p d x) (toPiLp p d y)

lemma lpNorm_sub_le {p : ℝ≥0∞} (hp : 1 ≤ p) {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    lpNorm p (x - y) ≤ lpNorm p x + lpNorm p y := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  simpa only [lpNorm_def, map_sub] using norm_sub_le (toPiLp p d x) (toPiLp p d y)

lemma lpNorm_sub_le_lpNorm_sub_add_lpNorm_sub {p : ℝ≥0∞} (hp : 1 ≤ p) {d : ℕ}
    (x y z : EuclideanSpace ℝ (Fin d)) :
    lpNorm p (x - z) ≤ lpNorm p (x - y) + lpNorm p (y - z) := by
  rw [show x - z = (x - y) + (y - z) by abel]; exact lpNorm_add_le hp (x - y) (y - z)

lemma abs_lpNorm_sub_lpNorm_le {p : ℝ≥0∞} (hp : 1 ≤ p) {d : ℕ}
    (x y : EuclideanSpace ℝ (Fin d)) : |lpNorm p x - lpNorm p y| ≤ lpNorm p (x - y) := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  simpa only [lpNorm_def, map_sub] using abs_norm_sub_norm_le (toPiLp p d x) (toPiLp p d y)

lemma lpNorm_eq_sum_rpow {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤) {d : ℕ}
    (x : EuclideanSpace ℝ (Fin d)) :
    lpNorm p x = (∑ i : Fin d, |x.ofLp i| ^ p.toReal) ^ (1 / p.toReal) := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp_top
  rw [lpNorm_def, PiLp.norm_eq_sum hp_pos]; simp [Real.norm_eq_abs]

lemma lpNorm_rpow_eq_sum {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤) {d : ℕ}
    (x : EuclideanSpace ℝ (Fin d)) :
    lpNorm p x ^ p.toReal = ∑ i : Fin d, |x.ofLp i| ^ p.toReal := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp_top
  rw [lpNorm_eq_sum_rpow hp hp_top, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ by positivity),
    one_div_mul_cancel hp_pos.ne', Real.rpow_one]

@[simp] lemma lpNorm_one_eq_sum_abs {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    lpNorm 1 x = ∑ i : Fin d, |x.ofLp i| := by
  rw [lpNorm_def, PiLp.norm_eq_of_L1]; simp [Real.norm_eq_abs]

@[simp] lemma lpNorm_two_eq_norm {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : lpNorm 2 x = ‖x‖ := by
  rw [lpNorm_def, toPiLp_two, LinearEquiv.refl_apply]

lemma lpNorm_top_eq_ciSup {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    lpNorm ⊤ x = ⨆ i : Fin d, |x.ofLp i| := by
  rw [lpNorm_def, PiLp.norm_eq_ciSup]; simp [Real.norm_eq_abs]

lemma lpNorm_top_eq_sup' {d : ℕ} (hd : 0 < d) (x : EuclideanSpace ℝ (Fin d)) :
    lpNorm ⊤ x = Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ (fun i : Fin d ↦ |x.ofLp i|) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩; rw [lpNorm_top_eq_ciSup]
  exact le_antisymm (ciSup_le fun i ↦ Finset.le_sup' (f := fun j : Fin d ↦ |x.ofLp j|)
    (Finset.mem_univ i)) (Finset.sup'_le _ _ fun i _ ↦
      le_ciSup (Finite.bddAbove_range (fun j : Fin d ↦ |x.ofLp j|)) i)

lemma abs_ofLp_le_lpNorm_top {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |x.ofLp i| ≤ lpNorm ⊤ x := by
  rw [lpNorm_top_eq_ciSup]; exact le_ciSup (Finite.bddAbove_range (fun j : Fin d ↦ |x.ofLp j|)) i

lemma lpNorm_top_le_iff {d : ℕ} {r : ℝ} (hr : 0 ≤ r) (x : EuclideanSpace ℝ (Fin d)) :
    lpNorm ⊤ x ≤ r ↔ ∀ i : Fin d, |x.ofLp i| ≤ r := by
  rw [lpNorm_top_eq_ciSup]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [hr]
  · have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩; exact ciSup_le_iff (Finite.bddAbove_range _)

lemma abs_ofLp_le_lpNorm {p : ℝ≥0∞} (hp : 1 ≤ p) {d : ℕ}
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) : |x.ofLp i| ≤ lpNorm p x := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  simpa only [lpNorm_def, Real.norm_eq_abs, toPiLp_apply] using PiLp.norm_apply_le (toPiLp p d x) i

lemma lpNorm_top_le_lpNorm {p : ℝ≥0∞} (hp : 1 ≤ p) {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    lpNorm ⊤ x ≤ lpNorm p x :=
  (lpNorm_top_le_iff (lpNorm_nonneg p x) x).mpr (abs_ofLp_le_lpNorm hp x)

lemma lpNorm_antitone {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q) {d : ℕ}
    (x : EuclideanSpace ℝ (Fin d)) : lpNorm q x ≤ lpNorm p x := by
  rcases eq_or_ne q ⊤ with rfl | hq_top
  · exact lpNorm_top_le_lpNorm hp x
  have hp_top : p ≠ ⊤ := ne_top_of_le_ne_top hq_top hpq
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp_top
  have hq_pos : 0 < q.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (hp.trans hpq)).ne' hq_top
  have hpq_real : p.toReal ≤ q.toReal := ENNReal.toReal_mono hq_top hpq
  rcases (lpNorm_nonneg p x).eq_or_lt with hS0 | hS_pos
  · have hx0 : x = 0 := (lpNorm_eq_zero_iff hp).mp hS0.symm
    rw [hx0, lpNorm_zero, lpNorm_zero]
  · rw [lpNorm_eq_sum_rpow (hp.trans hpq) hq_top,
      ← Real.rpow_le_rpow_iff (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) _)
        hS_pos.le hq_pos,
      ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ by positivity),
      one_div_mul_cancel hq_pos.ne', Real.rpow_one]
    have hdiv_le_one : ∀ i : Fin d, |x.ofLp i| / lpNorm p x ≤ 1 := fun i ↦
      (div_le_one hS_pos).mpr (abs_ofLp_le_lpNorm hp x i)
    have hsum_one : ∑ i : Fin d, (|x.ofLp i| / lpNorm p x) ^ p.toReal = 1 := by
      simp_rw [Real.div_rpow (abs_nonneg _) hS_pos.le, ← Finset.sum_div]
      rw [← lpNorm_rpow_eq_sum hp hp_top x]
      exact div_self (Real.rpow_pos_of_pos hS_pos _).ne'
    have hsum_le : ∑ i : Fin d, (|x.ofLp i| / lpNorm p x) ^ q.toReal ≤ 1 := by
      calc ∑ i : Fin d, (|x.ofLp i| / lpNorm p x) ^ q.toReal
          ≤ ∑ i : Fin d, (|x.ofLp i| / lpNorm p x) ^ p.toReal := Finset.sum_le_sum fun i _ ↦
            Real.rpow_le_rpow_of_exponent_ge' (div_nonneg (abs_nonneg _) hS_pos.le)
              (hdiv_le_one i) hp_pos.le hpq_real
        _ = 1 := hsum_one
    calc ∑ i : Fin d, |x.ofLp i| ^ q.toReal
        = lpNorm p x ^ q.toReal * ∑ i : Fin d, (|x.ofLp i| / lpNorm p x) ^ q.toReal := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Real.div_rpow (abs_nonneg _) hS_pos.le,
            mul_div_cancel₀ _ (Real.rpow_pos_of_pos hS_pos _).ne']
      _ ≤ lpNorm p x ^ q.toReal * 1 := by gcongr
      _ = lpNorm p x ^ q.toReal := mul_one _

lemma lpNorm_le_lpNorm_one {p : ℝ≥0∞} (hp : 1 ≤ p) {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    lpNorm p x ≤ lpNorm 1 x := lpNorm_antitone le_rfl hp x

lemma lpNorm_le_card_mul_lpNorm_top {p : ℝ≥0∞} (hp : 1 ≤ p) {d : ℕ}
    (x : EuclideanSpace ℝ (Fin d)) : lpNorm p x ≤ (d : ℝ) * lpNorm ⊤ x := by
  calc lpNorm p x ≤ lpNorm 1 x := lpNorm_le_lpNorm_one hp x
    _ = ∑ i : Fin d, |x.ofLp i| := lpNorm_one_eq_sum_abs x
    _ ≤ ∑ _i : Fin d, lpNorm ⊤ x := Finset.sum_le_sum fun i _ ↦ abs_ofLp_le_lpNorm_top x i
    _ = (d : ℝ) * lpNorm ⊤ x := by simp

@[continuity, fun_prop] lemma continuous_lpNorm {p : ℝ≥0∞} (hp : 1 ≤ p) {d : ℕ} :
    Continuous (lpNorm p : EuclideanSpace ℝ (Fin d) → ℝ) := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  change Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ ‖toPiLpCLE p d x‖
  exact continuous_norm.comp (toPiLpCLE p d).continuous

end LpNorm

/-! ### 2. Closed and Open $\ell_p$-Balls -/

section LpBalls

/-- The closed $\ell_p$-ball $\{y \in \mathbb{R}^d \mid \|y - x\|_p \le r\}$. -/
def lpClosedBall (p : ℝ≥0∞) {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) := {y | lpNorm p (y - x) ≤ r}

/-- The open $\ell_p$-ball $\{y \in \mathbb{R}^d \mid \|y - x\|_p < r\}$. -/
def lpOpenBall (p : ℝ≥0∞) {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) := {y | lpNorm p (y - x) < r}

lemma lpClosedBall_def (p : ℝ≥0∞) {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    lpClosedBall p x r = {y | lpNorm p (y - x) ≤ r} := by rfl
lemma lpOpenBall_def (p : ℝ≥0∞) {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    lpOpenBall p x r = {y | lpNorm p (y - x) < r} := by rfl
@[simp, grind =] lemma mem_lpClosedBall_iff {p : ℝ≥0∞} {d : ℕ}
    {x y : EuclideanSpace ℝ (Fin d)} {r : ℝ} : y ∈ lpClosedBall p x r ↔ lpNorm p (y - x) ≤ r := by
  rfl
@[simp, grind =] lemma mem_lpOpenBall_iff {p : ℝ≥0∞} {d : ℕ}
    {x y : EuclideanSpace ℝ (Fin d)} {r : ℝ} : y ∈ lpOpenBall p x r ↔ lpNorm p (y - x) < r := by
  rfl
lemma self_mem_lpClosedBall {p : ℝ≥0∞} {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) {r : ℝ}
    (hr : 0 ≤ r) : x ∈ lpClosedBall p x r := by simpa [lpNorm_zero] using hr
lemma self_mem_lpOpenBall {p : ℝ≥0∞} {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) {r : ℝ}
    (hr : 0 < r) : x ∈ lpOpenBall p x r := by simpa [lpNorm_zero] using hr
lemma lpOpenBall_subset_lpClosedBall (p : ℝ≥0∞) {d : ℕ}
    (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) : lpOpenBall p x r ⊆ lpClosedBall p x r :=
  fun _ hy ↦ mem_lpClosedBall_iff.mpr (le_of_lt (mem_lpOpenBall_iff.mp hy))

lemma lpClosedBall_eq_preimage_closedBall {p : ℝ≥0∞} [Fact (1 ≤ p)] {d : ℕ}
    (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    lpClosedBall p x r = toPiLpCLE p d ⁻¹' Metric.closedBall (toPiLpCLE p d x) r := by
  ext y; simp [Metric.mem_closedBall, dist_eq_norm, ← map_sub, lpNorm_def]

lemma lpOpenBall_eq_preimage_ball {p : ℝ≥0∞} [Fact (1 ≤ p)] {d : ℕ}
    (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    lpOpenBall p x r = toPiLpCLE p d ⁻¹' Metric.ball (toPiLpCLE p d x) r := by
  ext y; simp [Metric.mem_ball, dist_eq_norm, ← map_sub, lpNorm_def]

lemma isClosed_lpClosedBall {p : ℝ≥0∞} (hp : 1 ≤ p) {d : ℕ}
    (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) : IsClosed (lpClosedBall p x r) := by
  have : Fact (1 ≤ p) := ⟨hp⟩; rw [lpClosedBall_eq_preimage_closedBall]
  exact Metric.isClosed_closedBall.preimage (toPiLpCLE p d).continuous

lemma isOpen_lpOpenBall {p : ℝ≥0∞} (hp : 1 ≤ p) {d : ℕ}
    (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) : IsOpen (lpOpenBall p x r) := by
  have : Fact (1 ≤ p) := ⟨hp⟩; rw [lpOpenBall_eq_preimage_ball]
  exact Metric.isOpen_ball.preimage (toPiLpCLE p d).continuous

lemma convex_lpClosedBall {p : ℝ≥0∞} (hp : 1 ≤ p) {d : ℕ}
    (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) : Convex ℝ (lpClosedBall p x r) := by
  have : Fact (1 ≤ p) := ⟨hp⟩; rw [lpClosedBall_eq_preimage_closedBall]
  exact (convex_closedBall _ _).linear_preimage (toPiLpCLE p d).toLinearMap

lemma convex_lpOpenBall {p : ℝ≥0∞} (hp : 1 ≤ p) {d : ℕ}
    (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) : Convex ℝ (lpOpenBall p x r) := by
  have : Fact (1 ≤ p) := ⟨hp⟩; rw [lpOpenBall_eq_preimage_ball]
  exact (convex_ball _ _).linear_preimage (toPiLpCLE p d).toLinearMap

lemma isCompact_lpClosedBall {p : ℝ≥0∞} (hp : 1 ≤ p) {d : ℕ}
    (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) : IsCompact (lpClosedBall p x r) := by
  have : Fact (1 ≤ p) := ⟨hp⟩; rw [lpClosedBall_eq_preimage_closedBall]
  exact (toPiLpCLE p d).toHomeomorph.isCompact_preimage.mpr (isCompact_closedBall _ _)

/-- In positive dimension `0 < d`, `interior (lpClosedBall p x r) = lpOpenBall p x r` (fails at
`d = 0`, `r = 0`). -/
lemma interior_lpClosedBall {p : ℝ≥0∞} (hp : 1 ≤ p) {d : ℕ} (hd : 0 < d)
    (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) : interior (lpClosedBall p x r) = lpOpenBall p x r := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  have : Nontrivial (PiLp p (fun _ : Fin d ↦ ℝ)) := by
    refine ⟨⟨PiLp.single p ⟨0, hd⟩ 1, 0, fun h ↦ ?_⟩⟩
    have h0 := congrArg (fun v : PiLp p (fun _ : Fin d ↦ ℝ) ↦ v ⟨0, hd⟩) h; simp at h0
  rw [lpClosedBall_eq_preimage_closedBall, lpOpenBall_eq_preimage_ball]
  change interior ((toPiLpCLE p d).toHomeomorph ⁻¹' Metric.closedBall (toPiLpCLE p d x) r) =
    (toPiLpCLE p d).toHomeomorph ⁻¹' Metric.ball (toPiLpCLE p d x) r
  rw [← (toPiLpCLE p d).toHomeomorph.preimage_interior, interior_closedBall']

end LpBalls

/-! ### 3. Unit Cube $[0, 1]^d$ and Discrete Grid $G^d_b$ -/

section CubeAndGrid

/-- The closed unit cube $[0, 1]^d \subseteq \mathbb{R}^d$. -/
def unitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x.ofLp i ∈ Set.Icc (0 : ℝ) 1}

lemma unitCube_def (d : ℕ) :
    unitCube d = {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x.ofLp i ∈ Set.Icc (0 : ℝ) 1} := by
  rfl
lemma mem_unitCube_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ unitCube d ↔ ∀ i : Fin d, x.ofLp i ∈ Set.Icc (0 : ℝ) 1 := by rfl
lemma zero_mem_unitCube (d : ℕ) : (0 : EuclideanSpace ℝ (Fin d)) ∈ unitCube d :=
  fun _ ↦ ⟨le_rfl, zero_le_one⟩
lemma unitCube_nonempty (d : ℕ) : (unitCube d).Nonempty := ⟨0, zero_mem_unitCube d⟩
/-- The closed unit cube $[0, 1]^d$ is nonempty (contains `0`). -/
instance instNonemptyUnitCube (d : ℕ) : Nonempty (unitCube d) := ⟨⟨0, zero_mem_unitCube d⟩⟩

private lemma unitCube_eq_preimage (d : ℕ) :
    unitCube d =
      (WithLp.equiv 2 (Fin d → ℝ)) ⁻¹' Set.univ.pi (fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) := by
  ext x; simp [mem_unitCube_iff, Pi.le_def, forall_and]
lemma isClosed_unitCube (d : ℕ) : IsClosed (unitCube d) := by
  have heq : unitCube d =
      ⋂ i : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) ⁻¹' Set.Icc (0 : ℝ) 1 := by
    ext x; simp [mem_unitCube_iff]
  rw [heq]; exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 _ i)
lemma isCompact_unitCube (d : ℕ) : IsCompact (unitCube d) := by
  rw [unitCube_eq_preimage d]
  exact (PiLp.homeomorph 2 (fun _ : Fin d ↦ ℝ)).isCompact_preimage.mpr
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)
lemma convex_unitCube (d : ℕ) : Convex ℝ (unitCube d) := by
  rw [unitCube_eq_preimage d]
  exact (convex_pi fun _ _ ↦ convex_Icc 0 1).linear_preimage
    (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap
lemma measurableSet_unitCube (d : ℕ) : MeasurableSet (unitCube d) :=
  (isClosed_unitCube d).measurableSet

@[simp] lemma volume_unitCube (d : ℕ) : MeasureTheory.volume (unitCube d) = 1 := by
  have hpre : (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
      (Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) = unitCube d := by
    ext x; simp [mem_unitCube_iff, Pi.le_def, forall_and]
  have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
      (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)) := by
    rw [← volume_pi]; exact EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  rw [← hpre, hmp.measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet, Measure.pi_pi]
  simp [Real.volume_Icc]

lemma lpNorm_sub_le_of_mem_unitCube {p : ℝ≥0∞} (hp : 1 ≤ p) {d : ℕ}
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ unitCube d) (hy : y ∈ unitCube d) :
    lpNorm p (x - y) ≤ d := by
  have htop : lpNorm ⊤ (x - y) ≤ 1 := by
    refine (lpNorm_top_le_iff zero_le_one (x - y)).mpr fun i ↦ ?_
    have hxi := mem_unitCube_iff.mp hx i
    have hyi := mem_unitCube_iff.mp hy i
    rw [PiLp.sub_apply, abs_le]; constructor <;> linarith [hxi.1, hxi.2, hyi.1, hyi.2]
  calc lpNorm p (x - y) ≤ (d : ℝ) * lpNorm ⊤ (x - y) := lpNorm_le_card_mul_lpNorm_top hp (x - y)
    _ ≤ (d : ℝ) * 1 := by gcongr
    _ = d := mul_one _

/-- The $b$-bit dyadic grid $G^d_b \subseteq [0, 1]^d$. -/
def dyadicGrid (d b : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, ∃ k : ℕ, k ≤ 2 ^ b ∧ x.ofLp i = (k : ℝ) / (2 ^ b : ℝ)}

lemma dyadicGrid_def (d b : ℕ) :
    dyadicGrid d b =
      {x : EuclideanSpace ℝ (Fin d) |
        ∀ i : Fin d, ∃ k : ℕ, k ≤ 2 ^ b ∧ x.ofLp i = (k : ℝ) / (2 ^ b : ℝ)} := by rfl
lemma mem_dyadicGrid_iff {d b : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ dyadicGrid d b ↔ ∀ i : Fin d, ∃ k : ℕ, k ≤ 2 ^ b ∧ x.ofLp i = (k : ℝ) / (2 ^ b : ℝ) := by
  rfl

/-- The dyadic grid $G^d_b$ packaged as a `Finset`. -/
def dyadicGridFinset (d b : ℕ) : Finset (EuclideanSpace ℝ (Fin d)) :=
  Finset.univ.image fun k : Fin d → Fin (2 ^ b + 1) ↦
    WithLp.toLp 2 fun i ↦ ((k i : ℕ) : ℝ) / (2 ^ b : ℝ)

lemma dyadicGridFinset_def (d b : ℕ) :
    dyadicGridFinset d b = Finset.univ.image fun k : Fin d → Fin (2 ^ b + 1) ↦
      WithLp.toLp 2 fun i ↦ ((k i : ℕ) : ℝ) / (2 ^ b : ℝ) := by rfl

@[simp] lemma coe_dyadicGridFinset (d b : ℕ) :
    (dyadicGridFinset d b : Set (EuclideanSpace ℝ (Fin d))) = dyadicGrid d b := by
  ext x; simp only [Finset.mem_coe, dyadicGridFinset_def, Finset.mem_image, Finset.mem_univ,
    true_and, mem_dyadicGrid_iff]
  constructor
  · rintro ⟨k, rfl⟩ i; exact ⟨k i, Nat.lt_succ_iff.mp (k i).isLt, rfl⟩
  · intro hx; choose k hk_le hk_eq using hx
    refine ⟨fun i ↦ ⟨k i, Nat.lt_succ_of_le (hk_le i)⟩, ?_⟩; ext i; exact (hk_eq i).symm

@[simp, grind =] lemma mem_dyadicGridFinset_iff {d b : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ dyadicGridFinset d b ↔ x ∈ dyadicGrid d b := by
  rw [← Finset.mem_coe, coe_dyadicGridFinset]

@[simp] lemma card_dyadicGridFinset (d b : ℕ) : (dyadicGridFinset d b).card = (2 ^ b + 1) ^ d := by
  rw [dyadicGridFinset_def, Finset.card_image_of_injective _ (fun k₁ k₂ hk ↦ by
    ext i
    have hi : ((k₁ i : ℕ) : ℝ) / (2 ^ b : ℝ) = ((k₂ i : ℕ) : ℝ) / (2 ^ b : ℝ) := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp i) hk
    exact Nat.cast_injective ((div_left_inj₀ (by positivity : (2 ^ b : ℝ) ≠ 0)).mp hi))]
  simp

/-- Finiteness of the dyadic grid $G^d_b$. -/
instance instFintypeDyadicGrid (d b : ℕ) : Fintype (dyadicGrid d b) :=
  Fintype.ofFinset (dyadicGridFinset d b) fun _ ↦ mem_dyadicGridFinset_iff
lemma card_dyadicGrid (d b : ℕ) : Fintype.card (dyadicGrid d b) = (2 ^ b + 1) ^ d := by
  rw [Fintype.card_ofFinset, card_dyadicGridFinset]
lemma zero_mem_dyadicGrid (d b : ℕ) : (0 : EuclideanSpace ℝ (Fin d)) ∈ dyadicGrid d b :=
  fun _ ↦ ⟨0, Nat.zero_le _, by simp⟩
lemma dyadicGrid_nonempty (d b : ℕ) : (dyadicGrid d b).Nonempty := ⟨0, zero_mem_dyadicGrid d b⟩
/-- The dyadic grid $G^d_b$ is nonempty (contains `0`). -/
instance instNonemptyDyadicGrid (d b : ℕ) : Nonempty (dyadicGrid d b) :=
  ⟨⟨0, zero_mem_dyadicGrid d b⟩⟩

lemma dyadicGrid_subset_unitCube (d b : ℕ) : dyadicGrid d b ⊆ unitCube d := by
  intro x hx i; obtain ⟨k, hk_le, hk_eq⟩ := mem_dyadicGrid_iff.mp hx i
  rw [hk_eq]; refine ⟨by positivity, (div_le_one (by positivity : (0 : ℝ) < 2 ^ b)).mpr ?_⟩
  exact_mod_cast hk_le

@[simp] lemma convexHull_dyadicGrid (d b : ℕ) : convexHull ℝ (dyadicGrid d b) = unitCube d := by
  refine Subset.antisymm (convexHull_min (dyadicGrid_subset_unitCube d b) (convex_unitCube d)) ?_
  let grid1D : Set ℝ := {t : ℝ | ∃ k : ℕ, k ≤ 2 ^ b ∧ t = (k : ℝ) / (2 ^ b : ℝ)}
  have h0_mem : (0 : ℝ) ∈ grid1D := ⟨0, Nat.zero_le _, by simp⟩
  have h1_mem : (1 : ℝ) ∈ grid1D := by
    refine ⟨2 ^ b, le_rfl, ?_⟩; push_cast
    exact (div_self (by positivity : (2 : ℝ) ^ b ≠ 0)).symm
  have hIcc_sub : Set.Icc (0 : ℝ) 1 ⊆ convexHull ℝ grid1D := fun t ht ↦ by
    rw [show t = (1 - t) • (0 : ℝ) + t • (1 : ℝ) by simp [smul_eq_mul]]
    exact convex_convexHull ℝ grid1D (subset_convexHull ℝ grid1D h0_mem)
      (subset_convexHull ℝ grid1D h1_mem) (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hgrid_eq : dyadicGrid d b =
      (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm '' Set.univ.pi (fun _ ↦ grid1D) := by
    ext x; simp only [mem_dyadicGrid_iff, mem_image, mem_univ_pi, grid1D]
    exact ⟨fun hx ↦ ⟨x.ofLp, hx, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ by subst hyx; exact hy⟩
  have hcube_eq : unitCube d =
      (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm '' Set.univ.pi (fun _ ↦ Set.Icc (0 : ℝ) 1) := by
    ext x; simp only [mem_unitCube_iff, mem_image, mem_univ_pi]
    exact ⟨fun hx ↦ ⟨x.ofLp, hx, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ by subst hyx; exact hy⟩
  have himg := (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap.image_convexHull
    (Set.univ.pi fun _ : Fin d ↦ grid1D)
  simp only [LinearEquiv.coe_toLinearMap] at himg
  rw [hcube_eq, hgrid_eq, ← himg, convexHull_pi]
  exact image_mono (Set.pi_mono fun _ _ ↦ hIcc_sub)

end CubeAndGrid

/-! ### 4. Contraction Maps, Banach Fixpoint Theorem, and Grid Bounds -/

section ContractionMaps

/-- A self-map `f : X → X` on a pseudometric space is a $\lambda$-contraction map if
$0 \le \lambda < 1$ and $d(f(x), f(y)) \le \lambda d(x, y)$ for all $x, y \in X$. -/
@[expose] def IsContractionMapWith {X : Type*} [PseudoMetricSpace X] (lam : ℝ) (f : X → X) : Prop :=
  0 ≤ lam ∧ lam < 1 ∧ ∀ x y : X, dist (f x) (f y) ≤ lam * dist x y

lemma isContractionMapWith_def {X : Type*} [PseudoMetricSpace X] (lam : ℝ) (f : X → X) :
    IsContractionMapWith lam f =
      (0 ≤ lam ∧ lam < 1 ∧ ∀ x y : X, dist (f x) (f y) ≤ lam * dist x y) := by rfl
lemma isContractionMapWith_iff {X : Type*} [PseudoMetricSpace X]
    {lam : ℝ} {f : X → X} : IsContractionMapWith lam f ↔
      0 ≤ lam ∧ lam < 1 ∧ ∀ x y : X, dist (f x) (f y) ≤ lam * dist x y := by rfl

/-- A self-map `f : X → X` is a contraction map if it is `IsContractionMapWith lam f` for some
$\lambda$. -/
@[expose] def IsContractionMap {X : Type*} [PseudoMetricSpace X] (f : X → X) : Prop :=
  ∃ lam : ℝ, IsContractionMapWith lam f

lemma isContractionMap_def {X : Type*} [PseudoMetricSpace X] (f : X → X) :
    IsContractionMap f = (∃ lam : ℝ, IsContractionMapWith lam f) := by rfl
lemma isContractionMap_iff {X : Type*} [PseudoMetricSpace X] {f : X → X} :
    IsContractionMap f ↔ ∃ lam : ℝ, IsContractionMapWith lam f := by rfl

lemma IsContractionMapWith.contractingWith {X : Type*} [MetricSpace X]
    {lam : ℝ} {f : X → X} (hf : IsContractionMapWith lam f) : ContractingWith ⟨lam, hf.1⟩ f :=
  ⟨hf.2.1, LipschitzWith.of_dist_le_mul hf.2.2⟩

/-- Banach fixpoint theorem for `IsContractionMapWith`: every `lam`-contraction map on a
nonempty complete metric space admits a unique fixpoint. -/
theorem existsUnique_fixedPoint_of_isContractionMapWith {X : Type*} [MetricSpace X]
    [CompleteSpace X] [Nonempty X] {lam : ℝ} {f : X → X} (hf : IsContractionMapWith lam f) :
    ∃! xStar : X, f xStar = xStar :=
  ⟨hf.contractingWith.fixedPoint f, hf.contractingWith.fixedPoint_isFixedPt,
    fun _ hy ↦ hf.contractingWith.fixedPoint_unique hy⟩

/-- Banach fixpoint theorem for `IsContractionMap`: every contraction map on a nonempty complete
metric space admits a unique fixpoint. -/
theorem existsUnique_fixedPoint_of_isContractionMap {X : Type*} [MetricSpace X]
    [CompleteSpace X] [Nonempty X] {f : X → X} (hf : IsContractionMap f) :
    ∃! xStar : X, f xStar = xStar :=
  let ⟨_, hlam⟩ := hf; existsUnique_fixedPoint_of_isContractionMapWith hlam

/-- An $\epsilon$-approximate fixpoint of `f`: `dist x (f x) ≤ eps`. -/
@[expose] def IsApproxFixpoint {X : Type*} [Dist X] (eps : ℝ) (f : X → X) (x : X) : Prop :=
  dist x (f x) ≤ eps

lemma isApproxFixpoint_def {X : Type*} [Dist X] (eps : ℝ) (f : X → X) (x : X) :
    IsApproxFixpoint eps f x = (dist x (f x) ≤ eps) := by rfl
@[simp, grind =] lemma isApproxFixpoint_iff {X : Type*} [Dist X] {eps : ℝ} {f : X → X} {x : X} :
    IsApproxFixpoint eps f x ↔ dist x (f x) ≤ eps := by rfl

/-- Any $\epsilon$-approximate fixpoint $x$ of a $\lambda$-contraction map lies within distance
$\epsilon / (1 - \lambda)$ of any fixpoint $x^\star$. -/
theorem dist_fixedPoint_le_of_isApproxFixpoint {X : Type*} [PseudoMetricSpace X]
    {lam eps : ℝ} {f : X → X} {x xStar : X} (hf : IsContractionMapWith lam f)
    (hfix : f xStar = xStar) (hx : IsApproxFixpoint eps f x) :
    dist x xStar ≤ eps / (1 - lam) := by
  have h1 : 0 < 1 - lam := sub_pos.mpr hf.2.1
  have htri : dist x xStar ≤ eps + lam * dist x xStar := by
    calc dist x xStar ≤ dist x (f x) + dist (f x) xStar := dist_triangle x (f x) xStar
      _ = dist x (f x) + dist (f x) (f xStar) := by rw [hfix]
      _ ≤ eps + lam * dist x xStar := add_le_add hx (hf.2.2 x xStar)
  exact (le_div_iff₀ h1).mpr (by linarith)

/-- Global $\ell_p$-contraction predicate on `EuclideanSpace ℝ (Fin d)`. -/
@[expose] def IsLpContraction (p : ℝ≥0∞) (lam : ℝ) {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  0 ≤ lam ∧ lam < 1 ∧ ∀ x y : EuclideanSpace ℝ (Fin d),
    lpNorm p (f x - f y) ≤ lam * lpNorm p (x - y)

lemma isLpContraction_def (p : ℝ≥0∞) (lam : ℝ) {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsLpContraction p lam f = (0 ≤ lam ∧ lam < 1 ∧ ∀ x y : EuclideanSpace ℝ (Fin d),
      lpNorm p (f x - f y) ≤ lam * lpNorm p (x - y)) := by rfl
lemma isLpContraction_iff {p : ℝ≥0∞} {lam : ℝ} {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    IsLpContraction p lam f ↔ 0 ≤ lam ∧ lam < 1 ∧ ∀ x y : EuclideanSpace ℝ (Fin d),
      lpNorm p (f x - f y) ≤ lam * lpNorm p (x - y) := by rfl

/-- A $\lambda$-contraction map on `unitCube d` with respect to the $\ell_p$-norm. -/
@[expose] def IsCubeLpContraction (p : ℝ≥0∞) (lam : ℝ) {d : ℕ} (f : unitCube d →
  unitCube d) : Prop :=
  0 ≤ lam ∧ lam < 1 ∧ ∀ x y : unitCube d,
    lpNorm p ((f x : EuclideanSpace ℝ (Fin d)) - (f y : EuclideanSpace ℝ (Fin d))) ≤
      lam * lpNorm p ((x : EuclideanSpace ℝ (Fin d)) - (y : EuclideanSpace ℝ (Fin d)))

lemma isCubeLpContraction_def (p : ℝ≥0∞) (lam : ℝ) {d : ℕ} (f : unitCube d → unitCube d) :
    IsCubeLpContraction p lam f = (0 ≤ lam ∧ lam < 1 ∧ ∀ x y : unitCube d,
      lpNorm p ((f x : EuclideanSpace ℝ (Fin d)) - (f y : EuclideanSpace ℝ (Fin d))) ≤
        lam * lpNorm p ((x : EuclideanSpace ℝ (Fin d)) - (y : EuclideanSpace ℝ (Fin d)))) := by rfl
lemma isCubeLpContraction_iff {p : ℝ≥0∞} {lam : ℝ} {d : ℕ}
    {f : unitCube d → unitCube d} :
    IsCubeLpContraction p lam f ↔ 0 ≤ lam ∧ lam < 1 ∧ ∀ x y : unitCube d,
      lpNorm p ((f x : EuclideanSpace ℝ (Fin d)) - (f y : EuclideanSpace ℝ (Fin d))) ≤
        lam * lpNorm p ((x : EuclideanSpace ℝ (Fin d)) - (y : EuclideanSpace ℝ (Fin d))) := by rfl

/-- $\epsilon$-approximate fixpoint for a self-map of `unitCube d` in $\ell_p$-norm. -/
@[expose] def IsCubeLpApproxFixpoint (p : ℝ≥0∞) (eps : ℝ) {d : ℕ}
    (f : unitCube d → unitCube d) (x : unitCube d) : Prop :=
  lpNorm p ((x : EuclideanSpace ℝ (Fin d)) - (f x : EuclideanSpace ℝ (Fin d))) ≤ eps

lemma isCubeLpApproxFixpoint_def (p : ℝ≥0∞) (eps : ℝ) {d : ℕ}
    (f : unitCube d → unitCube d) (x : unitCube d) :
    IsCubeLpApproxFixpoint p eps f x =
      (lpNorm p ((x : EuclideanSpace ℝ (Fin d)) - (f x : EuclideanSpace ℝ (Fin d))) ≤ eps) := by rfl
@[simp, grind =] lemma isCubeLpApproxFixpoint_iff {p : ℝ≥0∞} {eps : ℝ} {d : ℕ}
    {f : unitCube d → unitCube d} {x : unitCube d} :
    IsCubeLpApproxFixpoint p eps f x ↔
      lpNorm p ((x : EuclideanSpace ℝ (Fin d)) - (f x : EuclideanSpace ℝ (Fin d))) ≤ eps := by rfl

/-- Every $\ell_p$-contraction map $f : [0, 1]^d \to [0, 1]^d$ ($1 \le p$) has a unique fixpoint. -/
theorem existsUnique_fixedPoint_of_isCubeLpContraction {p : ℝ≥0∞} (hp : 1 ≤ p)
    {lam : ℝ} {d : ℕ} {f : unitCube d → unitCube d} (hf : IsCubeLpContraction p lam f) :
    ∃! xStar : unitCube d, f xStar = xStar := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  let cubeImg : Set (PiLp p (fun _ : Fin d ↦ ℝ)) := toPiLpCLE p d '' unitCube d
  have hclosed : IsClosed cubeImg :=
    (toPiLpCLE p d).toHomeomorph.isClosed_image.mpr (isClosed_unitCube d)
  have : CompleteSpace cubeImg := hclosed.isComplete.completeSpace_coe
  have : Nonempty cubeImg := ⟨⟨toPiLpCLE p d 0, 0, zero_mem_unitCube d, rfl⟩⟩
  let toImg : unitCube d → cubeImg := fun x ↦ ⟨toPiLpCLE p d x.1, x.1, x.2, rfl⟩
  let fromImg : cubeImg → unitCube d := fun y ↦ ⟨(toPiLpCLE p d).symm y.1, by
    obtain ⟨x, hx, hxy⟩ := y.2; rw [← hxy, (toPiLpCLE p d).symm_apply_apply]; exact hx⟩
  have hleft : Function.LeftInverse fromImg toImg := fun x ↦ by
    ext1; exact (toPiLpCLE p d).symm_apply_apply x.1
  let g : cubeImg → cubeImg := fun y ↦ toImg (f (fromImg y))
  have hg : IsContractionMapWith lam g := by
    refine ⟨hf.1, hf.2.1, fun y₁ y₂ ↦ ?_⟩
    change dist (toPiLpCLE p d (f (fromImg y₁)).1) (toPiLpCLE p d (f (fromImg y₂)).1) ≤
      lam * dist y₁.1 y₂.1
    rw [dist_eq_norm, ← map_sub, toPiLpCLE_apply, ← lpNorm_def]
    have hy₁ : y₁.1 = toPiLpCLE p d (fromImg y₁).1 := ((toPiLpCLE p d).apply_symm_apply y₁.1).symm
    have hy₂ : y₂.1 = toPiLpCLE p d (fromImg y₂).1 := ((toPiLpCLE p d).apply_symm_apply y₂.1).symm
    have hdist : dist y₁.1 y₂.1 = lpNorm p ((fromImg y₁ : EuclideanSpace ℝ (Fin d)) -
        (fromImg y₂ : EuclideanSpace ℝ (Fin d))) := by
      rw [hy₁, hy₂, dist_eq_norm, ← map_sub, toPiLpCLE_apply, ← lpNorm_def]
    rw [hdist]; exact hf.2.2 (fromImg y₁) (fromImg y₂)
  obtain ⟨yStar, hyStar_fix, hyStar_uniq⟩ := existsUnique_fixedPoint_of_isContractionMapWith hg
  refine ⟨fromImg yStar, ?_, fun x hx ↦ ?_⟩
  · simpa only [g, hleft _] using congrArg fromImg hyStar_fix
  · have hgx : g (toImg x) = toImg x := by simp only [g, hleft x, hx]
    simpa only [hleft x] using congrArg fromImg (hyStar_uniq (toImg x) hgx)

/-- The unique fixpoint of an $\ell_p$-contraction map $f : [0, 1]^d \to [0, 1]^d$. -/
def cubeFixedPoint {p : ℝ≥0∞} (hp : 1 ≤ p) {lam : ℝ} {d : ℕ}
    {f : unitCube d → unitCube d} (hf : IsCubeLpContraction p lam f) : unitCube d :=
  Classical.choose (existsUnique_fixedPoint_of_isCubeLpContraction hp hf).exists

/-- `cubeFixedPoint hp hf` is a fixpoint of `f`. -/
theorem cubeFixedPoint_spec {p : ℝ≥0∞} (hp : 1 ≤ p) {lam : ℝ} {d : ℕ}
    {f : unitCube d → unitCube d} (hf : IsCubeLpContraction p lam f) :
    f (cubeFixedPoint hp hf) = cubeFixedPoint hp hf :=
  Classical.choose_spec (existsUnique_fixedPoint_of_isCubeLpContraction hp hf).exists

/-- Any fixpoint of `f` on `unitCube d` equals `cubeFixedPoint hp hf`. -/
theorem eq_cubeFixedPoint_of_fixed {p : ℝ≥0∞} (hp : 1 ≤ p) {lam : ℝ} {d : ℕ}
    {f : unitCube d → unitCube d} (hf : IsCubeLpContraction p lam f) {x : unitCube d}
    (hx : f x = x) : x = cubeFixedPoint hp hf :=
  (existsUnique_fixedPoint_of_isCubeLpContraction hp hf).unique hx (cubeFixedPoint_spec hp hf)

/-- Any $\epsilon$-approximate fixpoint on `unitCube d` lies within $\ell_p$-distance
`eps / (1 - lam)` of `cubeFixedPoint hp hf`. -/
theorem lpNorm_sub_cubeFixedPoint_le {p : ℝ≥0∞} (hp : 1 ≤ p) {lam eps : ℝ} {d : ℕ}
    {f : unitCube d → unitCube d} (hf : IsCubeLpContraction p lam f) {x : unitCube d}
    (hx : IsCubeLpApproxFixpoint p eps f x) :
    lpNorm p ((x : EuclideanSpace ℝ (Fin d)) - (cubeFixedPoint hp hf : EuclideanSpace ℝ (Fin d))) ≤
      eps / (1 - lam) := by
  have h1 : 0 < 1 - lam := sub_pos.mpr hf.2.1
  have hfix := cubeFixedPoint_spec hp hf
  have htri : lpNorm p ((x : EuclideanSpace ℝ (Fin d)) -
        (cubeFixedPoint hp hf : EuclideanSpace ℝ (Fin d))) ≤ eps + lam * lpNorm p
        ((x : EuclideanSpace ℝ (Fin d)) - (cubeFixedPoint hp hf : EuclideanSpace ℝ (Fin d))) := by
    calc lpNorm p ((x : EuclideanSpace ℝ (Fin d)) -
          (cubeFixedPoint hp hf : EuclideanSpace ℝ (Fin d)))
        ≤ lpNorm p ((x : EuclideanSpace ℝ (Fin d)) - (f x : EuclideanSpace ℝ (Fin d))) +
            lpNorm p ((f x : EuclideanSpace ℝ (Fin d)) -
              (f (cubeFixedPoint hp hf) : EuclideanSpace ℝ (Fin d))) := by
          simpa only [hfix] using lpNorm_sub_le_lpNorm_sub_add_lpNorm_sub hp
            (x : EuclideanSpace ℝ (Fin d)) (f x : EuclideanSpace ℝ (Fin d))
            (cubeFixedPoint hp hf : EuclideanSpace ℝ (Fin d))
      _ ≤ eps + lam * lpNorm p ((x : EuclideanSpace ℝ (Fin d)) -
            (cubeFixedPoint hp hf : EuclideanSpace ℝ (Fin d))) :=
          add_le_add hx (hf.2.2 x (cubeFixedPoint hp hf))
  exact (le_div_iff₀ h1).mpr (by linarith)

/-- A $\lambda$-contraction grid-map $f : G^d_b \to [0, 1]^d$: there exists an
$\ell_p$-contraction map $f' : [0, 1]^d \to [0, 1]^d$ extending $f$. -/
@[expose] def IsGridLpContraction (p : ℝ≥0∞) (lam : ℝ) {d b : ℕ}
    (f : dyadicGrid d b → unitCube d) : Prop :=
  ∃ f' : unitCube d → unitCube d, IsCubeLpContraction p lam f' ∧
    ∀ x : dyadicGrid d b, f x = f' ⟨x.1, dyadicGrid_subset_unitCube d b x.2⟩
lemma isGridLpContraction_def (p : ℝ≥0∞) (lam : ℝ) {d b : ℕ} (f : dyadicGrid d b → unitCube d) :
    IsGridLpContraction p lam f = (∃ f' : unitCube d → unitCube d, IsCubeLpContraction p lam f' ∧
      ∀ x : dyadicGrid d b, f x = f' ⟨x.1, dyadicGrid_subset_unitCube d b x.2⟩) := by rfl
lemma isGridLpContraction_iff {p : ℝ≥0∞} {lam : ℝ} {d b : ℕ}
    {f : dyadicGrid d b → unitCube d} :
    IsGridLpContraction p lam f ↔ ∃ f' : unitCube d → unitCube d, IsCubeLpContraction p lam f' ∧
      ∀ x : dyadicGrid d b, f x = f' ⟨x.1, dyadicGrid_subset_unitCube d b x.2⟩ := by rfl

/-- An $\epsilon$-approximate fixpoint of a grid-map $f : G^d_b \to [0, 1]^d$ with respect to the
$\ell_p$-norm. -/
@[expose] def IsGridLpApproxFixpoint (p : ℝ≥0∞) (eps : ℝ) {d b : ℕ}
    (f : dyadicGrid d b → unitCube d) (x : dyadicGrid d b) : Prop :=
  lpNorm p ((x : EuclideanSpace ℝ (Fin d)) - (f x : EuclideanSpace ℝ (Fin d))) ≤ eps
lemma isGridLpApproxFixpoint_def (p : ℝ≥0∞) (eps : ℝ) {d b : ℕ}
    (f : dyadicGrid d b → unitCube d) (x : dyadicGrid d b) :
    IsGridLpApproxFixpoint p eps f x =
      (lpNorm p ((x : EuclideanSpace ℝ (Fin d)) - (f x : EuclideanSpace ℝ (Fin d))) ≤ eps) := by rfl
@[simp, grind =] lemma isGridLpApproxFixpoint_iff {p : ℝ≥0∞} {eps : ℝ} {d b : ℕ}
    {f : dyadicGrid d b → unitCube d} {x : dyadicGrid d b} :
    IsGridLpApproxFixpoint p eps f x ↔
      lpNorm p ((x : EuclideanSpace ℝ (Fin d)) - (f x : EuclideanSpace ℝ (Fin d))) ≤ eps := by rfl

/-- Every point $y \in [0, 1]^d$ lies within $\ell_\infty$-distance $1 / (2 \cdot 2^b)$ of some
point in $G^d_b$. -/
lemma exists_mem_dyadicGrid_lpNorm_top_sub_le {d b : ℕ} {y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ unitCube d) : ∃ g ∈ dyadicGrid d b, lpNorm ⊤ (g - y) ≤ 1 / (2 * (2 ^ b : ℝ)) := by
  let N : ℝ := (2 ^ b : ℝ); have hN_pos : 0 < N := by positivity
  let k : Fin d → ℕ := fun i ↦ Nat.floor (N * y.ofLp i + 1 / 2)
  have hk_le : ∀ i : Fin d, k i ≤ 2 ^ b := fun i ↦ by
    have hyi := mem_unitCube_iff.mp hy i
    have hnonneg : 0 ≤ N * y.ofLp i + 1 / 2 := by nlinarith [hyi.1]
    have hlt : N * y.ofLp i + 1 / 2 < ((2 ^ b + 1 : ℕ) : ℝ) := by
      push_cast; linarith [mul_le_of_le_one_right hN_pos.le hyi.2]
    exact Nat.lt_succ_iff.mp ((Nat.floor_lt hnonneg).mpr hlt)
  let g : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i ↦ (k i : ℝ) / N
  refine ⟨g, fun i ↦ ⟨k i, hk_le i, rfl⟩, ?_⟩
  refine (lpNorm_top_le_iff (by positivity) (g - y)).mpr fun i ↦ ?_
  have hyi := mem_unitCube_iff.mp hy i
  have hnonneg : 0 ≤ N * y.ofLp i + 1 / 2 := by nlinarith [hyi.1]
  have hfl_le : (k i : ℝ) ≤ N * y.ofLp i + 1 / 2 := Nat.floor_le hnonneg
  have hfl_gt : N * y.ofLp i + 1 / 2 < (k i : ℝ) + 1 := Nat.lt_floor_add_one _
  have hdiff : |(k i : ℝ) - N * y.ofLp i| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hcoord : (g - y).ofLp i = ((k i : ℝ) - N * y.ofLp i) / N := by
    change (k i : ℝ) / N - y.ofLp i = ((k i : ℝ) - N * y.ofLp i) / N; field_simp
  rw [hcoord, abs_div, abs_of_pos hN_pos]
  calc |(k i : ℝ) - N * y.ofLp i| / N ≤ (1 / 2) / N := by gcongr
    _ = 1 / (2 * N) := by ring

/-- For `1 ≤ p`, `0 < d`, `0 < eps`, and $b \ge \log_2\bigl(\frac{d + d\lambda}{2\epsilon}\bigr)$,
every $\lambda$-contraction grid-map $f : G^d_b \to [0, 1]^d$ admits an $\epsilon$-approximate
fixpoint on $G^d_b$. -/
theorem exists_gridLpApproxFixpoint_of_logb_le (p : ℝ≥0∞) (hp : 1 ≤ p) {d b : ℕ} (hd : 0 < d)
    {eps lam : ℝ} (heps : 0 < eps) {f : dyadicGrid d b → unitCube d}
    (hf : IsGridLpContraction p lam f)
    (hb : Real.logb 2 (((d : ℝ) + d * lam) / (2 * eps)) ≤ (b : ℝ)) :
    ∃ x : dyadicGrid d b, IsGridLpApproxFixpoint p eps f x := by
  obtain ⟨f', hf', hagree⟩ := hf
  let xStar : unitCube d := cubeFixedPoint hp hf'
  have hfix : f' xStar = xStar := cubeFixedPoint_spec hp hf'
  obtain ⟨g, hg_mem, hg_dist⟩ := exists_mem_dyadicGrid_lpNorm_top_sub_le (b := b) xStar.2
  let x : dyadicGrid d b := ⟨g, hg_mem⟩
  let xCube : unitCube d := ⟨g, dyadicGrid_subset_unitCube d b hg_mem⟩
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hnum_pos : 0 < (d : ℝ) + d * lam := by nlinarith [hf'.1]
  have harg_pos : 0 < ((d : ℝ) + d * lam) / (2 * eps) := by positivity
  have hpow : ((d : ℝ) + d * lam) / (2 * eps) ≤ (2 ^ b : ℝ) := by
    simpa [Real.rpow_natCast] using
      (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) harg_pos).mp hb
  have hbound : ((d : ℝ) + d * lam) / (2 * (2 ^ b : ℝ)) ≤ eps :=
    (div_le_iff₀ (by positivity)).mpr (by linarith [(div_le_iff₀ (by positivity)).mp hpow])
  refine ⟨x, ?_⟩
  rw [isGridLpApproxFixpoint_iff, hagree x]
  change lpNorm p (xCube.1 - (f' xCube).1) ≤ eps
  have h1lam : 0 ≤ 1 + lam := by linarith [hf'.1]
  calc lpNorm p (xCube.1 - (f' xCube).1)
      ≤ lpNorm p (xCube.1 - xStar.1) + lpNorm p ((f' xStar).1 - (f' xCube).1) := by
        simpa only [hfix] using lpNorm_sub_le_lpNorm_sub_add_lpNorm_sub hp
          xCube.1 xStar.1 (f' xCube).1
    _ ≤ lpNorm p (xCube.1 - xStar.1) + lam * lpNorm p (xStar.1 - xCube.1) :=
        add_le_add le_rfl (hf'.2.2 xStar xCube)
    _ = (1 + lam) * lpNorm p (xCube.1 - xStar.1) := by rw [lpNorm_sub_comm p xStar.1 xCube.1]; ring
    _ ≤ (1 + lam) * ((d : ℝ) * lpNorm ⊤ (xCube.1 - xStar.1)) := by
        gcongr; exact lpNorm_le_card_mul_lpNorm_top hp (xCube.1 - xStar.1)
    _ ≤ (1 + lam) * ((d : ℝ) * (1 / (2 * (2 ^ b : ℝ)))) := by gcongr
    _ = ((d : ℝ) + d * lam) / (2 * (2 ^ b : ℝ)) := by ring
    _ ≤ eps := hbound

end ContractionMaps

/-! ### 5. Bisector and Limit $\ell_p$-Halfspaces and Mass Distributions -/

section HalfspacesAndMeasures

/-- The bisector $\ell_p$-halfspace
$H^p_{x, y} := \{z \in \mathbb{R}^d \mid \|x - z\|_p \le \|y - z\|_p\}$. -/
def bisectorHalfspace (p : ℝ≥0∞) {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) := {z | lpNorm p (x - z) ≤ lpNorm p (y - z)}
lemma bisectorHalfspace_def (p : ℝ≥0∞) {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    bisectorHalfspace p x y = {z | lpNorm p (x - z) ≤ lpNorm p (y - z)} := by rfl
@[simp, grind =] lemma mem_bisectorHalfspace_iff {p : ℝ≥0∞} {d : ℕ}
    {x y z : EuclideanSpace ℝ (Fin d)} :
    z ∈ bisectorHalfspace p x y ↔ lpNorm p (x - z) ≤ lpNorm p (y - z) := by rfl
lemma self_mem_bisectorHalfspace (p : ℝ≥0∞) {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    x ∈ bisectorHalfspace p x y := by simpa [lpNorm_zero] using lpNorm_nonneg p (y - x)
lemma isClosed_bisectorHalfspace {p : ℝ≥0∞} (hp : 1 ≤ p) {d : ℕ}
    (x y : EuclideanSpace ℝ (Fin d)) : IsClosed (bisectorHalfspace p x y) := by
  rw [bisectorHalfspace_def]
  exact isClosed_le ((continuous_lpNorm hp).comp (continuous_const.sub continuous_id))
    ((continuous_lpNorm hp).comp (continuous_const.sub continuous_id))
lemma measurableSet_bisectorHalfspace {p : ℝ≥0∞} (hp : 1 ≤ p) {d : ℕ}
    (x y : EuclideanSpace ℝ (Fin d)) : MeasurableSet (bisectorHalfspace p x y) :=
  (isClosed_bisectorHalfspace hp x y).measurableSet

/-- The limit $\ell_p$-halfspace
$\widetilde{H}^p_{x, v} := \{z \in \mathbb{R}^d \mid \forall \epsilon > 0,\
\|x - z\|_p \le \|x - \epsilon v - z\|_p\}$. -/
def limitHalfspace (p : ℝ≥0∞) {d : ℕ} (x v : EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {z | ∀ eps : ℝ, 0 < eps → lpNorm p (x - z) ≤ lpNorm p (x - eps • v - z)}

lemma limitHalfspace_def (p : ℝ≥0∞) {d : ℕ} (x v : EuclideanSpace ℝ (Fin d)) :
    limitHalfspace p x v =
      {z | ∀ eps : ℝ, 0 < eps → lpNorm p (x - z) ≤ lpNorm p (x - eps • v - z)} := by rfl
lemma mem_limitHalfspace_iff {p : ℝ≥0∞} {d : ℕ}
    {x v z : EuclideanSpace ℝ (Fin d)} : z ∈ limitHalfspace p x v ↔
      ∀ eps : ℝ, 0 < eps → lpNorm p (x - z) ≤ lpNorm p (x - eps • v - z) := by rfl
lemma self_mem_limitHalfspace (p : ℝ≥0∞) {d : ℕ} (x v : EuclideanSpace ℝ (Fin d)) :
    x ∈ limitHalfspace p x v := fun eps _ ↦ by
  simpa [lpNorm_zero] using lpNorm_nonneg p (x - eps • v - x)
lemma limitHalfspace_smul_pos (p : ℝ≥0∞) {d : ℕ} (x v : EuclideanSpace ℝ (Fin d))
    {c : ℝ} (hc : 0 < c) : limitHalfspace p x (c • v) = limitHalfspace p x v := by
  ext z; simp only [mem_limitHalfspace_iff, smul_smul]
  refine ⟨fun h eps heps ↦ ?_, fun h eps heps ↦ h (eps * c) (mul_pos heps hc)⟩
  simpa only [div_mul_cancel₀ _ hc.ne'] using h (eps / c) (div_pos heps hc)
lemma mem_limitHalfspace_iff_sub_zero (p : ℝ≥0∞) {d : ℕ} {x v z : EuclideanSpace ℝ (Fin d)} :
    z ∈ limitHalfspace p x v ↔ z - x ∈ limitHalfspace p 0 v := by
  simp only [mem_limitHalfspace_iff]; refine forall₂_congr fun eps _ ↦ ?_
  rw [show 0 - (z - x) = x - z by abel, show 0 - eps • v - (z - x) = x - eps • v - z by abel]
lemma limitHalfspace_add_eq_preimage (p : ℝ≥0∞) {d : ℕ} (x y v : EuclideanSpace ℝ (Fin d)) :
    limitHalfspace p (x + y) v = (fun z ↦ z - y) ⁻¹' limitHalfspace p x v := by
  ext z; simp only [Set.mem_preimage, mem_limitHalfspace_iff]
  refine forall₂_congr fun eps _ ↦ ?_
  rw [show x + y - z = x - (z - y) by abel,
    show x + y - eps • v - z = x - eps • v - (z - y) by abel]

/-- In the Euclidean case $p = 2$, `z ∈ limitHalfspace 2 x v` iff `0 ≤ ⟪v, z - x⟫_ℝ`. -/
theorem mem_limitHalfspace_two_iff {d : ℕ} {x v z : EuclideanSpace ℝ (Fin d)} :
    z ∈ limitHalfspace 2 x v ↔ 0 ≤ inner ℝ v (z - x) := by
  rw [mem_limitHalfspace_iff]
  have hsq : ∀ eps : ℝ, (lpNorm 2 (x - z) ≤ lpNorm 2 (x - eps • v - z)) ↔
      0 ≤ 2 * eps * inner ℝ v (z - x) + eps ^ 2 * ‖v‖ ^ 2 := fun eps ↦ by
    rw [lpNorm_two_eq_norm, lpNorm_two_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      show x - eps • v - z = (x - z) - eps • v by abel,
      norm_sub_sq_real (x - z) (eps • v), norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_right, show x - z = -(z - x) by abel, inner_neg_left,
      real_inner_comm (z - x) v]
    constructor <;> intro h <;> linarith
  simp_rw [hsq]; constructor
  · intro h
    by_cases hv : v = 0
    · subst hv; simp
    · by_contra hlt; push Not at hlt
      have hv_sq : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
      let eps : ℝ := (-inner ℝ v (z - x)) / ‖v‖ ^ 2
      have hbad := h eps (div_pos (neg_pos.mpr hlt) hv_sq)
      have hcalc : 2 * eps * inner ℝ v (z - x) + eps ^ 2 * ‖v‖ ^ 2 =
          -(inner ℝ v (z - x)) ^ 2 / ‖v‖ ^ 2 := by simp only [eps]; field_simp; ring
      rw [hcalc] at hbad
      linarith [div_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_neg hlt)) hv_sq]
  · intro hinner eps heps
    linarith [show 0 ≤ 2 * eps * inner ℝ v (z - x) by positivity,
      show 0 ≤ eps ^ 2 * ‖v‖ ^ 2 by positivity]

/-- `limitHalfspace p x v` equals the intersection of `bisectorHalfspace p x (x - eps • v)` over
all `eps > 0`. -/
theorem limitHalfspace_eq_iInter_bisectorHalfspace (p : ℝ≥0∞) {d : ℕ}
    (x v : EuclideanSpace ℝ (Fin d)) :
    limitHalfspace p x v = ⋂ (eps : ℝ) (_ : 0 < eps), bisectorHalfspace p x (x - eps • v) := by
  ext z; simp [mem_limitHalfspace_iff]
/-- Every `limitHalfspace p x v` is contained in `bisectorHalfspace p x (x - eps • v)` for
`eps > 0`. -/
theorem limitHalfspace_subset_bisectorHalfspace (p : ℝ≥0∞) {d : ℕ}
    (x v : EuclideanSpace ℝ (Fin d)) {eps : ℝ} (heps : 0 < eps) :
    limitHalfspace p x v ⊆ bisectorHalfspace p x (x - eps • v) :=
  fun _ hz ↦ (mem_limitHalfspace_iff.mp hz) eps heps
lemma isClosed_limitHalfspace {p : ℝ≥0∞} (hp : 1 ≤ p) {d : ℕ}
    (x v : EuclideanSpace ℝ (Fin d)) : IsClosed (limitHalfspace p x v) := by
  rw [limitHalfspace_eq_iInter_bisectorHalfspace]
  exact isClosed_iInter fun eps ↦ isClosed_iInter fun _ ↦
    isClosed_bisectorHalfspace hp x (x - eps • v)
lemma measurableSet_limitHalfspace {p : ℝ≥0∞} (hp : 1 ≤ p) {d : ℕ}
    (x v : EuclideanSpace ℝ (Fin d)) : MeasurableSet (limitHalfspace p x v) :=
  (isClosed_limitHalfspace hp x v).measurableSet

/-- The open ray originating at `x` in direction `w`: $\{x + t w \mid t > 0\}$. -/
def openRayFrom {d : ℕ} (x w : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {y | ∃ t : ℝ, 0 < t ∧ y = x + t • w}
lemma openRayFrom_def {d : ℕ} (x w : EuclideanSpace ℝ (Fin d)) :
    openRayFrom x w = {y | ∃ t : ℝ, 0 < t ∧ y = x + t • w} := by rfl
lemma mem_openRayFrom_iff {d : ℕ} {x w y : EuclideanSpace ℝ (Fin d)} :
    y ∈ openRayFrom x w ↔ ∃ t : ℝ, 0 < t ∧ y = x + t • w := by rfl

/-- The smallest closed $\ell_p$-ball centered at `z` containing `x` is
`lpClosedBall p z (lpNorm p (x - z))`. -/
lemma sInf_lpClosedBall_containing_eq (p : ℝ≥0∞) {d : ℕ} (x z : EuclideanSpace ℝ (Fin d)) :
    sInf {B : Set (EuclideanSpace ℝ (Fin d)) | (∃ r ≥ 0, B = lpClosedBall p z r) ∧ x ∈ B} =
      lpClosedBall p z (lpNorm p (x - z)) := by
  refine Subset.antisymm
    (sInf_le ⟨⟨lpNorm p (x - z), lpNorm_nonneg p (x - z), rfl⟩, mem_lpClosedBall_iff.mpr le_rfl⟩)
    (le_sInf ?_)
  rintro B ⟨⟨r, _, rfl⟩, hxB⟩ y hy
  exact le_trans (mem_lpClosedBall_iff.mp hy) (mem_lpClosedBall_iff.mp hxB)

/-- For $1 \le p$ and $v \ne 0$, `z ∈ limitHalfspace p x v` iff `openRayFrom x (-v)` avoids
`interior (lpClosedBall p z (lpNorm p (x - z)))`. -/
theorem mem_limitHalfspace_iff_openRayFrom_inter_interior_eq_empty {p : ℝ≥0∞} (hp : 1 ≤ p)
    {d : ℕ} {x v z : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) :
    z ∈ limitHalfspace p x v ↔
      openRayFrom x (-v) ∩ interior (lpClosedBall p z (lpNorm p (x - z))) = ∅ := by
  have hd : 0 < d := by
    by_contra h; have hd0 : d = 0 := Nat.eq_zero_of_not_pos h
    subst hd0; exact hv (Subsingleton.elim v 0)
  rw [interior_lpClosedBall hp hd z (lpNorm p (x - z)), Set.eq_empty_iff_forall_notMem]
  simp only [Set.mem_inter_iff, mem_openRayFrom_iff, mem_lpOpenBall_iff, mem_limitHalfspace_iff]
  constructor
  · rintro hz y ⟨⟨t, ht, rfl⟩, hball⟩
    have hge := hz t ht
    rw [show x + t • (-v) - z = x - t • v - z by rw [smul_neg]; abel] at hball; linarith
  · intro hinter eps heps; by_contra hlt; push Not at hlt
    refine hinter (x + eps • (-v)) ⟨⟨eps, heps, rfl⟩, ?_⟩
    rw [show x + eps • (-v) - z = x - eps • v - z by rw [smul_neg]; abel]; exact hlt

/-- A mass distribution on $\mathbb{R}^d$: a finite Borel measure absolutely continuous with
respect to `volume`. -/
@[expose] def IsMassDistribution {d : ℕ} (μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))) :
    Prop :=
  μ.AbsolutelyContinuous MeasureTheory.volume ∧ μ Set.univ < ⊤
lemma isMassDistribution_def {d : ℕ} (μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))) :
    IsMassDistribution μ = (μ.AbsolutelyContinuous MeasureTheory.volume ∧ μ Set.univ < ⊤) := by rfl
lemma isMassDistribution_iff {d : ℕ}
    {μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))} :
    IsMassDistribution μ ↔ μ.AbsolutelyContinuous MeasureTheory.volume ∧ μ Set.univ < ⊤ := by rfl
lemma IsMassDistribution.absolutelyContinuous {d : ℕ}
    {μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))} (hμ : IsMassDistribution μ) :
    μ ≪ MeasureTheory.volume := hμ.1
lemma IsMassDistribution.isFiniteMeasure {d : ℕ}
    {μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))} (hμ : IsMassDistribution μ) :
    MeasureTheory.IsFiniteMeasure μ := ⟨hμ.2⟩

lemma isMassDistribution_volume_restrict_of_lt_top {d : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin d))} (hs : MeasureTheory.volume s < ⊤) :
    IsMassDistribution (MeasureTheory.volume.restrict s) :=
  ⟨Measure.AbsolutelyContinuous.mk fun _ ht hvt ↦ by
    rw [Measure.restrict_apply ht]; exact measure_mono_null Set.inter_subset_left hvt,
    by simpa using hs⟩

lemma isMassDistribution_volume_restrict_unitCube (d : ℕ) :
    IsMassDistribution (MeasureTheory.volume.restrict (unitCube d)) :=
  isMassDistribution_volume_restrict_of_lt_top (by rw [volume_unitCube]; exact ENNReal.one_lt_top)

/-- In positive dimension $d > 0$, a Dirac point mass is not a mass distribution. -/
theorem not_isMassDistribution_dirac {d : ℕ} (hd : 0 < d) (x : EuclideanSpace ℝ (Fin d)) :
    ¬ IsMassDistribution (MeasureTheory.Measure.dirac x) := by
  intro hμ
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
    refine ⟨⟨WithLp.toLp 2 (fun _ ↦ 1), 0, fun h ↦ ?_⟩⟩
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, hd⟩) h; simp at h0
  have hvol : (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin d))) {x} = 0 :=
    measure_singleton x
  have hdirac := hμ.absolutelyContinuous hvol
  simp at hdirac

end HalfspacesAndMeasures

end Papers.arxiv_2503_16089
