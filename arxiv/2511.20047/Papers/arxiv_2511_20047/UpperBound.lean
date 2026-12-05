module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Kupavskii, Janos Pach,
   "Non-dissective coverings by planks", arXiv:2511.20047, https://arxiv.org/abs/2511.20047.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_20047.ParallelBody

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Section 3 Upper Bound for Non-Dissective Plank Coverings in $\mathbb{R}^3$ (`arXiv:2511.20047`)

This module formalizes the remaining steps of Section 3 (`main.tex:185-316`) of Kupavskii–Pach
("Non-dissective coverings by planks", `arXiv:2511.20047`), proving unconditionally from standard
Lean axioms the upper bound $f(3, \varepsilon) \le C\,\varepsilon^{-7/4}$ in Theorem 1:

* `Papers.«arxiv-2511.20047».exists_angle_cluster`: spherical 6-face 2D-grid pigeonhole lemma
  finding a direction `n` and subcollection `F ⊆ R` of size at least `(R.card * θ^2) / 2646`
  within angle `θ` of `n`.
* `Papers.«arxiv-2511.20047».stage_volume_drop`: single-stage Case A / Case B volume drop on a
  convex body `K₀ ⊆ closedBall 0 1` using an `m`-element `ε^α`-clustered plank batch.
* `Papers.«arxiv-2511.20047».upperBound_theorem1`: Theorem 1 upper bound
  `∃ C > 0, ∀ ε, 0 < ε → ε ≤ 1 → (nonDissectiveCoverNum 3 ε : ℝ) ≤ C * ε ^ (-(7 / 4 : ℝ))`.
* `Papers.«arxiv-2511.20047».nonDissectiveCoverNum_three_le_max`: all-`ε > 0` form
  `(nonDissectiveCoverNum 3 ε : ℝ) ≤ C * max 1 (ε ^ (-(7 / 4 : ℝ)))`.
-/

public section

open Convex Convex.Plank MeasureTheory Metric Real Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2511_20047

/-! ### 1. Six-Face 2D-Grid Spherical Cap Pigeonhole Cluster -/

private noncomputable def domCoord (v : EuclideanSpace ℝ (Fin 3)) : Fin 3 :=
  if 1 / 2 ≤ |v 0| then 0 else if 1 / 2 ≤ |v 1| then 1 else 2

private lemma half_le_abs_domCoord {v : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ = 1) :
    1 / 2 ≤ |v (domCoord v)| := by
  have hsq : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by
    have h2 := congrArg (· ^ 2) hv
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h2
    simpa [Real.norm_eq_abs, sq_abs, add_assoc] using h2
  dsimp [domCoord]
  split_ifs with h0 h1
  · exact h0
  · exact h1
  · push Not at h0 h1
    have h0sq : v 0 ^ 2 < 1 / 4 := by
      have := pow_lt_pow_left₀ h0 (abs_nonneg _) two_ne_zero
      simpa [sq_abs] using this.trans_eq (by norm_num)
    have h1sq : v 1 ^ 2 < 1 / 4 := by
      have := pow_lt_pow_left₀ h1 (abs_nonneg _) two_ne_zero
      simpa [sq_abs] using this.trans_eq (by norm_num)
    have h2sq : (1 / 2 : ℝ) ^ 2 ≤ |v 2| ^ 2 := by
      rw [sq_abs]; linarith
    exact (sq_le_sq₀ (by norm_num) (abs_nonneg _)).mp h2sq

private noncomputable def qIdx (N : ℕ) (hN : 0 < N) (t : ℝ) : Fin N :=
  ⟨min (Nat.floor ((N : ℝ) * (t + 1) / 2)) (N - 1),
    Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hN one_pos)⟩

private lemma qIdx_bounds {N : ℕ} (hN : 0 < N) {t : ℝ} (ht1 : -1 ≤ t) (ht2 : t ≤ 1) :
    ((qIdx N hN t : ℕ) : ℝ) ≤ (N : ℝ) * (t + 1) / 2 ∧
      (N : ℝ) * (t + 1) / 2 ≤ ((qIdx N hN t : ℕ) : ℝ) + 1 := by
  have hu0 : 0 ≤ (N : ℝ) * (t + 1) / 2 := by positivity [show 0 ≤ t + 1 by linarith]
  have huN : (N : ℝ) * (t + 1) / 2 ≤ (N : ℝ) := by
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    nlinarith
  dsimp only [qIdx]
  rcases le_or_gt (Nat.floor ((N : ℝ) * (t + 1) / 2)) (N - 1) with hle | hgt
  · rw [min_eq_left hle]
    exact ⟨Nat.floor_le hu0, (Nat.lt_floor_add_one _).le⟩
  · rw [min_eq_right hgt.le]
    have hN_le : N ≤ Nat.floor ((N : ℝ) * (t + 1) / 2) := by omega
    have hN_le_u : (N : ℝ) ≤ (N : ℝ) * (t + 1) / 2 :=
      (Nat.cast_le (α := ℝ).mpr hN_le).trans (Nat.floor_le hu0)
    have hNm1_le : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.sub_le N 1)
    have hNm1_add : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel hN
    exact ⟨hNm1_le.trans hN_le_u, hNm1_add.symm ▸ huN⟩

private lemma abs_sub_le_of_qIdx_eq {N : ℕ} (hN : 0 < N) {s t : ℝ}
    (hs1 : -1 ≤ s) (hs2 : s ≤ 1) (ht1 : -1 ≤ t) (ht2 : t ≤ 1)
    (heq : qIdx N hN s = qIdx N hN t) :
    |s - t| ≤ 2 / (N : ℝ) := by
  have hs := qIdx_bounds hN hs1 hs2
  have ht := qIdx_bounds hN ht1 ht2
  rw [heq] at hs
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hdiff : |(N : ℝ) * (s - t) / 2| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
  have hsc : (N : ℝ) / 2 * |s - t| ≤ 1 := by
    rwa [show (N : ℝ) * (s - t) / 2 = (N : ℝ) / 2 * (s - t) by ring, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < (N : ℝ) / 2)] at hdiff
  calc |s - t| = (2 / (N : ℝ)) * ((N : ℝ) / 2 * |s - t|) := by field_simp
    _ ≤ (2 / (N : ℝ)) * 1 := mul_le_mul_of_nonneg_left hsc (by positivity)
    _ = 2 / (N : ℝ) := mul_one _

private noncomputable def sphereGridCell (N : ℕ) (hN : 0 < N)
    (v : EuclideanSpace ℝ (Fin 3)) : Fin 3 × Bool × Fin N × Fin N :=
  let j := domCoord v
  (j, decide (0 ≤ v j), qIdx N hN (v (j + 1)), qIdx N hN (v (j + 2)))

private lemma fin3_perm_sum (f : Fin 3 → ℝ) (j : Fin 3) :
    f j + f (j + 1) + f (j + 2) = f 0 + f 1 + f 2 := by
  fin_cases j <;> simp <;> ring

private lemma angle_le_of_sphereGridCell_eq {θ : ℝ} (hθ0 : 0 < θ)
    {u v : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (heq : sphereGridCell (Nat.floor (20 / θ) + 1) (Nat.succ_pos _) u =
      sphereGridCell (Nat.floor (20 / θ) + 1) (Nat.succ_pos _) v) :
    InnerProductGeometry.angle u v ≤ θ := by
  let N := Nat.floor (20 / θ) + 1
  have hN : 0 < N := Nat.succ_pos _
  have hN_gt : 20 / θ < (N : ℝ) := by
    simpa [N] using Nat.lt_floor_add_one (20 / θ)
  have hmesh : 2 / (N : ℝ) ≤ θ / 10 := by
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hN) (by norm_num)]
    have := (div_lt_iff₀ hθ0).mp hN_gt
    linarith
  have hj_eq : domCoord u = domCoord v := congrArg Prod.fst heq
  let j := domCoord u
  have hs_eq : decide (0 ≤ u j) = decide (0 ≤ v j) := by
    have h1 := congrArg (fun p ↦ p.2.1) heq
    simpa [sphereGridCell, j, hj_eq] using h1
  have hq1_eq : qIdx N hN (u (j + 1)) = qIdx N hN (v (j + 1)) := by
    have h1 := congrArg (fun p ↦ p.2.2.1) heq
    simpa [sphereGridCell, j, hj_eq] using h1
  have hq2_eq : qIdx N hN (u (j + 2)) = qIdx N hN (v (j + 2)) := by
    have h1 := congrArg (fun p ↦ p.2.2.2) heq
    simpa [sphereGridCell, j, hj_eq] using h1
  have hcoord_le (x : EuclideanSpace ℝ (Fin 3)) (hx : ‖x‖ = 1) (k : Fin 3) :
      |x k| ≤ 1 := by
    simpa [Real.norm_eq_abs, hx] using (PiLp.norm_apply_le x k).trans_eq hx
  have ho1 : |u (j + 1) - v (j + 1)| ≤ θ / 10 := by
    have h1 := abs_le.mp (hcoord_le u hu (j + 1))
    have h2 := abs_le.mp (hcoord_le v hv (j + 1))
    exact (abs_sub_le_of_qIdx_eq hN h1.1 h1.2 h2.1 h2.2 hq1_eq).trans hmesh
  have ho2 : |u (j + 2) - v (j + 2)| ≤ θ / 10 := by
    have h1 := abs_le.mp (hcoord_le u hu (j + 2))
    have h2 := abs_le.mp (hcoord_le v hv (j + 2))
    exact (abs_sub_le_of_qIdx_eq hN h1.1 h1.2 h2.1 h2.2 hq2_eq).trans hmesh
  have husq : u j ^ 2 + u (j + 1) ^ 2 + u (j + 2) ^ 2 = 1 := by
    have h2 := congrArg (· ^ 2) hu
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h2
    simp only [Real.norm_eq_abs, sq_abs] at h2
    rw [fin3_perm_sum (fun k ↦ u k ^ 2) j]; linarith
  have hvsq : v j ^ 2 + v (j + 1) ^ 2 + v (j + 2) ^ 2 = 1 := by
    have h2 := congrArg (· ^ 2) hv
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h2
    simp only [Real.norm_eq_abs, sq_abs] at h2
    rw [fin3_perm_sum (fun k ↦ v k ^ 2) j]; linarith
  have huj : 1 / 2 ≤ |u j| := half_le_abs_domCoord hu
  have hvj : 1 / 2 ≤ |v j| := by dsimp [j]; rw [hj_eq]; exact half_le_abs_domCoord hv
  have hsum_ge : 1 ≤ |u j + v j| := by
    by_cases hsign : 0 ≤ u j
    · have hv_nn : 0 ≤ v j := decide_eq_true_eq.mp (hs_eq ▸ decide_eq_true hsign)
      rw [abs_of_nonneg hsign] at huj
      rw [abs_of_nonneg hv_nn] at hvj
      rw [abs_of_nonneg (by linarith)]
      linarith
    · push Not at hsign
      have hv_neg : v j < 0 := by
        by_contra hv_nn
        push Not at hv_nn
        have hfalse : decide (0 ≤ u j) = true := hs_eq.trans (decide_eq_true hv_nn)
        exact absurd (decide_eq_true_eq.mp hfalse) (not_le_of_gt hsign)
      rw [abs_of_neg hsign] at huj
      rw [abs_of_neg hv_neg] at hvj
      rw [abs_of_neg (by linarith)]
      linarith
  have hdiff_sq : |u j ^ 2 - v j ^ 2| ≤ 4 * (θ / 10) := by
    have heq_sq : u j ^ 2 - v j ^ 2 =
        (v (j + 1) - u (j + 1)) * (v (j + 1) + u (j + 1)) +
          (v (j + 2) - u (j + 2)) * (v (j + 2) + u (j + 2)) := by
      linarith
    have hp1 : |v (j + 1) + u (j + 1)| ≤ 2 :=
      (abs_add_le _ _).trans (by linarith [hcoord_le v hv (j + 1), hcoord_le u hu (j + 1)])
    have hp2 : |v (j + 2) + u (j + 2)| ≤ 2 :=
      (abs_add_le _ _).trans (by linarith [hcoord_le v hv (j + 2), hcoord_le u hu (j + 2)])
    rw [heq_sq]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_sub_comm (v (j + 1)), abs_sub_comm (v (j + 2))]
    have m1 := mul_le_mul ho1 hp1 (abs_nonneg _) (by positivity)
    have m2 := mul_le_mul ho2 hp2 (abs_nonneg _) (by positivity)
    linarith
  have hoj : |u j - v j| ≤ 4 * (θ / 10) := by
    have hmul : |u j - v j| * 1 ≤ |u j - v j| * |u j + v j| :=
      mul_le_mul_of_nonneg_left hsum_ge (abs_nonneg _)
    rw [mul_one, ← abs_mul, show (u j - v j) * (u j + v j) = u j ^ 2 - v j ^ 2 by ring] at hmul
    exact hmul.trans hdiff_sq
  have hnorm_sq : ‖u - v‖ ^ 2 ≤ (θ / 2) ^ 2 := by
    have hdecomp : ‖u - v‖ ^ 2 =
        (u j - v j) ^ 2 + (u (j + 1) - v (j + 1)) ^ 2 + (u (j + 2) - v (j + 2)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      rw [fin3_perm_sum (fun k ↦ (u k - v k) ^ 2) j]
    rw [hdecomp]
    have s0 : (u j - v j) ^ 2 ≤ (4 * (θ / 10)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hoj 2
    have s1 : (u (j + 1) - v (j + 1)) ^ 2 ≤ (θ / 10) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ho1 2
    have s2 : (u (j + 2) - v (j + 2)) ^ 2 ≤ (θ / 10) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ho2 2
    nlinarith
  have hnorm_le : ‖u - v‖ ≤ θ / 2 :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hnorm_sq
  linarith [angle_le_two_mul_norm_sub hu hv]

/-- Spherical 6-face 2D-grid pigeonhole cluster (`main.tex:187, 307`): for any nonempty finite
subset `R` of unit vectors in `ℝ^3` and `0 < θ ≤ 1`, there exist a unit vector `n` and a
nonempty subset `F ⊆ R` with `(R.card : ℝ) * θ ^ 2 / 2646 ≤ (F.card : ℝ)` such that every
`i ∈ F` satisfies `InnerProductGeometry.angle (u i) n ≤ θ`. -/
theorem exists_angle_cluster {k : ℕ} (u : Fin k → EuclideanSpace ℝ (Fin 3))
    (hu : ∀ i, ‖u i‖ = 1) (R : Finset (Fin k)) (hR : R.Nonempty)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    ∃ (F : Finset (Fin k)) (n : EuclideanSpace ℝ (Fin 3)),
      F ⊆ R ∧ F.Nonempty ∧ ‖n‖ = 1 ∧
        (R.card : ℝ) * θ ^ 2 / 2646 ≤ (F.card : ℝ) ∧
        ∀ i ∈ F, InnerProductGeometry.angle (u i) n ≤ θ := by
  classical
  let N := Nat.floor (20 / θ) + 1
  have hN : 0 < N := Nat.succ_pos _
  let cell : Fin k → Fin 3 × Bool × Fin N × Fin N := fun i ↦ sphereGridCell N hN (u i)
  let U : Finset (Fin 3 × Bool × Fin N × Fin N) := Finset.univ
  have hU_card : U.card = 6 * N ^ 2 := by
    simp [U, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; ring
  have hU_ne : U.Nonempty := ⟨(0, true, ⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _⟩
  have hsum : ∑ c ∈ U, (R.filter (fun i ↦ cell i = c)).card = R.card := by
    have h1 := Finset.sum_fiberwise_of_maps_to (s := R) (t := U)
      (fun i _ ↦ Finset.mem_univ (cell i)) (fun _ ↦ (1 : ℕ))
    simpa [Finset.sum_const, smul_eq_mul] using h1
  have hex : ∃ c ∈ U, R.card ≤ U.card * (R.filter (fun i ↦ cell i = c)).card := by
    by_contra hnot
    push Not at hnot
    have hlt : ∑ c ∈ U, U.card * (R.filter (fun i ↦ cell i = c)).card <
        ∑ _c ∈ U, R.card :=
      Finset.sum_lt_sum_of_nonempty hU_ne hnot
    rw [← Finset.mul_sum, hsum, Finset.sum_const, smul_eq_mul] at hlt
    exact lt_irrefl _ hlt
  rcases hex with ⟨c, _, hc⟩
  let F := R.filter (fun i ↦ cell i = c)
  have hF_ne : F.Nonempty := by
    by_contra hF
    have hFe : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hF
    change ({i ∈ R | cell i = c} : Finset (Fin k)) = ∅ at hFe
    rw [hFe, Finset.card_empty, mul_zero] at hc
    exact absurd hc (not_le_of_gt hR.card_pos)
  rcases hF_ne with ⟨i₀, hi₀⟩
  refine ⟨F, u i₀, Finset.filter_subset _ _, ⟨i₀, hi₀⟩, hu i₀, ?_, fun i hi ↦ ?_⟩
  · have hN_le : (N : ℝ) ≤ 21 / θ := by
      have hfl : (Nat.floor (20 / θ) : ℝ) ≤ 20 / θ := Nat.floor_le (by positivity)
      have h1θ : 1 ≤ 1 / θ := (one_le_div hθ0).mpr hθ1
      have h21 : 20 / θ + 1 / θ = 21 / θ := by ring
      dsimp [N]; push_cast; linarith
    have hU_le : (U.card : ℝ) ≤ 2646 / θ ^ 2 := by
      rw [hU_card]; push_cast
      have hsq : (N : ℝ) ^ 2 ≤ (21 / θ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg N) hN_le 2
      have h21 : 6 * (21 / θ) ^ 2 = 2646 / θ ^ 2 := by ring
      nlinarith
    have hR_le : (R.card : ℝ) ≤ (U.card : ℝ) * (F.card : ℝ) := by exact_mod_cast hc
    have hR_le2 : (R.card : ℝ) ≤ (2646 / θ ^ 2) * (F.card : ℝ) :=
      hR_le.trans (mul_le_mul_of_nonneg_right hU_le (Nat.cast_nonneg _))
    rw [div_le_iff₀ (by norm_num)]
    have hmul := mul_le_mul_of_nonneg_right hR_le2 (sq_nonneg θ)
    have hsimp : (2646 / θ ^ 2) * (F.card : ℝ) * θ ^ 2 = 2646 * (F.card : ℝ) := by
      field_simp [hθ0.ne']
    linarith
  · have hi_eq := (Finset.mem_filter.mp hi).2
    have hi₀_eq := (Finset.mem_filter.mp hi₀).2
    exact angle_le_of_sphereGridCell_eq hθ0 (hu i) (hu i₀) (hi_eq.trans hi₀_eq.symm)

/-! ### 2. Greedy Supporting-Cut Sequences and Single-Stage Volume Drop -/

private lemma list_take_succ {α : Type*} (l : List α) {j : ℕ} (hj : j < l.length) :
    l.take (j + 1) = l.take j ++ [l[j]] := by
  induction l generalizing j with
  | nil => simp at hj
  | cons a t ih =>
    cases j with
    | zero => rfl
    | succ j =>
      rw [List.take_succ_cons, List.take_succ_cons, ih (Nat.succ_lt_succ_iff.mp hj)]
      rfl

/-- Greedy sequence of remaining subsets obtained by sequentially cutting `K₀` with the
upper-supporting translates `upperSupportPlank _ (P i)` along the index list `l`. -/
noncomputable def cutSeq {α E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : α → Plank E) (K₀ : Set E) (l : List α) : Set E :=
  l.foldl (fun prev i ↦ prev \ (upperSupportPlank prev (P i)).closedSet) K₀

/-- Definitional unfolding of `cutSeq`. -/
theorem cutSeq_def {α E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : α → Plank E) (K₀ : Set E) (l : List α) :
    cutSeq P K₀ l =
      l.foldl (fun prev i ↦ prev \ (upperSupportPlank prev (P i)).closedSet) K₀ := by rfl

/-- Cutting by an empty list leaves `K₀` unchanged. -/
@[simp]
theorem cutSeq_nil {α E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : α → Plank E) (K₀ : Set E) : cutSeq P K₀ [] = K₀ := by
  rw [cutSeq_def]; rfl

/-- Cutting by `i :: l` first cuts `K₀` by `upperSupportPlank K₀ (P i)` and continues with `l`. -/
@[simp]
theorem cutSeq_cons {α E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : α → Plank E) (K₀ : Set E) (i : α) (l : List α) :
    cutSeq P K₀ (i :: l) = cutSeq P (K₀ \ (upperSupportPlank K₀ (P i)).closedSet) l := by
  rw [cutSeq_def, cutSeq_def]; rfl

/-- Cutting by a concatenated list `l₁ ++ l₂` equals cutting by `l₁` then `l₂`. -/
theorem cutSeq_append {α E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : α → Plank E) (K₀ : Set E) (l₁ l₂ : List α) :
    cutSeq P K₀ (l₁ ++ l₂) = cutSeq P (cutSeq P K₀ l₁) l₂ := by
  rw [cutSeq_def, cutSeq_def, cutSeq_def, List.foldl_append]

/-- Cutting the empty set along any list gives the empty set. -/
@[simp]
theorem cutSeq_empty {α E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : α → Plank E) (l : List α) : cutSeq P ∅ l = ∅ := by
  induction l with
  | nil => rw [cutSeq_nil]
  | cons i l ih => rw [cutSeq_cons, Set.empty_sdiff, ih]

/-- Every greedy upper-supporting cut stays inside the initial set `K₀`. -/
theorem cutSeq_subset {α E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : α → Plank E) (K₀ : Set E) (l : List α) : cutSeq P K₀ l ⊆ K₀ := by
  induction l generalizing K₀ with
  | nil => rw [cutSeq_nil]
  | cons i l ih => rw [cutSeq_cons]; exact (ih _).trans Set.sdiff_subset

private lemma convex_inner_lt_ub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : E) (c : ℝ) : Convex ℝ {x : E | ⟪x, u⟫ < c} := by
  intro x hx y hy a b ha hb hab
  change ⟪x, u⟫ < c at hx
  change ⟪y, u⟫ < c at hy
  change ⟪a • x + b • y, u⟫ < c
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1; linarith
  · have h1 := mul_lt_mul_of_pos_left hx ha_pos
    have h2 := mul_le_mul_of_nonneg_left hy.le hb
    linarith [show a * c + b * c = c by linear_combination c * hab]

/-- Convexity is preserved under any sequence of greedy upper-supporting cuts of a bounded convex
set `K₀`. -/
theorem convex_cutSeq {α E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : α → Plank E) {K₀ : Set E} (hKc : Convex ℝ K₀) (hKb : Bornology.IsBounded K₀)
    (l : List α) : Convex ℝ (cutSeq P K₀ l) := by
  induction l generalizing K₀ with
  | nil => exact hKc
  | cons i l ih =>
    rw [cutSeq_cons, diff_upperSupportPlank_eq hKb (P i)]
    exact ih (hKc.inter (convex_inner_lt_ub _ _)) (hKb.subset fun _ h ↦ h.1)

private lemma caseA_support_cap_drop {K₀ K_m : Set (EuclideanSpace ℝ (Fin 3))}
    (hK₀ne : K₀.Nonempty) (hK₀b : Bornology.IsBounded K₀) (hsub : K_m ⊆ K₀)
    {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hdrop : K_m = ∅ ∨
      δ ≤ sSup ((fun x ↦ ⟪x, n⟫) '' K₀) - sSup ((fun x ↦ ⟪x, n⟫) '' K_m)) :
    caseAConst * δ ^ 2 ≤
      volume.real (Metric.cthickening 1 K₀) - volume.real (Metric.cthickening 1 K_m) := by
  rcases hdrop with rfl | hH
  · rw [Metric.cthickening_empty, measureReal_empty, sub_zero]
    have hlb := volume_real_closedBall_le_cthickening_of_nonempty hK₀ne hK₀b
    have h1 := caseAConst_le_half_unitBallVolume
    have hδsq : δ ^ 2 ≤ 1 := by nlinarith [hδ0, hδ1]
    have h2 : caseAConst * δ ^ 2 ≤ caseAConst := by
      simpa [mul_one] using mul_le_mul_of_nonneg_left hδsq caseAConst_pos.le
    linarith [Metric.unitBallVolume_pos 3]
  · rcases K_m.eq_empty_or_nonempty with rfl | hKm_ne
    · rw [Metric.cthickening_empty, measureReal_empty, sub_zero]
      have hlb := volume_real_closedBall_le_cthickening_of_nonempty hK₀ne hK₀b
      have h1 := caseAConst_le_half_unitBallVolume
      have hδsq : δ ^ 2 ≤ 1 := by nlinarith [hδ0, hδ1]
      have h2 : caseAConst * δ ^ 2 ≤ caseAConst := by
        simpa [mul_one] using mul_le_mul_of_nonneg_left hδsq caseAConst_pos.le
      linarith [Metric.unitBallVolume_pos 3]
    · obtain ⟨x₀, hx₀_mem, hx₀_max, hx₀_eq⟩ := exists_mem_closure_isMaxOn_inner hK₀ne hK₀b n
      have hx₀_ball : Metric.ball x₀ 1 ⊆ Metric.cthickening 1 K₀ :=
        Metric.ball_subset_closedBall.trans
          (closedBall_subset_cthickening_of_isMaxOn hn hx₀_mem hx₀_max).1
      let cap : Set (EuclideanSpace ℝ (Fin 3)) :=
        {y ∈ Metric.ball x₀ 1 | 1 - δ < ⟪y - x₀, n⟫}
      have hcap_sub : cap ⊆ Metric.cthickening 1 K₀ := fun _ hy ↦ hx₀_ball hy.1
      have hdisj : Disjoint cap (Metric.cthickening 1 K_m) := by
        rw [Set.disjoint_left]
        intro y hy_cap hy_m
        have hy_cl : y ∈ Metric.cthickening 1 (closure K_m) := by
          rwa [Metric.cthickening_closure]
        rw [Metric.mem_cthickening_iff] at hy_cl
        obtain ⟨z, hz_cl, hdist⟩ := isClosed_closure.exists_infDist_eq_dist hKm_ne.closure y
        have hyn : ‖y - z‖ ≤ 1 := by
          rw [← dist_eq_norm, ← hdist, Metric.infDist, ← ENNReal.toReal_ofReal zero_le_one]
          exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hy_cl
        have hbdd_m : BddAbove ((fun x : EuclideanSpace ℝ (Fin 3) ↦ ⟪x, n⟫) '' K_m) := by
          rcases (hK₀b.subset hsub).subset_closedBall 0 with ⟨R, hR⟩
          refine ⟨max R 0 * ‖n‖, ?_⟩
          rintro _ ⟨w, hw, rfl⟩
          have hwR : ‖w‖ ≤ max R 0 := by
            have := hR hw; rw [Metric.mem_closedBall, dist_zero_right] at this
            exact this.trans (le_max_left R 0)
          exact (real_inner_le_norm w n).trans (mul_le_mul_of_nonneg_right hwR (norm_nonneg n))
        have hz_le : ⟪z, n⟫ ≤ sSup ((fun x : EuclideanSpace ℝ (Fin 3) ↦ ⟪x, n⟫) '' K_m) := by
          have hclosed : IsClosed {w : EuclideanSpace ℝ (Fin 3) |
              ⟪w, n⟫ ≤ sSup ((fun x : EuclideanSpace ℝ (Fin 3) ↦ ⟪x, n⟫) '' K_m)} :=
            isClosed_le (continuous_id.inner continuous_const) continuous_const
          exact hclosed.closure_subset_iff.mpr (fun w hw ↦ le_csSup hbdd_m ⟨w, hw, rfl⟩) hz_cl
        have hcs : ⟪y - z, n⟫ ≤ 1 := by
          calc ⟪y - z, n⟫ ≤ ‖y - z‖ * ‖n‖ := real_inner_le_norm _ _
            _ ≤ 1 * 1 := mul_le_mul hyn hn.le (norm_nonneg _) zero_le_one
            _ = 1 := one_mul 1
        have hlt : 1 - δ < ⟪y - x₀, n⟫ := hy_cap.2
        have hsplit : ⟪y - x₀, n⟫ = ⟪z, n⟫ + ⟪y - z, n⟫ - ⟪x₀, n⟫ := by
          rw [inner_sub_left, inner_sub_left]; ring
        linarith
      have ht_icc : 1 - δ ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have ht_icc1 : 1 - δ ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht_icc.1], ht_icc.2⟩
      have hasymp := (Metric.capVolume_asymp (d := 3) (by norm_num) ht_icc).1
      have hnum : δ ^ 2 ≤ (1 - (1 - δ) ^ 2) ^ ((((3 : ℕ) : ℝ) + 1) / 2) := by
        rw [show (((3 : ℕ) : ℝ) + 1) / 2 = (2 : ℕ) by norm_num, Real.rpow_natCast]
        have h1 : δ ≤ 1 - (1 - δ) ^ 2 := by nlinarith [hδ0, hδ1]
        exact pow_le_pow_left₀ hδ0 h1 2
      have hden : (1 - δ) * Real.sqrt (3 : ℕ) + 1 ≤ 3 := by
        have hsq3 : Real.sqrt (3 : ℕ) ≤ 2 := by
          rw [Nat.cast_ofNat, Real.sqrt_le_iff]; norm_num
        nlinarith [ht_icc.1, ht_icc.2]
      have hden_pos : 0 < (1 - δ) * Real.sqrt (3 : ℕ) + 1 := by
        nlinarith [ht_icc.1, Real.sqrt_nonneg (3 : ℕ)]
      have hquot : δ ^ 2 / 3 ≤ (1 - (1 - δ) ^ 2) ^ ((((3 : ℕ) : ℝ) + 1) / 2) /
          ((1 - δ) * Real.sqrt (3 : ℕ) + 1) :=
        (div_le_div_of_nonneg_left (sq_nonneg δ) hden_pos hden).trans
          (div_le_div_of_nonneg_right hnum hden_pos.le)
      have hcap_ge : Real.exp (-1) / (24 * Real.sqrt (2 * Real.pi)) * δ ^ 2 ≤
          Metric.capVolume 3 (1 - δ) := by
        have h6 : Real.exp (-1) / (24 * Real.sqrt (2 * Real.pi)) * δ ^ 2 ≤
            Real.exp (-1) / (2 * Real.sqrt (2 * Real.pi)) * (δ ^ 2 / 3) := by
          have hid : Real.exp (-1) / (2 * Real.sqrt (2 * Real.pi)) * (δ ^ 2 / 3) =
              Real.exp (-1) / (6 * Real.sqrt (2 * Real.pi)) * δ ^ 2 := by ring
          rw [hid]
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg δ)
          exact div_le_div_of_nonneg_left (Real.exp_pos (-1)).le (by positivity)
            (by nlinarith [Real.sqrt_nonneg (2 * Real.pi)])
        exact h6.trans ((mul_le_mul_of_nonneg_left hquot (by positivity)).trans hasymp)
      have htrans : cap = (-x₀ + ·) ⁻¹' {y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 |
          1 - δ < ⟪y, n⟫} := by
        ext y
        simp only [cap, Set.mem_ofPred_eq, Set.mem_preimage, Metric.mem_ball, dist_eq_norm,
          sub_zero]
        rw [show -x₀ + y = y - x₀ by abel]
      have hvol_cap : volume.real cap = Metric.unitBallVolume 3 * Metric.capVolume 3 (1 - δ) := by
        rw [Measure.real_def, htrans, MeasureTheory.measure_preimage_add volume (-x₀),
          ← Measure.real_def, Metric.volume_real_openUnitBallCap_eq (by norm_num) hn ht_icc1,
          Metric.volume_real_unitBallCap_eq (by norm_num) hn ht_icc1]
      have hvol_le : caseAConst * δ ^ 2 ≤ volume.real cap := by
        rw [hvol_cap, caseAConst_def, mul_assoc]
        exact mul_le_mul_of_nonneg_left hcap_ge (Metric.unitBallVolume_pos 3).le
      have hfin0 : volume (Metric.cthickening 1 K₀) ≠ ⊤ := hK₀b.cthickening.measure_lt_top.ne
      have hct_sub : Metric.cthickening 1 K_m ⊆ Metric.cthickening 1 K₀ :=
        Metric.cthickening_subset_of_subset 1 hsub
      have hmeas_m : MeasurableSet (Metric.cthickening 1 K_m) :=
        Metric.isClosed_cthickening.measurableSet
      have hsplit := measureReal_sdiff_add_inter (s := Metric.cthickening 1 K₀) hmeas_m hfin0
      rw [Set.inter_eq_right.mpr hct_sub] at hsplit
      have hcap_sdiff : cap ⊆ Metric.cthickening 1 K₀ \ Metric.cthickening 1 K_m := fun y hy ↦
        ⟨hcap_sub hy, fun hym ↦ (Set.disjoint_left.mp hdisj) hy hym⟩
      have hmono := measureReal_mono hcap_sdiff (measure_ne_top_of_subset Set.sdiff_subset hfin0)
      linarith

/-- Single-stage Case A / Case B volume drop (`main.tex:250-303`) for an arbitrary nonempty
bounded convex body `K₀ ⊆ ℝ^3` and a list `g` of planks of width `ε ≤ 1 / 4` whose unit normals
lie within angle `θ` (`0 < θ ≤ 1 / 4`) of `n` (`‖n‖ = 1`). -/
theorem stage_volume_drop {α : Type*} (P : α → Plank (EuclideanSpace ℝ (Fin 3)))
    {K₀ : Set (EuclideanSpace ℝ (Fin 3))} (hK₀ne : K₀.Nonempty) (hK₀b : Bornology.IsBounded K₀)
    (hK₀c : Convex ℝ K₀) {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1)
    {ε θ : ℝ} (hε0 : 0 < ε) (hε14 : ε ≤ 1 / 4) (hθ0 : 0 < θ) (hθ14 : θ ≤ 1 / 4)
    (g : List α) (hgw : ∀ i ∈ g, (P i).width = ε)
    (hga : ∀ i ∈ g, InnerProductGeometry.angle (P i).unitNormal n ≤ θ) :
    min (caseAConst * (min 1 ((g.length : ℝ) * ε / 4)) ^ 2)
        ((g.length : ℝ) / 2 * (caseBConst * ε ^ (5 / 2 : ℝ) / θ)) ≤
      volume.real (Metric.cthickening 1 K₀) -
        volume.real (Metric.cthickening 1 (cutSeq P K₀ g)) := by
  classical
  let K_m := cutSeq P K₀ g
  let δ : ℝ := min 1 ((g.length : ℝ) * ε / 4)
  have hδ0 : 0 ≤ δ := le_min zero_le_one (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  rcases K_m.eq_empty_or_nonempty with hemp | hKm_ne
  · refine (min_le_left _ _).trans ?_
    exact caseA_support_cap_drop hK₀ne hK₀b (cutSeq_subset P K₀ g) hn hδ0 hδ1 (Or.inl hemp)
  · let K : ℕ → Set (EuclideanSpace ℝ (Fin 3)) := fun j ↦ cutSeq P K₀ (g.take j)
    have hK_eq_0 : K 0 = K₀ := by simp [K]
    have hK_eq_m : K g.length = K_m := by simp [K, K_m]
    have hK_sub : ∀ j, K j ⊆ K₀ := fun j ↦ cutSeq_subset P K₀ (g.take j)
    have hK_mono : ∀ j, K (j + 1) ⊆ K j := fun j ↦ by
      by_cases hj : j < g.length
      · have htake : g.take (j + 1) = g.take j ++ [g[j]] := list_take_succ g hj
        rw [show K (j + 1) = cutSeq P K₀ (g.take (j + 1)) from rfl, htake, cutSeq_append,
          cutSeq_cons, cutSeq_nil]
        exact Set.sdiff_subset
      · have htake : g.take (j + 1) = g := List.take_of_length_le (by omega)
        have htake' : g.take j = g := List.take_of_length_le (by omega)
        dsimp [K]; rw [htake, htake']
    have hK_le : ∀ a b, a ≤ b → K b ⊆ K a := fun a b hab ↦ by
      induction hab with
      | refl => exact Subset.rfl
      | step _ ih => exact (hK_mono _).trans ih
    have hK_ne : ∀ j ≤ g.length, (K j).Nonempty := fun j hj ↦
      hKm_ne.mono (hK_eq_m ▸ hK_le j g.length hj)
    have hK_b : ∀ j, Bornology.IsBounded (K j) := fun j ↦ hK₀b.subset (hK_sub j)
    have hK_c : ∀ j, Convex ℝ (K j) := fun j ↦ convex_cutSeq P hK₀c hK₀b (g.take j)
    let H : ℕ → ℝ := fun j ↦ sSup ((fun x ↦ ⟪x, n⟫) '' K j)
    have hbdd_n : ∀ j, BddAbove ((fun x : EuclideanSpace ℝ (Fin 3) ↦ ⟪x, n⟫) '' K j) := fun j ↦ by
      rcases (hK_b j).subset_closedBall 0 with ⟨R, hR⟩
      refine ⟨max R 0 * ‖n‖, ?_⟩
      rintro _ ⟨w, hw, rfl⟩
      have hwR : ‖w‖ ≤ max R 0 := by
        have := hR hw; rw [Metric.mem_closedBall, dist_zero_right] at this
        exact this.trans (le_max_left R 0)
      exact (real_inner_le_norm w n).trans (mul_le_mul_of_nonneg_right hwR (norm_nonneg n))
    have hH_anti : ∀ j < g.length, H (j + 1) ≤ H j := fun j hj ↦
      csSup_le_csSup (hbdd_n j) ((hK_ne (j + 1) hj).image _) (Set.image_mono (hK_mono j))
    by_cases hA : δ ≤ H 0 - H g.length
    · refine (min_le_left _ _).trans ?_
      have hH0 : H 0 = sSup ((fun x ↦ ⟪x, n⟫) '' K₀) := by simp [H, hK_eq_0]
      have hHm : H g.length = sSup ((fun x ↦ ⟪x, n⟫) '' K_m) := by simp [H, hK_eq_m]
      rw [hH0, hHm] at hA
      exact caseA_support_cap_drop hK₀ne hK₀b (cutSeq_subset P K₀ g) hn hδ0 hδ1 (Or.inr hA)
    · push Not at hA
      have hA' : H 0 - H g.length < (g.length : ℝ) * ε / 4 :=
        hA.trans_le (min_le_right _ _)
      refine (min_le_right _ _).trans ?_
      let B : Finset (Fin g.length) :=
        Finset.univ.filter fun j : Fin g.length ↦ H j.1 - H (j.1 + 1) < ε / 2
      let Bc : Finset (Fin g.length) := Finset.univ \ B
      have htele : ∑ j : Fin g.length, (H j.1 - H (j.1 + 1)) = H 0 - H g.length := by
        have h1 := Finset.sum_range_sub' H g.length
        rw [← Fin.sum_univ_eq_sum_range] at h1
        exact h1
      have hBc_le : (Bc.card : ℝ) * (ε / 2) ≤ H 0 - H g.length := by
        have hsub : ∑ j ∈ Bc, (ε / 2) ≤ ∑ j ∈ Bc, (H j.1 - H (j.1 + 1)) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hnotB : j ∉ B := (Finset.mem_sdiff.mp hj).2
          rw [Finset.mem_filter] at hnotB
          exact not_lt.mp fun hlt ↦ hnotB ⟨Finset.mem_univ _, hlt⟩
        have hsub_all : ∑ j ∈ Bc, (H j.1 - H (j.1 + 1)) ≤
            ∑ j : Fin g.length, (H j.1 - H (j.1 + 1)) :=
          Finset.sum_le_univ_sum_of_nonneg fun j ↦ sub_nonneg.mpr (hH_anti j.1 j.isLt)
        rw [Finset.sum_const, nsmul_eq_mul] at hsub
        linarith
      have hcard_sum : B.card + Bc.card = g.length := by
        have h := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin g.length)) B
        rw [Finset.univ_inter, Finset.card_fin] at h
        change Bc.card + B.card = g.length at h
        omega
      have hB_ge : (g.length : ℝ) / 2 ≤ (B.card : ℝ) := by
        have hlt_Bc : (Bc.card : ℝ) * (ε / 2) < (g.length : ℝ) * ε / 4 := hBc_le.trans_lt hA'
        have hBc_lt : (Bc.card : ℝ) < (g.length : ℝ) / 2 := by nlinarith [hε0]
        have hsum_r : (B.card : ℝ) + (Bc.card : ℝ) = (g.length : ℝ) := by exact_mod_cast hcard_sum
        linarith
      have hstep_drop : ∀ j : Fin g.length, j ∈ B →
          caseBConst * ε ^ (5 / 2 : ℝ) / θ ≤
            volume.real (Metric.cthickening 1 (K j.1)) -
              volume.real (Metric.cthickening 1 (K (j.1 + 1))) := fun j hjB ↦ by
        have hlt_j : H j.1 - H (j.1 + 1) < ε / 2 := (Finset.mem_filter.mp hjB).2
        have hj_mem : g[j.1] ∈ g := List.getElem_mem j.isLt
        have hw_j : (P g[j.1]).width = ε := hgw _ hj_mem
        have ha_j : InnerProductGeometry.angle (P g[j.1]).unitNormal n ≤ θ := hga _ hj_mem
        have hstep_j : K (j.1 + 1) =
            K j.1 \ (upperSupportPlank (K j.1) (P g[j.1])).closedSet := by
          have htake : g.take (j.1 + 1) = g.take j.1 ++ [g[j.1]] :=
            list_take_succ g j.isLt
          dsimp [K]; rw [htake, cutSeq_append, cutSeq_cons, cutSeq_nil]
        have hlt_sup : H j.1 - ε / 2 < H (j.1 + 1) := by linarith
        obtain ⟨_, ⟨z, hz_mem, rfl⟩, hz_gt⟩ :=
          (lt_csSup_iff (hbdd_n (j.1 + 1)) ((hK_ne (j.1 + 1) j.isLt).image _)).mp hlt_sup
        have hz_prev : z ∈ K j.1 := hK_mono j.1 hz_mem
        have hz_diff : z ∈ K j.1 \ (upperSupportPlank (K j.1) (P g[j.1])).closedSet :=
          hstep_j ▸ hz_mem
        rw [diff_upperSupportPlank_eq (hK_b j.1) (P g[j.1]), hw_j] at hz_diff
        let u := (P g[j.1]).unitNormal
        have hu : ‖u‖ = 1 := (P g[j.1]).norm_unitNormal
        obtain ⟨y₀, hy₀_mem, _, hy₀_eq⟩ :=
          exists_mem_closure_isMaxOn_inner (hK_ne j.1 j.isLt.le) (hK_b j.1) u
        have hy₀_n : ⟪y₀, n⟫ ≤ H j.1 := by
          have hcl : IsClosed {w : EuclideanSpace ℝ (Fin 3) | ⟪w, n⟫ ≤ H j.1} :=
            isClosed_le (continuous_id.inner continuous_const) continuous_const
          exact hcl.closure_subset_iff.mpr (fun w hw ↦ le_csSup (hbdd_n j.1) ⟨w, hw, rfl⟩) hy₀_mem
        let q : EuclideanSpace ℝ (Fin 3) := z + u
        have hq_mem : q ∈ Metric.cthickening 1 (K j.1) :=
          closedBall_subset_cthickening_of_mem_closure (subset_closure hz_prev) 1 <| by
            rw [Metric.mem_closedBall, dist_eq_norm, show q - z = u by dsimp [q]; abel, hu]
        have hδq_eq : ⟪y₀ + u - q, u⟫ =
            sSup ((fun w : EuclideanSpace ℝ (Fin 3) ↦ ⟪w, u⟫) '' K j.1) - ⟪z, u⟫ := by
          rw [show y₀ + u - q = y₀ - z by dsimp [q]; abel, inner_sub_left, hy₀_eq]
        have hδq_gt : ε < ⟪y₀ + u - q, u⟫ := by rw [hδq_eq]; linarith [hz_diff.2]
        have hδq_ge : (P g[j.1]).width / 2 ≤ ⟪y₀ + u - q, u⟫ := by rw [hw_j]; linarith
        have hyq_n : ⟪y₀ + u - q, n⟫ < ε / 2 := by
          rw [show y₀ + u - q = y₀ - z by dsimp [q]; abel, inner_sub_left]
          linarith
        have hnorm_un : ‖u - n‖ ≤ θ :=
          (InnerProductGeometry.norm_sub_le_angle hu hn).trans ha_j
        have hδq_norm : ⟪y₀ + u - q, u⟫ ≤ ‖y₀ + u - q‖ * (2 * θ) := by
          have hsplit : ⟪y₀ + u - q, u⟫ = ⟪y₀ + u - q, n⟫ + ⟪y₀ + u - q, u - n⟫ := by
            rw [inner_sub_right]; ring
          have hcs : ⟪y₀ + u - q, u - n⟫ ≤ ‖y₀ + u - q‖ * θ :=
            (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hnorm_un (norm_nonneg _))
          linarith
        have hdrop_j := caseB_cone_volume_drop_of_gap (hK_b j.1) (hK_c j.1) (P g[j.1])
          hstep_j.subset (hw_j ▸ hε14) hθ0 hθ14 hy₀_mem hy₀_eq hq_mem hδq_ge hδq_norm
        rwa [hw_j] at hdrop_j
      have hvol_mono : ∀ j : Fin g.length,
          0 ≤ volume.real (Metric.cthickening 1 (K j.1)) -
            volume.real (Metric.cthickening 1 (K (j.1 + 1))) := fun j ↦ by
        have hfin : volume (Metric.cthickening 1 (K j.1)) ≠ ⊤ :=
          (hK_b j.1).cthickening.measure_lt_top.ne
        have hle := measureReal_mono (Metric.cthickening_subset_of_subset 1 (hK_mono j.1)) hfin
        linarith
      have hsum_drop : (B.card : ℝ) * (caseBConst * ε ^ (5 / 2 : ℝ) / θ) ≤
          ∑ j : Fin g.length, (volume.real (Metric.cthickening 1 (K j.1)) -
            volume.real (Metric.cthickening 1 (K (j.1 + 1)))) := by
        calc (B.card : ℝ) * (caseBConst * ε ^ (5 / 2 : ℝ) / θ)
            = ∑ _j ∈ B, (caseBConst * ε ^ (5 / 2 : ℝ) / θ) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ j ∈ B, (volume.real (Metric.cthickening 1 (K j.1)) -
                volume.real (Metric.cthickening 1 (K (j.1 + 1)))) :=
              Finset.sum_le_sum hstep_drop
          _ ≤ ∑ j : Fin g.length, (volume.real (Metric.cthickening 1 (K j.1)) -
                volume.real (Metric.cthickening 1 (K (j.1 + 1)))) :=
              Finset.sum_le_univ_sum_of_nonneg hvol_mono
      have htele_vol : ∑ j : Fin g.length, (volume.real (Metric.cthickening 1 (K j.1)) -
            volume.real (Metric.cthickening 1 (K (j.1 + 1)))) =
          volume.real (Metric.cthickening 1 K₀) - volume.real (Metric.cthickening 1 K_m) := by
        have h1 := Finset.sum_range_sub'
          (fun j ↦ volume.real (Metric.cthickening 1 (K j))) g.length
        rw [← Fin.sum_univ_eq_sum_range] at h1
        simpa [K, hK_eq_m] using h1
      have hterm_nn : 0 ≤ caseBConst * ε ^ (5 / 2 : ℝ) / θ := by
        have := caseBConst_pos
        positivity
      exact (mul_le_mul_of_nonneg_right hB_ge hterm_nn).trans (hsum_drop.trans_eq htele_vol)

/-! ### 3. Multi-Stage Iteration and Upper Bound of Theorem 1 -/

private noncomputable def stageConst : ℝ := min caseAConst (2 * caseBConst)

private lemma stageConst_pos : 0 < stageConst :=
  lt_min caseAConst_pos (mul_pos two_pos caseBConst_pos)

private lemma stage_volume_drop_of_length {α : Type*}
    (P : α → Plank (EuclideanSpace ℝ (Fin 3)))
    {K₀ : Set (EuclideanSpace ℝ (Fin 3))} (hK₀ne : K₀.Nonempty) (hK₀b : Bornology.IsBounded K₀)
    (hK₀c : Convex ℝ K₀) {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε16 : ε ≤ 1 / 16)
    (g : List α) (hglen : g.length = Nat.ceil (4 * ε ^ (-(1 / 4 : ℝ))))
    (hgw : ∀ i ∈ g, (P i).width = ε)
    (hga : ∀ i ∈ g, InnerProductGeometry.angle (P i).unitNormal n ≤ ε ^ (3 / 4 : ℝ)) :
    stageConst * ε ^ (3 / 2 : ℝ) ≤
      volume.real (Metric.cthickening 1 K₀) -
        volume.real (Metric.cthickening 1 (cutSeq P K₀ g)) := by
  let θ : ℝ := ε ^ (3 / 4 : ℝ)
  have hε14 : ε ≤ 1 / 4 := by linarith
  have hθ0 : 0 < θ := Real.rpow_pos_of_pos hε0 _
  have hθ14 : θ ≤ 1 / 4 := by
    have h16 : (1 / 16 : ℝ) = (1 / 2 : ℝ) ^ (4 : ℝ) := by
      rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
    have hpow : ((1 / 2 : ℝ) ^ (4 : ℝ)) ^ (3 / 4 : ℝ) = 1 / 8 := by
      rw [← Real.rpow_mul (by norm_num), show (4 : ℝ) * (3 / 4 : ℝ) = (3 : ℕ) by norm_num,
        Real.rpow_natCast]
      norm_num
    have h18 : θ ≤ 1 / 8 := calc
      θ ≤ (1 / 16 : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_le_rpow hε0.le hε16 (by norm_num)
      _ = 1 / 8 := by rw [h16, hpow]
    linarith
  have hm_ge : 4 * ε ^ (-(1 / 4 : ℝ)) ≤ (g.length : ℝ) := by
    rw [hglen]; exact Nat.le_ceil _
  have hdrop := stage_volume_drop P hK₀ne hK₀b hK₀c hn hε0 hε14 hθ0 hθ14 g hgw hga
  refine (le_min ?_ ?_).trans hdrop
  · have h34_le1 : ε ^ (3 / 4 : ℝ) ≤ 1 :=
      Real.rpow_le_one hε0.le (by linarith) (by norm_num)
    have h34_eq : ε ^ (3 / 4 : ℝ) = (4 * ε ^ (-(1 / 4 : ℝ))) * ε / 4 := by
      have h1 : ε ^ (-(1 / 4 : ℝ)) * ε = ε ^ (3 / 4 : ℝ) := by
        conv_lhs => arg 2; rw [← Real.rpow_one ε]
        rw [← Real.rpow_add hε0]
        congr 1; norm_num
      linarith
    have h34_le2 : ε ^ (3 / 4 : ℝ) ≤ (g.length : ℝ) * ε / 4 := by
      rw [h34_eq]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hm_ge hε0.le) (by norm_num)
    have hmin_ge : ε ^ (3 / 4 : ℝ) ≤ min 1 ((g.length : ℝ) * ε / 4) := le_min h34_le1 h34_le2
    have hsq_ge : ε ^ (3 / 2 : ℝ) ≤ (min 1 ((g.length : ℝ) * ε / 4)) ^ 2 := by
      have hsq_eq : ε ^ (3 / 2 : ℝ) = (ε ^ (3 / 4 : ℝ)) ^ 2 := by
        rw [← Real.rpow_natCast (ε ^ (3 / 4 : ℝ)) 2, ← Real.rpow_mul hε0.le]
        congr 1; norm_num
      rw [hsq_eq]
      exact pow_le_pow_left₀ (Real.rpow_nonneg hε0.le _) hmin_ge 2
    calc stageConst * ε ^ (3 / 2 : ℝ)
        ≤ caseAConst * ε ^ (3 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hε0.le _)
      _ ≤ caseAConst * (min 1 ((g.length : ℝ) * ε / 4)) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq_ge caseAConst_pos.le
  · have hpow_id : ε ^ (-(1 / 4 : ℝ)) * (ε ^ (5 / 2 : ℝ) / θ) = ε ^ (3 / 2 : ℝ) := by
      dsimp only [θ]
      rw [← Real.rpow_sub hε0, ← Real.rpow_add hε0]
      congr 1; norm_num
    have hterm_nn : 0 ≤ caseBConst * ε ^ (5 / 2 : ℝ) / θ := by
      have := caseBConst_pos; positivity
    have hmul : 2 * caseBConst * ε ^ (3 / 2 : ℝ) ≤
        (g.length : ℝ) / 2 * (caseBConst * ε ^ (5 / 2 : ℝ) / θ) := by
      calc 2 * caseBConst * ε ^ (3 / 2 : ℝ)
          = (4 * ε ^ (-(1 / 4 : ℝ))) / 2 * (caseBConst * ε ^ (5 / 2 : ℝ) / θ) := by
            rw [← hpow_id]; ring
        _ ≤ (g.length : ℝ) / 2 * (caseBConst * ε ^ (5 / 2 : ℝ) / θ) :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hm_ge two_pos.le) hterm_nn
    calc stageConst * ε ^ (3 / 2 : ℝ)
        ≤ (2 * caseBConst) * ε ^ (3 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hε0.le _)
      _ ≤ (g.length : ℝ) / 2 * (caseBConst * ε ^ (5 / 2 : ℝ) / θ) := hmul

private lemma volume_real_cthickening_unitBall3_le :
    volume.real (Metric.cthickening 1 (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)) ≤
      27 * Metric.unitBallVolume 3 := by
  have hsub : Metric.cthickening 1 (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 3 := by
    intro x hx
    have hcl : x ∈ Metric.cthickening 1
        (closure (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)) := by
      rwa [Metric.cthickening_closure]
    rw [Metric.mem_cthickening_iff] at hcl
    have hkne : (closure (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)).Nonempty :=
      ⟨0, subset_closure (Metric.mem_closedBall_self zero_le_one)⟩
    obtain ⟨w, hw_cl, hdist⟩ := isClosed_closure.exists_infDist_eq_dist hkne x
    have hw : w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
      rwa [Metric.isClosed_closedBall.closure_eq] at hw_cl
    have hdxw : dist x w ≤ 1 := by
      rw [← hdist, Metric.infDist]
      simpa using ENNReal.toReal_mono ENNReal.ofReal_ne_top hcl
    have hdw0 : dist w 0 ≤ 1 := by simpa [Metric.mem_closedBall] using hw
    rw [Metric.mem_ball]
    exact (dist_triangle x w 0).trans_lt (by linarith)
  have hfin : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 3) ≠ ⊤ :=
    measure_ball_lt_top.ne
  have hvol : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 3) =
      27 * Metric.unitBallVolume 3 := by
    rw [Metric.volume_real_ball_euclideanSpace_of_pos 3 (by norm_num)]
    norm_num; ring
  exact hvol ▸ measureReal_mono hsub hfin

private lemma permitsNonDissectiveCovering_of_cutSeq_empty {f : ℕ}
    (P : Fin f → Plank (EuclideanSpace ℝ (Fin 3)))
    (l : List (Fin f)) (hl_len : l.length = f) (hl_nodup : l.Nodup)
    (hl_empty : cutSeq P (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) l = ∅) :
    PermitsNonDissectiveCovering P (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  let B : Set (EuclideanSpace ℝ (Fin 3)) := Metric.closedBall 0 1
  let toFin : Fin f → Fin f := fun j ↦ l[j.1]'(Nat.lt_of_lt_of_eq j.isLt hl_len.symm)
  have hinj : Function.Injective toFin := fun i j hij ↦ by
    have hidx : i.1 = j.1 := (hl_nodup.getElem_inj_iff).mp hij
    exact Fin.ext hidx
  let σ : Equiv.Perm (Fin f) := Equiv.ofBijective toFin (Finite.injective_iff_bijective.mp hinj)
  have hσ_apply : ∀ j : Fin f, σ j = l[j.1]'(Nat.lt_of_lt_of_eq j.isLt hl_len.symm) :=
    fun _ ↦ rfl
  let cQ : Fin f → EuclideanSpace ℝ (Fin 3) :=
    fun j ↦ upperSupportVec (cutSeq P B (l.take j.1)) (P (σ j))
  let c : Fin f → EuclideanSpace ℝ (Fin 3) := fun i ↦ cQ (σ.symm i)
  have hstep_eq : ∀ j : ℕ, j ≤ f →
      cutSeq P B (l.take j) =
        B \ ⋃ i : {k : Fin f // k.1 < j}, ((P (σ i)).translate (c (σ i))).closedSet := by
    intro j
    induction j with
    | zero =>
      intro _
      have hemp : (⋃ i : {k : Fin f // k.1 < 0},
          ((P (σ i)).translate (c (σ i))).closedSet) = ∅ := by
        ext x
        simp only [Set.mem_iUnion, Set.mem_empty_iff_false, iff_false, not_exists]
        intro ⟨k, hk⟩
        omega
      rw [List.take_zero, cutSeq_nil, hemp, Set.sdiff_empty]
    | succ j ih =>
      intro hj1
      have hj : j < f := hj1
      have hjl : j < l.length := Nat.lt_of_lt_of_eq hj hl_len.symm
      have htake : l.take (j + 1) = l.take j ++ [l[j]'hjl] := list_take_succ l hjl
      rw [htake, cutSeq_append, cutSeq_cons, cutSeq_nil, ih hj.le]
      have hidx : l[j]'hjl = σ ⟨j, hj⟩ := (hσ_apply ⟨j, hj⟩).symm
      have hpl : (upperSupportPlank
            (B \ ⋃ i : {k : Fin f // k.1 < j}, ((P (σ i)).translate (c (σ i))).closedSet)
            (P (l[j]'hjl))).closedSet =
          ((P (σ ⟨j, hj⟩)).translate (c (σ ⟨j, hj⟩))).closedSet := by
        rw [hidx, upperSupportPlank_def]
        congr 1
        dsimp [c, cQ]
        rw [Equiv.symm_apply_apply, ih hj.le]
      rw [hpl]
      ext x
      simp only [Set.mem_sdiff, Set.mem_iUnion, not_exists]
      constructor
      · rintro ⟨⟨hxB, hnot1⟩, hnot2⟩
        refine ⟨hxB, fun ⟨k, hk_lt⟩ ↦ ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk_lt) with hlt | heq
        · exact hnot1 ⟨k, hlt⟩
        · have hk' : k = ⟨j, hj⟩ := Fin.ext heq
          subst hk'
          exact hnot2
      · rintro ⟨hxB, hnot⟩
        refine ⟨⟨hxB, fun ⟨k, hlt⟩ ↦ hnot ⟨k, Nat.lt_succ_of_lt hlt⟩⟩, ?_⟩
        exact hnot ⟨⟨j, hj⟩, Nat.lt_succ_self j⟩
  have hB_eq : ∀ j : Fin f,
      B \ ⋃ i : {k : Fin f // k ≤ j}, ((P (σ i)).translate (c (σ i))).closedSet =
        cutSeq P B (l.take (j.1 + 1)) := fun j ↦ by
    rw [hstep_eq (j.1 + 1) j.isLt]
    congr 1
    ext x
    simp only [Set.mem_iUnion]
    constructor <;> rintro ⟨⟨k, hk⟩, hx⟩
    · exact ⟨⟨k, Nat.lt_succ_iff.mpr (Fin.le_def.mp hk)⟩, hx⟩
    · exact ⟨⟨k, Fin.le_def.mpr (Nat.lt_succ_iff.mp hk)⟩, hx⟩
  rw [permitsNonDissectiveCovering_iff]
  refine ⟨c, ?_⟩
  rw [isNonDissectiveCovering_iff]
  refine ⟨σ, fun j ↦ ?_, fun x hx ↦ ?_⟩
  · rw [hB_eq j]
    exact (convex_cutSeq P (convex_closedBall 0 1) isBounded_closedBall _).isPreconnected
  · have hcov_eq : B \ ⋃ i : Fin f, ((P (σ i)).translate (c (σ i))).closedSet = ∅ := by
      have hf_eq := hstep_eq f le_rfl
      rw [List.take_of_length_le hl_len.le, hl_empty] at hf_eq
      rw [hf_eq]
      congr 1
      ext y
      simp only [Set.mem_iUnion]
      exact ⟨fun ⟨k, hk⟩ ↦ ⟨⟨k, k.isLt⟩, hk⟩, fun ⟨⟨k, _⟩, hk⟩ ↦ ⟨k, hk⟩⟩
    have hx_in : x ∈ ⋃ i : Fin f, ((P (σ i)).translate (c (σ i))).closedSet := by
      by_contra hx_not
      have hmem : x ∈ B \ ⋃ i : Fin f, ((P (σ i)).translate (c (σ i))).closedSet := ⟨hx, hx_not⟩
      rw [hcov_eq] at hmem
      exact hmem
    rcases Set.mem_iUnion.mp hx_in with ⟨i, hi⟩
    exact Set.mem_iUnion.mpr ⟨σ i, hi⟩

private lemma permitsNonDissectiveCovering_three_small {ε : ℝ}
    (hε0 : 0 < ε) (hε16 : ε ≤ 1 / 16) :
    let C₀ : ℝ := 5 * (27 * Metric.unitBallVolume 3 / stageConst + 1) + 13230 + 1
    let f : ℕ := Nat.ceil (C₀ * ε ^ (-(7 / 4 : ℝ)))
    ∀ P : Fin f → Plank (EuclideanSpace ℝ (Fin 3)), (∀ i, (P i).width = ε) →
      PermitsNonDissectiveCovering P (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  classical
  intro C₀ f P hwidth
  let θ : ℝ := ε ^ (3 / 4 : ℝ)
  let m₀ : ℕ := Nat.ceil (4 * ε ^ (-(1 / 4 : ℝ)))
  let S : ℕ := Nat.floor (27 * Metric.unitBallVolume 3 / (stageConst * ε ^ (3 / 2 : ℝ))) + 1
  have hε1 : ε ≤ 1 := by linarith
  have hθ0 : 0 < θ := Real.rpow_pos_of_pos hε0 _
  have hθ1 : θ ≤ 1 := Real.rpow_le_one hε0.le hε1 (by norm_num)
  have hm₀_pos : 0 < m₀ := by
    have : (0 : ℝ) < 4 * ε ^ (-(1 / 4 : ℝ)) := by positivity
    exact Nat.ceil_pos.mpr this
  have h14_ge1 : 1 ≤ ε ^ (-(1 / 4 : ℝ)) := by
    rw [Real.rpow_neg hε0.le]
    exact (one_le_inv₀ (Real.rpow_pos_of_pos hε0 _)).mpr (Real.rpow_le_one hε0.le hε1 (by norm_num))
  have h32_ge1 : 1 ≤ ε ^ (-(3 / 2 : ℝ)) := by
    rw [Real.rpow_neg hε0.le]
    exact (one_le_inv₀ (Real.rpow_pos_of_pos hε0 _)).mpr (Real.rpow_le_one hε0.le hε1 (by norm_num))
  have h74_pos : 0 < ε ^ (-(7 / 4 : ℝ)) := Real.rpow_pos_of_pos hε0 _
  have hm₀_le : (m₀ : ℝ) ≤ 5 * ε ^ (-(1 / 4 : ℝ)) := by
    have h1 : (m₀ : ℝ) < 4 * ε ^ (-(1 / 4 : ℝ)) + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hS_le : (S : ℝ) ≤ (27 * Metric.unitBallVolume 3 / stageConst + 1) * ε ^ (-(3 / 2 : ℝ)) := by
    have hV_nn : 0 ≤ 27 * Metric.unitBallVolume 3 / (stageConst * ε ^ (3 / 2 : ℝ)) := by
      have := (Metric.unitBallVolume_pos 3).le
      have := stageConst_pos.le
      positivity
    have hfl : (Nat.floor (27 * Metric.unitBallVolume 3 / (stageConst * ε ^ (3 / 2 : ℝ))) : ℝ) ≤
        27 * Metric.unitBallVolume 3 / (stageConst * ε ^ (3 / 2 : ℝ)) := Nat.floor_le hV_nn
    have hdiv : 27 * Metric.unitBallVolume 3 / (stageConst * ε ^ (3 / 2 : ℝ)) =
        (27 * Metric.unitBallVolume 3 / stageConst) * ε ^ (-(3 / 2 : ℝ)) := by
      rw [Real.rpow_neg hε0.le]; ring
    have hcast : (S : ℝ) ≤
        27 * Metric.unitBallVolume 3 / (stageConst * ε ^ (3 / 2 : ℝ)) + 1 := by
      dsimp [S]; push_cast; linarith
    nlinarith [h32_ge1, hdiv]
  have hpow_prod : ε ^ (-(3 / 2 : ℝ)) * ε ^ (-(1 / 4 : ℝ)) = ε ^ (-(7 / 4 : ℝ)) := by
    rw [← Real.rpow_add hε0]; congr 1; norm_num
  have hSm_le : (S : ℝ) * (m₀ : ℝ) ≤
      5 * (27 * Metric.unitBallVolume 3 / stageConst + 1) * ε ^ (-(7 / 4 : ℝ)) := by
    have hV_nn : 0 ≤ 27 * Metric.unitBallVolume 3 / stageConst + 1 := by
      have := (Metric.unitBallVolume_pos 3).le
      have := stageConst_pos.le
      positivity
    calc (S : ℝ) * (m₀ : ℝ)
        ≤ ((27 * Metric.unitBallVolume 3 / stageConst + 1) * ε ^ (-(3 / 2 : ℝ))) *
            (5 * ε ^ (-(1 / 4 : ℝ))) :=
          mul_le_mul hS_le hm₀_le (Nat.cast_nonneg m₀) (by positivity)
      _ = 5 * (27 * Metric.unitBallVolume 3 / stageConst + 1) *
            (ε ^ (-(3 / 2 : ℝ)) * ε ^ (-(1 / 4 : ℝ))) := by ring
      _ = 5 * (27 * Metric.unitBallVolume 3 / stageConst + 1) * ε ^ (-(7 / 4 : ℝ)) := by
          rw [hpow_prod]
  have hrem_le : 2646 * (m₀ : ℝ) / θ ^ 2 ≤ 13230 * ε ^ (-(7 / 4 : ℝ)) := by
    have hθsq_inv : 1 / θ ^ 2 = ε ^ (-(3 / 2 : ℝ)) := by
      rw [show θ = ε ^ (3 / 4 : ℝ) from rfl, one_div, ← Real.rpow_natCast (ε ^ (3 / 4 : ℝ)) 2,
        ← Real.rpow_mul hε0.le, ← Real.rpow_neg hε0.le]
      congr 1; norm_num
    calc 2646 * (m₀ : ℝ) / θ ^ 2
        = 2646 * (m₀ : ℝ) * (1 / θ ^ 2) := by ring
      _ ≤ 2646 * (5 * ε ^ (-(1 / 4 : ℝ))) * ε ^ (-(3 / 2 : ℝ)) := by
          rw [hθsq_inv]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hm₀_le (by norm_num)) (Real.rpow_nonneg hε0.le _)
      _ = 13230 * (ε ^ (-(3 / 2 : ℝ)) * ε ^ (-(1 / 4 : ℝ))) := by ring
      _ = 13230 * ε ^ (-(7 / 4 : ℝ)) := by rw [hpow_prod]
  have hf_ge : (S : ℝ) * (m₀ : ℝ) + 2646 * (m₀ : ℝ) / θ ^ 2 ≤ (f : ℝ) := by
    have hC0 : (S : ℝ) * (m₀ : ℝ) + 2646 * (m₀ : ℝ) / θ ^ 2 ≤ C₀ * ε ^ (-(7 / 4 : ℝ)) := by
      dsimp [C₀]; linarith
    exact hC0.trans (Nat.le_ceil _)
  let B : Set (EuclideanSpace ℝ (Fin 3)) := Metric.closedBall 0 1
  have hstages : ∀ s : ℕ, s ≤ S →
      ∃ (R : Finset (Fin f)) (acc : List (Fin f)),
        acc.Nodup ∧ (∀ i ∈ acc, i ∉ R) ∧ acc.length + R.card = f ∧ acc.length ≤ s * m₀ ∧
        (cutSeq P B acc = ∅ ∨
          volume.real (Metric.cthickening 1 (cutSeq P B acc)) ≤
            27 * Metric.unitBallVolume 3 - (s : ℝ) * (stageConst * ε ^ (3 / 2 : ℝ))) := by
    intro s
    induction s with
    | zero =>
      intro _
      refine ⟨Finset.univ, [], List.nodup_nil, fun _ h ↦ by simp at h, by simp, by simp, ?_⟩
      right
      rw [cutSeq_nil, Nat.cast_zero, zero_mul, sub_zero]
      exact volume_real_cthickening_unitBall3_le
    | succ s ih =>
      intro hs1
      obtain ⟨R, acc, hacc_nd, hacc_disj, hcard, hlen, hvol⟩ := ih (Nat.le_of_succ_le hs1)
      have hs_lt : s < S := hs1
      have hR_lb : 2646 * (m₀ : ℝ) / θ ^ 2 ≤ (R.card : ℝ) := by
        have hlen_r : (acc.length : ℝ) ≤ (s : ℝ) * (m₀ : ℝ) := by exact_mod_cast hlen
        have hs_le_r : ((s : ℝ) + 1) * (m₀ : ℝ) ≤ (S : ℝ) * (m₀ : ℝ) := by
          have : (s : ℝ) + 1 ≤ (S : ℝ) := by exact_mod_cast hs1
          exact mul_le_mul_of_nonneg_right this (Nat.cast_nonneg m₀)
        have hsum_r : (acc.length : ℝ) + (R.card : ℝ) = (f : ℝ) := by exact_mod_cast hcard
        have hm₀_nn : (0 : ℝ) ≤ (m₀ : ℝ) := Nat.cast_nonneg m₀
        linarith
      have hR_pos : 0 < R.card := by
        have hm₀_rpos : (0 : ℝ) < (m₀ : ℝ) := Nat.cast_pos.mpr hm₀_pos
        have hpos_rhs : (0 : ℝ) < 2646 * (m₀ : ℝ) / θ ^ 2 := by positivity
        exact Nat.cast_pos.mp (hpos_rhs.trans_le hR_lb)
      obtain ⟨F, n, hFR, hFne, hn, hFcard, hFang⟩ :=
        exists_angle_cluster (fun i ↦ (P i).unitNormal) (fun i ↦ (P i).norm_unitNormal) R
          (Finset.card_pos.mp hR_pos) hθ0 hθ1
      have hm₀_le_F : m₀ ≤ F.card := by
        have hm₀_le_Fr : (m₀ : ℝ) ≤ (F.card : ℝ) := by
          have h1 : (m₀ : ℝ) ≤ (R.card : ℝ) * θ ^ 2 / 2646 := by
            rw [le_div_iff₀ (by norm_num)]
            have h2 := mul_le_mul_of_nonneg_right hR_lb (sq_nonneg θ)
            have hid : 2646 * (m₀ : ℝ) / θ ^ 2 * θ ^ 2 = (m₀ : ℝ) * 2646 := by
              field_simp [hθ0.ne']
            linarith
          exact h1.trans hFcard
        exact Nat.cast_le.mp hm₀_le_Fr
      let g : List (Fin f) := F.toList.take m₀
      have hg_len : g.length = m₀ := by
        rw [List.length_take_of_le]
        rwa [Finset.length_toList]
      have hg_nd : g.Nodup := (Finset.nodup_toList F).take
      have hg_mem_F : ∀ i ∈ g, i ∈ F := fun i hi ↦
        Finset.mem_toList.mp (List.mem_of_mem_take hi)
      have hg_sub_R : g.toFinset ⊆ R := fun i hi ↦
        hFR (hg_mem_F i (List.mem_toFinset.mp hi))
      refine ⟨R \ g.toFinset, acc ++ g, ?_, ?_, ?_, ?_, ?_⟩
      · refine List.nodup_append.mpr ⟨hacc_nd, hg_nd, fun i hi j hj hij ↦ ?_⟩
        subst hij
        exact hacc_disj i hi (hFR (hg_mem_F i hj))
      · intro i hi
        rw [List.mem_append] at hi
        rw [Finset.mem_sdiff]
        rintro ⟨hiR, hinot⟩
        rcases hi with hia | hig
        · exact hacc_disj i hia hiR
        · exact hinot (List.mem_toFinset.mpr hig)
      · have hcard_diff := Finset.card_sdiff_add_card_eq_card hg_sub_R
        have hg_card : g.toFinset.card = m₀ := (List.toFinset_card_of_nodup hg_nd).trans hg_len
        rw [List.length_append, hg_len]
        omega
      · rw [List.length_append, hg_len, Nat.succ_mul]
        omega
      · rcases (cutSeq P B acc).eq_empty_or_nonempty with hemp | hKne
        · left; rw [cutSeq_append, hemp, cutSeq_empty]
        · rcases hvol with hemp | hvol_le
          · exact absurd hemp hKne.ne_empty
          · right
            have hKb : Bornology.IsBounded (cutSeq P B acc) :=
              isBounded_closedBall.subset (cutSeq_subset P B acc)
            have hKc : Convex ℝ (cutSeq P B acc) :=
              convex_cutSeq P (convex_closedBall 0 1) isBounded_closedBall acc
            have hdrop := stage_volume_drop_of_length P hKne hKb hKc hn hε0 hε16 g hg_len
              (fun i _ ↦ hwidth i) (fun i hi ↦ hFang i (hg_mem_F i hi))
            rw [cutSeq_append]
            have hcast : ((s + 1 : ℕ) : ℝ) = (s : ℝ) + 1 := by push_cast; ring
            rw [hcast]
            linarith
  obtain ⟨R_S, acc_S, hacc_nd, hacc_disj, hcard_S, _, hvol_S⟩ := hstages S le_rfl
  have hemp_S : cutSeq P B acc_S = ∅ := by
    rcases hvol_S with hemp | hvol_le
    · exact hemp
    · have hS_gt : 27 * Metric.unitBallVolume 3 / (stageConst * ε ^ (3 / 2 : ℝ)) < (S : ℝ) := by
        simpa [S] using
          Nat.lt_floor_add_one (27 * Metric.unitBallVolume 3 / (stageConst * ε ^ (3 / 2 : ℝ)))
      have hstep_pos : 0 < stageConst * ε ^ (3 / 2 : ℝ) :=
        mul_pos stageConst_pos (Real.rpow_pos_of_pos hε0 _)
      have hprod_gt : 27 * Metric.unitBallVolume 3 < (S : ℝ) * (stageConst * ε ^ (3 / 2 : ℝ)) :=
        (div_lt_iff₀ hstep_pos).mp hS_gt
      have hneg : volume.real (Metric.cthickening 1 (cutSeq P B acc_S)) < 0 := by linarith
      exact absurd hneg (not_lt_of_ge measureReal_nonneg)
  let l : List (Fin f) := acc_S ++ R_S.toList
  have hl_len : l.length = f := by
    dsimp [l]
    rw [List.length_append, Finset.length_toList, hcard_S]
  have hl_nd : l.Nodup := by
    refine List.nodup_append.mpr ⟨hacc_nd, R_S.nodup_toList, fun i hi j hj hij ↦ ?_⟩
    subst hij
    exact hacc_disj i hi (Finset.mem_toList.mp hj)
  have hl_empty : cutSeq P B l = ∅ := by
    dsimp [l]
    rw [cutSeq_append, hemp_S, cutSeq_empty]
  exact permitsNonDissectiveCovering_of_cutSeq_empty P l hl_len hl_nd hl_empty

private lemma permitsNonDissectiveCovering_three_of_one_le {ε : ℝ} (hε1 : 1 ≤ ε) :
    let f : ℕ := Nat.floor (27 * Metric.unitBallVolume 3 / caseAConst) + 1
    ∀ P : Fin f → Plank (EuclideanSpace ℝ (Fin 3)), (∀ i, (P i).width = ε) →
      PermitsNonDissectiveCovering P (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  classical
  intro f P hwidth
  let B : Set (EuclideanSpace ℝ (Fin 3)) := Metric.closedBall 0 1
  let l : List (Fin f) := (Finset.univ : Finset (Fin f)).toList
  have hl_len : l.length = f := by rw [Finset.length_toList, Finset.card_fin]
  have hl_nd : l.Nodup := Finset.nodup_toList _
  have hsteps : ∀ k : ℕ, k ≤ f →
      cutSeq P B (l.take k) = ∅ ∨
        volume.real (Metric.cthickening 1 (cutSeq P B (l.take k))) ≤
          27 * Metric.unitBallVolume 3 - (k : ℝ) * caseAConst := by
    intro k
    induction k with
    | zero =>
      intro _
      right
      rw [List.take_zero, cutSeq_nil, Nat.cast_zero, zero_mul, sub_zero]
      exact volume_real_cthickening_unitBall3_le
    | succ k ih =>
      intro hk1
      have hk : k < f := hk1
      have hkl : k < l.length := Nat.lt_of_lt_of_eq hk hl_len.symm
      rcases ih hk.le with hemp | hvol_le
      · left
        rw [list_take_succ l hkl, cutSeq_append, hemp, cutSeq_empty]
      · have htake : l.take (k + 1) = l.take k ++ [l[k]'hkl] := list_take_succ l hkl
        rw [htake, cutSeq_append, cutSeq_cons, cutSeq_nil]
        let K_prev := cutSeq P B (l.take k)
        let i := l[k]'hkl
        let K_next := K_prev \ (upperSupportPlank K_prev (P i)).closedSet
        rcases K_prev.eq_empty_or_nonempty with hemp | hKne
        · left; dsimp only [K_prev] at hemp; rw [hemp, Set.empty_sdiff]
        · right
          have hKb : Bornology.IsBounded K_prev :=
            isBounded_closedBall.subset (cutSeq_subset P B _)
          have hsub : K_next ⊆ K_prev := Set.sdiff_subset
          have hdrop_hyp : K_next = ∅ ∨
              1 ≤ sSup ((fun x ↦ ⟪x, (P i).unitNormal⟫) '' K_prev) -
                sSup ((fun x ↦ ⟪x, (P i).unitNormal⟫) '' K_next) := by
            rcases K_next.eq_empty_or_nonempty with hemp_next | hne_next
            · exact Or.inl hemp_next
            · right
              have hle : sSup ((fun x ↦ ⟪x, (P i).unitNormal⟫) '' K_next) ≤
                  sSup ((fun x ↦ ⟪x, (P i).unitNormal⟫) '' K_prev) - ε := by
                refine csSup_le (hne_next.image _) ?_
                rintro _ ⟨x, hx, rfl⟩
                have hx' := hx
                dsimp only [K_next] at hx'
                rw [diff_upperSupportPlank_eq hKb (P i), hwidth i] at hx'
                exact hx'.2.le
              linarith
          have hcap := caseA_support_cap_drop hKne hKb hsub (P i).norm_unitNormal
            zero_le_one le_rfl hdrop_hyp
          rw [one_pow, mul_one] at hcap
          have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
          rw [hcast]
          linarith
  have hl_empty : cutSeq P B l = ∅ := by
    rcases hsteps f le_rfl with hemp | hvol_le
    · rwa [List.take_of_length_le hl_len.le] at hemp
    · have hf_gt : 27 * Metric.unitBallVolume 3 / caseAConst < (f : ℝ) := by
        simpa [f] using Nat.lt_floor_add_one (27 * Metric.unitBallVolume 3 / caseAConst)
      have hprod_gt : 27 * Metric.unitBallVolume 3 < (f : ℝ) * caseAConst :=
        (div_lt_iff₀ caseAConst_pos).mp hf_gt
      have hneg : volume.real (Metric.cthickening 1 (cutSeq P B (l.take f))) < 0 := by linarith
      exact absurd hneg (not_lt_of_ge measureReal_nonneg)
  exact permitsNonDissectiveCovering_of_cutSeq_empty P l hl_len hl_nd hl_empty

/-- Theorem 1 upper bound (`main.tex:115`, Section 3 `main.tex:185-316`): there exists a positive
constant `C` such that for all `0 < ε ≤ 1`,
`(nonDissectiveCoverNum 3 ε : ℝ) ≤ C * ε ^ (-(7 / 4 : ℝ))`. -/
theorem upperBound_theorem1 :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      (nonDissectiveCoverNum 3 ε : ℝ) ≤ C * ε ^ (-(7 / 4 : ℝ)) := by
  let C₀ : ℝ := 5 * (27 * Metric.unitBallVolume 3 / stageConst + 1) + 13230 + 1
  have hC₀_pos : 0 < C₀ := by
    have := (Metric.unitBallVolume_pos 3).le
    have := stageConst_pos.le
    dsimp [C₀]; positivity
  obtain ⟨C_G, hCG_pos, hCG⟩ := nonDissectiveCoverNum_le_groemer (d := 3) (by norm_num)
  refine ⟨max (C₀ + 1) (2 * C_G), lt_of_lt_of_le (by linarith) (le_max_left _ _),
    fun ε hε0 hε1 ↦ ?_⟩
  by_cases hε16 : ε ≤ 1 / 16
  · let f : ℕ := Nat.ceil (C₀ * ε ^ (-(7 / 4 : ℝ)))
    have hmem := permitsNonDissectiveCovering_three_small hε0 hε16
    have hle : nonDissectiveCoverNum 3 ε ≤ f := by
      rw [nonDissectiveCoverNum_def]
      exact Nat.sInf_le hmem
    have h74_ge1 : 1 ≤ ε ^ (-(7 / 4 : ℝ)) := by
      rw [Real.rpow_neg hε0.le]
      exact (one_le_inv₀ (Real.rpow_pos_of_pos hε0 _)).mpr
        (Real.rpow_le_one hε0.le hε1 (by norm_num))
    have hf_lt : (f : ℝ) < C₀ * ε ^ (-(7 / 4 : ℝ)) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hf_le : (f : ℝ) ≤ (C₀ + 1) * ε ^ (-(7 / 4 : ℝ)) := by nlinarith
    have hle_r : (nonDissectiveCoverNum 3 ε : ℝ) ≤ (f : ℝ) := by exact_mod_cast hle
    exact hle_r.trans (hf_le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg hε0.le _)))
  · push Not at hε16
    have hG := hCG ε hε0 hε1
    have hnorm_exp : -((((3 : ℕ) : ℝ) + 1) / 2) = -(2 : ℝ) := by norm_num
    rw [hnorm_exp] at hG
    have h14_le : ε ^ (-(1 / 4 : ℝ)) ≤ 2 := by
      rw [Real.rpow_neg hε0.le]
      have h16_pow : (1 / 16 : ℝ) ^ (1 / 4 : ℝ) = 1 / 2 := by
        have h16 : (1 / 16 : ℝ) = (1 / 2 : ℝ) ^ (4 : ℝ) := by
          rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
        rw [h16, ← Real.rpow_mul (by norm_num), show (4 : ℝ) * (1 / 4 : ℝ) = 1 by norm_num,
          Real.rpow_one]
      have hgt : 1 / 2 ≤ ε ^ (1 / 4 : ℝ) :=
        h16_pow ▸ Real.rpow_le_rpow (by norm_num) hε16.le (by norm_num)
      have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hgt
      linarith
    have hsplit : ε ^ (-(2 : ℝ)) = ε ^ (-(1 / 4 : ℝ)) * ε ^ (-(7 / 4 : ℝ)) := by
      rw [← Real.rpow_add hε0]; congr 1; norm_num
    have hbound : C_G * ε ^ (-(2 : ℝ)) ≤ (2 * C_G) * ε ^ (-(7 / 4 : ℝ)) := by
      rw [hsplit]
      calc C_G * (ε ^ (-(1 / 4 : ℝ)) * ε ^ (-(7 / 4 : ℝ)))
          = (C_G * ε ^ (-(1 / 4 : ℝ))) * ε ^ (-(7 / 4 : ℝ)) := by ring
        _ ≤ (C_G * 2) * ε ^ (-(7 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h14_le hCG_pos.le)
              (Real.rpow_nonneg hε0.le _)
        _ = (2 * C_G) * ε ^ (-(7 / 4 : ℝ)) := by ring
    exact hG.trans (hbound.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg hε0.le _)))

/-- All-`ε > 0` extension of the Theorem 1 upper bound: there exists `C > 0` such that for every
`ε > 0`, `(nonDissectiveCoverNum 3 ε : ℝ) ≤ C * max 1 (ε ^ (-(7 / 4 : ℝ)))`. -/
theorem nonDissectiveCoverNum_three_le_max :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε →
      (nonDissectiveCoverNum 3 ε : ℝ) ≤ C * max 1 (ε ^ (-(7 / 4 : ℝ))) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := upperBound_theorem1
  let f₁ : ℕ := Nat.floor (27 * Metric.unitBallVolume 3 / caseAConst) + 1
  refine ⟨max C₁ (f₁ : ℝ), lt_of_lt_of_le hC₁_pos (le_max_left _ _), fun ε hε0 ↦ ?_⟩
  by_cases hε1 : ε ≤ 1
  · exact (hC₁ ε hε0 hε1).trans
      (mul_le_mul (le_max_left _ _) (le_max_right _ _) (Real.rpow_nonneg hε0.le _)
        (le_trans hC₁_pos.le (le_max_left _ _)))
  · push Not at hε1
    have hmem := permitsNonDissectiveCovering_three_of_one_le hε1.le
    have hle : nonDissectiveCoverNum 3 ε ≤ f₁ := by
      rw [nonDissectiveCoverNum_def]
      exact Nat.sInf_le hmem
    have hle_r : (nonDissectiveCoverNum 3 ε : ℝ) ≤ (f₁ : ℝ) := by exact_mod_cast hle
    exact hle_r.trans ((le_max_right C₁ (f₁ : ℝ)).trans
      (le_mul_of_one_le_right (le_trans hC₁_pos.le (le_max_left _ _)) (le_max_left _ _)))

end Papers.arxiv_2511_20047
