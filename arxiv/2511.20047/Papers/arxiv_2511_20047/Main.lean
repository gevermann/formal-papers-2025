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

public import Papers.arxiv_2511_20047.LowerBound
public import Papers.arxiv_2511_20047.Planar
public import Papers.arxiv_2511_20047.UpperBound

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Main Theorems for `arXiv:2511.20047` ("Non-dissective coverings by planks")

Master entry module assembling every main result of Andrey Kupavskii and János Pach,
"Non-dissective coverings by planks" (`arXiv:2511.20047`), proved unconditionally from standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* `Papers.«arxiv-2511.20047».eq_one_bounds`: Equation `(\ref{EQ})` (`main.tex:110`), establishing
  `c_d * ε⁻¹ ≤ f(d, ε) ≤ C_d * ε^(-(d + 1) / 2)` for every dimension `d ≥ 3` and `0 < ε ≤ 1`.
* `Papers.«arxiv-2511.20047».thm1` and `Papers.«arxiv-2511.20047».thm1_all_pos`: Theorem 1
  (`thm1`, `main.tex:115`), proving `c * ε^(-4 / 3) ≤ f(3, ε) ≤ C * ε^(-7 / 4)` for `0 < ε ≤ 1`
  (and `max 1 (ε^(-7 / 4))` for all `ε > 0`).
* `Papers.«arxiv-2511.20047».not_nonDissective_makaiPach_three`: refutation of the non-dissective
  analogue of the Makai–Pach Conjecture 1 (`conj1`) in `ℝ^3` (`main.tex:117`).
* `Papers.«arxiv-2511.20047».nonDissectiveCoverNum_three_le_of_three_le` and
  `Papers.«arxiv-2511.20047».lowerBound_highDim`: Section 4 Remark 1 (`main.tex:319`), showing
  `f(3, ε) ≤ f(d, ε)` and hence `c * ε^(-4 / 3) ≤ f(d, ε)` for all `d ≥ 3` and `ε > 0`.
* `Papers.«arxiv-2511.20047».planar_asymptotic_and_makaiPach` and
  `Papers.«arxiv-2511.20047».nonDissectiveCoverNum_three_one_bounds`: planar (`d = 2`) summary
  and concrete non-vacuity bounds at `ε = 1`.
-/

public section

open Convex Convex.Plank Metric Real Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2511_20047

/-! ### 1. Groemer–Tarski Equation `(EQ)` and Theorem 1 -/

/-- Equation `(\ref{EQ})` (`main.tex:110`): for every dimension `d ≥ 3`, there exist `c, C > 0`
such that for all `0 < ε ≤ 1`,
`c * ε⁻¹ ≤ (nonDissectiveCoverNum d ε : ℝ) ≤ C * ε ^ (-(((d : ℝ) + 1) / 2))`. -/
theorem eq_one_bounds {d : ℕ} (hd : 3 ≤ d) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      c * ε⁻¹ ≤ (nonDissectiveCoverNum d ε : ℝ) ∧
        (nonDissectiveCoverNum d ε : ℝ) ≤ C * ε ^ (-(((d : ℝ) + 1) / 2)) := by
  obtain ⟨C, hC, hCG⟩ := nonDissectiveCoverNum_le_groemer (d := d) (by omega)
  refine ⟨2, C, two_pos, hC, fun ε hε0 hε1 ↦ ⟨?_, hCG ε hε0 hε1⟩⟩
  simpa [div_eq_mul_inv] using two_div_le_nonDissectiveCoverNum (d := d) (by omega) hε0

/-- Theorem 1 (`thm1`, `main.tex:115`): there exist constants `c, C > 0` such that for all
`0 < ε ≤ 1`,
`c * ε ^ (-(4 / 3 : ℝ)) ≤ (nonDissectiveCoverNum 3 ε : ℝ) ≤ C * ε ^ (-(7 / 4 : ℝ))`. -/
theorem thm1 :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      c * ε ^ (-(4 / 3 : ℝ)) ≤ (nonDissectiveCoverNum 3 ε : ℝ) ∧
        (nonDissectiveCoverNum 3 ε : ℝ) ≤ C * ε ^ (-(7 / 4 : ℝ)) := by
  obtain ⟨c, hc, hlb⟩ := lowerBound_theorem1
  obtain ⟨C, hC, hub⟩ := upperBound_theorem1
  exact ⟨c, C, hc, hC, fun ε hε0 hε1 ↦ ⟨hlb ε hε0, hub ε hε0 hε1⟩⟩

/-- All-`ε > 0` version of Theorem 1: for all `ε > 0`,
`c * ε ^ (-(4 / 3 : ℝ)) ≤ (nonDissectiveCoverNum 3 ε : ℝ) ≤ C * max 1 (ε ^ (-(7 / 4 : ℝ)))`. -/
theorem thm1_all_pos :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ ε : ℝ, 0 < ε →
      c * ε ^ (-(4 / 3 : ℝ)) ≤ (nonDissectiveCoverNum 3 ε : ℝ) ∧
        (nonDissectiveCoverNum 3 ε : ℝ) ≤ C * max 1 (ε ^ (-(7 / 4 : ℝ))) := by
  obtain ⟨c, hc, hlb⟩ := lowerBound_theorem1
  obtain ⟨C, hC, hub⟩ := nonDissectiveCoverNum_three_le_max
  exact ⟨c, C, hc, hC, fun ε hε0 ↦ ⟨hlb ε hε0, hub ε hε0⟩⟩

/-! ### 2. Disproof of the Non-Dissective Makai–Pach Analogue in `ℝ^3` -/

/-- Refutation of the non-dissective analogue of Conjecture 1 (`conj1`, `main.tex:117`): no
constant `C > 0` suffices for `C / ε` planks of width `ε` to guarantee a non-dissective
translative covering of the unit ball in `ℝ^3`. -/
theorem not_nonDissective_makaiPach_three :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ n : ℕ, 1 ≤ n → C * ε⁻¹ ≤ (n : ℝ) →
      ∀ P : Fin n → Plank (EuclideanSpace ℝ (Fin 3)), (∀ i, (P i).width = ε) →
        PermitsNonDissectiveCovering P
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  rintro ⟨C, hC_pos, hC⟩
  obtain ⟨c, hc_pos, hlb⟩ := lowerBound_theorem1
  let r : ℝ := min (1 / 2) (c / (2 * (C + 2)))
  have hr_pos : 0 < r := lt_min (by norm_num) (div_pos hc_pos (by linarith))
  have hr_half : r ≤ 1 / 2 := min_le_left _ _
  have hr_c : r ≤ c / (2 * (C + 2)) := min_le_right _ _
  let ε : ℝ := r ^ 3
  have hε_pos : 0 < ε := pow_pos hr_pos 3
  have hε_le1 : ε ≤ 1 := by
    have hpow := pow_le_pow_left₀ hr_pos.le hr_half 3
    linarith [show (1 / 2 : ℝ) ^ 3 ≤ 1 by norm_num]
  let n : ℕ := Nat.ceil (C * ε⁻¹) + 1
  have hn_pos : 1 ≤ n := Nat.le_add_left 1 _
  have hn_ge : C * ε⁻¹ ≤ (n : ℝ) := by
    have hle := Nat.le_ceil (C * ε⁻¹)
    dsimp [n]
    push_cast
    linarith
  have hmem :
      ∀ P : Fin n → Plank (EuclideanSpace ℝ (Fin 3)), (∀ i, (P i).width = ε) →
        PermitsNonDissectiveCovering P
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    hC ε hε_pos n hn_pos hn_ge
  have hle_n : nonDissectiveCoverNum 3 ε ≤ n := by
    rw [nonDissectiveCoverNum_def]
    exact Nat.sInf_le hmem
  have hinv_ge1 : 1 ≤ ε⁻¹ := (one_le_inv₀ hε_pos).mpr hε_le1
  have hn_lt : (n : ℝ) < (C + 2) * ε⁻¹ := by
    have hceil := Nat.ceil_lt_add_one (mul_nonneg hC_pos.le (inv_nonneg.mpr hε_pos.le))
    have hcast : (n : ℝ) < C * ε⁻¹ + 2 := by
      dsimp [n]
      push_cast
      linarith
    nlinarith
  have hchain : c * ε ^ (-(4 / 3 : ℝ)) < (C + 2) * ε⁻¹ :=
    (hlb ε hε_pos).trans_lt ((Nat.cast_le.mpr hle_n).trans_lt hn_lt)
  have hmul_lt : c * ε ^ (-(4 / 3 : ℝ)) * ε < (C + 2) * ε⁻¹ * ε :=
    mul_lt_mul_of_pos_right hchain hε_pos
  have hpow_13 : ε ^ (-(4 / 3 : ℝ)) * ε = ε ^ (-(1 / 3 : ℝ)) := by
    conv_lhs => arg 2; rw [← Real.rpow_one ε]
    rw [← Real.rpow_add hε_pos]
    congr 1
    norm_num
  have hr_inv : ε ^ (-(1 / 3 : ℝ)) = r⁻¹ := by
    dsimp only [ε]
    rw [← Real.rpow_natCast r 3, ← Real.rpow_mul hr_pos.le,
      show ((3 : ℕ) : ℝ) * -(1 / 3 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  have hcr_lt : c * r⁻¹ < C + 2 := by
    rw [mul_assoc, hpow_13, hr_inv] at hmul_lt
    rwa [mul_assoc, inv_mul_cancel₀ hε_pos.ne', mul_one] at hmul_lt
  have hcr_ge : 2 * (C + 2) ≤ c * r⁻¹ := by
    have hmul : r * (2 * (C + 2)) ≤ c := (le_div_iff₀ (by linarith)).mp hr_c
    rw [le_mul_inv_iff₀ hr_pos]
    linarith
  linarith

/-! ### 3. High-Dimensional Section Lower Bound (Remark 1, `main.tex:319`) -/

private noncomputable def lift3 (d : ℕ) :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun x := (EuclideanSpace.equiv (Fin d) ℝ).symm
    (fun j ↦ if hj : j.1 < 3 then x ⟨j.1, hj⟩ else 0)
  map_add' x y := by
    ext j
    simp only [PiLp.add_apply]
    change (if hj : j.1 < 3 then (x + y) ⟨j.1, hj⟩ else 0) =
      (if hj : j.1 < 3 then x ⟨j.1, hj⟩ else 0) +
        (if hj : j.1 < 3 then y ⟨j.1, hj⟩ else 0)
    split_ifs <;> simp
  map_smul' r x := by
    ext j
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    change (if hj : j.1 < 3 then (r • x) ⟨j.1, hj⟩ else 0) =
      r * (if hj : j.1 < 3 then x ⟨j.1, hj⟩ else 0)
    split_ifs <;> simp

private noncomputable def proj3 {d : ℕ} (hd : 3 ≤ d) :
    EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun y := (EuclideanSpace.equiv (Fin 3) ℝ).symm
    (fun k ↦ y ⟨k.1, Nat.lt_of_lt_of_le k.isLt hd⟩)
  map_add' _ _ := by ext k; rfl
  map_smul' _ _ := by ext k; rfl

private lemma lift3_apply_lt {d : ℕ} (x : EuclideanSpace ℝ (Fin 3)) {j : Fin d} (hj : j.1 < 3) :
    lift3 d x j = x ⟨j.1, hj⟩ := by
  change (if h : j.1 < 3 then x ⟨j.1, h⟩ else 0) = x ⟨j.1, hj⟩
  simp [hj]

private lemma lift3_apply_ge {d : ℕ} (x : EuclideanSpace ℝ (Fin 3)) {j : Fin d} (hj : 3 ≤ j.1) :
    lift3 d x j = 0 := by
  change (if h : j.1 < 3 then x ⟨j.1, h⟩ else 0) = 0
  simp [not_lt_of_ge hj]

private lemma proj3_lift3 {d : ℕ} (hd : 3 ≤ d) (x : EuclideanSpace ℝ (Fin 3)) :
    proj3 hd (lift3 d x) = x := by
  ext k
  change lift3 d x ⟨k.1, Nat.lt_of_lt_of_le k.isLt hd⟩ = x k
  rw [lift3_apply_lt (j := ⟨k.1, Nat.lt_of_lt_of_le k.isLt hd⟩) x k.isLt]

private lemma sum_fin_eq_sum_three {d : ℕ} (hd : 3 ≤ d) (g : Fin d → ℝ)
    (hg : ∀ j : Fin d, 3 ≤ j.1 → g j = 0) :
    ∑ j : Fin d, g j = ∑ k : Fin 3, g ⟨k.1, Nat.lt_of_lt_of_le k.isLt hd⟩ := by
  let emb : Fin 3 ↪ Fin d :=
    ⟨fun k ↦ ⟨k.1, Nat.lt_of_lt_of_le k.isLt hd⟩, fun a b h ↦ Fin.ext (Fin.mk.inj h)⟩
  have hmap : ∑ k : Fin 3, g ⟨k.1, Nat.lt_of_lt_of_le k.isLt hd⟩ =
      ∑ j ∈ Finset.univ.map emb, g j := (Finset.sum_map Finset.univ emb g).symm
  rw [hmap]
  refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_).symm
  by_contra hj0
  have hj3 : j.1 < 3 := lt_of_not_ge fun hge ↦ hj0 (hg j hge)
  exact hj (Finset.mem_map.mpr ⟨⟨j.1, hj3⟩, Finset.mem_univ _, rfl⟩)

private lemma inner_lift3_right {d : ℕ} (hd : 3 ≤ d)
    (y : EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin 3)) :
    ⟪y, lift3 d x⟫ = ⟪proj3 hd y, x⟫ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  have heq := sum_fin_eq_sum_three hd (fun j ↦ (lift3 d x j) * y j) fun j hj ↦ by
    rw [lift3_apply_ge x hj, zero_mul]
  simpa [RCLike.inner_apply, proj3, lift3_apply_lt] using heq

private lemma norm_lift3 {d : ℕ} (hd : 3 ≤ d) (x : EuclideanSpace ℝ (Fin 3)) :
    ‖lift3 d x‖ = ‖x‖ := by
  have hsq : ‖lift3 d x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      inner_lift3_right hd, proj3_lift3]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- High-dimensional section monotonicity (`main.tex:319`, Remark 1): for every `d ≥ 3` and
`ε > 0`, `nonDissectiveCoverNum 3 ε ≤ nonDissectiveCoverNum d ε`. -/
theorem nonDissectiveCoverNum_three_le_of_three_le {d : ℕ} (hd : 3 ≤ d)
    {ε : ℝ} (hε : 0 < ε) :
    nonDissectiveCoverNum 3 ε ≤ nonDissectiveCoverNum d ε := by
  let f : ℕ := nonDissectiveCoverNum d ε
  rw [nonDissectiveCoverNum_def]
  refine Nat.sInf_le fun P hwidth ↦ ?_
  let P' : Fin f → Plank (EuclideanSpace ℝ (Fin d)) := fun i ↦
    Plank.ofUnitNormal (lift3 d (P i).unitNormal)
      (by rw [norm_lift3 hd, (P i).norm_unitNormal]) ε hε (P i).shift
  have hcov' : PermitsNonDissectiveCovering P'
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    nonDissectiveCoverNum_mem (d := d) (by omega) hε P' fun i ↦
      width_ofUnitNormal _ _ _ _ _
  rw [permitsNonDissectiveCovering_iff] at hcov'
  rcases hcov' with ⟨c', hc'⟩
  rw [isNonDissectiveCovering_iff] at hc'
  rcases hc' with ⟨σ, hconn', hcover'⟩
  let B3 : Set (EuclideanSpace ℝ (Fin 3)) := Metric.closedBall 0 1
  let Bd : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 1
  let c : Fin f → EuclideanSpace ℝ (Fin 3) := fun i ↦ proj3 hd (c' i)
  have hmem_plank : ∀ (i : Fin f) (x : EuclideanSpace ℝ (Fin 3)),
      lift3 d x ∈ ((P' i).translate (c' i)).closedSet ↔
        x ∈ ((P i).translate (c i)).closedSet := fun i x ↦ by
    rw [mem_closedSet_iff, mem_closedSet_iff, unitNormal_translate, shift_translate,
      width_translate, unitNormal_translate, shift_translate, width_translate]
    simp only [P', c, unitNormal_ofUnitNormal, shift_ofUnitNormal, width_ofUnitNormal,
      hwidth i]
    rw [inner_lift3_right hd, inner_lift3_right hd, proj3_lift3 hd]
  have hconv_d : ∀ k : ℕ, k ≤ f →
      Convex ℝ (Bd \ ⋃ r : {r : Fin f // r.1 < k},
        ((P' (σ r)).translate (c' (σ r))).closedSet) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hemp : (⋃ r : {r : Fin f // r.1 < 0},
          ((P' (σ r)).translate (c' (σ r))).closedSet) = ∅ := by
        ext y
        simp only [Set.mem_iUnion, Set.mem_empty_iff_false, iff_false, not_exists]
        intro ⟨r, hr⟩
        omega
      rw [hemp, Set.sdiff_empty]
      exact convex_closedBall 0 1
    | succ k ih =>
      intro hk1
      have hk : k < f := hk1
      let S_k : Set (EuclideanSpace ℝ (Fin d)) :=
        Bd \ ⋃ r : {r : Fin f // r.1 < k}, ((P' (σ r)).translate (c' (σ r))).closedSet
      have hS_step : Bd \ ⋃ r : {r : Fin f // r.1 < k + 1},
            ((P' (σ r)).translate (c' (σ r))).closedSet =
          S_k \ ((P' (σ ⟨k, hk⟩)).translate (c' (σ ⟨k, hk⟩))).closedSet := by
        ext y
        simp only [S_k, Set.mem_sdiff, Set.mem_iUnion, not_exists]
        constructor
        · rintro ⟨hyB, hnot⟩
          refine ⟨⟨hyB, fun ⟨r, hr⟩ ↦ hnot ⟨r, Nat.lt_succ_of_lt hr⟩⟩,
            hnot ⟨⟨k, hk⟩, Nat.lt_succ_self k⟩⟩
        · rintro ⟨⟨hyB, hnot1⟩, hnot2⟩
          refine ⟨hyB, fun ⟨r, hr⟩ ↦ ?_⟩
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hr) with hlt | heq
          · exact hnot1 ⟨r, hlt⟩
          · have hr' : r = ⟨k, hk⟩ := Fin.ext heq
            subst hr'
            exact hnot2
      have hconn_k : IsPreconnected
          (S_k \ ((P' (σ ⟨k, hk⟩)).translate (c' (σ ⟨k, hk⟩))).closedSet) := by
        rw [← hS_step]
        convert hconn' ⟨k, hk⟩ using 2
        ext y
        simp only [Set.mem_iUnion]
        constructor <;> rintro ⟨⟨r, hr⟩, hy⟩
        · exact ⟨⟨r, Fin.le_def.mpr (Nat.lt_succ_iff.mp hr)⟩, hy⟩
        · exact ⟨⟨r, Nat.lt_succ_iff.mpr (Fin.le_def.mp hr)⟩, hy⟩
      rw [hS_step]
      exact convex_diff_closedSet_of_isPreconnected (ih hk.le) _ hconn_k
  rw [permitsNonDissectiveCovering_iff]
  refine ⟨c, ?_⟩
  rw [isNonDissectiveCovering_iff]
  refine ⟨σ, fun j ↦ ?_, fun x hx ↦ ?_⟩
  · have hpre : B3 \ ⋃ i : {k : Fin f // k ≤ j}, ((P (σ i)).translate (c (σ i))).closedSet =
        (lift3 d) ⁻¹' (Bd \ ⋃ r : {r : Fin f // r.1 < j.1 + 1},
          ((P' (σ r)).translate (c' (σ r))).closedSet) := by
      ext x
      simp only [B3, Bd, Set.mem_preimage, Set.mem_sdiff, Set.mem_iUnion, not_exists,
        Metric.mem_closedBall, dist_zero_right, norm_lift3 hd]
      constructor
      · rintro ⟨hxB, hnot⟩
        refine ⟨hxB, fun ⟨r, hr⟩ hxr ↦ ?_⟩
        rw [hmem_plank] at hxr
        exact hnot ⟨r, Fin.le_def.mpr (Nat.lt_succ_iff.mp hr)⟩ hxr
      · rintro ⟨hxB, hnot⟩
        refine ⟨hxB, fun ⟨r, hr⟩ hxr ↦ ?_⟩
        rw [← hmem_plank] at hxr
        exact hnot ⟨r, Nat.lt_succ_iff.mpr (Fin.le_def.mp hr)⟩ hxr
    rw [hpre]
    exact ((hconv_d (j.1 + 1) j.isLt).linear_preimage (lift3 d)).isPreconnected
  · have hxd : lift3 d x ∈ Bd := by
      simpa [B3, Bd, Metric.mem_closedBall, dist_zero_right, norm_lift3 hd] using hx
    rcases Set.mem_iUnion.mp (hcover' hxd) with ⟨i, hi⟩
    exact Set.mem_iUnion.mpr ⟨i, (hmem_plank i x).mp hi⟩

/-- High-dimensional lower bound (`main.tex:319`, Remark 1): the `Ω(ε ^ (-4 / 3))` lower bound
persists for all dimensions `d ≥ 3`. -/
theorem lowerBound_highDim :
    ∃ c > 0, ∀ d : ℕ, 3 ≤ d → ∀ ε : ℝ, 0 < ε →
      c * ε ^ (-(4 / 3 : ℝ)) ≤ (nonDissectiveCoverNum d ε : ℝ) := by
  obtain ⟨c, hc, hlb⟩ := lowerBound_theorem1
  refine ⟨c, hc, fun d hd ε hε ↦ (hlb ε hε).trans ?_⟩
  exact_mod_cast nonDissectiveCoverNum_three_le_of_three_le hd hε

/-! ### 4. Planar Summary and Non-Vacuity Witnesses -/

/-- Planar (`d = 2`) summary combining `f(2, ε) = Θ(1 / ε)` (`main.tex:108`) with the Makai–Pach
(1983) theorem in `ℝ^2` (`main.tex:86`). -/
theorem planar_asymptotic_and_makaiPach :
    (∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      2 / ε ≤ (nonDissectiveCoverNum 2 ε : ℝ) ∧
        (nonDissectiveCoverNum 2 ε : ℝ) ≤ 7 / ε) ∧
      Convex.MakaiPachPlankConjectureAt 2 :=
  ⟨fun _ hε0 hε1 ↦ nonDissectiveCoverNum_two_theta hε0 hε1, makaiPachPlankConjectureAt_two⟩

/-- Concrete non-vacuity witness at `d = 3, ε = 1`: `2 ≤ nonDissectiveCoverNum 3 1` (hence strictly
positive) and bounded above by `thm1`. -/
theorem nonDissectiveCoverNum_three_one_bounds :
    2 ≤ nonDissectiveCoverNum 3 1 ∧
      ∃ C : ℝ, 0 < C ∧ (nonDissectiveCoverNum 3 1 : ℝ) ≤ C := by
  refine ⟨?_, ?_⟩
  · have h := two_div_le_nonDissectiveCoverNum (d := 3) (by norm_num) (ε := 1) one_pos
    rw [div_one] at h
    exact_mod_cast h
  · obtain ⟨_, C, _, hC, h⟩ := thm1
    exact ⟨C, hC, by simpa using (h 1 one_pos le_rfl).2⟩

end Papers.arxiv_2511_20047
