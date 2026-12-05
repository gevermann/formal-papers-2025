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

public import Papers.arxiv_2511_20047.Defs

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Planar Non-Dissective Plank Coverings and the Makai–Pach Theorem ($d = 2$)

This module formalizes the planar ($d = 2$) non-dissective plank covering bound
$f(2, \varepsilon) = \Theta(1/\varepsilon)$ and the Makai–Pach (1983) theorem in dimension $2$,
proved unconditionally from standard Lean axioms:

* `Papers.«arxiv-2511.20047».permitsNonDissectiveCovering_two_of_mul_ge_six`: any `f` planks of
  equal width `ε` in `EuclideanSpace ℝ (Fin 2)` with `6 ≤ f * ε` permit a non-dissective covering
  of the closed unit disk `Metric.closedBall 0 1` by sorting upper-semicircle unit normals by polar
  angle `θ ∈ [0, π]` and cutting sequentially with `upperSupportPlank`.
* `Papers.«arxiv-2511.20047».nonDissectiveCoverNum_two_le`:
  `(nonDissectiveCoverNum 2 ε : ℝ) ≤ 6 * ε⁻¹ + 1` for all `ε > 0`.
* `Papers.«arxiv-2511.20047».nonDissectiveCoverNum_two_le_seven_div`:
  `(nonDissectiveCoverNum 2 ε : ℝ) ≤ 7 * ε⁻¹` for `0 < ε ≤ 1`.
* `Papers.«arxiv-2511.20047».nonDissectiveCoverNum_two_theta`:
  `2 / ε ≤ (nonDissectiveCoverNum 2 ε : ℝ) ≤ 7 / ε` for `0 < ε ≤ 1`, establishing
  $f(2, \varepsilon) = \Theta(1/\varepsilon)$.
* `Papers.«arxiv-2511.20047».makaiPachPlankConjectureAt_two`:
  `Convex.MakaiPachPlankConjectureAt 2` with constant `C = 7`.
-/

public section

open Convex Convex.Plank Metric Real Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2511_20047

private lemma norm_sub_le_sub_of_cos_sin {u v : EuclideanSpace ℝ (Fin 2)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) {a b : ℝ} (hab : a ≤ b)
    (hu0 : u 0 = Real.cos a) (hu1 : u 1 = Real.sin a)
    (hv0 : v 0 = Real.cos b) (hv1 : v 1 = Real.sin b) :
    ‖v - u‖ ≤ b - a := by
  have hinner : ⟪v, u⟫ = Real.cos (b - a) := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial, hu0, hu1, hv0, hv1]
    rw [Real.cos_sub b a]
    ring
  have hcos_sub : 1 - Real.cos (b - a) = 2 * Real.sin ((b - a) / 2) ^ 2 := by
    have h2 := Real.cos_two_mul ((b - a) / 2)
    have hsq := Real.sin_sq_add_cos_sq ((b - a) / 2)
    rw [show 2 * ((b - a) / 2) = b - a by ring] at h2
    linarith
  have hnorm_sq : ‖v - u‖ ^ 2 = 4 * Real.sin ((b - a) / 2) ^ 2 := by
    rw [norm_sub_sq_real v u, hv, hu, one_pow, hinner]
    linarith
  have hsin_abs : |Real.sin ((b - a) / 2)| ≤ |(b - a) / 2| :=
    Real.abs_sin_le_abs
  have hsin_sq : Real.sin ((b - a) / 2) ^ 2 ≤ ((b - a) / 2) ^ 2 := by
    rw [← sq_abs (Real.sin ((b - a) / 2)), ← sq_abs ((b - a) / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) hsin_abs 2
  have hsq_le : ‖v - u‖ ^ 2 ≤ (b - a) ^ 2 := by
    rw [hnorm_sq]
    nlinarith
  exact (sq_le_sq₀ (norm_nonneg (v - u)) (sub_nonneg.mpr hab)).mp hsq_le

private lemma convex_inner_lt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : E) (c : ℝ) : Convex ℝ {x : E | ⟪x, u⟫ < c} := by
  intro x hx y hy a b ha hb hab
  change ⟪x, u⟫ < c at hx
  change ⟪y, u⟫ < c at hy
  change ⟪a • x + b • y, u⟫ < c
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1
    linarith
  · have h1 := mul_lt_mul_of_pos_left hx ha_pos
    have h2 := mul_le_mul_of_nonneg_left hy.le hb
    linarith [show a * c + b * c = c by linear_combination c * hab]

private lemma upperSemicircle_eq_cos_sin {u : EuclideanSpace ℝ (Fin 2)}
    (hu : ‖u‖ = 1) (hu1 : 0 ≤ u 1) :
    let θ := Real.arccos (u 0)
    0 ≤ θ ∧ θ ≤ Real.pi ∧ u 0 = Real.cos θ ∧ u 1 = Real.sin θ := by
  have hu_sq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have h2 := congrArg (· ^ 2) hu
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h2
    simpa [Real.norm_eq_abs, sq_abs] using h2
  have hu0_sq : u 0 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (u 1)]
  have hu0_abs : |u 0| ≤ 1 := (sq_le_one_iff_abs_le_one (u 0)).mp hu0_sq
  rcases abs_le.mp hu0_abs with ⟨hlo, hhi⟩
  refine ⟨Real.arccos_nonneg _, Real.arccos_le_pi _, ?_, ?_⟩
  · exact (Real.cos_arccos hlo hhi).symm
  · rw [Real.sin_arccos, show 1 - u 0 ^ 2 = u 1 ^ 2 by linarith, Real.sqrt_sq hu1]

/-- Any `f` planks of equal width `ε` in `EuclideanSpace ℝ (Fin 2)` with `6 ≤ f * ε` permit a
non-dissective covering of the closed unit disk `Metric.closedBall 0 1`. -/
theorem permitsNonDissectiveCovering_two_of_mul_ge_six {f : ℕ} {ε : ℝ}
    (hf : 6 ≤ (f : ℝ) * ε) (P : Fin f → Plank (EuclideanSpace ℝ (Fin 2)))
    (hwidth : ∀ i, (P i).width = ε) :
    PermitsNonDissectiveCovering P (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  classical
  have hf_pos : 0 < f := by
    by_contra h0
    have hfz : f = 0 := Nat.eq_zero_of_not_pos h0
    subst hfz
    norm_num at hf
  let E := EuclideanSpace ℝ (Fin 2)
  let B : Set E := Metric.closedBall 0 1
  let Q₀ : Fin f → Plank E := fun i ↦
    if (P i).unitNormal 1 < 0 then (P i).negNormal else P i
  have hQ₀_width : ∀ i, (Q₀ i).width = ε := fun i ↦ by
    dsimp [Q₀]
    split_ifs <;> simp [hwidth i]
  have hQ₀_u1 : ∀ i, 0 ≤ (Q₀ i).unitNormal 1 := fun i ↦ by
    dsimp [Q₀]
    split_ifs with hneg
    · rw [unitNormal_negNormal, PiLp.neg_apply]
      linarith
    · exact not_lt.mp hneg
  have hQ₀_closed :
      ∀ i (c : E), ((Q₀ i).translate c).closedSet = ((P i).translate c).closedSet :=
    fun i c ↦ by
      dsimp [Q₀]
      split_ifs
      · rw [closedSet_translate, closedSet_negNormal, ← closedSet_translate]
      · rfl
  let θ : Fin f → ℝ := fun i ↦ Real.arccos ((Q₀ i).unitNormal 0)
  let σ : Equiv.Perm (Fin f) := Tuple.sort θ
  have hθ_mono : Monotone (θ ∘ σ) := Tuple.monotone_sort θ
  let Q : Fin f → Plank E := fun j ↦ Q₀ (σ j)
  let K : ℕ → Set E := Nat.rec B fun k prev ↦
    if hk : k < f then prev \ (upperSupportPlank prev (Q ⟨k, hk⟩)).closedSet else prev
  let cQ : Fin f → E := fun j ↦ upperSupportVec (K j.1) (Q j)
  let c : Fin f → E := fun i ↦ cQ (σ.symm i)
  have hK_step : ∀ k (hk : k < f),
      K (k + 1) = K k \ (upperSupportPlank (K k) (Q ⟨k, hk⟩)).closedSet := by
    intro k hk
    dsimp only [K]
    split_ifs
    rfl
  have hK_mono : ∀ m n : ℕ, m ≤ n → K n ⊆ K m := by
    intro m n hmn
    induction hmn with
    | refl => exact Subset.rfl
    | @step n _ ih =>
      refine Subset.trans ?_ ih
      by_cases hn : n < f
      · rw [hK_step n hn]
        exact Set.sdiff_subset
      · dsimp only [K]
        split_ifs
        exact Subset.rfl
  have hK_sub : ∀ k, K k ⊆ B := fun k ↦ hK_mono 0 k (Nat.zero_le k)
  have hK_conv : ∀ k, Convex ℝ (K k) := fun k ↦ by
    induction k with
    | zero => exact convex_closedBall (0 : E) 1
    | succ k ih =>
      by_cases hk : k < f
      · rw [hK_step k hk]
        have hb : Bornology.IsBounded (K k) := isBounded_closedBall.subset (hK_sub k)
        rw [diff_upperSupportPlank_eq hb (Q ⟨k, hk⟩)]
        exact ih.inter (convex_inner_lt _ _)
      · dsimp only [K]
        split_ifs
        exact ih
  have hplank_eq : ∀ j : Fin f,
      ((P (σ j)).translate (c (σ j))).closedSet =
        (upperSupportPlank (K j.1) (Q j)).closedSet := fun j ↦ by
    have hc : c (σ j) = cQ j := by simp [c]
    rw [hc, ← hQ₀_closed (σ j) (cQ j), upperSupportPlank_def]
  have hK_eq : ∀ j : Fin f,
      B \ ⋃ i : {k : Fin f // k ≤ j}, ((P (σ i)).translate (c (σ i))).closedSet =
        K (j.1 + 1) := by
    intro j
    rcases j with ⟨j, hj⟩
    induction j with
    | zero =>
      rw [hK_step 0 hj]
      ext x
      simp only [Set.mem_sdiff, Set.mem_iUnion, not_exists]
      constructor
      · rintro ⟨hxB, hnot⟩
        refine ⟨hxB, ?_⟩
        rw [← hplank_eq ⟨0, hj⟩]
        exact hnot ⟨⟨0, hj⟩, le_rfl⟩
      · rintro ⟨hxB, hnot⟩
        refine ⟨hxB, fun ⟨i, hi⟩ hxi ↦ ?_⟩
        have hi0 : i = ⟨0, hj⟩ := Fin.ext (Nat.le_zero.mp hi)
        have hxi' : x ∈ ((P (σ ⟨0, hj⟩)).translate (c (σ ⟨0, hj⟩))).closedSet := by
          simpa [hi0] using hxi
        rw [hplank_eq ⟨0, hj⟩] at hxi'
        exact hnot hxi'
    | succ j ih =>
      have hj' : j < f := Nat.lt_of_succ_lt hj
      conv_rhs => rw [hK_step (j + 1) hj, ← ih hj']
      ext x
      simp only [Set.mem_sdiff, Set.mem_iUnion, not_exists]
      constructor
      · rintro ⟨hxB, hnot⟩
        refine ⟨⟨hxB, fun ⟨i, hi⟩ ↦ hnot ⟨i, Nat.le_succ_of_le hi⟩⟩, ?_⟩
        have hnot' := hnot ⟨⟨j + 1, hj⟩, le_rfl⟩
        change x ∉ ((P (σ ⟨j + 1, hj⟩)).translate (c (σ ⟨j + 1, hj⟩))).closedSet at hnot'
        rw [hplank_eq ⟨j + 1, hj⟩] at hnot'
        simpa [← ih hj'] using hnot'
      · rintro ⟨⟨hxB, hnot1⟩, hnot2⟩
        refine ⟨hxB, fun ⟨i, hi⟩ hxi ↦ ?_⟩
        rcases Nat.lt_or_eq_of_le hi with hlt | heq
        · exact hnot1 ⟨i, Nat.lt_succ_iff.mp hlt⟩ hxi
        · have hi' : i = ⟨j + 1, hj⟩ := Fin.ext heq
          have hxi' : x ∈ ((P (σ ⟨j + 1, hj⟩)).translate (c (σ ⟨j + 1, hj⟩))).closedSet := by
            simpa [hi'] using hxi
          rw [hplank_eq ⟨j + 1, hj⟩] at hxi'
          apply hnot2
          simpa [← ih hj'] using hxi'
  have hKf_empty : K f = ∅ := by
    refine Classical.byContradiction fun hne ↦ ?_
    obtain ⟨x, hxKf⟩ := Set.nonempty_iff_ne_empty.mpr hne
    have hKne : ∀ k ≤ f, (K k).Nonempty := fun k hk ↦ ⟨x, hK_mono k f hk hxKf⟩
    let u : Fin f → E := fun j ↦ (Q j).unitNormal
    let M : Fin f → ℝ := fun j ↦ sSup ((fun y : E ↦ ⟪y, u j⟫) '' K j.1)
    have hM_step : ∀ k (hk1 : k + 1 < f),
        let hk : k < f := Nat.lt_of_succ_lt hk1
        M ⟨k + 1, hk1⟩ ≤ M ⟨k, hk⟩ - ε + ‖u ⟨k + 1, hk1⟩ - u ⟨k, hk⟩‖ := by
      intro k hk1 hk
      have hne_next : (K (k + 1)).Nonempty := hKne (k + 1) hk1.le
      refine csSup_le (hne_next.image _) ?_
      rintro _ ⟨y, hy, rfl⟩
      have hy' := hy
      rw [hK_step k hk, diff_upperSupportPlank_eq (isBounded_closedBall.subset (hK_sub k))
        (Q ⟨k, hk⟩)] at hy'
      have hyB : y ∈ B := hK_sub k hy'.1
      have hynorm : ‖y‖ ≤ 1 := by
        simpa [B, Metric.mem_closedBall, dist_zero_right] using hyB
      have hcs : ⟪y, u ⟨k + 1, hk1⟩ - u ⟨k, hk⟩⟫ ≤ ‖y‖ * ‖u ⟨k + 1, hk1⟩ - u ⟨k, hk⟩‖ :=
        real_inner_le_norm _ _
      have hmul : ‖y‖ * ‖u ⟨k + 1, hk1⟩ - u ⟨k, hk⟩‖ ≤ ‖u ⟨k + 1, hk1⟩ - u ⟨k, hk⟩‖ := by
        simpa [one_mul] using mul_le_mul_of_nonneg_right hynorm (norm_nonneg _)
      have hy_lt : ⟪y, u ⟨k, hk⟩⟫ < M ⟨k, hk⟩ - ε := by
        simpa [u, M, hQ₀_width, Q] using hy'.2
      have hsplit : ⟪y, u ⟨k + 1, hk1⟩⟫ = ⟪y, u ⟨k, hk⟩⟫ + ⟪y, u ⟨k + 1, hk1⟩ - u ⟨k, hk⟩⟫ := by
        rw [inner_sub_right]
        ring
      linarith
    have hM_bound : ∀ k (hk : k < f),
        M ⟨k, hk⟩ ≤ 1 - (k : ℝ) * ε + (θ (σ ⟨k, hk⟩) - θ (σ ⟨0, hf_pos⟩)) := by
      intro k
      induction k with
      | zero =>
        intro hk
        have hne0 : (K 0).Nonempty := hKne 0 (Nat.zero_le f)
        have hle1 : M ⟨0, hk⟩ ≤ 1 := by
          refine csSup_le (hne0.image _) ?_
          rintro _ ⟨y, hy, rfl⟩
          have hynorm : ‖y‖ ≤ 1 := by
            simpa [K, B, Metric.mem_closedBall, dist_zero_right] using hy
          have hcs := real_inner_le_norm y (u ⟨0, hk⟩)
          rw [(Q ⟨0, hk⟩).norm_unitNormal, mul_one] at hcs
          exact hcs.trans hynorm
        simpa using hle1
      | succ k ih =>
        intro hk1
        have hk : k < f := Nat.lt_of_succ_lt hk1
        have ihk := ih hk
        have hstep := hM_step k hk1
        have htrig0 := upperSemicircle_eq_cos_sin (Q ⟨k, hk⟩).norm_unitNormal
          (hQ₀_u1 (σ ⟨k, hk⟩))
        have htrig1 := upperSemicircle_eq_cos_sin (Q ⟨k + 1, hk1⟩).norm_unitNormal
          (hQ₀_u1 (σ ⟨k + 1, hk1⟩))
        have hle_ang : θ (σ ⟨k, hk⟩) ≤ θ (σ ⟨k + 1, hk1⟩) :=
          hθ_mono (Fin.mk_le_mk.mpr (Nat.le_succ k))
        have hchord : ‖u ⟨k + 1, hk1⟩ - u ⟨k, hk⟩‖ ≤ θ (σ ⟨k + 1, hk1⟩) - θ (σ ⟨k, hk⟩) :=
          norm_sub_le_sub_of_cos_sin (Q ⟨k, hk⟩).norm_unitNormal (Q ⟨k + 1, hk1⟩).norm_unitNormal
            hle_ang htrig0.2.2.1 htrig0.2.2.2 htrig1.2.2.1 htrig1.2.2.2
        push_cast
        linarith
    let last : Fin f := ⟨f - 1, Nat.sub_lt hf_pos one_pos⟩
    have hlast_eq : f - 1 + 1 = f := Nat.sub_add_cancel hf_pos
    have hx_last : x ∈ K (f - 1 + 1) := hlast_eq.symm ▸ hxKf
    rw [hK_step (f - 1) last.isLt,
      diff_upperSupportPlank_eq (isBounded_closedBall.subset (hK_sub (f - 1))) (Q last)]
      at hx_last
    have hx_lt : ⟪x, u last⟫ < M last - ε := by
      simpa [u, M, hQ₀_width, Q, last] using hx_last.2
    have hx_ge : -1 ≤ ⟪x, u last⟫ := by
      have hxB : x ∈ B := hK_sub f hxKf
      have hxnorm : ‖x‖ ≤ 1 := by
        simpa [B, Metric.mem_closedBall, dist_zero_right] using hxB
      have hcs : |⟪x, u last⟫| ≤ ‖x‖ * ‖u last‖ := abs_real_inner_le_norm x (u last)
      rw [(Q last).norm_unitNormal, mul_one] at hcs
      linarith [(abs_le.mp (hcs.trans hxnorm)).1]
    have hM_last := hM_bound (f - 1) last.isLt
    have hθ_lo : 0 ≤ θ (σ ⟨0, hf_pos⟩) := Real.arccos_nonneg _
    have hθ_hi : θ (σ last) ≤ Real.pi := Real.arccos_le_pi _
    have hcast : ((f - 1 : ℕ) : ℝ) + 1 = (f : ℝ) := by
      rw [Nat.cast_sub hf_pos, Nat.cast_one]
      ring
    have hpi : Real.pi < 4 := Real.pi_lt_four
    have hmul : (f : ℝ) * ε = ((f - 1 : ℕ) : ℝ) * ε + ε := by
      rw [← hcast]
      ring
    linarith
  rw [permitsNonDissectiveCovering_iff]
  refine ⟨c, ?_⟩
  rw [isNonDissectiveCovering_iff]
  refine ⟨σ, fun j ↦ ?_, fun x hx ↦ ?_⟩
  · rw [hK_eq j]
    exact (hK_conv (j.1 + 1)).isPreconnected
  · have hcov : B \ ⋃ i : Fin f, ((P (σ i)).translate (c (σ i))).closedSet = ∅ := by
      let last : Fin f := ⟨f - 1, Nat.sub_lt hf_pos one_pos⟩
      have hlast := hK_eq last
      have hlast_eq : last.1 + 1 = f := Nat.sub_add_cancel hf_pos
      rw [hlast_eq, hKf_empty] at hlast
      convert hlast using 2
      ext y
      simp only [Set.mem_iUnion]
      refine ⟨fun ⟨i, hi⟩ ↦ ⟨⟨i, Nat.le_sub_one_of_lt i.isLt⟩, hi⟩,
        fun ⟨i, hi⟩ ↦ ⟨i.1, hi⟩⟩
    have hx_in : x ∈ ⋃ i : Fin f, ((P (σ i)).translate (c (σ i))).closedSet := by
      by_contra hx_not
      have hmem : x ∈ B \ ⋃ i : Fin f, ((P (σ i)).translate (c (σ i))).closedSet :=
        ⟨hx, hx_not⟩
      rw [hcov] at hmem
      exact hmem
    rcases Set.mem_iUnion.mp hx_in with ⟨i, hi⟩
    exact Set.mem_iUnion.mpr ⟨σ i, hi⟩

/-- Upper bound on the planar non-dissective covering number: for every `ε > 0`,
`(nonDissectiveCoverNum 2 ε : ℝ) ≤ 6 * ε⁻¹ + 1`. -/
theorem nonDissectiveCoverNum_two_le {ε : ℝ} (hε : 0 < ε) :
    (nonDissectiveCoverNum 2 ε : ℝ) ≤ 6 * ε⁻¹ + 1 := by
  let f : ℕ := Nat.ceil (6 * ε⁻¹)
  have hf_ge : 6 * ε⁻¹ ≤ (f : ℝ) := Nat.le_ceil (6 * ε⁻¹)
  have hf_mul : 6 ≤ (f : ℝ) * ε := by
    have hmul := mul_le_mul_of_nonneg_right hf_ge hε.le
    rwa [mul_assoc, inv_mul_cancel₀ hε.ne', mul_one] at hmul
  have hmem :
      ∀ P : Fin f → Plank (EuclideanSpace ℝ (Fin 2)), (∀ i, (P i).width = ε) →
        PermitsNonDissectiveCovering P (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    fun P hwidth ↦ permitsNonDissectiveCovering_two_of_mul_ge_six hf_mul P hwidth
  have hle : nonDissectiveCoverNum 2 ε ≤ f := by
    rw [nonDissectiveCoverNum_def]
    exact Nat.sInf_le hmem
  have hle_real : (nonDissectiveCoverNum 2 ε : ℝ) ≤ (f : ℝ) := by exact_mod_cast hle
  have hceil_lt : (f : ℝ) < 6 * ε⁻¹ + 1 := Nat.ceil_lt_add_one (by positivity)
  exact hle_real.trans hceil_lt.le

/-- Linear inverse-width upper bound on the planar non-dissective covering number: for all
`0 < ε ≤ 1`, `(nonDissectiveCoverNum 2 ε : ℝ) ≤ 7 * ε⁻¹`. -/
theorem nonDissectiveCoverNum_two_le_seven_div {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (nonDissectiveCoverNum 2 ε : ℝ) ≤ 7 * ε⁻¹ := by
  have hinv : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).mpr hε1
  linarith [nonDissectiveCoverNum_two_le hε]

/-- Exact linear asymptotic order `f(2, ε) = Θ(1 / ε)` for the planar non-dissective covering
number: `2 / ε ≤ (nonDissectiveCoverNum 2 ε : ℝ) ≤ 7 / ε` for all `0 < ε ≤ 1`. -/
theorem nonDissectiveCoverNum_two_theta {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    2 / ε ≤ (nonDissectiveCoverNum 2 ε : ℝ) ∧
      (nonDissectiveCoverNum 2 ε : ℝ) ≤ 7 / ε := by
  refine ⟨two_div_le_nonDissectiveCoverNum (d := 2) (by norm_num) hε, ?_⟩
  rw [div_eq_mul_inv]
  exact nonDissectiveCoverNum_two_le_seven_div hε hε1

/-- Planar (`d = 2`) theorem of Makai–Pach (1983): `Convex.MakaiPachPlankConjectureAt 2` holds
unconditionally with constant `C = 7`. -/
theorem makaiPachPlankConjectureAt_two : Convex.MakaiPachPlankConjectureAt 2 := by
  rw [Convex.makaiPachPlankConjectureAt_iff]
  refine ⟨7, by norm_num, fun ε hε n _ hn P hwidth ↦ ?_⟩
  have hmul : 6 ≤ (n : ℝ) * ε := by
    have h1 : 6 * ε⁻¹ ≤ (n : ℝ) := by
      have hinv : 0 ≤ ε⁻¹ := inv_nonneg.mpr hε.le
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 hε.le
    rwa [mul_assoc, inv_mul_cancel₀ hε.ne', mul_one] at h2
  exact (permitsNonDissectiveCovering_two_of_mul_ge_six hmul P hwidth).permitsTranslativeCovering

/-- Concrete evaluation witness at `ε = 1`: `2 ≤ nonDissectiveCoverNum 2 1 ≤ 7`. -/
theorem nonDissectiveCoverNum_two_one_mem_Icc :
    2 ≤ nonDissectiveCoverNum 2 1 ∧ nonDissectiveCoverNum 2 1 ≤ 7 := by
  have h := nonDissectiveCoverNum_two_theta (ε := 1) one_pos le_rfl
  rw [div_one, div_one] at h
  exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

end Papers.arxiv_2511_20047
