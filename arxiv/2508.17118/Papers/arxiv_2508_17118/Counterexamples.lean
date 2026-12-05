

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Péter Tóth, "Measurable solutions of an
   alternative functional equation", arXiv:2508.17118 (v1), https://arxiv.org/abs/2508.17118v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_17118.Defs

/-!
# Alternative Functional Equation: Overlapping-Case Counterexamples and Strict Witnesses

Concrete examples on nonempty open real intervals (`Real.IsOpenInterval`) witnessing
non-exclusivity in the verbatim existential disjunctions of Péter Tóth's paper
*Measurable solutions of an alternative functional equation* (`arXiv:2508.17118`), together with
non-degenerate intended-domain witnesses for the local lemmas and strict disjointness predicates.

## Main declarations

* `Papers.arxiv_2508_17118.bumpDeriv`, `Papers.arxiv_2508_17118.bumpDeriv_def`,
  `Papers.arxiv_2508_17118.bumpDeriv_of_le`, `Papers.arxiv_2508_17118.bumpDeriv_of_gt`,
  `Papers.arxiv_2508_17118.bumpAntideriv`, `Papers.arxiv_2508_17118.bumpAntideriv_def`,
  `Papers.arxiv_2508_17118.bumpAntideriv_of_le`,
  `Papers.arxiv_2508_17118.bumpAntideriv_of_gt`,
  `Papers.arxiv_2508_17118.hasDerivAt_bumpAntideriv`,
  `Papers.arxiv_2508_17118.isDerivOn_bumpDeriv`:
  piecewise quadratic antiderivative and continuous piecewise-linear derivative vanishing on
  `Set.Iic c` and strictly positive on `Set.Ioi c`.
* `Papers.arxiv_2508_17118.prop_end_constant_not_unique`,
  `Papers.arxiv_2508_17118.prop_end_constant_verbatim_exclusivity_false`:
  constant solution on `Set.Ioo (-1) 1` with `φ ≡ 1`, `ψ₁ ≡ ψ₂ ≡ 0`, and `γ₁ = γ₂ = 0`
  simultaneously satisfying `PropEndCase1`, `PropEndCase2`, and `PropEndCase3`, refuting mutual
  exclusivity of the unmodified endpoint cases.
* `Papers.arxiv_2508_17118.thm_main_all_cases_overlap`,
  `Papers.arxiv_2508_17118.thm_main_case2_case3_overlap_not_case1`,
  `Papers.arxiv_2508_17118.thm_main_measurable_verbatim_exclusivity_false`,
  `Papers.arxiv_2508_17118.thm_main_derivative_verbatim_exclusivity_false`:
  everywhere-differentiable bump-derivative solutions on `Set.Ioo (-1) 1` witnessing overlap of
  all three cases (and of Cases 2 and 3 when Case 1 fails) and refuting mutual exclusivity of the
  unmodified measurable and derivative cases.
* `Papers.arxiv_2508_17118.strict_case1_witness`,
  `Papers.arxiv_2508_17118.strict_case2_witness`,
  `Papers.arxiv_2508_17118.strict_case3_witness`,
  `Papers.arxiv_2508_17118.strict_case3_indexed_witness`:
  non-degenerate witnesses on `Set.Ioo (-2) 2` for the strict endpoint, measurable, and derivative
  classification cases (including the indexed strict Case-3 predicates and `PropEndCase3`).
* `Papers.arxiv_2508_17118.lemm_locally_constant_witness`,
  `Papers.arxiv_2508_17118.lemm_derivative_ae00_witness`:
  non-degenerate intended-domain witnesses for `lemm_locally_constant` (with non-singleton interval
  `K = Set.Icc (3 / 2) (7 / 4)`) and `lemm_derivative_ae00`.

## Source correspondence

From `P-Toth_Measurable_solutions_of_an_alternative_func_eq.tex`:
* `\label{lemm-locally_constant}`: `lemm_locally_constant_witness`.
* `\label{prop_end_constant}`: `prop_end_constant_not_unique`,
  `prop_end_constant_verbatim_exclusivity_false`, `strict_case1_witness`, `strict_case2_witness`,
  `strict_case3_indexed_witness`.
* `\label{thm-main_measurable}`: `thm_main_all_cases_overlap`,
  `thm_main_case2_case3_overlap_not_case1`, `thm_main_measurable_verbatim_exclusivity_false`,
  `strict_case1_witness`, `strict_case2_witness`, `strict_case3_witness`,
  `strict_case3_indexed_witness`.
* `\label{lemm-derivative_ae00}`: `lemm_derivative_ae00_witness`.
* `\label{thm-main_derivative}`: `thm_main_all_cases_overlap`,
  `thm_main_case2_case3_overlap_not_case1`, `thm_main_derivative_verbatim_exclusivity_false`,
  `strict_case1_witness`, `strict_case2_witness`, `strict_case3_witness`,
  `strict_case3_indexed_witness`.

## Formalization notes

In `\label{prop_end_constant}`, and `\label{thm-main_derivative}`,
the verbatim existential disjunctions allow overlapping cases on constant or partially constant
solutions (`prop_end_constant_not_unique`, `thm_main_all_cases_overlap`, and
`thm_main_case2_case3_overlap_not_case1`), refuting pairwise mutual exclusivity of the unmodified
cases (`prop_end_constant_verbatim_exclusivity_false`,
`thm_main_measurable_verbatim_exclusivity_false`,
`thm_main_derivative_verbatim_exclusivity_false`). Adding the non-degeneracy and non-constancy
conditions from the proofs (`PropEndCase1Strict`, `PropEndCase2Strict`, `MeasurableCase2Strict`,
`MeasurableCase3Strict`, `MeasurableCase3IndexedStrict`, `DerivCase2Strict`, `DerivCase3Strict`,
`DerivCase3IndexedStrict`) makes the classifications pairwise mutually exclusive while remaining
inhabited by non-degenerate solutions (`strict_case1_witness`, `strict_case2_witness`,
`strict_case3_witness`, `strict_case3_indexed_witness`).
-/

@[expose] public section

namespace Papers.arxiv_2508_17118

open MeasureTheory Real Set
open scoped Topology

/-! ### 1. Everywhere-Differentiable Piecewise-Linear Bump Derivatives -/

/-- Piecewise-linear derivative vanishing on `Set.Iic c` and equal to `2 * (t - c)` for
`c < t`. -/
noncomputable def bumpDeriv (c t : ℝ) : ℝ := if t ≤ c then 0 else 2 * (t - c)

/-- Definitional expansion of `Papers.arxiv_2508_17118.bumpDeriv`. -/
theorem bumpDeriv_def (c t : ℝ) :
    bumpDeriv c t = if t ≤ c then 0 else 2 * (t - c) := rfl

/-- Evaluation of `bumpDeriv c` on `t ≤ c`. -/
@[simp, grind =]
theorem bumpDeriv_of_le {c t : ℝ} (ht : t ≤ c) : bumpDeriv c t = 0 :=
  ite_eq_left ht

/-- Evaluation of `bumpDeriv c` on `c < t`. -/
@[simp, grind =]
theorem bumpDeriv_of_gt {c t : ℝ} (ht : c < t) : bumpDeriv c t = 2 * (t - c) :=
  ite_eq_right (not_le_of_gt ht)

/-- Piecewise-quadratic antiderivative of `bumpDeriv c`, vanishing on `Set.Iic c` and equal to
`(t - c) ^ 2` for `c < t`. -/
noncomputable def bumpAntideriv (c t : ℝ) : ℝ := if t ≤ c then 0 else (t - c) ^ 2

/-- Definitional expansion of `Papers.arxiv_2508_17118.bumpAntideriv`. -/
theorem bumpAntideriv_def (c t : ℝ) :
    bumpAntideriv c t = if t ≤ c then 0 else (t - c) ^ 2 := rfl

/-- Evaluation of `bumpAntideriv c` on `t ≤ c`. -/
@[simp, grind =]
theorem bumpAntideriv_of_le {c t : ℝ} (ht : t ≤ c) : bumpAntideriv c t = 0 :=
  ite_eq_left ht

/-- Evaluation of `bumpAntideriv c` on `c < t`. -/
@[simp, grind =]
theorem bumpAntideriv_of_gt {c t : ℝ} (ht : c < t) : bumpAntideriv c t = (t - c) ^ 2 :=
  ite_eq_right (not_le_of_gt ht)

/-- For every threshold `c : ℝ` and point `t : ℝ`, `bumpAntideriv c` has derivative
`bumpDeriv c t` at `t`. -/
theorem hasDerivAt_bumpAntideriv (c t : ℝ) :
    HasDerivAt (bumpAntideriv c) (bumpDeriv c t) t := by
  rcases lt_trichotomy t c with hlt | rfl | hgt
  · have hEq : bumpAntideriv c =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hlt] with s hs
      exact bumpAntideriv_of_le hs.le
    simpa [hlt.le] using (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hEq
  · rw [bumpDeriv_of_le le_rfl, hasDerivAt_iff_tendsto_slope]
    have h0 : Filter.Tendsto (fun s : ℝ ↦ |s - t|) (𝓝 t) (𝓝 0) := by
      simpa [sub_self, abs_zero] using
        (continuous_id.sub (continuous_const : Continuous fun _ : ℝ ↦ t)).abs.tendsto t
    refine squeeze_zero_norm (fun s ↦ ?_) (h0.mono_left nhdsWithin_le_nhds)
    rw [slope_def_field, bumpAntideriv_of_le le_rfl, sub_zero]
    rcases le_or_gt s t with hst | hts
    · simp [bumpAntideriv_of_le hst]
    · have hne : s - t ≠ 0 := sub_ne_zero.mpr hts.ne'
      rw [bumpAntideriv_of_gt hts, sq, mul_div_cancel_right₀ _ hne, Real.norm_eq_abs]
  · have hEq : bumpAntideriv c =ᶠ[𝓝 t] fun s ↦ (s - c) ^ 2 := by
      filter_upwards [Ioi_mem_nhds hgt] with s hs
      exact bumpAntideriv_of_gt hs
    have hd1 : HasDerivAt (fun s : ℝ ↦ s - c) 1 t := (hasDerivAt_id t).sub_const c
    have hd : HasDerivAt (fun s : ℝ ↦ (s - c) ^ 2) (2 * (t - c)) t := by
      simpa [sq, two_mul, Pi.mul_def] using hd1.mul hd1
    simpa [hgt] using hd.congr_of_eventuallyEq hEq

/-- `bumpDeriv c` satisfies `IsDerivOn` on every subset `J : Set ℝ`. -/
theorem isDerivOn_bumpDeriv (c : ℝ) (J : Set ℝ) : IsDerivOn (bumpDeriv c) J :=
  ⟨bumpAntideriv c, fun u _ ↦ hasDerivAt_bumpAntideriv c u⟩

/-! ### 2. Private Helpers for Open-Interval Witnesses -/

private lemma eInf_Ioo_of_lt {a b : ℝ} (hab : a < b) :
    eInf (Set.Ioo a b) = (a : EReal) := by
  rw [← eIoo_coe_coe, eInf_eIoo_of_lt (EReal.coe_lt_coe_iff.mpr hab)]

private lemma eSup_Ioo_of_lt {a b : ℝ} (hab : a < b) :
    eSup (Set.Ioo a b) = (b : EReal) := by
  rw [← eIoo_coe_coe, eSup_eIoo_of_lt (EReal.coe_lt_coe_iff.mpr hab)]

private lemma isClosed_preimage_sdiff_eIoo (I : Set ℝ) (a₁ b₁ a₂ b₂ : EReal) :
    IsClosed ((Subtype.val : I → ℝ) ⁻¹' (I \ (eIoo a₁ b₁ ∪ eIoo a₂ b₂))) := by
  have hopen : IsOpen (eIoo a₁ b₁ ∪ eIoo a₂ b₂) :=
    (isOpen_eIoo a₁ b₁).union (isOpen_eIoo a₂ b₂)
  have hpre :
      (Subtype.val : I → ℝ) ⁻¹' (I \ (eIoo a₁ b₁ ∪ eIoo a₂ b₂)) =
        ((Subtype.val : I → ℝ) ⁻¹' (eIoo a₁ b₁ ∪ eIoo a₂ b₂))ᶜ := by
    ext ⟨x, hx⟩
    simp
  rw [hpre]
  exact (hopen.preimage continuous_subtype_val).isClosed_compl

private lemma volume_Ioo_pos {a b : ℝ} (hab : a < b) :
    0 < volume (Set.Ioo a b) := by
  rw [Real.volume_Ioo]
  exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)

private lemma mem_midpointSet_self {I : Set ℝ} {u : ℝ} (hu : u ∈ I) :
    u ∈ midpointSet I I :=
  ⟨u, hu, u, hu, by ring⟩

private lemma volume_suppOn_bumpDeriv_pos {c R : ℝ} (hcR : c < R) (hRc : -R ≤ c) :
    0 < volume (suppOn (bumpDeriv c) (midpointSet (Set.Ioo (-R) R) (Set.Ioo (-R) R))) := by
  refine lt_of_lt_of_le (volume_Ioo_pos hcR) (measure_mono fun u hu ↦ ?_)
  rw [mem_suppOn]
  have hmem : u ∈ Set.Ioo (-R) R := ⟨lt_of_le_of_lt hRc hu.1, hu.2⟩
  refine ⟨mem_midpointSet_self hmem, ?_⟩
  rw [bumpDeriv_of_gt hu.1]
  linarith [hu.1]

private lemma forall_volume_suppOn_inter_Icc_pos {φ : ℝ → ℝ} {R s : ℝ}
    (hs_lt : s < R) (hRs : -R ≤ s) (hφ : ∀ u ∈ Set.Ioo s R, φ u ≠ 0) :
    ∀ δ : ℝ, 0 < δ → 0 < volume (suppOn φ (midpointSet (Set.Ioo (-R) R) (Set.Ioo (-R) R)) ∩
      Set.Icc s (s + δ)) := by
  intro δ hδ
  have hlt : s < min (s + δ) R := lt_min (by linarith) hs_lt
  refine lt_of_lt_of_le (volume_Ioo_pos hlt) (measure_mono fun u hu ↦ ?_)
  have hu_sR : u ∈ Set.Ioo s R := ⟨hu.1, lt_of_lt_of_le hu.2 (min_le_right _ _)⟩
  have hu_I : u ∈ Set.Ioo (-R) R := ⟨lt_of_le_of_lt hRs hu_sR.1, hu_sR.2⟩
  refine ⟨?_, hu.1.le, le_trans hu.2.le (min_le_left _ _)⟩
  rw [mem_suppOn]
  exact ⟨mem_midpointSet_self hu_I, hφ u hu_sR⟩

private lemma derivCase2_Ioo_one_bump_half {ψ₁ ψ₂ : ℝ → ℝ}
    (h₁ : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ψ₁ x = 0)
    (h₂ : ∀ y ∈ Set.Ioo (0 : ℝ) 1, ψ₂ y = 0) :
    DerivCase2 (Set.Ioo (-1) 1) (Set.Ioo (-1) 1) (bumpDeriv (1 / 2)) ψ₁ ψ₂ := by
  rw [derivCase2_iff]
  refine ⟨0, 0, ((-1 : ℝ) : EReal), ((0 : ℝ) : EReal), ((-1 : ℝ) : EReal), ((0 : ℝ) : EReal),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [eInf_Ioo_of_lt (by norm_num)]
  · exact EReal.coe_le_coe_iff.mpr (by norm_num)
  · rw [eSup_Ioo_of_lt (by norm_num)]; exact EReal.coe_le_coe_iff.mpr (by norm_num)
  · rw [eInf_Ioo_of_lt (by norm_num)]
  · exact EReal.coe_le_coe_iff.mpr (by norm_num)
  · rw [eSup_Ioo_of_lt (by norm_num)]; exact EReal.coe_le_coe_iff.mpr (by norm_num)
  · have hcl : IsClosed ((Subtype.val : Set.Ioo (-1 : ℝ) 1 → ℝ) ⁻¹'
        (Set.Ioo (-1) 1 \ (eIoo (eInf (Set.Ioo (-1) 1)) ((-1 : ℝ) : EReal) ∪
          eIoo ((0 : ℝ) : EReal) (eSup (Set.Ioo (-1) 1))))) :=
      isClosed_preimage_sdiff_eIoo (Set.Ioo (-1) 1) _ _ _ _
    rw [eInf_Ioo_of_lt (by norm_num), eSup_Ioo_of_lt (by norm_num),
      eIoo_self, eIoo_coe_coe] at hcl ⊢
    have hUne : (∅ : Set ℝ) ≠ Set.Ioo (-1) 1 := by
      intro h; have h0 : (0 : ℝ) ∈ Set.Ioo (-1) 1 := by norm_num
      rw [← h] at h0; exact h0
    have hVne : Set.Ioo (0 : ℝ) 1 ≠ Set.Ioo (-1) 1 := by
      intro h; have h0 : (0 : ℝ) ∈ Set.Ioo (-1) 1 := by norm_num
      rw [← h] at h0; exact (lt_irrefl (0 : ℝ)) h0.1
    have hKne : (Set.Ioo (-1 : ℝ) 1 \ (∅ ∪ Set.Ioo 0 1)).Nonempty :=
      ⟨0, by norm_num, fun h ↦ h.elim id (fun h0 ↦ (lt_irrefl (0 : ℝ)) h0.1)⟩
    have hKeq : Set.Ioo (-1 : ℝ) 1 \ (∅ ∪ Set.Ioo 0 1) = Set.Ioc (-1) 0 := by
      ext x
      simp only [Set.mem_sdiff, Set.mem_Ioo, Set.empty_union, not_and, not_lt, Set.mem_Ioc]
      constructor
      · rintro ⟨⟨hx1, hx2⟩, hx0⟩
        exact ⟨hx1, by by_contra hgt; exact absurd (hx0 (not_le.mp hgt)) (not_le.mpr hx2)⟩
      · rintro ⟨hx1, hx0⟩
        exact ⟨⟨hx1, lt_of_le_of_lt hx0 zero_lt_one⟩, fun hpos ↦ absurd hpos (not_lt.mpr hx0)⟩
    refine ⟨hUne, hVne, hUne, hVne, Or.inr ⟨⟨1 / 2, by norm_num⟩, ⟨1 / 2, by norm_num⟩⟩,
      fun _ h _ _ ↦ False.elim h, fun x hx y hy ↦ ⟨h₁ x hx, h₂ y hy⟩,
      hKne, ?_, hcl, hKne, ?_, hcl, ?_⟩
    · rw [hKeq]; exact Set.ordConnected_Ioc
    · rw [hKeq]; exact Set.ordConnected_Ioc
    · intro u hu
      rw [hKeq] at hu
      rcases hu with ⟨k, hk, y, hy, rfl⟩ | ⟨x, hx, k, hk, rfl⟩
      · exact bumpDeriv_of_le (by linarith [hk.2, hy.2])
      · exact bumpDeriv_of_le (by linarith [hx.2, hk.2])

private lemma case3On_Ioo_one_bump_half {ψ₁ ψ₂ : ℝ → ℝ}
    (h₁ : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, ψ₁ x = 0)
    (h₂ : ∀ y ∈ Set.Ioo (0 : ℝ) 1, ψ₂ y = 0) :
    Case3On (Set.Ioo (-1) 1) (Set.Ioo (-1) 1) (bumpDeriv (1 / 2)) ψ₂ ψ₁ := by
  rw [case3On_iff]
  refine ⟨0, h₁, {Set.Ioo (0 : ℝ) 1}, Set.countable_singleton _,
    Set.pairwise_singleton _ _, ?_, ?_, ?_, ?_⟩
  · rintro U rfl
    refine ⟨isOpenInterval_Ioo (by norm_num), Set.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩⟩
    · exact Set.Ioo_subset_Ioo_left (by norm_num)
    · intro h; have h0 : (0 : ℝ) ∈ Set.Ioo (-1) 1 := by norm_num
      rw [← h] at h0; exact (lt_irrefl (0 : ℝ)) h0.1
  · rw [Set.sUnion_singleton]
    intro h; have h0 : (0 : ℝ) ∈ Set.Ioo (-1) 1 := by norm_num
    rw [← h] at h0; exact (lt_irrefl (0 : ℝ)) h0.1
  · simpa only [Set.sUnion_singleton] using h₂
  · rw [Set.sUnion_singleton]
    rintro t ⟨y, hy, x, hx, rfl⟩
    have hy0 : y ≤ 0 := by
      by_contra hy_gt
      have hy_pos : 0 < y := lt_of_not_ge hy_gt
      exact hy.2 ⟨hy_pos, hy.1.2⟩
    exact bumpDeriv_of_le (by linarith [hy0, hx.2])

/-! ### 3. Overlapping-Case Counterexamples and Verbatim Exclusivity Refutations -/

/-- Counterexample showing non-exclusivity of the three cases in the endpoint constancy
dichotomy: the constant solution `φ ≡ 1`, `ψ₁ ≡ ψ₂ ≡ 0` on `I₁ = I₂ = Set.Ioo (-1) 1` with
`γ₁ = γ₂ = 0` satisfies all standing hypotheses while simultaneously satisfying `PropEndCase1`,
`PropEndCase2`, and `PropEndCase3`. -/
theorem prop_end_constant_not_unique :
    let I₁ : Set ℝ := Set.Ioo (-1) 1
    let I₂ : Set ℝ := Set.Ioo (-1) 1
    let φ : ℝ → ℝ := fun _ ↦ 1
    let ψ₁ : ℝ → ℝ := fun _ ↦ 0
    let ψ₂ : ℝ → ℝ := fun _ ↦ 0
    let γ₁ : ℝ := 0
    let γ₂ : ℝ := 0
    IsOpenInterval I₁ ∧ IsOpenInterval I₂ ∧ IsAltFuncEqSolution I₁ I₂ φ ψ₁ ψ₂ ∧
      IsDerivOn φ (midpointSet I₁ I₂) ∧
      NullMeasurable φ (volume.restrict (midpointSet I₁ I₂)) ∧
      γ₁ ∈ I₁ ∧ γ₂ ∈ I₂ ∧
      (∀ δ > 0, 0 < volume (suppOn φ (midpointSet I₁ I₂) ∩
        Set.Icc ((γ₁ + γ₂) / 2) ((γ₁ + γ₂) / 2 + δ))) ∧
      PropEndCase1 I₁ I₂ ψ₁ ψ₂ γ₁ γ₂ ∧ PropEndCase2 I₁ I₂ ψ₁ ψ₂ γ₁ γ₂ ∧
      PropEndCase3 I₁ I₂ ψ₁ ψ₂ := by
  intro I₁ I₂ φ ψ₁ ψ₂ γ₁ γ₂
  have hI : IsOpenInterval I₁ := isOpenInterval_Ioo (by norm_num)
  have hderiv : IsDerivOn φ (midpointSet I₁ I₂) :=
    ⟨id, fun u _ ↦ hasDerivAt_id u⟩
  have hPsub : Set.Ioo (-1 : ℝ) (1 / 2) ⊂ I₁ :=
    Set.ssubset_iff_subset_ne.mpr ⟨Set.Ioo_subset_Ioo_right (by norm_num), fun h ↦ by
      have hmem : (3 / 4 : ℝ) ∈ I₁ := by norm_num [I₁]
      rw [← h] at hmem; norm_num at hmem⟩
  have hQsub : Set.Ioo (-1 / 2 : ℝ) 1 ⊂ I₁ :=
    Set.ssubset_iff_subset_ne.mpr ⟨Set.Ioo_subset_Ioo_left (by norm_num), fun h ↦ by
      have hmem : (-3 / 4 : ℝ) ∈ I₁ := by norm_num [I₁]
      rw [← h] at hmem; norm_num at hmem⟩
  refine ⟨hI, hI, ?_, hderiv, hderiv.nullMeasurable (hI.midpointSet hI).isOpen,
    by norm_num [I₁, γ₁], by norm_num [I₂, γ₂], ?_, ?_, ?_, ?_⟩
  · intro x _ y _; simp [φ, ψ₁, ψ₂]
  · simpa only [γ₁, γ₂, add_zero, zero_div, zero_add] using
      forall_volume_suppOn_inter_Icc_pos (φ := φ) (R := (1 : ℝ)) (s := (0 : ℝ))
        (by norm_num) (by norm_num) (fun _ _ ↦ one_ne_zero)
  · rw [propEndCase1_iff]
    refine ⟨0, Set.Ioo (-1) (1 / 2), Set.Ioo (-1) (1 / 2),
      isOpenInterval_Ioo (by norm_num), hPsub, by norm_num [γ₁],
      by rw [eInf_Ioo_of_lt (by norm_num), eInf_Ioo_of_lt (by norm_num)],
      isOpenInterval_Ioo (by norm_num), hPsub, by norm_num [γ₂],
      by rw [eInf_Ioo_of_lt (by norm_num), eInf_Ioo_of_lt (by norm_num)],
      fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  · rw [propEndCase2_iff]
    refine ⟨0, Set.Ioo (-1 / 2) 1, Set.Ioo (-1 / 2) 1,
      isOpenInterval_Ioo (by norm_num), hQsub, by norm_num [γ₁],
      by rw [eSup_Ioo_of_lt (by norm_num), eSup_Ioo_of_lt (by norm_num)],
      isOpenInterval_Ioo (by norm_num), hQsub, by norm_num [γ₂],
      by rw [eSup_Ioo_of_lt (by norm_num), eSup_Ioo_of_lt (by norm_num)],
      fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  · exact Or.inl ⟨0, fun _ _ ↦ rfl⟩

/-- Explicit refutation of pairwise mutual exclusivity for the three unmodified cases
`PropEndCase1`, `PropEndCase2`, and `PropEndCase3` under all hypotheses of the endpoint constancy
dichotomy. -/
theorem prop_end_constant_verbatim_exclusivity_false :
    ¬ ∀ (I₁ I₂ : Set ℝ), IsOpenInterval I₁ → IsOpenInterval I₂ →
      ∀ (φ ψ₁ ψ₂ : ℝ → ℝ), IsAltFuncEqSolution I₁ I₂ φ ψ₁ ψ₂ →
        NullMeasurable φ (volume.restrict (midpointSet I₁ I₂)) →
        ∀ (γ₁ γ₂ : ℝ), γ₁ ∈ I₁ → γ₂ ∈ I₂ →
          (∀ δ : ℝ, 0 < δ →
            0 < volume (suppOn φ (midpointSet I₁ I₂) ∩
              Set.Icc ((γ₁ + γ₂) / 2) ((γ₁ + γ₂) / 2 + δ))) →
          ¬ (PropEndCase1 I₁ I₂ ψ₁ ψ₂ γ₁ γ₂ ∧ PropEndCase2 I₁ I₂ ψ₁ ψ₂ γ₁ γ₂) ∧
            ¬ (PropEndCase1 I₁ I₂ ψ₁ ψ₂ γ₁ γ₂ ∧ PropEndCase3 I₁ I₂ ψ₁ ψ₂) ∧
            ¬ (PropEndCase2 I₁ I₂ ψ₁ ψ₂ γ₁ γ₂ ∧ PropEndCase3 I₁ I₂ ψ₁ ψ₂) := by
  intro hall
  obtain ⟨hI₁, hI₂, hsol, _, hφ, hγ₁, hγ₂, hs, hc1, hc2, _⟩ := prop_end_constant_not_unique
  exact (hall _ _ hI₁ hI₂ _ _ _ hsol hφ _ _ hγ₁ hγ₂ hs).1 ⟨hc1, hc2⟩

/-- Counterexample showing all three cases of the measurable and derivative classification
theorems can hold simultaneously: on `I₁ = I₂ = Set.Ioo (-1) 1`, the everywhere-differentiable
bump derivative `φ t = if t ≤ 1 / 2 then 0 else 2 * (t - 1 / 2)` together with `ψ₁ ≡ ψ₂ ≡ 0`
has strictly positive support measure and satisfies `MeasurableCase1`, `MeasurableCase2`,
`MeasurableCase3`, `DerivCase1`, `DerivCase2`, and `DerivCase3`. -/
theorem thm_main_all_cases_overlap :
    let I₁ : Set ℝ := Set.Ioo (-1) 1
    let I₂ : Set ℝ := Set.Ioo (-1) 1
    let φ : ℝ → ℝ := fun t ↦ if t ≤ 1 / 2 then 0 else 2 * (t - 1 / 2)
    let ψ₁ : ℝ → ℝ := fun _ ↦ 0
    let ψ₂ : ℝ → ℝ := fun _ ↦ 0
    IsOpenInterval I₁ ∧ IsOpenInterval I₂ ∧ IsAltFuncEqSolution I₁ I₂ φ ψ₁ ψ₂ ∧
      IsDerivOn φ (midpointSet I₁ I₂) ∧
      NullMeasurable φ (volume.restrict (midpointSet I₁ I₂)) ∧
      0 < volume (suppOn φ (midpointSet I₁ I₂)) ∧
      MeasurableCase1 I₁ I₂ φ ψ₁ ψ₂ ∧ MeasurableCase2 I₁ I₂ φ ψ₁ ψ₂ ∧
      MeasurableCase3 I₁ I₂ φ ψ₁ ψ₂ ∧ DerivCase1 I₁ I₂ φ ψ₁ ψ₂ ∧
      DerivCase2 I₁ I₂ φ ψ₁ ψ₂ ∧ DerivCase3 I₁ I₂ φ ψ₁ ψ₂ := by
  intro I₁ I₂ φ ψ₁ ψ₂
  have hI : IsOpenInterval I₁ := isOpenInterval_Ioo (by norm_num)
  have hderiv : IsDerivOn φ (midpointSet I₁ I₂) := isDerivOn_bumpDeriv (1 / 2) _
  have hsupp : 0 < volume (suppOn φ (midpointSet I₁ I₂)) :=
    volume_suppOn_bumpDeriv_pos (c := 1 / 2) (R := 1) (by norm_num) (by norm_num)
  have hD1 : DerivCase1 I₁ I₂ φ ψ₁ ψ₂ := Or.inr ⟨0, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  have hD2 : DerivCase2 I₁ I₂ φ ψ₁ ψ₂ :=
    derivCase2_Ioo_one_bump_half (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have hD3 : DerivCase3 I₁ I₂ φ ψ₁ ψ₂ :=
    Or.inl (case3On_Ioo_one_bump_half (fun _ _ ↦ rfl) (fun _ _ ↦ rfl))
  refine ⟨hI, hI, fun x _ y _ ↦ by simp [ψ₁, ψ₂], hderiv,
    hderiv.nullMeasurable (hI.midpointSet hI).isOpen, hsupp,
    hD1.to_measurableCase1, hD2.to_measurableCase2, hD3, hD1, hD2, hD3⟩

/-- Explicit refutation of pairwise mutual exclusivity for the three unmodified measurable
classification cases `MeasurableCase1`, `MeasurableCase2`, and `MeasurableCase3`. -/
theorem thm_main_measurable_verbatim_exclusivity_false :
    ¬ ∀ (I₁ I₂ : Set ℝ), IsOpenInterval I₁ → IsOpenInterval I₂ →
      ∀ (φ ψ₁ ψ₂ : ℝ → ℝ), IsAltFuncEqSolution I₁ I₂ φ ψ₁ ψ₂ →
        NullMeasurable φ (volume.restrict (midpointSet I₁ I₂)) →
        ¬ (MeasurableCase1 I₁ I₂ φ ψ₁ ψ₂ ∧ MeasurableCase2 I₁ I₂ φ ψ₁ ψ₂) ∧
          ¬ (MeasurableCase1 I₁ I₂ φ ψ₁ ψ₂ ∧ MeasurableCase3 I₁ I₂ φ ψ₁ ψ₂) ∧
          ¬ (MeasurableCase2 I₁ I₂ φ ψ₁ ψ₂ ∧ MeasurableCase3 I₁ I₂ φ ψ₁ ψ₂) := by
  intro hall
  obtain ⟨hI₁, hI₂, hsol, _, hφ, _, hM1, hM2, _, _, _, _⟩ := thm_main_all_cases_overlap
  exact (hall _ _ hI₁ hI₂ _ _ _ hsol hφ).1 ⟨hM1, hM2⟩

/-- Explicit refutation of pairwise mutual exclusivity for the three unmodified derivative
classification cases `DerivCase1`, `DerivCase2`, and `DerivCase3`. -/
theorem thm_main_derivative_verbatim_exclusivity_false :
    ¬ ∀ (I₁ I₂ : Set ℝ), IsOpenInterval I₁ → IsOpenInterval I₂ →
      ∀ (φ ψ₁ ψ₂ : ℝ → ℝ), IsAltFuncEqSolution I₁ I₂ φ ψ₁ ψ₂ →
        IsDerivOn φ (midpointSet I₁ I₂) →
        ¬ (DerivCase1 I₁ I₂ φ ψ₁ ψ₂ ∧ DerivCase2 I₁ I₂ φ ψ₁ ψ₂) ∧
          ¬ (DerivCase1 I₁ I₂ φ ψ₁ ψ₂ ∧ DerivCase3 I₁ I₂ φ ψ₁ ψ₂) ∧
          ¬ (DerivCase2 I₁ I₂ φ ψ₁ ψ₂ ∧ DerivCase3 I₁ I₂ φ ψ₁ ψ₂) := by
  intro hall
  obtain ⟨hI₁, hI₂, hsol, hderiv, _, _, _, _, _, hD1, hD2, _⟩ := thm_main_all_cases_overlap
  exact (hall _ _ hI₁ hI₂ _ _ _ hsol hderiv).1 ⟨hD1, hD2⟩

/-- Counterexample showing non-exclusivity of Cases 2 and 3 even when Case 1 fails: on
`I₁ = I₂ = Set.Ioo (-1) 1`, taking `φ t = if t ≤ 1 / 2 then 0 else 2 * (t - 1 / 2)`, `ψ₁ ≡ 0`,
and `ψ₂ y = if y = 0 then 1 else 0` yields an everywhere-differentiable solution with strictly
positive support measure satisfying `¬ MeasurableCase1`, `¬ DerivCase1`, `MeasurableCase2`,
`MeasurableCase3`, `DerivCase2`, and `DerivCase3`. -/
theorem thm_main_case2_case3_overlap_not_case1 :
    let I₁ : Set ℝ := Set.Ioo (-1) 1
    let I₂ : Set ℝ := Set.Ioo (-1) 1
    let φ : ℝ → ℝ := fun t ↦ if t ≤ 1 / 2 then 0 else 2 * (t - 1 / 2)
    let ψ₁ : ℝ → ℝ := fun _ ↦ 0
    let ψ₂ : ℝ → ℝ := fun y ↦ if y = 0 then 1 else 0
    IsOpenInterval I₁ ∧ IsOpenInterval I₂ ∧ IsAltFuncEqSolution I₁ I₂ φ ψ₁ ψ₂ ∧
      IsDerivOn φ (midpointSet I₁ I₂) ∧
      NullMeasurable φ (volume.restrict (midpointSet I₁ I₂)) ∧
      0 < volume (suppOn φ (midpointSet I₁ I₂)) ∧
      ¬ MeasurableCase1 I₁ I₂ φ ψ₁ ψ₂ ∧ ¬ DerivCase1 I₁ I₂ φ ψ₁ ψ₂ ∧
      MeasurableCase2 I₁ I₂ φ ψ₁ ψ₂ ∧ MeasurableCase3 I₁ I₂ φ ψ₁ ψ₂ ∧
      DerivCase2 I₁ I₂ φ ψ₁ ψ₂ ∧ DerivCase3 I₁ I₂ φ ψ₁ ψ₂ := by
  intro I₁ I₂ φ ψ₁ ψ₂
  have hI : IsOpenInterval I₁ := isOpenInterval_Ioo (by norm_num)
  have hderiv : IsDerivOn φ (midpointSet I₁ I₂) := isDerivOn_bumpDeriv (1 / 2) _
  have hsupp : 0 < volume (suppOn φ (midpointSet I₁ I₂)) :=
    volume_suppOn_bumpDeriv_pos (c := 1 / 2) (R := 1) (by norm_num) (by norm_num)
  have hψ₂_pos : ∀ y ∈ Set.Ioo (0 : ℝ) 1, ψ₂ y = 0 := fun y hy ↦ ite_eq_right hy.1.ne'
  have hM1 : ¬ MeasurableCase1 I₁ I₂ φ ψ₁ ψ₂ := by
    rw [measurableCase1_iff]
    rintro (hvol | ⟨l, _, h2⟩)
    · exact hsupp.ne' hvol
    · have h0 : ψ₂ 0 = l := h2 0 (by norm_num [I₂])
      have hhalf : ψ₂ (1 / 2) = l := h2 (1 / 2) (by norm_num [I₂])
      simp only [ψ₂, ↓reduceIte] at h0
      norm_num [ψ₂] at hhalf
      linarith
  have hD2 : DerivCase2 I₁ I₂ φ ψ₁ ψ₂ :=
    derivCase2_Ioo_one_bump_half (fun _ _ ↦ rfl) hψ₂_pos
  have hD3 : DerivCase3 I₁ I₂ φ ψ₁ ψ₂ :=
    Or.inl (case3On_Ioo_one_bump_half (fun _ _ ↦ rfl) hψ₂_pos)
  refine ⟨hI, hI, ?_, hderiv, hderiv.nullMeasurable (hI.midpointSet hI).isOpen, hsupp,
    hM1, mt DerivCase1.to_measurableCase1 hM1, hD2.to_measurableCase2, hD3, hD2, hD3⟩
  intro x hx y _
  by_cases hy0 : y = 0
  · subst hy0
    have hmid : (x + 0) / 2 ≤ 1 / 2 := by linarith [hx.2]
    change bumpDeriv (1 / 2) ((x + 0) / 2) * (ψ₁ x - ψ₂ 0) = 0
    rw [bumpDeriv_of_le hmid, zero_mul]
  · simp [ψ₁, ψ₂, hy0]

/-! ### 4. Non-Degenerate Intended-Domain Witnesses -/

/-- Non-degenerate intended-domain witness on `I₁ = I₂ = Set.Ioo (-2) 2` with distinct end
values `l = 0 ≠ 1 = ν` and non-constant `ψ₁, ψ₂`, jointly satisfying `PropEndCase1Strict`,
`MeasurableCase2Strict`, and `DerivCase2Strict`. -/
theorem strict_case1_witness :
    let I₁ : Set ℝ := Set.Ioo (-2) 2
    let I₂ : Set ℝ := Set.Ioo (-2) 2
    let φ : ℝ → ℝ := fun u ↦ if -1 ≤ u then 0 else 2 * (-1 - u)
    let ψ₁ : ℝ → ℝ := fun x ↦ if x < 0 then 0 else if x ≤ 1 then 2 else 1
    let ψ₂ : ℝ → ℝ := fun y ↦ if y < 0 then 0 else if y ≤ 1 then 3 else 1
    let γ₁ : ℝ := -3 / 2
    let γ₂ : ℝ := -3 / 2
    IsOpenInterval I₁ ∧ IsOpenInterval I₂ ∧ IsAltFuncEqSolution I₁ I₂ φ ψ₁ ψ₂ ∧
      IsDerivOn φ (midpointSet I₁ I₂) ∧
      NullMeasurable φ (volume.restrict (midpointSet I₁ I₂)) ∧
      0 < volume (suppOn φ (midpointSet I₁ I₂)) ∧
      γ₁ ∈ I₁ ∧ γ₂ ∈ I₂ ∧
      (∀ δ > 0, 0 < volume (suppOn φ (midpointSet I₁ I₂) ∩
        Set.Icc ((γ₁ + γ₂) / 2) ((γ₁ + γ₂) / 2 + δ))) ∧
      PropEndCase1Strict I₁ I₂ ψ₁ ψ₂ γ₁ γ₂ ∧
      MeasurableCase2Strict I₁ I₂ φ ψ₁ ψ₂ ∧
      DerivCase2Strict I₁ I₂ φ ψ₁ ψ₂ := by
  intro I₁ I₂ φ ψ₁ ψ₂ γ₁ γ₂
  have hI : IsOpenInterval I₁ := isOpenInterval_Ioo (by norm_num)
  have hφ_of_ge : ∀ u : ℝ, -1 ≤ u → φ u = 0 := fun _ hu ↦ ite_eq_left hu
  have hφ_of_lt : ∀ u : ℝ, u < -1 → φ u = 2 * (-1 - u) :=
    fun _ hu ↦ ite_eq_right (not_le_of_gt hu)
  have hderiv : IsDerivOn φ (midpointSet I₁ I₂) := by
    let Φ : ℝ → ℝ := fun u ↦ if -1 ≤ u then 0 else -(-1 - u) ^ 2
    refine ⟨Φ, fun u _ ↦ ?_⟩
    rcases lt_trichotomy u (-1) with hlt | rfl | hgt
    · have hEq : Φ =ᶠ[𝓝 u] fun s ↦ -(-1 - s) ^ 2 := by
        filter_upwards [Iio_mem_nhds hlt] with s hs
        exact ite_eq_right (not_le_of_gt hs)
      have hd1 : HasDerivAt (fun s : ℝ ↦ -1 - s) (0 - 1) u :=
        (hasDerivAt_const u (-1 : ℝ)).sub (hasDerivAt_id u)
      have hmul : HasDerivAt (fun s : ℝ ↦ (-1 - s) * (-1 - s))
          ((0 - 1) * (-1 - u) + (-1 - u) * (0 - 1)) u := hd1.mul hd1
      have hfn : (fun s : ℝ ↦ -((-1 - s) * (-1 - s))) = fun s : ℝ ↦ -(-1 - s) ^ 2 := by
        ext s; ring
      have hval : -((0 - 1) * (-1 - u) + (-1 - u) * (0 - 1)) = 2 * (-1 - u) := by ring
      have hd : HasDerivAt (fun s : ℝ ↦ -(-1 - s) ^ 2) (2 * (-1 - u)) u :=
        hfn ▸ hval ▸ hmul.neg
      rw [hφ_of_lt u hlt]
      exact hd.congr_of_eventuallyEq hEq
    · rw [hφ_of_ge (-1) le_rfl, hasDerivAt_iff_tendsto_slope]
      have h0 : Filter.Tendsto (fun s : ℝ ↦ |s - (-1)|) (𝓝 (-1)) (𝓝 0) := by
        simpa [sub_self, abs_zero] using
          (continuous_id.sub (continuous_const : Continuous fun _ : ℝ ↦ (-1 : ℝ))).abs.tendsto (-1)
      refine squeeze_zero_norm (fun s ↦ ?_) (h0.mono_left nhdsWithin_le_nhds)
      have hΦm1 : Φ (-1) = 0 := ite_eq_left le_rfl
      rw [slope_def_field, hΦm1, sub_zero]
      rcases le_or_gt (-1) s with hms | hsm
      · have hΦs : Φ s = 0 := ite_eq_left hms
        simp [hΦs]
      · have hΦs : Φ s = -(-1 - s) ^ 2 := ite_eq_right (not_le_of_gt hsm)
        have hne : s - (-1) ≠ 0 := sub_ne_zero.mpr hsm.ne
        have hsq : -(-1 - s) ^ 2 = -(s - (-1)) * (s - (-1)) := by ring
        rw [hΦs, hsq, mul_div_cancel_right₀ _ hne, norm_neg, Real.norm_eq_abs]
    · have hEq : Φ =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hgt] with s hs
        exact ite_eq_left hs.le
      rw [hφ_of_ge u hgt.le]
      exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hEq
  have hsupp : 0 < volume (suppOn φ (midpointSet I₁ I₂)) := by
    refine lt_of_lt_of_le (volume_Ioo_pos (a := -2) (b := -1) (by norm_num)) (measure_mono ?_)
    intro u hu
    rw [mem_suppOn]
    refine ⟨mem_midpointSet_self ⟨hu.1, lt_trans hu.2 (by norm_num)⟩, ?_⟩
    rw [hφ_of_lt u hu.2]
    linarith [hu.2]
  have hnc₁ : ¬ ConstOn ψ₁ I₁ := by
    rintro ⟨c, hc⟩
    have ha : ψ₁ (-1) = c := hc (-1) (by norm_num [I₁])
    have hb : ψ₁ (1 / 2) = c := hc (1 / 2) (by norm_num [I₁])
    norm_num [ψ₁] at ha hb
    linarith
  have hnc₂ : ¬ ConstOn ψ₂ I₂ := by
    rintro ⟨c, hc⟩
    have ha : ψ₂ (-1) = c := hc (-1) (by norm_num [I₂])
    have hb : ψ₂ (1 / 2) = c := hc (1 / 2) (by norm_num [I₂])
    norm_num [ψ₂] at ha hb
    linarith
  have hPsub : Set.Ioo (-2 : ℝ) 0 ⊂ I₁ :=
    Set.ssubset_iff_subset_ne.mpr ⟨Set.Ioo_subset_Ioo_right (by norm_num), fun h ↦ by
      have h1 : (1 : ℝ) ∈ I₁ := by norm_num [I₁]
      rw [← h] at h1; norm_num at h1⟩
  have hψ₁U : ∀ x ∈ Set.Ioo (-2 : ℝ) 0, ψ₁ x = 0 := fun _ hx ↦ ite_eq_left hx.2
  have hψ₂U : ∀ y ∈ Set.Ioo (-2 : ℝ) 0, ψ₂ y = 0 := fun _ hy ↦ ite_eq_left hy.2
  have hψ₁V : ∀ x ∈ Set.Ioo (1 : ℝ) 2, ψ₁ x = 1 := fun x hx ↦ by
    have hx1 : ¬ x < 0 := not_lt.mpr (by linarith [hx.1])
    have hx2 : ¬ x ≤ 1 := not_le_of_gt hx.1
    simp [ψ₁, hx1, hx2]
  have hψ₂V : ∀ y ∈ Set.Ioo (1 : ℝ) 2, ψ₂ y = 1 := fun y hy ↦ by
    have hy1 : ¬ y < 0 := not_lt.mpr (by linarith [hy.1])
    have hy2 : ¬ y ≤ 1 := not_le_of_gt hy.1
    simp [ψ₂, hy1, hy2]
  have hPE1 : PropEndCase1 I₁ I₂ ψ₁ ψ₂ γ₁ γ₂ := by
    rw [propEndCase1_iff]
    refine ⟨0, Set.Ioo (-2) 0, Set.Ioo (-2) 0,
      isOpenInterval_Ioo (by norm_num), hPsub, by norm_num [γ₁],
      by rw [eInf_Ioo_of_lt (by norm_num), eInf_Ioo_of_lt (by norm_num)],
      isOpenInterval_Ioo (by norm_num), hPsub, by norm_num [γ₂],
      by rw [eInf_Ioo_of_lt (by norm_num), eInf_Ioo_of_lt (by norm_num)],
      hψ₁U, hψ₂U⟩
  have hD2 : DerivCase2 I₁ I₂ φ ψ₁ ψ₂ := by
    rw [derivCase2_iff]
    refine ⟨0, 1, ((0 : ℝ) : EReal), ((1 : ℝ) : EReal), ((0 : ℝ) : EReal), ((1 : ℝ) : EReal),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [eInf_Ioo_of_lt (by norm_num)]; exact EReal.coe_le_coe_iff.mpr (by norm_num)
    · exact EReal.coe_le_coe_iff.mpr (by norm_num)
    · rw [eSup_Ioo_of_lt (by norm_num)]; exact EReal.coe_le_coe_iff.mpr (by norm_num)
    · rw [eInf_Ioo_of_lt (by norm_num)]; exact EReal.coe_le_coe_iff.mpr (by norm_num)
    · exact EReal.coe_le_coe_iff.mpr (by norm_num)
    · rw [eSup_Ioo_of_lt (by norm_num)]; exact EReal.coe_le_coe_iff.mpr (by norm_num)
    · have hcl : IsClosed ((Subtype.val : Set.Ioo (-2 : ℝ) 2 → ℝ) ⁻¹'
          (Set.Ioo (-2) 2 \ (eIoo (eInf (Set.Ioo (-2) 2)) ((0 : ℝ) : EReal) ∪
            eIoo ((1 : ℝ) : EReal) (eSup (Set.Ioo (-2) 2))))) :=
        isClosed_preimage_sdiff_eIoo (Set.Ioo (-2) 2) _ _ _ _
      rw [eInf_Ioo_of_lt (by norm_num), eSup_Ioo_of_lt (by norm_num),
        eIoo_coe_coe, eIoo_coe_coe] at hcl ⊢
      have hUne : Set.Ioo (-2 : ℝ) 0 ≠ Set.Ioo (-2) 2 := by
        intro h; have h1 : (1 : ℝ) ∈ Set.Ioo (-2) 2 := by norm_num
        rw [← h] at h1; norm_num at h1
      have hVne : Set.Ioo (1 : ℝ) 2 ≠ Set.Ioo (-2) 2 := by
        intro h; have h0 : (0 : ℝ) ∈ Set.Ioo (-2) 2 := by norm_num
        rw [← h] at h0; norm_num at h0
      have hKeq : Set.Ioo (-2 : ℝ) 2 \ (Set.Ioo (-2) 0 ∪ Set.Ioo 1 2) = Set.Icc 0 1 := by
        ext x
        simp only [Set.mem_sdiff, Set.mem_union, Set.mem_Ioo, Set.mem_Icc, not_or, not_and, not_lt]
        constructor
        · rintro ⟨⟨hx2, hx2'⟩, hL, hR⟩
          exact ⟨hL hx2, by by_contra hgt; exact absurd hx2' (not_lt.mpr (hR (not_le.mp hgt)))⟩
        · rintro ⟨hx0, hx1⟩
          exact ⟨⟨by linarith, by linarith⟩, fun _ ↦ hx0, fun hgt ↦ absurd hgt (not_lt.mpr hx1)⟩
      have hKne : (Set.Ioo (-2 : ℝ) 2 \ (Set.Ioo (-2) 0 ∪ Set.Ioo 1 2)).Nonempty := by
        rw [hKeq]; exact ⟨0, by norm_num⟩
      refine ⟨hUne, hVne, hUne, hVne, Or.inl ⟨⟨-1, by norm_num⟩, ⟨-1, by norm_num⟩⟩,
        fun x hx y hy ↦ ⟨hψ₁U x hx, hψ₂U y hy⟩,
        fun x hx y hy ↦ ⟨hψ₁V x hx, hψ₂V y hy⟩,
        hKne, ?_, hcl, hKne, ?_, hcl, ?_⟩
      · rw [hKeq]; exact Set.ordConnected_Icc
      · rw [hKeq]; exact Set.ordConnected_Icc
      · intro u hu
        rw [hKeq] at hu
        rcases hu with ⟨k, hk, y, hy, rfl⟩ | ⟨x, hx, k, hk, rfl⟩
        · exact hφ_of_ge _ (by linarith [hk.1, hy.1])
        · exact hφ_of_ge _ (by linarith [hx.1, hk.1])
  have hφ_ne : ∃ u ∈ midpointSet I₁ I₂, φ u ≠ 0 := by
    refine ⟨-3 / 2, mem_midpointSet_self (by norm_num [I₁]), ?_⟩
    rw [hφ_of_lt _ (by norm_num)]
    norm_num
  have hmid : (γ₁ + γ₂) / 2 = -3 / 2 := by norm_num [γ₁, γ₂]
  refine ⟨hI, hI, ?_, hderiv, hderiv.nullMeasurable (hI.midpointSet hI).isOpen, hsupp,
    by norm_num [I₁, γ₁], by norm_num [I₂, γ₂], ?_, ⟨hPE1, hnc₁, hnc₂⟩,
    ⟨hD2.to_measurableCase2, hsupp, hnc₁, hnc₂⟩, ⟨hD2, hφ_ne, hnc₁, hnc₂⟩⟩
  · intro x hx y hy
    rcases lt_or_ge x 0 with hx0 | hx0
    · rcases lt_or_ge y 0 with hy0 | hy0
      · rw [hψ₁U x ⟨hx.1, hx0⟩, hψ₂U y ⟨hy.1, hy0⟩, sub_self, mul_zero]
      · rw [hφ_of_ge _ (by linarith [hx.1, hy0]), zero_mul]
    · rw [hφ_of_ge _ (by linarith [hx0, hy.1]), zero_mul]
  · rw [hmid]
    intro δ hδ
    have hlt : (-3 / 2 : ℝ) < min (-3 / 2 + δ) (-1) := lt_min (by linarith) (by norm_num)
    refine lt_of_lt_of_le (volume_Ioo_pos hlt) (measure_mono fun u hu ↦ ?_)
    have hu_lt1 : u < -1 := lt_of_lt_of_le hu.2 (min_le_right _ _)
    have hu_I : u ∈ I₁ := ⟨lt_trans (by norm_num) hu.1, lt_trans hu_lt1 (by norm_num)⟩
    refine ⟨mem_suppOn.mpr ⟨mem_midpointSet_self hu_I, ?_⟩, hu.1.le,
      le_trans hu.2.le (min_le_left _ _)⟩
    rw [hφ_of_lt u hu_lt1]
    linarith

/-- Non-degenerate intended-domain witness on `I₁ = I₂ = Set.Ioo (-2) 2` with distinct end
values `l = 0 ≠ 1 = ν` and non-constant `ψ₁, ψ₂`, jointly satisfying `PropEndCase2Strict`,
`MeasurableCase2Strict`, and `DerivCase2Strict`. -/
theorem strict_case2_witness :
    let I₁ : Set ℝ := Set.Ioo (-2) 2
    let I₂ : Set ℝ := Set.Ioo (-2) 2
    let φ : ℝ → ℝ := fun u ↦ if u ≤ 3 / 2 then 0 else 2 * (u - 3 / 2)
    let ψ₁ : ℝ → ℝ := fun x ↦ if x < -1 then 0 else if x ≤ 1 then 2 else 1
    let ψ₂ : ℝ → ℝ := fun y ↦ if y < -1 then 0 else if y ≤ 1 then 3 else 1
    let γ₁ : ℝ := 7 / 4
    let γ₂ : ℝ := 7 / 4
    IsOpenInterval I₁ ∧ IsOpenInterval I₂ ∧ IsAltFuncEqSolution I₁ I₂ φ ψ₁ ψ₂ ∧
      IsDerivOn φ (midpointSet I₁ I₂) ∧
      NullMeasurable φ (volume.restrict (midpointSet I₁ I₂)) ∧
      0 < volume (suppOn φ (midpointSet I₁ I₂)) ∧
      γ₁ ∈ I₁ ∧ γ₂ ∈ I₂ ∧
      (∀ δ > 0, 0 < volume (suppOn φ (midpointSet I₁ I₂) ∩
        Set.Icc ((γ₁ + γ₂) / 2) ((γ₁ + γ₂) / 2 + δ))) ∧
      PropEndCase2Strict I₁ I₂ ψ₁ ψ₂ γ₁ γ₂ ∧
      MeasurableCase2Strict I₁ I₂ φ ψ₁ ψ₂ ∧
      DerivCase2Strict I₁ I₂ φ ψ₁ ψ₂ := by
  intro I₁ I₂ φ ψ₁ ψ₂ γ₁ γ₂
  have hI : IsOpenInterval I₁ := isOpenInterval_Ioo (by norm_num)
  have hderiv : IsDerivOn φ (midpointSet I₁ I₂) := isDerivOn_bumpDeriv (3 / 2) _
  have hsupp : 0 < volume (suppOn φ (midpointSet I₁ I₂)) :=
    volume_suppOn_bumpDeriv_pos (c := 3 / 2) (R := 2) (by norm_num) (by norm_num)
  have hnc₁ : ¬ ConstOn ψ₁ I₁ := by
    rintro ⟨c, hc⟩
    have ha : ψ₁ (-3 / 2) = c := hc (-3 / 2) (by norm_num [I₁])
    have hb : ψ₁ 0 = c := hc 0 (by norm_num [I₁])
    norm_num [ψ₁] at ha hb
    linarith
  have hnc₂ : ¬ ConstOn ψ₂ I₂ := by
    rintro ⟨c, hc⟩
    have ha : ψ₂ (-3 / 2) = c := hc (-3 / 2) (by norm_num [I₂])
    have hb : ψ₂ 0 = c := hc 0 (by norm_num [I₂])
    norm_num [ψ₂] at ha hb
    linarith
  have hQsub : Set.Ioo (1 : ℝ) 2 ⊂ I₁ :=
    Set.ssubset_iff_subset_ne.mpr ⟨Set.Ioo_subset_Ioo_left (by norm_num), fun h ↦ by
      have h0 : (0 : ℝ) ∈ I₁ := by norm_num [I₁]
      rw [← h] at h0; norm_num at h0⟩
  have hψ₁V : ∀ x ∈ Set.Ioo (1 : ℝ) 2, ψ₁ x = 1 := fun x hx ↦ by
    have hx1 : ¬ x < -1 := by linarith [hx.1]
    have hx2 : ¬ x ≤ 1 := not_le_of_gt hx.1
    simp [ψ₁, hx1, hx2]
  have hψ₂V : ∀ y ∈ Set.Ioo (1 : ℝ) 2, ψ₂ y = 1 := fun y hy ↦ by
    have hy1 : ¬ y < -1 := by linarith [hy.1]
    have hy2 : ¬ y ≤ 1 := not_le_of_gt hy.1
    simp [ψ₂, hy1, hy2]
  have hPE2 : PropEndCase2 I₁ I₂ ψ₁ ψ₂ γ₁ γ₂ := by
    rw [propEndCase2_iff]
    refine ⟨1, Set.Ioo 1 2, Set.Ioo 1 2,
      isOpenInterval_Ioo (by norm_num), hQsub, by norm_num [γ₁],
      by rw [eSup_Ioo_of_lt (by norm_num), eSup_Ioo_of_lt (by norm_num)],
      isOpenInterval_Ioo (by norm_num), hQsub, by norm_num [γ₂],
      by rw [eSup_Ioo_of_lt (by norm_num), eSup_Ioo_of_lt (by norm_num)],
      hψ₁V, hψ₂V⟩
  have hD2 : DerivCase2 I₁ I₂ φ ψ₁ ψ₂ := by
    rw [derivCase2_iff]
    refine ⟨0, 1, ((-1 : ℝ) : EReal), ((1 : ℝ) : EReal), ((-1 : ℝ) : EReal), ((1 : ℝ) : EReal),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [eInf_Ioo_of_lt (by norm_num)]; exact EReal.coe_le_coe_iff.mpr (by norm_num)
    · exact EReal.coe_le_coe_iff.mpr (by norm_num)
    · rw [eSup_Ioo_of_lt (by norm_num)]; exact EReal.coe_le_coe_iff.mpr (by norm_num)
    · rw [eInf_Ioo_of_lt (by norm_num)]; exact EReal.coe_le_coe_iff.mpr (by norm_num)
    · exact EReal.coe_le_coe_iff.mpr (by norm_num)
    · rw [eSup_Ioo_of_lt (by norm_num)]; exact EReal.coe_le_coe_iff.mpr (by norm_num)
    · have hcl : IsClosed ((Subtype.val : Set.Ioo (-2 : ℝ) 2 → ℝ) ⁻¹'
          (Set.Ioo (-2) 2 \ (eIoo (eInf (Set.Ioo (-2) 2)) ((-1 : ℝ) : EReal) ∪
            eIoo ((1 : ℝ) : EReal) (eSup (Set.Ioo (-2) 2))))) :=
        isClosed_preimage_sdiff_eIoo (Set.Ioo (-2) 2) _ _ _ _
      rw [eInf_Ioo_of_lt (by norm_num), eSup_Ioo_of_lt (by norm_num),
        eIoo_coe_coe, eIoo_coe_coe] at hcl ⊢
      have hUne : Set.Ioo (-2 : ℝ) (-1) ≠ Set.Ioo (-2) 2 := by
        intro h; have h0 : (0 : ℝ) ∈ Set.Ioo (-2) 2 := by norm_num
        rw [← h] at h0; norm_num at h0
      have hVne : Set.Ioo (1 : ℝ) 2 ≠ Set.Ioo (-2) 2 := by
        intro h; have h0 : (0 : ℝ) ∈ Set.Ioo (-2) 2 := by norm_num
        rw [← h] at h0; norm_num at h0
      have hKeq : Set.Ioo (-2 : ℝ) 2 \ (Set.Ioo (-2) (-1) ∪ Set.Ioo 1 2) = Set.Icc (-1) 1 := by
        ext x
        simp only [Set.mem_sdiff, Set.mem_union, Set.mem_Ioo, Set.mem_Icc, not_or, not_and, not_lt]
        constructor
        · rintro ⟨⟨hx2, hx2'⟩, hL, hR⟩
          exact ⟨hL hx2, by by_contra hgt; exact absurd hx2' (not_lt.mpr (hR (not_le.mp hgt)))⟩
        · rintro ⟨hx1, hx1'⟩
          exact ⟨⟨by linarith, by linarith⟩, fun _ ↦ hx1, fun hgt ↦ absurd hgt (not_lt.mpr hx1')⟩
      have hKne : (Set.Ioo (-2 : ℝ) 2 \ (Set.Ioo (-2) (-1) ∪ Set.Ioo 1 2)).Nonempty := by
        rw [hKeq]; exact ⟨0, by norm_num⟩
      refine ⟨hUne, hVne, hUne, hVne, Or.inl ⟨⟨-3 / 2, by norm_num⟩, ⟨-3 / 2, by norm_num⟩⟩,
        fun x hx y hy ↦ ⟨ite_eq_left hx.2, ite_eq_left hy.2⟩,
        fun x hx y hy ↦ ⟨hψ₁V x hx, hψ₂V y hy⟩,
        hKne, ?_, hcl, hKne, ?_, hcl, ?_⟩
      · rw [hKeq]; exact Set.ordConnected_Icc
      · rw [hKeq]; exact Set.ordConnected_Icc
      · intro u hu
        rw [hKeq] at hu
        rcases hu with ⟨k, hk, y, hy, rfl⟩ | ⟨x, hx, k, hk, rfl⟩
        · exact bumpDeriv_of_le (by linarith [hk.2, hy.2])
        · exact bumpDeriv_of_le (by linarith [hx.2, hk.2])
  have hφ_ne : ∃ u ∈ midpointSet I₁ I₂, φ u ≠ 0 := by
    refine ⟨7 / 4, mem_midpointSet_self (by norm_num [I₁]), ?_⟩
    change bumpDeriv (3 / 2) (7 / 4) ≠ 0
    rw [bumpDeriv_of_gt (by norm_num)]
    norm_num
  have hmid : (γ₁ + γ₂) / 2 = 7 / 4 := by norm_num [γ₁, γ₂]
  refine ⟨hI, hI, ?_, hderiv, hderiv.nullMeasurable (hI.midpointSet hI).isOpen, hsupp,
    by norm_num [I₁, γ₁], by norm_num [I₂, γ₂], ?_, ⟨hPE2, hnc₁, hnc₂⟩,
    ⟨hD2.to_measurableCase2, hsupp, hnc₁, hnc₂⟩, ⟨hD2, hφ_ne, hnc₁, hnc₂⟩⟩
  · intro x hx y hy
    rcases le_or_gt x 1 with hx1 | hx1
    · change bumpDeriv (3 / 2) ((x + y) / 2) * (ψ₁ x - ψ₂ y) = 0
      rw [bumpDeriv_of_le (by linarith [hx1, hy.2]), zero_mul]
    · rcases le_or_gt y 1 with hy1 | hy1
      · change bumpDeriv (3 / 2) ((x + y) / 2) * (ψ₁ x - ψ₂ y) = 0
        rw [bumpDeriv_of_le (by linarith [hx.2, hy1]), zero_mul]
      · rw [hψ₁V x ⟨hx1, hx.2⟩, hψ₂V y ⟨hy1, hy.2⟩, sub_self, mul_zero]
  · rw [hmid]
    exact forall_volume_suppOn_inter_Icc_pos (φ := φ) (R := (2 : ℝ)) (s := (7 / 4 : ℝ))
      (by norm_num) (by norm_num) (fun u hu ↦ by
        change bumpDeriv (3 / 2) u ≠ 0
        rw [bumpDeriv_of_gt (by linarith [hu.1])]
        linarith [hu.1])

/-- Non-degenerate intended-domain witness on `I₁ = I₂ = Set.Ioo (-2) 2` with constant
`ψ₁ ≡ 0` and non-constant step `ψ₂`, jointly satisfying `Case3OnStrict`, `MeasurableCase3Strict`,
and `DerivCase3Strict`. -/
theorem strict_case3_witness :
    let I₁ : Set ℝ := Set.Ioo (-2) 2
    let I₂ : Set ℝ := Set.Ioo (-2) 2
    let φ : ℝ → ℝ := fun u ↦ if u ≤ 1 then 0 else 2 * (u - 1)
    let ψ₁ : ℝ → ℝ := fun _ ↦ 0
    let ψ₂ : ℝ → ℝ := fun y ↦ if y ≤ 0 then 1 else 0
    IsOpenInterval I₁ ∧ IsOpenInterval I₂ ∧ IsAltFuncEqSolution I₁ I₂ φ ψ₁ ψ₂ ∧
      IsDerivOn φ (midpointSet I₁ I₂) ∧
      NullMeasurable φ (volume.restrict (midpointSet I₁ I₂)) ∧
      0 < volume (suppOn φ (midpointSet I₁ I₂)) ∧
      Case3OnStrict I₂ I₁ φ ψ₂ ψ₁ ∧
      MeasurableCase3Strict I₁ I₂ φ ψ₁ ψ₂ ∧
      DerivCase3Strict I₁ I₂ φ ψ₁ ψ₂ := by
  intro I₁ I₂ φ ψ₁ ψ₂
  have hI : IsOpenInterval I₁ := isOpenInterval_Ioo (by norm_num)
  have hderiv : IsDerivOn φ (midpointSet I₁ I₂) := isDerivOn_bumpDeriv 1 _
  have hsupp : 0 < volume (suppOn φ (midpointSet I₁ I₂)) :=
    volume_suppOn_bumpDeriv_pos (c := 1) (R := 2) (by norm_num) (by norm_num)
  have hnc₂ : ¬ ConstOn ψ₂ I₂ := by
    rintro ⟨c, hc⟩
    have ha : ψ₂ 0 = c := hc 0 (by norm_num [I₂])
    have hb : ψ₂ 1 = c := hc 1 (by norm_num [I₂])
    norm_num [ψ₂] at ha hb
    linarith
  have hC3 : Case3On I₂ I₁ φ ψ₂ ψ₁ := by
    rw [case3On_iff]
    refine ⟨0, fun _ _ ↦ rfl, {Set.Ioo (0 : ℝ) 2}, Set.countable_singleton _,
      Set.pairwise_singleton _ _, ?_, ?_, ?_, ?_⟩
    · rintro U rfl
      refine ⟨isOpenInterval_Ioo (by norm_num), Set.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩⟩
      · exact Set.Ioo_subset_Ioo_left (by norm_num)
      · intro h; have h0 : (0 : ℝ) ∈ I₂ := by norm_num [I₂]
        rw [← h] at h0; exact (lt_irrefl (0 : ℝ)) h0.1
    · rw [Set.sUnion_singleton]
      intro h; have h0 : (0 : ℝ) ∈ I₂ := by norm_num [I₂]
      rw [← h] at h0; exact (lt_irrefl (0 : ℝ)) h0.1
    · rw [Set.sUnion_singleton]
      intro z hz
      exact ite_eq_right (not_le_of_gt hz.1)
    · rw [Set.sUnion_singleton]
      rintro t ⟨y, hy, x, hx, rfl⟩
      have hy0 : y ≤ 0 := by
        by_contra hy_gt
        exact hy.2 ⟨lt_of_not_ge hy_gt, hy.1.2⟩
      exact bumpDeriv_of_le (by linarith [hy0, hx.2])
  have hC3Strict : Case3OnStrict I₂ I₁ φ ψ₂ ψ₁ := ⟨hC3, hsupp, hnc₂⟩
  have hφ_ne : ∃ u ∈ midpointSet I₁ I₂, φ u ≠ 0 := by
    refine ⟨3 / 2, mem_midpointSet_self (by norm_num [I₁]), ?_⟩
    change bumpDeriv 1 (3 / 2) ≠ 0
    rw [bumpDeriv_of_gt (by norm_num)]
    norm_num
  refine ⟨hI, hI, ?_, hderiv, hderiv.nullMeasurable (hI.midpointSet hI).isOpen, hsupp,
    hC3Strict, Or.inl hC3Strict, ⟨Or.inl ⟨hC3, hnc₂⟩, hφ_ne⟩⟩
  intro x hx y _
  rcases le_or_gt y 0 with hy0 | hy0
  · change bumpDeriv 1 ((x + y) / 2) * (ψ₁ x - ψ₂ y) = 0
    rw [bumpDeriv_of_le (by linarith [hx.2, hy0]), zero_mul]
  · simp [ψ₁, ψ₂, not_le_of_gt hy0]

/-- Non-degenerate intended-domain witness on `I₁ = I₂ = Set.Ioo (-2) 2` with constant
`ψ₁ ≡ 0` and non-constant step `ψ₂`, jointly satisfying `PropEndCase3`,
`Case3OnIndexedStrict`, `MeasurableCase3IndexedStrict`, and `DerivCase3IndexedStrict`. -/
theorem strict_case3_indexed_witness :
    let I₁ : Set ℝ := Set.Ioo (-2) 2
    let I₂ : Set ℝ := Set.Ioo (-2) 2
    let φ : ℝ → ℝ := fun u ↦ if u ≤ 1 then 0 else 2 * (u - 1)
    let ψ₁ : ℝ → ℝ := fun _ ↦ 0
    let ψ₂ : ℝ → ℝ := fun y ↦ if y ≤ 0 then 1 else 0
    IsOpenInterval I₁ ∧ IsOpenInterval I₂ ∧ IsAltFuncEqSolution I₁ I₂ φ ψ₁ ψ₂ ∧
      IsDerivOn φ (midpointSet I₁ I₂) ∧
      NullMeasurable φ (volume.restrict (midpointSet I₁ I₂)) ∧
      0 < volume (suppOn φ (midpointSet I₁ I₂)) ∧
      PropEndCase3 I₁ I₂ ψ₁ ψ₂ ∧
      Case3OnIndexedStrict I₂ I₁ φ ψ₂ ψ₁ ∧
      MeasurableCase3IndexedStrict I₁ I₂ φ ψ₁ ψ₂ ∧
      DerivCase3IndexedStrict I₁ I₂ φ ψ₁ ψ₂ := by
  intro I₁ I₂ φ ψ₁ ψ₂
  obtain ⟨hI₁, hI₂, hsol, hderiv, hmeas, hsupp, ⟨hC3, hsupp', hnc₂⟩, _, ⟨_, u, huJ, hφu⟩⟩ :=
    strict_case3_witness
  have hP3 : PropEndCase3 I₁ I₂ ψ₁ ψ₂ := propEndCase3_iff.mpr (Or.inl ⟨0, fun _ _ ↦ rfl⟩)
  have hC3Idx : Case3OnIndexed I₂ I₁ φ ψ₂ ψ₁ :=
    hC3.to_indexed ⟨u, midpointSet_comm I₁ I₂ ▸ huJ, hφu⟩
  have hC3IdxStrict : Case3OnIndexedStrict I₂ I₁ φ ψ₂ ψ₁ :=
    case3OnIndexedStrict_iff.mpr ⟨hC3Idx, hsupp', hnc₂⟩
  exact ⟨hI₁, hI₂, hsol, hderiv, hmeas, hsupp, hP3, hC3IdxStrict,
    measurableCase3IndexedStrict_iff.mpr (Or.inl hC3IdxStrict),
    derivCase3IndexedStrict_iff.mpr ⟨Or.inl ⟨hC3Idx, hnc₂⟩, u, huJ, hφu⟩⟩

/-- Non-degenerate intended-domain witness for `lemm_locally_constant` on
`I₁ = I₂ = Set.Ioo (-2) 2` with non-singleton closed interval `K = Set.Icc (3 / 2) (7 / 4)`,
center `s = 13 / 8`, and non-constant `ψ₁, ψ₂` agreeing with `1` on `K` and `reflectSet K {s}`. -/
theorem lemm_locally_constant_witness :
    let I₁ : Set ℝ := Set.Ioo (-2) 2
    let I₂ : Set ℝ := Set.Ioo (-2) 2
    let φ : ℝ → ℝ := fun u ↦ if u ≤ 3 / 2 then 0 else 2 * (u - 3 / 2)
    let ψ₁ : ℝ → ℝ := fun x ↦ if x < -1 then 0 else if x ≤ 1 then 2 else 1
    let ψ₂ : ℝ → ℝ := fun y ↦ if y < -1 then 0 else if y ≤ 1 then 3 else 1
    let s : ℝ := 13 / 8
    let K : Set ℝ := Set.Icc (3 / 2) (7 / 4)
    IsOpenInterval I₁ ∧ IsOpenInterval I₂ ∧ IsAltFuncEqSolution I₁ I₂ φ ψ₁ ψ₂ ∧
      NullMeasurable φ (volume.restrict (midpointSet I₁ I₂)) ∧
      (∀ δ : ℝ, 0 < δ → 0 < volume (suppOn φ (midpointSet I₁ I₂) ∩ Set.Icc s (s + δ))) ∧
      K.Nonempty ∧ ¬ K.Subsingleton ∧ K.OrdConnected ∧ K ⊆ I₁ ∧
      reflectSet K {s} ⊆ I₂ ∧ ¬ ConstOn ψ₁ I₁ ∧ ¬ ConstOn ψ₂ I₂ ∧
      ∃ l : ℝ, (∀ x ∈ K, ψ₁ x = l) ∧ (∀ y ∈ reflectSet K {s}, ψ₂ y = l) := by
  intro I₁ I₂ φ ψ₁ ψ₂ s K
  have hI : IsOpenInterval I₁ := isOpenInterval_Ioo (by norm_num)
  have hderiv : IsDerivOn φ (midpointSet I₁ I₂) := isDerivOn_bumpDeriv (3 / 2) _
  have hnc₁ : ¬ ConstOn ψ₁ I₁ := by
    rintro ⟨c, hc⟩
    have ha : ψ₁ (-3 / 2) = c := hc (-3 / 2) (by norm_num [I₁])
    have hb : ψ₁ 0 = c := hc 0 (by norm_num [I₁])
    norm_num [ψ₁] at ha hb
    linarith
  have hnc₂ : ¬ ConstOn ψ₂ I₂ := by
    rintro ⟨c, hc⟩
    have ha : ψ₂ (-3 / 2) = c := hc (-3 / 2) (by norm_num [I₂])
    have hb : ψ₂ 0 = c := hc 0 (by norm_num [I₂])
    norm_num [ψ₂] at ha hb
    linarith
  have hψ₁_one : ∀ x ∈ Set.Ioo (1 : ℝ) 2, ψ₁ x = 1 := fun x hx ↦ by
    have hx1 : ¬ x < -1 := by linarith [hx.1]
    have hx2 : ¬ x ≤ 1 := not_le_of_gt hx.1
    simp [ψ₁, hx1, hx2]
  have hψ₂_one : ∀ y ∈ Set.Ioo (1 : ℝ) 2, ψ₂ y = 1 := fun y hy ↦ by
    have hy1 : ¬ y < -1 := by linarith [hy.1]
    have hy2 : ¬ y ≤ 1 := not_le_of_gt hy.1
    simp [ψ₂, hy1, hy2]
  have hK_nsub : ¬ K.Subsingleton := by
    intro hsub
    have heq := hsub (show (3 / 2 : ℝ) ∈ K by norm_num [K]) (show (7 / 4 : ℝ) ∈ K by norm_num [K])
    norm_num at heq
  have hKI₁ : K ⊆ I₁ := fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hKrefl : reflectSet K {s} ⊆ I₂ := by
    intro y hy
    rw [mem_reflectSet_singleton_iff] at hy
    exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
  refine ⟨hI, hI, ?_, hderiv.nullMeasurable (hI.midpointSet hI).isOpen, ?_,
    ⟨3 / 2, by norm_num [K]⟩, hK_nsub, Set.ordConnected_Icc, hKI₁, hKrefl, hnc₁, hnc₂,
    1, fun x hx ↦ hψ₁_one x ⟨by linarith [hx.1], by linarith [hx.2]⟩, fun y hy ↦ ?_⟩
  · intro x hx y hy
    rcases le_or_gt x 1 with hx1 | hx1
    · change bumpDeriv (3 / 2) ((x + y) / 2) * (ψ₁ x - ψ₂ y) = 0
      rw [bumpDeriv_of_le (by linarith [hx1, hy.2]), zero_mul]
    · rcases le_or_gt y 1 with hy1 | hy1
      · change bumpDeriv (3 / 2) ((x + y) / 2) * (ψ₁ x - ψ₂ y) = 0
        rw [bumpDeriv_of_le (by linarith [hx.2, hy1]), zero_mul]
      · rw [hψ₁_one x ⟨hx1, hx.2⟩, hψ₂_one y ⟨hy1, hy.2⟩, sub_self, mul_zero]
  · refine forall_volume_suppOn_inter_Icc_pos (φ := φ) (R := (2 : ℝ)) (s := s)
      (by norm_num [s]) (by norm_num [s]) (fun u hu ↦ ?_)
    have hu_gt : 3 / 2 < u := by dsimp [s] at hu; linarith [hu.1]
    change bumpDeriv (3 / 2) u ≠ 0
    rw [bumpDeriv_of_gt hu_gt]
    linarith
  · rw [mem_reflectSet_singleton_iff] at hy
    exact hψ₂_one y ⟨by dsimp [s] at hy; linarith [hy.2], by dsimp [s] at hy; linarith [hy.1]⟩

/-- Non-degenerate intended-domain witness for `lemm_derivative_ae00` on `J = Set.Ioo (-1) 1`
with globally non-trivial antiderivative `Φ = bumpAntideriv 2` and derivative `φ = bumpDeriv 2`
vanishing identically on `J` while remaining nonzero on `(2, ∞)`. -/
theorem lemm_derivative_ae00_witness :
    let J : Set ℝ := Set.Ioo (-1) 1
    let Φ : ℝ → ℝ := fun x ↦ if x ≤ 2 then 0 else (x - 2) ^ 2
    let φ : ℝ → ℝ := fun x ↦ if x ≤ 2 then 0 else 2 * (x - 2)
    IsOpenInterval J ∧ (∀ x ∈ J, HasDerivAt Φ (φ x) x) ∧
      (∀ᵐ x ∂volume.restrict J, φ x = 0) ∧ Φ 3 ≠ 0 ∧ φ 3 ≠ 0 ∧
      ∀ x ∈ J, φ x = 0 := by
  intro J Φ φ
  have hφ0 : ∀ x ∈ J, φ x = 0 := fun x hx ↦ bumpDeriv_of_le (by linarith [hx.2])
  exact ⟨isOpenInterval_Ioo (by norm_num), fun x _ ↦ hasDerivAt_bumpAntideriv 2 x,
    ae_restrict_of_forall_mem measurableSet_Ioo hφ0, by norm_num [Φ], by norm_num [φ], hφ0⟩

end Papers.arxiv_2508_17118
