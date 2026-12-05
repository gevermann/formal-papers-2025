module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Lee, Francisco Pernice, Amit
   Rajaraman, Ilias Zadik, "The Fundamental Limits of Recovering Planted Subgraphs",
   arXiv:2503.15723v1, https://arxiv.org/abs/2503.15723v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_15723.MonotoneDuality
public import PaperLib.Combinatorics.BooleanFunction.ExpectationThreshold

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Fractional Expectation Thresholds and General Minimax Upper Bound (`arxiv-2503.15723`)

Formalizes the bridge from `psiThresh k 𝒜 0` to `BooleanFunction.fractionalExpectationThreshold`,
explicit bounds `0 < (2 * 𝒜.ncard)⁻¹ ≤ psiThresh k 𝒜 q ≤ (1 / 2) ^ (1 / k) < 1`, and the
general possibility theorem `thm:gen`(b) (`non-sparse_iz.tex:420-423`, `appendix_iz.tex:585-615`).

## Main declarations

- `Papers.«arxiv-2503.15723».psiThresh_zero_eq_fractionalExpectationThreshold`
- `Papers.«arxiv-2503.15723».psiThresh_le_half_rpow`, `le_psiThresh_of_uniform`,
  `psiThresh_pos_of_uniform`
- `Papers.«arxiv-2503.15723».thm_gen_upper`, `thm_gen_upper_fin`

## Source correspondence

- `non-sparse_iz.tex:69-80, 391-423`, `appendix_iz.tex:585-615`.
-/

@[expose] public section

namespace Papers.arxiv_2503_15723

open MeasureTheory ProbabilityTheory SimpleGraph unitInterval
open scoped ENNReal Finset ProbabilityTheory

/-! ### 1. `dfn:frac_exp` Bridge and Explicit Bounds on `psiThresh` -/

section PsiThreshBridge

lemma fracCoverHalfThresh_nonneg {X : Type*} [Fintype X] [DecidableEq X] (S : Finset X)
    (w : Finset X → ℝ) : 0 ≤ fracCoverHalfThresh S w :=
  fracCoverHalfThresh_def S w ▸ Real.sSup_nonneg fun _ hp ↦ hp.1.1

lemma fracCoverHalfThresh_le_one {X : Type*} [Fintype X] [DecidableEq X] (S : Finset X)
    (w : Finset X → ℝ) : fracCoverHalfThresh S w ≤ 1 :=
  fracCoverHalfThresh_def S w ▸ Real.sSup_le (fun _ hp ↦ hp.1.2) zero_le_one

lemma isQFracCover_indicator_univ {X : Type*} [DecidableEq X] {k : ℕ}
    {𝒜 : Set (Finset X)} [DecidablePred (· ∈ 𝒜)] (hunif : ∀ A ∈ 𝒜, A.card = k)
    {q : ℝ} (hq : q < 1) {S : Finset X} :
    IsQFracCover k 𝒜 q S (fun T ↦ if S ⊆ T ∧ T ∈ 𝒜 then (1 : ℝ) else 0) := by
  rw [isQFracCover_def]
  refine ⟨fun T ↦ by split_ifs <;> constructor <;> norm_num, fun T hT ↦ ?_, fun A hA hSA ↦ ?_⟩
  · split_ifs at hT with hc
    · exact ⟨hc.1, by rw [hunif T hc.2]; exact mul_le_of_le_one_left (Nat.cast_nonneg k) hq.le⟩
    · exact absurd rfl hT
  · simpa [hSA, hA] using Finset.single_le_sum (f := fun T ↦ if S ⊆ T ∧ T ∈ 𝒜 then (1 : ℝ) else 0)
      (fun _ _ ↦ by split_ifs <;> norm_num) (Finset.mem_powerset_self A)

private lemma isFractionallyPSmall_upperClosure_iff {X : Type*} [Fintype X] [DecidableEq X]
    (k : ℕ) (𝒜 : Finset (Finset X)) {p : ℝ} (hp : 0 ≤ p) :
    BooleanFunction.IsFractionallyPSmall p (BooleanFunction.upperClosureFamily 𝒜) ↔
      ∃ w : Finset X → ℝ,
        IsQFracCover k (𝒜 : Set (Finset X)) 0 ∅ w ∧ fracCoverEnergy ∅ w p ≤ 1 / 2 := by
  rw [BooleanFunction.isFractionallyPSmall_iff]
  refine ⟨fun ⟨g, hg0, hcov, henergy⟩ ↦ ⟨fun T ↦ min 1 (g T),
      (isQFracCover_def k _ 0 ∅ _).mpr ⟨fun T ↦ ⟨le_min zero_le_one (hg0 T), min_le_left _ _⟩,
        fun T _ ↦ ⟨Finset.empty_subset T, by simp⟩, fun A hA _ ↦ ?_⟩, ?_⟩,
    fun ⟨w, hw, henergy⟩ ↦ ?_⟩
  · by_cases hex : ∃ T₀ ∈ A.powerset, 1 ≤ g T₀
    · obtain ⟨T₀, hT₀, hgT₀⟩ := hex
      linarith [Finset.single_le_sum (f := fun T ↦ min 1 (g T))
        (fun T _ ↦ le_min zero_le_one (hg0 T)) hT₀, min_eq_left hgT₀]
    · push Not at hex; rw [Finset.sum_congr rfl fun T hT ↦ min_eq_right (hex T hT).le]
      exact hcov A (BooleanFunction.mem_upperClosureFamily_iff.mpr ⟨A, hA, subset_rfl⟩)
  · rw [fracCoverEnergy_def]; refine (Finset.sum_le_sum fun T _ ↦ ?_).trans henergy
    simpa [Finset.sdiff_empty] using
      mul_le_mul_of_nonneg_right (min_le_right (1 : ℝ) (g T)) (pow_nonneg hp T.card)
  · rw [isQFracCover_def] at hw
    refine ⟨w, fun T ↦ (hw.1 T).1, fun B hB ↦ ?_,
      by simpa [fracCoverEnergy_def, Finset.sdiff_empty] using henergy⟩
    obtain ⟨A, hA, hAB⟩ := BooleanFunction.mem_upperClosureFamily_iff.mp hB
    exact (hw.2.2 A hA (Finset.empty_subset A)).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.powerset_mono.mpr hAB) fun T _ _ ↦ (hw.1 T).1)

/-- Bridge to `dfn:frac_exp` (`non-sparse_iz.tex:69-80, 406-408`): `psiThresh k 𝒜 0` equals
`BooleanFunction.fractionalExpectationThreshold` of the upper closure of `𝒜`. -/
theorem psiThresh_zero_eq_fractionalExpectationThreshold {X : Type*} [Fintype X] [DecidableEq X]
    (k : ℕ) (𝒜 : Finset (Finset X)) : psiThresh k (𝒜 : Set (Finset X)) 0 =
      BooleanFunction.fractionalExpectationThreshold (BooleanFunction.upperClosureFamily 𝒜) := by
  rw [psiThresh_of_lt_one _ _ zero_lt_one, BooleanFunction.fractionalExpectationThreshold_def,
    show {S : Finset X | (S.card : ℝ) ≤ (0 : ℝ) * (k : ℝ)} = {∅} by ext; simp,
    Set.image_singleton, csInf_singleton]
  have h1 : IsQFracCover k (𝒜 : Set (Finset X)) 0 ∅ (fun _ ↦ 1) :=
    (isQFracCover_def k _ 0 ∅ _).mpr ⟨fun _ ↦ ⟨zero_le_one, le_rfl⟩,
      fun T _ ↦ ⟨Finset.empty_subset T, by simp⟩, fun A _ _ ↦ by
        rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, mul_one]
        exact_mod_cast Nat.one_le_two_pow⟩
  have hWb : BddAbove
      ((fracCoverHalfThresh ∅) '' {w | IsQFracCover k (𝒜 : Set (Finset X)) 0 ∅ w}) :=
    ⟨1, by rintro _ ⟨w, _, rfl⟩; exact fracCoverHalfThresh_le_one ∅ w⟩
  have hB2 : BddAbove {p : ℝ | p ∈ Set.Icc (0 : ℝ) 1 ∧
      BooleanFunction.IsFractionallyPSmall p (BooleanFunction.upperClosureFamily 𝒜)} :=
    ⟨1, fun _ h ↦ h.1.2⟩
  refine le_antisymm (csSup_le (Set.Nonempty.image _ ⟨_, h1⟩) ?_) (Real.sSup_le (fun p hp ↦ ?_)
    (Real.sSup_nonneg fun _ ⟨w, _, hw⟩ ↦ hw ▸ fracCoverHalfThresh_nonneg ∅ w))
  · rintro _ ⟨w, hw, rfl⟩; rw [fracCoverHalfThresh_def]
    exact Real.sSup_le (fun p hp ↦ le_csSup hB2
      ⟨hp.1, (isFractionallyPSmall_upperClosure_iff k 𝒜 hp.1.1).mpr ⟨w, hw, hp.2⟩⟩)
      (Real.sSup_nonneg fun _ hp ↦ hp.1.1)
  · obtain ⟨w, hw, he⟩ := (isFractionallyPSmall_upperClosure_iff k 𝒜 hp.1.1).mp hp.2
    exact (fracCoverHalfThresh_def ∅ w ▸ le_csSup (⟨1, fun _ h ↦ h.1.2⟩ :
      BddAbove {p | p ∈ Set.Icc (0 : ℝ) 1 ∧ fracCoverEnergy ∅ w p ≤ 1 / 2})
      ⟨hp.1, he⟩).trans (le_csSup hWb ⟨w, hw, rfl⟩)

/-- Nonnegativity of `psiThresh k 𝒜 q` for every family `𝒜` and `q ∈ ℝ`. -/
lemma psiThresh_nonneg {X : Type*} [Fintype X] [DecidableEq X] (k : ℕ) (𝒜 : Set (Finset X))
    (q : ℝ) : 0 ≤ psiThresh k 𝒜 q := by
  rw [psiThresh_def]; split_ifs
  · exact le_rfl
  · exact Real.sInf_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸
      Real.sSup_nonneg fun _ ⟨w, _, hw⟩ ↦ hw ▸ fracCoverHalfThresh_nonneg _ w

/-- Upper bound `psiThresh k 𝒜 q ≤ (1 / 2) ^ (1 / k)` (`non-sparse_iz.tex:391-404`). -/
theorem psiThresh_le_half_rpow {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ} (hk : 0 < k)
    {𝒜 : Set (Finset X)} (hAne : 𝒜.Nonempty) (hunif : ∀ A ∈ 𝒜, A.card = k)
    {q : ℝ} (hq : q ∈ Set.Ico (0 : ℝ) 1) : psiThresh k 𝒜 q ≤ (1 / 2 : ℝ) ^ (1 / (k : ℝ)) := by
  rw [psiThresh_of_lt_one _ _ hq.2]
  have hB : BddBelow ((fun S : Finset X ↦ sSup ((fracCoverHalfThresh S) ''
      {w | IsQFracCover k 𝒜 q S w})) '' {S : Finset X | (S.card : ℝ) ≤ q * (k : ℝ)}) :=
    ⟨0, fun _ ⟨_, _, h⟩ ↦ h ▸ Real.sSup_nonneg fun _ ⟨w, _, hw⟩ ↦
      hw ▸ fracCoverHalfThresh_nonneg _ w⟩
  refine (csInf_le hB ⟨∅, by simp [mul_nonneg hq.1 (Nat.cast_nonneg k)], rfl⟩).trans ?_
  have h01 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (1 / (k : ℝ)) := by positivity
  refine Real.sSup_le (fun _ ⟨w, hw, hweq⟩ ↦ hweq ▸ ?_) h01
  rw [fracCoverHalfThresh_def]; refine Real.sSup_le (fun p hp ↦ ?_) h01
  obtain ⟨A₀, hA₀⟩ := hAne; have hw0 := ((isQFracCover_def k 𝒜 q ∅ w).mp hw).1
  have hcov_k : p ^ k ≤ ∑ T ∈ A₀.powerset, w T * p ^ k := by
    simpa [Finset.sum_mul] using mul_le_mul_of_nonneg_right
      (((isQFracCover_def k 𝒜 q ∅ w).mp hw).2.2 A₀ hA₀ (Finset.empty_subset A₀))
      (pow_nonneg hp.1.1 k)
  have hpk_le : p ^ k ≤ 1 / 2 := hcov_k.trans <|
    (Finset.sum_le_sum fun T hT ↦ mul_le_mul_of_nonneg_left ((Finset.sdiff_empty (s := T)).symm ▸
      pow_le_pow_of_le_one hp.1.1 hp.1.2 ((Finset.card_le_card (Finset.mem_powerset.mp hT)).trans_eq
      (hunif A₀ hA₀))) (hw0 T).1).trans <| (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) fun T _ _ ↦ mul_nonneg (hw0 T).1 (pow_nonneg hp.1.1 _)).trans
      (fracCoverEnergy_def ∅ w p ▸ hp.2)
  have hrpow := Real.rpow_le_rpow (pow_nonneg hp.1.1 k) hpk_le (by positivity : (0 : ℝ) ≤ 1 / k)
  rwa [← Real.rpow_natCast, ← Real.rpow_mul hp.1.1,
    mul_one_div_cancel (Nat.cast_pos.mpr hk).ne', Real.rpow_one] at hrpow

/-- Strict upper bound `psiThresh k 𝒜 q < 1` for nonempty `k`-uniform families (`k > 0`). -/
lemma psiThresh_lt_one {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ} (hk : 0 < k)
    {𝒜 : Set (Finset X)} (hAne : 𝒜.Nonempty) (hunif : ∀ A ∈ 𝒜, A.card = k)
    {q : ℝ} (hq : q ∈ Set.Ico (0 : ℝ) 1) : psiThresh k 𝒜 q < 1 :=
  (psiThresh_le_half_rpow hk hAne hunif hq).trans_lt <|
    Real.rpow_lt_one (by norm_num) (by norm_num) (one_div_pos.mpr (Nat.cast_pos.mpr hk))

/-- Explicit positive lower bound `(2 * 𝒜.ncard)⁻¹ ≤ psiThresh k 𝒜 q`. -/
theorem le_psiThresh_of_uniform {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ} (hk : 0 < k)
    {𝒜 : Set (Finset X)} (hAne : 𝒜.Nonempty) (hunif : ∀ A ∈ 𝒜, A.card = k)
    {q : ℝ} (hq : q ∈ Set.Ico (0 : ℝ) 1) : (2 * (𝒜.ncard : ℝ))⁻¹ ≤ psiThresh k 𝒜 q := by
  classical
  let 𝒜f := (Set.toFinite 𝒜).toFinset
  have hcard_ge : (1 : ℝ) ≤ (𝒜f.card : ℝ) := by
    obtain ⟨A₀, hA₀⟩ := hAne
    exact_mod_cast Finset.Nonempty.card_pos ⟨A₀, (Set.Finite.mem_toFinset _).mpr hA₀⟩
  let p₀ : ℝ := (2 * (𝒜f.card : ℝ))⁻¹; have hp₀_pos : 0 < p₀ := by positivity
  have hp₀_le1 : p₀ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  rw [psiThresh_of_lt_one _ _ hq.2]
  refine le_csInf (Set.Nonempty.image _ ⟨∅, by simp [mul_nonneg hq.1 (Nat.cast_nonneg k)]⟩) ?_
  rintro _ ⟨S, hS, rfl⟩; let w : Finset X → ℝ := fun T ↦ if S ⊆ T ∧ T ∈ 𝒜 then 1 else 0
  have hS_lt_k : S.card < k := by
    exact_mod_cast lt_of_le_of_lt hS ((mul_lt_iff_lt_one_left (Nat.cast_pos.mpr hk)).mpr hq.2)
  have henergy : fracCoverEnergy S w p₀ ≤ 1 / 2 := by
    rw [fracCoverEnergy_def, ← Finset.sum_subset (Finset.subset_univ 𝒜f) fun T _ hT ↦ by
      simp [w, show T ∉ 𝒜 from fun h ↦ hT ((Set.Finite.mem_toFinset _).mpr h)]]
    refine (Finset.sum_le_sum (g := fun _ ↦ p₀) fun T _ ↦ ?_).trans_eq <|
      by rw [Finset.sum_const, nsmul_eq_mul]; dsimp only [p₀]; field_simp
    dsimp only [w]; split_ifs with hST
    · rw [one_mul]; refine (pow_le_pow_of_le_one hp₀_pos.le hp₀_le1 ?_).trans_eq (pow_one _)
      rw [Finset.card_sdiff_of_subset hST.1, hunif T hST.2]; omega
    · rw [zero_mul]; exact hp₀_pos.le
  exact (show (2 * (𝒜.ncard : ℝ))⁻¹ = p₀ by
      simp [p₀, 𝒜f, Set.ncard_eq_toFinset_card 𝒜 (Set.toFinite 𝒜)]) ▸
    (fracCoverHalfThresh_def S w ▸ le_csSup (⟨1, fun _ h ↦ h.1.2⟩ :
      BddAbove {p | p ∈ Set.Icc (0 : ℝ) 1 ∧ fracCoverEnergy S w p ≤ 1 / 2})
      ⟨⟨hp₀_pos.le, hp₀_le1⟩, henergy⟩).trans
      (le_csSup ⟨1, by rintro _ ⟨w', _, rfl⟩; exact fracCoverHalfThresh_le_one S w'⟩
        ⟨w, isQFracCover_indicator_univ hunif hq.2, rfl⟩)

/-- Strict positivity `0 < psiThresh k 𝒜 q` for nonempty `k`-uniform families (`k > 0`). -/
theorem psiThresh_pos_of_uniform {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ} (hk : 0 < k)
    {𝒜 : Set (Finset X)} (hAne : 𝒜.Nonempty) (hunif : ∀ A ∈ 𝒜, A.card = k)
    {q : ℝ} (hq : q ∈ Set.Ico (0 : ℝ) 1) : 0 < psiThresh k 𝒜 q :=
  have h𝒜_pos : 0 < 𝒜.ncard := (Set.ncard_pos (Set.toFinite 𝒜)).mpr hAne
  lt_of_lt_of_le (by positivity) (le_psiThresh_of_uniform hk hAne hunif hq)

end PsiThreshBridge

/-! ### 2. General Minimax Upper Bound (`thm:gen`(b)) -/

section ThmGenUpper

private lemma exists_fracCover_half_le {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ} (hk : 0 < k)
    {𝒜 : Set (Finset X)} (hAne : 𝒜.Nonempty) (hunif : ∀ A ∈ 𝒜, A.card = k)
    {q : ℝ} (hq : q ∈ Set.Ico (0 : ℝ) 1) {S : Finset X} (hS : (S.card : ℝ) ≤ q * (k : ℝ)) :
    ∃ w : Finset X → ℝ, IsQFracCover k 𝒜 q S w ∧
      fracCoverEnergy S w (psiThresh k 𝒜 q / 2) ≤ 1 / 2 := by
  classical
  have hψ_pos := psiThresh_pos_of_uniform hk hAne hunif hq
  have hle : psiThresh k 𝒜 q ≤ sSup ((fracCoverHalfThresh S) '' {w | IsQFracCover k 𝒜 q S w}) :=
    psiThresh_of_lt_one k 𝒜 hq.2 ▸ csInf_le ⟨0, fun _ ⟨_, _, h⟩ ↦ h ▸ Real.sSup_nonneg
      fun _ ⟨w, _, hw⟩ ↦ hw ▸ fracCoverHalfThresh_nonneg _ w⟩ ⟨S, hS, rfl⟩
  obtain ⟨_, ⟨w, hw, rfl⟩, hw_gt⟩ := exists_lt_of_lt_csSup
    (Set.Nonempty.image _ ⟨_, isQFracCover_indicator_univ hunif hq.2⟩)
    ((half_lt_self hψ_pos).trans_le hle)
  have hE_ne : {p : ℝ | p ∈ Set.Icc (0 : ℝ) 1 ∧ fracCoverEnergy S w p ≤ 1 / 2}.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hs0 : fracCoverHalfThresh S w = 0 := by rw [fracCoverHalfThresh_def, hemp, Real.sSup_empty]
    linarith
  obtain ⟨r, hr, hr_gt⟩ := exists_lt_of_lt_csSup hE_ne (fracCoverHalfThresh_def S w ▸ hw_gt)
  refine ⟨w, hw, ?_⟩; have hr_en := hr.2; rw [fracCoverEnergy_def] at hr_en ⊢
  exact (Finset.sum_le_sum fun T _ ↦ mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hr_gt.le _)
    (((isQFracCover_def k 𝒜 q S w).mp hw).1 T).1).trans hr_en

private lemma two_pow_mul_rpow_le {δ r : ℝ} (hδ : 0 < δ) (hr0 : 0 ≤ r)
    (hr1 : r ≤ (1 / 2 : ℝ) ^ (2 / δ)) {k m : ℕ} (hm : 1 ≤ m) (hmk : δ * (k : ℝ) ≤ (m : ℝ)) :
    (2 : ℝ) ^ k * r ^ m ≤ (2 : ℝ) ^ (2 / δ) * r := by
  have hr_le1 : r ≤ 1 := hr1.trans (Real.rpow_le_one (by norm_num) (by norm_num) (by positivity))
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · rw [zero_pow (by omega), mul_zero, mul_zero]
  · by_cases hdk : δ * (k : ℝ) ≤ 2
    · exact mul_le_mul (Real.rpow_natCast (2 : ℝ) k ▸ Real.rpow_le_rpow_of_exponent_le
        (by norm_num) ((le_div_iff₀' hδ).mpr hdk)) ((pow_le_pow_of_le_one hr0 hr_le1 hm).trans_eq
        (pow_one r)) (pow_nonneg hr0 m) (by positivity)
    · push Not at hdk
      have hrm_le := Real.rpow_natCast r m ▸ Real.rpow_le_rpow_of_exponent_ge hr_pos hr_le1 hmk
      have hrδ_le : r ^ (δ / 2) ≤ 1 / 2 :=
        (Real.rpow_le_rpow hr0 hr1 (by positivity)).trans_eq <| by
          rw [← Real.rpow_mul (by norm_num), show (2 / δ) * (δ / 2) = 1 by field_simp [hδ.ne'],
            Real.rpow_one]
      have h2k_le : (2 : ℝ) ^ k * r ^ (δ * (k : ℝ) / 2) ≤ 1 := by
        rw [show δ * (k : ℝ) / 2 = (δ / 2) * (k : ℝ) by ring, Real.rpow_mul hr0,
          ← Real.rpow_natCast (2 : ℝ) k, ← Real.mul_rpow (by norm_num) (by positivity)]
        exact Real.rpow_le_one (by positivity) (by linarith) (Nat.cast_nonneg k)
      have hr_tail : r ^ (δ * (k : ℝ) / 2) ≤ r :=
        (Real.rpow_le_rpow_of_exponent_ge hr_pos hr_le1 (by linarith)).trans_eq (Real.rpow_one r)
      have hprod : (2 : ℝ) ^ k * r ^ m ≤ 1 * r :=
        (mul_le_mul_of_nonneg_left (hrm_le.trans_eq (by rw [← Real.rpow_add hr_pos, add_halves]))
          (by positivity)).trans <| (by ring : (2 : ℝ) ^ k * (r ^ (δ * (k : ℝ) / 2) *
          r ^ (δ * (k : ℝ) / 2)) = ((2 : ℝ) ^ k * r ^ (δ * (k : ℝ) / 2)) *
          r ^ (δ * (k : ℝ) / 2)).symm ▸ mul_le_mul h2k_le hr_tail (by positivity) zero_le_one
      exact hprod.trans (mul_le_mul_of_nonneg_right (Real.one_le_rpow (by norm_num) (by positivity))
        hr0)

private lemma bad_event_prob_le {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ}
    (hk : 0 < k) {𝒜 : Set (Finset X)} (hAne : 𝒜.Nonempty) (hunif : ∀ A ∈ 𝒜, A.card = k)
    {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) q)
    (π : Measure (Finset X)) [IsProbabilityMeasure π] (hπ : ∀ᵐ A ∂π, A ∈ 𝒜) {p : unitInterval}
    (hratio : (p : ℝ) / psiThresh k 𝒜 q ≤ (1 / 2) * (1 / 2 : ℝ) ^ (2 / δ)) :
    (plantedSubsetJoint X π p).real
        {ω : Finset X × Finset X |
          ∃ A' ∈ 𝒜, A' ⊆ ω.2 ∧ ((ω.1 ∩ A').card : ℝ) ≤ (q - δ) * (k : ℝ)} ≤
      (2 : ℝ) ^ (2 / δ) * (2 * (p : ℝ) / psiThresh k 𝒜 q) := by
  classical
  let ψ := psiThresh k 𝒜 q; have hψ_pos := psiThresh_pos_of_uniform hk hAne hunif ⟨hq.1.le, hq.2⟩
  let r : ℝ := 2 * (p : ℝ) / ψ
  have hr0 : 0 ≤ r := div_nonneg (mul_nonneg (by norm_num) p.2.1) hψ_pos.le
  have hr1 : r ≤ (1 / 2 : ℝ) ^ (2 / δ) := by
    dsimp only [r]; rw [show (2 * (p : ℝ)) / ψ = 2 * ((p : ℝ) / ψ) by ring]; linarith
  have hr_le1 := hr1.trans (Real.rpow_le_one (by norm_num) (by norm_num) (div_nonneg zero_le_two
    hδ.1.le))
  let Bad : Set (Finset X × Finset X) :=
    {ω | ∃ A' ∈ 𝒜, A' ⊆ ω.2 ∧ ((ω.1 ∩ A').card : ℝ) ≤ (q - δ) * (k : ℝ)}
  rw [plantedSubsetJoint_real_event]
  have hA_bound : ∀ A ∈ 𝒜, (bernoulliFinsetMeasure X p).real {B | (A, A ∪ B) ∈ Bad} ≤
      (2 : ℝ) ^ (2 / δ) * r := fun A hA ↦ by
    let 𝒮A := A.powerset.filter (fun S ↦ (S.card : ℝ) ≤ (q - δ) * (k : ℝ))
    have hw_exists : ∀ S : Finset X, ∃ w : Finset X → ℝ, ((S.card : ℝ) ≤ (q - δ) * (k : ℝ) →
        IsQFracCover k 𝒜 q S w ∧ fracCoverEnergy S w (ψ / 2) ≤ 1 / 2) := fun S ↦ by
      by_cases hS : (S.card : ℝ) ≤ (q - δ) * (k : ℝ)
      · obtain ⟨w, hw, he⟩ := exists_fracCover_half_le hk hAne hunif ⟨hq.1.le, hq.2⟩
          (hS.trans (mul_le_mul_of_nonneg_right (by linarith [hδ.1]) (Nat.cast_nonneg k)))
        exact ⟨w, fun _ ↦ ⟨hw, he⟩⟩
      · exact ⟨fun _ ↦ 0, fun h ↦ absurd h hS⟩
    choose wS hwS using hw_exists
    have hwS_nn : ∀ S ∈ 𝒮A, ∀ T, 0 ≤ wS S T := fun S hS T ↦
      ((isQFracCover_def k 𝒜 q S _).mp (hwS S (Finset.mem_filter.mp hS).2).1).1 T |>.1
    have hpt : ∀ B : Finset X, ({B' | (A, A ∪ B') ∈ Bad}).indicator (fun _ ↦ (1 : ℝ)) B ≤
        ∑ S ∈ 𝒮A, ∑ T : Finset X, if T \ S ⊆ B then wS S T else 0 := fun B ↦ by
      have hnn : ∀ S ∈ 𝒮A, 0 ≤ ∑ T : Finset X, if T \ S ⊆ B then wS S T else 0 := fun S hS ↦
        Finset.sum_nonneg fun T _ ↦ by split_ifs; exacts [hwS_nn S hS T, le_rfl]
      by_cases hB : (A, A ∪ B) ∈ Bad
      · simp only [Set.indicator_of_mem (show B ∈ {B' | (A, A ∪ B') ∈ Bad} from hB)]
        obtain ⟨A', hA', hA'sub, hcard⟩ := hB; let S₀ := A ∩ A'
        have hS₀ : S₀ ∈ 𝒮A := Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr Finset.inter_subset_left, hcard⟩
        have hcov := ((isQFracCover_def k 𝒜 q S₀ _).mp
          (hwS S₀ hcard).1).2.2 A' hA' Finset.inter_subset_right
        refine (hcov.trans ((Finset.sum_le_sum fun T hT ↦ ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun T _ _ ↦ by
            split_ifs; exacts [hwS_nn S₀ hS₀ T, le_rfl]))).trans
          (Finset.single_le_sum hnn hS₀)
        have hTS₀ : T \ S₀ ⊆ B := fun x hx ↦ by
          have hx' := Finset.mem_sdiff.mp hx; have hxA' := Finset.mem_powerset.mp hT hx'.1
          exact (Finset.mem_union.mp (hA'sub hxA')).resolve_left
            fun h ↦ hx'.2 (Finset.mem_inter.mpr ⟨h, hxA'⟩)
        simp [hTS₀]
      · rw [Set.indicator_of_notMem (show B ∉ {B' | (A, A ∪ B') ∈ Bad} from hB)]
        exact Finset.sum_nonneg hnn
    have hintB : (bernoulliFinsetMeasure X p).real {B | (A, A ∪ B) ∈ Bad} ≤
        ∑ S ∈ 𝒮A, fracCoverEnergy S (wS S) (p : ℝ) := by
      let _ := measFinset X
      have hmeas : MeasurableSet ({B : Finset X | (A, A ∪ B) ∈ Bad}) :=
        (Set.toFinite _).measurableSet
      rw [← integral_indicator_one hmeas]
      refine (integral_mono_ae Integrable.of_finite Integrable.of_finite
        (ae_of_all _ hpt)).trans_eq ?_
      rw [integral_fintype Integrable.of_finite]; simp_rw [smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [Finset.sum_comm, fracCoverEnergy_def]; refine Finset.sum_congr rfl fun T _ ↦ ?_
      rw [← integral_bernoulli_ite_subset p (T \ S) (wS S T), integral_fintype Integrable.of_finite]
      exact Finset.sum_congr rfl fun B _ ↦ by split_ifs <;> simp [smul_eq_mul]
    let m₀ := Nat.ceil (δ * (k : ℝ))
    have hS_term : ∀ S ∈ 𝒮A, fracCoverEnergy S (wS S) (p : ℝ) ≤ r ^ m₀ * (1 / 2) := fun S hS ↦ by
      obtain ⟨hwS1, hwS2⟩ := hwS S (Finset.mem_filter.mp hS).2
      have hp_eq : (p : ℝ) = r * (ψ / 2) := by dsimp only [r, ψ]; field_simp [hψ_pos.ne']
      refine (show fracCoverEnergy S (wS S) (p : ℝ) ≤ r ^ m₀ * fracCoverEnergy S (wS S) (ψ / 2) by
        rw [fracCoverEnergy_def, fracCoverEnergy_def, hp_eq, Finset.mul_sum]
        refine Finset.sum_le_sum fun T _ ↦ ?_
        by_cases hw0 : wS S T = 0; · simp [hw0]
        obtain ⟨hST, _⟩ := ((isQFracCover_def k 𝒜 q S _).mp hwS1).2.1 T hw0
        have hm₀_le : m₀ ≤ (T \ S).card := Nat.ceil_le.mpr <| by
          rw [Finset.card_sdiff_of_subset hST, Nat.cast_sub (Finset.card_le_card hST)]
          linarith [(Finset.mem_filter.mp hS).2]
        rw [mul_pow]
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (pow_le_pow_of_le_one hr0 hr_le1 hm₀_le) (by positivity))
          (((isQFracCover_def k 𝒜 q S _).mp hwS1).1 T).1).trans_eq (by ring)).trans
        (mul_le_mul_of_nonneg_left hwS2 (pow_nonneg hr0 m₀))
    have hcard_le : (𝒮A.card : ℝ) ≤ (2 : ℝ) ^ k := by
      exact_mod_cast (Finset.card_filter_le _ _).trans ((Finset.card_powerset A).trans
        (by rw [hunif A hA])).le
    exact (hintB.trans (Finset.sum_le_sum hS_term)).trans <|
      (by rw [Finset.sum_const, nsmul_eq_mul]; nlinarith [pow_nonneg hr0 m₀] :
        ∑ _S ∈ 𝒮A, (r ^ m₀ * (1 / 2)) ≤ (2 : ℝ) ^ k * r ^ m₀).trans
      (two_pow_mul_rpow_le hδ.1 hr0 hr1 (Nat.ceil_pos.mpr (mul_pos hδ.1 (Nat.cast_pos.mpr hk)))
        (Nat.le_ceil _))
  refine (Finset.sum_le_sum fun A _ ↦
    if hpi : π.real {A} = 0 then by simp [hpi] else
      mul_le_mul_of_nonneg_left (hA_bound A (ae_mem_of_prior_support hπ hpi))
        measureReal_nonneg).trans_eq ?_
  let _ := measFinset X
  rw [← Finset.sum_mul, sum_measureReal_singleton, Finset.coe_univ, probReal_univ, one_mul]

private lemma minimaxRate_le_of_ratio_le {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ}
    (hk : 0 < k) {𝒜 : Set (Finset X)} (hAne : 𝒜.Nonempty) (hunif : ∀ A ∈ 𝒜, A.card = k)
    {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) q)
    {p : unitInterval} (hratio : (p : ℝ) / psiThresh k 𝒜 q ≤ (1 / 2) * (1 / 2 : ℝ) ^ (2 / δ)) :
    minimaxRate k 𝒜 p ≤ 1 - q + δ + (2 : ℝ) ^ (2 / δ) * (2 * (p : ℝ) / psiThresh k 𝒜 q) := by
  classical
  have hψ_pos := psiThresh_pos_of_uniform hk hAne hunif ⟨hq.1.le, hq.2⟩
  have hterm_nn : 0 ≤ (2 : ℝ) ^ (2 / δ) * (2 * (p : ℝ) / psiThresh k 𝒜 q) :=
    mul_nonneg (Real.rpow_nonneg (by norm_num) _)
      (div_nonneg (mul_nonneg (by norm_num) p.2.1) hψ_pos.le)
  rw [minimaxRate_def]
  refine Real.sSup_le (fun _ ⟨π, _, hπ, hEq⟩ ↦ hEq ▸ ?_) (by linarith [hq.2, hδ.1])
  let μ := plantedSubsetJoint X π p
  let Bad : Set (Finset X × Finset X) :=
    {ω | ∃ A' ∈ 𝒜, A' ⊆ ω.2 ∧ ((ω.1 ∩ A').card : ℝ) ≤ (q - δ) * (k : ℝ)}
  have hgood_ae : (fun ω : Finset X × Finset X ↦
      if ω ∈ Bad then (0 : ℝ) else (q - δ) * (k : ℝ)) ≤ᵐ[μ]
      fun ω ↦ (subsetPosteriorNorm π ω.2)⁻¹ *
        ∑ A' : Finset X with A' ⊆ ω.2, π.real {A'} * ((ω.1 ∩ A').card : ℝ) := by
    filter_upwards [ae_pos_subsetPosteriorNorm π p] with ω hZ
    split_ifs with hbad
    · exact mul_nonneg (inv_nonneg.mpr hZ.le) (Finset.sum_nonneg fun _ _ ↦
        mul_nonneg measureReal_nonneg (Nat.cast_nonneg _))
    · have hle : subsetPosteriorNorm π ω.2 * ((q - δ) * (k : ℝ)) ≤
          ∑ A' : Finset X with A' ⊆ ω.2, π.real {A'} * ((ω.1 ∩ A').card : ℝ) := by
        rw [subsetPosteriorNorm_def, Finset.sum_mul]; refine Finset.sum_le_sum fun A' hA' ↦ ?_
        by_cases hpi : π.real {A'} = 0; · simp [hpi]
        have hgt : (q - δ) * (k : ℝ) < ((ω.1 ∩ A').card : ℝ) := by
          by_contra hnot; push Not at hnot
          exact hbad ⟨A', ae_mem_of_prior_support hπ hpi, (Finset.mem_filter.mp hA').2, hnot⟩
        exact mul_le_mul_of_nonneg_left hgt.le measureReal_nonneg
      rw [← le_div_iff₀' hZ] at hle; simpa [div_eq_inv_mul] using hle
  have hint_good : ∫ ω, (if ω ∈ Bad then (0 : ℝ) else (q - δ) * (k : ℝ)) ∂μ =
      ((q - δ) * (k : ℝ)) * (1 - μ.real Bad) := by
    rw [show (fun ω : Finset X × Finset X ↦ if ω ∈ Bad then (0 : ℝ) else (q - δ) * (k : ℝ)) =
        Badᶜ.indicator (fun _ ↦ (q - δ) * (k : ℝ)) by ext ω; by_cases h : ω ∈ Bad <;> simp [h],
      integral_indicator (MeasurableSet.of_discrete.compl), setIntegral_const, smul_eq_mul,
      measureReal_compl MeasurableSet.of_discrete, probReal_univ, mul_comm]
  have hnish_le : (q - δ) * (1 - μ.real Bad) ≤ 1 - plantedSubsetMMSE X k π p := by
    have hint_mono := integral_mono_ae Integrable.of_finite Integrable.of_finite hgood_ae
    rw [hint_good] at hint_mono; have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    rw [nishimori_plantedSubset hk π (ae_card_of_uniform_prior hunif hπ) p]
    have hdiv := mul_le_mul_of_nonneg_left hint_mono (show (0 : ℝ) ≤ 1 / k by positivity)
    have heq : (1 / (k : ℝ)) * (((q - δ) * (k : ℝ)) * (1 - μ.real Bad)) =
        (q - δ) * (1 - μ.real Bad) := by field_simp [hkpos.ne']
    linarith
  have hbad_bound := bad_event_prob_le hk hAne hunif hq hδ π hπ hratio
  have hprob_ge : (q - δ) * (1 - μ.real Bad) ≥ q - δ - μ.real Bad := by
    nlinarith [measureReal_nonneg (μ := μ) (s := Bad), show q - δ ≤ 1 by linarith [hq.2, hδ.1]]
  linarith

/-- **`thm:gen`(b)** (`non-sparse_iz.tex:420-423`, `appendix_iz.tex:585-615`): if `p_N / ψ_q → 0`
for a sequence of nonempty `k_N`-uniform families (`k_N > 0` eventually, `q ∈ [0, 1)`), then
`limsup_N MinMax(𝒜_N, p_N) ≤ 1 - q`. -/
theorem thm_gen_upper {X : ℕ → Type*} [∀ N, Fintype (X N)] [∀ N, DecidableEq (X N)]
    (k : ℕ → ℕ) (hk : ∀ᶠ N in Filter.atTop, 0 < k N)
    (𝒜 : ∀ N, Set (Finset (X N))) (hAne : ∀ N, (𝒜 N).Nonempty)
    (hunif : ∀ N, ∀ A ∈ 𝒜 N, A.card = k N) {q : ℝ} (hq : q ∈ Set.Ico (0 : ℝ) 1)
    (p : ℕ → unitInterval)
    (hp : Filter.Tendsto (fun N ↦ (p N : ℝ) / psiThresh (k N) (𝒜 N) q)
      Filter.atTop (nhds 0)) :
    Filter.limsup (fun N ↦ minimaxRate (k N) (𝒜 N) (p N)) Filter.atTop ≤ 1 - q := by
  have hcob := Filter.isCoboundedUnder_le_of_le Filter.atTop fun N ↦
    minimaxRate_nonneg (k N) (𝒜 N) (p N)
  rcases eq_or_lt_of_le hq.1 with rfl | hq_pos
  · exact Filter.limsup_le_of_le hcob (Filter.Eventually.of_forall fun N ↦ by
      simpa using minimaxRate_le_one (k N) (hunif N) (p N))
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let δ : ℝ := min (ε / 2) (q / 2)
    have hδ : δ ∈ Set.Ioo (0 : ℝ) q :=
      ⟨lt_min (half_pos hε) (half_pos hq_pos), (min_le_right _ _).trans_lt (half_lt_self hq_pos)⟩
    let C : ℝ := (2 : ℝ) ^ (2 / δ) * 2; have hC_pos : 0 < C := by positivity
    let η : ℝ := min ((1 / 2) * (1 / 2 : ℝ) ^ (2 / δ)) ((ε / 2) / C)
    refine Filter.limsup_le_of_le hcob ?_
    filter_upwards [hk, hp.eventually (Iio_mem_nhds (by positivity : 0 < η))] with N hkN hr'
    have hle := minimaxRate_le_of_ratio_le hkN (hAne N) (hunif N) ⟨hq_pos, hq.2⟩ hδ
      (hr'.le.trans (min_le_left _ _))
    have hC_le : (2 : ℝ) ^ (2 / δ) * (2 * (p N : ℝ) / psiThresh (k N) (𝒜 N) q) ≤ ε / 2 :=
      (by dsimp only [C]; ring : (2 : ℝ) ^ (2 / δ) * (2 * (p N : ℝ) / psiThresh (k N) (𝒜 N) q) =
          C * ((p N : ℝ) / psiThresh (k N) (𝒜 N) q)).symm ▸
        (mul_le_mul_of_nonneg_left (hr'.le.trans (min_le_right _ _)) hC_pos.le).trans_eq
          (mul_div_cancel₀ (ε / 2) hC_pos.ne')
    have hδ_le : δ ≤ ε / 2 := min_le_left _ _; linarith

/-- **`thm:gen`(b)** specialized to `Fin N`. -/
theorem thm_gen_upper_fin (k : ℕ → ℕ) (hk : ∀ᶠ N in Filter.atTop, 0 < k N)
    (𝒜 : ∀ N, Set (Finset (Fin N))) (hAne : ∀ N, (𝒜 N).Nonempty)
    (hunif : ∀ N, ∀ A ∈ 𝒜 N, A.card = k N) {q : ℝ} (hq : q ∈ Set.Ico (0 : ℝ) 1)
    (p : ℕ → unitInterval)
    (hp : Filter.Tendsto (fun N ↦ (p N : ℝ) / psiThresh (k N) (𝒜 N) q)
      Filter.atTop (nhds 0)) :
    Filter.limsup (fun N ↦ minimaxRate (k N) (𝒜 N) (p N)) Filter.atTop ≤ 1 - q :=
  thm_gen_upper k hk 𝒜 hAne hunif hq p hp

end ThmGenUpper

end Papers.arxiv_2503_15723
