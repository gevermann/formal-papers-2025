module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasudevarao Allu, Alan P Jose, "Rough
   isometry between Gromov hyperbolic spaces and unbounded uniformization", arXiv:2510.11114,
   https://arxiv.org/abs/2510.11114. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_11114.ConformalDistEstimates

/-!
# Piecewise-Geodesic Concatenation and Non-Completeness Transfer

This module provides the piecewise-geodesic concatenation machinery, short-geodesic conformal path
integral bounds, arclength discretization bounds, and non-completeness transfer under rough
isometries used in Section 4 (`\label{allu_jose_004_024a}`, Theorem 4.1 `\label{allu_jose_004_024}`)
of Vasudevarao Allu and Alan P Jose, *Rough isometry between Gromov hyperbolic spaces and unbounded
uniformization* (`arXiv:2510.11114v1`).

## Main declarations

- `Papers.arxiv_2510_11114.piecewiseGeodesic`: uniform $N$-segment concatenation on $[0, 1]$.
- `Papers.arxiv_2510_11114.piecewiseGeodesic_continuousOn`,
  `Papers.arxiv_2510_11114.piecewiseGeodesic_total_props`,
  `Papers.arxiv_2510_11114.piecewiseGeodesic_subsegment_bounds`: continuity, rectifiability,
  additivity of conformal path integrals, and subsegment upper bounds for piecewise geodesics.
- `Papers.arxiv_2510_11114.not_completeSpace_conformalDeformation_of_quasiIsometry`: transfer of
  non-completeness of Busemann conformal deformations under rough isometries.
-/

@[expose] public section

namespace Papers.arxiv_2510_11114

open Filter MeasureTheory Set Topology
open scoped ENNReal

/-! ### Piecewise-Geodesic Concatenation on $[0, 1]$ -/

section PiecewiseGeodesic

/-- Uniform $N$-segment concatenation on $[0, 1]$ of curves $\beta_0, \dots, \beta_{N-1} :
\mathbb{R} \to Y$, parametrizing $\beta_i$ affinely on $[i/N, (i+1)/N]$. -/
noncomputable def piecewiseGeodesic {Y : Type*} (N : ℕ) (β : ℕ → ℝ → Y) (t : ℝ) : Y :=
  let i := min ⌊(N : ℝ) * t⌋₊ (N - 1)
  β i ((N : ℝ) * t - (i : ℝ))

lemma piecewiseGeodesic_def {Y : Type*} (N : ℕ) (β : ℕ → ℝ → Y) (t : ℝ) :
    piecewiseGeodesic N β t =
      β (min ⌊(N : ℝ) * t⌋₊ (N - 1)) ((N : ℝ) * t - ((min ⌊(N : ℝ) * t⌋₊ (N - 1) : ℕ) : ℝ)) :=
  rfl

lemma piecewiseGeodesic_eq_of_mem_Icc {Y : Type*} [PseudoMetricSpace Y] {N : ℕ} (hN : 1 ≤ N)
    {p : ℕ → Y} {β : ℕ → ℝ → Y}
    (hseg : ∀ i < N, TauCeti.IsGeodesicSegment (β i) (p i) (p (i + 1)))
    {i : ℕ} (hi : i < N) {t : ℝ}
    (ht : t ∈ Icc ((i : ℝ) / (N : ℝ)) (((i + 1 : ℕ) : ℝ) / (N : ℝ))) :
    piecewiseGeodesic N β t = β i ((N : ℝ) * t - (i : ℝ)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hN)
  have hNt_ge : (i : ℝ) ≤ (N : ℝ) * t := by
    have h1 := (div_le_iff₀ hN_pos).mp ht.1; linarith
  have hNt_le : (N : ℝ) * t ≤ ((i + 1 : ℕ) : ℝ) := by
    have h1 := (le_div_iff₀ hN_pos).mp ht.2; linarith
  rcases lt_or_eq_of_le hNt_le with hlt | heq
  · have hfl : ⌊(N : ℝ) * t⌋₊ = i :=
      (Nat.floor_eq_iff (mul_nonneg hN_pos.le
        ((div_nonneg (Nat.cast_nonneg i) hN_pos.le).trans ht.1))).mpr
        ⟨hNt_ge, by push_cast at hlt; exact hlt⟩
    have hmin : min ⌊(N : ℝ) * t⌋₊ (N - 1) = i := by rw [hfl]; omega
    rw [piecewiseGeodesic_def, hmin]
  · have hfl : ⌊(N : ℝ) * t⌋₊ = i + 1 :=
      (Nat.floor_eq_iff (mul_nonneg hN_pos.le
        ((div_nonneg (Nat.cast_nonneg i) hN_pos.le).trans ht.1))).mpr
        ⟨heq.ge, by simp only [Nat.cast_add, Nat.cast_one] at heq ⊢; linarith⟩
    by_cases hi1 : i + 1 < N
    · have hmin : min ⌊(N : ℝ) * t⌋₊ (N - 1) = i + 1 := by rw [hfl]; omega
      rw [piecewiseGeodesic_def, hmin, heq]
      have harg1 : (((i + 1 : ℕ) : ℝ) - ((i + 1 : ℕ) : ℝ)) = 0 := sub_self _
      have harg2 : (((i + 1 : ℕ) : ℝ) - (i : ℝ)) = 1 := by push_cast; ring
      rw [harg1, harg2, (hseg (i + 1) hi1).source, (hseg i hi).target]
    · have hmin : min ⌊(N : ℝ) * t⌋₊ (N - 1) = i := by rw [hfl]; omega
      rw [piecewiseGeodesic_def, hmin]

lemma piecewiseGeodesic_zero {Y : Type*} [PseudoMetricSpace Y] {N : ℕ} (hN : 1 ≤ N)
    {p : ℕ → Y} {β : ℕ → ℝ → Y}
    (hseg : ∀ i < N, TauCeti.IsGeodesicSegment (β i) (p i) (p (i + 1))) :
    piecewiseGeodesic N β 0 = p 0 := by
  have hmem : (0 : ℝ) ∈ Icc ((0 : ℕ) / (N : ℝ)) (((0 + 1 : ℕ) : ℝ) / (N : ℝ)) :=
    ⟨by simp, div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)⟩
  rw [piecewiseGeodesic_eq_of_mem_Icc hN hseg hN hmem]
  simpa using (hseg 0 hN).source

lemma piecewiseGeodesic_one {Y : Type*} [PseudoMetricSpace Y] {N : ℕ} (hN : 1 ≤ N)
    {p : ℕ → Y} {β : ℕ → ℝ → Y}
    (hseg : ∀ i < N, TauCeti.IsGeodesicSegment (β i) (p i) (p (i + 1))) :
    piecewiseGeodesic N β 1 = p N := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hN)
  have hsub : N - 1 < N := Nat.sub_lt (Nat.zero_lt_of_lt hN) zero_lt_one
  have hsub_add : N - 1 + 1 = N := Nat.sub_add_cancel hN
  have hmem : (1 : ℝ) ∈ Icc (((N - 1 : ℕ) : ℝ) / (N : ℝ)) ((((N - 1 + 1 : ℕ) : ℝ) / (N : ℝ))) := by
    rw [hsub_add, div_self hN_pos.ne']
    exact ⟨(div_le_one hN_pos).mpr (Nat.cast_le.mpr (Nat.sub_le N 1)), le_rfl⟩
  rw [piecewiseGeodesic_eq_of_mem_Icc hN hseg hsub hmem]
  have harg : (N : ℝ) * 1 - ((N - 1 : ℕ) : ℝ) = 1 := by
    have : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast hsub_add
    linarith
  rw [harg, (hseg (N - 1) hsub).target, hsub_add]

lemma piecewiseGeodesic_continuousOn_prefix {Y : Type*} [PseudoMetricSpace Y] {N : ℕ} (hN : 1 ≤ N)
    {p : ℕ → Y} {β : ℕ → ℝ → Y}
    (hseg : ∀ i < N, TauCeti.IsGeodesicSegment (β i) (p i) (p (i + 1))) :
    ∀ k ≤ N, ContinuousOn (piecewiseGeodesic N β) (Icc (0 : ℝ) ((k : ℝ) / (N : ℝ))) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hN)
  intro k
  induction k with
  | zero =>
    intro _
    simp only [Nat.cast_zero, zero_div, Icc_self]
    exact continuousOn_singleton _ _
  | succ m ih =>
    intro hm
    have hm_le : m ≤ N := Nat.le_of_succ_le hm
    have ha_le : (0 : ℝ) ≤ (m : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg m) hN_pos.le
    have hb_le : (m : ℝ) / (N : ℝ) ≤ ((m + 1 : ℕ) : ℝ) / (N : ℝ) :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ m)) hN_pos.le
    have hstep_cont : ContinuousOn (piecewiseGeodesic N β)
        (Icc ((m : ℝ) / (N : ℝ)) (((m + 1 : ℕ) : ℝ) / (N : ℝ))) := by
      have heq : EqOn (piecewiseGeodesic N β) (fun t : ℝ ↦ β m ((N : ℝ) * t - (m : ℝ)))
          (Icc ((m : ℝ) / (N : ℝ)) (((m + 1 : ℕ) : ℝ) / (N : ℝ))) :=
        fun t ht ↦ piecewiseGeodesic_eq_of_mem_Icc hN hseg hm ht
      refine ContinuousOn.congr ?_ heq
      refine (hseg m hm).continuousOn.comp
        (((continuous_const.mul continuous_id).sub continuous_const).continuousOn)
        fun t ht ↦ ?_
      refine ⟨by have := (div_le_iff₀ hN_pos).mp ht.1; linarith, ?_⟩
      have h1 := (le_div_iff₀ hN_pos).mp ht.2
      push_cast at h1; linarith
    have hunion : Icc (0 : ℝ) ((m : ℝ) / (N : ℝ)) ∪
        Icc ((m : ℝ) / (N : ℝ)) (((m + 1 : ℕ) : ℝ) / (N : ℝ)) =
        Icc (0 : ℝ) (((m + 1 : ℕ) : ℝ) / (N : ℝ)) :=
      Icc_union_Icc_eq_Icc ha_le hb_le
    rw [← hunion]
    exact (ih hm_le).union_of_isClosed hstep_cont isClosed_Icc isClosed_Icc

lemma piecewiseGeodesic_continuousOn {Y : Type*} [PseudoMetricSpace Y] {N : ℕ} (hN : 1 ≤ N)
    {p : ℕ → Y} {β : ℕ → ℝ → Y}
    (hseg : ∀ i < N, TauCeti.IsGeodesicSegment (β i) (p i) (p (i + 1))) :
    ContinuousOn (piecewiseGeodesic N β) (Icc (0 : ℝ) 1) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hN)
  have h := piecewiseGeodesic_continuousOn_prefix hN hseg N le_rfl
  rwa [div_self hN_pos.ne'] at h

lemma piecewiseGeodesic_subinterval_props {Y : Type*} [MetricSpace Y] {N : ℕ} (hN : 1 ≤ N)
    {p : ℕ → Y} {β : ℕ → ℝ → Y}
    (hseg : ∀ i < N, TauCeti.IsGeodesicSegment (β i) (p i) (p (i + 1)))
    (ρ : Y → ℝ) {i : ℕ} (hi : i < N) :
    IsRectifiableOn (piecewiseGeodesic N β) ((i : ℝ) / (N : ℝ)) (((i + 1 : ℕ) : ℝ) / (N : ℝ)) ∧
      pathIntegral ρ (piecewiseGeodesic N β) ((i : ℝ) / (N : ℝ)) (((i + 1 : ℕ) : ℝ) / (N : ℝ)) =
        pathIntegral ρ (β i) 0 1 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hN)
  let a_i : ℝ := (i : ℝ) / (N : ℝ)
  let b_i : ℝ := ((i + 1 : ℕ) : ℝ) / (N : ℝ)
  have hab : a_i ≤ b_i := div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ i)) hN_pos.le
  let φ : ℝ → ℝ := fun t ↦ (N : ℝ) * t - (i : ℝ)
  have hφ_mono : MonotoneOn φ (Icc a_i b_i) := fun _ _ _ _ huv ↦
    sub_le_sub_right (mul_le_mul_of_nonneg_left huv hN_pos.le) _
  have hφ_cont : ContinuousOn φ (Icc a_i b_i) :=
    ((continuous_const.mul continuous_id).sub continuous_const).continuousOn
  have hφa : φ a_i = 0 := by dsimp [φ, a_i]; rw [mul_div_cancel₀ _ hN_pos.ne', sub_self]
  have hφb : φ b_i = 1 := by
    dsimp [φ, b_i]; rw [mul_div_cancel₀ _ hN_pos.ne']; push_cast; ring
  have him : φ '' Icc a_i b_i = Icc 0 1 := by
    have hiv := intermediate_value_Icc hab hφ_cont
    rw [hφa, hφb] at hiv
    refine le_antisymm ?_ hiv
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨hφa ▸ hφ_mono (left_mem_Icc.mpr hab) ht ht.1,
      hφb ▸ hφ_mono ht (right_mem_Icc.mpr hab) ht.2⟩
  have hrect_i : IsRectifiableOn (β i) 0 1 := by
    rw [isRectifiableOn_iff, (hseg i hi).eVariationOn_eq, edist_dist]; exact ENNReal.ofReal_ne_top
  have heq : EqOn (piecewiseGeodesic N β) (β i ∘ φ) (Icc a_i b_i) :=
    fun t ht ↦ piecewiseGeodesic_eq_of_mem_Icc hN hseg hi ht
  have hrect_sub : IsRectifiableOn (piecewiseGeodesic N β) a_i b_i := by
    rw [isRectifiableOn_iff, eVariationOn.congr heq,
      eVariationOn.comp_eq_of_monotoneOn (β i) φ hφ_mono, him]
    exact isRectifiableOn_iff.mp hrect_i
  have hcont_comp : ContinuousOn (β i ∘ φ) (Icc a_i b_i) :=
    (hseg i hi).continuousOn.comp hφ_cont (mapsTo_iff_image_subset.mpr him.subset)
  refine ⟨hrect_sub, ?_⟩
  rw [pathIntegral_congr_eqOn ρ hab heq (hcont_comp.congr heq) hrect_sub,
    pathIntegral_comp_monotoneOn ρ (β i) hab hφ_mono hφ_cont him (hseg i hi).continuousOn hrect_i]

lemma piecewiseGeodesic_prefix_props {Y : Type*} [MetricSpace Y] {N : ℕ} (hN : 1 ≤ N)
    {p : ℕ → Y} {β : ℕ → ℝ → Y}
    (hseg : ∀ i < N, TauCeti.IsGeodesicSegment (β i) (p i) (p (i + 1)))
    {ρ : Y → ℝ} (hρ_cont : Continuous ρ) :
    ∀ k ≤ N,
      IsRectifiableOn (piecewiseGeodesic N β) 0 ((k : ℝ) / (N : ℝ)) ∧
      pathIntegral ρ (piecewiseGeodesic N β) 0 ((k : ℝ) / (N : ℝ)) =
        ∑ i ∈ Finset.range k, pathIntegral ρ (β i) 0 1 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hN)
  intro k
  induction k with
  | zero =>
    intro _
    simp only [Nat.cast_zero, zero_div, Finset.range_zero, Finset.sum_empty, pathIntegral_self]
    exact ⟨by simp [isRectifiableOn_iff], trivial⟩
  | succ m ih =>
    intro hm
    obtain ⟨hrect_m, hpi_m⟩ := ih (Nat.le_of_succ_le hm)
    obtain ⟨hrect_step, hpi_step⟩ := piecewiseGeodesic_subinterval_props hN hseg ρ hm
    have ha_le : (0 : ℝ) ≤ (m : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg m) hN_pos.le
    have hb_le : (m : ℝ) / (N : ℝ) ≤ ((m + 1 : ℕ) : ℝ) / (N : ℝ) :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ m)) hN_pos.le
    have hrect_succ : IsRectifiableOn (piecewiseGeodesic N β) 0 (((m + 1 : ℕ) : ℝ) / (N : ℝ)) := by
      rw [isRectifiableOn_iff]
      have hsum := eVariationOn.Icc_add_Icc (piecewiseGeodesic N β) (s := univ)
        ha_le hb_le (mem_univ ((m : ℝ) / (N : ℝ)))
      simp only [univ_inter] at hsum
      rw [← hsum]
      exact ENNReal.add_ne_top.mpr
        ⟨isRectifiableOn_iff.mp hrect_m, isRectifiableOn_iff.mp hrect_step⟩
    have hcont_succ := piecewiseGeodesic_continuousOn_prefix hN hseg (m + 1) hm
    have hadd := pathIntegral_add ρ ha_le hb_le hcont_succ hrect_succ hρ_cont.continuousOn
    rw [Finset.sum_range_succ, ← hpi_m, ← hpi_step, hadd]
    exact ⟨hrect_succ, rfl⟩

lemma piecewiseGeodesic_total_props {Y : Type*} [MetricSpace Y] {N : ℕ} (hN : 1 ≤ N)
    {p : ℕ → Y} {β : ℕ → ℝ → Y}
    (hseg : ∀ i < N, TauCeti.IsGeodesicSegment (β i) (p i) (p (i + 1)))
    {ρ : Y → ℝ} (hρ_cont : Continuous ρ) :
    IsRectifiableOn (piecewiseGeodesic N β) 0 1 ∧
      pathIntegral ρ (piecewiseGeodesic N β) 0 1 =
        ∑ i ∈ Finset.range N, pathIntegral ρ (β i) 0 1 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hN)
  have h := piecewiseGeodesic_prefix_props hN hseg hρ_cont N le_rfl
  rwa [div_self hN_pos.ne'] at h

lemma piecewiseGeodesic_subsegment_bounds {Y : Type*} [MetricSpace Y] {N : ℕ} (hN : 1 ≤ N)
    {p : ℕ → Y} {β : ℕ → ℝ → Y}
    (hseg : ∀ i < N, TauCeti.IsGeodesicSegment (β i) (p i) (p (i + 1)))
    {ρ : Y → ℝ} (hρ_cont : Continuous ρ) (hρ_nn : ∀ z : Y, 0 ≤ ρ z)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ i < N,
      piecewiseGeodesic N β t ∈ β i '' Icc 0 1 ∧
      pathIntegral ρ (piecewiseGeodesic N β) 0 t ≤
        (∑ j ∈ Finset.range i, pathIntegral ρ (β j) 0 1) + pathIntegral ρ (β i) 0 1 ∧
      pathIntegral ρ (piecewiseGeodesic N β) t 1 ≤
        pathIntegral ρ (β i) 0 1 + ∑ j ∈ Finset.Ico (i + 1) N, pathIntegral ρ (β j) 0 1 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hN)
  let i := min ⌊(N : ℝ) * t⌋₊ (N - 1)
  have hi : i < N := by dsimp [i]; omega
  let a_i : ℝ := (i : ℝ) / (N : ℝ)
  let b_i : ℝ := ((i + 1 : ℕ) : ℝ) / (N : ℝ)
  have ht_sub : t ∈ Icc a_i b_i := by
    constructor
    · rw [div_le_iff₀ hN_pos, mul_comm]
      exact (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le (mul_nonneg hN_pos.le ht.1))
    · rw [le_div_iff₀ hN_pos, mul_comm]
      by_cases hlt : ⌊(N : ℝ) * t⌋₊ ≤ N - 1
      · have hi_eq : i = ⌊(N : ℝ) * t⌋₊ := min_eq_left hlt
        have hlt1 := Nat.lt_floor_add_one ((N : ℝ) * t)
        rw [← hi_eq] at hlt1; push_cast; linarith
      · have hi_eq : i = N - 1 := min_eq_right (by omega)
        have hi1 : ((i + 1 : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast (show i + 1 = N by omega)
        rw [hi1]; nlinarith [ht.2]
  have hpt_eq := piecewiseGeodesic_eq_of_mem_Icc hN hseg hi ht_sub
  have harg_mem : (N : ℝ) * t - (i : ℝ) ∈ Icc (0 : ℝ) 1 := by
    refine ⟨by have := (div_le_iff₀ hN_pos).mp ht_sub.1; linarith, ?_⟩
    have h1 := (le_div_iff₀ hN_pos).mp ht_sub.2; push_cast at h1; linarith
  have hcont := piecewiseGeodesic_continuousOn hN hseg
  obtain ⟨hrect, htot⟩ := piecewiseGeodesic_total_props hN hseg hρ_cont
  obtain ⟨_, hpref⟩ := piecewiseGeodesic_prefix_props hN hseg hρ_cont i hi.le
  obtain ⟨_, hstep⟩ := piecewiseGeodesic_subinterval_props hN hseg ρ hi
  have ha_nn : 0 ≤ a_i := div_nonneg (Nat.cast_nonneg i) hN_pos.le
  have hb_le1 : b_i ≤ 1 := (div_le_one hN_pos).mpr (Nat.cast_le.mpr hi)
  have hpi_0t : pathIntegral ρ (piecewiseGeodesic N β) 0 t ≤
      pathIntegral ρ (piecewiseGeodesic N β) 0 b_i := by
    have h1 := pathIntegral_add ρ (ha_nn.trans ht_sub.1) ht_sub.2
      (hcont.mono (Icc_subset_Icc le_rfl hb_le1)) (hrect.mono le_rfl hb_le1) hρ_cont.continuousOn
    have hnn := pathIntegral_nonneg ht_sub.2
      (hcont.mono (Icc_subset_Icc (ha_nn.trans ht_sub.1) hb_le1))
      (hrect.mono (ha_nn.trans ht_sub.1) hb_le1) fun z _ ↦ hρ_nn z
    linarith
  have hpi_0b : pathIntegral ρ (piecewiseGeodesic N β) 0 b_i =
      (∑ j ∈ Finset.range i, pathIntegral ρ (β j) 0 1) + pathIntegral ρ (β i) 0 1 := by
    have h1 := pathIntegral_add ρ ha_nn (ht_sub.1.trans ht_sub.2)
      (hcont.mono (Icc_subset_Icc le_rfl hb_le1)) (hrect.mono le_rfl hb_le1) hρ_cont.continuousOn
    rw [← h1, hpref, hstep]
  have hpi_t1 : pathIntegral ρ (piecewiseGeodesic N β) t 1 ≤
      pathIntegral ρ (piecewiseGeodesic N β) a_i 1 := by
    have h1 := pathIntegral_add ρ ht_sub.1 ht.2
      (hcont.mono (Icc_subset_Icc ha_nn le_rfl))
      (hrect.mono ha_nn le_rfl) hρ_cont.continuousOn
    have hnn := pathIntegral_nonneg ht_sub.1
      (hcont.mono (Icc_subset_Icc ha_nn ht.2)) (hrect.mono ha_nn ht.2) fun z _ ↦ hρ_nn z
    linarith
  have hpi_a1 : pathIntegral ρ (piecewiseGeodesic N β) a_i 1 =
      pathIntegral ρ (β i) 0 1 + ∑ j ∈ Finset.Ico (i + 1) N, pathIntegral ρ (β j) 0 1 := by
    have h1 := pathIntegral_add ρ ha_nn (ht_sub.1.trans ht_sub.2)
      (hcont.mono (Icc_subset_Icc le_rfl hb_le1)) (hrect.mono le_rfl hb_le1) hρ_cont.continuousOn
    have h2 := pathIntegral_add ρ (ha_nn.trans (ht_sub.1.trans ht_sub.2)) hb_le1
      hcont hrect hρ_cont.continuousOn
    have h3 := pathIntegral_add ρ (ht_sub.1.trans ht_sub.2) hb_le1
      (hcont.mono (Icc_subset_Icc ha_nn le_rfl)) (hrect.mono ha_nn le_rfl) hρ_cont.continuousOn
    have hsum_split : (∑ j ∈ Finset.range N, pathIntegral ρ (β j) 0 1) =
        (∑ j ∈ Finset.range i, pathIntegral ρ (β j) 0 1) +
          (pathIntegral ρ (β i) 0 1 + ∑ j ∈ Finset.Ico (i + 1) N, pathIntegral ρ (β j) 0 1) := by
      rw [← Finset.sum_range_add_sum_Ico (fun j ↦ pathIntegral ρ (β j) 0 1) hi.le,
        ← Finset.insert_Ico_succ_left_eq_Ico hi, Finset.sum_insert (by simp)]
      simp [Order.succ_eq_add_one]
    linarith
  exact ⟨i, hi, ⟨(N : ℝ) * t - (i : ℝ), harg_mem, hpt_eq.symm⟩, by linarith, by linarith⟩

end PiecewiseGeodesic

/-! ### Short Geodesic Bounds, Segment Discretization, and Non-Completeness -/

section Helpers

lemma short_geodesicSegment_pathIntegral_bounds {Y : Type*} [MetricSpace Y]
    [Metric.IsGromovHyperbolic Y] (o : Y) (ω : Metric.GromovBoundary o) {ε M : ℝ}
    (hε : 0 ≤ ε) (hM : 0 ≤ M) {u v : Y} (huv : dist u v ≤ M)
    {γ : ℝ → Y} (hγ : TauCeti.IsGeodesicSegment γ u v) :
    pathIntegral (busemannDensity o ω ε) γ 0 1 ≤
      M * Real.exp (ε * M) * busemannDensity o ω ε u ∧
    ∀ z ∈ γ '' Icc 0 1,
      busemannDensity o ω ε u ≤ Real.exp (ε * M) * busemannDensity o ω ε z ∧
      pathIntegral (busemannDensity o ω ε) γ 0 1 ≤
        M * Real.exp (2 * ε * M) * busemannDensity o ω ε z := by
  have hrect : IsRectifiableOn γ 0 1 := by
    rw [isRectifiableOn_iff, hγ.eVariationOn_eq, edist_dist]; exact ENNReal.ofReal_ne_top
  have hlen : curveLength γ 0 1 = dist u v := by
    rw [curveLength_def, hγ.eVariationOn_eq, edist_dist, ENNReal.toReal_ofReal dist_nonneg]
  have hpt : ∀ z ∈ γ '' Icc 0 1,
      busemannDensity o ω ε z ≤ Real.exp (ε * M) * busemannDensity o ω ε u ∧
      busemannDensity o ω ε u ≤ Real.exp (ε * M) * busemannDensity o ω ε z := by
    rintro _ ⟨t, ht, rfl⟩
    have hdist : dist (γ t) u ≤ M := by
      rw [dist_comm, hγ.dist_source_apply ht]
      exact (mul_le_of_le_one_left dist_nonneg ht.2).trans huv
    obtain ⟨_, hhi1⟩ := busemannDensity_ratio_le_exp_dist o ω hε (γ t) u
    obtain ⟨_, hhi2⟩ := busemannDensity_ratio_le_exp_dist o ω hε u (γ t)
    rw [dist_comm u (γ t)] at hhi2
    have hexp : Real.exp (ε * dist (γ t) u) ≤ Real.exp (ε * M) := Real.exp_le_exp.mpr (by nlinarith)
    exact ⟨hhi1.trans (mul_le_mul_of_nonneg_right hexp (busemannDensity_pos o ω ε u).le),
      hhi2.trans (mul_le_mul_of_nonneg_right hexp (busemannDensity_pos o ω ε (γ t)).le)⟩
  have hpi : pathIntegral (busemannDensity o ω ε) γ 0 1 ≤
      M * Real.exp (ε * M) * busemannDensity o ω ε u := by
    have h1 := pathIntegral_le_const_mul zero_le_one hγ.continuousOn hrect
      (busemannDensity_continuous o ω ε).continuousOn fun z hz ↦ (hpt z hz).1
    rw [hlen] at h1
    have hmul : Real.exp (ε * M) * busemannDensity o ω ε u * dist u v ≤
        M * Real.exp (ε * M) * busemannDensity o ω ε u := by
      have h2 := mul_le_mul_of_nonneg_left huv
        (mul_nonneg (Real.exp_pos (ε * M)).le (busemannDensity_pos o ω ε u).le)
      linarith [show Real.exp (ε * M) * busemannDensity o ω ε u * M =
        M * Real.exp (ε * M) * busemannDensity o ω ε u by ring]
    exact h1.trans hmul
  refine ⟨hpi, fun z hz ↦ ⟨(hpt z hz).2, ?_⟩⟩
  have h2 : M * Real.exp (ε * M) * busemannDensity o ω ε u ≤
      M * Real.exp (2 * ε * M) * busemannDensity o ω ε z := by
    have hmul := mul_le_mul_of_nonneg_left (hpt z hz).2 (mul_nonneg hM (Real.exp_pos (ε * M)).le)
    have hexp2 : Real.exp (ε * M) * Real.exp (ε * M) = Real.exp (2 * ε * M) := by
      rw [← Real.exp_add]; congr 1; ring
    linarith [show M * Real.exp (ε * M) * (Real.exp (ε * M) * busemannDensity o ω ε z) =
      M * Real.exp (2 * ε * M) * busemannDensity o ω ε z by rw [← hexp2]; ring]
  exact hpi.trans h2

lemma arclength_segment_harnack_sum_le {X : Type*} [MetricSpace X] {ρ : X → ℝ} {C : ℝ}
    (hρ : IsHarnackDensity ρ C) (hcont : Continuous ρ) {γ : ℝ → X} {L a q : ℝ}
    (hγ : IsArclengthParam γ L) (ha : 0 ≤ a) (hq1 : 1 ≤ q) (hq2 : q ≤ 2) (M : ℕ)
    (hbound : a + (M : ℝ) * q ≤ L) :
    ∑ k ∈ Finset.range M, ρ (γ (a + (k : ℝ) * q)) ≤
      C ^ 3 * pathIntegral ρ γ a (a + (M : ℝ) * q) := by
  have hC : 0 < C := zero_lt_one.trans_le hρ.1
  have hq_nn : 0 ≤ q := by linarith
  have hstep : ∀ k ∈ Finset.range M,
      ρ (γ (a + (k : ℝ) * q)) ≤
        C ^ 3 * pathIntegral ρ γ (a + (k : ℝ) * q) (a + ((k + 1 : ℕ) : ℝ) * q) := by
    intro k hk
    have hk_lt := Finset.mem_range.mp hk
    let u₀ : ℝ := a + (k : ℝ) * q
    let u₁ : ℝ := a + ((k + 1 : ℕ) : ℝ) * q
    have hu₀_nn : 0 ≤ u₀ := by dsimp [u₀]; positivity
    have hu₀₁ : u₀ ≤ u₁ := by dsimp [u₀, u₁]; push_cast; nlinarith
    have hu₁_le : u₁ ≤ L := by
      have hk1 : ((k + 1 : ℕ) : ℝ) * q ≤ (M : ℝ) * q :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk_lt) hq_nn
      dsimp [u₁]; linarith
    let σ : ℝ → X := fun t ↦ γ (u₀ + t)
    have hσ : IsArclengthParam σ q := by
      refine ⟨hq_nn, hγ.continuousOn.comp ((continuous_const.add continuous_id).continuousOn)
        fun t ht ↦ ⟨by linarith [ht.1],
          by dsimp [u₀, u₁] at hu₁_le ⊢; push_cast at hu₁_le; linarith [ht.2]⟩,
        fun s hs t ht hst ↦ ?_⟩
      have him_st : (fun x : ℝ ↦ u₀ + x) '' Icc s t = Icc (u₀ + s) (u₀ + t) := by
        refine Subset.antisymm
          (by rintro _ ⟨x, hx, rfl⟩; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩) ?_
        exact intermediate_value_Icc (f := fun x : ℝ ↦ u₀ + x) hst
          (continuous_const.add continuous_id).continuousOn
      change eVariationOn (γ ∘ fun x : ℝ ↦ u₀ + x) (Icc s t) = ENNReal.ofReal (t - s)
      rw [eVariationOn.comp_eq_of_monotoneOn γ _ (fun _ _ _ _ h ↦ by linarith), him_st,
        hγ.2.2 (u₀ + s) ⟨by linarith [hs.1],
          by dsimp [u₀, u₁] at hu₁_le ⊢; push_cast at hu₁_le; linarith [hs.2]⟩
          (u₀ + t) ⟨by linarith [ht.1],
            by dsimp [u₀, u₁] at hu₁_le ⊢; push_cast at hu₁_le; linarith [ht.2]⟩
          (by linarith)]
      ring_nf
    have him_q : (fun x : ℝ ↦ u₀ + x) '' Icc 0 q = Icc u₀ u₁ := by
      refine Subset.antisymm (by
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨by linarith [hx.1], by dsimp [u₀, u₁]; push_cast; linarith [hx.2]⟩) ?_
      have hiv := intermediate_value_Icc (f := fun x : ℝ ↦ u₀ + x) hq_nn
        (continuous_const.add continuous_id).continuousOn
      have hu1_eq : u₀ + q = u₁ := by dsimp [u₀, u₁]; push_cast; ring
      rwa [add_zero, hu1_eq] at hiv
    have hp_eq : pathIntegral ρ σ 0 q = pathIntegral ρ γ u₀ u₁ :=
      pathIntegral_comp_monotoneOn ρ γ hq_nn (fun _ _ _ _ h ↦ by linarith)
        (continuous_const.add continuous_id).continuousOn him_q
        (hγ.continuousOn.mono (Icc_subset_Icc hu₀_nn hu₁_le))
        (hγ.isRectifiableOn ⟨hu₀_nn, hu₀₁.trans hu₁_le⟩ ⟨hu₀_nn.trans hu₀₁, hu₁_le⟩ hu₀₁)
    obtain ⟨hshort_lo, _⟩ := pathIntegral_harnack_short hρ hcont hσ hq1 le_rfl
    have hσ0 : σ 0 = γ u₀ := by simp [σ]
    rw [hp_eq, hσ0] at hshort_lo
    have hpow : C ^ (q + 1) ≤ C ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hρ.1 (by linarith)
    have hpow3 : C ^ (3 : ℝ) = C ^ 3 := by norm_cast
    have h1 : ρ (γ u₀) ≤ C ^ (q + 1) * pathIntegral ρ γ u₀ u₁ := by
      have hm := mul_le_mul_of_nonneg_left hshort_lo (Real.rpow_pos_of_pos hC (q + 1)).le
      have hpos_rpow : 0 < C ^ (q + 1) := Real.rpow_pos_of_pos hC (q + 1)
      rw [← mul_assoc, mul_inv_cancel₀ hpos_rpow.ne', one_mul] at hm
      have hq_mul : ρ (γ u₀) ≤ q * ρ (γ u₀) := le_mul_of_one_le_left (hρ.2.1 _).le hq1
      linarith
    have hpi_nn : 0 ≤ pathIntegral ρ γ u₀ u₁ := pathIntegral_nonneg hu₀₁
      (hγ.continuousOn.mono (Icc_subset_Icc hu₀_nn hu₁_le))
      (hγ.isRectifiableOn ⟨hu₀_nn, hu₀₁.trans hu₁_le⟩ ⟨hu₀_nn.trans hu₀₁, hu₁_le⟩ hu₀₁)
      fun z _ ↦ (hρ.2.1 z).le
    exact h1.trans (mul_le_mul_of_nonneg_right (hpow.trans_eq hpow3) hpi_nn)
  have htel :
      (∑ k ∈ Finset.range M, pathIntegral ρ γ (a + (k : ℝ) * q) (a + ((k + 1 : ℕ) : ℝ) * q)) =
      pathIntegral ρ γ a (a + (M : ℝ) * q) := by
    induction M with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih (by push_cast at hbound; nlinarith)
        (fun k hk ↦ hstep k (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hk))))]
      have hm_le : a + ((m + 1 : ℕ) : ℝ) * q ≤ L := hbound
      have ha_m : a ≤ a + (m : ℝ) * q :=
        le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg m) hq_nn)
      have hm1 : a + (m : ℝ) * q ≤ a + ((m + 1 : ℕ) : ℝ) * q := by push_cast; nlinarith
      have hm1_nn : 0 ≤ a + ((m + 1 : ℕ) : ℝ) * q := ha.trans (ha_m.trans hm1)
      exact pathIntegral_add ρ ha_m hm1
        (hγ.continuousOn.mono (Icc_subset_Icc ha hm_le))
        (hγ.isRectifiableOn ⟨ha, (ha_m.trans hm1).trans hm_le⟩ ⟨hm1_nn, hm_le⟩ (ha_m.trans hm1))
        hcont.continuousOn
  calc ∑ k ∈ Finset.range M, ρ (γ (a + (k : ℝ) * q))
      ≤ ∑ k ∈ Finset.range M,
          C ^ 3 * pathIntegral ρ γ (a + (k : ℝ) * q) (a + ((k + 1 : ℕ) : ℝ) * q) :=
        Finset.sum_le_sum hstep
    _ = C ^ 3 * ∑ k ∈ Finset.range M,
          pathIntegral ρ γ (a + (k : ℝ) * q) (a + ((k + 1 : ℕ) : ℝ) * q) := by
        rw [Finset.mul_sum]
    _ = C ^ 3 * pathIntegral ρ γ a (a + (M : ℝ) * q) := by rw [htel]

lemma isRectifiableOn_of_conformalDeformation {X : Type*} [MetricSpace X] [ProperSpace X]
    [TauCeti.IsLengthSpace X] {ρ : X → ℝ} (hρ : IsConformalWeight ρ)
    {γ : ℝ → ConformalDeformation ρ}
    (hcont : ContinuousOn (ConformalDeformation.toX (ρ := ρ) ∘ γ) (Icc 0 1))
    (hrect : let _ := ConformalDeformation.metricSpace hρ; IsRectifiableOn γ 0 1) :
    IsRectifiableOn (ConformalDeformation.toX (ρ := ρ) ∘ γ) 0 1 := by
  let _ := ConformalDeformation.metricSpace hρ
  let γ₀ : ℝ → X := ConformalDeformation.toX (ρ := ρ) ∘ γ
  have hcomp_im : IsCompact (γ₀ '' Icc 0 1) := isCompact_Icc.image_of_continuousOn hcont
  obtain ⟨R, hR_sub⟩ := hcomp_im.isBounded.subset_closedBall (γ₀ 0)
  have hR_nn : 0 ≤ R := by
    have h0 : γ₀ 0 ∈ Metric.closedBall (γ₀ 0) R :=
      hR_sub (mem_image_of_mem γ₀ (left_mem_Icc.mpr zero_le_one))
    simpa [Metric.mem_closedBall] using h0
  obtain ⟨z_min, _, hz_min⟩ := (isCompact_closedBall (γ₀ 0) (R + 1)).exists_isMinOn
    (Metric.nonempty_closedBall.mpr (by linarith)) hρ.1.continuousOn
  have hm_pos : 0 < ρ z_min := hρ.2.1 z_min
  have hunif : UniformContinuousOn γ₀ (Icc 0 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hcont
  obtain ⟨δ_u, hδ_u_pos, hδ_u⟩ := Metric.uniformContinuousOn_iff.mp hunif 1 zero_lt_one
  obtain ⟨M, hM_gt⟩ := exists_nat_gt (1 / δ_u)
  have hM1 : 1 ≤ M := by
    by_contra! hM0
    have h0 : M = 0 := by omega
    subst h0; simp at hM_gt; linarith [one_div_pos.mpr hδ_u_pos]
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hM1)
  have hM_inv_lt : (M : ℝ)⁻¹ < δ_u := by
    rw [inv_lt_comm₀ hM_pos hδ_u_pos, ← one_div]; exact hM_gt
  have hsub_rect : ∀ k ≤ M, IsRectifiableOn γ₀ 0 ((k : ℝ) / (M : ℝ)) := by
    intro k
    induction k with
    | zero => intro _; simp [isRectifiableOn_iff]
    | succ j ih =>
      intro hj
      have hj_le : j ≤ M := Nat.le_of_succ_le hj
      let a_j : ℝ := (j : ℝ) / (M : ℝ)
      let b_j : ℝ := ((j + 1 : ℕ) : ℝ) / (M : ℝ)
      have ha_nn : 0 ≤ a_j := div_nonneg (Nat.cast_nonneg j) hM_pos.le
      have hab : a_j ≤ b_j := div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ j)) hM_pos.le
      have hb_le1 : b_j ≤ 1 := (div_le_one hM_pos).mpr (Nat.cast_le.mpr hj)
      have hstep_var : eVariationOn γ₀ (Icc a_j b_j) ≤
          ENNReal.ofReal (ρ z_min)⁻¹ * eVariationOn γ (Icc a_j b_j) := by
        rw [eVariationOn.eVariationOn_eq_strictMonoOn]
        refine iSup_le fun ⟨n, u, hu_mono, hu_mem⟩ ↦ ?_
        have hsum_le : (∑ i ∈ Finset.range n, edist (γ₀ (u (i + 1))) (γ₀ (u i))) ≤
            ∑ i ∈ Finset.range n,
              ENNReal.ofReal (ρ z_min)⁻¹ * edist (γ (u (i + 1))) (γ (u i)) := by
          refine Finset.sum_le_sum fun i hi_r ↦ ?_
          have hi_lt : i < n := Finset.mem_range.mp hi_r
          have hi_mem : i ∈ Iic n := show i ≤ n from hi_lt.le
          have hi1_mem : i + 1 ∈ Iic n := show i + 1 ≤ n from hi_lt
          have hmem1 : u (i + 1) ∈ Icc (0 : ℝ) 1 :=
            ⟨ha_nn.trans (hu_mem (i + 1) hi1_mem).1, (hu_mem (i + 1) hi1_mem).2.trans hb_le1⟩
          have hmem0 : u i ∈ Icc (0 : ℝ) 1 :=
            ⟨ha_nn.trans (hu_mem i hi_mem).1, (hu_mem i hi_mem).2.trans hb_le1⟩
          have hdist_u : dist (u (i + 1)) (u i) < δ_u := by
            rw [Real.dist_eq,
              abs_of_nonneg (sub_nonneg.mpr (hu_mono.monotoneOn hi_mem hi1_mem (Nat.le_succ i)))]
            have hdiff : b_j - a_j = (M : ℝ)⁻¹ := by dsimp [a_j, b_j]; push_cast; ring
            linarith [(hu_mem (i + 1) hi1_mem).2, (hu_mem i hi_mem).1]
          have hdist_γ₀ : dist (γ₀ (u (i + 1))) (γ₀ (u i)) ≤ 1 :=
            (hδ_u (u (i + 1)) hmem1 (u i) hmem0 hdist_u).le
          rw [edist_dist, edist_dist, ← ENNReal.ofReal_mul (inv_nonneg.mpr hm_pos.le)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [inv_mul_eq_div, le_div_iff₀ hm_pos]
          rcases eq_or_lt_of_le
              (dist_nonneg (x := γ₀ (u (i + 1))) (y := γ₀ (u i))) with hd0 | hd_pos
          · rw [← hd0, zero_mul]; exact conformalDist_nonneg ρ _ _
          · have hball : ∀ z ∈ Metric.closedBall (γ₀ (u (i + 1)))
                (dist (γ₀ (u (i + 1))) (γ₀ (u i))), ρ z_min ≤ ρ z := fun z hz ↦ by
              refine hz_min ?_
              rw [Metric.mem_closedBall] at hz ⊢
              have h0 : dist (γ₀ (u (i + 1))) (γ₀ 0) ≤ R :=
                Metric.mem_closedBall.mp (hR_sub (mem_image_of_mem γ₀ hmem1))
              have htri := dist_triangle z (γ₀ (u (i + 1))) (γ₀ 0)
              linarith
            have hge := ENNReal.toReal_mono
              (conformalEDist_lt_top ρ (γ₀ (u (i + 1))) (γ₀ (u i))).ne
              (conformalEDist_ge_of_not_mem_closedBall hρ hd_pos hm_pos hball le_rfl)
            rw [ENNReal.toReal_ofReal (mul_nonneg hm_pos.le hd_pos.le), ← conformalDist_def] at hge
            rw [mul_comm] at hge
            exact hge
        refine hsum_le.trans ?_
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left
          (eVariationOn.sum_le_of_monotoneOn_Iic hu_mono.monotoneOn hu_mem) zero_le
      have hstep_rect : IsRectifiableOn γ₀ a_j b_j := by
        rw [isRectifiableOn_iff]
        refine ne_top_of_le_ne_top ?_ hstep_var
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (isRectifiableOn_iff.mp (hrect.mono ha_nn hb_le1))
      have hsum := eVariationOn.Icc_add_Icc γ₀ (s := univ) ha_nn hab (mem_univ a_j)
      simp only [univ_inter] at hsum
      change eVariationOn γ₀ (Icc 0 b_j) ≠ ⊤
      rw [← hsum]
      exact ENNReal.add_ne_top.mpr
        ⟨isRectifiableOn_iff.mp (ih hj_le), isRectifiableOn_iff.mp hstep_rect⟩
  have h := hsub_rect M le_rfl
  rwa [div_self hM_pos.ne'] at h

private lemma continuousOn_curveLength_from' {X : Type*} [PseudoMetricSpace X] {γ : ℝ → X}
    {a b : ℝ} (hcont : ContinuousOn γ (Icc a b)) (hrect : IsRectifiableOn γ a b) :
    ContinuousOn (fun t : ℝ ↦ curveLength γ a t) (Icc a b) := by
  have hbv : BoundedVariationOn γ (Icc a b) := isRectifiableOn_iff.mp hrect
  intro x hx
  have hleft : Tendsto (fun y : ℝ ↦ curveLength γ a y) (𝓝[Icc a b ∩ Iio x] x)
      (𝓝 (curveLength γ a x)) := by
    have ht := hbv.tendsto_eVariationOn_Icc_left ((hcont x hx).mono inter_subset_left) hx
    rw [edist_self] at ht
    have hdiff := (tendsto_const_nhds (x := curveLength γ a x)).sub
      ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (ht.congr' (by
        filter_upwards [self_mem_nhdsWithin] with y hy
        rw [inter_eq_right.mpr (Icc_subset_Icc hy.1.1 hx.2)])))
    simp only [Function.comp_apply, ENNReal.toReal_zero, sub_zero] at hdiff
    refine hdiff.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hadd := curveLength_add hy.1.1 hy.2.le (hrect.mono le_rfl hx.2)
    rw [curveLength_def γ y x] at hadd; linarith
  have hright : Tendsto (fun y : ℝ ↦ curveLength γ a y) (𝓝[Icc a b ∩ Ioi x] x)
      (𝓝 (curveLength γ a x)) := by
    have ht := hbv.tendsto_eVariationOn_Icc_right ((hcont x hx).mono inter_subset_left) hx
    rw [edist_self] at ht
    have hsum := (tendsto_const_nhds (x := curveLength γ a x)).add
      ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (ht.congr' (by
        filter_upwards [self_mem_nhdsWithin] with y hy
        rw [inter_eq_right.mpr (Icc_subset_Icc hx.1 hy.1.2)])))
    simp only [Function.comp_apply, ENNReal.toReal_zero, add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact curveLength_add hx.1 hy.2.le (hrect.mono le_rfl hy.1.2)
  have hunion : Icc a b = (Icc a b ∩ Iio x) ∪ ({x} ∪ (Icc a b ∩ Ioi x)) := by
    ext y; simp only [mem_Icc, mem_union, mem_inter_iff, mem_Iio, mem_singleton_iff, mem_Ioi]
    exact ⟨fun ⟨hya, hyb⟩ ↦ by
      rcases lt_trichotomy y x with h | rfl | h
      exacts [Or.inl ⟨⟨hya, hyb⟩, h⟩, Or.inr (Or.inl rfl), Or.inr (Or.inr ⟨⟨hya, hyb⟩, h⟩)],
      fun h ↦ by rcases h with ⟨hy, _⟩ | rfl | ⟨hy, _⟩; exacts [hy, hx, hy]⟩
  rw [ContinuousWithinAt, hunion, nhdsWithin_union, nhdsWithin_union, tendsto_sup, tendsto_sup]
  exact ⟨hleft, by rw [nhdsWithin_singleton]; exact tendsto_pure_nhds _ x, hright⟩

lemma arclengthParamOf_eq_of_curveLength_eq {X : Type*} [MetricSpace X] {γ : ℝ → X}
    {a b u t : ℝ} (_hab : a ≤ b) (hcont : ContinuousOn γ (Icc a b)) (hrect : IsRectifiableOn γ a b)
    (ht : t ∈ Icc a b) (hlen : curveLength γ a t = u) :
    arclengthParamOf γ a b u = γ t := by
  have hs_cont : ContinuousOn (fun s : ℝ ↦ curveLength γ a s) (Icc a b) :=
    continuousOn_curveLength_from' hcont hrect
  let S : Set ℝ := {s ∈ Icc a b | u ≤ curveLength γ a s}
  have hS_closed : IsClosed S := by
    rw [show S = Icc a b ∩ (fun s : ℝ ↦ curveLength γ a s) ⁻¹' Ici u by ext s; simp [S]]
    exact hs_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hS_bdd : BddBelow S := ⟨a, fun _ hs ↦ hs.1.1⟩
  have hS_ne : S.Nonempty := ⟨t, ht, hlen.ge⟩
  have hmem : sInf S ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have hle_t : sInf S ≤ t := csInf_le hS_bdd ⟨ht, hlen.ge⟩
  have heq_len : curveLength γ a (sInf S) = curveLength γ a t :=
    le_antisymm (curveLength_mono (b := a) (hrect.mono le_rfl ht.2) le_rfl hle_t)
      (hlen.symm ▸ hmem.2)
  have hadd := curveLength_add hmem.1.1 hle_t (hrect.mono le_rfl ht.2)
  rw [curveLength_def γ (sInf S) t] at hadd
  have hvar0 : eVariationOn γ (Icc (sInf S) t) = 0 :=
    ((ENNReal.toReal_eq_zero_iff _).mp (by linarith)).resolve_right
      (isRectifiableOn_iff.mp (hrect.mono hmem.1.1 ht.2))
  have heq_pt : γ (sInf S) = γ t := eq_of_edist_eq_zero (le_antisymm
    (hvar0 ▸ eVariationOn.edist_le γ (left_mem_Icc.mpr hle_t) (right_mem_Icc.mpr hle_t)) zero_le)
  rw [arclengthParamOf_def]; exact heq_pt

lemma pathIntegral_prefix_eq_arclengthParamOf {X : Type*} [MetricSpace X] (ρ : X → ℝ)
    {γ : ℝ → X} {a b t : ℝ} (ha : a ≤ t) (ht : t ≤ b)
    (hcont : ContinuousOn γ (Icc a b)) (hrect : IsRectifiableOn γ a b) :
    pathIntegral ρ γ a t =
      pathIntegral ρ (arclengthParamOf γ a b) 0 (curveLength γ a t) := by
  have hab : a ≤ b := ha.trans ht
  have hrect_at : IsRectifiableOn γ a t := hrect.mono le_rfl ht
  have hcl_nn : 0 ≤ curveLength γ a t := curveLength_nonneg γ a t
  have hcl_le : curveLength γ a t ≤ curveLength γ a b := curveLength_mono hrect le_rfl ht
  obtain ⟨harc_ab, _, _, _⟩ := isArclengthParam_arclengthParamOf hab hcont hrect
  rw [pathIntegral_eq_integral_of_isArclengthParam ρ harc_ab le_rfl hcl_nn hcl_le, pathIntegral_def]
  refine intervalIntegral.integral_congr ?_
  rw [uIcc_of_le hcl_nn]; intro v hv; dsimp only
  have hs_cont : ContinuousOn (fun s : ℝ ↦ curveLength γ a s) (Icc a t) :=
    continuousOn_curveLength_from' (hcont.mono (Icc_subset_Icc le_rfl ht)) hrect_at
  have hiv := intermediate_value_Icc ha hs_cont
  rw [curveLength_self] at hiv
  obtain ⟨s₀, hs₀, hs₀_eq⟩ := hiv hv
  have hs₀_ab : s₀ ∈ Icc a b := ⟨hs₀.1, hs₀.2.trans ht⟩
  rw [arclengthParamOf_eq_of_curveLength_eq ha (hcont.mono (Icc_subset_Icc le_rfl ht)) hrect_at
      hs₀ hs₀_eq,
    arclengthParamOf_eq_of_curveLength_eq hab hcont hrect hs₀_ab hs₀_eq]

/-- If $\phi : Y \to X$ is a $(1, \lambda)$-quasi-isometry between proper geodesic Gromov hyperbolic
spaces and $X_\epsilon$ ($\epsilon > 0$) is non-complete, then $Y_\epsilon$ is also non-complete. -/
theorem not_completeSpace_conformalDeformation_of_quasiIsometry {X Y : Type*}
    [MetricSpace X] [ProperSpace X] [TauCeti.IsGeodesicSpace X] [Metric.IsGromovHyperbolic X]
    [MetricSpace Y] [ProperSpace Y] [TauCeti.IsGeodesicSpace Y] [Metric.IsGromovHyperbolic Y]
    {δ lam ε : ℝ} (hδX : Metric.IsDeltaHyperbolic X δ) (hε : 0 < ε)
    {φ : Y → X} (hf : Metric.IsQuasiIsometry 1 lam φ)
    (o : Y) (ω : Metric.GromovBoundary o)
    (hncompX : ¬ CompleteSpace (ConformalDeformation
      (busemannDensity (φ o) (mapGromovBoundary (isRoughIsometry_of_isQuasiIsometry hf) o ω) ε))) :
    ¬ CompleteSpace (ConformalDeformation (busemannDensity o ω ε)) := by
  let ω' := mapGromovBoundary (isRoughIsometry_of_isQuasiIsometry hf) o ω
  obtain ⟨ψ, hg, hφψ, hψφ⟩ := hf.exists_quasiInverse
  have hlam : 0 ≤ lam := (Metric.isRoughIsometry_iff.mp (isRoughIsometry_of_isQuasiIsometry hf)).1
  let lam' : ℝ := 3 * lam
  have hf' : Metric.IsQuasiIsometry 1 lam' φ := hf.mono le_rfl (by dsimp [lam']; linarith)
  have hg' : Metric.IsQuasiIsometry 1 lam' ψ := by
    dsimp [lam']; convert hg using 2; ring
  have hφψ' : ∀ x : X, dist (φ (ψ x)) x ≤ lam' := fun x ↦ by
    have h1 := hφψ x; dsimp [lam']; linarith
  have hψφ' : ∀ y : Y, dist (ψ (φ y)) y ≤ lam' := fun y ↦ by
    have h1 := hψφ y; dsimp [lam']; linarith
  let ω'' := mapGromovBoundary (isRoughIsometry_of_isQuasiIsometry hg') (φ o) ω'
  have hneX :
      (Set.range (completionEmbed (ConformalDeformation (busemannDensity (φ o) ω' ε))))ᶜ.Nonempty :=
    (metricBoundary_nonempty_iff (ConformalDeformation (busemannDensity (φ o) ω' ε))).mpr hncompX
  obtain ⟨⟨δY, hδY⟩⟩ := ‹Metric.IsGromovHyperbolic Y›
  let δ_max : ℝ := max δ δY
  have hδX_max : Metric.IsDeltaHyperbolic X δ_max := hδX.mono (le_max_left _ _)
  have hδY_max : Metric.IsDeltaHyperbolic Y δ_max := hδY.mono (le_max_right _ _)
  let C₀ : ℝ := Real.exp (10 * ε * δ_max + ε)
  let C_fwd : ℝ := (2 + lam') * Real.exp (ε * (2 + lam')) *
    (2 * C₀ ^ 2 * Real.exp (5 * ε * lam'))
  let C_tail : ℝ := lam' * Real.exp (ε * lam') * Real.exp (5 * ε * lam') *
    (2 * C₀ ^ 2 * Real.exp (2 * ε))
  let C_bwd : ℝ := Real.exp (ε * (lam' + 6 * δ_max)) * C_fwd + 2 * C_tail
  let C_max : ℝ := max C_fwd C_bwd
  have hC_max_pos : 0 < C_max := lt_of_lt_of_le (by positivity : 0 < C_fwd) (le_max_left _ _)
  have hfar : ∀ xn : ℕ → X, (∀ R : ℝ, ∃ N : ℕ, ∀ n ≥ N, R ≤ dist (φ o) (xn n)) →
      ∀ R' : ℝ, ∃ N' : ℕ, ∀ n ≥ N', R' ≤ dist (ψ (φ o)) (ψ (xn n)) := by
    intro xn hxn R'
    obtain ⟨N, hN⟩ := hxn (R' + lam')
    refine ⟨N, fun n hn ↦ ?_⟩
    have hri := (Metric.isRoughIsometry_iff.mp (isRoughIsometry_of_isQuasiIsometry hg')).2
      (φ o) (xn n)
    linarith [(abs_le.mp hri).1, hN n hn]
  have hex_pt := exists_metricBoundary_limit_of_coarse (o₁ := ψ (φ o)) (ω₁ := ω'')
    (o₂ := φ o) (ω₂ := ω') (ε := ε) (2 + lam') hC_max_pos ψ (φ o) hfar
    (fun a b hab ↦
      (conformalDist_busemannDensity_roughIsometry hδY_max hδX_max hε.le hg' hf' hφψ'
        (φ o) ω' hab).2)
  rcases hneX with ⟨z₀, hz₀⟩
  obtain ⟨w₀, hw₀, _⟩ := hex_pt z₀ hz₀
  have hncompY'' : ¬ CompleteSpace (ConformalDeformation (busemannDensity (ψ (φ o)) ω'' ε)) :=
    (metricBoundary_nonempty_iff
      (ConformalDeformation (busemannDensity (ψ (φ o)) ω'' ε))).mp ⟨w₀, hw₀⟩
  have hneY'' :
      (Set.range (completionEmbed
        (ConformalDeformation (busemannDensity (ψ (φ o)) ω'' ε))))ᶜ.Nonempty :=
    (metricBoundary_nonempty_iff
      (ConformalDeformation (busemannDensity (ψ (φ o)) ω'' ε))).mpr hncompY''
  have hex_ptY := exists_metricBoundary_limit_of_coarse (o₁ := o) (ω₁ := ω)
    (o₂ := ψ (φ o)) (ω₂ := ω'') (ε := ε) 0 (Real.exp_pos _) id o
    (fun _ h ↦ h)
    (fun a b _ ↦ conformalDist_le_of_density_le (isConformalWeight_busemannDensity o ω ε)
      (isConformalWeight_busemannDensity (ψ (φ o)) ω'' ε) (Real.exp_pos _).le
      (fun z ↦ by
        have habs := abs_busemannFn_quasiInverse_sub_le hδY hf' hg' hψφ' o z ω
        rw [abs_sub_comm] at habs
        exact (busemannDensity_ratio_of_abs_sub_le hε.le habs).2) a b)
  rcases hneY'' with ⟨u₀, hu₀⟩
  obtain ⟨v₀, hv₀, _⟩ := hex_ptY u₀ hu₀
  exact (metricBoundary_nonempty_iff (ConformalDeformation (busemannDensity o ω ε))).mp ⟨v₀, hv₀⟩

end Helpers

end Papers.arxiv_2510_11114
