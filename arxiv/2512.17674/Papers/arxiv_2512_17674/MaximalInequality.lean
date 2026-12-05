module
/- Source paper attribution (adapted work):
Title: On the supremum and its location of the standardized uniform empirical process
Authors: Dietmar Ferger
Source: arXiv:2512.17674 (v1), https://arxiv.org/abs/2512.17674
Copyright: Copyright (c) 2025 Dietmar Ferger
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2512_17674.GridMartingaleMaximal

/-!
# Maximal Inequality for the Standardized Uniform Empirical Process

This module formalizes Lemma 1 of
Dietmar Ferger, *On the supremum and its location of the standardized uniform empirical process*
(`arXiv:2512.17674v1`): for every sample size $n \ge 1$, every $a \in (0, 1/2]$, and every
$\lambda > 0$,
$$\mathbb{P}\!\left(\sup_{a \le t \le 1 - a} \frac{|F_n(t) - t|}{\sqrt{t(1 - t)}} > \lambda\right)
  \le 2 \lambda^{-2} n^{-1} \left(\log\!\left(\frac{1 - a}{a}\right) + 1\right).$$

## Main declarations

* `Papers.arxiv_2512_17674.probReal_sup_Icc_half_stdUniformEmpiricalProcess_gt_le`:
  half-interval maximal inequality on $[a, 1/2]$.
* `Papers.arxiv_2512_17674.probReal_sup_Icc_stdUniformEmpiricalProcess_gt_le`:
  two-sided maximal inequality on $[a, 1 - a]$ in terms of `stdUniformEmpiricalProcess`.
* `Papers.arxiv_2512_17674.probReal_sup_Icc_div_sqrt_gt_le`:
  Lemma 1 in exact source normalization
  $\sup_{a \le t \le 1 - a} |F_n(t) - t| / \sqrt{t(1 - t)}$.

## Source correspondence

From `MaximizerStandardizedEmpiricalProcess.tex`
(`arXiv:2512.17674v1`, Section 2):

* `\label{left}`:
  `Papers.arxiv_2512_17674.probReal_sup_Icc_half_stdUniformEmpiricalProcess_gt_le`.
* `\label{maxinequalityQn}`, `\label{maxinequality}`:
  `Papers.arxiv_2512_17674.probReal_sup_Icc_stdUniformEmpiricalProcess_gt_le`,
  `Papers.arxiv_2512_17674.probReal_sup_Icc_div_sqrt_gt_le`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2512_17674

open Filter MeasureTheory Set TauCeti TauCeti.Probability ProbabilityTheory
open scoped ENNReal Finset Pointwise Topology

/-! ### Half-interval and two-sided maximal inequalities for $Q_n$ -/

section MaximalInequalities

private def halfIntervalProcess {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (t : ℝ) : ℝ :=
  |@empiricalCdfOfFintype (Fin n) _ ⟨⟨0, hn⟩⟩ x t - t| / √(t * (1 - t))

private lemma continuousWithinAt_halfIntervalProcess_Ici {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    ContinuousWithinAt (halfIntervalProcess hn x) (Set.Ici t) t := by
  unfold halfIntervalProcess
  have hnum : ContinuousWithinAt
      (fun u ↦ |@empiricalCdfOfFintype (Fin n) _ ⟨⟨0, hn⟩⟩ x u - u|) (Set.Ici t) t :=
    continuous_abs.continuousAt.comp_continuousWithinAt
      ((@continuousWithinAt_empiricalCdfOfFintype_Ici (Fin n) _ ⟨⟨0, hn⟩⟩ x t).sub
        continuousWithinAt_id)
  have hden : ContinuousWithinAt (fun u ↦ √(u * (1 - u))) (Set.Ici t) t :=
    ((continuous_id.mul (continuous_const.sub continuous_id)).sqrt).continuousWithinAt
  have hden_ne : √(t * (1 - t)) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos ht.1 (sub_pos.mpr ht.2))).ne'
  exact hnum.div hden hden_ne

private lemma bddAbove_image_halfIntervalProcess_Icc {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ)
    {a b : ℝ} (ha0 : 0 < a) (hb1 : b < 1) :
    BddAbove ((fun t : Set.Icc a b ↦ halfIntervalProcess hn x t.1) '' Set.univ) := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rcases lt_or_ge b a with hba | hab
  · have hemp : ((fun t : Set.Icc a b ↦ halfIntervalProcess hn x t.1) '' Set.univ) = ∅ := by
      ext y; simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_empty_iff_false, iff_false,
        not_exists]
      rintro ⟨t, hta, htb⟩; linarith
    rw [hemp]; exact bddAbove_empty
  · have h1b : 0 < 1 - b := sub_pos.mpr hb1
    have hden_lb : 0 < √(a * (1 - b)) := Real.sqrt_pos.mpr (mul_pos ha0 h1b)
    refine ⟨2 / √(a * (1 - b)), ?_⟩
    rintro _ ⟨⟨t, hta, htb⟩, -, rfl⟩
    unfold halfIntervalProcess
    have hcdf_nn : 0 ≤ @empiricalCdfOfFintype (Fin n) _ ⟨⟨0, hn⟩⟩ x t :=
      empiricalCdfOfFintype_nonneg x t
    have hcdf_le1 : @empiricalCdfOfFintype (Fin n) _ ⟨⟨0, hn⟩⟩ x t ≤ 1 :=
      empiricalCdfOfFintype_le_one x t
    have ht0 : 0 < t := ha0.trans_le hta
    have ht1 : t < 1 := htb.trans_lt hb1
    have hnum_le : |@empiricalCdfOfFintype (Fin n) _ ⟨⟨0, hn⟩⟩ x t - t| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith
    have hden_ge : √(a * (1 - b)) ≤ √(t * (1 - t)) :=
      Real.sqrt_le_sqrt (mul_le_mul hta (sub_le_sub_left htb 1) h1b.le ht0.le)
    exact (div_le_div_of_nonneg_right hnum_le (Real.sqrt_nonneg _)).trans
      (div_le_div_of_nonneg_left (by norm_num) hden_lb hden_ge)

private def dyadicGrid (a : ℝ) (m : ℕ) (r : Fin (2 ^ m + 1)) : ℝ :=
  a + ((r.1 : ℝ) / ((2 : ℝ) ^ m)) * ((1 / 2 : ℝ) - a)

private lemma strictMono_dyadicGrid {a : ℝ} (ha : a < 1 / 2) (m : ℕ) :
    StrictMono (dyadicGrid a m) := by
  intro i j hij
  dsimp [dyadicGrid]
  have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hdiff : 0 < (1 / 2 : ℝ) - a := sub_pos.mpr ha
  exact add_lt_add_right (mul_lt_mul_of_pos_right
    (div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) h2m) hdiff) a

private lemma dyadicGrid_zero (a : ℝ) (m : ℕ) :
    dyadicGrid a m 0 = a := by
  simp [dyadicGrid]

private lemma dyadicGrid_last (a : ℝ) (m : ℕ) :
    dyadicGrid a m (Fin.last (2 ^ m)) = 1 / 2 := by
  dsimp [dyadicGrid]
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  have h2m : ((2 : ℝ) ^ m) ≠ 0 := by positivity
  field_simp [h2m]
  ring

private lemma dyadicGrid_pos {a : ℝ} (ha0 : 0 < a) (ha : a < 1 / 2) (m : ℕ)
    (r : Fin (2 ^ m + 1)) : 0 < dyadicGrid a m r :=
  calc (0 : ℝ) < a := ha0
    _ = dyadicGrid a m 0 := (dyadicGrid_zero a m).symm
    _ ≤ dyadicGrid a m r := (strictMono_dyadicGrid ha m).monotone (Fin.zero_le r)

private lemma dyadicGrid_le_half {a : ℝ} (ha : a < 1 / 2) (m : ℕ)
    (r : Fin (2 ^ m + 1)) : dyadicGrid a m r ≤ 1 / 2 := by
  rw [← dyadicGrid_last a m]
  exact (strictMono_dyadicGrid ha m).monotone (Fin.le_last r)

private lemma dyadicGrid_succ_two_mul (a : ℝ) (m : ℕ) (r : Fin (2 ^ m + 1)) :
    dyadicGrid a (m + 1) ⟨2 * r.1, by have := r.2; simp [pow_succ]; omega⟩ =
      dyadicGrid a m r := by
  dsimp [dyadicGrid]
  push_cast
  rw [pow_succ]
  have h2m : ((2 : ℝ) ^ m) ≠ 0 := by positivity
  field_simp [h2m]

private lemma exists_dyadicGrid_mem_Ico {a : ℝ} (ha : a < 1 / 2) {t δ : ℝ}
    (ht : t ∈ Set.Ico a (1 / 2)) (hδ : 0 < δ) :
    ∃ (m : ℕ) (r : Fin (2 ^ m + 1)), dyadicGrid a m r ∈ Set.Ico t (t + δ) := by
  have hlen : 0 < (1 / 2 : ℝ) - a := sub_pos.mpr ha
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (((1 / 2 : ℝ) - a) / δ) one_lt_two
  have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  let y : ℝ := (t - a) * ((2 : ℝ) ^ m) / ((1 / 2 : ℝ) - a)
  have hy0 : 0 ≤ y := div_nonneg (mul_nonneg (sub_nonneg.mpr ht.1) h2m.le) hlen.le
  have hy_lt : y < (2 : ℝ) ^ m := by
    dsimp [y]
    rw [div_lt_iff₀ hlen]
    calc (t - a) * (2 : ℝ) ^ m < ((1 / 2 : ℝ) - a) * (2 : ℝ) ^ m :=
          mul_lt_mul_of_pos_right (sub_lt_sub_right ht.2 a) h2m
      _ = (2 : ℝ) ^ m * ((1 / 2 : ℝ) - a) := mul_comm _ _
  let k : ℕ := Nat.ceil y
  have hk_le : k ≤ 2 ^ m := Nat.ceil_le.mpr (by exact_mod_cast hy_lt.le)
  refine ⟨m, ⟨k, Nat.lt_succ_of_le hk_le⟩, ?_, ?_⟩
  · dsimp [dyadicGrid]
    have hky : y ≤ (k : ℝ) := Nat.le_ceil y
    have h2 : (t - a) * (2 : ℝ) ^ m ≤ (k : ℝ) * ((1 / 2 : ℝ) - a) :=
      (div_le_iff₀ hlen).mp hky
    have h1 : t - a ≤ ((k : ℝ) / ((2 : ℝ) ^ m)) * ((1 / 2 : ℝ) - a) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ h2m]
      exact h2
    linarith
  · dsimp [dyadicGrid]
    have hky : (k : ℝ) < y + 1 := Nat.ceil_lt_add_one hy0
    have hstep : ((1 / 2 : ℝ) - a) / ((2 : ℝ) ^ m) < δ :=
      (div_lt_iff₀ h2m).mpr (((div_lt_iff₀ hδ).mp hm).trans_eq (mul_comm _ _))
    have h1 : ((k : ℝ) / ((2 : ℝ) ^ m)) * ((1 / 2 : ℝ) - a) < (t - a) + δ := by
      calc ((k : ℝ) / ((2 : ℝ) ^ m)) * ((1 / 2 : ℝ) - a)
          < ((y + 1) / ((2 : ℝ) ^ m)) * ((1 / 2 : ℝ) - a) :=
            mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hky h2m) hlen
        _ = (t - a) + ((1 / 2 : ℝ) - a) / ((2 : ℝ) ^ m) := by
            dsimp [y]
            rw [add_div, add_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ hlen.ne',
              mul_div_cancel_right₀ _ h2m.ne', one_div_mul_eq_div]
        _ < (t - a) + δ := add_lt_add_right hstep (t - a)
    linarith

private lemma sSup_halfInterval_gt_iff_exists_dyadic {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ)
    {a lam : ℝ} (ha0 : 0 < a) (ha : a < 1 / 2) :
    lam < sSup ((fun t : Set.Icc a (1 / 2) ↦ halfIntervalProcess hn x t.1) '' Set.univ) ↔
      ∃ (m : ℕ) (r : Fin (2 ^ m + 1)), lam < halfIntervalProcess hn x (dyadicGrid a m r) := by
  constructor
  · intro hlt
    have hne : ((fun t : Set.Icc a (1 / 2) ↦ halfIntervalProcess hn x t.1) '' Set.univ).Nonempty :=
      ⟨halfIntervalProcess hn x a, ⟨a, le_rfl, ha.le⟩, Set.mem_univ _, rfl⟩
    obtain ⟨_, ⟨⟨t, hta, htb⟩, -, rfl⟩, ht_gt⟩ := (lt_csSup_iff
      (bddAbove_image_halfIntervalProcess_Icc hn x ha0 (by norm_num)) hne).mp hlt
    rcases eq_or_lt_of_le htb with rfl | ht_lt
    · refine ⟨0, Fin.last (2 ^ 0), ?_⟩
      rw [dyadicGrid_last]
      exact ht_gt
    · have ht_mem : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ha0.trans_le hta, ht_lt.trans (by norm_num)⟩
      have hcont := continuousWithinAt_halfIntervalProcess_Ici hn x ht_mem
      obtain ⟨u, htu, hsub_u⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp
        (hcont.eventually (lt_mem_nhds ht_gt))
      obtain ⟨m, r, hr_mem⟩ := exists_dyadicGrid_mem_Ico ha ⟨hta, ht_lt⟩ (sub_pos.mpr htu)
      refine ⟨m, r, hsub_u ⟨hr_mem.1, ?_⟩⟩
      linarith [hr_mem.2]
  · rintro ⟨m, r, hr⟩
    have hr_mem : dyadicGrid a m r ∈ Set.Icc a (1 / 2) := by
      refine ⟨?_, dyadicGrid_le_half ha m r⟩
      calc a = dyadicGrid a m 0 := (dyadicGrid_zero a m).symm
        _ ≤ dyadicGrid a m r := (strictMono_dyadicGrid ha m).monotone (Fin.zero_le r)
    exact hr.trans_le (le_csSup (bddAbove_image_halfIntervalProcess_Icc hn x ha0 (by norm_num))
      ⟨⟨dyadicGrid a m r, hr_mem⟩, Set.mem_univ _, rfl⟩)

/-- **Half-interval maximal inequality**: for every `0 < n`, `a ∈ (0, 1/2]`, and `lam > 0`,
$$\mathbb{P}\!\left(\sup_{a \le t \le 1/2} \frac{|F_n(t) - t|}{\sqrt{t(1 - t)}} > \lambda\right)
  \le \lambda^{-2} n^{-1} \left(\log\!\left(\frac{1 - a}{a}\right) + 1\right).$$ -/
theorem probReal_sup_Icc_half_stdUniformEmpiricalProcess_gt_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} (hn : 0 < n)
    {X : Fin n → Ω → ℝ} (hX_indep : iIndepFun X P)
    (hX_law : ∀ i, HasLaw (X i) (uniformMeasure 0 1) P)
    {a lam : ℝ} (ha0 : 0 < a) (ha12 : a ≤ 1 / 2) (hlam : 0 < lam) :
    P.real {ω | lam * √(n : ℝ) <
        sSup ((fun t : Set.Icc a (1 / 2) ↦
          stdUniformEmpiricalProcess n (fun i ↦ X i ω) t.1) '' Set.univ)} ≤
      lam⁻¹ ^ 2 * (n : ℝ)⁻¹ * (Real.log ((1 - a) / a) + 1) := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hsn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hsup_eq : ∀ x : Fin n → ℝ,
      sSup ((fun t : Set.Icc a (1 / 2) ↦ stdUniformEmpiricalProcess n x t.1) '' Set.univ) =
        √(n : ℝ) *
          sSup ((fun t : Set.Icc a (1 / 2) ↦ halfIntervalProcess hn x t.1) '' Set.univ) := by
    intro x
    let S := (fun t : Set.Icc a (1 / 2) ↦ halfIntervalProcess hn x t.1) '' Set.univ
    have himg : ((fun t : Set.Icc a (1 / 2) ↦ stdUniformEmpiricalProcess n x t.1) '' Set.univ) =
        (√(n : ℝ)) • S := by
      ext y
      simp only [S, Set.mem_image, Set.mem_univ, true_and, Set.mem_smul_set, smul_eq_mul,
        exists_exists_eq_and]
      refine exists_congr fun t ↦ ?_
      rw [stdUniformEmpiricalProcess_apply_of_pos hn, halfIntervalProcess, abs_mul,
        abs_of_nonneg hsn_pos.le, mul_div_assoc]
    rw [himg, Real.sSup_smul_of_nonneg hsn_pos.le, smul_eq_mul]
  have hVec : HasLaw (fun ω i ↦ X i ω) (unifPi n) P := hX_indep.hasLaw_pi hX_law
  have hevent_eq : {ω | lam * √(n : ℝ) <
      sSup ((fun t : Set.Icc a (1 / 2) ↦
        stdUniformEmpiricalProcess n (fun i ↦ X i ω) t.1) '' Set.univ)} =
      (fun ω i ↦ X i ω) ⁻¹'
        {x : Fin n → ℝ | lam <
          sSup ((fun t : Set.Icc a (1 / 2) ↦ halfIntervalProcess hn x t.1) '' Set.univ)} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, hsup_eq]
    constructor
    · intro hlt; exact lt_of_mul_lt_mul_left (by linarith) hsn_pos.le
    · intro hlt; linarith [mul_lt_mul_of_pos_left hlt hsn_pos]
  rcases eq_or_lt_of_le ha12 with rfl | ha_lt
  · let s0 : Fin 1 → ℝ := fun _ ↦ 1 / 2
    have hsingle : ∀ x : Fin n → ℝ,
        sSup ((fun t : Set.Icc (1 / 2 : ℝ) (1 / 2) ↦ halfIntervalProcess hn x t.1) '' Set.univ) =
          halfIntervalProcess hn x (1 / 2) := by
      intro x
      have himg : ((fun t : Set.Icc (1 / 2 : ℝ) (1 / 2) ↦ halfIntervalProcess hn x t.1) ''
          Set.univ) = {halfIntervalProcess hn x (1 / 2)} := by
        ext y; simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_singleton_iff]
        constructor
        · rintro ⟨⟨t, h1, h2⟩, rfl⟩; have : t = 1 / 2 := le_antisymm h2 h1; simp [this]
        · rintro rfl; exact ⟨⟨1 / 2, le_rfl, le_rfl⟩, rfl⟩
      rw [himg, csSup_singleton]
    have hm_set : MeasurableSet {x : Fin n → ℝ | lam < halfIntervalProcess hn x (1 / 2)} := by
      refine measurableSet_lt measurable_const ?_
      have hfn : (fun x : Fin n → ℝ ↦ halfIntervalProcess hn x (1 / 2)) =
          fun x ↦ |((n : ℝ)⁻¹ * ∑ i : Fin n,
            (Set.Iic (1 / 2 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (x i)) -
            1 / 2| / √((1 / 2 : ℝ) * (1 - 1 / 2)) := by
        ext x; unfold halfIntervalProcess; rw [empiricalCdfOfFintype_apply, Fintype.card_fin]; rfl
      rw [hfn]
      exact (Measurable.norm (Measurable.sub
        (Measurable.mul (measurable_const (a := (n : ℝ)⁻¹))
          (Finset.measurable_sum Finset.univ fun i _ ↦
            (measurable_const.indicator measurableSet_Iic).comp (measurable_pi_apply i)))
        (measurable_const (a := (1 / 2 : ℝ))))).div
        (measurable_const (a := √((1 / 2 : ℝ) * (1 - 1 / 2))))
    rw [hevent_eq]
    have hpre_eq : (fun ω i ↦ X i ω) ⁻¹'
        {x : Fin n → ℝ | lam <
          sSup ((fun t : Set.Icc (1 / 2 : ℝ) (1 / 2) ↦ halfIntervalProcess hn x t.1) ''
            Set.univ)} =
        (fun ω i ↦ X i ω) ⁻¹' {x : Fin n → ℝ | lam < halfIntervalProcess hn x (1 / 2)} := by
      ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, hsingle]
    have hlaw_eq : P.real ((fun ω i ↦ X i ω) ⁻¹'
        {x : Fin n → ℝ | lam < halfIntervalProcess hn x (1 / 2)}) =
        (unifPi n).real {x : Fin n → ℝ | lam < halfIntervalProcess hn x (1 / 2)} :=
      hVec.measureReal_eq hm_set
    rw [hpre_eq, hlaw_eq]
    have hgrid := probReal_max_grid_gt_le hn (s := s0)
      (fun i j hij ↦ absurd hij (by omega))
      (fun _ ↦ by dsimp [s0]; norm_num) (fun _ ↦ by dsimp [s0]; norm_num) hlam
    have hset_eq : {x : Fin n → ℝ | lam < halfIntervalProcess hn x (1 / 2)} =
        {x : Fin n → ℝ | ∃ r : Fin 1,
          lam < |@empiricalCdfOfFintype (Fin n) _ ⟨⟨0, hn⟩⟩ x (s0 r) - s0 r| /
            √(s0 r * (1 - s0 r))} := by
      ext x; simp [halfIntervalProcess, s0]
    rw [hset_eq]
    refine hgrid.trans_eq ?_
    simp [s0]
    norm_num
  · let E : ℕ → Set (Fin n → ℝ) := fun m ↦
      {x : Fin n → ℝ | ∃ r : Fin (2 ^ m + 1),
        lam < halfIntervalProcess hn x (dyadicGrid a m r)}
    have hE_meas : ∀ m : ℕ, MeasurableSet (E m) := fun m ↦ by
      have heq : E m = ⋃ r : Fin (2 ^ m + 1),
          {x : Fin n → ℝ | lam < halfIntervalProcess hn x (dyadicGrid a m r)} := by
        ext x; simp [E]
      rw [heq]
      refine MeasurableSet.iUnion fun r ↦ measurableSet_lt measurable_const ?_
      have hfn : (fun x : Fin n → ℝ ↦ halfIntervalProcess hn x (dyadicGrid a m r)) =
          fun x ↦ |((n : ℝ)⁻¹ * ∑ i : Fin n,
            (Set.Iic (dyadicGrid a m r)).indicator (fun _ ↦ (1 : ℝ)) (x i)) - dyadicGrid a m r| /
            √(dyadicGrid a m r * (1 - dyadicGrid a m r)) := by
        ext x; unfold halfIntervalProcess; rw [empiricalCdfOfFintype_apply, Fintype.card_fin]; rfl
      rw [hfn]
      exact (Measurable.norm (Measurable.sub
        (Measurable.mul (measurable_const (a := (n : ℝ)⁻¹))
          (Finset.measurable_sum Finset.univ fun i _ ↦
            (measurable_const.indicator measurableSet_Iic).comp (measurable_pi_apply i)))
        (measurable_const (a := dyadicGrid a m r)))).div
        (measurable_const (a := √(dyadicGrid a m r * (1 - dyadicGrid a m r))))
    have hE_mono : Monotone E := by
      intro m₁ m₂ hm
      induction hm with
      | refl => exact Subset.rfl
      | @step k _ ih =>
        refine ih.trans fun x ⟨r, hr⟩ ↦ ?_
        refine ⟨⟨2 * r.1, by have := r.2; simp [pow_succ]; omega⟩, ?_⟩
        rw [dyadicGrid_succ_two_mul]; exact hr
    have hUnion : {x : Fin n → ℝ | lam <
        sSup ((fun t : Set.Icc a (1 / 2) ↦ halfIntervalProcess hn x t.1) '' Set.univ)} =
        ⋃ m : ℕ, E m := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, E]
      exact sSup_halfInterval_gt_iff_exists_dyadic hn x ha0 ha_lt
    have hlaw_eq : P.real ((fun ω i ↦ X i ω) ⁻¹' ⋃ m : ℕ, E m) =
        (unifPi n).real (⋃ m : ℕ, E m) :=
      hVec.measureReal_eq (MeasurableSet.iUnion hE_meas)
    rw [hevent_eq, hUnion, hlaw_eq]
    have hlim := MeasureTheory.tendsto_measure_iUnion_atTop (μ := unifPi n) hE_mono
    have hlim_real : Tendsto (fun m ↦ (unifPi n).real (E m)) atTop
        (𝓝 ((unifPi n).real (⋃ m, E m))) :=
      (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hlim
    refine le_of_tendsto hlim_real (Eventually.of_forall fun m ↦ ?_)
    have hgrid := probReal_max_grid_gt_le hn (s := dyadicGrid a m)
      (strictMono_dyadicGrid ha_lt m)
      (dyadicGrid_pos ha0 ha_lt m)
      (fun r ↦ (dyadicGrid_le_half ha_lt m r).trans_lt (by norm_num)) hlam
    refine hgrid.trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hsum := sum_grid_step_le_log (strictMono_dyadicGrid ha_lt m)
      (dyadicGrid_pos ha0 ha_lt m)
      (fun r ↦ (dyadicGrid_le_half ha_lt m r).trans_lt (by norm_num))
    rw [dyadicGrid_zero, dyadicGrid_last] at hsum
    have hlog_half : Real.log ((1 / 2 : ℝ) / (1 - 1 / 2)) = 0 := by norm_num
    have hlog_inv : -Real.log (a / (1 - a)) = Real.log ((1 - a) / a) := by
      rw [← Real.log_inv, inv_div]
    linarith

private lemma reflection_sup_eq_of_ne {n : ℕ} (hn : 0 < n) {a : ℝ} (ha0 : 0 < a) (ha12 : a ≤ 1 / 2)
    {x : Fin n → ℝ} (hrat : ∀ (i : Fin n) (q : ℚ), x i ≠ (q : ℝ))
    (hend : ∀ i : Fin n, x i ≠ 1 - a) (hhalf : ∀ i : Fin n, x i ≠ 1 / 2) :
    sSup ((fun t : Set.Icc (1 / 2 : ℝ) (1 - a) ↦ stdUniformEmpiricalProcess n x t.1) '' Set.univ) =
      sSup ((fun s : Set.Icc a (1 / 2) ↦
        stdUniformEmpiricalProcess n (fun i ↦ 1 - x i) s.1) '' Set.univ) := by
  have hpoint_eq : ∀ (x : Fin n → ℝ) {t : ℝ}, (∀ i : Fin n, x i ≠ t) →
      stdUniformEmpiricalProcess n x t =
        stdUniformEmpiricalProcess n (fun i ↦ 1 - x i) (1 - t) := by
    intro x t hne
    let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    rw [stdUniformEmpiricalProcess_apply_of_pos hn, stdUniformEmpiricalProcess_apply_of_pos hn,
      empiricalCdfOfFintype_apply, empiricalCdfOfFintype_apply, Fintype.card_fin]
    have hsum : (∑ i : Fin n, (Set.Iic (1 - t)).indicator (1 : ℝ → ℝ) (1 - x i)) =
        (n : ℝ) - ∑ i : Fin n, (Set.Iic t).indicator (1 : ℝ → ℝ) (x i) := by
      have hterm : ∀ i : Fin n,
          (Set.Iic (1 - t)).indicator (1 : ℝ → ℝ) (1 - x i) =
            1 - (Set.Iic t).indicator (1 : ℝ → ℝ) (x i) := fun i ↦ by
        by_cases hle : x i ≤ t
        · have hnot : ¬ (1 - x i ≤ 1 - t) := by linarith [lt_of_le_of_ne hle (hne i)]
          simp [hle, hnot]
        · have hle' : 1 - x i ≤ 1 - t := by linarith
          simp [hle, hle']
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
    rw [hsum]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hrad : (1 - t) * (1 - (1 - t)) = t * (1 - t) := by ring
    have hdiff : ((n : ℝ)⁻¹ * ((n : ℝ) - ∑ i : Fin n, (Set.Iic t).indicator (1 : ℝ → ℝ) (x i)) -
        (1 - t)) = -((n : ℝ)⁻¹ * ∑ i : Fin n, (Set.Iic t).indicator (1 : ℝ → ℝ) (x i) - t) := by
      field_simp [hn_ne]; ring
    rw [hrad, hdiff, mul_neg, abs_neg]
  have hsn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hbd_r : BddAbove ((fun s : Set.Icc a (1 / 2) ↦
      stdUniformEmpiricalProcess n (fun i ↦ 1 - x i) s.1) '' Set.univ) := by
    obtain ⟨B, hB⟩ := bddAbove_image_halfIntervalProcess_Icc hn (fun i ↦ 1 - x i)
      (a := a) (b := 1 / 2) ha0 (by norm_num)
    refine ⟨√(n : ℝ) * B, ?_⟩
    rintro _ ⟨s, -, rfl⟩
    dsimp only
    rw [stdUniformEmpiricalProcess_apply_of_pos hn, abs_mul, abs_of_nonneg hsn_pos.le,
      mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hB ⟨s, Set.mem_univ s, rfl⟩) hsn_pos.le
  have hbd_l : BddAbove ((fun t : Set.Icc (1 / 2 : ℝ) (1 - a) ↦
      stdUniformEmpiricalProcess n x t.1) '' Set.univ) := by
    obtain ⟨B, hB⟩ := bddAbove_image_halfIntervalProcess_Icc hn x
      (a := 1 / 2) (b := 1 - a) (by norm_num) (by linarith)
    refine ⟨√(n : ℝ) * B, ?_⟩
    rintro _ ⟨t, -, rfl⟩
    dsimp only
    rw [stdUniformEmpiricalProcess_apply_of_pos hn, abs_mul, abs_of_nonneg hsn_pos.le,
      mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hB ⟨t, Set.mem_univ t, rfl⟩) hsn_pos.le
  have hne_l : ((fun t : Set.Icc (1 / 2 : ℝ) (1 - a) ↦
      stdUniformEmpiricalProcess n x t.1) '' Set.univ).Nonempty :=
    ⟨stdUniformEmpiricalProcess n x (1 / 2), ⟨1 / 2, le_rfl, by linarith⟩, Set.mem_univ _, rfl⟩
  have hne_r : ((fun s : Set.Icc a (1 / 2) ↦
      stdUniformEmpiricalProcess n (fun i ↦ 1 - x i) s.1) '' Set.univ).Nonempty :=
    ⟨stdUniformEmpiricalProcess n (fun i ↦ 1 - x i) (1 / 2), ⟨1 / 2, ha12, le_rfl⟩, Set.mem_univ _,
      rfl⟩
  apply le_antisymm
  · refine csSup_le hne_l ?_
    rintro _ ⟨⟨t, ht1, ht2⟩, -, rfl⟩
    dsimp only
    rcases eq_or_lt_of_le ht2 with rfl | ht_lt
    · rw [hpoint_eq x hend]
      exact le_csSup hbd_r ⟨⟨1 - (1 - a), by linarith, by linarith⟩, Set.mem_univ _, rfl⟩
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have ht_mem : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have hcont := continuousWithinAt_stdUniformEmpiricalProcess_Ici x ht_mem
      obtain ⟨u, htu, hsub_u⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp
        (hcont.eventually (lt_mem_nhds (sub_lt_self _ hε)))
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show t < min u (1 - a) from lt_min htu ht_lt)
      have hq_gt : stdUniformEmpiricalProcess n x t - ε <
          stdUniformEmpiricalProcess n x (q : ℝ) :=
        hsub_u ⟨hq1.le, (lt_min_iff.mp hq2).1⟩
      rw [hpoint_eq x (fun i ↦ hrat i q)] at hq_gt
      have hq_le := le_csSup hbd_r
        ⟨⟨1 - (q : ℝ), by linarith [(lt_min_iff.mp hq2).2], by linarith⟩, Set.mem_univ _, rfl⟩
      linarith
  · refine csSup_le hne_r ?_
    rintro _ ⟨⟨s, hs1, hs2⟩, -, rfl⟩
    dsimp only
    rcases eq_or_lt_of_le hs2 with rfl | hs_lt
    · have h12 : (1 : ℝ) - (1 / 2 : ℝ) = 1 / 2 := by norm_num
      have heq := hpoint_eq x hhalf
      rw [h12] at heq
      rw [← heq]
      exact le_csSup hbd_l ⟨⟨1 / 2, le_rfl, by linarith⟩, Set.mem_univ _, rfl⟩
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hs_mem : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨ha0.trans_le hs1, hs_lt.trans (by norm_num)⟩
      have hcont := continuousWithinAt_stdUniformEmpiricalProcess_Ici (fun i ↦ 1 - x i) hs_mem
      obtain ⟨u, hsu, hsub_u⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp
        (hcont.eventually (lt_mem_nhds (sub_lt_self _ hε)))
      have hsu' : s < u := hsu
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max (1 - u) (1 / 2) < 1 - s from
        max_lt (by linarith) (by linarith))
      have hq_ge_s : s ≤ 1 - (q : ℝ) := by linarith [hq2]
      have hq_lt_u : 1 - (q : ℝ) < u := by linarith [(max_lt_iff.mp hq1).1]
      have hq_gt : stdUniformEmpiricalProcess n (fun i ↦ 1 - x i) s - ε <
          stdUniformEmpiricalProcess n (fun i ↦ 1 - x i) (1 - (q : ℝ)) :=
        hsub_u ⟨hq_ge_s, hq_lt_u⟩
      have hq_eq : stdUniformEmpiricalProcess n x (q : ℝ) =
          stdUniformEmpiricalProcess n (fun i ↦ 1 - x i) (1 - (q : ℝ)) :=
        hpoint_eq x (fun i ↦ hrat i q)
      rw [← hq_eq] at hq_gt
      have hq_le := le_csSup hbd_l
        ⟨⟨(q : ℝ), (max_lt_iff.mp hq1).2.le, by linarith⟩, Set.mem_univ _, rfl⟩
      linarith

/-- **Two-sided maximal inequality** in terms of `stdUniformEmpiricalProcess`: for every `0 < n`,
`a ∈ (0, 1/2]`, and `lam > 0`,
$$\mathbb{P}\!\left(\sup_{a \le t \le 1 - a} Q_n(t) > \lambda \sqrt{n}\right)
  \le 2 \lambda^{-2} n^{-1} \left(\log\!\left(\frac{1 - a}{a}\right) + 1\right).$$ -/
theorem probReal_sup_Icc_stdUniformEmpiricalProcess_gt_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {X : Fin n → Ω → ℝ} (hX_indep : iIndepFun X P)
    (hX_law : ∀ i, HasLaw (X i) (uniformMeasure 0 1) P)
    {a lam : ℝ} (ha0 : 0 < a) (ha12 : a ≤ 1 / 2) (hlam : 0 < lam) :
    P.real {ω | lam * √(n : ℝ) <
        sSup ((fun t : Set.Icc a (1 - a) ↦
          stdUniformEmpiricalProcess n (fun i ↦ X i ω) t.1) '' Set.univ)} ≤
      2 * lam⁻¹ ^ 2 * (n : ℝ)⁻¹ * (Real.log ((1 - a) / a) + 1) := by
  have hsplit_sup : ∀ ω : Ω,
      sSup ((fun t : Set.Icc a (1 - a) ↦
          stdUniformEmpiricalProcess n (fun i ↦ X i ω) t.1) '' Set.univ) ≤
        max
          (sSup ((fun t : Set.Icc a (1 / 2) ↦
            stdUniformEmpiricalProcess n (fun i ↦ X i ω) t.1) '' Set.univ))
          (sSup ((fun t : Set.Icc (1 / 2 : ℝ) (1 - a) ↦
            stdUniformEmpiricalProcess n (fun i ↦ X i ω) t.1) '' Set.univ)) := by
    intro ω
    have hsn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    have hbd_l : BddAbove ((fun t : Set.Icc a (1 / 2) ↦
        stdUniformEmpiricalProcess n (fun i ↦ X i ω) t.1) '' Set.univ) := by
      obtain ⟨B, hB⟩ := bddAbove_image_halfIntervalProcess_Icc hn (fun i ↦ X i ω)
        (a := a) (b := 1 / 2) ha0 (by norm_num)
      refine ⟨√(n : ℝ) * B, ?_⟩
      rintro _ ⟨t, -, rfl⟩
      dsimp only
      rw [stdUniformEmpiricalProcess_apply_of_pos hn, abs_mul, abs_of_nonneg hsn_pos.le,
        mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (hB ⟨t, Set.mem_univ t, rfl⟩) hsn_pos.le
    have hbd_r : BddAbove ((fun t : Set.Icc (1 / 2 : ℝ) (1 - a) ↦
        stdUniformEmpiricalProcess n (fun i ↦ X i ω) t.1) '' Set.univ) := by
      obtain ⟨B, hB⟩ := bddAbove_image_halfIntervalProcess_Icc hn (fun i ↦ X i ω)
        (a := 1 / 2) (b := 1 - a) (by norm_num) (by linarith)
      refine ⟨√(n : ℝ) * B, ?_⟩
      rintro _ ⟨t, -, rfl⟩
      dsimp only
      rw [stdUniformEmpiricalProcess_apply_of_pos hn, abs_mul, abs_of_nonneg hsn_pos.le,
        mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (hB ⟨t, Set.mem_univ t, rfl⟩) hsn_pos.le
    have hne_all : ((fun t : Set.Icc a (1 - a) ↦
        stdUniformEmpiricalProcess n (fun i ↦ X i ω) t.1) '' Set.univ).Nonempty :=
      ⟨stdUniformEmpiricalProcess n (fun i ↦ X i ω) (1 / 2), ⟨1 / 2, ha12, by linarith⟩,
        Set.mem_univ _, rfl⟩
    refine csSup_le hne_all ?_
    rintro _ ⟨⟨t, hta, htb⟩, -, rfl⟩
    rcases le_total t (1 / 2) with ht12 | ht12
    · exact (le_csSup hbd_l ⟨⟨t, hta, ht12⟩, Set.mem_univ _, rfl⟩).trans (le_max_left _ _)
    · exact (le_csSup hbd_r ⟨⟨t, ht12, htb⟩, Set.mem_univ _, rfl⟩).trans (le_max_right _ _)
  have hsub : {ω | lam * √(n : ℝ) <
      sSup ((fun t : Set.Icc a (1 - a) ↦
        stdUniformEmpiricalProcess n (fun i ↦ X i ω) t.1) '' Set.univ)} ⊆
      {ω | lam * √(n : ℝ) <
        sSup ((fun t : Set.Icc a (1 / 2) ↦
          stdUniformEmpiricalProcess n (fun i ↦ X i ω) t.1) '' Set.univ)} ∪
      {ω | lam * √(n : ℝ) <
        sSup ((fun t : Set.Icc (1 / 2 : ℝ) (1 - a) ↦
          stdUniformEmpiricalProcess n (fun i ↦ X i ω) t.1) '' Set.univ)} := by
    intro ω hω
    change lam * √(n : ℝ) < _ at hω
    exact lt_max_iff.mp (hω.trans_le (hsplit_sup ω))
  have hleft := probReal_sup_Icc_half_stdUniformEmpiricalProcess_gt_le hn hX_indep hX_law
    ha0 ha12 hlam
  have hrev_meas : Measurable (fun u : ℝ ↦ 1 - u) := by fun_prop
  have hX'_indep : iIndepFun (fun i ω ↦ 1 - X i ω) P :=
    hX_indep.comp (fun _ u ↦ 1 - u) (fun _ ↦ hrev_meas)
  have hX'_law : ∀ i, HasLaw (fun ω ↦ 1 - X i ω) (uniformMeasure 0 1) P := fun i ↦ by
    refine ⟨hrev_meas.comp_aemeasurable (hX_law i).aemeasurable, ?_⟩
    rw [← Function.comp_def, ← AEMeasurable.map_map_of_aemeasurable hrev_meas.aemeasurable
      (hX_law i).aemeasurable, (hX_law i).map_eq, map_one_sub_uniformMeasure_zero_one]
  have hright_ref := probReal_sup_Icc_half_stdUniformEmpiricalProcess_gt_le hn hX'_indep hX'_law
    ha0 ha12 hlam
  let _ : NullSingletonClass (uniformMeasure (0 : ℝ) 1) := by
    rw [uniformMeasure_eq_withDensity]; infer_instance
  have hae_ne : ∀ (i : Fin n) (c : ℝ), ∀ᵐ ω ∂P, X i ω ≠ c := fun i c ↦ by
    have hnull : P {ω | X i ω = c} = 0 := by
      have hpre : {ω | X i ω = c} = X i ⁻¹' {c} := rfl
      rw [hpre, ← Measure.map_apply_of_aemeasurable (hX_law i).aemeasurable
        (measurableSet_singleton c), (hX_law i).map_eq]
      exact measure_singleton c
    exact ae_iff.mpr (by simpa using hnull)
  have hae_rat : ∀ᵐ ω ∂P, ∀ (i : Fin n) (q : ℚ), X i ω ≠ (q : ℝ) :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun q ↦ hae_ne i (q : ℝ)
  have hae_end : ∀ᵐ ω ∂P, ∀ i : Fin n, X i ω ≠ 1 - a :=
    ae_all_iff.mpr fun i ↦ hae_ne i (1 - a)
  have hae_half : ∀ᵐ ω ∂P, ∀ i : Fin n, X i ω ≠ 1 / 2 :=
    ae_all_iff.mpr fun i ↦ hae_ne i (1 / 2)
  have hae_P : ∀ᵐ ω ∂P,
      sSup ((fun t : Set.Icc (1 / 2 : ℝ) (1 - a) ↦
        stdUniformEmpiricalProcess n (fun i ↦ X i ω) t.1) '' Set.univ) =
      sSup ((fun s : Set.Icc a (1 / 2) ↦
        stdUniformEmpiricalProcess n (fun i ↦ 1 - X i ω) s.1) '' Set.univ) := by
    filter_upwards [hae_rat, hae_end, hae_half] with ω hrat hend hhalf
    exact reflection_sup_eq_of_ne hn ha0 ha12 hrat hend hhalf
  have hev_congr :
      {ω | lam * √(n : ℝ) <
        sSup ((fun t : Set.Icc (1 / 2 : ℝ) (1 - a) ↦
          stdUniformEmpiricalProcess n (fun i ↦ X i ω) t.1) '' Set.univ)} =ᵐ[P]
      {ω | lam * √(n : ℝ) <
        sSup ((fun s : Set.Icc a (1 / 2) ↦
          stdUniformEmpiricalProcess n (fun i ↦ 1 - X i ω) s.1) '' Set.univ)} :=
    hae_P.mono fun ω heq ↦ by simp only [Set.mem_ofPred_eq, heq]
  have hright : P.real {ω | lam * √(n : ℝ) <
      sSup ((fun t : Set.Icc (1 / 2 : ℝ) (1 - a) ↦
        stdUniformEmpiricalProcess n (fun i ↦ X i ω) t.1) '' Set.univ)} ≤
      lam⁻¹ ^ 2 * (n : ℝ)⁻¹ * (Real.log ((1 - a) / a) + 1) := by
    rw [measureReal_congr hev_congr]
    exact hright_ref
  calc P.real {ω | lam * √(n : ℝ) <
        sSup ((fun t : Set.Icc a (1 - a) ↦
          stdUniformEmpiricalProcess n (fun i ↦ X i ω) t.1) '' Set.univ)}
      ≤ P.real ({ω | lam * √(n : ℝ) <
          sSup ((fun t : Set.Icc a (1 / 2) ↦
            stdUniformEmpiricalProcess n (fun i ↦ X i ω) t.1) '' Set.univ)} ∪
        {ω | lam * √(n : ℝ) <
          sSup ((fun t : Set.Icc (1 / 2 : ℝ) (1 - a) ↦
            stdUniformEmpiricalProcess n (fun i ↦ X i ω) t.1) '' Set.univ)}) :=
        measureReal_mono hsub
    _ ≤ P.real {ω | lam * √(n : ℝ) <
          sSup ((fun t : Set.Icc a (1 / 2) ↦
            stdUniformEmpiricalProcess n (fun i ↦ X i ω) t.1) '' Set.univ)} +
        P.real {ω | lam * √(n : ℝ) <
          sSup ((fun t : Set.Icc (1 / 2 : ℝ) (1 - a) ↦
            stdUniformEmpiricalProcess n (fun i ↦ X i ω) t.1) '' Set.univ)} :=
        measureReal_union_le _ _
    _ ≤ lam⁻¹ ^ 2 * (n : ℝ)⁻¹ * (Real.log ((1 - a) / a) + 1) +
        lam⁻¹ ^ 2 * (n : ℝ)⁻¹ * (Real.log ((1 - a) / a) + 1) :=
        add_le_add hleft hright
    _ = 2 * lam⁻¹ ^ 2 * (n : ℝ)⁻¹ * (Real.log ((1 - a) / a) + 1) := by ring

/-- **Two-sided maximal inequality for the standardized empirical discrepancy**: for every `0 < n`,
every `a ∈ (0, 1/2]`, and every `lam > 0`,
$$\mathbb{P}\!\left(\sup_{a \le t \le 1 - a} \frac{|F_n(t) - t|}{\sqrt{t(1 - t)}} > \lambda\right)
  \le 2 \lambda^{-2} n^{-1} \left(\log\!\left(\frac{1 - a}{a}\right) + 1\right).$$ -/
theorem probReal_sup_Icc_div_sqrt_gt_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {X : Fin n → Ω → ℝ} (hX_indep : iIndepFun X P)
    (hX_law : ∀ i, HasLaw (X i) (uniformMeasure 0 1) P)
    {a lam : ℝ} (ha0 : 0 < a) (ha12 : a ≤ 1 / 2) (hlam : 0 < lam) :
    P.real {ω | lam <
        sSup ((fun t : Set.Icc a (1 - a) ↦
          |@empiricalCdfOfFintype (Fin n) _ ⟨⟨0, hn⟩⟩ (fun i ↦ X i ω) t.1 - t.1| /
            √(t.1 * (1 - t.1))) '' Set.univ)} ≤
      2 * lam⁻¹ ^ 2 * (n : ℝ)⁻¹ * (Real.log ((1 - a) / a) + 1) := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hsn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hset_eq : {ω | lam <
      sSup ((fun t : Set.Icc a (1 - a) ↦
        |@empiricalCdfOfFintype (Fin n) _ ⟨⟨0, hn⟩⟩ (fun i ↦ X i ω) t.1 - t.1| /
          √(t.1 * (1 - t.1))) '' Set.univ)} =
      {ω | lam * √(n : ℝ) <
        sSup ((fun t : Set.Icc a (1 - a) ↦
          stdUniformEmpiricalProcess n (fun i ↦ X i ω) t.1) '' Set.univ)} := by
    ext ω
    let S := (fun t : Set.Icc a (1 - a) ↦
      |@empiricalCdfOfFintype (Fin n) _ ⟨⟨0, hn⟩⟩ (fun i ↦ X i ω) t.1 - t.1| /
        √(t.1 * (1 - t.1))) '' Set.univ
    have himg : ((fun t : Set.Icc a (1 - a) ↦
        stdUniformEmpiricalProcess n (fun i ↦ X i ω) t.1) '' Set.univ) = (√(n : ℝ)) • S := by
      ext y
      simp only [S, Set.mem_image, Set.mem_univ, true_and, Set.mem_smul_set, smul_eq_mul,
        exists_exists_eq_and]
      refine exists_congr fun t ↦ ?_
      rw [stdUniformEmpiricalProcess_apply_of_pos hn, abs_mul, abs_of_nonneg hsn_pos.le,
        mul_div_assoc]
    simp only [Set.mem_ofPred_eq, himg, Real.sSup_smul_of_nonneg hsn_pos.le, smul_eq_mul]
    constructor
    · intro hlt; linarith [mul_lt_mul_of_pos_left hlt hsn_pos]
    · intro hlt; exact lt_of_mul_lt_mul_left (by linarith) hsn_pos.le
  rw [hset_eq]
  exact probReal_sup_Icc_stdUniformEmpiricalProcess_gt_le hn hX_indep hX_law ha0 ha12 hlam

end MaximalInequalities

end Papers.arxiv_2512_17674
