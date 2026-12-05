module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kateryna Akbash, Ivan Matsak, "On
   asymptotic behavior of almost surely extreme values of independent random variables",
   arXiv:2503.20487, https://arxiv.org/abs/2503.20487. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2503_20487/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Independence.ZeroOne
public import TauCeti.Probability.Exchangeability.PathSpace.HewittSavage
public import PaperLib.Probability.Independence.IIDSample
public import Papers.arxiv_2503_20487.Defs

import Mathlib.Algebra.Field.GeomSum

/-!
# Record-Hit Events and Second-Moment Asymptotics

This module develops the record-hit events $A_n = \{\xi_{n-1} = \bar{\xi}_n = a_n + l\}$ and the
Section 2 series-divergence and second-moment correlation bounds (Lemmas 2 and 3) for discrete
i.i.d. random variables supported on $\mathbb{N}$, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2503_20487.maxHitEvent`: the record-hit event
  $\{1 \le n \land \xi_{n-1} = a_n + l \land \bar{\xi}_n = a_n + l\}$.
* `Papers.arxiv_2503_20487.measureReal_maxHitEvent_nat`: exact probability formula
  $\mathbb{P}(A_n) = \nu(\{a_n + l\}) (1 - \nu([a_n + l + 1, \infty)))^{n-1}$.
* `Papers.arxiv_2503_20487.lemma2_part_i`, `Papers.arxiv_2503_20487.lemma2_part_ii`:
  series divergence criteria for $\sum_{n \ge 1} \mathbb{P}(A_n)$ (Lemma 2).
* `Papers.arxiv_2503_20487.measureReal_maxHitEvent_inter_le`,
  `Papers.arxiv_2503_20487.lemma3_second_moment_bound`: uniform pairwise quasi-independence
  bound and second-moment correlation bound $\limsup S_{2,n} / S_{1,n}^2 \le C_0$ (Lemma 3).

## Source correspondence

* `main.tex`:
  - Section 2, Eq. (19), Lemma 2, Lemma 3:
    `maxHitEvent`, `lemma2_part_i`, `lemma2_part_ii`, `lemma3_second_moment_bound`.

## Formalization Notes

None in the material formalized in this module.
-/

public section

open Filter Finset MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2503_20487

section RecordHits

/-- Record-hit event `A_n = {ω | 1 ≤ n ∧ ξ_{n-1}(ω) = a_n + l ∧ sampleMax ξ n ω = a_n + l}` where
the `n`-th observation simultaneously attains the shifted characteristic level `a_n + l` and the
running partial maximum. -/
def maxHitEvent {Ω : Type*} (ξ : ℕ → Ω → ℕ) (ν : Measure ℕ) (l : ℤ) (n : ℕ) : Set Ω :=
  {ω : Ω | 1 ≤ n ∧ (ξ (n - 1) ω : ℤ) = (charLevel ν n : ℤ) + l ∧
    (sampleMax ξ n ω : ℤ) = (charLevel ν n : ℤ) + l}

/-- Definitional unfolding of `maxHitEvent`. -/
lemma maxHitEvent_def {Ω : Type*} (ξ : ℕ → Ω → ℕ) (ν : Measure ℕ) (l : ℤ) (n : ℕ) :
    maxHitEvent ξ ν l n =
      {ω : Ω | 1 ≤ n ∧ (ξ (n - 1) ω : ℤ) = (charLevel ν n : ℤ) + l ∧
        (sampleMax ξ n ω : ℤ) = (charLevel ν n : ℤ) + l} := by
  rfl

/-- Membership characterization for `maxHitEvent`. -/
@[simp, grind =]
theorem mem_maxHitEvent_iff {Ω : Type*} {ξ : ℕ → Ω → ℕ} {ν : Measure ℕ} {l : ℤ} {n : ℕ}
    {ω : Ω} :
    ω ∈ maxHitEvent ξ ν l n ↔
      1 ≤ n ∧ (ξ (n - 1) ω : ℤ) = (charLevel ν n : ℤ) + l ∧
        (sampleMax ξ n ω : ℤ) = (charLevel ν n : ℤ) + l := by
  rfl

/-- At `n = 0`, `maxHitEvent ξ ν l 0` is empty. -/
@[simp, grind =]
theorem maxHitEvent_zero {Ω : Type*} (ξ : ℕ → Ω → ℕ) (ν : Measure ℕ) (l : ℤ) :
    maxHitEvent ξ ν l 0 = ∅ := by
  ext ω; simp

/-- Inclusion `maxHitEvent ξ ν l n ⊆ {ω | (sampleMax ξ n ω : ℤ) = (charLevel ν n : ℤ) + l}`. -/
theorem maxHitEvent_subset_sampleMax_eq {Ω : Type*} (ξ : ℕ → Ω → ℕ) (ν : Measure ℕ) (l : ℤ)
    (n : ℕ) :
    maxHitEvent ξ ν l n ⊆ {ω : Ω | (sampleMax ξ n ω : ℤ) = (charLevel ν n : ℤ) + l} :=
  fun _ hω ↦ hω.2.2

/-- Measurability of `maxHitEvent ξ ν l n` when every coordinate `ξ i` is measurable. -/
theorem measurableSet_maxHitEvent {Ω : Type*} [MeasurableSpace Ω] {ξ : ℕ → Ω → ℕ}
    (hξ : ∀ i : ℕ, Measurable (ξ i)) (ν : Measure ℕ) (l : ℤ) (n : ℕ) :
    MeasurableSet (maxHitEvent ξ ν l n) := by
  by_cases hn : 1 ≤ n
  · have hset : maxHitEvent ξ ν l n =
        (ξ (n - 1) ⁻¹' {k : ℕ | (k : ℤ) = (charLevel ν n : ℤ) + l}) ∩
          (sampleMax ξ n ⁻¹' {k : ℕ | (k : ℤ) = (charLevel ν n : ℤ) + l}) := by
      ext ω; simp [maxHitEvent, hn]
    rw [hset]
    exact (MeasurableSet.of_discrete.preimage (hξ (n - 1))).inter
      (MeasurableSet.of_discrete.preimage (measurable_sampleMax hξ n))
  · have hempty : maxHitEvent ξ ν l n = ∅ := by ext ω; simp [maxHitEvent, hn]
    rw [hempty]
    exact MeasurableSet.empty

private lemma maxHitEvent_eq_biInter_range {Ω : Type*} (ξ : ℕ → Ω → ℕ) (ν : Measure ℕ) (l : ℕ)
    {n : ℕ} (hn : 1 ≤ n) :
    maxHitEvent ξ ν (l : ℤ) n =
      ⋂ i ∈ Finset.range n,
        ξ i ⁻¹' (if i = n - 1 then {charLevel ν n + l} else Set.Iic (charLevel ν n + l)) := by
  set m : ℕ := charLevel ν n + l
  ext ω
  simp only [mem_maxHitEvent_iff, hn, true_and, Set.mem_iInter, Finset.mem_range, Set.mem_preimage]
  have hm_cast : (charLevel ν n : ℤ) + (l : ℤ) = (m : ℤ) := by push_cast [m]; rfl
  rw [hm_cast, Int.ofNat_inj, Int.ofNat_inj]
  have hmax : sampleMax ξ n ω = max (sampleMax ξ (n - 1) ω) (ξ (n - 1) ω) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn]
    exact sampleMax_succ ξ (n - 1) ω
  constructor
  · rintro ⟨hlast, hsup⟩ i hi
    split_ifs with heq
    · rw [Set.mem_singleton_iff, heq, hlast]
    · rw [Set.mem_Iic]
      exact hsup ▸ (sampleMax_def ξ n ω ▸
        Finset.le_sup (f := fun j ↦ ξ j ω) (Finset.mem_range.mpr hi))
  · intro hall
    have hlast : ξ (n - 1) ω = m := by
      simpa only [↓reduceIte, Set.mem_singleton_iff] using
        hall (n - 1) (Nat.sub_one_lt_of_le hn le_rfl)
    refine ⟨hlast, ?_⟩
    rw [hmax, hlast, max_eq_right_iff, sampleMax_le_iff]
    intro i hi
    have hne : i ≠ n - 1 := ne_of_lt hi
    simpa only [hne, ↓reduceIte, Set.mem_Iic] using hall i (lt_of_lt_of_le hi (Nat.sub_le n 1))

private lemma measureReal_Iic_eq_one_sub_Ici (ν : Measure ℕ) [IsProbabilityMeasure ν] (m : ℕ) :
    ν.real (Set.Iic m) = 1 - ν.real (Set.Ici (m + 1)) := by
  have hcompl : Set.Iic m = (Set.Ici (m + 1))ᶜ := by
    ext k; simp only [Set.mem_Iic, Set.mem_compl_iff, Set.mem_Ici]; omega
  rw [hcompl, probReal_compl_eq_one_sub MeasurableSet.of_discrete]

/-- Exact probability formula for `maxHitEvent ξ ν (l : ℤ) n` (`l : ℕ`, `1 ≤ n`):
`μ.real (A_n) = ν.real {a_n + l} * (1 - ν.real (Set.Ici (a_n + l + 1))) ^ (n - 1)`. -/
theorem measureReal_maxHitEvent_nat {Ω : Type*} [MeasurableSpace Ω]
    {ξ : ℕ → Ω → ℕ} {ν : Measure ℕ} {μ : Measure Ω}
    (hξ : ProbabilityTheory.IsIIDSample ξ ν μ) (l : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    μ.real (maxHitEvent ξ ν (l : ℤ) n) =
      ν.real {charLevel ν n + l} *
        (1 - ν.real (Set.Ici (charLevel ν n + l + 1))) ^ (n - 1) := by
  have : IsProbabilityMeasure ν := hξ.isProbabilityMeasure_right
  set m : ℕ := charLevel ν n + l
  let U : ℕ → Set ℕ := fun i ↦ if i = n - 1 then {m} else Set.Iic m
  rw [maxHitEvent_eq_biInter_range ξ ν l hn, measureReal_def,
    hξ.measure_biInter_preimage_eq_prod (Finset.range n) (fun _ _ ↦ MeasurableSet.of_discrete),
    ENNReal.toReal_prod]
  have hrange : Finset.range n = insert (n - 1) (Finset.range (n - 1)) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn]
    exact Finset.range_add_one
  rw [hrange, Finset.prod_insert Finset.notMem_range_self]
  have hhead : (ν (U (n - 1))).toReal = ν.real {m} := by simp [U, measureReal_def]
  have htail : ∏ x ∈ Finset.range (n - 1), (ν (U x)).toReal =
      (1 - ν.real (Set.Ici (m + 1))) ^ (n - 1) := by
    have hcongr : ∀ x ∈ Finset.range (n - 1),
        (ν (U x)).toReal = 1 - ν.real (Set.Ici (m + 1)) := fun x hx ↦ by
      have hne : x ≠ n - 1 := ne_of_lt (Finset.mem_range.mp hx)
      simp only [U, hne, ↓reduceIte, ← measureReal_def]
      exact measureReal_Iic_eq_one_sub_Ici ν m
    rw [Finset.prod_congr rfl hcongr, Finset.prod_const, Finset.card_range]
  rw [hhead, htail]

private lemma levelBlock_maxHitEvent_bounds_of_pos {Ω : Type*} [MeasurableSpace Ω]
    {ξ : ℕ → Ω → ℕ} {ν : Measure ℕ} {μ : Measure Ω}
    (hξ : ProbabilityTheory.IsIIDSample ξ ν μ) (hpos : ∀ i : ℕ, ν {i} ≠ 0)
    (htend : Tendsto (stepLogTail ν) atTop atTop) {l : ℕ} (hl : 1 ≤ l) :
    ∀ᶠ k in atTop,
      (1 / 8 : ℝ) * Real.exp (-cumLogTail ν (k + l) + cumLogTail ν (k + 1)) ≤
        (∑ n ∈ Finset.Ico (firstIndex ν k) (firstIndex ν (k + 1)),
          μ.real (maxHitEvent ξ ν (l : ℤ) n)) ∧
      (∑ n ∈ Finset.Ico (firstIndex ν k) (firstIndex ν (k + 1)),
          μ.real (maxHitEvent ξ ν (l : ℤ) n)) ≤
        Real.exp (-cumLogTail ν (k + l) + cumLogTail ν (k + 1)) := by
  have : IsProbabilityMeasure ν := hξ.isProbabilityMeasure_right
  have hr1 : ∀ᶠ k in atTop, 3 ≤ stepLogTail ν (k + 1) :=
    (tendsto_add_atTop_nat 1).eventually (htend.eventually_ge_atTop 3)
  have hr2 : ∀ᶠ k in atTop, 1 ≤ stepLogTail ν (k + 2) :=
    (tendsto_add_atTop_nat 2).eventually (htend.eventually_ge_atTop 1)
  have hrl : ∀ᶠ k in atTop, 1 ≤ stepLogTail ν (k + l + 1) :=
    (tendsto_add_atTop_nat (l + 1)).eventually (htend.eventually_ge_atTop 1)
  have hR1 : ∀ᶠ k in atTop, 3 ≤ cumLogTail ν (k + 1) :=
    (tendsto_add_atTop_nat 1).eventually ((tendsto_cumLogTail_atTop hpos).eventually_ge_atTop 3)
  filter_upwards [hr1, hr2, hrl, hR1] with k hk_r1 hk_r2 hk_rl hk_R1
  set q : ℝ := ν.real (Set.Ici (k + l + 1))
  set p : ℝ := ν.real {k + l}
  have hq_eq : q = Real.exp (-cumLogTail ν (k + l + 1)) := (exp_neg_cumLogTail hpos _).symm
  have hp_eq : p = Real.exp (-cumLogTail ν (k + l)) *
      (1 - Real.exp (-stepLogTail ν (k + l + 1))) := by
    have hdecomp := measureReal_Ici_eq_add_succ ν (k + l)
    have hp_sub : p = ν.real (Set.Ici (k + l)) - ν.real (Set.Ici (k + l + 1)) := by linarith
    rw [hp_sub, ← exp_neg_cumLogTail hpos (k + l), ← exp_neg_cumLogTail hpos (k + l + 1)]
    have hstep :
        -cumLogTail ν (k + l + 1) = -cumLogTail ν (k + l) + (-stepLogTail ν (k + l + 1)) := by
      rw [stepLogTail_succ]; ring
    rw [hstep, Real.exp_add]; ring
  have hp_pos : 0 < p := measureReal_singleton_pos hpos (k + l)
  have hq_pos : 0 < q := measureReal_Ici_pos hpos (k + l + 1)
  have hq_lt1 : q < 1 := measureReal_Ici_lt_one hpos (by omega)
  have hterm_bds : ∀ n ∈ Finset.Ico (firstIndex ν k) (firstIndex ν (k + 1)),
      (1 / 2 : ℝ) * p ≤ μ.real (maxHitEvent ξ ν (l : ℤ) n) ∧
        μ.real (maxHitEvent ξ ν (l : ℤ) n) ≤ p := fun n hn ↦ by
    have hmem : n ∈ levelSet ν k := by rw [levelSet_eq_coe_Ico_firstIndex hpos k]; exact hn
    obtain ⟨hn_pos, hchar⟩ := mem_levelSet_iff.mp hmem
    rw [measureReal_maxHitEvent_nat hξ l hn_pos, hchar]
    have hn_lt : n < firstIndex ν (k + 1) := (Finset.mem_Ico.mp hn).2
    have hhi_pow : (1 - q) ^ (n - 1) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have hn_sub_le : ((n - 1 : ℕ) : ℝ) ≤ Real.exp (cumLogTail ν (k + 1)) := by
      have hceil := Nat.ceil_lt_add_one (Real.exp_pos (cumLogTail ν (k + 1))).le
      have hle_succ : (n : ℝ) + 1 ≤ (firstIndex ν (k + 1) : ℝ) := by exact_mod_cast hn_lt
      rw [firstIndex_def] at hle_succ
      rw [Nat.cast_sub hn_pos, Nat.cast_one]; linarith
    have hR_gap : 1 ≤ cumLogTail ν (k + l + 1) - cumLogTail ν (k + 1) := by
      have hmono_R := (strictMono_cumLogTail hpos).monotone (show k + 2 ≤ k + l + 1 by omega)
      have hr2_eq := stepLogTail_succ ν (k + 1)
      linarith
    have hexp_ge2 : (2 : ℝ) ≤ Real.exp (cumLogTail ν (k + l + 1) - cumLogTail ν (k + 1)) := by
      linarith [Real.add_one_le_exp (cumLogTail ν (k + l + 1) - cumLogTail ν (k + 1))]
    have hprod_le : ((n - 1 : ℕ) : ℝ) * q ≤ 1 / 2 := by
      calc ((n - 1 : ℕ) : ℝ) * q
          ≤ Real.exp (cumLogTail ν (k + 1)) * Real.exp (-cumLogTail ν (k + l + 1)) := by
            rw [← hq_eq]; exact mul_le_mul_of_nonneg_right hn_sub_le hq_pos.le
        _ = (Real.exp (cumLogTail ν (k + l + 1) - cumLogTail ν (k + 1)))⁻¹ := by
            rw [← Real.exp_add, ← Real.exp_neg]; exact congrArg Real.exp (by ring)
        _ ≤ 1 / 2 := by
            rw [one_div]; exact (inv_le_inv₀ (Real.exp_pos _) zero_lt_two).mpr hexp_ge2
    have hbern := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -q) (n - 1)
    have hlo_pow : (1 / 2 : ℝ) ≤ (1 - q) ^ (n - 1) := by
      have hbern' : 1 - ((n - 1 : ℕ) : ℝ) * q ≤ (1 - q) ^ (n - 1) := by
        simpa [sub_eq_add_neg] using hbern
      linarith
    exact ⟨by nlinarith, by nlinarith⟩
  have hmono_idx := monotone_firstIndex hpos (Nat.le_succ k)
  have hcard : ((Finset.Ico (firstIndex ν k) (firstIndex ν (k + 1))).card : ℝ) =
      (firstIndex ν (k + 1) : ℝ) - (firstIndex ν k : ℝ) := by
    rw [Nat.card_Ico, Nat.cast_sub hmono_idx]
  have hcard_hi : ((Finset.Ico (firstIndex ν k) (firstIndex ν (k + 1))).card : ℝ) ≤
      Real.exp (cumLogTail ν (k + 1)) := by
    rw [hcard, firstIndex_def]
    have h1 := Nat.ceil_lt_add_one (Real.exp_pos (cumLogTail ν (k + 1))).le
    have h2 : (1 : ℝ) ≤ (firstIndex ν k : ℝ) := Nat.one_le_cast.mpr (firstIndex_pos ν k)
    linarith
  have hcard_lo : (1 / 2 : ℝ) * Real.exp (cumLogTail ν (k + 1)) ≤
      ((Finset.Ico (firstIndex ν k) (firstIndex ν (k + 1))).card : ℝ) := by
    rw [hcard, firstIndex_def, firstIndex_def]
    have h1 : Real.exp (cumLogTail ν (k + 1)) ≤ (Nat.ceil (Real.exp (cumLogTail ν (k + 1))) : ℝ) :=
      Nat.le_ceil _
    have h2 := Nat.ceil_lt_add_one (Real.exp_pos (cumLogTail ν k)).le
    have hexp_r1 : (4 : ℝ) ≤ Real.exp (stepLogTail ν (k + 1)) := by
      linarith [Real.add_one_le_exp (stepLogTail ν (k + 1))]
    have hexp_R1 : (4 : ℝ) ≤ Real.exp (cumLogTail ν (k + 1)) := by
      linarith [Real.add_one_le_exp (cumLogTail ν (k + 1))]
    have hRk_le : Real.exp (cumLogTail ν k) ≤ (1 / 4 : ℝ) * Real.exp (cumLogTail ν (k + 1)) := by
      have hrel : Real.exp (cumLogTail ν (k + 1)) =
          Real.exp (cumLogTail ν k) * Real.exp (stepLogTail ν (k + 1)) := by
        rw [← Real.exp_add, stepLogTail_succ]; exact congrArg Real.exp (by ring)
      nlinarith [Real.exp_pos (cumLogTail ν k)]
    linarith
  have hp_bds :
      (1 / 2 : ℝ) * Real.exp (-cumLogTail ν (k + l)) ≤ p ∧
        p ≤ Real.exp (-cumLogTail ν (k + l)) := by
    rw [hp_eq]
    have hexp_rl : (2 : ℝ) ≤ Real.exp (stepLogTail ν (k + l + 1)) := by
      linarith [Real.add_one_le_exp (stepLogTail ν (k + l + 1))]
    have hinv_le : Real.exp (-stepLogTail ν (k + l + 1)) ≤ 1 / 2 := by
      rw [Real.exp_neg, one_div]; exact (inv_le_inv₀ (Real.exp_pos _) zero_lt_two).mpr hexp_rl
    have hexp_pos := Real.exp_pos (-stepLogTail ν (k + l + 1))
    have hexp_kl_pos := Real.exp_pos (-cumLogTail ν (k + l))
    exact ⟨by nlinarith, by nlinarith⟩
  have hexp_prod : Real.exp (-cumLogTail ν (k + l)) * Real.exp (cumLogTail ν (k + 1)) =
      Real.exp (-cumLogTail ν (k + l) + cumLogTail ν (k + 1)) := (Real.exp_add _ _).symm
  constructor
  · calc (1 / 8 : ℝ) * Real.exp (-cumLogTail ν (k + l) + cumLogTail ν (k + 1))
        = ((1 / 2 : ℝ) * Real.exp (cumLogTail ν (k + 1))) *
            ((1 / 2 : ℝ) * ((1 / 2 : ℝ) * Real.exp (-cumLogTail ν (k + l)))) := by
            rw [← hexp_prod]; ring
      _ ≤ ((Finset.Ico (firstIndex ν k) (firstIndex ν (k + 1))).card : ℝ) * ((1 / 2 : ℝ) * p) :=
          mul_le_mul hcard_lo (by linarith [hp_bds.1]) (by positivity) (Nat.cast_nonneg _)
      _ = ∑ _n ∈ Finset.Ico (firstIndex ν k) (firstIndex ν (k + 1)), (1 / 2 : ℝ) * p := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ Finset.Ico (firstIndex ν k) (firstIndex ν (k + 1)),
            μ.real (maxHitEvent ξ ν (l : ℤ) n) :=
          Finset.sum_le_sum fun n hn ↦ (hterm_bds n hn).1
  · calc ∑ n ∈ Finset.Ico (firstIndex ν k) (firstIndex ν (k + 1)),
            μ.real (maxHitEvent ξ ν (l : ℤ) n)
        ≤ ∑ _n ∈ Finset.Ico (firstIndex ν k) (firstIndex ν (k + 1)), p :=
          Finset.sum_le_sum fun n hn ↦ (hterm_bds n hn).2
      _ = ((Finset.Ico (firstIndex ν k) (firstIndex ν (k + 1))).card : ℝ) * p := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Real.exp (cumLogTail ν (k + 1)) * Real.exp (-cumLogTail ν (k + l)) :=
          mul_le_mul hcard_hi hp_bds.2 hp_pos.le (Real.exp_pos _).le
      _ = Real.exp (-cumLogTail ν (k + l) + cumLogTail ν (k + 1)) := by
          rw [mul_comm, hexp_prod]

/-- For `l = 0` or `l = 1`, the record-hit probabilities `μ.real (maxHitEvent ξ ν l n)` form a
divergent series whenever `stepLogTail ν n → ∞`. -/
theorem lemma2_part_i {Ω : Type*} [MeasurableSpace Ω]
    {ξ : ℕ → Ω → ℕ} {ν : Measure ℕ} {μ : Measure Ω}
    (hξ : ProbabilityTheory.IsIIDSample ξ ν μ) (hpos : ∀ i : ℕ, ν {i} ≠ 0)
    (htend : Tendsto (stepLogTail ν) atTop atTop) {l : ℕ} (hl : l = 0 ∨ l = 1) :
    ¬ Summable (fun n : ℕ ↦ μ.real (maxHitEvent ξ ν (l : ℤ) n)) := by
  have : IsProbabilityMeasure ν := hξ.isProbabilityMeasure_right
  rw [← summable_nat_add_iff 1,
    summable_iff_summable_sum_Ico_firstIndex hpos (fun _ ↦ measureReal_nonneg)]
  intro hsum
  have hzero := hsum.tendsto_atTop_zero
  rcases hl with rfl | rfl
  · have hr1 : ∀ᶠ k in atTop, 2 ≤ stepLogTail ν (k + 1) :=
      (tendsto_add_atTop_nat 1).eventually (htend.eventually_ge_atTop 2)
    have hR1 : ∀ᶠ k in atTop, 2 ≤ cumLogTail ν (k + 1) :=
      (tendsto_add_atTop_nat 1).eventually ((tendsto_cumLogTail_atTop hpos).eventually_ge_atTop 2)
    have hev_ge : ∀ᶠ k in atTop,
        (2 / 15 : ℝ) ≤ ∑ n ∈ Finset.Ico (firstIndex ν k) (firstIndex ν (k + 1)),
          μ.real (maxHitEvent ξ ν (0 : ℤ) n) := by
      filter_upwards [hr1, hR1] with k hk_r1 hk_R1
      set q : ℝ := ν.real (Set.Ici (k + 1))
      set p : ℝ := ν.real {k}
      have hq_pos : 0 < q := measureReal_Ici_pos hpos (k + 1)
      have hq_lt1 : q < 1 := measureReal_Ici_lt_one hpos (Nat.succ_pos k)
      have hq_eq : q = Real.exp (-cumLogTail ν (k + 1)) := (exp_neg_cumLogTail hpos _).symm
      have hpq_ratio : p / q = Real.exp (stepLogTail ν (k + 1)) - 1 := by
        have hdecomp := measureReal_Ici_eq_add_succ ν k
        have hp_sub : p = ν.real (Set.Ici k) - q := by linarith
        rw [hp_sub, ← exp_neg_cumLogTail hpos k, hq_eq, sub_div, div_self (Real.exp_pos _).ne',
          ← Real.exp_sub]
        have harg : -cumLogTail ν k - -cumLogTail ν (k + 1) = stepLogTail ν (k + 1) := by
          rw [stepLogTail_succ]; ring
        rw [harg]
      have hmono_idx := monotone_firstIndex hpos (Nat.le_succ k)
      have hmap_sum :
          (∑ n ∈ Finset.Ico (firstIndex ν k) (firstIndex ν (k + 1)),
            μ.real (maxHitEvent ξ ν (0 : ℤ) n)) =
          p * ∑ m ∈ Finset.Ico (firstIndex ν k - 1) (firstIndex ν (k + 1) - 1), (1 - q) ^ m := by
        have hcongr : ∀ n ∈ Finset.Ico (firstIndex ν k) (firstIndex ν (k + 1)),
            μ.real (maxHitEvent ξ ν (0 : ℤ) n) = p * (1 - q) ^ (n - 1) := fun n hn ↦ by
          have hmem : n ∈ levelSet ν k := by rw [levelSet_eq_coe_Ico_firstIndex hpos k]; exact hn
          obtain ⟨hn_pos, hchar⟩ := mem_levelSet_iff.mp hmem
          have hval := measureReal_maxHitEvent_nat hξ 0 hn_pos
          rw [hchar, Nat.add_zero] at hval
          exact hval
        rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum]
        congr 1
        have ha1 := firstIndex_pos ν k
        have hb1 := firstIndex_pos ν (k + 1)
        have hmap : Finset.Ico (firstIndex ν k) (firstIndex ν (k + 1)) =
            (Finset.Ico (firstIndex ν k - 1) (firstIndex ν (k + 1) - 1)).map
              ⟨(· + 1), add_left_injective 1⟩ := by
          ext x
          simp only [Finset.mem_Ico, Finset.mem_map, Function.Embedding.coeFn_mk]
          exact ⟨fun ⟨hxa, hxb⟩ ↦ ⟨x - 1, ⟨by omega, by omega⟩, by omega⟩,
            fun ⟨m, ⟨hma, hmb⟩, hmx⟩ ↦ ⟨by omega, by omega⟩⟩
        rw [hmap, Finset.sum_map]; rfl
      have hgeom :
          ∑ m ∈ Finset.Ico (firstIndex ν k - 1) (firstIndex ν (k + 1) - 1), (1 - q) ^ m =
            ((1 - q) ^ (firstIndex ν k - 1) - (1 - q) ^ (firstIndex ν (k + 1) - 1)) / q := by
        rw [geom_sum_Ico (by linarith : 1 - q ≠ 1) (Nat.sub_le_sub_right hmono_idx 1)]
        have hden : 1 - q - 1 = -q := by ring
        rw [hden]; field_simp [hq_pos.ne']; ring
      have hprod_eq :
          p * (((1 - q) ^ (firstIndex ν k - 1) - (1 - q) ^ (firstIndex ν (k + 1) - 1)) / q) =
            (p / q) * ((1 - q) ^ (firstIndex ν k - 1) - (1 - q) ^ (firstIndex ν (k + 1) - 1)) := by
        ring
      rw [hmap_sum, hgeom, hprod_eq, hpq_ratio]
      have hratio_ge2 : (2 : ℝ) ≤ Real.exp (stepLogTail ν (k + 1)) - 1 := by
        linarith [Real.add_one_le_exp (stepLogTail ν (k + 1))]
      have hpow1_ge : (2 / 3 : ℝ) ≤ (1 - q) ^ (firstIndex ν k - 1) := by
        have hbern := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -q) (firstIndex ν k - 1)
        have hsub_le : ((firstIndex ν k - 1 : ℕ) : ℝ) ≤ Real.exp (cumLogTail ν k) := by
          rw [Nat.cast_sub (firstIndex_pos ν k), Nat.cast_one, firstIndex_def]
          linarith [Nat.ceil_lt_add_one (Real.exp_pos (cumLogTail ν k)).le]
        have hprod_le : ((firstIndex ν k - 1 : ℕ) : ℝ) * q ≤ 1 / 3 := by
          have hexp_ge3 : (3 : ℝ) ≤ Real.exp (stepLogTail ν (k + 1)) := by
            linarith [Real.add_one_le_exp (stepLogTail ν (k + 1))]
          calc ((firstIndex ν k - 1 : ℕ) : ℝ) * q
              ≤ Real.exp (cumLogTail ν k) * Real.exp (-cumLogTail ν (k + 1)) := by
                rw [← hq_eq]; exact mul_le_mul_of_nonneg_right hsub_le hq_pos.le
            _ = (Real.exp (stepLogTail ν (k + 1)))⁻¹ := by
                rw [← Real.exp_add, ← Real.exp_neg, stepLogTail_succ]
                exact congrArg Real.exp (by ring)
            _ ≤ 1 / 3 := by
                rw [one_div]; exact (inv_le_inv₀ (Real.exp_pos _) (by norm_num)).mpr hexp_ge3
        have hbern' : 1 - ((firstIndex ν k - 1 : ℕ) : ℝ) * q ≤ (1 - q) ^ (firstIndex ν k - 1) := by
          simpa [sub_eq_add_neg] using hbern
        linarith
      have hpow2_le : (1 - q) ^ (firstIndex ν (k + 1) - 1) ≤ 3 / 5 := by
        have hexp_le : (1 - q) ^ (firstIndex ν (k + 1) - 1) ≤
            Real.exp (-(((firstIndex ν (k + 1) - 1 : ℕ) : ℝ) * q)) := by
          calc (1 - q) ^ (firstIndex ν (k + 1) - 1)
              ≤ (Real.exp (-q)) ^ (firstIndex ν (k + 1) - 1) :=
                pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg q) _
            _ = Real.exp (-(((firstIndex ν (k + 1) - 1 : ℕ) : ℝ) * q)) := by
                rw [← Real.exp_nat_mul]; exact congrArg Real.exp (by ring)
        have hsub_ge : Real.exp (cumLogTail ν (k + 1)) - 1 ≤
            ((firstIndex ν (k + 1) - 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub (firstIndex_pos ν (k + 1)), Nat.cast_one, firstIndex_def]
          exact sub_le_sub_right (Nat.le_ceil (Real.exp (cumLogTail ν (k + 1)))) 1
        have hq_le_third : q ≤ 1 / 3 := by
          rw [hq_eq, Real.exp_neg, one_div]
          have hexp_ge3 : (3 : ℝ) ≤ Real.exp (cumLogTail ν (k + 1)) := by
            linarith [Real.add_one_le_exp (cumLogTail ν (k + 1))]
          exact (inv_le_inv₀ (Real.exp_pos _) (by norm_num)).mpr hexp_ge3
        have hprod_ge : (2 / 3 : ℝ) ≤ ((firstIndex ν (k + 1) - 1 : ℕ) : ℝ) * q := by
          have hexp_mul_q : Real.exp (cumLogTail ν (k + 1)) * q = 1 := by
            rw [hq_eq, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
          have hmul := mul_le_mul_of_nonneg_right hsub_ge hq_pos.le
          linarith
        have hexp_23 : Real.exp (-(2 / 3 : ℝ)) ≤ 3 / 5 := by
          rw [Real.exp_neg]
          have h53 : (5 / 3 : ℝ) ≤ Real.exp (2 / 3 : ℝ) := by
            linarith [Real.add_one_le_exp (2 / 3 : ℝ)]
          have hinv := (inv_le_inv₀ (Real.exp_pos _) (by norm_num : (0 : ℝ) < 5 / 3)).mpr h53
          norm_num at hinv; exact hinv
        exact hexp_le.trans ((Real.exp_le_exp.mpr (by linarith)).trans hexp_23)
      nlinarith
    obtain ⟨k, hk1, hk2⟩ :=
      (hev_ge.and (hzero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 2 / 15)))).exists
    linarith
  · have hbds := levelBlock_maxHitEvent_bounds_of_pos hξ hpos htend (le_rfl : 1 ≤ 1)
    have hev_ge : ∀ᶠ k in atTop,
        (1 / 8 : ℝ) ≤ ∑ n ∈ Finset.Ico (firstIndex ν k) (firstIndex ν (k + 1)),
          μ.real (maxHitEvent ξ ν (1 : ℤ) n) := by
      refine hbds.mono fun k hk ↦ ?_
      have hk1 := hk.1
      rw [show -cumLogTail ν (k + 1) + cumLogTail ν (k + 1) = 0 by ring,
        Real.exp_zero, mul_one] at hk1
      exact hk1
    obtain ⟨k, hk1, hk2⟩ :=
      (hev_ge.and (hzero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8)))).exists
    linarith

/-- For `l > 1`, divergence of `∑_n μ.real (maxHitEvent ξ ν l n)` is equivalent to divergence of
`∑_k exp(-cumLogTail ν (k + l) + cumLogTail ν (k + 1))` whenever `stepLogTail ν n → ∞`. -/
theorem lemma2_part_ii {Ω : Type*} [MeasurableSpace Ω]
    {ξ : ℕ → Ω → ℕ} {ν : Measure ℕ} {μ : Measure Ω}
    (hξ : ProbabilityTheory.IsIIDSample ξ ν μ) (hpos : ∀ i : ℕ, ν {i} ≠ 0)
    (htend : Tendsto (stepLogTail ν) atTop atTop) {l : ℕ} (hl : 1 < l) :
    ¬ Summable (fun n : ℕ ↦ μ.real (maxHitEvent ξ ν (l : ℤ) n)) ↔
      ¬ Summable (fun k : ℕ ↦ Real.exp (-cumLogTail ν (k + l) + cumLogTail ν (k + 1))) := by
  have : IsProbabilityMeasure ν := hξ.isProbabilityMeasure_right
  refine not_iff_not.mpr ?_
  rw [← summable_nat_add_iff 1,
    summable_iff_summable_sum_Ico_firstIndex hpos (fun _ ↦ measureReal_nonneg)]
  obtain ⟨K₀, hK₀⟩ :=
    (levelBlock_maxHitEvent_bounds_of_pos hξ hpos htend
      (Nat.one_le_of_lt hl)).exists_forall_of_atTop
  rw [← summable_nat_add_iff K₀, ← summable_nat_add_iff
    (f := fun k ↦ Real.exp (-cumLogTail ν (k + l) + cumLogTail ν (k + 1))) K₀]
  constructor
  · intro hsum
    refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun k ↦ ?_) (hsum.mul_left 8)
    linarith [(hK₀ (k + K₀) (Nat.le_add_left K₀ k)).1]
  · intro hsum
    refine Summable.of_nonneg_of_le
      (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)
      (fun k ↦ (hK₀ (k + K₀) (Nat.le_add_left K₀ k)).2) hsum

private lemma measureReal_maxHitEvent_inter_mul_pow_eq {Ω : Type*} [MeasurableSpace Ω]
    {ξ : ℕ → Ω → ℕ} {ν : Measure ℕ} {μ : Measure Ω}
    (hξ : ProbabilityTheory.IsIIDSample ξ ν μ) (l : ℕ) {j k : ℕ} (hj : 1 ≤ j) (hjk : j < k) :
    μ.real (maxHitEvent ξ ν (l : ℤ) j ∩ maxHitEvent ξ ν (l : ℤ) k) *
        (1 - ν.real (Set.Ici (charLevel ν k + l + 1))) ^ j =
      μ.real (maxHitEvent ξ ν (l : ℤ) j) * μ.real (maxHitEvent ξ ν (l : ℤ) k) := by
  have : IsProbabilityMeasure ν := hξ.isProbabilityMeasure_right
  have hk1 : 1 ≤ k := hj.trans hjk.le
  set mj : ℕ := charLevel ν j + l
  set mk : ℕ := charLevel ν k + l
  have hm_le : mj ≤ mk := Nat.add_le_add_right (monotoneOn_charLevel ν hj hk1 hjk.le) l
  let Uj : ℕ → Set ℕ := fun i ↦ if i = j - 1 then {mj} else Set.Iic mj
  let Uk : ℕ → Set ℕ := fun i ↦ if i = k - 1 then {mk} else Set.Iic mk
  let Ujk : ℕ → Set ℕ := fun i ↦ if i < j then Uj i else Uk i
  have hinter_eq :
      maxHitEvent ξ ν (l : ℤ) j ∩ maxHitEvent ξ ν (l : ℤ) k =
        ⋂ i ∈ Finset.range k, ξ i ⁻¹' Ujk i := by
    rw [maxHitEvent_eq_biInter_range ξ ν l hj, maxHitEvent_eq_biInter_range ξ ν l hk1]
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_iInter, Finset.mem_range, Set.mem_preimage]
    constructor
    · rintro ⟨h1, h2⟩ i hik
      dsimp only [Ujk]
      split_ifs with hij
      · exact h1 i hij
      · exact h2 i hik
    · intro h
      refine ⟨fun i hij ↦ ?_, fun i hik ↦ ?_⟩
      · simpa only [Ujk, hij, ↓reduceIte] using h i (hij.trans hjk)
      · have hval := h i hik
        by_cases hij : i < j
        · simp only [Ujk, hij, ↓reduceIte] at hval
          have hik_ne : i ≠ k - 1 := by omega
          simp only [hik_ne, ↓reduceIte, Set.mem_Iic]
          dsimp only [Uj] at hval
          split_ifs at hval
          · exact (Set.mem_singleton_iff.mp hval).le.trans hm_le
          · exact (Set.mem_Iic.mp hval).trans hm_le
        · simpa only [Ujk, hij, ↓reduceIte] using hval
  have hprod_inter :
      μ.real (maxHitEvent ξ ν (l : ℤ) j ∩ maxHitEvent ξ ν (l : ℤ) k) =
        (∏ i ∈ Finset.range j, (ν (Uj i)).toReal) *
          (∏ i ∈ Finset.Ico j k, (ν (Uk i)).toReal) := by
    rw [hinter_eq, measureReal_def,
      hξ.measure_biInter_preimage_eq_prod (Finset.range k) (fun _ _ ↦ MeasurableSet.of_discrete),
      ENNReal.toReal_prod]
    have hunion : Finset.range k = Finset.range j ∪ Finset.Ico j k := by
      rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
        Finset.Ico_union_Ico_eq_Ico (Nat.zero_le j) hjk.le]
    have hdisj : Disjoint (Finset.range j) (Finset.Ico j k) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      exact absurd (Finset.mem_Ico.mp hi2).1 (not_le_of_gt (Finset.mem_range.mp hi1))
    rw [hunion, Finset.prod_union hdisj]
    congr 1
    · exact Finset.prod_congr rfl fun i hi ↦ by simp [Ujk, Finset.mem_range.mp hi]
    · exact Finset.prod_congr rfl fun i hi ↦ by
        simp [Ujk, not_lt.mpr (Finset.mem_Ico.mp hi).1]
  have hprod_j : ∏ i ∈ Finset.range j, (ν (Uj i)).toReal = μ.real (maxHitEvent ξ ν (l : ℤ) j) := by
    rw [maxHitEvent_eq_biInter_range ξ ν l hj, measureReal_def,
      hξ.measure_biInter_preimage_eq_prod (Finset.range j) (fun _ _ ↦ MeasurableSet.of_discrete),
      ENNReal.toReal_prod]
  have hprod_Ico :
      (∏ i ∈ Finset.Ico j k, (ν (Uk i)).toReal) =
        ν.real {mk} * (1 - ν.real (Set.Ici (mk + 1))) ^ (k - 1 - j) := by
    have hIco_ins : Finset.Ico j k = insert (k - 1) (Finset.Ico j (k - 1)) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [hIco_ins, Finset.prod_insert (by simp)]
    have hhead : (ν (Uk (k - 1))).toReal = ν.real {mk} := by simp [Uk, measureReal_def]
    have htail : ∏ i ∈ Finset.Ico j (k - 1), (ν (Uk i)).toReal =
        (1 - ν.real (Set.Ici (mk + 1))) ^ (k - 1 - j) := by
      have hcongr : ∀ i ∈ Finset.Ico j (k - 1),
          (ν (Uk i)).toReal = 1 - ν.real (Set.Ici (mk + 1)) := fun i hi ↦ by
        have hne : i ≠ k - 1 := ne_of_lt (Finset.mem_Ico.mp hi).2
        simp only [Uk, hne, ↓reduceIte, ← measureReal_def]
        exact measureReal_Iic_eq_one_sub_Ici ν mk
      rw [Finset.prod_congr rfl hcongr, Finset.prod_const, Nat.card_Ico]
    rw [hhead, htail]
  rw [hprod_inter, hprod_j, hprod_Ico, measureReal_maxHitEvent_nat hξ l hk1]
  have hexp_add : (k - 1 - j) + j = k - 1 := Nat.sub_add_cancel (Nat.le_sub_one_of_lt hjk)
  calc μ.real (maxHitEvent ξ ν (l : ℤ) j) *
          (ν.real {mk} * (1 - ν.real (Set.Ici (mk + 1))) ^ (k - 1 - j)) *
          (1 - ν.real (Set.Ici (mk + 1))) ^ j
      = μ.real (maxHitEvent ξ ν (l : ℤ) j) *
          (ν.real {mk} *
            ((1 - ν.real (Set.Ici (mk + 1))) ^ (k - 1 - j) *
              (1 - ν.real (Set.Ici (mk + 1))) ^ j)) := by ring
    _ = μ.real (maxHitEvent ξ ν (l : ℤ) j) *
          (ν.real {mk} * (1 - ν.real (Set.Ici (mk + 1))) ^ (k - 1)) := by
          rw [← pow_add, hexp_add]

/-- Uniform pairwise quasi-independence bound for `maxHitEvent`: for all `1 ≤ j < k`,
`μ.real (A_j ∩ A_k) ≤ exp(1 / (1 - ν.real (Set.Ici 1))) * μ.real (A_j) * μ.real (A_k)`. -/
theorem measureReal_maxHitEvent_inter_le {Ω : Type*} [MeasurableSpace Ω]
    {ξ : ℕ → Ω → ℕ} {ν : Measure ℕ} {μ : Measure Ω}
    (hξ : ProbabilityTheory.IsIIDSample ξ ν μ) (hpos : ∀ i : ℕ, ν {i} ≠ 0)
    (l : ℕ) {j k : ℕ} (hj : 1 ≤ j) (hjk : j < k) :
    μ.real (maxHitEvent ξ ν (l : ℤ) j ∩ maxHitEvent ξ ν (l : ℤ) k) ≤
      Real.exp (1 / (1 - ν.real (Set.Ici 1))) *
        μ.real (maxHitEvent ξ ν (l : ℤ) j) * μ.real (maxHitEvent ξ ν (l : ℤ) k) := by
  have : IsProbabilityMeasure ν := hξ.isProbabilityMeasure_right
  have hk1 : 1 ≤ k := hj.trans hjk.le
  set m : ℕ := charLevel ν k
  set q : ℝ := ν.real (Set.Ici (m + l + 1))
  set q₁ : ℝ := ν.real (Set.Ici 1)
  have hq_pos : 0 < q := measureReal_Ici_pos hpos (m + l + 1)
  have hq₁_lt1 : q₁ < 1 := measureReal_Ici_lt_one hpos le_rfl
  have hq_le_q₁ : q ≤ q₁ :=
    measureReal_mono (Set.Ici_subset_Ici.mpr (by omega)) (measure_ne_top ν _)
  have h1_sub_q_pos : 0 < 1 - q := by linarith
  have h1_sub_q₁_pos : 0 < 1 - q₁ := by linarith
  have hexp_step : Real.exp (-(q / (1 - q))) ≤ 1 - q := by
    have h1 : 1 / (1 - q) ≤ Real.exp (q / (1 - q)) := by
      have hadd : q / (1 - q) + 1 = 1 / (1 - q) := by field_simp [h1_sub_q_pos.ne']; ring
      linarith [Real.add_one_le_exp (q / (1 - q))]
    have h2 : 1 ≤ (1 - q) * Real.exp (q / (1 - q)) := by
      rw [mul_comm]; exact (div_le_iff₀ h1_sub_q_pos).mp h1
    calc Real.exp (-(q / (1 - q)))
        ≤ Real.exp (-(q / (1 - q))) * ((1 - q) * Real.exp (q / (1 - q))) :=
          le_mul_of_one_le_right (Real.exp_pos _).le h2
      _ = 1 - q := by
          have hmul : Real.exp (-(q / (1 - q))) * Real.exp (q / (1 - q)) = 1 := by
            rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
          linear_combination (1 - q) * hmul
  have hj_lt_inv : (j : ℝ) * q ≤ 1 := by
    have hk_lt_exp : (k : ℝ) < Real.exp (cumLogTail ν (m + 1)) :=
      ((charLevel_eq_iff hpos hk1).mp rfl).2
    have hj_lt_exp : (j : ℝ) < Real.exp (cumLogTail ν (m + l + 1)) :=
      (Nat.cast_lt.mpr hjk).trans (hk_lt_exp.trans_le
        (Real.exp_le_exp.mpr ((strictMono_cumLogTail hpos).monotone (by omega))))
    have hq_eq : q = Real.exp (-cumLogTail ν (m + l + 1)) := (exp_neg_cumLogTail hpos _).symm
    calc (j : ℝ) * q
        ≤ Real.exp (cumLogTail ν (m + l + 1)) * Real.exp (-cumLogTail ν (m + l + 1)) := by
          rw [← hq_eq]; exact mul_le_mul_of_nonneg_right hj_lt_exp.le hq_pos.le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hpow_ge : Real.exp (-(1 / (1 - q₁))) ≤ (1 - q) ^ j := by
    have harg_le : (j : ℝ) * (q / (1 - q)) ≤ 1 / (1 - q₁) := by
      calc (j : ℝ) * (q / (1 - q))
          = ((j : ℝ) * q) / (1 - q) := (mul_div_assoc _ _ _).symm
        _ ≤ 1 / (1 - q) := div_le_div_of_nonneg_right hj_lt_inv h1_sub_q_pos.le
        _ ≤ 1 / (1 - q₁) := one_div_le_one_div_of_le h1_sub_q₁_pos (by linarith)
    calc Real.exp (-(1 / (1 - q₁)))
        ≤ Real.exp (-((j : ℝ) * (q / (1 - q)))) := Real.exp_le_exp.mpr (neg_le_neg harg_le)
      _ = (Real.exp (-(q / (1 - q)))) ^ j := by
          rw [← Real.exp_nat_mul]; exact congrArg Real.exp (by ring)
      _ ≤ (1 - q) ^ j := pow_le_pow_left₀ (Real.exp_pos _).le hexp_step j
  have hident := measureReal_maxHitEvent_inter_mul_pow_eq hξ l hj hjk
  have hle_mul :
      μ.real (maxHitEvent ξ ν (l : ℤ) j ∩ maxHitEvent ξ ν (l : ℤ) k) *
          Real.exp (-(1 / (1 - q₁))) ≤
        μ.real (maxHitEvent ξ ν (l : ℤ) j) * μ.real (maxHitEvent ξ ν (l : ℤ) k) :=
    (mul_le_mul_of_nonneg_left hpow_ge measureReal_nonneg).trans_eq hident
  calc μ.real (maxHitEvent ξ ν (l : ℤ) j ∩ maxHitEvent ξ ν (l : ℤ) k)
      = (μ.real (maxHitEvent ξ ν (l : ℤ) j ∩ maxHitEvent ξ ν (l : ℤ) k) *
          Real.exp (-(1 / (1 - q₁)))) * Real.exp (1 / (1 - q₁)) := by
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ ≤ (μ.real (maxHitEvent ξ ν (l : ℤ) j) * μ.real (maxHitEvent ξ ν (l : ℤ) k)) *
          Real.exp (1 / (1 - q₁)) :=
          mul_le_mul_of_nonneg_right hle_mul (Real.exp_pos _).le
    _ = Real.exp (1 / (1 - q₁)) *
          μ.real (maxHitEvent ξ ν (l : ℤ) j) * μ.real (maxHitEvent ξ ν (l : ℤ) k) := by ring

/-- Strict positivity of the prefix sum `∑ k ∈ Finset.Icc 1 n, μ.real (maxHitEvent ξ ν l k)` for
every `1 ≤ n` and `l : ℕ` under positive singleton masses. -/
theorem prefixSum_maxHitEvent_pos {Ω : Type*} [MeasurableSpace Ω]
    {ξ : ℕ → Ω → ℕ} {ν : Measure ℕ} {μ : Measure Ω}
    (hξ : ProbabilityTheory.IsIIDSample ξ ν μ) (hpos : ∀ i : ℕ, ν {i} ≠ 0)
    (l : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    0 < ∑ k ∈ Finset.Icc 1 n, μ.real (maxHitEvent ξ ν (l : ℤ) k) := by
  have : IsProbabilityMeasure ν := hξ.isProbabilityMeasure_right
  have h1_pos : 0 < μ.real (maxHitEvent ξ ν (l : ℤ) 1) := by
    rw [measureReal_maxHitEvent_nat hξ l le_rfl, Nat.sub_self, pow_zero, mul_one]
    exact measureReal_singleton_pos hpos _
  exact h1_pos.trans_le
    (Finset.single_le_sum (f := fun k ↦ μ.real (maxHitEvent ξ ν (l : ℤ) k))
      (fun _ _ ↦ measureReal_nonneg) (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩))

/-- Second-moment correlation bound for `maxHitEvent`: there exists `K > 0` such that
`limsup_{n → ∞} (S_{2,n} / S_{1,n}^2) ≤ K` in `EReal`. -/
theorem lemma3_second_moment_bound {Ω : Type*} [MeasurableSpace Ω]
    {ξ : ℕ → Ω → ℕ} {ν : Measure ℕ} {μ : Measure Ω}
    (hξ : ProbabilityTheory.IsIIDSample ξ ν μ) (hpos : ∀ i : ℕ, ν {i} ≠ 0) (l : ℕ) :
    ∃ K : ℝ, 0 < K ∧ Filter.limsup (fun n : ℕ ↦
      (((∑ k ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Ico 1 k,
          μ.real (maxHitEvent ξ ν (l : ℤ) j ∩ maxHitEvent ξ ν (l : ℤ) k)) /
        (∑ k ∈ Finset.Icc 1 n, μ.real (maxHitEvent ξ ν (l : ℤ) k)) ^ 2 : ℝ) : EReal)) atTop ≤
      (K : EReal) := by
  set C₀ : ℝ := Real.exp (1 / (1 - ν.real (Set.Ici 1)))
  have hC₀_pos : 0 < C₀ := Real.exp_pos _
  refine ⟨C₀, hC₀_pos, Filter.limsup_le_of_le (h := Eventually.of_forall fun n ↦ ?_)⟩
  rw [EReal.coe_le_coe_iff]
  set S₁ : ℝ := ∑ k ∈ Finset.Icc 1 n, μ.real (maxHitEvent ξ ν (l : ℤ) k)
  set S₂ : ℝ := ∑ k ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Ico 1 k,
    μ.real (maxHitEvent ξ ν (l : ℤ) j ∩ maxHitEvent ξ ν (l : ℤ) k)
  have hS₂_le : S₂ ≤ C₀ * S₁ ^ 2 := by
    calc S₂
        ≤ ∑ k ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Ico 1 k,
            C₀ * μ.real (maxHitEvent ξ ν (l : ℤ) j) * μ.real (maxHitEvent ξ ν (l : ℤ) k) := by
          refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun j hj ↦ ?_
          obtain ⟨hj1, hjk⟩ := Finset.mem_Ico.mp hj
          exact measureReal_maxHitEvent_inter_le hξ hpos l hj1 hjk
      _ ≤ ∑ k ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n,
            C₀ * μ.real (maxHitEvent ξ ν (l : ℤ) j) * μ.real (maxHitEvent ξ ν (l : ℤ) k) := by
          refine Finset.sum_le_sum fun k hk ↦ Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
          · intro j hj
            exact Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hj).1,
              (Finset.mem_Ico.mp hj).2.le.trans (Finset.mem_Icc.mp hk).2⟩
          · intro j _ _
            exact mul_nonneg (mul_nonneg hC₀_pos.le measureReal_nonneg) measureReal_nonneg
      _ = C₀ * S₁ ^ 2 := by
          have hS₁sq :
              C₀ * S₁ ^ 2 =
                C₀ * ((∑ k ∈ Finset.Icc 1 n, μ.real (maxHitEvent ξ ν (l : ℤ) k)) *
                  (∑ j ∈ Finset.Icc 1 n, μ.real (maxHitEvent ξ ν (l : ℤ) j))) := by
            dsimp only [S₁]; rw [sq]
          rw [hS₁sq, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
  rcases eq_or_ne S₁ 0 with hS₁0 | hS₁_ne
  · rw [hS₁0, zero_pow two_ne_zero, div_zero]
    exact hC₀_pos.le
  · exact (div_le_iff₀ (sq_pos_of_ne_zero hS₁_ne)).mpr hS₂_le

end RecordHits

end Papers.arxiv_2503_20487
