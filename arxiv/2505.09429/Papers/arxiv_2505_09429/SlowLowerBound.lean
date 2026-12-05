module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared Coleman, Oscar Morales-Ponce, "Linear
   Search with Probabilistic Detection and Variable Speeds", arXiv:2505.09429,
   https://arxiv.org/abs/2505.09429. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_09429.Defs
public import Papers.arxiv_2505_09429.SlowOnly
public import Papers.arxiv_2505_09429.TrajectoryCost

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# The Slow-Only Case: Matching Lower Bound (Section 4, Theorem 3)

Formalization of Theorem 3 (`main.tex:228-303`) of arXiv:2505.09429 (*Linear Search with
Probabilistic Detection and Variable Speeds*, Jared Coleman and Oscar Morales-Ponce).

Building on the physical time-cost law and exploration frontiers from `TrajectoryCost`, we extract
alternating zero-crossing phases on `uPos` and `uNeg`, compare phase peak displacements with
frontier records via a prefix-maximum sum lemma, and apply a quadratic ratio-descent contradiction
to obtain the tight lower bound `3 + 2 * √(2 + 2 / v) + 2 / v` matching Algorithm 2 (Theorem 2).

## Main results

- `slow_lower_bound` (Theorem 3): no `VariableSpeedTrajectory v` (`0 < v ≤ 1`) achieves competitive
  ratio strictly better than `3 + 2 * √(2 + 2 / v) + 2 / v`.
- `slow_optimal_competitiveRatio`: combining Theorems 2 and 3, `3 + 2 * √(2 + 2 / v) + 2 / v` is
  the exact minimum (`IsLeast`) achievable competitive ratio in the `p = 0` model.
- `slow_lower_bound_schedule`: direct lower-bound corollary for any unbounded `SearchSchedule`.
-/

namespace Papers.arxiv_2505_09429

open MeasureTheory

public section

/-! ### Step 3: Alternating Phase Extraction -/

/-- State maintained across alternating zero-crossing phases:
for even `k`, phase `k` (`[τ, τNext]`) advances `uPos` while `uNeg` stays constant and `tHit` is
the first subsequent time `uNeg` begins to grow (at `pos tHit ≤ -uNeg τ ≤ -1`);
for odd `k`, roles of `uPos` and `uNeg` are swapped. -/
private structure PhaseStep {v : ℝ} (T : VariableSpeedTrajectory v) (k : ℕ) where
  τ : ℝ
  τNext : ℝ
  tHit : ℝ
  hτ0 : 0 ≤ τ
  hτ_le : τ ≤ τNext
  hτNext_lt : τNext < tHit
  hpos_τ : T.pos τ = 0
  hpos_τNext : T.pos τNext = 0
  hodd_even :
    if Even k then
      T.pos tHit ≤ -uNeg T τ ∧
      (∀ t ∈ Set.Ioc τNext tHit, T.pos t < 0) ∧
      (∀ t, τ ≤ t → t < tHit → uNeg T t = uNeg T τ) ∧
      tHit = sInf { t : ℝ | τ ≤ t ∧ uNeg T τ < uNeg T t }
    else
      uPos T τ ≤ T.pos tHit ∧
      (∀ t ∈ Set.Ioc τNext tHit, 0 < T.pos t) ∧
      (∀ t, τ ≤ t → t < tHit → uPos T t = uPos T τ) ∧
      tHit = sInf { t : ℝ | τ ≤ t ∧ uPos T τ < uPos T t }

private lemma last_zero_before_neg {v : ℝ} (T : VariableSpeedTrajectory v)
    {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hpa : T.pos a = 0) (hpb : T.pos b < 0) :
    ∃ z ∈ Set.Icc a b, z < b ∧ T.pos z = 0 ∧ ∀ t ∈ Set.Ioc z b, T.pos t < 0 := by
  let Z : Set ℝ := { t ∈ Set.Icc a b | T.pos t = 0 }
  have hZne : Z.Nonempty := ⟨a, ⟨le_rfl, hab⟩, hpa⟩
  have hZbdd : BddAbove Z := ⟨b, fun _ ht ↦ ht.1.2⟩
  let z := sSup Z
  have hz_mem : z ∈ Set.Icc a b :=
    ⟨le_csSup hZbdd ⟨⟨le_rfl, hab⟩, hpa⟩, csSup_le hZne fun _ ht ↦ ht.1.2⟩
  have hZ_closed : IsClosed Z := by
    have heq : Z = Set.Icc a b ∩ (posExt T) ⁻¹' {0} := by
      ext t
      constructor
      · rintro ⟨ht, hp⟩
        exact ⟨ht, by rw [Set.mem_preimage, Set.mem_singleton_iff,
          posExt_eq_pos T (le_trans ha0 ht.1), hp]⟩
      · rintro ⟨ht, hp⟩
        rw [Set.mem_preimage, Set.mem_singleton_iff, posExt_eq_pos T (le_trans ha0 ht.1)] at hp
        exact ⟨ht, hp⟩
    rw [heq]
    exact isClosed_Icc.inter (isClosed_singleton.preimage (continuous_posExt T))
  have hz_in : z ∈ Z := hZ_closed.csSup_mem hZne hZbdd
  have hz_pos : T.pos z = 0 := hz_in.2
  have hz_lt : z < b := lt_of_le_of_ne hz_mem.2 (fun heq ↦ by rw [heq] at hz_pos; linarith)
  refine ⟨z, hz_mem, hz_lt, hz_pos, ?_⟩
  intro t ⟨ht1, ht2⟩
  have hne0 : T.pos t ≠ 0 := by
    intro h0
    have : t ≤ z := le_csSup hZbdd ⟨⟨le_trans hz_mem.1 (le_of_lt ht1), ht2⟩, h0⟩
    linarith
  by_contra hge
  have hgt0 : 0 < T.pos t := lt_of_le_of_ne (not_lt.mp hge) hne0.symm
  have hcont : ContinuousOn (posExt T) (Set.Icc t b) := (continuous_posExt T).continuousOn
  have h0_mem : (0 : ℝ) ∈ Set.Icc (posExt T b) (posExt T t) := by
    rw [posExt_eq_pos T (le_trans ha0 (le_trans hz_mem.1 (le_of_lt ht1))),
      posExt_eq_pos T (le_trans ha0 hab)]
    exact ⟨le_of_lt hpb, le_of_lt hgt0⟩
  obtain ⟨c, hc_mem, hc_eq⟩ := intermediate_value_Icc' ht2 hcont h0_mem
  have hc_pos : T.pos c = 0 := by
    rwa [posExt_eq_pos T (le_trans ha0 (le_trans hz_mem.1 (le_trans (le_of_lt ht1) hc_mem.1)))] at
      hc_eq
  have : c ≤ z := le_csSup hZbdd
    ⟨⟨le_trans hz_mem.1 (le_trans (le_of_lt ht1) hc_mem.1), hc_mem.2⟩, hc_pos⟩
  linarith [hc_mem.1]

private lemma last_zero_before_pos {v : ℝ} (T : VariableSpeedTrajectory v)
    {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hpa : T.pos a = 0) (hpb : 0 < T.pos b) :
    ∃ z ∈ Set.Icc a b, z < b ∧ T.pos z = 0 ∧ ∀ t ∈ Set.Ioc z b, 0 < T.pos t := by
  obtain ⟨z, hmem, hlt, h0, hneg⟩ :=
    last_zero_before_neg (negTrajectory T) ha0 hab
      (by rw [negTrajectory_pos, hpa, neg_zero])
      (by rw [negTrajectory_pos]; linarith)
  refine ⟨z, hmem, hlt, ?_, fun t ht ↦ ?_⟩
  · rw [negTrajectory_pos] at h0; linarith
  · have := hneg t ht; rw [negTrajectory_pos] at this; linarith

private noncomputable def phaseStep0 {v C : ℝ} {T : VariableSpeedTrajectory v}
    (hcr : T.HasCompetitiveRatio C) : PhaseStep T 0 := by
  have hspec := pos_sInf_uNeg_gt_le hcr le_rfl
  set t0 := sInf { t : ℝ | 0 ≤ t ∧ uNeg T 0 < uNeg T t }
  have hpb : T.pos t0 < 0 := by linarith [hspec.2.1, one_le_uNeg T le_rfl]
  have hz := last_zero_before_neg T le_rfl hspec.1 T.pos_zero hpb
  classical
  exact {
    τ := 0
    τNext := hz.choose
    tHit := t0
    hτ0 := le_rfl
    hτ_le := hz.choose_spec.1.1
    hτNext_lt := hz.choose_spec.2.1
    hpos_τ := T.pos_zero
    hpos_τNext := hz.choose_spec.2.2.1
    hodd_even := by
      have hev0 : Even (0 : ℕ) := ⟨0, rfl⟩
      simp only [hev0, ↓reduceIte]
      exact ⟨hspec.2.1, hz.choose_spec.2.2.2, hspec.2.2, rfl⟩
  }

private noncomputable def phaseStepSucc {v C : ℝ} {T : VariableSpeedTrajectory v}
    (hcr : T.HasCompetitiveRatio C) {k : ℕ} (P : PhaseStep T k) :
    PhaseStep T (k + 1) := by
  classical
  have hτNext0 : 0 ≤ P.τNext := le_trans P.hτ0 P.hτ_le
  by_cases hk : Even k
  · have hodd : ¬ Even (k + 1) := by
      rw [Nat.even_add_one]; exact not_not.mpr hk
    have hP := P.hodd_even
    simp only [hk, ↓reduceIte] at hP
    obtain ⟨hHit_pos, hneg_on, huNeg_const, _⟩ := hP
    have hspec := pos_sInf_uPos_gt_ge hcr hτNext0
    set tNext := sInf { t : ℝ | P.τNext ≤ t ∧ uPos T P.τNext < uPos T t }
    have hpb : 0 < T.pos tNext := by linarith [hspec.2.1, one_le_uPos T hτNext0]
    have hz := last_zero_before_pos T hτNext0 hspec.1 P.hpos_τNext hpb
    exact {
      τ := P.τNext
      τNext := hz.choose
      tHit := tNext
      hτ0 := hτNext0
      hτ_le := hz.choose_spec.1.1
      hτNext_lt := hz.choose_spec.2.1
      hpos_τ := P.hpos_τNext
      hpos_τNext := hz.choose_spec.2.2.1
      hodd_even := by
        simp only [hodd, ↓reduceIte]
        exact ⟨hspec.2.1, hz.choose_spec.2.2.2, hspec.2.2, rfl⟩
    }
  · have heven : Even (k + 1) := by
      rw [Nat.even_add_one]; exact hk
    have hP := P.hodd_even
    simp only [hk, ↓reduceIte] at hP
    obtain ⟨hHit_pos, hpos_on, huPos_const, _⟩ := hP
    have hspec := pos_sInf_uNeg_gt_le hcr hτNext0
    set tNext := sInf { t : ℝ | P.τNext ≤ t ∧ uNeg T P.τNext < uNeg T t }
    have hpb : T.pos tNext < 0 := by linarith [hspec.2.1, one_le_uNeg T hτNext0]
    have hz := last_zero_before_neg T hτNext0 hspec.1 P.hpos_τNext hpb
    exact {
      τ := P.τNext
      τNext := hz.choose
      tHit := tNext
      hτ0 := hτNext0
      hτ_le := hz.choose_spec.1.1
      hτNext_lt := hz.choose_spec.2.1
      hpos_τ := P.hpos_τNext
      hpos_τNext := hz.choose_spec.2.2.1
      hodd_even := by
        simp only [heven, ↓reduceIte]
        exact ⟨hspec.2.1, hz.choose_spec.2.2.2, hspec.2.2, rfl⟩
    }

private noncomputable def phaseSeq {v C : ℝ} {T : VariableSpeedTrajectory v}
    (hcr : T.HasCompetitiveRatio C) : ∀ k : ℕ, PhaseStep T k
  | 0 => phaseStep0 hcr
  | k + 1 => phaseStepSucc hcr (phaseSeq hcr k)

private lemma phaseSeq_τ_succ {v C : ℝ} {T : VariableSpeedTrajectory v}
    (hcr : T.HasCompetitiveRatio C) (k : ℕ) :
    (phaseSeq hcr (k + 1)).τ = (phaseSeq hcr k).τNext := by
  change (phaseStepSucc hcr (phaseSeq hcr k)).τ = (phaseSeq hcr k).τNext
  unfold phaseStepSucc
  split_ifs <;> rfl

/-- Key separation lemma: `tHit k` lies strictly between `τ (k + 1)` and `τ (k + 2)`, and
`tHit (k + 1) ≥ tHit k + 2`. -/
private lemma phaseSeq_tHit_between {v C : ℝ} {T : VariableSpeedTrajectory v}
    (hcr : T.HasCompetitiveRatio C) (k : ℕ) :
    (phaseSeq hcr k).τNext < (phaseSeq hcr k).tHit ∧
    (phaseSeq hcr k).tHit < (phaseSeq hcr (k + 1)).τNext ∧
    (phaseSeq hcr k).tHit + 2 ≤ (phaseSeq hcr (k + 1)).tHit := by
  set P := phaseSeq hcr k
  set Q := phaseSeq hcr (k + 1)
  have hQτ : Q.τ = P.τNext := phaseSeq_τ_succ hcr k
  have hP0 : 0 ≤ P.τNext := le_trans P.hτ0 P.hτ_le
  have h1 : P.τNext < P.tHit := P.hτNext_lt
  by_cases hk : Even k
  · have hodd : ¬ Even (k + 1) := by rw [Nat.even_add_one]; exact not_not.mpr hk
    have hP := P.hodd_even; simp only [hk, ↓reduceIte] at hP
    have hQ := Q.hodd_even; simp only [hodd, ↓reduceIte, hQτ] at hQ
    obtain ⟨hPt_pos, hneg_on, _, _⟩ := hP
    obtain ⟨hQt_pos, hpos_on, _, hQt_def⟩ := hQ
    -- On `[P.τNext, P.tHit]`, `T.pos t ≤ 0 < 1`, so `uPos` is constant on `[P.τNext, P.tHit]`.
    have huPos_const : ∀ t ∈ Set.Icc P.τNext P.tHit, uPos T t = uPos T P.τNext := by
      intro t ht
      refine uPos_eq_of_pos_lt_one T ht.1 fun s hs ↦ ?_
      rcases eq_or_lt_of_le hs.1 with rfl | hgt
      · rw [P.hpos_τNext]; norm_num
      · linarith [hneg_on s ⟨hgt, le_trans hs.2 ht.2⟩]
    have hPt_le_Qt : P.tHit ≤ Q.tHit := by
      rw [hQt_def]
      refine le_csInf ?_ ?_
      · obtain ⟨t, ht0, hge⟩ := uPos_unbounded_of_cr hcr (uPos T P.τNext + 1)
        exact ⟨max P.τNext t, le_max_left _ _,
          by linarith [uPos_mono T ht0 (le_max_right P.τNext t)]⟩
      · intro t ⟨ht1, ht2⟩
        by_contra hlt
        have := huPos_const t ⟨ht1, le_of_lt (lt_of_not_ge hlt)⟩
        linarith
    have hsep : P.tHit + 2 ≤ Q.tHit := by
      have hdiff := abs_pos_sub_le_sub T (le_trans hP0 (le_of_lt h1)) hPt_le_Qt
      have h1_uP : 1 ≤ uPos T P.τNext := one_le_uPos T hP0
      have h1_uN : 1 ≤ uNeg T P.τ := one_le_uNeg T P.hτ0
      have hge2 : 2 ≤ T.pos Q.tHit - T.pos P.tHit := by linarith
      rw [abs_of_nonneg (by linarith)] at hdiff
      linarith
    have hPt_lt_Qnext : P.tHit < Q.τNext := by
      by_contra hge
      have hmem : P.tHit ∈ Set.Ioc Q.τNext Q.tHit := by
        rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hgt
        · exfalso
          have h0 : T.pos P.tHit = 0 := by rw [← heq]; exact Q.hpos_τNext
          linarith [one_le_uNeg T P.hτ0]
        · exact ⟨hgt, hPt_le_Qt⟩
      linarith [hpos_on P.tHit hmem, one_le_uNeg T P.hτ0]
    exact ⟨h1, hPt_lt_Qnext, hsep⟩
  · have heven : Even (k + 1) := by rw [Nat.even_add_one]; exact hk
    have hP := P.hodd_even; simp only [hk, ↓reduceIte] at hP
    have hQ := Q.hodd_even; simp only [heven, ↓reduceIte, hQτ] at hQ
    obtain ⟨hPt_pos, hpos_on, _, _⟩ := hP
    obtain ⟨hQt_pos, hneg_on, _, hQt_def⟩ := hQ
    have huNeg_const : ∀ t ∈ Set.Icc P.τNext P.tHit, uNeg T t = uNeg T P.τNext := by
      intro t ht
      refine uNeg_eq_of_neg_one_lt_pos T ht.1 fun s hs ↦ ?_
      rcases eq_or_lt_of_le hs.1 with rfl | hgt
      · rw [P.hpos_τNext]; norm_num
      · linarith [hpos_on s ⟨hgt, le_trans hs.2 ht.2⟩]
    have hPt_le_Qt : P.tHit ≤ Q.tHit := by
      rw [hQt_def]
      refine le_csInf ?_ ?_
      · obtain ⟨t, ht0, hge⟩ := uNeg_unbounded_of_cr hcr (uNeg T P.τNext + 1)
        exact ⟨max P.τNext t, le_max_left _ _,
          by linarith [uNeg_mono T ht0 (le_max_right P.τNext t)]⟩
      · intro t ⟨ht1, ht2⟩
        by_contra hlt
        have := huNeg_const t ⟨ht1, le_of_lt (lt_of_not_ge hlt)⟩
        linarith
    have hsep : P.tHit + 2 ≤ Q.tHit := by
      have hdiff := abs_pos_sub_le_sub T (le_trans hP0 (le_of_lt h1)) hPt_le_Qt
      have h1_uP : 1 ≤ uPos T P.τ := one_le_uPos T P.hτ0
      have h1_uN : 1 ≤ uNeg T P.τNext := one_le_uNeg T hP0
      have hge2 : 2 ≤ T.pos P.tHit - T.pos Q.tHit := by linarith
      rw [abs_of_nonpos (by linarith)] at hdiff
      linarith
    have hPt_lt_Qnext : P.tHit < Q.τNext := by
      by_contra hge
      have hmem : P.tHit ∈ Set.Ioc Q.τNext Q.tHit := by
        rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hgt
        · exfalso
          have h0 : T.pos P.tHit = 0 := by rw [← heq]; exact Q.hpos_τNext
          linarith [one_le_uPos T P.hτ0]
        · exact ⟨hgt, hPt_le_Qt⟩
      linarith [hneg_on P.tHit hmem, one_le_uPos T P.hτ0]
    exact ⟨h1, hPt_lt_Qnext, hsep⟩

/-! ### Step 4: Prefix-Maximum Sum Lemma & Quadratic Ratio Descent -/

/-- **Prefix-maximum sum lemma**: if `d r ≥ a (r - 1)` for all `1 ≤ r ≤ m` and
`∀ k ≤ m, ∃ r ≤ k, a k ≤ d r`, then `∑ r ≤ m, a r ≤ ∑ r ≤ m, d r`. -/
private lemma sum_ge_of_step_and_prefix_max :
    ∀ (m : ℕ) (a d : ℕ → ℝ),
      (∀ r : ℕ, 1 ≤ r → r ≤ m → a (r - 1) ≤ d r) →
      (∀ k : ℕ, k ≤ m → ∃ r ≤ k, a k ≤ d r) →
      ∑ r ∈ Finset.range (m + 1), a r ≤ ∑ r ∈ Finset.range (m + 1), d r := by
  intro m
  induction m with
  | zero =>
    intro a d _ hmax
    obtain ⟨r, hr0, hle⟩ := hmax 0 le_rfl
    have hr : r = 0 := by omega
    subst hr
    simpa using hle
  | succ m ih =>
    intro a d hstep hmax
    by_cases hdm : a (m + 1) ≤ d (m + 1)
    · have ih_res := ih a d (fun r h1 h2 ↦ hstep r h1 (by omega))
        (fun k hk ↦ hmax k (by omega))
      rw [Finset.sum_range_succ a, Finset.sum_range_succ d]
      linarith
    · have hdm_lt : d (m + 1) < a (m + 1) := lt_of_not_ge hdm
      obtain ⟨r₀, hr₀_le, hr₀_ge⟩ := hmax (m + 1) le_rfl
      have hr₀_lt : r₀ ≤ m := by
        by_contra hgt
        have : r₀ = m + 1 := by omega
        subst this
        linarith
      let a' : ℕ → ℝ := fun k ↦ if k = m then a (m + 1) else a k
      have hstep' : ∀ r : ℕ, 1 ≤ r → r ≤ m → a' (r - 1) ≤ d r := by
        intro r h1 h2
        have hne : r - 1 ≠ m := by omega
        simp only [a', hne, ↓reduceIte]
        exact hstep r h1 (by omega)
      have hmax' : ∀ k : ℕ, k ≤ m → ∃ r ≤ k, a' k ≤ d r := by
        intro k hk
        by_cases hkm : k = m
        · subst hkm
          simp only [a', ↓reduceIte]
          exact ⟨r₀, hr₀_lt, hr₀_ge⟩
        · simp only [a', hkm, ↓reduceIte]
          exact hmax k (by omega)
      have ih_res := ih a' d hstep' hmax'
      have hsum_a' : ∑ r ∈ Finset.range (m + 1), a' r =
          (∑ r ∈ Finset.range m, a r) + a (m + 1) := by
        rw [Finset.sum_range_succ]
        have hcongr : ∑ r ∈ Finset.range m, a' r = ∑ r ∈ Finset.range m, a r := by
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          rw [Finset.mem_range] at hr
          have hne : r ≠ m := by omega
          simp [a', hne]
        rw [hcongr]
        simp [a']
      have hlast : a m ≤ d (m + 1) := by
        have := hstep (m + 1) (by omega) le_rfl
        simpa using this
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
      linarith

/-- **Quadratic ratio-descent contradiction**: for `α > 1` and `λ < α + 2 * √(2 * α)`, there is
no strictly positive sequence `w : ℕ → ℝ` satisfying
`α * w n + 2 * ∑_{j < n - 1} w j ≤ λ * w (n - 1)` for all `n ≥ 2`. -/
private lemma no_pos_seq_of_lt_opt {α lam : ℝ} (hα : 1 < α)
    (hlam : lam < α + 2 * Real.sqrt (2 * α))
    (w : ℕ → ℝ) (hw : ∀ n, 0 < w n)
    (hrec : ∀ n ≥ 2, α * w n + 2 * ∑ j ∈ Finset.range (n - 1), w j ≤ lam * w (n - 1)) :
    False := by
  let S : ℕ → ℝ := fun n ↦ ∑ j ∈ Finset.range (n + 1), w j
  have hS_pos : ∀ n, 0 < S n := fun n ↦
    Finset.sum_pos (fun j _ ↦ hw j) ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n)⟩
  have hS_step : ∀ n, S (n + 1) = S n + w (n + 1) := fun n ↦ Finset.sum_range_succ w (n + 1)
  have hS_lt : ∀ n, S n < S (n + 1) := fun n ↦ by rw [hS_step]; linarith [hw (n + 1)]
  have hlam_pos : 0 < lam := by
    have h2 := hrec 2 le_rfl
    have hsum_pos : 0 ≤ ∑ j ∈ Finset.range 1, w j := by simp [le_of_lt (hw 0)]
    have hpos_lhs : 0 < α * w 2 + 2 * ∑ j ∈ Finset.range 1, w j := by
      have : 0 < α * w 2 := mul_pos (by linarith) (hw 2)
      linarith
    have hw1 : 0 < w 1 := hw 1
    nlinarith
  -- From `hrec (n + 2)`: `α * S (n + 2) - (lam + α) * S (n + 1) + (lam + 2) * S n ≤ 0`.
  have hS_rec : ∀ n : ℕ, α * S (n + 2) - (lam + α) * S (n + 1) + (lam + 2) * S n ≤ 0 := by
    intro n
    have hr := hrec (n + 2) (by omega)
    have hsub1 : n + 2 - 1 = n + 1 := by omega
    rw [hsub1] at hr
    have hw_n2 : w (n + 2) = S (n + 2) - S (n + 1) := by linarith [hS_step (n + 1)]
    have hw_n1 : w (n + 1) = S (n + 1) - S n := by linarith [hS_step n]
    have hsum_eq : ∑ j ∈ Finset.range (n + 1), w j = S n := rfl
    rw [hw_n2, hw_n1, hsum_eq] at hr
    linarith
  -- Define ratio `r n = S (n + 1) / S n > 1`.
  let r : ℕ → ℝ := fun n ↦ S (n + 1) / S n
  have hr_gt1 : ∀ n, 1 < r n := fun n ↦ by
    dsimp only [r]
    rw [one_lt_div (hS_pos n)]
    exact hS_lt n
  -- Uniform positive lower bound `δ > 0` on `Q(x) = α*x^2 - (lam + α)*x + (lam + 2)` for `x ≥ 1`.
  have hQ_lb : ∃ δ > 0, ∀ x : ℝ, 1 ≤ x → δ ≤ α * x ^ 2 - (lam + α) * x + (lam + 2) := by
    by_cases hle : lam ≤ α
    · refine ⟨2, by norm_num, fun x hx ↦ ?_⟩
      have hfac : α * x ^ 2 - (lam + α) * x + (lam + 2) =
          (x - 1) * (α * x - lam) + 2 := by ring
      rw [hfac]
      have h1 : 0 ≤ x - 1 := by linarith
      have h2 : 0 ≤ α * x - lam := by nlinarith
      nlinarith
    · have hgt : α < lam := lt_of_not_ge hle
      have hdisc : (lam - α) ^ 2 < 8 * α := by
        have hpos_lhs : 0 < lam - α := by linarith
        have hpos_rhs : 0 < 2 * Real.sqrt (2 * α) := by positivity
        have hlt_sq : (lam - α) ^ 2 < (2 * Real.sqrt (2 * α)) ^ 2 := by nlinarith
        rw [mul_pow, Real.sq_sqrt (by linarith)] at hlt_sq
        linarith
      refine ⟨(8 * α - (lam - α) ^ 2) / (4 * α), by positivity, fun x _ ↦ ?_⟩
      have hαne : α ≠ 0 := by linarith
      have hcomp : α * x ^ 2 - (lam + α) * x + (lam + 2) =
          α * (x - (lam + α) / (2 * α)) ^ 2 + (8 * α - (lam - α) ^ 2) / (4 * α) := by
        field_simp [hαne]
        ring
      rw [hcomp]
      have hsq : 0 ≤ α * (x - (lam + α) / (2 * α)) ^ 2 := by positivity
      linarith
  obtain ⟨δ, hδpos, hQ⟩ := hQ_lb
  -- Every `r (n + 1)` is bounded above by `R = (lam + α) / α`.
  let R : ℝ := (lam + α) / α
  have hRpos : 0 < R := by positivity
  have hr_step : ∀ n : ℕ, r (n + 1) ≤ (lam + α) / α - (lam + 2) / (α * r n) := by
    intro n
    have hrec_n := hS_rec n
    have hSn : 0 < S n := hS_pos n
    have hSn1 : 0 < S (n + 1) := hS_pos (n + 1)
    have hrn : 0 < r n := lt_trans zero_lt_one (hr_gt1 n)
    have hα0 : 0 < α := by linarith
    have hdiv : α * r (n + 1) ≤ (lam + α) - (lam + 2) / r n := by
      dsimp only [r]
      have hS1ne : S (n + 1) ≠ 0 := ne_of_gt hSn1
      have hSne : S n ≠ 0 := ne_of_gt hSn
      have hrew : (lam + 2) / (S (n + 1) / S n) = (lam + 2) * S n / S (n + 1) := by
        field_simp [hS1ne, hSne]
      rw [hrew, le_sub_iff_add_le]
      have hmul := div_le_div_of_nonneg_right (show α * S (n + 2) + (lam + 2) * S n ≤
        (lam + α) * S (n + 1) by linarith) (le_of_lt hSn1)
      field_simp [hS1ne] at hmul ⊢
      linarith
    have hαne : α ≠ 0 := ne_of_gt hα0
    have hrne : r n ≠ 0 := ne_of_gt hrn
    have hmul2 := div_le_div_of_nonneg_right hdiv (le_of_lt hα0)
    have hleft : α * r (n + 1) / α = r (n + 1) := by field_simp [hαne]
    have hright : ((lam + α) - (lam + 2) / r n) / α = (lam + α) / α - (lam + 2) / (α * r n) := by
      field_simp [hαne, hrne]
    rw [hleft, hright] at hmul2
    exact hmul2
  have hr_le_R : ∀ n : ℕ, r (n + 1) ≤ R := by
    intro n
    have h1 := hr_step n
    have h2 : 0 ≤ (lam + 2) / (α * r n) := by
      have : 0 < r n := lt_trans zero_lt_one (hr_gt1 n)
      positivity
    dsimp only [R]
    linarith
  -- Uniform strict drop: for `n ≥ 1`, `r (n + 1) ≤ r n - δ / (α * R)`.
  let step : ℝ := δ / (α * R)
  have hstep_pos : 0 < step := by positivity
  have hr_drop : ∀ n : ℕ, 1 ≤ n → r (n + 1) ≤ r n - step := by
    intro n hn
    have hrn_le : r n ≤ R := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      exact hr_le_R m
    have hrn_ge1 : 1 ≤ r n := le_of_lt (hr_gt1 n)
    have hrn_pos : 0 < r n := lt_trans zero_lt_one (hr_gt1 n)
    have hα0 : 0 < α := by linarith
    have hαne : α ≠ 0 := ne_of_gt hα0
    have hrne : r n ≠ 0 := ne_of_gt hrn_pos
    have h1 := hr_step n
    have hid : r n - ((lam + α) / α - (lam + 2) / (α * r n)) =
        (α * r n ^ 2 - (lam + α) * r n + (lam + 2)) / (α * r n) := by
      field_simp [hαne, hrne]
      ring
    have hq := hQ (r n) hrn_ge1
    have hlb : step ≤ (α * r n ^ 2 - (lam + α) * r n + (lam + 2)) / (α * r n) := by
      dsimp only [step]
      calc δ / (α * R)
          ≤ δ / (α * r n) :=
            div_le_div_of_nonneg_left (le_of_lt hδpos) (mul_pos hα0 hrn_pos)
              (mul_le_mul_of_nonneg_left hrn_le (le_of_lt hα0))
        _ ≤ (α * r n ^ 2 - (lam + α) * r n + (lam + 2)) / (α * r n) :=
            div_le_div_of_nonneg_right hq (le_of_lt (mul_pos hα0 hrn_pos))
    linarith
  have hr_ind : ∀ m : ℕ, r (m + 1) ≤ r 1 - (m : ℝ) * step := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hd := hr_drop (m + 1) (by omega)
      push_cast
      linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (r 1 / step)
  have hm_mul : r 1 < (m : ℝ) * step := (div_lt_iff₀ hstep_pos).mp hm
  have hcontra := hr_ind m
  linarith [hr_gt1 (m + 1)]

/-! ### Step 5: Proof of Theorem 3 (Slow-Only Lower Bound) -/

/-- **Theorem 3 (`main.tex:228-303`)**: When `p = 0` and `0 < v ≤ 1`, every deterministic
continuous-time variable-speed search trajectory `T : VariableSpeedTrajectory v` with competitive
ratio `C` satisfies `3 + 2 * √(2 + 2 / v) + 2 / v ≤ C`. -/
public theorem slow_lower_bound {v C : ℝ} (hv0 : 0 < v) (hv1 : v ≤ 1)
    (T : VariableSpeedTrajectory v) (hcr : T.HasCompetitiveRatio C) :
    3 + 2 * Real.sqrt (2 + 2 / v) + 2 / v ≤ C := by
  -- Extract the alternating phase sequence `phaseSeq hcr`.
  let P := phaseSeq hcr
  have hτ_succ : ∀ k, (P (k + 1)).τ = (P k).τNext := phaseSeq_τ_succ hcr
  have hτ_zero : (P 0).τ = 0 := rfl
  -- Define phase peak displacements `Dpos k` and `Dneg k` on `[τ k, τNext k]`.
  have hex_peaks : ∀ k : ℕ,
      ∃ (mP mN : ℝ), mP ∈ Set.Icc (P k).τ (P k).τNext ∧ mN ∈ Set.Icc (P k).τ (P k).τNext ∧
        (∀ t ∈ Set.Icc (P k).τ (P k).τNext, T.pos t ≤ T.pos mP) ∧
        (∀ t ∈ Set.Icc (P k).τ (P k).τNext, T.pos mN ≤ T.pos t) := by
    intro k
    have hcomp : IsCompact (Set.Icc (P k).τ (P k).τNext) := isCompact_Icc
    have hne : (Set.Icc (P k).τ (P k).τNext).Nonempty := ⟨(P k).τ, le_rfl, (P k).hτ_le⟩
    have hcont : ContinuousOn (posExt T) (Set.Icc (P k).τ (P k).τNext) :=
      (continuous_posExt T).continuousOn
    obtain ⟨mP, hmP_mem, hmP_max⟩ := hcomp.exists_isMaxOn hne hcont
    obtain ⟨mN, hmN_mem, hmN_min⟩ := hcomp.exists_isMinOn hne hcont
    refine ⟨mP, mN, hmP_mem, hmN_mem, ?_, ?_⟩
    · intro t ht
      have hmax : posExt T t ≤ posExt T mP := hmP_max ht
      rwa [posExt_eq_pos T (le_trans (P k).hτ0 ht.1),
        posExt_eq_pos T (le_trans (P k).hτ0 hmP_mem.1)] at hmax
    · intro t ht
      have hmin : posExt T mN ≤ posExt T t := hmN_min ht
      rwa [posExt_eq_pos T (le_trans (P k).hτ0 ht.1),
        posExt_eq_pos T (le_trans (P k).hτ0 hmN_mem.1)] at hmin
  classical
  let mPos : ℕ → ℝ := fun k ↦ (hex_peaks k).choose
  let mNeg : ℕ → ℝ := fun k ↦ (hex_peaks k).choose_spec.choose
  have hmPos_mem : ∀ k, mPos k ∈ Set.Icc (P k).τ (P k).τNext :=
    fun k ↦ (hex_peaks k).choose_spec.choose_spec.1
  have hmNeg_mem : ∀ k, mNeg k ∈ Set.Icc (P k).τ (P k).τNext :=
    fun k ↦ (hex_peaks k).choose_spec.choose_spec.2.1
  have hmPos_max : ∀ k, ∀ t ∈ Set.Icc (P k).τ (P k).τNext, T.pos t ≤ T.pos (mPos k) :=
    fun k ↦ (hex_peaks k).choose_spec.choose_spec.2.2.1
  have hmNeg_min : ∀ k, ∀ t ∈ Set.Icc (P k).τ (P k).τNext, T.pos (mNeg k) ≤ T.pos t :=
    fun k ↦ (hex_peaks k).choose_spec.choose_spec.2.2.2
  let Dpos : ℕ → ℝ := fun k ↦ T.pos (mPos k)
  let Dneg : ℕ → ℝ := fun k ↦ -T.pos (mNeg k)
  have hDpos_nn : ∀ k, 0 ≤ Dpos k := fun k ↦ by
    dsimp only [Dpos]
    rw [← (P k).hpos_τ]
    exact hmPos_max k (P k).τ ⟨le_rfl, (P k).hτ_le⟩
  have hDneg_nn : ∀ k, 0 ≤ Dneg k := fun k ↦ by
    dsimp only [Dneg]
    have := hmNeg_min k (P k).τ ⟨le_rfl, (P k).hτ_le⟩
    rw [(P k).hpos_τ] at this
    linarith
  -- Step A: cumulative time-cost bound up to `(P k).τNext`.
  have hcum_cost : ∀ k : ℕ,
      2 * ∑ j ∈ Finset.range (k + 1), (Dpos j + Dneg j) +
        ((1 - v) / v) * (volume (T.explored (P k).τNext)).toReal ≤ (P k).τNext := by
    have hcoef : 0 ≤ (1 - v) / v := div_nonneg (by linarith) (le_of_lt hv0)
    intro k
    induction k with
    | zero =>
      have hc := zero_to_zero_cost hv0 hv1 T (P 0).hτ0 (hmPos_mem 0) (hmNeg_mem 0)
        (P 0).hpos_τ (P 0).hpos_τNext (hDpos_nn 0) (by linarith [hDneg_nn 0])
      rw [hτ_zero, sub_zero] at hc
      have hvol0 : (volume (T.explored (P 0).τNext)).toReal ≤
          (volume (T.explored (P 0).τNext \ T.explored 0)).toReal := by
        have hsub : T.explored (P 0).τNext ⊆
            (T.explored (P 0).τNext \ T.explored 0) ∪ T.explored 0 := by
          intro y hy
          by_cases h0 : y ∈ T.explored 0
          · exact Or.inr h0
          · exact Or.inl ⟨hy, h0⟩
        have hfin : volume (T.explored (P 0).τNext \ T.explored 0) ≠ ⊤ :=
          ne_top_of_le_ne_top (volume_explored_ne_top T (P 0).τNext)
            (measure_mono Set.sdiff_subset)
        have h1 : volume (T.explored (P 0).τNext) ≤
            volume (T.explored (P 0).τNext \ T.explored 0) := by
          calc volume (T.explored (P 0).τNext)
              ≤ volume (T.explored (P 0).τNext \ T.explored 0) + volume (T.explored 0) :=
                le_trans (measure_mono hsub) (measure_union_le _ _)
            _ = volume (T.explored (P 0).τNext \ T.explored 0) := by
                rw [volume_explored_zero T, add_zero]
        exact ENNReal.toReal_mono hfin h1
      have hmul := mul_le_mul_of_nonneg_left hvol0 hcoef
      simp only [zero_add, Finset.sum_range_one]
      dsimp only [Dpos, Dneg] at hc ⊢
      linarith
    | succ k ih =>
      have hc := zero_to_zero_cost hv0 hv1 T (P (k + 1)).hτ0 (hmPos_mem (k + 1)) (hmNeg_mem (k + 1))
        (P (k + 1)).hpos_τ (P (k + 1)).hpos_τNext (hDpos_nn (k + 1))
        (by linarith [hDneg_nn (k + 1)])
      rw [hτ_succ k] at hc
      have hvol_tri : (volume (T.explored (P (k + 1)).τNext)).toReal ≤
          (volume (T.explored (P k).τNext)).toReal +
            (volume (T.explored (P (k + 1)).τNext \ T.explored (P k).τNext)).toReal := by
        have hsub : T.explored (P (k + 1)).τNext ⊆
            T.explored (P k).τNext ∪ (T.explored (P (k + 1)).τNext \ T.explored (P k).τNext) := by
          intro y hy
          by_cases h0 : y ∈ T.explored (P k).τNext
          · exact Or.inl h0
          · exact Or.inr ⟨hy, h0⟩
        have hfin1 := volume_explored_ne_top T (P k).τNext
        have hfin2 : volume (T.explored (P (k + 1)).τNext \ T.explored (P k).τNext) ≠ ⊤ :=
          ne_top_of_le_ne_top (volume_explored_ne_top T (P (k + 1)).τNext)
            (measure_mono Set.sdiff_subset)
        have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩)
          (le_trans (measure_mono hsub) (measure_union_le _ _))
        rwa [ENNReal.toReal_add hfin1 hfin2] at h1
      have hmul := mul_le_mul_of_nonneg_left hvol_tri hcoef
      rw [Finset.sum_range_succ]
      dsimp only [Dpos, Dneg] at hc ⊢
      linarith
  -- Step B: define the alternating frontier sequence `u k`:
  -- `u (2 * r) = uPos T (P (2 * r)).τNext` and `u (2 * r + 1) = uNeg T (P (2 * r + 1)).τNext`.
  let u : ℕ → ℝ := fun k ↦ if Even k then uPos T (P k).τNext else uNeg T (P k).τNext
  have hu_ge1 : ∀ k, 1 ≤ u k := fun k ↦ by
    dsimp only [u]
    split_ifs
    · exact one_le_uPos T (le_trans (P k).hτ0 (P k).hτ_le)
    · exact one_le_uNeg T (le_trans (P k).hτ0 (P k).hτ_le)
  -- Check constancy of the opposite frontier during each phase:
  have hu_opp : ∀ k,
      if Even k then uNeg T (P k).τNext = uNeg T (P k).τ
      else uPos T (P k).τNext = uPos T (P k).τ := by
    intro k
    have hP := (P k).hodd_even
    by_cases hk : Even k
    · simp only [hk, ↓reduceIte] at hP ⊢
      exact hP.2.2.1 (P k).τNext (P k).hτ_le (P k).hτNext_lt
    · simp only [hk, ↓reduceIte] at hP ⊢
      exact hP.2.2.1 (P k).τNext (P k).hτ_le (P k).hτNext_lt
  -- Interval cover lemma: `[0, (P k).τNext] = ⋃_{j ≤ k} [(P j).τ, (P j).τNext]`.
  have hcover : ∀ k t, 0 ≤ t → t ≤ (P k).τNext →
      ∃ j ≤ k, t ∈ Set.Icc (P j).τ (P j).τNext := by
    intro k
    induction k with
    | zero =>
      intro t ht0 ht1
      exact ⟨0, le_rfl, by rwa [hτ_zero], ht1⟩
    | succ k ih =>
      intro t ht0 ht1
      by_cases hle : t ≤ (P k).τNext
      · obtain ⟨j, hj, hmem⟩ := ih t ht0 hle
        exact ⟨j, by omega, hmem⟩
      · exact ⟨k + 1, le_rfl, by rw [hτ_succ k]; exact le_of_lt (lt_of_not_ge hle), ht1⟩
  -- Step C: strict growth of `uPos` / `uNeg` across `tHit k < (P (k + 1)).τNext`.
  have huPos_gt_one : ∀ r : ℕ, 1 ≤ r → 1 < uPos T (P (2 * r)).τNext := by
    intro r hr
    have hbet := phaseSeq_tHit_between hcr (2 * r - 1)
    have hidx : 2 * r - 1 + 1 = 2 * r := by omega
    have hlt : (P (2 * r - 1)).tHit < (P (2 * r)).τNext := by rw [← hidx]; exact hbet.2.1
    have hodd : ¬ Even (2 * r - 1) := by
      have : 2 * r - 1 = 2 * (r - 1) + 1 := by omega
      rw [this]; exact Nat.not_even_two_mul_add_one _
    have hPodd := (P (2 * r - 1)).hodd_even
    simp only [hodd, ↓reduceIte] at hPodd
    have hSne : { t : ℝ |
        (P (2 * r - 1)).τ ≤ t ∧ uPos T (P (2 * r - 1)).τ < uPos T t }.Nonempty := by
      obtain ⟨t, ht0, hge⟩ := uPos_unbounded_of_cr hcr (uPos T (P (2 * r - 1)).τ + 1)
      exact ⟨max (P (2 * r - 1)).τ t, le_max_left _ _,
        by linarith [uPos_mono T ht0 (le_max_right (P (2 * r - 1)).τ t)]⟩
    rw [hPodd.2.2.2] at hlt
    obtain ⟨t', ⟨ht'1, ht'2⟩, ht'lt⟩ := exists_lt_of_csInf_lt hSne hlt
    have hmono := uPos_mono T (le_trans (P (2 * r - 1)).hτ0 ht'1) (le_of_lt ht'lt)
    have h1 := one_le_uPos T (P (2 * r - 1)).hτ0
    linarith
  have huNeg_gt_one : ∀ r : ℕ, 1 < uNeg T (P (2 * r + 1)).τNext := by
    intro r
    have hbet := phaseSeq_tHit_between hcr (2 * r)
    have hlt : (P (2 * r)).tHit < (P (2 * r + 1)).τNext := hbet.2.1
    have hev : Even (2 * r) := even_two_mul r
    have hPev := (P (2 * r)).hodd_even
    simp only [hev, ↓reduceIte] at hPev
    have hSne : { t : ℝ |
        (P (2 * r)).τ ≤ t ∧ uNeg T (P (2 * r)).τ < uNeg T t }.Nonempty := by
      obtain ⟨t, ht0, hge⟩ := uNeg_unbounded_of_cr hcr (uNeg T (P (2 * r)).τ + 1)
      exact ⟨max (P (2 * r)).τ t, le_max_left _ _,
        by linarith [uNeg_mono T ht0 (le_max_right (P (2 * r)).τ t)]⟩
    rw [hPev.2.2.2] at hlt
    obtain ⟨t', ⟨ht'1, ht'2⟩, ht'lt⟩ := exists_lt_of_csInf_lt hSne hlt
    have hmono := uNeg_mono T (le_trans (P (2 * r)).hτ0 ht'1) (le_of_lt ht'lt)
    have h1 := one_le_uNeg T (P (2 * r)).hτ0
    linarith
  -- Step D: prefix-maximum bounds on `Dpos` and `Dneg` vs `u`.
  have hpos_sum_ge : ∀ m : ℕ,
      ∑ r ∈ Finset.range (m + 1), u (2 * r) - 1 ≤
        ∑ j ∈ Finset.range (2 * m + 1), Dpos j := by
    intro m
    let a : ℕ → ℝ := fun r ↦ if r = 0 ∧ uPos T (P 0).τNext = 1 then 0 else u (2 * r)
    let d : ℕ → ℝ := fun r ↦ if r = 0 then Dpos 0 else Dpos (2 * r - 1) + Dpos (2 * r)
    have hstep : ∀ r : ℕ, 1 ≤ r → r ≤ m → a (r - 1) ≤ d r := by
      intro r hr1 _
      have hr0 : r ≠ 0 := by omega
      simp only [d, hr0, ↓reduceIte]
      have hbet := phaseSeq_tHit_between hcr (2 * r - 1)
      have hidx : 2 * r - 1 + 1 = 2 * r := by omega
      have hmem : (P (2 * r - 1)).tHit ∈ Set.Icc (P (2 * r)).τ (P (2 * r)).τNext := by
        rw [← hidx, hτ_succ]
        exact ⟨le_of_lt hbet.1, le_of_lt hbet.2.1⟩
      have hodd : ¬ Even (2 * r - 1) := by
        have : 2 * r - 1 = 2 * (r - 1) + 1 := by omega
        rw [this]; exact Nat.not_even_two_mul_add_one _
      have hPodd := (P (2 * r - 1)).hodd_even
      simp only [hodd, ↓reduceIte] at hPodd
      have hge_hit : uPos T (P (2 * r - 1)).τ ≤ Dpos (2 * r) :=
        le_trans hPodd.1 (hmPos_max (2 * r) _ hmem)
      have heq_prev : (P (2 * r - 1)).τ = (P (2 * (r - 1))).τNext := by
        have : 2 * r - 1 = 2 * (r - 1) + 1 := by omega
        rw [this, hτ_succ]
      rw [heq_prev] at hge_hit
      have hev : Even (2 * (r - 1)) := even_two_mul (r - 1)
      have hu_le : u (2 * (r - 1)) ≤ Dpos (2 * r - 1) + Dpos (2 * r) := by
        simp only [u, hev, ↓reduceIte]
        linarith [hDpos_nn (2 * r - 1)]
      dsimp only [a]
      split_ifs
      · linarith [hDpos_nn (2 * r - 1), hDpos_nn (2 * r)]
      · exact hu_le
    have hmax : ∀ k : ℕ, k ≤ m → ∃ r ≤ k, a k ≤ d r := by
      intro k _
      by_cases hk0 : k = 0 ∧ uPos T (P 0).τNext = 1
      · refine ⟨0, Nat.zero_le k, ?_⟩
        simp only [a, hk0, and_self, ↓reduceIte, d]
        exact hDpos_nn 0
      · have hev : Even (2 * k) := even_two_mul k
        have hgt1 : 1 < uPos T (P (2 * k)).τNext := by
          by_cases hkzero : k = 0
          · subst hkzero
            have hne1 : uPos T (P 0).τNext ≠ 1 := fun h1 ↦ hk0 ⟨rfl, h1⟩
            exact lt_of_le_of_ne (one_le_uPos T (le_trans (P 0).hτ0 (P 0).hτ_le)) hne1.symm
          · exact huPos_gt_one k (by omega)
        simp only [a, hk0, ↓reduceIte, u, hev]
        by_contra hnot
        push Not at hnot
        have hne_fin : (Finset.range (k + 1)).Nonempty :=
          ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ k)⟩
        obtain ⟨rStar, hrStar_mem, hrStar_max⟩ :=
          Finset.exists_max_image (Finset.range (k + 1)) d hne_fin
        have hrStar_le : rStar ≤ k := by rw [Finset.mem_range] at hrStar_mem; omega
        have hlt_all : d rStar < uPos T (P (2 * k)).τNext := hnot rStar hrStar_le
        let y : ℝ := max 1 ((d rStar + uPos T (P (2 * k)).τNext) / 2)
        have hy_lt : y < uPos T (P (2 * k)).τNext :=
          max_lt hgt1 (by linarith)
        have hy_in : y ∈ T.explored (P (2 * k)).τNext :=
          Ico_subset_explored_pos T ⟨le_max_left _ _, hy_lt⟩
        rw [VariableSpeedTrajectory.mem_explored_iff] at hy_in
        obtain ⟨s, _, hs0, hst, hspos⟩ := hy_in
        obtain ⟨j, hj, hsmem⟩ := hcover (2 * k) s hs0 hst
        have hj_le : y ≤ Dpos j := by rw [← hspos]; exact hmPos_max j s hsmem
        have hj_to_d : ∃ r ≤ k, Dpos j ≤ d r := by
          by_cases hj0 : j = 0
          · exact ⟨0, Nat.zero_le k, by simp [d, hj0]⟩
          · refine ⟨(j + 1) / 2, by omega, ?_⟩
            have hr_ne : (j + 1) / 2 ≠ 0 := by omega
            simp only [d, hr_ne, ↓reduceIte]
            rcases Nat.even_or_odd j with ⟨q, hq⟩ | ⟨q, hq⟩
            · have h1 : 2 * ((j + 1) / 2) = j := by omega
              have hnn := hDpos_nn (2 * ((j + 1) / 2) - 1)
              rw [h1] at hnn ⊢; linarith
            · have h1 : 2 * ((j + 1) / 2) - 1 = j := by omega
              have hnn := hDpos_nn (2 * ((j + 1) / 2))
              rw [h1]; linarith
        obtain ⟨r, hrk, hrd⟩ := hj_to_d
        have hd_le : d r ≤ d rStar := hrStar_max r (Finset.mem_range.mpr (by omega))
        have hy_gt : d rStar < y := lt_of_lt_of_le (by linarith) (le_max_right _ _)
        linarith
    have hsum_d : ∀ m' : ℕ,
        ∑ r ∈ Finset.range (m' + 1), d r = ∑ j ∈ Finset.range (2 * m' + 1), Dpos j := by
      intro m'
      induction m' with
      | zero => simp [d]
      | succ m' ihm =>
        have h1 : 2 * (m' + 1) + 1 = 2 * m' + 1 + 1 + 1 := by omega
        rw [Finset.sum_range_succ d, ihm, h1,
          Finset.sum_range_succ Dpos (2 * m' + 1 + 1),
          Finset.sum_range_succ Dpos (2 * m' + 1)]
        have hne : m' + 1 ≠ 0 := by omega
        have hd_eq : d (m' + 1) = Dpos (2 * m' + 1) + Dpos (2 * m' + 1 + 1) := by
          simp only [d, hne, ↓reduceIte]
          rfl
        rw [hd_eq]
        ring
    have hsum_a : ∑ r ∈ Finset.range (m + 1), u (2 * r) - 1 ≤ ∑ r ∈ Finset.range (m + 1), a r := by
      rw [Finset.sum_range_succ' (fun r ↦ u (2 * r)), Finset.sum_range_succ' a]
      have hcongr : ∑ r ∈ Finset.range m, a (r + 1) = ∑ r ∈ Finset.range m, u (2 * (r + 1)) := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp [a]
      rw [hcongr]
      dsimp only [a]
      split_ifs with h0
      · have hu0 : u (2 * 0) = 1 := by
          have hev0 : Even 0 := ⟨0, rfl⟩
          simp only [mul_zero, u, hev0, ↓reduceIte, h0.2]
        rw [hu0]
        linarith
      · linarith
    have hmain := sum_ge_of_step_and_prefix_max m a d hstep hmax
    linarith [hsum_d m]
  have hneg_sum_ge : ∀ m : ℕ,
      ∑ r ∈ Finset.range (m + 1), u (2 * r + 1) ≤
        ∑ j ∈ Finset.range (2 * m + 2), Dneg j := by
    intro m
    let a : ℕ → ℝ := fun r ↦ u (2 * r + 1)
    let d : ℕ → ℝ := fun r ↦ Dneg (2 * r) + Dneg (2 * r + 1)
    have hstep : ∀ r : ℕ, 1 ≤ r → r ≤ m → a (r - 1) ≤ d r := by
      intro r hr1 _
      have hbet := phaseSeq_tHit_between hcr (2 * r)
      have hmem : (P (2 * r)).tHit ∈ Set.Icc (P (2 * r + 1)).τ (P (2 * r + 1)).τNext := by
        rw [hτ_succ]
        exact ⟨le_of_lt hbet.1, le_of_lt hbet.2.1⟩
      have hev : Even (2 * r) := even_two_mul r
      have hPev := (P (2 * r)).hodd_even
      simp only [hev, ↓reduceIte] at hPev
      have hmin := hmNeg_min (2 * r + 1) _ hmem
      have hge_hit : uNeg T (P (2 * r)).τ ≤ Dneg (2 * r + 1) := by
        dsimp only [Dneg]; linarith [hPev.1]
      have heq_prev : (P (2 * r)).τ = (P (2 * (r - 1) + 1)).τNext := by
        have : 2 * r = (2 * (r - 1) + 1) + 1 := by omega
        rw [this, hτ_succ]
      rw [heq_prev] at hge_hit
      have hodd : ¬ Even (2 * (r - 1) + 1) := Nat.not_even_two_mul_add_one _
      simp only [a, u, hodd, ↓reduceIte, d]
      linarith [hDneg_nn (2 * r)]
    have hmax : ∀ k : ℕ, k ≤ m → ∃ r ≤ k, a k ≤ d r := by
      intro k _
      have hodd : ¬ Even (2 * k + 1) := Nat.not_even_two_mul_add_one k
      have hgt1 : 1 < uNeg T (P (2 * k + 1)).τNext := huNeg_gt_one k
      simp only [a, u, hodd, ↓reduceIte]
      by_contra hnot
      push Not at hnot
      have hne_fin : (Finset.range (k + 1)).Nonempty :=
        ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ k)⟩
      obtain ⟨rStar, hrStar_mem, hrStar_max⟩ :=
        Finset.exists_max_image (Finset.range (k + 1)) d hne_fin
      have hrStar_le : rStar ≤ k := by rw [Finset.mem_range] at hrStar_mem; omega
      have hlt_all : d rStar < uNeg T (P (2 * k + 1)).τNext := hnot rStar hrStar_le
      let y : ℝ := max 1 ((d rStar + uNeg T (P (2 * k + 1)).τNext) / 2)
      have hy1 : 1 ≤ y := le_max_left _ _
      have hy_lt : y < uNeg T (P (2 * k + 1)).τNext := max_lt hgt1 (by linarith)
      have hy_in : -y ∈ T.explored (P (2 * k + 1)).τNext :=
        Ioc_subset_explored_neg T ⟨by linarith, by linarith⟩
      rw [VariableSpeedTrajectory.mem_explored_iff] at hy_in
      obtain ⟨s, _, hs0, hst, hspos⟩ := hy_in
      obtain ⟨j, hj, hsmem⟩ := hcover (2 * k + 1) s hs0 hst
      have hj_le : y ≤ Dneg j := by
        have hmin := hmNeg_min j s hsmem
        dsimp only [Dneg]
        linarith
      have hj_to_d : ∃ r ≤ k, Dneg j ≤ d r := by
        refine ⟨j / 2, by omega, ?_⟩
        dsimp only [d]
        rcases Nat.even_or_odd j with ⟨q, hq⟩ | ⟨q, hq⟩
        · have h1 : 2 * (j / 2) = j := by omega
          have hnn := hDneg_nn (2 * (j / 2) + 1)
          rw [h1] at hnn ⊢
          linarith
        · have h1 : 2 * (j / 2) + 1 = j := by omega
          have hnn := hDneg_nn (2 * (j / 2))
          rw [h1]
          linarith
      obtain ⟨r, hrk, hrd⟩ := hj_to_d
      have hd_le : d r ≤ d rStar := hrStar_max r (Finset.mem_range.mpr (by omega))
      have hy_gt : d rStar < y := lt_of_lt_of_le (by linarith) (le_max_right _ _)
      linarith
    have hsum_d : ∀ m' : ℕ,
        ∑ r ∈ Finset.range (m' + 1), d r = ∑ j ∈ Finset.range (2 * m' + 2), Dneg j := by
      intro m'
      induction m' with
      | zero =>
        simp only [zero_add, mul_zero, Finset.sum_range_succ, Finset.sum_range_zero, d]
      | succ m' ihm =>
        have h1 : 2 * (m' + 1) + 2 = 2 * m' + 2 + 1 + 1 := by omega
        rw [Finset.sum_range_succ d, ihm, h1,
          Finset.sum_range_succ Dneg (2 * m' + 2 + 1),
          Finset.sum_range_succ Dneg (2 * m' + 2)]
        have hd_eq : d (m' + 1) = Dneg (2 * m' + 2) + Dneg (2 * m' + 2 + 1) := rfl
        rw [hd_eq]
        ring
    rw [← hsum_d m]
    exact sum_ge_of_step_and_prefix_max m a d hstep hmax
  -- Combine even and odd sums for every `k ≥ 1`.
  have hall_sum_ge : ∀ k : ℕ, 1 ≤ k →
      ∑ j ∈ Finset.range (k + 1), u j - 1 ≤
        ∑ j ∈ Finset.range (k + 1), (Dpos j + Dneg j) := by
    intro k hk
    rw [Finset.sum_add_distrib]
    rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hk2 : k = 2 * m := by omega
      have hm1 : 1 ≤ m := by omega
      subst hk2
      have hpos := hpos_sum_ge m
      have hneg := hneg_sum_ge (m - 1)
      have hlen : 2 * (m - 1) + 2 = 2 * m := by omega
      rw [hlen] at hneg
      have hneg_ext : ∑ j ∈ Finset.range (2 * m), Dneg j ≤
          ∑ j ∈ Finset.range (2 * m + 1), Dneg j := by
        rw [Finset.sum_range_succ Dneg (2 * m)]; linarith [hDneg_nn (2 * m)]
      have hsplit : ∀ m' : ℕ, ∑ j ∈ Finset.range (2 * m' + 1), u j =
          (∑ r ∈ Finset.range (m' + 1), u (2 * r)) +
            ∑ r ∈ Finset.range m', u (2 * r + 1) := by
        intro m'
        induction m' with
        | zero => simp
        | succ m' ihm =>
          have h1 : 2 * (m' + 1) + 1 = (2 * m' + 1) + 1 + 1 := by omega
          rw [h1, Finset.sum_range_succ u (2 * m' + 1 + 1), Finset.sum_range_succ u (2 * m' + 1),
            ihm, Finset.sum_range_succ (fun r ↦ u (2 * r)) (m' + 1),
            Finset.sum_range_succ (fun r ↦ u (2 * r + 1)) m']
          have heq1 : 2 * m' + 1 + 1 = 2 * (m' + 1) := by omega
          rw [heq1]; ring
      have hsplit_m := hsplit m
      have hlen2 : m - 1 + 1 = m := by omega
      rw [hlen2] at hneg
      linarith
    · have hk2 : k = 2 * m + 1 := by omega
      subst hk2
      have hpos := hpos_sum_ge m
      have hneg := hneg_sum_ge m
      have hpos_ext : ∑ j ∈ Finset.range (2 * m + 1), Dpos j ≤
          ∑ j ∈ Finset.range (2 * m + 2), Dpos j := by
        rw [Finset.sum_range_succ Dpos (2 * m + 1)]; linarith [hDpos_nn (2 * m + 1)]
      have hsplit : ∀ m' : ℕ, ∑ j ∈ Finset.range (2 * m' + 2), u j =
          (∑ r ∈ Finset.range (m' + 1), u (2 * r)) +
            ∑ r ∈ Finset.range (m' + 1), u (2 * r + 1) := by
        intro m'
        induction m' with
        | zero =>
          simp only [mul_zero, zero_add, Finset.sum_range_succ, Finset.sum_range_zero]
        | succ m' ihm =>
          have h1 : 2 * (m' + 1) + 2 = (2 * m' + 2) + 1 + 1 := by omega
          rw [h1, Finset.sum_range_succ u (2 * m' + 2 + 1), Finset.sum_range_succ u (2 * m' + 2),
            ihm, Finset.sum_range_succ (fun r ↦ u (2 * r)) (m' + 1),
            Finset.sum_range_succ (fun r ↦ u (2 * r + 1)) (m' + 1)]
          have heq1 : 2 * m' + 2 = 2 * (m' + 1) := by omega
          rw [heq1]; ring
      have hsplit_m := hsplit m
      linarith
  -- Step E: Adversary inequality at `(P k).τNext` for every `k ≥ 1`:
  -- `C * u (k - 1) ≥ 2 * ∑_{j ≤ k} u j + (1 / v) * u (k - 1) + ((1 - v) / v) * u k - 2 / v`.
  have hadv : ∀ k : ℕ, 1 ≤ k →
      (1 + 1 / v) * u k + 2 * ∑ j ∈ Finset.range (k - 1), u j ≤
        (C - (2 + 1 / v)) * u (k - 1) + 2 / v := by
    intro k hk
    have hτk0 : 0 ≤ (P k).τNext := le_trans (P k).hτ0 (P k).hτ_le
    have hcoef : 0 ≤ (1 - v) / v := div_nonneg (by linarith) (le_of_lt hv0)
    have hcum := hcum_cost k
    have hsum := hall_sum_ge k hk
    -- Identify the two frontiers at `(P k).τNext`: `{u k, u (k - 1)}`.
    have hfrontiers : (uPos T (P k).τNext = u k ∧ uNeg T (P k).τNext = u (k - 1)) ∨
        (uNeg T (P k).τNext = u k ∧ uPos T (P k).τNext = u (k - 1)) := by
      have hopp := hu_opp k
      have hprev_τ : (P k).τ = (P (k - 1)).τNext := by
        have : k = (k - 1) + 1 := by omega
        conv_lhs => rw [this, hτ_succ]
      by_cases hev : Even k
      · left
        have hodd_prev : ¬ Even (k - 1) := by
          have : k = (k - 1) + 1 := by omega
          rw [this, Nat.even_add_one] at hev
          exact hev
        simp only [hev, ↓reduceIte] at hopp
        refine ⟨by simp [u, hev], ?_⟩
        simp only [u, hodd_prev, ↓reduceIte]
        rw [hopp, hprev_τ]
      · right
        have hev_prev : Even (k - 1) := by
          have : k = (k - 1) + 1 := by omega
          rw [this, Nat.even_add_one] at hev
          exact not_not.mp hev
        simp only [hev, ↓reduceIte] at hopp
        refine ⟨by simp [u, hev], ?_⟩
        simp only [u, hev_prev, ↓reduceIte]
        rw [hopp, hprev_τ]
    -- Show for every `ε > 0`, `C * (u (k - 1) + ε) ≥ (P k).τNext + u (k - 1)`.
    have hcr' := (VariableSpeedTrajectory.hasCompetitiveRatio_iff T C).mp hcr
    have hC_ge : (P k).τNext + u (k - 1) ≤ C * u (k - 1) := by
      have hC_nn : 0 ≤ C := by
        obtain ⟨t, ht0, _, hle⟩ := hcr' 1 (by norm_num)
        simp only [abs_one, mul_one] at hle
        linarith
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let δ : ℝ := ε / (C + 1)
      have hδpos : 0 < δ := div_pos hε (by linarith)
      have hstep_target : ∃ t ≥ 0, (P k).τNext + u (k - 1) ≤ t ∧ t ≤ C * (u (k - 1) + δ) := by
        rcases hfrontiers with ⟨_, hN_eq⟩ | ⟨_, hP_eq⟩
        · obtain ⟨y, hy_ge, hy_lt, hy_not⟩ := exists_unexplored_near_uNeg T hτk0 hδpos
          rw [hN_eq] at hy_ge hy_lt
          have hy1 : 1 ≤ |-y| := by
            rw [abs_neg, abs_of_nonneg (by linarith [hu_ge1 (k - 1)])]
            linarith [hu_ge1 (k - 1)]
          obtain ⟨t, ht0, hmem, htle⟩ := hcr' (-y) hy1
          rw [VariableSpeedTrajectory.mem_explored_iff] at hmem
          obtain ⟨s, hs_slow, hs0, hst, hspos⟩ := hmem
          have hs_gt : (P k).τNext < s := by
            by_contra hle
            exact hy_not ((VariableSpeedTrajectory.mem_explored_iff T (P k).τNext _).mpr
              ⟨s, hs_slow, hs0, not_lt.mp hle, hspos⟩)
          have hdisp := abs_pos_sub_le_sub T hτk0 (le_of_lt hs_gt)
          rw [(P k).hpos_τNext, sub_zero, hspos, abs_neg,
            abs_of_nonneg (by linarith [hu_ge1 (k - 1)])] at hdisp
          rw [abs_neg, abs_of_nonneg (by linarith [hu_ge1 (k - 1)])] at htle
          exact ⟨t, ht0, by linarith,
            le_trans htle (mul_le_mul_of_nonneg_left (le_of_lt hy_lt) hC_nn)⟩
        · obtain ⟨y, hy_ge, hy_lt, hy_not⟩ := exists_unexplored_near_uPos T hτk0 hδpos
          rw [hP_eq] at hy_ge hy_lt
          have hy1 : 1 ≤ |y| := by
            rw [abs_of_nonneg (by linarith [hu_ge1 (k - 1)])]
            linarith [hu_ge1 (k - 1)]
          obtain ⟨t, ht0, hmem, htle⟩ := hcr' y hy1
          rw [VariableSpeedTrajectory.mem_explored_iff] at hmem
          obtain ⟨s, hs_slow, hs0, hst, hspos⟩ := hmem
          have hs_gt : (P k).τNext < s := by
            by_contra hle
            exact hy_not ((VariableSpeedTrajectory.mem_explored_iff T (P k).τNext _).mpr
              ⟨s, hs_slow, hs0, not_lt.mp hle, hspos⟩)
          have hdisp := abs_pos_sub_le_sub T hτk0 (le_of_lt hs_gt)
          rw [(P k).hpos_τNext, sub_zero, hspos,
            abs_of_nonneg (by linarith [hu_ge1 (k - 1)])] at hdisp
          rw [abs_of_nonneg (by linarith [hu_ge1 (k - 1)])] at htle
          exact ⟨t, ht0, by linarith,
            le_trans htle (mul_le_mul_of_nonneg_left (le_of_lt hy_lt) hC_nn)⟩
      obtain ⟨t, _, ht1, ht2⟩ := hstep_target
      have hCδ : C * δ ≤ ε := by
        dsimp only [δ]
        rw [mul_div_assoc', div_le_iff₀ (by linarith)]
        nlinarith
      linarith
    -- Combine `hC_ge`, `hcum`, `hsum`, and `frontiers_le_volume_explored`.
    have hvol := frontiers_le_volume_explored T hτk0
    have hvol_u : (u k - 1) + (u (k - 1) - 1) ≤ (volume (T.explored (P k).τNext)).toReal := by
      rcases hfrontiers with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at hvol <;> linarith
    have hvol_mul := mul_le_mul_of_nonneg_left hvol_u hcoef
    have hsum_split : ∑ j ∈ Finset.range (k + 1), u j =
        (∑ j ∈ Finset.range (k - 1), u j) + u (k - 1) + u k := by
      have hk1 : k + 1 = (k - 1) + 1 + 1 := by omega
      rw [hk1, Finset.sum_range_succ, Finset.sum_range_succ]
      have : k - 1 + 1 = k := by omega
      rw [this]
    have hvne : v ≠ 0 := ne_of_gt hv0
    have halg1 : ((1 - v) / v) * ((u k - 1) + (u (k - 1) - 1)) =
        (1 / v - 1) * u k + (1 / v - 1) * u (k - 1) - 2 / v + 2 := by
      field_simp [hvne]; ring
    linarith
  -- Step F: `u k → ∞` as `k → ∞` (since `tHit k ≥ 2 * k` forces `(P k).τNext → ∞`).
  have htHit_grow : ∀ k : ℕ, 2 * (k : ℝ) ≤ (P k).tHit := by
    intro k
    induction k with
    | zero =>
      have : (0 : ℝ) ≤ (P 0).tHit :=
        le_trans (P 0).hτ0 (le_trans (P 0).hτ_le (le_of_lt (P 0).hτNext_lt))
      simpa using this
    | succ k ih =>
      have hbet := phaseSeq_tHit_between hcr k
      push_cast
      linarith
  have hu_unbounded : ∀ M : ℝ, ∃ N : ℕ, ∀ k ≥ N, M ≤ u k := by
    intro M
    -- Pick time `T_M` where both `uPos` and `uNeg` are `≥ M`.
    obtain ⟨t1, ht10, hM1⟩ := uPos_unbounded_of_cr hcr M
    obtain ⟨t2, ht20, hM2⟩ := uNeg_unbounded_of_cr hcr M
    let T_M := max t1 t2
    obtain ⟨N0, hN0⟩ := exists_nat_gt (T_M / 2)
    refine ⟨N0 + 2, fun k hk ↦ ?_⟩
    have hτ_gt : T_M < (P k).τNext := by
      have hbet := phaseSeq_tHit_between hcr (k - 1)
      have hidx : k - 1 + 1 = k := by omega
      have h1 : (P (k - 1)).tHit < (P k).τNext := by rw [← hidx]; exact hbet.2.1
      have h2 := htHit_grow (k - 1)
      have hN0_mul : T_M < 2 * (N0 : ℝ) := by linarith
      have hk_cast : (N0 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N0 ≤ k - 1)
      linarith
    dsimp only [u]
    split_ifs
    · exact le_trans hM1 (uPos_mono T ht10 (le_trans (le_max_left _ _) (le_of_lt hτ_gt)))
    · exact le_trans hM2 (uNeg_mono T ht20 (le_trans (le_max_right _ _) (le_of_lt hτ_gt)))
  -- Step G: conclude `3 + 2 * √(2 + 2 / v) + 2 / v ≤ C` via `no_pos_seq_of_lt_opt`.
  by_contra hlt
  have hC_lt : C < 3 + 2 * Real.sqrt (2 + 2 / v) + 2 / v := lt_of_not_ge hlt
  let C' : ℝ := (C + (3 + 2 * Real.sqrt (2 + 2 / v) + 2 / v)) / 2
  have hε : 0 < C' - C := by dsimp only [C']; linarith
  have hC'_lt : C' < 3 + 2 * Real.sqrt (2 + 2 / v) + 2 / v := by dsimp only [C']; linarith
  let α : ℝ := 1 + 1 / v
  have hα : 1 < α := by
    have hinv : 0 < 1 / v := by positivity
    dsimp only [α]
    linarith
  let lam' : ℝ := C' - (2 + 1 / v)
  have hlam'_lt : lam' < α + 2 * Real.sqrt (2 * α) := by
    have hrad : 2 * α = 2 + 2 / v := by dsimp only [α]; ring
    dsimp only [lam', α]
    rw [hrad]
    linarith
  obtain ⟨N, hN⟩ := hu_unbounded ((2 / v) / (C' - C))
  let w : ℕ → ℝ := fun n ↦ u (N + n)
  have hw_pos : ∀ n, 0 < w n := fun n ↦ lt_of_lt_of_le zero_lt_one (hu_ge1 (N + n))
  have hw_rec : ∀ n ≥ 2, α * w n + 2 * ∑ j ∈ Finset.range (n - 1), w j ≤ lam' * w (n - 1) := by
    intro n hn
    have hk := hadv (N + n) (by omega)
    have hsub1 : N + n - 1 = N + (n - 1) := by omega
    rw [hsub1] at hk
    have hM_le : (2 / v) / (C' - C) ≤ u (N + (n - 1)) := hN (N + (n - 1)) (by omega)
    have hK_le : 2 / v ≤ (C' - C) * u (N + (n - 1)) := by
      linarith [(div_le_iff₀ hε).mp hM_le]
    have hsum_sub : ∑ j ∈ Finset.range (n - 1), w j ≤
        ∑ j ∈ Finset.range (N + (n - 1)), u j := by
      have hshift : ∑ j ∈ Finset.range (n - 1), u (N + j) =
          (∑ j ∈ Finset.range (N + (n - 1)), u j) - ∑ j ∈ Finset.range N, u j := by
        rw [Finset.sum_range_add, add_sub_cancel_left]
      have hnn : 0 ≤ ∑ j ∈ Finset.range N, u j :=
        Finset.sum_nonneg fun j _ ↦ le_trans zero_le_one (hu_ge1 j)
      dsimp only [w]
      linarith
    dsimp only [w, α, lam'] at hk ⊢
    linarith
  exact no_pos_seq_of_lt_opt hα hlam'_lt w hw_pos hw_rec

/-- **Optimality of Algorithm 2 (Theorems 2 & 3 combined)**: for `p = 0` and `0 < v ≤ 1`,
`3 + 2 * √(2 + 2 / v) + 2 / v` is the exact minimum (`IsLeast`) competitive ratio achievable by
any deterministic continuous-time variable-speed search trajectory. -/
public theorem slow_optimal_competitiveRatio {v : ℝ} (hv0 : 0 < v) (hv1 : v ≤ 1) :
    IsLeast { C : ℝ | ∃ T : VariableSpeedTrajectory v, T.HasCompetitiveRatio C }
      (3 + 2 * Real.sqrt (2 + 2 / v) + 2 / v) :=
  ⟨⟨slowAlgorithmTrajectory hv0 hv1, slowAlgorithmTrajectory_hasCompetitiveRatio hv0 hv1⟩,
    fun _ ⟨T, hT⟩ ↦ slow_lower_bound hv0 hv1 T hT⟩

/-- Direct lower-bound corollary of Theorem 3 for any unbounded `SearchSchedule` in the `p = 0`
model: if every target `|y| ≥ 1` is passed by some slow leg of `S` by time `C * |y|`, then
`3 + 2 * √(2 + 2 / v) + 2 / v ≤ C`. -/
public theorem slow_lower_bound_schedule {v C : ℝ} (hv0 : 0 < v) (hv1 : v ≤ 1)
    (S : SearchSchedule) (hunb : ∀ t : ℝ, ∃ k : ℕ, t ≤ legStartTime v S k)
    (hcr : ∀ y : ℝ, 1 ≤ |y| → ∃ k : ℕ, (S.leg k).mode = .slow ∧
      passesLeg (S.leg k) y ∧ hitTime v S y k ≤ C * |y|) :
    3 + 2 * Real.sqrt (2 + 2 / v) + 2 / v ≤ C := by
  refine slow_lower_bound hv0 hv1 (scheduleToTrajectory hv0 hv1 S hunb) ?_
  rw [VariableSpeedTrajectory.hasCompetitiveRatio_iff]
  intro y hy
  obtain ⟨k, hmode, hpass, hle⟩ := hcr y hy
  exact ⟨hitTime v S y k, hitTime_nonneg hv0 S y k,
    scheduleToTrajectory_detected_of_slow hv0 hv1 hunb hmode hpass, hle⟩

end

end Papers.arxiv_2505_09429

