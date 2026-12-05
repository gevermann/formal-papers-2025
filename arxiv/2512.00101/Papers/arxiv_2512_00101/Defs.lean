module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chijul B. Tripathy, "The Bottleneck
   Birthday Problem", arXiv:2512.00101 (v2), https://arxiv.org/abs/2512.00101. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.BoundedWeakComposition
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Independence.Basic

import PaperLib.Combinatorics.Enumerative.BoundedCompositionFormula
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# The Bottleneck Birthday Problem: Core Model, Multinomial Formula, and Threshold $n_{\max}$

This module formalizes Section 1 and Section 2 of Chijul B. Tripathy,
*The Bottleneck Birthday Problem* (`arXiv:2512.00101` v2):

- Uniform birthday configurations `BirthdayConfig m n` (`Fin n → Fin m`), uniform probability
  measure `birthdayMeasure m n` (`isProbabilityMeasure_birthdayMeasure`,
  `birthdayMeasure_singleton`), marginal single-person day probability `1 / m`
  (`birthdayMeasure_personDay`), and mutual independence of individual birthday coordinates
  (`iIndepFun_eval_birthdayMeasure`).
- Day occupancy random variables `dayOccupancy ω j` ($X_j$), maximum load `maxDayOccupancy ω`,
  the bottleneck event `RespectsBottleneck r ω` ($\max_j X_j \le r$), valid configuration set
  `bottleneckConfigs m n r`, count `configCount m n r`, and probability `bbpProb m n r`.
- Complementary relation at $r = 1$ to the classic birthday collision probability
  (`birthdayMeasure_classicCollision`, `classicBirthdayCollisionProb_eq_one_sub`).
- Exact last-day fiber-splitting equivalence `splitLastDayEquiv`, single-day binomial occupancy
  distribution, and Equation (2) multinomial representation `bbpProb_eq_multinomial_sum` using
  canonical `PaperLib` composition carriers `boundedCompositions` and `weakCompositions`
  together with the stars-and-bars bound $\binom{n + m - 1}{m - 1}$.
- Antitonicity of `bbpProb m n r` in $n$, monotonicity in $r$, and Equation (1) threshold
  `nMax m r γ` with `IsGreatest`, binary-search order equivalence `le_nMax_iff`, boundary
  evaluation `nMax_one_eq`, and unboundedness at $\gamma = 0$ (`not_bddAbove_feasiblePeople_zero`).
-/

public section

namespace Papers.arxiv_2512_00101

open scoped BigOperators ENNReal

/-- Uniform sample space of birthday assignments of `n` people across `m` days of a year. -/
abbrev BirthdayConfig (m n : ℕ) : Type := Fin n → Fin m

theorem card_birthdayConfig (m n : ℕ) : Fintype.card (BirthdayConfig m n) = m ^ n := by
  simp

/-- Uniform probability measure on `BirthdayConfig m n` (`Measure.uniformOfFinset Finset.univ`). -/
noncomputable def birthdayMeasure (m n : ℕ) : MeasureTheory.Measure (BirthdayConfig m n) :=
  MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset (BirthdayConfig m n))

theorem birthdayMeasure_def (m n : ℕ) :
    birthdayMeasure m n =
      MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset (BirthdayConfig m n)) := by
  rfl

/-- Number of people $X_j(\omega)$ whose birthday is incident on day `j` under assignment `ω`. -/
def dayOccupancy {m n : ℕ} (ω : BirthdayConfig m n) (j : Fin m) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => ω i = j)).card

theorem dayOccupancy_eq_card_filter {m n : ℕ} (ω : BirthdayConfig m n) (j : Fin m) :
    dayOccupancy ω j = (Finset.univ.filter (fun i : Fin n => ω i = j)).card := by
  rfl

@[simp]
theorem dayOccupancy_zero_people {m : ℕ} (ω : BirthdayConfig m 0) (j : Fin m) :
    dayOccupancy ω j = 0 := by
  simp [dayOccupancy]

/-- Total occupancy across all `m` days equals `n` ($\sum_{i=1}^m X_i = n$, Section 2, Eq. 1). -/
@[simp]
theorem sum_dayOccupancy_eq {m n : ℕ} (ω : BirthdayConfig m n) :
    ∑ j : Fin m, dayOccupancy ω j = n := by
  have hcard :
      (Finset.univ : Finset (Fin n)).card =
        ∑ j ∈ (Finset.univ : Finset (Fin m)),
          (Finset.univ.filter (fun i : Fin n => ω i = j)).card :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
  simpa [dayOccupancy] using hcard.symm

theorem dayOccupancy_le_people {m n : ℕ} (ω : BirthdayConfig m n) (j : Fin m) :
    dayOccupancy ω j ≤ n := by
  simpa [dayOccupancy] using
    Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i => ω i = j)

theorem dayOccupancy_comp_equiv {m n₁ n₂ : ℕ} (ω : BirthdayConfig m n₂) (e : Fin n₁ ≃ Fin n₂)
    (j : Fin m) : dayOccupancy (ω ∘ e) j = dayOccupancy ω j := by
  unfold dayOccupancy
  refine Finset.card_bij (fun i _ => e i) ?_ ?_ ?_
  · intro i hi
    simpa using hi
  · intro i₁ _ i₂ _ h
    exact e.injective h
  · intro i hi
    refine ⟨e.symm i, ?_, e.apply_symm_apply i⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
      Equiv.apply_symm_apply] at hi ⊢
    exact hi

theorem dayOccupancy_postcomp_equiv {m₁ m₂ n : ℕ} (σ : Fin m₁ ≃ Fin m₂) (ω : BirthdayConfig m₁ n)
    (j : Fin m₁) : dayOccupancy (σ ∘ ω) (σ j) = dayOccupancy ω j := by
  unfold dayOccupancy
  congr 1
  ext i
  simp [σ.injective.eq_iff]

/-- Maximum number of birthdays $\max_{1 \le j \le m} X_j(\omega)$ incident on any day. -/
def maxDayOccupancy {m n : ℕ} (ω : BirthdayConfig m n) : ℕ :=
  Finset.univ.sup (dayOccupancy ω)

theorem maxDayOccupancy_def {m n : ℕ} (ω : BirthdayConfig m n) :
    maxDayOccupancy ω = Finset.univ.sup (dayOccupancy ω) := by
  rfl

theorem maxDayOccupancy_le_iff {m n r : ℕ} {ω : BirthdayConfig m n} :
    maxDayOccupancy ω ≤ r ↔ ∀ j : Fin m, dayOccupancy ω j ≤ r := by
  simp [maxDayOccupancy]

/-- Bottleneck condition: no day of the year has more than `r` birthdays incident on it. -/
def RespectsBottleneck {m n : ℕ} (r : ℕ) (ω : BirthdayConfig m n) : Prop :=
  ∀ j : Fin m, dayOccupancy ω j ≤ r

theorem respectsBottleneck_iff {m n r : ℕ} {ω : BirthdayConfig m n} :
    RespectsBottleneck r ω ↔ ∀ j : Fin m, dayOccupancy ω j ≤ r := by
  exact Iff.rfl

instance instDecidablePredRespectsBottleneck {m n r : ℕ} :
    DecidablePred (@RespectsBottleneck m n r) :=
  fun ω => decidable_of_iff (∀ j : Fin m, dayOccupancy ω j ≤ r) respectsBottleneck_iff.symm

theorem respectsBottleneck_iff_maxDayOccupancy_le {m n r : ℕ} {ω : BirthdayConfig m n} :
    RespectsBottleneck r ω ↔ maxDayOccupancy ω ≤ r :=
  maxDayOccupancy_le_iff.symm

theorem respectsBottleneck_postcomp_equiv {m₁ m₂ n r : ℕ} (σ : Fin m₁ ≃ Fin m₂)
    {ω : BirthdayConfig m₁ n} :
    RespectsBottleneck r (σ ∘ ω) ↔ RespectsBottleneck r ω := by
  constructor
  · intro h j
    have hj := h (σ j)
    rwa [dayOccupancy_postcomp_equiv] at hj
  · intro h j'
    obtain ⟨j, rfl⟩ := σ.surjective j'
    rw [dayOccupancy_postcomp_equiv]
    exact h j

/-- Finite set of valid birthday configurations $\langle m, n, r \rangle$ with max load $\le r$. -/
def bottleneckConfigs (m n r : ℕ) : Finset (BirthdayConfig m n) :=
  Finset.univ.filter (RespectsBottleneck r)

theorem bottleneckConfigs_def (m n r : ℕ) :
    bottleneckConfigs m n r = Finset.univ.filter (RespectsBottleneck r) := by
  rfl

@[simp]
theorem mem_bottleneckConfigs {m n r : ℕ} {ω : BirthdayConfig m n} :
    ω ∈ bottleneckConfigs m n r ↔ RespectsBottleneck r ω := by
  simp [bottleneckConfigs]

/-- Number of valid configurations $N = T(m, n, r)$ in which no day exceeds `r` birthdays. -/
def configCount (m n r : ℕ) : ℕ :=
  (bottleneckConfigs m n r).card

theorem configCount_eq_card (m n r : ℕ) :
    configCount m n r = (bottleneckConfigs m n r).card := by
  rfl

/-- Probability $P(m, n, r)$ that a uniform random assignment of `n` birthdays over `m` days
has at most `r` birthdays on every day. -/
noncomputable def bbpProb (m n r : ℕ) : ℝ :=
  (configCount m n r : ℝ) / (m : ℝ) ^ n

theorem bbpProb_eq_div (m n r : ℕ) :
    bbpProb m n r = (configCount m n r : ℝ) / (m : ℝ) ^ n := by
  rfl

theorem configCount_le_pow (m n r : ℕ) : configCount m n r ≤ m ^ n := by
  simpa [configCount, bottleneckConfigs] using
    Finset.card_filter_le (Finset.univ : Finset (BirthdayConfig m n)) (RespectsBottleneck r)

theorem bbpProb_nonneg (m n r : ℕ) : 0 ≤ bbpProb m n r := by
  rw [bbpProb_eq_div]
  positivity

theorem bbpProb_le_one (m n r : ℕ) : bbpProb m n r ≤ 1 := by
  rw [bbpProb_eq_div]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hle : (configCount 0 0 r : ℝ) ≤ ((0 : ℕ) ^ 0 : ℕ) :=
        Nat.cast_le.mpr (configCount_le_pow 0 0 r)
      simpa using hle
    · simp [zero_pow hn.ne']
  · have hpos : (0 : ℝ) < (m : ℝ) ^ n := by positivity
    rw [div_le_one hpos]
    exact_mod_cast configCount_le_pow m n r

/-- For `m ≥ 1`, `birthdayMeasure m n` is a probability measure on `BirthdayConfig m n`. -/
theorem isProbabilityMeasure_birthdayMeasure {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    MeasureTheory.IsProbabilityMeasure (birthdayMeasure m n) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rw [birthdayMeasure_def]
  exact TauCeti.Probability.isProbabilityMeasure_uniformOfFinset_univ

/-- Every birthday assignment `ω : BirthdayConfig m n` has probability `1 / m ^ n`. -/
theorem birthdayMeasure_singleton {m n : ℕ} (hm : 1 ≤ m) (ω : BirthdayConfig m n) :
    birthdayMeasure m n {ω} = ENNReal.ofReal (1 / (m : ℝ) ^ n) := by
  rw [birthdayMeasure_def, MeasureTheory.Measure.uniformOfFinset_apply_singleton_of_mem
    (Finset.mem_univ ω), Finset.card_univ, card_birthdayConfig]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  rw [one_div, ENNReal.ofReal_inv_of_pos (pow_pos hm_pos n),
    ENNReal.ofReal_pow hm_pos.le, ENNReal.ofReal_natCast, Nat.cast_pow]

/-- Equivalence between `birthdayMeasure` of the bottleneck event and `bbpProb m n r`. -/
theorem birthdayMeasure_respectsBottleneck {m n r : ℕ} (hm : 1 ≤ m) :
    birthdayMeasure m n {ω : BirthdayConfig m n | RespectsBottleneck r ω} =
      ENNReal.ofReal (bbpProb m n r) := by
  rw [birthdayMeasure, MeasureTheory.Measure.uniformOfFinset_apply]
  have hcard :
      ∀ (inst : DecidablePred (· ∈ {ω : BirthdayConfig m n | RespectsBottleneck r ω})),
        (@Finset.filter (BirthdayConfig m n) _ inst Finset.univ).card = configCount m n r := by
    intro inst
    rw [configCount_eq_card]
    congr 1
    ext ω
    simp [bottleneckConfigs]
  rw [hcard, Finset.card_univ, card_birthdayConfig, bbpProb_eq_div]
  rw [ENNReal.ofReal_div_of_pos (by positivity)]
  simp [ENNReal.ofReal_natCast]

/-- Marginal probability that person `i`'s birthday falls on day `j` is `1 / m` (Section 2). -/
theorem personDayProb_eq_one_div {m n : ℕ} (hm : 1 ≤ m) (i : Fin n) (j : Fin m) :
    ((Finset.univ.filter (fun ω : BirthdayConfig m n => ω i = j)).card : ℝ) / (m : ℝ) ^ n =
      1 / (m : ℝ) := by
  have hbij :
      (Finset.univ.filter (fun ω : BirthdayConfig m n => ω i = j)).card =
        Fintype.card ({k : Fin n // k ≠ i} → Fin m) := by
    refine Finset.card_bij (fun ω _ k => ω k.1) ?_ ?_ ?_
    · intro _ _
      exact Finset.mem_univ _
    · intro ω₁ hω₁ ω₂ hω₂ hfun
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω₁ hω₂
      funext k
      by_cases hk : k = i
      · subst hk
        exact hω₁.trans hω₂.symm
      · exact congr_fun hfun ⟨k, hk⟩
    · intro g _
      refine ⟨fun k => if hk : k = i then j else g ⟨k, hk⟩, ?_, ?_⟩
      · simp
      · funext ⟨k, hk⟩
        simp [hk]
  have hsub : Fintype.card {k : Fin n // k ≠ i} = n - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  have hn : 1 ≤ n := by
    have hlt := i.isLt
    omega
  rw [hbij, Fintype.card_fun, Fintype.card_fin, hsub]
  push_cast
  have hm_ne : (m : ℝ) ≠ 0 := by positivity
  have hpow : (m : ℝ) ^ n = (m : ℝ) ^ (n - 1) * (m : ℝ) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn]
    rw [pow_succ]
  rw [hpow]
  field_simp

/-- Under `birthdayMeasure m n`, the marginal probability that person `i` falls on day `j` is
`1 / m` (`Section 2`). -/
theorem birthdayMeasure_personDay {m n : ℕ} (hm : 1 ≤ m) (i : Fin n) (j : Fin m) :
    birthdayMeasure m n {ω : BirthdayConfig m n | ω i = j} = ENNReal.ofReal (1 / (m : ℝ)) := by
  rw [birthdayMeasure_def, MeasureTheory.Measure.uniformOfFinset_apply]
  have hcard :
      ∀ (inst : DecidablePred (· ∈ {ω : BirthdayConfig m n | ω i = j})),
        (@Finset.filter (BirthdayConfig m n) _ inst Finset.univ).card =
          (Finset.univ.filter (fun ω : BirthdayConfig m n => ω i = j)).card := by
    intro inst
    congr 1
  rw [hcard, Finset.card_univ, card_birthdayConfig]
  have hprob := personDayProb_eq_one_div hm i j
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  rw [← hprob, ENNReal.ofReal_div_of_pos (pow_pos hm_pos n)]
  simp only [ENNReal.ofReal_natCast, ENNReal.ofReal_pow hm_pos.le, Nat.cast_pow]
  congr 4

private theorem birthdayMeasure_iInter_preimage_eq_prod {m n : ℕ} (hm : 1 ≤ m)
    (S : Finset (Fin n)) (sets : Fin n → Set (Fin m))
    [∀ i, DecidablePred (fun j : Fin m => j ∈ sets i)] :
    birthdayMeasure m n (⋂ i ∈ S, (fun ω : BirthdayConfig m n => ω i) ⁻¹' sets i) =
      ∏ i ∈ S, (((Finset.univ.filter (fun j : Fin m => j ∈ sets i)).card : ℝ≥0∞) /
        (m : ℝ≥0∞)) := by
  let f : Fin n → Finset (Fin m) := fun i =>
    if i ∈ S then Finset.univ.filter (fun j : Fin m => j ∈ sets i) else Finset.univ
  rw [birthdayMeasure_def, MeasureTheory.Measure.uniformOfFinset_apply]
  have hpi :
      ∀ (inst : DecidablePred
          (· ∈ ⋂ i ∈ S, (fun ω : BirthdayConfig m n => ω i) ⁻¹' sets i)),
        (@Finset.filter (BirthdayConfig m n) _ inst Finset.univ) = Fintype.piFinset f := by
    intro inst
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_iInter, Set.mem_preimage,
      Fintype.mem_piFinset, f]
    constructor
    · intro hω i
      by_cases hi : i ∈ S
      · simp only [hi, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hω i hi
      · simp only [hi, ↓reduceIte, Finset.mem_univ]
    · intro hω i hi
      have hωi := hω i
      simp only [hi, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hωi
      exact hωi
  rw [hpi, Fintype.card_piFinset, Finset.card_univ, card_birthdayConfig]
  have hprod_split :
      (∏ i : Fin n, (f i).card) =
        (∏ i ∈ S, (Finset.univ.filter (fun j : Fin m => j ∈ sets i)).card) *
          m ^ (n - S.card) := by
    rw [← Finset.prod_mul_prod_compl S (fun i => (f i).card)]
    congr 1
    · refine Finset.prod_congr rfl fun i hi => ?_
      simp only [f, hi, ↓reduceIte]
    · have hcompl : ∏ i ∈ Sᶜ, (f i).card = ∏ _i ∈ Sᶜ, m := by
        refine Finset.prod_congr rfl fun i hi => ?_
        have hnot : i ∉ S := Finset.mem_compl.mp hi
        simp only [f, hnot, ↓reduceIte, Finset.card_univ, Fintype.card_fin]
      rw [hcompl, Finset.prod_const, Finset.card_compl, Fintype.card_fin]
  have hScard : S.card ≤ n := (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)
  have hm_pow : m ^ n = m ^ S.card * m ^ (n - S.card) := by
    rw [← pow_add, Nat.add_sub_of_le hScard]
  rw [hprod_split, hm_pow]
  push_cast
  have hm_ne : (m : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm_top : (m : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top m
  rw [ENNReal.mul_div_mul_right _ _ (pow_ne_zero _ hm_ne) (ENNReal.pow_ne_top hm_top)]
  rw [div_eq_mul_inv, ENNReal.inv_pow, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [div_eq_mul_inv]

/-- Under `birthdayMeasure m n`, the individual birthday coordinates `ω ↦ ω i` (`i : Fin n`) are
mutually independent (`Section 2`). -/
theorem iIndepFun_eval_birthdayMeasure {m n : ℕ} (hm : 1 ≤ m) :
    ProbabilityTheory.iIndepFun (fun (i : Fin n) (ω : BirthdayConfig m n) => ω i)
      (birthdayMeasure m n) := by
  classical
  rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets _
  rw [birthdayMeasure_iInter_preimage_eq_prod hm S sets]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hsingle := birthdayMeasure_iInter_preimage_eq_prod hm ({i} : Finset (Fin n)) sets
  simpa only [Finset.mem_singleton, Set.iInter_iInter_eq_left, Finset.prod_singleton]
    using hsingle.symm

@[simp]
theorem configCount_zero_people (m r : ℕ) : configCount m 0 r = 1 := by
  have huniv : bottleneckConfigs m 0 r = Finset.univ := by
    ext ω
    simp [bottleneckConfigs, RespectsBottleneck]
  rw [configCount, huniv, Finset.card_univ, card_birthdayConfig, pow_zero]

@[simp]
theorem bbpProb_zero_people (m r : ℕ) : bbpProb m 0 r = 1 := by
  simp [bbpProb]

@[simp]
theorem configCount_zero_days_of_pos {n : ℕ} (hn : 0 < n) (r : ℕ) : configCount 0 n r = 0 := by
  refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr ?_)
  intro ω _
  exact Fin.elim0 (ω ⟨0, hn⟩)

@[simp]
theorem bbpProb_zero_days_of_pos {n : ℕ} (hn : 0 < n) (r : ℕ) : bbpProb 0 n r = 0 := by
  simp [bbpProb, configCount_zero_days_of_pos hn, zero_pow hn.ne']

theorem configCount_one_day (n r : ℕ) :
    configCount 1 n r = if n ≤ r then 1 else 0 := by
  split_ifs with hnr
  · have huniv : bottleneckConfigs 1 n r = Finset.univ := by
      ext ω
      simp only [mem_bottleneckConfigs, RespectsBottleneck, Finset.mem_univ, iff_true]
      intro j
      exact (dayOccupancy_le_people ω j).trans hnr
    rw [configCount, huniv, Finset.card_univ, card_birthdayConfig, one_pow]
  · refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr ?_)
    intro ω hω
    rw [mem_bottleneckConfigs] at hω
    have hsum := sum_dayOccupancy_eq ω
    rw [Fin.sum_univ_one] at hsum
    have h0 := hω 0
    omega

theorem bbpProb_one_day (n r : ℕ) :
    bbpProb 1 n r = if n ≤ r then 1 else 0 := by
  rw [bbpProb_eq_div, configCount_one_day]
  split_ifs with hnr
  · simp
  · simp

theorem configCount_eq_pow_of_le {m n r : ℕ} (hn : n ≤ r) : configCount m n r = m ^ n := by
  have huniv : bottleneckConfigs m n r = Finset.univ := by
    ext ω
    simp only [mem_bottleneckConfigs, RespectsBottleneck, Finset.mem_univ, iff_true]
    intro j
    exact (dayOccupancy_le_people ω j).trans hn
  rw [configCount, huniv, Finset.card_univ, card_birthdayConfig]

theorem bbpProb_eq_one_of_le {m n r : ℕ} (hm : 1 ≤ m) (hn : n ≤ r) : bbpProb m n r = 1 := by
  rw [bbpProb_eq_div, configCount_eq_pow_of_le hn]
  push_cast
  have hm_ne : (m : ℝ) ^ n ≠ 0 := by positivity
  exact div_self hm_ne

/-- Pigeonhole principle: if `n > m * r`, no valid configuration exists (`Section 3.5`). -/
theorem configCount_eq_zero_of_gt_mul {m n r : ℕ} (h : m * r < n) : configCount m n r = 0 := by
  refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr ?_)
  intro ω hω
  rw [mem_bottleneckConfigs] at hω
  have hsum : n ≤ ∑ _j : Fin m, r := by
    rw [← sum_dayOccupancy_eq ω]
    exact Finset.sum_le_sum (fun j _ => hω j)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  omega

theorem bbpProb_eq_zero_of_gt_mul {m n r : ℕ} (h : m * r < n) : bbpProb m n r = 0 := by
  simp [bbpProb_eq_div, configCount_eq_zero_of_gt_mul h]

/-! ### Complementary Relation to the Classic Birthday Problem ($r = 1$) -/

theorem respectsBottleneck_one_iff_injective {m n : ℕ} {ω : BirthdayConfig m n} :
    RespectsBottleneck 1 ω ↔ Function.Injective ω := by
  constructor
  · intro h i₁ i₂ heq
    have hle := h (ω i₁)
    unfold dayOccupancy at hle
    have hmem₁ : i₁ ∈ Finset.univ.filter (fun i : Fin n => ω i = ω i₁) := by simp
    have hmem₂ : i₂ ∈ Finset.univ.filter (fun i : Fin n => ω i = ω i₁) := by simp [heq]
    exact Finset.card_le_one_iff.mp hle hmem₁ hmem₂
  · intro hinj j
    unfold dayOccupancy
    refine Finset.card_le_one_iff.mpr ?_
    intro i₁ i₂ hi₁ hi₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
    exact hinj (hi₁.trans hi₂.symm)

theorem configCount_cap_one (m n : ℕ) : configCount m n 1 = m.descFactorial n := by
  have hfilter :
      bottleneckConfigs m n 1 =
        Finset.univ.filter (fun ω : BirthdayConfig m n => Function.Injective ω) := by
    ext ω
    simp [bottleneckConfigs, respectsBottleneck_one_iff_injective]
  rw [configCount, hfilter]
  have hcard := Fintype.card_embedding_eq (α := Fin n) (β := Fin m)
  rw [Fintype.card_fin, Fintype.card_fin] at hcard
  rw [← hcard]
  refine Finset.card_bij (fun ω hω => ⟨ω, (Finset.mem_filter.mp hω).2⟩) ?_ ?_ ?_
  · intro _ _
    exact Finset.mem_univ _
  · intro ω₁ _ ω₂ _ h
    exact congr_arg DFunLike.coe h
  · intro e _
    exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.injective⟩, rfl⟩

/-- Probability that at least two of `n` people share a birthday in an `m`-day year. -/
noncomputable def classicBirthdayCollisionProb (m n : ℕ) : ℝ :=
  ((Finset.univ.filter (fun ω : BirthdayConfig m n => ¬ Function.Injective ω)).card : ℝ) /
    (m : ℝ) ^ n

theorem classicBirthdayCollisionProb_def (m n : ℕ) :
    classicBirthdayCollisionProb m n =
      ((Finset.univ.filter (fun ω : BirthdayConfig m n => ¬ Function.Injective ω)).card : ℝ) /
        (m : ℝ) ^ n := by
  rfl

/-- Equivalence between `birthdayMeasure` of the collision event and
`classicBirthdayCollisionProb m n`. -/
theorem birthdayMeasure_classicCollision {m n : ℕ} (hm : 1 ≤ m) :
    birthdayMeasure m n {ω : BirthdayConfig m n | ¬ Function.Injective ω} =
      ENNReal.ofReal (classicBirthdayCollisionProb m n) := by
  rw [birthdayMeasure_def, MeasureTheory.Measure.uniformOfFinset_apply]
  have hcard :
      ∀ (inst : DecidablePred (· ∈ {ω : BirthdayConfig m n | ¬ Function.Injective ω})),
        (@Finset.filter (BirthdayConfig m n) _ inst Finset.univ).card =
          (Finset.univ.filter (fun ω : BirthdayConfig m n => ¬ Function.Injective ω)).card := by
    intro inst
    congr 1
  rw [hcard, Finset.card_univ, card_birthdayConfig, classicBirthdayCollisionProb_def]
  rw [ENNReal.ofReal_div_of_pos (by positivity)]
  simp only [ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ m),
    Nat.cast_pow]
  congr 4

theorem classicBirthdayCollisionProb_eq_one_sub {m n : ℕ} (hm : 1 ≤ m) :
    classicBirthdayCollisionProb m n = 1 - bbpProb m n 1 := by
  rw [classicBirthdayCollisionProb, bbpProb_eq_div, configCount]
  have hcompl :
      (Finset.univ.filter (fun ω : BirthdayConfig m n => ¬ Function.Injective ω)).card +
        (bottleneckConfigs m n 1).card = m ^ n := by
    have hdisj :
        Disjoint
          (Finset.univ.filter (fun ω : BirthdayConfig m n => ¬ Function.Injective ω))
          (bottleneckConfigs m n 1) := by
      rw [Finset.disjoint_left]
      intro ω h₁ h₂
      rw [Finset.mem_filter] at h₁
      rw [mem_bottleneckConfigs, respectsBottleneck_one_iff_injective] at h₂
      exact h₁.2 h₂
    have hunion :
        (Finset.univ.filter (fun ω : BirthdayConfig m n => ¬ Function.Injective ω)) ∪
          (bottleneckConfigs m n 1) = Finset.univ := by
      ext ω
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        mem_bottleneckConfigs, respectsBottleneck_one_iff_injective, iff_true]
      exact (em _).symm
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, card_birthdayConfig]
  have hpow : (m : ℝ) ^ n ≠ 0 := by positivity
  have hreal :
      ((Finset.univ.filter (fun ω : BirthdayConfig m n => ¬ Function.Injective ω)).card : ℝ) =
        (m : ℝ) ^ n - (bottleneckConfigs m n 1).card := by
    have hcast :
        ((Finset.univ.filter (fun ω : BirthdayConfig m n => ¬ Function.Injective ω)).card : ℝ) +
          (bottleneckConfigs m n 1).card = (m : ℝ) ^ n := by
      exact_mod_cast hcompl
    linarith
  rw [hreal, sub_div, div_self hpow]

/-! ### Last-Day Fiber-Splitting Equivalence & Single-Day Binomial Law -/

/-- Canonical order isomorphism identifying `Fin (n - k)` with `Sᶜ` for a `k`-subset `S`. -/
def complOrderIso {n k : ℕ} (S : Finset (Fin n)) (hS : S.card = k) :
    Fin (n - k) ≃o ↥(Sᶜ) :=
  Sᶜ.orderIsoOfFin (by rw [Finset.card_compl, Fintype.card_fin, hS])

/-- Merge a `k`-subset `S` assigned to `Fin.last m` with a configuration `ω'` on the remaining
`n - k` people and first `m` days. -/
def mergeLastDay {m n k : ℕ} (S : Finset (Fin n)) (hS : S.card = k)
    (ω' : BirthdayConfig m (n - k)) : BirthdayConfig (m + 1) n :=
  fun i =>
    if hi : i ∈ S then
      Fin.last m
    else
      (ω' ((complOrderIso S hS).symm ⟨i, Finset.mem_compl.mpr hi⟩)).castSucc

theorem mergeLastDay_ne_last_of_notMem {m n k : ℕ} (S : Finset (Fin n)) (hS : S.card = k)
    (ω' : BirthdayConfig m (n - k)) {i : Fin n} (hi : i ∉ S) :
    mergeLastDay S hS ω' i ≠ Fin.last m := by
  simp [mergeLastDay, hi, Fin.castSucc_ne_last]

@[simp]
theorem filter_mergeLastDay_eq_last {m n k : ℕ} (S : Finset (Fin n)) (hS : S.card = k)
    (ω' : BirthdayConfig m (n - k)) :
    Finset.univ.filter (fun i : Fin n => mergeLastDay S hS ω' i = Fin.last m) = S := by
  ext i
  by_cases hi : i ∈ S
  · simp [mergeLastDay, hi]
  · simp [mergeLastDay, hi, Fin.castSucc_ne_last]

@[simp]
theorem dayOccupancy_mergeLastDay_last {m n k : ℕ} (S : Finset (Fin n)) (hS : S.card = k)
    (ω' : BirthdayConfig m (n - k)) :
    dayOccupancy (mergeLastDay S hS ω') (Fin.last m) = k := by
  rw [dayOccupancy, filter_mergeLastDay_eq_last, hS]

@[simp]
theorem dayOccupancy_mergeLastDay_castSucc {m n k : ℕ} (S : Finset (Fin n)) (hS : S.card = k)
    (ω' : BirthdayConfig m (n - k)) (j : Fin m) :
    dayOccupancy (mergeLastDay S hS ω') j.castSucc = dayOccupancy ω' j := by
  unfold dayOccupancy
  refine Finset.card_bij
    (fun i hi =>
      (complOrderIso S hS).symm
        ⟨i, Finset.mem_compl.mpr (by
          intro hmem
          have heq := (Finset.mem_filter.mp hi).2
          simp only [mergeLastDay, hmem, ↓reduceDIte] at heq
          exact Fin.castSucc_ne_last j heq.symm)⟩)
    ?_ ?_ ?_
  · intro i hi
    have heq := (Finset.mem_filter.mp hi).2
    have hnot : i ∉ S := by
      intro hmem
      simp only [mergeLastDay, hmem, ↓reduceDIte] at heq
      exact Fin.castSucc_ne_last j heq.symm
    simp only [mergeLastDay, hnot, ↓reduceDIte, Fin.castSucc_inj] at heq
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
  · intro i₁ _ i₂ _ h
    have heq := (complOrderIso S hS).symm.injective h
    exact congr_arg Subtype.val heq
  · intro x hx
    let sub := complOrderIso S hS x
    have hnot : sub.1 ∉ S := Finset.mem_compl.mp sub.2
    refine ⟨sub.1, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp only [mergeLastDay, hnot, ↓reduceDIte, Fin.castSucc_inj]
      have hsymm : (complOrderIso S hS).symm ⟨sub.1, Finset.mem_compl.mpr hnot⟩ = x :=
        (complOrderIso S hS).symm_apply_apply x
      rw [hsymm]
      exact (Finset.mem_filter.mp hx).2
    · exact (complOrderIso S hS).symm_apply_apply x

/-- Restrict a configuration `ω` with `S = {i | ω i = Fin.last m}` of size `k` to the remaining
`n - k` people and first `m` days. -/
def restrictFromCompl {m n k : ℕ} (S : Finset (Fin n)) (hS : S.card = k)
    (ω : BirthdayConfig (m + 1) n) (hnot : ∀ i : Fin n, i ∉ S → ω i ≠ Fin.last m) :
    BirthdayConfig m (n - k) :=
  fun x =>
    let sub := complOrderIso S hS x
    (ω sub.1).castPred (hnot sub.1 (Finset.mem_compl.mp sub.2))

theorem restrictFromCompl_congr {m n k : ℕ} {S₁ S₂ : Finset (Fin n)} (hS_eq : S₁ = S₂)
    (hS₁ : S₁.card = k) (hS₂ : S₂.card = k) (ω : BirthdayConfig (m + 1) n)
    (hnot₁ : ∀ i : Fin n, i ∉ S₁ → ω i ≠ Fin.last m)
    (hnot₂ : ∀ i : Fin n, i ∉ S₂ → ω i ≠ Fin.last m) :
    restrictFromCompl S₁ hS₁ ω hnot₁ = restrictFromCompl S₂ hS₂ ω hnot₂ := by
  subst hS_eq
  rfl

theorem mergeLastDay_restrictFromCompl {m n k : ℕ} (ω : BirthdayConfig (m + 1) n)
    (hω : dayOccupancy ω (Fin.last m) = k) :
    let S := Finset.univ.filter (fun i : Fin n => ω i = Fin.last m)
    mergeLastDay S (dayOccupancy_eq_card_filter ω (Fin.last m) ▸ hω)
      (restrictFromCompl S (dayOccupancy_eq_card_filter ω (Fin.last m) ▸ hω) ω
        (fun i hi => by simpa [S] using hi)) = ω := by
  intro S
  funext i
  by_cases hi : i ∈ S
  · have hlast : ω i = Fin.last m := (Finset.mem_filter.mp hi).2
    simp [mergeLastDay, hi, hlast]
  · simp only [mergeLastDay, hi, ↓reduceDIte, restrictFromCompl]
    have happly :
        (complOrderIso S (dayOccupancy_eq_card_filter ω (Fin.last m) ▸ hω)
          ((complOrderIso S (dayOccupancy_eq_card_filter ω (Fin.last m) ▸ hω)).symm
            ⟨i, Finset.mem_compl.mpr hi⟩)).1 = i := by
      rw [(complOrderIso S _).apply_symm_apply]
    have hcast : ∀ (u : ↥(Sᶜ)),
        ((ω u.1).castPred (by
          have hu : u.1 ∉ S := Finset.mem_compl.mp u.2
          simpa [S] using hu)).castSucc = ω u.1 :=
      fun _ => Fin.castSucc_castPred _ _
    rw [hcast]
    exact congr_arg ω happly

theorem restrictFromCompl_mergeLastDay {m n k : ℕ} (S : Finset (Fin n)) (hS : S.card = k)
    (ω' : BirthdayConfig m (n - k)) :
    restrictFromCompl S hS (mergeLastDay S hS ω')
      (fun i hi => by simp [mergeLastDay, hi, Fin.castSucc_ne_last]) = ω' := by
  funext x
  simp only [restrictFromCompl]
  let sub := complOrderIso S hS x
  have hnot : sub.1 ∉ S := Finset.mem_compl.mp sub.2
  have hval : mergeLastDay S hS ω' sub.1 = (ω' x).castSucc := by
    simp only [mergeLastDay, hnot, ↓reduceDIte]
    congr 2
    exact (complOrderIso S hS).symm_apply_apply x
  have hcp : ∀ (y : Fin (m + 1)) (hy : y = (ω' x).castSucc) (hne : y ≠ Fin.last m),
      y.castPred hne = ω' x := by
    intro y hy _
    subst hy
    exact Fin.castPred_castSucc
  exact hcp _ hval _

/-- Exact bijection splitting the fiber of `Fin.last m` of size `k`. -/
def splitLastDayEquiv (m n k : ℕ) :
    {ω : BirthdayConfig (m + 1) n // dayOccupancy ω (Fin.last m) = k} ≃
      {S : Finset (Fin n) // S.card = k} × BirthdayConfig m (n - k) where
  toFun := fun ⟨ω, hω⟩ =>
    let S := Finset.univ.filter (fun i : Fin n => ω i = Fin.last m)
    (⟨S, hω⟩, restrictFromCompl S hω ω (fun i hi => by simpa [S] using hi))
  invFun := fun ⟨⟨S, hS⟩, ω'⟩ =>
    ⟨mergeLastDay S hS ω', dayOccupancy_mergeLastDay_last S hS ω'⟩
  left_inv := fun ⟨ω, hω⟩ => Subtype.ext (mergeLastDay_restrictFromCompl ω hω)
  right_inv := fun ⟨⟨S, hS⟩, ω'⟩ => by
    dsimp only
    let S' := Finset.univ.filter (fun i : Fin n => mergeLastDay S hS ω' i = Fin.last m)
    have hfilter : S' = S := filter_mergeLastDay_eq_last S hS ω'
    refine Prod.ext (Subtype.ext hfilter) ?_
    have hcongr :
        restrictFromCompl S' (dayOccupancy_mergeLastDay_last S hS ω') (mergeLastDay S hS ω')
          (fun i hi => fun heq => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)) =
          restrictFromCompl S hS (mergeLastDay S hS ω')
            (fun i hi => by simp [mergeLastDay, hi, Fin.castSucc_ne_last]) :=
      restrictFromCompl_congr hfilter _ hS (mergeLastDay S hS ω') _ _
    exact hcongr.trans (restrictFromCompl_mergeLastDay S hS ω')

theorem splitLastDayEquiv_apply {m n k : ℕ}
    (x : {ω : BirthdayConfig (m + 1) n // dayOccupancy ω (Fin.last m) = k}) :
    splitLastDayEquiv m n k x =
      let S := Finset.univ.filter (fun i : Fin n => x.1 i = Fin.last m)
      (⟨S, dayOccupancy_eq_card_filter x.1 (Fin.last m) ▸ x.2⟩,
        restrictFromCompl S (dayOccupancy_eq_card_filter x.1 (Fin.last m) ▸ x.2) x.1
          (fun i hi => by simpa [S] using hi)) := by
  rfl

theorem splitLastDayEquiv_symm_apply {m n k : ℕ}
    (p : {S : Finset (Fin n) // S.card = k} × BirthdayConfig m (n - k)) :
    (splitLastDayEquiv m n k).symm p =
      ⟨mergeLastDay p.1.1 p.1.2 p.2, dayOccupancy_mergeLastDay_last p.1.1 p.1.2 p.2⟩ := by
  rfl

/-- Number of configurations where a specific day `j` has exactly `k` birthdays. -/
theorem card_dayOccupancy_eq {m n k : ℕ} (hm : 1 ≤ m) (j : Fin m) :
    (Finset.univ.filter (fun ω : BirthdayConfig m n => dayOccupancy ω j = k)).card =
      n.choose k * (m - 1) ^ (n - k) := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : m ≠ 0)
  let σ : Fin (m' + 1) ≃ Fin (m' + 1) := Equiv.swap j (Fin.last m')
  have hswap :
      (Finset.univ.filter (fun ω : BirthdayConfig (m' + 1) n => dayOccupancy ω j = k)).card =
        (Finset.univ.filter
          (fun ω : BirthdayConfig (m' + 1) n => dayOccupancy ω (Fin.last m') = k)).card := by
    refine Finset.card_bij (fun ω _ => σ ∘ ω) ?_ ?_ ?_
    · intro ω hω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
      have hpost := dayOccupancy_postcomp_equiv σ ω j
      simpa [σ] using hpost.trans hω
    · intro ω₁ _ ω₂ _ h
      funext i
      exact σ.injective (congr_fun h i)
    · intro ω hω
      refine ⟨σ.symm ∘ ω, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
        have hpost := dayOccupancy_postcomp_equiv σ.symm ω (Fin.last m')
        simpa [σ] using hpost.trans hω
      · funext i
        simp
  rw [hswap]
  have hsub :
      (Finset.univ.filter
        (fun ω : BirthdayConfig (m' + 1) n => dayOccupancy ω (Fin.last m') = k)).card =
        Fintype.card {ω : BirthdayConfig (m' + 1) n // dayOccupancy ω (Fin.last m') = k} := by
    rw [Fintype.card_subtype]
  have hpowerset :
      Fintype.card {S : Finset (Fin n) // S.card = k} = n.choose k := by
    rw [Fintype.card_subtype]
    have hps :
        Finset.univ.filter (fun S : Finset (Fin n) => S.card = k) =
          Finset.powersetCard k (Finset.univ : Finset (Fin n)) := by
      ext S
      simp [Finset.mem_powersetCard]
    rw [hps, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [hsub, Fintype.card_congr (splitLastDayEquiv m' n k), Fintype.card_prod, hpowerset,
    card_birthdayConfig, Nat.add_sub_cancel]

/-- Binomial occupancy probability for any single day `j` (`Section 3.1`, line 175). -/
theorem dayOccupancy_prob_eq_binomial {m n k : ℕ} (hm : 1 ≤ m) (j : Fin m) (hk : k ≤ n) :
    ((Finset.univ.filter (fun ω : BirthdayConfig m n => dayOccupancy ω j = k)).card : ℝ) /
        (m : ℝ) ^ n =
      (n.choose k : ℝ) * (1 / (m : ℝ)) ^ k * (1 - 1 / (m : ℝ)) ^ (n - k) := by
  rw [card_dayOccupancy_eq hm j]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hsub_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub hm, Nat.cast_one]
  have hone_sub : 1 - 1 / (m : ℝ) = ((m : ℝ) - 1) / (m : ℝ) := by
    field_simp
  push_cast
  rw [hsub_cast, hone_sub, div_pow, div_pow, one_pow]
  have hpow_split : (m : ℝ) ^ n = (m : ℝ) ^ k * (m : ℝ) ^ (n - k) := by
    rw [← pow_add, Nat.add_sub_of_le hk]
  rw [hpow_split]
  field_simp

/-- Measure-theoretic binomial occupancy law for any single day `j` (`Section 3.1`, line 175). -/
theorem birthdayMeasure_dayOccupancy_eq_binomial {m n k : ℕ} (hm : 1 ≤ m) (j : Fin m)
    (hk : k ≤ n) :
    birthdayMeasure m n {ω : BirthdayConfig m n | dayOccupancy ω j = k} =
      ENNReal.ofReal ((n.choose k : ℝ) * (1 / (m : ℝ)) ^ k * (1 - 1 / (m : ℝ)) ^ (n - k)) := by
  rw [birthdayMeasure_def, MeasureTheory.Measure.uniformOfFinset_apply]
  have hcard :
      ∀ (inst : DecidablePred (· ∈ {ω : BirthdayConfig m n | dayOccupancy ω j = k})),
        (@Finset.filter (BirthdayConfig m n) _ inst Finset.univ).card =
          (Finset.univ.filter (fun ω : BirthdayConfig m n => dayOccupancy ω j = k)).card := by
    intro inst
    congr 1
  rw [hcard, Finset.card_univ, card_birthdayConfig]
  have hprob := dayOccupancy_prob_eq_binomial hm j hk
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  rw [← hprob, ENNReal.ofReal_div_of_pos (pow_pos hm_pos n)]
  simp only [ENNReal.ofReal_natCast, ENNReal.ofReal_pow hm_pos.le, Nat.cast_pow]
  congr 4

/-! ### Section 2 Multinomial Formula (Eq. 2) & Weak Composition Bound -/

/-- Bounded integer compositions $(k_1, \dots, k_m)$ of `n` with $0 \le k_j \le r$. -/
noncomputable abbrev boundedCompositions (m n r : ℕ) : Finset (Fin m → ℕ) :=
  Combinatorics.boundedWeakCompositions (fun _ : Fin m => r) n

theorem mem_boundedCompositions {m n r : ℕ} {k : Fin m → ℕ} :
    k ∈ boundedCompositions m n r ↔ (∀ j : Fin m, k j ≤ r) ∧ ∑ j : Fin m, k j = n :=
  Combinatorics.mem_boundedWeakCompositions_iff

/-- Weak compositions $(k_1, \dots, k_m)$ of `n` into `m` nonnegative parts. -/
noncomputable abbrev weakCompositions (m n : ℕ) : Finset (Fin m → ℕ) :=
  boundedCompositions m n n

theorem mem_weakCompositions {m n : ℕ} {k : Fin m → ℕ} :
    k ∈ weakCompositions m n ↔ ∑ j : Fin m, k j = n := by
  rw [weakCompositions, mem_boundedCompositions]
  refine ⟨fun h => h.2, fun h => ⟨fun j => ?_, h⟩⟩
  rw [← h]
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)

/-- Exact multinomial fiber count: configurations with occupancy vector `k` have cardinality
`Nat.multinomial Finset.univ k`. -/
theorem card_dayOccupancy_eq_multinomial {m n : ℕ} (k : Fin m → ℕ)
    (hsum : ∑ j : Fin m, k j = n) :
    (Finset.univ.filter (fun ω : BirthdayConfig m n => dayOccupancy ω = k)).card =
      Nat.multinomial Finset.univ k := by
  induction m generalizing n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hsum
    subst hsum
    have huniv :
        (Finset.univ.filter (fun ω : BirthdayConfig 0 0 => dayOccupancy ω = k)) = Finset.univ := by
      ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      funext j
      exact Fin.elim0 j
    rw [huniv, Finset.card_univ, card_birthdayConfig, pow_zero, Finset.univ_eq_empty,
      Nat.multinomial_empty]
  | succ m ih =>
    rw [Fin.sum_univ_castSucc] at hsum
    set kl := k (Fin.last m)
    have hkl : kl ≤ n := by omega
    have hrest : ∑ j : Fin m, k j.castSucc = n - kl := by omega
    let prevSet :=
      Finset.univ.filter
        (fun ω' : BirthdayConfig m (n - kl) => dayOccupancy ω' = fun j => k j.castSucc)
    have hbij :
        (Finset.univ.filter (fun ω : BirthdayConfig (m + 1) n => dayOccupancy ω = k)).card =
          (Finset.powersetCard kl (Finset.univ : Finset (Fin n)) ×ˢ prevSet).card := by
      refine Finset.card_bij
        (fun ω hω =>
          let hlast : dayOccupancy ω (Fin.last m) = kl :=
            congr_fun (Finset.mem_filter.mp hω).2 (Fin.last m)
          let S := Finset.univ.filter (fun i : Fin n => ω i = Fin.last m)
          (S, restrictFromCompl S hlast ω (fun i hi => by simpa [S] using hi)))
        ?_ ?_ ?_
      · intro ω hω
        have hk_eq := (Finset.mem_filter.mp hω).2
        have hlast : dayOccupancy ω (Fin.last m) = kl := congr_fun hk_eq (Fin.last m)
        let S := Finset.univ.filter (fun i : Fin n => ω i = Fin.last m)
        refine Finset.mem_product.mpr ⟨?_, ?_⟩
        · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hlast⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          funext j
          have hmerge := mergeLastDay_restrictFromCompl ω hlast
          rw [← dayOccupancy_mergeLastDay_castSucc S hlast _ j, hmerge]
          exact congr_fun hk_eq j.castSucc
      · intro ω₁ hω₁ ω₂ hω₂ heq
        have hlast₁ : dayOccupancy ω₁ (Fin.last m) = kl :=
          congr_fun (Finset.mem_filter.mp hω₁).2 (Fin.last m)
        have hlast₂ : dayOccupancy ω₂ (Fin.last m) = kl :=
          congr_fun (Finset.mem_filter.mp hω₂).2 (Fin.last m)
        have hfst :
            Finset.univ.filter (fun i : Fin n => ω₁ i = Fin.last m) =
              Finset.univ.filter (fun i : Fin n => ω₂ i = Fin.last m) :=
          congr_arg (@Prod.fst (Finset (Fin n)) (BirthdayConfig m (n - kl))) heq
        have hsnd :=
          congr_arg (@Prod.snd (Finset (Fin n)) (BirthdayConfig m (n - kl))) heq
        have hpair :
            splitLastDayEquiv m n kl ⟨ω₁, hlast₁⟩ = splitLastDayEquiv m n kl ⟨ω₂, hlast₂⟩ :=
          Prod.ext (Subtype.ext hfst) hsnd
        exact congr_arg Subtype.val ((splitLastDayEquiv m n kl).injective hpair)
      · intro p hp
        rcases p with ⟨S, ω'⟩
        rcases Finset.mem_product.mp hp with ⟨hS_mem, hω'_mem⟩
        have hS : S.card = kl := (Finset.mem_powersetCard.mp hS_mem).2
        have hω' : dayOccupancy ω' = fun j => k j.castSucc := (Finset.mem_filter.mp hω'_mem).2
        refine ⟨mergeLastDay S hS ω', ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          funext j
          refine Fin.lastCases ?_ ?_ j
          · exact dayOccupancy_mergeLastDay_last S hS ω'
          · intro j₀
            rw [dayOccupancy_mergeLastDay_castSucc]
            exact congr_fun hω' j₀
        · dsimp only
          let S' := Finset.univ.filter (fun i : Fin n => mergeLastDay S hS ω' i = Fin.last m)
          have hfilter : S' = S := filter_mergeLastDay_eq_last S hS ω'
          refine Prod.ext hfilter ?_
          have hcongr :
              restrictFromCompl S' (dayOccupancy_mergeLastDay_last S hS ω') (mergeLastDay S hS ω')
                (fun i hi => fun heq => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)) =
                restrictFromCompl S hS (mergeLastDay S hS ω')
                  (fun i hi => by simp [mergeLastDay, hi, Fin.castSucc_ne_last]) :=
            restrictFromCompl_congr hfilter _ hS (mergeLastDay S hS ω') _ _
          exact hcongr.trans (restrictFromCompl_mergeLastDay S hS ω')
    rw [hbij, Finset.card_product, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      ih (fun j => k j.castSucc) hrest]
    have huniv_succ :
        (Finset.univ : Finset (Fin (m + 1))) =
          insert (Fin.last m) (Finset.univ.map Fin.castSuccEmb) := by
      ext x
      refine Fin.lastCases ?_ ?_ x
      · simp
      · intro i
        simp
    have hnotmem : Fin.last m ∉ (Finset.univ : Finset (Fin m)).map Fin.castSuccEmb := by
      simp [Fin.castSucc_ne_last]
    rw [huniv_succ, Nat.multinomial_insert hnotmem]
    have hsum_map :
        ∑ i ∈ (Finset.univ : Finset (Fin m)).map Fin.castSuccEmb, k i =
          ∑ j : Fin m, k j.castSucc := by
      simp
    have hmult_map :
        Nat.multinomial ((Finset.univ : Finset (Fin m)).map Fin.castSuccEmb) k =
          Nat.multinomial Finset.univ (fun j : Fin m => k j.castSucc) := by
      unfold Nat.multinomial
      simp
    rw [hsum_map, hmult_map]
    have htot : kl + ∑ j : Fin m, k j.castSucc = n := by omega
    rw [htot]

/-- Multinomial expansion of `configCount m n r` over bounded compositions. -/
theorem configCount_eq_sum_multinomial (m n r : ℕ) :
    configCount m n r =
      ∑ k ∈ boundedCompositions m n r, Nat.multinomial Finset.univ k := by
  rw [configCount_eq_card]
  have hmaps :
      ∀ ω ∈ bottleneckConfigs m n r, dayOccupancy ω ∈ boundedCompositions m n r := by
    intro ω hω
    rw [mem_bottleneckConfigs] at hω
    exact mem_boundedCompositions.mpr ⟨hω, sum_dayOccupancy_eq ω⟩
  have hpart := Finset.card_eq_sum_card_fiberwise hmaps
  rw [hpart]
  refine Finset.sum_congr rfl ?_
  intro k hk
  rw [mem_boundedCompositions] at hk
  have hfib :
      (bottleneckConfigs m n r).filter (fun ω => dayOccupancy ω = k) =
        Finset.univ.filter (fun ω : BirthdayConfig m n => dayOccupancy ω = k) := by
    ext ω
    simp only [Finset.mem_filter, mem_bottleneckConfigs, Finset.mem_univ, true_and,
      and_iff_right_iff_imp]
    intro hω j
    rw [hω]
    exact hk.1 j
  rw [hfib, card_dayOccupancy_eq_multinomial k hk.2]

/-- **Multinomial Formula for BBP** (`Section 2`, Equation 2):
$$P(\max_i X_i \le r) = \frac{1}{m^n} \sum_{\substack{k_1 + \dots + k_m = n \\ \max_i k_i \le r}}
\binom{n}{k_1, \dots, k_m}.$$ -/
theorem bbpProb_eq_multinomial_sum (m n r : ℕ) :
    bbpProb m n r =
      (1 / (m : ℝ) ^ n) *
        ∑ k ∈ boundedCompositions m n r, (Nat.multinomial Finset.univ k : ℝ) := by
  rw [bbpProb_eq_div, configCount_eq_sum_multinomial]
  push_cast
  ring

/-- Stars-and-bars identity: weak compositions of `n` into `m ≥ 1` parts have cardinality
$\binom{n + m - 1}{m - 1}$ (`Section 2`, line 165). -/
theorem card_weakCompositions {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    (weakCompositions m n).card = (n + m - 1).choose (m - 1) := by
  have hι : 1 ≤ Fintype.card (Fin m) := by
    rw [Fintype.card_fin]
    exact hm
  have hcard := Combinatorics.card_boundedWeakCompositions_const_self_of_card_pos hι n
  have hsymm := Nat.choose_symm (by omega : n ≤ n + m - 1)
  have hsub : n + m - 1 - n = m - 1 := by omega
  rw [hsub] at hsymm
  rw [Fintype.card_fin] at hcard
  exact hcard.trans hsymm.symm

theorem card_boundedCompositions_le {m : ℕ} (hm : 1 ≤ m) (n r : ℕ) :
    (boundedCompositions m n r).card ≤ (n + m - 1).choose (m - 1) := by
  rw [← card_weakCompositions hm n]
  refine Finset.card_le_card ?_
  intro k hk
  exact mem_weakCompositions.mpr (mem_boundedCompositions.mp hk).2

/-! ### Monotonicity & Maximum People Threshold $n_{\max}$ (Eq. 1 & Binary Search) -/

theorem snoc_init_last {m n : ℕ} (ω : BirthdayConfig m (n + 1)) :
    Fin.snoc (α := fun _ => Fin m) (fun i : Fin n => ω i.castSucc) (ω (Fin.last n)) = ω := by
  funext x
  refine Fin.lastCases ?_ ?_ x
  · exact Fin.snoc_last (α := fun _ => Fin m) _ _
  · intro i
    exact Fin.snoc_castSucc (α := fun _ => Fin m) _ _ i

theorem dayOccupancy_snoc {m n : ℕ} (ω : BirthdayConfig m n) (d j : Fin m) :
    dayOccupancy (Fin.snoc (α := fun _ => Fin m) ω d) j =
      dayOccupancy ω j + if d = j then 1 else 0 := by
  unfold dayOccupancy
  have huniv :
      (Finset.univ : Finset (Fin (n + 1))) =
        insert (Fin.last n) (Finset.univ.map Fin.castSuccEmb) := by
    ext x
    refine Fin.lastCases ?_ ?_ x
    · simp
    · intro i
      simp
  rw [huniv, Finset.filter_insert]
  simp only [Fin.snoc_last]
  have hnotmem :
      Fin.last n ∉
        ((Finset.univ : Finset (Fin n)).map Fin.castSuccEmb).filter
          (fun x => Fin.snoc (α := fun _ => Fin m) ω d x = j) := by
    simp [Fin.castSucc_ne_last]
  have hmap :
      (((Finset.univ : Finset (Fin n)).map Fin.castSuccEmb).filter
        (fun x => Fin.snoc (α := fun _ => Fin m) ω d x = j)).card =
        (Finset.univ.filter (fun i : Fin n => ω i = j)).card := by
    rw [Finset.filter_map]
    simp [Function.comp_def]
  rcases eq_or_ne d j with rfl | hdj
  · simp only [↓reduceIte]
    rw [Finset.card_insert_of_notMem hnotmem, hmap, add_comm]
  · simp only [hdj, ↓reduceIte, add_zero]
    exact hmap

theorem configCount_succ_le_mul (m n r : ℕ) :
    configCount m (n + 1) r ≤ m * configCount m n r := by
  rw [configCount_eq_card, configCount_eq_card]
  have hsub :
      (bottleneckConfigs m (n + 1) r).card ≤
        ((bottleneckConfigs m n r) ×ˢ (Finset.univ : Finset (Fin m))).card := by
    refine Finset.card_le_card_of_injOn
      (fun ω => (fun i : Fin n => ω i.castSucc, ω (Fin.last n))) ?_ ?_
    · intro ω hω
      have hω' : ω ∈ bottleneckConfigs m (n + 1) r := hω
      rw [mem_bottleneckConfigs] at hω'
      simp only [Finset.mem_coe, Finset.mem_product, mem_bottleneckConfigs, Finset.mem_univ,
        and_true]
      intro j
      have hsnoc := snoc_init_last ω
      have hj := hω' j
      rw [← hsnoc, dayOccupancy_snoc] at hj
      omega
    · intro ω₁ _ ω₂ _ heq
      have hfst : (fun i : Fin n => ω₁ i.castSucc) = (fun i : Fin n => ω₂ i.castSucc) :=
        congr_arg Prod.fst heq
      have hsnd : ω₁ (Fin.last n) = ω₂ (Fin.last n) := congr_arg Prod.snd heq
      rw [← snoc_init_last ω₁, ← snoc_init_last ω₂, hfst, hsnd]
  simpa [Finset.card_product, mul_comm] using hsub

/-- `bbpProb m n r` is monotonically non-increasing in the number of people `n`. -/
theorem bbpProb_antitone_people (m r : ℕ) : Antitone (fun n => bbpProb m n r) := by
  refine antitone_nat_of_succ_le ?_
  intro n
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [bbpProb_zero_days_of_pos (Nat.succ_pos n) r]
    exact bbpProb_nonneg 0 n r
  · rw [bbpProb_eq_div, bbpProb_eq_div]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hpow_pos : (0 : ℝ) < (m : ℝ) ^ n := by positivity
    have hpow_succ : (m : ℝ) ^ (n + 1) = (m : ℝ) * (m : ℝ) ^ n := by ring
    rw [hpow_succ, div_le_div_iff₀ (mul_pos hm_pos hpow_pos) hpow_pos]
    have hnat : (configCount m (n + 1) r : ℝ) ≤ (m : ℝ) * (configCount m n r : ℝ) := by
      exact_mod_cast configCount_succ_le_mul m n r
    nlinarith

/-- `bbpProb m n r` is monotonically non-decreasing in the bottleneck cap `r`. -/
theorem bbpProb_monotone_cap (m n : ℕ) : Monotone (fun r => bbpProb m n r) := by
  intro r₁ r₂ hr
  dsimp only
  rw [bbpProb_eq_div, bbpProb_eq_div]
  gcongr
  rw [configCount_eq_card, configCount_eq_card]
  refine Finset.card_le_card ?_
  intro ω hω
  rw [mem_bottleneckConfigs] at hω ⊢
  intro j
  exact (hω j).trans hr

/-- **Maximum People Threshold $n_{\max}$** (`Section 2`, Equation 1):
$$n_{\max}(m, r, \gamma) = \max \{ n \in \mathbb{N} \mid P(m, n, r) \ge \gamma \}.$$ -/
noncomputable def nMax (m r : ℕ) (γ : ℝ) : ℕ :=
  sSup {n : ℕ | γ ≤ bbpProb m n r}

theorem nMax_def (m r : ℕ) (γ : ℝ) :
    nMax m r γ = sSup {n : ℕ | γ ≤ bbpProb m n r} := by
  rfl

/-- At threshold `γ = 0`, every `n : ℕ` satisfies `bbpProb m n r ≥ 0`, so the feasible set is
unbounded above (`nMax` is a genuine maximum only for `γ ∈ (0, 1]`). -/
theorem not_bddAbove_feasiblePeople_zero (m r : ℕ) :
    ¬ BddAbove {n : ℕ | (0 : ℝ) ≤ bbpProb m n r} := by
  rintro ⟨M, hM⟩
  have hle : M + 1 ≤ M := hM (bbpProb_nonneg m (M + 1) r)
  omega

theorem bddAbove_feasiblePeople (m r : ℕ) {γ : ℝ} (hγ0 : 0 < γ) :
    BddAbove {n : ℕ | γ ≤ bbpProb m n r} := by
  refine ⟨m * r, ?_⟩
  intro n hn
  by_contra hgt
  push Not at hgt
  have hzero := bbpProb_eq_zero_of_gt_mul hgt
  have hn' : γ ≤ bbpProb m n r := hn
  rw [hzero] at hn'
  linarith

theorem zero_mem_feasiblePeople (m r : ℕ) {γ : ℝ} (hγ1 : γ ≤ 1) :
    0 ∈ {n : ℕ | γ ≤ bbpProb m n r} := by
  simpa using hγ1

/-- For any threshold $\gamma \in (0, 1]$, `nMax m r γ` is the greatest integer `n` satisfying
`bbpProb m n r ≥ γ` (`Section 2`, Equation 1). -/
theorem isGreatest_nMax (m r : ℕ) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    IsGreatest {n : ℕ | γ ≤ bbpProb m n r} (nMax m r γ) := by
  have hne : {n : ℕ | γ ≤ bbpProb m n r}.Nonempty := ⟨0, zero_mem_feasiblePeople m r hγ1⟩
  have hbdd : BddAbove {n : ℕ | γ ≤ bbpProb m n r} := bddAbove_feasiblePeople m r hγ0
  exact ⟨Nat.sSup_mem hne hbdd, fun n hn => le_csSup hbdd hn⟩

/-- Order equivalence justifying binary search for $n_{\max}$ (`Section 3`, line 171):
`n ≤ nMax m r γ ↔ γ ≤ bbpProb m n r`. -/
theorem le_nMax_iff (m r : ℕ) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (n : ℕ) :
    n ≤ nMax m r γ ↔ γ ≤ bbpProb m n r := by
  have hgreat := isGreatest_nMax m r hγ0 hγ1
  constructor
  · intro hle
    exact le_trans hgreat.1 (bbpProb_antitone_people m r hle)
  · intro hmem
    exact hgreat.2 hmem

theorem nMax_le_mul (m r : ℕ) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    nMax m r γ ≤ m * r := by
  by_contra hgt
  push Not at hgt
  have hfeas : γ ≤ bbpProb m (nMax m r γ) r := (isGreatest_nMax m r hγ0 hγ1).1
  rw [bbpProb_eq_zero_of_gt_mul hgt] at hfeas
  linarith

/-- Sharp two-sided characterization of `nMax m r γ` (`P(m, n, r) ≥ γ` and `P(m, n + 1, r) < γ`). -/
theorem nMax_eq_iff (m r : ℕ) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (n : ℕ) :
    nMax m r γ = n ↔ γ ≤ bbpProb m n r ∧ bbpProb m (n + 1) r < γ := by
  have h1 := le_nMax_iff m r hγ0 hγ1 n
  have h2 := le_nMax_iff m r hγ0 hγ1 (n + 1)
  constructor
  · intro heq
    subst heq
    refine ⟨h1.mp le_rfl, ?_⟩
    by_contra hge
    push Not at hge
    have hle := h2.mpr hge
    omega
  · rintro ⟨hge, hlt⟩
    have hle₁ : n ≤ nMax m r γ := h1.mpr hge
    have hnot : ¬ (n + 1 ≤ nMax m r γ) := by
      intro hle₂
      have hge₂ := h2.mp hle₂
      linarith
    omega

/-- At threshold `γ = 1` with `m ≥ 1`, `nMax m r 1 = r`. -/
theorem nMax_one_eq {m r : ℕ} (hm : 1 ≤ m) : nMax m r 1 = r := by
  refine (nMax_eq_iff m r zero_lt_one le_rfl r).mpr ⟨?_, ?_⟩
  · rw [bbpProb_eq_one_of_le hm le_rfl]
  · let ω₀ : BirthdayConfig m (r + 1) := fun _ => ⟨0, hm⟩
    have hnot : ω₀ ∉ bottleneckConfigs m (r + 1) r := by
      intro hmem
      rw [mem_bottleneckConfigs, respectsBottleneck_iff] at hmem
      have hocc : dayOccupancy ω₀ ⟨0, hm⟩ = r + 1 := by
        rw [dayOccupancy_eq_card_filter]
        have huniv :
            Finset.univ.filter (fun i : Fin (r + 1) => ω₀ i = ⟨0, hm⟩) = Finset.univ := by
          ext i
          simp [ω₀]
        rw [huniv, Finset.card_univ, Fintype.card_fin]
      have hle := hmem ⟨0, hm⟩
      omega
    have hssub : bottleneckConfigs m (r + 1) r ⊂ Finset.univ := by
      rw [Finset.ssubset_univ_iff]
      intro huniv
      apply hnot
      rw [huniv]
      exact Finset.mem_univ ω₀
    have hlt : configCount m (r + 1) r < m ^ (r + 1) := by
      rw [configCount_eq_card, ← card_birthdayConfig m (r + 1), ← Finset.card_univ]
      exact Finset.card_lt_card hssub
    rw [bbpProb_eq_div]
    have hpow_pos : (0 : ℝ) < (m : ℝ) ^ (r + 1) := by positivity
    rw [div_lt_one hpow_pos]
    exact_mod_cast hlt

/-- For `m ≥ 1` and `γ ∈ (0, 1]`, at least `r` people always satisfy the bottleneck cap with
probability `1 ≥ γ`, giving `r ≤ nMax m r γ`. In particular, whenever `1 ≤ r` (as in Section 2,
line 153), `1 ≤ nMax m r γ`, reconciling the `n ≥ 1` problem domain with
`0 ∈ {n | γ ≤ bbpProb m n r}` used to witness nonemptiness of the feasible set across all
`r : ℕ`. -/
theorem r_le_nMax {m r : ℕ} (hm : 1 ≤ m) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    r ≤ nMax m r γ := by
  refine (le_nMax_iff m r hγ0 hγ1 r).mpr ?_
  rw [bbpProb_eq_one_of_le hm le_rfl]
  exact hγ1

end Papers.arxiv_2512_00101

end
