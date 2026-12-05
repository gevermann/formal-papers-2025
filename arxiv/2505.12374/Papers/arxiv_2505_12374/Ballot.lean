module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut H. Pitters, "Levy's second arcsine
   law via the ballot theorem", arXiv:2505.12374, https://arxiv.org/abs/2505.12374. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Data.Nat.Choose.Central
public import Papers.arxiv_2505_12374.Defs

/-!
# Ballot Theorems, Telescoping Negative-Binomial Sum, and Arcsine Moments (`arXiv:2505.12374`)

This module formalizes the combinatorial and moment-computation ingredients of Helmut H. Pitters,
*Lévy's second arcsine law via the ballot theorem* (`arXiv:2505.12374`):

1. **Theorem 2: Bertrand's Strict Ballot Theorem** (`\label{thm:ballot}`, `main2.tex:86-88`):
   `bertrand_ballot_theorem`, `bertrand_ballot_theorem_toReal`, and left-to-right prefix version
   `bertrand_ballot_theorem_prefix`, proving that for $b < a$ the uniform probability on
   `countedSequence a b` of `staysPositive` / `staysPositivePrefix` (equivalently, votes for A
   strictly exceeding votes for B at every nonempty prefix) is $(a - b) / (a + b)$.
2. **Weak Ballot Theorem with Ties Allowed** (`main2.tex:89-90, 148-153`):
   `weak_ballot_theorem`, `weak_ballot_theorem_toReal`, `weak_ballot_theorem_prefix`,
   `weak_ballot_prob_hitting_slice`, and `weak_ballot_prob_hitting_slice_prefix`, proving via the
   suffix-append bijection `l ↦ l ++ [1]` between `countedSequence a b ∩ staysNonneg` and
   `countedSequence (a + 1) b ∩ staysPositive` (and list reversal for prefix order) that for
   $b \le a$ the uniform probability on `countedSequence a b` of `staysNonneg` / `staysNonnegPrefix`
   is $(a + 1 - b) / (a + 1)$, specializing to $(m - w) / m$ when $a = m - 1$ and $b = w$.
3. **Negative-Binomial Ballot Moment Sum and Telescoping Evaluation**
   (`main2.tex:146-166, 179-183`): `ballotMomentSum`, its bridge to
   `TauCeti.Probability.negativeBinomialWeightReal`, the binomial step identity
   `ballot_choose_step_identity`, and the telescoping closed form `ballotMomentSum_half` and
   `telescoping_ballot_sum_zpow` evaluating the $p = 1/2$ sum to $2^{-2m} \binom{2m}{m}$.
4. **Arcsine Distribution Moments via the Beta / Gamma Integral** (`main2.tex:167-171`):
   `gamma_half_add_nat_div_pi_gamma`, `integral_pow_arcsineMeasure_eq_centralBinom`,
   `integral_pow_arcsineMeasure_eq_zpow_centralBinom`, and
   `integral_pow_arcsineMeasure_eq_ballotMomentSum_half`.
-/

public section

noncomputable section

namespace Papers.arxiv_2505_12374

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

/-! ### Section 1: Theorem 2 — Bertrand's strict ballot theorem (`main2.tex:86-88`) -/

@[simp]
theorem staysPositive_nil : ([] : List ℤ) ∈ staysPositive := by
  rw [mem_staysPositive_iff]
  intro _ hl hl₁
  exact (hl (List.eq_nil_of_suffix_nil hl₁)).elim

theorem staysPositive_suffix {l₁ l₂ : List ℤ} (hl₂ : l₂ ∈ staysPositive) (h : l₁ <:+ l₂) :
    l₁ ∈ staysPositive := by
  rw [mem_staysPositive_iff] at hl₂ ⊢
  exact fun l hne hl ↦ hl₂ l hne (hl.trans h)

theorem staysPositive_cons {x : ℤ} {l : List ℤ} :
    x :: l ∈ staysPositive ↔ l ∈ staysPositive ∧ 0 < x + l.sum := by
  simp [mem_staysPositive_iff, List.suffix_cons_iff, or_imp, forall_and, @imp.swap _ (_ = _),
    and_comm]

theorem sum_nonneg_of_staysPositive : ∀ {l : List ℤ}, l ∈ staysPositive → 0 ≤ l.sum
  | [], _ => le_rfl
  | _ :: _, h => ((mem_staysPositive_iff.mp h) _ (List.cons_ne_nil _ _) List.suffix_rfl).le

theorem staysPositive_cons_pos (x : ℤ) (hx : 0 < x) (l : List ℤ) :
    (x :: l) ∈ staysPositive ↔ l ∈ staysPositive := by
  rw [staysPositive_cons, and_iff_left_iff_imp]
  intro h
  have := sum_nonneg_of_staysPositive h
  omega

open scoped List in
theorem mem_countedSequence_iff_perm {a b : ℕ} {l : List ℤ} :
    l ∈ countedSequence a b ↔ l ~ List.replicate a (1 : ℤ) ++ List.replicate b (-1) := by
  rw [List.perm_replicate_append_replicate]
  · simp only [mem_countedSequence_iff, List.subset_def, List.mem_cons (b := (1 : ℤ)),
      List.mem_singleton]
  · decide

@[simp]
theorem countedSequence_right_zero (a : ℕ) :
    countedSequence a 0 = {List.replicate a 1} := by
  ext l
  simp [mem_countedSequence_iff_perm]

@[simp]
theorem countedSequence_left_zero (b : ℕ) :
    countedSequence 0 b = {List.replicate b (-1)} := by
  ext l
  simp [mem_countedSequence_iff_perm]

theorem mem_of_mem_countedSequence {a b : ℕ} {l : List ℤ} (hl : l ∈ countedSequence a b)
    {x : ℤ} (hx : x ∈ l) : x = 1 ∨ x = -1 :=
  (mem_countedSequence_iff.mp hl).2.2 x hx

theorem length_of_mem_countedSequence {a b : ℕ} {l : List ℤ} (hl : l ∈ countedSequence a b) :
    l.length = a + b := by
  simp [(mem_countedSequence_iff_perm.1 hl).length_eq]

private theorem counted_eq_nil_iff {a b : ℕ} {l : List ℤ} (hl : l ∈ countedSequence a b) :
    l = [] ↔ a = 0 ∧ b = 0 :=
  List.length_eq_zero_iff.symm.trans <| by simp [length_of_mem_countedSequence hl]

private theorem counted_ne_nil_left {a b : ℕ} (ha : a ≠ 0) {l : List ℤ}
    (hl : l ∈ countedSequence a b) : l ≠ [] := by
  simp [counted_eq_nil_iff hl, ha]

theorem countedSequence_succ_succ (a b : ℕ) :
    countedSequence (a + 1) (b + 1) =
      List.cons 1 '' countedSequence a (b + 1) ∪
        List.cons (-1) '' countedSequence (a + 1) b := by
  ext l
  simp only [mem_countedSequence_iff, mem_union, mem_image]
  constructor
  · intro hl
    have hlnil := counted_ne_nil_left (Nat.succ_ne_zero a) (mem_countedSequence_iff.mpr hl)
    obtain ⟨hl₀, hl₁, hl₂⟩ := hl
    obtain hlast | hlast := hl₂ (l.head hlnil) (List.head_mem hlnil)
    · refine Or.inl ⟨l.tail, ⟨?_, ?_, ?_⟩, ?_⟩
      · rw [List.count_tail, hl₀, List.head?_eq_some_head hlnil, hlast, beq_self_eq_true,
          ite_eq_left rfl, Nat.add_sub_cancel]
      · rw [List.count_tail, hl₁, List.head?_eq_some_head hlnil, hlast,
          ite_eq_right (by decide), Nat.sub_zero]
      · exact fun x hx ↦ hl₂ x (List.mem_of_mem_tail hx)
      · rw [← hlast, List.cons_head_tail]
    · refine Or.inr ⟨l.tail, ⟨?_, ?_, ?_⟩, ?_⟩
      · rw [List.count_tail, hl₀, List.head?_eq_some_head hlnil, hlast,
          ite_eq_right (by decide), Nat.sub_zero]
      · rw [List.count_tail, hl₁, List.head?_eq_some_head hlnil, hlast, beq_self_eq_true,
          ite_eq_left rfl, Nat.add_sub_cancel]
      · exact fun x hx ↦ hl₂ x (List.mem_of_mem_tail hx)
      · rw [← hlast, List.cons_head_tail]
  · rintro (⟨t, ⟨ht₀, ht₁, ht₂⟩, rfl⟩ | ⟨t, ⟨ht₀, ht₁, ht₂⟩, rfl⟩)
    · refine ⟨?_, ?_, ?_⟩
      · rw [List.count_cons, beq_self_eq_true, ite_eq_left rfl, ht₀]
      · rw [List.count_cons, ite_eq_right (by decide), ht₁]
      · simpa
    · refine ⟨?_, ?_, ?_⟩
      · rw [List.count_cons, ite_eq_right (by decide), ht₀]
      · rw [List.count_cons, beq_self_eq_true, ite_eq_left rfl, ht₁]
      · simpa

/-- Every set of vote sequences `countedSequence a b` is finite. -/
theorem countedSequence_finite : ∀ a b : ℕ, (countedSequence a b).Finite
  | 0, b => by simp
  | a + 1, 0 => by simp
  | a + 1, b + 1 => by
      rw [countedSequence_succ_succ, Set.finite_union,
        Set.finite_image_iff List.cons_injective.injOn,
        Set.finite_image_iff List.cons_injective.injOn]
      exact ⟨countedSequence_finite _ _, countedSequence_finite _ _⟩

/-- Every set of vote sequences `countedSequence a b` is nonempty. -/
theorem countedSequence_nonempty : ∀ a b : ℕ, (countedSequence a b).Nonempty
  | 0, b => by simp
  | a + 1, 0 => by simp
  | a + 1, b + 1 => by
      rw [countedSequence_succ_succ, union_nonempty, image_nonempty]
      exact Or.inl (countedSequence_nonempty _ _)

theorem sum_of_mem_countedSequence {a b : ℕ} {l : List ℤ} (hl : l ∈ countedSequence a b) :
    l.sum = a - b := by
  simp [(mem_countedSequence_iff_perm.1 hl).sum_eq, sub_eq_add_neg]

private theorem disjoint_cons_countedSequence (a b : ℕ) :
    Disjoint (List.cons 1 '' countedSequence a (b + 1))
      (List.cons (-1) '' countedSequence (a + 1) b) := by
  simp_rw [disjoint_left, mem_image, not_exists, exists_imp]
  rintro _ _ ⟨_, rfl⟩ _ ⟨_, _, _⟩

/-- The discrete measurable space structure (`⊤`) on `List ℤ` for finite vote counting. -/
local instance instMeasurableSpaceListInt : MeasurableSpace (List ℤ) := ⊤

private local instance instMeasurableSingletonClassListInt : MeasurableSingletonClass (List ℤ) :=
  ⟨fun _ ↦ trivial⟩

private theorem list_int_measurableSet {s : Set (List ℤ)} : MeasurableSet s := trivial

/-- The number of vote sequences in `countedSequence a b` is $\binom{a + b}{a}$. -/
theorem count_countedSequence :
    ∀ a b : ℕ, Measure.count (countedSequence a b) = (a + b).choose a
  | a, 0 => by simp [countedSequence_right_zero]
  | 0, b => by simp [countedSequence_left_zero]
  | a + 1, b + 1 => by
      rw [countedSequence_succ_succ,
        measure_union (disjoint_cons_countedSequence _ _) list_int_measurableSet,
        Measure.count_injective_image List.cons_injective, count_countedSequence _ _,
        Measure.count_injective_image List.cons_injective, count_countedSequence _ _]
      norm_cast
      rw [add_assoc, add_comm 1 b, ← Nat.choose_succ_succ, Nat.succ_eq_add_one, add_right_comm]

private theorem first_vote_pos :
    ∀ a b, 0 < a + b →
      uniformOn (countedSequence a b : Set (List ℤ)) {l | l.headI = 1} = a / (a + b)
  | a + 1, 0, _ => by
      rw [countedSequence_right_zero, uniformOn_singleton]
      simp [ENNReal.div_self, List.replicate_succ]
  | 0, b + 1, _ => by
      rw [countedSequence_left_zero, uniformOn_singleton]
      simp [List.replicate]
  | a + 1, b + 1, _ => by
      simp_rw [countedSequence_succ_succ]
      rw [← uniformOn_disjoint_union ((countedSequence_finite _ _).image _)
          ((countedSequence_finite _ _).image _) (disjoint_cons_countedSequence _ _),
        ← countedSequence_succ_succ,
        uniformOn_eq_one_of ((countedSequence_finite a (b + 1)).image _)
          ((countedSequence_nonempty _ _).image _)]
      · have hdisj :
            List.cons (-1) '' countedSequence (a + 1) b ∩ {l : List ℤ | l.headI = 1} = ∅ := by
          ext
          simp only [mem_inter_iff, mem_image, mem_ofPred_eq, mem_empty_iff_false, iff_false,
            not_and, forall_exists_index, and_imp]
          rintro l _ rfl
          norm_num
        have hint :
            countedSequence (a + 1) (b + 1) ∩ List.cons 1 '' countedSequence a (b + 1) =
              List.cons 1 '' countedSequence a (b + 1) := by
          rw [inter_eq_right, countedSequence_succ_succ]
          exact subset_union_left
        rw [(uniformOn_eq_zero_iff <| (countedSequence_finite _ _).image _).2 hdisj, uniformOn,
          cond_apply list_int_measurableSet, hint,
          Measure.count_injective_image List.cons_injective,
          count_countedSequence, count_countedSequence, one_mul, zero_mul, add_zero,
          Nat.cast_add, Nat.cast_one, mul_comm, ← div_eq_mul_inv, ENNReal.div_eq_div_iff]
        · norm_cast
          rw [mul_comm _ (a + 1), add_right_comm, Nat.add_one_mul_choose_eq, mul_comm]
        all_goals simp [(Nat.choose_pos <| le_add_of_nonneg_right zero_le).ne']
      · simp

private theorem first_vote_neg (a b : ℕ) (h : 0 < a + b) :
    uniformOn (countedSequence a b) {l | l.headI = 1}ᶜ = b / (a + b) := by
  have h' : (a + b : ℝ≥0∞) ≠ 0 := mod_cast h.ne'
  have hcompl := uniformOn_compl
    {l : List ℤ | l.headI = 1}ᶜ (countedSequence_finite a b) (countedSequence_nonempty a b)
  rw [compl_compl, first_vote_pos _ _ h] at hcompl
  rw [ENNReal.eq_sub_of_add_eq _ hcompl, ENNReal.eq_div_iff, ENNReal.mul_sub, mul_one,
    ENNReal.mul_div_cancel, ENNReal.add_sub_cancel_left]
  all_goals simp_all [ENNReal.div_eq_top]

private theorem ballot_same (a : ℕ) :
    uniformOn (countedSequence (a + 1) (a + 1)) staysPositive = 0 := by
  rw [uniformOn_eq_zero_iff (countedSequence_finite _ _), eq_empty_iff_forall_notMem]
  rintro x ⟨hx, t⟩
  rw [mem_staysPositive_iff] at t
  have hne : x ≠ [] := by
    refine List.ne_nil_of_length_pos ?_
    rw [length_of_mem_countedSequence hx]
    exact Nat.add_pos_left (Nat.succ_pos _) _
  have hpos := t x hne x.suffix_refl
  have hsum := sum_of_mem_countedSequence hx
  omega

private theorem ballot_edge (a : ℕ) :
    uniformOn (countedSequence (a + 1) 0) staysPositive = 1 := by
  rw [countedSequence_right_zero]
  refine uniformOn_eq_one_of (finite_singleton _) (singleton_nonempty _) ?_
  rw [singleton_subset_iff, mem_staysPositive_iff]
  intro l hl₁ hl₂
  refine List.sum_pos _ (fun x hx ↦ ?_) hl₁
  rw [List.eq_of_mem_replicate (hl₂.mem hx)]
  norm_num

private theorem countedSequence_int_pos_counted_succ_succ (a b : ℕ) :
    countedSequence (a + 1) (b + 1) ∩ {l | l.headI = 1} =
      (countedSequence a (b + 1)).image (List.cons 1) := by
  rw [countedSequence_succ_succ, union_inter_distrib_right,
    (_ : List.cons (-1) '' countedSequence (a + 1) b ∩ {l | l.headI = 1} = ∅), union_empty] <;>
    · ext
      simp only [mem_inter_iff, mem_image, mem_ofPred_eq, and_iff_left_iff_imp,
        mem_empty_iff_false, iff_false, not_and, forall_exists_index, and_imp]
      rintro y _ rfl
      norm_num

private theorem ballot_pos (a b : ℕ) :
    uniformOn (countedSequence (a + 1) (b + 1) ∩ {l | l.headI = 1}) staysPositive =
      uniformOn (countedSequence a (b + 1)) staysPositive := by
  rw [countedSequence_int_pos_counted_succ_succ, uniformOn, uniformOn,
    cond_apply list_int_measurableSet, cond_apply list_int_measurableSet,
    Measure.count_injective_image List.cons_injective]
  congr 1
  have himg : (1 :: ·) '' countedSequence a (b + 1) ∩ staysPositive =
      (1 :: ·) '' (countedSequence a (b + 1) ∩ staysPositive) := by
    simp only [image_inter List.cons_injective, Set.ext_iff, mem_inter_iff, and_congr_right_iff,
      forall_mem_image, List.cons_injective.mem_set_image, staysPositive_cons_pos _ one_pos]
    exact fun _ _ ↦ trivial
  rw [himg, Measure.count_injective_image List.cons_injective]

private theorem countedSequence_int_neg_counted_succ_succ (a b : ℕ) :
    countedSequence (a + 1) (b + 1) ∩ {l | l.headI = 1}ᶜ =
      (countedSequence (a + 1) b).image (List.cons (-1)) := by
  rw [countedSequence_succ_succ, union_inter_distrib_right,
    (_ : List.cons 1 '' countedSequence a (b + 1) ∩ {l : List ℤ | l.headI = 1}ᶜ = ∅),
    empty_union] <;>
    · ext
      simp only [mem_inter_iff, mem_image, and_iff_left_iff_imp, mem_empty_iff_false,
        iff_false, not_and, forall_exists_index, and_imp]
      rintro y _ rfl
      norm_num

private theorem ballot_neg (a b : ℕ) (hba : b < a) :
    uniformOn (countedSequence (a + 1) (b + 1) ∩ {l | l.headI = 1}ᶜ) staysPositive =
      uniformOn (countedSequence (a + 1) b) staysPositive := by
  rw [countedSequence_int_neg_counted_succ_succ, uniformOn, uniformOn,
    cond_apply list_int_measurableSet, cond_apply list_int_measurableSet,
    Measure.count_injective_image List.cons_injective]
  congr 1
  have himg : List.cons (-1) '' countedSequence (a + 1) b ∩ staysPositive =
      List.cons (-1) '' (countedSequence (a + 1) b ∩ staysPositive) := by
    simp only [image_inter List.cons_injective, Set.ext_iff, mem_inter_iff, and_congr_right_iff,
      forall_mem_image, List.cons_injective.mem_set_image, staysPositive_cons,
      and_iff_left_iff_imp]
    intro l hl _
    simp [sum_of_mem_countedSequence hl, lt_sub_iff_add_lt', hba]
  rw [himg, Measure.count_injective_image List.cons_injective]

private theorem bertrand_ballot_diag :
    ∀ b a : ℕ, b < a →
      (uniformOn (countedSequence a b) staysPositive).toReal = ((a : ℝ) - b) / (a + b) := by
  apply Nat.diag_induction
  · intro a
    rw [ballot_same]
    simp
  · intro a
    rw [ballot_edge]
    simp only [ENNReal.toReal_one, Nat.cast_add, Nat.cast_one, Nat.cast_zero, sub_zero, add_zero]
    rw [div_self]
    exact Nat.cast_add_one_ne_zero a
  · intro b a hba h₁ h₂
    have := isProbabilityMeasure_uniformOn
      (countedSequence_finite a (b + 1)) (countedSequence_nonempty _ _)
    have := isProbabilityMeasure_uniformOn
      (countedSequence_finite (a + 1) b) (countedSequence_nonempty _ _)
    have h₃ : 0 < a + 1 + (b + 1) := Nat.add_pos_left (Nat.succ_pos _) _
    rw [← uniformOn_add_compl_eq {l : List ℤ | l.headI = 1} _ (countedSequence_finite _ _),
      first_vote_pos _ _ h₃, first_vote_neg _ _ h₃, ballot_pos, ballot_neg _ _ hba]
    rw [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_mul, ← Nat.cast_add,
      ENNReal.toReal_div, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
      ENNReal.toReal_natCast, h₁, h₂]
    · have h₄ : (a + 1 : ℝ) + (b + 1 : ℝ) ≠ (0 : ℝ) := by positivity
      have h₅ : (a + 1 : ℝ) + (b : ℝ) ≠ (0 : ℝ) := by positivity
      have h₆ : (a : ℝ) + (b + 1 : ℝ) ≠ (0 : ℝ) := by positivity
      simp [field, h₄, h₅, h₆] at *
      ring
    all_goals exact ENNReal.mul_ne_top (by finiteness) (by simp [Ne, ENNReal.div_eq_top])

/-- **Theorem 2 (Bertrand's strict ballot theorem, real-valued probability)** (`\label{thm:ballot}`,
`main2.tex:86-88`): if Candidate A receives $a$ votes and Candidate B receives $b < a$ votes, the
probability under the uniform distribution on `countedSequence a b` that Candidate A leads
strictly throughout the count (`staysPositive`) is $(a - b) / (a + b)$. -/
theorem bertrand_ballot_theorem_toReal {a b : ℕ} (hba : b < a) :
    (ProbabilityTheory.uniformOn (countedSequence a b) staysPositive).toReal =
      ((a : ℝ) - b) / (a + b) :=
  bertrand_ballot_diag b a hba

/-- **Theorem 2 (Bertrand's strict ballot theorem, `ℝ≥0∞`-valued probability)**
(`\label{thm:ballot}`, `main2.tex:86-88`). -/
theorem bertrand_ballot_theorem {a b : ℕ} (hba : b < a) :
    ProbabilityTheory.uniformOn (countedSequence a b) staysPositive = (a - b) / (a + b) := by
  have := isProbabilityMeasure_uniformOn
    (countedSequence_finite a b) (countedSequence_nonempty _ _)
  have hreal :
      (uniformOn (countedSequence a b) staysPositive).toReal =
        ((a - b) / (a + b) : ℝ≥0∞).toReal := by
    rw [bertrand_ballot_theorem_toReal hba]
    rw [ENNReal.toReal_div, ← Nat.cast_add, ← Nat.cast_add, ENNReal.toReal_natCast,
      ENNReal.toReal_sub_of_le, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
    exacts [Nat.cast_le.2 hba.le, ENNReal.natCast_ne_top _]
  rwa [ENNReal.toReal_eq_toReal_iff' (measure_lt_top _ _).ne] at hreal
  simp only [Ne, ENNReal.div_eq_top, tsub_eq_zero_iff_le, Nat.cast_le, not_le,
    add_eq_zero, Nat.cast_eq_zero, ENNReal.add_eq_top, ENNReal.natCast_ne_top, or_self_iff,
    not_false_iff, and_true]
  push Not
  exact ⟨fun _ _ ↦ by omega, (tsub_le_self.trans_lt (ENNReal.natCast_ne_top a).lt_top).ne⟩

/-! ### Section 2: Weak ballot theorem with ties allowed (`main2.tex:89-90, 148-153`) -/

@[simp]
theorem staysNonneg_nil : ([] : List ℤ) ∈ staysNonneg := by
  rw [mem_staysNonneg_iff]
  intro l₂ hl₂
  rw [List.suffix_nil.mp hl₂]
  rfl

private theorem nonempty_suffix_append_singleton {α : Type*} {l s : List α} {x : α}
    (hs : s ≠ []) (hsuf : s <:+ l ++ [x]) :
    ∃ l₂, l₂ <:+ l ∧ s = l₂ ++ [x] := by
  induction s using List.reverseRecOn with
  | nil => exact (hs rfl).elim
  | append_singleton l₂ y _ =>
      rcases hsuf with ⟨p, hp⟩
      rw [← List.append_assoc] at hp
      have hlen : (p ++ l₂).length = l.length := by
        have h1 := congrArg List.length hp
        simp only [List.length_append, List.length_singleton] at h1 ⊢
        omega
      obtain ⟨hpl, hyx⟩ := List.append_inj hp hlen
      have hy : y = x := by simpa using hyx
      subst hy
      exact ⟨l₂, ⟨p, hpl⟩, rfl⟩

/-- Appending a trailing $+1$ vote (the very first vote in right-to-left counting order) converts
weak nonnegativity of all suffixes (`staysNonneg`) into strict positivity of all nonempty suffixes
(`staysPositive`). -/
theorem append_singleton_one_mem_staysPositive_iff (l : List ℤ) :
    l ++ [1] ∈ staysPositive ↔ l ∈ staysNonneg := by
  rw [mem_staysPositive_iff, mem_staysNonneg_iff]
  constructor
  · intro h l₂ hl₂
    have hsuf : l₂ ++ [1] <:+ l ++ [1] := by
      rcases hl₂ with ⟨p, rfl⟩
      exact ⟨p, by simp [List.append_assoc]⟩
    have hpos : 0 < (l₂ ++ [1]).sum :=
      h (l₂ ++ [1]) (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)) hsuf
    simp only [List.sum_append, List.sum_cons, List.sum_nil, add_zero] at hpos
    omega
  · intro h s hs hsuf
    rcases nonempty_suffix_append_singleton hs hsuf with ⟨l₂, hl₂, rfl⟩
    have hnonneg : 0 ≤ l₂.sum := h l₂ hl₂
    simp only [List.sum_append, List.sum_cons, List.sum_nil, add_zero]
    omega

/-- Appending a trailing $+1$ vote maps `countedSequence a b` into `countedSequence (a + 1) b`. -/
theorem append_singleton_one_mem_countedSequence_iff {a b : ℕ} {l : List ℤ} :
    l ++ [1] ∈ countedSequence (a + 1) b ↔ l ∈ countedSequence a b := by
  simp only [mem_countedSequence_iff, List.count_append, List.count_cons, List.count_nil, zero_add,
    List.mem_append, List.mem_singleton]
  have h1 : (if ((1 : ℤ) == 1) = true then 1 else 0) = 1 := rfl
  have h2 : (if ((1 : ℤ) == -1) = true then 1 else 0) = 0 := rfl
  rw [h1, h2, add_zero, Nat.add_right_cancel_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h x hx
    exact h x (Or.inl hx)
  · rintro h x (hx | rfl)
    · exact h x hx
    · exact Or.inl rfl

/-- Bijection between `countedSequence a b ∩ staysNonneg` and
`countedSequence (a + 1) b ∩ staysPositive` via `l ↦ l ++ [1]`: every strictly positive vote
sequence has first vote $+1$. -/
theorem image_append_singleton_one_countedSequence_inter_staysNonneg (a b : ℕ) :
    (fun l : List ℤ ↦ l ++ [1]) '' (countedSequence a b ∩ staysNonneg) =
      countedSequence (a + 1) b ∩ staysPositive := by
  ext l'
  simp only [mem_image, mem_inter_iff]
  constructor
  · rintro ⟨l, ⟨hl_cnt, hl_nonneg⟩, rfl⟩
    exact ⟨append_singleton_one_mem_countedSequence_iff.mpr hl_cnt,
      (append_singleton_one_mem_staysPositive_iff l).mpr hl_nonneg⟩
  · rintro ⟨hl'_cnt, hl'_pos⟩
    have hne : l' ≠ [] := counted_ne_nil_left (Nat.succ_ne_zero a) hl'_cnt
    induction l' using List.reverseRecOn with
    | nil => exact (hne rfl).elim
    | append_singleton l x _ =>
        have hx_pos : 0 < ([x] : List ℤ).sum :=
          (mem_staysPositive_iff.mp hl'_pos) [x] (List.cons_ne_nil _ _) ⟨l, rfl⟩
        simp only [List.sum_cons, List.sum_nil, add_zero] at hx_pos
        have hx_mem : x = 1 ∨ x = -1 :=
          (mem_countedSequence_iff.mp hl'_cnt).2.2 x (by simp)
        have hx1 : x = 1 := by omega
        subst hx1
        exact ⟨l, ⟨append_singleton_one_mem_countedSequence_iff.mp hl'_cnt,
          (append_singleton_one_mem_staysPositive_iff l).mp hl'_pos⟩, rfl⟩

/-- The number of vote sequences in `countedSequence a b` that stay nonnegative equals the number of
vote sequences in `countedSequence (a + 1) b` that stay strictly positive. -/
theorem count_countedSequence_inter_staysNonneg (a b : ℕ) :
    Measure.count (countedSequence a b ∩ staysNonneg) =
      Measure.count (countedSequence (a + 1) b ∩ staysPositive) := by
  rw [← image_append_singleton_one_countedSequence_inter_staysNonneg a b,
    Measure.count_injective_image (List.append_left_injective [1])]

/-- **Weak ballot theorem with ties allowed (real-valued probability)** (`main2.tex:89-90`,
cf. Renault 2007): if Candidate A receives $a$ votes and Candidate B receives $b \le a$ votes, the
probability under the uniform distribution on `countedSequence a b` that Candidate A never trails
Candidate B (`staysNonneg`) is $(a + 1 - b) / (a + 1)$. -/
theorem weak_ballot_theorem_toReal {a b : ℕ} (hba : b ≤ a) :
    (ProbabilityTheory.uniformOn (countedSequence a b) staysNonneg).toReal =
      ((a : ℝ) + 1 - b) / (a + 1) := by
  have hlt : b < a + 1 := Nat.lt_succ_of_le hba
  have hstrict := bertrand_ballot_theorem_toReal hlt
  rw [uniformOn, cond_apply list_int_measurableSet, count_countedSequence,
    count_countedSequence_inter_staysNonneg, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast]
  rw [uniformOn, cond_apply list_int_measurableSet, count_countedSequence,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast] at hstrict
  have hchoose_nat : (a + 1) * (a + 1 + b).choose (a + 1) = (a + 1 + b) * (a + b).choose a := by
    have h1 := Nat.add_one_mul_choose_eq (a + b) a
    have h2 : a + b + 1 = a + 1 + b := by omega
    rw [h2, mul_comm _ (a + 1)] at h1
    exact h1.symm
  have hchoose_real :
      ((a : ℝ) + 1) * ((a + 1 + b).choose (a + 1) : ℝ) =
        ((a : ℝ) + 1 + b) * ((a + b).choose a : ℝ) := by
    exact_mod_cast hchoose_nat
  have hchoose_pos₁ : (0 : ℝ) < ((a + b).choose a : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_add_right a b)
  have hchoose_pos₂ : (0 : ℝ) < ((a + 1 + b).choose (a + 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_add_right (a + 1) b)
  have ha1_pos : (0 : ℝ) < (a : ℝ) + 1 := by positivity
  have hab1_pos : (0 : ℝ) < (a : ℝ) + 1 + b := by positivity
  rw [inv_mul_eq_div, div_eq_iff hchoose_pos₂.ne'] at hstrict
  rw [inv_mul_eq_div, hstrict]
  push_cast
  rw [div_eq_iff hchoose_pos₁.ne']
  calc
    ((a : ℝ) + 1 - b) / ((a : ℝ) + 1 + b) * ((a + 1 + b).choose (a + 1) : ℝ) =
        (((a : ℝ) + 1) * ((a + 1 + b).choose (a + 1) : ℝ)) * ((a : ℝ) + 1 - b) /
          (((a : ℝ) + 1) * ((a : ℝ) + 1 + b)) := by
      rw [mul_assoc ((a : ℝ) + 1), mul_div_mul_left _ _ ha1_pos.ne']
      ring
    _ = (((a : ℝ) + 1 + b) * ((a + b).choose a : ℝ)) * ((a : ℝ) + 1 - b) /
          (((a : ℝ) + 1) * ((a : ℝ) + 1 + b)) := by
      rw [hchoose_real]
    _ = ((a : ℝ) + 1 - b) / ((a : ℝ) + 1) * ((a + b).choose a : ℝ) := by
      have : (((a : ℝ) + 1 + b) * ((a + b).choose a : ℝ)) * ((a : ℝ) + 1 - b) /
          (((a : ℝ) + 1) * ((a : ℝ) + 1 + b)) =
          ((a : ℝ) + 1 + b) * (((a : ℝ) + 1 - b) * ((a + b).choose a : ℝ)) /
            (((a : ℝ) + 1 + b) * ((a : ℝ) + 1)) := by ring
      rw [this, mul_div_mul_left _ _ hab1_pos.ne', mul_div_right_comm]

/-- **Weak ballot theorem with ties allowed (`ℝ≥0∞`-valued probability)** (`main2.tex:89-90`). -/
theorem weak_ballot_theorem {a b : ℕ} (hba : b ≤ a) :
    ProbabilityTheory.uniformOn (countedSequence a b) staysNonneg =
      (a + 1 - b) / (a + 1) := by
  have := isProbabilityMeasure_uniformOn
    (countedSequence_finite a b) (countedSequence_nonempty _ _)
  have hlt : b < a + 1 := Nat.lt_succ_of_le hba
  have hreal :
      (uniformOn (countedSequence a b) staysNonneg).toReal =
        ((a + 1 - b) / (a + 1) : ℝ≥0∞).toReal := by
    rw [weak_ballot_theorem_toReal hba]
    have hcast : (a : ℝ≥0∞) + 1 = ((a + 1 : ℕ) : ℝ≥0∞) := by push_cast; rfl
    rw [hcast, ENNReal.toReal_div, ENNReal.toReal_natCast,
      ENNReal.toReal_sub_of_le (Nat.cast_le.2 hlt.le) (ENNReal.natCast_ne_top _),
      ENNReal.toReal_natCast, ENNReal.toReal_natCast]
    push_cast
    rfl
  rwa [ENNReal.toReal_eq_toReal_iff' (measure_lt_top _ _).ne] at hreal
  have hcast : (a : ℝ≥0∞) + 1 = ((a + 1 : ℕ) : ℝ≥0∞) := by push_cast; rfl
  rw [hcast]
  refine ENNReal.div_ne_top (ne_of_lt ?_) (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero a))
  exact tsub_le_self.trans_lt (ENNReal.natCast_ne_top (a + 1)).lt_top

/-- Specialization of the weak ballot theorem to the hitting-time slice $\{\tau_m = m + w\}$
(`main2.tex:148-153`): among the first $m + w - 1$ draws there are $a = m - 1$ black balls and
$b = w \le m - 1$ white balls, so the conditional probability that all partial sums stay
nonnegative is $(m - w) / m$. -/
theorem weak_ballot_prob_hitting_slice {m w : ℕ} (hm : 1 ≤ m) (hw : w ≤ m - 1) :
    (ProbabilityTheory.uniformOn (countedSequence (m - 1) w) staysNonneg).toReal =
      ((m : ℝ) - w) / m := by
  rw [weak_ballot_theorem_toReal hw]
  have hm_cast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel hm
  rw [hm_cast]

/-- Left-to-right (prefix) version of `staysPositive`: every nonempty prefix has strictly positive
sum (`main2.tex:86-88`). -/
def staysPositivePrefix : Set (List ℤ) :=
  {l | ∀ l₁, l₁ ≠ [] → l₁ <+: l → 0 < l₁.sum}

theorem mem_staysPositivePrefix_iff {l : List ℤ} :
    l ∈ staysPositivePrefix ↔ ∀ l₁, l₁ ≠ [] → l₁ <+: l → 0 < l₁.sum := by rfl

/-- Left-to-right (prefix) version of `staysNonneg`: every prefix has nonnegative sum
(`main2.tex:89-90`). -/
def staysNonnegPrefix : Set (List ℤ) :=
  {l | ∀ l₁, l₁ <+: l → 0 ≤ l₁.sum}

theorem mem_staysNonnegPrefix_iff {l : List ℤ} :
    l ∈ staysNonnegPrefix ↔ ∀ l₁, l₁ <+: l → 0 ≤ l₁.sum := by rfl

/-- For any $\{-1, 1\}$-valued vote list `l`, its sum equals `(l.count 1 : ℤ) - (l.count (-1) : ℤ)`,
identifying `0 < l.sum` (resp. `0 ≤ l.sum`) with Candidate A strictly leading (resp. not trailing)
Candidate B (`main2.tex:86-90`). -/
theorem sum_eq_count_pos_sub_count_neg {l : List ℤ} (hl : ∀ x ∈ l, x = (1 : ℤ) ∨ x = -1) :
    l.sum = (l.count 1 : ℤ) - (l.count (-1) : ℤ) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      have hxs : ∀ y ∈ xs, y = (1 : ℤ) ∨ y = -1 := fun y hy ↦ hl y (List.mem_cons_of_mem x hy)
      rcases hl x List.mem_cons_self with rfl | rfl
      · simp [ih hxs]; ring
      · simp [ih hxs]; ring

private theorem reverse_mem_countedSequence_iff {a b : ℕ} {l : List ℤ} :
    l.reverse ∈ countedSequence a b ↔ l ∈ countedSequence a b := by
  simp only [mem_countedSequence_iff, List.count_reverse, List.mem_reverse]

private theorem reverse_mem_staysPositive_iff {l : List ℤ} :
    l.reverse ∈ staysPositive ↔ l ∈ staysPositivePrefix := by
  simp only [mem_staysPositive_iff, staysPositivePrefix, Set.mem_ofPred_eq]
  constructor
  · intro h l₁ hne hpref
    have hsuf : l₁.reverse <:+ l.reverse := List.reverse_suffix.mpr (by simpa using hpref)
    have hpos := h l₁.reverse (by simpa using hne) hsuf
    simpa [List.sum_reverse] using hpos
  · intro h l₂ hne hsuf
    have hpref : l₂.reverse <+: l := by
      have := List.reverse_prefix.mpr (by simpa using hsuf)
      simpa using this
    have hpos := h l₂.reverse (by simpa using hne) hpref
    simpa [List.sum_reverse] using hpos

private theorem reverse_mem_staysNonneg_iff {l : List ℤ} :
    l.reverse ∈ staysNonneg ↔ l ∈ staysNonnegPrefix := by
  simp only [mem_staysNonneg_iff, staysNonnegPrefix, Set.mem_ofPred_eq]
  constructor
  · intro h l₁ hpref
    have hsuf : l₁.reverse <:+ l.reverse := List.reverse_suffix.mpr (by simpa using hpref)
    simpa [List.sum_reverse] using h l₁.reverse hsuf
  · intro h l₂ hsuf
    have hpref : l₂.reverse <+: l := by
      have := List.reverse_prefix.mpr (by simpa using hsuf)
      simpa using this
    simpa [List.sum_reverse] using h l₂.reverse hpref

/-- **Theorem 2 (Bertrand's strict ballot theorem, left-to-right prefix order)**
(`\label{thm:ballot}`, `main2.tex:86-88`). -/
theorem bertrand_ballot_theorem_prefix {a b : ℕ} (hba : b < a) :
    (ProbabilityTheory.uniformOn (countedSequence a b) staysPositivePrefix).toReal =
      ((a : ℝ) - b) / (a + b) := by
  have heq : Measure.count (countedSequence a b ∩ staysPositivePrefix) =
      Measure.count (countedSequence a b ∩ staysPositive) := by
    have himg : List.reverse '' (countedSequence a b ∩ staysPositivePrefix) =
        countedSequence a b ∩ staysPositive := by
      ext l
      simp only [mem_image, mem_inter_iff]
      constructor
      · rintro ⟨l', ⟨hc, hp⟩, rfl⟩
        exact ⟨reverse_mem_countedSequence_iff.mpr hc, reverse_mem_staysPositive_iff.mpr hp⟩
      · rintro ⟨hc, hp⟩
        refine ⟨l.reverse, ⟨reverse_mem_countedSequence_iff.mpr hc, ?_⟩, List.reverse_reverse l⟩
        rwa [← reverse_mem_staysPositive_iff, List.reverse_reverse]
    rw [← himg, Measure.count_injective_image List.reverse_injective]
  rw [← bertrand_ballot_theorem_toReal hba]
  simp only [uniformOn, cond_apply list_int_measurableSet, heq]

/-- **Weak ballot theorem with ties allowed (left-to-right prefix order)** (`main2.tex:89-90`). -/
theorem weak_ballot_theorem_prefix {a b : ℕ} (hba : b ≤ a) :
    (ProbabilityTheory.uniformOn (countedSequence a b) staysNonnegPrefix).toReal =
      ((a : ℝ) + 1 - b) / (a + 1) := by
  have heq : Measure.count (countedSequence a b ∩ staysNonnegPrefix) =
      Measure.count (countedSequence a b ∩ staysNonneg) := by
    have himg : List.reverse '' (countedSequence a b ∩ staysNonnegPrefix) =
        countedSequence a b ∩ staysNonneg := by
      ext l
      simp only [mem_image, mem_inter_iff]
      constructor
      · rintro ⟨l', ⟨hc, hp⟩, rfl⟩
        exact ⟨reverse_mem_countedSequence_iff.mpr hc, reverse_mem_staysNonneg_iff.mpr hp⟩
      · rintro ⟨hc, hp⟩
        refine ⟨l.reverse, ⟨reverse_mem_countedSequence_iff.mpr hc, ?_⟩, List.reverse_reverse l⟩
        rwa [← reverse_mem_staysNonneg_iff, List.reverse_reverse]
    rw [← himg, Measure.count_injective_image List.reverse_injective]
  rw [← weak_ballot_theorem_toReal hba]
  simp only [uniformOn, cond_apply list_int_measurableSet, heq]

/-- Specialization of the left-to-right weak ballot theorem to the hitting-time slice
$\{\tau_m = m + w\}$ (`main2.tex:148-153`): among the first $m + w - 1$ draws there are
$a = m - 1$ black balls and $b = w \le m - 1$ white balls, so the uniform probability that all
prefix sums stay nonnegative is $(m - w) / m$. -/
theorem weak_ballot_prob_hitting_slice_prefix {m w : ℕ} (hm : 1 ≤ m) (hw : w ≤ m - 1) :
    (ProbabilityTheory.uniformOn (countedSequence (m - 1) w) staysNonnegPrefix).toReal =
      ((m : ℝ) - w) / m := by
  rw [weak_ballot_theorem_prefix hw]
  have hm_cast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel hm
  rw [hm_cast]

/-- Cardinality of `countedSequence (m - 1) w ∩ staysNonnegPrefix` as a real multiple of
$\binom{m + w - 1}{m - 1}$, derived directly from `weak_ballot_prob_hitting_slice_prefix`
(`main2.tex:148-153`). -/
theorem count_countedSequence_inter_staysNonnegPrefix_toReal {m w : ℕ} (hm : 1 ≤ m)
    (hw : w ≤ m - 1) :
    (Measure.count (countedSequence (m - 1) w ∩ staysNonnegPrefix)).toReal =
      (((m : ℝ) - w) / m) * ((m + w - 1).choose (m - 1) : ℝ) := by
  have h := weak_ballot_prob_hitting_slice_prefix hm hw
  rw [uniformOn, cond_apply list_int_measurableSet, count_countedSequence,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast] at h
  have hmw : m - 1 + w = m + w - 1 := by omega
  rw [hmw] at h
  have hpos : (0 : ℝ) < ((m + w - 1).choose (m - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : m - 1 ≤ m + w - 1)
  rw [inv_mul_eq_div, div_eq_iff hpos.ne'] at h
  exact h

/-! ### Section 3: Negative-binomial ballot moment sum and telescoping evaluation
(`main2.tex:146-166, 179-183`) -/

/-- The ballot moment sum for general black-ball probability $p \in \mathbb{R}$
(`main2.tex:153, 181`):
$$\mathrm{ballotMomentSum}(p, m) = p^m \sum_{w=0}^{m-1} (1 - p)^w \frac{m - w}{m}
  \binom{m + w - 1}{m - 1}$$
for $m \ge 1$, and $1$ for $m = 0$. -/
def ballotMomentSum (p : ℝ) (m : ℕ) : ℝ :=
  if m = 0 then 1
  else
    p ^ m * ∑ w ∈ Finset.range m,
      (1 - p) ^ w * (((m : ℝ) - w) / m) * ((m + w - 1).choose (m - 1) : ℝ)

theorem ballotMomentSum_def (p : ℝ) (m : ℕ) :
    ballotMomentSum p m =
      if m = 0 then 1
      else
        p ^ m * ∑ w ∈ Finset.range m,
          (1 - p) ^ w * (((m : ℝ) - w) / m) * ((m + w - 1).choose (m - 1) : ℝ) := by rfl

@[simp]
theorem ballotMomentSum_zero (p : ℝ) : ballotMomentSum p 0 = 1 := by
  simp [ballotMomentSum]

theorem ballotMomentSum_of_pos (p : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    ballotMomentSum p m =
      p ^ m * ∑ w ∈ Finset.range m,
        (1 - p) ^ w * (((m : ℝ) - w) / m) * ((m + w - 1).choose (m - 1) : ℝ) := by
  rw [ballotMomentSum_def, ite_eq_right (by omega)]

/-- For positive integer shape $r = m \ge 1$, the negative-binomial mass
`TauCeti.Probability.negativeBinomialWeightReal (m : ℝ) p w` equals
$p^m (1 - p)^w \binom{m + w - 1}{m - 1}$ (`main2.tex:146, 179`). -/
theorem negativeBinomialWeightReal_natCast {m : ℕ} (hm : 1 ≤ m) (p : ℝ) (w : ℕ) :
    TauCeti.Probability.negativeBinomialWeightReal (m : ℝ) p w =
      p ^ m * (1 - p) ^ w * ((m + w - 1).choose (m - 1) : ℝ) := by
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  rw [TauCeti.Probability.negativeBinomialWeightReal_eq_gamma hm0 w]
  have hrpow : Real.rpow p (m : ℝ) = p ^ m := Real.rpow_natCast p m
  rw [hrpow]
  have hgm : Real.Gamma (m : ℝ) = ((m - 1).factorial : ℝ) := by
    have : (m : ℝ) = ((m - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (Nat.sub_add_cancel hm).symm
    rw [this, Real.Gamma_nat_eq_factorial]
  have hgwm : Real.Gamma ((w : ℝ) + (m : ℝ)) = ((m + w - 1).factorial : ℝ) := by
    have : (w : ℝ) + (m : ℝ) = ((m + w - 1 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (show w + m = m + w - 1 + 1 by omega)
    rw [this, Real.Gamma_nat_eq_factorial]
  have hchoose :
      ((m + w - 1).choose (m - 1) : ℝ) * ((m - 1).factorial : ℝ) * (w.factorial : ℝ) =
        ((m + w - 1).factorial : ℝ) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (by omega : m - 1 ≤ m + w - 1)
    have hsub : m + w - 1 - (m - 1) = w := by omega
    rw [hsub] at hnat
    exact_mod_cast hnat
  have hwf : (w.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero w)
  have hmf : ((m - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - 1))
  rw [hgm, hgwm, ← hchoose]
  have hdiv :
      ((m + w - 1).choose (m - 1) : ℝ) * ((m - 1).factorial : ℝ) * (w.factorial : ℝ) /
          ((w.factorial : ℝ) * ((m - 1).factorial : ℝ)) =
        ((m + w - 1).choose (m - 1) : ℝ) := by
    field_simp
  rw [hdiv]
  ring

/-- Bridge from `ballotMomentSum p m` to the negative-binomial distribution weights
`TauCeti.Probability.negativeBinomialWeightReal (m : ℝ) p w` weighted by the weak-ballot survival
probabilities $(m - w) / m$ (`main2.tex:152-153, 179-182`). -/
theorem ballotMomentSum_eq_sum_negativeBinomialWeightReal (p : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    ballotMomentSum p m =
      ∑ w ∈ Finset.range m,
        TauCeti.Probability.negativeBinomialWeightReal (m : ℝ) p w * (((m : ℝ) - w) / m) := by
  rw [ballotMomentSum_of_pos p hm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [negativeBinomialWeightReal_natCast hm p w]
  ring

/-- The binomial step identity used in the telescoping evaluation of the ballot sum
(`main2.tex:154`): for $m \ge 1$ and $w \ge 1$,
$$\frac{m - w}{m} \binom{m + w - 1}{m - 1} = \binom{m + w}{m} - 2 \binom{m + w - 1}{m}.$$ -/
theorem ballot_choose_step_identity {m w : ℕ} (hm : 1 ≤ m) (hw : 1 ≤ w) :
    (((m : ℝ) - w) / m) * ((m + w - 1).choose (m - 1) : ℝ) =
      ((m + w).choose m : ℝ) - 2 * ((m + w - 1).choose m : ℝ) := by
  rcases Nat.exists_eq_add_of_le' hm with ⟨a, rfl⟩
  rcases Nat.exists_eq_add_of_le' hw with ⟨b, rfl⟩
  have hsub₁ : a + 1 + (b + 1) - 1 = a + b + 1 := by omega
  have hsub₂ : a + 1 - 1 = a := by omega
  rw [hsub₁, hsub₂]
  have hmul₁ : (a + 1) * (a + 1 + (b + 1)).choose (a + 1) =
      (a + 1 + (b + 1)) * (a + b + 1).choose a := by
    have h := Nat.add_one_mul_choose_eq (a + b + 1) a
    have h2 : a + b + 1 + 1 = a + 1 + (b + 1) := by omega
    rw [h2, mul_comm _ (a + 1)] at h
    exact h.symm
  have hpascal : (a + 1 + (b + 1)).choose (a + 1) =
      (a + b + 1).choose a + (a + b + 1).choose (a + 1) := by
    have : a + 1 + (b + 1) = (a + b + 1) + 1 := by omega
    rw [this, Nat.choose_succ_succ]
  have hmul₂ : (a + 1) * (a + b + 1).choose (a + 1) = (b + 1) * (a + b + 1).choose a := by
    have h1 : (a + 1) * ((a + b + 1).choose a + (a + b + 1).choose (a + 1)) =
        ((a + 1) + (b + 1)) * (a + b + 1).choose a := by
      rw [← hpascal, hmul₁]
    linarith
  have hreal₁ : ((a + 1 : ℕ) : ℝ) * ((a + 1 + (b + 1)).choose (a + 1) : ℝ) =
      ((a + 1 + (b + 1) : ℕ) : ℝ) * ((a + b + 1).choose a : ℝ) := by
    exact_mod_cast hmul₁
  have hreal₂ : ((a + 1 : ℕ) : ℝ) * ((a + b + 1).choose (a + 1) : ℝ) =
      ((b + 1 : ℕ) : ℝ) * ((a + b + 1).choose a : ℝ) := by
    exact_mod_cast hmul₂
  have ha1_ne : ((a + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [div_mul_eq_mul_div, div_eq_iff ha1_ne]
  calc
    (((a + 1 : ℕ) : ℝ) - ((b + 1 : ℕ) : ℝ)) * ((a + b + 1).choose a : ℝ) =
        ((a + 1 + (b + 1) : ℕ) : ℝ) * ((a + b + 1).choose a : ℝ) -
          2 * (((b + 1 : ℕ) : ℝ) * ((a + b + 1).choose a : ℝ)) := by
      push_cast
      ring
    _ = ((a + 1 : ℕ) : ℝ) * ((a + 1 + (b + 1)).choose (a + 1) : ℝ) -
          2 * (((a + 1 : ℕ) : ℝ) * ((a + b + 1).choose (a + 1) : ℝ)) := by
      rw [← hreal₁, ← hreal₂]
    _ = (((a + 1 + (b + 1)).choose (a + 1) : ℝ) - 2 * ((a + b + 1).choose (a + 1) : ℝ)) *
          ((a + 1 : ℕ) : ℝ) := by
      ring

/-- Partial-sum telescoping formula for the $p = 1/2$ ballot sum (`main2.tex:163-165`):
for $m \ge 1$ and any $k \in \mathbb{N}$,
$$\sum_{w=0}^k 2^{-w} \frac{m - w}{m} \binom{m + w - 1}{m - 1} = 2^{-k} \binom{m + k}{m}.$$ -/
theorem sum_range_succ_ballot_half {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    (∑ w ∈ Finset.range (k + 1),
      (1 / 2 : ℝ) ^ w * (((m : ℝ) - w) / m) * ((m + w - 1).choose (m - 1) : ℝ)) =
      (1 / 2 : ℝ) ^ k * ((m + k).choose m : ℝ) := by
  induction k with
  | zero =>
      rw [Finset.sum_range_one]
      have hm_ne : (m : ℝ) ≠ 0 := by positivity
      have hchoose0 : (m + 0 - 1).choose (m - 1) = 1 := by
        rw [add_zero]
        exact Nat.choose_self (m - 1)
      have hchoose_m : (m + 0).choose m = 1 := by
        rw [add_zero]
        exact Nat.choose_self m
      rw [hchoose0, hchoose_m]
      simp [div_self hm_ne]
  | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      have hstep := ballot_choose_step_identity hm (Nat.succ_le_succ (Nat.zero_le k))
      calc
        (1 / 2 : ℝ) ^ k * ((m + k).choose m : ℝ) +
            (1 / 2 : ℝ) ^ (k + 1) * (((m : ℝ) - ↑(k + 1)) / ↑m) *
              ((m + (k + 1) - 1).choose (m - 1) : ℝ) =
            (1 / 2 : ℝ) ^ k * ((m + k).choose m : ℝ) +
              (1 / 2 : ℝ) ^ (k + 1) *
                (((m + (k + 1)).choose m : ℝ) - 2 * ((m + (k + 1) - 1).choose m : ℝ)) := by
          rw [mul_assoc ((1 / 2 : ℝ) ^ (k + 1)), hstep]
        _ = (1 / 2 : ℝ) ^ (k + 1) * ((m + (k + 1)).choose m : ℝ) := by
          have hsub : m + (k + 1) - 1 = m + k := by omega
          rw [hsub, pow_succ]
          ring

/-- For $m \ge 1$, $\binom{2m}{m} = 2 \binom{2m - 1}{m - 1}$ (`main2.tex:165`). -/
theorem two_mul_choose_two_mul_sub_one {m : ℕ} (hm : 1 ≤ m) :
    2 * (2 * m - 1).choose (m - 1) = (2 * m).choose m := by
  rcases Nat.exists_eq_add_of_le' hm with ⟨a, rfl⟩
  have h1 : 2 * (a + 1) - 1 = 2 * a + 1 := by omega
  have h2 : a + 1 - 1 = a := by omega
  rw [h1, h2]
  have hmul := Nat.add_one_mul_choose_eq (2 * a + 1) a
  have h4 : 2 * a + 1 + 1 = 2 * (a + 1) := by omega
  rw [h4] at hmul
  have h5 : (a + 1) * (2 * (2 * a + 1).choose a) = (a + 1) * (2 * (a + 1)).choose (a + 1) := by
    linarith
  exact Nat.mul_left_cancel (Nat.succ_pos a) h5

/-- Closed-form evaluation of `ballotMomentSum (1 / 2) m` (`main2.tex:153-166`):
$$\mathrm{ballotMomentSum}(1/2, m) = 4^{-m} \binom{2m}{m}.$$ -/
theorem ballotMomentSum_half (m : ℕ) :
    ballotMomentSum (1 / 2) m = (1 / 4 : ℝ) ^ m * ((2 * m).choose m : ℝ) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    rw [ballotMomentSum_of_pos (1 / 2) hm]
    have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    simp_rw [h12]
    have hm_succ : (m - 1) + 1 = m := Nat.sub_add_cancel hm
    have hsum := sum_range_succ_ballot_half hm (m - 1)
    rw [hm_succ] at hsum
    rw [hsum]
    have hadd : m + (m - 1) = 2 * m - 1 := by omega
    rw [hadd]
    have hsymm : (2 * m - 1).choose m = (2 * m - 1).choose (m - 1) := by
      have hle : m ≤ 2 * m - 1 := by omega
      have hsub : 2 * m - 1 - m = m - 1 := by omega
      rw [← Nat.choose_symm hle, hsub]
    rw [hsymm]
    have hchoose : ((2 * m).choose m : ℝ) = 2 * ((2 * m - 1).choose (m - 1) : ℝ) := by
      exact_mod_cast (two_mul_choose_two_mul_sub_one hm).symm
    have hpow : (1 / 2 : ℝ) ^ m * (1 / 2 : ℝ) ^ (m - 1) = (1 / 4 : ℝ) ^ m * 2 := by
      calc
        (1 / 2 : ℝ) ^ m * (1 / 2 : ℝ) ^ (m - 1) =
            (1 / 2 : ℝ) ^ m * ((1 / 2 : ℝ) ^ (m - 1) * (1 / 2 : ℝ) * 2) := by ring
        _ = (1 / 2 : ℝ) ^ m * ((1 / 2 : ℝ) ^ m * 2) := by
          rw [← pow_succ, hm_succ]
        _ = ((1 / 2 : ℝ) * (1 / 2 : ℝ)) ^ m * 2 := by
          rw [mul_pow]
          ring
        _ = (1 / 4 : ℝ) ^ m * 2 := by norm_num
    calc
      (1 / 2 : ℝ) ^ m * ((1 / 2 : ℝ) ^ (m - 1) * ((2 * m - 1).choose (m - 1) : ℝ)) =
          ((1 / 2 : ℝ) ^ m * (1 / 2 : ℝ) ^ (m - 1)) * ((2 * m - 1).choose (m - 1) : ℝ) := by
        ring
      _ = (1 / 4 : ℝ) ^ m * (2 * ((2 * m - 1).choose (m - 1) : ℝ)) := by
        rw [hpow]
        ring
      _ = (1 / 4 : ℝ) ^ m * ((2 * m).choose m : ℝ) := by
        rw [← hchoose]

/-- Equality of the two final forms on `main2.tex:165`:
$$2^{-2m + 1} \binom{2m - 1}{m - 1} = 2^{-2m} \binom{2m}{m}.$$ -/
theorem centralBinom_half_step_zpow {m : ℕ} (hm : 1 ≤ m) :
    (2 : ℝ) ^ (-(2 * (m : ℤ) - 1)) * ((2 * m - 1).choose (m - 1) : ℝ) =
      (2 : ℝ) ^ (-(2 * (m : ℤ))) * ((2 * m).choose m : ℝ) := by
  have hchoose : ((2 * m).choose m : ℝ) = 2 * ((2 * m - 1).choose (m - 1) : ℝ) := by
    exact_mod_cast (two_mul_choose_two_mul_sub_one hm).symm
  have hzpow : (2 : ℝ) ^ (-(2 * (m : ℤ) - 1)) = (2 : ℝ) ^ (-(2 * (m : ℤ))) * 2 := by
    have hexp : -(2 * (m : ℤ) - 1) = -(2 * (m : ℤ)) + 1 := by ring
    rw [hexp, zpow_add₀ (by norm_num), zpow_one]
  rw [hzpow, hchoose]
  ring

/-- Explicit `2 ^ (-...)` form of the telescoping ballot sum (`main2.tex:153, 165`):
$$2^{-m} \sum_{w=0}^{m-1} \frac{m - w}{m} 2^{-w} \binom{m - 1 + w}{m - 1}
  = 2^{-2m} \binom{2m}{m}.$$ -/
theorem telescoping_ballot_sum_zpow {m : ℕ} (hm : 1 ≤ m) :
    (2 : ℝ) ^ (-(m : ℤ)) *
        (∑ w ∈ Finset.range m,
          (((m : ℝ) - w) / m) * (2 : ℝ) ^ (-(w : ℤ)) * ((m - 1 + w).choose (m - 1) : ℝ)) =
      (2 : ℝ) ^ (-(2 * (m : ℤ))) * ((2 * m).choose m : ℝ) := by
  have hpow2 : ∀ n : ℕ, (2 : ℝ) ^ (-(n : ℤ)) = (1 / 2 : ℝ) ^ n := by
    intro n
    rw [zpow_neg, zpow_natCast, one_div, inv_pow]
  have hpow4 : (2 : ℝ) ^ (-(2 * (m : ℤ))) = (1 / 4 : ℝ) ^ m := by
    have : -(2 * (m : ℤ)) = -((2 * m : ℕ) : ℤ) := by push_cast; ring
    rw [this, hpow2 (2 * m), pow_mul]
    norm_num
  rw [hpow2 m, hpow4, ← ballotMomentSum_half m, ballotMomentSum_of_pos (1 / 2) hm]
  congr 1
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hmw : m - 1 + w = m + w - 1 := by omega
  rw [hpow2 w, hmw]
  ring

/-! ### Section 4: Arcsine distribution moments via Beta / Gamma function (`main2.tex:167-171`) -/

/-- The Gamma half-integer identity (`main2.tex:169-171`, cf. Gradshteyn–Ryzhik 8.339.2):
$$\frac{\Gamma(m + 1/2) \Gamma(1/2)}{\pi \Gamma(m + 1)} = 2^{-2m} \binom{2m}{m}.$$ -/
theorem gamma_half_add_nat_div_pi_gamma (m : ℕ) :
    Real.Gamma ((m : ℝ) + 1 / 2) * Real.Gamma (1 / 2) /
        (Real.pi * Real.Gamma ((m : ℝ) + 1)) =
      (1 / 4 : ℝ) ^ m * ((2 * m).choose m : ℝ) := by
  induction m with
  | zero =>
      simp only [Nat.cast_zero, zero_add, Real.Gamma_one, mul_one, pow_zero, Nat.mul_zero,
        Nat.choose_self, Nat.cast_one]
      rw [Real.Gamma_one_half_eq, Real.mul_self_sqrt Real.pi_pos.le, div_self Real.pi_ne_zero]
  | succ m ih =>
      have hm_half_ne : (m : ℝ) + 1 / 2 ≠ 0 := by positivity
      have hm_one_ne : (m : ℝ) + 1 ≠ 0 := by positivity
      have harg₁ : ((m + 1 : ℕ) : ℝ) + 1 / 2 = ((m : ℝ) + 1 / 2) + 1 := by
        push_cast
        ring
      have harg₂ : ((m + 1 : ℕ) : ℝ) + 1 = ((m : ℝ) + 1) + 1 := by
        push_cast
        ring
      rw [harg₁, harg₂, Real.Gamma_add_one hm_half_ne, Real.Gamma_add_one hm_one_ne]
      have hsplit :
          ((m : ℝ) + 1 / 2) * Real.Gamma ((m : ℝ) + 1 / 2) * Real.Gamma (1 / 2) /
              (Real.pi * (((m : ℝ) + 1) * Real.Gamma ((m : ℝ) + 1))) =
            (((m : ℝ) + 1 / 2) / ((m : ℝ) + 1)) *
              (Real.Gamma ((m : ℝ) + 1 / 2) * Real.Gamma (1 / 2) /
                (Real.pi * Real.Gamma ((m : ℝ) + 1))) := by
        rw [div_mul_div_comm, mul_assoc ((m : ℝ) + 1 / 2),
          mul_left_comm Real.pi ((m : ℝ) + 1)]
      rw [hsplit, ih]
      have hcb_nat := Nat.succ_mul_centralBinom_succ m
      simp only [Nat.centralBinom] at hcb_nat
      have hcb_real :
          ((m : ℝ) + 1) * ((2 * (m + 1)).choose (m + 1) : ℝ) =
            2 * (2 * (m : ℝ) + 1) * ((2 * m).choose m : ℝ) := by
        exact_mod_cast hcb_nat
      have hcb_div :
          (((m : ℝ) + 1 / 2) / ((m : ℝ) + 1)) * ((2 * m).choose m : ℝ) =
            (1 / 4 : ℝ) * ((2 * (m + 1)).choose (m + 1) : ℝ) := by
        rw [div_mul_eq_mul_div, div_eq_iff hm_one_ne]
        calc
          ((m : ℝ) + 1 / 2) * ((2 * m).choose m : ℝ) =
              (1 / 4 : ℝ) * (2 * (2 * (m : ℝ) + 1) * ((2 * m).choose m : ℝ)) := by
            ring
          _ = (1 / 4 : ℝ) * (((m : ℝ) + 1) * ((2 * (m + 1)).choose (m + 1) : ℝ)) := by
            rw [← hcb_real]
          _ = (1 / 4 : ℝ) * ((2 * (m + 1)).choose (m + 1) : ℝ) * ((m : ℝ) + 1) := by
            ring
      calc
        (((m : ℝ) + 1 / 2) / ((m : ℝ) + 1)) * ((1 / 4 : ℝ) ^ m * ((2 * m).choose m : ℝ)) =
            (1 / 4 : ℝ) ^ m *
              ((((m : ℝ) + 1 / 2) / ((m : ℝ) + 1)) * ((2 * m).choose m : ℝ)) := by
          ring
        _ = (1 / 4 : ℝ) ^ m * ((1 / 4 : ℝ) * ((2 * (m + 1)).choose (m + 1) : ℝ)) := by
          rw [hcb_div]
        _ = (1 / 4 : ℝ) ^ (m + 1) * ((2 * (m + 1)).choose (m + 1) : ℝ) := by
          rw [pow_succ]
          ring

/-- The $m$-th moment of `TauCeti.Probability.arcsineMeasure` expressed in the paper's Beta / Gamma
form (`main2.tex:169`):
$$\int x^m \, d\mu_{\mathrm{arcsine}}(x)
  = \frac{\Gamma(m + 1/2) \Gamma(1/2)}{\pi \Gamma(m + 1)}.$$ -/
theorem integral_pow_arcsineMeasure_eq_gamma_pi (m : ℕ) :
    (∫ x, x ^ m ∂TauCeti.Probability.arcsineMeasure) =
      Real.Gamma ((m : ℝ) + 1 / 2) * Real.Gamma (1 / 2) /
        (Real.pi * Real.Gamma ((m : ℝ) + 1)) := by
  rw [TauCeti.Probability.integral_pow_arcsineMeasure]
  have h1 : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have h2 : (1 / 2 : ℝ) + (m : ℝ) = (m : ℝ) + 1 / 2 := by ring
  have h3 : (1 : ℝ) + (m : ℝ) = (m : ℝ) + 1 := by ring
  rw [h1, h2, h3, Real.Gamma_one, mul_one]
  have hg_sq : Real.Gamma (1 / 2) * Real.Gamma (1 / 2) = Real.pi := by
    rw [Real.Gamma_one_half_eq]
    exact Real.mul_self_sqrt Real.pi_pos.le
  have hg_ne : Real.Gamma (1 / 2) ≠ 0 := by
    rw [Real.Gamma_one_half_eq]
    exact Real.sqrt_ne_zero'.mpr Real.pi_pos
  rw [← hg_sq]
  calc
    Real.Gamma ((m : ℝ) + 1 / 2) / (Real.Gamma (1 / 2) * Real.Gamma ((m : ℝ) + 1)) =
        Real.Gamma (1 / 2) * Real.Gamma ((m : ℝ) + 1 / 2) /
          (Real.Gamma (1 / 2) * (Real.Gamma (1 / 2) * Real.Gamma ((m : ℝ) + 1))) := by
      rw [mul_div_mul_left _ _ hg_ne]
    _ = Real.Gamma ((m : ℝ) + 1 / 2) * Real.Gamma (1 / 2) /
          ((Real.Gamma (1 / 2) * Real.Gamma (1 / 2)) * Real.Gamma ((m : ℝ) + 1)) := by
      ring

/-- The $m$-th moment of the arcsine distribution is $4^{-m} \binom{2m}{m}$
(`main2.tex:169-171`). -/
theorem integral_pow_arcsineMeasure_eq_centralBinom (m : ℕ) :
    (∫ x, x ^ m ∂TauCeti.Probability.arcsineMeasure) =
      (1 / 4 : ℝ) ^ m * ((2 * m).choose m : ℝ) := by
  rw [integral_pow_arcsineMeasure_eq_gamma_pi, gamma_half_add_nat_div_pi_gamma]

/-- The $m$-th moment of the arcsine distribution in $2^{-2m} \binom{2m}{m}$ notation
(`main2.tex:169`). -/
theorem integral_pow_arcsineMeasure_eq_zpow_centralBinom (m : ℕ) :
    (∫ x, x ^ m ∂TauCeti.Probability.arcsineMeasure) =
      (2 : ℝ) ^ (-(2 * (m : ℤ))) * ((2 * m).choose m : ℝ) := by
  rw [integral_pow_arcsineMeasure_eq_centralBinom]
  congr 1
  have : -(2 * (m : ℤ)) = -((2 * m : ℕ) : ℤ) := by push_cast; ring
  rw [this, zpow_neg, zpow_natCast, pow_mul, ← inv_pow]
  norm_num

/-- For every $m \in \mathbb{N}$, the $m$-th moment of the arcsine distribution agrees with the
telescoping ballot moment sum `ballotMomentSum (1 / 2) m` (`main2.tex:153-172`). -/
theorem integral_pow_arcsineMeasure_eq_ballotMomentSum_half (m : ℕ) :
    (∫ x, x ^ m ∂TauCeti.Probability.arcsineMeasure) = ballotMomentSum (1 / 2) m := by
  rw [integral_pow_arcsineMeasure_eq_centralBinom, ballotMomentSum_half]

end Papers.arxiv_2505_12374
