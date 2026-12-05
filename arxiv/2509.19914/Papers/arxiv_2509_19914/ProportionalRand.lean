module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Gehnen, Kübra Güven, Moritz
   Stocker, "Stealing From the Dragon's Hoard: Online Unbounded Knapsack With Removal",
   arXiv:2509.19914, https://arxiv.org/abs/2509.19914, DOI:
   https://doi.org/10.4230/LIPICS.STACS.2026.43. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_19914.Defs
public import Papers.arxiv_2509_19914.ProportionalDet
public import Papers.arxiv_2509_19914.RandChoice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Proportional Online Unbounded Knapsack with Removal: Randomized Bounds

Formalization of Subsection 2.2 (`main.tex:260-338`) of Gehnen, Güven, and Stocker
(`arXiv:2509.19914`): Yao's principle for online maximization problems (Fact), the randomized
lower bound of `6 / 5` (Lemma 4), and the `4 / 3` upper bound for `RandChoice` (Theorem 1).

## Main results

* `Papers.arxiv_2509_19914.yao_principle`: Yao's principle for online maximization problems
  (`fact:yao`, `main.tex:265-270`).
* `Papers.arxiv_2509_19914.prop_rand_lower_bound`: Lemma 4 (`lemma:proprandlower`,
  `main.tex:274-286`), showing no randomized algorithm achieves competitive ratio `< 6 / 5`.
* `Papers.arxiv_2509_19914.randChoiceAlg_isPropCompetitive`: Theorem 1 (`thm:proprandupper`,
  `main.tex:315-334`), showing `RandChoice` achieves competitive ratio at most `4 / 3`.
-/

public section

namespace Papers.arxiv_2509_19914

open scoped ENNReal

/-! ### Fact: Yao's Principle (`fact:yao`, `main.tex:265-270`) -/

/-- **Yao's Principle** (`fact:yao`, `main.tex:265-270`) for online maximization problems:
if under a finite-support distribution `ν` on instances with positive expected optimal value,
every deterministic algorithm `A` satisfies `c · 𝔼_ν[v(A)] ≤ 𝔼_ν[v(Opt)]` (`c ≥ 1`), then any
randomized algorithm `μ : PMF Det` that is `c'`-competitive in expectation on the support of `ν`
satisfies `c ≤ c'`. -/
theorem yao_principle {Det Inst ι : Type*} [Fintype ι]
    (val : Det → Inst → ℝ) (opt : Inst → ℝ) (ν : PMF ι) (inst : ι → Inst)
    {c c' : ℝ} (hc : 1 ≤ c) (hc' : 0 ≤ c')
    (hval_nonneg : ∀ A i, 0 ≤ val A (inst i))
    (hval_le : ∀ A i, val A (inst i) ≤ opt (inst i))
    (hopt_pos : 0 < ∑ i : ι, (ν i).toReal * opt (inst i))
    (hyao : ∀ A : Det,
      c * ∑ i : ι, (ν i).toReal * val A (inst i) ≤ ∑ i : ι, (ν i).toReal * opt (inst i))
    (μ : PMF Det)
    (hcomp : ∀ i ∈ ν.support, opt (inst i) ≤ c' * ∑' A : Det, (μ A).toReal * val A (inst i)) :
    c ≤ c' := by
  have hsum_val : ∀ i : ι, Summable (fun A : Det => (μ A).toReal * val A (inst i)) := fun i =>
    Summable.of_nonneg_of_le
      (fun A => mul_nonneg ENNReal.toReal_nonneg (hval_nonneg A i))
      (fun A => mul_le_mul_of_nonneg_left (hval_le A i) ENNReal.toReal_nonneg)
      ((RandAlg.summable_toReal_pmf μ).mul_right (opt (inst i)))
  have hsum_term : ∀ i : ι,
      Summable (fun A : Det => (ν i).toReal * ((μ A).toReal * val A (inst i))) := fun i =>
    (hsum_val i).mul_left (ν i).toReal
  have hfubini :
      ∑ i : ι, (ν i).toReal * (∑' A : Det, (μ A).toReal * val A (inst i)) =
        ∑' A : Det, (μ A).toReal * (∑ i : ι, (ν i).toReal * val A (inst i)) := by
    calc ∑ i : ι, (ν i).toReal * (∑' A : Det, (μ A).toReal * val A (inst i))
        = ∑ i : ι, ∑' A : Det, (ν i).toReal * ((μ A).toReal * val A (inst i)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [tsum_mul_left]
      _ = ∑' A : Det, ∑ i : ι, (ν i).toReal * ((μ A).toReal * val A (inst i)) :=
          (Summable.tsum_finsetSum fun i _ => hsum_term i).symm
      _ = ∑' A : Det, (μ A).toReal * (∑ i : ι, (ν i).toReal * val A (inst i)) := by
          refine tsum_congr fun A => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
  have hsum_det : Summable
      (fun A : Det => (μ A).toReal * (∑ i : ι, (ν i).toReal * val A (inst i))) := by
    have h1 := summable_sum (s := Finset.univ) fun i _ => hsum_term i
    refine h1.congr fun A => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hupper :
      c * (∑ i : ι, (ν i).toReal * (∑' A : Det, (μ A).toReal * val A (inst i))) ≤
        ∑ i : ι, (ν i).toReal * opt (inst i) := by
    rw [hfubini, ← tsum_mul_left]
    have hrew : (fun A : Det => c * ((μ A).toReal * ∑ i : ι, (ν i).toReal * val A (inst i))) =
        fun A : Det => (μ A).toReal * (c * ∑ i : ι, (ν i).toReal * val A (inst i)) := by
      ext A; ring
    rw [hrew]
    calc ∑' A : Det, (μ A).toReal * (c * ∑ i : ι, (ν i).toReal * val A (inst i))
        ≤ ∑' A : Det, (μ A).toReal * (∑ i : ι, (ν i).toReal * opt (inst i)) :=
          (hsum_det.mul_left c |>.congr fun A => by ring).tsum_le_tsum
            (fun A => mul_le_mul_of_nonneg_left (hyao A) ENNReal.toReal_nonneg)
            ((RandAlg.summable_toReal_pmf μ).mul_right _)
      _ = (∑' A : Det, (μ A).toReal) * (∑ i : ι, (ν i).toReal * opt (inst i)) := tsum_mul_right
      _ = ∑ i : ι, (ν i).toReal * opt (inst i) := by rw [RandAlg.tsum_toReal_pmf, one_mul]
  have hlower :
      ∑ i : ι, (ν i).toReal * opt (inst i) ≤
        c' * (∑ i : ι, (ν i).toReal * (∑' A : Det, (μ A).toReal * val A (inst i))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : i ∈ ν.support
    · have hci := hcomp i hi
      have hν_nn : 0 ≤ (ν i).toReal := ENNReal.toReal_nonneg
      have hmul := mul_le_mul_of_nonneg_left hci hν_nn
      linarith
    · have hzero : ν i = 0 := not_not.mp ((PMF.mem_support_iff ν i).not.mp hi)
      simp [hzero]
  have hc_pos : 0 < c := by linarith
  have hcomb : c * (∑ i : ι, (ν i).toReal * opt (inst i)) ≤
      c' * (∑ i : ι, (ν i).toReal * opt (inst i)) := by
    calc c * (∑ i : ι, (ν i).toReal * opt (inst i))
        ≤ c * (c' * ∑ i : ι, (ν i).toReal * ∑' A : Det, (μ A).toReal * val A (inst i)) :=
          mul_le_mul_of_nonneg_left hlower hc_pos.le
      _ = c' * (c * ∑ i : ι, (ν i).toReal * ∑' A : Det, (μ A).toReal * val A (inst i)) := by ring
      _ ≤ c' * (∑ i : ι, (ν i).toReal * opt (inst i)) :=
          mul_le_mul_of_nonneg_left hupper hc'
  nlinarith

/-! ### Lemma 4 (`lemma:proprandlower`, `main.tex:274-286`) -/

/-- **Lemma 4** (`lemma:proprandlower`, `main.tex:274-286`): no randomized algorithm for the
proportional online unbounded knapsack problem with removal can be `c`-competitive in expectation
for `c < 6 / 5`. -/
theorem prop_rand_lower_bound (μ : RandAlg) {c : ℝ} (hc : μ.IsPropCompetitive c) :
    (6 / 5 : ℝ) ≤ c := by
  by_contra hlt
  push Not at hlt
  have hc_pos : 0 < c := by linarith [hc.one_le]
  let ε : ℝ := min (1 / 24) ((6 - 5 * c) / (24 * c))
  have hε0 : 0 < ε := by
    apply lt_min (by norm_num)
    exact div_pos (by linarith) (by positivity)
  have hε12 : ε < 1 / 12 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hε_bound : ε ≤ (6 - 5 * c) / (24 * c) := min_le_right _ _
  let ν : PMF Bool := Cslib.Probability.PMF.uniformOfFintype Bool
  let inst : Bool → List Item :=
    fun b => if b then propLowerInst1 ε hε0 hε12 else propLowerInst2 ε hε0 hε12
  have hν_toReal : ∀ b : Bool, (ν b).toReal = 1 / 2 := fun b => by
    simp [ν, Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv]
  have hopt_eq : ∀ b : Bool, optValue (inst b) = 1 := fun b => by
    cases b
    · exact optValue_propLowerInst2 hε0 hε12
    · exact optValue_propLowerInst1 hε0 hε12
  have hopt_sum : ∑ b : Bool, (ν b).toReal * optValue (inst b) = 1 := by
    rw [Fintype.sum_bool]
    simp only [hν_toReal, hopt_eq]
    norm_num
  have hdenom_pos : 0 < 5 / 6 + 2 * ε := by linarith
  have hdenom_le_one : 5 / 6 + 2 * ε ≤ 1 := by linarith
  let cε : ℝ := (5 / 6 + 2 * ε)⁻¹
  have hcε_ge_one : 1 ≤ cε := (one_le_inv₀ hdenom_pos).mpr hdenom_le_one
  have hyao : ∀ A : DetAlg,
      cε * ∑ b : Bool, (ν b).toReal * totalValue (A.run (inst b)) ≤
        ∑ b : Bool, (ν b).toReal * optValue (inst b) := by
    intro A
    rw [hopt_sum, Fintype.sum_bool]
    simp only [hν_toReal, inst, ↓reduceIte, Bool.false_eq_true]
    have hle1 : totalValue (A.run (propLowerInst1 ε hε0 hε12)) ≤ 1 :=
      A.totalValue_run_le_one_of_isProportional (isProportionalInstance_propLowerInst1 hε0 hε12)
    have hle2 : totalValue (A.run (propLowerInst2 ε hε0 hε12)) ≤ 1 :=
      A.totalValue_run_le_one_of_isProportional (isProportionalInstance_propLowerInst2 hε0 hε12)
    have havg : 1 / 2 * totalValue (A.run (propLowerInst1 ε hε0 hε12)) +
        1 / 2 * totalValue (A.run (propLowerInst2 ε hε0 hε12)) ≤ 5 / 6 + 2 * ε := by
      rcases prop_det_two_instances_cases A hε0 hε12 with h2 | h1 <;> linarith
    calc cε * (1 / 2 * totalValue (A.run (propLowerInst1 ε hε0 hε12)) +
          1 / 2 * totalValue (A.run (propLowerInst2 ε hε0 hε12)))
        ≤ cε * (5 / 6 + 2 * ε) :=
          mul_le_mul_of_nonneg_left havg (by positivity)
      _ = 1 := inv_mul_cancel₀ hdenom_pos.ne'
  have hcε_le_c : cε ≤ c :=
    yao_principle (fun A I => totalValue (A.run I)) optValue ν inst hcε_ge_one hc_pos.le
      (fun A b => A.totalValue_run_nonneg (inst b))
      (fun A b => A.totalValue_run_le_optValue (inst b))
      (by rw [hopt_sum]; norm_num)
      hyao μ
      (fun b _ => by
        rw [← RandAlg.expectedValue_eq]
        cases b
        · exact hc.bound (isProportionalInstance_propLowerInst2 hε0 hε12)
        · exact hc.bound (isProportionalInstance_propLowerInst1 hε0 hε12))
  have h1 : 1 ≤ c * (5 / 6 + 2 * ε) := by
    have hmul := mul_le_mul_of_nonneg_right hcε_le_c hdenom_pos.le
    rwa [inv_mul_cancel₀ hdenom_pos.ne'] at hmul
  have h2 : 2 * c * ε ≤ (6 - 5 * c) / 12 := by
    have h3 := mul_le_mul_of_nonneg_left hε_bound (show 0 ≤ 2 * c by linarith)
    have h4 : 2 * c * ((6 - 5 * c) / (24 * c)) = (6 - 5 * c) / 12 := by
      field_simp [hc_pos.ne']
      ring
    linarith
  linarith

/-- Competitive ratio form of Lemma 4 (`lemma:proprandlower`, `main.tex:274-286`). -/
theorem prop_rand_competitiveRatio_ge (μ : RandAlg) :
    ENNReal.ofReal (6 / 5) ≤ μ.propCompetitiveRatio :=
  RandAlg.le_propCompetitiveRatio_of_forall fun _ hc => prop_rand_lower_bound μ hc

/-- General randomized lower bound of `6 / 5` noted in Table 1 (`main.tex:147, 161`), following
immediately from the proportional case. -/
theorem gen_rand_lower_bound (μ : RandAlg) {c : ℝ} (hc : μ.IsCompetitive c) :
    (6 / 5 : ℝ) ≤ c :=
  prop_rand_lower_bound μ hc.toIsPropCompetitive

/-! ### Auxiliary order-splitting and value-bound lemmas for Theorem 1 -/

private theorem list_mem_two_split {α : Type*} {l : List α} {a b : α}
    (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) :
    (∃ l₁ l₂, l = l₁ ++ b :: l₂ ∧ a ∈ l₁) ∨ (∃ l₁ l₂, l = l₁ ++ a :: l₂ ∧ b ∈ l₁) := by
  induction l with
  | nil => exact (List.not_mem_nil ha).elim
  | cons x xs ih =>
    by_cases hxa : x = a
    · subst hxa
      have hb_xs : b ∈ xs := (List.mem_cons.mp hb).resolve_left hne.symm
      obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hb_xs
      exact Or.inl ⟨x :: l₁, l₂, rfl, List.mem_cons_self⟩
    · by_cases hxb : x = b
      · subst hxb
        have ha_xs : a ∈ xs := (List.mem_cons.mp ha).resolve_left hne
        obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem ha_xs
        exact Or.inr ⟨x :: l₁, l₂, rfl, List.mem_cons_self⟩
      · have ha_xs : a ∈ xs := (List.mem_cons.mp ha).resolve_left (Ne.symm hxa)
        have hb_xs : b ∈ xs := (List.mem_cons.mp hb).resolve_left (Ne.symm hxb)
        rcases ih ha_xs hb_xs with ⟨l₁, l₂, rfl, ha1⟩ | ⟨l₁, l₂, rfl, hb1⟩
        · exact Or.inl ⟨x :: l₁, l₂, rfl, List.mem_cons_of_mem x ha1⟩
        · exact Or.inr ⟨x :: l₁, l₂, rfl, List.mem_cons_of_mem x hb1⟩

private theorem a1_ge_half {I : List Item} (hprop : IsProportionalInstance I)
    (hnogood : ∀ x ∈ I, ¬isGood x.weight) (hne : I ≠ []) :
    1 / 2 ≤ totalValue (randChoiceA1.run I) := by
  cases a1Inv_run hnogood with
  | empty h0 _ => exact (hne h0).elim
  | small s hs hK hs_mem _ _ =>
    rw [hK, isSmall_fill hs, totalValue_cons, totalValue_singleton, (hprop.mem hs_mem).eq]
    linarith [isSmall_gt hs]
  | medium m hm hK hm_mem _ _ =>
    rw [hK, isMedium_fill hm, totalValue_singleton, (hprop.mem hm_mem).eq]
    linarith [isMedium_gt hm]
  | large l hl hK hl_mem _ _ _ =>
    rw [hK, isLarge_fill hl, totalValue_singleton, (hprop.mem hl_mem).eq]
    linarith [isLarge_ge hl]
  | pair s b hs hb _ hK hs_mem hb_mem _ _ =>
    rw [hK, totalValue_cons, totalValue_singleton, (hprop.mem hs_mem).eq, (hprop.mem hb_mem).eq]
    rcases hb with hm | hl
    · linarith [isSmall_gt hs, isMedium_gt hm]
    · linarith [isSmall_gt hs, isLarge_ge hl]

private theorem a1_ge_two_thirds_of_exists_small {I : List Item}
    (hprop : IsProportionalInstance I) (hnogood : ∀ x ∈ I, ¬isGood x.weight)
    (hS : ∃ x ∈ I, isSmall x.weight) :
    2 / 3 ≤ totalValue (randChoiceA1.run I) := by
  obtain ⟨x₀, hx₀, hx₀S⟩ := hS
  cases a1Inv_run hnogood with
  | empty h0 _ => rw [h0] at hx₀; exact (List.not_mem_nil hx₀).elim
  | small s hs hK hs_mem _ _ =>
    rw [hK, isSmall_fill hs, totalValue_cons, totalValue_singleton, (hprop.mem hs_mem).eq]
    linarith [isSmall_gt hs]
  | medium _ _ _ _ hnoS _ => exact (hnoS x₀ hx₀ hx₀S).elim
  | large _ _ _ _ hnoS _ _ => exact (hnoS x₀ hx₀ hx₀S).elim
  | pair s b hs hb _ hK hs_mem hb_mem _ _ =>
    rw [hK, totalValue_cons, totalValue_singleton, (hprop.mem hs_mem).eq, (hprop.mem hb_mem).eq]
    rcases hb with hm | hl
    · linarith [isSmall_gt hs, isMedium_gt hm]
    · linarith [isSmall_gt hs, isLarge_ge hl]

private theorem a2_ge_five_eighths_of_exists_SL {I : List Item}
    (hprop : IsProportionalInstance I) (hnogood : ∀ x ∈ I, ¬isGood x.weight)
    (hSL : ∃ x ∈ I, isSmall x.weight ∨ isLarge x.weight) :
    5 / 8 ≤ totalValue (randChoiceA2.run I) := by
  obtain ⟨x₀, hx₀, hx₀SL⟩ := hSL
  cases a2Inv_run hnogood with
  | empty h0 _ => rw [h0] at hx₀; exact (List.not_mem_nil hx₀).elim
  | large l hl hK hl_mem _ =>
    rw [hK, isLarge_fill hl, totalValue_singleton, (hprop.mem hl_mem).eq]
    exact isLarge_ge hl
  | small s hs hK hs_mem _ _ =>
    rw [hK, isSmall_fill hs, totalValue_cons, totalValue_singleton, (hprop.mem hs_mem).eq]
    linarith [isSmall_gt hs]
  | medium _ _ _ _ hnoL hnoS _ =>
    rcases hx₀SL with hS | hL
    · exact (hnoS x₀ hx₀ hS).elim
    · exact (hnoL x₀ hx₀ hL).elim
  | pair s l hs hl _ hK hs_mem hl_mem =>
    rw [hK, totalValue_cons, totalValue_singleton, (hprop.mem hs_mem).eq, (hprop.mem hl_mem).eq]
    linarith [isSmall_gt hs, isLarge_ge hl]

private theorem exists_opt_pair_of_gt_three_fourths {I : List Item}
    (hprop : IsProportionalInstance I) (hnogood : ∀ x ∈ I, ¬isGood x.weight)
    (hopt : 3 / 4 < optValue I) :
    ∃ s b : Item, s ∈ I ∧ b ∈ I ∧ isSmall s.weight ∧
      (isMedium b.weight ∨ isLarge b.weight) ∧
      s.weight + b.weight ≤ 1 ∧ optValue I = s.weight + b.weight := by
  obtain ⟨S, hS, hSval⟩ := exists_optSolution I
  have hSw : totalWeight S = optValue I := by
    rw [← hSval, totalValue_eq_totalWeight_of_isProportional (fun x hx => hprop.mem (hS.mem hx))]
  have hall_gt : ∀ x ∈ S, 1 / 3 < x.weight := fun x hx => by
    rcases category_cases x.weight with hxg | hxS | hxM | hxL
    · exact (hnogood x (hS.mem hx) hxg).elim
    · exact isSmall_gt hxS
    · linarith [isMedium_gt hxM]
    · linarith [isLarge_ge hxL]
  have hall_lt : ∀ x ∈ S, x.weight < 3 / 4 := fun x hx => by
    rcases category_cases x.weight with hxg | hxS | hxM | hxL
    · exact (hnogood x (hS.mem hx) hxg).elim
    · linarith [isSmall_lt hxS]
    · linarith [isMedium_lt hxM]
    · exact isLarge_lt hxL
  have hcard_lt3 : S.card < 3 := by
    by_contra hge
    have hge3 : 3 ≤ S.card := by omega
    have hSne : S ≠ 0 := by intro h0; rw [h0, Multiset.card_zero] at hge3; omega
    obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hSne
    obtain ⟨T₁, rfl⟩ := Multiset.exists_cons_of_mem ha
    have hT1_ge2 : 2 ≤ T₁.card := by rw [Multiset.card_cons] at hge3; omega
    have hT1ne : T₁ ≠ 0 := by intro h0; rw [h0, Multiset.card_zero] at hT1_ge2; omega
    obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero hT1ne
    obtain ⟨T₂, rfl⟩ := Multiset.exists_cons_of_mem hb
    have hT2_ge1 : 1 ≤ T₂.card := by rw [Multiset.card_cons] at hT1_ge2; omega
    have hT2ne : T₂ ≠ 0 := by intro h0; rw [h0, Multiset.card_zero] at hT2_ge1; omega
    obtain ⟨c, hc⟩ := Multiset.exists_mem_of_ne_zero hT2ne
    have haw := hall_gt a (Multiset.mem_cons_self a _)
    have hbw := hall_gt b (Multiset.mem_cons_of_mem (Multiset.mem_cons_self b _))
    have hcw := hall_gt c (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hc))
    have htot := hS.weight_le_one
    rw [totalWeight_cons, totalWeight_cons] at htot
    linarith [totalWeight_le_of_mem hc]
  have hcard_ne0 : S.card ≠ 0 := by
    intro h0
    rw [Multiset.card_eq_zero.mp h0, totalWeight_zero] at hSw
    linarith
  have hcard_ne1 : S.card ≠ 1 := by
    intro h1
    obtain ⟨a, rfl⟩ := Multiset.card_eq_one.mp h1
    rw [totalWeight_singleton] at hSw
    linarith [hall_lt a (Multiset.mem_singleton_self a)]
  have hcard_eq2 : S.card = 2 := by omega
  have hSne : S ≠ 0 := by intro h0; rw [h0, Multiset.card_zero] at hcard_eq2; omega
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hSne
  obtain ⟨T, rfl⟩ := Multiset.exists_cons_of_mem ha
  have hT1 : T.card = 1 := by rw [Multiset.card_cons] at hcard_eq2; omega
  obtain ⟨b, rfl⟩ := Multiset.card_eq_one.mp hT1
  have haI : a ∈ I := hS.mem (Multiset.mem_cons_self a {b})
  have hbI : b ∈ I := hS.mem (Multiset.mem_cons_of_mem (Multiset.mem_singleton_self b))
  have hsum_eq : a.weight + b.weight = optValue I := by
    simpa [totalWeight_cons, totalWeight_singleton] using hSw
  have hsum_le : a.weight + b.weight ≤ 1 := by
    simpa [totalWeight_cons, totalWeight_singleton] using hS.weight_le_one
  rcases category_cases a.weight with hag | haS | haM | haL
  · exact (hnogood a haI hag).elim
  · rcases category_cases b.weight with hbg | hbS | hbM | hbL
    · exact (hnogood b hbI hbg).elim
    · linarith [isSmall_lt haS, isSmall_lt hbS]
    · exact ⟨a, b, haI, hbI, haS, Or.inl hbM, hsum_le, hsum_eq.symm⟩
    · exact ⟨a, b, haI, hbI, haS, Or.inr hbL, hsum_le, hsum_eq.symm⟩
  · rcases category_cases b.weight with hbg | hbS | hbM | hbL
    · exact (hnogood b hbI hbg).elim
    · exact ⟨b, a, hbI, haI, hbS, Or.inl haM, by linarith, by linarith⟩
    · linarith [isMedium_gt haM, isMedium_gt hbM]
    · linarith [isMedium_gt haM, isLarge_ge hbL]
  · rcases category_cases b.weight with hbg | hbS | hbM | hbL
    · exact (hnogood b hbI hbg).elim
    · exact ⟨b, a, hbI, haI, hbS, Or.inr haL, by linarith, by linarith⟩
    · linarith [isLarge_ge haL, isMedium_gt hbM]
    · linarith [isLarge_ge haL, isLarge_ge hbL]

/-! ### Theorem 1 (`thm:proprandupper`, `main.tex:315-334`) -/

/-- **Theorem 1** (`thm:proprandupper`, `main.tex:315-334`): `RandChoice` achieves a competitive
ratio in expectation of at most `4 / 3` on proportional instances. -/
theorem randChoiceAlg_isPropCompetitive : randChoiceAlg.IsPropCompetitive (4 / 3) := by
  classical
  rw [RandAlg.isPropCompetitive_iff]
  refine ⟨by norm_num, fun I hprop => ?_⟩
  rw [randChoiceAlg_expectedValue]
  by_cases hI_nil : I = []
  · subst hI_nil; simp
  -- Step 1: If `I` contains a good item `g ∈ G`, both `A₁` and `A₂` achieve at least `3 / 4`.
  by_cases hgood : ∃ x ∈ I, isGood x.weight
  · obtain ⟨g₁, hg₁I, hg₁G, hrun₁⟩ :=
      a1_runFrom_good_exists [] 0 I (fun _ h => (List.not_mem_nil h).elim) hgood
    obtain ⟨g₂, hg₂I, hg₂G, hrun₂⟩ :=
      a2_runFrom_good_exists [] 0 I (fun _ h => (List.not_mem_nil h).elim) hgood
    rw [← DetAlg.run_eq_runFrom] at hrun₁ hrun₂
    have hv₁ : 3 / 4 ≤ totalValue (randChoiceA1.run I) := by
      rw [hrun₁, totalValue_fill, Item.cumValue_eq_cumWeight_of_isProportional (hprop.mem hg₁I)]
      exact isGood_cumWeight_ge hg₁G
    have hv₂ : 3 / 4 ≤ totalValue (randChoiceA2.run I) := by
      rw [hrun₂, totalValue_fill, Item.cumValue_eq_cumWeight_of_isProportional (hprop.mem hg₂I)]
      exact isGood_cumWeight_ge hg₂G
    have hopt := optValue_le_one_of_isProportional hprop
    linarith
  have hnogood : ∀ x ∈ I, ¬isGood x.weight := fun x hx hxg => hgood ⟨x, hx, hxg⟩
  -- Step 2: If all items are in `M`, both `A₁` and `A₂` keep the largest item and are optimal.
  by_cases hSL : ∃ x ∈ I, isSmall x.weight ∨ isLarge x.weight
  · -- Step 3: If `optValue I ≤ 3 / 4`, then `A₁ ≥ 1 / 2` and `A₂ ≥ 5 / 8`, so `E ≥ 9 / 16`.
    by_cases hopt34 : optValue I ≤ 3 / 4
    · have h1 := a1_ge_half hprop hnogood hI_nil
      have h2 := a2_ge_five_eighths_of_exists_SL hprop hnogood hSL
      linarith
    -- Step 4: `optValue I > 3 / 4`, so `opt = {s, b}` with `s ∈ S` and `b ∈ M ∪ L`.
    push Not at hopt34
    obtain ⟨s, b, hsI, hbI, hsS, hbML, hsb_le, hopt_eq⟩ :=
      exists_opt_pair_of_gt_three_fourths hprop hnogood hopt34
    have hopt1 : optValue I ≤ 1 := optValue_le_one_of_isProportional hprop
    rcases hbML with hbM | hbL
    · -- Case 1: `b ∈ M`.
      have h2 : 5 / 8 ≤ totalValue (randChoiceA2.run I) :=
        a2_ge_five_eighths_of_exists_SL hprop hnogood hSL
      have h1 : 1 / 3 + b.weight ≤ totalValue (randChoiceA1.run I) := by
        cases a1Inv_run hnogood with
        | empty h0 _ => exact (hI_nil h0).elim
        | small _ _ _ _ _ hnoM => exact (hnoM b hbI hbM).elim
        | medium _ _ _ _ hnoS _ => exact (hnoS s hsI hsS).elim
        | large _ _ _ _ hnoS _ _ => exact (hnoS s hsI hsS).elim
        | pair s' b' hs' _ _ hK hs'_mem hb'_mem _ hmaxM =>
          rw [hK, totalValue_cons, totalValue_singleton, (hprop.mem hs'_mem).eq,
            (hprop.mem hb'_mem).eq]
          have hbb' : b.weight ≤ b'.weight := hmaxM b hbI hbM
          linarith [isSmall_gt hs']
      have hratio : 20 / 21 * optValue I ≤ totalValue (randChoiceA1.run I) := by
        rw [hopt_eq]
        linarith [isSmall_lt hsS, isMedium_gt hbM, h1]
      have h2_scaled : 5 / 8 * optValue I ≤ totalValue (randChoiceA2.run I) := by
        nlinarith [hopt1, h2]
      linarith
    · -- `b ∈ L`: split on whether `s` arrives before `b` or `b` arrives before `s`.
      have hne_sb : s ≠ b := by
        intro heq
        have hw := congrArg Item.weight heq
        linarith [isSmall_lt hsS, isLarge_ge hbL]
      rcases list_mem_two_split hsI hbI hne_sb with ⟨P₁, P₂, hsplit, hsP₁⟩ | ⟨P₁, P₂, hsplit, hbP₁⟩
      · -- Case 2: `b ∈ L` and `s` arrives before `b`.
        have h2 : 5 / 8 ≤ totalValue (randChoiceA2.run I) :=
          a2_ge_five_eighths_of_exists_SL hprop hnogood hSL
        have hP₁_nogood : ∀ y ∈ P₁, ¬isGood y.weight := fun y hy =>
          hnogood y (hsplit ▸ List.mem_append_left _ hy)
        have hP₂_nogood : ∀ y ∈ P₂, ¬isGood y.weight := fun y hy =>
          hnogood y (hsplit ▸ List.mem_append_right _ (List.mem_cons_of_mem b hy))
        have hnoP₁ : ¬∃ y ∈ P₁, isGood y.weight := by
          rintro ⟨y, hy, hyg⟩; exact hP₁_nogood y hy hyg
        have hb_nogood : ¬isGood b.weight := hnogood b hbI
        have hP₁_run : randChoiceA1.run I =
            randChoiceA1.runFrom (P₁ ++ [b]) (randChoiceA1.step P₁ (randChoiceA1.run P₁) b) P₂ := by
          rw [hsplit, DetAlg.run_append, DetAlg.runFrom_cons]
        have hstep_pair : ∃ s₁ b₁ : Item, isSmall s₁.weight ∧
            (isMedium b₁.weight ∨ isLarge b₁.weight) ∧ b.weight ≤ b₁.weight ∧
            randChoiceA1.step P₁ (randChoiceA1.run P₁) b = s₁ ::ₘ {b₁} := by
          cases a1Inv_run hP₁_nogood with
          | empty h0 _ => rw [h0] at hsP₁; exact (List.not_mem_nil hsP₁).elim
          | small s₁ hs₁ hK₁ _ hminS _ =>
            rw [hK₁]
            rw [a1Step_fill hnoP₁ hb_nogood (not_isGood_of_isSmall hs₁),
              a1FillStep_small_large_fit hs₁ hbL (by linarith [hminS s hsP₁ hsS, hsb_le])]
            exact ⟨s₁, b, hs₁, Or.inr hbL, le_rfl, pair_comm_item b s₁⟩
          | medium _ _ _ _ hnoS _ => exact (hnoS s hsP₁ hsS).elim
          | large _ _ _ _ hnoS _ _ => exact (hnoS s hsP₁ hsS).elim
          | pair s₁ b₁ hs₁ hb₁ _ hK₁ _ _ hminS _ =>
            rw [hK₁, a1Step_pair hnoP₁ hb_nogood hs₁ hb₁]
            obtain ⟨b', hb', hle, heq⟩ := a1PairStep_of_not_lt (s := s₁) hb₁ hbL
              (by linarith [hminS s hsP₁ hsS, hsb_le])
            exact ⟨s₁, b', hs₁, hb', hle, heq⟩
        obtain ⟨s₁, b₁, hs₁, hb₁, hbb₁, hstep_eq⟩ := hstep_pair
        have hP₁b_nogood : ∀ y ∈ P₁ ++ [b], ¬isGood y.weight := fun y hy => by
          rcases List.mem_append.mp hy with hy1 | hyb
          · exact hP₁_nogood y hy1
          · rw [List.mem_singleton.mp hyb]; exact hb_nogood
        obtain ⟨s', b', hs', _, hb₁b', hfinal⟩ :=
          a1_pair_mono (P₁ ++ [b]) s₁ b₁ P₂ hP₁b_nogood hP₂_nogood hs₁ hb₁
        have hA1_eq : randChoiceA1.run I = s' ::ₘ {b'} := by
          rw [hP₁_run, hstep_eq, hfinal]
        have hA1_valid := randChoiceA1.isValidSolution_run I
        have hs'_mem : s' ∈ I := hA1_valid.mem (hA1_eq ▸ Multiset.mem_cons_self s' {b'})
        have hb'_mem : b' ∈ I := hA1_valid.mem
          (hA1_eq ▸ Multiset.mem_cons_of_mem (Multiset.mem_singleton_self b'))
        have h1 : 23 / 24 ≤ totalValue (randChoiceA1.run I) := by
          rw [hA1_eq, totalValue_cons, totalValue_singleton, (hprop.mem hs'_mem).eq,
            (hprop.mem hb'_mem).eq]
          linarith [isSmall_gt hs', isLarge_ge hbL, hbb₁, hb₁b']
        linarith
      · -- Case 3: `b ∈ L` and `b` arrives before `s`.
        have h1 : 2 / 3 ≤ totalValue (randChoiceA1.run I) :=
          a1_ge_two_thirds_of_exists_small hprop hnogood ⟨s, hsI, hsS⟩
        have hP₁_nogood : ∀ y ∈ P₁, ¬isGood y.weight := fun y hy =>
          hnogood y (hsplit ▸ List.mem_append_left _ hy)
        have hP₂_nogood : ∀ y ∈ P₂, ¬isGood y.weight := fun y hy =>
          hnogood y (hsplit ▸ List.mem_append_right _ (List.mem_cons_of_mem s hy))
        have hnoP₁ : ¬∃ y ∈ P₁, isGood y.weight := by
          rintro ⟨y, hy, hyg⟩; exact hP₁_nogood y hy hyg
        have hs_nogood : ¬isGood s.weight := hnogood s hsI
        have hP₁_run : randChoiceA2.run I =
            randChoiceA2.runFrom (P₁ ++ [s]) (randChoiceA2.step P₁ (randChoiceA2.run P₁) s) P₂ := by
          rw [hsplit, DetAlg.run_append, DetAlg.runFrom_cons]
        have hstep_pair : ∃ s₁ l₁ : Item, isSmall s₁.weight ∧ isLarge l₁.weight ∧
            randChoiceA2.step P₁ (randChoiceA2.run P₁) s = s₁ ::ₘ {l₁} := by
          cases a2Inv_run hP₁_nogood with
          | empty h0 _ => rw [h0] at hbP₁; exact (List.not_mem_nil hbP₁).elim
          | large l₁ hl₁ hK₁ _ hminL =>
            rw [hK₁]
            rw [a2Step_fill hnoP₁ hs_nogood (not_isGood_of_isLarge hl₁),
              a2FillStep_large_small_fit hl₁ hsS (by linarith [hminL b hbP₁ hbL, hsb_le])]
            exact ⟨s, l₁, hsS, hl₁, rfl⟩
          | small _ _ _ _ hnoL _ => exact (hnoL b hbP₁ hbL).elim
          | medium _ _ _ _ hnoL _ _ => exact (hnoL b hbP₁ hbL).elim
          | pair s₁ l₁ hs₁ hl₁ _ hK₁ _ _ =>
            rw [hK₁, a2Step_pair hnoP₁ hs_nogood hs₁ hl₁]
            exact ⟨s₁, l₁, hs₁, hl₁, rfl⟩
        obtain ⟨s₁, l₁, hs₁, hl₁, hstep_eq⟩ := hstep_pair
        have hP₁s_nogood : ∀ y ∈ P₁ ++ [s], ¬isGood y.weight := fun y hy => by
          rcases List.mem_append.mp hy with hy1 | hys
          · exact hP₁_nogood y hy1
          · rw [List.mem_singleton.mp hys]; exact hs_nogood
        have hA2_eq : randChoiceA2.run I = s₁ ::ₘ {l₁} := by
          rw [hP₁_run, hstep_eq, a2_pair_const (P₁ ++ [s]) s₁ l₁ P₂ hP₁s_nogood hP₂_nogood hs₁ hl₁]
        have hA2_valid := randChoiceA2.isValidSolution_run I
        have hs₁_mem : s₁ ∈ I := hA2_valid.mem (hA2_eq ▸ Multiset.mem_cons_self s₁ {l₁})
        have hl₁_mem : l₁ ∈ I := hA2_valid.mem
          (hA2_eq ▸ Multiset.mem_cons_of_mem (Multiset.mem_singleton_self l₁))
        have h2 : 23 / 24 ≤ totalValue (randChoiceA2.run I) := by
          rw [hA2_eq, totalValue_cons, totalValue_singleton, (hprop.mem hs₁_mem).eq,
            (hprop.mem hl₁_mem).eq]
          linarith [isSmall_gt hs₁, isLarge_ge hl₁]
        linarith
  · -- All items of `I` lie in `M = (1 / 2, 5 / 8)`: both strategies keep the maximum item.
    have hallM : ∀ x ∈ I, isMedium x.weight := fun x hx => by
      rcases category_cases x.weight with hxg | hxS | hxM | hxL
      · exact (hnogood x hx hxg).elim
      · exact (hSL ⟨x, hx, Or.inl hxS⟩).elim
      · exact hxM
      · exact (hSL ⟨x, hx, Or.inr hxL⟩).elim
    have hopt_le_of_max : ∀ m : Item, m ∈ I → (∀ y ∈ I, y.weight ≤ m.weight) →
        optValue I ≤ m.weight := by
      intro m hmI hmax
      obtain ⟨S, hS, hSval⟩ := exists_optSolution I
      have hcard : S.card ≤ 1 := by
        by_contra hgt
        have hge2 : 2 ≤ S.card := by omega
        have hSne : S ≠ 0 := by intro h0; rw [h0, Multiset.card_zero] at hge2; omega
        obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hSne
        obtain ⟨T, rfl⟩ := Multiset.exists_cons_of_mem ha
        have hTne : T ≠ 0 := by
          intro h0; rw [h0, Multiset.card_cons, Multiset.card_zero] at hge2; omega
        obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero hTne
        have haw := isMedium_gt (hallM a (hS.mem (Multiset.mem_cons_self a T)))
        have hbw := isMedium_gt (hallM b (hS.mem (Multiset.mem_cons_of_mem hb)))
        have hw := hS.weight_le_one
        rw [totalWeight_cons] at hw
        linarith [totalWeight_le_of_mem hb]
      rw [← hSval]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with hc0 | hc1
      · rw [Multiset.card_eq_zero.mp hc0, totalValue_zero]; exact m.weight_pos.le
      · obtain ⟨a, rfl⟩ := Multiset.card_eq_one.mp hc1
        rw [totalValue_singleton, (hprop.mem (hS.mem (Multiset.mem_singleton_self a))).eq]
        exact hmax a (hS.mem (Multiset.mem_singleton_self a))
    have hA1_ge : optValue I ≤ totalValue (randChoiceA1.run I) := by
      cases a1Inv_run hnogood with
      | empty h0 _ => exact (hI_nil h0).elim
      | small s hs _ hs_mem _ _ => exact (hSL ⟨s, hs_mem, Or.inl hs⟩).elim
      | medium m hm hK hm_mem _ hmax =>
        rw [hK, isMedium_fill hm, totalValue_singleton, (hprop.mem hm_mem).eq]
        exact hopt_le_of_max m hm_mem (fun y hy => hmax y hy (hallM y hy))
      | large l hl _ hl_mem _ _ _ => exact (hSL ⟨l, hl_mem, Or.inr hl⟩).elim
      | pair s _ hs _ _ _ hs_mem _ _ _ => exact (hSL ⟨s, hs_mem, Or.inl hs⟩).elim
    have hA2_ge : optValue I ≤ totalValue (randChoiceA2.run I) := by
      cases a2Inv_run hnogood with
      | empty h0 _ => exact (hI_nil h0).elim
      | large l hl _ hl_mem _ => exact (hSL ⟨l, hl_mem, Or.inr hl⟩).elim
      | small s hs _ hs_mem _ _ => exact (hSL ⟨s, hs_mem, Or.inl hs⟩).elim
      | medium m hm hK hm_mem _ _ hmax =>
        rw [hK, isMedium_fill hm, totalValue_singleton, (hprop.mem hm_mem).eq]
        exact hopt_le_of_max m hm_mem (fun y hy => hmax y hy (hallM y hy))
      | pair s _ hs _ _ _ hs_mem _ => exact (hSL ⟨s, hs_mem, Or.inl hs⟩).elim
    linarith [optValue_nonneg I]

/-- Competitive ratio form of Theorem 1 (`thm:proprandupper`, `main.tex:315-334`). -/
theorem randChoiceAlg_propCompetitiveRatio_le :
    randChoiceAlg.propCompetitiveRatio ≤ ENNReal.ofReal (4 / 3) :=
  RandAlg.propCompetitiveRatio_le_of_isPropCompetitive randChoiceAlg_isPropCompetitive

/-- Non-vacuity witness confirming the proportional problem definitions and algorithms are
jointly inhabited on a non-degenerate multi-item proportional instance. -/
theorem nonvacuity_proportional :
    ∃ I : List Item, I.length = 2 ∧ IsProportionalInstance I ∧ optValue I = 1 ∧
      0 < totalValue (simpleAlg.run I) ∧ 0 < randChoiceAlg.expectedValue I := by
  let x₁ : Item := Item.prop (1 / 3) (by norm_num) (by norm_num)
  let x₂ : Item := Item.prop (2 / 3) (by norm_num) (by norm_num)
  have hprop : IsProportionalInstance [x₁, x₂] := by
    rw [isProportionalInstance_iff]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> exact Item.isProportional_prop _ _
  have hopt_pos : 0 < optValue [x₁, x₂] := optValue_pos_of_ne_nil (by simp)
  refine ⟨[x₁, x₂], rfl, hprop, ?_, ?_, ?_⟩
  · apply le_antisymm (optValue_le_one_of_isProportional hprop)
    have hvalid : IsValidSolution [x₁, x₂] (x₁ ::ₘ {x₂}) := by
      rw [isValidSolution_iff]
      refine ⟨fun x hx => ?_, ?_⟩
      · simp only [Multiset.mem_cons, Multiset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp [x₁, x₂]
      · simp only [totalWeight_cons, totalWeight_singleton, x₁, x₂, Item.weight_prop]
        norm_num
    have hle := totalValue_le_optValue hvalid
    simp only [totalValue_cons, totalValue_singleton, x₁, x₂, Item.value_prop] at hle
    linarith
  · have hbound := simpleAlg_isPropCompetitive.bound hprop
    linarith
  · have hbound := randChoiceAlg_isPropCompetitive.bound hprop
    linarith

end Papers.arxiv_2509_19914
