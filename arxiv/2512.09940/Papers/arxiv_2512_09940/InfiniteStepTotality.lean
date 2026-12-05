module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Johnston, "Totalities of Infinite
   Sets", arXiv:2512.09940 (v2), https://arxiv.org/abs/2512.09940. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Instances.CantorSet
public import Mathlib.Topology.Order.Basic
public import Papers.arxiv_2512_09940.Defs

import Mathlib.Analysis.Real.Cardinality

/-!
# Real-Valued Set Totality from an Infinite-Step Process

Formalizes the step-by-step infinite-step totality construction and Step 1 examples from
Section 4 ("Real-Valued Set Totality from an Infinite-Step Process", lines 257–286 and 294) of
William Johnston, *Totalities of Infinite Sets* (`arXiv:2512.09940v2`).

## Main definitions

- `StepOmegaIdx`, `CanOpenIntervalCoverLT`, `infStepTotality`, `infStep1Totality`.

## Main results

- `canOpenIntervalCoverLT_iff_volume_lt`, `isTotality_infStepTotality`, `infStepTotality_refines`,
  and the five Step 1 examples (`infStep1Totality_cantorSet`, `infStep1Totality_Icc_zero_one`,
  `infStep1Totality_Ioi_zero`, `infStep1Totality_Iio_zero_union_Ioi_one`, `infStep1Totality_univ`).

## Implementation notes

- Shared helper declarations exported for sibling modules include
  `volume_compl_eq_top_of_volume_lt_top`, `volume_eq_top_of_volume_compl_lt_top`,
  `exists_dyadic_in_Ico_of_lt`, `UncountableStepSpec`, `uncountableStepSpec_of`,
  `infStepTotality_uncountable_gt_negOne`, `totality_same_class`, `not_countable_cantorSet`,
  `not_countable_Ioo`, and `volume_cantorSet`.

## Source correspondence

- `TotalitiesOfInfiniteSetsArXiv.tex`, Section 4 (lines 257–294).
-/

public section

namespace Papers.arxiv_2512_09940

open Set MeasureTheory Filter
open scoped Cardinal ENNReal NNReal Topology

/-! ### Index Type `StepOmegaIdx`, Order, and Order Topology -/

noncomputable section

/-- Index type for infinite totality labels `Ω_s` (`Ω_{-1}`, `Ω_a`, `Ω_M`, `Ω_{M-a}`). -/
inductive StepOmegaIdx : Type
  | negOne
  | low (a : ℝ≥0)
  | mid
  | highSub (a : ℝ≥0)
  deriving DecidableEq

end

namespace StepOmegaIdx

/-- Order-preserving embedding of `StepOmegaIdx` into `ℤ ×ₗ ℝ`. -/
def toLex : StepOmegaIdx → ℤ ×ₗ ℝ
  | .negOne => _root_.toLex (0, 0)
  | .low a => _root_.toLex (1, (a : ℝ))
  | .mid => _root_.toLex (2, 0)
  | .highSub a => _root_.toLex (3, -(a : ℝ))

theorem toLex_injective : Function.Injective toLex := fun x y h ↦ by
  cases x <;> cases y <;>
    simp only [toLex, Equiv.apply_eq_iff_eq, Prod.mk.injEq, neg_inj, NNReal.coe_inj] at h
  all_goals first | rfl | (rcases h with ⟨_, h2⟩; subst h2; rfl) |
    (rcases h with ⟨h1, _⟩; norm_num at h1)

end StepOmegaIdx

/-- Linear order on `StepOmegaIdx` induced by `StepOmegaIdx.toLex`. -/
noncomputable scoped instance instLinearOrderStepOmegaIdx : LinearOrder StepOmegaIdx :=
  LinearOrder.lift' StepOmegaIdx.toLex StepOmegaIdx.toLex_injective

/-- Order topology on `StepOmegaIdx`. -/
noncomputable scoped instance instTopologicalSpaceStepOmegaIdx : TopologicalSpace StepOmegaIdx :=
  Preorder.topology StepOmegaIdx

scoped instance instOrderTopologyStepOmegaIdx : OrderTopology StepOmegaIdx := ⟨rfl⟩

/-- Order topology on `TotalityVal StepOmegaIdx`. -/
noncomputable scoped instance instTopologicalSpaceTotalityValStepOmegaIdx :
    TopologicalSpace (TotalityVal StepOmegaIdx) := Preorder.topology (TotalityVal StepOmegaIdx)

scoped instance instOrderTopologyTotalityValStepOmegaIdx :
    OrderTopology (TotalityVal StepOmegaIdx) := ⟨rfl⟩

namespace StepOmegaIdx

@[simp] theorem negOne_lt_low (a : ℝ≥0) : StepOmegaIdx.negOne < .low a :=
  by change toLex .negOne < toLex (.low a); simp [toLex, Prod.Lex.lt_iff]
@[simp] theorem negOne_lt_mid : StepOmegaIdx.negOne < .mid :=
  by change toLex .negOne < toLex .mid; simp [toLex, Prod.Lex.lt_iff]
@[simp] theorem negOne_lt_highSub (a : ℝ≥0) : StepOmegaIdx.negOne < .highSub a :=
  by change toLex .negOne < toLex (.highSub a); simp [toLex, Prod.Lex.lt_iff]
@[simp] theorem low_lt_low_iff {a b : ℝ≥0} : StepOmegaIdx.low a < .low b ↔ a < b :=
  by change toLex (.low a) < toLex (.low b) ↔ a < b; simp [toLex, Prod.Lex.lt_iff]
@[simp] theorem low_le_low_iff {a b : ℝ≥0} : StepOmegaIdx.low a ≤ .low b ↔ a ≤ b :=
  by change toLex (.low a) ≤ toLex (.low b) ↔ a ≤ b; simp [toLex, Prod.Lex.le_iff]
@[simp] theorem low_lt_mid (a : ℝ≥0) : StepOmegaIdx.low a < .mid :=
  by change toLex (.low a) < toLex .mid; simp [toLex, Prod.Lex.lt_iff]
@[simp] theorem low_lt_highSub (a b : ℝ≥0) : StepOmegaIdx.low a < .highSub b :=
  by change toLex (.low a) < toLex (.highSub b); simp [toLex, Prod.Lex.lt_iff]
@[simp] theorem mid_lt_highSub (a : ℝ≥0) : StepOmegaIdx.mid < .highSub a :=
  by change toLex .mid < toLex (.highSub a); simp [toLex, Prod.Lex.lt_iff]
@[simp] theorem highSub_lt_highSub_iff {a b : ℝ≥0} : StepOmegaIdx.highSub a < .highSub b ↔ b < a :=
  by change toLex (.highSub a) < toLex (.highSub b) ↔ b < a; simp [toLex, Prod.Lex.lt_iff]
@[simp] theorem highSub_le_highSub_iff {a b : ℝ≥0} : StepOmegaIdx.highSub a ≤ .highSub b ↔ b ≤ a :=
  by change toLex (.highSub a) ≤ toLex (.highSub b) ↔ b ≤ a; simp [toLex, Prod.Lex.le_iff]

end StepOmegaIdx

/-! ### Open Interval Cover Predicate and Lebesgue Outer Measure Equivalence -/

/-- `A : Set ℝ` can be covered by a countable family of open intervals `(l i, r i)` whose total
sum of lengths is strictly less than `b : ℝ≥0∞`. -/
def CanOpenIntervalCoverLT (A : Set ℝ) (b : ℝ≥0∞) : Prop :=
  ∃ (l r : ℕ → ℝ), A ⊆ ⋃ i, Set.Ioo (l i) (r i) ∧ (∑' i, ENNReal.ofReal (r i - l i)) < b

private theorem open_connectedComponentIn_eq_Ioo {U : Set ℝ} (hUo : IsOpen U)
    (hUt : volume U < ⊤) {x : ℝ} (hx : x ∈ U) :
    connectedComponentIn U x =
      Set.Ioo (sInf (connectedComponentIn U x)) (sSup (connectedComponentIn U x)) := by
  set C : Set ℝ := connectedComponentIn U x
  have hCo : IsOpen C := by
    rw [isOpen_iff_mem_nhds]; intro y hy
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUo y (connectedComponentIn_subset U x hy)
    show C ∈ 𝓝 y; rw [show C = connectedComponentIn U y from connectedComponentIn_eq hy]
    exact Filter.mem_of_superset (Metric.ball_mem_nhds y hε) <|
      (Real.ball_eq_Ioo y ε ▸ isPreconnected_Ioo).subset_connectedComponentIn
        (Metric.mem_ball_self hε) hball
  have hnot_min : ∀ a, (∀ y ∈ C, a ≤ y) → a ∉ C := fun a ha hm ↦ by
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hCo a hm
    have hmem : a - ε / 2 ∈ Metric.ball a ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
    linarith [ha _ (hb hmem)]
  have hnot_max : ∀ c, (∀ y ∈ C, y ≤ c) → c ∉ C := fun c hc hm ↦ by
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hCo c hm
    have hmem : c + ε / 2 ∈ Metric.ball c ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
    linarith [hc _ (hb hmem)]
  have hCne : C.Nonempty := ⟨x, mem_connectedComponentIn hx⟩
  have hCvol : volume C < ⊤ := (measure_mono (connectedComponentIn_subset U x)).trans_lt hUt
  have hCpre : IsPreconnected C := isPreconnected_connectedComponentIn
  rcases hCpre.mem_intervals with h | h | h | h | h | h | h | h | h | h
  · obtain ⟨_, hz⟩ := hCne; rw [h] at hz
    exact absurd (by rw [h]; exact ⟨le_rfl, hz.1.trans hz.2⟩)
      (hnot_min _ fun _ hy ↦ by rw [h] at hy; exact hy.1)
  · obtain ⟨_, hz⟩ := hCne; rw [h] at hz
    exact absurd (by rw [h]; exact ⟨le_rfl, hz.1.trans_lt hz.2⟩)
      (hnot_min _ fun _ hy ↦ by rw [h] at hy; exact hy.1)
  · obtain ⟨_, hz⟩ := hCne; rw [h] at hz
    exact absurd (by rw [h]; exact ⟨hz.1.trans_le hz.2, le_rfl⟩)
      (hnot_max _ fun _ hy ↦ by rw [h] at hy; exact hy.2)
  · exact h
  · exact absurd (by rw [h]; exact le_rfl) (hnot_min _ fun _ hy ↦ by rw [h] at hy; exact hy)
  · rw [h, Real.volume_Ioi] at hCvol; exact (lt_irrefl ⊤ hCvol).elim
  · exact absurd (by rw [h]; exact le_rfl) (hnot_max _ fun _ hy ↦ by rw [h] at hy; exact hy)
  · rw [h, Real.volume_Iio] at hCvol; exact (lt_irrefl ⊤ hCvol).elim
  · rw [h, Real.volume_univ] at hCvol; exact (lt_irrefl ⊤ hCvol).elim
  · exact (hCne.ne_empty h).elim

/-- A subset `A : Set ℝ` admits a countable open-interval cover of total length `< b` iff
`MeasureTheory.volume A < b`. -/
theorem canOpenIntervalCoverLT_iff_volume_lt (A : Set ℝ) (b : ℝ≥0∞) :
    CanOpenIntervalCoverLT A b ↔ MeasureTheory.volume A < b := by
  constructor
  · rintro ⟨l, r, hcov, hsum⟩
    calc volume A ≤ volume (⋃ i, Set.Ioo (l i) (r i)) := measure_mono hcov
      _ ≤ ∑' i, volume (Set.Ioo (l i) (r i)) := measure_iUnion_le _
      _ = ∑' i, ENNReal.ofReal (r i - l i) := by simp_rw [Real.volume_Ioo]
      _ < b := hsum
  · intro hAb
    rcases A.eq_empty_or_nonempty with rfl | _
    · exact ⟨0, 0, Set.empty_subset _, by simpa using hAb⟩
    · obtain ⟨U, hAU, hUo, hUb⟩ := Set.exists_isOpen_lt_of_lt A b hAb
      have hUt : volume U < ⊤ := lt_of_lt_of_le hUb le_top
      let 𝒞 : Set (Set ℝ) := connectedComponentIn U '' U
      have h𝒞_disj : 𝒞.PairwiseDisjoint id := by
        rintro _ ⟨x₁, -, rfl⟩ _ ⟨x₂, -, rfl⟩ hne
        exact Set.disjoint_left.mpr fun _ p q ↦
          hne ((connectedComponentIn_eq p).trans (connectedComponentIn_eq q).symm)
      have h𝒞_open : ∀ S ∈ 𝒞, IsOpen S := by
        rintro _ ⟨x, hxU, rfl⟩
        rw [open_connectedComponentIn_eq_Ioo hUo hUt hxU]; exact isOpen_Ioo
      have : Countable 𝒞 := (h𝒞_disj.countable_of_isOpen h𝒞_open fun _ ⟨x, hxU, hx⟩ ↦
        hx ▸ ⟨x, mem_connectedComponentIn hxU⟩).to_subtype
      obtain ⟨e, he⟩ := Countable.exists_injective_nat 𝒞
      classical
      let s : ℕ → Set ℝ := fun i ↦
        if h : ∃ C : 𝒞, e C = i then ((Classical.choose h : 𝒞) : Set ℝ) else ∅
      have hs_Ioo : ∀ i : ℕ, ∃ a c : ℝ, s i = Set.Ioo a c := fun i ↦ by
        by_cases h : ∃ C : 𝒞, e C = i
        · obtain ⟨x, hxU, hxC⟩ := (Classical.choose h).2
          refine ⟨sInf (connectedComponentIn U x), sSup (connectedComponentIn U x), ?_⟩
          simp only [s, h, ↓reduceDIte, ← hxC]; exact open_connectedComponentIn_eq_Ioo hUo hUt hxU
        · exact ⟨0, 0, by simp only [s, h, ↓reduceDIte, Set.Ioo_self]⟩
      choose l r hlr using hs_Ioo
      have hU_eq : (⋃ i : ℕ, s i) = U := by
        refine Subset.antisymm (Set.iUnion_subset fun i ↦ ?_) fun x hxU ↦ ?_
        · by_cases h : ∃ C : 𝒞, e C = i
          · obtain ⟨y, _, hyC⟩ := (Classical.choose h).2
            simpa only [s, h, ↓reduceDIte, ← hyC] using connectedComponentIn_subset U y
          · simp only [s, h, ↓reduceDIte, Set.empty_subset]
        · let C : 𝒞 := ⟨connectedComponentIn U x, x, hxU, rfl⟩
          have hC : ∃ C' : 𝒞, e C' = e C := ⟨C, rfl⟩
          exact Set.mem_iUnion.mpr ⟨e C, by
            simpa only [s, hC, ↓reduceDIte, he (Classical.choose_spec hC)] using
              mem_connectedComponentIn hxU⟩
      have hs_disj : Pairwise fun i j ↦ Disjoint (s i) (s j) := fun i j hij ↦ by
        by_cases hi : ∃ C₁ : 𝒞, e C₁ = i <;> by_cases hj : ∃ C₂ : 𝒞, e C₂ = j <;>
          simp only [s, hi, hj, ↓reduceDIte]
        · exact h𝒞_disj (Classical.choose hi).2 (Classical.choose hj).2 fun hEq ↦ hij
            ((Classical.choose_spec hi).symm.trans
              ((congrArg e (Subtype.ext hEq)).trans (Classical.choose_spec hj)))
        all_goals simp
      refine ⟨l, r, hAU.trans (hU_eq ▸ Set.iUnion_mono fun i ↦ (hlr i).subset), ?_⟩
      calc (∑' i : ℕ, ENNReal.ofReal (r i - l i))
          = ∑' i : ℕ, volume (s i) := by simp_rw [← Real.volume_Ioo, ← hlr]
        _ = volume (⋃ i : ℕ, s i) := (MeasureTheory.measure_iUnion hs_disj fun i ↦
            (hlr i).symm ▸ measurableSet_Ioo).symm
        _ < b := hU_eq ▸ hUb

/-! ### Step `n` Infinite-Step Totality and Step 1 -/

/-- Step `n` totality `|A|_n` on `Set ℝ` (Section 4, lines 281–286 and Footnote 1, line 266). -/
noncomputable def infStepTotality (n : ℕ) (A : Set ℝ) : TotalityVal StepOmegaIdx := by
  classical
  exact if A.Finite then .fin A.ncard
    else if A.Countable then .omega .negOne
    else if hA : ∃ k : ℕ, k < 2 ^ (2 * n) ∧
        CanOpenIntervalCoverLT A (ENNReal.ofReal (((k : ℝ) + 1) / (2 : ℝ) ^ n)) then
      .omega (.low (((Nat.find hA : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n))
    else if hAc : ∃ k : ℕ, k < 2 ^ (2 * n) ∧
        CanOpenIntervalCoverLT Aᶜ (ENNReal.ofReal (((k : ℝ) + 1) / (2 : ℝ) ^ n)) then
      .omega (.highSub (((Nat.find hAc : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n))
    else .omega .mid

/-- Step 1 totality `|A|_1` on `Set ℝ` (Section 4, lines 263–275). -/
@[expose] noncomputable def infStep1Totality (A : Set ℝ) : TotalityVal StepOmegaIdx :=
  infStepTotality 1 A

theorem infStep1Totality_def (A : Set ℝ) : infStep1Totality A = infStepTotality 1 A := rfl

theorem volume_compl_eq_top_of_volume_lt_top {A : Set ℝ} (hA : volume A < ⊤) :
    volume Aᶜ = ⊤ := by
  by_contra hne
  exact lt_irrefl (⊤ : ℝ≥0∞) <| calc
    (⊤ : ℝ≥0∞) = volume (A ∪ Aᶜ) := by rw [Set.union_compl_self, Real.volume_univ]
    _ ≤ volume A + volume Aᶜ := measure_union_le A Aᶜ
    _ < ⊤ := ENNReal.add_lt_top.mpr ⟨hA, lt_top_iff_ne_top.mpr hne⟩

theorem volume_eq_top_of_volume_compl_lt_top {A : Set ℝ} (hAc : volume Aᶜ < ⊤) :
    volume A = ⊤ := by simpa [compl_compl] using volume_compl_eq_top_of_volume_lt_top hAc

private theorem two_pow_two_mul_div (n : ℕ) : ((2 : ℝ) ^ (2 * n)) / (2 : ℝ) ^ n = (2 : ℝ) ^ n := by
  rw [two_mul n, pow_add]; field_simp

private theorem dyadic_upper_le_two_pow {n k : ℕ} (hk : k < 2 ^ (2 * n)) :
    (((k : ℝ) + 1) / (2 : ℝ) ^ n) ≤ (2 : ℝ) ^ n := by
  have hk1 : (k : ℝ) + 1 ≤ (2 : ℝ) ^ (2 * n) := by exact_mod_cast hk
  exact (div_le_div_of_nonneg_right hk1 (by positivity)).trans_eq (two_pow_two_mul_div n)

@[simp] theorem infStepTotality_of_finite {n : ℕ} {A : Set ℝ} (hA : A.Finite) :
    infStepTotality n A = .fin A.ncard := by
  classical
  simp only [infStepTotality, hA, ↓reduceIte]

@[simp] theorem infStepTotality_of_countable_infinite {n : ℕ} {A : Set ℝ}
    (hinf : A.Infinite) (hc : A.Countable) : infStepTotality n A = .omega .negOne := by
  classical
  have hnf : ¬ A.Finite := hinf; simp only [infStepTotality, hnf, hc, ↓reduceIte]

private theorem not_cover_lt_dyadic {n j k : ℕ} {S : Set ℝ}
    (hlo : ENNReal.ofReal ((k : ℝ) / (2 : ℝ) ^ n) ≤ volume S) (hj : j < k) :
    ¬ CanOpenIntervalCoverLT S (ENNReal.ofReal (((j : ℝ) + 1) / (2 : ℝ) ^ n)) := fun hcov ↦ by
  have h1 : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hj
  exact ((canOpenIntervalCoverLT_iff_volume_lt _ _).mp hcov).not_ge
    ((ENNReal.ofReal_le_ofReal (by gcongr)).trans hlo)

theorem infStepTotality_of_uncountable_measure_in_Ico {n k : ℕ} {A : Set ℝ}
    (hu : ¬ A.Countable) (hk : k < 2 ^ (2 * n))
    (hlo : ENNReal.ofReal ((k : ℝ) / (2 : ℝ) ^ n) ≤ MeasureTheory.volume A)
    (hhi : MeasureTheory.volume A < ENNReal.ofReal (((k : ℝ) + 1) / (2 : ℝ) ^ n)) :
    infStepTotality n A = .omega (.low ((k : ℝ≥0) / (2 : ℝ≥0) ^ n)) := by
  classical
  have hnf : ¬ A.Finite := fun hf ↦ hu hf.countable
  have hEx : ∃ j : ℕ, j < 2 ^ (2 * n) ∧
      CanOpenIntervalCoverLT A (ENNReal.ofReal (((j : ℝ) + 1) / (2 : ℝ) ^ n)) :=
    ⟨k, hk, (canOpenIntervalCoverLT_iff_volume_lt _ _).mpr hhi⟩
  have hfind : Nat.find hEx = k := le_antisymm (Nat.find_min' hEx ⟨hk,
    (canOpenIntervalCoverLT_iff_volume_lt _ _).mpr hhi⟩)
    (not_lt.mp fun hlt ↦ not_cover_lt_dyadic hlo hlt (Nat.find_spec hEx).2)
  simp only [infStepTotality, hnf, hu, hEx, ↓reduceDIte, ↓reduceIte, hfind]

theorem infStepTotality_of_uncountable_compl_measure_in_Ico {n k : ℕ} {A : Set ℝ}
    (hu : ¬ A.Countable) (hk : k < 2 ^ (2 * n))
    (hlo : ENNReal.ofReal ((k : ℝ) / (2 : ℝ) ^ n) ≤ MeasureTheory.volume Aᶜ)
    (hhi : MeasureTheory.volume Aᶜ < ENNReal.ofReal (((k : ℝ) + 1) / (2 : ℝ) ^ n)) :
    infStepTotality n A = .omega (.highSub ((k : ℝ≥0) / (2 : ℝ≥0) ^ n)) := by
  classical
  have hnf : ¬ A.Finite := fun hf ↦ hu hf.countable
  have hAt := volume_eq_top_of_volume_compl_lt_top (hhi.trans ENNReal.ofReal_lt_top)
  have hnExA : ¬ ∃ j : ℕ, j < 2 ^ (2 * n) ∧
      CanOpenIntervalCoverLT A (ENNReal.ofReal (((j : ℝ) + 1) / (2 : ℝ) ^ n)) := fun ⟨j, _, hj⟩ ↦
    not_lt_of_ge le_top <| (hAt ▸ (canOpenIntervalCoverLT_iff_volume_lt _ _).mp hj).trans
      ENNReal.ofReal_lt_top
  have hExC : ∃ j : ℕ, j < 2 ^ (2 * n) ∧
      CanOpenIntervalCoverLT Aᶜ (ENNReal.ofReal (((j : ℝ) + 1) / (2 : ℝ) ^ n)) :=
    ⟨k, hk, (canOpenIntervalCoverLT_iff_volume_lt _ _).mpr hhi⟩
  have hfind : Nat.find hExC = k := le_antisymm (Nat.find_min' hExC ⟨hk,
    (canOpenIntervalCoverLT_iff_volume_lt _ _).mpr hhi⟩)
    (not_lt.mp fun hlt ↦ not_cover_lt_dyadic hlo hlt (Nat.find_spec hExC).2)
  simp only [infStepTotality, hnf, hu, hnExA, hExC, ↓reduceDIte, ↓reduceIte, hfind]

theorem infStepTotality_of_uncountable_mid {n : ℕ} {A : Set ℝ} (hu : ¬ A.Countable)
    (hA : ENNReal.ofReal ((2 : ℝ) ^ n) ≤ MeasureTheory.volume A)
    (hAc : ENNReal.ofReal ((2 : ℝ) ^ n) ≤ MeasureTheory.volume Aᶜ) :
    infStepTotality n A = .omega .mid := by
  classical
  have hnf : ¬ A.Finite := fun hf ↦ hu hf.countable
  have hnEx : ∀ S : Set ℝ, ENNReal.ofReal ((2 : ℝ) ^ n) ≤ volume S →
      ¬ ∃ j : ℕ, j < 2 ^ (2 * n) ∧
        CanOpenIntervalCoverLT S (ENNReal.ofReal (((j : ℝ) + 1) / (2 : ℝ) ^ n)) :=
    fun _ hS ⟨j, hj, hjcov⟩ ↦ not_lt_of_ge hS (((canOpenIntervalCoverLT_iff_volume_lt _ _).mp
      hjcov).trans_le (ENNReal.ofReal_le_ofReal (dyadic_upper_le_two_pow hj)))
  simp only [infStepTotality, hnf, hu, hnEx A hA, hnEx Aᶜ hAc, ↓reduceDIte, ↓reduceIte]

theorem exists_dyadic_in_Ico_of_lt {n : ℕ} {S : Set ℝ}
    (hS : volume S < ENNReal.ofReal ((2 : ℝ) ^ n)) :
    ∃ k : ℕ, k < 2 ^ (2 * n) ∧ ENNReal.ofReal ((k : ℝ) / (2 : ℝ) ^ n) ≤ volume S ∧
      volume S < ENNReal.ofReal (((k : ℝ) + 1) / (2 : ℝ) ^ n) := by
  classical
  have hpos : 0 < 2 ^ (2 * n) := pow_pos (by norm_num) (2 * n)
  have hEx : ∃ k : ℕ, k < 2 ^ (2 * n) ∧
      volume S < ENNReal.ofReal (((k : ℝ) + 1) / (2 : ℝ) ^ n) :=
    ⟨2 ^ (2 * n) - 1, Nat.sub_lt hpos zero_lt_one, by
      rwa [show ((2 ^ (2 * n) - 1 : ℕ) : ℝ) + 1 = (2 : ℝ) ^ (2 * n) by
        exact_mod_cast Nat.sub_add_cancel hpos, two_pow_two_mul_div]⟩
  let k := Nat.find hEx; have hk := Nat.find_spec hEx; refine ⟨k, hk.1, ?_, hk.2⟩
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · simp [hk0]
  · have hge : ENNReal.ofReal ((((k - 1 : ℕ) : ℝ) + 1) / (2 : ℝ) ^ n) ≤ volume S :=
      not_lt.mp fun hlt ↦ Nat.find_min hEx (Nat.sub_lt hkpos zero_lt_one)
        ⟨lt_trans (Nat.sub_lt hkpos zero_lt_one) hk.1, hlt⟩
    rwa [show (((k - 1 : ℕ) : ℝ) + 1) = (k : ℝ) by exact_mod_cast Nat.sub_add_cancel hkpos] at hge

/-- Case classification for `infStepTotality n A` when `A : Set ℝ` is uncountable. -/
inductive UncountableStepSpec (n : ℕ) (A : Set ℝ) : Prop
  | low (k : ℕ) (hk : k < 2 ^ (2 * n)) (hlo : ENNReal.ofReal ((k : ℝ) / (2 : ℝ) ^ n) ≤ volume A)
      (hhi : volume A < ENNReal.ofReal (((k : ℝ) + 1) / (2 : ℝ) ^ n))
      (heq : infStepTotality n A = .omega (.low ((k : ℝ≥0) / (2 : ℝ≥0) ^ n)))
  | highSub (k : ℕ) (hk : k < 2 ^ (2 * n))
      (hlo : ENNReal.ofReal ((k : ℝ) / (2 : ℝ) ^ n) ≤ volume Aᶜ)
      (hhi : volume Aᶜ < ENNReal.ofReal (((k : ℝ) + 1) / (2 : ℝ) ^ n))
      (heq : infStepTotality n A = .omega (.highSub ((k : ℝ≥0) / (2 : ℝ≥0) ^ n)))
  | mid (hA : ENNReal.ofReal ((2 : ℝ) ^ n) ≤ volume A)
      (hAc : ENNReal.ofReal ((2 : ℝ) ^ n) ≤ volume Aᶜ) (heq : infStepTotality n A = .omega .mid)

theorem uncountableStepSpec_of {n : ℕ} {A : Set ℝ} (hu : ¬ A.Countable) :
    UncountableStepSpec n A := by
  by_cases hA : volume A < ENNReal.ofReal ((2 : ℝ) ^ n)
  · obtain ⟨k, hk, hlo, hhi⟩ := exists_dyadic_in_Ico_of_lt hA
    exact .low k hk hlo hhi (infStepTotality_of_uncountable_measure_in_Ico hu hk hlo hhi)
  · by_cases hAc : volume Aᶜ < ENNReal.ofReal ((2 : ℝ) ^ n)
    · obtain ⟨k, hk, hlo, hhi⟩ := exists_dyadic_in_Ico_of_lt hAc
      exact .highSub k hk hlo hhi
        (infStepTotality_of_uncountable_compl_measure_in_Ico hu hk hlo hhi)
    · exact .mid (not_lt.mp hA) (not_lt.mp hAc)
        (infStepTotality_of_uncountable_mid hu (not_lt.mp hA) (not_lt.mp hAc))

theorem infStepTotality_uncountable_gt_negOne {n : ℕ} {A : Set ℝ} (hu : ¬ A.Countable) :
    TotalityVal.omega .negOne < infStepTotality n A := by
  have h := uncountableStepSpec_of (n := n) hu
  rcases h with ⟨_, _, _, _, heq⟩ | ⟨_, _, _, _, heq⟩ | ⟨_, _, heq⟩ <;> simp [heq]

private theorem infStepTotality_infinite_gt_fin {n m : ℕ} {B : Set ℝ} (hBf : B.Infinite) :
    TotalityVal.fin m < infStepTotality n B := by
  by_cases hBc : B.Countable
  · rw [infStepTotality_of_countable_infinite hBf hBc]; exact TotalityVal.fin_lt_omega _ _
  · exact (TotalityVal.fin_lt_omega m StepOmegaIdx.negOne).trans
      (infStepTotality_uncountable_gt_negOne hBc)

private theorem dyadic_idx_mono {n k₁ k₂ : ℕ} {S₁ S₂ : Set ℝ}
    (hS : volume S₁ ≤ volume S₂) (hlo₁ : ENNReal.ofReal ((k₁ : ℝ) / (2 : ℝ) ^ n) ≤ volume S₁)
    (hhi₂ : volume S₂ < ENNReal.ofReal (((k₂ : ℝ) + 1) / (2 : ℝ) ^ n)) : k₁ ≤ k₂ := by
  by_contra hlt; push Not at hlt
  have hnat : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast hlt
  exact lt_irrefl _ (hS.trans_lt (hhi₂.trans_le
    ((ENNReal.ofReal_le_ofReal (by gcongr)).trans hlo₁)))

/-- At every step `n : ℕ`, `infStepTotality n` satisfies `IsTotality`. -/
theorem isTotality_infStepTotality (n : ℕ) : IsTotality (infStepTotality n) where
  finite_eq _ hA := infStepTotality_of_finite hA
  monotone := by
    intro A B hAB
    by_cases hBf : B.Finite
    · rw [infStepTotality_of_finite (hBf.subset hAB), infStepTotality_of_finite hBf]
      exact TotalityVal.fin_le_fin_iff.mpr (Set.ncard_le_ncard hAB hBf)
    · by_cases hAf : A.Finite
      · rw [infStepTotality_of_finite hAf]; exact (infStepTotality_infinite_gt_fin hBf).le
      · by_cases hBc : B.Countable
        · rw [infStepTotality_of_countable_infinite hAf (hBc.mono hAB),
            infStepTotality_of_countable_infinite hBf hBc]
        · by_cases hAc : A.Countable
          · rw [infStepTotality_of_countable_infinite hAf hAc]
            exact (infStepTotality_uncountable_gt_negOne hBc).le
          · have hvol : volume A ≤ volume B := measure_mono hAB
            have hvolC : volume Bᶜ ≤ volume Aᶜ := measure_mono (Set.compl_subset_compl.mpr hAB)
            rcases uncountableStepSpec_of (n := n) hAc with
              ⟨kA, hkA, hloA, hhiA, heqA⟩ | ⟨kA, hkA, hloA, hhiA, heqA⟩ | ⟨hAge, _, heqA⟩ <;>
            rcases uncountableStepSpec_of (n := n) hBc with
              ⟨kB, hkB, hloB, hhiB, heqB⟩ | ⟨kB, _, hloB, _, heqB⟩ | ⟨_, hBcge, heqB⟩
            · rw [heqA, heqB, TotalityVal.omega_le_omega_iff, StepOmegaIdx.low_le_low_iff]
              gcongr; exact_mod_cast dyadic_idx_mono hvol hloA hhiB
            · rw [heqA, heqB]; simp [(StepOmegaIdx.low_lt_highSub _ _).le]
            · rw [heqA, heqB]; simp [(StepOmegaIdx.low_lt_mid _).le]
            · rw [volume_eq_top_of_volume_compl_lt_top (hhiA.trans ENNReal.ofReal_lt_top)] at hvol
              rw [top_unique hvol] at hhiB
              exact (not_lt_of_ge le_top (hhiB.trans ENNReal.ofReal_lt_top)).elim
            · rw [heqA, heqB, TotalityVal.omega_le_omega_iff, StepOmegaIdx.highSub_le_highSub_iff]
              gcongr; exact_mod_cast dyadic_idx_mono hvolC hloB hhiA
            · exact ((ENNReal.ofReal_le_ofReal (dyadic_upper_le_two_pow hkA)).not_gt
                (hBcge.trans_lt (hvolC.trans_lt hhiA))).elim
            · exact ((ENNReal.ofReal_le_ofReal (dyadic_upper_le_two_pow hkB)).not_gt
                (hAge.trans_lt (hvol.trans_lt hhiB))).elim
            · rw [heqA, heqB]; simp [(StepOmegaIdx.mid_lt_highSub _).le]
            · rw [heqA, heqB]

private theorem dyadic_coarsen {m n k : ℕ} (hmn : m ≤ n) {S : Set ℝ}
    (hlo : ENNReal.ofReal ((k : ℝ) / (2 : ℝ) ^ n) ≤ volume S)
    (hhi : volume S < ENNReal.ofReal (((k : ℝ) + 1) / (2 : ℝ) ^ n)) :
    ENNReal.ofReal (((k / 2 ^ (n - m) : ℕ) : ℝ) / (2 : ℝ) ^ m) ≤ volume S ∧
      volume S < ENNReal.ofReal ((((k / 2 ^ (n - m) : ℕ) : ℝ) + 1) / (2 : ℝ) ^ m) := by
  let d := n - m
  have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ m * (2 : ℝ) ^ d := by rw [← pow_add]; congr 1; omega
  have hdiv : ((k / 2 ^ d : ℕ) : ℝ) * (2 : ℝ) ^ d ≤ (k : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self k (2 ^ d)
  have hsucc : (k : ℝ) + 1 ≤ (((k / 2 ^ d : ℕ) : ℝ) + 1) * (2 : ℝ) ^ d := by
    have hmod := Nat.div_add_mod k (2 ^ d); have hrem :=
      Nat.mod_lt k (pow_pos (by norm_num : 0 < 2) d)
    rw [mul_comm (2 ^ d)] at hmod; exact_mod_cast show k + 1 ≤ (k / 2 ^ d + 1) * 2 ^ d by linarith
  have hp2 := pow_pos (by norm_num : (0 : ℝ) < 2) m
  exact ⟨(ENNReal.ofReal_le_ofReal (by
      rw [hpow, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith)).trans hlo,
    hhi.trans_le (ENNReal.ofReal_le_ofReal (by
      rw [hpow, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith))⟩

private theorem dyadic_coarsen_overflow {m n k : ℕ} (hmn : m ≤ n) {S : Set ℝ}
    (hq : ¬ k / 2 ^ (n - m) < 2 ^ (2 * m))
    (hlo : ENNReal.ofReal ((k : ℝ) / (2 : ℝ) ^ n) ≤ volume S)
    (hhi : volume S < ENNReal.ofReal (((k : ℝ) + 1) / (2 : ℝ) ^ n)) :
    ENNReal.ofReal ((2 : ℝ) ^ m) ≤ volume S := by
  have hnat : (2 : ℝ) ^ (2 * m) ≤ ((k / 2 ^ (n - m) : ℕ) : ℝ) := by exact_mod_cast not_lt.mp hq
  have h2m : (2 : ℝ) ^ m ≤ ((k / 2 ^ (n - m) : ℕ) : ℝ) / (2 : ℝ) ^ m :=
    (two_pow_two_mul_div m).symm.trans_le (div_le_div_of_nonneg_right hnat (by positivity))
  exact (ENNReal.ofReal_le_ofReal h2m).trans (dyadic_coarsen hmn hlo hhi).1

private theorem dyadic_idx_eq_of_low_eq {n kA kB : ℕ}
    (h : (kA : ℝ≥0) / (2 : ℝ≥0) ^ n = (kB : ℝ≥0) / (2 : ℝ≥0) ^ n) : kA = kB := by
  have hR := congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) h
  simp only [NNReal.coe_div, NNReal.coe_pow, NNReal.coe_natCast, NNReal.coe_ofNat] at hR
  exact_mod_cast (div_left_inj₀ (by positivity : (2 : ℝ) ^ n ≠ 0)).mp hR

theorem totality_same_class {f : Set ℝ → TotalityVal StepOmegaIdx}
    (hfin : ∀ {S : Set ℝ}, S.Finite → f S = .fin S.ncard)
    (hcnt : ∀ {S : Set ℝ}, S.Infinite → S.Countable → f S = .omega .negOne)
    (hunc : ∀ {S : Set ℝ}, ¬ S.Countable → TotalityVal.omega .negOne < f S)
    {A B : Set ℝ} (h : f A = f B) :
    (A.Finite ↔ B.Finite) ∧ (A.Finite → A.ncard = B.ncard) ∧ (A.Countable ↔ B.Countable) := by
  have hfin_imp : ∀ X Y : Set ℝ, f X = f Y → X.Finite → Y.Finite ∧ X.ncard = Y.ncard := by
    intro X Y hXY hXf; rw [hfin hXf] at hXY
    by_cases hYf : Y.Finite
    · rw [hfin hYf, TotalityVal.fin.injEq] at hXY; exact ⟨hYf, hXY⟩
    · by_cases hYc : Y.Countable
      · rw [hcnt hYf hYc] at hXY; cases hXY
      · exact ((TotalityVal.fin_lt_omega X.ncard .negOne |>.trans (hunc hYc)).ne hXY).elim
  have hcnt_imp : ∀ X Y : Set ℝ, f X = f Y → X.Countable → Y.Countable := fun X Y hXY hXc ↦ by
    by_cases hXf : X.Finite
    · exact (hfin_imp X Y hXY hXf).1.countable
    · rw [hcnt hXf hXc] at hXY; by_contra hYu; exact (hunc hYu).ne hXY
  exact ⟨⟨fun hA ↦ (hfin_imp A B h hA).1, fun hB ↦ (hfin_imp B A h.symm hB).1⟩,
    fun hA ↦ (hfin_imp A B h hA).2, ⟨hcnt_imp A B h, hcnt_imp B A h.symm⟩⟩

/-- Step refinement: for `m ≤ n`, any two sets with equal Step `n` totality have equal Step `m`
totality (Section 4, lines 259–260 and 294). -/
theorem infStepTotality_refines {m n : ℕ} (hmn : m ≤ n) {A B : Set ℝ}
    (h : infStepTotality n A = infStepTotality n B) :
    infStepTotality m A = infStepTotality m B := by
  obtain ⟨hfin, hfin_eq, hcnt⟩ := totality_same_class infStepTotality_of_finite
    infStepTotality_of_countable_infinite (infStepTotality_uncountable_gt_negOne (n := n)) h
  by_cases hAf : A.Finite
  · rw [infStepTotality_of_finite hAf, infStepTotality_of_finite (hfin.mp hAf), hfin_eq hAf]
  · have hBf : B.Infinite := fun hB ↦ hAf (hfin.mpr hB)
    by_cases hAc : A.Countable
    · rw [infStepTotality_of_countable_infinite hAf hAc,
        infStepTotality_of_countable_infinite hBf (hcnt.mp hAc)]
    · have hBc : ¬ B.Countable := fun hB ↦ hAc (hcnt.mpr hB)
      have hp : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ n := by
        exact_mod_cast Nat.pow_le_pow_right (by norm_num) hmn
      rcases uncountableStepSpec_of (n := n) hAc with
        ⟨kA, _, hloA, hhiA, heqA⟩ | ⟨kA, _, hloA, hhiA, heqA⟩ | ⟨hAge, hAcge, heqA⟩ <;>
      rcases uncountableStepSpec_of (n := n) hBc with
        ⟨kB, _, hloB, hhiB, heqB⟩ | ⟨kB, _, hloB, hhiB, heqB⟩ | ⟨hBge, hBcge, heqB⟩ <;>
      try (rw [heqA, heqB] at h; cases h; done)
      · rw [heqA, heqB, TotalityVal.omega.injEq, StepOmegaIdx.low.injEq] at h
        obtain rfl := dyadic_idx_eq_of_low_eq h
        by_cases hq : kA / 2 ^ (n - m) < 2 ^ (2 * m)
        · rw [infStepTotality_of_uncountable_measure_in_Ico hAc hq
              (dyadic_coarsen hmn hloA hhiA).1 (dyadic_coarsen hmn hloA hhiA).2,
            infStepTotality_of_uncountable_measure_in_Ico hBc hq
              (dyadic_coarsen hmn hloB hhiB).1 (dyadic_coarsen hmn hloB hhiB).2]
        · rw [infStepTotality_of_uncountable_mid hAc (dyadic_coarsen_overflow hmn hq hloA hhiA)
              ((volume_compl_eq_top_of_volume_lt_top (hhiA.trans ENNReal.ofReal_lt_top)) ▸ le_top),
            infStepTotality_of_uncountable_mid hBc (dyadic_coarsen_overflow hmn hq hloB hhiB)
              ((volume_compl_eq_top_of_volume_lt_top (hhiB.trans ENNReal.ofReal_lt_top)) ▸ le_top)]
      · rw [heqA, heqB, TotalityVal.omega.injEq, StepOmegaIdx.highSub.injEq] at h
        obtain rfl := dyadic_idx_eq_of_low_eq h
        by_cases hq : kA / 2 ^ (n - m) < 2 ^ (2 * m)
        · rw [infStepTotality_of_uncountable_compl_measure_in_Ico hAc hq
              (dyadic_coarsen hmn hloA hhiA).1 (dyadic_coarsen hmn hloA hhiA).2,
            infStepTotality_of_uncountable_compl_measure_in_Ico hBc hq
              (dyadic_coarsen hmn hloB hhiB).1 (dyadic_coarsen hmn hloB hhiB).2]
        · rw [infStepTotality_of_uncountable_mid hAc
              ((volume_eq_top_of_volume_compl_lt_top (hhiA.trans ENNReal.ofReal_lt_top)) ▸ le_top)
              (dyadic_coarsen_overflow hmn hq hloA hhiA), infStepTotality_of_uncountable_mid hBc
              ((volume_eq_top_of_volume_compl_lt_top (hhiB.trans ENNReal.ofReal_lt_top)) ▸ le_top)
              (dyadic_coarsen_overflow hmn hq hloB hhiB)]
      · rw [infStepTotality_of_uncountable_mid hAc ((ENNReal.ofReal_le_ofReal hp).trans hAge)
            ((ENNReal.ofReal_le_ofReal hp).trans hAcge), infStepTotality_of_uncountable_mid hBc
            ((ENNReal.ofReal_le_ofReal hp).trans hBge) ((ENNReal.ofReal_le_ofReal hp).trans hBcge)]

/-! ### Step 1 Concrete Examples (Section 4, line 275) -/

theorem not_countable_cantorSet : ¬ cantorSet.Countable := by
  intro hc; have : Countable cantorSet := hc.to_subtype
  have hle : (#(ℕ → Bool)) ≤ ℵ₀ := @Cardinal.mk_le_aleph0 _
    (Function.Injective.countable cantorSetEquivNatToBool.symm.injective)
  have hcc : (#(ℕ → Bool)) = 𝔠 := by simp [Cardinal.mk_pi]
  exact Cardinal.aleph0_lt_continuum.not_ge (hcc ▸ hle)

theorem not_countable_Ioo {a b : ℝ} (hab : a < b) : ¬ (Set.Ioo a b).Countable := fun hc ↦
  not_lt_of_ge ((Cardinal.le_aleph0_iff_set_countable.mpr hc).trans' (Cardinal.mk_Ioo_real hab).ge)
    Cardinal.aleph0_lt_continuum

private theorem canOpenIntervalCoverLT_cantor_step {S : Set ℝ} {b : ℝ≥0∞}
    (hS : CanOpenIntervalCoverLT S b) :
    CanOpenIntervalCoverLT ((· / 3) '' S ∪ (fun x ↦ (2 + x) / 3) '' S)
      (ENNReal.ofReal (2 / 3) * b) := by
  rcases hS with ⟨l, r, hcov, hsum⟩
  let l' : ℕ → ℝ := fun j ↦ if j % 2 = 0 then l (j / 2) / 3 else (2 + l (j / 2)) / 3
  let r' : ℕ → ℝ := fun j ↦ if j % 2 = 0 then r (j / 2) / 3 else (2 + r (j / 2)) / 3
  refine ⟨l', r', ?_, ?_⟩
  · rintro x (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) <;> obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov hy)
    · refine Set.mem_iUnion.mpr ⟨2 * i, ?_⟩
      simp only [l', r', show (2 * i) % 2 = 0 by omega, show (2 * i) / 2 = i by omega, ↓reduceIte]
      exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
    · refine Set.mem_iUnion.mpr ⟨2 * i + 1, ?_⟩
      simp only [l', r', show (2 * i + 1) % 2 ≠ 0 by omega,
        show (2 * i + 1) / 2 = i by omega, ↓reduceIte]
      exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
  · have hsplit : (∑' j, ENNReal.ofReal (r' j - l' j)) =
        (∑' i, ENNReal.ofReal (r' (2 * i) - l' (2 * i))) +
        (∑' i, ENNReal.ofReal (r' (2 * i + 1) - l' (2 * i + 1))) :=
      (HasSum.even_add_odd CompleteLattice.summable.hasSum CompleteLattice.summable.hasSum).tsum_eq
    have hp : ∀ i : ℕ, ENNReal.ofReal (r' (2 * i) - l' (2 * i)) =
        ENNReal.ofReal (1 / 3) * ENNReal.ofReal (r i - l i) ∧
        ENNReal.ofReal (r' (2 * i + 1) - l' (2 * i + 1)) =
        ENNReal.ofReal (1 / 3) * ENNReal.ofReal (r i - l i) := fun i ↦ by
      simp only [l', r', show (2 * i) % 2 = 0 by omega, show (2 * i + 1) % 2 ≠ 0 by omega,
        show (2 * i) / 2 = i by omega, show (2 * i + 1) / 2 = i by omega, ↓reduceIte]
      constructor <;> (rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring)
    have h23 : ENNReal.ofReal (1 / 3) + ENNReal.ofReal (1 / 3) = ENNReal.ofReal (2 / 3) := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    rw [hsplit]; simp_rw [(hp _).1, (hp _).2, ENNReal.tsum_mul_left, ← add_mul, h23]
    exact (ENNReal.mul_lt_mul_iff_right (by simp) ENNReal.ofReal_ne_top).mpr hsum

private theorem volume_preCantorSet_le (n : ℕ) :
    volume (preCantorSet n) ≤ ENNReal.ofReal (2 / 3) ^ n := by
  induction n with
  | zero => simp [preCantorSet_zero, Real.volume_Icc]
  | succ n ih =>
    refine le_of_forall_gt fun c hc ↦ ?_
    have hmul : ENNReal.ofReal (3 / 2) * ENNReal.ofReal (2 / 3) = 1 := by
      rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
    have hc_gt : ENNReal.ofReal (2 / 3) ^ n < ENNReal.ofReal (3 / 2) * c := by
      rw [← one_mul (ENNReal.ofReal (2 / 3) ^ n), ← hmul, mul_assoc, ← pow_succ']
      exact (ENNReal.mul_lt_mul_iff_right (by simp) ENNReal.ofReal_ne_top).mpr hc
    have hlt := (canOpenIntervalCoverLT_iff_volume_lt _ _).mp <| preCantorSet_succ n ▸
      canOpenIntervalCoverLT_cantor_step ((canOpenIntervalCoverLT_iff_volume_lt _ _).mpr
        (ih.trans_lt hc_gt))
    rwa [← mul_assoc, mul_comm (ENNReal.ofReal (2 / 3)), hmul, one_mul] at hlt

theorem volume_cantorSet : volume cantorSet = 0 :=
  le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (ENNReal.ofReal_lt_one.mpr (by norm_num)))
    (Filter.Eventually.of_forall fun n ↦
      (measure_mono (Set.iInter_subset preCantorSet n)).trans (volume_preCantorSet_le n))) zero_le

/-- Step 1 example (Section 4, line 275): the Cantor set has `|C|_1 = Ω_0`. -/
theorem infStep1Totality_cantorSet : infStep1Totality cantorSet = .omega (.low 0) := by
  rw [infStep1Totality_def]
  simpa using infStepTotality_of_uncountable_measure_in_Ico (n := 1) (k := 0)
    not_countable_cantorSet (by norm_num) (by simp) (by rw [volume_cantorSet]; norm_num)

/-- Step 1 example (Section 4, line 275): `|[0, 1]|_1 = Ω_1`. -/
theorem infStep1Totality_Icc_zero_one :
    infStep1Totality (Set.Icc (0 : ℝ) 1) = .omega (.low 1) := by
  rw [infStep1Totality_def]
  have hu : ¬ (Set.Icc (0 : ℝ) 1).Countable :=
    fun hc ↦ not_countable_Ioo zero_lt_one (hc.mono Set.Ioo_subset_Icc_self)
  simpa [show ((2 : ℝ≥0) / (2 : ℝ≥0) ^ 1 : ℝ≥0) = 1 by norm_num] using
    infStepTotality_of_uncountable_measure_in_Ico (n := 1) (k := 2) hu (by norm_num)
      (by rw [Real.volume_Icc]; norm_num) (by rw [Real.volume_Icc]; norm_num)

/-- Step 1 example (Section 4, line 275): `|(0, ∞)|_1 = Ω_M`. -/
theorem infStep1Totality_Ioi_zero : infStep1Totality (Set.Ioi (0 : ℝ)) = .omega .mid := by
  rw [infStep1Totality_def]
  have hu : ¬ (Set.Ioi (0 : ℝ)).Countable :=
    fun hc ↦ not_countable_Ioo zero_lt_one (hc.mono fun _ hx ↦ hx.1)
  have hcompl : (Set.Ioi (0 : ℝ))ᶜ = Set.Iic 0 := by ext x; simp
  exact infStepTotality_of_uncountable_mid (n := 1) hu
    (by rw [Real.volume_Ioi]; exact le_top) (by rw [hcompl, Real.volume_Iic]; exact le_top)

/-- Step 1 example (Section 4, line 275): `|(-∞, 0) ∪ (1, ∞)|_1 = Ω_{M - 1}`. -/
theorem infStep1Totality_Iio_zero_union_Ioi_one :
    infStep1Totality (Set.Iio (0 : ℝ) ∪ Set.Ioi 1) = .omega (.highSub 1) := by
  rw [infStep1Totality_def]
  have hu : ¬ (Set.Iio (0 : ℝ) ∪ Set.Ioi 1).Countable :=
    fun hc ↦ not_countable_Ioo (by norm_num : (1 : ℝ) < 2) (hc.mono fun _ hx ↦ Or.inr hx.1)
  have hcompl : (Set.Iio (0 : ℝ) ∪ Set.Ioi 1)ᶜ = Set.Icc (0 : ℝ) 1 := by ext x; simp
  simpa [show ((2 : ℝ≥0) / (2 : ℝ≥0) ^ 1 : ℝ≥0) = 1 by norm_num] using
    infStepTotality_of_uncountable_compl_measure_in_Ico (n := 1) (k := 2) hu (by norm_num)
      (by rw [hcompl, Real.volume_Icc]; norm_num) (by rw [hcompl, Real.volume_Icc]; norm_num)

/-- Step 1 example (Section 4, line 275): `|ℝ|_1 = Ω_{M - 0}`. -/
theorem infStep1Totality_univ : infStep1Totality Set.univ = .omega (.highSub 0) := by
  rw [infStep1Totality_def]
  have hu : ¬ (Set.univ : Set ℝ).Countable :=
    fun hc ↦ not_countable_Ioo zero_lt_one (hc.mono (Set.subset_univ _))
  simpa using infStepTotality_of_uncountable_compl_measure_in_Ico (n := 1) (k := 0)
    hu (by norm_num) (by simp) (by simp)

end Papers.arxiv_2512_09940
