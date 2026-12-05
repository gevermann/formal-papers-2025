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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Algorithm 2 (`RandChoice`): Weight Categories, Strategies `A₁`/`A₂`, and Invariants

Formalization of Algorithm 2 (`alg:proprandalg`, `main.tex:288-314, 340-402`) of Gehnen, Güven,
and Stocker (`arXiv:2509.19914`), defining the four weight categories `G, S, M, L`, the
deterministic strategies `A₁` and `A₂`, their uniform randomized mixture `RandChoice`, and the
execution invariants used in Theorem 1 (`thm:proprandupper`).

## Main definitions

* `Papers.arxiv_2509_19914.isGood`, `isSmall`, `isMedium`, `isLarge`: the four weight
  categories (`main.tex:290, 343-346`).
* `Papers.arxiv_2509_19914.randChoiceA1`, `randChoiceA2`, `randChoiceAlg`: deterministic
  strategies `A₁`, `A₂`, and `RandChoice` (`alg:proprandalg`, `main.tex:340-402`).
* `Papers.arxiv_2509_19914.A1Inv`, `A2Inv`: execution invariants on streams without good items.
-/

public section

namespace Papers.arxiv_2509_19914

/-! ### Weight categories (`main.tex:290, 343-346`) -/

/-- Good weight category `G = [0, 1/3] ∪ [3/8, 1/2] ∪ [3/4, 1]` (`main.tex:290, 343`). -/
def isGood (w : ℝ) : Prop :=
  w ≤ 1 / 3 ∨ (3 / 8 ≤ w ∧ w ≤ 1 / 2) ∨ 3 / 4 ≤ w

/-- Small weight category `S = (1/3, 3/8)` (`main.tex:290, 344`). -/
def isSmall (w : ℝ) : Prop :=
  1 / 3 < w ∧ w < 3 / 8

/-- Medium weight category `M = (1/2, 5/8)` (`main.tex:290, 345`). -/
def isMedium (w : ℝ) : Prop :=
  1 / 2 < w ∧ w < 5 / 8

/-- Large weight category `L = [5/8, 3/4)` (`main.tex:290, 346`). -/
def isLarge (w : ℝ) : Prop :=
  5 / 8 ≤ w ∧ w < 3 / 4

theorem isGood_iff (w : ℝ) : isGood w ↔ w ≤ 1 / 3 ∨ (3 / 8 ≤ w ∧ w ≤ 1 / 2) ∨ 3 / 4 ≤ w :=
  Iff.rfl

theorem isSmall_iff (w : ℝ) : isSmall w ↔ 1 / 3 < w ∧ w < 3 / 8 :=
  Iff.rfl

theorem isMedium_iff (w : ℝ) : isMedium w ↔ 1 / 2 < w ∧ w < 5 / 8 :=
  Iff.rfl

theorem isLarge_iff (w : ℝ) : isLarge w ↔ 5 / 8 ≤ w ∧ w < 3 / 4 :=
  Iff.rfl

theorem isSmall_gt {w : ℝ} (h : isSmall w) : 1 / 3 < w := h.1

theorem isSmall_lt {w : ℝ} (h : isSmall w) : w < 3 / 8 := h.2

theorem isMedium_gt {w : ℝ} (h : isMedium w) : 1 / 2 < w := h.1

theorem isMedium_lt {w : ℝ} (h : isMedium w) : w < 5 / 8 := h.2

theorem isLarge_ge {w : ℝ} (h : isLarge w) : 5 / 8 ≤ w := h.1

theorem isLarge_lt {w : ℝ} (h : isLarge w) : w < 3 / 4 := h.2

theorem not_isGood_of_isSmall {w : ℝ} (h : isSmall w) : ¬isGood w := by
  rintro (h1 | ⟨h2, _⟩ | h3) <;> linarith [h.1, h.2]

theorem not_isGood_of_isLarge {w : ℝ} (h : isLarge w) : ¬isGood w := by
  rintro (h1 | ⟨_, h2⟩ | h3) <;> linarith [h.1, h.2]

theorem category_cases (w : ℝ) :
    isGood w ∨ isSmall w ∨ isMedium w ∨ isLarge w := by
  by_cases h1 : w ≤ 1 / 3
  · exact Or.inl (Or.inl h1)
  · by_cases h2 : w < 3 / 8
    · exact Or.inr (Or.inl ⟨not_le.mp h1, h2⟩)
    · by_cases h3 : w ≤ 1 / 2
      · exact Or.inl (Or.inr (Or.inl ⟨not_lt.mp h2, h3⟩))
      · by_cases h4 : w < 5 / 8
        · exact Or.inr (Or.inr (Or.inl ⟨not_le.mp h3, h4⟩))
        · by_cases h5 : w < 3 / 4
          · exact Or.inr (Or.inr (Or.inr ⟨not_lt.mp h4, h5⟩))
          · exact Or.inl (Or.inr (Or.inr (not_lt.mp h5)))

theorem isGood_cumWeight_ge {x : Item} (hx : isGood x.weight) : 3 / 4 ≤ x.cumWeight := by
  rcases hx with h1 | ⟨h2, h3⟩ | h4
  · rw [Item.cumWeight_eq, Item.maxCopies_eq]
    have h := mul_floor_inv_ge x.weight_pos (n := 3) (by norm_num; exact h1) (by omega)
    norm_num at h
    simpa only [one_div] using h
  · have h2le : 2 ≤ x.maxCopies := x.le_maxCopies_iff.mpr (by norm_num; linarith)
    have h2real : (2 : ℝ) ≤ x.maxCopies := by exact_mod_cast h2le
    rw [Item.cumWeight_eq]
    nlinarith
  · rw [Item.cumWeight_eq]
    have h1real : (1 : ℝ) ≤ x.maxCopies := by exact_mod_cast x.one_le_maxCopies
    nlinarith

theorem isSmall_maxCopies {x : Item} (hx : isSmall x.weight) : x.maxCopies = 2 := by
  have h2 : 2 ≤ x.maxCopies := x.le_maxCopies_iff.mpr (by norm_num; linarith [hx.2])
  have h3 : x.maxCopies < 3 :=
    x.maxCopies_lt_of_inv_lt_weight (by omega) (by norm_num; exact hx.1)
  omega

theorem isMedium_maxCopies {x : Item} (hx : isMedium x.weight) : x.maxCopies = 1 := by
  have h1 : 1 ≤ x.maxCopies := x.one_le_maxCopies
  have h2 : x.maxCopies < 2 :=
    x.maxCopies_lt_of_inv_lt_weight (by omega) (by norm_num; exact hx.1)
  omega

theorem isLarge_maxCopies {x : Item} (hx : isLarge x.weight) : x.maxCopies = 1 := by
  have h1 : 1 ≤ x.maxCopies := x.one_le_maxCopies
  have h2 : x.maxCopies < 2 :=
    x.maxCopies_lt_of_inv_lt_weight (by omega) (by norm_num; linarith [hx.1])
  omega

theorem isSmall_fill {x : Item} (hx : isSmall x.weight) : x.fill = x ::ₘ {x} := by
  rw [Item.fill_eq, isSmall_maxCopies hx, Multiset.replicate_succ, Multiset.replicate_one]

theorem isMedium_fill {x : Item} (hx : isMedium x.weight) : x.fill = {x} := by
  rw [Item.fill_eq, isMedium_maxCopies hx, Multiset.replicate_one]

theorem isLarge_fill {x : Item} (hx : isLarge x.weight) : x.fill = {x} := by
  rw [Item.fill_eq, isLarge_maxCopies hx, Multiset.replicate_one]

private theorem fill_eq_fill_iff {x y : Item} : x.fill = y.fill ↔ x = y := by
  constructor
  · intro h
    have hx : x ∈ y.fill := h ▸ (x.mem_fill_iff x).mpr rfl
    exact (y.mem_fill_iff x).mp hx
  · rintro rfl; rfl

private theorem pair_ne_fill {s b x : Item} (hs : isSmall s.weight)
    (hb : isMedium b.weight ∨ isLarge b.weight) : s ::ₘ {b} ≠ x.fill := by
  intro h
  have hsx : s = x := (x.mem_fill_iff s).mp (h ▸ Multiset.mem_cons_self s {b})
  have hbx : b = x := (x.mem_fill_iff b).mp
    (h ▸ Multiset.mem_cons_of_mem (Multiset.mem_singleton_self b))
  have hsb : s.weight = b.weight := congrArg Item.weight (hsx.trans hbx.symm)
  rcases hb with hm | hl
  · linarith [hs.2, hm.1]
  · linarith [hs.2, hl.1]

private theorem pair_eq_pair_iff {s₁ b₁ s₂ b₂ : Item}
    (hs₁ : isSmall s₁.weight) (hb₂ : isMedium b₂.weight ∨ isLarge b₂.weight) :
    s₁ ::ₘ {b₁} = s₂ ::ₘ {b₂} ↔ s₁ = s₂ ∧ b₁ = b₂ := by
  constructor
  · intro h
    have hs1_mem : s₁ ∈ s₂ ::ₘ {b₂} := h ▸ Multiset.mem_cons_self s₁ {b₁}
    rcases Multiset.mem_cons.mp hs1_mem with rfl | hb2
    · have hsingle : ({b₁} : Multiset Item) = {b₂} := (Multiset.cons_inj_right s₁).mp h
      exact ⟨rfl, Multiset.singleton_inj.mp hsingle⟩
    · have hw := congrArg Item.weight (Multiset.mem_singleton.mp hb2)
      rcases hb₂ with hm | hl
      · linarith [hs₁.2, hm.1]
      · linarith [hs₁.2, hl.1]
  · rintro ⟨rfl, rfl⟩; rfl

theorem pair_comm_item (x y : Item) : x ::ₘ {y} = y ::ₘ {x} :=
  Multiset.pair_comm x y

private theorem singleton_le_fill (x : Item) : ({x} : Multiset Item) ≤ x.fill := by
  rw [Item.fill_eq, ← Multiset.replicate_one]
  exact (Multiset.replicate_le_replicate x).mpr x.one_le_maxCopies

private theorem pair_le_add_replicate_one {K : Multiset Item} {y x : Item}
    (hy : ({y} : Multiset Item) ≤ K) : x ::ₘ {y} ≤ K + Multiset.replicate 1 x := by
  rw [Multiset.replicate_one, add_comm, ← Multiset.singleton_add]
  exact add_le_add_right hy {x}

/-! ### Algorithm 2 (`RandChoice`, `alg:proprandalg`, `main.tex:340-402`) -/

/-- Branch of Strategy `A₁` when the knapsack currently holds `fill(x')` (`x' ∈ S ∪ M ∪ L`). -/
noncomputable def a1FillStep (x' x : Item) : Multiset Item := by
  classical
  exact
    if (isSmall x.weight ∧ (isMedium x'.weight ∨ isLarge x'.weight) ∧
          x.weight + x'.weight ≤ 1) ∨
        (isSmall x'.weight ∧ (isMedium x.weight ∨ isLarge x.weight) ∧
          x.weight + x'.weight ≤ 1) then
      x ::ₘ {x'}
    else if isSmall x.weight ∧ x.weight < x'.weight then x.fill
    else if isMedium x.weight ∧ isMedium x'.weight ∧ x'.weight < x.weight then {x}
    else if isLarge x'.weight ∧ x.weight < x'.weight then {x}
    else x'.fill

/-- Branch of Strategy `A₁` when the knapsack currently holds a pair `{s, b}`. -/
noncomputable def a1PairStep (s b x : Item) : Multiset Item := by
  classical
  exact
    if x.weight < s.weight then x ::ₘ {b}
    else if b.weight < x.weight ∧ x.weight + s.weight ≤ 1 then s ::ₘ {x}
    else s ::ₘ {b}

/-- Branch of Strategy `A₂` when the knapsack currently holds `fill(x')` (`x' ∈ S ∪ M ∪ L`). -/
noncomputable def a2FillStep (x' x : Item) : Multiset Item := by
  classical
  exact
    if (isSmall x.weight ∧ isLarge x'.weight ∧ x.weight + x'.weight ≤ 1) ∨
        (isSmall x'.weight ∧ isLarge x.weight ∧ x.weight + x'.weight ≤ 1) then
      x ::ₘ {x'}
    else if isLarge x.weight ∧ (isSmall x'.weight ∨ isMedium x'.weight) then {x}
    else if isLarge x.weight ∧ x.weight < x'.weight then {x}
    else if isSmall x.weight ∧ (isSmall x'.weight ∨ isMedium x'.weight) ∧
        x.weight < x'.weight then x.fill
    else if isMedium x.weight ∧ isMedium x'.weight ∧ x'.weight < x.weight then {x}
    else x'.fill

/-- Single-step transition of Strategy `A₁` in Algorithm 2 (`main.tex:352-376`). -/
noncomputable def randChoiceA1Step (hist : List Item) (K : Multiset Item) (x : Item) :
    Multiset Item := by
  classical
  exact
    if ∃ y ∈ hist, isGood y.weight then K
    else if isGood x.weight then x.fill
    else if K = 0 then x.fill
    else if hfill : ∃ x' : Item, ¬isGood x'.weight ∧ K = x'.fill then
      a1FillStep hfill.choose x
    else if hpair : ∃ s b : Item, isSmall s.weight ∧
        (isMedium b.weight ∨ isLarge b.weight) ∧ K = s ::ₘ {b} then
      a1PairStep hpair.choose hpair.choose_spec.choose x
    else K

/-- Single-step transition of Strategy `A₂` in Algorithm 2 (`main.tex:379-398`). -/
noncomputable def randChoiceA2Step (hist : List Item) (K : Multiset Item) (x : Item) :
    Multiset Item := by
  classical
  exact
    if ∃ y ∈ hist, isGood y.weight then K
    else if isGood x.weight then x.fill
    else if K = 0 then x.fill
    else if hfill : ∃ x' : Item, ¬isGood x'.weight ∧ K = x'.fill then
      a2FillStep hfill.choose x
    else K

private theorem a1FillStep_subset (x' x : Item) :
    ∃ k : ℕ, a1FillStep x' x ≤ x'.fill + Multiset.replicate k x := by
  classical
  unfold a1FillStep
  split_ifs
  · exact ⟨1, pair_le_add_replicate_one (singleton_le_fill x')⟩
  · exact ⟨x.maxCopies, by rw [Item.fill_eq]; exact le_add_of_nonneg_left (Multiset.zero_le _)⟩
  · exact ⟨1, by simp⟩
  · exact ⟨1, by simp⟩
  · exact ⟨0, by simp⟩

private theorem a1FillStep_weight_le (x' x : Item) : totalWeight (a1FillStep x' x) ≤ 1 := by
  classical
  unfold a1FillStep
  split_ifs with hcond
  · rw [totalWeight_cons, totalWeight_singleton]
    rcases hcond with ⟨_, _, hw⟩ | ⟨_, _, hw⟩ <;> exact hw
  · rw [totalWeight_fill]; exact x.cumWeight_le_one
  · rw [totalWeight_singleton]; exact x.weight_le_one
  · rw [totalWeight_singleton]; exact x.weight_le_one
  · rw [totalWeight_fill]; exact x'.cumWeight_le_one

private theorem a1PairStep_subset (s b x : Item) :
    ∃ k : ℕ, a1PairStep s b x ≤ s ::ₘ {b} + Multiset.replicate k x := by
  classical
  unfold a1PairStep
  split_ifs
  · exact ⟨1, pair_le_add_replicate_one (Multiset.le_cons_self {b} s)⟩
  · rw [pair_comm_item s x]
    exact ⟨1, pair_le_add_replicate_one (by rw [pair_comm_item]; exact Multiset.le_cons_self {s} b)⟩
  · exact ⟨0, by simp⟩

private theorem a1PairStep_weight_le {s b : Item} (hK : totalWeight (s ::ₘ {b}) ≤ 1) (x : Item) :
    totalWeight (a1PairStep s b x) ≤ 1 := by
  classical
  unfold a1PairStep
  split_ifs with hlt hgt
  · rw [totalWeight_cons, totalWeight_singleton] at hK ⊢; linarith
  · rw [totalWeight_cons, totalWeight_singleton]; linarith [hgt.2]
  · exact hK

private theorem a2FillStep_subset (x' x : Item) :
    ∃ k : ℕ, a2FillStep x' x ≤ x'.fill + Multiset.replicate k x := by
  classical
  unfold a2FillStep
  split_ifs
  · exact ⟨1, pair_le_add_replicate_one (singleton_le_fill x')⟩
  · exact ⟨1, by simp⟩
  · exact ⟨1, by simp⟩
  · exact ⟨x.maxCopies, by rw [Item.fill_eq]; exact le_add_of_nonneg_left (Multiset.zero_le _)⟩
  · exact ⟨1, by simp⟩
  · exact ⟨0, by simp⟩

private theorem a2FillStep_weight_le (x' x : Item) : totalWeight (a2FillStep x' x) ≤ 1 := by
  classical
  unfold a2FillStep
  split_ifs with hcond
  · rw [totalWeight_cons, totalWeight_singleton]
    rcases hcond with ⟨_, _, hw⟩ | ⟨_, _, hw⟩ <;> exact hw
  · rw [totalWeight_singleton]; exact x.weight_le_one
  · rw [totalWeight_singleton]; exact x.weight_le_one
  · rw [totalWeight_fill]; exact x.cumWeight_le_one
  · rw [totalWeight_singleton]; exact x.weight_le_one
  · rw [totalWeight_fill]; exact x'.cumWeight_le_one

/-- Deterministic strategy `A₁` of Algorithm 2 (`RandChoice`, `main.tex:293-301, 352-376`). -/
noncomputable def randChoiceA1 : DetAlg where
  step := randChoiceA1Step
  step_subset hist K x := by
    classical
    unfold randChoiceA1Step
    split_ifs with h1 h2 h3 hfill hpair
    · exact ⟨0, by simp⟩
    · exact ⟨x.maxCopies, by rw [Item.fill_eq]; exact le_add_of_nonneg_left (Multiset.zero_le K)⟩
    · exact ⟨x.maxCopies, by rw [Item.fill_eq]; exact le_add_of_nonneg_left (Multiset.zero_le K)⟩
    · obtain ⟨k, hk⟩ := a1FillStep_subset hfill.choose x
      refine ⟨k, hk.trans ?_⟩
      rw [← hfill.choose_spec.2]
    · obtain ⟨k, hk⟩ := a1PairStep_subset hpair.choose hpair.choose_spec.choose x
      refine ⟨k, hk.trans ?_⟩
      rw [← hpair.choose_spec.choose_spec.2.2]
    · exact ⟨0, by simp⟩
  step_weight_le hist K x hK := by
    classical
    unfold randChoiceA1Step
    split_ifs with h1 h2 h3 hfill hpair
    · exact hK
    · rw [totalWeight_fill]; exact x.cumWeight_le_one
    · rw [totalWeight_fill]; exact x.cumWeight_le_one
    · exact a1FillStep_weight_le hfill.choose x
    · exact a1PairStep_weight_le (hpair.choose_spec.choose_spec.2.2 ▸ hK) x
    · exact hK

/-- Deterministic strategy `A₂` of Algorithm 2 (`RandChoice`, `main.tex:302-310, 379-398`). -/
noncomputable def randChoiceA2 : DetAlg where
  step := randChoiceA2Step
  step_subset hist K x := by
    classical
    unfold randChoiceA2Step
    split_ifs with h1 h2 h3 hfill
    · exact ⟨0, by simp⟩
    · exact ⟨x.maxCopies, by rw [Item.fill_eq]; exact le_add_of_nonneg_left (Multiset.zero_le K)⟩
    · exact ⟨x.maxCopies, by rw [Item.fill_eq]; exact le_add_of_nonneg_left (Multiset.zero_le K)⟩
    · obtain ⟨k, hk⟩ := a2FillStep_subset hfill.choose x
      refine ⟨k, hk.trans ?_⟩
      rw [← hfill.choose_spec.2]
    · exact ⟨0, by simp⟩
  step_weight_le hist K x hK := by
    classical
    unfold randChoiceA2Step
    split_ifs with h1 h2 h3 hfill
    · exact hK
    · rw [totalWeight_fill]; exact x.cumWeight_le_one
    · rw [totalWeight_fill]; exact x.cumWeight_le_one
    · exact a2FillStep_weight_le hfill.choose x
    · exact hK

/-- **Algorithm 2** (`RandChoice`, `alg:proprandalg`, `main.tex:340-402`): chooses uniformly at
random between deterministic strategies `A₁` and `A₂`. -/
noncomputable def randChoiceAlg : RandAlg :=
  (Cslib.Probability.PMF.uniformOfFintype Bool).map
    (fun b => if b then randChoiceA1 else randChoiceA2)

theorem randChoiceAlg_expectedValue (I : List Item) :
    randChoiceAlg.expectedValue I =
      (totalValue (randChoiceA1.run I) + totalValue (randChoiceA2.run I)) / 2 :=
  RandAlg.expectedValue_uniform_two randChoiceA1 randChoiceA2 I

/-! ### Step-evaluation helpers for `A₁` and `A₂` -/

private theorem a1Step_of_exists_good {hist : List Item} {K : Multiset Item} {x : Item}
    (h : ∃ y ∈ hist, isGood y.weight) : randChoiceA1.step hist K x = K := by
  classical
  change randChoiceA1Step hist K x = K
  unfold randChoiceA1Step
  simp only [h, ↓reduceIte]

private theorem a2Step_of_exists_good {hist : List Item} {K : Multiset Item} {x : Item}
    (h : ∃ y ∈ hist, isGood y.weight) : randChoiceA2.step hist K x = K := by
  classical
  change randChoiceA2Step hist K x = K
  unfold randChoiceA2Step
  simp only [h, ↓reduceIte]

private theorem a1Step_good {hist : List Item} {K : Multiset Item} {x : Item}
    (hno : ¬∃ y ∈ hist, isGood y.weight) (hx : isGood x.weight) :
    randChoiceA1.step hist K x = x.fill := by
  classical
  change randChoiceA1Step hist K x = x.fill
  unfold randChoiceA1Step
  simp only [hno, hx, ↓reduceIte]

private theorem a2Step_good {hist : List Item} {K : Multiset Item} {x : Item}
    (hno : ¬∃ y ∈ hist, isGood y.weight) (hx : isGood x.weight) :
    randChoiceA2.step hist K x = x.fill := by
  classical
  change randChoiceA2Step hist K x = x.fill
  unfold randChoiceA2Step
  simp only [hno, hx, ↓reduceIte]

private theorem a1_runFrom_of_exists_good (hist : List Item) (K : Multiset Item) (I : List Item)
    (h : ∃ y ∈ hist, isGood y.weight) : randChoiceA1.runFrom hist K I = K := by
  induction I generalizing hist K with
  | nil => exact randChoiceA1.runFrom_nil hist K
  | cons x xs ih =>
    rw [DetAlg.runFrom_cons, a1Step_of_exists_good h]
    exact ih (hist ++ [x]) K (let ⟨y, hy, hyg⟩ := h; ⟨y, List.mem_append_left [x] hy, hyg⟩)

private theorem a2_runFrom_of_exists_good (hist : List Item) (K : Multiset Item) (I : List Item)
    (h : ∃ y ∈ hist, isGood y.weight) : randChoiceA2.runFrom hist K I = K := by
  induction I generalizing hist K with
  | nil => exact randChoiceA2.runFrom_nil hist K
  | cons x xs ih =>
    rw [DetAlg.runFrom_cons, a2Step_of_exists_good h]
    exact ih (hist ++ [x]) K (let ⟨y, hy, hyg⟩ := h; ⟨y, List.mem_append_left [x] hy, hyg⟩)

theorem a1_runFrom_good_exists (hist : List Item) (K : Multiset Item) (I : List Item)
    (hhist : ∀ y ∈ hist, ¬isGood y.weight) (hI : ∃ x ∈ I, isGood x.weight) :
    ∃ x ∈ I, isGood x.weight ∧ randChoiceA1.runFrom hist K I = x.fill := by
  induction I generalizing hist K with
  | nil => obtain ⟨x, hx, _⟩ := hI; exact (List.not_mem_nil hx).elim
  | cons x xs ih =>
    rw [DetAlg.runFrom_cons]
    by_cases hx : isGood x.weight
    · refine ⟨x, List.mem_cons_self, hx, ?_⟩
      have hno : ¬∃ y ∈ hist, isGood y.weight := by rintro ⟨y, hy, hyg⟩; exact hhist y hy hyg
      rw [a1Step_good hno hx]
      exact a1_runFrom_of_exists_good (hist ++ [x]) x.fill xs
        ⟨x, List.mem_append_right hist List.mem_cons_self, hx⟩
    · have hxs : ∃ z ∈ xs, isGood z.weight := by
        obtain ⟨z, hz, hzg⟩ := hI
        rcases List.mem_cons.mp hz with rfl | hmem
        · exact (hx hzg).elim
        · exact ⟨z, hmem, hzg⟩
      have hhist' : ∀ y ∈ hist ++ [x], ¬isGood y.weight := by
        intro y hy
        rcases List.mem_append.mp hy with hyh | hyx
        · exact hhist y hyh
        · rw [List.mem_singleton.mp hyx]; exact hx
      obtain ⟨z, hz, hzg, hrun⟩ := ih (hist ++ [x]) (randChoiceA1.step hist K x) hhist' hxs
      exact ⟨z, List.mem_cons_of_mem x hz, hzg, hrun⟩

theorem a2_runFrom_good_exists (hist : List Item) (K : Multiset Item) (I : List Item)
    (hhist : ∀ y ∈ hist, ¬isGood y.weight) (hI : ∃ x ∈ I, isGood x.weight) :
    ∃ x ∈ I, isGood x.weight ∧ randChoiceA2.runFrom hist K I = x.fill := by
  induction I generalizing hist K with
  | nil => obtain ⟨x, hx, _⟩ := hI; exact (List.not_mem_nil hx).elim
  | cons x xs ih =>
    rw [DetAlg.runFrom_cons]
    by_cases hx : isGood x.weight
    · refine ⟨x, List.mem_cons_self, hx, ?_⟩
      have hno : ¬∃ y ∈ hist, isGood y.weight := by rintro ⟨y, hy, hyg⟩; exact hhist y hy hyg
      rw [a2Step_good hno hx]
      exact a2_runFrom_of_exists_good (hist ++ [x]) x.fill xs
        ⟨x, List.mem_append_right hist List.mem_cons_self, hx⟩
    · have hxs : ∃ z ∈ xs, isGood z.weight := by
        obtain ⟨z, hz, hzg⟩ := hI
        rcases List.mem_cons.mp hz with rfl | hmem
        · exact (hx hzg).elim
        · exact ⟨z, hmem, hzg⟩
      have hhist' : ∀ y ∈ hist ++ [x], ¬isGood y.weight := by
        intro y hy
        rcases List.mem_append.mp hy with hyh | hyx
        · exact hhist y hyh
        · rw [List.mem_singleton.mp hyx]; exact hx
      obtain ⟨z, hz, hzg, hrun⟩ := ih (hist ++ [x]) (randChoiceA2.step hist K x) hhist' hxs
      exact ⟨z, List.mem_cons_of_mem x hz, hzg, hrun⟩

private theorem a1Step_zero {hist : List Item} {x : Item}
    (hno : ¬∃ y ∈ hist, isGood y.weight) (hx : ¬isGood x.weight) :
    randChoiceA1.step hist 0 x = x.fill := by
  classical
  change randChoiceA1Step hist 0 x = x.fill
  unfold randChoiceA1Step
  simp only [hno, hx, ↓reduceIte]

private theorem a2Step_zero {hist : List Item} {x : Item}
    (hno : ¬∃ y ∈ hist, isGood y.weight) (hx : ¬isGood x.weight) :
    randChoiceA2.step hist 0 x = x.fill := by
  classical
  change randChoiceA2Step hist 0 x = x.fill
  unfold randChoiceA2Step
  simp only [hno, hx, ↓reduceIte]

theorem a1Step_fill {hist : List Item} {x' x : Item}
    (hno : ¬∃ y ∈ hist, isGood y.weight) (hx : ¬isGood x.weight) (hx' : ¬isGood x'.weight) :
    randChoiceA1.step hist x'.fill x = a1FillStep x' x := by
  classical
  change randChoiceA1Step hist x'.fill x = a1FillStep x' x
  unfold randChoiceA1Step
  have hfill : ∃ z : Item, ¬isGood z.weight ∧ x'.fill = z.fill := ⟨x', hx', rfl⟩
  have hchoose : hfill.choose = x' := fill_eq_fill_iff.mp hfill.choose_spec.2.symm
  simp only [hno, hx, x'.fill_ne_zero, hfill, hchoose, ↓reduceDIte, ↓reduceIte]

theorem a1Step_pair {hist : List Item} {s b x : Item}
    (hno : ¬∃ y ∈ hist, isGood y.weight) (hx : ¬isGood x.weight)
    (hs : isSmall s.weight) (hb : isMedium b.weight ∨ isLarge b.weight) :
    randChoiceA1.step hist (s ::ₘ {b}) x = a1PairStep s b x := by
  classical
  change randChoiceA1Step hist (s ::ₘ {b}) x = a1PairStep s b x
  unfold randChoiceA1Step
  have hne0 : s ::ₘ {b} ≠ 0 := Multiset.cons_ne_zero
  have hnofill : ¬∃ z : Item, ¬isGood z.weight ∧ s ::ₘ {b} = z.fill := by
    rintro ⟨z, _, hz⟩
    exact pair_ne_fill hs hb hz
  have hpair : ∃ s' b' : Item, isSmall s'.weight ∧
      (isMedium b'.weight ∨ isLarge b'.weight) ∧ s ::ₘ {b} = s' ::ₘ {b'} :=
    ⟨s, b, hs, hb, rfl⟩
  have hsb : s = hpair.choose ∧ b = hpair.choose_spec.choose :=
    (pair_eq_pair_iff hs hpair.choose_spec.choose_spec.2.1).mp hpair.choose_spec.choose_spec.2.2
  simp only [hno, hx, hne0, hnofill, hpair, ↓reduceDIte, ↓reduceIte]
  exact congrArg₂ (fun u v => a1PairStep u v x) hsb.1.symm hsb.2.symm

theorem a2Step_fill {hist : List Item} {x' x : Item}
    (hno : ¬∃ y ∈ hist, isGood y.weight) (hx : ¬isGood x.weight) (hx' : ¬isGood x'.weight) :
    randChoiceA2.step hist x'.fill x = a2FillStep x' x := by
  classical
  change randChoiceA2Step hist x'.fill x = a2FillStep x' x
  unfold randChoiceA2Step
  have hfill : ∃ z : Item, ¬isGood z.weight ∧ x'.fill = z.fill := ⟨x', hx', rfl⟩
  have hchoose : hfill.choose = x' := fill_eq_fill_iff.mp hfill.choose_spec.2.symm
  simp only [hno, hx, x'.fill_ne_zero, hfill, hchoose, ↓reduceDIte, ↓reduceIte]

theorem a2Step_pair {hist : List Item} {s l x : Item}
    (hno : ¬∃ y ∈ hist, isGood y.weight) (hx : ¬isGood x.weight)
    (hs : isSmall s.weight) (hl : isLarge l.weight) :
    randChoiceA2.step hist (s ::ₘ {l}) x = s ::ₘ {l} := by
  classical
  change randChoiceA2Step hist (s ::ₘ {l}) x = s ::ₘ {l}
  unfold randChoiceA2Step
  have hne0 : s ::ₘ {l} ≠ 0 := Multiset.cons_ne_zero
  have hnofill : ¬∃ z : Item, ¬isGood z.weight ∧ s ::ₘ {l} = z.fill := by
    rintro ⟨z, _, hz⟩
    exact pair_ne_fill hs (Or.inr hl) hz
  simp only [hno, hx, hne0, hnofill, ↓reduceDIte, ↓reduceIte]

theorem a1FillStep_small_large_fit {x' x : Item} (hx' : isSmall x'.weight) (hx : isLarge x.weight)
    (hfit : x.weight + x'.weight ≤ 1) : a1FillStep x' x = x ::ₘ {x'} := by
  classical
  unfold a1FillStep
  have hcond : (isSmall x.weight ∧ (isMedium x'.weight ∨ isLarge x'.weight) ∧
        x.weight + x'.weight ≤ 1) ∨
      (isSmall x'.weight ∧ (isMedium x.weight ∨ isLarge x.weight) ∧
        x.weight + x'.weight ≤ 1) := Or.inr ⟨hx', Or.inr hx, hfit⟩
  simp only [hcond, ↓reduceIte]

theorem a2FillStep_large_small_fit {x' x : Item} (hx' : isLarge x'.weight) (hx : isSmall x.weight)
    (hfit : x.weight + x'.weight ≤ 1) : a2FillStep x' x = x ::ₘ {x'} := by
  classical
  unfold a2FillStep
  have hcond : (isSmall x.weight ∧ isLarge x'.weight ∧ x.weight + x'.weight ≤ 1) ∨
      (isSmall x'.weight ∧ isLarge x.weight ∧ x.weight + x'.weight ≤ 1) :=
    Or.inl ⟨hx, hx', hfit⟩
  simp only [hcond, ↓reduceIte]

theorem a1PairStep_of_not_lt {s b x : Item}
    (hb : isMedium b.weight ∨ isLarge b.weight) (hx : isLarge x.weight)
    (hfit : x.weight + s.weight ≤ 1) :
    ∃ b' : Item, (isMedium b'.weight ∨ isLarge b'.weight) ∧ x.weight ≤ b'.weight ∧
      a1PairStep s b x = s ::ₘ {b'} := by
  classical
  unfold a1PairStep
  split_ifs with hlt hgt
  · linarith [hx.1]
  · exact ⟨x, Or.inr hx, le_rfl, rfl⟩
  · exact ⟨b, hb, not_lt.mp (fun h => hgt ⟨h, hfit⟩), rfl⟩

/-! ### Invariants of Strategies `A₁` and `A₂` -/

/-- Inductive invariant of Strategy `A₁` on prefixes containing no good items. -/
inductive A1Inv (hist : List Item) (K : Multiset Item) : Prop
  | empty (hhist : hist = []) (hK : K = 0)
  | small (s : Item) (hs : isSmall s.weight) (hK : K = s.fill) (hs_mem : s ∈ hist)
      (hmin : ∀ y ∈ hist, isSmall y.weight → s.weight ≤ y.weight)
      (hnoM : ∀ y ∈ hist, ¬isMedium y.weight)
  | medium (m : Item) (hm : isMedium m.weight) (hK : K = m.fill) (hm_mem : m ∈ hist)
      (hnoS : ∀ y ∈ hist, ¬isSmall y.weight)
      (hmax : ∀ y ∈ hist, isMedium y.weight → y.weight ≤ m.weight)
  | large (l : Item) (hl : isLarge l.weight) (hK : K = l.fill) (hl_mem : l ∈ hist)
      (hnoS : ∀ y ∈ hist, ¬isSmall y.weight)
      (hnoM : ∀ y ∈ hist, ¬isMedium y.weight)
      (hmin : ∀ y ∈ hist, isLarge y.weight → l.weight ≤ y.weight)
  | pair (s b : Item) (hs : isSmall s.weight) (hb : isMedium b.weight ∨ isLarge b.weight)
      (hfit : s.weight + b.weight ≤ 1) (hK : K = s ::ₘ {b})
      (hs_mem : s ∈ hist) (hb_mem : b ∈ hist)
      (hminS : ∀ y ∈ hist, isSmall y.weight → s.weight ≤ y.weight)
      (hmaxM : ∀ y ∈ hist, isMedium y.weight → y.weight ≤ b.weight)

private theorem a1Inv_step {hist : List Item} {K : Multiset Item} {x : Item}
    (hhist : ∀ y ∈ hist, ¬isGood y.weight) (hx : ¬isGood x.weight)
    (hinv : A1Inv hist K) : A1Inv (hist ++ [x]) (randChoiceA1.step hist K x) := by
  classical
  have hno : ¬∃ y ∈ hist, isGood y.weight := by rintro ⟨y, hy, hyg⟩; exact hhist y hy hyg
  have hmem_x : x ∈ hist ++ [x] := List.mem_append_right hist List.mem_cons_self
  have hmem_old : ∀ {y}, y ∈ hist → y ∈ hist ++ [x] := fun hy => List.mem_append_left [x] hy
  rcases category_cases x.weight with hxg | hxS | hxM | hxL
  · exact (hx hxg).elim
  · -- Arriving item `x ∈ S`.
    cases hinv with
    | empty h0 hK0 =>
      subst h0 hK0
      rw [a1Step_zero hno hx]
      refine A1Inv.small x hxS rfl hmem_x (fun y hy _ => ?_) (fun y hy hyM => ?_)
      · simp only [List.nil_append, List.mem_singleton] at hy; rw [hy]
      · simp only [List.nil_append, List.mem_singleton] at hy; rw [hy] at hyM
        linarith [hxS.2, hyM.1]
    | small s hs hK hs_mem hmin hnoM =>
      subst hK
      have hsnog : ¬isGood s.weight := by rintro (h1 | ⟨h2, _⟩ | h3) <;> linarith [hs.1, hs.2]
      rw [a1Step_fill hno hx hsnog]
      unfold a1FillStep
      split_ifs with h1 h2 h3 h4
      · rcases h1 with ⟨_, hm | hl, _⟩ | ⟨_, hm | hl, _⟩
        · linarith [hs.2, hm.1]
        · linarith [hs.2, hl.1]
        · linarith [hxS.2, hm.1]
        · linarith [hxS.2, hl.1]
      · refine A1Inv.small x hxS rfl hmem_x (fun y hy hyS => ?_) (fun y hy hyM => ?_)
        · rcases List.mem_append.mp hy with hyh | hyx
          · exact h2.2.le.trans (hmin y hyh hyS)
          · rw [List.mem_singleton.mp hyx]
        · rcases List.mem_append.mp hy with hyh | hyx
          · exact hnoM y hyh hyM
          · rw [List.mem_singleton.mp hyx] at hyM; linarith [hxS.2, hyM.1]
      · linarith [hxS.2, h3.1.1]
      · linarith [hs.2, h4.1.1]
      · have hle : s.weight ≤ x.weight := not_lt.mp (fun hlt => h2 ⟨hxS, hlt⟩)
        refine A1Inv.small s hs rfl (hmem_old hs_mem) (fun y hy hyS => ?_) (fun y hy hyM => ?_)
        · rcases List.mem_append.mp hy with hyh | hyx
          · exact hmin y hyh hyS
          · rw [List.mem_singleton.mp hyx]; exact hle
        · rcases List.mem_append.mp hy with hyh | hyx
          · exact hnoM y hyh hyM
          · rw [List.mem_singleton.mp hyx] at hyM; linarith [hxS.2, hyM.1]
    | medium m hm hK hm_mem hnoS hmax =>
      subst hK
      have hmnog : ¬isGood m.weight := by rintro (h1 | ⟨_, h2⟩ | h3) <;> linarith [hm.1, hm.2]
      rw [a1Step_fill hno hx hmnog]
      unfold a1FillStep
      have hfit : x.weight + m.weight ≤ 1 := by linarith [hxS.2, hm.2]
      have hcond : (isSmall x.weight ∧ (isMedium m.weight ∨ isLarge m.weight) ∧
            x.weight + m.weight ≤ 1) ∨
          (isSmall m.weight ∧ (isMedium x.weight ∨ isLarge x.weight) ∧
            x.weight + m.weight ≤ 1) := Or.inl ⟨hxS, Or.inl hm, hfit⟩
      simp only [hcond, ↓reduceIte]
      refine A1Inv.pair x m hxS (Or.inl hm) hfit rfl hmem_x (hmem_old hm_mem)
        (fun y hy hyS => ?_) (fun y hy hyM => ?_)
      · rcases List.mem_append.mp hy with hyh | hyx
        · exact (hnoS y hyh hyS).elim
        · rw [List.mem_singleton.mp hyx]
      · rcases List.mem_append.mp hy with hyh | hyx
        · exact hmax y hyh hyM
        · rw [List.mem_singleton.mp hyx] at hyM; linarith [hxS.2, hyM.1]
    | large l hl hK hl_mem hnoS hnoM _ =>
      subst hK
      have hlnog : ¬isGood l.weight := by rintro (h1 | ⟨_, h2⟩ | h3) <;> linarith [hl.1, hl.2]
      rw [a1Step_fill hno hx hlnog]
      unfold a1FillStep
      split_ifs with h1 h2 h3 h4
      · have hfit : x.weight + l.weight ≤ 1 := by
          rcases h1 with ⟨_, _, hf⟩ | ⟨_, _, hf⟩ <;> exact hf
        refine A1Inv.pair x l hxS (Or.inr hl) hfit rfl hmem_x (hmem_old hl_mem)
          (fun y hy hyS => ?_) (fun y hy hyM => ?_)
        · rcases List.mem_append.mp hy with hyh | hyx
          · exact (hnoS y hyh hyS).elim
          · rw [List.mem_singleton.mp hyx]
        · rcases List.mem_append.mp hy with hyh | hyx
          · exact (hnoM y hyh hyM).elim
          · rw [List.mem_singleton.mp hyx] at hyM; linarith [hxS.2, hyM.1]
      · refine A1Inv.small x hxS rfl hmem_x (fun y hy hyS => ?_) (fun y hy hyM => ?_)
        · rcases List.mem_append.mp hy with hyh | hyx
          · exact (hnoS y hyh hyS).elim
          · rw [List.mem_singleton.mp hyx]
        · rcases List.mem_append.mp hy with hyh | hyx
          · exact hnoM y hyh hyM
          · rw [List.mem_singleton.mp hyx] at hyM; linarith [hxS.2, hyM.1]
      · exact (h2 ⟨hxS, by linarith [hxS.2, hl.1]⟩).elim
      · exact (h2 ⟨hxS, by linarith [hxS.2, hl.1]⟩).elim
      · exact (h2 ⟨hxS, by linarith [hxS.2, hl.1]⟩).elim
    | pair s b hs hb hfit hK hs_mem hb_mem hminS hmaxM =>
      subst hK
      rw [a1Step_pair hno hx hs hb]
      unfold a1PairStep
      split_ifs with hlt hgt
      · refine A1Inv.pair x b hxS hb (by linarith) rfl hmem_x (hmem_old hb_mem)
          (fun y hy hyS => ?_) (fun y hy hyM => ?_)
        · rcases List.mem_append.mp hy with hyh | hyx
          · exact hlt.le.trans (hminS y hyh hyS)
          · rw [List.mem_singleton.mp hyx]
        · rcases List.mem_append.mp hy with hyh | hyx
          · exact hmaxM y hyh hyM
          · rw [List.mem_singleton.mp hyx] at hyM; linarith [hxS.2, hyM.1]
      · rcases hb with hm | hl
        · linarith [hxS.2, hm.1, hgt.1]
        · linarith [hxS.2, hl.1, hgt.1]
      · refine A1Inv.pair s b hs hb hfit rfl (hmem_old hs_mem) (hmem_old hb_mem)
          (fun y hy hyS => ?_) (fun y hy hyM => ?_)
        · rcases List.mem_append.mp hy with hyh | hyx
          · exact hminS y hyh hyS
          · rw [List.mem_singleton.mp hyx]; exact not_lt.mp hlt
        · rcases List.mem_append.mp hy with hyh | hyx
          · exact hmaxM y hyh hyM
          · rw [List.mem_singleton.mp hyx] at hyM; linarith [hxS.2, hyM.1]
  · -- Arriving item `x ∈ M`.
    cases hinv with
    | empty h0 hK0 =>
      subst h0 hK0
      rw [a1Step_zero hno hx]
      refine A1Inv.medium x hxM rfl hmem_x (fun y hy hyS => ?_) (fun y hy _ => ?_)
      · simp only [List.nil_append, List.mem_singleton] at hy; rw [hy] at hyS
        linarith [hxM.1, hyS.2]
      · simp only [List.nil_append, List.mem_singleton] at hy; rw [hy]
    | small s hs hK hs_mem hmin hnoM =>
      subst hK
      have hsnog : ¬isGood s.weight := by rintro (h1 | ⟨h2, _⟩ | h3) <;> linarith [hs.1, hs.2]
      rw [a1Step_fill hno hx hsnog]
      unfold a1FillStep
      have hfit : x.weight + s.weight ≤ 1 := by linarith [hxM.2, hs.2]
      have hcond : (isSmall x.weight ∧ (isMedium s.weight ∨ isLarge s.weight) ∧
            x.weight + s.weight ≤ 1) ∨
          (isSmall s.weight ∧ (isMedium x.weight ∨ isLarge x.weight) ∧
            x.weight + s.weight ≤ 1) := Or.inr ⟨hs, Or.inl hxM, hfit⟩
      simp only [hcond, ↓reduceIte]
      refine A1Inv.pair s x hs (Or.inl hxM) (by linarith) (pair_comm_item x s)
        (hmem_old hs_mem) hmem_x (fun y hy hyS => ?_) (fun y hy hyM => ?_)
      · rcases List.mem_append.mp hy with hyh | hyx
        · exact hmin y hyh hyS
        · rw [List.mem_singleton.mp hyx] at hyS; linarith [hxM.1, hyS.2]
      · rcases List.mem_append.mp hy with hyh | hyx
        · exact (hnoM y hyh hyM).elim
        · rw [List.mem_singleton.mp hyx]
    | medium m hm hK hm_mem hnoS hmax =>
      subst hK
      have hmnog : ¬isGood m.weight := by rintro (h1 | ⟨_, h2⟩ | h3) <;> linarith [hm.1, hm.2]
      rw [a1Step_fill hno hx hmnog]
      unfold a1FillStep
      split_ifs with h1 h2 h3 h4
      · rcases h1 with ⟨hS, _, _⟩ | ⟨hS, _, _⟩
        · linarith [hxM.1, hS.2]
        · linarith [hm.1, hS.2]
      · linarith [hxM.1, h2.1.2]
      · refine A1Inv.medium x hxM (isMedium_fill hxM).symm hmem_x
          (fun y hy hyS => ?_) (fun y hy hyM => ?_)
        · rcases List.mem_append.mp hy with hyh | hyx
          · exact hnoS y hyh hyS
          · rw [List.mem_singleton.mp hyx] at hyS; linarith [hxM.1, hyS.2]
        · rcases List.mem_append.mp hy with hyh | hyx
          · exact (hmax y hyh hyM).trans h3.2.2.le
          · rw [List.mem_singleton.mp hyx]
      · linarith [hm.2, h4.1.1]
      · have hle : x.weight ≤ m.weight := not_lt.mp (fun hlt => h3 ⟨hxM, hm, hlt⟩)
        refine A1Inv.medium m hm rfl (hmem_old hm_mem)
          (fun y hy hyS => ?_) (fun y hy hyM => ?_)
        · rcases List.mem_append.mp hy with hyh | hyx
          · exact hnoS y hyh hyS
          · rw [List.mem_singleton.mp hyx] at hyS; linarith [hxM.1, hyS.2]
        · rcases List.mem_append.mp hy with hyh | hyx
          · exact hmax y hyh hyM
          · rw [List.mem_singleton.mp hyx]; exact hle
    | large l hl hK hl_mem hnoS hnoM _ =>
      subst hK
      have hlnog : ¬isGood l.weight := by rintro (h1 | ⟨_, h2⟩ | h3) <;> linarith [hl.1, hl.2]
      rw [a1Step_fill hno hx hlnog]
      unfold a1FillStep
      split_ifs with h1 h2 h3 h4
      · rcases h1 with ⟨hS, _, _⟩ | ⟨hS, _, _⟩
        · linarith [hxM.1, hS.2]
        · linarith [hl.1, hS.2]
      · linarith [hxM.1, h2.1.2]
      · linarith [hl.1, h3.2.1.2]
      · refine A1Inv.medium x hxM (isMedium_fill hxM).symm hmem_x
          (fun y hy hyS => ?_) (fun y hy hyM => ?_)
        · rcases List.mem_append.mp hy with hyh | hyx
          · exact hnoS y hyh hyS
          · rw [List.mem_singleton.mp hyx] at hyS; linarith [hxM.1, hyS.2]
        · rcases List.mem_append.mp hy with hyh | hyx
          · exact (hnoM y hyh hyM).elim
          · rw [List.mem_singleton.mp hyx]
      · exact (h4 ⟨hl, by linarith [hxM.2, hl.1]⟩).elim
    | pair s b hs hb hfit hK hs_mem hb_mem hminS hmaxM =>
      subst hK
      rw [a1Step_pair hno hx hs hb]
      unfold a1PairStep
      split_ifs with hlt hgt
      · linarith [hxM.1, hs.2]
      · refine A1Inv.pair s x hs (Or.inl hxM) (by linarith [hgt.2]) rfl (hmem_old hs_mem) hmem_x
          (fun y hy hyS => ?_) (fun y hy hyM => ?_)
        · rcases List.mem_append.mp hy with hyh | hyx
          · exact hminS y hyh hyS
          · rw [List.mem_singleton.mp hyx] at hyS; linarith [hxM.1, hyS.2]
        · rcases List.mem_append.mp hy with hyh | hyx
          · exact (hmaxM y hyh hyM).trans hgt.1.le
          · rw [List.mem_singleton.mp hyx]
      · have hle : x.weight ≤ b.weight :=
          not_lt.mp (fun h => hgt ⟨h, by linarith [hxM.2, hs.2]⟩)
        refine A1Inv.pair s b hs hb hfit rfl (hmem_old hs_mem) (hmem_old hb_mem)
          (fun y hy hyS => ?_) (fun y hy hyM => ?_)
        · rcases List.mem_append.mp hy with hyh | hyx
          · exact hminS y hyh hyS
          · rw [List.mem_singleton.mp hyx] at hyS; linarith [hxM.1, hyS.2]
        · rcases List.mem_append.mp hy with hyh | hyx
          · exact hmaxM y hyh hyM
          · rw [List.mem_singleton.mp hyx]; exact hle
  · -- Arriving item `x ∈ L`.
    cases hinv with
    | empty h0 hK0 =>
      subst h0 hK0
      rw [a1Step_zero hno hx]
      refine A1Inv.large x hxL rfl hmem_x (fun y hy hyS => ?_) (fun y hy hyM => ?_)
        (fun y hy _ => ?_)
      · simp only [List.nil_append, List.mem_singleton] at hy; rw [hy] at hyS
        linarith [hxL.1, hyS.2]
      · simp only [List.nil_append, List.mem_singleton] at hy; rw [hy] at hyM
        linarith [hxL.1, hyM.2]
      · simp only [List.nil_append, List.mem_singleton] at hy; rw [hy]
    | small s hs hK hs_mem hmin hnoM =>
      subst hK
      have hsnog : ¬isGood s.weight := by rintro (h1 | ⟨h2, _⟩ | h3) <;> linarith [hs.1, hs.2]
      rw [a1Step_fill hno hx hsnog]
      unfold a1FillStep
      split_ifs with h1 h2 h3 h4
      · have hfit : x.weight + s.weight ≤ 1 := by
          rcases h1 with ⟨_, _, hf⟩ | ⟨_, _, hf⟩ <;> exact hf
        refine A1Inv.pair s x hs (Or.inr hxL) (by linarith) (pair_comm_item x s)
          (hmem_old hs_mem) hmem_x (fun y hy hyS => ?_) (fun y hy hyM => ?_)
        · rcases List.mem_append.mp hy with hyh | hyx
          · exact hmin y hyh hyS
          · rw [List.mem_singleton.mp hyx] at hyS; linarith [hxL.1, hyS.2]
        · rcases List.mem_append.mp hy with hyh | hyx
          · exact (hnoM y hyh hyM).elim
          · rw [List.mem_singleton.mp hyx] at hyM; linarith [hxL.1, hyM.2]
      · linarith [hxL.1, h2.1.2]
      · linarith [hxL.1, h3.1.2]
      · linarith [hs.2, h4.1.1]
      · refine A1Inv.small s hs rfl (hmem_old hs_mem) (fun y hy hyS => ?_) (fun y hy hyM => ?_)
        · rcases List.mem_append.mp hy with hyh | hyx
          · exact hmin y hyh hyS
          · rw [List.mem_singleton.mp hyx] at hyS; linarith [hxL.1, hyS.2]
        · rcases List.mem_append.mp hy with hyh | hyx
          · exact hnoM y hyh hyM
          · rw [List.mem_singleton.mp hyx] at hyM; linarith [hxL.1, hyM.2]
    | medium m hm hK hm_mem hnoS hmax =>
      subst hK
      have hmnog : ¬isGood m.weight := by rintro (h1 | ⟨_, h2⟩ | h3) <;> linarith [hm.1, hm.2]
      rw [a1Step_fill hno hx hmnog]
      unfold a1FillStep
      split_ifs with h1 h2 h3 h4
      · rcases h1 with ⟨hS, _, _⟩ | ⟨hS, _, _⟩
        · linarith [hxL.1, hS.2]
        · linarith [hm.1, hS.2]
      · linarith [hxL.1, h2.1.2]
      · linarith [hxL.1, h3.1.2]
      · linarith [hm.2, h4.1.1]
      · refine A1Inv.medium m hm rfl (hmem_old hm_mem)
          (fun y hy hyS => ?_) (fun y hy hyM => ?_)
        · rcases List.mem_append.mp hy with hyh | hyx
          · exact hnoS y hyh hyS
          · rw [List.mem_singleton.mp hyx] at hyS; linarith [hxL.1, hyS.2]
        · rcases List.mem_append.mp hy with hyh | hyx
          · exact hmax y hyh hyM
          · rw [List.mem_singleton.mp hyx] at hyM; linarith [hxL.1, hyM.2]
    | large l hl hK hl_mem hnoS hnoM hmin =>
      subst hK
      have hlnog : ¬isGood l.weight := by rintro (h1 | ⟨_, h2⟩ | h3) <;> linarith [hl.1, hl.2]
      rw [a1Step_fill hno hx hlnog]
      unfold a1FillStep
      split_ifs with h1 h2 h3 h4
      · rcases h1 with ⟨hS, _, _⟩ | ⟨hS, _, _⟩
        · linarith [hxL.1, hS.2]
        · linarith [hl.1, hS.2]
      · linarith [hxL.1, h2.1.2]
      · linarith [hxL.1, h3.1.2]
      · refine A1Inv.large x hxL (isLarge_fill hxL).symm hmem_x
          (fun y hy hyS => ?_) (fun y hy hyM => ?_) (fun y hy hyL => ?_)
        · rcases List.mem_append.mp hy with hyh | hyx
          · exact hnoS y hyh hyS
          · rw [List.mem_singleton.mp hyx] at hyS; linarith [hxL.1, hyS.2]
        · rcases List.mem_append.mp hy with hyh | hyx
          · exact hnoM y hyh hyM
          · rw [List.mem_singleton.mp hyx] at hyM; linarith [hxL.1, hyM.2]
        · rcases List.mem_append.mp hy with hyh | hyx
          · exact h4.2.le.trans (hmin y hyh hyL)
          · rw [List.mem_singleton.mp hyx]
      · have hle : l.weight ≤ x.weight := not_lt.mp (fun hlt => h4 ⟨hl, hlt⟩)
        refine A1Inv.large l hl rfl (hmem_old hl_mem)
          (fun y hy hyS => ?_) (fun y hy hyM => ?_) (fun y hy hyL => ?_)
        · rcases List.mem_append.mp hy with hyh | hyx
          · exact hnoS y hyh hyS
          · rw [List.mem_singleton.mp hyx] at hyS; linarith [hxL.1, hyS.2]
        · rcases List.mem_append.mp hy with hyh | hyx
          · exact hnoM y hyh hyM
          · rw [List.mem_singleton.mp hyx] at hyM; linarith [hxL.1, hyM.2]
        · rcases List.mem_append.mp hy with hyh | hyx
          · exact hmin y hyh hyL
          · rw [List.mem_singleton.mp hyx]; exact hle
    | pair s b hs hb hfit hK hs_mem hb_mem hminS hmaxM =>
      subst hK
      rw [a1Step_pair hno hx hs hb]
      unfold a1PairStep
      split_ifs with hlt hgt
      · linarith [hxL.1, hs.2]
      · refine A1Inv.pair s x hs (Or.inr hxL) (by linarith [hgt.2]) rfl
          (hmem_old hs_mem) hmem_x (fun y hy hyS => ?_) (fun y hy hyM => ?_)
        · rcases List.mem_append.mp hy with hyh | hyx
          · exact hminS y hyh hyS
          · rw [List.mem_singleton.mp hyx] at hyS; linarith [hxL.1, hyS.2]
        · rcases List.mem_append.mp hy with hyh | hyx
          · exact (hmaxM y hyh hyM).trans hgt.1.le
          · rw [List.mem_singleton.mp hyx] at hyM; linarith [hxL.1, hyM.2]
      · refine A1Inv.pair s b hs hb hfit rfl (hmem_old hs_mem) (hmem_old hb_mem)
          (fun y hy hyS => ?_) (fun y hy hyM => ?_)
        · rcases List.mem_append.mp hy with hyh | hyx
          · exact hminS y hyh hyS
          · rw [List.mem_singleton.mp hyx] at hyS; linarith [hxL.1, hyS.2]
        · rcases List.mem_append.mp hy with hyh | hyx
          · exact hmaxM y hyh hyM
          · rw [List.mem_singleton.mp hyx] at hyM; linarith [hxL.1, hyM.2]

private theorem a1Inv_runFrom (hist : List Item) (K : Multiset Item) (I : List Item)
    (hhist : ∀ y ∈ hist, ¬isGood y.weight) (hI : ∀ x ∈ I, ¬isGood x.weight)
    (hinv : A1Inv hist K) : A1Inv (hist ++ I) (randChoiceA1.runFrom hist K I) := by
  induction I generalizing hist K with
  | nil => simpa [DetAlg.runFrom_nil] using hinv
  | cons x xs ih =>
    rw [DetAlg.runFrom_cons]
    have hx : ¬isGood x.weight := hI x List.mem_cons_self
    have hhist' : ∀ y ∈ hist ++ [x], ¬isGood y.weight := by
      intro y hy
      rcases List.mem_append.mp hy with hyh | hyx
      · exact hhist y hyh
      · rw [List.mem_singleton.mp hyx]; exact hx
    have hstep := a1Inv_step hhist hx hinv
    have hrec := ih (hist ++ [x]) (randChoiceA1.step hist K x) hhist'
      (fun y hy => hI y (List.mem_cons_of_mem x hy)) hstep
    simpa [List.append_assoc] using hrec

theorem a1Inv_run {I : List Item} (hI : ∀ x ∈ I, ¬isGood x.weight) :
    A1Inv I (randChoiceA1.run I) := by
  rw [DetAlg.run_eq_runFrom]
  simpa using a1Inv_runFrom [] 0 I (fun _ h => (List.not_mem_nil h).elim) hI
    (A1Inv.empty rfl rfl)

/-- Once `A₁` holds a pair `{s, b}`, future non-good arrivals preserve a pair with non-decreasing
large/medium component. -/
theorem a1_pair_mono (hist : List Item) (s b : Item) (I : List Item)
    (hhist : ∀ y ∈ hist, ¬isGood y.weight) (hI : ∀ x ∈ I, ¬isGood x.weight)
    (hs : isSmall s.weight) (hb : isMedium b.weight ∨ isLarge b.weight) :
    ∃ s' b' : Item, isSmall s'.weight ∧ (isMedium b'.weight ∨ isLarge b'.weight) ∧
      b.weight ≤ b'.weight ∧ randChoiceA1.runFrom hist (s ::ₘ {b}) I = s' ::ₘ {b'} := by
  classical
  induction I generalizing hist s b with
  | nil => exact ⟨s, b, hs, hb, le_rfl, randChoiceA1.runFrom_nil hist _⟩
  | cons x xs ih =>
    rw [DetAlg.runFrom_cons]
    have hno : ¬∃ y ∈ hist, isGood y.weight := by rintro ⟨y, hy, hyg⟩; exact hhist y hy hyg
    have hx : ¬isGood x.weight := hI x List.mem_cons_self
    have hhist' : ∀ y ∈ hist ++ [x], ¬isGood y.weight := by
      intro y hy
      rcases List.mem_append.mp hy with hyh | hyx
      · exact hhist y hyh
      · rw [List.mem_singleton.mp hyx]; exact hx
    have hxs : ∀ y ∈ xs, ¬isGood y.weight := fun y hy => hI y (List.mem_cons_of_mem x hy)
    rw [a1Step_pair hno hx hs hb]
    unfold a1PairStep
    split_ifs with hlt hgt
    · have hxS : isSmall x.weight := by
        rcases category_cases x.weight with hxg | hxS | hxM | hxL
        · exact (hx hxg).elim
        · exact hxS
        · linarith [hs.2, hxM.1]
        · linarith [hs.2, hxL.1]
      exact ih (hist ++ [x]) x b hhist' hxs hxS hb
    · have hxML : isMedium x.weight ∨ isLarge x.weight := by
        rcases category_cases x.weight with hxg | hxS | hxM | hxL
        · exact (hx hxg).elim
        · rcases hb with hm | hl
          · linarith [hm.1, hxS.2, hgt.1]
          · linarith [hl.1, hxS.2, hgt.1]
        · exact Or.inl hxM
        · exact Or.inr hxL
      obtain ⟨s', b', hs', hb', hle, hrun⟩ := ih (hist ++ [x]) s x hhist' hxs hs hxML
      exact ⟨s', b', hs', hb', hgt.1.le.trans hle, hrun⟩
    · exact ih (hist ++ [x]) s b hhist' hxs hs hb

/-- Inductive invariant of Strategy `A₂` on prefixes containing no good items. -/
inductive A2Inv (hist : List Item) (K : Multiset Item) : Prop
  | empty (hhist : hist = []) (hK : K = 0)
  | large (l : Item) (hl : isLarge l.weight) (hK : K = l.fill) (hl_mem : l ∈ hist)
      (hmin : ∀ y ∈ hist, isLarge y.weight → l.weight ≤ y.weight)
  | small (s : Item) (hs : isSmall s.weight) (hK : K = s.fill) (hs_mem : s ∈ hist)
      (hnoL : ∀ y ∈ hist, ¬isLarge y.weight)
      (hmin : ∀ y ∈ hist, isSmall y.weight → s.weight ≤ y.weight)
  | medium (m : Item) (hm : isMedium m.weight) (hK : K = m.fill) (hm_mem : m ∈ hist)
      (hnoL : ∀ y ∈ hist, ¬isLarge y.weight)
      (hnoS : ∀ y ∈ hist, ¬isSmall y.weight)
      (hmax : ∀ y ∈ hist, isMedium y.weight → y.weight ≤ m.weight)
  | pair (s l : Item) (hs : isSmall s.weight) (hl : isLarge l.weight)
      (hfit : s.weight + l.weight ≤ 1) (hK : K = s ::ₘ {l})
      (hs_mem : s ∈ hist) (hl_mem : l ∈ hist)

private theorem a2Inv_step {hist : List Item} {K : Multiset Item} {x : Item}
    (hhist : ∀ y ∈ hist, ¬isGood y.weight) (hx : ¬isGood x.weight)
    (hinv : A2Inv hist K) : A2Inv (hist ++ [x]) (randChoiceA2.step hist K x) := by
  classical
  have hno : ¬∃ y ∈ hist, isGood y.weight := by rintro ⟨y, hy, hyg⟩; exact hhist y hy hyg
  have hmem_x : x ∈ hist ++ [x] := List.mem_append_right hist List.mem_cons_self
  have hmem_old : ∀ {y}, y ∈ hist → y ∈ hist ++ [x] := fun hy => List.mem_append_left [x] hy
  rcases category_cases x.weight with hxg | hxS | hxM | hxL
  · exact (hx hxg).elim
  · -- Arriving item `x ∈ S`.
    cases hinv with
    | empty h0 hK0 =>
      subst h0 hK0
      rw [a2Step_zero hno hx]
      refine A2Inv.small x hxS rfl hmem_x (fun y hy hyL => ?_) (fun y hy _ => ?_)
      · simp only [List.nil_append, List.mem_singleton] at hy; rw [hy] at hyL
        linarith [hxS.2, hyL.1]
      · simp only [List.nil_append, List.mem_singleton] at hy; rw [hy]
    | large l hl hK hl_mem hmin =>
      subst hK
      have hlnog : ¬isGood l.weight := by rintro (h1 | ⟨_, h2⟩ | h3) <;> linarith [hl.1, hl.2]
      rw [a2Step_fill hno hx hlnog]
      unfold a2FillStep
      split_ifs with h1 h2 h3 h4 h5
      · have hfit : x.weight + l.weight ≤ 1 := by
          rcases h1 with ⟨_, _, hf⟩ | ⟨_, _, hf⟩ <;> exact hf
        exact A2Inv.pair x l hxS hl hfit rfl hmem_x (hmem_old hl_mem)
      · linarith [hxS.2, h2.1.1]
      · linarith [hxS.2, h3.1.1]
      · rcases h4.2.1 with hS | hM
        · linarith [hl.1, hS.2]
        · linarith [hl.1, hM.2]
      · linarith [hxS.2, h5.1.1]
      · refine A2Inv.large l hl rfl (hmem_old hl_mem) fun y hy hyL => ?_
        rcases List.mem_append.mp hy with hyh | hyx
        · exact hmin y hyh hyL
        · rw [List.mem_singleton.mp hyx] at hyL; linarith [hxS.2, hyL.1]
    | small s hs hK hs_mem hnoL hmin =>
      subst hK
      have hsnog : ¬isGood s.weight := by rintro (h1 | ⟨h2, _⟩ | h3) <;> linarith [hs.1, hs.2]
      rw [a2Step_fill hno hx hsnog]
      unfold a2FillStep
      split_ifs with h1 h2 h3 h4 h5
      · rcases h1 with ⟨_, hL, _⟩ | ⟨_, hL, _⟩
        · linarith [hs.2, hL.1]
        · linarith [hxS.2, hL.1]
      · linarith [hxS.2, h2.1.1]
      · linarith [hxS.2, h3.1.1]
      · refine A2Inv.small x hxS rfl hmem_x (fun y hy hyL => ?_) (fun y hy hyS => ?_)
        · rcases List.mem_append.mp hy with hyh | hyx
          · exact hnoL y hyh hyL
          · rw [List.mem_singleton.mp hyx] at hyL; linarith [hxS.2, hyL.1]
        · rcases List.mem_append.mp hy with hyh | hyx
          · exact h4.2.2.le.trans (hmin y hyh hyS)
          · rw [List.mem_singleton.mp hyx]
      · linarith [hxS.2, h5.1.1]
      · have hle : s.weight ≤ x.weight := not_lt.mp (fun hlt => h4 ⟨hxS, Or.inl hs, hlt⟩)
        refine A2Inv.small s hs rfl (hmem_old hs_mem) (fun y hy hyL => ?_) (fun y hy hyS => ?_)
        · rcases List.mem_append.mp hy with hyh | hyx
          · exact hnoL y hyh hyL
          · rw [List.mem_singleton.mp hyx] at hyL; linarith [hxS.2, hyL.1]
        · rcases List.mem_append.mp hy with hyh | hyx
          · exact hmin y hyh hyS
          · rw [List.mem_singleton.mp hyx]; exact hle
    | medium m hm hK hm_mem hnoL hnoS _ =>
      subst hK
      have hmnog : ¬isGood m.weight := by rintro (h1 | ⟨_, h2⟩ | h3) <;> linarith [hm.1, hm.2]
      rw [a2Step_fill hno hx hmnog]
      unfold a2FillStep
      split_ifs with h1 h2 h3 h4 h5
      · rcases h1 with ⟨_, hL, _⟩ | ⟨_, hL, _⟩
        · linarith [hm.2, hL.1]
        · linarith [hxS.2, hL.1]
      · linarith [hxS.2, h2.1.1]
      · linarith [hxS.2, h3.1.1]
      · refine A2Inv.small x hxS rfl hmem_x (fun y hy hyL => ?_) (fun y hy hyS => ?_)
        · rcases List.mem_append.mp hy with hyh | hyx
          · exact hnoL y hyh hyL
          · rw [List.mem_singleton.mp hyx] at hyL; linarith [hxS.2, hyL.1]
        · rcases List.mem_append.mp hy with hyh | hyx
          · exact (hnoS y hyh hyS).elim
          · rw [List.mem_singleton.mp hyx]
      · exact (h4 ⟨hxS, Or.inr hm, by linarith [hxS.2, hm.1]⟩).elim
      · exact (h4 ⟨hxS, Or.inr hm, by linarith [hxS.2, hm.1]⟩).elim
    | pair s l hs hl hfit hK hs_mem hl_mem =>
      subst hK
      rw [a2Step_pair hno hx hs hl]
      exact A2Inv.pair s l hs hl hfit rfl (hmem_old hs_mem) (hmem_old hl_mem)
  · -- Arriving item `x ∈ M`.
    cases hinv with
    | empty h0 hK0 =>
      subst h0 hK0
      rw [a2Step_zero hno hx]
      refine A2Inv.medium x hxM rfl hmem_x (fun y hy hyL => ?_) (fun y hy hyS => ?_)
        (fun y hy _ => ?_)
      · simp only [List.nil_append, List.mem_singleton] at hy; rw [hy] at hyL
        linarith [hxM.2, hyL.1]
      · simp only [List.nil_append, List.mem_singleton] at hy; rw [hy] at hyS
        linarith [hxM.1, hyS.2]
      · simp only [List.nil_append, List.mem_singleton] at hy; rw [hy]
    | large l hl hK hl_mem hmin =>
      subst hK
      have hlnog : ¬isGood l.weight := by rintro (h1 | ⟨_, h2⟩ | h3) <;> linarith [hl.1, hl.2]
      rw [a2Step_fill hno hx hlnog]
      unfold a2FillStep
      split_ifs with h1 h2 h3 h4 h5
      · rcases h1 with ⟨hS, _, _⟩ | ⟨hS, _, _⟩
        · linarith [hxM.1, hS.2]
        · linarith [hl.1, hS.2]
      · linarith [hxM.2, h2.1.1]
      · linarith [hxM.2, h3.1.1]
      · linarith [hxM.1, h4.1.2]
      · linarith [hl.1, h5.2.1.2]
      · refine A2Inv.large l hl rfl (hmem_old hl_mem) fun y hy hyL => ?_
        rcases List.mem_append.mp hy with hyh | hyx
        · exact hmin y hyh hyL
        · rw [List.mem_singleton.mp hyx] at hyL; linarith [hxM.2, hyL.1]
    | small s hs hK hs_mem hnoL hmin =>
      subst hK
      have hsnog : ¬isGood s.weight := by rintro (h1 | ⟨h2, _⟩ | h3) <;> linarith [hs.1, hs.2]
      rw [a2Step_fill hno hx hsnog]
      unfold a2FillStep
      split_ifs with h1 h2 h3 h4 h5
      · rcases h1 with ⟨hS, _, _⟩ | ⟨_, hL, _⟩
        · linarith [hxM.1, hS.2]
        · linarith [hxM.2, hL.1]
      · linarith [hxM.2, h2.1.1]
      · linarith [hxM.2, h3.1.1]
      · linarith [hxM.1, h4.1.2]
      · linarith [hs.2, h5.2.1.1]
      · refine A2Inv.small s hs rfl (hmem_old hs_mem) (fun y hy hyL => ?_) (fun y hy hyS => ?_)
        · rcases List.mem_append.mp hy with hyh | hyx
          · exact hnoL y hyh hyL
          · rw [List.mem_singleton.mp hyx] at hyL; linarith [hxM.2, hyL.1]
        · rcases List.mem_append.mp hy with hyh | hyx
          · exact hmin y hyh hyS
          · rw [List.mem_singleton.mp hyx] at hyS; linarith [hxM.1, hyS.2]
    | medium m hm hK hm_mem hnoL hnoS hmax =>
      subst hK
      have hmnog : ¬isGood m.weight := by rintro (h1 | ⟨_, h2⟩ | h3) <;> linarith [hm.1, hm.2]
      rw [a2Step_fill hno hx hmnog]
      unfold a2FillStep
      split_ifs with h1 h2 h3 h4 h5
      · rcases h1 with ⟨hS, _, _⟩ | ⟨hS, _, _⟩
        · linarith [hxM.1, hS.2]
        · linarith [hm.1, hS.2]
      · linarith [hxM.2, h2.1.1]
      · linarith [hxM.2, h3.1.1]
      · linarith [hxM.1, h4.1.2]
      · refine A2Inv.medium x hxM (isMedium_fill hxM).symm hmem_x
          (fun y hy hyL => ?_) (fun y hy hyS => ?_) (fun y hy hyM => ?_)
        · rcases List.mem_append.mp hy with hyh | hyx
          · exact hnoL y hyh hyL
          · rw [List.mem_singleton.mp hyx] at hyL; linarith [hxM.2, hyL.1]
        · rcases List.mem_append.mp hy with hyh | hyx
          · exact hnoS y hyh hyS
          · rw [List.mem_singleton.mp hyx] at hyS; linarith [hxM.1, hyS.2]
        · rcases List.mem_append.mp hy with hyh | hyx
          · exact (hmax y hyh hyM).trans h5.2.2.le
          · rw [List.mem_singleton.mp hyx]
      · have hle : x.weight ≤ m.weight := not_lt.mp (fun hlt => h5 ⟨hxM, hm, hlt⟩)
        refine A2Inv.medium m hm rfl (hmem_old hm_mem)
          (fun y hy hyL => ?_) (fun y hy hyS => ?_) (fun y hy hyM => ?_)
        · rcases List.mem_append.mp hy with hyh | hyx
          · exact hnoL y hyh hyL
          · rw [List.mem_singleton.mp hyx] at hyL; linarith [hxM.2, hyL.1]
        · rcases List.mem_append.mp hy with hyh | hyx
          · exact hnoS y hyh hyS
          · rw [List.mem_singleton.mp hyx] at hyS; linarith [hxM.1, hyS.2]
        · rcases List.mem_append.mp hy with hyh | hyx
          · exact hmax y hyh hyM
          · rw [List.mem_singleton.mp hyx]; exact hle
    | pair s l hs hl hfit hK hs_mem hl_mem =>
      subst hK
      rw [a2Step_pair hno hx hs hl]
      exact A2Inv.pair s l hs hl hfit rfl (hmem_old hs_mem) (hmem_old hl_mem)
  · -- Arriving item `x ∈ L`.
    cases hinv with
    | empty h0 hK0 =>
      subst h0 hK0
      rw [a2Step_zero hno hx]
      refine A2Inv.large x hxL rfl hmem_x fun y hy _ => ?_
      simp only [List.nil_append, List.mem_singleton] at hy; rw [hy]
    | large l hl hK hl_mem hmin =>
      subst hK
      have hlnog : ¬isGood l.weight := by rintro (h1 | ⟨_, h2⟩ | h3) <;> linarith [hl.1, hl.2]
      rw [a2Step_fill hno hx hlnog]
      unfold a2FillStep
      split_ifs with h1 h2 h3 h4 h5
      · rcases h1 with ⟨hS, _, _⟩ | ⟨hS, _, _⟩
        · linarith [hxL.1, hS.2]
        · linarith [hl.1, hS.2]
      · rcases h2.2 with hS | hM
        · linarith [hl.1, hS.2]
        · linarith [hl.1, hM.2]
      · refine A2Inv.large x hxL (isLarge_fill hxL).symm hmem_x fun y hy hyL => ?_
        rcases List.mem_append.mp hy with hyh | hyx
        · exact h3.2.le.trans (hmin y hyh hyL)
        · rw [List.mem_singleton.mp hyx]
      · linarith [hxL.1, h4.1.2]
      · linarith [hxL.1, h5.1.2]
      · have hle : l.weight ≤ x.weight := not_lt.mp (fun hlt => h3 ⟨hxL, hlt⟩)
        refine A2Inv.large l hl rfl (hmem_old hl_mem) fun y hy hyL => ?_
        rcases List.mem_append.mp hy with hyh | hyx
        · exact hmin y hyh hyL
        · rw [List.mem_singleton.mp hyx]; exact hle
    | small s hs hK hs_mem hnoL _ =>
      subst hK
      have hsnog : ¬isGood s.weight := by rintro (h1 | ⟨h2, _⟩ | h3) <;> linarith [hs.1, hs.2]
      rw [a2Step_fill hno hx hsnog]
      unfold a2FillStep
      split_ifs with h1 h2 h3 h4 h5
      · have hfit : x.weight + s.weight ≤ 1 := by
          rcases h1 with ⟨_, _, hf⟩ | ⟨_, _, hf⟩ <;> exact hf
        exact A2Inv.pair s x hs hxL (by linarith) (pair_comm_item x s)
          (hmem_old hs_mem) hmem_x
      · refine A2Inv.large x hxL (isLarge_fill hxL).symm hmem_x fun y hy hyL => ?_
        rcases List.mem_append.mp hy with hyh | hyx
        · exact (hnoL y hyh hyL).elim
        · rw [List.mem_singleton.mp hyx]
      · exact (h2 ⟨hxL, Or.inl hs⟩).elim
      · exact (h2 ⟨hxL, Or.inl hs⟩).elim
      · exact (h2 ⟨hxL, Or.inl hs⟩).elim
      · exact (h2 ⟨hxL, Or.inl hs⟩).elim
    | medium m hm hK hm_mem hnoL _ _ =>
      subst hK
      have hmnog : ¬isGood m.weight := by rintro (h1 | ⟨_, h2⟩ | h3) <;> linarith [hm.1, hm.2]
      rw [a2Step_fill hno hx hmnog]
      unfold a2FillStep
      split_ifs with h1 h2 h3 h4 h5
      · rcases h1 with ⟨hS, _, _⟩ | ⟨hS, _, _⟩
        · linarith [hxL.1, hS.2]
        · linarith [hm.1, hS.2]
      · refine A2Inv.large x hxL (isLarge_fill hxL).symm hmem_x fun y hy hyL => ?_
        rcases List.mem_append.mp hy with hyh | hyx
        · exact (hnoL y hyh hyL).elim
        · rw [List.mem_singleton.mp hyx]
      · exact (h2 ⟨hxL, Or.inr hm⟩).elim
      · exact (h2 ⟨hxL, Or.inr hm⟩).elim
      · exact (h2 ⟨hxL, Or.inr hm⟩).elim
      · exact (h2 ⟨hxL, Or.inr hm⟩).elim
    | pair s l hs hl hfit hK hs_mem hl_mem =>
      subst hK
      rw [a2Step_pair hno hx hs hl]
      exact A2Inv.pair s l hs hl hfit rfl (hmem_old hs_mem) (hmem_old hl_mem)

private theorem a2Inv_runFrom (hist : List Item) (K : Multiset Item) (I : List Item)
    (hhist : ∀ y ∈ hist, ¬isGood y.weight) (hI : ∀ x ∈ I, ¬isGood x.weight)
    (hinv : A2Inv hist K) : A2Inv (hist ++ I) (randChoiceA2.runFrom hist K I) := by
  induction I generalizing hist K with
  | nil => simpa [DetAlg.runFrom_nil] using hinv
  | cons x xs ih =>
    rw [DetAlg.runFrom_cons]
    have hx : ¬isGood x.weight := hI x List.mem_cons_self
    have hhist' : ∀ y ∈ hist ++ [x], ¬isGood y.weight := by
      intro y hy
      rcases List.mem_append.mp hy with hyh | hyx
      · exact hhist y hyh
      · rw [List.mem_singleton.mp hyx]; exact hx
    have hstep := a2Inv_step hhist hx hinv
    have hrec := ih (hist ++ [x]) (randChoiceA2.step hist K x) hhist'
      (fun y hy => hI y (List.mem_cons_of_mem x hy)) hstep
    simpa [List.append_assoc] using hrec

theorem a2Inv_run {I : List Item} (hI : ∀ x ∈ I, ¬isGood x.weight) :
    A2Inv I (randChoiceA2.run I) := by
  rw [DetAlg.run_eq_runFrom]
  simpa using a2Inv_runFrom [] 0 I (fun _ h => (List.not_mem_nil h).elim) hI
    (A2Inv.empty rfl rfl)

/-- Once `A₂` holds a pair `{s, l}`, it ignores all subsequent non-good items. -/
theorem a2_pair_const (hist : List Item) (s l : Item) (I : List Item)
    (hhist : ∀ y ∈ hist, ¬isGood y.weight) (hI : ∀ x ∈ I, ¬isGood x.weight)
    (hs : isSmall s.weight) (hl : isLarge l.weight) :
    randChoiceA2.runFrom hist (s ::ₘ {l}) I = s ::ₘ {l} := by
  induction I generalizing hist with
  | nil => exact randChoiceA2.runFrom_nil hist _
  | cons x xs ih =>
    rw [DetAlg.runFrom_cons]
    have hno : ¬∃ y ∈ hist, isGood y.weight := by rintro ⟨y, hy, hyg⟩; exact hhist y hy hyg
    have hx : ¬isGood x.weight := hI x List.mem_cons_self
    rw [a2Step_pair hno hx hs hl]
    have hhist' : ∀ y ∈ hist ++ [x], ¬isGood y.weight := by
      intro y hy
      rcases List.mem_append.mp hy with hyh | hyx
      · exact hhist y hyh
      · rw [List.mem_singleton.mp hyx]; exact hx
    exact ih (hist ++ [x]) hhist' (fun y hy => hI y (List.mem_cons_of_mem x hy))

end Papers.arxiv_2509_19914
