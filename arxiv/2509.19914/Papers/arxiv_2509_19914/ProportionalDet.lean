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
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proportional Online Unbounded Knapsack with Removal: Deterministic Algorithms

Formalization of Subsection 2.1 (`subsec:propdet`, `main.tex:205-258`) of Gehnen, Güven, and
Stocker (`arXiv:2509.19914`): the deterministic algorithm `Simple` (Algorithm 1), its `3 / 2`
upper bound (Lemma 2), and the matching deterministic lower bound of `3 / 2` (Lemma 3).

## Main definitions

* `Papers.arxiv_2509_19914.simpleAlg`: Algorithm 1 (`alg:detalg`, `main.tex:211-227`).
* `Papers.arxiv_2509_19914.propLowerInst1`, `propLowerInst2`: adversarial 3-item proportional
  instances shared by Lemma 3 (`lemma:proplower`) and Lemma 4 (`lemma:proprandlower`).

## Main results

* `Papers.arxiv_2509_19914.simpleAlg_isPropCompetitive`: Lemma 2 (`lemma:propupper`,
  `main.tex:229-237`), showing `Simple` is `3 / 2`-competitive on proportional instances.
* `Papers.arxiv_2509_19914.prop_det_lower_bound`: Lemma 3 (`lemma:proplower`,
  `main.tex:241-258`), showing no deterministic algorithm has competitive ratio `< 3 / 2`.
* `Papers.arxiv_2509_19914.simpleAlg_propCompetitiveRatio_eq`: exact competitive ratio `3 / 2`.
-/

public section

namespace Papers.arxiv_2509_19914

open scoped ENNReal

/-! ### Algorithm 1 (`Simple`, `alg:detalg`, `main.tex:211-227`) -/

/-- Single-step transition of Algorithm 1 (`Simple`): once an item of weight `≤ 1 / 2` has been
seen, keep the knapsack unchanged; otherwise pack `fill(x)` if `w(x) ≤ 1 / 2`, or retain the
heaviest single item seen so far. -/
noncomputable def simpleStep (hist : List Item) (K : Multiset Item) (x : Item) : Multiset Item := by
  classical
  exact if ∃ y ∈ hist, y.weight ≤ 1 / 2 then K
    else if x.weight ≤ 1 / 2 then x.fill
    else if K = 0 then {x}
    else if ∃ x' ∈ K, x'.weight < x.weight then {x}
    else K

/-- **Algorithm 1** (`Simple`, `alg:detalg`, `main.tex:211-227`): deterministic online algorithm
for the proportional knapsack problem. -/
noncomputable def simpleAlg : DetAlg where
  step := simpleStep
  step_subset hist K x := by
    classical
    unfold simpleStep
    split_ifs
    · exact ⟨0, by simp⟩
    · exact ⟨x.maxCopies, by rw [Item.fill_eq]; exact le_add_of_nonneg_left (Multiset.zero_le K)⟩
    · exact ⟨1, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
  step_weight_le hist K x hK := by
    classical
    unfold simpleStep
    split_ifs
    · exact hK
    · rw [totalWeight_fill]; exact x.cumWeight_le_one
    · rw [totalWeight_singleton]; exact x.weight_le_one
    · rw [totalWeight_singleton]; exact x.weight_le_one
    · exact hK

private theorem simpleStep_of_exists_small {hist : List Item} {K : Multiset Item} {x : Item}
    (h : ∃ y ∈ hist, y.weight ≤ 1 / 2) : simpleAlg.step hist K x = K := by
  classical
  change simpleStep hist K x = K
  unfold simpleStep
  simp only [h, ↓reduceIte]

private theorem simpleStep_of_small {hist : List Item} {K : Multiset Item} {x : Item}
    (hno : ¬∃ y ∈ hist, y.weight ≤ 1 / 2) (hx : x.weight ≤ 1 / 2) :
    simpleAlg.step hist K x = x.fill := by
  classical
  change simpleStep hist K x = x.fill
  unfold simpleStep
  simp only [hno, hx, ↓reduceIte]

private theorem simpleStep_of_zero_large {hist : List Item} {x : Item}
    (hno : ¬∃ y ∈ hist, y.weight ≤ 1 / 2) (hx : ¬x.weight ≤ 1 / 2) :
    simpleAlg.step hist 0 x = {x} := by
  classical
  change simpleStep hist 0 x = {x}
  unfold simpleStep
  simp only [hno, hx, ↓reduceIte]

private theorem simpleStep_of_singleton_lt {hist : List Item} {x₀ x : Item}
    (hno : ¬∃ y ∈ hist, y.weight ≤ 1 / 2) (hx : ¬x.weight ≤ 1 / 2)
    (hlt : x₀.weight < x.weight) : simpleAlg.step hist {x₀} x = {x} := by
  classical
  change simpleStep hist {x₀} x = {x}
  unfold simpleStep
  have hmem : ∃ x' ∈ ({x₀} : Multiset Item), x'.weight < x.weight :=
    ⟨x₀, Multiset.mem_singleton_self x₀, hlt⟩
  simp only [hno, hx, Multiset.singleton_ne_zero, hmem, ↓reduceIte]

private theorem simpleStep_of_singleton_ge {hist : List Item} {x₀ x : Item}
    (hno : ¬∃ y ∈ hist, y.weight ≤ 1 / 2) (hx : ¬x.weight ≤ 1 / 2)
    (hge : ¬x₀.weight < x.weight) : simpleAlg.step hist {x₀} x = {x₀} := by
  classical
  change simpleStep hist {x₀} x = {x₀}
  unfold simpleStep
  have hno_lt : ¬∃ x' ∈ ({x₀} : Multiset Item), x'.weight < x.weight := by
    rintro ⟨x', hx', hlt⟩
    rw [Multiset.mem_singleton.mp hx'] at hlt
    exact hge hlt
  simp only [hno, hx, Multiset.singleton_ne_zero, hno_lt, ↓reduceIte]

private theorem simpleAlg_runFrom_of_exists_small (hist : List Item) (K : Multiset Item)
    (I : List Item) (h : ∃ y ∈ hist, y.weight ≤ 1 / 2) :
    simpleAlg.runFrom hist K I = K := by
  induction I generalizing hist K with
  | nil => exact simpleAlg.runFrom_nil hist K
  | cons x xs ih =>
    rw [DetAlg.runFrom_cons, simpleStep_of_exists_small h]
    exact ih (hist ++ [x]) K (let ⟨y, hy, hyw⟩ := h; ⟨y, List.mem_append_left [x] hy, hyw⟩)

private theorem simpleAlg_runFrom_small_exists (hist : List Item) (K : Multiset Item)
    (I : List Item) (hhist : ∀ y ∈ hist, 1 / 2 < y.weight)
    (hI : ∃ x ∈ I, x.weight ≤ 1 / 2) :
    ∃ x ∈ I, x.weight ≤ 1 / 2 ∧ simpleAlg.runFrom hist K I = x.fill := by
  induction I generalizing hist K with
  | nil =>
    obtain ⟨x, hx, _⟩ := hI
    exact (List.not_mem_nil hx).elim
  | cons x xs ih =>
    rw [DetAlg.runFrom_cons]
    by_cases hx : x.weight ≤ 1 / 2
    · refine ⟨x, List.mem_cons_self, hx, ?_⟩
      have hno : ¬∃ y ∈ hist, y.weight ≤ 1 / 2 := by
        rintro ⟨y, hy, hyw⟩
        linarith [hhist y hy]
      rw [simpleStep_of_small hno hx]
      exact simpleAlg_runFrom_of_exists_small (hist ++ [x]) x.fill xs
        ⟨x, List.mem_append_right hist List.mem_cons_self, hx⟩
    · have hxs : ∃ z ∈ xs, z.weight ≤ 1 / 2 := by
        obtain ⟨z, hz, hzw⟩ := hI
        rcases List.mem_cons.mp hz with rfl | hmem
        · exact (hx hzw).elim
        · exact ⟨z, hmem, hzw⟩
      have hhist' : ∀ y ∈ hist ++ [x], 1 / 2 < y.weight := by
        intro y hy
        rcases List.mem_append.mp hy with hyh | hyx
        · exact hhist y hyh
        · rw [List.mem_singleton.mp hyx]; linarith
      obtain ⟨z, hz, hzw, hrun⟩ := ih (hist ++ [x]) (simpleAlg.step hist K x) hhist' hxs
      exact ⟨z, List.mem_cons_of_mem x hz, hzw, hrun⟩

private theorem simpleAlg_runFrom_all_large_singleton (hist : List Item) (x₀ : Item)
    (I : List Item) (hhist : ∀ y ∈ hist, 1 / 2 < y.weight)
    (hI : ∀ x ∈ I, 1 / 2 < x.weight) :
    ∃ z : Item, (z = x₀ ∨ z ∈ I) ∧ simpleAlg.runFrom hist {x₀} I = {z} ∧
      x₀.weight ≤ z.weight ∧ ∀ x ∈ I, x.weight ≤ z.weight := by
  induction I generalizing hist x₀ with
  | nil =>
    exact ⟨x₀, Or.inl rfl, simpleAlg.runFrom_nil hist {x₀}, le_rfl,
      fun _ hx => (List.not_mem_nil hx).elim⟩
  | cons x xs ih =>
    rw [DetAlg.runFrom_cons]
    have hno : ¬∃ y ∈ hist, y.weight ≤ 1 / 2 := by
      rintro ⟨y, hy, hyw⟩
      linarith [hhist y hy]
    have hx_gt : 1 / 2 < x.weight := hI x List.mem_cons_self
    have hx_not_le : ¬x.weight ≤ 1 / 2 := by linarith
    have hhist' : ∀ y ∈ hist ++ [x], 1 / 2 < y.weight := by
      intro y hy
      rcases List.mem_append.mp hy with hyh | hyx
      · exact hhist y hyh
      · rw [List.mem_singleton.mp hyx]; exact hx_gt
    have hxs : ∀ y ∈ xs, 1 / 2 < y.weight := fun y hy => hI y (List.mem_cons_of_mem x hy)
    by_cases hlt : x₀.weight < x.weight
    · rw [simpleStep_of_singleton_lt hno hx_not_le hlt]
      obtain ⟨z, hzmem, hrun, hxz, hzmax⟩ := ih (hist ++ [x]) x hhist' hxs
      refine ⟨z, ?_, hrun, hlt.le.trans hxz, ?_⟩
      · rcases hzmem with rfl | hzs
        · exact Or.inr List.mem_cons_self
        · exact Or.inr (List.mem_cons_of_mem x hzs)
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hys
        · exact hxz
        · exact hzmax y hys
    · rw [simpleStep_of_singleton_ge hno hx_not_le hlt]
      obtain ⟨z, hzmem, hrun, hx0z, hzmax⟩ := ih (hist ++ [x]) x₀ hhist' hxs
      refine ⟨z, ?_, hrun, hx0z, ?_⟩
      · rcases hzmem with rfl | hzs
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem x hzs)
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hys
        · linarith
        · exact hzmax y hys

/-- Every item packed by `Simple` is either empty or `fill(x)` for a single item `x ∈ I`. -/
theorem simpleAlg_run_eq_zero_or_fill (I : List Item) :
    simpleAlg.run I = 0 ∨ ∃ x ∈ I, simpleAlg.run I = x.fill := by
  by_cases hsmall : ∃ x ∈ I, x.weight ≤ 1 / 2
  · obtain ⟨x, hx, _, hrun⟩ :=
      simpleAlg_runFrom_small_exists [] 0 I (fun _ h => (List.not_mem_nil h).elim) hsmall
    rw [← DetAlg.run_eq_runFrom] at hrun
    exact Or.inr ⟨x, hx, hrun⟩
  · cases I with
    | nil => exact Or.inl (simpleAlg.run_nil)
    | cons x₀ xs =>
      have hall : ∀ y ∈ x₀ :: xs, 1 / 2 < y.weight := by
        intro y hy
        by_contra hle
        exact hsmall ⟨y, hy, not_lt.mp hle⟩
      have hx0_gt : 1 / 2 < x₀.weight := hall x₀ List.mem_cons_self
      have hrun_cons : simpleAlg.run (x₀ :: xs) = simpleAlg.runFrom [x₀] {x₀} xs := by
        rw [DetAlg.run_cons,
          simpleStep_of_zero_large (by simp) (by linarith : ¬x₀.weight ≤ 1 / 2)]
      obtain ⟨z, hzmem, hrun, _, _⟩ :=
        simpleAlg_runFrom_all_large_singleton [x₀] x₀ xs
          (fun y hy => by rw [List.mem_singleton.mp hy]; exact hx0_gt)
          (fun y hy => hall y (List.mem_cons_of_mem x₀ hy))
      have hzI : z ∈ x₀ :: xs := by
        rcases hzmem with rfl | hzs
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem x₀ hzs
      have hzw : 1 / 2 < z.weight := hall z hzI
      have hmc : z.maxCopies = 1 := by
        have h1 : 1 ≤ z.maxCopies := z.one_le_maxCopies
        have h2 : z.maxCopies < 2 :=
          z.maxCopies_lt_of_inv_lt_weight (by omega) (by norm_num; exact hzw)
        omega
      refine Or.inr ⟨z, hzI, ?_⟩
      rw [hrun_cons, hrun, Item.fill_eq, hmc, Multiset.replicate_one]

/-! ### Lemma 2 (`lemma:propupper`, `main.tex:229-237`) -/

/-- **Lemma 2** (`lemma:propupper`, `main.tex:229-237`): `Simple` is `3 / 2`-competitive on
proportional instances. -/
theorem simpleAlg_isPropCompetitive : simpleAlg.IsPropCompetitive (3 / 2) := by
  rw [DetAlg.isPropCompetitive_iff]
  refine ⟨by norm_num, fun I hI => ?_⟩
  by_cases hsmall : ∃ x ∈ I, x.weight ≤ 1 / 2
  · obtain ⟨x, hxI, hxw, hrun⟩ :=
      simpleAlg_runFrom_small_exists [] 0 I (fun _ h => (List.not_mem_nil h).elim) hsmall
    rw [← DetAlg.run_eq_runFrom] at hrun
    have hval : totalValue (simpleAlg.run I) = x.cumWeight := by
      rw [hrun, totalValue_fill, Item.cumValue_eq_cumWeight_of_isProportional (hI.mem hxI)]
    have hmult : (2 / 3 : ℝ) ≤ x.cumWeight := by
      rw [Item.cumWeight_eq, Item.maxCopies_eq]
      have h := mul_floor_inv_ge x.weight_pos (n := 2) (by norm_num; exact hxw) (by omega)
      norm_num at h
      simpa only [one_div] using h
    have hopt : optValue I ≤ 1 := optValue_le_one_of_isProportional hI
    linarith
  · cases I with
    | nil => simp
    | cons x₀ xs =>
      have hall : ∀ y ∈ x₀ :: xs, 1 / 2 < y.weight := by
        intro y hy
        by_contra hle
        exact hsmall ⟨y, hy, not_lt.mp hle⟩
      have hx0_gt : 1 / 2 < x₀.weight := hall x₀ List.mem_cons_self
      have hrun_cons : simpleAlg.run (x₀ :: xs) = simpleAlg.runFrom [x₀] {x₀} xs := by
        rw [DetAlg.run_cons,
          simpleStep_of_zero_large (by simp) (by linarith : ¬x₀.weight ≤ 1 / 2)]
      obtain ⟨z, hzmem, hrun, hx0z, hzmax⟩ :=
        simpleAlg_runFrom_all_large_singleton [x₀] x₀ xs
          (fun y hy => by rw [List.mem_singleton.mp hy]; exact hx0_gt)
          (fun y hy => hall y (List.mem_cons_of_mem x₀ hy))
      have hzI : z ∈ x₀ :: xs := by
        rcases hzmem with rfl | hzs
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem x₀ hzs
      have halg_val : totalValue (simpleAlg.run (x₀ :: xs)) = z.weight := by
        rw [hrun_cons, hrun, totalValue_singleton, (hI.mem hzI).eq]
      obtain ⟨S, hS, hSval⟩ := exists_optSolution (x₀ :: xs)
      have hcard : S.card ≤ 1 := by
        by_contra hgt
        have hge2 : 2 ≤ S.card := by omega
        have hne : S ≠ 0 := by intro h0; simp [h0] at hge2
        obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
        obtain ⟨T, rfl⟩ := Multiset.exists_cons_of_mem ha
        have hTne : T ≠ 0 := by
          intro h0
          rw [h0, Multiset.card_cons, Multiset.card_zero] at hge2
          omega
        obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero hTne
        have haw : 1 / 2 < a.weight := hall a (hS.mem (Multiset.mem_cons_self a T))
        have hbw : 1 / 2 < b.weight := hall b (hS.mem (Multiset.mem_cons_of_mem hb))
        have hw := hS.weight_le_one
        rw [totalWeight_cons] at hw
        linarith [totalWeight_le_of_mem hb]
      have hS_le : totalValue S ≤ z.weight := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with hc0 | hc1
        · rw [Multiset.card_eq_zero.mp hc0, totalValue_zero]
          exact z.weight_pos.le
        · obtain ⟨a, rfl⟩ := Multiset.card_eq_one.mp hc1
          rw [totalValue_singleton]
          have haI : a ∈ x₀ :: xs := hS.mem (Multiset.mem_singleton_self a)
          rw [(hI.mem haI).eq]
          rcases List.mem_cons.mp haI with rfl | haxs
          · exact hx0z
          · exact hzmax a haxs
      rw [← hSval, halg_val]
      linarith [z.weight_pos]

/-- Competitive ratio form of Lemma 2 (`lemma:propupper`, `main.tex:229-237`). -/
theorem simpleAlg_propCompetitiveRatio_le :
    simpleAlg.propCompetitiveRatio ≤ ENNReal.ofReal (3 / 2) :=
  DetAlg.propCompetitiveRatio_le_of_isPropCompetitive simpleAlg_isPropCompetitive

/-! ### Adversarial instances for Lemmas 3 and 4 (`main.tex:248-251`, `280-283`) -/

/-- Item `1 / 3 + 2ε` used in the lower-bound instances of Lemmas 3 and 4. -/
noncomputable def propLowerItemA (ε : ℝ) (hε0 : 0 < ε) (hε12 : ε < 1 / 12) : Item :=
  Item.prop (1 / 3 + 2 * ε) (by linarith) (by linarith)

/-- Item `2 / 3 - ε` used in the lower-bound instances of Lemmas 3 and 4. -/
noncomputable def propLowerItemB (ε : ℝ) (hε0 : 0 < ε) (hε12 : ε < 1 / 12) : Item :=
  Item.prop (2 / 3 - ε) (by linarith) (by linarith)

/-- Item `1 / 3 + ε` used in `I₁` of Lemmas 3 and 4. -/
noncomputable def propLowerItemC1 (ε : ℝ) (hε0 : 0 < ε) (hε12 : ε < 1 / 12) : Item :=
  Item.prop (1 / 3 + ε) (by linarith) (by linarith)

/-- Item `2 / 3 - 2ε` used in `I₂` of Lemmas 3 and 4. -/
noncomputable def propLowerItemC2 (ε : ℝ) (hε0 : 0 < ε) (hε12 : ε < 1 / 12) : Item :=
  Item.prop (2 / 3 - 2 * ε) (by linarith) (by linarith)

/-- First adversarial proportional instance `I₁ = (1/3 + 2ε, 2/3 - ε, 1/3 + ε)`
(`main.tex:249, 281`). -/
noncomputable def propLowerInst1 (ε : ℝ) (hε0 : 0 < ε) (hε12 : ε < 1 / 12) : List Item :=
  [propLowerItemA ε hε0 hε12, propLowerItemB ε hε0 hε12, propLowerItemC1 ε hε0 hε12]

/-- Second adversarial proportional instance `I₂ = (1/3 + 2ε, 2/3 - ε, 2/3 - 2ε)`
(`main.tex:250, 282`). -/
noncomputable def propLowerInst2 (ε : ℝ) (hε0 : 0 < ε) (hε12 : ε < 1 / 12) : List Item :=
  [propLowerItemA ε hε0 hε12, propLowerItemB ε hε0 hε12, propLowerItemC2 ε hε0 hε12]

theorem isProportionalInstance_propLowerInst1 {ε : ℝ} (hε0 : 0 < ε) (hε12 : ε < 1 / 12) :
    IsProportionalInstance (propLowerInst1 ε hε0 hε12) := by
  rw [isProportionalInstance_iff]
  intro x hx
  simp only [propLowerInst1, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> exact Item.isProportional_prop _ _

theorem isProportionalInstance_propLowerInst2 {ε : ℝ} (hε0 : 0 < ε) (hε12 : ε < 1 / 12) :
    IsProportionalInstance (propLowerInst2 ε hε0 hε12) := by
  rw [isProportionalInstance_iff]
  intro x hx
  simp only [propLowerInst2, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> exact Item.isProportional_prop _ _

theorem optValue_propLowerInst1 {ε : ℝ} (hε0 : 0 < ε) (hε12 : ε < 1 / 12) :
    optValue (propLowerInst1 ε hε0 hε12) = 1 := by
  apply le_antisymm (optValue_le_one_of_isProportional
    (isProportionalInstance_propLowerInst1 hε0 hε12))
  let b := propLowerItemB ε hε0 hε12
  let c1 := propLowerItemC1 ε hε0 hε12
  have hvalid : IsValidSolution (propLowerInst1 ε hε0 hε12) (b ::ₘ {c1}) := by
    rw [isValidSolution_iff]
    refine ⟨fun x hx => ?_, ?_⟩
    · simp only [Multiset.mem_cons, Multiset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [propLowerInst1, b, c1]
    · simp only [totalWeight_cons, totalWeight_singleton, b, c1, propLowerItemB, propLowerItemC1,
        Item.weight_prop]
      linarith
  have hle := totalValue_le_optValue hvalid
  simp only [totalValue_cons, totalValue_singleton, b, c1, propLowerItemB, propLowerItemC1,
    Item.value_prop] at hle
  linarith

theorem optValue_propLowerInst2 {ε : ℝ} (hε0 : 0 < ε) (hε12 : ε < 1 / 12) :
    optValue (propLowerInst2 ε hε0 hε12) = 1 := by
  apply le_antisymm (optValue_le_one_of_isProportional
    (isProportionalInstance_propLowerInst2 hε0 hε12))
  let a := propLowerItemA ε hε0 hε12
  let c2 := propLowerItemC2 ε hε0 hε12
  have hvalid : IsValidSolution (propLowerInst2 ε hε0 hε12) (a ::ₘ {c2}) := by
    rw [isValidSolution_iff]
    refine ⟨fun x hx => ?_, ?_⟩
    · simp only [Multiset.mem_cons, Multiset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [propLowerInst2, a, c2]
    · simp only [totalWeight_cons, totalWeight_singleton, a, c2, propLowerItemA, propLowerItemC2,
        Item.weight_prop]
      linarith
  have hle := totalValue_le_optValue hvalid
  simp only [totalValue_cons, totalValue_singleton, a, c2, propLowerItemA, propLowerItemC2,
    Item.value_prop] at hle
  linarith

/-- Core prefix-indistinguishability dichotomy on `I₁` and `I₂`: any deterministic algorithm
achieves gain at most `2 / 3 - ε` on `I₂` or at most `2 / 3 + 4ε` on `I₁`. -/
theorem prop_det_two_instances_cases (A : DetAlg) {ε : ℝ} (hε0 : 0 < ε) (hε12 : ε < 1 / 12) :
    totalValue (A.run (propLowerInst2 ε hε0 hε12)) ≤ 2 / 3 - ε ∨
      totalValue (A.run (propLowerInst1 ε hε0 hε12)) ≤ 2 / 3 + 4 * ε := by
  let a := propLowerItemA ε hε0 hε12
  let b := propLowerItemB ε hε0 hε12
  let c1 := propLowerItemC1 ε hε0 hε12
  let c2 := propLowerItemC2 ε hε0 hε12
  let pref : List Item := [a, b]
  let S₂ := A.run pref
  have hS₂_valid : IsValidSolution pref S₂ := A.isValidSolution_run pref
  by_cases hb : b ∈ S₂
  · left
    -- Since `b` is in `S₂`, `a` cannot fit alongside `b`.
    have ha_not : a ∉ S₂ := by
      intro ha
      obtain ⟨T, hT⟩ := Multiset.exists_cons_of_mem hb
      have hne_ab : a ≠ b := by
        intro heq
        have hw := congrArg Item.weight heq
        simp only [a, b, propLowerItemA, propLowerItemB, Item.weight_prop] at hw
        linarith
      have haT : a ∈ T := by
        rw [hT] at ha
        exact (Multiset.mem_cons.mp ha).resolve_left hne_ab
      have hw := hS₂_valid.weight_le_one
      rw [hT, totalWeight_cons] at hw
      have ha_le := totalWeight_le_of_mem haT
      simp only [a, b, propLowerItemA, propLowerItemB, Item.weight_prop] at hw ha_le
      linarith
    have hS₂_only_b : ∀ x ∈ S₂, x = b := by
      intro x hx
      have hx_pref := hS₂_valid.mem hx
      simp only [pref, List.mem_cons, List.not_mem_nil, or_false] at hx_pref
      rcases hx_pref with rfl | rfl
      · exact (ha_not hx).elim
      · rfl
    have hI₂_eq : propLowerInst2 ε hε0 hε12 = pref ++ [c2] := rfl
    rw [hI₂_eq, DetAlg.run_append_singleton]
    let S₃ := A.step pref S₂ c2
    obtain ⟨k, hk⟩ := A.step_subset pref S₂ c2
    have hS₃_mem : ∀ x ∈ S₃, x = b ∨ x = c2 := by
      intro x hx
      rcases Multiset.mem_add.mp (Multiset.mem_of_le hk hx) with hxS₂ | hxc2
      · exact Or.inl (hS₂_only_b x hxS₂)
      · exact Or.inr (Multiset.mem_replicate.mp hxc2).2
    have hS₃_w : totalWeight S₃ ≤ 1 := A.step_weight_le pref S₂ c2 hS₂_valid.weight_le_one
    have hcard : S₃.card ≤ 1 := by
      have hlb := card_mul_le_totalWeight (S := S₃) (c := 2 / 3 - 2 * ε) fun x hx => by
        rcases hS₃_mem x hx with rfl | rfl <;>
          simp only [b, c2, propLowerItemB, propLowerItemC2, Item.weight_prop] <;> linarith
      have hcard_lt : (S₃.card : ℝ) < 2 := by nlinarith
      have hcard_nat : S₃.card < 2 := by exact_mod_cast hcard_lt
      omega
    have hval_le : totalValue S₃ ≤ (S₃.card : ℝ) * (2 / 3 - ε) :=
      totalValue_le_card_mul fun x hx => by
        rcases hS₃_mem x hx with rfl | rfl <;>
          simp only [b, c2, propLowerItemB, propLowerItemC2, Item.value_prop] <;> linarith
    have hcard_real : (S₃.card : ℝ) ≤ 1 := by exact_mod_cast hcard
    nlinarith
  · right
    -- Since `b ∉ S₂`, every item in `S₂` is `a`.
    have hS₂_only_a : ∀ x ∈ S₂, x = a := by
      intro x hx
      have hx_pref := hS₂_valid.mem hx
      simp only [pref, List.mem_cons, List.not_mem_nil, or_false] at hx_pref
      rcases hx_pref with rfl | rfl
      · rfl
      · exact (hb hx).elim
    have hI₁_eq : propLowerInst1 ε hε0 hε12 = pref ++ [c1] := rfl
    rw [hI₁_eq, DetAlg.run_append_singleton]
    let S₃ := A.step pref S₂ c1
    obtain ⟨k, hk⟩ := A.step_subset pref S₂ c1
    have hS₃_mem : ∀ x ∈ S₃, x = a ∨ x = c1 := by
      intro x hx
      rcases Multiset.mem_add.mp (Multiset.mem_of_le hk hx) with hxS₂ | hxc1
      · exact Or.inl (hS₂_only_a x hxS₂)
      · exact Or.inr (Multiset.mem_replicate.mp hxc1).2
    have hS₃_w : totalWeight S₃ ≤ 1 := A.step_weight_le pref S₂ c1 hS₂_valid.weight_le_one
    have hcard : S₃.card ≤ 2 := by
      have hlb := card_mul_le_totalWeight (S := S₃) (c := 1 / 3 + ε) fun x hx => by
        rcases hS₃_mem x hx with rfl | rfl <;>
          simp only [a, c1, propLowerItemA, propLowerItemC1, Item.weight_prop] <;> linarith
      have hcard_lt : (S₃.card : ℝ) < 3 := by nlinarith
      have hcard_nat : S₃.card < 3 := by exact_mod_cast hcard_lt
      omega
    have hval_le : totalValue S₃ ≤ (S₃.card : ℝ) * (1 / 3 + 2 * ε) :=
      totalValue_le_card_mul fun x hx => by
        rcases hS₃_mem x hx with rfl | rfl <;>
          simp only [a, c1, propLowerItemA, propLowerItemC1, Item.value_prop] <;> linarith
    have hcard_real : (S₃.card : ℝ) ≤ 2 := by exact_mod_cast hcard
    nlinarith

/-! ### Lemma 3 (`lemma:proplower`, `main.tex:241-258`) -/

/-- **Lemma 3** (`lemma:proplower`, `main.tex:241-258`): no deterministic algorithm for the
proportional online unbounded knapsack problem with removal can be `c`-competitive for
`c < 3 / 2`. -/
theorem prop_det_lower_bound (A : DetAlg) {c : ℝ} (hc : A.IsPropCompetitive c) :
    (3 / 2 : ℝ) ≤ c := by
  by_contra hlt
  push Not at hlt
  have hc_pos : 0 < c := by linarith [hc.one_le]
  -- Pick `ε ∈ (0, 1 / 12)` small enough that `c * (2 / 3 + 4 * ε) < 1`.
  let ε : ℝ := min (1 / 24) ((3 - 2 * c) / (24 * c))
  have hε0 : 0 < ε := by
    apply lt_min (by norm_num)
    exact div_pos (by linarith) (by positivity)
  have hε12 : ε < 1 / 12 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hε_bound : ε ≤ (3 - 2 * c) / (24 * c) := min_le_right _ _
  have hmul_lt : c * (2 / 3 + 4 * ε) < 1 := by
    have h1 : 4 * c * ε ≤ (3 - 2 * c) / 6 := by
      have h2 := mul_le_mul_of_nonneg_left hε_bound (show 0 ≤ 4 * c by linarith)
      have h3 : 4 * c * ((3 - 2 * c) / (24 * c)) = (3 - 2 * c) / 6 := by
        field_simp [hc_pos.ne']
        ring
      linarith
    linarith
  rcases prop_det_two_instances_cases A hε0 hε12 with h2 | h1
  · have hcomp := hc.bound (isProportionalInstance_propLowerInst2 hε0 hε12)
    rw [optValue_propLowerInst2 hε0 hε12] at hcomp
    have hle : totalValue (A.run (propLowerInst2 ε hε0 hε12)) ≤ 2 / 3 + 4 * ε := by linarith
    nlinarith
  · have hcomp := hc.bound (isProportionalInstance_propLowerInst1 hε0 hε12)
    rw [optValue_propLowerInst1 hε0 hε12] at hcomp
    nlinarith

/-- Competitive ratio form of Lemma 3 (`lemma:proplower`, `main.tex:241-258`). -/
theorem prop_det_competitiveRatio_ge (A : DetAlg) :
    ENNReal.ofReal (3 / 2) ≤ A.propCompetitiveRatio :=
  DetAlg.le_propCompetitiveRatio_of_forall fun _ hc => prop_det_lower_bound A hc

/-- Exact competitive ratio of `Simple` in the proportional setting: `3 / 2`. -/
theorem simpleAlg_propCompetitiveRatio_eq :
    simpleAlg.propCompetitiveRatio = ENNReal.ofReal (3 / 2) :=
  le_antisymm simpleAlg_propCompetitiveRatio_le (prop_det_competitiveRatio_ge simpleAlg)

end Papers.arxiv_2509_19914
