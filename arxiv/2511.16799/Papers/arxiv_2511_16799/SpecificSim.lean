module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emily H. Dickey, Noah A. Rosenberg,
   "Labeled histories and maximally probable labeled topologies with multifurcation",
   arXiv:2511.16799 (v1), https://arxiv.org/abs/2511.16799v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.Data.Nat.Choose.Multinomial
public import Papers.arxiv_2511_16799.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.Bitwise
import TauCeti.Data.Nat.BitIndices

/-!
# Tie-Permitting Labeled Histories for a Specific At-Most-$r$-Furcating Topology

Binary event-type encoding, simultaneity configurations, the general tie-permitting labeled
history recurrence (`eventHistoriesCount_eq_sum_composition`), its $r = 2$ specialization
(`eventHistoriesCount_binaryNode`), and small `hammersleyTree` evaluations.

## Source correspondence

Section 3.2.2 (`\label{eq:sim_for_at_most_r}`, lines 383–416) and Table 3 of Emily H. Dickey and
Noah A. Rosenberg, *Labeled histories and
maximally probable labeled topologies with multifurcation* (`arXiv:2511.16799v1`,
`mainForArxiv.tex`). All results rely solely on standard Lean axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_16799

open TauCeti SimpleGraph PhylogeneticTree

/-! ### 1. Event-Type Binary Encoding and Simultaneity Configurations -/

/-- Binary digit (`1` or `0`) at position `j` of the $r$-bit left-to-right encoding of `k`. -/
def eventTypeBit (r k : ℕ) (j : Fin r) : ℕ := if Nat.testBit k (r - 1 - j.1) then 1 else 0

/-- Unfolded characterization of `eventTypeBit`. -/
theorem eventTypeBit_def (r k : ℕ) (j : Fin r) :
    eventTypeBit r k j = if Nat.testBit k (r - 1 - j.1) then 1 else 0 := by rfl

@[simp, grind =] theorem eventTypeBit_eq_one_iff (r k : ℕ) (j : Fin r) :
    eventTypeBit r k j = 1 ↔ Nat.testBit k (r - 1 - j.1) = true := by
  cases h : Nat.testBit k (r - 1 - j.1) <;> simp [eventTypeBit_def, h]

@[simp, grind =] theorem eventTypeBit_eq_zero_iff (r k : ℕ) (j : Fin r) :
    eventTypeBit r k j = 0 ↔ Nat.testBit k (r - 1 - j.1) = false := by
  cases h : Nat.testBit k (r - 1 - j.1) <;> simp [eventTypeBit_def, h]

/-- Every `eventTypeBit r k j` is at most `1`. -/
theorem eventTypeBit_le_one (r k : ℕ) (j : Fin r) : eventTypeBit r k j ≤ 1 := by
  rw [eventTypeBit_def]; split_ifs <;> omega

private lemma sum_range_two_pow_add_one (r : ℕ) : ∑ i ∈ Finset.range r, 2 ^ i + 1 = 2 ^ r := by
  induction r with | zero => simp | succ r ih => rw [Finset.sum_range_succ, Nat.pow_succ']; omega

private lemma sum_two_pow_rev_eq_image {r : ℕ} (S : Finset (Fin r)) :
    ∑ j ∈ S, 2 ^ (r - 1 - j.1) = ∑ m ∈ S.image (fun j : Fin r ↦ r - 1 - j.1), 2 ^ m :=
  (Finset.sum_image fun x _ y _ h ↦ by ext; omega).symm

private lemma mem_rev_image_iff {r : ℕ} (S : Finset (Fin r)) {m : ℕ} (hm : m < r) :
    m ∈ S.image (fun j : Fin r ↦ r - 1 - j.1) ↔ (⟨r - 1 - m, by omega⟩ : Fin r) ∈ S := by
  refine ⟨fun h ↦ ?_, fun h ↦ Finset.mem_image.mpr ⟨_, h, by dsimp; omega⟩⟩
  obtain ⟨j, hj, hjm⟩ := Finset.mem_image.mp h
  have := j.isLt; exact (by ext; change r - 1 - j.1 = m at hjm; dsimp; omega :
    j = ⟨r - 1 - m, by omega⟩) ▸ hj

private lemma sum_two_pow_rev_pos {r : ℕ} {S : Finset (Fin r)} (hS : S.Nonempty) :
    1 ≤ ∑ j ∈ S, 2 ^ (r - 1 - j.1) :=
  let ⟨_, hj₀⟩ := hS; Nat.one_le_two_pow.trans (Finset.single_le_sum
    (f := fun j : Fin r ↦ 2 ^ (r - 1 - j.1)) (fun _ _ ↦ Nat.zero_le _) hj₀)

private lemma testBit_false_of_lt_pow {k r m : ℕ} (hk : k < 2 ^ r) (hm : r ≤ m) :
    Nat.testBit k m = false :=
  Nat.testBit_eq_false_of_lt (hk.trans_le (Nat.pow_le_pow_right (by decide) hm))

/-- Equivalence between event-type indices `κ : Fin (2 ^ r - 1)` ($k = \kappa + 1$) and
nonempty subsets of child positions `Fin r`. -/
def eventTypeEquivSubset (r : ℕ) : Fin (2 ^ r - 1) ≃ {S : Finset (Fin r) // S.Nonempty} where
  toFun κ :=
    ⟨Finset.univ.filter fun j : Fin r ↦ eventTypeBit r (κ.1 + 1) j = 1, by
      have hk : κ.1 + 1 < 2 ^ r := by have := Nat.two_pow_pos r; omega
      obtain ⟨i, hi, _⟩ := Nat.exists_most_significant_bit (Nat.succ_ne_zero κ.1)
      have hir : i < r := by
        by_contra hge; have := testBit_false_of_lt_pow hk (Nat.le_of_not_lt hge); simp_all
      exact ⟨⟨r - 1 - i, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [eventTypeBit_eq_one_iff, show r - 1 - (r - 1 - i) = i by omega]; exact hi⟩⟩⟩
  invFun S := ⟨∑ j ∈ S.1, 2 ^ (r - 1 - j.1) - 1, by
    have hpos := sum_two_pow_rev_pos S.2; have hsum := sum_range_two_pow_add_one r
    have hle : ∑ j ∈ S.1, 2 ^ (r - 1 - j.1) ≤ ∑ i ∈ Finset.range r, 2 ^ i := by
      rw [sum_two_pow_rev_eq_image]; exact Finset.sum_le_sum_of_subset fun m hm ↦ by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hm; exact Finset.mem_range.mpr (by omega)
    omega⟩
  left_inv κ := by
    ext; set S := Finset.univ.filter fun j : Fin r ↦ eventTypeBit r (κ.1 + 1) j = 1
    have hk : κ.1 + 1 < 2 ^ r := by have := Nat.two_pow_pos r; omega
    suffices ∑ j ∈ S, 2 ^ (r - 1 - j.1) = κ.1 + 1 by change ∑ j ∈ S, _ - 1 = κ.1; omega
    rw [sum_two_pow_rev_eq_image]; apply Nat.eq_of_testBit_eq; intro m
    rw [Nat.testBit_sum_two_pow]; by_cases hm : m < r
    · rw [Bool.eq_iff_iff, decide_eq_true_iff, mem_rev_image_iff S hm]
      simp [S, eventTypeBit_eq_one_iff, show r - 1 - (r - 1 - m) = m by omega]
    · have hm_not : m ∉ S.image (fun j : Fin r ↦ r - 1 - j.1) := fun h ↦ by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h; omega
      simp [hm_not, testBit_false_of_lt_pow hk (Nat.le_of_not_lt hm)]
  right_inv S := by
    ext j; have hadd := Nat.sub_add_cancel (sum_two_pow_rev_pos S.2)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, eventTypeBit_eq_one_iff, hadd]
    rw [sum_two_pow_rev_eq_image, Nat.testBit_sum_two_pow, decide_eq_true_eq,
      mem_rev_image_iff S.1 (by omega)]
    simp [show r - 1 - (r - 1 - j.1) = j.1 by omega]

@[simp, grind =] theorem mem_eventTypeEquivSubset_apply (r : ℕ) (κ : Fin (2 ^ r - 1))
    (j : Fin r) : j ∈ (eventTypeEquivSubset r κ).1 ↔ eventTypeBit r (κ.1 + 1) j = 1 := by
  dsimp only [eventTypeEquivSubset]; simp

@[simp, grind =] theorem eventTypeEquivSubset_symm_val_add_one (r : ℕ)
    (S : {S : Finset (Fin r) // S.Nonempty}) :
    ((eventTypeEquivSubset r).symm S).1 + 1 = ∑ j ∈ S.1, 2 ^ (r - 1 - j.1) := by
  dsimp only [eventTypeEquivSubset]; exact Nat.sub_add_cancel (sum_two_pow_rev_pos S.2)

/-- Simultaneity configuration vector $c^*_\kappa = c_\kappa - 1$ extracted from a composition
`c` of $z + 2^r - 2$ into $2^r - 1$ positive parts. -/
def simConfig (r z : ℕ) (c : Composition (z + 2 ^ r - 2)) (hlen : c.length = 2 ^ r - 1)
    (κ : Fin (2 ^ r - 1)) : ℕ := c.blocksFun (Fin.cast hlen.symm κ) - 1

/-- Unfolded characterization of `simConfig`. -/
theorem simConfig_def (r z : ℕ) (c : Composition (z + 2 ^ r - 2)) (hlen : c.length = 2 ^ r - 1) :
    simConfig r z c hlen = fun κ ↦ c.blocksFun (Fin.cast hlen.symm κ) - 1 := by rfl

@[simp, grind =] theorem simConfig_apply (r z : ℕ) (c : Composition (z + 2 ^ r - 2))
    (hlen : c.length = 2 ^ r - 1) (κ : Fin (2 ^ r - 1)) :
    simConfig r z c hlen κ = c.blocksFun (Fin.cast hlen.symm κ) - 1 := by rfl

/-- Total number $I(c, j)$ of events occurring in subtree `j` under `simConfig r z c hlen`. -/
def subtreeEventCount (r z : ℕ) (c : Composition (z + 2 ^ r - 2)) (hlen : c.length = 2 ^ r - 1)
    (j : Fin r) : ℕ := ∑ κ : Fin (2 ^ r - 1), simConfig r z c hlen κ * eventTypeBit r (κ.1 + 1) j

/-- Unfolded characterization of `subtreeEventCount`. -/
theorem subtreeEventCount_def (r z : ℕ) (c : Composition (z + 2 ^ r - 2))
    (hlen : c.length = 2 ^ r - 1) : subtreeEventCount r z c hlen =
      fun j ↦ ∑ κ : Fin (2 ^ r - 1), simConfig r z c hlen κ * eventTypeBit r (κ.1 + 1) j := by rfl

@[simp, grind =] theorem subtreeEventCount_apply (r z : ℕ) (c : Composition (z + 2 ^ r - 2))
    (hlen : c.length = 2 ^ r - 1) (j : Fin r) : subtreeEventCount r z c hlen j =
      ∑ κ : Fin (2 ^ r - 1), simConfig r z c hlen κ * eventTypeBit r (κ.1 + 1) j := by rfl

/-- For `1 ≤ z` and `1 ≤ r`, the simultaneity counts `simConfig r z c hlen` sum to `z - 1`. -/
theorem sum_simConfig {r z : ℕ} (hz : 1 ≤ z) (hr : 1 ≤ r)
    (c : Composition (z + 2 ^ r - 2)) (hlen : c.length = 2 ^ r - 1) :
    ∑ κ : Fin (2 ^ r - 1), simConfig r z c hlen κ = z - 1 := by
  have h2r : 2 ≤ 2 ^ r := Nat.le_self_pow (by omega) 2
  have hsum_add : ∑ κ : Fin (2 ^ r - 1), (simConfig r z c hlen κ + 1) = z + 2 ^ r - 2 := by
    have h1 (κ : Fin (2 ^ r - 1)) :
        simConfig r z c hlen κ + 1 = c.blocksFun (Fin.cast hlen.symm κ) := by
      rw [simConfig_apply]; exact Nat.sub_add_cancel (c.one_le_blocksFun (Fin.cast hlen.symm κ))
    rw [Finset.sum_congr rfl fun κ _ ↦ h1 κ,
      Fintype.sum_equiv (Fin.castOrderIso hlen.symm).toEquiv
        (fun κ ↦ c.blocksFun (Fin.cast hlen.symm κ)) c.blocksFun (fun _ ↦ rfl), c.sum_blocksFun]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one] at hsum_add; omega

/-- Equivalence between compositions of `z + 2 ^ r - 2` of length `2 ^ r - 1` and
simultaneity count vectors summing to `z - 1` (for `1 ≤ z, r`). -/
def compositionEquivSimConfig {r z : ℕ} (hz : 1 ≤ z) (hr : 1 ≤ r) :
    {c : Composition (z + 2 ^ r - 2) // c.length = 2 ^ r - 1} ≃
      {cStar : Fin (2 ^ r - 1) → ℕ // ∑ κ : Fin (2 ^ r - 1), cStar κ = z - 1} where
  toFun c := ⟨simConfig r z c.1 c.2, sum_simConfig hz hr c.1 c.2⟩
  invFun cStar :=
    let h2r : 2 ≤ 2 ^ r := Nat.le_self_pow (by omega) 2
    ⟨{ blocks := List.ofFn fun κ : Fin (2 ^ r - 1) ↦ cStar.1 κ + 1
       blocks_pos := fun hx ↦ by
         rw [List.mem_ofFn'] at hx; obtain ⟨_, rfl⟩ := hx; exact Nat.succ_pos _
       blocks_sum := by
         rw [List.sum_ofFn, Finset.sum_add_distrib, cStar.2]; simp; omega },
     by simp [Composition.length]⟩
  left_inv c := by
    ext1; ext1; refine List.ext_getElem (by simp [Composition.length, c.2]) fun i hi _ ↦ ?_
    have hi' : i < 2 ^ r - 1 := by simpa [Composition.length] using hi
    have hpos := c.1.one_le_blocksFun (Fin.cast c.2.symm ⟨i, hi'⟩)
    have hget : c.1.blocksFun (Fin.cast c.2.symm ⟨i, hi'⟩) = c.1.blocks[i] := rfl
    simp only [List.getElem_ofFn, simConfig_apply]; omega
  right_inv cStar := by ext κ; simp [simConfig_apply, Composition.blocksFun]

@[simp, grind =] theorem compositionEquivSimConfig_apply {r z : ℕ} (hz : 1 ≤ z) (hr : 1 ≤ r)
    (c : {c : Composition (z + 2 ^ r - 2) // c.length = 2 ^ r - 1}) :
    (compositionEquivSimConfig hz hr c).1 = simConfig r z c.1 c.2 := by
  simp [compositionEquivSimConfig]

@[simp, grind =] theorem compositionEquivSimConfig_symm_apply {r z : ℕ} (hz : 1 ≤ z) (hr : 1 ≤ r)
    (cStar : {cStar : Fin (2 ^ r - 1) → ℕ // ∑ κ : Fin (2 ^ r - 1), cStar κ = z - 1}) :
    simConfig r z ((compositionEquivSimConfig hz hr).symm cStar).1
        ((compositionEquivSimConfig hz hr).symm cStar).2 = cStar.1 := by
  ext κ; simp [compositionEquivSimConfig, simConfig_apply, Composition.blocksFun]

/-! ### 2. Multinomial Tag-Counting Helper, Base Cases, and Total History Sum -/

private lemma card_filter_subtype_compl {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) {P : α → Prop} [DecidablePred P] (hS : ∀ i ∈ S, ¬ P i) :
    (Finset.univ.filter fun j : {i : α // i ∉ S} ↦ P j.1).card = (Finset.univ.filter P).card :=
  Finset.card_bij (fun j _ ↦ j.1) (fun _ hj ↦ by simpa using hj)
    (fun _ _ _ _ h ↦ Subtype.ext h) fun i hi ↦
    ⟨⟨i, fun hiS ↦ hS i hiS (Finset.mem_filter.mp hi).2⟩, by simpa using hi, rfl⟩

private lemma card_filter_fiber_eq {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∀ (s : Finset ι) {α : Type*} [Fintype α] [DecidableEq α] (w : ι → ℕ),
      ∑ a ∈ s, w a = Fintype.card α → (Finset.univ.filter fun f : α → ι ↦
        (∀ i, f i ∈ s) ∧ ∀ a ∈ s, (Finset.univ.filter fun i ↦ f i = a).card = w a).card =
        Nat.multinomial s w := by
  classical
  intro s; induction s using Finset.induction_on with
  | empty =>
    intro α _ _ w hsum; simp only [Finset.sum_empty] at hsum; rw [Nat.multinomial_empty]
    have h0 : IsEmpty α := Fintype.card_eq_zero_iff.mp hsum.symm
    rw [Finset.filter_true_of_mem fun _ _ ↦ ⟨fun i ↦ IsEmpty.elim h0 i, by simp⟩,
      Finset.card_univ, Fintype.card_fun, ← hsum, pow_zero]
  | @insert a s ha ih =>
    intro α _ _ w hsum; rw [Finset.sum_insert ha] at hsum; rw [Nat.multinomial_insert ha w]
    let A : Finset (α → ι) := Finset.univ.filter fun f ↦
      (∀ i, f i ∈ insert a s) ∧ ∀ x ∈ insert a s, (Finset.univ.filter fun i ↦ f i = x).card = w x
    let toS : (α → ι) → Finset α := fun f ↦ Finset.univ.filter fun i ↦ f i = a
    have hmem {f : α → ι} {S} (hf : toS f = S) {i} : f i = a ↔ i ∈ S := by rw [← hf]; simp [toS]
    rw [Finset.card_eq_sum_card_fiberwise (t := (Finset.univ : Finset α).powersetCard (w a))
      (f := toS) fun f hf ↦ by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hf
        exact Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, hf.2 a (Finset.mem_insert_self _ _)⟩]
    refine (Finset.sum_congr rfl (g := fun _ ↦ Nat.multinomial s w) fun S hS ↦ ?_).trans
      (by simp [Finset.card_powersetCard, ← hsum])
    rw [Finset.mem_powersetCard] at hS
    have hcard_c : ∑ x ∈ s, w x = Fintype.card {i : α // i ∉ S} := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe, hS.2]; omega
    rw [← ih (α := {i : α // i ∉ S}) w hcard_c]
    refine Finset.card_bij (fun f _ i ↦ f i.1) (fun f hf ↦ ?_) (fun f₁ hf₁ f₂ hf₂ hfun ↦ ?_)
      (fun g hg ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ (Finset.mem_insert.mp
        (hf.1.1 i.1)).resolve_left fun hfa ↦ i.2 ((hmem hf.2).mp hfa), fun x hx ↦ ?_⟩
      have hxa : x ≠ a := fun h ↦ ha (h ▸ hx)
      rw [show (Finset.univ.filter fun j : {i : α // i ∉ S} ↦ f j.1 = x).card =
        (Finset.univ.filter fun i ↦ f i = x).card from card_filter_subtype_compl S
          (P := fun i ↦ f i = x) fun i hiS hix ↦ hxa (hix.symm.trans ((hmem hf.2).mpr hiS))]
      exact hf.1.2 x (Finset.mem_insert_of_mem hx)
    · simp only [Finset.mem_filter] at hf₁ hf₂; ext i; by_cases hi : i ∈ S
      · exact ((hmem hf₁.2).mpr hi).trans ((hmem hf₂.2).mpr hi).symm
      · exact congrFun hfun ⟨i, hi⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
      let f : α → ι := fun i ↦ if hi : i ∈ S then a else g ⟨i, hi⟩
      have htoS : toS f = S := by
        ext i; by_cases hi : i ∈ S
        · simp [toS, f, hi]
        · have hne : g ⟨i, hi⟩ ≠ a := fun h ↦ ha (h ▸ hg.1 ⟨i, hi⟩); simp [toS, f, hi, hne]
      refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ by
        dsimp [f]; split_ifs; exacts [Finset.mem_insert_self _ _,
          Finset.mem_insert_of_mem (hg.1 _)], fun x hx ↦ ?_⟩, htoS⟩,
        funext fun j ↦ by simp [f, j.2]⟩
      rcases Finset.mem_insert.mp hx with rfl | hxs
      · rw [show (Finset.univ.filter fun i ↦ f i = x) = toS f from rfl, htoS, hS.2]
      · have hxa : x ≠ a := fun h ↦ ha (h ▸ hxs)
        rw [← card_filter_subtype_compl S (P := fun i ↦ f i = x) fun i hiS hix ↦ by
          simp only [f, hiS, ↓reduceDIte] at hix; exact hxa hix.symm]
        convert hg.2 x hxs using 2; ext j; simp [f, j.2]

/-- Total tie-permitting labeled history count as a sum from `treeHeight t` to `t.numInternal`. -/
theorem numTiePermittingHistories_eq_sum_Icc (t : ReducedPlanarTree) :
    numTiePermittingHistories t =
      ∑ z ∈ Finset.Icc (treeHeight t) t.numInternal, eventHistoriesCount t z :=
  PhylogeneticTree.numTiePermittingHistories_eq_sum_Icc t

/-- Base case (i): for `none` or a single-leaf tree `some t`, `optEventHistoriesCount s z` is
`1` at `z = 0` and `0` otherwise. -/
theorem optEventHistoriesCount_leaf_or_none {s : Option ReducedPlanarTree}
    (hs : optNumLeaves s ≤ 1) (z : ℕ) : optEventHistoriesCount s z = if z = 0 then 1 else 0 := by
  cases s with
  | none => rw [optEventHistoriesCount_none]
  | some t =>
    have hpos := t.numLeaves_pos; have h1 : t.numLeaves = 1 := by simp at hs; omega
    rw [optEventHistoriesCount_some, (ReducedPlanarTree.numLeaves_eq_one_iff t).mp h1,
      eventHistoriesCount_leaf]

@[simp, grind =] theorem eventHistoriesCount_corolla (k z : ℕ) :
    eventHistoriesCount (ReducedPlanarTree.corolla k) z = if z = 1 then 1 else 0 := by
  have hh : treeHeight (ReducedPlanarTree.corolla k) = 1 := by
    rw [ReducedPlanarTree.corolla_def, treeHeight_node]; simp
  have hi := ReducedPlanarTree.numInternal_corolla k
  split_ifs with hz
  · subst hz; conv_lhs => rw [← hi]
    rw [eventHistoriesCount_numInternal_eq_numLabeledHistories, numLabeledHistories_corolla]
  · rcases eq_or_ne z 0 with rfl | hz0
    · exact eventHistoriesCount_eq_zero_of_lt_treeHeight (by omega)
    · exact eventHistoriesCount_eq_zero_of_numInternal_lt (by omega)

/-- Base case (ii): if every padded subtree has at most `1` leaf, then
`eventHistoriesCount (.node k children) z = if z = 1 then 1 else 0`. -/
theorem eventHistoriesCount_corolla_padded {r k : ℕ} {children : Fin (k + 2) → ReducedPlanarTree}
    (hr : IsAtMostRFurcating r (.node k children))
    (hle : ∀ j : Fin r, optNumLeaves (paddedSubtree r (.node k children) j) ≤ 1) (z : ℕ) :
    eventHistoriesCount (.node k children) z = if z = 1 then 1 else 0 := by
  have hk : k + 2 ≤ r := ((isAtMostRFurcating_node r k children).mp hr).1
  have hleaf : children = fun _ ↦ .leaf := funext fun i ↦ by
    have h := hle ⟨i.1, by omega⟩
    rw [paddedSubtree_node_of_lt (r := r) children ⟨i.1, by omega⟩ i.isLt,
      optNumLeaves_some] at h
    have hle1 : (children i).numLeaves ≤ 1 := h; have hpos := (children i).numLeaves_pos
    exact (ReducedPlanarTree.numLeaves_eq_one_iff (children i)).mp (by omega)
  rw [hleaf, ← ReducedPlanarTree.corolla_def]; exact eventHistoriesCount_corolla k z

/-! ### 3. Tie-Permitting Labeled History Recurrence for Specific Topologies -/

private def tagEventSet (r : ℕ) {m : ℕ} (tag : Fin m → Fin (2 ^ r - 1)) (j : Fin r) :
    Finset (Fin m) := Finset.univ.filter fun e ↦ eventTypeBit r ((tag e).1 + 1) j = 1

private def tagEventCount (r : ℕ) {m : ℕ} (tag : Fin m → Fin (2 ^ r - 1)) (j : Fin r) : ℕ :=
  (tagEventSet r tag j).card

private abbrev SubtreeHistory {r k : ℕ} (children : Fin (k + 2) → ReducedPlanarTree)
    (j : Fin r) (m : ℕ) : Type :=
  PProd (∀ hj : j.1 < k + 2, TiePermittingHistory (children ⟨j.1, hj⟩) m) (¬ j.1 < k + 2 → m = 0)

private lemma pprod_ext {α : Type*} {β : Prop} {x y : PProd α β} (h : x.1 = y.1) : x = y := by
  cases x; cases y; simp_all

private noncomputable instance instFintypeSubtreeHistory {r k : ℕ}
    (children : Fin (k + 2) → ReducedPlanarTree) (j : Fin r) (m : ℕ) :
    Fintype (SubtreeHistory children j m) :=
  if hj : j.1 < k + 2 then
    Fintype.ofEquiv (TiePermittingHistory (children ⟨j.1, hj⟩) m)
      ⟨fun g ↦ ⟨fun _ ↦ g, fun h ↦ absurd hj h⟩, fun s ↦ s.1 hj,
        fun _ ↦ rfl, fun _ ↦ pprod_ext rfl⟩
  else
    Fintype.ofEquiv (PLift (m = 0))
      ⟨fun p ↦ ⟨fun hj' ↦ absurd hj' hj, fun _ ↦ p.down⟩, fun s ↦ ⟨s.2 hj⟩,
        fun ⟨_⟩ ↦ rfl, fun _ ↦ pprod_ext (funext fun hj' ↦ absurd hj' hj)⟩

private lemma card_subtreeHistory {r k : ℕ} (children : Fin (k + 2) → ReducedPlanarTree)
    (j : Fin r) (m : ℕ) : Fintype.card (SubtreeHistory children j m) =
      optEventHistoriesCount (paddedSubtree r (.node k children) j) m := by
  by_cases hj : j.1 < k + 2
  · rw [paddedSubtree_node_of_lt (r := r) children j hj, optEventHistoriesCount_some,
      eventHistoriesCount_def]
    exact Fintype.card_congr ⟨fun s ↦ s.1 hj, fun g ↦ ⟨fun _ ↦ g, fun h ↦ absurd hj h⟩,
      fun _ ↦ pprod_ext rfl, fun _ ↦ rfl⟩
  · rw [paddedSubtree_node_of_ge (r := r) children j (by omega), optEventHistoriesCount_none]
    split_ifs with hm
    · subst hm; exact Fintype.card_eq_one_iff.mpr ⟨⟨fun hj' ↦ absurd hj' hj, fun _ ↦ rfl⟩,
        fun _ ↦ pprod_ext (funext fun hj' ↦ absurd hj' hj)⟩
    · rw [Fintype.card_eq_zero_iff]; exact ⟨fun s ↦ hm (s.2 hj)⟩

private lemma tiePermittingHistory_root_eq {k z : ℕ} (hz : 1 ≤ z)
    {children : Fin (k + 2) → ReducedPlanarTree} (f : TiePermittingHistory (.node k children) z) :
    f.toFun (.inl ()) = ⟨z - 1, by omega⟩ := by
  obtain ⟨w, hw⟩ := f.surjective ⟨z - 1, by omega⟩
  cases w with
  | inl _ => exact hw
  | inr p =>
    have hlt := f.strictMono_ancestor (.inr p) (.inl ())
      ((isAncestor_root_right (.inr p)).mpr trivial) (by rintro ⟨⟩)
    have := (f.toFun (.inl ())).isLt; have : (f.toFun (.inr p)).1 = z - 1 := congrArg Fin.val hw
    omega

private noncomputable def historyEventMask {r k z : ℕ}
    {children : Fin (k + 2) → ReducedPlanarTree} (f : TiePermittingHistory (.node k children) z)
    (e : Fin (z - 1)) : Finset (Fin r) :=
  Finset.univ.filter fun j : Fin r ↦ ∃ (hj : j.1 < k + 2)
    (u : InternalNode (children ⟨j.1, hj⟩)), (f.toFun (.inr ⟨⟨j.1, hj⟩, u⟩)).1 = e.1

private noncomputable def historyToTag {r k z : ℕ} (hk : k + 2 ≤ r) (hz : 1 ≤ z)
    {children : Fin (k + 2) → ReducedPlanarTree} (f : TiePermittingHistory (.node k children) z)
    (e : Fin (z - 1)) : Fin (2 ^ r - 1) :=
  (eventTypeEquivSubset r).symm ⟨historyEventMask (r := r) f e, by
    obtain ⟨w, hw⟩ := f.surjective ⟨e.1, by have := e.isLt; omega⟩
    cases w with
    | inl _ =>
      rw [tiePermittingHistory_root_eq hz f] at hw
      have : z - 1 = e.1 := congrArg Fin.val hw; have := e.isLt; omega
    | inr p => exact ⟨⟨p.1.1, by omega⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, p.1.isLt, p.2, congrArg Fin.val hw⟩⟩⟩

private lemma mem_tagEventSet_historyToTag {r k z : ℕ} (hk : k + 2 ≤ r) (hz : 1 ≤ z)
    {children : Fin (k + 2) → ReducedPlanarTree} (f : TiePermittingHistory (.node k children) z)
    {e : Fin (z - 1)} {j : Fin r} : e ∈ tagEventSet r (historyToTag hk hz f) j ↔
      j ∈ historyEventMask (r := r) f e := by
  rw [tagEventSet, Finset.mem_filter, and_iff_right (Finset.mem_univ _),
    ← mem_eventTypeEquivSubset_apply]
  dsimp only [historyToTag]; rw [Equiv.apply_symm_apply]

private noncomputable def historyToSub {r k z : ℕ} (hk : k + 2 ≤ r) (hz : 1 ≤ z)
    {children : Fin (k + 2) → ReducedPlanarTree} (f : TiePermittingHistory (.node k children) z)
    (j : Fin r) : SubtreeHistory children j (tagEventCount r (historyToTag hk hz f) j) :=
  ⟨fun hj ↦
    let iso := (tagEventSet r (historyToTag hk hz f) j).orderIsoOfFin rfl
    { toFun := fun u ↦ iso.symm
        ⟨⟨(f.toFun (.inr ⟨⟨j.1, hj⟩, u⟩)).1, by
            have hlt := f.strictMono_ancestor (.inr ⟨⟨j.1, hj⟩, u⟩) (.inl ())
              ((isAncestor_root_right _).mpr trivial) (by rintro ⟨⟩)
            rwa [tiePermittingHistory_root_eq hz f] at hlt⟩,
          (mem_tagEventSet_historyToTag hk hz f).mpr
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, u, rfl⟩)⟩
      surjective := fun m ↦ by
        obtain ⟨_, _, u, hu⟩ :=
          Finset.mem_filter.mp ((mem_tagEventSet_historyToTag hk hz f).mp (iso m).2)
        exact ⟨u, iso.injective (by rw [iso.apply_symm_apply]; exact Subtype.ext (Fin.ext hu))⟩
      strictMono_ancestor := fun u v huv hne ↦ iso.symm.strictMono <|
        Subtype.coe_lt_coe.mp <| Fin.lt_def.mpr <|
          f.strictMono_ancestor (.inr ⟨⟨j.1, hj⟩, u⟩) (.inr ⟨⟨j.1, hj⟩, v⟩)
            ((isAncestor_inr_inr _ _).mpr ⟨rfl, huv⟩)
            fun h ↦ hne (eq_of_heq (Sigma.mk.inj (Sum.inr.inj h)).2) },
  fun hnot ↦ by
    rw [tagEventCount, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    exact fun e he ↦
      hnot (Finset.mem_filter.mp ((mem_tagEventSet_historyToTag hk hz f).mp he)).2.1⟩

private lemma historyToSub_val {r k z : ℕ} (hk : k + 2 ≤ r) (hz : 1 ≤ z)
    {children : Fin (k + 2) → ReducedPlanarTree} (f : TiePermittingHistory (.node k children) z)
    (i : Fin (k + 2)) (u : InternalNode (children i)) :
    (((tagEventSet r (historyToTag hk hz f) ⟨i.1, by omega⟩).orderIsoOfFin rfl
      ((historyToSub hk hz f ⟨i.1, by omega⟩).1 i.isLt |>.toFun u)).1).1 =
    (f.toFun (.inr ⟨i, u⟩)).1 := by dsimp only [historyToSub]; rw [OrderIso.apply_symm_apply]

private lemma tagSub_preimage {r k z : ℕ} {children : Fin (k + 2) → ReducedPlanarTree}
    {tag : Fin (z - 1) → Fin (2 ^ r - 1)}
    (sub : ∀ j : Fin r, SubtreeHistory children j (tagEventCount r tag j))
    {e : Fin (z - 1)} {j : Fin r} (hj_bit : eventTypeBit r ((tag e).1 + 1) j = 1) :
    ∃ (hj : j.1 < k + 2) (u : InternalNode (children ⟨j.1, hj⟩)),
      ((tagEventSet r tag j).orderIsoOfFin rfl ((sub j).1 hj |>.toFun u)).1.1 = e.1 := by
  have he : e ∈ tagEventSet r tag j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_bit⟩
  have hj_pos : 0 < tagEventCount r tag j := Finset.card_pos.mpr ⟨e, he⟩
  have hj : j.1 < k + 2 := by
    by_contra hnot; rw [(sub j).2 hnot] at hj_pos; exact Nat.lt_irrefl 0 hj_pos
  let iso := (tagEventSet r tag j).orderIsoOfFin rfl
  obtain ⟨u, hu⟩ := ((sub j).1 hj).surjective (iso.symm ⟨e, he⟩)
  exact ⟨hj, u, by
    change ((iso ((sub j).1 hj |>.toFun u)).1).1 = e.1; rw [hu, iso.apply_symm_apply]⟩

private noncomputable def tagSubToHistory {r k z : ℕ} (hk : k + 2 ≤ r) (hz : 1 ≤ z)
    {children : Fin (k + 2) → ReducedPlanarTree} (tag : Fin (z - 1) → Fin (2 ^ r - 1))
    (sub : ∀ j : Fin r, SubtreeHistory children j (tagEventCount r tag j)) :
    TiePermittingHistory (.node k children) z where
  toFun := fun w ↦ match w with
    | .inl () => ⟨z - 1, by omega⟩
    | .inr ⟨i, u⟩ =>
      let e := ((tagEventSet r tag ⟨i.1, by omega⟩).orderIsoOfFin rfl
        ((sub ⟨i.1, by omega⟩).1 i.isLt |>.toFun u)).1
      ⟨e.1, by have := e.isLt; omega⟩
  surjective := fun y ↦ by
    by_cases hy : y.1 = z - 1
    · exact ⟨.inl (), Fin.ext hy.symm⟩
    · have hy_lt := y.isLt; obtain ⟨j, hj_mem⟩ := (eventTypeEquivSubset r (tag ⟨y.1, by omega⟩)).2
      obtain ⟨hj, u, hu⟩ := tagSub_preimage sub ((mem_eventTypeEquivSubset_apply _ _ _).mp hj_mem)
      exact ⟨.inr ⟨⟨j.1, hj⟩, u⟩, Fin.ext (by dsimp; rw [hu])⟩
  strictMono_ancestor := fun u v huv hne ↦ by
    rcases u with ⟨⟩ | ⟨i₁, u'⟩ <;> rcases v with ⟨⟩ | ⟨i₂, v'⟩
    · exact absurd rfl hne
    · exact False.elim ((isAncestor_root_left_inr ⟨i₂, v'⟩).mp huv)
    · dsimp; exact Fin.lt_def.mpr ((_ : Fin (z - 1)).isLt)
    · obtain ⟨hi, hanc⟩ := (isAncestor_inr_inr ⟨i₁, u'⟩ ⟨i₂, v'⟩).mp huv; dsimp at hi hanc; subst hi
      let iso := (tagEventSet r tag ⟨i₁.1, by omega⟩).orderIsoOfFin rfl
      have hlt := ((sub ⟨i₁.1, by omega⟩).1 i₁.isLt).strictMono_ancestor u' v' hanc
        fun h ↦ hne (congrArg (Sum.inr ∘ Sigma.mk i₁) h)
      exact Fin.lt_def.mpr (Fin.lt_def.mp (Subtype.coe_lt_coe.mpr (iso.strictMono hlt)))

private lemma tagSubToHistory_inr {r k z : ℕ} (hk : k + 2 ≤ r) (hz : 1 ≤ z)
    {children : Fin (k + 2) → ReducedPlanarTree} (tag : Fin (z - 1) → Fin (2 ^ r - 1))
    (sub : ∀ j : Fin r, SubtreeHistory children j (tagEventCount r tag j))
    (i : Fin (k + 2)) (u : InternalNode (children i)) :
    ((tagSubToHistory hk hz tag sub).toFun (.inr ⟨i, u⟩)).1 =
      (((tagEventSet r tag ⟨i.1, by omega⟩).orderIsoOfFin rfl
        ((sub ⟨i.1, by omega⟩).1 i.isLt |>.toFun u)).1).1 := rfl

private lemma sigma_ext_subtree {r k z : ℕ} {children : Fin (k + 2) → ReducedPlanarTree}
    {t₁ t₂ : Fin (z - 1) → Fin (2 ^ r - 1)}
    {s₁ : ∀ j : Fin r, SubtreeHistory children j (tagEventCount r t₁ j)}
    {s₂ : ∀ j : Fin r, SubtreeHistory children j (tagEventCount r t₂ j)} (ht : t₁ = t₂)
    (hs : ∀ (j : Fin r) (hj : j.1 < k + 2) (u : InternalNode (children ⟨j.1, hj⟩)),
      ((tagEventSet r t₁ j).orderIsoOfFin rfl ((s₁ j).1 hj |>.toFun u)).1.1 =
      ((tagEventSet r t₂ j).orderIsoOfFin rfl ((s₂ j).1 hj |>.toFun u)).1.1) :
    (⟨t₁, s₁⟩ : Σ t, ∀ j, SubtreeHistory children j (tagEventCount r t j)) = ⟨t₂, s₂⟩ := by
  subst ht; congr 1; funext j; apply pprod_ext; funext hj; apply TiePermittingHistory.ext
  funext u
  exact ((tagEventSet r t₁ j).orderIsoOfFin rfl).injective (Subtype.ext (Fin.ext (hs j hj u)))

private noncomputable def tiePermittingHistoryEquivTagSub {r k z : ℕ}
    {children : Fin (k + 2) → ReducedPlanarTree} (hk : k + 2 ≤ r) (hz : 1 ≤ z) :
    TiePermittingHistory (.node k children) z ≃
      Σ (tag : Fin (z - 1) → Fin (2 ^ r - 1)),
        ∀ j : Fin r, SubtreeHistory children j (tagEventCount r tag j) where
  toFun f := ⟨historyToTag hk hz f, historyToSub hk hz f⟩
  invFun p := tagSubToHistory hk hz p.1 p.2
  left_inv f := TiePermittingHistory.ext <| funext fun w ↦ match w with
    | .inl () => Fin.ext (congrArg Fin.val (tiePermittingHistory_root_eq hz f).symm)
    | .inr ⟨i, u⟩ => Fin.ext ((tagSubToHistory_inr hk hz
        (historyToTag hk hz f) (historyToSub hk hz f) i u).trans (historyToSub_val hk hz f i u))
  right_inv p := by
    rcases p with ⟨tag, sub⟩
    have htag : historyToTag hk hz (tagSubToHistory hk hz tag sub) = tag := by
      funext e; apply (eventTypeEquivSubset r).injective
      dsimp only [historyToTag]; rw [Equiv.apply_symm_apply]; ext j
      simp only [historyEventMask, Finset.mem_filter, Finset.mem_univ, true_and,
        mem_eventTypeEquivSubset_apply]
      refine ⟨fun ⟨hj, u, hu⟩ ↦ ?_, fun he ↦ let ⟨hj, u, hu⟩ := tagSub_preimage sub he
        ⟨hj, u, (tagSubToHistory_inr hk hz tag sub ⟨j.1, hj⟩ u).trans hu⟩⟩
      rw [tagSubToHistory_inr] at hu
      let iso := (tagEventSet r tag ⟨j.1, by omega⟩).orderIsoOfFin rfl
      have he_mem := (iso ((sub ⟨j.1, by omega⟩).1 hj |>.toFun u)).2
      rw [show (iso ((sub ⟨j.1, by omega⟩).1 hj |>.toFun u)).1 = e from Fin.ext hu] at he_mem
      exact (Finset.mem_filter.mp he_mem).2
    exact sigma_ext_subtree htag fun j hj u ↦
      (historyToSub_val hk hz (tagSubToHistory hk hz tag sub) ⟨j.1, hj⟩ u).trans
        (tagSubToHistory_inr hk hz tag sub ⟨j.1, hj⟩ u)

private lemma eventHistoriesCount_node_eq_sum_composition_direct {r k z : ℕ}
    {children : Fin (k + 2) → ReducedPlanarTree} (hk : k + 2 ≤ r) (hz : 1 ≤ z) :
    eventHistoriesCount (.node k children) z =
      ∑ c : {c : Composition (z + 2 ^ r - 2) // c.length = 2 ^ r - 1},
        (∏ j : Fin r, optEventHistoriesCount (paddedSubtree r (.node k children) j)
          (subtreeEventCount r z c.1 c.2 j)) *
        Nat.multinomial Finset.univ (simConfig r z c.1 c.2) := by
  classical
  have hr : 1 ≤ r := by omega
  rw [eventHistoriesCount_def, Fintype.card_congr (tiePermittingHistoryEquivTagSub hk hz),
    Fintype.card_sigma]; simp_rw [Fintype.card_pi, card_subtreeHistory]
  let fiber : (Fin (z - 1) → Fin (2 ^ r - 1)) →
      {c : Composition (z + 2 ^ r - 2) // c.length = 2 ^ r - 1} :=
    fun tag ↦ (compositionEquivSimConfig hz hr).symm
      ⟨fun κ ↦ (Finset.univ.filter fun e ↦ tag e = κ).card, by
        simpa using Finset.sum_card_fiberwise_eq_card_filter
          (Finset.univ : Finset (Fin (z - 1))) (Finset.univ : Finset (Fin (2 ^ r - 1))) tag⟩
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := fiber)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hfib_eq (tag) : fiber tag = c ↔ ∀ κ,
      (Finset.univ.filter fun e ↦ tag e = κ).card = simConfig r z c.1 c.2 κ :=
    ⟨fun h κ ↦ by
      simpa [fiber] using congrArg (fun x ↦ (compositionEquivSimConfig hz hr x).1 κ) h,
     fun h ↦ (compositionEquivSimConfig hz hr).injective (by ext κ; simpa [fiber] using h κ)⟩
  have htag_cnt (tag) (hfib : fiber tag = c) (j) :
      tagEventCount r tag j = subtreeEventCount r z c.1 c.2 j := by
    have hcard : tagEventCount r tag j =
        ∑ e : Fin (z - 1), eventTypeBit r ((tag e).1 + 1) j := by
      rw [tagEventCount, tagEventSet, Finset.card_filter]; refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [eventTypeBit_def]; by_cases h : Nat.testBit ((tag e).1 + 1) (r - 1 - j.1) <;> simp [h]
    rw [hcard, ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := tag) (fun _ _ ↦ Finset.mem_univ _), subtreeEventCount_apply]
    refine Finset.sum_congr rfl fun κ _ ↦ ?_
    have hconst : ∑ e ∈ Finset.univ.filter (fun e ↦ tag e = κ), eventTypeBit r ((tag e).1 + 1) j =
        ∑ _ ∈ Finset.univ.filter (fun e ↦ tag e = κ), eventTypeBit r (κ.1 + 1) j :=
      Finset.sum_congr rfl fun e he ↦ by rw [(Finset.mem_filter.mp he).2]
    rw [hconst, Finset.sum_const, smul_eq_mul, (hfib_eq tag).mp hfib κ]
  rw [Finset.sum_congr rfl fun tag htag ↦ Finset.prod_congr rfl fun j _ ↦ by
      rw [htag_cnt tag (Finset.mem_filter.mp htag).2 j],
    Finset.sum_const, smul_eq_mul, mul_comm]; congr 1
  rw [show (Finset.univ.filter fun tag : Fin (z - 1) → Fin (2 ^ r - 1) ↦ fiber tag = c) =
      Finset.univ.filter fun tag ↦ (∀ e, tag e ∈ (Finset.univ : Finset (Fin (2 ^ r - 1)))) ∧
      ∀ κ ∈ (Finset.univ : Finset (Fin (2 ^ r - 1))),
        (Finset.univ.filter fun e ↦ tag e = κ).card = simConfig r z c.1 c.2 κ by
    ext tag; simp [hfib_eq]]
  convert card_filter_fiber_eq (α := Fin (z - 1)) Finset.univ (simConfig r z c.1 c.2)
    (by rw [Fintype.card_fin]; exact sum_simConfig hz hr c.1 c.2)

/-- Simultaneity recurrence: recursive enumeration of $z$-event
tie-permitting labeled histories of an at-most-$r$-furcating tree `.node k children` when at
least one padded immediate subtree has more than one leaf. -/
theorem eventHistoriesCount_eq_sum_composition {r k : ℕ}
    {children : Fin (k + 2) → ReducedPlanarTree}
    (hr : IsAtMostRFurcating r (.node k children))
    (hgt : ∃ j : Fin r, 1 < optNumLeaves (paddedSubtree r (.node k children) j)) (z : ℕ) :
    eventHistoriesCount (.node k children) z =
      ∑ a ∈ Fintype.piFinset (fun j : Fin r ↦
        Finset.Icc (optTreeHeight (paddedSubtree r (.node k children) j))
          (min (optNumInternal (paddedSubtree r (.node k children) j)) (z - 1))),
        ∑ c ∈ (Finset.univ : Finset (Composition (z + 2 ^ r - 2))).filter
          (fun c ↦ c.length = 2 ^ r - 1),
          (if hlen : c.length = 2 ^ r - 1 then
            (∏ j : Fin r, if subtreeEventCount r z c hlen j = a j then 1 else 0) *
            (∏ j : Fin r, optEventHistoriesCount (paddedSubtree r (.node k children) j) (a j)) *
            Nat.multinomial Finset.univ (simConfig r z c hlen)
          else 0) := by
  have hk : k + 2 ≤ r := ((isAtMostRFurcating_node r k children).mp hr).1
  obtain ⟨j₀, hj₀⟩ := hgt
  have hj₀_lt : j₀.1 < k + 2 := by
    by_contra hnot; rw [paddedSubtree_node_of_ge (r := r) children j₀ (by omega),
      optNumLeaves_none] at hj₀; omega
  have hj₀_height : 1 ≤ optTreeHeight (paddedSubtree r (.node k children) j₀) := by
    rw [paddedSubtree_node_of_lt (r := r) children j₀ hj₀_lt, optNumLeaves_some] at hj₀
    rw [paddedSubtree_node_of_lt (r := r) children j₀ hj₀_lt, optTreeHeight_some,
      Nat.succ_le_iff, treeHeight_pos_iff]
    intro heq; rw [heq, ReducedPlanarTree.numLeaves_leaf] at hj₀; omega
  let A := Fintype.piFinset fun j : Fin r ↦ Finset.Icc
    (optTreeHeight (paddedSubtree r (.node k children) j))
    (min (optNumInternal (paddedSubtree r (.node k children) j)) (z - 1))
  change _ = ∑ a ∈ A, _
  by_cases hz : z ≤ 1
  · have hh : 2 ≤ treeHeight (.node k children) := by
      rw [treeHeight_node]
      have hle := Finset.le_sup (f := fun i : Fin (k + 2) ↦ treeHeight (children i))
        (Finset.mem_univ (⟨j₀.1, hj₀_lt⟩ : Fin (k + 2)))
      rw [paddedSubtree_node_of_lt (r := r) children j₀ hj₀_lt, optTreeHeight_some] at hj₀_height
      omega
    rw [eventHistoriesCount_eq_zero_of_lt_treeHeight (by omega), show A = ∅ from
      Finset.eq_empty_iff_forall_notMem.mpr fun a ha ↦ by
        have := Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp ha) j₀); omega, Finset.sum_empty]
  · classical
    have hz1 : 1 ≤ z := (by omega)
    have hr1 : 1 ≤ r := (by omega)
    rw [eventHistoriesCount_node_eq_sum_composition_direct hk hz1]; symm; rw [Finset.sum_comm]
    refine Finset.sum_bij (fun c hc ↦ ⟨c, (Finset.mem_filter.mp hc).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun c _ ↦ ⟨c.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.2⟩, rfl⟩) fun c hc ↦ ?_
    have hlen := (Finset.mem_filter.mp hc).2
    simp only [hlen, ↓reduceDIte, Fintype.prod_boole, ← funext_iff]
    rw [← Finset.sum_mul]; congr 1; simp only [ite_mul, one_mul, zero_mul]
    rw [show (∑ a ∈ A, if subtreeEventCount r z c hlen = a then
          ∏ j, optEventHistoriesCount (paddedSubtree r (.node k children) j) (a j) else 0) =
        if subtreeEventCount r z c hlen ∈ A then
          ∏ j, optEventHistoriesCount (paddedSubtree r (.node k children) j)
            (subtreeEventCount r z c hlen j) else 0 from by convert Finset.sum_ite_eq _ _ _]
    split_ifs with hmem
    · rfl
    · symm; dsimp only [A] at hmem; rw [Fintype.mem_piFinset] at hmem; push Not at hmem
      obtain ⟨j, hj⟩ := hmem; rw [Finset.mem_Icc] at hj
      have hle_z : subtreeEventCount r z c hlen j ≤ z - 1 :=
        (Finset.sum_le_sum fun κ _ ↦ Nat.mul_le_mul_left _ (eventTypeBit_le_one _ _ _)).trans_eq
          (by simpa using sum_simConfig hz1 hr1 c hlen)
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      cases hs : paddedSubtree r (.node k children) j with
      | none =>
        rw [hs, optTreeHeight_none, optNumInternal_none] at hj
        rw [optEventHistoriesCount_none, ite_eq_right_iff]; intro h0; omega
      | some u =>
        rw [hs, optTreeHeight_some, optNumInternal_some] at hj; rw [optEventHistoriesCount_some]
        by_cases hlt : subtreeEventCount r z c hlen j < treeHeight u
        · exact eventHistoriesCount_eq_zero_of_lt_treeHeight hlt
        · exact eventHistoriesCount_eq_zero_of_numInternal_lt (by omega)

/-! ### 4. Binary-Tree Recurrence and Table 3 Evaluations -/

private abbrev cast3 : Fin 3 ≃ Fin (2 ^ 2 - 1) :=
  (Fin.castOrderIso (by decide : 3 = 2 ^ 2 - 1)).toEquiv

private lemma sum_cast3 (f : Fin (2 ^ 2 - 1) → ℕ) :
    ∑ κ, f κ = f (cast3 0) + f (cast3 1) + f (cast3 2) := by
  rw [Fintype.sum_equiv cast3.symm f (fun i ↦ f (cast3 i)) (fun _ ↦ by simp), Fin.sum_univ_three]

private lemma multinomial_fin3_eq_choose (w : Fin 3 → ℕ) {m : ℕ}
    (hw : w 0 + w 1 + w 2 = m) (h1 : w 1 + w 2 ≤ m) (h2 : w 0 + w 2 ≤ m) :
    Nat.multinomial Finset.univ w =
      Nat.choose m (w 1 + w 2) * Nat.choose (w 1 + w 2) (w 1 + w 2 + (w 0 + w 2) - m) := by
  refine Nat.eq_of_mul_eq_mul_left (by positivity :
      0 < (w 0).factorial * (w 1).factorial * (w 2).factorial) ?_
  have hspec := Nat.multinomial_spec Finset.univ w
  rw [Fin.sum_univ_three, Fin.prod_univ_three, show w 0 + w 1 + w 2 = m by omega] at hspec
  have hc1 := Nat.choose_mul_factorial_mul_factorial h1
  have hc2 := Nat.choose_mul_factorial_mul_factorial (by omega : w 2 ≤ w 1 + w 2)
  rw [show m - (w 1 + w 2) = w 0 by omega] at hc1
  rw [show (w 1 + w 2) - w 2 = w 1 by omega] at hc2
  rw [show w 1 + w 2 + (w 0 + w 2) - m = w 2 by omega, hspec, ← hc1, ← hc2]; ring

private lemma ehc_bounds {t : ReducedPlanarTree} {m : ℕ} (h : eventHistoriesCount t m ≠ 0) :
    treeHeight t ≤ m ∧ m ≤ t.numInternal :=
  ⟨not_lt.mp fun hlt ↦ h (eventHistoriesCount_eq_zero_of_lt_treeHeight hlt),
   not_lt.mp fun hlt ↦ h (eventHistoriesCount_eq_zero_of_numInternal_lt hlt)⟩

/-- Binary-tree specialization ($r = 2$) of the tie-permitting labeled history recurrence. -/
theorem eventHistoriesCount_binaryNode (l u : ReducedPlanarTree) (z : ℕ) :
    eventHistoriesCount (binaryNode l u) z =
      if z = 0 then 0 else
        ∑ a₁ ∈ Finset.Icc (treeHeight l) (min l.numInternal (z - 1)),
          ∑ a₂ ∈ Finset.Icc (treeHeight u) (min u.numInternal (z - 1)),
            if z - 1 ≤ a₁ + a₂ then
              eventHistoriesCount l a₁ * eventHistoriesCount u a₂ *
                (Nat.choose (z - 1) a₁ * Nat.choose a₁ (a₁ + a₂ - (z - 1)))
            else 0 := by
  classical
  rcases eq_or_ne z 0 with rfl | hz
  · simp only [↓reduceIte, binaryNode_def]
    exact eventHistoriesCount_eq_zero_of_lt_treeHeight (by rw [treeHeight_node]; omega)
  · have hz1 : 1 ≤ z := Nat.pos_of_ne_zero hz; simp only [hz, ↓reduceIte]
    rw [binaryNode_def, eventHistoriesCount_node_eq_sum_composition_direct (r := 2) (k := 0)
      (by decide) hz1]
    let eFin : {v : Fin (2 ^ 2 - 1) → ℕ // ∑ κ, v κ = z - 1} ≃
        {w : Fin 3 → ℕ // w 0 + w 1 + w 2 = z - 1} :=
      ⟨fun v ↦ ⟨fun i ↦ v.1 (cast3 i), by dsimp only; rw [← sum_cast3 v.1]; exact v.2⟩,
       fun w ↦ ⟨fun κ ↦ w.1 (cast3.symm κ), by rw [sum_cast3]; simp [w.2]⟩,
       fun _ ↦ by ext κ; simp, fun _ ↦ by ext i; simp⟩
    let e := (compositionEquivSimConfig hz1 (r := 2) (by decide)).trans eFin
    have : Fintype {w : Fin 3 → ℕ // w 0 + w 1 + w 2 = z - 1} := Fintype.ofEquiv _ e
    refine (Fintype.sum_equiv e _ (fun w ↦ eventHistoriesCount l (w.1 1 + w.1 2) *
        eventHistoriesCount u (w.1 0 + w.1 2) * Nat.multinomial Finset.univ w.1) fun c ↦ ?_).trans
      ?_
    · have hb0 : ∀ k : Fin 3, eventTypeBit 2 ((cast3 k).1 + 1) 0 = if k = 0 then 0 else 1 := by
        decide
      have hb1 : ∀ k : Fin 3, eventTypeBit 2 ((cast3 k).1 + 1) 1 = if k = 1 then 0 else 1 := by
        decide
      have hs0 : subtreeEventCount 2 z c.1 c.2 0 =
          simConfig 2 z c.1 c.2 (cast3 1) + simConfig 2 z c.1 c.2 (cast3 2) := by
        rw [subtreeEventCount_apply, sum_cast3, hb0 0, hb0 1, hb0 2]; simp
      have hs1 : subtreeEventCount 2 z c.1 c.2 1 =
          simConfig 2 z c.1 c.2 (cast3 0) + simConfig 2 z c.1 c.2 (cast3 2) := by
        rw [subtreeEventCount_apply, sum_cast3, hb1 0, hb1 1, hb1 2]; simp
      have hmult : Nat.multinomial Finset.univ (simConfig 2 z c.1 c.2) =
          Nat.multinomial Finset.univ (fun i : Fin 3 ↦ simConfig 2 z c.1 c.2 (cast3 i)) := by
        simp only [Nat.multinomial, sum_cast3, Fin.sum_univ_three]
        rw [Fintype.prod_equiv cast3.symm _ (fun i ↦ (simConfig 2 z c.1 c.2 (cast3 i)).factorial)
          (fun _ ↦ by simp), Fin.prod_univ_three]
      rw [Fin.prod_univ_two, paddedSubtree_node_of_lt (r := 2) _ (0 : Fin 2) (by decide),
        paddedSubtree_node_of_lt (r := 2) _ (1 : Fin 2) (by decide), optEventHistoriesCount_some,
        optEventHistoriesCount_some]
      change eventHistoriesCount l (subtreeEventCount 2 z c.1 c.2 0) *
        eventHistoriesCount u (subtreeEventCount 2 z c.1 c.2 1) *
        Nat.multinomial Finset.univ (simConfig 2 z c.1 c.2) = _
      rw [hs0, hs1, hmult]; rfl
    let I₁ := Finset.Icc (treeHeight l) (min l.numInternal (z - 1))
    let I₂ := Finset.Icc (treeHeight u) (min u.numInternal (z - 1))
    let S := (I₁ ×ˢ I₂).filter fun p : ℕ × ℕ ↦ z - 1 ≤ p.1 + p.2
    let W := (Finset.univ : Finset {w : Fin 3 → ℕ // w 0 + w 1 + w 2 = z - 1}).filter
      fun w ↦ (w.1 1 + w.1 2, w.1 0 + w.1 2) ∈ S
    have hzero : ∀ w ∈ (Finset.univ : Finset _), w ∉ W →
        eventHistoriesCount l (w.1 1 + w.1 2) * eventHistoriesCount u (w.1 0 + w.1 2) *
          Nat.multinomial Finset.univ w.1 = 0 := fun w _ hw ↦ by
      by_contra hne
      have hl := ehc_bounds (t := l) (m := w.1 1 + w.1 2) fun h ↦ by simp [h] at hne
      have hu := ehc_bounds (t := u) (m := w.1 0 + w.1 2) fun h ↦ by simp [h] at hne
      have := w.2; exact hw (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hl.1, le_min hl.2 (by omega)⟩,
          Finset.mem_Icc.mpr ⟨hu.1, le_min hu.2 (by omega)⟩⟩, by omega⟩⟩)
    rw [← Finset.sum_subset (Finset.filter_subset _ _) hzero]
    rw [Finset.sum_nbij (s := W) (t := S)
        (fun w : {w : Fin 3 → ℕ // w 0 + w 1 + w 2 = z - 1} ↦ (w.1 1 + w.1 2, w.1 0 + w.1 2))
        (g := fun p : ℕ × ℕ ↦ eventHistoriesCount l p.1 * eventHistoriesCount u p.2 *
          (Nat.choose (z - 1) p.1 * Nat.choose p.1 (p.1 + p.2 - (z - 1))))
        (fun _ hw ↦ (Finset.mem_filter.mp hw).2)
        (fun w₁ _ w₂ _ h ↦ by
          obtain ⟨_, _⟩ := Prod.mk.inj h; have := w₁.2; have := w₂.2
          ext i; fin_cases i <;> dsimp <;> omega)
        (fun p hp ↦ by
          obtain ⟨hprod, hsum⟩ := Finset.mem_filter.mp hp
          obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hprod
          have h1 := (Finset.mem_Icc.mp hp1).2.trans (min_le_right _ _)
          have h2 := (Finset.mem_Icc.mp hp2).2.trans (min_le_right _ _)
          let v : Fin 3 → ℕ := ![z - 1 - p.1, z - 1 - p.2, p.1 + p.2 - (z - 1)]
          have hv1 : v 1 + v 2 = p.1 := by dsimp [v, Matrix.cons_val]; omega
          have hv2 : v 0 + v 2 = p.2 := by dsimp [v, Matrix.cons_val]; omega
          exact ⟨⟨v, by dsimp [v, Matrix.cons_val]; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨hv1 ▸ hp1, hv2 ▸ hp2⟩,
                by dsimp [v, Matrix.cons_val]; omega⟩⟩,
            Prod.ext hv1 hv2⟩)
        (fun w hw ↦ by
          obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp
            (Finset.mem_filter.mp (Finset.mem_filter.mp hw).2).1
          rw [multinomial_fin3_eq_choose w.1 w.2
            ((Finset.mem_Icc.mp hp1).2.trans (min_le_right _ _))
            ((Finset.mem_Icc.mp hp2).2.trans (min_le_right _ _))]),
      Finset.sum_filter, Finset.sum_product]

private lemma hammersleyTree_two_stats :
    treeHeight (hammersleyTree 2) = 1 ∧ (hammersleyTree 2).numInternal = 1 := by
  simp [hammersleyTree_of_ge_two, hammersleySplit_two, hammersleyTree_one, treeHeight_binaryNode,
    numInternal_binaryNode, treeHeight_leaf, ReducedPlanarTree.numInternal_leaf]

private lemma hammersleyTree_three_stats :
    treeHeight (hammersleyTree 3) = 2 ∧ (hammersleyTree 3).numInternal = 2 := by
  simp [hammersleyTree_of_ge_two, hammersleySplit_three, hammersleyTree_one, treeHeight_binaryNode,
    numInternal_binaryNode, treeHeight_leaf, ReducedPlanarTree.numInternal_leaf]

@[simp] theorem eventHistoriesCount_hammersleyTree_two (z : ℕ) :
    eventHistoriesCount (hammersleyTree 2) z = if z = 1 then 1 else 0 := by
  rw [hammersleyTree_of_ge_two (by decide), hammersleySplit_two, show 2 - 1 = 1 by decide,
    hammersleyTree_one, eventHistoriesCount_binaryNode]
  rcases eq_or_ne z 0 with rfl | hz; · simp
  rcases eq_or_ne z 1 with rfl | hz1
  · simp [treeHeight_leaf, ReducedPlanarTree.numInternal_leaf]
  · simp [hz, hz1, treeHeight_leaf, ReducedPlanarTree.numInternal_leaf, show 1 < z by omega]

@[simp] theorem eventHistoriesCount_hammersleyTree_three (z : ℕ) :
    eventHistoriesCount (hammersleyTree 3) z = if z = 2 then 1 else 0 := by
  rw [hammersleyTree_of_ge_two (by decide), hammersleySplit_three, show 3 - 1 = 2 by decide,
    hammersleyTree_one, eventHistoriesCount_binaryNode]
  rcases eq_or_ne z 0 with rfl | hz; · simp
  rcases eq_or_ne z 1 with rfl | hz1
  · simp [treeHeight_leaf, ReducedPlanarTree.numInternal_leaf, hammersleyTree_two_stats.1]
  rcases eq_or_ne z 2 with rfl | hz2
  · simp [treeHeight_leaf, ReducedPlanarTree.numInternal_leaf,
      hammersleyTree_two_stats.1, hammersleyTree_two_stats.2]
  · simp [hz, hz2, treeHeight_leaf, ReducedPlanarTree.numInternal_leaf, hammersleyTree_two_stats.1,
      hammersleyTree_two_stats.2, show min 1 (z - 1) = 1 by omega, show ¬ z ≤ 2 by omega]

/-- Sanity check on small Hammersley tree: $E(\mathrm{hammersleyTree}\;4, 2) = 1$. -/
theorem eventHistoriesCount_hammersleyTree_four_two :
    eventHistoriesCount (hammersleyTree 4) 2 = 1 := by
  rw [hammersleyTree_of_ge_two (by decide), hammersleySplit_of_ge_four (by decide)]
  simp [eventHistoriesCount_binaryNode, hammersleyTree_two_stats.1, hammersleyTree_two_stats.2]

/-- Sanity check on small Hammersley tree: $E(\mathrm{hammersleyTree}\;4, 3) = 2$. -/
theorem eventHistoriesCount_hammersleyTree_four_three :
    eventHistoriesCount (hammersleyTree 4) 3 = 2 := by
  rw [hammersleyTree_of_ge_two (by decide), hammersleySplit_of_ge_four (by decide)]
  simp [eventHistoriesCount_binaryNode, hammersleyTree_two_stats.1, hammersleyTree_two_stats.2]

/-- Sanity check on small Hammersley tree: $E(\mathrm{hammersleyTree}\;5, 3) = 2$. -/
theorem eventHistoriesCount_hammersleyTree_five_three :
    eventHistoriesCount (hammersleyTree 5) 3 = 2 := by
  rw [hammersleyTree_of_ge_two (by decide), hammersleySplit_of_ge_four (by decide)]
  simp [eventHistoriesCount_binaryNode, hammersleyTree_two_stats.1,
    hammersleyTree_two_stats.2, hammersleyTree_three_stats.1, hammersleyTree_three_stats.2]

/-- Sanity check on small Hammersley tree: $E(\mathrm{hammersleyTree}\;5, 4) = 3$. -/
theorem eventHistoriesCount_hammersleyTree_five_four :
    eventHistoriesCount (hammersleyTree 5) 4 = 3 := by
  rw [hammersleyTree_of_ge_two (by decide), hammersleySplit_of_ge_four (by decide)]
  simp [eventHistoriesCount_binaryNode, hammersleyTree_two_stats.1,
    hammersleyTree_two_stats.2, hammersleyTree_three_stats.1, hammersleyTree_three_stats.2]

end Papers.arxiv_2511_16799
