module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mariami Gamsakhurdia, Matthias Baaz, Anela
   Lolic, "Skolemization and Decidability of the Bernays-Schoenfinkel Class in Goedel Logics",
   arXiv:2512.05772, https://arxiv.org/abs/2512.05772. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_05772.Syntax
public import Mathlib.Topology.Perfect
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Set.Card
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Order.Monotone
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# First-Order Gödel Logic Semantics

This module defines Gödel truth-value sets, prototypical Gödel sets (`V_{[0,1]}`, `V_↓`, `V_↑`,
`V_m`), `V`-interpretations and recursive evaluation (Definition 1, `main.tex:531-542`),
1-entailment, validity, Gödel logics `G_V`, 1-satisfiability, `>0`-satisfiability (Definitions
2–5, 11), Proposition 1 (`p - 1.1`), order-isomorphism invariance, non-duality (Remark,
`main.tex:562-564`), and topological notions (Definition 6, `d - 1.6`).

## Main definitions

* `GoedelSet`, `VStd`, `VDown`, `VUp`, `VFin`: Gödel truth-value sets.
* `GInterp`, `GInterp.eval`, `GInterp.evalSentence`: `V`-interpretations and truth evaluation.
* `Entails`, `Valid`, `GoedelLogic`, `Sat₁`, `SatPos`: semantic relations.
* `IsLimitPoint`, `IsIsolatedIn`: topological definitions bridged to Mathlib's `AccPt`,
  `PerfectSpace`, and `Perfect`.

## Main results

* `satPos_iff_sat₁_neg_neg`: `>0`-satisfiability of `A` coincides with 1-satisfiability of `¬¬A`.
* `not_valid_lem`, `not_sat₁_neg_lem`: non-duality of validity and unsatisfiability.
* `goedelLogic_anti`: `V ⊆ V' → G_{V'} ⊆ G_V` (Proposition 1, `p - 1.1`).
* `goedelLogic_eq_of_orderIso`: order-isomorphic Gödel sets define identical Gödel logics.
-/

public section

namespace Papers.arxiv_2512_05772

open FirstOrder FirstOrder.Language Topology Filter

universe u v w

/-! ### Gödel truth-value sets (Definition 1) -/

/-- A Gödel truth-value set (Definition 1, `main.tex:531-533`): a closed subset `V ⊆ [0, 1]`
containing both `0` and `1`. -/
@[ext]
structure GoedelSet where
  /-- The underlying set of real truth values. -/
  carrier : Set ℝ
  /-- `V` is closed in `ℝ`. -/
  isClosed : IsClosed carrier
  /-- `V ⊆ [0, 1]`. -/
  subset_Icc : carrier ⊆ Set.Icc (0 : ℝ) 1
  /-- `0 ∈ V`. -/
  zero_mem : (0 : ℝ) ∈ carrier
  /-- `1 ∈ V`. -/
  one_mem : (1 : ℝ) ∈ carrier

instance : SetLike GoedelSet ℝ where
  coe := GoedelSet.carrier
  coe_injective V W h := by cases V; cases W; congr

namespace GoedelSet

theorem nonneg {V : GoedelSet} {x : ℝ} (hx : x ∈ V) : 0 ≤ x :=
  (V.subset_Icc hx).1

theorem le_one {V : GoedelSet} {x : ℝ} (hx : x ∈ V) : x ≤ 1 :=
  (V.subset_Icc hx).2

theorem bddBelow (V : GoedelSet) {S : Set ℝ} (hS : S ⊆ V) : BddBelow S :=
  ⟨0, fun _ hx ↦ V.nonneg (hS hx)⟩

theorem bddAbove (V : GoedelSet) {S : Set ℝ} (hS : S ⊆ V) : BddAbove S :=
  ⟨1, fun _ hx ↦ V.le_one (hS hx)⟩

theorem sInf_mem (V : GoedelSet) {S : Set ℝ} (hS : S ⊆ V) (hne : S.Nonempty) : sInf S ∈ V := by
  have hcl : sInf S ∈ closure S := csInf_mem_closure hne (V.bddBelow hS)
  have hsub : closure S ⊆ V.carrier := (closure_mono hS).trans V.isClosed.closure_eq.subset
  exact hsub hcl

theorem sSup_mem (V : GoedelSet) {S : Set ℝ} (hS : S ⊆ V) (hne : S.Nonempty) : sSup S ∈ V := by
  have hcl : sSup S ∈ closure S := csSup_mem_closure hne (V.bddAbove hS)
  have hsub : closure S ⊆ V.carrier := (closure_mono hS).trans V.isClosed.closure_eq.subset
  exact hsub hcl

theorem sInf_range_mem (V : GoedelSet) {ι : Type*} [Nonempty ι] {f : ι → ℝ}
    (hf : ∀ i, f i ∈ V) : sInf (Set.range f) ∈ V :=
  V.sInf_mem (Set.range_subset_iff.mpr hf) (Set.range_nonempty f)

theorem sSup_range_mem (V : GoedelSet) {ι : Type*} [Nonempty ι] {f : ι → ℝ}
    (hf : ∀ i, f i ∈ V) : sSup (Set.range f) ∈ V :=
  V.sSup_mem (Set.range_subset_iff.mpr hf) (Set.range_nonempty f)

theorem bddBelow_range (V : GoedelSet) {ι : Type*} {f : ι → ℝ} (hf : ∀ i, f i ∈ V) :
    BddBelow (Set.range f) :=
  V.bddBelow (Set.range_subset_iff.mpr hf)

theorem bddAbove_range (V : GoedelSet) {ι : Type*} {f : ι → ℝ} (hf : ∀ i, f i ∈ V) :
    BddAbove (Set.range f) :=
  V.bddAbove (Set.range_subset_iff.mpr hf)

end GoedelSet

/-! ### Gödel implication on `[0, 1]` -/

/-- Gödel implication operation on `ℝ` (Definition 1(4), `main.tex:537-538`):
`a ⊃ b = 1` if `a ≤ b`, and `b` if `a > b`. -/
noncomputable def goedelImp (a b : ℝ) : ℝ :=
  if a ≤ b then 1 else b

theorem goedelImp_of_le {a b : ℝ} (h : a ≤ b) : goedelImp a b = 1 := by
  simp [goedelImp, h]

theorem goedelImp_of_gt {a b : ℝ} (h : b < a) : goedelImp a b = b := by
  simp [goedelImp, not_le.mpr h]

theorem goedelImp_mem {V : GoedelSet} {a b : ℝ} (hb : b ∈ V) : goedelImp a b ∈ V := by
  unfold goedelImp
  split_ifs
  · exact V.one_mem
  · exact hb

theorem goedelImp_eq_one_iff_le {a b : ℝ} (ha : a ≤ 1) : goedelImp a b = 1 ↔ a ≤ b := by
  unfold goedelImp
  split_ifs with h
  · simp [h]
  · constructor
    · intro hb; exfalso; exact h (hb ▸ ha)
    · intro hle; exact False.elim (h hle)

theorem goedelImp_zero_right {a : ℝ} (ha : 0 ≤ a) : goedelImp a 0 = if a = 0 then 1 else 0 := by
  unfold goedelImp
  by_cases h0 : a = 0
  · subst h0; simp
  · have hpos : ¬ a ≤ 0 := not_le.mpr (lt_of_le_of_ne ha (Ne.symm h0))
    simp [h0, hpos]

theorem goedelImp_zero_left {b : ℝ} (hb : 0 ≤ b) : goedelImp 0 b = 1 :=
  goedelImp_of_le hb

theorem goedelImp_one_left {b : ℝ} (hb : b ≤ 1) : goedelImp 1 b = b := by
  unfold goedelImp
  split_ifs with h
  · linarith
  · rfl

theorem goedelImp_one_right {a : ℝ} (ha : a ≤ 1) : goedelImp a 1 = 1 :=
  goedelImp_of_le ha

/-! ### Prototypical Gödel sets (`main.tex:585-590`) -/

/-- Standard Gödel set `V_{[0,1]} = [0, 1]`. -/
def VStd : GoedelSet where
  carrier := Set.Icc (0 : ℝ) 1
  isClosed := isClosed_Icc
  subset_Icc := subset_rfl
  zero_mem := ⟨le_rfl, zero_le_one⟩
  one_mem := ⟨zero_le_one, le_rfl⟩

/-- Decreasing Gödel set `V_↓ = {0} ∪ {1 / (k + 1) : k ∈ ℕ}` (`main.tex:587`). -/
noncomputable def VDown : GoedelSet where
  carrier := {0} ∪ Set.range (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1))
  isClosed := by
    rw [← isOpen_compl_iff, Metric.isOpen_iff]
    intro x hx
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_singleton_iff, Set.mem_range, not_or,
      not_exists] at hx
    rcases hx with ⟨hx0, hxrange⟩
    by_cases hneg : x < 0
    · refine ⟨-x, by linarith, fun y hy ↦ ?_⟩
      rw [Metric.mem_ball, Real.dist_eq] at hy
      have hyneg : y < 0 := by linarith [(abs_lt.mp hy).2]
      rintro (rfl | ⟨k, rfl⟩)
      · linarith
      · have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        linarith
    · have hxpos : 0 < x := lt_of_le_of_ne (not_lt.mp hneg) (Ne.symm hx0)
      obtain ⟨K, hK⟩ := exists_nat_gt (2 / x)
      let F : Finset ℝ := (Finset.range (K + 1)).image (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1))
      have hxF : x ∉ (F : Set ℝ) := by
        simp only [F, Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
        rintro ⟨k, _, hk⟩
        exact hxrange k hk
      have hopen : IsOpen ((F : Set ℝ)ᶜ ∩ Set.Ioi (x / 2)) :=
        (Finset.isClosed F).isOpen_compl.inter isOpen_Ioi
      have hxmem : x ∈ (F : Set ℝ)ᶜ ∩ Set.Ioi (x / 2) := ⟨hxF, Set.mem_Ioi.mpr (by linarith)⟩
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen x hxmem
      refine ⟨ε, hε, fun y hy ↦ ?_⟩
      obtain ⟨hyF, hygt⟩ := hball hy
      simp only [Set.mem_Ioi] at hygt
      rintro (rfl | ⟨k, rfl⟩)
      · linarith
      · have hk_lt : k < K + 1 := by
          have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
          have h1 : (k : ℝ) + 1 < 2 / x := by
            rw [lt_div_iff₀ hxpos]
            have := (lt_div_iff₀ hpos).mp hygt
            linarith
          have h2 : (k : ℝ) < (K : ℝ) := by linarith
          exact Nat.lt_succ_of_lt (Nat.cast_lt.mp h2)
        apply hyF
        simp only [F, Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
        exact ⟨k, hk_lt, rfl⟩
  subset_Icc := by
    rintro x (rfl | ⟨k, rfl⟩)
    · exact ⟨le_rfl, zero_le_one⟩
    · refine ⟨by positivity, ?_⟩
      rw [div_le_one (by positivity)]
      linarith
  zero_mem := Or.inl rfl
  one_mem := Or.inr ⟨0, by norm_num⟩

/-- Increasing Gödel set `V_↑ = {1} ∪ {1 - 1 / (k + 1) : k ∈ ℕ}` (`main.tex:588`). -/
noncomputable def VUp : GoedelSet where
  carrier := {1} ∪ Set.range (fun k : ℕ ↦ 1 - (1 : ℝ) / ((k : ℝ) + 1))
  isClosed := by
    have heq : ({1} ∪ Set.range (fun k : ℕ ↦ 1 - (1 : ℝ) / ((k : ℝ) + 1)) : Set ℝ) =
        (fun y : ℝ ↦ 1 - y) ⁻¹' VDown.carrier := by
      ext x
      simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_range, Set.mem_preimage, VDown]
      constructor
      · rintro (rfl | ⟨k, rfl⟩)
        · left; ring
        · right; exact ⟨k, by ring⟩
      · rintro (h | ⟨k, hk⟩)
        · left; linarith
        · right; exact ⟨k, by linarith⟩
    rw [heq]
    exact VDown.isClosed.preimage (continuous_const.sub continuous_id)
  subset_Icc := by
    rintro x (rfl | ⟨k, rfl⟩)
    · exact ⟨zero_le_one, le_rfl⟩
    · have h1 : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      have h0 : 0 ≤ (1 : ℝ) / ((k : ℝ) + 1) := by positivity
      exact ⟨by linarith, by linarith⟩
  zero_mem := Or.inr ⟨0, by norm_num⟩
  one_mem := Or.inl rfl

/-- Finite `m`-valued Gödel set `V_m = {1} ∪ {1 - 1 / (k + 1) : k < m - 1}` for `m ≥ 2`
(`main.tex:589`, reading the intended range `1 ≤ k ≤ m - 1`). For `m = 2`, `VFin 2 = {0, 1}`. -/
noncomputable def VFin (m : ℕ) (hm : 2 ≤ m) : GoedelSet where
  carrier := {1} ∪ (fun k : ℕ ↦ 1 - (1 : ℝ) / ((k : ℝ) + 1)) '' Set.Iio (m - 1)
  isClosed := ((Set.finite_singleton 1).union ((Set.finite_Iio (m - 1)).image _)).isClosed
  subset_Icc := by
    rintro x (rfl | ⟨k, _, rfl⟩)
    · exact ⟨zero_le_one, le_rfl⟩
    · have h1 : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      have h0 : 0 ≤ (1 : ℝ) / ((k : ℝ) + 1) := by positivity
      exact ⟨by linarith, by linarith⟩
  zero_mem := Or.inr ⟨0, Set.mem_Iio.mpr (by omega), by norm_num⟩
  one_mem := Or.inl rfl

theorem VFin_two_carrier : (VFin 2 (le_refl 2)).carrier = {0, 1} := by
  ext x
  simp only [VFin, Set.mem_union, Set.mem_singleton_iff, Set.mem_image, Set.mem_Iio,
    Set.mem_insert_iff]
  constructor
  · rintro (rfl | ⟨k, hk, rfl⟩)
    · exact Or.inr rfl
    · have hk0 : k = 0 := by omega
      subst hk0
      left; norm_num
  · rintro (rfl | rfl)
    · exact Or.inr ⟨0, by omega, by norm_num⟩
    · exact Or.inl rfl

theorem VFin_finite (m : ℕ) (hm : 2 ≤ m) : (VFin m hm).carrier.Finite :=
  (Set.finite_singleton 1).union ((Set.finite_Iio (m - 1)).image _)

theorem VFin_subset_succ (m : ℕ) (hm : 2 ≤ m) :
    (VFin m hm : Set ℝ) ⊆ VFin (m + 1) (by omega) := by
  rintro x (rfl | ⟨k, hk, rfl⟩)
  · exact Or.inl rfl
  · exact Or.inr ⟨k, by simp only [Set.mem_Iio] at hk ⊢; omega, rfl⟩

theorem VFin_subset_VUp (m : ℕ) (hm : 2 ≤ m) : (VFin m hm : Set ℝ) ⊆ VUp := by
  rintro x (rfl | ⟨k, _, rfl⟩)
  · exact Or.inl rfl
  · exact Or.inr ⟨k, rfl⟩

private theorem one_sub_inv_injective :
    Function.Injective (fun k : ℕ ↦ 1 - (1 : ℝ) / ((k : ℝ) + 1)) := by
  intro a b hab
  have h1 : (1 : ℝ) / ((a : ℝ) + 1) = (1 : ℝ) / ((b : ℝ) + 1) := by linarith
  have ha : (a : ℝ) + 1 ≠ 0 := by positivity
  have hb : (b : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (a : ℝ) + 1 = (b : ℝ) + 1 := by
    have := (div_eq_div_iff ha hb).mp h1
    linarith
  have hcast : (a : ℝ) = (b : ℝ) := by linarith
  exact Nat.cast_injective hcast

private theorem inv_succ_injective :
    Function.Injective (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) := by
  intro a b hab
  have ha : (a : ℝ) + 1 ≠ 0 := by positivity
  have hb : (b : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (a : ℝ) + 1 = (b : ℝ) + 1 := by
    have := (div_eq_div_iff ha hb).mp hab
    linarith
  have hcast : (a : ℝ) = (b : ℝ) := by linarith
  exact Nat.cast_injective hcast

theorem VFin_ncard (m : ℕ) (hm : 2 ≤ m) : (VFin m hm).carrier.ncard = m := by
  have hnotmem : (1 : ℝ) ∉ (fun k : ℕ ↦ 1 - (1 : ℝ) / ((k : ℝ) + 1)) '' Set.Iio (m - 1) := by
    rintro ⟨k, _, hk⟩
    have hpos : (0 : ℝ) < (1 : ℝ) / ((k : ℝ) + 1) := by positivity
    linarith
  change ({1} ∪ (fun k : ℕ ↦ 1 - (1 : ℝ) / ((k : ℝ) + 1)) '' Set.Iio (m - 1)).ncard = m
  rw [Set.singleton_union, Set.ncard_insert_of_notMem hnotmem ((Set.finite_Iio (m - 1)).image _),
    Set.ncard_image_of_injective _ one_sub_inv_injective]
  have hIio : (Set.Iio (m - 1)).ncard = m - 1 := by
    rw [show Set.Iio (m - 1) = ((Finset.range (m - 1) : Finset ℕ) : Set ℕ) by
      ext k; simp, Set.ncard_coe_finset, Finset.card_range]
  rw [hIio]
  omega

theorem VUp_infinite : VUp.carrier.Infinite :=
  (Set.infinite_range_of_injective one_sub_inv_injective).mono Set.subset_union_right

theorem VDown_infinite : VDown.carrier.Infinite :=
  (Set.infinite_range_of_injective inv_succ_injective).mono Set.subset_union_right

theorem VStd_infinite : VStd.carrier.Infinite :=
  VUp_infinite.mono VUp.subset_Icc

theorem VUp_countable : VUp.carrier.Countable :=
  (Set.countable_singleton 1).union (Set.countable_range _)

theorem VDown_countable : VDown.carrier.Countable :=
  (Set.countable_singleton 0).union (Set.countable_range _)

theorem VStd_uncountable : ¬VStd.carrier.Countable := by
  change ¬(Set.Icc (0 : ℝ) 1).Countable
  rw [Cardinal.Real.Icc_countable_iff]
  norm_num

theorem mem_VStd_iff {x : ℝ} : x ∈ VStd ↔ 0 ≤ x ∧ x ≤ 1 := by rfl

theorem subset_VStd (V : GoedelSet) : (V : Set ℝ) ⊆ VStd := V.subset_Icc

theorem mem_VDown_iff {x : ℝ} :
    x ∈ VDown ↔ x = 0 ∨ ∃ k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) = x := by
  change x ∈ ({0} ∪ Set.range (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1))) ↔ _
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_range]

theorem mem_VUp_iff {x : ℝ} :
    x ∈ VUp ↔ x = 1 ∨ ∃ k : ℕ, 1 - (1 : ℝ) / ((k : ℝ) + 1) = x := by
  change x ∈ ({1} ∪ Set.range (fun k : ℕ ↦ 1 - (1 : ℝ) / ((k : ℝ) + 1))) ↔ _
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_range]

theorem mem_VFin_iff {m : ℕ} {hm : 2 ≤ m} {x : ℝ} :
    x ∈ VFin m hm ↔ x = 1 ∨ ∃ k < m - 1, 1 - (1 : ℝ) / ((k : ℝ) + 1) = x := by
  change x ∈ ({1} ∪ (fun k : ℕ ↦ 1 - (1 : ℝ) / ((k : ℝ) + 1)) '' Set.Iio (m - 1)) ↔ _
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_image, Set.mem_Iio]

theorem mem_VFin_two_iff {x : ℝ} :
    x ∈ VFin 2 (le_refl 2) ↔ x = 0 ∨ x = 1 := by
  change x ∈ (VFin 2 (le_refl 2)).carrier ↔ _
  rw [VFin_two_carrier]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]

theorem VFin_two_subset (V : GoedelSet) : (VFin 2 (le_refl 2) : Set ℝ) ⊆ V := by
  intro x hx
  rcases mem_VFin_two_iff.mp hx with rfl | rfl
  · exact V.zero_mem
  · exact V.one_mem

/-! ### `V`-interpretations and recursive evaluation (Definition 1) -/

/-- A `V`-interpretation of a first-order language `L` on a domain `M`
(Definition 1, `main.tex:531-542`). -/
@[ext]
structure GInterp (L : Language.{u, v}) (V : GoedelSet) (M : Type w) where
  /-- Interpretation of `n`-ary function symbols (constants for `n = 0`). -/
  funMap : ∀ {n : ℕ}, L.Functions n → (Fin n → M) → M
  /-- Interpretation of `n`-ary relation symbols into `V`. -/
  relMap : ∀ {n : ℕ}, L.Relations n → (Fin n → M) → ℝ
  /-- Every relation evaluation lies in `V`. -/
  relMap_mem : ∀ {n : ℕ} (R : L.Relations n) (xs : Fin n → M), relMap R xs ∈ V

namespace GInterp

variable {L : Language.{u, v}} {L' : Language} {V V' : GoedelSet} {M N : Type*}
variable {α β : Type*}

/-- Evaluate a first-order term under a `V`-interpretation and variable assignment. -/
def realizeTerm (I : GInterp L V M) (v : α → M) : L.Term α → M
  | .var a => v a
  | .func f ts => I.funMap f (fun i ↦ I.realizeTerm v (ts i))

@[simp] theorem realizeTerm_var (I : GInterp L V M) (v : α → M) (a : α) :
    I.realizeTerm v (.var a) = v a := by rfl

@[simp] theorem realizeTerm_func (I : GInterp L V M) (v : α → M) {n : ℕ}
    (f : L.Functions n) (ts : Fin n → L.Term α) :
    I.realizeTerm v (.func f ts) = I.funMap f (fun i ↦ I.realizeTerm v (ts i)) := by rfl

theorem realizeTerm_relabel (I : GInterp L V M) (v : β → M) (g : α → β) :
    ∀ t : L.Term α, I.realizeTerm v (t.relabel g) = I.realizeTerm (v ∘ g) t
  | .var _ => rfl
  | .func f ts => by
    simp only [Term.relabel, realizeTerm_func]
    congr 1; funext i; exact I.realizeTerm_relabel v g (ts i)

theorem realizeTerm_subst (I : GInterp L V M) (v : β → M) (σ : α → L.Term β) :
    ∀ t : L.Term α, I.realizeTerm v (t.subst σ) = I.realizeTerm (fun a ↦ I.realizeTerm v (σ a)) t
  | .var _ => rfl
  | .func f ts => by
    simp only [Term.subst, realizeTerm_func]
    congr 1; funext i; exact I.realizeTerm_subst v σ (ts i)

/-- Recursive Gödel truth-value evaluation of a formula (Definition 1, `main.tex:533-541`). -/
noncomputable def eval [Nonempty M] (I : GInterp L V M) :
    ∀ {n : ℕ}, (α → M) → (Fin n → M) → GFormula L α n → ℝ
  | _, _, _, .bot => 0
  | _, v, xs, .rel R ts => I.relMap R (fun i ↦ I.realizeTerm (Sum.elim v xs) (ts i))
  | _, v, xs, .and φ ψ => min (I.eval v xs φ) (I.eval v xs ψ)
  | _, v, xs, .or φ ψ => max (I.eval v xs φ) (I.eval v xs ψ)
  | _, v, xs, .imp φ ψ => goedelImp (I.eval v xs φ) (I.eval v xs ψ)
  | _, v, xs, .all φ => sInf (Set.range fun u : M ↦ I.eval v (Fin.snoc xs u) φ)
  | _, v, xs, .ex φ => sSup (Set.range fun u : M ↦ I.eval v (Fin.snoc xs u) φ)

/-- Evaluate a closed sentence under a `V`-interpretation. -/
noncomputable def evalSentence [Nonempty M] (I : GInterp L V M) (φ : GSentence L) : ℝ :=
  I.eval Empty.elim Fin.elim0 φ

theorem evalSentence_eq [Nonempty M] (I : GInterp L V M) (φ : GSentence L) :
    I.evalSentence φ = I.eval Empty.elim Fin.elim0 φ := by rfl

@[simp] theorem eval_bot [Nonempty M] (I : GInterp L V M) {n : ℕ} (v : α → M) (xs : Fin n → M) :
    I.eval v xs .bot = 0 := by rfl

@[simp] theorem eval_rel [Nonempty M] (I : GInterp L V M) {n k : ℕ} (v : α → M) (xs : Fin n → M)
    (R : L.Relations k) (ts : Fin k → L.Term (α ⊕ Fin n)) :
    I.eval v xs (.rel R ts) = I.relMap R (fun i ↦ I.realizeTerm (Sum.elim v xs) (ts i)) := by rfl

@[simp] theorem eval_and [Nonempty M] (I : GInterp L V M) {n : ℕ} (v : α → M) (xs : Fin n → M)
    (φ ψ : GFormula L α n) :
    I.eval v xs (φ.and ψ) = min (I.eval v xs φ) (I.eval v xs ψ) := by rfl

@[simp] theorem eval_or [Nonempty M] (I : GInterp L V M) {n : ℕ} (v : α → M) (xs : Fin n → M)
    (φ ψ : GFormula L α n) :
    I.eval v xs (φ.or ψ) = max (I.eval v xs φ) (I.eval v xs ψ) := by rfl

@[simp] theorem eval_imp [Nonempty M] (I : GInterp L V M) {n : ℕ} (v : α → M) (xs : Fin n → M)
    (φ ψ : GFormula L α n) :
    I.eval v xs (φ.imp ψ) = goedelImp (I.eval v xs φ) (I.eval v xs ψ) := by rfl

@[simp] theorem eval_all [Nonempty M] (I : GInterp L V M) {n : ℕ} (v : α → M) (xs : Fin n → M)
    (φ : GFormula L α (n + 1)) :
    I.eval v xs φ.all = sInf (Set.range fun u : M ↦ I.eval v (Fin.snoc xs u) φ) := by rfl

@[simp] theorem eval_ex [Nonempty M] (I : GInterp L V M) {n : ℕ} (v : α → M) (xs : Fin n → M)
    (φ : GFormula L α (n + 1)) :
    I.eval v xs φ.ex = sSup (Set.range fun u : M ↦ I.eval v (Fin.snoc xs u) φ) := by rfl

theorem eval_mem [Nonempty M] (I : GInterp L V M) :
    ∀ {n : ℕ} (v : α → M) (xs : Fin n → M) (φ : GFormula L α n), I.eval v xs φ ∈ V
  | _, _, _, .bot => V.zero_mem
  | _, _, _, .rel R _ => I.relMap_mem R _
  | _, v, xs, .and φ ψ => by
    simp only [eval_and]
    rcases le_total (I.eval v xs φ) (I.eval v xs ψ) with h | h
    · rw [min_eq_left h]; exact I.eval_mem v xs φ
    · rw [min_eq_right h]; exact I.eval_mem v xs ψ
  | _, v, xs, .or φ ψ => by
    simp only [eval_or]
    rcases le_total (I.eval v xs φ) (I.eval v xs ψ) with h | h
    · rw [max_eq_right h]; exact I.eval_mem v xs ψ
    · rw [max_eq_left h]; exact I.eval_mem v xs φ
  | _, v, xs, .imp _ ψ => goedelImp_mem (I.eval_mem v xs ψ)
  | _, v, xs, .all φ => V.sInf_range_mem (fun u ↦ I.eval_mem v (Fin.snoc xs u) φ)
  | _, v, xs, .ex φ => V.sSup_range_mem (fun u ↦ I.eval_mem v (Fin.snoc xs u) φ)

theorem eval_nonneg [Nonempty M] (I : GInterp L V M) {n : ℕ} (v : α → M) (xs : Fin n → M)
    (φ : GFormula L α n) : 0 ≤ I.eval v xs φ :=
  V.nonneg (I.eval_mem v xs φ)

theorem eval_le_one [Nonempty M] (I : GInterp L V M) {n : ℕ} (v : α → M) (xs : Fin n → M)
    (φ : GFormula L α n) : I.eval v xs φ ≤ 1 :=
  V.le_one (I.eval_mem v xs φ)

theorem eval_neg [Nonempty M] (I : GInterp L V M) {n : ℕ} (v : α → M) (xs : Fin n → M)
    (φ : GFormula L α n) : I.eval v xs φ.neg = if I.eval v xs φ = 0 then 1 else 0 := by
  change I.eval v xs (φ.imp .bot) = _
  simp only [eval_imp, eval_bot]
  exact goedelImp_zero_right (I.eval_nonneg v xs φ)

theorem eval_top [Nonempty M] (I : GInterp L V M) {n : ℕ} (v : α → M) (xs : Fin n → M) :
    I.eval v xs GFormula.top = 1 := by
  change I.eval v xs (GFormula.bot.imp GFormula.bot) = 1
  simp [eval_imp, eval_bot, goedelImp]

theorem eval_iff [Nonempty M] (I : GInterp L V M) {n : ℕ} (v : α → M) (xs : Fin n → M)
    (φ ψ : GFormula L α n) :
    I.eval v xs (φ.iff ψ) =
      min (goedelImp (I.eval v xs φ) (I.eval v xs ψ))
        (goedelImp (I.eval v xs ψ) (I.eval v xs φ)) := by
  change I.eval v xs ((φ.imp ψ).and (ψ.imp φ)) = _
  simp only [eval_and, eval_imp]

theorem eval_imp_eq_one_iff [Nonempty M] (I : GInterp L V M) {n : ℕ} (v : α → M) (xs : Fin n → M)
    (φ ψ : GFormula L α n) :
    I.eval v xs (φ.imp ψ) = 1 ↔ I.eval v xs φ ≤ I.eval v xs ψ :=
  goedelImp_eq_one_iff_le (I.eval_le_one v xs φ)

theorem eval_and_eq_one_iff [Nonempty M] (I : GInterp L V M) {n : ℕ} (v : α → M) (xs : Fin n → M)
    (φ ψ : GFormula L α n) :
    I.eval v xs (φ.and ψ) = 1 ↔ I.eval v xs φ = 1 ∧ I.eval v xs ψ = 1 := by
  simp only [eval_and]
  have h1 := I.eval_le_one v xs φ
  have h2 := I.eval_le_one v xs ψ
  constructor
  · intro h
    exact ⟨le_antisymm h1 (h ▸ min_le_left _ _), le_antisymm h2 (h ▸ min_le_right _ _)⟩
  · rintro ⟨hφ, hψ⟩; rw [hφ, hψ]; simp

theorem eval_all_eq_one_iff [Nonempty M] (I : GInterp L V M) {n : ℕ} (v : α → M) (xs : Fin n → M)
    (φ : GFormula L α (n + 1)) :
    I.eval v xs φ.all = 1 ↔ ∀ u : M, I.eval v (Fin.snoc xs u) φ = 1 := by
  simp only [eval_all]
  have hbdd : BddBelow (Set.range fun u : M ↦ I.eval v (Fin.snoc xs u) φ) :=
    V.bddBelow_range (fun u ↦ I.eval_mem v (Fin.snoc xs u) φ)
  constructor
  · intro h u
    have hle : 1 ≤ I.eval v (Fin.snoc xs u) φ :=
      h ▸ csInf_le hbdd (Set.mem_range_self u)
    exact le_antisymm (I.eval_le_one v (Fin.snoc xs u) φ) hle
  · intro h
    have hge : 1 ≤ sInf (Set.range fun u : M ↦ I.eval v (Fin.snoc xs u) φ) :=
      le_csInf (Set.range_nonempty _) (by rintro _ ⟨u, rfl⟩; exact (h u).ge)
    exact le_antisymm (V.le_one (V.sInf_range_mem (fun u ↦ I.eval_mem v (Fin.snoc xs u) φ))) hge

theorem eval_bigOr_nil [Nonempty M] (I : GInterp L V M) {n : ℕ} (v : α → M)
    (xs : Fin n → M) : I.eval v xs (GFormula.bigOr []) = 0 := by
  simp only [GFormula.bigOr_nil, eval_bot]

theorem eval_le_bigOr [Nonempty M] (I : GInterp L V M) {n : ℕ} (v : α → M) (xs : Fin n → M) :
    ∀ {l : List (GFormula L α n)} {φ : GFormula L α n},
      φ ∈ l → I.eval v xs φ ≤ I.eval v xs (GFormula.bigOr l)
  | [], _, h => False.elim (List.not_mem_nil h)
  | [ψ], φ, h => by
    simp only [List.mem_singleton] at h
    subst h
    simp only [GFormula.bigOr_singleton, le_refl]
  | ψ :: χ :: rest, φ, h => by
    simp only [GFormula.bigOr_cons_cons, eval_or]
    rcases List.mem_cons.mp h with rfl | h'
    · exact le_max_left _ _
    · exact le_trans (I.eval_le_bigOr v xs h') (le_max_right _ _)

theorem eval_bigOr_le [Nonempty M] (I : GInterp L V M) {n : ℕ} (v : α → M) (xs : Fin n → M)
    {c : ℝ} (hc : 0 ≤ c) :
    ∀ {l : List (GFormula L α n)},
      (∀ φ ∈ l, I.eval v xs φ ≤ c) → I.eval v xs (GFormula.bigOr l) ≤ c
  | [], _ => by simp only [GFormula.bigOr_nil, eval_bot]; exact hc
  | [ψ], h => by simp only [GFormula.bigOr_singleton]; exact h ψ (by simp)
  | ψ :: χ :: rest, h => by
    simp only [GFormula.bigOr_cons_cons, eval_or]
    exact max_le (h ψ (by simp)) (I.eval_bigOr_le v xs hc (fun φ hφ ↦ h φ (by simp [hφ])))

theorem eval_bigAnd_le [Nonempty M] (I : GInterp L V M) {n : ℕ} (v : α → M) (xs : Fin n → M) :
    ∀ {l : List (GFormula L α n)} {φ : GFormula L α n},
      φ ∈ l → I.eval v xs (GFormula.bigAnd l) ≤ I.eval v xs φ
  | [], _, h => False.elim (List.not_mem_nil h)
  | [ψ], φ, h => by
    simp only [List.mem_singleton] at h
    subst h
    simp only [GFormula.bigAnd_singleton, le_refl]
  | ψ :: χ :: rest, φ, h => by
    simp only [GFormula.bigAnd_cons_cons, eval_and]
    rcases List.mem_cons.mp h with rfl | h'
    · exact min_le_left _ _
    · exact le_trans (min_le_right _ _) (I.eval_bigAnd_le v xs h')

theorem eval_bigAnd_eq_one_iff [Nonempty M] (I : GInterp L V M) {n : ℕ} (v : α → M)
    (xs : Fin n → M) :
    ∀ (l : List (GFormula L α n)),
      I.eval v xs (GFormula.bigAnd l) = 1 ↔ ∀ φ ∈ l, I.eval v xs φ = 1
  | [] => by simp [eval_top]
  | [ψ] => by simp
  | ψ :: χ :: rest => by
    simp only [GFormula.bigAnd_cons_cons, eval_and_eq_one_iff, List.mem_cons, forall_eq_or_imp]
    rw [I.eval_bigAnd_eq_one_iff v xs (χ :: rest)]
    simp only [List.mem_cons, forall_eq_or_imp]

theorem eval_castBound [Nonempty M] (I : GInterp L V M) {a b : ℕ} (h : a = b) (v : α → M)
    (xs : Fin b → M) (φ : GFormula L α a) :
    I.eval v xs (GFormula.castBound h φ) = I.eval v (xs ∘ Fin.cast h) φ := by
  subst h
  simp only [GFormula.castBound_rfl]
  rfl

theorem eval_subst [Nonempty M] (I : GInterp L V M) :
    ∀ {n m : ℕ} (σ : α ⊕ Fin n → L.Term (β ⊕ Fin m)) (v : β → M) (xs : Fin m → M)
      (φ : GFormula L α n),
      I.eval v xs (GFormula.subst σ φ) =
        I.eval (fun a ↦ I.realizeTerm (Sum.elim v xs) (σ (.inl a)))
          (fun i ↦ I.realizeTerm (Sum.elim v xs) (σ (.inr i))) φ
  | _, _, _, _, _, .bot => by simp only [GFormula.subst_bot, eval_bot]
  | _, _, σ, v, xs, .rel R ts => by
    simp only [GFormula.subst_rel, eval_rel]
    congr 1; funext i
    rw [I.realizeTerm_subst]
    congr 1; funext x; cases x <;> rfl
  | _, _, σ, v, xs, .and φ ψ => by
    simp only [GFormula.subst_and, eval_and, I.eval_subst σ v xs φ, I.eval_subst σ v xs ψ]
  | _, _, σ, v, xs, .or φ ψ => by
    simp only [GFormula.subst_or, eval_or, I.eval_subst σ v xs φ, I.eval_subst σ v xs ψ]
  | _, _, σ, v, xs, .imp φ ψ => by
    simp only [GFormula.subst_imp, eval_imp, I.eval_subst σ v xs φ, I.eval_subst σ v xs ψ]
  | n, m, σ, v, xs, .all φ => by
    simp only [GFormula.subst_all, eval_all]
    congr 2; funext u
    rw [I.eval_subst (GFormula.liftSubst σ) v (Fin.snoc xs u) φ]
    congr 1
    · funext a
      rw [GFormula.liftSubst_inl, I.realizeTerm_relabel]
      congr 1; funext x; cases x with
      | inl b => rfl
      | inr j => simp [Fin.snoc_castSucc]
    · funext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp [GFormula.liftSubst_inr_last, Fin.snoc_last]
      · simp only [GFormula.liftSubst_inr_castSucc, Fin.snoc_castSucc, I.realizeTerm_relabel]
        congr 1; funext x; cases x with
        | inl b => rfl
        | inr k => simp [Fin.snoc_castSucc]
  | n, m, σ, v, xs, .ex φ => by
    simp only [GFormula.subst_ex, eval_ex]
    congr 2; funext u
    rw [I.eval_subst (GFormula.liftSubst σ) v (Fin.snoc xs u) φ]
    congr 1
    · funext a
      rw [GFormula.liftSubst_inl, I.realizeTerm_relabel]
      congr 1; funext x; cases x with
      | inl b => rfl
      | inr j => simp [Fin.snoc_castSucc]
    · funext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp [GFormula.liftSubst_inr_last, Fin.snoc_last]
      · simp only [GFormula.liftSubst_inr_castSucc, Fin.snoc_castSucc, I.realizeTerm_relabel]
        congr 1; funext x; cases x with
        | inl b => rfl
        | inr k => simp [Fin.snoc_castSucc]

theorem eval_instLast [Nonempty M] (I : GInterp L V M) {n : ℕ} (v : α → M) (xs : Fin n → M)
    (φ : GFormula L α (n + 1)) (t : L.Term (α ⊕ Fin n)) :
    I.eval v xs (φ.instLast t) = I.eval v (Fin.snoc xs (I.realizeTerm (Sum.elim v xs) t)) φ := by
  change I.eval v xs (GFormula.subst _ φ) = _
  rw [I.eval_subst]
  congr 1
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [Fin.snoc_last]
  · simp [Fin.snoc_castSucc]

theorem eval_weakenLast [Nonempty M] (I : GInterp L V M) {n : ℕ} (v : α → M) (xs : Fin n → M)
    (u : M) (φ : GFormula L α n) :
    I.eval v (Fin.snoc xs u) φ.weakenLast = I.eval v xs φ := by
  change I.eval v (Fin.snoc xs u) (GFormula.subst _ φ) = _
  rw [I.eval_subst]
  congr 1
  funext i
  simp [Fin.snoc_castSucc]

/-- Reduct of a `V`-interpretation along a language homomorphism `f : L →ᴸ L'`. -/
def reduct (f : L →ᴸ L') (I : GInterp L' V M) : GInterp L V M where
  funMap g xs := I.funMap (f.onFunction g) xs
  relMap R xs := I.relMap (f.onRelation R) xs
  relMap_mem R xs := I.relMap_mem (f.onRelation R) xs

theorem realizeTerm_onTerm (f : L →ᴸ L') (I : GInterp L' V M) (v : α → M) :
    ∀ t : L.Term α, I.realizeTerm v (f.onTerm t) = (I.reduct f).realizeTerm v t
  | .var _ => rfl
  | .func g ts => by
    simp only [LHom.onTerm, realizeTerm_func, reduct]
    congr 1; funext i; exact realizeTerm_onTerm f I v (ts i)

theorem eval_onLHom [Nonempty M] (f : L →ᴸ L') (I : GInterp L' V M) :
    ∀ {n : ℕ} (v : α → M) (xs : Fin n → M) (φ : GFormula L α n),
      I.eval v xs (GFormula.onLHom f φ) = (I.reduct f).eval v xs φ
  | _, _, _, .bot => by simp only [GFormula.onLHom_bot, eval_bot]
  | _, v, xs, .rel R ts => by
    simp only [GFormula.onLHom_rel, eval_rel, reduct]
    congr 1; funext i; exact realizeTerm_onTerm f I (Sum.elim v xs) (ts i)
  | _, v, xs, .and φ ψ => by
    simp only [GFormula.onLHom_and, eval_and, eval_onLHom f I v xs φ, eval_onLHom f I v xs ψ]
  | _, v, xs, .or φ ψ => by
    simp only [GFormula.onLHom_or, eval_or, eval_onLHom f I v xs φ, eval_onLHom f I v xs ψ]
  | _, v, xs, .imp φ ψ => by
    simp only [GFormula.onLHom_imp, eval_imp, eval_onLHom f I v xs φ, eval_onLHom f I v xs ψ]
  | _, v, xs, .all φ => by
    simp only [GFormula.onLHom_all, eval_all]
    congr 2; funext u; exact eval_onLHom f I v (Fin.snoc xs u) φ
  | _, v, xs, .ex φ => by
    simp only [GFormula.onLHom_ex, eval_ex]
    congr 2; funext u; exact eval_onLHom f I v (Fin.snoc xs u) φ

/-- View a `V`-interpretation as a `V'`-interpretation when `V ⊆ V'`. -/
def castSubset (hsub : (V : Set ℝ) ⊆ V') (I : GInterp L V M) : GInterp L V' M where
  funMap := I.funMap
  relMap := I.relMap
  relMap_mem R xs := hsub (I.relMap_mem R xs)

theorem realizeTerm_castSubset (hsub : (V : Set ℝ) ⊆ V') (I : GInterp L V M) (v : α → M) :
    ∀ t : L.Term α, (I.castSubset hsub).realizeTerm v t = I.realizeTerm v t
  | .var _ => rfl
  | .func f ts => by
    simp only [realizeTerm_func, castSubset]
    congr 1; funext i; exact realizeTerm_castSubset hsub I v (ts i)

theorem eval_castSubset [Nonempty M] (hsub : (V : Set ℝ) ⊆ V') (I : GInterp L V M) :
    ∀ {n : ℕ} (v : α → M) (xs : Fin n → M) (φ : GFormula L α n),
      (I.castSubset hsub).eval v xs φ = I.eval v xs φ
  | _, _, _, .bot => rfl
  | _, v, xs, .rel R ts => by
    simp only [eval_rel, castSubset]
    congr 1; funext i; exact realizeTerm_castSubset hsub I (Sum.elim v xs) (ts i)
  | _, v, xs, .and φ ψ => by
    simp only [eval_and, eval_castSubset hsub I v xs φ, eval_castSubset hsub I v xs ψ]
  | _, v, xs, .or φ ψ => by
    simp only [eval_or, eval_castSubset hsub I v xs φ, eval_castSubset hsub I v xs ψ]
  | _, v, xs, .imp φ ψ => by
    simp only [eval_imp, eval_castSubset hsub I v xs φ, eval_castSubset hsub I v xs ψ]
  | _, v, xs, .all φ => by
    simp only [eval_all]
    congr 2; funext u; exact eval_castSubset hsub I v (Fin.snoc xs u) φ
  | _, v, xs, .ex φ => by
    simp only [eval_ex]
    congr 2; funext u; exact eval_castSubset hsub I v (Fin.snoc xs u) φ

/-- Transport a `V`-interpretation along a bijection `e : M ≃ N` of domains. -/
def mapDomain (e : M ≃ N) (I : GInterp L V M) : GInterp L V N where
  funMap f xs := e (I.funMap f (fun i ↦ e.symm (xs i)))
  relMap R xs := I.relMap R (fun i ↦ e.symm (xs i))
  relMap_mem R xs := I.relMap_mem R (fun i ↦ e.symm (xs i))

theorem realizeTerm_mapDomain (e : M ≃ N) (I : GInterp L V M) (v : α → M) :
    ∀ t : L.Term α, (I.mapDomain e).realizeTerm (e ∘ v) t = e (I.realizeTerm v t)
  | .var _ => rfl
  | .func f ts => by
    rw [realizeTerm_func, realizeTerm_func]
    change e (I.funMap f (fun i ↦ e.symm ((I.mapDomain e).realizeTerm (e ∘ v) (ts i)))) = _
    congr 1; congr 1; funext i
    rw [realizeTerm_mapDomain e I v (ts i), e.symm_apply_apply]

theorem eval_mapDomain [Nonempty M] [Nonempty N] (e : M ≃ N) (I : GInterp L V M) :
    ∀ {n : ℕ} (v : α → M) (xs : Fin n → M) (φ : GFormula L α n),
      (I.mapDomain e).eval (e ∘ v) (e ∘ xs) φ = I.eval v xs φ
  | _, _, _, .bot => rfl
  | _, v, xs, .rel R ts => by
    rw [eval_rel, eval_rel]
    change I.relMap R (fun i ↦ e.symm ((I.mapDomain e).realizeTerm (Sum.elim (e ∘ v) (e ∘ xs))
      (ts i))) = _
    congr 1; funext i
    have hcomp : Sum.elim (e ∘ v) (e ∘ xs) = e ∘ Sum.elim v xs := by
      funext x; cases x <;> rfl
    rw [hcomp, realizeTerm_mapDomain e I (Sum.elim v xs) (ts i), e.symm_apply_apply]
  | _, v, xs, .and φ ψ => by
    simp only [eval_and, eval_mapDomain e I v xs φ, eval_mapDomain e I v xs ψ]
  | _, v, xs, .or φ ψ => by
    simp only [eval_or, eval_mapDomain e I v xs φ, eval_mapDomain e I v xs ψ]
  | _, v, xs, .imp φ ψ => by
    simp only [eval_imp, eval_mapDomain e I v xs φ, eval_mapDomain e I v xs ψ]
  | _, v, xs, .all φ => by
    simp only [eval_all]
    congr 1
    ext r
    simp only [Set.mem_range]
    constructor
    · rintro ⟨u, rfl⟩
      refine ⟨e.symm u, ?_⟩
      have hsnoc : Fin.snoc (e ∘ xs) u = e ∘ Fin.snoc xs (e.symm u) := by
        funext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp [Fin.snoc_last]
        · simp [Fin.snoc_castSucc]
      rw [hsnoc, eval_mapDomain e I v (Fin.snoc xs (e.symm u)) φ]
    · rintro ⟨u, rfl⟩
      refine ⟨e u, ?_⟩
      have hsnoc : Fin.snoc (e ∘ xs) (e u) = e ∘ Fin.snoc xs u := by
        funext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp [Fin.snoc_last]
        · simp [Fin.snoc_castSucc]
      rw [hsnoc, eval_mapDomain e I v (Fin.snoc xs u) φ]
  | _, v, xs, .ex φ => by
    simp only [eval_ex]
    congr 1
    ext r
    simp only [Set.mem_range]
    constructor
    · rintro ⟨u, rfl⟩
      refine ⟨e.symm u, ?_⟩
      have hsnoc : Fin.snoc (e ∘ xs) u = e ∘ Fin.snoc xs (e.symm u) := by
        funext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp [Fin.snoc_last]
        · simp [Fin.snoc_castSucc]
      rw [hsnoc, eval_mapDomain e I v (Fin.snoc xs (e.symm u)) φ]
    · rintro ⟨u, rfl⟩
      refine ⟨e u, ?_⟩
      have hsnoc : Fin.snoc (e ∘ xs) (e u) = e ∘ Fin.snoc xs u := by
        funext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp [Fin.snoc_last]
        · simp [Fin.snoc_castSucc]
      rw [hsnoc, eval_mapDomain e I v (Fin.snoc xs u) φ]

theorem evalSentence_mapDomain [Nonempty M] [Nonempty N] (e : M ≃ N) (I : GInterp L V M)
    (φ : GSentence L) : (I.mapDomain e).evalSentence φ = I.evalSentence φ := by
  rw [evalSentence_eq, evalSentence_eq]
  have he1 : e ∘ (Empty.elim : Empty → M) = Empty.elim := funext fun x ↦ Empty.elim x
  have he2 : e ∘ (Fin.elim0 : Fin 0 → M) = Fin.elim0 := funext fun i ↦ Fin.elim0 i
  rw [← he1, ← he2, eval_mapDomain]

/-- Map a `V`-interpretation to a `V'`-interpretation along an order isomorphism `e : V ≃o V'`. -/
def mapOrderIso (e : V ≃o V') (I : GInterp L V M) : GInterp L V' M where
  funMap := I.funMap
  relMap R xs := (e ⟨I.relMap R xs, I.relMap_mem R xs⟩ : ℝ)
  relMap_mem R xs := (e ⟨I.relMap R xs, I.relMap_mem R xs⟩).2

theorem realizeTerm_mapOrderIso (e : V ≃o V') (I : GInterp L V M) (v : α → M) :
    ∀ t : L.Term α, (I.mapOrderIso e).realizeTerm v t = I.realizeTerm v t
  | .var _ => rfl
  | .func f ts => by
    simp only [realizeTerm_func, mapOrderIso]
    congr 1; funext i; exact realizeTerm_mapOrderIso e I v (ts i)

theorem orderIso_zero (e : V ≃o V') : (e ⟨0, V.zero_mem⟩ : ℝ) = 0 := by
  apply le_antisymm
  · have hle : e ⟨0, V.zero_mem⟩ ≤ ⟨0, V'.zero_mem⟩ := by
      have h0 : (⟨0, V.zero_mem⟩ : V) ≤ e.symm ⟨0, V'.zero_mem⟩ := V.nonneg (e.symm _).2
      simpa using e.monotone h0
    exact hle
  · exact V'.nonneg (e _).2

theorem orderIso_one (e : V ≃o V') : (e ⟨1, V.one_mem⟩ : ℝ) = 1 := by
  apply le_antisymm
  · exact V'.le_one (e _).2
  · have hge : (⟨1, V'.one_mem⟩ : V') ≤ e ⟨1, V.one_mem⟩ := by
      have h1 : e.symm ⟨1, V'.one_mem⟩ ≤ (⟨1, V.one_mem⟩ : V) := V.le_one (e.symm _).2
      simpa using e.monotone h1
    exact hge

private theorem orderIso_congr (e : V ≃o V') {a b : ℝ} {ha : a ∈ V} {hb : b ∈ V} (h : a = b) :
    (e ⟨a, ha⟩ : ℝ) = (e ⟨b, hb⟩ : ℝ) := by
  subst h; rfl

theorem eval_mapOrderIso [Nonempty M] (e : V ≃o V') (I : GInterp L V M) :
    ∀ {n : ℕ} (v : α → M) (xs : Fin n → M) (φ : GFormula L α n),
      (I.mapOrderIso e).eval v xs φ = (e ⟨I.eval v xs φ, I.eval_mem v xs φ⟩ : ℝ)
  | _, _, _, .bot => (orderIso_zero e).symm
  | _, v, xs, .rel R ts => by
    have hargs : (fun i ↦ (I.mapOrderIso e).realizeTerm (Sum.elim v xs) (ts i)) =
        (fun i ↦ I.realizeTerm (Sum.elim v xs) (ts i)) := by
      funext i; exact realizeTerm_mapOrderIso e I (Sum.elim v xs) (ts i)
    change (e ⟨I.relMap R (fun i ↦ (I.mapOrderIso e).realizeTerm (Sum.elim v xs) (ts i)), _⟩ :
      ℝ) = (e ⟨I.relMap R (fun i ↦ I.realizeTerm (Sum.elim v xs) (ts i)), _⟩ : ℝ)
    exact orderIso_congr e (congrArg (I.relMap R) hargs)
  | _, v, xs, .and φ ψ => by
    simp only [eval_and, eval_mapOrderIso e I v xs φ, eval_mapOrderIso e I v xs ψ]
    rcases le_total (I.eval v xs φ) (I.eval v xs ψ) with h | h
    · have he : (e ⟨I.eval v xs φ, I.eval_mem v xs φ⟩ : ℝ) ≤
          (e ⟨I.eval v xs ψ, I.eval_mem v xs ψ⟩ : ℝ) := e.monotone h
      rw [min_eq_left he]
      exact orderIso_congr e (min_eq_left h).symm
    · have he : (e ⟨I.eval v xs ψ, I.eval_mem v xs ψ⟩ : ℝ) ≤
          (e ⟨I.eval v xs φ, I.eval_mem v xs φ⟩ : ℝ) := e.monotone h
      rw [min_eq_right he]
      exact orderIso_congr e (min_eq_right h).symm
  | _, v, xs, .or φ ψ => by
    simp only [eval_or, eval_mapOrderIso e I v xs φ, eval_mapOrderIso e I v xs ψ]
    rcases le_total (I.eval v xs φ) (I.eval v xs ψ) with h | h
    · have he : (e ⟨I.eval v xs φ, I.eval_mem v xs φ⟩ : ℝ) ≤
          (e ⟨I.eval v xs ψ, I.eval_mem v xs ψ⟩ : ℝ) := e.monotone h
      rw [max_eq_right he]
      exact orderIso_congr e (max_eq_right h).symm
    · have he : (e ⟨I.eval v xs ψ, I.eval_mem v xs ψ⟩ : ℝ) ≤
          (e ⟨I.eval v xs φ, I.eval_mem v xs φ⟩ : ℝ) := e.monotone h
      rw [max_eq_left he]
      exact orderIso_congr e (max_eq_left h).symm
  | _, v, xs, .imp φ ψ => by
    simp only [eval_imp, eval_mapOrderIso e I v xs φ, eval_mapOrderIso e I v xs ψ]
    by_cases h : I.eval v xs φ ≤ I.eval v xs ψ
    · have he : (e ⟨I.eval v xs φ, I.eval_mem v xs φ⟩ : ℝ) ≤
          (e ⟨I.eval v xs ψ, I.eval_mem v xs ψ⟩ : ℝ) := e.monotone h
      rw [goedelImp_of_le he]
      exact (orderIso_one e).symm.trans (orderIso_congr e (goedelImp_of_le h).symm)
    · have hgt : I.eval v xs ψ < I.eval v xs φ := lt_of_not_ge h
      have he : (e ⟨I.eval v xs ψ, I.eval_mem v xs ψ⟩ : ℝ) <
          (e ⟨I.eval v xs φ, I.eval_mem v xs φ⟩ : ℝ) := e.strictMono hgt
      rw [goedelImp_of_gt he]
      exact orderIso_congr e (goedelImp_of_gt hgt).symm
  | _, v, xs, .all φ => by
    simp only [eval_all]
    have hfun : (fun u : M ↦ (I.mapOrderIso e).eval v (Fin.snoc xs u) φ) =
        fun u : M ↦ (e ⟨I.eval v (Fin.snoc xs u) φ, I.eval_mem v (Fin.snoc xs u) φ⟩ : ℝ) := by
      funext u; exact eval_mapOrderIso e I v (Fin.snoc xs u) φ
    rw [hfun]
    set S := Set.range fun u : M ↦ I.eval v (Fin.snoc xs u) φ
    set T := Set.range fun u : M ↦
      (e ⟨I.eval v (Fin.snoc xs u) φ, I.eval_mem v (Fin.snoc xs u) φ⟩ : ℝ)
    have hS_bdd : BddBelow S := V.bddBelow_range (fun u ↦ I.eval_mem v (Fin.snoc xs u) φ)
    have hT_bdd : BddBelow T := V'.bddBelow_range (fun u ↦ (e _).2)
    have hT_mem : sInf T ∈ V' := V'.sInf_range_mem (fun u ↦ (e _).2)
    have hS_mem : sInf S ∈ V := V.sInf_range_mem (fun u ↦ I.eval_mem v (Fin.snoc xs u) φ)
    apply le_antisymm
    · have hle_all : ∀ u : M, (e.symm ⟨sInf T, hT_mem⟩ : ℝ) ≤ I.eval v (Fin.snoc xs u) φ := by
        intro u
        have h1 : (⟨sInf T, hT_mem⟩ : V') ≤
            e ⟨I.eval v (Fin.snoc xs u) φ, I.eval_mem v (Fin.snoc xs u) φ⟩ :=
          csInf_le hT_bdd (Set.mem_range_self u)
        have h2 : e.symm ⟨sInf T, hT_mem⟩ ≤
            ⟨I.eval v (Fin.snoc xs u) φ, I.eval_mem v (Fin.snoc xs u) φ⟩ := by
          simpa using e.symm.monotone h1
        exact Subtype.coe_le_coe.mpr h2
      have hle_inf : (e.symm ⟨sInf T, hT_mem⟩ : V) ≤ ⟨sInf S, hS_mem⟩ :=
        le_csInf (Set.range_nonempty _) (by rintro _ ⟨u, rfl⟩; exact hle_all u)
      have hres : (⟨sInf T, hT_mem⟩ : V') ≤ e ⟨sInf S, hS_mem⟩ := by
        simpa using e.monotone hle_inf
      exact Subtype.coe_le_coe.mpr hres
    · refine le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨u, rfl⟩
      have hle : (⟨sInf S, hS_mem⟩ : V) ≤
          ⟨I.eval v (Fin.snoc xs u) φ, I.eval_mem v (Fin.snoc xs u) φ⟩ :=
        csInf_le hS_bdd (Set.mem_range_self u)
      exact Subtype.coe_le_coe.mpr (e.monotone hle)
  | _, v, xs, .ex φ => by
    simp only [eval_ex]
    have hfun : (fun u : M ↦ (I.mapOrderIso e).eval v (Fin.snoc xs u) φ) =
        fun u : M ↦ (e ⟨I.eval v (Fin.snoc xs u) φ, I.eval_mem v (Fin.snoc xs u) φ⟩ : ℝ) := by
      funext u; exact eval_mapOrderIso e I v (Fin.snoc xs u) φ
    rw [hfun]
    set S := Set.range fun u : M ↦ I.eval v (Fin.snoc xs u) φ
    set T := Set.range fun u : M ↦
      (e ⟨I.eval v (Fin.snoc xs u) φ, I.eval_mem v (Fin.snoc xs u) φ⟩ : ℝ)
    have hS_bdd : BddAbove S := V.bddAbove_range (fun u ↦ I.eval_mem v (Fin.snoc xs u) φ)
    have hT_bdd : BddAbove T := V'.bddAbove_range (fun u ↦ (e _).2)
    have hT_mem : sSup T ∈ V' := V'.sSup_range_mem (fun u ↦ (e _).2)
    have hS_mem : sSup S ∈ V := V.sSup_range_mem (fun u ↦ I.eval_mem v (Fin.snoc xs u) φ)
    apply le_antisymm
    · refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨u, rfl⟩
      have hle : (⟨I.eval v (Fin.snoc xs u) φ, I.eval_mem v (Fin.snoc xs u) φ⟩ : V) ≤
          ⟨sSup S, hS_mem⟩ :=
        le_csSup hS_bdd (Set.mem_range_self u)
      exact Subtype.coe_le_coe.mpr (e.monotone hle)
    · have hge_all : ∀ u : M, I.eval v (Fin.snoc xs u) φ ≤ (e.symm ⟨sSup T, hT_mem⟩ : ℝ) := by
        intro u
        have h1 : e ⟨I.eval v (Fin.snoc xs u) φ, I.eval_mem v (Fin.snoc xs u) φ⟩ ≤
            (⟨sSup T, hT_mem⟩ : V') :=
          le_csSup hT_bdd (Set.mem_range_self u)
        have h2 : (⟨I.eval v (Fin.snoc xs u) φ, I.eval_mem v (Fin.snoc xs u) φ⟩ : V) ≤
            e.symm ⟨sSup T, hT_mem⟩ := by
          simpa using e.symm.monotone h1
        exact Subtype.coe_le_coe.mpr h2
      have hge_sup : (⟨sSup S, hS_mem⟩ : V) ≤ e.symm ⟨sSup T, hT_mem⟩ :=
        csSup_le (Set.range_nonempty _) (by rintro _ ⟨u, rfl⟩; exact hge_all u)
      have hres : e ⟨sSup S, hS_mem⟩ ≤ (⟨sSup T, hT_mem⟩ : V') := by
        simpa using e.monotone hge_sup
      exact Subtype.coe_le_coe.mpr hres

end GInterp

/-! ### Entailment, validity, Gödel logics, 1-satisfiability, and `>0`-satisfiability -/

section SemanticNotions

variable {L : Language.{u, v}}

/-- 1-entailment `Γ ⊩_V φ` (Definition 2, `main.tex:543-546`). -/
def Entails (V : GoedelSet) (Γ : Set (GSentence L)) (φ : GSentence L) : Prop :=
  ∀ (M : Type (max u v)) [Nonempty M] (I : GInterp L V M),
    (∀ ψ ∈ Γ, I.evalSentence ψ = 1) → I.evalSentence φ = 1

/-- Validity in `G_V` (Definition 3, `d - 1.4`, `main.tex:550-554`). -/
def Valid (V : GoedelSet) (φ : GSentence L) : Prop :=
  ∀ (M : Type (max u v)) [Nonempty M] (I : GInterp L V M), I.evalSentence φ = 1

/-- The Gödel logic `G_V` as the set of valid sentences (Definition 5, `d - 1.2`,
`main.tex:575-577`). -/
def GoedelLogic (L : Language.{u, v}) (V : GoedelSet) : Set (GSentence L) :=
  { φ | Valid V φ }

/-- 1-satisfiability in `G_V` (Definition 4, `d - 1.3`, `main.tex:555-559`). -/
def Sat₁ (V : GoedelSet) (φ : GSentence L) : Prop :=
  ∃ (M : Type (max u v)) (_ : Nonempty M) (I : GInterp L V M), I.evalSentence φ = 1

/-- `>0`-satisfiability in `G_V` (Definition 11, `main.tex:1061-1066`). -/
def SatPos (V : GoedelSet) (φ : GSentence L) : Prop :=
  ∃ (M : Type (max u v)) (_ : Nonempty M) (I : GInterp L V M), 0 < I.evalSentence φ

theorem valid_iff_entails_empty (V : GoedelSet) (φ : GSentence L) :
    Valid V φ ↔ Entails V ∅ φ := by
  simp [Valid, Entails]

theorem entails_iff (V : GoedelSet) (Γ : Set (GSentence L)) (φ : GSentence L) :
    Entails V Γ φ ↔ ∀ (M : Type (max u v)) [Nonempty M] (I : GInterp L V M),
      (∀ ψ ∈ Γ, I.evalSentence ψ = 1) → I.evalSentence φ = 1 := by rfl

theorem valid_iff (V : GoedelSet) (φ : GSentence L) :
    Valid V φ ↔ ∀ (M : Type (max u v)) [Nonempty M] (I : GInterp L V M),
      I.evalSentence φ = 1 := by rfl

theorem sat₁_iff (V : GoedelSet) (φ : GSentence L) :
    Sat₁ V φ ↔ ∃ (M : Type (max u v)) (_ : Nonempty M) (I : GInterp L V M),
      I.evalSentence φ = 1 := by rfl

theorem satPos_iff (V : GoedelSet) (φ : GSentence L) :
    SatPos V φ ↔ ∃ (M : Type (max u v)) (_ : Nonempty M) (I : GInterp L V M),
      0 < I.evalSentence φ := by rfl

theorem mem_goedelLogic_iff (V : GoedelSet) (φ : GSentence L) :
    φ ∈ GoedelLogic L V ↔ Valid V φ := by rfl

/-- Definition 11 (`main.tex:1065`): `>0`-satisfiability of `A` coincides with 1-satisfiability
of `¬¬A`. -/
theorem satPos_iff_sat₁_neg_neg (V : GoedelSet) (φ : GSentence L) :
    SatPos V φ ↔ Sat₁ V φ.neg.neg := by
  constructor <;> rintro ⟨M, hM, I, h⟩ <;> refine ⟨M, hM, I, ?_⟩
  · have hpos : I.evalSentence φ ≠ 0 := ne_of_gt h
    simp only [GInterp.evalSentence, GInterp.eval_neg] at *
    simp [hpos]
  · simp only [GInterp.evalSentence, GInterp.eval_neg] at h
    have hnn := I.eval_nonneg Empty.elim Fin.elim0 φ
    by_cases h0 : I.eval Empty.elim Fin.elim0 φ = 0
    · simp [h0] at h
    · exact lt_of_le_of_ne hnn (Ne.symm h0)

/-- Remark (`main.tex:562-564`): validity and unsatisfiability are not dual in Gödel logic.
For any nullary relation `P`, `P ∨ ¬P` fails to be valid whenever `V` contains an intermediate
truth value `0 < c < 1`, whereas `¬(P ∨ ¬P)` is never 1-satisfiable in any Gödel set `V`. -/
theorem not_valid_lem (V : GoedelSet) (P : L.Relations 0)
    (hmid : ∃ c ∈ V, (0 : ℝ) < c ∧ c < 1) :
    ¬Valid V ((GFormula.rel P Fin.elim0).or (GFormula.rel P Fin.elim0).neg) := by
  rcases hmid with ⟨c, hcV, hc0, hc1⟩
  intro hval
  let I : GInterp L V (ULift.{max u v} Unit) :=
    { funMap := fun _ _ ↦ ⟨()⟩
      relMap := fun _ _ ↦ c
      relMap_mem := fun _ _ ↦ hcV }
  have h1 := hval (ULift.{max u v} Unit) I
  simp only [GInterp.evalSentence, GInterp.eval_or, GInterp.eval_neg, GInterp.eval_rel, I] at h1
  have hne : c ≠ 0 := ne_of_gt hc0
  simp only [hne, ↓reduceIte, max_eq_left (le_of_lt hc0)] at h1
  linarith

theorem not_sat₁_neg_lem (V : GoedelSet) (φ : GSentence L) :
    ¬Sat₁ V (φ.or φ.neg).neg := by
  rintro ⟨M, _, I, h⟩
  simp only [GInterp.evalSentence, GInterp.eval_neg, GInterp.eval_or] at h
  have hnn := I.eval_nonneg Empty.elim Fin.elim0 φ
  by_cases h0 : I.eval Empty.elim Fin.elim0 φ = 0
  · simp [h0] at h
  · have hne : max (I.eval Empty.elim Fin.elim0 φ) 0 ≠ 0 := by
      rw [max_eq_left hnn]; exact h0
    simp [h0, hne] at h

/-! ### Proposition 1 (`p - 1.1`, `main.tex:600-608`) and order-isomorphism invariance -/

/-- Proposition 1 (`p - 1.1`, `main.tex:600-608`): if `V ⊆ V'` then `G_{V'} ⊆ G_V`. -/
theorem goedelLogic_anti {V V' : GoedelSet} (hsub : (V : Set ℝ) ⊆ V') :
    GoedelLogic L V' ⊆ GoedelLogic L V := by
  intro φ hφ M _ I
  have h := hφ M (I.castSubset hsub)
  simpa [GInterp.evalSentence, GInterp.eval_castSubset] using h

theorem entails_anti {V V' : GoedelSet} (hsub : (V : Set ℝ) ⊆ V') {Γ : Set (GSentence L)}
    {φ : GSentence L} (h : Entails V' Γ φ) : Entails V Γ φ := by
  intro M _ I hΓ
  have h' := h M (I.castSubset hsub) (fun ψ hψ ↦ by
    simpa [GInterp.evalSentence, GInterp.eval_castSubset] using hΓ ψ hψ)
  simpa [GInterp.evalSentence, GInterp.eval_castSubset] using h'

theorem sat₁_mono {V V' : GoedelSet} (hsub : (V : Set ℝ) ⊆ V') {φ : GSentence L}
    (h : Sat₁ V φ) : Sat₁ V' φ := by
  rcases h with ⟨M, hM, I, hI⟩
  exact ⟨M, hM, I.castSubset hsub, by
    simpa [GInterp.evalSentence, GInterp.eval_castSubset] using hI⟩

/-- Order-isomorphic Gödel sets induce identical 1-entailment relations. -/
theorem entails_iff_of_orderIso {V V' : GoedelSet} (e : V ≃o V')
    (Γ : Set (GSentence L)) (φ : GSentence L) :
    Entails V Γ φ ↔ Entails V' Γ φ := by
  suffices aux : ∀ {W W' : GoedelSet} (f : W ≃o W'), Entails W' Γ φ → Entails W Γ φ from
    ⟨aux e.symm, aux e⟩
  intro W W' f h M _ I hΓ
  have h1 : ∀ ψ ∈ Γ, (I.mapOrderIso f).evalSentence ψ = 1 := by
    intro ψ hψ
    simp only [GInterp.evalSentence, GInterp.eval_mapOrderIso]
    have hval := hΓ ψ hψ
    have hsub : (⟨I.eval Empty.elim Fin.elim0 ψ, I.eval_mem _ _ _⟩ : W) = ⟨1, W.one_mem⟩ :=
      Subtype.ext hval
    rw [hsub, GInterp.orderIso_one]
  have h2 := h M (I.mapOrderIso f) h1
  simp only [GInterp.evalSentence, GInterp.eval_mapOrderIso] at h2
  have hsub : f ⟨I.eval Empty.elim Fin.elim0 φ, I.eval_mem _ _ _⟩ = f ⟨1, W.one_mem⟩ :=
    Subtype.ext (h2.trans (GInterp.orderIso_one f).symm)
  exact congrArg Subtype.val (f.injective hsub)

/-- Order-isomorphic Gödel sets induce identical Gödel logics (`main.tex:567-573`). -/
theorem goedelLogic_eq_of_orderIso {V V' : GoedelSet} (e : V ≃o V') :
    GoedelLogic L V = GoedelLogic L V' := by
  ext φ
  simp only [mem_goedelLogic_iff, valid_iff_entails_empty]
  exact entails_iff_of_orderIso e ∅ φ

theorem valid_anti {V V' : GoedelSet} (hsub : (V : Set ℝ) ⊆ V') {φ : GSentence L}
    (h : Valid V' φ) : Valid V φ :=
  goedelLogic_anti hsub h

theorem valid_iff_of_orderIso {V V' : GoedelSet} (e : V ≃o V') (φ : GSentence L) :
    Valid V φ ↔ Valid V' φ := by
  rw [valid_iff_entails_empty, valid_iff_entails_empty]
  exact entails_iff_of_orderIso e ∅ φ

theorem sat₁_iff_of_orderIso {V V' : GoedelSet} (e : V ≃o V') (φ : GSentence L) :
    Sat₁ V φ ↔ Sat₁ V' φ := by
  suffices aux : ∀ {W W' : GoedelSet} (f : W ≃o W'), Sat₁ W φ → Sat₁ W' φ from
    ⟨aux e, aux e.symm⟩
  rintro W W' f ⟨M, hM, I, hI⟩
  refine ⟨M, hM, I.mapOrderIso f, ?_⟩
  simp only [GInterp.evalSentence, GInterp.eval_mapOrderIso]
  have hsub : (⟨I.eval Empty.elim Fin.elim0 φ, I.eval_mem _ _ _⟩ : W) = ⟨1, W.one_mem⟩ :=
    Subtype.ext hI
  rw [hsub, GInterp.orderIso_one]

theorem GInterp.castSubset_funMap {V V' : GoedelSet} (hsub : (V : Set ℝ) ⊆ V')
    {M : Type*} (I : GInterp L V M) {n : ℕ} (f : L.Functions n) (xs : Fin n → M) :
    (I.castSubset hsub).funMap f xs = I.funMap f xs := by rfl

theorem GInterp.castSubset_relMap {V V' : GoedelSet} (hsub : (V : Set ℝ) ⊆ V')
    {M : Type*} (I : GInterp L V M) {n : ℕ} (R : L.Relations n) (xs : Fin n → M) :
    (I.castSubset hsub).relMap R xs = I.relMap R xs := by rfl

theorem GInterp.reduct_funMap {L' : Language} {V : GoedelSet} {M : Type*} (f : L →ᴸ L')
    (I : GInterp L' V M) {n : ℕ} (g : L.Functions n) (xs : Fin n → M) :
    (I.reduct f).funMap g xs = I.funMap (f.onFunction g) xs := by rfl

theorem GInterp.reduct_relMap {L' : Language} {V : GoedelSet} {M : Type*} (f : L →ᴸ L')
    (I : GInterp L' V M) {n : ℕ} (R : L.Relations n) (xs : Fin n → M) :
    (I.reduct f).relMap R xs = I.relMap (f.onRelation R) xs := by rfl

end SemanticNotions

/-! ### Topological definitions (Definition 6, `d - 1.6`, `main.tex:653-656`) -/

/-- A non-isolated (limit) point of a topological space (Definition 6, `main.tex:654`):
every open neighborhood of `x` contains a point `y ≠ x`. -/
def IsLimitPoint {X : Type*} [TopologicalSpace X] (x : X) : Prop :=
  ∀ U : Set X, IsOpen U → x ∈ U → ∃ y ∈ U, y ≠ x

/-- Equivalence of Definition 6 (`IsLimitPoint`) with Mathlib's `AccPt x (𝓟 Set.univ)`. -/
theorem isLimitPoint_iff_accPt {X : Type*} [TopologicalSpace X] (x : X) :
    IsLimitPoint x ↔ AccPt x (𝓟 Set.univ) := by
  rw [accPt_iff_nhds]
  constructor
  · intro h U hU
    obtain ⟨W, hWsub, hWopen, hxW⟩ := mem_nhds_iff.mp hU
    obtain ⟨y, hyW, hyne⟩ := h W hWopen hxW
    exact ⟨y, ⟨hWsub hyW, trivial⟩, hyne⟩
  · intro h U hUopen hxU
    obtain ⟨y, ⟨hyU, _⟩, hyne⟩ := h U (hUopen.mem_nhds hxU)
    exact ⟨y, hyU, hyne⟩

/-- Equivalence of Definition 6's perfect space with Mathlib's `PerfectSpace`. -/
theorem forall_isLimitPoint_iff_perfectSpace (X : Type*) [TopologicalSpace X] :
    (∀ x : X, IsLimitPoint x) ↔ PerfectSpace X := by
  rw [perfectSpace_iff_forall_not_isolated]
  constructor
  · intro h x
    have hacc : AccPt x (𝓟 Set.univ) := (isLimitPoint_iff_accPt x).mp (h x)
    rw [accPt_principal_iff_nhdsWithin] at hacc
    simpa [Set.compl_eq_univ_sdiff] using hacc
  · intro h x
    rw [isLimitPoint_iff_accPt, accPt_principal_iff_nhdsWithin]
    simpa [Set.compl_eq_univ_sdiff] using h x

/-- A point `x ∈ V` is isolated in `V` if some open neighborhood of `x` in `ℝ` meets `V` only
at `x`. -/
def IsIsolatedIn (V : GoedelSet) (x : ℝ) : Prop :=
  ∃ U : Set ℝ, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ V, y ∈ U → y = x

/-- `x` is isolated in `V` iff `⟨x, hx⟩` is NOT a limit point of the subspace `V`. -/
theorem isIsolatedIn_iff_not_isLimitPoint {V : GoedelSet} {x : ℝ} (hx : x ∈ V) :
    IsIsolatedIn V x ↔ ¬IsLimitPoint (⟨x, hx⟩ : V) := by
  constructor
  · rintro ⟨U, hUopen, hxU, huniq⟩ hlim
    obtain ⟨⟨y, hyV⟩, hyU, hyne⟩ :=
      hlim (Subtype.val ⁻¹' U) (hUopen.preimage continuous_subtype_val) hxU
    exact hyne (Subtype.ext (huniq y hyV hyU))
  · intro hnot
    unfold IsLimitPoint at hnot
    push Not at hnot
    rcases hnot with ⟨W, hWopen, hxW, huniq⟩
    rw [isOpen_induced_iff] at hWopen
    rcases hWopen with ⟨U, hUopen, rfl⟩
    refine ⟨U, hUopen, hxW, fun y hyV hyU ↦ ?_⟩
    exact congrArg Subtype.val (huniq ⟨y, hyV⟩ hyU)

/-- `0` is isolated in `V` iff there exists `ε > 0` with `∀ y ∈ V, 0 < y → ε ≤ y`. -/
theorem isIsolatedIn_zero_iff (V : GoedelSet) :
    IsIsolatedIn V 0 ↔ ∃ ε : ℝ, 0 < ε ∧ ∀ y ∈ V, 0 < y → ε ≤ y := by
  constructor
  · rintro ⟨U, hUopen, h0U, huniq⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUopen 0 h0U
    refine ⟨ε, hε, fun y hyV hypos ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    have hyU : y ∈ U := hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hypos]; exact hlt)
    exact ne_of_gt hypos (huniq y hyV hyU)
  · rintro ⟨ε, hε, hle⟩
    refine ⟨Set.Ioo (-ε) ε, isOpen_Ioo, ⟨by linarith, hε⟩, fun y hyV hyIoo ↦ ?_⟩
    have hnn := V.nonneg hyV
    by_contra hne
    have hpos : 0 < y := lt_of_le_of_ne hnn (Ne.symm hne)
    linarith [hle y hyV hpos, hyIoo.2]

/-- A subset `P ⊆ ℝ` is perfect in the sense of Definition 6 (`main.tex:655-656`) iff it satisfies
Mathlib's `Perfect P`. -/
theorem perfect_iff_closed_and_perfectSpace (P : Set ℝ) :
    Perfect P ↔ IsClosed P ∧ PerfectSpace P := by
  constructor
  · rintro ⟨hclosed, hacc⟩
    refine ⟨hclosed, (forall_isLimitPoint_iff_perfectSpace P).mp fun ⟨x, hxP⟩ U hUopen hxU ↦ ?_⟩
    rw [isOpen_induced_iff] at hUopen
    rcases hUopen with ⟨W, hWopen, rfl⟩
    obtain ⟨y, ⟨hyW, hyP⟩, hyne⟩ := preperfect_iff_nhds.mp hacc x hxP W (hWopen.mem_nhds hxU)
    exact ⟨⟨y, hyP⟩, hyW, fun h ↦ hyne (congrArg Subtype.val h)⟩
  · rintro ⟨hclosed, hperf⟩
    refine ⟨hclosed, preperfect_iff_nhds.mpr fun x hxP U hU ↦ ?_⟩
    obtain ⟨W, hWsub, hWopen, hxW⟩ := mem_nhds_iff.mp hU
    have hlim := (forall_isLimitPoint_iff_perfectSpace P).mpr hperf ⟨x, hxP⟩
    obtain ⟨⟨y, hyP⟩, hyW, hyne⟩ :=
      hlim (Subtype.val ⁻¹' W) (hWopen.preimage continuous_subtype_val) hxW
    exact ⟨y, ⟨hWsub hyW, hyP⟩, fun h ↦ hyne (Subtype.ext h)⟩

end Papers.arxiv_2512_05772
