module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangxu Yang, Jiapeng Zhang, "Quantum
   versus Classical Separation in Simultaneous Number-on-Forehead Communication",
   arXiv:2506.16804, https://arxiv.org/abs/2506.16804. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_16804.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic

/-!
# Periodic-Free Subsets and the Bipartite Expansion Lemma

This module formalizes Section 3.3.1 (`Proof.tex` lines 242–387) of Guangxu Yang and Jiapeng
Zhang, *"Quantum versus Classical Separation in Simultaneous Number-on-Forehead Communication"*
(`arXiv:2506.16804`):

* **Modular arithmetic cycle (`Claim \ref{cl:mul-cycle}`)**: `mul_cycle_eq_univ`.
* **Periodic-free subsets (`Definition \ref{dfn: periodic}`)**: `shiftMod`, `IsPeriodicSubset`,
  and `IsPeriodicFree`.
* **Existence of `(8 log m)`-periodic-free subsets (`Lemma \ref{periodic}`)**:
  `exists_periodicFree_subset`, proved unconditionally for every `m ≥ 2` and `α² ≤ m` via
  3-coloring of the fixed-point-free shift permutation and elementary subset-pair counting.
* **Bipartite expansion (`Lemma \ref{bipartite}`)**: `exists_bipartite_expanding_subset_large`
  (with constant `1` for sufficiently large `m`) and `lemma_bipartite` (with a uniform constant
  `c > 0` for all `m ≥ 1`).
-/

public section

namespace Papers.arxiv_2506_16804

open Finset Filter
open scoped BigOperators

/-! ### Modular Shift and Multiplicative Cycle (`Claim \ref{cl:mul-cycle}`) -/

/-- Addition modulo `m` on `Fin m`: `(a + b) mod m`. -/
def shiftMod {m : ℕ} (a b : Fin m) : Fin m :=
  ⟨(a.val + b.val) % m, Nat.mod_lt _ (Fin.pos a)⟩

/-- Value of `shiftMod a b`. -/
@[simp] theorem val_shiftMod {m : ℕ} (a b : Fin m) :
    (shiftMod a b).val = (a.val + b.val) % m := by rfl

/-- For fixed `b : Fin m`, `a ↦ shiftMod a b` is a bijection on `Fin m`. -/
theorem shiftMod_bijective {m : ℕ} (b : Fin m) :
    Function.Bijective (fun a : Fin m ↦ shiftMod a b) := by
  have hinj : Function.Injective (fun a : Fin m ↦ shiftMod a b) := by
    intro a₁ a₂ h
    have hv : (a₁.val + b.val) % m = (a₂.val + b.val) % m := congrArg Fin.val h
    have hd : ((a₁.val + b.val : ℕ) : ZMod m) = ((a₂.val + b.val : ℕ) : ZMod m) := by
      rw [ZMod.natCast_eq_natCast_iff]
      exact hv
    push_cast at hd
    have ha : (a₁.val : ZMod m) = (a₂.val : ZMod m) := add_right_cancel hd
    have hval := congrArg ZMod.val ha
    rw [ZMod.val_natCast_of_lt a₁.isLt, ZMod.val_natCast_of_lt a₂.isLt] at hval
    exact Fin.ext hval
  exact Finite.injective_iff_bijective.mp hinj

/-- If `b ≠ 0`, `shiftMod a b ≠ a` for every `a : Fin m`. -/
theorem shiftMod_ne_self {m : ℕ} {b : Fin m} (hb : b.val ≠ 0) (a : Fin m) :
    shiftMod a b ≠ a := by
  intro h
  have hv : (a.val + b.val) % m = a.val := congrArg Fin.val h
  have hd : ((a.val + b.val : ℕ) : ZMod m) = (a.val : ZMod m) := by
    rw [ZMod.natCast_eq_natCast_iff]
    exact hv.trans (Nat.mod_eq_of_lt a.isLt).symm
  push_cast at hd
  have hb0 : (b.val : ZMod m) = 0 := by linear_combination hd
  have hval := congrArg ZMod.val hb0
  rw [ZMod.val_natCast_of_lt b.isLt, ZMod.val_zero] at hval
  exact hb hval

/-- **Claim `\ref{cl:mul-cycle}`**: when `m` is prime, for any nonzero `b ∈ [m]` and any
`a ∈ [m]`, the arithmetic progression `{ (a + k * b) mod m | k ∈ [m] }` covers all of `[m]`. -/
theorem mul_cycle_eq_univ {m : ℕ} (hm : Nat.Prime m) (a b : Fin m) (hb : b.val ≠ 0) :
    Finset.univ.image
      (fun k : Fin m ↦ (⟨(a.val + k.val * b.val) % m, Nat.mod_lt _ hm.pos⟩ : Fin m)) =
      Finset.univ := by
  have : Fact (Nat.Prime m) := ⟨hm⟩
  have hb_z : (b.val : ZMod m) ≠ 0 := by
    intro hz
    have hval := congrArg ZMod.val hz
    rw [ZMod.val_natCast_of_lt b.isLt, ZMod.val_zero] at hval
    exact hb hval
  have hinj : Function.Injective
      (fun k : Fin m ↦ (⟨(a.val + k.val * b.val) % m, Nat.mod_lt _ hm.pos⟩ : Fin m)) := by
    intro k₁ k₂ h
    have hv : (a.val + k₁.val * b.val) % m = (a.val + k₂.val * b.val) % m := congrArg Fin.val h
    have hd : ((a.val + k₁.val * b.val : ℕ) : ZMod m) =
        ((a.val + k₂.val * b.val : ℕ) : ZMod m) := by
      rw [ZMod.natCast_eq_natCast_iff]
      exact hv
    push_cast at hd
    have hmul : (k₁.val : ZMod m) * (b.val : ZMod m) = (k₂.val : ZMod m) * (b.val : ZMod m) :=
      add_left_cancel hd
    have hk : (k₁.val : ZMod m) = (k₂.val : ZMod m) := mul_right_cancel₀ hb_z hmul
    have hval := congrArg ZMod.val hk
    rw [ZMod.val_natCast_of_lt k₁.isLt, ZMod.val_natCast_of_lt k₂.isLt] at hval
    exact Fin.ext hval
  exact Finset.eq_univ_of_card _ (by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ])

/-! ### Periodic-Free Subsets (`Definition \ref{dfn: periodic}` and `Lemma \ref{periodic}`) -/

/-- A subset `A ⊆ Q` is **periodic** (`Proof.tex`, Definition `\ref{dfn: periodic}`) if there
exists a nonzero shift `b ∈ [m] \ {0}` such that `(A + b) mod m ⊆ Q`. -/
def IsPeriodicSubset {m : ℕ} (Q A : Finset (Fin m)) : Prop :=
  A ⊆ Q ∧ ∃ b : Fin m, b.val ≠ 0 ∧ A.image (fun a ↦ shiftMod a b) ⊆ Q

/-- A subset `Q ⊆ [m]` is **`β`-periodic-free** (`Proof.tex`, Definition `\ref{dfn: periodic}`)
if no periodic subset `A ⊆ Q` has cardinality `|A| ≥ β`. -/
def IsPeriodicFree {m : ℕ} (β : ℝ) (Q : Finset (Fin m)) : Prop :=
  ∀ A : Finset (Fin m), IsPeriodicSubset Q A → (A.card : ℝ) < β

/-- Any subset of a `β`-periodic-free set is also `β`-periodic-free. -/
theorem IsPeriodicFree.subset {m : ℕ} {β : ℝ} {Q' Q : Finset (Fin m)}
    (hQ : IsPeriodicFree β Q) (hsub : Q' ⊆ Q) : IsPeriodicFree β Q' := by
  intro A ⟨hAQ', b, hb, hAb⟩
  exact hQ A ⟨hAQ'.trans hsub, b, hb, hAb.trans hsub⟩

/-- A fixed-point-free permutation on a finite set admits a 3-coloring so that every color class
consists of pairwise disjoint pairs `{a, σ a}`. -/
private theorem exists_three_coloring_disjoint_pairs {α : Type*}
    (σ : Equiv.Perm α) (U : Finset α) :
    ∃ col : α → Fin 3, ∀ a ∈ U, ∀ a' ∈ U, a ≠ a' → col a = col a' →
      a' ≠ σ a ∧ a ≠ σ a' := by
  classical
  induction U using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ 0, by simp⟩
  | @insert x s hx ih =>
    obtain ⟨col, hcol⟩ := ih
    let forbidden : Finset (Fin 3) := {col (σ x), col (σ.symm x)}
    have hcard : forbidden.card < (Finset.univ : Finset (Fin 3)).card := by
      have hle : forbidden.card ≤ 2 := Finset.card_le_two
      have huniv : (Finset.univ : Finset (Fin 3)).card = 3 := by decide
      omega
    obtain ⟨c, -, hc_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    have hc1 : c ≠ col (σ x) := fun h ↦ hc_not (by simp [forbidden, h])
    have hc2 : c ≠ col (σ.symm x) := fun h ↦ hc_not (by simp [forbidden, h])
    refine ⟨fun y ↦ if y = x then c else col y, ?_⟩
    intro a ha a' ha' hne hceq
    rcases Finset.mem_insert.mp ha with hax | has <;>
      rcases Finset.mem_insert.mp ha' with ha'x | ha's
    · exact absurd (hax.trans ha'x.symm) hne
    · have ha'ne : a' ≠ x := fun h ↦ hx (h ▸ ha's)
      simp only [hax, ite_true, ha'ne, ite_false] at hceq
      subst hax
      constructor
      · intro h; exact hc1 (h ▸ hceq)
      · intro h
        have hsym : a' = σ.symm a := by rw [h, Equiv.symm_apply_apply]
        exact hc2 (hsym ▸ hceq)
    · have hane : a ≠ x := fun h ↦ hx (h ▸ has)
      simp only [hane, ite_false, ha'x, ite_true] at hceq
      subst ha'x
      constructor
      · intro h
        have hsym : a = σ.symm a' := by rw [h, Equiv.symm_apply_apply]
        exact hc2 (hsym ▸ hceq.symm)
      · intro h; exact hc1 (h ▸ hceq.symm)
    · have hane : a ≠ x := fun h ↦ hx (h ▸ has)
      have ha'ne : a' ≠ x := fun h ↦ hx (h ▸ ha's)
      simp only [hane, ha'ne, ite_false] at hceq
      exact hcol a has a' ha's hne hceq

/-- Absorption identity `(n + 1) * C(n, k) = C(n + 1, k + 1) * (k + 1)`. -/
private theorem succ_mul_choose_eq_choose_succ_mul (n k : ℕ) :
    (n + 1) * n.choose k = (n + 1).choose (k + 1) * (k + 1) := by
  have h1 : (n + 1).choose (k + 1) * (k + 1).factorial = (n + 1).descFactorial (k + 1) := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
  have h2 : (n + 1).descFactorial (k + 1) = (n + 1) * n.descFactorial k :=
    Nat.succ_descFactorial_succ n k
  have h3 : n.descFactorial k = k.factorial * n.choose k :=
    Nat.descFactorial_eq_factorial_mul_choose n k
  have hmul : (n + 1) * n.choose k * k.factorial =
      (n + 1).choose (k + 1) * (k + 1) * k.factorial := by
    calc (n + 1) * n.choose k * k.factorial
        = (n + 1) * (k.factorial * n.choose k) := by ring
      _ = (n + 1) * n.descFactorial k := by rw [h3]
      _ = (n + 1).descFactorial (k + 1) := h2.symm
      _ = (n + 1).choose (k + 1) * (k + 1).factorial := h1.symm
      _ = (n + 1).choose (k + 1) * (k + 1) * k.factorial := by
          rw [Nat.factorial_succ]; ring
  exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos k) hmul

/-- Elementary binomial ratio bound in `ℕ`: for `r ≤ α ≤ m`,
`C(m - r, α - r) * m^r ≤ C(m, α) * α^r`. -/
private theorem choose_sub_mul_pow_le {m α r : ℕ} (hαm : α ≤ m) (hr : r ≤ α) :
    (m - r).choose (α - r) * m ^ r ≤ m.choose α * α ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hstep : m * (m - (r + 1)).choose (α - (r + 1)) ≤ α * (m - r).choose (α - r) := by
      have hm_r : 1 ≤ m - r := by omega
      have hα_r : 1 ≤ α - r := by omega
      have hpas : (m - r) * (m - (r + 1)).choose (α - (r + 1)) =
          (m - r).choose (α - r) * (α - r) := by
        have h1 : m - r = (m - (r + 1)) + 1 := by omega
        have h2 : α - r = (α - (r + 1)) + 1 := by omega
        rw [h1, h2]
        exact succ_mul_choose_eq_choose_succ_mul (m - (r + 1)) (α - (r + 1))
      have hmul : (m - r) * (m * (m - (r + 1)).choose (α - (r + 1))) ≤
          (m - r) * (α * (m - r).choose (α - r)) := by
        calc (m - r) * (m * (m - (r + 1)).choose (α - (r + 1)))
            = m * ((m - r) * (m - (r + 1)).choose (α - (r + 1))) := by ring
          _ = m * ((m - r).choose (α - r) * (α - r)) := by rw [hpas]
          _ = (m * (α - r)) * (m - r).choose (α - r) := by ring
          _ ≤ (α * (m - r)) * (m - r).choose (α - r) := by
              apply Nat.mul_le_mul_right
              have h1 : m * (α - r) + m * r = m * α := by
                rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
              have h2 : α * (m - r) + α * r = α * m := by
                rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
              have h3 : α * r ≤ m * r := Nat.mul_le_mul_right r hαm
              have h4 : m * α = α * m := mul_comm m α
              omega
          _ = (m - r) * (α * (m - r).choose (α - r)) := by ring
      exact Nat.le_of_mul_le_mul_left hmul (by omega)
    calc (m - (r + 1)).choose (α - (r + 1)) * m ^ (r + 1)
        = (m * (m - (r + 1)).choose (α - (r + 1))) * m ^ r := by ring
      _ ≤ (α * (m - r).choose (α - r)) * m ^ r := Nat.mul_le_mul_right _ hstep
      _ = α * ((m - r).choose (α - r) * m ^ r) := by ring
      _ ≤ α * (m.choose α * α ^ r) := Nat.mul_le_mul_left α (ih (by omega))
      _ = m.choose α * α ^ (r + 1) := by ring

/-- Number of `α`-subsets of `Fin m` containing a fixed `U : Finset (Fin m)` equals
`C(m - |U|, α - |U|)` when `|U| ≤ α`. -/
private theorem card_powersetCard_superset {m α : ℕ} (U : Finset (Fin m)) (hU : U.card ≤ α) :
    (((Finset.univ : Finset (Fin m)).powersetCard α).filter fun Q ↦ U ⊆ Q).card =
      (m - U.card).choose (α - U.card) := by
  let target := (Finset.univ \ U).powersetCard (α - U.card)
  have hcard_t : target.card = (m - U.card).choose (α - U.card) := by
    rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ U),
      Finset.card_univ, Fintype.card_fin]
  rw [← hcard_t]
  refine Finset.card_bij (fun Q _ ↦ Q \ U) ?_ ?_ ?_
  · intro Q hQ
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hQ
    simp only [target, Finset.mem_powersetCard, Finset.sdiff_subset_sdiff (Finset.subset_univ Q)
      (Finset.Subset.refl U), true_and, Finset.card_sdiff_of_subset hQ.2, hQ.1]
  · intro Q₁ hQ₁ Q₂ hQ₂ heq
    simp only [Finset.mem_filter] at hQ₁ hQ₂
    rw [← Finset.sdiff_union_of_subset hQ₁.2, ← Finset.sdiff_union_of_subset hQ₂.2, heq]
  · intro R hR
    simp only [target, Finset.mem_powersetCard] at hR
    have hdisj : Disjoint R U := Finset.disjoint_of_subset_left hR.1 Finset.sdiff_disjoint
    refine ⟨R ∪ U, ?_, Finset.union_sdiff_cancel_right hdisj⟩
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.subset_union_right, and_true]
    rw [Finset.card_union_of_disjoint hdisj, hR.2, Nat.sub_add_cancel hU]

/-- Counting bound for pairwise disjoint pairs: for any set `S` of elements whose pairs `{a, σ a}`
are pairwise disjoint and of size `2`, the number of `α`-subsets `Q` containing at least `k` pairs
from `S` satisfies `k! * 2^k * count ≤ C(m, α)` whenever `α² ≤ m` and `0 < m`. -/
private theorem card_bad_pairs_bound {m α k : ℕ} (hm : 0 < m) (hα : α ^ 2 ≤ m)
    (σ : Equiv.Perm (Fin m)) (hfp : ∀ a, σ a ≠ a)
    (S : Finset (Fin m))
    (hdisj : ∀ a ∈ S, ∀ a' ∈ S, a ≠ a' → a' ≠ σ a ∧ a ≠ σ a') :
    k.factorial * 2 ^ k *
      (((Finset.univ : Finset (Fin m)).powersetCard α).filter fun Q ↦
        k ≤ (S.filter fun a ↦ a ∈ Q ∧ σ a ∈ Q).card).card ≤
      m.choose α := by
  let bad := ((Finset.univ : Finset (Fin m)).powersetCard α).filter fun Q ↦
    k ≤ (S.filter fun a ↦ a ∈ Q ∧ σ a ∈ Q).card
  change k.factorial * 2 ^ k * bad.card ≤ m.choose α
  let pair : Fin m → Finset (Fin m) := fun a ↦ {a, σ a}
  have hpair_card (a : Fin m) : (pair a).card = 2 := Finset.card_pair (hfp a).symm
  have hpair_disj : Set.PairwiseDisjoint (S : Set (Fin m)) pair := by
    intro a ha a' ha' hne
    obtain ⟨h1, h2⟩ := hdisj a ha a' ha' hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [pair, Finset.mem_insert, Finset.mem_singleton] at hx hx'
    rcases hx with rfl | rfl <;> rcases hx' with h | h
    · exact hne h
    · exact h2 h
    · exact h1 h.symm
    · exact hne (σ.injective h)
  have hS_bound : 2 * S.card ≤ m := by
    have hu : (S.biUnion pair).card = 2 * S.card := by
      rw [Finset.card_biUnion hpair_disj]
      simp [hpair_card, mul_comm]
    calc 2 * S.card = (S.biUnion pair).card := hu.symm
      _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ _
      _ = m := by simp
  by_cases h2k : 2 * k ≤ α
  · have hcover : bad ⊆ (S.powersetCard k).biUnion fun F ↦
        ((Finset.univ : Finset (Fin m)).powersetCard α).filter fun Q ↦ F.biUnion pair ⊆ Q := by
      intro Q hQ
      simp only [bad, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
        true_and] at hQ
      obtain ⟨F, hFsub, hFcard⟩ := Finset.exists_subset_card_eq hQ.2
      refine Finset.mem_biUnion.mpr ⟨F, ?_, ?_⟩
      · exact Finset.mem_powersetCard.mpr ⟨hFsub.trans (Finset.filter_subset _ S), hFcard⟩
      · simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and, hQ.1]
        rw [Finset.biUnion_subset]
        intro a ha
        have ha' := (Finset.mem_filter.mp (hFsub ha)).2
        intro x hx
        simp only [pair, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact ha'.1
        · exact ha'.2
    have hbad_le : bad.card ≤ S.card.choose k * (m - 2 * k).choose (α - 2 * k) := by
      calc bad.card
          ≤ ((S.powersetCard k).biUnion fun F ↦
              ((Finset.univ : Finset (Fin m)).powersetCard α).filter fun Q ↦
                F.biUnion pair ⊆ Q).card := Finset.card_le_card hcover
        _ ≤ ∑ F ∈ S.powersetCard k,
              (((Finset.univ : Finset (Fin m)).powersetCard α).filter fun Q ↦
                F.biUnion pair ⊆ Q).card := Finset.card_biUnion_le
        _ = ∑ _F ∈ S.powersetCard k, (m - 2 * k).choose (α - 2 * k) := by
              refine Finset.sum_congr rfl fun F hF ↦ ?_
              obtain ⟨hFS, hFc⟩ := Finset.mem_powersetCard.mp hF
              have hUcard : (F.biUnion pair).card = 2 * k := by
                rw [Finset.card_biUnion (hpair_disj.subset hFS)]
                simp [hpair_card, hFc, mul_comm]
              rw [card_powersetCard_superset _ (hUcard.symm ▸ h2k), hUcard]
        _ = S.card.choose k * (m - 2 * k).choose (α - 2 * k) := by
              rw [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]
    have hC1 : k.factorial * 2 ^ k * S.card.choose k ≤ m ^ k := by
      have hdesc : S.card.choose k * k.factorial ≤ S.card ^ k := by
        rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
        exact Nat.descFactorial_le_pow S.card k
      calc k.factorial * 2 ^ k * S.card.choose k
          = 2 ^ k * (S.card.choose k * k.factorial) := by ring
        _ ≤ 2 ^ k * S.card ^ k := Nat.mul_le_mul_left _ hdesc
        _ = (2 * S.card) ^ k := (Nat.mul_pow 2 S.card k).symm
        _ ≤ m ^ k := Nat.pow_le_pow_left hS_bound k
    have hαm : α ≤ m := (Nat.le_self_pow (by norm_num : 2 ≠ 0) α).trans hα
    have hC2 : (m - 2 * k).choose (α - 2 * k) * m ^ k ≤ m.choose α := by
      have hraw := choose_sub_mul_pow_le hαm h2k
      have hpow : (m - 2 * k).choose (α - 2 * k) * m ^ k * m ^ k ≤ m.choose α * m ^ k := by
        calc (m - 2 * k).choose (α - 2 * k) * m ^ k * m ^ k
            = (m - 2 * k).choose (α - 2 * k) * m ^ (2 * k) := by
                rw [mul_assoc, ← pow_add, two_mul]
          _ ≤ m.choose α * α ^ (2 * k) := hraw
          _ = m.choose α * (α ^ 2) ^ k := by rw [pow_mul]
          _ ≤ m.choose α * m ^ k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hα k)
      exact Nat.le_of_mul_le_mul_right hpow (pow_pos hm k)
    calc k.factorial * 2 ^ k * bad.card
        ≤ k.factorial * 2 ^ k * (S.card.choose k * (m - 2 * k).choose (α - 2 * k)) :=
            Nat.mul_le_mul_left _ hbad_le
      _ = (k.factorial * 2 ^ k * S.card.choose k) * (m - 2 * k).choose (α - 2 * k) := by ring
      _ ≤ m ^ k * (m - 2 * k).choose (α - 2 * k) := Nat.mul_le_mul_right _ hC1
      _ = (m - 2 * k).choose (α - 2 * k) * m ^ k := mul_comm _ _
      _ ≤ m.choose α := hC2
  · have hbad0 : bad = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro Q hQ
      simp only [bad, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
        true_and] at hQ
      obtain ⟨F, hFsub, hFcard⟩ := Finset.exists_subset_card_eq hQ.2
      have hFS : F ⊆ S := hFsub.trans (Finset.filter_subset _ S)
      have hUsub : F.biUnion pair ⊆ Q := by
        rw [Finset.biUnion_subset]
        intro a ha
        have ha' := (Finset.mem_filter.mp (hFsub ha)).2
        intro x hx
        simp only [pair, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact ha'.1
        · exact ha'.2
      have hUcard : (F.biUnion pair).card = 2 * k := by
        rw [Finset.card_biUnion (hpair_disj.subset hFS)]
        simp [hpair_card, hFcard, mul_comm]
      have hle : 2 * k ≤ α := by
        rw [← hUcard, ← hQ.1]
        exact Finset.card_le_card hUsub
      exact h2k hle
    simp [hbad0]

/-- **Lemma `\ref{periodic}`** (`Proof.tex` lines 267–351): for every `m ≥ 2` and `α` with
`α² ≤ m`, there exists a subset `Q ⊆ [m]` of cardinality `α` that is `(8 log m)`-periodic-free. -/
theorem exists_periodicFree_subset {m α : ℕ} (hm : 2 ≤ m) (hα : α ^ 2 ≤ m) :
    ∃ Q : Finset (Fin m), Q.card = α ∧ IsPeriodicFree (8 * Real.log m) Q := by
  classical
  have hm_pos : 0 < m := by omega
  have hαm : α ≤ m := (Nat.le_self_pow (by norm_num : 2 ≠ 0) α).trans hα
  -- Small `m < 4`: `α ≤ 1`, so every `α`-subset has no nonempty periodic subset.
  by_cases hm4 : m < 4
  · have hα1 : α ≤ 1 := by nlinarith
    obtain ⟨Q, -, hQcard⟩ :=
      Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin m))) (by simpa using hαm)
    refine ⟨Q, hQcard, fun A ⟨hAQ, b, hb, hAb⟩ ↦ ?_⟩
    have hA0 : A.card = 0 := by
      rcases Finset.eq_empty_or_nonempty A with rfl | ⟨a, ha⟩
      · simp
      · have h1 : a ∈ Q := hAQ ha
        have h2 : shiftMod a b ∈ Q := hAb (Finset.mem_image_of_mem _ ha)
        have hne : shiftMod a b ≠ a := shiftMod_ne_self hb a
        have h2le : 2 ≤ Q.card :=
          Finset.one_lt_card.mpr ⟨a, h1, shiftMod a b, h2, hne.symm⟩
        omega
    rw [hA0, Nat.cast_zero]
    exact mul_pos (by norm_num) (Real.log_pos (by exact_mod_cast (by omega : 1 < m)))
  push Not at hm4
  -- For `m ≥ 4`, set `k = ⌈(8 / 3) log m⌉`.
  let β : ℝ := 8 * Real.log m
  let k : ℕ := Nat.ceil (β / 3)
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
    rw [one_div, Real.log_inv] at h
    linarith
  have hlogm : (1 : ℝ) ≤ Real.log m := by
    have h4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
    have hle : Real.log 4 ≤ Real.log m := Real.log_le_log (by norm_num) h4
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
      ring
    linarith
  have hk3 : 3 ≤ k := by
    have h2 : (2 : ℝ) < β / 3 := by
      dsimp [β]
      linarith
    have hlt : (2 : ℝ) < (k : ℝ) := lt_of_lt_of_le h2 (Nat.le_ceil _)
    have : 2 < k := by exact_mod_cast hlt
    omega
  have hkfac : 6 ≤ k.factorial := by
    have : (3 : ℕ).factorial ≤ k.factorial := Nat.factorial_le hk3
    simpa [Nat.factorial] using this
  have h2k_ge_m : m ≤ 2 ^ k := by
    have hreal : (m : ℝ) ≤ (2 : ℝ) ^ k := by
      have hk_ge : (8 / 3 : ℝ) * Real.log m ≤ (k : ℝ) := by
        have := Nat.le_ceil (β / 3)
        dsimp [β] at this
        linarith
      have hlogm_pos : 0 < Real.log m := by linarith
      have hexp : Real.log m ≤ (k : ℝ) * Real.log 2 := by nlinarith
      calc (m : ℝ) = Real.exp (Real.log m) := (Real.exp_log (by exact_mod_cast hm_pos)).symm
        _ ≤ Real.exp ((k : ℝ) * Real.log 2) := Real.exp_le_exp.mpr hexp
        _ = (2 : ℝ) ^ k := by
            rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
    exact_mod_cast hreal
  -- Total number of `α`-subsets that fail `β`-periodic-freeness is strictly less than `C(m, α)`.
  let allQ := (Finset.univ : Finset (Fin m)).powersetCard α
  let badAll := allQ.filter fun Q ↦ ¬ IsPeriodicFree β Q
  let nzShifts : Finset (Fin m) := Finset.univ.filter fun b : Fin m ↦ b.val ≠ 0
  have hnz_card : nzShifts.card = m - 1 := by
    have heq : nzShifts = Finset.univ.erase ⟨0, hm_pos⟩ := by
      ext b
      simp [nzShifts, Fin.ext_iff]
    rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hshift_bad (b : Fin m) (hb : b ∈ nzShifts) :
      k.factorial * 2 ^ k *
        (allQ.filter fun Q ↦
          β ≤ ((Finset.univ.filter fun a : Fin m ↦ a ∈ Q ∧ shiftMod a b ∈ Q).card : ℝ)).card ≤
        3 * m.choose α := by
    have hb0 : b.val ≠ 0 := (Finset.mem_filter.mp hb).2
    let σ : Equiv.Perm (Fin m) := Equiv.ofBijective _ (shiftMod_bijective b)
    have hσ_apply (a : Fin m) : σ a = shiftMod a b := rfl
    have hfp : ∀ a : Fin m, σ a ≠ a := fun a ↦ shiftMod_ne_self hb0 a
    obtain ⟨col, hcol⟩ := exists_three_coloring_disjoint_pairs σ Finset.univ
    let S : Fin 3 → Finset (Fin m) := fun γ ↦ Finset.univ.filter fun a ↦ col a = γ
    have hsub : (allQ.filter fun Q ↦
        β ≤ ((Finset.univ.filter fun a : Fin m ↦ a ∈ Q ∧ shiftMod a b ∈ Q).card : ℝ)) ⊆
        (Finset.univ : Finset (Fin 3)).biUnion fun γ ↦
          allQ.filter fun Q ↦ k ≤ ((S γ).filter fun a ↦ a ∈ Q ∧ σ a ∈ Q).card := by
      intro Q hQ
      simp only [Finset.mem_filter] at hQ
      have hpart :
          (Finset.univ.filter fun a : Fin m ↦ a ∈ Q ∧ shiftMod a b ∈ Q).card =
            ∑ γ : Fin 3, ((S γ).filter fun a ↦ a ∈ Q ∧ σ a ∈ Q).card := by
        have hdisjS : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin 3)) : Set (Fin 3))
            (fun γ ↦ (S γ).filter fun a ↦ a ∈ Q ∧ σ a ∈ Q) := by
          intro γ₁ _ γ₂ _ hne
          dsimp [Function.onFun]
          rw [Finset.disjoint_left]
          intro a ha₁ ha₂
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ha₁ ha₂
          exact hne (ha₁.1.symm.trans ha₂.1)
        rw [← Finset.card_biUnion hdisjS]
        congr 1
        ext a
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, hσ_apply]
        exact ⟨fun h ↦ ⟨col a, rfl, h⟩, fun ⟨_, _, h⟩ ↦ h⟩
      by_contra hnone
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, not_exists,
        not_and, not_le] at hnone
      have hlt : ∀ γ : Fin 3, ((S γ).filter fun a ↦ a ∈ Q ∧ σ a ∈ Q).card + 1 ≤ k := fun γ ↦
        hnone γ hQ.1
      have hsum_le : (∑ γ : Fin 3, ((S γ).filter fun a ↦ a ∈ Q ∧ σ a ∈ Q).card) + 3 ≤ 3 * k := by
        have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 3))) fun γ _ ↦ hlt γ
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, mul_one] at hs
        omega
      have hk_lt : (k : ℝ) < β / 3 + 1 := Nat.ceil_lt_add_one (by dsimp [β]; linarith)
      have hsum_real :
          ((∑ γ : Fin 3, ((S γ).filter fun a ↦ a ∈ Q ∧ σ a ∈ Q).card : ℕ) : ℝ) < β := by
        have h1 : ((∑ γ : Fin 3, ((S γ).filter fun a ↦ a ∈ Q ∧ σ a ∈ Q).card : ℕ) : ℝ) + 3 ≤
            3 * (k : ℝ) := by exact_mod_cast hsum_le
        linarith
      rw [← hpart] at hsum_real
      linarith [hQ.2]
    have hcard_le :
        (allQ.filter fun Q ↦
          β ≤ ((Finset.univ.filter fun a : Fin m ↦ a ∈ Q ∧ shiftMod a b ∈ Q).card : ℝ)).card ≤
          ∑ γ : Fin 3, (allQ.filter fun Q ↦
            k ≤ ((S γ).filter fun a ↦ a ∈ Q ∧ σ a ∈ Q).card).card :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    calc k.factorial * 2 ^ k *
          (allQ.filter fun Q ↦
            β ≤ ((Finset.univ.filter fun a : Fin m ↦ a ∈ Q ∧ shiftMod a b ∈ Q).card : ℝ)).card
        ≤ k.factorial * 2 ^ k * ∑ γ : Fin 3, (allQ.filter fun Q ↦
            k ≤ ((S γ).filter fun a ↦ a ∈ Q ∧ σ a ∈ Q).card).card :=
            Nat.mul_le_mul_left _ hcard_le
      _ = ∑ γ : Fin 3, k.factorial * 2 ^ k * (allQ.filter fun Q ↦
            k ≤ ((S γ).filter fun a ↦ a ∈ Q ∧ σ a ∈ Q).card).card := by
            rw [Finset.mul_sum]
      _ ≤ ∑ _γ : Fin 3, m.choose α := by
            refine Finset.sum_le_sum fun γ _ ↦
              card_bad_pairs_bound hm_pos hα σ hfp (S γ) fun a ha a' ha' hne ↦ ?_
            exact hcol a (Finset.mem_univ a) a' (Finset.mem_univ a') hne
              ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp ha').2.symm)
      _ = 3 * m.choose α := by simp
  have hbad_cover : badAll ⊆ nzShifts.biUnion fun b ↦
      allQ.filter fun Q ↦
        β ≤ ((Finset.univ.filter fun a : Fin m ↦ a ∈ Q ∧ shiftMod a b ∈ Q).card : ℝ) := by
    intro Q hQ
    simp only [badAll, Finset.mem_filter, IsPeriodicFree, not_forall, not_lt] at hQ
    obtain ⟨hQall, A, ⟨hAQ, b, hb, hAb⟩, hAcard⟩ := hQ
    refine Finset.mem_biUnion.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩,
      Finset.mem_filter.mpr ⟨hQall, ?_⟩⟩
    have hAsub : A ⊆ Finset.univ.filter fun a : Fin m ↦ a ∈ Q ∧ shiftMod a b ∈ Q := by
      intro a ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAQ ha, hAb (Finset.mem_image_of_mem _ ha)⟩
    exact hAcard.trans (Nat.cast_le.mpr (Finset.card_le_card hAsub))
  have hbad_mul : k.factorial * 2 ^ k * badAll.card ≤ 3 * (m - 1) * m.choose α := by
    calc k.factorial * 2 ^ k * badAll.card
        ≤ k.factorial * 2 ^ k *
            (nzShifts.biUnion fun b ↦ allQ.filter fun Q ↦
              β ≤ ((Finset.univ.filter fun a : Fin m ↦ a ∈ Q ∧ shiftMod a b ∈ Q).card : ℝ)).card :=
            Nat.mul_le_mul_left _ (Finset.card_le_card hbad_cover)
      _ ≤ k.factorial * 2 ^ k *
            ∑ b ∈ nzShifts, (allQ.filter fun Q ↦
              β ≤ ((Finset.univ.filter fun a : Fin m ↦ a ∈ Q ∧ shiftMod a b ∈ Q).card : ℝ)).card :=
            Nat.mul_le_mul_left _ Finset.card_biUnion_le
      _ = ∑ b ∈ nzShifts, k.factorial * 2 ^ k *
            (allQ.filter fun Q ↦
              β ≤ ((Finset.univ.filter fun a : Fin m ↦
                a ∈ Q ∧ shiftMod a b ∈ Q).card : ℝ)).card := by
            rw [Finset.mul_sum]
      _ ≤ ∑ _b ∈ nzShifts, 3 * m.choose α := Finset.sum_le_sum hshift_bad
      _ = 3 * (m - 1) * m.choose α := by
            rw [Finset.sum_const, hnz_card, smul_eq_mul]
            ring
  have hchoose_pos : 0 < m.choose α := Nat.choose_pos hαm
  have hstrict : 3 * (m - 1) < k.factorial * 2 ^ k := by
    calc 3 * (m - 1) < 6 * m := by omega
      _ ≤ k.factorial * 2 ^ k := Nat.mul_le_mul hkfac h2k_ge_m
  have hlt_card : badAll.card < allQ.card := by
    have hall_card : allQ.card = m.choose α := by
      simp [allQ, Finset.card_powersetCard]
    rw [hall_card]
    have : k.factorial * 2 ^ k * badAll.card < k.factorial * 2 ^ k * m.choose α :=
      lt_of_le_of_lt hbad_mul (Nat.mul_lt_mul_of_pos_right hstrict hchoose_pos)
    exact Nat.lt_of_mul_lt_mul_left this
  obtain ⟨Q, hQall, hQnotbad⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_card
  have hQcard : Q.card = α := (Finset.mem_powersetCard.mp hQall).2
  have hQpf : IsPeriodicFree β Q := by
    by_contra h
    exact hQnotbad (Finset.mem_filter.mpr ⟨hQall, h⟩)
  exact ⟨Q, hQcard, hQpf⟩

/-! ### Bipartite Expansion Lemma (`Lemma \ref{bipartite}`) -/

/-- Bonferroni union lower bound on a finite family of sets indexed by `Fin j`:
`|(⋃ i, R i)| ≥ ∑ i, |R i| - ∑ i < k, |R i ∩ R k|`. -/
private theorem card_biUnion_ge_sum_sub_inter {α : Type*} [DecidableEq α] :
    ∀ (j : ℕ) (R : Fin j → Finset α),
      (∑ i : Fin j, (R i).card : ℤ) -
        ∑ i : Fin j, ∑ k ∈ Finset.univ.filter (fun k : Fin j ↦ i < k), (R i ∩ R k).card ≤
      ((Finset.univ.biUnion R).card : ℤ)
  | 0, _ => by simp
  | j + 1, R => by
    let R' : Fin j → Finset α := fun i ↦ R i.castSucc
    have ih := card_biUnion_ge_sum_sub_inter j R'
    have hunion : Finset.univ.biUnion R = (Finset.univ.biUnion R') ∪ R (Fin.last j) := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union, R']
      constructor
      · rintro ⟨i, hi⟩
        refine Fin.lastCases ?_ (fun k ↦ ?_) i hi
        · intro h; exact Or.inr h
        · intro h; exact Or.inl ⟨k, h⟩
      · rintro (⟨k, hk⟩ | h)
        · exact ⟨k.castSucc, hk⟩
        · exact ⟨Fin.last j, h⟩
    have hcard_u :
        ((Finset.univ.biUnion R).card : ℤ) =
          ((Finset.univ.biUnion R').card : ℤ) + ((R (Fin.last j)).card : ℤ) -
            (((Finset.univ.biUnion R') ∩ R (Fin.last j)).card : ℤ) := by
      rw [hunion]
      have h := Finset.card_union_add_card_inter (Finset.univ.biUnion R') (R (Fin.last j))
      omega
    have hinter_le :
        ((Finset.univ.biUnion R') ∩ R (Fin.last j)).card ≤
          ∑ i : Fin j, (R' i ∩ R (Fin.last j)).card := by
      rw [Finset.biUnion_inter]
      exact Finset.card_biUnion_le
    have hsum_R : ∑ i : Fin (j + 1), ((R i).card : ℤ) =
        (∑ i : Fin j, ((R' i).card : ℤ)) + ((R (Fin.last j)).card : ℤ) :=
      Fin.sum_univ_castSucc (fun i : Fin (j + 1) ↦ ((R i).card : ℤ))
    have hsum_inter :
        (∑ i : Fin (j + 1), ∑ k ∈ Finset.univ.filter (fun k : Fin (j + 1) ↦ i < k),
            ((R i ∩ R k).card : ℤ)) =
          (∑ i : Fin j, ∑ k ∈ Finset.univ.filter (fun k : Fin j ↦ i < k),
              ((R' i ∩ R' k).card : ℤ)) +
          ∑ i : Fin j, ((R' i ∩ R (Fin.last j)).card : ℤ) := by
      rw [Fin.sum_univ_castSucc]
      have hlast : (Finset.univ.filter fun k : Fin (j + 1) ↦ Fin.last j < k) = ∅ := by
        ext k
        simp [Fin.le_last]
      rw [hlast, Finset.sum_empty, add_zero, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hfilt : (Finset.univ.filter fun k : Fin (j + 1) ↦ i.castSucc < k) =
          insert (Fin.last j)
            ((Finset.univ.filter fun k : Fin j ↦ i < k).map Fin.castSuccEmb) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_map, Fin.castSuccEmb_apply]
        refine Fin.lastCases ?_ (fun k' ↦ ?_) k
        · simp [Fin.castSucc_lt_last]
        · simp [Fin.castSucc_ne_last, Fin.castSucc_lt_castSucc_iff]
      rw [hfilt, Finset.sum_insert]
      · rw [Finset.sum_map, add_comm]
        rfl
      · simp [Fin.castSucc_ne_last]
    have hinter_le_int :
        (((Finset.univ.biUnion R') ∩ R (Fin.last j)).card : ℤ) ≤
          ∑ i : Fin j, ((R' i ∩ R (Fin.last j)).card : ℤ) := by
      exact_mod_cast hinter_le
    push_cast at ih ⊢
    linarith

/-- For an antitone sequence `a : Fin t → ℕ`, the sum of the first `j ≤ t` entries satisfies
`t * ∑_{i < j} a i ≥ j * ∑_{i < t} a i`. -/
private theorem antitone_prefix_sum_ge {t j : ℕ} (hj : j ≤ t) {a : Fin t → ℕ}
    (ha : Antitone a) :
    j * ∑ i : Fin t, a i ≤ t * ∑ i : Fin j, a ⟨i.val, lt_of_lt_of_le i.isLt hj⟩ := by
  let S₁ := ∑ i : Fin j, a ⟨i.val, lt_of_lt_of_le i.isLt hj⟩
  let S₂ := ∑ i ∈ Finset.univ.filter (fun i : Fin t ↦ j ≤ i.val), a i
  have hsplit : ∑ i : Fin t, a i = S₁ + S₂ := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin t ↦ i.val < j)]
    congr 1
    · refine Finset.sum_bij (fun i hi ↦ ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro i₁ _ i₂ _ h; exact Fin.ext (congrArg (fun x : Fin j ↦ x.val) h)
      · intro i _; exact ⟨⟨i.val, lt_of_lt_of_le i.isLt hj⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩
      · intro _ _; rfl
    · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext i
      simp [not_lt]
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · simp
  · let pivot : Fin t := ⟨j - 1, by omega⟩
    have hS1 : j * a pivot ≤ S₁ := by
      calc j * a pivot = ∑ _i : Fin j, a pivot := by simp
        _ ≤ S₁ := Finset.sum_le_sum fun i _ ↦ ha (show (⟨i.val, _⟩ : Fin t) ≤ pivot by
            change i.val ≤ j - 1; omega)
    have hS2 : S₂ ≤ (t - j) * a pivot := by
      have hcard : (Finset.univ.filter (fun i : Fin t ↦ j ≤ i.val)).card = t - j := by
        have hbij : (Finset.univ.filter (fun i : Fin t ↦ j ≤ i.val)).card =
            (Finset.univ : Finset (Fin (t - j))).card := by
          refine Finset.card_bij (fun i hi ↦ ⟨i.val - j, by
              have := (Finset.mem_filter.mp hi).2; omega⟩) ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro i₁ hi₁ i₂ hi₂ h
            have h1 := (Finset.mem_filter.mp hi₁).2
            have h2 := (Finset.mem_filter.mp hi₂).2
            have hv := congrArg (fun x : Fin (t - j) ↦ x.val) h
            dsimp at hv
            exact Fin.ext (by omega)
          · intro k _
            exact ⟨⟨j + k.val, by omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, show j ≤ j + k.val by omega⟩,
              Fin.ext (by simp)⟩
        rw [hbij, Finset.card_univ, Fintype.card_fin]
      calc S₂ ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin t ↦ j ≤ i.val), a pivot :=
            Finset.sum_le_sum fun i hi ↦ ha (show pivot ≤ i by
              change j - 1 ≤ i.val
              have := (Finset.mem_filter.mp hi).2; omega)
        _ = (t - j) * a pivot := by rw [Finset.sum_const, hcard, smul_eq_mul]
    rw [hsplit]
    change j * (S₁ + S₂) ≤ t * S₁
    have hmul1 : (t - j) * (j * a pivot) ≤ (t - j) * S₁ := Nat.mul_le_mul_left _ hS1
    have hmul2 : j * S₂ ≤ j * ((t - j) * a pivot) := Nat.mul_le_mul_left _ hS2
    have htj : j + (t - j) = t := Nat.add_sub_cancel' hj
    nlinarith

/-- Pairwise intersection bound from `β`-periodic-freeness: if `Q'` is `β`-periodic-free,
`R_j = { m + ((c_j + q) mod m) | q ∈ Q', L q = c_j }`, and `c_u ≠ c_v`, then `|R_u ∩ R_v| < β`. -/
private theorem card_inter_shifted_lt {m : ℕ} {β : ℝ} {Q' : Finset (Fin m)}
    (hpf : IsPeriodicFree β Q') (L : Fin m → Fin m) {c₁ c₂ : Fin m} (hne : c₁ ≠ c₂) :
    ((((Q'.filter fun q ↦ L q = c₁).image fun q ↦ matchingRight q c₁) ∩
      ((Q'.filter fun q ↦ L q = c₂).image fun q ↦ matchingRight q c₂)).card : ℝ) < β := by
  let R₁ := (Q'.filter fun q ↦ L q = c₁).image fun q ↦ matchingRight q c₁
  let R₂ := (Q'.filter fun q ↦ L q = c₂).image fun q ↦ matchingRight q c₂
  let A : Finset (Fin m) := (Q'.filter fun q ↦ L q = c₁).filter fun q ↦ matchingRight q c₁ ∈ R₂
  have hcardA : A.card = (R₁ ∩ R₂).card := by
    refine Finset.card_bij (fun q _ ↦ matchingRight q c₁) ?_ ?_ ?_
    · intro q hq
      have hq' := Finset.mem_filter.mp hq
      exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ hq'.1, hq'.2⟩
    · intro q₁ _ q₂ _ heq
      have hv : (q₁.val + c₁.val) % m = (q₂.val + c₁.val) % m := by
        have := congrArg Fin.val heq
        simp only [val_matchingRight, add_right_inj] at this
        exact this
      exact (shiftMod_bijective c₁).1 (Fin.ext hv)
    · intro r hr
      obtain ⟨hr1, hr2⟩ := Finset.mem_inter.mp hr
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hr1
      exact ⟨q, Finset.mem_filter.mpr ⟨hq, hr2⟩, rfl⟩
  rw [← hcardA]
  let b : Fin m := ⟨(c₁.val + (m - c₂.val)) % m, Nat.mod_lt _ (Fin.pos c₁)⟩
  have hb0 : b.val ≠ 0 := by
    intro h0
    have hz : ((c₁.val + (m - c₂.val) : ℕ) : ZMod m) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]
      exact Nat.dvd_of_mod_eq_zero h0
    have hsub : ((m - c₂.val : ℕ) : ZMod m) = -(c₂.val : ZMod m) := by
      have hadd : ((m - c₂.val : ℕ) : ZMod m) + (c₂.val : ZMod m) = 0 := by
        rw [← Nat.cast_add, Nat.sub_add_cancel c₂.isLt.le, ZMod.natCast_self]
      exact eq_neg_of_add_eq_zero_left hadd
    push_cast at hz
    rw [hsub] at hz
    have hc : (c₁.val : ZMod m) = (c₂.val : ZMod m) :=
      sub_eq_zero.mp (by simpa [sub_eq_add_neg] using hz)
    have hval := congrArg ZMod.val hc
    rw [ZMod.val_natCast_of_lt c₁.isLt, ZMod.val_natCast_of_lt c₂.isLt] at hval
    exact hne (Fin.ext hval)
  refine hpf A ⟨(Finset.filter_subset _ _).trans (Finset.filter_subset _ Q'), b, hb0, ?_⟩
  intro y hy
  obtain ⟨q₁, hq₁, rfl⟩ := Finset.mem_image.mp hy
  have hq₁_mem := Finset.mem_filter.mp hq₁
  obtain ⟨q₂, hq₂, hmatch⟩ := Finset.mem_image.mp hq₁_mem.2
  have hq₂Q' : q₂ ∈ Q' := (Finset.mem_filter.mp hq₂).1
  suffices hEq : shiftMod q₁ b = q₂ by rwa [hEq]
  have hmod : (q₂.val + c₂.val) % m = (q₁.val + c₁.val) % m := by
    have := congrArg Fin.val hmatch
    simp only [val_matchingRight, add_right_inj] at this
    exact this
  have hZ : ((q₂.val + c₂.val : ℕ) : ZMod m) = ((q₁.val + c₁.val : ℕ) : ZMod m) := by
    rw [ZMod.natCast_eq_natCast_iff]
    exact hmod
  have hsub : ((m - c₂.val : ℕ) : ZMod m) = -(c₂.val : ZMod m) := by
    have hadd : ((m - c₂.val : ℕ) : ZMod m) + (c₂.val : ZMod m) = 0 := by
      rw [← Nat.cast_add, Nat.sub_add_cancel c₂.isLt.le, ZMod.natCast_self]
    exact eq_neg_of_add_eq_zero_left hadd
  have hbZ : (b.val : ZMod m) = (c₁.val : ZMod m) - (c₂.val : ZMod m) := by
    change (((c₁.val + (m - c₂.val)) % m : ℕ) : ZMod m) = _
    rw [ZMod.natCast_mod, Nat.cast_add, hsub, sub_eq_add_neg]
  have hshiftZ : ((shiftMod q₁ b).val : ZMod m) = (q₂.val : ZMod m) := by
    change (((q₁.val + b.val) % m : ℕ) : ZMod m) = _
    rw [ZMod.natCast_mod, Nat.cast_add, hbZ]
    push_cast at hZ
    linear_combination -hZ
  have hval := congrArg ZMod.val hshiftZ
  rw [ZMod.val_natCast_of_lt (shiftMod q₁ b).isLt, ZMod.val_natCast_of_lt q₂.isLt] at hval
  exact Fin.ext hval

/-- Asymptotic form of `Lemma \ref{bipartite}` (`Proof.tex` lines 90–97, 245–252, 355–387):
for all sufficiently large `m`, there exists `Q ⊆ [m]` of size `α = gadgetAlpha m` such that
for any `Q' ⊆ Q` with `|Q'| ≥ α / 2` and any `L : Fin m → Fin m`, either `|L(Q')| ≥ m^{5/16}`
or `|{ m + ((L(q) + q) mod m) | q ∈ Q' }| ≥ m^{5/16}`. -/
theorem exists_bipartite_expanding_subset_large :
    ∃ m₀ : ℕ, 16 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m →
      ∃ Q : Finset (Fin m), Q.card = gadgetAlpha m ∧
        ∀ Q' : Finset (Fin m), Q' ⊆ Q → gadgetAlpha m ≤ 2 * Q'.card →
          ∀ L : Fin m → Fin m,
            (m : ℝ) ^ (5 / 16 : ℝ) ≤ ((Q'.image L).card : ℝ) ∨
              (m : ℝ) ^ (5 / 16 : ℝ) ≤ ((Q'.image fun q ↦ matchingRight q (L q)).card : ℝ) := by
  have hev1 : ∀ᶠ m : ℕ in atTop, (4 : ℝ) ≤ (m : ℝ) ^ (3 / 64 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 64)).comp tendsto_natCast_atTop_atTop
      |>.eventually (eventually_ge_atTop 4)
  have hev2 : ∀ᶠ m : ℕ in atTop, (2 : ℝ) ≤ (m : ℝ) ^ (9 / 64 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 9 / 64)).comp tendsto_natCast_atTop_atTop
      |>.eventually (eventually_ge_atTop 2)
  have hev3 : ∀ᶠ m : ℕ in atTop, (16 : ℝ) ≤ (m : ℝ) ^ (1 / 64 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 64)).comp tendsto_natCast_atTop_atTop
      |>.eventually (eventually_ge_atTop 16)
  have hev4 : ∀ᶠ m : ℕ in atTop, (512 : ℝ) ≤ (m : ℝ) ^ (1 / 64 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 64)).comp tendsto_natCast_atTop_atTop
      |>.eventually (eventually_ge_atTop 512)
  have hev5 : ∀ᶠ m : ℕ in atTop, 256 ≤ m := eventually_ge_atTop 256
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp
    (hev1.and (hev2.and (hev3.and (hev4.and hev5))))
  refine ⟨max m₀ 16, le_max_right _ _, fun m hm ↦ ?_⟩
  obtain ⟨hpow3, hpow9, hpow1_16, hpow1_512, hm256⟩ := hm₀ m ((le_max_left _ _).trans hm)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  -- Step 1: Lower bound `α ≥ (1 / 2) * m^{1/2}` for `m ≥ 256`.
  have hα_ge : (1 / 2 : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ) ≤ (gadgetAlpha m : ℝ) := by
    set s := gadgetSide m
    have hs4 : 4 ≤ s := gadgetSide_ge_four hm256
    have hlt : (m : ℝ) < ((s : ℝ) + 1) ^ (4 : ℕ) := by
      exact_mod_cast lt_succ_gadgetSide_pow_four m
    have hm14 : (m : ℝ) ^ (1 / 4 : ℝ) ≤ (s : ℝ) + 1 := by
      calc (m : ℝ) ^ (1 / 4 : ℝ)
          ≤ (((s : ℝ) + 1) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) :=
              Real.rpow_le_rpow hm_pos.le hlt.le (by norm_num)
        _ = ((s : ℝ) + 1) ^ ((4 : ℝ) * (1 / 4 : ℝ)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
              norm_num
        _ = (s : ℝ) + 1 := by norm_num
    have hs_real : (4 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs4
    have hs_ge : (4 / 5 : ℝ) * (m : ℝ) ^ (1 / 4 : ℝ) ≤ (s : ℝ) := by linarith
    have hsq : ((4 / 5 : ℝ) * (m : ℝ) ^ (1 / 4 : ℝ)) ^ 2 ≤ ((s : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hs_ge 2
    have hhalf : ((m : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = (m : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]
      norm_num
    rw [mul_pow, hhalf] at hsq
    have : (gadgetAlpha m : ℝ) = (s : ℝ) ^ 2 := by
      rw [gadgetAlpha_eq_sq, Nat.cast_pow]
    rw [this]
    have hm12_pos : 0 ≤ (m : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg hm_pos.le _
    nlinarith
  -- Step 2: Obtain `(8 log m)`-periodic-free `Q` of size `gadgetAlpha m`.
  obtain ⟨Q, hQcard, hQpf⟩ := exists_periodicFree_subset (by omega : 2 ≤ m) (gadgetAlpha_sq_le m)
  refine ⟨Q, hQcard, fun Q' hQ'sub hQ'card L ↦ ?_⟩
  by_cases ht_ge : (m : ℝ) ^ (5 / 16 : ℝ) ≤ ((Q'.image L).card : ℝ)
  · exact Or.inl ht_ge
  push Not at ht_ge
  right
  have hQ'pf : IsPeriodicFree (8 * Real.log m) Q' := hQpf.subset hQ'sub
  let Lset := Q'.image L
  let t := Lset.card
  have ht_pos : 0 < t := by
    have hαpos : 0 < gadgetAlpha m := gadgetAlpha_pos (by omega : 1 ≤ m)
    have hQ'ne : Q'.Nonempty := Finset.card_pos.mp (by omega)
    exact (hQ'ne.image L).card_pos
  -- Partition `R` into `R_c` for `c ∈ Lset` and sort decreasingly by size.
  let Rpart : Fin m → Finset (Fin (2 * m)) := fun c ↦
    (Q'.filter fun q ↦ L q = c).image fun q ↦ matchingRight q c
  let Rall := Q'.image fun q ↦ matchingRight q (L q)
  have hRpart_sub (c : Fin m) : Rpart c ⊆ Rall := by
    intro r hr
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨hqQ', hLq⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_image.mpr ⟨q, hqQ', by rw [hLq]⟩
  have hRpart_card (c : Fin m) : (Rpart c).card = (Q'.filter fun q ↦ L q = c).card := by
    refine Finset.card_image_of_injective _ fun q₁ q₂ heq ↦ ?_
    have hv : (q₁.val + c.val) % m = (q₂.val + c.val) % m := by
      have := congrArg Fin.val heq
      simp only [val_matchingRight, add_right_inj] at this
      exact this
    exact (shiftMod_bijective c).1 (Fin.ext hv)
  have hsum_Rpart : ∑ c ∈ Lset, (Rpart c).card = Q'.card := by
    simp_rw [hRpart_card]
    exact (Finset.card_eq_sum_card_image L Q').symm
  -- Order `Lset` by decreasing `(Rpart c).card`.
  let sortedList : List (Fin m) :=
    Lset.toList.mergeSort (fun c₁ c₂ ↦ (Rpart c₂).card ≤ (Rpart c₁).card)
  have hperm : sortedList.Perm Lset.toList := List.mergeSort_perm _ _
  have hnodup : sortedList.Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList Lset)
  have hlen : sortedList.length = t := by
    rw [hperm.length_eq, Finset.length_toList]
  let cseq : Fin t → Fin m := fun i ↦ sortedList[i.val]'(by omega)
  have hcseq_inj : Function.Injective cseq := by
    intro i₁ i₂ heq
    have := (List.Nodup.getElem_inj_iff hnodup).mp heq
    exact Fin.ext this
  have hcseq_mem (i : Fin t) : cseq i ∈ Lset := by
    rw [← Finset.mem_toList, ← hperm.mem_iff]
    exact List.getElem_mem _
  have hcseq_antitone : Antitone (fun i : Fin t ↦ (Rpart (cseq i)).card) := by
    have hpair : sortedList.Pairwise (fun c₁ c₂ ↦ (Rpart c₂).card ≤ (Rpart c₁).card) := by
      have hp := List.pairwise_mergeSort
        (le := fun c₁ c₂ ↦ decide ((Rpart c₂).card ≤ (Rpart c₁).card))
        (by intro a b c hab hbc; simp only [decide_eq_true_eq] at hab hbc ⊢; omega)
        (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
        Lset.toList
      exact hp.imp (by intro a b h; simpa using h)
    intro i₁ i₂ hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · exact (List.pairwise_iff_getElem.mp hpair) i₁.val i₂.val (by omega) (by omega) hlt
  have hsum_cseq : ∑ i : Fin t, (Rpart (cseq i)).card = Q'.card := by
    rw [← hsum_Rpart]
    refine Finset.sum_bij (fun i _ ↦ cseq i) (fun i _ ↦ hcseq_mem i)
      (fun _ _ _ _ h ↦ hcseq_inj h) ?_ (fun _ _ ↦ rfl)
    intro c hc
    have hcm : c ∈ sortedList := hperm.mem_iff.mpr (Finset.mem_toList.mpr hc)
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hcm
    exact ⟨⟨idx, hlen ▸ hidx⟩, Finset.mem_univ _, rfl⟩
  -- Set `j₀ = ⌊m^{9/64}⌋` and split on whether `t ≤ j₀` or `j₀ < t`.
  let j₀ : ℕ := Nat.floor ((m : ℝ) ^ (9 / 64 : ℝ))
  have hj₀_ge_half : (1 / 2 : ℝ) * (m : ℝ) ^ (9 / 64 : ℝ) ≤ (j₀ : ℝ) := by
    have h1 := Nat.sub_one_lt_floor ((m : ℝ) ^ (9 / 64 : ℝ))
    linarith
  have hj₀_le : (j₀ : ℝ) ≤ (m : ℝ) ^ (9 / 64 : ℝ) :=
    Nat.floor_le (Real.rpow_nonneg hm_pos.le _)
  have ht_pos_R : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht_pos
  have hQ'_ge_real : (1 / 4 : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ) ≤ (Q'.card : ℝ) := by
    have : (gadgetAlpha m : ℝ) ≤ 2 * (Q'.card : ℝ) := by exact_mod_cast hQ'card
    linarith
  by_cases htj : t ≤ j₀
  · -- Case 1: `t ≤ j₀`. Then `|R| ≥ |Rpart (cseq 0)| ≥ |Q'| / t ≥ (1/4) m^{23/64} ≥ m^{5/16}`.
    have h0_ge : (Q'.card : ℝ) ≤ (t : ℝ) * ((Rpart (cseq ⟨0, ht_pos⟩)).card : ℝ) := by
      have hnat := antitone_prefix_sum_ge (show 1 ≤ t by omega) hcseq_antitone
      simp only [Fin.sum_univ_one, one_mul, hsum_cseq] at hnat
      exact_mod_cast hnat
    have hR_ge_0 : ((Rpart (cseq ⟨0, ht_pos⟩)).card : ℝ) ≤ (Rall.card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card (hRpart_sub _))
    have ht_le_pow : (t : ℝ) ≤ (m : ℝ) ^ (9 / 64 : ℝ) :=
      (Nat.cast_le.mpr htj).trans hj₀_le
    have hpow_split : (m : ℝ) ^ (1 / 2 : ℝ) =
        (m : ℝ) ^ (9 / 64 : ℝ) * (m : ℝ) ^ (5 / 16 : ℝ) * (m : ℝ) ^ (3 / 64 : ℝ) := by
      rw [← Real.rpow_add hm_pos, ← Real.rpow_add hm_pos]
      congr 1; norm_num
    have hRall_mul : (m : ℝ) ^ (9 / 64 : ℝ) * (m : ℝ) ^ (5 / 16 : ℝ) ≤
        (m : ℝ) ^ (9 / 64 : ℝ) * (Rall.card : ℝ) := by
      calc (m : ℝ) ^ (9 / 64 : ℝ) * (m : ℝ) ^ (5 / 16 : ℝ)
          = (1 / 4 : ℝ) * ((m : ℝ) ^ (9 / 64 : ℝ) * (m : ℝ) ^ (5 / 16 : ℝ) * 4) := by ring
        _ ≤ (1 / 4 : ℝ) * ((m : ℝ) ^ (9 / 64 : ℝ) * (m : ℝ) ^ (5 / 16 : ℝ) *
              (m : ℝ) ^ (3 / 64 : ℝ)) := by gcongr
        _ = (1 / 4 : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ) := by rw [← hpow_split]
        _ ≤ (Q'.card : ℝ) := hQ'_ge_real
        _ ≤ (t : ℝ) * ((Rpart (cseq ⟨0, ht_pos⟩)).card : ℝ) := h0_ge
        _ ≤ (m : ℝ) ^ (9 / 64 : ℝ) * (Rall.card : ℝ) := by gcongr
    exact le_of_mul_le_mul_left hRall_mul (Real.rpow_pos_of_pos hm_pos _)
  · -- Case 2: `j₀ < t`. Apply Bonferroni to the top `j₀` blocks.
    have hj_le_t : j₀ ≤ t := by omega
    let Rtop : Fin j₀ → Finset (Fin (2 * m)) := fun i ↦
      Rpart (cseq ⟨i.val, lt_of_lt_of_le i.isLt hj_le_t⟩)
    have hRtop_sub : Finset.univ.biUnion Rtop ⊆ Rall := by
      rw [Finset.biUnion_subset]
      intro i _
      exact hRpart_sub _
    have hbonf := card_biUnion_ge_sum_sub_inter j₀ Rtop
    have hbonfR :
        (∑ i : Fin j₀, ((Rtop i).card : ℝ)) -
          (∑ i : Fin j₀, ∑ k ∈ Finset.univ.filter (fun k : Fin j₀ ↦ i < k),
            ((Rtop i ∩ Rtop k).card : ℝ)) ≤ (Rall.card : ℝ) := by
      have h1 : ((Finset.univ.biUnion Rtop).card : ℝ) ≤ (Rall.card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card hRtop_sub)
      have h2 : (∑ i : Fin j₀, ((Rtop i).card : ℝ)) -
          (∑ i : Fin j₀, ∑ k ∈ Finset.univ.filter (fun k : Fin j₀ ↦ i < k),
            ((Rtop i ∩ Rtop k).card : ℝ)) ≤ ((Finset.univ.biUnion Rtop).card : ℝ) := by
        exact_mod_cast hbonf
      linarith
    -- Lower bound the sum of the top `j₀` sizes.
    have hprefix_nat := antitone_prefix_sum_ge hj_le_t hcseq_antitone
    rw [hsum_cseq] at hprefix_nat
    have hprefix_real : (j₀ : ℝ) * (Q'.card : ℝ) / (t : ℝ) ≤
        ∑ i : Fin j₀, ((Rtop i).card : ℝ) := by
      rw [div_le_iff₀ ht_pos_R]
      have : (j₀ : ℝ) * (Q'.card : ℝ) ≤ (t : ℝ) * ∑ i : Fin j₀, ((Rtop i).card : ℝ) := by
        exact_mod_cast hprefix_nat
      linarith
    have hmain_term : (1 / 8 : ℝ) * (m : ℝ) ^ (21 / 64 : ℝ) ≤
        ∑ i : Fin j₀, ((Rtop i).card : ℝ) := by
      have ht_pow : (t : ℝ) < (m : ℝ) ^ (5 / 16 : ℝ) := ht_ge
      have hdiv : (1 / 8 : ℝ) * (m : ℝ) ^ (21 / 64 : ℝ) ≤ (j₀ : ℝ) * (Q'.card : ℝ) / (t : ℝ) := by
        rw [le_div_iff₀ ht_pos_R]
        have hpow_eq : (m : ℝ) ^ (21 / 64 : ℝ) * (m : ℝ) ^ (5 / 16 : ℝ) =
            (m : ℝ) ^ (9 / 64 : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_add hm_pos, ← Real.rpow_add hm_pos]
          congr 1; norm_num
        calc (1 / 8 : ℝ) * (m : ℝ) ^ (21 / 64 : ℝ) * (t : ℝ)
            ≤ (1 / 8 : ℝ) * (m : ℝ) ^ (21 / 64 : ℝ) * (m : ℝ) ^ (5 / 16 : ℝ) := by gcongr
          _ = ((1 / 2 : ℝ) * (m : ℝ) ^ (9 / 64 : ℝ)) * ((1 / 4 : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ)) := by
              rw [mul_assoc, hpow_eq]; ring
          _ ≤ (j₀ : ℝ) * (Q'.card : ℝ) := by gcongr
      exact hdiv.trans hprefix_real
    -- Upper bound the pairwise intersection sum by `(8 log m) * j₀²`.
    have hinter_sum :
        (∑ i : Fin j₀, ∑ k ∈ Finset.univ.filter (fun k : Fin j₀ ↦ i < k),
            ((Rtop i ∩ Rtop k).card : ℝ)) ≤ (8 * Real.log m) * (j₀ : ℝ) ^ 2 := by
      have hterm : ∀ i : Fin j₀, ∀ k ∈ Finset.univ.filter (fun k : Fin j₀ ↦ i < k),
          ((Rtop i ∩ Rtop k).card : ℝ) ≤ 8 * Real.log m := by
        intro i k hk
        have hik : i < k := (Finset.mem_filter.mp hk).2
        have hne : cseq ⟨i.val, lt_of_lt_of_le i.isLt hj_le_t⟩ ≠
            cseq ⟨k.val, lt_of_lt_of_le k.isLt hj_le_t⟩ := fun h ↦ by
          have := congrArg Fin.val (hcseq_inj h)
          dsimp at this
          omega
        exact (card_inter_shifted_lt hQ'pf L hne).le
      have hlog_nn : 0 ≤ 8 * Real.log m :=
        mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m)))
      calc (∑ i : Fin j₀, ∑ k ∈ Finset.univ.filter (fun k : Fin j₀ ↦ i < k),
              ((Rtop i ∩ Rtop k).card : ℝ))
          ≤ ∑ i : Fin j₀, ∑ _k ∈ Finset.univ.filter (fun k : Fin j₀ ↦ i < k),
              (8 * Real.log m) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k hk ↦ hterm i k hk
        _ ≤ ∑ _i : Fin j₀, ∑ _k : Fin j₀, (8 * Real.log m) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
              hlog_nn
        _ = (8 * Real.log m) * (j₀ : ℝ) ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    -- Compare `(1/8) m^{21/64} - 8 log m · m^{18/64} ≥ m^{20/64} = m^{5/16}`.
    have hlog_bound : Real.log m ≤ 64 * (m : ℝ) ^ (1 / 64 : ℝ) := by
      have := Real.log_le_rpow_div hm_pos.le (by norm_num : (0 : ℝ) < 1 / 64)
      linarith
    have herror_le : (8 * Real.log m) * (j₀ : ℝ) ^ 2 ≤ (m : ℝ) ^ (5 / 16 : ℝ) := by
      have hj2 : (j₀ : ℝ) ^ 2 ≤ (m : ℝ) ^ (18 / 64 : ℝ) := by
        calc (j₀ : ℝ) ^ 2 ≤ ((m : ℝ) ^ (9 / 64 : ℝ)) ^ 2 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hj₀_le 2
          _ = (m : ℝ) ^ (18 / 64 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]; congr 1; norm_num
      have hpow_comb : (m : ℝ) ^ (1 / 64 : ℝ) * (m : ℝ) ^ (18 / 64 : ℝ) *
          (m : ℝ) ^ (1 / 64 : ℝ) = (m : ℝ) ^ (5 / 16 : ℝ) := by
        rw [← Real.rpow_add hm_pos, ← Real.rpow_add hm_pos]
        congr 1; norm_num
      calc (8 * Real.log m) * (j₀ : ℝ) ^ 2
          ≤ (8 * (64 * (m : ℝ) ^ (1 / 64 : ℝ))) * (m : ℝ) ^ (18 / 64 : ℝ) := by
              have hlog_nn : 0 ≤ Real.log m :=
                Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
              gcongr
        _ = 512 * ((m : ℝ) ^ (1 / 64 : ℝ) * (m : ℝ) ^ (18 / 64 : ℝ)) := by ring
        _ ≤ (m : ℝ) ^ (1 / 64 : ℝ) * ((m : ℝ) ^ (1 / 64 : ℝ) * (m : ℝ) ^ (18 / 64 : ℝ)) := by
              gcongr
        _ = (m : ℝ) ^ (5 / 16 : ℝ) := by
              rw [← hpow_comb]; ring
    have hmain_ge_two : 2 * (m : ℝ) ^ (5 / 16 : ℝ) ≤ (1 / 8 : ℝ) * (m : ℝ) ^ (21 / 64 : ℝ) := by
      have hpow_eq : (m : ℝ) ^ (21 / 64 : ℝ) = (m : ℝ) ^ (5 / 16 : ℝ) * (m : ℝ) ^ (1 / 64 : ℝ) := by
        rw [← Real.rpow_add hm_pos]; congr 1; norm_num
      rw [hpow_eq]
      have hpos516 : 0 ≤ (m : ℝ) ^ (5 / 16 : ℝ) := Real.rpow_nonneg hm_pos.le _
      nlinarith
    linarith

/-- **Lemma `\ref{bipartite}`** (`Proof.tex` lines 90–97, 245–252): uniform-constant form valid
for every `m ≥ 1`. There exists a universal constant `c > 0` such that for every `m ≥ 1`, there
exists `Q ⊆ [m]` of size `α = gadgetAlpha m` such that for any `Q' ⊆ Q` with `|Q'| ≥ α / 2` and
any `L : Fin m → Fin m`, either `|L(Q')| ≥ c * m^{5/16}` or
`|{ m + ((L(q) + q) mod m) | q ∈ Q' }| ≥ c * m^{5/16}`. -/
theorem lemma_bipartite :
    ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, 1 ≤ m →
      ∃ Q : Finset (Fin m), Q.card = gadgetAlpha m ∧
        ∀ Q' : Finset (Fin m), Q' ⊆ Q → gadgetAlpha m ≤ 2 * Q'.card →
          ∀ L : Fin m → Fin m,
            c * (m : ℝ) ^ (5 / 16 : ℝ) ≤ ((Q'.image L).card : ℝ) ∨
              c * (m : ℝ) ^ (5 / 16 : ℝ) ≤ ((Q'.image fun q ↦ matchingRight q (L q)).card : ℝ) := by
  obtain ⟨m₀, hm₀16, hlarge⟩ := exists_bipartite_expanding_subset_large
  have hm₀_pos : (0 : ℝ) < (m₀ : ℝ) := by exact_mod_cast (by omega : 0 < m₀)
  let c : ℝ := min 1 ((m₀ : ℝ) ^ (-(5 / 16 : ℝ)))
  have hc_pos : 0 < c := lt_min zero_lt_one (Real.rpow_pos_of_pos hm₀_pos _)
  refine ⟨c, hc_pos, fun m hm ↦ ?_⟩
  by_cases hge : m₀ ≤ m
  · obtain ⟨Q, hQcard, hQexp⟩ := hlarge m hge
    refine ⟨Q, hQcard, fun Q' hQ'sub hQ'card L ↦ ?_⟩
    have hc1 : c ≤ 1 := min_le_left _ _
    have hm_nn : 0 ≤ (m : ℝ) ^ (5 / 16 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg m) _
    rcases hQexp Q' hQ'sub hQ'card L with hL | hR
    · exact Or.inl (by nlinarith)
    · exact Or.inr (by nlinarith)
  · -- Small `1 ≤ m < m₀`: `Q'` is nonempty, so `|L(Q')| ≥ 1 ≥ c * m^{5/16}`.
    obtain ⟨Q, -, hQcard⟩ := Finset.exists_subset_card_eq
      (s := (Finset.univ : Finset (Fin m))) (by simpa using gadgetAlpha_le m)
    refine ⟨Q, hQcard, fun Q' _ hQ'card L ↦ Or.inl ?_⟩
    have hαpos : 0 < gadgetAlpha m := gadgetAlpha_pos hm
    have hQ'ne : Q'.Nonempty := Finset.card_pos.mp (by omega)
    have h1 : (1 : ℝ) ≤ ((Q'.image L).card : ℝ) := by
      exact_mod_cast (hQ'ne.image L).card_pos
    have hm_le : (m : ℝ) ^ (5 / 16 : ℝ) ≤ (m₀ : ℝ) ^ (5 / 16 : ℝ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg m) (by exact_mod_cast (by omega : m ≤ m₀)) (by norm_num)
    have hcm : c * (m : ℝ) ^ (5 / 16 : ℝ) ≤ 1 := by
      calc c * (m : ℝ) ^ (5 / 16 : ℝ)
          ≤ (m₀ : ℝ) ^ (-(5 / 16 : ℝ)) * (m₀ : ℝ) ^ (5 / 16 : ℝ) := by
              have hc2 : c ≤ (m₀ : ℝ) ^ (-(5 / 16 : ℝ)) := min_le_right _ _
              have hnn : 0 ≤ (m : ℝ) ^ (5 / 16 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg m) _
              gcongr
        _ = (m₀ : ℝ) ^ (0 : ℝ) := by rw [← Real.rpow_add hm₀_pos]; ring_nf
        _ = 1 := Real.rpow_zero _
    exact hcm.trans h1

end Papers.arxiv_2506_16804
