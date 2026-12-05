module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Feldman, Simon Mauras, Divyarthi
   Mohan, Rebecca Reiffenhäuser, "Online Combinatorial Allocation with Interdependent Values",
   arXiv:2507.23500, https://arxiv.org/abs/2507.23500, DOI:
   https://doi.org/10.1145/3736252.3742518. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_23500.AlphaSum
public import Papers.arxiv_2507_23500.Defs
public import Papers.arxiv_2507_23500.PermutationProb
public import Papers.arxiv_2507_23500.RandomSampling
public import Papers.arxiv_2507_23500.SecretaryAlgorithms
public import Papers.arxiv_2507_23500.TruthfulMechanism

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Case-2 Refutations of Theorems 3 and 4 and Joint Non-Vacuity Witnesses

This module proves the **Case-2 Refutations** of **Theorem 3** (`thm:secretary-e-rei19`,
`main.tex`, lines 582–596) and **Theorem 4** (`thm:secretary-truthful`, lines 673–675) of Feldman,
Mauras, Mohan, and Reiffenhäuser, *Online Combinatorial Allocation with Interdependent Values*
(`arXiv:2507.23500`), via the tie-breaking-independent `3n`-item Blocker bipartite matching family,
together with concrete non-degenerate joint non-vacuity witnesses for all sound headline results.

## Main definitions

* `Papers.arxiv_2507_23500.blockerEdgeWeight`, `blockerVal`, `blockerInstance`: `3n`-item
  Blocker bipartite matching family (`n ≥ 3`, `B ≥ 7n`).

## Main results

* `Papers.arxiv_2507_23500.blocker_twoPhase_expected_welfare_le`: unified upper bound
  `E[ALG] ≤ 4 n^2 + (B + n) / (k₂ + 1)` for every valid optimal-matching oracle.
* `Papers.arxiv_2507_23500.disproof_thm_secretary_e_rei19` and
  `Papers.arxiv_2507_23500.disproof_rei19_no_const_approx`: refutations of literal Theorem 3.
* `Papers.arxiv_2507_23500.disproof_thm_secretary_truthful` and
  `Papers.arxiv_2507_23500.disproof_alg4_no_const_approx`: refutations of literal Theorem 4.
* `Papers.arxiv_2507_23500.nonvacuity_section3_and_4` and
  `Papers.arxiv_2507_23500.nonvacuity_framework`: non-degenerate joint non-vacuity witnesses.
-/

public section

namespace Papers.arxiv_2507_23500

open Finset
open Cslib.GameTheory.CombinatorialAuction

section BlockerCounterexample

/-- Edge weight matrix of the `3n`-item Blocker bipartite matching instance (`n ≥ 3`, `B ≥ 7n`):
- Agents `0, ..., n - 2` are *blockers*: weight `B + b` on big item `0`, `4n` on private tiny item
  `b + 1`, `1` on every dummy item `d ≥ n`, and `0` elsewhere.
- Agent `n - 1` is the sole *other* agent: weight `B - 2n` on big item `0`, `1` on every dummy
  item `d ≥ n`, and `0` elsewhere. -/
@[expose] def blockerEdgeWeight (n : ℕ) (B : ℝ) (i : Fin n) (j : Fin (3 * n)) : ℝ :=
  if i.1 < n - 1 then
    if j.1 = 0 then B + (i.1 : ℝ)
    else if j.1 = i.1 + 1 then 4 * (n : ℝ)
    else if n ≤ j.1 then 1
    else 0
  else
    if j.1 = 0 then B - 2 * (n : ℝ)
    else if n ≤ j.1 then 1
    else 0

theorem blockerEdgeWeight_nonneg {n : ℕ} {B : ℝ} (hB : 7 * (n : ℝ) ≤ B)
    (i : Fin n) (j : Fin (3 * n)) : 0 ≤ blockerEdgeWeight n B i j := by
  unfold blockerEdgeWeight
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hi : (0 : ℝ) ≤ (i.1 : ℝ) := Nat.cast_nonneg i.1
  split_ifs <;> linarith

/-- Unit-demand valuation induced by `blockerEdgeWeight n B`, constant over signals. -/
@[expose] def blockerVal (n : ℕ) (B : ℝ) (i : Fin n) (X : Finset (Fin (3 * n)))
    (_s : Fin n → ℝ) : ℝ :=
  unitDemandValuation (blockerEdgeWeight n B i) X

/-- `InterdependentInstance` packaging the `3n`-item Blocker gadget (constant over signals, hence
trivially monotone, separable, subadditive/XOS over signals, and unit-demand over items). -/
def blockerInstance (n : ℕ) (B : ℝ) (hB : 7 * (n : ℝ) ≤ B) :
    InterdependentInstance (Fin n) (Fin (3 * n)) where
  val := blockerVal n B
  signal := fun _ => 1
  signal_nonneg := fun _ => by norm_num
  val_nonneg := fun i X _ _ => unitDemandValuation_nonneg _ X
  val_mono_bundle := fun i _ _ X Y hXY => by
    rcases X.eq_empty_or_nonempty with rfl | hX
    · simp [blockerVal, unitDemandValuation_nonneg]
    · obtain ⟨j, hj, hjeq⟩ :=
        exists_mem_unitDemandValuation_eq (blockerEdgeWeight_nonneg hB i) hX
      change unitDemandValuation (blockerEdgeWeight n B i) X ≤
        unitDemandValuation (blockerEdgeWeight n B i) Y
      rw [hjeq]
      exact le_unitDemandValuation _ (hXY hj)
  val_mono_signal := fun _ _ _ _ _ _ => le_rfl

theorem blockerInstance_unitDemand {n : ℕ} {B : ℝ} (hB : 7 * (n : ℝ) ≤ B)
    (i : Fin n) (s : Fin n → ℝ) :
    IsUnitDemand (fun X => (blockerInstance n B hB).val i X s) :=
  ⟨blockerEdgeWeight n B i, blockerEdgeWeight_nonneg hB i, fun _ => rfl⟩

theorem blockerInstance_subadditive {n : ℕ} {B : ℝ} (hB : 7 * (n : ℝ) ≤ B)
    (i : Fin n) (X : Finset (Fin (3 * n))) :
    IsSubadditiveOverSignals ((blockerInstance n B hB).val i X) := by
  intro _ _ _
  have hnn : 0 ≤ unitDemandValuation (blockerEdgeWeight n B i) X :=
    unitDemandValuation_nonneg _ X
  change unitDemandValuation (blockerEdgeWeight n B i) X ≤
    unitDemandValuation (blockerEdgeWeight n B i) X +
      unitDemandValuation (blockerEdgeWeight n B i) X
  linarith

theorem blockerInstance_separable {n : ℕ} {B : ℝ} (hB : 7 * (n : ℝ) ≤ B) (i : Fin n) :
    IsSeparableOverSignals i ((blockerInstance n B hB).val i) :=
  ⟨fun X _ => unitDemandValuation (blockerEdgeWeight n B i) X,
   fun _ _ => 0,
   fun X _ _ => unitDemandValuation_nonneg _ X,
   fun _ _ _ => le_rfl,
   fun _ _ _ _ => rfl,
   fun X _ _ => by simp [blockerInstance, blockerVal]⟩

/-- Lower bound `OPT ≥ B` for the Blocker instance (`n ≥ 3`, `B ≥ 7n`): assign big item `0` to
agent `n - 1` (value `B - 2n`) and each blocker `b` its private tiny item `b + 1` (value `4n`). -/
theorem blockerInstance_opt_ge {n : ℕ} (hn : 3 ≤ n) {B : ℝ} (hB : 7 * (n : ℝ) ≤ B) :
    B ≤ (blockerInstance n B hB).opt := by
  let a : Allocation (Fin n) (Fin (3 * n)) :=
    { bundle := fun i =>
        if h : i.1 < n - 1 then {(⟨i.1 + 1, by omega⟩ : Fin (3 * n))}
        else {(⟨0, by omega⟩ : Fin (3 * n))}
      disjoint := by
        intro i₁ i₂ hne
        dsimp only [Function.onFun]
        by_cases h1 : i₁.1 < n - 1 <;> by_cases h2 : i₂.1 < n - 1
        · simp only [h1, h2, ↓reduceDIte, Finset.disjoint_singleton]
          intro heq
          apply hne
          exact Fin.ext (by have hval : i₁.1 + 1 = i₂.1 + 1 := congrArg Fin.val heq; omega)
        · simp only [h1, h2, ↓reduceDIte, Finset.disjoint_singleton]
          intro heq
          have hval : i₁.1 + 1 = 0 := congrArg Fin.val heq
          omega
        · simp only [h1, h2, ↓reduceDIte, Finset.disjoint_singleton]
          intro heq
          have hval : 0 = i₂.1 + 1 := congrArg Fin.val heq
          omega
        · exact (hne (Fin.ext (by omega))).elim }
  have hfeas : IsFeasibleOn Finset.univ Finset.univ a :=
    ⟨fun _ _ => Finset.subset_univ _, fun _ h => (h (Finset.mem_univ _)).elim⟩
  let other : Fin n := ⟨n - 1, by omega⟩
  have hw : welfareOn Finset.univ (fun i X => (blockerInstance n B hB).val i X
      (blockerInstance n B hB).signal) a =
      (B - 2 * (n : ℝ)) + ((n - 1 : ℕ) : ℝ) * (4 * (n : ℝ)) := by
    rw [welfareOn_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ other)]
    have hother : (blockerInstance n B hB).val other (a.bundle other)
        (blockerInstance n B hB).signal = B - 2 * (n : ℝ) := by
      have hnot : ¬ (other.1 < n - 1) := by dsimp only [other]; omega
      simp only [blockerInstance, blockerVal, a, hnot, ↓reduceDIte, unitDemandValuation_singleton]
      have hw0 : blockerEdgeWeight n B other ⟨0, by omega⟩ = B - 2 * (n : ℝ) := by
        simp [blockerEdgeWeight, hnot]
      rw [hw0, max_eq_left (by linarith)]
    have hblock : ∑ i ∈ Finset.univ.erase other,
        (blockerInstance n B hB).val i (a.bundle i) (blockerInstance n B hB).signal =
        ((n - 1 : ℕ) : ℝ) * (4 * (n : ℝ)) := by
      have hterm : ∀ i ∈ Finset.univ.erase other,
          (blockerInstance n B hB).val i (a.bundle i) (blockerInstance n B hB).signal =
            4 * (n : ℝ) := by
        intro i hi
        have hne : i ≠ other := (Finset.mem_erase.1 hi).1
        have hlt : i.1 < n - 1 := by
          have : i.1 ≠ n - 1 := fun h => hne (Fin.ext h)
          omega
        simp only [blockerInstance, blockerVal, a, hlt, ↓reduceDIte, unitDemandValuation_singleton]
        have hwi : blockerEdgeWeight n B i ⟨i.1 + 1, by omega⟩ = 4 * (n : ℝ) := by
          simp [blockerEdgeWeight, hlt]
        rw [hwi, max_eq_left (by positivity)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ other), Finset.card_fin, nsmul_eq_mul]
    rw [hother, hblock]
  have hge : B ≤ (B - 2 * (n : ℝ)) + ((n - 1 : ℕ) : ℝ) * (4 * (n : ℝ)) := by
    have hnm1 : (2 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n - 1)
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  rw [InterdependentInstance.opt_eq]
  exact hge.trans (hw ▸ welfareOn_le_optWelfare hfeas)

private theorem blocker_singleton_val {n : ℕ} {B : ℝ} (hB : 7 * (n : ℝ) ≤ B)
    (i : Fin n) (j : Fin (3 * n)) :
    unitDemandValuation (blockerEdgeWeight n B i) {j} = blockerEdgeWeight n B i j := by
  rw [unitDemandValuation_singleton, max_eq_left (blockerEdgeWeight_nonneg hB i j)]

/-- Helper: modify a matching `a` on `(A, J)` by reassigning a single agent `u ∈ A` to a free
item `j ∈ J` (i.e. `j ∉ a.bundle v` for all `v ≠ u`). -/
private def reassignOne {n m : ℕ} (a : Allocation (Fin n) (Fin m)) (u : Fin n) (j : Fin m)
    (hfree : ∀ v, v ≠ u → j ∉ a.bundle v) : Allocation (Fin n) (Fin m) where
  bundle := fun v => if v = u then {j} else a.bundle v
  disjoint := by
    intro v₁ v₂ hne
    dsimp only [Function.onFun]
    split_ifs with h1 h2
    · exact (hne (h1.trans h2.symm)).elim
    · exact Finset.disjoint_singleton_left.2 (hfree v₂ h2)
    · exact Finset.disjoint_singleton_right.2 (hfree v₁ h1)
    · exact a.disjoint hne

private theorem reassignOne_matching {n m : ℕ} {A : Finset (Fin n)} {J : Finset (Fin m)}
    {a : Allocation (Fin n) (Fin m)} (ha : IsMatchingOn A J a)
    {u : Fin n} (hu : u ∈ A) {j : Fin m} (hj : j ∈ J)
    (hfree : ∀ v, v ≠ u → j ∉ a.bundle v) :
    IsMatchingOn A J (reassignOne a u j hfree) := by
  refine ⟨⟨fun v hv => ?_, fun v hv => ?_⟩, fun v => ?_⟩
  · dsimp only [reassignOne]
    split_ifs
    · exact Finset.singleton_subset_iff.2 hj
    · exact ha.1.1 v hv
  · dsimp only [reassignOne]
    have hne : v ≠ u := fun h => hv (h ▸ hu)
    simp only [hne, ↓reduceIte]
    exact ha.1.2 v hv
  · dsimp only [reassignOne]
    split_ifs
    · simp
    · exact ha.2 v

/-- Helper: modify a matching `a` on `(A, J)` by reassigning two distinct agents `u, v ∈ A` to
bundles `Bu, Bv ⊆ J` of size `≤ 1` that are disjoint from each other and from all `a.bundle x`
(`x ≠ u, v`). -/
private def reassignTwo {n m : ℕ} (a : Allocation (Fin n) (Fin m))
    (u v : Fin n) (huv : u ≠ v) (Bu Bv : Finset (Fin m))
    (hdisj_uv : Disjoint Bu Bv)
    (hfree_u : ∀ x, x ≠ u → x ≠ v → Disjoint Bu (a.bundle x))
    (hfree_v : ∀ x, x ≠ u → x ≠ v → Disjoint Bv (a.bundle x)) :
    Allocation (Fin n) (Fin m) where
  bundle := fun x => if x = u then Bu else if x = v then Bv else a.bundle x
  disjoint := by
    intro x₁ x₂ hne
    dsimp only [Function.onFun]
    by_cases h1u : x₁ = u <;> by_cases h2u : x₂ = u
    · exact (hne (h1u.trans h2u.symm)).elim
    · by_cases h2v : x₂ = v
      · simp only [h1u, h2v, huv.symm, ↓reduceIte]; exact hdisj_uv
      · simp only [h1u, h2u, h2v, ↓reduceIte]; exact hfree_u x₂ h2u h2v
    · by_cases h1v : x₁ = v
      · simp only [h2u, h1v, huv.symm, ↓reduceIte]; exact hdisj_uv.symm
      · simp only [h1u, h2u, h1v, ↓reduceIte]; exact (hfree_u x₁ h1u h1v).symm
    · by_cases h1v : x₁ = v <;> by_cases h2v : x₂ = v
      · exact (hne (h1v.trans h2v.symm)).elim
      · simp only [h2u, h1v, h2v, huv.symm, ↓reduceIte]; exact hfree_v x₂ h2u h2v
      · simp only [h1u, h1v, h2v, huv.symm, ↓reduceIte]; exact (hfree_v x₁ h1u h1v).symm
      · simp only [h1u, h2u, h1v, h2v, ↓reduceIte]; exact a.disjoint hne

private theorem reassignTwo_matching {n m : ℕ} {A : Finset (Fin n)} {J : Finset (Fin m)}
    {a : Allocation (Fin n) (Fin m)} (ha : IsMatchingOn A J a)
    {u v : Fin n} (hu : u ∈ A) (hv : v ∈ A) (huv : u ≠ v)
    {Bu Bv : Finset (Fin m)} (hBuJ : Bu ⊆ J) (hBvJ : Bv ⊆ J)
    (hBuC : Bu.card ≤ 1) (hBvC : Bv.card ≤ 1)
    (hdisj_uv : Disjoint Bu Bv)
    (hfree_u : ∀ x, x ≠ u → x ≠ v → Disjoint Bu (a.bundle x))
    (hfree_v : ∀ x, x ≠ u → x ≠ v → Disjoint Bv (a.bundle x)) :
    IsMatchingOn A J (reassignTwo a u v huv Bu Bv hdisj_uv hfree_u hfree_v) := by
  refine ⟨⟨fun x hx => ?_, fun x hx => ?_⟩, fun x => ?_⟩
  · dsimp only [reassignTwo]
    split_ifs
    · exact hBuJ
    · exact hBvJ
    · exact ha.1.1 x hx
  · dsimp only [reassignTwo]
    have hxu : x ≠ u := fun h => hx (h ▸ hu)
    have hxv : x ≠ v := fun h => hx (h ▸ hv)
    simp only [hxu, hxv, ↓reduceIte]
    exact ha.1.2 x hx
  · dsimp only [reassignTwo]
    split_ifs
    · exact hBuC
    · exact hBvC
    · exact ha.2 x

private theorem welfareOn_reassignTwo {n m : ℕ} {A : Finset (Fin n)}
    (w : Fin n → Finset (Fin m) → ℝ) (a : Allocation (Fin n) (Fin m))
    {u v : Fin n} (hu : u ∈ A) (hv : v ∈ A) (huv : u ≠ v)
    (Bu Bv : Finset (Fin m))
    (hdisj_uv : Disjoint Bu Bv)
    (hfree_u : ∀ x, x ≠ u → x ≠ v → Disjoint Bu (a.bundle x))
    (hfree_v : ∀ x, x ≠ u → x ≠ v → Disjoint Bv (a.bundle x)) :
    welfareOn A w (reassignTwo a u v huv Bu Bv hdisj_uv hfree_u hfree_v) - welfareOn A w a =
      (w u Bu + w v Bv) - (w u (a.bundle u) + w v (a.bundle v)) := by
  have hv_er : v ∈ A.erase u := Finset.mem_erase.2 ⟨huv.symm, hv⟩
  have hrest : ∑ x ∈ (A.erase u).erase v,
      w x ((reassignTwo a u v huv Bu Bv hdisj_uv hfree_u hfree_v).bundle x) =
      ∑ x ∈ (A.erase u).erase v, w x (a.bundle x) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    have hxv : x ≠ v := (Finset.mem_erase.1 hx).1
    have hxu : x ≠ u := (Finset.mem_erase.1 (Finset.mem_erase.1 hx).2).1
    simp [reassignTwo, hxu, hxv]
  have h1 : welfareOn A w (reassignTwo a u v huv Bu Bv hdisj_uv hfree_u hfree_v) =
      w u Bu + w v Bv + ∑ x ∈ (A.erase u).erase v,
        w x ((reassignTwo a u v huv Bu Bv hdisj_uv hfree_u hfree_v).bundle x) := by
    rw [welfareOn_eq_sum, ← Finset.add_sum_erase _ _ hu, ← Finset.add_sum_erase _ _ hv_er]
    simp [reassignTwo, huv.symm, add_assoc]
  have h2 : welfareOn A w a =
      w u (a.bundle u) + w v (a.bundle v) + ∑ x ∈ (A.erase u).erase v, w x (a.bundle x) := by
    rw [welfareOn_eq_sum, ← Finset.add_sum_erase _ _ hu, ← Finset.add_sum_erase _ _ hv_er,
      add_assoc]
  linarith

/-- Existence of a free dummy item `d ∈ J` (`n ≤ d.1`) whenever fewer than `n` items have been
removed from `Fin (3 * n)` and `a` is a matching on `(A, J)`. -/
private theorem exists_free_dummy_item {n : ℕ} {A : Finset (Fin n)} {J : Finset (Fin (3 * n))}
    {a : Allocation (Fin n) (Fin (3 * n))} (ha : IsMatchingOn A J a)
    (hrem : (Finset.univ \ J).card < n) :
    ∃ d ∈ J, n ≤ d.1 ∧ ∀ v : Fin n, d ∉ a.bundle v := by
  let D : Finset (Fin (3 * n)) := Finset.univ.filter fun j => n ≤ j.1
  let U : Finset (Fin (3 * n)) := A.biUnion a.bundle
  have hD_card : D.card = 2 * n := by
    let e : Fin (2 * n) ↪ Fin (3 * n) :=
      ⟨fun r => ⟨n + r.1, by omega⟩,
        fun x y h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))⟩
    have hD_eq : D = Finset.univ.map e := by
      ext j
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, e]
      constructor
      · intro hj; exact ⟨⟨j.1 - n, by omega⟩, Fin.ext (Nat.add_sub_of_le hj)⟩
      · rintro ⟨r, rfl⟩; exact Nat.le_add_right n r.1
    rw [hD_eq, Finset.card_map, Finset.card_fin]
  have hU_card : U.card ≤ n := by
    calc
      U.card ≤ ∑ i ∈ A, (a.bundle i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ A, 1 := Finset.sum_le_sum fun i _ => ha.2 i
      _ = A.card := by simp
      _ ≤ n := (Finset.card_le_univ A).trans_eq (Fintype.card_fin n)
  have hbad_card : ((Finset.univ \ J) ∪ U).card < D.card := by
    calc
      ((Finset.univ \ J) ∪ U).card ≤ (Finset.univ \ J).card + U.card := Finset.card_union_le _ _
      _ < n + n := by omega
      _ = D.card := by omega
  have hcard_pos : 0 < (D \ ((Finset.univ \ J) ∪ U)).card := by
    have h1 := Finset.card_sdiff_add_card_inter D ((Finset.univ \ J) ∪ U)
    have h2 := Finset.card_le_card
      (Finset.inter_subset_right (s₁ := D) (s₂ := (Finset.univ \ J) ∪ U))
    omega
  have hne : (D \ ((Finset.univ \ J) ∪ U)).Nonempty := Finset.card_pos.1 hcard_pos
  obtain ⟨d, hd⟩ := hne
  rw [Finset.mem_sdiff, Finset.mem_union] at hd
  have hdD : n ≤ d.1 := (Finset.mem_filter.1 hd.1).2
  have hdJ : d ∈ J := by
    by_contra hnot
    exact hd.2 (Or.inl (Finset.mem_sdiff.2 ⟨Finset.mem_univ d, hnot⟩))
  have hdU : ∀ v : Fin n, d ∉ a.bundle v := by
    intro v hv
    by_cases hvA : v ∈ A
    · exact hd.2 (Or.inr (Finset.mem_biUnion.2 ⟨v, hvA, hv⟩))
    · rw [ha.1.2 v hvA] at hv
      exact Finset.notMem_empty d hv
  exact ⟨d, hdJ, hdD, hdU⟩

/-- In any optimal matching `a` on `(A, w, J)` with `< n` removed items, every agent `i ∈ A` gets
utility at least `1`, and therefore no agent `i ≠ b` ever receives blocker `b`'s tiny item
`⟨b.1 + 1, _⟩`. -/
private theorem blocker_opt_agent_ge_one {n : ℕ} {B : ℝ} (hB : 7 * (n : ℝ) ≤ B)
    {A : Finset (Fin n)} {J : Finset (Fin (3 * n))} {a : Allocation (Fin n) (Fin (3 * n))}
    (ha : IsOptimalMatching A (fun i X => blockerVal n B i X (fun _ => 1)) J a)
    (hrem : (Finset.univ \ J).card < n) {i : Fin n} (hi : i ∈ A) :
    1 ≤ unitDemandValuation (blockerEdgeWeight n B i) (a.bundle i) := by
  by_contra hlt
  push Not at hlt
  obtain ⟨d, hdJ, hdn, hfree⟩ := exists_free_dummy_item ha.1 hrem
  let a' := reassignOne a i d (fun v _ => hfree v)
  have ha' : IsMatchingOn A J a' := reassignOne_matching ha.1 hi hdJ (fun v _ => hfree v)
  have hwd : unitDemandValuation (blockerEdgeWeight n B i) {d} = 1 := by
    rw [blocker_singleton_val hB]
    have hi_lt : i.1 < n := i.2
    have hd0 : d.1 ≠ 0 := by omega
    unfold blockerEdgeWeight
    by_cases hi_blk : i.1 < n - 1
    · have hdi : d.1 ≠ i.1 + 1 := by omega
      simp [hi_blk, hd0, hdi, hdn]
    · simp [hi_blk, hd0, hdn]
  have hdiff : welfareOn A (fun x X => blockerVal n B x X (fun _ => 1)) a' -
      welfareOn A (fun x X => blockerVal n B x X (fun _ => 1)) a =
      1 - unitDemandValuation (blockerEdgeWeight n B i) (a.bundle i) := by
    rw [welfareOn_eq_sum, welfareOn_eq_sum, ← Finset.add_sum_erase _ _ hi,
      ← Finset.add_sum_erase _ _ hi]
    have hrest : ∑ x ∈ A.erase i, blockerVal n B x (a'.bundle x) (fun _ => 1) =
        ∑ x ∈ A.erase i, blockerVal n B x (a.bundle x) (fun _ => 1) :=
      Finset.sum_congr rfl fun x hx => by simp [a', reassignOne, (Finset.mem_erase.1 hx).1]
    have hi' : blockerVal n B i (a'.bundle i) (fun _ => 1) = 1 := by
      simp [a', reassignOne, blockerVal, hwd]
    rw [hrest, hi']
    change 1 + _ - (unitDemandValuation (blockerEdgeWeight n B i) (a.bundle i) + _) = _
    ring
  have hle := ha.2 a' ha'
  linarith

private theorem blocker_tiny_not_held_by_other {n : ℕ} {B : ℝ} (hB : 7 * (n : ℝ) ≤ B)
    {A : Finset (Fin n)} {J : Finset (Fin (3 * n))} {a : Allocation (Fin n) (Fin (3 * n))}
    (ha : IsOptimalMatching A (fun i X => blockerVal n B i X (fun _ => 1)) J a)
    (hrem : (Finset.univ \ J).card < n)
    {b : Fin n} (hb : b.1 < n - 1) {v : Fin n} (hvb : v ≠ b) :
    (⟨b.1 + 1, by omega⟩ : Fin (3 * n)) ∉ a.bundle v := by
  intro hmem
  by_cases hvA : v ∈ A
  · have hsing : a.bundle v = {⟨b.1 + 1, by omega⟩} := by
      have hcard1 : (a.bundle v).card = 1 :=
        le_antisymm (ha.1.2 v) (Finset.one_le_card.2 ⟨_, hmem⟩)
      obtain ⟨x, hx⟩ := Finset.card_eq_one.1 hcard1
      rw [hx] at hmem ⊢
      rw [Finset.mem_singleton.1 hmem]
    have hval0 : unitDemandValuation (blockerEdgeWeight n B v) (a.bundle v) = 0 := by
      rw [hsing, blocker_singleton_val hB]
      have hne0 : (b.1 + 1) ≠ 0 := by omega
      have hnev : (b.1 + 1) ≠ v.1 + 1 := fun h => hvb (Fin.ext (by omega))
      have hlt : ¬ (n ≤ b.1 + 1) := by omega
      unfold blockerEdgeWeight
      split_ifs <;> simp_all
    have hge1 := blocker_opt_agent_ge_one hB ha hrem hvA
    linarith
  · rw [ha.1.1.2 v hvA] at hmem
    exact Finset.notMem_empty _ hmem

/-- Upper bounds on an agent's matched value in the Blocker instance. -/
private theorem blocker_val_le_4n_of_not_big {n : ℕ} {B : ℝ} (hB : 7 * (n : ℝ) ≤ B)
    {i : Fin n} {X : Finset (Fin (3 * n))} (hX : X.card ≤ 1)
    (h0 : (⟨0, by have := i.2; omega⟩ : Fin (3 * n)) ∉ X) :
    unitDemandValuation (blockerEdgeWeight n B i) X ≤ 4 * (n : ℝ) := by
  rcases X.eq_empty_or_nonempty with rfl | hne
  · simp
  · obtain ⟨j, rfl⟩ := Finset.card_eq_one.1 (le_antisymm hX (Finset.one_le_card.2 hne))
    rw [blocker_singleton_val hB]
    have hj0 : j.1 ≠ 0 := fun h => h0 (Finset.mem_singleton.2 (Fin.ext h.symm))
    unfold blockerEdgeWeight
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hn1 : (1 : ℝ) ≤ 4 * (n : ℝ) := by
      have : 1 ≤ n := by have := i.2; omega
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
      linarith
    split_ifs <;> linarith

private theorem blocker_val_le_one_of_not_big_not_tiny {n : ℕ} {B : ℝ} (hB : 7 * (n : ℝ) ≤ B)
    {i : Fin n} {X : Finset (Fin (3 * n))} (hX : X.card ≤ 1)
    (h0 : (⟨0, by have := i.2; omega⟩ : Fin (3 * n)) ∉ X)
    (htiny : i.1 < n - 1 → (⟨i.1 + 1, by have := i.2; omega⟩ : Fin (3 * n)) ∉ X) :
    unitDemandValuation (blockerEdgeWeight n B i) X ≤ 1 := by
  rcases X.eq_empty_or_nonempty with rfl | hne
  · simp
  · obtain ⟨j, rfl⟩ := Finset.card_eq_one.1 (le_antisymm hX (Finset.one_le_card.2 hne))
    rw [blocker_singleton_val hB]
    have hj0 : j.1 ≠ 0 := fun h => h0 (Finset.mem_singleton.2 (Fin.ext h.symm))
    unfold blockerEdgeWeight
    by_cases hi : i.1 < n - 1
    · have hji : j.1 ≠ i.1 + 1 := fun h =>
        htiny hi (Finset.mem_singleton.2 (Fin.ext h.symm))
      simp only [hi, hj0, hji, ↓reduceIte]
      split_ifs <;> norm_num
    · simp only [hi, hj0, ↓reduceIte]
      split_ifs <;> norm_num

private theorem blocker_val_le_B_add_n {n : ℕ} (hn : 3 ≤ n) {B : ℝ} (hB : 7 * (n : ℝ) ≤ B)
    {i : Fin n} {X : Finset (Fin (3 * n))} (hX : X.card ≤ 1) :
    unitDemandValuation (blockerEdgeWeight n B i) X ≤ B + (n : ℝ) := by
  rcases X.eq_empty_or_nonempty with rfl | hne
  · simp
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  · obtain ⟨j, rfl⟩ := Finset.card_eq_one.1 (le_antisymm hX (Finset.one_le_card.2 hne))
    rw [blocker_singleton_val hB]
    have hi : (i.1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast i.2.le
    have hn_pos : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    unfold blockerEdgeWeight
    split_ifs <;> linarith

/-- Key invariant on `twoPhaseRei19Remaining`: at step `r`, at most `r` items have been removed,
and every blocker `b` that has not arrived in positions `0, ..., r - 1` still has its private tiny
item `b + 1` in `J^r`. -/
private theorem blocker_remaining_invariants {n : ℕ} (hn : 3 ≤ n) {B : ℝ} (hB : 7 * (n : ℝ) ≤ B)
    {oracle : IsOptimalOracle (Fin n) (Fin (3 * n))} (horacle : IsValidMatchingOracle oracle)
    (k₁ k₂ : ℕ) (σ : Equiv.Perm (Fin n)) :
    ∀ r ≤ n,
      (Finset.univ \ twoPhaseRei19Remaining
        (fun i X => blockerVal n B i X (fun _ => 1)) oracle k₁ k₂ σ r).card ≤ r ∧
      ∀ b : Fin n, b.1 < n - 1 → b ∉ arrivedSet σ r →
        (⟨b.1 + 1, by omega⟩ : Fin (3 * n)) ∈
          twoPhaseRei19Remaining (fun i X => blockerVal n B i X (fun _ => 1)) oracle k₁ k₂ σ r := by
  let w : Fin n → Finset (Fin (3 * n)) → ℝ := fun i X => blockerVal n B i X (fun _ => 1)
  intro r
  induction r with
  | zero =>
    intro _
    simp
  | succ r' ih =>
    intro hr
    obtain ⟨hcard, htiny⟩ := ih (by omega)
    by_cases hcond : r' < n ∧ k₁ + k₂ ≤ r'
    · rw [twoPhaseRei19Remaining_succ_of_active w oracle k₁ k₂ σ hcond.1 hcond.2]
      let J := twoPhaseRei19Remaining w oracle k₁ k₂ σ r'
      let O := oracle (hatArrivedSet σ k₁ (r' + 1)) w J
      have hO : IsOptimalMatching (hatArrivedSet σ k₁ (r' + 1)) w J O :=
        horacle (hatArrivedSet σ k₁ (r' + 1)) w J
      constructor
      · have hsub : Finset.univ \ (J \ O.bundle (σ ⟨r', hcond.1⟩)) ⊆
            (Finset.univ \ J) ∪ O.bundle (σ ⟨r', hcond.1⟩) := by
          intro x hx
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union] at hx ⊢
          tauto
        calc
          (Finset.univ \ (J \ O.bundle (σ ⟨r', hcond.1⟩))).card
              ≤ ((Finset.univ \ J) ∪ O.bundle (σ ⟨r', hcond.1⟩)).card := Finset.card_le_card hsub
          _ ≤ (Finset.univ \ J).card + (O.bundle (σ ⟨r', hcond.1⟩)).card := Finset.card_union_le _ _
          _ ≤ r' + 1 := Nat.add_le_add hcard (hO.1.2 _)
      · intro b hb hnot
        have hnot' : b ∉ arrivedSet σ r' := fun h =>
          hnot (arrivedSet_mono σ (Nat.le_succ r') h)
        have hne : σ ⟨r', hcond.1⟩ ≠ b := fun h => by
          apply hnot
          rw [arrivedSet_succ σ hcond.1, h]
          exact Finset.mem_insert_self _ _
        have hcardJ : (Finset.univ \ J).card ≤ r' := hcard
        have hrem_lt : (Finset.univ \ J).card < n := by omega
        exact Finset.mem_sdiff.2 ⟨htiny b hb hnot',
          blocker_tiny_not_held_by_other hB hO hrem_lt hb hne⟩
    · rw [twoPhaseRei19Remaining_succ_of_not_active w oracle k₁ k₂ σ hcond]
      exact ⟨Nat.le_succ_of_le hcard, fun b hb hnot => htiny b hb fun h =>
        hnot (arrivedSet_mono σ (Nat.le_succ r') h)⟩

/-- At the first active step `t₀ = k₁ + k₂` (where `J^{t₀} = Finset.univ`), in ANY optimal
matching `a` on `(S, w, univ)` (`S` nonempty), the unique winner of big item `0` is `S.max'`, and
every other agent `b ∈ S` is a blocker receiving its private tiny item `{b + 1}`. -/
private theorem blocker_first_step_structure {n : ℕ} (hn : 3 ≤ n) {B : ℝ} (hB : 7 * (n : ℝ) ≤ B)
    {S : Finset (Fin n)} (hS : S.Nonempty)
    {a : Allocation (Fin n) (Fin (3 * n))}
    (ha : IsOptimalMatching S (fun i X => blockerVal n B i X (fun _ => 1)) Finset.univ a) :
    ∀ b ∈ S, b ≠ S.max' hS → a.bundle b = {⟨b.1 + 1, by omega⟩} := by
  let w : Fin n → Finset (Fin (3 * n)) → ℝ := fun i X => blockerVal n B i X (fun _ => 1)
  let m := S.max' hS
  have hmS : m ∈ S := Finset.max'_mem S hS
  have hrem0 : (Finset.univ \ (Finset.univ : Finset (Fin (3 * n)))).card < n := by simp; omega
  have hbig_m : (⟨0, by omega⟩ : Fin (3 * n)) ∈ a.bundle m := by
    by_contra hnot_m
    by_cases hheld : ∃ u ∈ S, (⟨0, by omega⟩ : Fin (3 * n)) ∈ a.bundle u
    · obtain ⟨u, huS, hu0⟩ := hheld
      have hum : u ≠ m := fun h => hnot_m (h ▸ hu0)
      have hu_lt : u.1 < m.1 := lt_of_le_of_ne (Finset.le_max' S u huS) (fun h => hum (Fin.ext h))
      have hu_blk : u.1 < n - 1 := by omega
      have hu_sing : a.bundle u = {⟨0, by omega⟩} := by
        have hcard1 : (a.bundle u).card = 1 :=
          le_antisymm (ha.1.2 u) (Finset.one_le_card.2 ⟨_, hu0⟩)
        obtain ⟨x, hx⟩ := Finset.card_eq_one.1 hcard1
        rw [hx] at hu0 ⊢
        rw [Finset.mem_singleton.1 hu0]
      let tinyU : Fin (3 * n) := ⟨u.1 + 1, by omega⟩
      let big : Fin (3 * n) := ⟨0, by omega⟩
      have hfree_big : ∀ x, x ≠ m → x ≠ u → Disjoint ({big} : Finset (Fin (3 * n))) (a.bundle x) :=
        fun x _ hxu => Finset.disjoint_singleton_left.2
          (Finset.disjoint_left.1 (a.disjoint hxu.symm) hu0)
      have hfree_tiny : ∀ x, x ≠ m → x ≠ u →
          Disjoint ({tinyU} : Finset (Fin (3 * n))) (a.bundle x) :=
        fun x _ hxu => Finset.disjoint_singleton_left.2
          (blocker_tiny_not_held_by_other hB ha hrem0 hu_blk hxu)
      have hdisj_bt : Disjoint ({big} : Finset (Fin (3 * n))) {tinyU} :=
        Finset.disjoint_singleton.2 (fun h => by
          have := congrArg Fin.val h; dsimp [big, tinyU] at this; omega)
      let a' := reassignTwo a m u hum.symm {big} {tinyU} hdisj_bt hfree_big hfree_tiny
      have ha' : IsMatchingOn S Finset.univ a' :=
        reassignTwo_matching ha.1 hmS huS hum.symm (Finset.subset_univ _) (Finset.subset_univ _)
          (by simp) (by simp) hdisj_bt hfree_big hfree_tiny
      have hdiff := welfareOn_reassignTwo w a hmS huS hum.symm {big} {tinyU}
        hdisj_bt hfree_big hfree_tiny
      have hwu_old : w u (a.bundle u) = B + (u.1 : ℝ) := by
        rw [hu_sing]; dsimp only [w, blockerVal]; rw [blocker_singleton_val hB]
        simp [blockerEdgeWeight, hu_blk]
      have hwu_new : w u {tinyU} = 4 * (n : ℝ) := by
        dsimp only [w, blockerVal]; rw [blocker_singleton_val hB]
        simp [blockerEdgeWeight, hu_blk, tinyU]
      have hgain : 0 < (w m {big} + w u {tinyU}) - (w m (a.bundle m) + w u (a.bundle u)) := by
        by_cases hm_blk : m.1 < n - 1
        · have hwm_new : w m {big} = B + (m.1 : ℝ) := by
            dsimp only [w, blockerVal]; rw [blocker_singleton_val hB]
            simp [blockerEdgeWeight, hm_blk, big]
          have hwm_old : w m (a.bundle m) ≤ 4 * (n : ℝ) :=
            blocker_val_le_4n_of_not_big hB (ha.1.2 m) hnot_m
          have hlt_r : (u.1 : ℝ) + 1 ≤ (m.1 : ℝ) := by exact_mod_cast hu_lt
          linarith
        · have hwm_new : w m {big} = B - 2 * (n : ℝ) := by
            dsimp only [w, blockerVal]; rw [blocker_singleton_val hB]
            simp [blockerEdgeWeight, hm_blk, big]
          have hwm_old : w m (a.bundle m) ≤ 1 :=
            blocker_val_le_one_of_not_big_not_tiny hB (ha.1.2 m) hnot_m (fun h => (hm_blk h).elim)
          have hu_le : (u.1 : ℝ) ≤ (n : ℝ) - 2 := by
            have : u.1 + 2 ≤ n := by omega
            have : (u.1 : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast this
            linarith
          have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith
      have hle := ha.2 a' ha'
      linarith
    · -- Big item `0` is completely free: assign `{0}` to `m`!
      push Not at hheld
      have hfree : ∀ v : Fin n, v ≠ m → (⟨0, by omega⟩ : Fin (3 * n)) ∉ a.bundle v := by
        intro v _
        by_cases hvS : v ∈ S
        · exact hheld v hvS
        · rw [ha.1.1.2 v hvS]; exact Finset.notMem_empty _
      let a' := reassignOne a m ⟨0, by omega⟩ hfree
      have ha' : IsMatchingOn S Finset.univ a' :=
        reassignOne_matching ha.1 hmS (Finset.mem_univ _) hfree
      have hwm_old : w m (a.bundle m) ≤ 4 * (n : ℝ) :=
        blocker_val_le_4n_of_not_big hB (ha.1.2 m) hnot_m
      have hwm_new : B - 2 * (n : ℝ) ≤ w m {⟨0, by omega⟩} := by
        dsimp only [w, blockerVal]; rw [blocker_singleton_val hB]
        unfold blockerEdgeWeight
        have hm_nn : (0 : ℝ) ≤ (m.1 : ℝ) := Nat.cast_nonneg _
        have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
        split_ifs <;> simp_all
        linarith
      have hdiff : welfareOn S w a' - welfareOn S w a = w m {⟨0, by omega⟩} - w m (a.bundle m) := by
        rw [welfareOn_eq_sum, welfareOn_eq_sum, ← Finset.add_sum_erase _ _ hmS,
          ← Finset.add_sum_erase _ _ hmS]
        have hrest : ∑ x ∈ S.erase m, w x (a'.bundle x) = ∑ x ∈ S.erase m, w x (a.bundle x) :=
          Finset.sum_congr rfl fun x hx => by simp [a', reassignOne, (Finset.mem_erase.1 hx).1]
        rw [hrest]
        have hm' : a'.bundle m = {⟨0, by omega⟩} := by simp [a', reassignOne]
        rw [hm']
        ring
      have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hle := ha.2 a' ha'
      linarith
  -- Now every `b ∈ S` with `b ≠ m` is a blocker with `0 ∉ a.bundle b`, so it MUST take `{b + 1}`!
  intro b hbS hbm
  have hb_blk : b.1 < n - 1 := by
    have hle := Finset.le_max' S b hbS
    have hne : b.1 ≠ m.1 := fun h => hbm (Fin.ext h)
    omega
  have hb_not0 : (⟨0, by omega⟩ : Fin (3 * n)) ∉ a.bundle b :=
    Finset.disjoint_right.1 (a.disjoint hbm) hbig_m
  let tinyB : Fin (3 * n) := ⟨b.1 + 1, by omega⟩
  have hmem_tiny : tinyB ∈ a.bundle b := by
    by_contra hnot_tiny
    have hwb_old : w b (a.bundle b) ≤ 1 :=
      blocker_val_le_one_of_not_big_not_tiny hB (ha.1.2 b) hb_not0 (fun _ => hnot_tiny)
    have hfree : ∀ v : Fin n, v ≠ b → tinyB ∉ a.bundle v :=
      fun v hvb => blocker_tiny_not_held_by_other hB ha hrem0 hb_blk hvb
    let a' := reassignOne a b tinyB hfree
    have ha' : IsMatchingOn S Finset.univ a' :=
      reassignOne_matching ha.1 hbS (Finset.mem_univ _) hfree
    have hwb_new : w b {tinyB} = 4 * (n : ℝ) := by
      dsimp only [w, blockerVal]; rw [blocker_singleton_val hB]
      simp [blockerEdgeWeight, hb_blk, tinyB]
    have hdiff : welfareOn S w a' - welfareOn S w a = w b {tinyB} - w b (a.bundle b) := by
      rw [welfareOn_eq_sum, welfareOn_eq_sum, ← Finset.add_sum_erase _ _ hbS,
        ← Finset.add_sum_erase _ _ hbS]
      have hrest : ∑ x ∈ S.erase b, w x (a'.bundle x) = ∑ x ∈ S.erase b, w x (a.bundle x) :=
        Finset.sum_congr rfl fun x hx => by simp [a', reassignOne, (Finset.mem_erase.1 hx).1]
      rw [hrest]
      have hb' : a'.bundle b = {tinyB} := by simp [a', reassignOne]
      rw [hb']
      ring
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hle := ha.2 a' ha'
    linarith
  have hcard1 : (a.bundle b).card = 1 :=
    le_antisymm (ha.1.2 b) (Finset.one_le_card.2 ⟨_, hmem_tiny⟩)
  obtain ⟨x, hx⟩ := Finset.card_eq_one.1 hcard1
  rw [hx] at hmem_tiny ⊢
  rw [← Finset.mem_singleton.1 hmem_tiny]

/-- Dead-blocker lemma: if at some step `r < n`, a blocker `b₀ ∈ A_r` has `tinyItem b₀ ∉ J^r`,
then in ANY optimal matching `a` on `(A_r, w, J^r)`, no later arriving agent `i ∈ A_r \ {b₀}`
(whose tiny item, if it is a blocker, is still in `J^r`) can receive big item `0`. -/
private theorem blocker_dead_kills_big {n : ℕ} (hn : 3 ≤ n) {B : ℝ} (hB : 7 * (n : ℝ) ≤ B)
    {A : Finset (Fin n)} {J : Finset (Fin (3 * n))} {a : Allocation (Fin n) (Fin (3 * n))}
    (ha : IsOptimalMatching A (fun i X => blockerVal n B i X (fun _ => 1)) J a)
    (hrem : (Finset.univ \ J).card < n)
    {b₀ i : Fin n} (hb₀A : b₀ ∈ A) (hiA : i ∈ A) (hne : i ≠ b₀)
    (hb₀_blk : b₀.1 < n - 1) (hb₀_dead : (⟨b₀.1 + 1, by omega⟩ : Fin (3 * n)) ∉ J)
    (hi_alive : i.1 < n - 1 → (⟨i.1 + 1, by omega⟩ : Fin (3 * n)) ∈ J) :
    (⟨0, by omega⟩ : Fin (3 * n)) ∉ a.bundle i := by
  let w : Fin n → Finset (Fin (3 * n)) → ℝ := fun x X => blockerVal n B x X (fun _ => 1)
  intro hi0
  let big : Fin (3 * n) := ⟨0, by omega⟩
  have hbigJ : big ∈ J := ha.1.1.1 i hiA hi0
  have hb₀_not0 : big ∉ a.bundle b₀ := Finset.disjoint_right.1 (a.disjoint hne.symm) hi0
  have hb₀_notTiny : (⟨b₀.1 + 1, by omega⟩ : Fin (3 * n)) ∉ a.bundle b₀ :=
    fun h => hb₀_dead (ha.1.1.1 b₀ hb₀A h)
  have hwb₀_old : w b₀ (a.bundle b₀) ≤ 1 :=
    blocker_val_le_one_of_not_big_not_tiny hB (ha.1.2 b₀) hb₀_not0 (fun _ => hb₀_notTiny)
  have hwb₀_new : w b₀ {big} = B + (b₀.1 : ℝ) := by
    dsimp only [w, blockerVal]; rw [blocker_singleton_val hB]
    simp [blockerEdgeWeight, hb₀_blk, big]
  have hi_sing : a.bundle i = {big} := by
    have hcard1 : (a.bundle i).card = 1 :=
      le_antisymm (ha.1.2 i) (Finset.one_le_card.2 ⟨_, hi0⟩)
    obtain ⟨x, hx⟩ := Finset.card_eq_one.1 hcard1
    rw [hx] at hi0 ⊢
    rw [← Finset.mem_singleton.1 hi0]
  have hfree_big : ∀ x, x ≠ b₀ → x ≠ i → Disjoint ({big} : Finset (Fin (3 * n))) (a.bundle x) :=
    fun x _ hxi => Finset.disjoint_singleton_left.2
      (Finset.disjoint_left.1 (a.disjoint hxi.symm) hi0)
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  by_cases hi_blk : i.1 < n - 1
  · let tinyI : Fin (3 * n) := ⟨i.1 + 1, by omega⟩
    have hdisj_bt : Disjoint ({big} : Finset (Fin (3 * n))) {tinyI} :=
      Finset.disjoint_singleton.2 (fun h => by
        have := congrArg Fin.val h; dsimp [big, tinyI] at this; omega)
    have hfree_tiny : ∀ x, x ≠ b₀ → x ≠ i →
        Disjoint ({tinyI} : Finset (Fin (3 * n))) (a.bundle x) :=
      fun x _ hxi => Finset.disjoint_singleton_left.2
        (blocker_tiny_not_held_by_other hB ha hrem hi_blk hxi)
    let a' := reassignTwo a b₀ i hne.symm {big} {tinyI} hdisj_bt hfree_big hfree_tiny
    have ha' : IsMatchingOn A J a' :=
      reassignTwo_matching ha.1 hb₀A hiA hne.symm (Finset.singleton_subset_iff.2 hbigJ)
        (Finset.singleton_subset_iff.2 (hi_alive hi_blk)) (by simp) (by simp)
        hdisj_bt hfree_big hfree_tiny
    have hdiff := welfareOn_reassignTwo w a hb₀A hiA hne.symm {big} {tinyI}
      hdisj_bt hfree_big hfree_tiny
    have hwi_old : w i (a.bundle i) = B + (i.1 : ℝ) := by
      rw [hi_sing]; dsimp only [w, blockerVal]; rw [blocker_singleton_val hB]
      simp [blockerEdgeWeight, hi_blk, big]
    have hwi_new : w i {tinyI} = 4 * (n : ℝ) := by
      dsimp only [w, blockerVal]; rw [blocker_singleton_val hB]
      simp [blockerEdgeWeight, hi_blk, tinyI]
    have hi_le : (i.1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast i.2.le
    have hb₀_nn : (0 : ℝ) ≤ (b₀.1 : ℝ) := Nat.cast_nonneg _
    have hle := ha.2 a' ha'
    linarith
  · let a' := reassignTwo a b₀ i hne.symm {big} ∅ (Finset.disjoint_empty_right _)
      hfree_big (fun _ _ _ => Finset.disjoint_empty_left _)
    have ha' : IsMatchingOn A J a' :=
      reassignTwo_matching ha.1 hb₀A hiA hne.symm (Finset.singleton_subset_iff.2 hbigJ)
        (Finset.empty_subset _) (by simp) (by simp) (Finset.disjoint_empty_right _)
        hfree_big (fun _ _ _ => Finset.disjoint_empty_left _)
    have hdiff := welfareOn_reassignTwo w a hb₀A hiA hne.symm {big} ∅
      (Finset.disjoint_empty_right _) hfree_big (fun _ _ _ => Finset.disjoint_empty_left _)
    have hwi_old : w i (a.bundle i) = B - 2 * (n : ℝ) := by
      rw [hi_sing]; dsimp only [w, blockerVal]; rw [blocker_singleton_val hB]
      simp [blockerEdgeWeight, hi_blk, big]
    have hwi_new : w i ∅ = 0 := by simp [w, blockerVal]
    have hb₀_nn : (0 : ℝ) ≤ (b₀.1 : ℝ) := Nat.cast_nonneg _
    have hle := ha.2 a' ha'
    linarith

/-- Pointwise welfare upper bound for the two-phase literal `Rei19` procedure on the Blocker
instance: welfare is always `≤ 4 n^2`, plus at most `B + n` ONLY when the first active agent
`σ (k₁ + k₂)` happens to equal `(hatArrivedSet σ k₁ (k₁ + k₂ + 1)).max'`. -/
private theorem blocker_twoPhase_pointwise_le {n : ℕ} (hn : 3 ≤ n) {B : ℝ} (hB : 7 * (n : ℝ) ≤ B)
    {oracle : IsOptimalOracle (Fin n) (Fin (3 * n))} (horacle : IsValidMatchingOracle oracle)
    {k₁ k₂ : ℕ} (hk : k₁ + k₂ < n) (σ : Equiv.Perm (Fin n)) :
    let w : Fin n → Finset (Fin (3 * n)) → ℝ := fun i X => blockerVal n B i X (fun _ => 1)
    let S := hatArrivedSet σ k₁ (k₁ + k₂ + 1)
    have hS : S.Nonempty := ⟨σ ⟨k₁ + k₂, hk⟩, by rw [mem_hatArrivedSet_iff]; simp⟩
    welfare w (twoPhaseRei19Alloc w oracle k₁ k₂ σ) ≤
      4 * (n : ℝ) ^ 2 + if σ ⟨k₁ + k₂, hk⟩ = S.max' hS then B + (n : ℝ) else 0 := by
  intro w S hS
  let t₀ := k₁ + k₂
  let alloc := twoPhaseRei19Alloc w oracle k₁ k₂ σ
  have hcard1 : ∀ i : Fin n, (alloc.bundle i).card ≤ 1 :=
    twoPhaseRei19Alloc_card_le_one w horacle k₁ k₂ σ
  by_cases hwin : σ ⟨k₁ + k₂, hk⟩ = S.max' hS
  · -- At most one agent receives big item `0`; every other agent receives `≤ 4n`.
    simp only [hwin, ↓reduceIte]
    have hterm : ∀ i : Fin n, w i (alloc.bundle i) ≤
        4 * (n : ℝ) +
          if (⟨0, by omega⟩ : Fin (3 * n)) ∈ alloc.bundle i then B + (n : ℝ) else 0 := by
      intro i
      by_cases h0 : (⟨0, by omega⟩ : Fin (3 * n)) ∈ alloc.bundle i
      · simp only [h0, ↓reduceIte]
        have h1 := blocker_val_le_B_add_n hn hB (i := i) (hcard1 i)
        have h2 : (0 : ℝ) ≤ 4 * (n : ℝ) := by positivity
        change unitDemandValuation (blockerEdgeWeight n B i) (alloc.bundle i) ≤ _
        linarith
      · simp only [h0, ↓reduceIte, add_zero]
        exact blocker_val_le_4n_of_not_big hB (hcard1 i) h0
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hsum
    have hbig_atmost1 : (Finset.univ.filter fun i : Fin n =>
        (⟨0, by omega⟩ : Fin (3 * n)) ∈ alloc.bundle i).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro i₁ h1 i₂ h2
      rw [Finset.mem_filter] at h1 h2
      by_contra hne
      exact Finset.disjoint_left.1 (alloc.disjoint hne) h1.2 h2.2
    have hsum_big : ∑ i : Fin n,
        (if (⟨0, by omega⟩ : Fin (3 * n)) ∈ alloc.bundle i then B + (n : ℝ) else 0) ≤
        B + (n : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have h1 : ((Finset.univ.filter fun i : Fin n =>
          (⟨0, by omega⟩ : Fin (3 * n)) ∈ alloc.bundle i).card : ℝ) ≤ 1 := by
        exact_mod_cast hbig_atmost1
      have hBn : 0 ≤ B + (n : ℝ) := by
        have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        linarith
      nlinarith
    have h4n2 : (n : ℝ) * (4 * (n : ℝ)) = 4 * (n : ℝ) ^ 2 := by ring
    unfold welfare
    linarith
  · -- First active agent `b₀ := σ t₀ ≠ S.max'`: big item `0` is NEVER allocated!
    simp only [hwin, ↓reduceIte, add_zero]
    let b₀ := σ ⟨t₀, hk⟩
    have hb₀S : b₀ ∈ S := by rw [mem_hatArrivedSet_iff]; simp [b₀, t₀]
    have hb₀_blk : b₀.1 < n - 1 := by
      have hle := Finset.le_max' S b₀ hb₀S
      have hne : b₀.1 ≠ (S.max' hS).1 := fun h => hwin (Fin.ext h)
      omega
    have hJt0 : twoPhaseRei19Remaining w oracle k₁ k₂ σ t₀ = Finset.univ :=
      twoPhaseRei19Remaining_of_le w oracle k₁ k₂ σ le_rfl
    have hb₀_bundle : (oracle S w Finset.univ).bundle b₀ = {⟨b₀.1 + 1, by omega⟩} :=
      blocker_first_step_structure hn hB hS (horacle S w Finset.univ) b₀ hb₀S hwin
    have hb₀_dead_next : (⟨b₀.1 + 1, by omega⟩ : Fin (3 * n)) ∉
        twoPhaseRei19Remaining w oracle k₁ k₂ σ (t₀ + 1) := by
      rw [twoPhaseRei19Remaining_succ_of_active w oracle k₁ k₂ σ hk le_rfl, hJt0]
      change (⟨b₀.1 + 1, by omega⟩ : Fin (3 * n)) ∉
        Finset.univ \ (oracle S w Finset.univ).bundle b₀
      rw [hb₀_bundle]
      simp
    have hno_big : ∀ i : Fin n, (⟨0, by omega⟩ : Fin (3 * n)) ∉ alloc.bundle i := by
      intro i
      let r := σ.symm i
      change (⟨0, by omega⟩ : Fin (3 * n)) ∉ twoPhaseRei19StepBundle w oracle k₁ k₂ σ r
      by_cases hrt0 : r.1 < t₀
      · rw [twoPhaseRei19StepBundle_of_lt w oracle k₁ k₂ σ hrt0]
        simp
      · rcases eq_or_lt_of_le (Nat.le_of_not_lt hrt0) with heq | hgt
        · -- Step `r = t₀`, so `i = b₀` receives `{b₀ + 1}` (not big item `0`).
          have hreq : r = ⟨t₀, hk⟩ := Fin.ext heq.symm
          rw [twoPhaseRei19StepBundle_eq_of_valid w horacle k₁ k₂ σ (by omega), hreq, hJt0]
          change (⟨0, by omega⟩ : Fin (3 * n)) ∉ (oracle S w Finset.univ).bundle b₀
          rw [hb₀_bundle]
          simp [Fin.ext_iff]
        · -- Step `r > t₀`: dead blocker `b₀` prevents `σ r` from getting big item `0`!
          rw [twoPhaseRei19StepBundle_eq_of_valid w horacle k₁ k₂ σ (by omega)]
          have hinv := blocker_remaining_invariants hn hB horacle k₁ k₂ σ r.1 r.2.le
          have hb₀_in : b₀ ∈ hatArrivedSet σ k₁ (r.1 + 1) := by
            rw [mem_hatArrivedSet_iff]; simp [b₀]; omega
          have hi_in : σ r ∈ hatArrivedSet σ k₁ (r.1 + 1) := by
            rw [mem_hatArrivedSet_iff]; simp; omega
          have hne_i : σ r ≠ b₀ := fun h => by
            have := σ.injective h
            have := congrArg Fin.val this; dsimp only at this; omega
          have hb₀_dead : (⟨b₀.1 + 1, by omega⟩ : Fin (3 * n)) ∉
              twoPhaseRei19Remaining w oracle k₁ k₂ σ r.1 := fun h =>
            hb₀_dead_next (twoPhaseRei19Remaining_antitone w oracle k₁ k₂ σ hgt h)
          have hi_alive : (σ r).1 < n - 1 → (⟨(σ r).1 + 1, by omega⟩ : Fin (3 * n)) ∈
              twoPhaseRei19Remaining w oracle k₁ k₂ σ r.1 := fun hblk =>
            hinv.2 (σ r) hblk (notMem_arrivedSet_at σ r.2)
          have hrem_lt : (Finset.univ \ twoPhaseRei19Remaining w oracle k₁ k₂ σ r.1).card < n := by
            have h1 : (Finset.univ \ twoPhaseRei19Remaining w oracle k₁ k₂ σ r.1).card ≤ r.1 :=
              hinv.1
            omega
          exact blocker_dead_kills_big hn hB (horacle _ _ _) hrem_lt
            hb₀_in hi_in hne_i hb₀_blk hb₀_dead hi_alive
    have hsum : ∑ i : Fin n, w i (alloc.bundle i) ≤ ∑ _i : Fin n, 4 * (n : ℝ) :=
      Finset.sum_le_sum fun i _ => blocker_val_le_4n_of_not_big hB (i := i) (hcard1 i) (hno_big i)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have h4n2 : (n : ℝ) * (4 * (n : ℝ)) = 4 * (n : ℝ) ^ 2 := by ring
    unfold welfare
    linarith

private theorem finset_max'_eq_of_eq {α : Type*} [LinearOrder α] {s t : Finset α}
    (h : s = t) (hs : s.Nonempty) (ht : t.Nonempty) : s.max' hs = t.max' ht := by
  subst h; rfl

/-- Exact probability `1 / (k₂ + 1)` that the first active arrival `σ (k₁ + k₂)` equals the
maximum element of `hatArrivedSet σ k₁ (k₁ + k₂ + 1)` under a uniform random permutation `σ`. -/
private theorem prob_first_active_is_max {n k₁ k₂ : ℕ} (hk : k₁ + k₂ < n) :
    expectPerm (n := n) (fun σ =>
      let S := hatArrivedSet σ k₁ (k₁ + k₂ + 1)
      have hS : S.Nonempty := ⟨σ ⟨k₁ + k₂, hk⟩, by rw [mem_hatArrivedSet_iff]; simp⟩
      if σ ⟨k₁ + k₂, hk⟩ = S.max' hS then (1 : ℝ) else 0) =
      1 / ((k₂ + 1 : ℕ) : ℝ) := by
  have hk₁ : k₁ ≤ n := by omega
  let m := n - k₁
  have hk₂_lt : k₂ < m := by omega
  -- Rewrite via `expectPerm_two_phase`: the event depends only on `(arrivedSet σ k₁, e₂)`.
  let g : (A : Finset (Fin n)) → (Fin m ≃ { x : Fin n // x ∉ A }) → ℝ := fun _ e₂ =>
    let S := (Finset.univ.filter fun r : Fin m => r.1 < k₂ + 1).image (fun r => (e₂ r).1)
    have hS : S.Nonempty := ⟨(e₂ ⟨k₂, hk₂_lt⟩).1,
      Finset.mem_image.2 ⟨⟨k₂, hk₂_lt⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp only; omega⟩, rfl⟩⟩
    if (e₂ ⟨k₂, hk₂_lt⟩).1 = S.max' hS then (1 : ℝ) else 0
  have htwo := expectPerm_two_phase hk₁
    (fun σ =>
      let S := hatArrivedSet σ k₁ (k₁ + k₂ + 1)
      have hS : S.Nonempty := ⟨σ ⟨k₁ + k₂, hk⟩, by rw [mem_hatArrivedSet_iff]; simp⟩
      if σ ⟨k₁ + k₂, hk⟩ = S.max' hS then (1 : ℝ) else 0)
    g
    (fun A hA e₁ e₂ => by
      let σ := ((permPrefixEquiv A hA).symm (e₁, e₂)).1
      have hσ_t : σ ⟨k₁ + k₂, hk⟩ = (e₂ ⟨k₂, hk₂_lt⟩).1 := by
        have h := permPrefixEquiv_symm_apply_ge A hA e₁ e₂ ⟨k₁ + k₂, hk⟩ (by dsimp only; omega)
        simpa [σ, Nat.add_sub_cancel_left] using h
      have hS_eq : hatArrivedSet σ k₁ (k₁ + k₂ + 1) =
          (Finset.univ.filter fun r : Fin m => r.1 < k₂ + 1).image (fun r => (e₂ r).1) := by
        ext x
        simp only [mem_hatArrivedSet_iff, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and]
        constructor
        · rintro ⟨h1, h2⟩
          have hr : (σ.symm x).1 - k₁ < m := by have := (σ.symm x).2; omega
          refine ⟨⟨(σ.symm x).1 - k₁, hr⟩, by dsimp only; omega, ?_⟩
          have h := permPrefixEquiv_symm_apply_ge A hA e₁ e₂ (σ.symm x) h1
          have heq : σ (σ.symm x) = x := σ.apply_symm_apply x
          change (e₂ ⟨(σ.symm x).1 - k₁, hr⟩).1 = x
          rw [← h]
          exact heq
        · rintro ⟨r, hr, rfl⟩
          have hσr : σ ⟨k₁ + r.1, by omega⟩ = (e₂ r).1 := by
            have h := permPrefixEquiv_symm_apply_ge A hA e₁ e₂ ⟨k₁ + r.1, by omega⟩
              (by dsimp only; omega)
            simpa [σ, Nat.add_sub_cancel_left] using h
          have hsym : σ.symm (e₂ r).1 = ⟨k₁ + r.1, by omega⟩ := by
            rw [← hσr, Equiv.symm_apply_apply]
          rw [hsym]; dsimp only; omega
      dsimp only [g]
      have hmax_eq :
          (hatArrivedSet σ k₁ (k₁ + k₂ + 1)).max'
              ⟨σ ⟨k₁ + k₂, hk⟩, by rw [mem_hatArrivedSet_iff]; simp⟩ =
            ((Finset.univ.filter fun r : Fin m => r.1 < k₂ + 1).image (fun r => (e₂ r).1)).max'
              ⟨(e₂ ⟨k₂, hk₂_lt⟩).1, Finset.mem_image.2
                ⟨⟨k₂, hk₂_lt⟩,
                  Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp only; omega⟩, rfl⟩⟩ := by
        congr 1
      rw [hmax_eq, hσ_t])
  rw [htwo]
  -- For EVERY `k₁`-subset `A`, the average of `g A e₂` over `e₂ : Fin m ≃ Aᶜ` is `1 / (k₂ + 1)`!
  have hinner : ∀ A ∈ (Finset.univ : Finset (Fin n)).powersetCard k₁,
      ((m.factorial : ℝ)⁻¹) * ∑ e₂ : Fin m ≃ { x : Fin n // x ∉ A }, g A e₂ =
        1 / ((k₂ + 1 : ℕ) : ℝ) := by
    intro A hA
    have hAcard : A.card = k₁ := (Finset.mem_powersetCard.1 hA).2
    have hcardC : Fintype.card { x : Fin n // x ∉ A } = m := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hAcard]
    let idx : Fin m ≃ { x : Fin n // x ∉ A } :=
      Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcardC])
    let equivE : (Fin m ≃ { x : Fin n // x ∉ A }) ≃ Equiv.Perm (Fin m) :=
      Equiv.equivCongr (Equiv.refl _) idx.symm
    have hsum_perm : ∑ e₂ : Fin m ≃ { x : Fin n // x ∉ A }, g A e₂ =
        ∑ π : Equiv.Perm (Fin m),
          let T := arrivedSet π (k₂ + 1)
          have hT : (T.image fun j => (idx j).1).Nonempty :=
            ⟨(idx (π ⟨k₂, hk₂_lt⟩)).1, Finset.mem_image.2
              ⟨π ⟨k₂, hk₂_lt⟩, by rw [mem_arrivedSet_iff]; simp, rfl⟩⟩
          if (idx (π ⟨k₂, hk₂_lt⟩)).1 = (T.image fun j => (idx j).1).max' hT then (1 : ℝ)
          else 0 := by
      refine Fintype.sum_equiv equivE _ _ fun e₂ => ?_
      have hπ : ∀ r : Fin m, (idx (equivE e₂ r)).1 = (e₂ r).1 := fun r => by
        change (idx (idx.symm (e₂ r))).1 = (e₂ r).1
        simp
      have himg : (arrivedSet (equivE e₂) (k₂ + 1)).image (fun j => (idx j).1) =
          (Finset.univ.filter fun r : Fin m => r.1 < k₂ + 1).image (fun r => (e₂ r).1) := by
        rw [arrivedSet_eq_image, Finset.image_image]
        refine Finset.image_congr fun r _ => hπ r
      dsimp only [g]
      refine if_congr ?_ rfl rfl
      have h1 : (e₂ ⟨k₂, hk₂_lt⟩).1 = (idx (equivE e₂ ⟨k₂, hk₂_lt⟩)).1 := (hπ ⟨k₂, hk₂_lt⟩).symm
      have h2 := finset_max'_eq_of_eq himg.symm
        ⟨(e₂ ⟨k₂, hk₂_lt⟩).1, Finset.mem_image.2
          ⟨⟨k₂, hk₂_lt⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp only; omega⟩, rfl⟩⟩
        ⟨(idx (equivE e₂ ⟨k₂, hk₂_lt⟩)).1, Finset.mem_image.2
          ⟨equivE e₂ ⟨k₂, hk₂_lt⟩, by rw [mem_arrivedSet_iff]; simp, rfl⟩⟩
      exact Iff.of_eq (congrArg₂ Eq h1 h2)
    rw [hsum_perm, sum_perm_eq_sum_powersetCard (by omega : k₂ + 1 ≤ m)]
    -- On each fiber `permsWithPrefix T (k₂ + 1)`, exactly one `j* ∈ T` maximizes `(idx j).1`.
    have hfib : ∀ T ∈ (Finset.univ : Finset (Fin m)).powersetCard (k₂ + 1),
        ∑ π ∈ permsWithPrefix T (k₂ + 1),
          (let U := arrivedSet π (k₂ + 1)
           have hU : (U.image fun j => (idx j).1).Nonempty :=
             ⟨(idx (π ⟨k₂, hk₂_lt⟩)).1, Finset.mem_image.2
               ⟨π ⟨k₂, hk₂_lt⟩, by rw [mem_arrivedSet_iff]; simp, rfl⟩⟩
           if (idx (π ⟨k₂, hk₂_lt⟩)).1 = (U.image fun j => (idx j).1).max' hU then (1 : ℝ)
           else 0) =
          (k₂.factorial : ℝ) * ((m - (k₂ + 1)).factorial : ℝ) := by
      intro T hT
      have hTcard : T.card = k₂ + 1 := (Finset.mem_powersetCard.1 hT).2
      have hTne : T.Nonempty := Finset.card_pos.1 (by omega)
      have hTimg : (T.image fun j => (idx j).1).Nonempty := hTne.image _
      obtain ⟨jstar, hjstarT, hjstar_max⟩ :=
        Finset.mem_image.1 (Finset.max'_mem (T.image fun j => (idx j).1) hTimg)
      have hcongr : ∑ π ∈ permsWithPrefix T (k₂ + 1),
          (let U := arrivedSet π (k₂ + 1)
           have hU : (U.image fun j => (idx j).1).Nonempty :=
             ⟨(idx (π ⟨k₂, hk₂_lt⟩)).1, Finset.mem_image.2
               ⟨π ⟨k₂, hk₂_lt⟩, by rw [mem_arrivedSet_iff]; simp, rfl⟩⟩
           if (idx (π ⟨k₂, hk₂_lt⟩)).1 = (U.image fun j => (idx j).1).max' hU then (1 : ℝ)
           else 0) =
          ∑ π ∈ permsWithPrefix T (k₂ + 1),
            if π ⟨k₂, hk₂_lt⟩ = jstar then (1 : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun π hπ => ?_
        have hUeq : arrivedSet π (k₂ + 1) = T := (Finset.mem_filter.1 hπ).2
        dsimp only
        refine if_congr ?_ rfl rfl
        have hmax_eq : ((arrivedSet π (k₂ + 1)).image fun j => (idx j).1).max'
            ⟨(idx (π ⟨k₂, hk₂_lt⟩)).1, Finset.mem_image.2
              ⟨π ⟨k₂, hk₂_lt⟩, by rw [mem_arrivedSet_iff]; simp, rfl⟩⟩ = (idx jstar).1 :=
          (finset_max'_eq_of_eq (congrArg (Finset.image fun j => (idx j).1) hUeq) _ hTimg).trans
            hjstar_max.symm
        constructor
        · intro h; exact idx.injective (Subtype.ext (h.trans hmax_eq))
        · intro h; exact (congrArg (fun x => (idx x).1) h).trans hmax_eq.symm
      rw [hcongr, sum_permsWithPrefix_succ_split T hk₂_lt]
      rw [Finset.sum_eq_single jstar]
      · have hconst : ∑ π ∈ (permsWithPrefix (T.erase jstar) k₂).filter
            (fun π => π ⟨k₂, hk₂_lt⟩ = jstar),
            (if π ⟨k₂, hk₂_lt⟩ = jstar then (1 : ℝ) else 0) =
            ∑ π ∈ (permsWithPrefix (T.erase jstar) k₂).filter
              (fun π => π ⟨k₂, hk₂_lt⟩ = jstar), (1 : ℝ) :=
          Finset.sum_congr rfl fun π hπ => by simp [(Finset.mem_filter.1 hπ).2]
        rw [hconst]
        have hcard_er : (T.erase jstar).card = k₂ := by
          rw [Finset.card_erase_of_mem hjstarT, hTcard]; omega
        have hfix := sum_permsWithPrefix_fix_next (T.erase jstar) hk₂_lt hcard_er
          (Finset.notMem_erase jstar T) (fun _ => (1 : ℝ)) (fun _ _ _ => rfl)
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hfix ⊢
        rw [card_permsWithPrefix (T.erase jstar) hcard_er] at hfix
        have hfact : (m - k₂).factorial = (m - k₂) * (m - (k₂ + 1)).factorial := by
          have : m - k₂ = (m - (k₂ + 1)) + 1 := by omega
          rw [this, Nat.factorial_succ]
        have hpos : (0 : ℝ) < ((m - k₂ : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
        have hcast : ((k₂.factorial * (m - k₂).factorial : ℕ) : ℝ) =
            ((m - k₂ : ℕ) : ℝ) * ((k₂.factorial : ℝ) * ((m - (k₂ + 1)).factorial : ℝ)) := by
          rw [hfact]; push_cast; ring
        rw [hcast] at hfix
        exact mul_left_cancel₀ hpos.ne' hfix
      · intro j _ hne
        refine Finset.sum_eq_zero fun π hπ => ?_
        have hj : π ⟨k₂, hk₂_lt⟩ = j := (Finset.mem_filter.1 hπ).2
        simp [hj, hne]
      · intro hnot; exact (hnot hjstarT).elim
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hfact_id : (m.factorial : ℝ) =
        (m.choose (k₂ + 1) : ℝ) * ((k₂ + 1 : ℕ) : ℝ) * (k₂.factorial : ℝ) *
          ((m - (k₂ + 1)).factorial : ℝ) := by
      have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : k₂ + 1 ≤ m)
      rw [Nat.factorial_succ] at h1
      have h2 : m.factorial =
          m.choose (k₂ + 1) * (k₂ + 1) * k₂.factorial * (m - (k₂ + 1)).factorial := by
        calc
          m.factorial = m.choose (k₂ + 1) * ((k₂ + 1) * k₂.factorial) * (m - (k₂ + 1)).factorial :=
            h1.symm
          _ = m.choose (k₂ + 1) * (k₂ + 1) * k₂.factorial * (m - (k₂ + 1)).factorial := by ring
      exact_mod_cast h2
    have hch_ne : (m.choose (k₂ + 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.choose_pos (by omega)).ne'
    have hk2_ne : ((k₂ + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero k₂)
    have hf1_ne : (k₂.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have hf2_ne : ((m - (k₂ + 1)).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    rw [hfact_id]
    field_simp [hch_ne, hk2_ne, hf1_ne, hf2_ne]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hch_ne : (n.choose k₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos hk₁).ne'
  field_simp [hch_ne]

/-- Unified expected-welfare upper bound for the literal two-phase `Rei19` procedure on the Blocker
instance: for EVERY valid optimal-matching oracle (independent of tie-breaking),
`E[ALG] ≤ 4 n^2 + (B + n) / (k₂ + 1)`. -/
theorem blocker_twoPhase_expected_welfare_le {n : ℕ} (hn : 3 ≤ n) {B : ℝ} (hB : 7 * (n : ℝ) ≤ B)
    {oracle : IsOptimalOracle (Fin n) (Fin (3 * n))} (horacle : IsValidMatchingOracle oracle)
    {k₁ k₂ : ℕ} (hk : k₁ + k₂ < n) :
    let w : Fin n → Finset (Fin (3 * n)) → ℝ := fun i X => blockerVal n B i X (fun _ => 1)
    expectPerm (fun σ => welfare w (twoPhaseRei19Alloc w oracle k₁ k₂ σ)) ≤
      4 * (n : ℝ) ^ 2 + (B + (n : ℝ)) / ((k₂ + 1 : ℕ) : ℝ) := by
  intro w
  have hpt := expectPerm_mono (blocker_twoPhase_pointwise_le hn hB horacle hk)
  rw [expectPerm_add, expectPerm_const] at hpt
  have hscale : expectPerm (n := n) (fun σ =>
      let S := hatArrivedSet σ k₁ (k₁ + k₂ + 1)
      have hS : S.Nonempty := ⟨σ ⟨k₁ + k₂, hk⟩, by rw [mem_hatArrivedSet_iff]; simp⟩
      if σ ⟨k₁ + k₂, hk⟩ = S.max' hS then B + (n : ℝ) else 0) =
      (B + (n : ℝ)) * expectPerm (n := n) (fun σ =>
        let S := hatArrivedSet σ k₁ (k₁ + k₂ + 1)
        have hS : S.Nonempty := ⟨σ ⟨k₁ + k₂, hk⟩, by rw [mem_hatArrivedSet_iff]; simp⟩
        if σ ⟨k₁ + k₂, hk⟩ = S.max' hS then (1 : ℝ) else 0) := by
    rw [expectPerm_eq_avg, expectPerm_eq_avg]
    rw [← mul_assoc, mul_comm (B + (n : ℝ)), mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    dsimp only
    split_ifs <;> ring
  rw [hscale, prob_first_active_is_max hk] at hpt
  have hdiv : (B + (n : ℝ)) * (1 / ((k₂ + 1 : ℕ) : ℝ)) =
      (B + (n : ℝ)) / ((k₂ + 1 : ℕ) : ℝ) := by ring
  linarith

/-- **Case-2 Refutation of Theorem 3 (`thm:secretary-e-rei19`, `main.tex`, lines 582–596)**:
there exists a 6-agent, 18-item classic (non-interdependent) weighted bipartite matching instance
(unit-demand valuations with nonnegative weights) on which the literal `Rei19-Allocation-Subroutine`
achieves strictly less than `OPT / e` in expectation for EVERY valid optimal-matching oracle. -/
theorem disproof_thm_secretary_e_rei19 :
    ∃ (w : Fin 6 → Finset (Fin 18) → ℝ),
      (∀ i, IsUnitDemand (w i)) ∧
      (∀ oracle : IsOptimalOracle (Fin 6) (Fin 18), IsValidMatchingOracle oracle →
        rei19ExpectedWelfare w oracle <
          optMatchingWelfare Finset.univ w Finset.univ / Real.exp 1) := by
  have hB : 7 * ((6 : ℕ) : ℝ) ≤ (144000 : ℝ) := by norm_num
  let inst := blockerInstance 6 144000 hB
  let w : Fin 6 → Finset (Fin 18) → ℝ := fun i X => inst.val i X inst.signal
  refine ⟨w, fun i => blockerInstance_unitDemand hB i inst.signal, fun oracle horacle => ?_⟩
  have he_gt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he_lt : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hk2 : Nat.floor ((6 : ℝ) / Real.exp 1) = 2 := by
    rw [Nat.floor_eq_iff (by positivity)]
    constructor
    · rw [le_div_iff₀ he_pos]; norm_num; linarith
    · rw [div_lt_iff₀ he_pos]; norm_num; linarith
  have hub := blocker_twoPhase_expected_welfare_le (n := 6) (by omega) hB horacle
    (k₁ := 0) (k₂ := 2) (by omega)
  have hrei : rei19ExpectedWelfare w oracle =
      expectPerm (fun σ => welfare w (twoPhaseRei19Alloc w oracle 0 2 σ)) := by
    rw [rei19ExpectedWelfare_eq_expectPerm, show ((6 : ℕ) : ℝ) = (6 : ℝ) by norm_num, hk2]
  have hopt_eq : optMatchingWelfare Finset.univ w Finset.univ = inst.opt := by
    rw [InterdependentInstance.opt_eq,
      optWelfare_eq_optMatchingWelfare_of_unitDemand Finset.univ Finset.univ
        (fun i _ => blockerInstance_unitDemand hB i inst.signal)]
  have hopt_ge : (144000 : ℝ) ≤ optMatchingWelfare Finset.univ w Finset.univ := by
    rw [hopt_eq]
    exact blockerInstance_opt_ge (by omega) hB
  have hgap : 4 * ((6 : ℕ) : ℝ) ^ 2 + (144000 + ((6 : ℕ) : ℝ)) / ((2 + 1 : ℕ) : ℝ) <
      (144000 : ℝ) / Real.exp 1 := by
    rw [lt_div_iff₀ he_pos]
    norm_num
    linarith
  have hdiv : (144000 : ℝ) / Real.exp 1 ≤
      optMatchingWelfare Finset.univ w Finset.univ / Real.exp 1 :=
    div_le_div_of_nonneg_right hopt_ge he_pos.le
  rw [hrei]
  exact hub.trans_lt (hgap.trans_le hdiv)

/-- Stronger Case-2 refutation of Theorem 3 (`thm:secretary-e-rei19`): the literal
`Rei19-Allocation-Subroutine` is NOT `c`-competitive for ANY constant `c > 0`, for EVERY valid
optimal-matching oracle. -/
theorem disproof_rei19_no_const_approx {c : ℝ} (hc : 0 < c) :
    ∃ (n m : ℕ) (w : Fin n → Finset (Fin m) → ℝ),
      3 ≤ n ∧
      (∀ i, IsUnitDemand (w i)) ∧
      (∀ oracle : IsOptimalOracle (Fin n) (Fin m), IsValidMatchingOracle oracle →
        rei19ExpectedWelfare w oracle < optMatchingWelfare Finset.univ w Finset.univ / c) := by
  let n : ℕ := max 6 (Nat.ceil (9 * c))
  have hn6 : 6 ≤ n := le_max_left _ _
  have hn_ge_c : 9 * c ≤ (n : ℝ) := (Nat.le_ceil (9 * c)).trans (by exact_mod_cast le_max_right 6 _)
  let B : ℝ := max (7 * (n : ℝ)) (12 * c * (n : ℝ) ^ 2)
  have hB7 : 7 * (n : ℝ) ≤ B := le_max_left _ _
  have hBc : 12 * c * (n : ℝ) ^ 2 ≤ B := le_max_right _ _
  let inst := blockerInstance n B hB7
  let w : Fin n → Finset (Fin (3 * n)) → ℝ := fun i X => inst.val i X inst.signal
  refine ⟨n, 3 * n, w, by omega, fun i => blockerInstance_unitDemand hB7 i inst.signal,
    fun oracle horacle => ?_⟩
  let k₂ := Nat.floor ((n : ℝ) / Real.exp 1)
  have hk₂_lt : 0 + k₂ < n := by
    have := (floor_div_exp_bounds (by omega : 3 ≤ n)).2
    omega
  have hub := blocker_twoPhase_expected_welfare_le (by omega) hB7 horacle hk₂_lt
  have hopt_ge : B ≤ optMatchingWelfare Finset.univ w Finset.univ := by
    rw [← optWelfare_eq_optMatchingWelfare_of_unitDemand Finset.univ Finset.univ
      (fun i _ => blockerInstance_unitDemand hB7 i inst.signal), ← InterdependentInstance.opt_eq]
    exact blockerInstance_opt_ge (by omega) hB7
  have he_lt : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hk2_gt : 3 * c < ((k₂ + 1 : ℕ) : ℝ) := by
    have hfl : (n : ℝ) / Real.exp 1 < ((k₂ + 1 : ℕ) : ℝ) := by
      push_cast; exact Nat.lt_floor_add_one _
    have h3c : 3 * c < (n : ℝ) / Real.exp 1 := by
      rw [lt_div_iff₀ he_pos]
      nlinarith
    linarith
  have hB_pos : 0 < B := by positivity
  have hn_pos : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn6
  have hterm1 : (B + (n : ℝ)) / ((k₂ + 1 : ℕ) : ℝ) < (B + (n : ℝ)) / (3 * c) :=
    div_lt_div_of_pos_left (by positivity) (by positivity) hk2_gt
  have hterm2 : 4 * (n : ℝ) ^ 2 + (n : ℝ) / (3 * c) < (2 / 3 : ℝ) * (B / c) := by
    have hn_le_n2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have h1 : 4 * (n : ℝ) ^ 2 ≤ B / (3 * c) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have h2 : (n : ℝ) / (3 * c) < B / (3 * c) := by
      refine div_lt_div_of_pos_right ?_ (by positivity)
      linarith
    have hsum : B / (3 * c) + B / (3 * c) = (2 / 3 : ℝ) * (B / c) := by ring
    linarith
  have hsplit : (B + (n : ℝ)) / (3 * c) = B / (3 * c) + (n : ℝ) / (3 * c) := by ring
  have htot : 4 * (n : ℝ) ^ 2 + (B + (n : ℝ)) / ((k₂ + 1 : ℕ) : ℝ) < B / c := by
    have : B / (3 * c) + (2 / 3 : ℝ) * (B / c) = B / c := by ring
    linarith
  have hdiv : B / c ≤ optMatchingWelfare Finset.univ w Finset.univ / c :=
    div_le_div_of_nonneg_right hopt_ge hc.le
  exact hub.trans_lt (htot.trans_le hdiv)

/-- **Case-2 Refutation of Theorem 4 (`thm:secretary-truthful`, `main.tex`, lines 673–675)**:
there exists a 60-agent, 180-item valid interdependent instance with separable,
subadditive-over-signals, unit-demand valuations on which Algorithm 4 (`alg:secretary-mechanism`)
achieves strictly less than `OPT / (4 * e)` in expectation for EVERY valid optimal-matching
oracle. -/
theorem disproof_thm_secretary_truthful :
    ∃ (inst : InterdependentInstance (Fin 60) (Fin 180)),
      (∀ i s, IsNonnegSignal s → IsUnitDemand (fun X => inst.val i X s)) ∧
      (∀ i X, IsSubadditiveOverSignals (inst.val i X)) ∧
      (∀ i, IsSeparableOverSignals i (inst.val i)) ∧
      (∀ oracle : IsOptimalOracle (Fin 60) (Fin 180), IsValidMatchingOracle oracle →
        alg4ExpectedWelfare inst oracle < inst.opt / (4 * Real.exp 1)) := by
  have hB : 7 * ((60 : ℕ) : ℝ) ≤ (14400000 : ℝ) := by norm_num
  let inst := blockerInstance 60 14400000 hB
  refine ⟨inst,
    fun i s _ => blockerInstance_unitDemand hB i s,
    fun i X => blockerInstance_subadditive hB i X,
    fun i => blockerInstance_separable hB i,
    fun oracle horacle => ?_⟩
  have he_gt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he_lt : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hk2 : Nat.floor (((60 : ℕ) : ℝ) / (2 * Real.exp 1)) = 11 := by
    rw [Nat.floor_eq_iff (by positivity)]
    constructor
    · rw [le_div_iff₀ (by positivity)]; norm_num; linarith
    · rw [div_lt_iff₀ (by positivity)]; norm_num; linarith
  have hub := blocker_twoPhase_expected_welfare_le (n := 60) (by omega) hB horacle
    (k₁ := 30) (k₂ := 11) (by omega)
  have halg4 : alg4ExpectedWelfare inst oracle =
      expectPerm (fun σ => welfare (fun i X => blockerVal 60 14400000 i X (fun _ => 1))
        (twoPhaseRei19Alloc (fun i X => blockerVal 60 14400000 i X (fun _ => 1))
          oracle 30 11 σ)) := by
    rw [alg4ExpectedWelfare_eq_expectPerm]
    congr 1
    funext σ
    rw [hk2]
    rfl
  have hopt_ge : (14400000 : ℝ) ≤ inst.opt := blockerInstance_opt_ge (by omega) hB
  have hgap : 4 * ((60 : ℕ) : ℝ) ^ 2 + (14400000 + ((60 : ℕ) : ℝ)) / ((11 + 1 : ℕ) : ℝ) <
      (14400000 : ℝ) / (4 * Real.exp 1) := by
    rw [lt_div_iff₀ (by positivity)]
    norm_num
    linarith
  have hdiv : (14400000 : ℝ) / (4 * Real.exp 1) ≤ inst.opt / (4 * Real.exp 1) :=
    div_le_div_of_nonneg_right hopt_ge (by positivity)
  rw [halg4]
  exact hub.trans_lt (hgap.trans_le hdiv)

/-- Stronger Case-2 refutation of Theorem 4 (`thm:secretary-truthful`): Algorithm 4
(`alg:secretary-mechanism`) is NOT `c`-competitive for ANY constant `c > 0`, for EVERY valid
optimal-matching oracle, even on separable, subadditive-over-signals, unit-demand instances. -/
theorem disproof_alg4_no_const_approx {c : ℝ} (hc : 0 < c) :
    ∃ (n m : ℕ) (inst : InterdependentInstance (Fin n) (Fin m)),
      3 ≤ n ∧
      (∀ i s, IsNonnegSignal s → IsUnitDemand (fun X => inst.val i X s)) ∧
      (∀ i X, IsSubadditiveOverSignals (inst.val i X)) ∧
      (∀ i, IsSeparableOverSignals i (inst.val i)) ∧
      (∀ oracle : IsOptimalOracle (Fin n) (Fin m), IsValidMatchingOracle oracle →
        alg4ExpectedWelfare inst oracle < inst.opt / c) := by
  let n : ℕ := max 6 (Nat.ceil (18 * c))
  have hn6 : 6 ≤ n := le_max_left _ _
  have hn_ge_c : 18 * c ≤ (n : ℝ) :=
    (Nat.le_ceil (18 * c)).trans (by exact_mod_cast le_max_right 6 _)
  let B : ℝ := max (7 * (n : ℝ)) (12 * c * (n : ℝ) ^ 2)
  have hB7 : 7 * (n : ℝ) ≤ B := le_max_left _ _
  have hBc : 12 * c * (n : ℝ) ^ 2 ≤ B := le_max_right _ _
  let inst := blockerInstance n B hB7
  refine ⟨n, 3 * n, inst, by omega,
    fun i s _ => blockerInstance_unitDemand hB7 i s,
    fun i X => blockerInstance_subadditive hB7 i X,
    fun i => blockerInstance_separable hB7 i,
    fun oracle horacle => ?_⟩
  let k₁ := n / 2
  let k₂ := Nat.floor ((n : ℝ) / (2 * Real.exp 1))
  have he_gt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he_lt : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hk_lt : k₁ + k₂ < n := by
    have hk2_lt_half : (n : ℝ) / (2 * Real.exp 1) < ((n - k₁ : ℕ) : ℝ) := by
      rw [div_lt_iff₀ (by positivity)]
      have hnat : n ≤ 2 * (n - k₁) := by omega
      have hr : (n : ℝ) ≤ 2 * ((n - k₁ : ℕ) : ℝ) := by exact_mod_cast hnat
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
      nlinarith
    have hk2_lt_nat : k₂ < n - k₁ :=
      (Nat.floor_lt (div_nonneg (Nat.cast_nonneg n) (by positivity))).2 hk2_lt_half
    omega
  have hub := blocker_twoPhase_expected_welfare_le (by omega) hB7 horacle hk_lt
  have halg4 : alg4ExpectedWelfare inst oracle =
      expectPerm (fun σ => welfare (fun i X => blockerVal n B i X (fun _ => 1))
        (twoPhaseRei19Alloc (fun i X => blockerVal n B i X (fun _ => 1)) oracle k₁ k₂ σ)) := rfl
  have hopt_ge : B ≤ inst.opt := blockerInstance_opt_ge (by omega) hB7
  have hk2_gt : 3 * c < ((k₂ + 1 : ℕ) : ℝ) := by
    have hfl : (n : ℝ) / (2 * Real.exp 1) < ((k₂ + 1 : ℕ) : ℝ) := by
      push_cast; exact Nat.lt_floor_add_one _
    have h3c : 3 * c < (n : ℝ) / (2 * Real.exp 1) := by
      rw [lt_div_iff₀ (by positivity)]
      nlinarith
    linarith
  have hB_pos : 0 < B := by positivity
  have hn_pos : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn6
  have hterm1 : (B + (n : ℝ)) / ((k₂ + 1 : ℕ) : ℝ) < (B + (n : ℝ)) / (3 * c) :=
    div_lt_div_of_pos_left (by positivity) (by positivity) hk2_gt
  have hterm2 : 4 * (n : ℝ) ^ 2 + (n : ℝ) / (3 * c) < (2 / 3 : ℝ) * (B / c) := by
    have hn_le_n2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have h1 : 4 * (n : ℝ) ^ 2 ≤ B / (3 * c) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have h2 : (n : ℝ) / (3 * c) < B / (3 * c) := by
      refine div_lt_div_of_pos_right ?_ (by positivity)
      linarith
    have hsum : B / (3 * c) + B / (3 * c) = (2 / 3 : ℝ) * (B / c) := by ring
    linarith
  have hsplit : (B + (n : ℝ)) / (3 * c) = B / (3 * c) + (n : ℝ) / (3 * c) := by ring
  have htot : 4 * (n : ℝ) ^ 2 + (B + (n : ℝ)) / ((k₂ + 1 : ℕ) : ℝ) < B / c := by
    have : B / (3 * c) + (2 / 3 : ℝ) * (B / c) = B / c := by ring
    linarith
  have hdiv : B / c ≤ inst.opt / c := div_le_div_of_nonneg_right hopt_ge hc.le
  rw [halg4]
  exact hub.trans_lt (htot.trans_le hdiv)

end BlockerCounterexample

section NonVacuityWitnesses

/-- Non-degenerate joint non-vacuity witness for **Theorem 1** (`thm_secretary_algo_2e`),
**Theorem 2** (`thm_secretary_algo_XOSoS`), **Lemma 1** (`lem_xos_items_prob`), **Lemma 2**
(`lem_4_approx_random_sampling`), and **Lemma 3** (`lem_truthful`):
a 3-agent, 2-item genuinely interdependent instance with distinct positive signals `s = (1, 2, 3)`
and additive-over-signals, unit-demand valuations `v_i(X, s) = max_{j ∈ X} (∑_{k} s_k)` satisfying
ALL hypotheses simultaneously with `OPT = 12 > 0`, together with valid/local oracles. -/
theorem nonvacuity_section3_and_4 :
    ∃ (inst : InterdependentInstance (Fin 3) (Fin 2))
      (f : Fin 3 → Finset (Fin 2) → ℝ → ℝ)
      (g : Fin 3 → Finset (Fin 2) → (Fin 3 → ℝ) → ℝ)
      (optOracle matchOracle : IsOptimalOracle (Fin 3) (Fin 2)),
      0 < inst.opt ∧
      (∀ i s, IsNonnegSignal s → IsUnitDemand (fun X => inst.val i X s)) ∧
      (∀ i s, IsNonnegSignal s → IsXOSOverItems (fun X => inst.val i X s)) ∧
      (∀ i X, IsSubadditiveOverSignals (inst.val i X)) ∧
      (∀ i X, IsXOSOverSignals (inst.val i X)) ∧
      (∀ i X s s', (∀ j ≠ i, s j = s' j) → g i X s = g i X s') ∧
      (∀ i X s, IsNonnegSignal s → inst.val i X s = f i X (s i) + g i X s) ∧
      IsValidOptOracle optOracle ∧
      IsLocalMatchingOracle matchOracle := by
  let v : Fin 3 → Finset (Fin 2) → (Fin 3 → ℝ) → ℝ :=
    fun _ X s => if X.Nonempty then ∑ k : Fin 3, s k else 0
  let s₀ : Fin 3 → ℝ := ![1, 2, 3]
  let inst : InterdependentInstance (Fin 3) (Fin 2) :=
    { val := v
      signal := s₀
      signal_nonneg := fun i => by fin_cases i <;> simp [s₀]
      val_nonneg := fun _ X s hs => by
        dsimp only [v]; split_ifs
        · exact Finset.sum_nonneg fun k _ => hs k
        · exact le_rfl
      val_mono_bundle := fun _ s hs X Y hXY => by
        dsimp only [v]
        by_cases hX : X.Nonempty
        · have hY : Y.Nonempty := hX.mono hXY
          simp [hX, hY]
        · simp only [hX, ↓reduceIte]
          split_ifs
          · exact Finset.sum_nonneg fun k _ => hs k
          · exact le_rfl
      val_mono_signal := fun _ X s s' _ hss' => by
        dsimp only [v]
        split_ifs
        · exact Finset.sum_le_sum fun k _ => hss' k
        · exact le_rfl }
  let f : Fin 3 → Finset (Fin 2) → ℝ → ℝ := fun _ X x => if X.Nonempty then x else 0
  let g : Fin 3 → Finset (Fin 2) → (Fin 3 → ℝ) → ℝ :=
    fun i X s => if X.Nonempty then ∑ k ∈ Finset.univ.erase i, s k else 0
  have hud : ∀ i s, IsNonnegSignal s → IsUnitDemand (fun X => inst.val i X s) := by
    intro i s hs
    have hsum_nn : 0 ≤ ∑ k : Fin 3, s k := Finset.sum_nonneg fun k _ => hs k
    refine ⟨fun _ => ∑ k : Fin 3, s k, fun _ => hsum_nn, fun X => ?_⟩
    dsimp only [inst, v]
    rcases X.eq_empty_or_nonempty with rfl | hne
    · simp
    · simp only [hne, ↓reduceIte]
      obtain ⟨j, hj, hjeq⟩ := exists_mem_unitDemandValuation_eq (fun _ => hsum_nn) hne
      exact hjeq.symm
  refine ⟨inst, f, g, canonicalOptOracle, canonicalLocalMatchingOracle, ?_, hud,
    fun i s hs => (hud i s hs).isXOSOverItems, ?_, ?_, ?_, ?_,
    canonicalOptOracle_valid, canonicalLocalMatchingOracle_valid⟩
  · -- `inst.opt ≥ 12 > 0` (give `{0}` to agent 0 and `{1}` to agent 1).
    let a : Allocation (Fin 3) (Fin 2) :=
      { bundle := fun i => if i = 0 then {0} else if i = 1 then {1} else ∅
        disjoint := fun i₁ i₂ hne => by
          dsimp only [Function.onFun]
          fin_cases i₁ <;> fin_cases i₂ <;> simp_all }
    have hfeas : IsFeasibleOn Finset.univ Finset.univ a :=
      ⟨fun _ _ => Finset.subset_univ _, fun _ h => (h (Finset.mem_univ _)).elim⟩
    have hw : welfareOn Finset.univ (fun i X => inst.val i X inst.signal) a = 12 := by
      rw [welfareOn_eq_sum, Fin.sum_univ_three]
      simp [a, inst, v, Fin.sum_univ_three, s₀]
      norm_num
    have hle : (12 : ℝ) ≤ inst.opt := by
      rw [← hw, InterdependentInstance.opt_eq]
      exact welfareOn_le_optWelfare hfeas
    linarith
  · -- Subadditivity over signals.
    intro _ X s _ S
    dsimp only [inst, v]
    by_cases hX : X.Nonempty
    · simp only [hX, ↓reduceIte]
      have hsplit : ∑ k : Fin 3, s k =
          ∑ k : Fin 3, restrictSignal s S k +
            ∑ k : Fin 3, restrictSignal s (Finset.univ \ S) k := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : k ∈ S <;> simp [hk]
      linarith
    · simp [hX]
  · -- XOS over signals.
    intro _ X μ s hs
    dsimp only [inst, v]
    by_cases hX : X.Nonempty
    · simp only [hX, ↓reduceIte]
      have hlin : ∑ S : Finset (Fin 3), (μ S).toReal * ∑ k : Fin 3, restrictSignal s S k =
          ∑ k : Fin 3, s k * ∑ S : Finset (Fin 3) with k ∈ S, (μ S).toReal := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun S _ => ?_
        by_cases hk : k ∈ S <;> simp [hk, mul_comm]
      rw [hlin, Finset.sum_mul]
      refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
        (Finset.inf'_le _ (Finset.mem_univ k)) (hs k)
    · simp [hX]
  · -- `g i` does not depend on coordinate `i`.
    intro i X s s' h
    dsimp only [g]
    split_ifs
    · exact Finset.sum_congr rfl fun k hk => h k (Finset.mem_erase.1 hk).1
    · rfl
  · -- Separability `v i X s = f i X (s i) + g i X s`.
    intro i X s _
    dsimp only [inst, v, f, g]
    split_ifs
    · exact (Finset.add_sum_erase Finset.univ s (Finset.mem_univ i)).symm
    · simp

/-- Non-degenerate joint non-vacuity witness for **Section 3.3 Framework**
(`framework_4alpha_competitive`): the canonical `1`-competitive (offline-optimal) classic
algorithm instantiates `ClassicSecretaryAlg` on the 3-agent interdependent witness above, yielding
strictly positive expected welfare `≥ OPT / 4`. -/
theorem nonvacuity_framework :
    ∃ (inst : InterdependentInstance (Fin 3) (Fin 2))
      (alg : ClassicSecretaryAlg (3 - 3 / 2) 2)
      (P : (Fin (3 - 3 / 2) → Finset (Fin 2) → ℝ) → Prop),
      0 < inst.opt ∧
      (∀ i X, IsSubadditiveOverSignals (inst.val i X)) ∧
      alg.IsCompetitive P 1 ∧
      (∀ (Ahat : Finset (Fin 3)) (e : Fin (3 - 3 / 2) ≃ { x : Fin 3 // x ∉ Ahat }),
        P (fun j X => proxyVal inst Ahat (e j).1 X)) ∧
      inst.opt / (4 * 1) ≤ frameworkExpectedWelfare inst alg := by
  obtain ⟨inst, _, _, _, _, hopt_pos, _, _, hsub, _, _, _, _, _⟩ := nonvacuity_section3_and_4
  let alg : ClassicSecretaryAlg (3 - 3 / 2) 2 :=
    { run := fun w _ => canonicalOptOracle Finset.univ w Finset.univ }
  have hcomp : alg.IsCompetitive (fun _ => True) 1 := by
    intro w _
    rw [div_one]
    have hconst : ∀ π : Equiv.Perm (Fin (3 - 3 / 2)),
        welfare w (alg.run w π) = optWelfare Finset.univ w Finset.univ := fun _ =>
      (optWelfare_eq_of_isOptimal (canonicalOptOracle_valid Finset.univ w Finset.univ)).symm
    simp_rw [hconst, expectPerm_const]
    exact le_rfl
  exact ⟨inst, alg, fun _ => True, hopt_pos, hsub, hcomp, fun _ _ => trivial,
    framework_4alpha_competitive (by omega) inst hsub alg (fun _ => True) one_pos hcomp
      (fun _ _ => trivial)⟩

end NonVacuityWitnesses

end Papers.arxiv_2507_23500
