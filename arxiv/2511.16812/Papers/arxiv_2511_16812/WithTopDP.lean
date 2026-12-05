module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven van den Broek, Marc van Kreveld,
   Wouter Meulemans, Arjen Simons, "Minimizing Vertical Length in Linked Bar Charts",
   arXiv:2511.16812, https://arxiv.org/abs/2511.16812. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Fin

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max

/-!
# `WithTop ℝ` Infimum Algebra and `TimeM ℕ` Combinators

Provides reusable `WithTop ℝ` infimum and `TimeM ℕ` dynamic-programming combinators for handling
feasible and infeasible boundary-parameter states cleanly (without sentinel constants):

- `finsetInfTop`: minimum of `f : α → WithTop ℝ` over any `Finset α`, returning `⊤` on `∅`, with
  union, `biUnion`, image, additive distribution, and Cartesian-product factoring laws.
- `evalTable1DTop`, `evalTable2DTop`, `minOverFinSuccTop`: verified `TimeM ℕ` combinators over
  `WithTop ℝ`.

Used by `ForestPlusDL` (Theorem 2) and `TreewidthFPT` (Lemmas 5–6, Theorem 3).
-/

public section

open Cslib.Algorithms.Lean

namespace Papers.arxiv_2511_16812

/-! ### 1. `finsetInfTop` and Algebraic Distribution Laws -/

/-- Minimum of `f : α → WithTop ℝ` over a finite set `s`, returning `⊤` when `s = ∅`. -/
noncomputable def finsetInfTop {α : Type*} (s : Finset α) (f : α → WithTop ℝ) : WithTop ℝ :=
  if h : s.Nonempty then s.inf' h f else ⊤

/-- `finsetInfTop` over the empty set is `⊤`. -/
lemma finsetInfTop_empty {α : Type*} (f : α → WithTop ℝ) :
    finsetInfTop (∅ : Finset α) f = ⊤ := by
  unfold finsetInfTop
  simp

/-- `finsetInfTop` over a singleton is `f a`. -/
lemma finsetInfTop_singleton {α : Type*} (a : α) (f : α → WithTop ℝ) :
    finsetInfTop {a} f = f a := by
  unfold finsetInfTop
  simp

/-- Every element of `s` bounds `finsetInfTop s f` from above. -/
lemma finsetInfTop_le {α : Type*} {s : Finset α} {f : α → WithTop ℝ} {a : α} (ha : a ∈ s) :
    finsetInfTop s f ≤ f a := by
  unfold finsetInfTop
  rw [dite_eq_left ⟨a, ha⟩]
  exact Finset.inf'_le f ha

/-- Lower bound characterization of `finsetInfTop`. -/
lemma le_finsetInfTop {α : Type*} {s : Finset α} {f : α → WithTop ℝ} {c : WithTop ℝ}
    (hc : ∀ a ∈ s, c ≤ f a) : c ≤ finsetInfTop s f := by
  unfold finsetInfTop
  split_ifs with hs
  · exact Finset.le_inf' hs f hc
  · exact le_top

/-- Congruence for `finsetInfTop`. -/
lemma finsetInfTop_congr {α : Type*} {s₁ s₂ : Finset α} (hs : s₁ = s₂)
    {f g : α → WithTop ℝ} (hfg : ∀ a ∈ s₂, f a = g a) :
    finsetInfTop s₁ f = finsetInfTop s₂ g := by
  subst hs
  apply le_antisymm
  · exact le_finsetInfTop fun a ha => (finsetInfTop_le ha).trans (hfg a ha).le
  · exact le_finsetInfTop fun a ha => (finsetInfTop_le ha).trans (hfg a ha).symm.le

/-- `finsetInfTop` on a nonempty finset of finite real values agrees with `Finset.inf'`. -/
lemma finsetInfTop_coe {α : Type*} {s : Finset α} (hs : s.Nonempty) (f : α → ℝ) :
    finsetInfTop s (fun a => (f a : WithTop ℝ)) = ((s.inf' hs f : ℝ) : WithTop ℝ) := by
  apply le_antisymm
  · obtain ⟨a, ha, hfa⟩ := Finset.exists_mem_eq_inf' hs f
    rw [hfa]
    exact finsetInfTop_le ha
  · refine le_finsetInfTop fun a ha => ?_
    exact WithTop.coe_le_coe.2 (Finset.inf'_le f ha)

/-- `finsetInfTop` over a union is the `min` of the two infima. -/
lemma finsetInfTop_union {α : Type*} [DecidableEq α] (s₁ s₂ : Finset α) (f : α → WithTop ℝ) :
    finsetInfTop (s₁ ∪ s₂) f = min (finsetInfTop s₁ f) (finsetInfTop s₂ f) := by
  apply le_antisymm
  · refine le_min ?_ ?_
    · exact le_finsetInfTop fun a ha => finsetInfTop_le (Finset.mem_union_left _ ha)
    · exact le_finsetInfTop fun a ha => finsetInfTop_le (Finset.mem_union_right _ ha)
  · refine le_finsetInfTop fun a ha => ?_
    rcases Finset.mem_union.1 ha with h | h
    · exact (min_le_left _ _).trans (finsetInfTop_le h)
    · exact (min_le_right _ _).trans (finsetInfTop_le h)

/-- `finsetInfTop` over a `biUnion` equals the iterated `finsetInfTop`. -/
lemma finsetInfTop_biUnion {α β : Type*} [DecidableEq β] (s : Finset α) (g : α → Finset β)
    (f : β → WithTop ℝ) :
    finsetInfTop (s.biUnion g) f = finsetInfTop s (fun a => finsetInfTop (g a) f) := by
  apply le_antisymm
  · exact le_finsetInfTop fun a ha => le_finsetInfTop fun b hb =>
      finsetInfTop_le (Finset.mem_biUnion.2 ⟨a, ha, hb⟩)
  · refine le_finsetInfTop fun b hb => ?_
    obtain ⟨a, ha, hba⟩ := Finset.mem_biUnion.1 hb
    exact (finsetInfTop_le ha).trans (finsetInfTop_le hba)

/-- `finsetInfTop` over an image equals `finsetInfTop` of the composition. -/
lemma finsetInfTop_image {α β : Type*} [DecidableEq β] (s : Finset α) (g : α → β)
    (f : β → WithTop ℝ) :
    finsetInfTop (s.image g) f = finsetInfTop s (fun a => f (g a)) := by
  apply le_antisymm
  · exact le_finsetInfTop fun a ha => finsetInfTop_le (Finset.mem_image_of_mem g ha)
  · refine le_finsetInfTop fun b hb => ?_
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    exact finsetInfTop_le ha

/-- Left addition distributes over `min` in `WithTop ℝ`. -/
lemma withTop_add_min (a b c : WithTop ℝ) : a + min b c = min (a + b) (a + c) := by
  cases a with
  | top => simp
  | coe a =>
    cases b with
    | top => simp
    | coe b =>
      cases c with
      | top => simp
      | coe c =>
        simp only [← WithTop.coe_min, ← WithTop.coe_add, WithTop.coe_eq_coe]
        exact add_min a b c

/-- Left addition distributes over `finsetInfTop` in `WithTop ℝ`. -/
lemma finsetInfTop_add_left {α : Type*} (s : Finset α) (c : WithTop ℝ) (f : α → WithTop ℝ) :
    c + finsetInfTop s f = finsetInfTop s (fun a => c + f a) := by
  cases c with
  | top =>
    unfold finsetInfTop
    split_ifs with hs
    · have htop : ∀ a ∈ s, (⊤ : WithTop ℝ) + f a = ⊤ := fun a _ => top_add _
      have h1 : (⊤ : WithTop ℝ) + s.inf' hs f = ⊤ := top_add _
      rw [h1]
      exact (le_antisymm le_top (Finset.le_inf' hs _ fun a ha => by rw [htop a ha])).symm
    · simp
  | coe c =>
    apply le_antisymm
    · refine le_finsetInfTop fun a ha => ?_
      exact add_le_add_right (finsetInfTop_le ha) _
    · unfold finsetInfTop
      split_ifs with hs
      · obtain ⟨a, ha, hfa⟩ := Finset.exists_mem_eq_inf' hs f
        rw [hfa]
        exact Finset.inf'_le (fun x => (c : WithTop ℝ) + f x) ha
      · simp

/-- Right addition distributes over `finsetInfTop` in `WithTop ℝ`. -/
lemma finsetInfTop_add_right {α : Type*} (s : Finset α) (f : α → WithTop ℝ) (c : WithTop ℝ) :
    finsetInfTop s f + c = finsetInfTop s (fun a => f a + c) := by
  rw [add_comm, finsetInfTop_add_left]
  exact finsetInfTop_congr rfl fun a _ => add_comm _ _

/-- `finsetInfTop` over a Cartesian product of an additive objective factors as a sum. -/
lemma finsetInfTop_product {α β : Type*} (s₁ : Finset α) (s₂ : Finset β)
    (f : α → WithTop ℝ) (g : β → WithTop ℝ) :
    finsetInfTop (s₁ ×ˢ s₂) (fun p => f p.1 + g p.2) =
      finsetInfTop s₁ f + finsetInfTop s₂ g := by
  apply le_antisymm
  · rw [finsetInfTop_add_right]
    refine le_finsetInfTop fun a ha => ?_
    rw [finsetInfTop_add_left]
    refine le_finsetInfTop fun b hb => ?_
    exact finsetInfTop_le (a := (a, b)) (Finset.mem_product.2 ⟨ha, hb⟩)
  · refine le_finsetInfTop fun p hp => ?_
    obtain ⟨ha, hb⟩ := Finset.mem_product.1 hp
    exact add_le_add (finsetInfTop_le ha) (finsetInfTop_le hb)

/-- Monotonicity of `finsetInfTop` under subset inclusion. -/
lemma finsetInfTop_anti {α : Type*} {s₁ s₂ : Finset α} (hsub : s₁ ⊆ s₂)
    (f : α → WithTop ℝ) : finsetInfTop s₂ f ≤ finsetInfTop s₁ f :=
  le_finsetInfTop fun _ ha => finsetInfTop_le (hsub ha)

/-! ### 2. `TimeM ℕ` Table-Evaluation and Minimization Combinators over `WithTop ℝ` -/

/-- Evaluates a 1D table `f : Fin k → TimeM ℕ (WithTop ℝ)` over the first `m ≤ k` entries. -/
noncomputable def evalTable1DTop {k : ℕ} (f : Fin k → TimeM ℕ (WithTop ℝ)) :
    (m : ℕ) → m ≤ k → TimeM ℕ (Fin k → WithTop ℝ)
  | 0, _ => pure fun _ => ⊤
  | m + 1, hm => do
    let prev ← evalTable1DTop f m (Nat.le_of_succ_le hm)
    let v ← f ⟨m, hm⟩
    pure fun j => if j.val = m then v else prev j

/-- Exact time of `evalTable1DTop`. -/
lemma evalTable1DTop_time {k : ℕ} (f : Fin k → TimeM ℕ (WithTop ℝ)) (m : ℕ) (hm : m ≤ k) :
    (evalTable1DTop f m hm).time = ∑ j : Fin m, (f ⟨j.val, lt_of_lt_of_le j.isLt hm⟩).time := by
  induction m with
  | zero => simp [evalTable1DTop]
  | succ m ih =>
    simp only [evalTable1DTop, TimeM.time_bind, TimeM.time_pure, add_zero,
      ih (Nat.le_of_succ_le hm), Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]

/-- Exact return values of `evalTable1DTop`. -/
lemma evalTable1DTop_ret {k : ℕ} (f : Fin k → TimeM ℕ (WithTop ℝ)) (m : ℕ) (hm : m ≤ k)
    (j : Fin k) (hj : j.val < m) :
    (evalTable1DTop f m hm).ret j = (f j).ret := by
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [evalTable1DTop, TimeM.ret_bind, TimeM.ret_pure]
    by_cases hjm : j.val = m
    · rw [ite_eq_left hjm]
      congr 2
      exact Fin.ext hjm.symm
    · rw [ite_eq_right hjm]
      exact ih (Nat.le_of_succ_le hm) (by omega)

/-- Evaluates a 2D table `f : Fin a → Fin b → TimeM ℕ (WithTop ℝ)` over the first `m ≤ a` rows. -/
noncomputable def evalTable2DTop {a b : ℕ} (f : Fin a → Fin b → TimeM ℕ (WithTop ℝ)) :
    (m : ℕ) → m ≤ a → TimeM ℕ (Fin a → Fin b → WithTop ℝ)
  | 0, _ => pure fun _ _ => ⊤
  | m + 1, hm => do
    let prev ← evalTable2DTop f m (Nat.le_of_succ_le hm)
    let row ← evalTable1DTop (f ⟨m, hm⟩) b le_rfl
    pure fun i => if i.val = m then row else prev i

/-- Exact time of `evalTable2DTop`. -/
lemma evalTable2DTop_time {a b : ℕ} (f : Fin a → Fin b → TimeM ℕ (WithTop ℝ))
    (m : ℕ) (hm : m ≤ a) :
    (evalTable2DTop f m hm).time =
      ∑ i : Fin m, ∑ j : Fin b, (f ⟨i.val, lt_of_lt_of_le i.isLt hm⟩ j).time := by
  induction m with
  | zero => simp [evalTable2DTop]
  | succ m ih =>
    simp only [evalTable2DTop, TimeM.time_bind, TimeM.time_pure, add_zero,
      ih (Nat.le_of_succ_le hm), evalTable1DTop_time, Fin.sum_univ_castSucc, Fin.val_castSucc,
      Fin.val_last]

/-- Exact return values of `evalTable2DTop`. -/
lemma evalTable2DTop_ret {a b : ℕ} (f : Fin a → Fin b → TimeM ℕ (WithTop ℝ))
    (m : ℕ) (hm : m ≤ a) (i : Fin a) (hi : i.val < m) (j : Fin b) :
    (evalTable2DTop f m hm).ret i j = (f i j).ret := by
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [evalTable2DTop, TimeM.ret_bind, TimeM.ret_pure]
    by_cases him : i.val = m
    · rw [ite_eq_left him]
      have hrow := evalTable1DTop_ret (f ⟨m, hm⟩) b le_rfl j j.isLt
      rw [hrow]
      congr 2
      exact Fin.ext him.symm
    · rw [ite_eq_right him]
      exact ih (Nat.le_of_succ_le hm) (by omega)

private noncomputable def minOverFinTopAux {k : ℕ} (f : Fin k → TimeM ℕ (WithTop ℝ)) :
    (m : ℕ) → m < k → TimeM ℕ (WithTop ℝ)
  | 0, hm => f ⟨0, hm⟩
  | m + 1, hm => do
    let acc ← minOverFinTopAux f m (Nat.lt_of_succ_lt hm)
    let v ← f ⟨m + 1, hm⟩
    TimeM.tick 1
    pure (min acc v)

private lemma minOverFinTopAux_time {k : ℕ} (f : Fin k → TimeM ℕ (WithTop ℝ)) (m : ℕ)
    (hm : m < k) :
    (minOverFinTopAux f m hm).time =
      m + ∑ j : Fin (m + 1), (f ⟨j.val, by omega⟩).time := by
  induction m with
  | zero => simp [minOverFinTopAux]
  | succ m ih =>
    simp only [minOverFinTopAux, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero,
      ih (Nat.lt_of_succ_lt hm), Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
    omega

private lemma minOverFinTopAux_ret {k : ℕ} (f : Fin k → TimeM ℕ (WithTop ℝ)) (m : ℕ)
    (hm : m < k) :
    (minOverFinTopAux f m hm).ret =
      finsetInfTop (Finset.univ.filter fun j : Fin k => j.val ≤ m) (fun j => (f j).ret) := by
  induction m with
  | zero =>
    simp only [minOverFinTopAux]
    apply le_antisymm
    · refine le_finsetInfTop fun j hj => ?_
      have hjm : j.val ≤ 0 := (Finset.mem_filter.1 hj).2
      have hjeq : j = ⟨0, hm⟩ := Fin.ext (show j.val = 0 by omega)
      rw [hjeq]
    · exact finsetInfTop_le (Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.zero_le 0⟩)
  | succ m ih =>
    simp only [minOverFinTopAux, TimeM.ret_bind, TimeM.ret_pure, ih (Nat.lt_of_succ_lt hm)]
    apply le_antisymm
    · refine le_finsetInfTop fun j hj => ?_
      have hjm : j.val ≤ m + 1 := (Finset.mem_filter.1 hj).2
      by_cases hle : j.val ≤ m
      · exact (min_le_left _ _).trans
          (finsetInfTop_le (Finset.mem_filter.2 ⟨Finset.mem_univ j, hle⟩))
      · have hjeq : j = ⟨m + 1, hm⟩ := Fin.ext (show j.val = m + 1 by omega)
        subst hjeq
        exact min_le_right _ _
    · refine le_min ?_ ?_
      · exact le_finsetInfTop fun j hj => finsetInfTop_le
          (Finset.mem_filter.2 ⟨Finset.mem_univ j, Nat.le_succ_of_le (Finset.mem_filter.1 hj).2⟩)
      · exact finsetInfTop_le (Finset.mem_filter.2 ⟨Finset.mem_univ _, le_rfl⟩)

/-- Exact minimum of `f : Fin (d + 1) → TimeM ℕ (WithTop ℝ)` over all `Fin (d + 1)`. -/
noncomputable def minOverFinSuccTop {d : ℕ} (f : Fin (d + 1) → TimeM ℕ (WithTop ℝ)) :
    TimeM ℕ (WithTop ℝ) :=
  minOverFinTopAux f d (Nat.lt_succ_self d)

/-- Exact time of `minOverFinSuccTop`. -/
lemma minOverFinSuccTop_time {d : ℕ} (f : Fin (d + 1) → TimeM ℕ (WithTop ℝ)) :
    (minOverFinSuccTop f).time = d + ∑ j : Fin (d + 1), (f j).time := by
  simpa [minOverFinSuccTop] using minOverFinTopAux_time f d (Nat.lt_succ_self d)

/-- Exact return value of `minOverFinSuccTop`. -/
lemma minOverFinSuccTop_ret {d : ℕ} (f : Fin (d + 1) → TimeM ℕ (WithTop ℝ)) :
    (minOverFinSuccTop f).ret = finsetInfTop Finset.univ (fun j => (f j).ret) := by
  have huniv : (Finset.univ.filter fun j : Fin (d + 1) => j.val ≤ d) = Finset.univ := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
  simpa [minOverFinSuccTop, huniv] using minOverFinTopAux_ret f d (Nat.lt_succ_self d)

end Papers.arxiv_2511_16812
