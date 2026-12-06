module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Dupre la Tour, Kaito Fujii,
   "Discrepancy And Fair Division For Non-Additive Valuations", arXiv:2509.16802,
   https://arxiv.org/abs/2509.16802. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_16802.Defs
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.List.TFAE

import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2509_16802.ConsensusHalving
import Papers.arxiv_2509_16802.Rounding

/-!
# Envy-Freeness With Subsidies

Formalizes Section 5 (`lem:HalpernShah`, `lem:subsidydiscrepancy`, `cor:subsidyintro`) of
arXiv:2509.16802, plus non-degenerate intended-domain non-vacuity witnesses for all headline
theorems:

- `halpern_shah_envy_freeability`: equivalence of envy-freeability, welfare maximization over
  bundle permutations, and absence of positive-weight cycles in the envy graph (`lem:HalpernShah`,
  `main.tex:517-526`).
- `minimalPayment`, `isEnvyFreeWithPayments_minimalPayment`,
  `minimalPayment_le_of_isEnvyFreeWithPayments`, `exists_minimalPayment_eq_zero`: characterization
  of the componentwise minimal envy-free payment vector via maximum-weight paths (`main.tex:528`).
- `subsidy_bounded_by_discrepancy`: existence of a complete envy-freeable allocation and payment
  vector with `p_i ≤ disc(V, n)` and `∑_i p_i ≤ (n - 1) * disc(V, n)` (`lem:subsidydiscrepancy`,
  `main.tex:533-545`).
- `subsidy_prime_power_bound`: for any prime power `n` and `n` valuations with marginals bounded
  by `1`, total subsidy at most `4 * √2 * n * √(n * log n)` (`cor:subsidyintro`,
  `main.tex:115-117, 547-549`).
-/

public section

namespace Papers.arxiv_2509_16802

open scoped BigOperators
open Cslib.GameTheory.FairDivision.Indivisible

/-! ### 1. Graph Walks, Cycles, and Simple Paths in the Envy Graph -/

private theorem walkWeight_append_singleton {α : Type*} (w : α → α → ℝ) :
    ∀ (l : List α) (hl : l ≠ []) (z : α),
      walkWeight w (l ++ [z]) = walkWeight w l + w (l.getLast hl) z
  | [], hl, _ => absurd rfl hl
  | [u], _, z => by simp
  | u :: v :: rest, _, z => by
    have hne : v :: rest ≠ [] := List.cons_ne_nil v rest
    have ih := walkWeight_append_singleton w (v :: rest) hne z
    simp only [List.cons_append, walkWeight_cons_cons, List.getLast_cons hne] at ih ⊢
    linarith

private theorem exists_split_of_not_nodup {α : Type*} :
    ∀ (l : List α), ¬ l.Nodup →
      ∃ (l₁ l₂ l₃ : List α) (x : α), l = l₁ ++ x :: l₂ ++ x :: l₃
  | [], h => absurd List.nodup_nil h
  | a :: rest, h => by
    classical
    rw [List.nodup_cons] at h
    by_cases hmem : a ∈ rest
    · obtain ⟨l₂, l₃, rfl⟩ := List.append_of_mem hmem
      exact ⟨[], l₂, l₃, a, by simp⟩
    · have hrest : ¬ rest.Nodup := fun hn ↦ h ⟨hmem, hn⟩
      obtain ⟨l₁, l₂, l₃, x, rfl⟩ := exists_split_of_not_nodup rest hrest
      exact ⟨a :: l₁, l₂, l₃, x, by simp⟩

private theorem cycleWeight_split {α : Type*} (w : α → α → ℝ)
    (l₁ l₂ l₃ : List α) (x : α) :
    cycleWeight w (l₁ ++ x :: l₂ ++ x :: l₃) =
      cycleWeight w (x :: l₂) + cycleWeight w (l₁ ++ x :: l₃) := by
  cases l₁ with
  | nil =>
    simp only [List.nil_append, cycleWeight_cons, List.cons_append]
    have h1 := walkWeight_append_cons w (x :: l₂) x (l₃ ++ [x])
    simp only [List.cons_append, List.append_assoc] at h1 ⊢
    exact h1
  | cons a rest =>
    simp only [List.cons_append, cycleWeight_cons, List.append_assoc]
    have h1 := walkWeight_append_cons w (a :: rest) x (l₂ ++ x :: (l₃ ++ [a]))
    have h2 := walkWeight_append_cons w (x :: l₂) x (l₃ ++ [a])
    have h3 := walkWeight_append_cons w (a :: rest) x (l₃ ++ [a])
    simp only [List.cons_append] at h1 h2 h3 ⊢
    linarith

private theorem walkWeight_split_cycle {α : Type*} (w : α → α → ℝ)
    (l₁ l₂ l₃ : List α) (x : α) :
    walkWeight w (l₁ ++ x :: l₂ ++ x :: l₃) =
      cycleWeight w (x :: l₂) + walkWeight w (l₁ ++ x :: l₃) := by
  have h1 := walkWeight_append_cons w l₁ x (l₂ ++ x :: l₃)
  have h2 := walkWeight_append_cons w (x :: l₂) x l₃
  have h3 := walkWeight_append_cons w l₁ x l₃
  simp only [cycleWeight_cons, List.cons_append, List.append_assoc] at h1 h2 h3 ⊢
  linarith

private def listCyclePerm {n : ℕ} : List (Fin n) → Equiv.Perm (Fin n)
  | [] => 1
  | [_] => 1
  | u :: v :: rest => listCyclePerm (u :: rest) * Equiv.swap u v

private theorem listCyclePerm_apply_of_notMem {n : ℕ} :
    ∀ (l : List (Fin n)) (x : Fin n), x ∉ l → listCyclePerm l x = x
  | [], _, _ => by simp [listCyclePerm]
  | [_], _, _ => by simp [listCyclePerm]
  | u :: v :: rest, x, hx => by
    have hxu : x ≠ u := fun h ↦ hx (by simp [h])
    have hxv : x ≠ v := fun h ↦ hx (by simp [h])
    have hx' : x ∉ u :: rest := fun h ↦ hx (by simp only [List.mem_cons] at h ⊢; tauto)
    simp only [listCyclePerm, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hxu hxv]
    exact listCyclePerm_apply_of_notMem (u :: rest) x hx'

private theorem listCyclePerm_head {n : ℕ} :
    ∀ (u : Fin n) (rest : List (Fin n)),
      (u :: rest).Nodup → listCyclePerm (u :: rest) u = (rest ++ [u]).head (by simp)
  | u, [], _ => by simp [listCyclePerm]
  | u, v :: rest, hnd => by
    have hv_not : v ∉ u :: rest := by
      rw [List.nodup_cons] at hnd
      have hne : u ≠ v := fun h ↦ hnd.1 (by simp [h])
      have hv_rest : v ∉ rest := (List.nodup_cons.mp hnd.2).1
      simp [Ne.symm hne, hv_rest]
    simp only [listCyclePerm, Equiv.Perm.mul_apply, Equiv.swap_apply_left, List.cons_append,
      List.head_cons]
    exact listCyclePerm_apply_of_notMem (u :: rest) v hv_not

private theorem sum_weight_listCyclePerm {n : ℕ} (w : Fin n → Fin n → ℝ)
    (hw_self : ∀ i, w i i = 0) :
    ∀ (c : List (Fin n)), c.Nodup →
      ∑ i : Fin n, w i (listCyclePerm c i) = cycleWeight w c
  | [], _ => by
    simp [listCyclePerm, hw_self]
  | [u], _ => by
    simp [listCyclePerm, hw_self]
  | u :: v :: rest, hnd => by
    have hnd_ur : (u :: rest).Nodup := by
      rw [List.nodup_cons] at hnd ⊢
      exact ⟨fun h ↦ hnd.1 (List.mem_cons_of_mem v h), (List.nodup_cons.mp hnd.2).2⟩
    have huv : u ≠ v := fun h ↦ (List.nodup_cons.mp hnd).1 (by simp [h])
    have hv_not : v ∉ u :: rest := by
      have h1 := (List.nodup_cons.mp hnd).1
      have h2 := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1
      simp [Ne.symm huv, h2]
    let τ := listCyclePerm (u :: rest)
    let σ := listCyclePerm (u :: v :: rest)
    have hih := sum_weight_listCyclePerm w hw_self (u :: rest) hnd_ur
    have hσ_u : σ u = v := by
      simp only [σ, listCyclePerm, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
      exact listCyclePerm_apply_of_notMem (u :: rest) v hv_not
    have hσ_v : σ v = τ u := by
      simp only [σ, τ, listCyclePerm, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
    have hτ_v : τ v = v := listCyclePerm_apply_of_notMem (u :: rest) v hv_not
    have hσ_other : ∀ i : Fin n, i ≠ u → i ≠ v → σ i = τ i := fun i hiu hiv ↦ by
      simp only [σ, τ, listCyclePerm, Equiv.Perm.mul_apply,
        Equiv.swap_apply_of_ne_of_ne hiu hiv]
    have hsum_diff : (∑ i : Fin n, w i (σ i)) - (∑ i : Fin n, w i (τ i)) =
        w u v + w v (τ u) - w u (τ u) := by
      rw [← Finset.sum_sub_distrib]
      have hsupp : ∑ i : Fin n, (w i (σ i) - w i (τ i)) =
          ∑ i ∈ ({u, v} : Finset (Fin n)), (w i (σ i) - w i (τ i)) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        rw [hσ_other i hi.1 hi.2, sub_self]
      rw [hsupp, Finset.sum_pair huv, hσ_u, hσ_v, hτ_v, hw_self v]
      ring
    have hτ_u : τ u = (rest ++ [u]).head (by simp) := listCyclePerm_head u rest hnd_ur
    have hcyc_diff : cycleWeight w (u :: v :: rest) - cycleWeight w (u :: rest) =
        w u v + w v (τ u) - w u (τ u) := by
      cases rest with
      | nil =>
        simp only [cycleWeight_cons, List.nil_append, List.cons_append, walkWeight_cons_cons,
          walkWeight_singleton, add_zero]
        rw [hτ_u]
        simp only [List.nil_append, List.head_cons, hw_self u, sub_zero]
      | cons x rest' =>
        simp only [cycleWeight_cons, List.cons_append, walkWeight_cons_cons]
        rw [hτ_u]
        simp only [List.cons_append, List.head_cons]
        ring
    linarith

private def walksOfLen (n : ℕ) : ℕ → Finset (List (Fin n))
  | 0 => {[]}
  | k + 1 => (Finset.univ : Finset (Fin n)).biUnion fun u ↦ (walksOfLen n k).image (u :: ·)

private theorem mem_walksOfLen {n : ℕ} :
    ∀ {k : ℕ} {l : List (Fin n)}, l ∈ walksOfLen n k ↔ l.length = k
  | 0, [] => by simp [walksOfLen]
  | 0, _ :: _ => by simp [walksOfLen]
  | k + 1, [] => by simp [walksOfLen]
  | k + 1, u :: rest => by
    simp only [walksOfLen, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
      List.cons.injEq, List.length_cons, Nat.add_right_cancel_iff]
    constructor
    · rintro ⟨a, l', hl', rfl, rfl⟩
      exact (mem_walksOfLen (k := k)).mp hl'
    · intro hlen
      exact ⟨u, rest, (mem_walksOfLen (k := k)).mpr hlen, rfl, rfl⟩

/-- Finite set of all simple (nodup) directed paths in the envy graph starting at agent `i`. -/
private def simplePathsFrom (n : ℕ) (i : Fin n) : Finset (List (Fin n)) :=
  ((Finset.range (n + 1)).biUnion (walksOfLen n)).filter fun l ↦ l.head? = some i ∧ l.Nodup

private theorem mem_simplePathsFrom {n : ℕ} {i : Fin n} {l : List (Fin n)} :
    l ∈ simplePathsFrom n i ↔ l.head? = some i ∧ l.Nodup := by
  simp only [simplePathsFrom, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range,
    mem_walksOfLen]
  constructor
  · exact And.right
  · rintro ⟨hhead, hnd⟩
    refine ⟨⟨l.length, ?_, rfl⟩, hhead, hnd⟩
    have hle : l.length ≤ Fintype.card (Fin n) := hnd.length_le_card
    simp only [Fintype.card_fin] at hle
    omega

private theorem simplePathsFrom_nonempty {n : ℕ} (i : Fin n) :
    (simplePathsFrom n i).Nonempty :=
  ⟨[i], mem_simplePathsFrom.mpr ⟨rfl, List.nodup_singleton i⟩⟩

/-- The **minimal payment vector** of Halpern–Shah (`lem:HalpernShah`, `main.tex:528`):
`minimalPayment V A i` is the maximum weight of a simple directed path starting at agent `i` in
the envy graph `G_A`. -/
noncomputable def minimalPayment {n m : ℕ} (V : Fin n → Valuation (Fin m))
    (A : BundleAllocation n m) (i : Fin n) : ℝ :=
  (simplePathsFrom n i).sup' (simplePathsFrom_nonempty i) (walkWeight (envyWeight V A))

/-- Every entry of `minimalPayment V A` is nonnegative (witnessed by the trivial path `[i]`). -/
theorem minimalPayment_nonneg {n m : ℕ} (V : Fin n → Valuation (Fin m))
    (A : BundleAllocation n m) (i : Fin n) :
    0 ≤ minimalPayment V A i := by
  have hmem : [i] ∈ simplePathsFrom n i :=
    mem_simplePathsFrom.mpr ⟨rfl, List.nodup_singleton i⟩
  have hle : walkWeight (envyWeight V A) [i] ≤ minimalPayment V A i :=
    Finset.le_sup' (f := walkWeight (envyWeight V A)) hmem
  simpa using hle

private theorem walkWeight_le_minimalPayment {n m : ℕ} {V : Fin n → Valuation (Fin m)}
    {A : BundleAllocation n m} (hnc : HasNoPositiveCycle V A) :
    ∀ (k : ℕ) (l : List (Fin n)) (i : Fin n),
      l.length ≤ k → l.head? = some i → walkWeight (envyWeight V A) l ≤ minimalPayment V A i
  | 0, l, i, hlen, hhead => by
    cases l with
    | nil => simp at hhead
    | cons _ _ => simp at hlen
  | k + 1, l, i, hlen, hhead => by
    by_cases hnd : l.Nodup
    · exact Finset.le_sup' (f := walkWeight (envyWeight V A))
        (mem_simplePathsFrom.mpr ⟨hhead, hnd⟩)
    · obtain ⟨l₁, l₂, l₃, x, rfl⟩ := exists_split_of_not_nodup l hnd
      have hsplit := walkWeight_split_cycle (envyWeight V A) l₁ l₂ l₃ x
      have hcyc : cycleWeight (envyWeight V A) (x :: l₂) ≤ 0 :=
        hnc (x :: l₂) (List.cons_ne_nil x l₂)
      have hhead' : (l₁ ++ x :: l₃).head? = some i := by
        cases l₁ with
        | nil => simpa using hhead
        | cons a rest => simpa using hhead
      have hlen' : (l₁ ++ x :: l₃).length ≤ k := by
        simp only [List.length_append, List.length_cons] at hlen ⊢
        omega
      have hih := walkWeight_le_minimalPayment hnc k (l₁ ++ x :: l₃) i hlen' hhead'
      linarith

/-- If the envy graph has no positive-weight cycle, `(A, minimalPayment V A)` is envy-free
(`lem:HalpernShah`, `main.tex:528`). -/
theorem isEnvyFreeWithPayments_minimalPayment {n m : ℕ} {V : Fin n → Valuation (Fin m)}
    {A : BundleAllocation n m} (hnc : HasNoPositiveCycle V A) :
    IsEnvyFreeWithPayments V A (minimalPayment V A) := by
  refine ⟨minimalPayment_nonneg V A, fun i j ↦ ?_⟩
  obtain ⟨l, hl_mem, hl_eq⟩ :=
    Finset.exists_mem_eq_sup' (simplePathsFrom_nonempty j) (walkWeight (envyWeight V A))
  obtain ⟨hl_head, _⟩ := mem_simplePathsFrom.mp hl_mem
  cases l with
  | nil => simp at hl_head
  | cons u rest =>
    simp only [List.head?_cons, Option.some.injEq] at hl_head
    subst u
    have hle := walkWeight_le_minimalPayment hnc (i :: j :: rest).length
      (i :: j :: rest) i le_rfl rfl
    simp only [walkWeight_cons_cons] at hle
    have hval := envyWeight_add_val V A i j
    have hpj : minimalPayment V A j = walkWeight (envyWeight V A) (j :: rest) := hl_eq
    linarith

/-- Every nonnegative envy-free payment vector dominates `minimalPayment V A` componentwise
(`lem:HalpernShah`, `main.tex:528`). -/
theorem minimalPayment_le_of_isEnvyFreeWithPayments {n m : ℕ} {V : Fin n → Valuation (Fin m)}
    {A : BundleAllocation n m} {p : Fin n → ℝ} (hp : IsEnvyFreeWithPayments V A p) (i : Fin n) :
    minimalPayment V A i ≤ p i := by
  have hwalk : ∀ (l : List (Fin n)) (u : Fin n),
      l.head? = some u → walkWeight (envyWeight V A) l ≤ p u := by
    intro l
    induction l with
    | nil => intro u h; simp at h
    | cons a rest ih =>
      intro u h
      simp only [List.head?_cons, Option.some.injEq] at h
      subst h
      cases rest with
      | nil => simpa using hp.1 a
      | cons b rest' =>
        have hstep : envyWeight V A a b ≤ p a - p b :=
          (envyWeight_le_iff V A a b (p a - p b)).mpr (by linarith [hp.2 a b])
        have htail := ih b rfl
        simp only [walkWeight_cons_cons]
        linarith
  unfold minimalPayment
  refine Finset.sup'_le _ _ fun l hl ↦ hwalk l i (mem_simplePathsFrom.mp hl).1

/-- When `0 < n` and `G_A` has no positive-weight cycle, at least one agent receives zero minimal
payment (`main.tex:543`). -/
theorem exists_minimalPayment_eq_zero {n m : ℕ} (hn : 0 < n) {V : Fin n → Valuation (Fin m)}
    {A : BundleAllocation n m} (hnc : HasNoPositiveCycle V A) :
    ∃ i : Fin n, minimalPayment V A i = 0 := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let m₀ : ℝ := (Finset.univ : Finset (Fin n)).inf' hne (minimalPayment V A)
  have hm₀_nn : 0 ≤ m₀ :=
    (Finset.le_inf'_iff hne (minimalPayment V A)).mpr fun i _ ↦ minimalPayment_nonneg V A i
  have hef := isEnvyFreeWithPayments_minimalPayment hnc
  let p' : Fin n → ℝ := fun i ↦ minimalPayment V A i - m₀
  have hp' : IsEnvyFreeWithPayments V A p' :=
    ⟨fun i ↦ sub_nonneg.mpr (Finset.inf'_le (minimalPayment V A) (Finset.mem_univ i)),
      fun i j ↦ by dsimp only [p']; linarith [hef.2 i j]⟩
  have hmin := minimalPayment_le_of_isEnvyFreeWithPayments hp' ⟨0, hn⟩
  have hm₀_eq : m₀ = 0 := by dsimp only [p'] at hmin; linarith
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' hne (minimalPayment V A)
  exact ⟨i₀, hi₀.symm.trans hm₀_eq⟩

/-! ### 2. Halpern–Shah Equivalence (`lem:HalpernShah`) -/

/-- **Halpern–Shah characterization of envy-freeable allocations** (`lem:HalpernShah`,
`main.tex:517-526`): an allocation `A` is envy-freeable iff it maximizes total welfare over all
bundle reassignments iff its envy graph `G_A` contains no positive-weight cycle. -/
theorem halpern_shah_envy_freeability {n m : ℕ} (V : Fin n → Valuation (Fin m))
    (A : BundleAllocation n m) :
    List.TFAE [IsEnvyFreeable V A, MaximizesWelfareOverPerms V A, HasNoPositiveCycle V A] := by
  tfae_have 1 → 2 := by
    rintro ⟨p, _, hef⟩ σ
    have hsum : ∑ i : Fin n, (V i (A.bundle (σ i)) + p (σ i)) ≤
        ∑ i : Fin n, (V i (A.bundle i) + p i) :=
      Finset.sum_le_sum fun i _ ↦ hef i (σ i)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Equiv.sum_comp σ p] at hsum
    linarith
  tfae_have 2 → 3 := by
    intro hmax c hc
    suffices h : ∀ (k : ℕ) (l : List (Fin n)), l.length ≤ k → l ≠ [] →
        cycleWeight (envyWeight V A) l ≤ 0 from h c.length c le_rfl hc
    intro k
    induction k with
    | zero =>
      intro l hlen hne
      cases l with
      | nil => exact absurd rfl hne
      | cons _ _ => simp at hlen
    | succ k ih =>
      intro l hlen hne
      by_cases hnd : l.Nodup
      · rw [← sum_weight_listCyclePerm (envyWeight V A) (envyWeight_self V A) l hnd,
          sum_envyWeight_eq_sub]
        linarith [hmax (listCyclePerm l)]
      · obtain ⟨l₁, l₂, l₃, x, rfl⟩ := exists_split_of_not_nodup l hnd
        rw [cycleWeight_split]
        have hlen1 : (x :: l₂).length ≤ k := by
          simp only [List.length_append, List.length_cons] at hlen ⊢; omega
        have hlen2 : (l₁ ++ x :: l₃).length ≤ k := by
          simp only [List.length_append, List.length_cons] at hlen ⊢; omega
        have hne2 : l₁ ++ x :: l₃ ≠ [] := by
          cases l₁ <;> simp
        have h1 := ih (x :: l₂) hlen1 (List.cons_ne_nil x l₂)
        have h2 := ih (l₁ ++ x :: l₃) hlen2 hne2
        linarith
  tfae_have 3 → 1 := fun hnc ↦ ⟨minimalPayment V A, isEnvyFreeWithPayments_minimalPayment hnc⟩
  tfae_finish

/-! ### 3. Subsidies Bounded by Discrepancy (`lem:subsidydiscrepancy`, `cor:subsidyintro`) -/

/-- **Subsidy bounded by multi-color discrepancy** (`lem:subsidydiscrepancy`, `main.tex:533-545`):
for any `n ≥ 1` agents and arbitrary valuations `V`, there exists a complete allocation `A` and
nonnegative payment vector `p` making `(A, p)` envy-free with `p_i ≤ disc(V, n)` for every agent
and `∑_i p_i ≤ (n - 1) * disc(V, n)`. -/
theorem subsidy_bounded_by_discrepancy {n m : ℕ} (hn : 0 < n) (V : Fin n → Valuation (Fin m)) :
    ∃ (A : BundleAllocation n m) (p : Fin n → ℝ),
      A.IsComplete ∧
      IsEnvyFreeWithPayments V A p ∧
      (∀ i : Fin n, p i ≤ discrepancy hn V) ∧
      ∑ i : Fin n, p i ≤ ((n - 1 : ℕ) : ℝ) * discrepancy hn V := by
  obtain ⟨χ, hχ⟩ := exists_coloring_discrepancy_eq hn V
  let A₀ : BundleAllocation n m := BundleAllocation.ofAssignment χ
  have hA₀_bundle : ∀ ℓ : Fin n, A₀.bundle ℓ = colorClass χ ℓ := fun ℓ ↦ by
    ext g
    simp [A₀, BundleAllocation.mem_ofAssignment, mem_colorClass]
  have hperm_ne : (Finset.univ : Finset (Equiv.Perm (Fin n))).Nonempty :=
    ⟨1, Finset.mem_univ _⟩
  obtain ⟨σ₀, _, hσ₀_max⟩ := Finset.exists_max_image Finset.univ
    (fun σ : Equiv.Perm (Fin n) ↦ ∑ i : Fin n, V i (A₀.bundle (σ i))) hperm_ne
  let A : BundleAllocation n m :=
    { bundle := fun i ↦ A₀.bundle (σ₀ i)
      pairwiseDisjoint := fun i j hij ↦ A₀.pairwiseDisjoint (fun h ↦ hij (σ₀.injective h)) }
  have hA_comp : A.IsComplete := by
    rw [BundleAllocation.isComplete_iff_allocatedGoods_eq_univ]
    ext g
    simp only [BundleAllocation.mem_allocatedGoods, Finset.mem_univ, iff_true]
    have hg : g ∈ A₀.allocatedGoods := by
      rw [BundleAllocation.isComplete_iff_allocatedGoods_eq_univ.mp
        (BundleAllocation.isComplete_ofAssignment χ)]
      exact Finset.mem_univ g
    obtain ⟨ℓ, hℓ⟩ := BundleAllocation.mem_allocatedGoods.mp hg
    exact ⟨σ₀.symm ℓ, by simpa [A] using hℓ⟩
  have hmax : MaximizesWelfareOverPerms V A := by
    intro τ
    exact hσ₀_max (σ₀ * τ) (Finset.mem_univ _)
  have hnc : HasNoPositiveCycle V A :=
    ((halpern_shah_envy_freeability V A).out 2 3).mp hmax
  let p : Fin n → ℝ := minimalPayment V A
  have hp_ef : IsEnvyFreeWithPayments V A p := isEnvyFreeWithPayments_minimalPayment hnc
  have hp_le : ∀ i : Fin n, p i ≤ discrepancy hn V := by
    intro i
    obtain ⟨l, hl_mem, hl_eq⟩ :=
      Finset.exists_mem_eq_sup' (simplePathsFrom_nonempty i) (walkWeight (envyWeight V A))
    obtain ⟨hl_head, _⟩ := mem_simplePathsFrom.mp hl_mem
    have hl_ne : l ≠ [] := by
      intro hnil; rw [hnil] at hl_head; simp at hl_head
    let j : Fin n := l.getLast hl_ne
    have hcyc : cycleWeight (envyWeight V A) l ≤ 0 := hnc l hl_ne
    have hcyc_eq : cycleWeight (envyWeight V A) l = p i + envyWeight V A j i := by
      cases l with
      | nil => exact absurd rfl hl_ne
      | cons u rest =>
        simp only [List.head?_cons, Option.some.injEq] at hl_head
        subst u
        have hw := walkWeight_append_singleton (envyWeight V A) (i :: rest) hl_ne i
        change walkWeight (envyWeight V A) ((i :: rest) ++ [i]) = p i + envyWeight V A j i
        rw [hw, ← hl_eq]
        rfl
    have hpi_le : p i ≤ V j (A.bundle j) - V j (A.bundle i) := by
      have hew : envyWeight V A j i = V j (A.bundle i) - V j (A.bundle j) := rfl
      linarith
    have hdisc_bound : |V j (A.bundle j) - V j (A.bundle i)| ≤ discrepancy hn V := by
      rw [← hχ]
      change |V j (A₀.bundle (σ₀ j)) - V j (A₀.bundle (σ₀ i))| ≤ coloringDiscrepancy V χ
      rw [hA₀_bundle, hA₀_bundle]
      exact abs_sub_le_coloringDiscrepancy V χ j (σ₀ j) (σ₀ i)
    exact le_trans hpi_le (le_trans (le_abs_self _) hdisc_bound)
  obtain ⟨i₀, hi₀⟩ := exists_minimalPayment_eq_zero hn hnc
  have hsum_le : ∑ i : Fin n, p i ≤ ((n - 1 : ℕ) : ℝ) * discrepancy hn V := by
    rw [← Finset.add_sum_erase Finset.univ p (Finset.mem_univ i₀),
      show p i₀ = 0 from hi₀, zero_add]
    calc ∑ i ∈ Finset.univ.erase i₀, p i
        ≤ ∑ _i ∈ Finset.univ.erase i₀, discrepancy hn V :=
          Finset.sum_le_sum fun i _ ↦ hp_le i
      _ = ((n - 1 : ℕ) : ℝ) * discrepancy hn V := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
  exact ⟨A, p, hA_comp, hp_ef, hp_le, hsum_le⟩

/-- **Prime-power subsidy upper bound** (`cor:subsidyintro`, `main.tex:115-117, 547-549`):
for any prime power `n` and `n` valuations with marginals bounded by `1`, there exists a complete
allocation `A` and nonnegative payment vector `p` making `(A, p)` envy-free with total subsidy at
most `4 * √2 * n * √(n * log n)`. -/
theorem subsidy_prime_power_bound {n m : ℕ} (hn : IsPrimePow n)
    (V : Fin n → Valuation (Fin m)) (hV : ∀ i : Fin n, HasBoundedMarginals (V i) 1) :
    ∃ (A : BundleAllocation n m) (p : Fin n → ℝ),
      A.IsComplete ∧
      IsEnvyFreeWithPayments V A p ∧
      ∑ i : Fin n, p i ≤ 4 * Real.sqrt 2 * (n : ℝ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
  obtain ⟨A, p, hcomp, hef, _, hsum⟩ := subsidy_bounded_by_discrepancy hn.pos V
  refine ⟨A, p, hcomp, hef, ?_⟩
  have hdisc := nonadditive_discrepancy hn V hV
  have hlog : Real.log ((n * n : ℕ) : ℝ) = 2 * Real.log (n : ℝ) := by
    rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr hn.ne_zero)
      (Nat.cast_ne_zero.mpr hn.ne_zero)]
    ring
  have hsqrt : Real.sqrt ((n : ℝ) * Real.log ((n * n : ℕ) : ℝ)) =
      Real.sqrt 2 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
    rw [hlog, show (n : ℝ) * (2 * Real.log (n : ℝ)) = 2 * ((n : ℝ) * Real.log (n : ℝ)) by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hn1 : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
  have hdisc_nn : 0 ≤ discrepancy hn.pos V := discrepancy_nonneg hn.pos V
  calc ∑ i : Fin n, p i
      ≤ ((n - 1 : ℕ) : ℝ) * discrepancy hn.pos V := hsum
    _ ≤ (n : ℝ) * discrepancy hn.pos V := mul_le_mul_of_nonneg_right hn1 hdisc_nn
    _ ≤ (n : ℝ) * (4 * Real.sqrt ((n : ℝ) * Real.log ((n * n : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left hdisc (Nat.cast_nonneg n)
    _ = 4 * Real.sqrt 2 * (n : ℝ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
        rw [hsqrt]; ring

/-! ### 4. Intended-Domain Non-Vacuity Witnesses -/

/-- Non-degenerate intended-domain witness confirming that all hypotheses of
`nonadditive_discrepancy`, `consensus_halving_transfer_discrepancy`, and
`subsidy_prime_power_bound` are jointly satisfiable by genuinely non-additive valuations on
`m = 3` items and `n = 2` agents (`k = 2` prime power). -/
theorem nonvacuity_nonadditive_valuations :
    ∃ (V : Fin 2 → Valuation (Fin 3)),
      (∀ i : Fin 2, HasBoundedMarginals (V i) 1) ∧
      (¬ IsAdditiveValuation (V 0)) ∧
      (discrepancy (Nat.Prime.isPrimePow Nat.prime_two).pos V ≤
        4 * Real.sqrt ((2 : ℝ) * Real.log ((2 * 2 : ℕ) : ℝ))) ∧
      ((transferDiscrepancy (by norm_num : 0 < 2) V : ℝ) ≤
        4 * Real.sqrt ((2 : ℝ) * Real.log ((2 * 2 : ℕ) : ℝ))) ∧
      (∃ (A : BundleAllocation 2 3) (p : Fin 2 → ℝ),
        A.IsComplete ∧ IsEnvyFreeWithPayments V A p ∧
        ∑ i : Fin 2, p i ≤
          4 * Real.sqrt 2 * (2 : ℝ) * Real.sqrt ((2 : ℝ) * Real.log (2 : ℝ))) := by
  let v₀ : Valuation (Fin 3) := fun S ↦ if S.Nonempty then 1 else 0
  let v₁ : Valuation (Fin 3) := fun S ↦ if S.card = 2 then 1 else 0
  let V : Fin 2 → Valuation (Fin 3) := fun i ↦ if i = 0 then v₀ else v₁
  have hbd0 : HasBoundedMarginals v₀ 1 := by
    intro S j
    dsimp only [v₀]
    split_ifs <;> norm_num
  have hbd1 : HasBoundedMarginals v₁ 1 := by
    intro S j
    dsimp only [v₁]
    split_ifs <;> norm_num
  have hV : ∀ i : Fin 2, HasBoundedMarginals (V i) 1 := by
    intro i
    fin_cases i
    · exact hbd0
    · exact hbd1
  have hnonadd : ¬ IsAdditiveValuation (V 0) := by
    rintro ⟨w, hw⟩
    have h0 : v₀ {0} = w 0 := by simpa [V] using hw {0}
    have h1 : v₀ {1} = w 1 := by simpa [V] using hw {1}
    have h01 : v₀ {0, 1} = w 0 + w 1 := by
      have := hw ({0, 1} : Finset (Fin 3))
      rw [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)] at this
      simpa [V] using this
    have hv0 : v₀ {0} = 1 := by simp [v₀]
    have hv1 : v₀ {1} = 1 := by simp [v₀]
    have hv01 : v₀ {0, 1} = 1 := by simp [v₀]
    linarith
  have hpp2 : IsPrimePow 2 := Nat.Prime.isPrimePow Nat.prime_two
  exact ⟨V, hV, hnonadd, nonadditive_discrepancy hpp2 V hV,
    consensus_halving_transfer_discrepancy V, subsidy_prime_power_bound hpp2 V hV⟩

end Papers.arxiv_2509_16802
