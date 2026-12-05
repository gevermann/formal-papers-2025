module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingxi Li, Ellen Vitercik, Mingwei Yang,
   "Smoothed Analysis of Online Metric Matching with a Single Sample: Beyond Metric Distortion",
   arXiv:2510.20288, https://arxiv.org/abs/2510.20288. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Order.Interval.Finset.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Root-Edge Traversal Bound for Random-Subtree (`arXiv:2510.20288`, Lemma `lem:root-edge`)

Self-contained harmonic-potential formalization of Lemma `lem:root-edge` (Lemma 4.3 in
Gupta–Lewi, ICALP 2012; `main.tex` lines 531–537): in a `Δ`-ary HST, the expected number `γ` of
requests in `R ∪ R'` traversing a root-edge under the Random-Subtree algorithm satisfies
`γ ≤ H_Δ * (|R'| + ∑_{i=1}^Δ (r̂(c_i(v_r)) - ŝ(c_i(v_r)))^+)`.

## Main definitions

* `Papers.arxiv_2510_20288.rsTopTraversals`: expected number `γ` of root-edge traversals.
* `Papers.arxiv_2510_20288.topRootCount`, `topLeafCount`: root and child-subtree request counts.

## Main results

* `Papers.arxiv_2510_20288.rs_root_edge_bound`: Lemma `lem:root-edge` (Gupta–Lewi Lemma 4.3).
-/

public section

namespace Papers.arxiv_2510_20288

open scoped BigOperators

/-! ### Harmonic Sum Identity and Top-Level Root-Edge Bound (`lem:root-edge`) -/

section RootEdge

/-- Standard identity `∑_{d=1}^{k-1} H_d = k * (H_k - 1)` for all `k ≥ 1`. -/
lemma sum_harmonic_Ico (k : ℕ) (hk : 1 ≤ k) :
    ∑ d ∈ Finset.Ico 1 k, (harmonic d : ℝ) = (k : ℝ) * ((harmonic k : ℝ) - 1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0; simp [harmonic]
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.2 hk0
      rw [Finset.sum_Ico_succ_top hk1, ih hk1, harmonic_succ]
      push_cast
      have hne : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hne]
      ring

lemma harmonic_mono {a b : ℕ} (hab : a ≤ b) : (harmonic a : ℝ) ≤ (harmonic b : ℝ) := by
  induction hab with
  | refl => exact le_rfl
  | @step m _ ih =>
    rw [harmonic_succ]
    push_cast
    have hpos : (0 : ℝ) ≤ ((m : ℝ) + 1)⁻¹ := by positivity
    linarith

variable {Δ : ℕ}

/-- Number of root requests (`none`) in a top-level request list `Q`. -/
def topRootCount (Q : List (Option (Fin Δ))) : ℕ :=
  Q.countP (·.isNone)

lemma topRootCount_eq_countP (Q : List (Option (Fin Δ))) :
    topRootCount Q = Q.countP (·.isNone) := by rfl

/-- Number of leaf requests in child subtree `i` in a top-level request list `Q`. -/
def topLeafCount (Q : List (Option (Fin Δ))) (i : Fin Δ) : ℕ :=
  Q.countP (· == some i)

lemma topLeafCount_eq_countP (Q : List (Option (Fin Δ))) (i : Fin Δ) :
    topLeafCount Q i = Q.countP (· == some i) := by rfl

lemma topRootCount_add_sum_topLeafCount (Q : List (Option (Fin Δ))) :
    topRootCount Q + ∑ i : Fin Δ, topLeafCount Q i = Q.length := by
  induction Q with
  | nil => simp [topRootCount, topLeafCount]
  | cons q qs ih =>
    cases q with
    | none =>
      have hfalse : ∀ i : Fin Δ, (none == some i) = false := fun _ ↦ rfl
      simp only [topRootCount, topLeafCount, List.countP_cons, Option.isNone_none,
        hfalse, Bool.false_eq_true, ↓reduceIte, add_zero, List.length_cons] at ih ⊢
      omega
    | some j =>
      simp only [topRootCount, topLeafCount, List.countP_cons, Option.isNone_some,
        List.length_cons] at ih ⊢
      have hsum : ∑ i : Fin Δ, (qs.countP (· == some i) + if (some j == some i) then 1 else 0) =
          (∑ i : Fin Δ, qs.countP (· == some i)) + 1 := by
        rw [Finset.sum_add_distrib]
        congr 1
        have : ∀ i : Fin Δ, (if (some j == some i) = true then (1 : ℕ) else 0) =
            if i = j then 1 else 0 := by
          intro i
          by_cases hij : i = j
          · subst hij; simp
          · simp [hij, Ne.symm hij]
        simp_rw [this]
        simp
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hsum]
      omega

/-- Expected number `γ` of root-edge traversals made by RS on top-level server counts `a`
and top-level request sequence `Q`. -/
noncomputable def rsTopTraversals :
    (Fin Δ → ℕ) → List (Option (Fin Δ)) → ℝ
  | _, [] => 0
  | a, none :: qs =>
    let act := Finset.univ.filter fun j : Fin Δ ↦ 0 < a j
    if act.Nonempty then
      1 + (act.card : ℝ)⁻¹ * ∑ j ∈ act, rsTopTraversals (Function.update a j (a j - 1)) qs
    else 0
  | a, some i :: qs =>
    if 0 < a i then
      rsTopTraversals (Function.update a i (a i - 1)) qs
    else
      let act := Finset.univ.filter fun j : Fin Δ ↦ 0 < a j
      if act.Nonempty then
        1 + (act.card : ℝ)⁻¹ * ∑ j ∈ act, rsTopTraversals (Function.update a j (a j - 1)) qs
      else 0

lemma rsTopTraversals_nil (a : Fin Δ → ℕ) : rsTopTraversals a [] = 0 := by rfl

lemma rsTopTraversals_cons_none (a : Fin Δ → ℕ) (qs : List (Option (Fin Δ))) :
    rsTopTraversals a (none :: qs) =
      let act := Finset.univ.filter fun j : Fin Δ ↦ 0 < a j
      if act.Nonempty then
        1 + (act.card : ℝ)⁻¹ * ∑ j ∈ act, rsTopTraversals (Function.update a j (a j - 1)) qs
      else 0 := by rfl

lemma rsTopTraversals_cons_some (a : Fin Δ → ℕ) (i : Fin Δ) (qs : List (Option (Fin Δ))) :
    rsTopTraversals a (some i :: qs) =
      if 0 < a i then
        rsTopTraversals (Function.update a i (a i - 1)) qs
      else
        let act := Finset.univ.filter fun j : Fin Δ ↦ 0 < a j
        if act.Nonempty then
          1 + (act.card : ℝ)⁻¹ * ∑ j ∈ act, rsTopTraversals (Function.update a j (a j - 1)) qs
        else 0 := by rfl

/-- Number of strictly earlier occurrences of `some i` before position `t` in `Q`. -/
private def priorLeafCount (Q : List (Option (Fin Δ))) (i : Fin Δ) (t : Fin Q.length) : ℕ :=
  (Finset.univ.filter fun s : Fin Q.length ↦ s.1 < t.1 ∧ Q[s] = some i).card

/-- Remaining local server capacity in subtree `i` at position `t` under local-only matching. -/
private def remLocalCap (a : Fin Δ → ℕ) (Q : List (Option (Fin Δ)))
    (i : Fin Δ) (t : Fin Q.length) : ℕ :=
  a i - priorLeafCount Q i t

/-- Number of active subtrees at position `t` under local-only matching. -/
private def activeLocalCount (a : Fin Δ → ℕ) (Q : List (Option (Fin Δ)))
    (t : Fin Q.length) : ℕ :=
  (Finset.univ.filter fun i : Fin Δ ↦ 0 < remLocalCap a Q i t).card

/-- Indicator that request `Q[t]` overflows under local-only matching. -/
private def isLocalOverflow (a : Fin Δ → ℕ) (Q : List (Option (Fin Δ)))
    (t : Fin Q.length) : Prop :=
  match Q[t] with
  | none => True
  | some i => remLocalCap a Q i t = 0

private instance (a : Fin Δ → ℕ) (Q : List (Option (Fin Δ))) :
    DecidablePred (isLocalOverflow a Q) := by
  intro t
  unfold isLocalOverflow
  cases Q[t] <;> infer_instance

/-- Harmonic overflow potential `Φ(a, Q) = ∑_{t ∈ Over(a, Q)} H_{k(t)}`. -/
private noncomputable def rsPotential (a : Fin Δ → ℕ) (Q : List (Option (Fin Δ))) : ℝ :=
  ∑ t : Fin Q.length,
    if isLocalOverflow a Q t then (harmonic (activeLocalCount a Q t) : ℝ) else 0

private lemma count_priorLeafCount_ge (Q : List (Option (Fin Δ))) (i : Fin Δ) (m : ℕ) :
    (Finset.univ.filter fun t : Fin Q.length ↦ Q[t] = some i ∧ m ≤ priorLeafCount Q i t).card =
      topLeafCount Q i - m := by
  let S : Finset (Fin Q.length) := Finset.univ.filter fun t : Fin Q.length ↦ Q[t] = some i
  have hScard : S.card = topLeafCount Q i := by
    induction Q with
    | nil => simp [S, topLeafCount]
    | cons q qs ih =>
      simp only [topLeafCount, List.countP_cons] at ih ⊢
      have hsplit : (Finset.univ.filter fun t : Fin (q :: qs).length ↦ (q :: qs)[t] = some i).card =
          (if q = some i then 1 else 0) +
            (Finset.univ.filter fun s : Fin qs.length ↦ qs[s] = some i).card := by
        have h := Fin.card_filter_univ_succ (n := qs.length)
          (fun t : Fin (qs.length + 1) ↦ (q :: qs)[t] = some i)
        simp only [Fin.getElem_fin, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero,
          List.getElem_cons_succ] at h
        change (Finset.univ.filter fun t : Fin (qs.length + 1) ↦ (q :: qs)[t] = some i).card = _
        simp only [Fin.getElem_fin]
        rw [h]
        split_ifs <;> omega
      rw [show S = Finset.univ.filter fun t : Fin (q :: qs).length ↦ (q :: qs)[t] = some i from rfl,
        hsplit, ih]
      by_cases hq : q = some i <;> simp [hq] ; omega
  -- `priorLeafCount Q i t` on `t ∈ S` is the order-iso rank `0, 1, ..., S.card - 1`.
  have hbij : (Finset.univ.filter fun t : Fin Q.length ↦
      Q[t] = some i ∧ m ≤ priorLeafCount Q i t).card =
      (Finset.Ico m S.card).card := by
    have hmemS : ∀ t : Fin Q.length,
        t ∈ Finset.univ.filter (fun t : Fin Q.length ↦ Q[t] = some i ∧ m ≤ priorLeafCount Q i t) ↔
          t ∈ S ∧ m ≤ (S.filter (· < t)).card := by
      intro t
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, S, Finset.mem_filter, priorLeafCount]
      refine and_congr_right fun _ ↦ ?_
      have hfeq : (Finset.univ.filter fun s : Fin Q.length ↦ s.1 < t.1 ∧ Q[s] = some i) =
          (Finset.univ.filter fun s : Fin Q.length ↦ Q[s] = some i).filter (· < t) := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
        tauto
      rw [hfeq]
    let e := S.orderIsoOfFin rfl
    refine Finset.card_bij (fun t _ ↦ (S.filter (· < t)).card) ?_ ?_ ?_
    · intro t ht
      rw [hmemS] at ht
      rw [Finset.mem_Ico]
      refine ⟨ht.2, ?_⟩
      have hss : S.filter (· < t) ⊂ S := by
        refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.filter_subset _ _, fun heq ↦ ?_⟩
        have : t ∈ S.filter (· < t) := heq.symm ▸ ht.1
        exact lt_irrefl t (Finset.mem_filter.1 this).2
      exact Finset.card_lt_card hss
    · intro t₁ ht₁ t₂ ht₂ hcard
      rw [hmemS] at ht₁ ht₂
      rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
      · have hss : S.filter (· < t₁) ⊂ S.filter (· < t₂) := by
          refine Finset.ssubset_iff_subset_ne.2 ⟨?_, fun heq ↦ ?_⟩
          · intro s hs
            simp only [Finset.mem_filter] at hs ⊢
            exact ⟨hs.1, hs.2.trans hlt⟩
          · have : t₁ ∈ S.filter (· < t₂) := Finset.mem_filter.2 ⟨ht₁.1, hlt⟩
            rw [← heq] at this
            exact lt_irrefl t₁ (Finset.mem_filter.1 this).2
        exact absurd hcard (ne_of_lt (Finset.card_lt_card hss))
      · rfl
      · have hss : S.filter (· < t₂) ⊂ S.filter (· < t₁) := by
          refine Finset.ssubset_iff_subset_ne.2 ⟨?_, fun heq ↦ ?_⟩
          · intro s hs
            simp only [Finset.mem_filter] at hs ⊢
            exact ⟨hs.1, hs.2.trans hgt⟩
          · have : t₂ ∈ S.filter (· < t₁) := Finset.mem_filter.2 ⟨ht₂.1, hgt⟩
            rw [← heq] at this
            exact lt_irrefl t₂ (Finset.mem_filter.1 this).2
        exact absurd hcard (ne_of_gt (Finset.card_lt_card hss))
    · intro r hr
      rw [Finset.mem_Ico] at hr
      let t : Fin Q.length := (e ⟨r, hr.2⟩).1
      have htS : t ∈ S := (e ⟨r, hr.2⟩).2
      have hrank : (S.filter (· < t)).card = r := by
        have himg : S.filter (· < t) =
            (Finset.univ.filter fun u : Fin S.card ↦ u.1 < r).map
              ⟨fun u ↦ (e u).1, fun u₁ u₂ h ↦ e.injective (Subtype.ext h)⟩ := by
          ext s
          simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hsS, hlt⟩
            refine ⟨e.symm ⟨s, hsS⟩, ?_, congrArg Subtype.val (e.apply_symm_apply ⟨s, hsS⟩)⟩
            have hlt' : e (e.symm ⟨s, hsS⟩) < e ⟨r, hr.2⟩ := by
              rw [e.apply_symm_apply]
              exact hlt
            have := e.strictMono.lt_iff_lt.1 hlt'
            simpa [Fin.lt_def] using this
          · rintro ⟨u, hu, rfl⟩
            refine ⟨(e u).2, ?_⟩
            have hlt' : u < ⟨r, hr.2⟩ := hu
            exact e.strictMono hlt'
        rw [himg, Finset.card_map]
        have hfin : (Finset.univ.filter fun u : Fin S.card ↦ u.1 < r).card = r := by
          have : (Finset.univ.filter fun u : Fin S.card ↦ u.1 < r) =
              (Finset.range r).attach.map
                ⟨fun x ↦ ⟨x.1, lt_trans (Finset.mem_range.1 x.2) hr.2⟩,
                  fun x y h ↦ Subtype.ext (congrArg Fin.val h)⟩ := by
            ext u
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
            constructor
            · intro hu
              exact ⟨⟨u.1, Finset.mem_range.2 hu⟩, Finset.mem_attach _ _, rfl⟩
            · rintro ⟨⟨x, hx⟩, _, hxu⟩
              have : x = u.1 := congrArg Fin.val hxu
              rw [← this]
              exact Finset.mem_range.1 hx
          rw [this, Finset.card_map, Finset.card_attach, Finset.card_range]
        exact hfin
      refine ⟨t, ?_, hrank⟩
      rw [hmemS]
      exact ⟨htS, hrank ▸ hr.1⟩
  rw [hbij, Nat.card_Ico, hScard]

private lemma card_isLocalOverflow (a : Fin Δ → ℕ) (Q : List (Option (Fin Δ))) :
    (Finset.univ.filter fun t : Fin Q.length ↦ isLocalOverflow a Q t).card =
      topRootCount Q + ∑ i : Fin Δ, (topLeafCount Q i - a i) := by
  have hroot : (Finset.univ.filter fun t : Fin Q.length ↦ Q[t] = none).card = topRootCount Q := by
    induction Q with
    | nil => simp [topRootCount]
    | cons q qs ih =>
      simp only [topRootCount, List.countP_cons] at ih ⊢
      have hsplit : (Finset.univ.filter fun t : Fin (q :: qs).length ↦ (q :: qs)[t] = none).card =
          (if q = none then 1 else 0) +
            (Finset.univ.filter fun s : Fin qs.length ↦ qs[s] = none).card := by
        have h := Fin.card_filter_univ_succ (n := qs.length)
          (fun t : Fin (qs.length + 1) ↦ (q :: qs)[t] = none)
        simp only [Fin.getElem_fin, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero,
          List.getElem_cons_succ] at h
        change (Finset.univ.filter fun t : Fin (qs.length + 1) ↦ (q :: qs)[t] = none).card = _
        simp only [Fin.getElem_fin]
        rw [h]
        split_ifs <;> omega
      rw [hsplit, ih]
      cases q <;> simp ; omega
  have hpart : (Finset.univ.filter fun t : Fin Q.length ↦ isLocalOverflow a Q t) =
      (Finset.univ.filter fun t : Fin Q.length ↦ Q[t] = none) ∪
      Finset.univ.biUnion (fun i : Fin Δ ↦
        Finset.univ.filter fun t : Fin Q.length ↦ Q[t] = some i ∧ a i ≤ priorLeafCount Q i t) := by
    ext t
    rw [Finset.mem_filter, Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion]
    simp only [Finset.mem_univ, true_and, Finset.mem_filter]
    unfold isLocalOverflow remLocalCap
    cases hq : Q[t] with
    | none => simp
    | some j =>
      simp only [Nat.sub_eq_zero_iff_le, reduceCtorEq, Option.some.injEq, false_or]
      constructor
      · intro h; exact ⟨j, rfl, h⟩
      · rintro ⟨i, rfl, h⟩; exact h
  have hdisj_top : Disjoint (Finset.univ.filter fun t : Fin Q.length ↦ Q[t] = none)
      (Finset.univ.biUnion fun i : Fin Δ ↦
        Finset.univ.filter fun t : Fin Q.length ↦ Q[t] = some i ∧ a i ≤ priorLeafCount Q i t) := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at ht1 ht2
    rcases ht2 with ⟨i, hi, _⟩
    rw [ht1] at hi
    cases hi
  have hdisj_bi : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin Δ)) : Set (Fin Δ))
      (fun i : Fin Δ ↦
        Finset.univ.filter fun t : Fin Q.length ↦ Q[t] = some i ∧ a i ≤ priorLeafCount Q i t) := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro t ht1 ht2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht1 ht2
    exact hij (Option.some.inj (ht1.1.symm.trans ht2.1))
  rw [hpart, Finset.card_union_of_disjoint hdisj_top, Finset.card_biUnion hdisj_bi, hroot]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ count_priorLeafCount_ge Q i (a i)

private lemma rsPotential_le_initial (a : Fin Δ → ℕ) (Q : List (Option (Fin Δ))) :
    rsPotential a Q ≤
      (harmonic Δ : ℝ) *
        ((topRootCount Q : ℝ) + ∑ i : Fin Δ, ((topLeafCount Q i - a i : ℕ) : ℝ)) := by
  unfold rsPotential
  calc
    ∑ t : Fin Q.length,
        (if isLocalOverflow a Q t then (harmonic (activeLocalCount a Q t) : ℝ) else 0)
      ≤ ∑ t : Fin Q.length,
          (if isLocalOverflow a Q t then (harmonic Δ : ℝ) else 0) := by
        refine Finset.sum_le_sum fun t _ ↦ ?_
        split_ifs
        · refine harmonic_mono ?_
          unfold activeLocalCount
          exact (Finset.card_filter_le _ _).trans (by simp)
        · exact le_rfl
    _ = ((Finset.univ.filter fun t : Fin Q.length ↦ isLocalOverflow a Q t).card : ℝ) *
          (harmonic Δ : ℝ) := by
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
    _ = (harmonic Δ : ℝ) *
          ((topRootCount Q : ℝ) + ∑ i : Fin Δ, ((topLeafCount Q i - a i : ℕ) : ℝ)) := by
        rw [card_isLocalOverflow, mul_comm]
        push_cast
        rfl

private lemma priorLeafCount_cons_succ (q : Option (Fin Δ)) (qs : List (Option (Fin Δ)))
    (i : Fin Δ) (s : Fin qs.length) :
    priorLeafCount (q :: qs) i s.succ =
      priorLeafCount qs i s + if q = some i then 1 else 0 := by
  unfold priorLeafCount
  have hsplit := Fin.card_filter_univ_succ (n := qs.length)
    (fun u : Fin (qs.length + 1) ↦ u.1 < s.succ.1 ∧ (q :: qs)[u] = some i)
  simp only [Fin.getElem_fin, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero,
    List.getElem_cons_succ, Nat.zero_lt_succ, true_and, Nat.add_lt_add_iff_right] at hsplit
  have hgoal : (Finset.univ.filter fun u : Fin (qs.length + 1) ↦
      u.1 < s.1 + 1 ∧ (q :: qs)[u.1] = some i).card =
      (Finset.univ.filter fun x : Fin qs.length ↦ x.1 < s.1 ∧ qs[x.1] = some i).card +
        if q = some i then 1 else 0 := by
    rw [hsplit]
    split_ifs <;> omega
  simpa [Fin.getElem_fin, Fin.val_succ] using hgoal

private lemma rsPotential_local_step (a : Fin Δ → ℕ) (i : Fin Δ) (ha : 0 < a i)
    (qs : List (Option (Fin Δ))) :
    rsPotential (Function.update a i (a i - 1)) qs = rsPotential a (some i :: qs) := by
  unfold rsPotential
  have hsucc := Fin.sum_univ_succ (n := qs.length)
    (fun t : Fin (qs.length + 1) ↦
      if isLocalOverflow a (some i :: qs) t then
        (harmonic (activeLocalCount a (some i :: qs) t) : ℝ)
      else 0)
  change _ = ∑ t : Fin (qs.length + 1),
    if isLocalOverflow a (some i :: qs) t then
      (harmonic (activeLocalCount a (some i :: qs) t) : ℝ)
    else 0
  rw [hsucc]
  have h0 : ¬ isLocalOverflow a (some i :: qs) 0 := by
    unfold isLocalOverflow remLocalCap priorLeafCount
    simp only [Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero, Nat.not_lt_zero, false_and,
      Finset.filter_false, Finset.card_empty, Nat.sub_zero]
    omega
  simp only [h0, ↓reduceIte, zero_add]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hrem : ∀ j : Fin Δ,
      remLocalCap (Function.update a i (a i - 1)) qs j s =
        remLocalCap a (some i :: qs) j s.succ := by
    intro j
    unfold remLocalCap
    rw [priorLeafCount_cons_succ]
    by_cases hji : j = i
    · subst hji; simp only [Function.update_self, ↓reduceIte]; omega
    · simp [Function.update_of_ne hji, Ne.symm hji]
  have hov : isLocalOverflow (Function.update a i (a i - 1)) qs s ↔
      isLocalOverflow a (some i :: qs) s.succ := by
    unfold isLocalOverflow
    simp only [Fin.getElem_fin, Fin.val_succ, List.getElem_cons_succ]
    cases qs[s.1] with
    | none => rfl
    | some j => dsimp only; rw [hrem j]
  have hact : activeLocalCount (Function.update a i (a i - 1)) qs s =
      activeLocalCount a (some i :: qs) s.succ := by
    unfold activeLocalCount
    congr 1; ext j; simp [hrem j]
  simp [hov, hact]

private lemma rsPotential_overflow_step (a : Fin Δ → ℕ) (q : Option (Fin Δ))
    (qs : List (Option (Fin Δ)))
    (hq : q = none ∨ ∃ i, q = some i ∧ a i = 0)
    (hcap : (q :: qs).length ≤ ∑ i : Fin Δ, a i) :
    let act := Finset.univ.filter fun j : Fin Δ ↦ 0 < a j
    act.Nonempty ∧
      1 + (act.card : ℝ)⁻¹ * ∑ j ∈ act, rsPotential (Function.update a j (a j - 1)) qs ≤
        rsPotential a (q :: qs) := by
  intro act
  -- Step 1: Identify active subtrees `act` and prove `act.Nonempty` (a surplus subtree exists).
  have hsum_ge : 1 + topRootCount qs + ∑ i : Fin Δ, topLeafCount qs i ≤ ∑ i : Fin Δ, a i := by
    have hlen := topRootCount_add_sum_topLeafCount qs
    simp only [List.length_cons] at hcap
    omega
  have hex_surplus : ∃ j ∈ act, topLeafCount qs j < a j := by
    by_contra hall
    push Not at hall
    have hle : ∑ i : Fin Δ, a i ≤ ∑ i : Fin Δ, topLeafCount qs i := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      by_cases hi : 0 < a i
      · exact hall i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)
      · omega
    omega
  have hact_ne : act.Nonempty := by
    rcases hex_surplus with ⟨j, hj, _⟩
    exact ⟨j, hj⟩
  refine ⟨hact_ne, ?_⟩
  set k := act.card with hk_def
  have hk_pos : 0 < k := Finset.card_pos.2 hact_ne
  -- Step 2: Evaluate `rsPotential a (q :: qs)` at `t = 0` and on the suffix `qs`.
  have h0_ov : isLocalOverflow a (q :: qs) 0 := by
    unfold isLocalOverflow remLocalCap priorLeafCount
    simp only [Fin.val_zero, Nat.not_lt_zero, false_and,
      Finset.filter_false, Finset.card_empty, Nat.sub_zero]
    rcases hq with rfl | ⟨i, rfl, hai⟩
    · trivial
    · exact hai
  have h0_act : activeLocalCount a (q :: qs) 0 = k := by
    unfold activeLocalCount remLocalCap priorLeafCount
    simp only [Fin.val_zero, Nat.not_lt_zero, false_and, Finset.filter_false, Finset.card_empty,
      Nat.sub_zero]
    rfl
  have hrem_same : ∀ (j : Fin Δ), j ∈ act → ∀ (s : Fin qs.length),
      remLocalCap a (q :: qs) j s.succ = remLocalCap a qs j s := by
    intro j hj s
    have hj_pos : 0 < a j := (Finset.mem_filter.1 hj).2
    have hqne : q ≠ some j := by
      rcases hq with rfl | ⟨i, rfl, hai⟩
      · intro h; cases h
      · intro heq
        have := Option.some.inj heq
        subst this; omega
    unfold remLocalCap
    rw [priorLeafCount_cons_succ]; simp only [hqne, ↓reduceIte, add_zero]
  have hrem_zero : ∀ (j : Fin Δ), j ∉ act → ∀ (s : Fin qs.length),
      remLocalCap a (q :: qs) j s.succ = 0 ∧ remLocalCap a qs j s = 0 := by
    intro j hj s
    have haj : a j = 0 := by
      simp only [act, Finset.mem_filter, Finset.mem_univ, true_and, not_lt,
        Nat.le_zero] at hj
      exact hj
    simp [remLocalCap, haj]
  have hrem_all : ∀ (j : Fin Δ) (s : Fin qs.length),
      remLocalCap a (q :: qs) j s.succ = remLocalCap a qs j s := by
    intro j s
    by_cases hj : j ∈ act
    · exact hrem_same j hj s
    · rw [(hrem_zero j hj s).1, (hrem_zero j hj s).2]
  have hpot_split : rsPotential a (q :: qs) = (harmonic k : ℝ) + rsPotential a qs := by
    unfold rsPotential
    have hsucc := Fin.sum_univ_succ (n := qs.length)
      (fun t : Fin (qs.length + 1) ↦
        if isLocalOverflow a (q :: qs) t then
          (harmonic (activeLocalCount a (q :: qs) t) : ℝ)
        else 0)
    change ∑ t : Fin (qs.length + 1),
      (if isLocalOverflow a (q :: qs) t then
        (harmonic (activeLocalCount a (q :: qs) t) : ℝ)
      else 0) = _
    rw [hsucc]
    simp only [h0_ov, ↓reduceIte, h0_act]
    congr 1
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hov : isLocalOverflow a (q :: qs) s.succ ↔ isLocalOverflow a qs s := by
      unfold isLocalOverflow
      simp only [Fin.getElem_fin, Fin.val_succ, List.getElem_cons_succ]
      cases qs[s.1] with
      | none => rfl
      | some j => dsimp only; rw [hrem_all j s]
    have hact : activeLocalCount a (q :: qs) s.succ = activeLocalCount a qs s := by
      unfold activeLocalCount
      congr 1; ext j; simp [hrem_all j s]
    simp [hov, hact]
  rw [hpot_split]
  -- Step 3: Split `act` into tight/deficit subtrees `B` (`a j ≤ topLeafCount qs j`) and surplus.
  let B : Finset (Fin Δ) := act.filter fun j ↦ a j ≤ topLeafCount qs j
  have hB_card : B.card ≤ k - 1 := by
    rcases hex_surplus with ⟨j₀, hj₀, hlt₀⟩
    have hj₀_notB : j₀ ∉ B := by simp [B, not_le.2 hlt₀]
    have hss : B ⊂ act := Finset.ssubset_iff_subset_ne.2
      ⟨Finset.filter_subset _ _, fun heq ↦ hj₀_notB (heq.symm ▸ hj₀)⟩
    have := Finset.card_lt_card hss
    omega
  -- For each `j ∈ B`, pick its depletion index `τ j : Fin qs.length` (`qs[τ j] = some j` and
  -- `priorLeafCount qs j (τ j) = a j - 1`).
  have hex_tau : ∀ j ∈ B, ∃ t : Fin qs.length,
      qs[t] = some j ∧ priorLeafCount qs j t = a j - 1 := by
    intro j hj
    have hj_act : j ∈ act := (Finset.mem_filter.1 hj).1
    have haj_pos : 0 < a j := (Finset.mem_filter.1 hj_act).2
    have hle : a j ≤ topLeafCount qs j := (Finset.mem_filter.1 hj).2
    have h1 := count_priorLeafCount_ge qs j (a j - 1)
    have h2 := count_priorLeafCount_ge qs j (a j)
    let S1 := Finset.univ.filter fun t : Fin qs.length ↦
      qs[t] = some j ∧ a j - 1 ≤ priorLeafCount qs j t
    let S2 := Finset.univ.filter fun t : Fin qs.length ↦
      qs[t] = some j ∧ a j ≤ priorLeafCount qs j t
    have hsub : S2 ⊆ S1 := by
      intro t ht
      simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      exact ⟨ht.1, by omega⟩
    have hlt_card : S2.card < S1.card := by
      rw [h1, h2]; omega
    obtain ⟨t, ht1, ht2⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_card
    simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and] at ht1 ht2
    have hlt_p : ¬ a j ≤ priorLeafCount qs j t := fun h ↦ ht2 ⟨ht1.1, h⟩
    exact ⟨t, ht1.1, by omega⟩
  -- For `j ∈ act`: bound `rsPotential (update a j (a j - 1)) qs` relative to `rsPotential a qs`.
  have hstep_surplus : ∀ j ∈ act, j ∉ B →
      rsPotential (Function.update a j (a j - 1)) qs ≤ rsPotential a qs := by
    intro j hj hjB
    have hlt : topLeafCount qs j < a j := by
      simp only [B, Finset.mem_filter, hj, true_and, not_le] at hjB
      exact hjB
    unfold rsPotential
    refine Finset.sum_le_sum fun s _ ↦ ?_
    have hrem_le : ∀ r : Fin Δ,
        remLocalCap (Function.update a j (a j - 1)) qs r s ≤ remLocalCap a qs r s := by
      intro r
      unfold remLocalCap
      by_cases hrj : r = j
      · subst hrj; simp; omega
      · simp [Function.update_of_ne hrj]
    have hact_le : activeLocalCount (Function.update a j (a j - 1)) qs s ≤
        activeLocalCount a qs s := by
      refine Finset.card_le_card fun r hr ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      exact lt_of_lt_of_le hr (hrem_le r)
    have hov_imp : isLocalOverflow (Function.update a j (a j - 1)) qs s →
        isLocalOverflow a qs s := by
      unfold isLocalOverflow
      cases hq_s : qs[s] with
      | none => intro _; trivial
      | some r =>
        intro h0
        by_cases hrj : r = j
        · subst hrj
          -- Impossible since `priorLeafCount qs r s < topLeafCount qs r < a r`.
          have hlt_cnt : priorLeafCount qs r s < topLeafCount qs r := by
            have htot := count_priorLeafCount_ge qs r 0
            simp only [Nat.zero_le, and_true, Nat.sub_zero] at htot
            rw [← htot]
            refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨?_, fun heq ↦ ?_⟩)
            · intro u hu
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
              exact hu.2
            · have hs_mem : s ∈ Finset.univ.filter fun u : Fin qs.length ↦ qs[u] = some r :=
                Finset.mem_filter.2 ⟨Finset.mem_univ _, hq_s⟩
              rw [← heq] at hs_mem
              exact lt_irrefl s.1 (Finset.mem_filter.1 hs_mem).2.1
          unfold remLocalCap at h0
          simp only [Function.update_self] at h0
          omega
        · unfold remLocalCap at h0 ⊢
          simp only [Function.update_of_ne hrj] at h0
          exact h0
    split_ifs with h1 h2
    · exact harmonic_mono hact_le
    · exact absurd (hov_imp h1) h2
    · have := harmonic_mono (Nat.zero_le (activeLocalCount a qs s))
      simpa [harmonic_zero] using this
    · exact le_rfl
  -- Work directly on `{j // j ∈ B}` to avoid dummy fallback when `qs = []`.
  have hstep_tight : ∀ (j : Fin Δ) (hj : j ∈ B),
      let t := (hex_tau j hj).choose
      rsPotential (Function.update a j (a j - 1)) qs ≤
        rsPotential a qs + (harmonic (activeLocalCount a qs t - 1) : ℝ) := by
    intro j hj t
    have ht_spec : qs[t] = some j ∧ priorLeafCount qs j t = a j - 1 := (hex_tau j hj).choose_spec
    have hj_act : j ∈ act := (Finset.mem_filter.1 hj).1
    have haj_pos : 0 < a j := (Finset.mem_filter.1 hj_act).2
    have hrem_le : ∀ (r : Fin Δ) (s : Fin qs.length),
        remLocalCap (Function.update a j (a j - 1)) qs r s ≤ remLocalCap a qs r s := by
      intro r s
      unfold remLocalCap
      by_cases hrj : r = j
      · subst hrj; simp; omega
      · simp [Function.update_of_ne hrj]
    have hact_le : ∀ s : Fin qs.length,
        activeLocalCount (Function.update a j (a j - 1)) qs s ≤ activeLocalCount a qs s := by
      intro s
      refine Finset.card_le_card fun r hr ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      exact lt_of_lt_of_le hr (hrem_le r s)
    -- At `s = t`, `j` drops from active (`rem = 1`) to inactive (`rem = 0`).
    have hact_t : activeLocalCount (Function.update a j (a j - 1)) qs t ≤
        activeLocalCount a qs t - 1 := by
      have hj_old : j ∈ Finset.univ.filter fun r : Fin Δ ↦ 0 < remLocalCap a qs r t := by
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        unfold remLocalCap
        rw [ht_spec.2]
        omega
      have hj_new : j ∉ Finset.univ.filter fun r : Fin Δ ↦
          0 < remLocalCap (Function.update a j (a j - 1)) qs r t := by
        intro hmem
        have hpos := (Finset.mem_filter.1 hmem).2
        unfold remLocalCap at hpos
        rw [Function.update_self, ht_spec.2] at hpos
        omega
      have hsub : (Finset.univ.filter fun r : Fin Δ ↦
            0 < remLocalCap (Function.update a j (a j - 1)) qs r t) ⊆
          (Finset.univ.filter fun r : Fin Δ ↦ 0 < remLocalCap a qs r t).erase j := by
        intro r hr
        refine Finset.mem_erase.2 ⟨fun hrj ↦ hj_new (hrj ▸ hr), ?_⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        exact lt_of_lt_of_le hr (hrem_le r t)
      have hcard := Finset.card_le_card hsub
      rwa [Finset.card_erase_of_mem hj_old] at hcard
    -- For `s ≠ t`, any new overflow is already an old overflow.
    have hov_ne : ∀ s : Fin qs.length, s ≠ t →
        isLocalOverflow (Function.update a j (a j - 1)) qs s → isLocalOverflow a qs s := by
      intro s hst hnew
      unfold isLocalOverflow at hnew ⊢
      cases hq_s : qs[s] with
      | none => trivial
      | some r =>
        rw [hq_s] at hnew
        by_cases hrj : r = j
        · subst hrj
          unfold remLocalCap at hnew ⊢
          simp only [Function.update_self] at hnew
          -- Since `s ≠ t` with `qs[_] = some r`, `priorLeafCount qs r s ≠ priorLeafCount qs r t`.
          have hne_cnt : priorLeafCount qs r s ≠ a r - 1 := by
            rw [← ht_spec.2]
            intro heq
            rcases lt_trichotomy s.1 t.1 with hlt | heq_v | hgt
            · have hss : (Finset.univ.filter fun u : Fin qs.length ↦ u.1 < s.1 ∧ qs[u] = some r) ⊂
                  (Finset.univ.filter fun u : Fin qs.length ↦ u.1 < t.1 ∧ qs[u] = some r) := by
                refine Finset.ssubset_iff_subset_ne.2 ⟨fun u hu ↦ ?_, fun hset ↦ ?_⟩
                · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
                  exact ⟨hu.1.trans hlt, hu.2⟩
                · have hs_in : s ∈ Finset.univ.filter fun u : Fin qs.length ↦
                      u.1 < t.1 ∧ qs[u] = some r :=
                    Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt, hq_s⟩
                  rw [← hset] at hs_in
                  exact lt_irrefl s.1 (Finset.mem_filter.1 hs_in).2.1
              exact ne_of_lt (Finset.card_lt_card hss) heq
            · exact hst (Fin.ext heq_v)
            · have hss : (Finset.univ.filter fun u : Fin qs.length ↦ u.1 < t.1 ∧ qs[u] = some r) ⊂
                  (Finset.univ.filter fun u : Fin qs.length ↦ u.1 < s.1 ∧ qs[u] = some r) := by
                refine Finset.ssubset_iff_subset_ne.2 ⟨fun u hu ↦ ?_, fun hset ↦ ?_⟩
                · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
                  exact ⟨hu.1.trans hgt, hu.2⟩
                · have ht_in : t ∈ Finset.univ.filter fun u : Fin qs.length ↦
                      u.1 < s.1 ∧ qs[u] = some r :=
                    Finset.mem_filter.2 ⟨Finset.mem_univ _, hgt, ht_spec.1⟩
                  rw [← hset] at ht_in
                  exact lt_irrefl t.1 (Finset.mem_filter.1 ht_in).2.1
              exact ne_of_gt (Finset.card_lt_card hss) heq
          omega
        · unfold remLocalCap at hnew ⊢
          simp only [Function.update_of_ne hrj] at hnew
          exact hnew
    unfold rsPotential
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ t)]
    have hrest : ∑ s ∈ Finset.univ.erase t,
        (if isLocalOverflow (Function.update a j (a j - 1)) qs s then
          (harmonic (activeLocalCount (Function.update a j (a j - 1)) qs s) : ℝ) else 0) ≤
        ∑ s ∈ Finset.univ.erase t,
          (if isLocalOverflow a qs s then (harmonic (activeLocalCount a qs s) : ℝ) else 0) := by
      refine Finset.sum_le_sum fun s hs ↦ ?_
      have hst : s ≠ t := (Finset.mem_erase.1 hs).1
      split_ifs with h1 h2
      · exact harmonic_mono (hact_le s)
      · exact absurd (hov_ne s hst h1) h2
      · have := harmonic_mono (Nat.zero_le (activeLocalCount a qs s))
        simpa [harmonic_zero] using this
      · exact le_rfl
    have hterm_t : (if isLocalOverflow (Function.update a j (a j - 1)) qs t then
          (harmonic (activeLocalCount (Function.update a j (a j - 1)) qs t) : ℝ) else 0) ≤
        (if isLocalOverflow a qs t then (harmonic (activeLocalCount a qs t) : ℝ) else 0) +
          (harmonic (activeLocalCount a qs t - 1) : ℝ) := by
      have hnonneg : (0 : ℝ) ≤ (harmonic (activeLocalCount a qs t - 1) : ℝ) := by
        simpa [harmonic_zero] using harmonic_mono (Nat.zero_le (activeLocalCount a qs t - 1))
      have hnonneg2 : (0 : ℝ) ≤
          if isLocalOverflow a qs t then (harmonic (activeLocalCount a qs t) : ℝ) else 0 := by
        split_ifs
        · simpa [harmonic_zero] using harmonic_mono (Nat.zero_le _)
        · exact le_rfl
      by_cases h1 : isLocalOverflow (Function.update a j (a j - 1)) qs t
      · simp only [h1, ↓reduceIte]
        linarith [harmonic_mono hact_t]
      · simp only [h1, ↓reduceIte]
        linarith
    linarith
  -- Step 4: Bound `∑ j ∈ B, H_{activeLocalCount a qs (τ j) - 1}` by `∑ d ∈ Ico 1 k, H_d`.
  have hB_sum : ∑ j ∈ B.attach,
      (harmonic (activeLocalCount a qs (hex_tau j.1 j.2).choose - 1) : ℝ) ≤
      ∑ d ∈ Finset.Ico 1 k, (harmonic d : ℝ) := by
    let f : {j // j ∈ B} → Fin qs.length := fun j ↦ (hex_tau j.1 j.2).choose
    have hf_inj : Function.Injective f := by
      intro j₁ j₂ heq
      have h1 := (hex_tau j₁.1 j₁.2).choose_spec.1
      have h2 := (hex_tau j₂.1 j₂.2).choose_spec.1
      rw [show (hex_tau j₁.1 j₁.2).choose = (hex_tau j₂.1 j₂.2).choose from heq] at h1
      exact Subtype.ext (Option.some.inj (h1.symm.trans h2))
    -- For each `j ∈ B`, every `j' ∈ B` with `f j' < f j` is ALREADY inactive at `f j`!
    have hact_ub : ∀ j : {j // j ∈ B},
        activeLocalCount a qs (f j) ≤
          k - (Finset.univ.filter fun j' : {j // j ∈ B} ↦ f j' < f j).card := by
      intro j
      let dead := (Finset.univ.filter fun j' : {j // j ∈ B} ↦ f j' < f j).map
        ⟨Subtype.val, Subtype.val_injective⟩
      have hdead_sub : dead ⊆ act := by
        intro r hr
        simp only [dead, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk] at hr
        rcases hr with ⟨j', _, rfl⟩
        exact (Finset.mem_filter.1 j'.2).1
      have hact_sub : (Finset.univ.filter fun r : Fin Δ ↦ 0 < remLocalCap a qs r (f j)) ⊆
          act \ dead := by
        intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
        refine Finset.mem_sdiff.2 ⟨?_, ?_⟩
        · simp only [act, Finset.mem_filter, Finset.mem_univ, true_and]
          unfold remLocalCap at hr
          omega
        · intro hmem
          simp only [dead, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Function.Embedding.coeFn_mk] at hmem
          rcases hmem with ⟨j', hlt, rfl⟩
          -- `j'` had `a j' - 1` occurrences strictly before `f j'`, PLUS `f j'` itself `< f j`!
          have hspec' := (hex_tau j'.1 j'.2).choose_spec
          have hsub_occ : insert (f j')
              (Finset.univ.filter fun u : Fin qs.length ↦ u.1 < (f j').1 ∧ qs[u] = some j'.1) ⊆
              (Finset.univ.filter fun u : Fin qs.length ↦ u.1 < (f j).1 ∧ qs[u] = some j'.1) := by
            intro u hu
            simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
            rcases hu with rfl | ⟨hu1, hu2⟩
            · exact ⟨hlt, hspec'.1⟩
            · exact ⟨hu1.trans hlt, hu2⟩
          have hnotmem : f j' ∉ Finset.univ.filter fun u : Fin qs.length ↦
              u.1 < (f j').1 ∧ qs[u] = some j'.1 := by simp
          have hcard_ge := Finset.card_le_card hsub_occ
          rw [Finset.card_insert_of_notMem hnotmem] at hcard_ge
          have hcnt' : (Finset.univ.filter fun u : Fin qs.length ↦
              u.1 < (f j').1 ∧ qs[u] = some j'.1).card = a j'.1 - 1 := hspec'.2
          have hpos' : 0 < a j'.1 := (Finset.mem_filter.1 (Finset.mem_filter.1 j'.2).1).2
          unfold remLocalCap priorLeafCount at hr
          omega
      have hcard := Finset.card_le_card hact_sub
      rw [Finset.card_sdiff_of_subset hdead_sub, Finset.card_map] at hcard
      exact hcard
    -- The rank map `j ↦ k - 1 - #{j' | f j' < f j}` injects `B.attach` into `Ico 1 k`!
    let cntLt : {j // j ∈ B} → ℕ :=
      fun j ↦ (Finset.univ.filter fun j' : {j // j ∈ B} ↦ f j' < f j).card
    let rankMap : {j // j ∈ B} → ℕ := fun j ↦ k - 1 - cntLt j
    have hrank_lt : ∀ j : {j // j ∈ B}, cntLt j < B.card := by
      intro j
      have hss : (Finset.univ.filter fun j' : {j // j ∈ B} ↦ f j' < f j) ⊂ Finset.univ := by
        refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_univ _, fun heq ↦ ?_⟩
        have : j ∈ Finset.univ.filter fun j' : {j // j ∈ B} ↦ f j' < f j :=
          heq.symm ▸ Finset.mem_univ j
        exact lt_irrefl (f j) (Finset.mem_filter.1 this).2
      simpa [cntLt, Fintype.card_coe] using Finset.card_lt_card hss
    have hrank_mem : ∀ j ∈ B.attach, rankMap j ∈ Finset.Ico 1 k := by
      intro j _
      have hlt := hrank_lt j
      rw [Finset.mem_Ico]
      change 1 ≤ k - 1 - cntLt j ∧ k - 1 - cntLt j < k
      omega
    have hrank_inj : Set.InjOn rankMap (B.attach : Set {j // j ∈ B}) := by
      intro j₁ _ j₂ _ heq
      have hlt1 := hrank_lt j₁
      have hlt2 := hrank_lt j₂
      have hcard_eq : cntLt j₁ = cntLt j₂ := by
        change k - 1 - cntLt j₁ = k - 1 - cntLt j₂ at heq
        omega
      rcases lt_trichotomy (f j₁) (f j₂) with hlt | hfeq | hgt
      · have hss : (Finset.univ.filter fun j' : {j // j ∈ B} ↦ f j' < f j₁) ⊂
            (Finset.univ.filter fun j' : {j // j ∈ B} ↦ f j' < f j₂) := by
          refine Finset.ssubset_iff_subset_ne.2 ⟨fun x hx ↦ ?_, fun hset ↦ ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            exact hx.trans hlt
          · have : j₁ ∈ Finset.univ.filter fun j' : {j // j ∈ B} ↦ f j' < f j₂ := by simp [hlt]
            rw [← hset] at this
            exact lt_irrefl (f j₁) (Finset.mem_filter.1 this).2
        exact absurd hcard_eq (ne_of_lt (Finset.card_lt_card hss))
      · exact hf_inj hfeq
      · have hss : (Finset.univ.filter fun j' : {j // j ∈ B} ↦ f j' < f j₂) ⊂
            (Finset.univ.filter fun j' : {j // j ∈ B} ↦ f j' < f j₁) := by
          refine Finset.ssubset_iff_subset_ne.2 ⟨fun x hx ↦ ?_, fun hset ↦ ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            exact hx.trans hgt
          · have : j₂ ∈ Finset.univ.filter fun j' : {j // j ∈ B} ↦ f j' < f j₁ := by simp [hgt]
            rw [← hset] at this
            exact lt_irrefl (f j₂) (Finset.mem_filter.1 this).2
        exact absurd hcard_eq (ne_of_gt (Finset.card_lt_card hss))
    calc
      ∑ j ∈ B.attach, (harmonic (activeLocalCount a qs (f j) - 1) : ℝ)
        ≤ ∑ j ∈ B.attach, (harmonic (rankMap j) : ℝ) := by
          refine Finset.sum_le_sum fun j _ ↦ harmonic_mono ?_
          have hub : activeLocalCount a qs (f j) ≤ k - cntLt j := hact_ub j
          change activeLocalCount a qs (f j) - 1 ≤ k - 1 - cntLt j
          omega
      _ = ∑ d ∈ B.attach.image rankMap, (harmonic d : ℝ) :=
          (Finset.sum_image (f := fun d : ℕ ↦ (harmonic d : ℝ)) (g := rankMap)
            (fun x hx y hy h ↦ hrank_inj hx hy h)).symm
      _ ≤ ∑ d ∈ Finset.Ico 1 k, (harmonic d : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun d _ _ ↦ ?_)
          · intro d hd
            rcases Finset.mem_image.1 hd with ⟨j, hj, rfl⟩
            exact hrank_mem j hj
          · simpa [harmonic_zero] using harmonic_mono (Nat.zero_le d)
  -- Step 5: Combine `B` and `act \ B` and apply `sum_harmonic_Ico`.
  have hsum_act : ∑ j ∈ act, rsPotential (Function.update a j (a j - 1)) qs ≤
      (k : ℝ) * rsPotential a qs + (k : ℝ) * ((harmonic k : ℝ) - 1) := by
    have hsplit : act = B ∪ (act \ B) := by
      ext j; simp only [Finset.mem_union, Finset.mem_sdiff, B, Finset.mem_filter]
      tauto
    have hdisj : Disjoint B (act \ B) := Finset.disjoint_sdiff
    rw [hsplit, Finset.sum_union hdisj]
    have h1 : ∑ j ∈ B, rsPotential (Function.update a j (a j - 1)) qs ≤
        (B.card : ℝ) * rsPotential a qs +
          ∑ j ∈ B.attach, (harmonic (activeLocalCount a qs (hex_tau j.1 j.2).choose - 1) : ℝ) := by
      rw [← Finset.sum_attach B]
      calc
        ∑ j ∈ B.attach, rsPotential (Function.update a j.1 (a j.1 - 1)) qs
          ≤ ∑ j ∈ B.attach,
              (rsPotential a qs +
                (harmonic (activeLocalCount a qs (hex_tau j.1 j.2).choose - 1) : ℝ)) :=
            Finset.sum_le_sum fun j _ ↦ hstep_tight j.1 j.2
        _ = (B.card : ℝ) * rsPotential a qs +
              ∑ j ∈ B.attach,
                (harmonic (activeLocalCount a qs (hex_tau j.1 j.2).choose - 1) : ℝ) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
    have h2 : ∑ j ∈ act \ B, rsPotential (Function.update a j (a j - 1)) qs ≤
        ((act \ B).card : ℝ) * rsPotential a qs := by
      calc
        ∑ j ∈ act \ B, rsPotential (Function.update a j (a j - 1)) qs
          ≤ ∑ _j ∈ act \ B, rsPotential a qs :=
            Finset.sum_le_sum fun j hj ↦
              hstep_surplus j (Finset.mem_sdiff.1 hj).1 (Finset.mem_sdiff.1 hj).2
        _ = ((act \ B).card : ℝ) * rsPotential a qs := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hcards : (B.card : ℝ) + ((act \ B).card : ℝ) = (k : ℝ) := by
      have hsub : B ⊆ act := Finset.filter_subset _ _
      have hnat : B.card + (act \ B).card = act.card := by
        rw [add_comm]
        exact Finset.card_sdiff_add_card_eq_card hsub
      exact_mod_cast hnat
    have hharm := sum_harmonic_Ico k hk_pos
    have hmul_sum : (B.card : ℝ) * rsPotential a qs + ((act \ B).card : ℝ) * rsPotential a qs =
        (k : ℝ) * rsPotential a qs := by
      rw [← add_mul, hcards]
    linarith [hB_sum]
  have hk_real_pos : (0 : ℝ) < (k : ℝ) := by positivity
  calc
    1 + (k : ℝ)⁻¹ * ∑ j ∈ act, rsPotential (Function.update a j (a j - 1)) qs
      ≤ 1 + (k : ℝ)⁻¹ * ((k : ℝ) * rsPotential a qs + (k : ℝ) * ((harmonic k : ℝ) - 1)) := by
        gcongr
    _ = (harmonic k : ℝ) + rsPotential a qs := by
        field_simp [hk_real_pos.ne']
        ring

/-- Potential upper bound on `rsTopTraversals`. -/
private lemma rsTopTraversals_le_rsPotential (Q : List (Option (Fin Δ))) :
    ∀ a : Fin Δ → ℕ, Q.length ≤ ∑ i : Fin Δ, a i →
      rsTopTraversals a Q ≤ rsPotential a Q := by
  induction Q with
  | nil =>
    intro a _
    simp [rsTopTraversals, rsPotential]
  | cons q qs ih =>
    intro a hcap
    cases q with
    | none =>
      obtain ⟨hact_ne, hpot⟩ := rsPotential_overflow_step a none qs (Or.inl rfl) hcap
      unfold rsTopTraversals
      simp only [hact_ne, ↓reduceIte]
      have hstep : ∑ j ∈ Finset.univ.filter (fun j : Fin Δ ↦ 0 < a j),
          rsTopTraversals (Function.update a j (a j - 1)) qs ≤
          ∑ j ∈ Finset.univ.filter (fun j : Fin Δ ↦ 0 < a j),
            rsPotential (Function.update a j (a j - 1)) qs := by
        refine Finset.sum_le_sum fun j hj ↦ ih _ ?_
        have hj_pos : 0 < a j := (Finset.mem_filter.1 hj).2
        have hsum : ∑ i : Fin Δ, Function.update a j (a j - 1) i = (∑ i : Fin Δ, a i) - 1 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self]
          have hrest : ∑ i ∈ Finset.univ.erase j, Function.update a j (a j - 1) i =
              ∑ i ∈ Finset.univ.erase j, a i :=
            Finset.sum_congr rfl fun i hi ↦ Function.update_of_ne (Finset.mem_erase.1 hi).1 _ _
          rw [hrest]; omega
        simp only [List.length_cons] at hcap
        omega
      calc
        1 + ((Finset.univ.filter fun j : Fin Δ ↦ 0 < a j).card : ℝ)⁻¹ *
            ∑ j ∈ Finset.univ.filter (fun j : Fin Δ ↦ 0 < a j),
              rsTopTraversals (Function.update a j (a j - 1)) qs
          ≤ 1 + ((Finset.univ.filter fun j : Fin Δ ↦ 0 < a j).card : ℝ)⁻¹ *
              ∑ j ∈ Finset.univ.filter (fun j : Fin Δ ↦ 0 < a j),
                rsPotential (Function.update a j (a j - 1)) qs := by gcongr
        _ ≤ rsPotential a (none :: qs) := hpot
    | some i =>
      by_cases hai : 0 < a i
      · unfold rsTopTraversals
        simp only [hai, ↓reduceIte]
        rw [← rsPotential_local_step a i hai qs]
        refine ih _ ?_
        have hsum : ∑ j : Fin Δ, Function.update a i (a i - 1) j = (∑ j : Fin Δ, a j) - 1 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
          have hrest : ∑ j ∈ Finset.univ.erase i, Function.update a i (a i - 1) j =
              ∑ j ∈ Finset.univ.erase i, a j :=
            Finset.sum_congr rfl fun j hj ↦ Function.update_of_ne (Finset.mem_erase.1 hj).1 _ _
          rw [hrest]; omega
        simp only [List.length_cons] at hcap
        omega
      · have hai0 : a i = 0 := by omega
        obtain ⟨hact_ne, hpot⟩ :=
          rsPotential_overflow_step a (some i) qs (Or.inr ⟨i, rfl, hai0⟩) hcap
        unfold rsTopTraversals
        simp only [hai, ↓reduceIte, hact_ne]
        have hstep : ∑ j ∈ Finset.univ.filter (fun j : Fin Δ ↦ 0 < a j),
            rsTopTraversals (Function.update a j (a j - 1)) qs ≤
            ∑ j ∈ Finset.univ.filter (fun j : Fin Δ ↦ 0 < a j),
              rsPotential (Function.update a j (a j - 1)) qs := by
          refine Finset.sum_le_sum fun j hj ↦ ih _ ?_
          have hj_pos : 0 < a j := (Finset.mem_filter.1 hj).2
          have hsum : ∑ r : Fin Δ, Function.update a j (a j - 1) r = (∑ r : Fin Δ, a r) - 1 := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
              ← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self]
            have hrest : ∑ r ∈ Finset.univ.erase j, Function.update a j (a j - 1) r =
                ∑ r ∈ Finset.univ.erase j, a r :=
              Finset.sum_congr rfl fun r hr ↦ Function.update_of_ne (Finset.mem_erase.1 hr).1 _ _
            rw [hrest]; omega
          simp only [List.length_cons] at hcap
          omega
        calc
          1 + ((Finset.univ.filter fun j : Fin Δ ↦ 0 < a j).card : ℝ)⁻¹ *
              ∑ j ∈ Finset.univ.filter (fun j : Fin Δ ↦ 0 < a j),
                rsTopTraversals (Function.update a j (a j - 1)) qs
            ≤ 1 + ((Finset.univ.filter fun j : Fin Δ ↦ 0 < a j).card : ℝ)⁻¹ *
                ∑ j ∈ Finset.univ.filter (fun j : Fin Δ ↦ 0 < a j),
                  rsPotential (Function.update a j (a j - 1)) qs := by gcongr
          _ ≤ rsPotential a (some i :: qs) := hpot

/-- **Lemma `lem:root-edge`** (Lemma 4.3 in Gupta–Lewi 2012, `main.tex` lines 531–537):
the expected number `γ` of requests in `R ∪ R'` traversing a root-edge under the Random-Subtree
algorithm satisfies `γ ≤ H_Δ * (|R'| + ∑_{i=1}^Δ (r̂(c_i(v_r)) - ŝ(c_i(v_r)))^+)`. -/
theorem rs_root_edge_bound (a : Fin Δ → ℕ) (Q : List (Option (Fin Δ)))
    (hcap : Q.length ≤ ∑ i : Fin Δ, a i) :
    rsTopTraversals a Q ≤
      (harmonic Δ : ℝ) *
        ((topRootCount Q : ℝ) + ∑ i : Fin Δ, ((topLeafCount Q i - a i : ℕ) : ℝ)) :=
  (rsTopTraversals_le_rsPotential Q a hcap).trans (rsPotential_le_initial a Q)

end RootEdge

end Papers.arxiv_2510_20288
