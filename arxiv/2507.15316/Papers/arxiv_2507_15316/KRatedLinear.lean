module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedek Nagy, "A Myhill-Nerode Type
   Characterization of 2detLIN Languages", arXiv:2507.15316, https://arxiv.org/abs/2507.15316,
   DOI: https://doi.org/10.4204/EPTCS.422.6. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Computability.Languages.MyhillNerode
public import Mathlib.Computability.MyhillNerode
public import Papers.arxiv_2507_15316.BorderClassification
public import Papers.arxiv_2507_15316.KRatedGrammar

import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `k`-Rated Linear Languages and the Myhill–Nerode Specialization

This module formalizes Theorem `k-ratedTHM` and Corollary `corr` of Benedek Nagy,
*A Myhill-Nerode Type Characterization of 2detLIN Languages* (`arXiv:2507.15316`,
DOI `10.4204/EPTCS.422.6`), Section 4:

- **Theorem 3 (`k-ratedTHM`, `main.tex:696-712`)**: every `k`-rated linear language
  (`k = m / n` with `Nat.Coprime m n` and `n ≠ 0`) is accepted by a complete deterministic
  linear automaton alternating `n` steps of the left head and `m` steps of the right head,
  and induces a complete crossing-free finite pseudo BC with uniform head stepping and
  deterministic class transitions (`thm_kRated`). In particular, every fix-rated linear
  language belongs to `2detLIN` (`isFixRatedLinear_is2detLIN`).
- **Sharpness of `(pseudo)` in Theorem 3**: on `L = ⊤` over `Bool` with `k = 1/1`, no
  true BC can simultaneously respect the `(1 left, 1 right)` schedule and step uniformly
  within every class (`kRated_true_bc_counterexample`), confirming that the parenthetical
  `(pseudo)` in `main.tex:698` is essential when `m ≥ 1`.
- **Corollary 1 (`corr`, `main.tex:723-725`)**: `0`-rated linear languages coincide with
  regular languages (`isZeroRatedLinear_iff_isRegular`), and Theorem 1 / Theorem 3
  specialize directly to the classical Myhill–Nerode theorem (`corr_myhill_nerode`,
  `isRegular_iff_finite_leftOnlyBC_cslib`), with canonical bijections between the left-only
  border classification `leftOnlyBC L`, Mathlib's `Set.range L.leftQuotient`, and Cslib's
  `L.NerodeQuotient`.
-/

public section

namespace Papers.arxiv_2507_15316

universe u

/-! ### The Alternating `(n left, m right)` Complete Deterministic Linear Automaton -/

/-- A complete deterministic linear automaton reads every input with the alternating
`(n left, m right)` head schedule (`main.tex:702-711`): at step `t`, the first (left) head
moves iff `t % (n + m) < n`, and the second (right) head moves iff `n ≤ t % (n + m)`. -/
def HasAlternatingHeadSchedule {Q : Type*} {T : Type u} (m n : ℕ)
    (A : LinearAutomaton Q T) : Prop :=
  ∀ (w : List T) (q : Q) (u v : List T),
    A.TraceSteps A.start w q [] u v →
    ((u.length + v.length) % (n + m) < n → ∀ a : T, A.stepRight q a = ∅) ∧
    (n ≤ (u.length + v.length) % (n + m) → ∀ a : T, A.stepLeft q a = ∅)

private theorem traceSteps_reindex_mp {Q Q' : Type*} {T : Type u}
    (A : LinearAutomaton Q T) (e : Q ≃ Q') {q₁ q₂ : Q'} {w₁ w₂ u v : List T}
    (h : (A.reindex e).TraceSteps q₁ w₁ q₂ w₂ u v) :
    A.TraceSteps (e.symm q₁) w₁ (e.symm q₂) w₂ u v := by
  induction h with
  | refl q w => exact LinearAutomaton.TraceSteps.refl (e.symm q) w
  | @leftStep _ q'' _ _ _ _ _ _ ha _ ih =>
    rcases ha with ⟨q', hq', heq⟩
    have hq'eq : q' = e.symm q'' := by simpa using congrArg e.symm heq
    exact LinearAutomaton.TraceSteps.leftStep (hq'eq ▸ hq') ih
  | @rightStep _ q'' _ _ _ _ _ _ ha _ ih =>
    rcases ha with ⟨q', hq', heq⟩
    have hq'eq : q' = e.symm q'' := by simpa using congrArg e.symm heq
    exact LinearAutomaton.TraceSteps.rightStep (hq'eq ▸ hq') ih

private theorem hasAlternatingHeadSchedule_reindex {Q Q' : Type*} {T : Type u} {m n : ℕ}
    {A : LinearAutomaton Q T} (e : Q ≃ Q') (h : HasAlternatingHeadSchedule m n A) :
    HasAlternatingHeadSchedule m n (A.reindex e) := by
  intro w q' u v ht
  have ht0 := traceSteps_reindex_mp A e ht
  have hstart : e.symm (A.reindex e).start = A.start := by simp
  rw [hstart] at ht0
  obtain ⟨h1, h2⟩ := h w (e.symm q') u v ht0
  refine ⟨fun hlt a ↦ ?_, fun hge a ↦ ?_⟩
  · simp [h1 hlt a]
  · simp [h2 hge a]

private theorem exists_alternating_automaton_of_normRatedSystem {T : Type u} {m n : ℕ}
    (hn : n ≠ 0) (S : NormRatedSystem T m n) :
    ∃ (Q : Type) (_ : Fintype Q) (A : LinearAutomaton Q T),
      A.IsCompleteOneHead ∧
      A.language = S.language ∧
      HasAlternatingHeadSchedule m n A := by
  classical
  have hnm_pos : 0 < n + m := by omega
  let alpha : Finset T :=
    (S.linRules.biUnion fun r ↦ r.2.1.toFinset ∪ r.2.2.2.toFinset) ∪
    (S.termRules.biUnion fun r ↦ r.2.toFinset)
  let enc (a : T) : Option { x : T // x ∈ alpha } :=
    if h : a ∈ alpha then some ⟨a, h⟩ else none
  have henc_inj : ∀ {w₁ w₂ : List T},
      (∀ x ∈ w₂, x ∈ alpha) → (w₁.map enc = w₂.map enc ↔ w₁ = w₂) := by
    intro w₁ w₂ hw₂
    constructor
    · intro hmap
      have hlen : w₁.length = w₂.length := by
        simpa using congrArg List.length hmap
      apply List.ext_getElem hlen
      intro i hi₁ hi₂
      have hget := congrArg (fun l ↦ l[i]?) hmap
      simp only [List.getElem?_map, List.getElem?_eq_getElem hi₁,
        List.getElem?_eq_getElem hi₂, Option.map_some] at hget
      have hmem2 : w₂[i] ∈ alpha := hw₂ w₂[i] (List.getElem_mem hi₂)
      have he2 : enc w₂[i] = some ⟨w₂[i], hmem2⟩ := by
        dsimp only [enc]
        simp only [hmem2, ↓reduceDIte]
      have he1 : enc w₁[i] = some ⟨w₂[i], hmem2⟩ := (Option.some.inj hget).trans he2
      dsimp only [enc] at he1
      split_ifs at he1 with hmem1
      exact congrArg Subtype.val (Option.some.inj he1)
    · rintro rfl
      rfl
  let Q₀ := Finset S.N × Fin (n + m) ×
    (Fin n → Option { x : T // x ∈ alpha }) ×
    (Fin m → Option { x : T // x ∈ alpha })
  let emptyL : Fin n → Option { x : T // x ∈ alpha } := fun _ ↦ none
  let emptyR : Fin m → Option { x : T // x ∈ alpha } := fun _ ↦ none
  let startQ : Q₀ := ({S.start}, ⟨0, hnm_pos⟩, emptyL, emptyR)
  let headFn : Q₀ → Head := fun s ↦ if s.2.1.val < n then Head.left else Head.right
  let nextFn : Q₀ → T → Q₀ := fun ⟨cur, ph, bufL, bufR⟩ a ↦
    let bufL' := if h : ph.val < n then Function.update bufL ⟨ph.val, h⟩ (enc a) else bufL
    let bufR' := if h : ph.val < n then bufR
      else Function.update bufR ⟨n + m - 1 - ph.val, by omega⟩ (enc a)
    if hlt : ph.val + 1 < n + m then
      (cur, ⟨ph.val + 1, hlt⟩, bufL', bufR')
    else
      let uEnc := List.ofFn bufL'
      let vEnc := List.ofFn bufR'
      let cur' : Finset S.N := (S.linRules.filter fun (r : S.N × List T × S.N × List T) ↦
        r.1 ∈ (cur : Finset S.N) ∧ r.2.1.map enc = uEnc ∧ r.2.2.2.map enc = vEnc).image
        (fun r ↦ r.2.2.1)
      (cur', ⟨0, hnm_pos⟩, emptyL, emptyR)
  let acceptSet : Set Q₀ := { ⟨cur, ph, bufL, bufR⟩ |
    ∃ A ∈ cur, ∃ t : List T, (A, t) ∈ S.termRules ∧
      t.map enc = (List.ofFn bufL).take (min ph.val n) ++
        (List.ofFn bufR).drop (m - (ph.val - n)) }
  let A : LinearAutomaton Q₀ T := LinearAutomaton.ofHeadStep headFn nextFn startQ acceptSet
  have hAcomp : A.IsCompleteOneHead := LinearAutomaton.isCompleteOneHead_ofHeadStep _ _ _ _
  have hstep_L : ∀ (s : Q₀) (a : T), s.2.1.val < n → nextFn s a ∈ A.stepLeft s a := by
    intro s a hlt
    simp [A, headFn, hlt]
  have hstep_R : ∀ (s : Q₀) (a : T), ¬ s.2.1.val < n → nextFn s a ∈ A.stepRight s a := by
    intro s a hge
    simp [A, headFn, Nat.not_lt.mp hge]
  -- Partial-cycle invariant: for `0 ≤ k < n + m`, reading `u` (`min k n`) left and `v`
  -- (`k - n`) right from `(cur, 0, emptyL, emptyR)` leaves `mid` unread and buffers `u` & `v`.
  have hpartial : ∀ (k : ℕ) (hk : k < n + m) (cur : Finset S.N) (u v mid : List T),
      u.length = min k n → v.length = k - n →
      ∃ (bufL : Fin n → Option { x : T // x ∈ alpha })
        (bufR : Fin m → Option { x : T // x ∈ alpha }),
        A.TraceSteps (cur, ⟨0, hnm_pos⟩, emptyL, emptyR) (u ++ mid ++ v)
          (cur, ⟨k, hk⟩, bufL, bufR) mid u v ∧
        (List.ofFn bufL).take (min k n) = u.map enc ∧
        (List.ofFn bufR).drop (m - (k - n)) = v.map enc := by
    intro k
    induction k with
    | zero =>
      intro hk cur u v mid hu hv
      have hu0 : u = [] := List.eq_nil_of_length_eq_zero (by simpa using hu)
      have hv0 : v = [] := List.eq_nil_of_length_eq_zero (by simpa using hv)
      subst hu0 hv0
      refine ⟨emptyL, emptyR, by simpa using LinearAutomaton.TraceSteps.refl _ mid, ?_, ?_⟩
      · simp
      · simp
    | succ k ih =>
      intro hk cur u v mid hu hv
      by_cases hkn : k < n
      · have hu_ne : u ≠ [] := by
          intro hnil
          simp only [hnil, List.length_nil] at hu
          omega
        have hu_eq : u.dropLast ++ [u.getLast hu_ne] = u := List.dropLast_append_getLast hu_ne
        set u₁ := u.dropLast
        set a := u.getLast hu_ne
        have hu₁_len : u₁.length = min k n := by
          have := congrArg List.length hu_eq
          simp only [List.length_append, List.length_singleton, hu] at this
          omega
        have hv_len : v.length = k - n := by omega
        obtain ⟨bufL, bufR, htr, hL_eq, hR_eq⟩ := ih (by omega) cur u₁ v (a :: mid) hu₁_len hv_len
        let bufL' := Function.update bufL ⟨k, hkn⟩ (enc a)
        have hnxt : nextFn (cur, ⟨k, by omega⟩, bufL, bufR) a =
            (cur, ⟨k + 1, hk⟩, bufL', bufR) := by
          dsimp only [nextFn]
          simp only [hkn, hk, ↓reduceDIte]
          rfl
        have htr_step : A.TraceSteps (cur, ⟨k, by omega⟩, bufL, bufR) (a :: mid)
            (cur, ⟨k + 1, hk⟩, bufL', bufR) mid [a] [] :=
          LinearAutomaton.TraceSteps.leftStep (hnxt ▸ hstep_L _ a hkn)
            (LinearAutomaton.TraceSteps.refl _ mid)
        have htr' : A.TraceSteps (cur, ⟨0, hnm_pos⟩, emptyL, emptyR) (u ++ mid ++ v)
            (cur, ⟨k + 1, hk⟩, bufL', bufR) mid u v := by
          have hword : u₁ ++ (a :: mid) ++ v = u ++ mid ++ v := by
            rw [← hu_eq]
            simp [List.append_assoc]
          have hc := htr.trans htr_step
          simpa [hword, hu_eq] using hc
        have hL_eq' : (List.ofFn bufL').take (min (k + 1) n) = u.map enc := by
          have hmin : min (k + 1) n = k + 1 := Nat.min_eq_left hkn
          rw [hmin]
          apply List.ext_getElem
          · simp [hu, hmin]
          · intro i hi₁ hi₂
            simp only [List.length_take, List.length_ofFn, List.length_map] at hi₁ hi₂
            rw [List.getElem_take, List.getElem_ofFn, List.getElem_map]
            by_cases hik : i < k
            · have hne : (⟨i, by omega⟩ : Fin n) ≠ ⟨k, hkn⟩ := by
                intro h
                have := congrArg Fin.val h
                dsimp only at this
                omega
              dsimp only [bufL']
              rw [Function.update_of_ne hne]
              have hprev := congrArg (fun l ↦ l[i]?) hL_eq
              have hmink : min k n = k := Nat.min_eq_left (Nat.le_of_lt hkn)
              have hi_u₁ : i < u₁.length := by rw [hu₁_len, hmink]; omega
              have hgetL : ((List.ofFn bufL).take (min k n))[i]? = some (bufL ⟨i, by omega⟩) := by
                rw [List.getElem?_take_of_lt (by omega),
                  List.getElem?_eq_getElem (by simp; omega), List.getElem_ofFn]
              have hgetR : (u₁.map enc)[i]? = some (enc u₁[i]) := by
                rw [List.getElem?_map, List.getElem?_eq_getElem hi_u₁]
                rfl
              rw [hgetL, hgetR] at hprev
              have hu_i : u₁[i] = u[i] := by
                have := congrArg (fun l ↦ l[i]?) hu_eq
                rw [List.getElem?_append_left hi_u₁, List.getElem?_eq_getElem hi_u₁,
                  List.getElem?_eq_getElem hi₂] at this
                exact Option.some.inj this
              exact (Option.some.inj hprev).trans (congrArg enc hu_i)
            · have hik_eq : i = k := by omega
              subst hik_eq
              dsimp only [bufL']
              rw [Function.update_self]
              congr 1
              have hu_k : a = u[i] := by
                have := congrArg (fun l ↦ l[i]?) hu_eq
                have hlen1 : u₁.length = i := by omega
                rw [List.getElem?_append_right (by omega), hlen1, Nat.sub_self,
                  List.getElem?_cons_zero, List.getElem?_eq_getElem hi₂] at this
                exact Option.some.inj this
              exact hu_k
        have hR_eq' : (List.ofFn bufR).drop (m - (k + 1 - n)) = v.map enc := by
          have h1 : k + 1 - n = 0 := by omega
          have h2 : k - n = 0 := by omega
          simpa [h1, h2] using hR_eq
        exact ⟨bufL', bufR, htr', hL_eq', hR_eq'⟩
      · cases v with
        | nil =>
          simp only [List.length_nil] at hv
          omega
        | cons a v₁ =>
          have hu_len : u.length = min k n := by omega
          have hv₁_len : v₁.length = k - n := by
            simp only [List.length_cons] at hv
            omega
          obtain ⟨bufL, bufR, htr, hL_eq, hR_eq⟩ :=
            ih (by omega) cur u v₁ (mid ++ [a]) hu_len hv₁_len
          let idx : Fin m := ⟨n + m - 1 - k, by omega⟩
          let bufR' := Function.update bufR idx (enc a)
          have hnxt : nextFn (cur, ⟨k, by omega⟩, bufL, bufR) a =
              (cur, ⟨k + 1, hk⟩, bufL, bufR') := by
            dsimp only [nextFn]
            simp only [hkn, hk, ↓reduceDIte]
            rfl
          have htr_step : A.TraceSteps (cur, ⟨k, by omega⟩, bufL, bufR) (mid ++ [a])
              (cur, ⟨k + 1, hk⟩, bufL, bufR') mid [] [a] :=
            LinearAutomaton.TraceSteps.rightStep (hnxt ▸ hstep_R _ a hkn)
              (LinearAutomaton.TraceSteps.refl _ mid)
          have htr' : A.TraceSteps (cur, ⟨0, hnm_pos⟩, emptyL, emptyR) (u ++ mid ++ (a :: v₁))
              (cur, ⟨k + 1, hk⟩, bufL, bufR') mid u (a :: v₁) := by
            have hc := htr.trans htr_step
            simpa [List.append_assoc] using hc
          have hL_eq' : (List.ofFn bufL).take (min (k + 1) n) = u.map enc := by
            have h1 : min (k + 1) n = n := Nat.min_eq_right (by omega)
            have h2 : min k n = n := Nat.min_eq_right (by omega)
            simpa [h1, h2] using hL_eq
          have hR_eq' : (List.ofFn bufR').drop (m - (k + 1 - n)) = (a :: v₁).map enc := by
            apply List.ext_getElem
            · simp only [List.length_drop, List.length_ofFn, List.length_map, List.length_cons]
              omega
            · intro i hi₁ hi₂
              simp only [List.length_drop, List.length_ofFn, List.length_map,
                List.length_cons] at hi₁ hi₂
              rw [List.getElem_drop, List.getElem_ofFn, List.getElem_map]
              cases i with
              | zero =>
                have hidx : (⟨m - (k + 1 - n) + 0, by omega⟩ : Fin m) = idx := by
                  apply Fin.ext
                  dsimp only [idx]
                  omega
                rw [hidx]
                dsimp only [bufR']
                rw [Function.update_self]
                rfl
              | succ j =>
                have hne : (⟨m - (k + 1 - n) + (j + 1), by omega⟩ : Fin m) ≠ idx := by
                  intro h
                  have := congrArg Fin.val h
                  dsimp only [idx] at this
                  omega
                dsimp only [bufR']
                rw [Function.update_of_ne hne]
                have hprev := congrArg (fun l ↦ l[j]?) hR_eq
                have hj_lt : j < v₁.length := by omega
                have hidx_eq : m - (k - n) + j = m - (k + 1 - n) + (j + 1) := by omega
                have hgetL : ((List.ofFn bufR).drop (m - (k - n)))[j]? =
                    some (bufR ⟨m - (k + 1 - n) + (j + 1), by omega⟩) := by
                  rw [List.getElem?_drop, List.getElem?_eq_getElem (by simp; omega),
                    List.getElem_ofFn]
                  congr 2
                  exact Fin.ext hidx_eq
                have hgetR : (v₁.map enc)[j]? = some (enc v₁[j]) := by
                  rw [List.getElem?_map, List.getElem?_eq_getElem hj_lt]
                  rfl
                rw [hgetL, hgetR] at hprev
                exact Option.some.inj hprev
          exact ⟨bufL, bufR', htr', hL_eq', hR_eq'⟩
  -- Complete one full cycle of `(n left, m right)` steps.
  have hfull_cycle : ∀ (cur : Finset S.N) (u v mid : List T),
      u.length = n → v.length = m →
      A.TraceSteps (cur, ⟨0, hnm_pos⟩, emptyL, emptyR) (u ++ mid ++ v)
        ((S.linRules.filter fun r ↦
            r.1 ∈ cur ∧ r.2.1.map enc = u.map enc ∧ r.2.2.2.map enc = v.map enc).image
            (fun r ↦ r.2.2.1),
          ⟨0, hnm_pos⟩, emptyL, emptyR) mid u v := by
    intro cur u v mid hu hv
    by_cases hm : m = 0
    · have hv0 : v = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hv0
      have hu_ne : u ≠ [] := by
        intro hnil
        simp only [hnil, List.length_nil] at hu
        exact hn hu.symm
      have hu_eq : u.dropLast ++ [u.getLast hu_ne] = u := List.dropLast_append_getLast hu_ne
      set u₁ := u.dropLast
      set a := u.getLast hu_ne
      have hu₁_len : u₁.length = min (n - 1) n := by
        have := congrArg List.length hu_eq
        simp only [List.length_append, List.length_singleton, hu] at this
        omega
      obtain ⟨bufL, bufR, htr, hL_eq, _⟩ :=
        hpartial (n - 1) (by omega) cur u₁ [] (a :: mid) hu₁_len (by omega)
      let bufL' := Function.update bufL ⟨n - 1, by omega⟩ (enc a)
      have hbufL' : List.ofFn bufL' = u.map enc := by
        apply List.ext_getElem
        · simp [hu]
        · intro i hi₁ hi₂
          simp only [List.length_ofFn, List.length_map] at hi₁ hi₂
          rw [List.getElem_ofFn, List.getElem_map]
          by_cases hik : i < n - 1
          · have hne : (⟨i, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := by
              intro h; have := congrArg Fin.val h; dsimp only at this; omega
            dsimp only [bufL']
            rw [Function.update_of_ne hne]
            have hprev := congrArg (fun l ↦ l[i]?) hL_eq
            have hi_u₁ : i < u₁.length := by
              rw [hu₁_len, Nat.min_eq_left (by omega)]
              omega
            have hgetL : ((List.ofFn bufL).take (min (n - 1) n))[i]? =
                some (bufL ⟨i, by omega⟩) := by
              rw [List.getElem?_take_of_lt (by omega),
                List.getElem?_eq_getElem (by simp; omega), List.getElem_ofFn]
            have hgetR : (u₁.map enc)[i]? = some (enc u₁[i]) := by
              rw [List.getElem?_map, List.getElem?_eq_getElem hi_u₁]
              rfl
            rw [hgetL, hgetR] at hprev
            have hu_i : u₁[i] = u[i] := by
              have := congrArg (fun l ↦ l[i]?) hu_eq
              rw [List.getElem?_append_left hi_u₁, List.getElem?_eq_getElem hi_u₁,
                List.getElem?_eq_getElem hi₂] at this
              exact Option.some.inj this
            exact (Option.some.inj hprev).trans (congrArg enc hu_i)
          · have hik_eq : i = n - 1 := by omega
            subst hik_eq
            dsimp only [bufL']
            rw [Function.update_self]
            congr 1
            have hu_k : a = u[n - 1] := by
              have := congrArg (fun l ↦ l[n - 1]?) hu_eq
              have hlen1 : u₁.length = n - 1 := by
                rw [hu₁_len, Nat.min_eq_left (by omega)]
              rw [List.getElem?_append_right (by omega), hlen1, Nat.sub_self,
                List.getElem?_cons_zero, List.getElem?_eq_getElem hi₂] at this
              exact Option.some.inj this
            exact hu_k
      have hbufR' : List.ofFn bufR = ([] : List T).map enc :=
        List.eq_nil_of_length_eq_zero (by simp [hm])
      have hnxt : nextFn (cur, ⟨n - 1, by omega⟩, bufL, bufR) a =
          ((S.linRules.filter fun r ↦
              r.1 ∈ cur ∧ r.2.1.map enc = u.map enc ∧ r.2.2.2.map enc = ([] : List T).map enc).image
              (fun r ↦ r.2.2.1),
            ⟨0, hnm_pos⟩, emptyL, emptyR) := by
        dsimp only [nextFn]
        have hlt1 : n - 1 < n := by omega
        have hnot : ¬ (n - 1 + 1 < n + m) := by omega
        simp only [hlt1, hnot, ↓reduceDIte]
        simp only [hbufL', hbufR', bufL']
      have htr_step := LinearAutomaton.TraceSteps.leftStep
        (hnxt ▸ hstep_L (cur, ⟨n - 1, by omega⟩, bufL, bufR) a (by omega))
        (LinearAutomaton.TraceSteps.refl _ mid)
      have hword : u₁ ++ (a :: mid) ++ [] = u ++ mid ++ [] := by
        rw [← hu_eq]
        simp [List.append_assoc]
      simpa [hword, hu_eq] using htr.trans htr_step
    · cases v with
      | nil =>
        simp only [List.length_nil] at hv
        omega
      | cons a v₁ =>
        have hv₁_len : v₁.length = n + m - 1 - n := by
          simp only [List.length_cons] at hv
          omega
        obtain ⟨bufL, bufR, htr, hL_eq, hR_eq⟩ :=
          hpartial (n + m - 1) (by omega) cur u v₁ (mid ++ [a]) (by omega) hv₁_len
        let idx : Fin m := ⟨n + m - 1 - (n + m - 1), by omega⟩
        let bufR' := Function.update bufR idx (enc a)
        have hbufL' : List.ofFn bufL = u.map enc := by
          have hmin : min (n + m - 1) n = n := Nat.min_eq_right (by omega)
          simpa [hmin, List.take_of_length_le] using hL_eq
        have hbufR' : List.ofFn bufR' = (a :: v₁).map enc := by
          apply List.ext_getElem
          · simp only [List.length_ofFn, List.length_map, hv]
          · intro i hi₁ hi₂
            simp only [List.length_ofFn, List.length_map, List.length_cons] at hi₁ hi₂
            rw [List.getElem_ofFn, List.getElem_map]
            cases i with
            | zero =>
              have hidx : (⟨0, by omega⟩ : Fin m) = idx := by
                apply Fin.ext; dsimp only [idx]; omega
              rw [hidx]
              dsimp only [bufR']
              rw [Function.update_self]
              rfl
            | succ j =>
              have hne : (⟨j + 1, by omega⟩ : Fin m) ≠ idx := by
                intro h; have := congrArg Fin.val h; dsimp only [idx] at this; omega
              dsimp only [bufR']
              rw [Function.update_of_ne hne]
              have hprev := congrArg (fun l ↦ l[j]?) hR_eq
              have hj_lt : j < v₁.length := by omega
              have hgetL : ((List.ofFn bufR).drop (m - (n + m - 1 - n)))[j]? =
                  some (bufR ⟨j + 1, by omega⟩) := by
                rw [List.getElem?_drop, List.getElem?_eq_getElem (by simp; omega),
                  List.getElem_ofFn]
                congr 2
                apply Fin.ext
                dsimp only
                omega
              have hgetR : (v₁.map enc)[j]? = some (enc v₁[j]) := by
                rw [List.getElem?_map, List.getElem?_eq_getElem hj_lt]
                rfl
              rw [hgetL, hgetR] at hprev
              exact Option.some.inj hprev
        have hnxt : nextFn (cur, ⟨n + m - 1, by omega⟩, bufL, bufR) a =
            ((S.linRules.filter fun r ↦
                r.1 ∈ cur ∧ r.2.1.map enc = u.map enc ∧ r.2.2.2.map enc = (a :: v₁).map enc).image
                (fun r ↦ r.2.2.1),
              ⟨0, hnm_pos⟩, emptyL, emptyR) := by
          dsimp only [nextFn]
          have hge1 : ¬ (n + m - 1 < n) := by omega
          have hnot : ¬ (n + m - 1 + 1 < n + m) := by omega
          simp only [hge1, hnot, ↓reduceDIte]
          simp only [hbufL', hbufR', bufR', idx]
        have htr_step := LinearAutomaton.TraceSteps.rightStep
          (hnxt ▸ hstep_R (cur, ⟨n + m - 1, by omega⟩, bufL, bufR) a (by dsimp only; omega))
          (LinearAutomaton.TraceSteps.refl _ mid)
        simpa [List.append_assoc] using htr.trans htr_step
  -- Multi-cycle invariant: after `q` cycles reading `u` (`q * n`) and `v` (`q * m`),
  -- `cur` equals `{ B | S.CycleDerives q S.start u B v }`.
  have hcycles : ∀ (q : ℕ) (u v mid : List T),
      u.length = q * n → v.length = q * m →
      ∃ cur : Finset S.N,
        (∀ B : S.N, B ∈ cur ↔ S.CycleDerives q S.start u B v) ∧
        A.TraceSteps startQ (u ++ mid ++ v) (cur, ⟨0, hnm_pos⟩, emptyL, emptyR) mid u v := by
    intro q
    induction q with
    | zero =>
      intro u v mid hu hv
      have hu0 : u = [] := List.eq_nil_of_length_eq_zero (by simpa using hu)
      have hv0 : v = [] := List.eq_nil_of_length_eq_zero (by simpa using hv)
      subst hu0 hv0
      refine ⟨{S.start}, ?_, by simpa [startQ] using LinearAutomaton.TraceSteps.refl startQ mid⟩
      intro B
      constructor
      · intro hB
        rw [Finset.mem_singleton] at hB
        subst hB
        exact NormRatedSystem.CycleDerives.zero _
      · intro hder
        cases hder
        exact Finset.mem_singleton_self _
    | succ q ih =>
      intro u v mid hu hv
      let u₁ := u.take (q * n)
      let u₂ := u.drop (q * n)
      let v₁ := v.drop m
      let v₂ := v.take m
      have hu_split : u = u₁ ++ u₂ := (List.take_append_drop (q * n) u).symm
      have hv_split : v = v₂ ++ v₁ := (List.take_append_drop m v).symm
      have hu₁_len : u₁.length = q * n := by
        rw [List.length_take, hu]
        have : (q + 1) * n = q * n + n := by ring
        omega
      have hu₂_len : u₂.length = n := by
        rw [List.length_drop, hu]
        have : (q + 1) * n = q * n + n := by ring
        omega
      have hv₂_len : v₂.length = m := by
        rw [List.length_take, hv]
        have : (q + 1) * m = q * m + m := by ring
        omega
      have hv₁_len : v₁.length = q * m := by
        rw [List.length_drop, hv]
        have : (q + 1) * m = q * m + m := by ring
        omega
      obtain ⟨cur, hcur, htr₁⟩ := ih u₁ v₁ (u₂ ++ mid ++ v₂) hu₁_len hv₁_len
      have htr₂ := hfull_cycle cur u₂ v₂ mid hu₂_len hv₂_len
      let cur' := (S.linRules.filter fun r ↦
        r.1 ∈ cur ∧ r.2.1.map enc = u₂.map enc ∧ r.2.2.2.map enc = v₂.map enc).image
        (fun r ↦ r.2.2.1)
      refine ⟨cur', ?_, ?_⟩
      · intro C
        rw [Finset.mem_image]
        constructor
        · rintro ⟨⟨X, ru, Y, rv⟩, hmem, rfl⟩
          rw [Finset.mem_filter] at hmem
          obtain ⟨hr, hX, hru, hrv⟩ := hmem
          have hru_al : ∀ x ∈ ru, x ∈ alpha := fun x hx ↦
            Finset.mem_union_left _ (Finset.mem_biUnion.mpr
              ⟨(X, ru, Y, rv), hr, Finset.mem_union_left _ (List.mem_toFinset.mpr hx)⟩)
          have hrv_al : ∀ x ∈ rv, x ∈ alpha := fun x hx ↦
            Finset.mem_union_left _ (Finset.mem_biUnion.mpr
              ⟨(X, ru, Y, rv), hr, Finset.mem_union_right _ (List.mem_toFinset.mpr hx)⟩)
          have hru_eq : u₂ = ru := (henc_inj hru_al).mp hru.symm
          have hrv_eq : v₂ = rv := (henc_inj hrv_al).mp hrv.symm
          subst hru_eq hrv_eq
          rw [hu_split, hv_split]
          exact ((hcur X).mp hX).snoc hr
        · intro hder
          have hlast : ∀ {k : ℕ} {X Y : S.N} {a b : List T},
              S.CycleDerives (k + 1) X a Y b →
              ∃ (Z : S.N) (a₁ b₁ a₂ b₂ : List T),
                a = a₁ ++ a₂ ∧ b = b₂ ++ b₁ ∧
                S.CycleDerives k X a₁ Z b₁ ∧ (Z, a₂, Y, b₂) ∈ S.linRules := by
            intro k
            induction k with
            | zero =>
              intro X Y a b hd
              cases hd with
              | succ hr h0 =>
                cases h0
                exact ⟨X, [], [], _, _, by simp, by simp, NormRatedSystem.CycleDerives.zero X, hr⟩
            | succ k ihk =>
              intro X Y a b hd
              cases hd with
              | succ hr hrest =>
                obtain ⟨Z, a₁, b₁, a₂, b₂, ha, hb, hcy, hrlast⟩ := ihk hrest
                exact ⟨Z, _ ++ a₁, b₁ ++ _, a₂, b₂,
                  by simp [ha, List.append_assoc], by simp [hb, List.append_assoc],
                  NormRatedSystem.CycleDerives.succ hr hcy, hrlast⟩
          obtain ⟨Z, a₁, b₁, a₂, b₂, ha, hb, hcy, hrlast⟩ := hlast hder
          have ha₁_len : a₁.length = q * n := hcy.length_eq.1
          have hb₁_len : b₁.length = q * m := hcy.length_eq.2
          have hb₂_len : b₂.length = m := (S.lin_len _ hrlast).2
          have hu_parts : a₁ = u₁ ∧ a₂ = u₂ :=
            List.append_inj (ha.symm.trans hu_split) (ha₁_len.trans hu₁_len.symm)
          have hv_parts : b₂ = v₂ ∧ b₁ = v₁ :=
            List.append_inj (hb.symm.trans hv_split) (hb₂_len.trans hv₂_len.symm)
          rcases hu_parts with ⟨rfl, rfl⟩
          rcases hv_parts with ⟨rfl, rfl⟩
          refine ⟨(Z, u₂, C, v₂), ?_, rfl⟩
          rw [Finset.mem_filter]
          exact ⟨hrlast, (hcur Z).mpr hcy, rfl, rfl⟩
      · have hc := htr₁.trans htr₂
        simpa [hu_split, hv_split, List.append_assoc] using hc
  -- Prove `A.language = S.language`.
  have hAlang : A.language = S.language := by
    have hAdet := hAcomp.isStepDeterministic
    ext w
    let q := w.length / (n + m)
    let r := w.length % (n + m)
    have hr_lt : r < n + m := Nat.mod_lt w.length hnm_pos
    have hw_len : w.length = q * (n + m) + r := by
      have hdiv : (n + m) * q + r = w.length := Nat.div_add_mod w.length (n + m)
      have hcomm : (n + m) * q = q * (n + m) := Nat.mul_comm _ _
      omega
    have hmul : q * (n + m) = q * n + q * m := Nat.mul_add q n m
    let u := w.take (q * n)
    let mid := (w.drop (q * n)).take r
    let v := w.drop (w.length - q * m)
    have hu_len : u.length = q * n := by rw [List.length_take]; omega
    have hv_len : v.length = q * m := by rw [List.length_drop]; omega
    have hmid_len : mid.length = r := by rw [List.length_take, List.length_drop]; omega
    have hw_split : w = u ++ mid ++ v := by
      have h1 : w.length - q * m = q * n + r := by omega
      have h2 : mid ++ v = w.drop (q * n) := by
        dsimp only [mid, v]
        rw [h1, ← List.drop_drop, List.take_append_drop]
      rw [List.append_assoc, h2, List.take_append_drop]
    obtain ⟨cur, hcur, htr_cyc⟩ := hcycles q u v mid hu_len hv_len
    let midL := mid.take (min r n)
    let midR := mid.drop (min r n)
    have hmid_split : mid = midL ++ midR := (List.take_append_drop (min r n) mid).symm
    have hmidL_len : midL.length = min r n := by rw [List.length_take, hmid_len]; omega
    have hmidR_len : midR.length = r - n := by rw [List.length_drop, hmid_len]; omega
    obtain ⟨bufL, bufR, htr_part, hbufL_eq, hbufR_eq⟩ :=
      hpartial r hr_lt cur midL midR [] hmidL_len hmidR_len
    have htr_full : A.TraceSteps A.start w (cur, ⟨r, hr_lt⟩, bufL, bufR) []
        (u ++ midL) (midR ++ v) := by
      have hc := htr_cyc.trans (by simpa [hmid_split] using htr_part)
      simpa [A, hw_split] using hc
    have hbuf_eq : (List.ofFn bufL).take (min r n) ++ (List.ofFn bufR).drop (m - (r - n)) =
        mid.map enc := by
      rw [hbufL_eq, hbufR_eq, ← List.map_append, ← hmid_split]
    rw [LinearAutomaton.mem_language_iff, NormRatedSystem.mem_language_iff]
    constructor
    · rintro ⟨s, hsacc, hsteps⟩
      have hseq : s = (cur, ⟨r, hr_lt⟩, bufL, bufR) :=
        hAdet.final_state_unique hsteps htr_full.toSteps
      subst hseq
      rcases hsacc with ⟨B, hBcur, t, ht_mem, ht_enc⟩
      rw [hbuf_eq] at ht_enc
      have ht_al : ∀ x ∈ t, x ∈ alpha := fun x hx ↦
        Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(B, t), ht_mem, List.mem_toFinset.mpr hx⟩)
      have hmid_eq : mid = t := (henc_inj ht_al).mp ht_enc.symm
      exact ⟨q, B, u, t, v, hmid_eq ▸ hw_split, (hcur B).mp hBcur, ht_mem⟩
    · rintro ⟨q', B, u', t', v', hw', hcy', ht_mem⟩
      have ht'_lt : t'.length < n + m := S.term_len _ ht_mem
      have hw'_len : w.length = q' * (n + m) + t'.length := by
        have := congrArg List.length hw'
        simp only [List.length_append, hcy'.length_eq.1, hcy'.length_eq.2] at this
        have : q' * n + t'.length + q' * m = q' * (n + m) + t'.length := by ring
        omega
      have hq_eq : q' = q := by
        have h1 : (q' * (n + m) + t'.length) / (n + m) = q' := by
          rw [Nat.mul_comm, Nat.mul_add_div hnm_pos, Nat.div_eq_of_lt ht'_lt, Nat.add_zero]
        dsimp only [q]
        rw [hw'_len, h1]
      subst hq_eq
      have ht'_len : t'.length = r := by omega
      have hu'_len : u'.length = q * n := hcy'.length_eq.1
      have hu'_eq : u' = u := by
        have htake := congrArg (List.take (q * n)) hw'
        rw [List.append_assoc, List.take_append_of_le_length (by omega),
          List.take_of_length_le hu'_len.le] at htake
        exact htake.symm
      have hv'_eq : v' = v := by
        have hdrop := congrArg (List.drop (w.length - q * m)) hw'
        have hge : (u' ++ t').length = w.length - q * m := by
          simp only [List.length_append, hu'_len, ht'_len]
          omega
        have hleft : (u' ++ t' ++ v').drop (u' ++ t').length = v' := List.drop_left
        rw [hge] at hleft
        exact (hdrop.trans hleft).symm
      have ht'_eq : t' = mid := by
        have h1 : u ++ t' ++ v = u ++ mid ++ v := by
          calc u ++ t' ++ v = u' ++ t' ++ v' := by rw [hu'_eq, hv'_eq]
            _ = w := hw'.symm
            _ = u ++ mid ++ v := hw_split
        have h2 : u ++ (t' ++ v) = u ++ (mid ++ v) := by simpa [List.append_assoc] using h1
        exact List.append_cancel_right (List.append_cancel_left h2)
      subst hu'_eq hv'_eq ht'_eq
      refine ⟨(cur, ⟨r, hr_lt⟩, bufL, bufR), ?_, htr_full.toSteps⟩
      exact ⟨B, (hcur B).mpr hcy', mid, ht_mem, hbuf_eq.symm⟩
  -- Alternating head schedule invariant.
  have hsched : HasAlternatingHeadSchedule m n A := by
    have hphase_inv : ∀ (q : Q₀) (w u v : List T),
        A.TraceSteps A.start w q [] u v → q.2.1.val = (u.length + v.length) % (n + m) := by
      intro q w u v ht
      have hmem : (u, v) ∈ algo1Level A (u.length + v.length) q :=
        (mem_algo1Level_iff A (u.length + v.length) q (u, v)).mpr
          ⟨rfl, by simpa [ht.word_eq_of_nil] using ht⟩
      suffices ∀ (k : ℕ) (s : Q₀) (p : Presu T),
          p ∈ algo1Level A k s → s.2.1.val = k % (n + m) from
        this (u.length + v.length) q (u, v) hmem
      intro k
      induction k with
      | zero =>
        intro s p hp
        rcases (mem_algo1Level_zero_iff A s p).mp hp with ⟨rfl, _⟩
        simp [A, startQ]
      | succ k ih =>
        have hnext_ph : ∀ (si : Q₀) (a : T),
            si.2.1.val = k % (n + m) → (nextFn si a).2.1.val = (k + 1) % (n + m) := by
          rintro ⟨cur, ph, bufL, bufR⟩ a hsi
          dsimp only at hsi
          dsimp only [nextFn]
          have hmod_step : (k + 1) % (n + m) = (k % (n + m) + 1) % (n + m) := by
            rw [Nat.add_mod k 1, Nat.add_mod (k % (n + m)) 1, Nat.mod_mod]
          by_cases hlt : ph.val + 1 < n + m
          · simp only [hlt, ↓reduceDIte]
            rw [hmod_step, ← hsi, Nat.mod_eq_of_lt hlt]
          · simp only [hlt, ↓reduceDIte]
            have hdiv : ph.val + 1 = n + m := by omega
            rw [hmod_step, ← hsi, hdiv, Nat.mod_self]
        intro s p hp
        rcases (mem_algo1Level_succ_iff A k s p).mp hp with
          ⟨si, u', v', a, hp', hstep, _⟩ | ⟨si, u', v', a, hp', hstep, _⟩
        · have hsi := ih si (u', v') hp'
          dsimp only [A] at hstep
          rw [LinearAutomaton.ofHeadStep_stepLeft] at hstep
          split_ifs at hstep
          · rw [Set.mem_singleton_iff] at hstep
            subst hstep
            exact hnext_ph si a hsi
          · exact False.elim (Set.notMem_empty _ hstep)
        · have hsi := ih si (u', v') hp'
          dsimp only [A] at hstep
          rw [LinearAutomaton.ofHeadStep_stepRight] at hstep
          split_ifs at hstep
          · rw [Set.mem_singleton_iff] at hstep
            subst hstep
            exact hnext_ph si a hsi
          · exact False.elim (Set.notMem_empty _ hstep)
    intro w q u v ht
    have hph := hphase_inv q w u v ht
    refine ⟨fun hlt a ↦ ?_, fun hge a ↦ ?_⟩
    · simp [A, headFn, hph, hlt]
    · simp [A, headFn, hph, Nat.not_lt.mpr hge]
  let _ : Fintype S.N := S.instFintype
  let e : Q₀ ≃ Fin (Fintype.card Q₀) := Fintype.equivFin Q₀
  exact ⟨Fin (Fintype.card Q₀), inferInstance, A.reindex e,
    A.isCompleteOneHead_reindex e hAcomp,
    (A.language_reindex e).trans hAlang,
    hasAlternatingHeadSchedule_reindex e hsched⟩

/-! ### Theorem 3 (`k-ratedTHM`, `main.tex:696-712`) -/

/-- **Theorem 3 (`k-ratedTHM`, `main.tex:696-712`)**: for any `k`-rated linear language `L`
with `k = m / n` (`Nat.Coprime m n`, `n ≠ 0`), there exist a complete one-head deterministic
linear automaton `A` accepting `L` with the alternating `(n left, m right)` head schedule
and a complete crossing-free finite pseudo BC `Ω` for `L` such that within every class
`C ∈ Ω`, all presus step with the same head and transition deterministically to the same
target class under every letter `a : T`. -/
theorem thm_kRated {T : Type u} {m n : ℕ} (hcop : Nat.Coprime m n) (hn : n ≠ 0)
    {L : Language T} (hL : IsKRatedLinear m n L) :
    ∃ (Q : Type) (_ : Fintype Q) (A : LinearAutomaton Q T) (Ω : Set (Set (Presu T))),
      A.IsCompleteOneHead ∧
      A.language = L ∧
      HasAlternatingHeadSchedule m n A ∧
      IsPseudoBC L Ω ∧ IsCompleteBC Ω ∧ ¬ HasCrossingPair Ω ∧ Ω.Finite ∧
      ∀ C ∈ Ω,
        (∀ a : T, ∃ C_a ∈ Ω, ∀ p ∈ C, (p.1 ++ [a], p.2) ∈ C_a) ∨
        (∀ a : T, ∃ C'_a ∈ Ω, ∀ p ∈ C, (p.1, a :: p.2) ∈ C'_a) := by
  obtain ⟨_, m', n', g, hmul, hg, rfl⟩ := isKRatedLinear_iff.mp hL
  have hn' : n' ≠ 0 := (isRatedLinearGrammar_iff.mp hg).1
  have hdvd : n ∣ n' := hcop.symm.dvd_of_dvd_mul_left ⟨m', by linarith⟩
  obtain ⟨d, hd_eq⟩ := hdvd
  have hd_pos : 0 < d := by
    by_contra h0
    have : d = 0 := by omega
    subst this
    simp only [Nat.mul_zero] at hd_eq
    exact hn' hd_eq
  have hm'_eq : m' = d * m := by
    have : m' * n = (d * m) * n := by
      calc m' * n = m * n' := hmul
        _ = m * (n * d) := by rw [hd_eq]
        _ = (d * m) * n := by ring
    exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hn) this
  have hn'_eq : n' = d * n := by rw [hd_eq, Nat.mul_comm]
  rw [hm'_eq, hn'_eq] at hg
  obtain ⟨S, hSlang⟩ := exists_normRatedSystem_of_ratedLinear hn hd_pos hg
  obtain ⟨Q, hfinQ, A, hAcomp, hAlang, hsched⟩ :=
    exists_alternating_automaton_of_normRatedSystem hn S
  have hAlang' : A.language = g.language := hAlang.trans hSlang
  obtain ⟨hpBC, hcompBC, _, hfinBC⟩ := claim1_algo1 hAcomp
  have hncBC := claim2_algo1_no_crossing hAcomp
  refine ⟨Q, hfinQ, A, algo1PseudoBC A, hAcomp, hAlang', hsched,
    hAlang' ▸ hpBC, hcompBC, hncBC, (hfinBC (Finite.of_fintype Q)).1, ?_⟩
  intro C hC
  obtain ⟨q, rfl, ⟨p₀, hp₀⟩⟩ := (mem_algo1PseudoBC_iff A C).mp hC
  rcases ((LinearAutomaton.isCompleteOneHead_iff A).mp hAcomp) q with ⟨_, hR⟩ | ⟨_, hL⟩
  · right
    intro a
    obtain ⟨q', hq', _⟩ := hR a
    have hstep : ∀ p ∈ algo1Class A q, (p.1, a :: p.2) ∈ algo1Class A q' := by
      intro p hp
      have ht := (mem_algo1Class_iff A q p).mp hp
      have ht1 := ht.insert_middle [a]
      have ht2 := LinearAutomaton.TraceSteps.rightStep hq'
        (LinearAutomaton.TraceSteps.refl q' [])
      rw [mem_algo1Class_iff]
      simpa [List.append_assoc] using ht1.trans ht2
    exact ⟨algo1Class A q',
      (mem_algo1PseudoBC_iff A _).mpr ⟨q', rfl, ⟨(p₀.1, a :: p₀.2), hstep p₀ hp₀⟩⟩, hstep⟩
  · left
    intro a
    obtain ⟨q', hq', _⟩ := hL a
    have hstep : ∀ p ∈ algo1Class A q, (p.1 ++ [a], p.2) ∈ algo1Class A q' := by
      intro p hp
      have ht := (mem_algo1Class_iff A q p).mp hp
      have ht1 := ht.insert_middle [a]
      have ht2 := LinearAutomaton.TraceSteps.leftStep hq'
        (LinearAutomaton.TraceSteps.refl q' [])
      rw [mem_algo1Class_iff]
      simpa [List.append_assoc] using ht1.trans ht2
    exact ⟨algo1Class A q',
      (mem_algo1PseudoBC_iff A _).mpr ⟨q', rfl, ⟨(p₀.1 ++ [a], p₀.2), hstep p₀ hp₀⟩⟩, hstep⟩

/-- Every `k`-rated linear language belongs to `2detLIN` (`main.tex:193,693-694`). -/
theorem isKRatedLinear_is2detLIN {T : Type u} {m n : ℕ} {L : Language T}
    (hL : IsKRatedLinear m n L) : Is2detLIN L := by
  have hn : n ≠ 0 := (isKRatedLinear_iff.mp hL).1
  let g := Nat.gcd m n
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right m (Nat.pos_of_ne_zero hn)
  have hm_eq : m = g * (m / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left m n)).symm
  have hn_eq : n = g * (n / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right m n)).symm
  have hcop : Nat.Coprime (m / g) (n / g) := Nat.coprime_div_gcd_div_gcd hg_pos
  have hn'_ne : n / g ≠ 0 := by
    intro h0
    rw [h0, Nat.mul_zero] at hn_eq
    exact hn hn_eq
  have hL' : IsKRatedLinear (m / g) (n / g) L := by
    obtain ⟨_, m', n', gr, hmul, hgr, hlang⟩ := isKRatedLinear_iff.mp hL
    refine isKRatedLinear_iff.mpr ⟨hn'_ne, m', n', gr, ?_, hgr, hlang⟩
    have h1 : g * (m' * (n / g)) = g * ((m / g) * n') := by
      calc g * (m' * (n / g)) = m' * (g * (n / g)) := by ring
        _ = m' * n := by rw [← hn_eq]
        _ = m * n' := hmul
        _ = (g * (m / g)) * n' := by rw [← hm_eq]
        _ = g * ((m / g) * n') := by ring
    exact Nat.eq_of_mul_eq_mul_left hg_pos h1
  obtain ⟨Q, hfinQ, A, _, hAcomp, hAlang, _⟩ := thm_kRated hcop hn'_ne hL'
  exact LinearAutomaton.is2detLIN_iff_completeOneHead.mpr ⟨Q, hfinQ, A, hAcomp, hAlang⟩

/-- Every fix-rated linear language belongs to `2detLIN`. -/
theorem isFixRatedLinear_is2detLIN {T : Type u} {L : Language T}
    (h : IsFixRatedLinear L) : Is2detLIN L := by
  obtain ⟨_, _, hL⟩ := isFixRatedLinear_iff.mp h
  exact isKRatedLinear_is2detLIN hL

/-- Sharpness witness for `(pseudo)` in Theorem 3 (`main.tex:698`): for `L = ⊤` over `Bool`
with `k = 1 / 1`, no *true* BC can have both the `(1 left, 1 right)` alternating schedule
(which places `([], [])`, `([false], [])`, and `([false], [false])` in `bcPresus Ω`) and
uniform head stepping within every class. -/
theorem kRated_true_bc_counterexample :
    ∃ L : Language Bool,
      IsKRatedLinear 1 1 L ∧
      ∀ Ω : Set (Set (Presu Bool)),
        IsBC L Ω → IsCompleteBC Ω →
        (([], []) ∈ bcPresus Ω ∧ ([false], []) ∈ bcPresus Ω ∧
          ([false], [false]) ∈ bcPresus Ω) →
        ¬ (∀ C ∈ Ω,
            (∀ a : Bool, ∃ C_a ∈ Ω, ∀ p ∈ C, (p.1 ++ [a], p.2) ∈ C_a) ∨
            (∀ a : Bool, ∃ C'_a ∈ Ω, ∀ p ∈ C, (p.1, a :: p.2) ∈ C'_a)) := by
  classical
  let g : ContextFreeGrammar Bool :=
    { NT := Unit
      initial := ()
      rules :=
        { ⟨(), []⟩,
          ⟨(), [Symbol.terminal false]⟩,
          ⟨(), [Symbol.terminal true]⟩,
          ⟨(), [Symbol.terminal false, Symbol.nonterminal (), Symbol.terminal false]⟩,
          ⟨(), [Symbol.terminal false, Symbol.nonterminal (), Symbol.terminal true]⟩,
          ⟨(), [Symbol.terminal true, Symbol.nonterminal (), Symbol.terminal false]⟩,
          ⟨(), [Symbol.terminal true, Symbol.nonterminal (), Symbol.terminal true]⟩ } }
  have hg_rated : IsRatedLinearGrammar 1 1 g := by
    rw [isRatedLinearGrammar_iff]
    refine ⟨by decide, fun r hr ↦ ?_⟩
    simp only [g, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl ⟨[], rfl⟩
    · exact Or.inl ⟨[false], rfl⟩
    · exact Or.inl ⟨[true], rfl⟩
    · exact Or.inr ⟨[false], [false], (), rfl, rfl, rfl⟩
    · exact Or.inr ⟨[false], [true], (), rfl, rfl, rfl⟩
    · exact Or.inr ⟨[true], [false], (), rfl, rfl, rfl⟩
    · exact Or.inr ⟨[true], [true], (), rfl, rfl, rfl⟩
  have hg_lang : g.language = ⊤ := by
    ext w
    change w ∈ g.language ↔ True
    simp only [iff_true]
    rw [mem_language_iff_exists_linDerives hg_rated.isLinearGrammar]
    induction hn : w.length using Nat.strong_induction_on generalizing w with
    | ind len ih =>
      cases w with
      | nil =>
        exact ⟨0, LinDerives.term (by simp [g])⟩
      | cons a w₁ =>
        cases w₁ with
        | nil =>
          cases a
          · exact ⟨0, LinDerives.term (by simp [g])⟩
          · exact ⟨0, LinDerives.term (by simp [g])⟩
        | cons b w₂ =>
          have hne : b :: w₂ ≠ [] := List.cons_ne_nil _ _
          have hsplit : (b :: w₂).dropLast ++ [(b :: w₂).getLast hne] = b :: w₂ :=
            List.dropLast_append_getLast hne
          set mid := (b :: w₂).dropLast
          set c := (b :: w₂).getLast hne
          have hmid_lt : mid.length < len := by
            have := congrArg List.length hsplit
            simp only [List.length_append, List.length_cons] at this
            simp only [List.length_cons] at hn
            omega
          obtain ⟨r, hr⟩ := ih mid.length hmid_lt mid rfl
          have hrule : ⟨(), [a].map Symbol.terminal ++ [Symbol.nonterminal ()] ++
              [c].map Symbol.terminal⟩ ∈ g.rules := by
            cases a <;> cases c <;> simp [g]
          refine ⟨r + 1, ?_⟩
          have hcat : [a] ++ mid ++ [c] = a :: b :: w₂ := by
            simpa [List.append_assoc] using congrArg (List.cons a) hsplit
          exact hcat ▸ LinDerives.step hrule hr
  refine ⟨⊤, isKRatedLinear_iff.mpr ⟨by decide, 1, 1, g, rfl, hg_rated, hg_lang⟩, ?_⟩
  intro Ω hBC hcomp ⟨h0, h1, h2⟩ hunif
  obtain ⟨C, hCΩ, h0C⟩ := (mem_bcPresus_iff).mp h0
  obtain ⟨C', hC'Ω, h1C'⟩ := (mem_bcPresus_iff).mp h1
  have hCC' : C = C' := by
    by_contra hne
    apply ((isBC_iff (L := (⊤ : Language Bool)) (Ω := Ω)).mp hBC).2.2 C hCΩ C' hC'Ω hne
      ([], []) h0C ([false], []) h1C'
    rw [presuEquiv_iff]
    intro w
    change ([] ++ w ++ []) ∈ (⊤ : Set (List Bool)) ↔ ([false] ++ w ++ []) ∈ (⊤ : Set (List Bool))
    simp
  subst hCC'
  rcases hunif C hCΩ with hL | hR
  · obtain ⟨Ca, hCaΩ, hCa⟩ := hL false
    have hbad : ([false, false], []) ∈ bcPresus Ω :=
      (mem_bcPresus_iff).mpr ⟨Ca, hCaΩ, hCa ([false], []) h1C'⟩
    exact not_both_step_presu hcomp [false] [] false hbad h2
  · obtain ⟨Ca, hCaΩ, hCa⟩ := hR false
    have hbad : ([], [false]) ∈ bcPresus Ω :=
      (mem_bcPresus_iff).mpr ⟨Ca, hCaΩ, hCa ([], []) h0C⟩
    exact not_both_step_presu hcomp [] [] false h1 hbad

/-! ### Corollary 1 (`corr`, `main.tex:723-725`): Regular Languages & Myhill–Nerode -/

/-- Convert any complete deterministic linear automaton that moves only the left head into
a `Mathlib` `DFA` accepting the exact same language. -/
noncomputable def leftOnlyLinearToDFA {Q : Type*} {T : Type u} (A : LinearAutomaton Q T)
    (hL : ∀ q : Q, ∀ a : T, ∃! q', q' ∈ A.stepLeft q a) : DFA T Q where
  step q a := (hL q a).choose
  start := A.start
  accept := A.accept

private theorem evalFrom_leftOnlyLinearToDFA {Q : Type*} {T : Type u}
    (A : LinearAutomaton Q T)
    (hL : ∀ q : Q, ∀ a : T, ∃! q', q' ∈ A.stepLeft q a)
    (q : Q) (w : List T) :
    A.Steps (q, w) ((leftOnlyLinearToDFA A hL).evalFrom q w, []) := by
  induction w generalizing q with
  | nil => exact A.steps_refl _
  | cons a w ih =>
    have hmem : (hL q a).choose ∈ A.stepLeft q a := (hL q a).choose_spec.1
    exact A.steps_head (A.step_left hmem) (ih (hL q a).choose)

/-- Every `0`-rated linear language is regular (`Language.IsRegular`, `main.tex:165,723-725`). -/
theorem isRegular_of_isZeroRatedLinear {T : Type u} {L : Language T}
    (h : IsKRatedLinear 0 1 L) : L.IsRegular := by
  obtain ⟨Q, hfinQ, A, _, hAcomp, hAlang, hsched, _⟩ :=
    thm_kRated (by decide : Nat.Coprime 0 1) (by decide : 1 ≠ 0) h
  let Ar := A.reachableRestriction
  have hArcomp : Ar.IsCompleteOneHead := hAcomp.reachableRestriction
  have hArlang : Ar.language = L := A.language_reachableRestriction.trans hAlang
  have hArR : ∀ q, ∀ a : T, Ar.stepRight q a = ∅ := by
    intro q a
    obtain ⟨w, hw⟩ := q.2
    obtain ⟨u, v, ht⟩ := A.exists_traceSteps_of_steps hw
    have hR0 := (hsched w q.1 u v ht).1 (by omega) a
    ext q'
    simp only [Ar, LinearAutomaton.mem_reachableRestriction_stepRight_iff, hR0,
      Set.mem_empty_iff_false]
  have hArL : ∀ q, ∀ a : T, ∃! q', q' ∈ Ar.stepLeft q a := by
    intro q a
    rcases ((LinearAutomaton.isCompleteOneHead_iff Ar).mp hArcomp) q with ⟨_, hR⟩ | ⟨_, hL⟩
    · obtain ⟨q', hq', _⟩ := hR a
      simp [hArR q a] at hq'
    · exact hL a
  let M := leftOnlyLinearToDFA Ar hArL
  have hMlang : M.accepts = L := by
    rw [← hArlang]
    have hdet := hArcomp.isStepDeterministic
    ext w
    rw [DFA.mem_accepts, LinearAutomaton.mem_language_iff]
    have hrun := evalFrom_leftOnlyLinearToDFA Ar hArL Ar.start w
    constructor
    · intro hacc
      exact ⟨M.eval w, hacc, hrun⟩
    · rintro ⟨q, hqacc, hsteps⟩
      have hqeq : q = M.eval w := hdet.final_state_unique hsteps hrun
      exact hqeq ▸ hqacc
  classical
  exact Language.isRegular_iff.mpr ⟨_, inferInstance, M, hMlang⟩

private theorem linDerives_elim {T : Type u} {g : ContextFreeGrammar T}
    {r : ℕ} {A : g.NT} {w : List T} (h : LinDerives g r A w) :
    (⟨A, w.map Symbol.terminal⟩ ∈ g.rules) ∨
    (∃ (r' : ℕ) (B : g.NT) (u w' v : List T),
      w = u ++ w' ++ v ∧
      ⟨A, u.map Symbol.terminal ++ [Symbol.nonterminal B] ++ v.map Symbol.terminal⟩ ∈ g.rules ∧
      LinDerives g r' B w') := by
  cases h with
  | term hr => exact Or.inl hr
  | step hr hrest => exact Or.inr ⟨_, _, _, _, _, rfl, hr, hrest⟩

/-- Every regular language over a finite alphabet is `0`-rated linear (`main.tex:165,723-725`). -/
theorem isZeroRatedLinear_of_isRegular {T : Type u} [Finite T] {L : Language T}
    (h : L.IsRegular) : IsKRatedLinear 0 1 L := by
  classical
  let _ : Fintype T := Fintype.ofFinite T
  obtain ⟨σ, hfinσ, M, rfl⟩ := Language.isRegular_iff.mp h
  let stepRules : Finset (ContextFreeRule T σ) :=
    (Finset.univ.product Finset.univ).image
      (fun qa : σ × T ↦ ⟨qa.1, [Symbol.terminal qa.2, Symbol.nonterminal (M.step qa.1 qa.2)]⟩)
  let accRules : Finset (ContextFreeRule T σ) :=
    (Finset.univ.filter (· ∈ M.accept)).image (fun q : σ ↦ ⟨q, []⟩)
  let g : ContextFreeGrammar T :=
    { NT := σ
      initial := M.start
      rules := stepRules ∪ accRules }
  have hg_rated : IsRatedLinearGrammar 0 1 g := by
    rw [isRatedLinearGrammar_iff]
    refine ⟨by decide, fun r hr ↦ ?_⟩
    rw [Finset.mem_union] at hr
    rcases hr with hs | ha
    · rw [Finset.mem_image] at hs
      obtain ⟨⟨q, a⟩, _, rfl⟩ := hs
      exact Or.inr ⟨[a], [], M.step q a, rfl, rfl, rfl⟩
    · rw [Finset.mem_image] at ha
      obtain ⟨q, _, rfl⟩ := ha
      exact Or.inl ⟨[], rfl⟩
  have hder_iff : ∀ (q : σ) (w : List T),
      (∃ r : ℕ, LinDerives g r q w) ↔ M.evalFrom q w ∈ M.accept := by
    intro q w
    induction w generalizing q with
    | nil =>
      constructor
      · rintro ⟨r, hd⟩
        rcases linDerives_elim hd with hr | ⟨r', B, u, w', v, hnil, hr, _⟩
        · rw [Finset.mem_union] at hr
          rcases hr with hs | ha
          · rw [Finset.mem_image] at hs
            obtain ⟨⟨_, _⟩, _, heq⟩ := hs
            have hout := congrArg ContextFreeRule.output heq
            simp at hout
          · rw [Finset.mem_image] at ha
            obtain ⟨q', hq', heq⟩ := ha
            rw [Finset.mem_filter] at hq'
            have hqq : q' = q := congrArg ContextFreeRule.input heq
            exact hqq ▸ hq'.2
        · rw [Finset.mem_union] at hr
          rcases hr with hs | ha
          · rw [Finset.mem_image] at hs
            obtain ⟨⟨_, _⟩, _, heq⟩ := hs
            have hout := congrArg ContextFreeRule.output heq
            have hlen := congrArg List.length hout
            simp only [List.length_cons, List.length_nil, List.length_append,
              List.length_map] at hlen
            have hnil' := congrArg List.length hnil
            simp only [List.length_nil, List.length_append] at hnil'
            omega
          · rw [Finset.mem_image] at ha
            obtain ⟨_, _, heq⟩ := ha
            have hout := congrArg ContextFreeRule.output heq
            have hlen := congrArg List.length hout
            simp only [List.length_nil, List.length_append, List.length_cons,
              List.length_map] at hlen
            omega
      · intro hacc
        refine ⟨0, LinDerives.term (Finset.mem_union_right _ ?_)⟩
        exact Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, hacc⟩, rfl⟩
    | cons a w ih =>
      constructor
      · rintro ⟨r, hd⟩
        rcases linDerives_elim hd with hr | ⟨r', B, u, w', v, hcat_w, hr, hrest⟩
        · rw [Finset.mem_union] at hr
          rcases hr with hs | ha
          · rw [Finset.mem_image] at hs
            obtain ⟨⟨q₀, a₀⟩, _, heq⟩ := hs
            have hout := congrArg ContextFreeRule.output heq
            dsimp only at hout
            have hmem : Symbol.nonterminal (M.step q₀ a₀) ∈ (a :: w).map Symbol.terminal := by
              rw [← hout]; simp
            simp at hmem
          · rw [Finset.mem_image] at ha
            obtain ⟨_, _, heq⟩ := ha
            have hout := congrArg ContextFreeRule.output heq
            simp at hout
        · rw [Finset.mem_union] at hr
          rcases hr with hs | ha
          · rw [Finset.mem_image] at hs
            obtain ⟨⟨q₀, a₀⟩, _, heq⟩ := hs
            have hq₀ : q₀ = q := congrArg ContextFreeRule.input heq
            subst hq₀
            have hout := congrArg ContextFreeRule.output heq
            have hu_len : u.length = 1 ∧ v.length = 0 := by
              have htot := congrArg List.length hout
              simp only [List.length_cons, List.length_nil, List.length_append,
                List.length_map] at htot
              have hu_pos : u ≠ [] := by
                intro hnil
                subst hnil
                simp at hout
              have : 0 < u.length := List.length_pos_iff.mpr hu_pos
              omega
            have hv0 : v = [] := List.eq_nil_of_length_eq_zero hu_len.2
            subst hv0
            cases u with
            | nil => simp at hu_len
            | cons a₁ u₁ =>
              have hu₁ : u₁ = [] := List.eq_nil_of_length_eq_zero (by simpa using hu_len.1)
              subst hu₁
              simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
                List.append_nil, List.cons.injEq, Symbol.terminal.injEq,
                Symbol.nonterminal.injEq, and_true] at hout
              rcases hout with ⟨rfl, rfl⟩
              have hcat : a₀ :: w' = a :: w := by simpa using hcat_w.symm
              rcases List.cons.inj hcat with ⟨rfl, rfl⟩
              exact (ih (M.step q₀ a₀)).mp ⟨r', hrest⟩
          · rw [Finset.mem_image] at ha
            obtain ⟨_, _, heq⟩ := ha
            have hout := congrArg ContextFreeRule.output heq
            have hlen := congrArg List.length hout
            simp only [List.length_nil, List.length_append, List.length_cons,
              List.length_map] at hlen
            omega
      · intro hacc
        obtain ⟨r, hr⟩ := (ih (M.step q a)).mpr hacc
        have hstep_rule : ⟨q, [a].map Symbol.terminal ++ [Symbol.nonterminal (M.step q a)] ++
            ([] : List T).map Symbol.terminal⟩ ∈ g.rules :=
          Finset.mem_union_left _ (Finset.mem_image.mpr
            ⟨(q, a), Finset.mem_product.mpr ⟨Finset.mem_univ q, Finset.mem_univ a⟩, rfl⟩)
        exact ⟨r + 1, by simpa using LinDerives.step hstep_rule hr⟩
  have hg_lang : g.language = M.accepts := by
    ext w
    rw [mem_language_iff_exists_linDerives hg_rated.isLinearGrammar, DFA.mem_accepts, DFA.eval]
    exact hder_iff M.start w
  exact isKRatedLinear_iff.mpr ⟨by decide, 0, 1, g, rfl, hg_rated, hg_lang⟩

/-- Over any finite alphabet, `0`-rated linear languages coincide with regular languages
(`main.tex:165,723-725`). -/
theorem isZeroRatedLinear_iff_isRegular {T : Type u} [Finite T] {L : Language T} :
    IsKRatedLinear 0 1 L ↔ L.IsRegular :=
  ⟨isRegular_of_isZeroRatedLinear, isZeroRatedLinear_of_isRegular⟩

/-- Every regular language belongs to `2detLIN` (`main.tex:193`). -/
theorem isRegular_is2detLIN {T : Type u} {L : Language T} (h : L.IsRegular) : Is2detLIN L := by
  obtain ⟨σ, hfinσ, M, rfl⟩ := Language.isRegular_iff.mp h
  let A : LinearAutomaton σ T :=
    LinearAutomaton.ofHeadStep (fun _ ↦ Head.left) M.step M.start M.accept
  have hcomp : A.IsCompleteOneHead := LinearAutomaton.isCompleteOneHead_ofHeadStep _ _ _ _
  have hdet := hcomp.isStepDeterministic
  have hrun : ∀ (q : σ) (w : List T), A.Steps (q, w) (M.evalFrom q w, []) := by
    intro q w
    induction w generalizing q with
    | nil => exact A.steps_refl _
    | cons a w ih =>
      exact A.steps_head (A.step_left (by simp [A])) (ih (M.step q a))
  have hlang : A.language = M.accepts := by
    ext w
    rw [LinearAutomaton.mem_language_iff, DFA.mem_accepts, DFA.eval]
    constructor
    · rintro ⟨q, hqacc, hsteps⟩
      have hqeq : q = M.evalFrom M.start w := hdet.final_state_unique hsteps (hrun M.start w)
      exact hqeq ▸ hqacc
    · intro hacc
      exact ⟨M.evalFrom M.start w, hacc, hrun M.start w⟩
  exact LinearAutomaton.is2detLIN_iff_completeOneHead.mpr ⟨σ, hfinσ, A, hcomp, hlang⟩

/-- The canonical left-only border classification of a language `L`: its classes are the
equivalence classes of presus `(u, [])` with empty suffix (`main.tex:723-725,740-742`). -/
def leftOnlyBC {T : Type u} (L : Language T) : Set (Set (Presu T)) :=
  { C | ∃ u : List T, C = { p : Presu T | p.2 = [] ∧ L.leftQuotient p.1 = L.leftQuotient u } }

/-- `leftOnlyBC L` is always a complete, crossing-free border classification for `L`
whose presus all have empty suffix. -/
theorem leftOnlyBC_properties {T : Type u} (L : Language T) :
    IsBC L (leftOnlyBC L) ∧
    IsCompleteBC (leftOnlyBC L) ∧
    ¬ HasCrossingPair (leftOnlyBC L) ∧
    (∀ p : Presu T, p ∈ bcPresus (leftOnlyBC L) ↔ p.2 = []) := by
  have hpresus : ∀ p : Presu T, p ∈ bcPresus (leftOnlyBC L) ↔ p.2 = [] := by
    intro p
    rw [mem_bcPresus_iff]
    constructor
    · rintro ⟨C, ⟨u, rfl⟩, hp, _⟩
      exact hp
    · intro hp
      exact ⟨{ q : Presu T | q.2 = [] ∧ L.leftQuotient q.1 = L.leftQuotient p.1 },
        ⟨p.1, rfl⟩, hp, rfl⟩
  have hpeq : ∀ u₁ u₂ : List T,
      PresuEquiv L (u₁, []) (u₂, []) ↔ L.leftQuotient u₁ = L.leftQuotient u₂ := by
    intro u₁ u₂
    rw [presuEquiv_iff]
    constructor
    · intro h
      exact Language.ext fun w ↦ by simpa [Language.mem_leftQuotient] using h w
    · intro h w
      have := congrArg (w ∈ ·) h
      simpa [Language.mem_leftQuotient] using this
  refine ⟨?_, ?_, ?_, hpresus⟩
  · rw [isBC_iff]
    refine ⟨?_, ?_, ?_⟩
    · rintro C ⟨u, rfl⟩
      exact ⟨(u, []), rfl, rfl⟩
    · rintro C ⟨u, rfl⟩ ⟨u₁, v₁⟩ ⟨rfl, h1⟩ ⟨u₂, v₂⟩ ⟨rfl, h2⟩
      exact (hpeq u₁ u₂).mpr (h1.trans h2.symm)
    · rintro C₁ ⟨u₁, rfl⟩ C₂ ⟨u₂, rfl⟩ hne ⟨a₁, b₁⟩ ⟨rfl, ha₁⟩ ⟨a₂, b₂⟩ ⟨rfl, ha₂⟩ heq
      apply hne
      have hq : L.leftQuotient u₁ = L.leftQuotient u₂ :=
        ha₁.symm.trans (((hpeq a₁ a₂).mp heq).trans ha₂)
      simp [hq]
  · rw [isCompleteBC_iff]
    intro w
    refine ⟨(w, []), ⟨(hpresus (w, [])).mpr rfl, by simp⟩, ?_⟩
    rintro ⟨u, v⟩ ⟨hmem, hcat⟩
    have hv : v = [] := (hpresus (u, v)).mp hmem
    subst hv
    have hu : u = w := by simpa using hcat
    subst hu
    rfl
  · rw [hasCrossingPair_iff]
    rintro ⟨p₁, hp₁, p₂, _, _, hv⟩
    have hv₁ : p₁.2 = [] := (hpresus p₁).mp hp₁
    have hlt := isProperSuffix_length_lt hv
    simp [hv₁] at hlt

/-- Canonical bijection between the classes of `leftOnlyBC L` and Mathlib's
`Set.range L.leftQuotient` (the Myhill–Nerode classes of `L`). -/
noncomputable def leftOnlyBCEquivLeftQuotient {T : Type u} (L : Language T) :
    leftOnlyBC L ≃ Set.range L.leftQuotient where
  toFun C := ⟨L.leftQuotient C.2.choose, ⟨C.2.choose, rfl⟩⟩
  invFun S := ⟨{ p : Presu T | p.2 = [] ∧ L.leftQuotient p.1 = S.1 },
    ⟨S.2.choose, by rw [S.2.choose_spec]⟩⟩
  left_inv C := by
    apply Subtype.ext
    exact C.2.choose_spec.symm
  right_inv S := by
    apply Subtype.ext
    let C : leftOnlyBC L :=
      ⟨{ p : Presu T | p.2 = [] ∧ L.leftQuotient p.1 = S.1 },
        ⟨S.2.choose, by rw [S.2.choose_spec]⟩⟩
    have hmem : (C.2.choose, []) ∈
        { p : Presu T | p.2 = [] ∧ L.leftQuotient p.1 = L.leftQuotient C.2.choose } :=
      ⟨rfl, rfl⟩
    rw [← C.2.choose_spec] at hmem
    exact hmem.2

/-- Canonical bijection between the classes of `leftOnlyBC L` and Cslib's
`L.NerodeQuotient` (`Cslib.Computability.Languages.MyhillNerode`). -/
noncomputable def leftOnlyBCEquivNerodeQuotient {T : Type} (L : Language T) :
    leftOnlyBC L ≃ L.NerodeQuotient where
  toFun C := Quotient.mk _ C.2.choose
  invFun q := Quotient.liftOn q
    (fun u ↦ (⟨{ p : Presu T | p.2 = [] ∧ L.leftQuotient p.1 = L.leftQuotient u },
      ⟨u, rfl⟩⟩ : leftOnlyBC L))
    (fun u₁ u₂ h ↦ by
      apply Subtype.ext
      have hq : L.leftQuotient u₁ = L.leftQuotient u₂ :=
        Language.ext fun w ↦ by simpa [Language.mem_leftQuotient] using h w
      simp [hq])
  left_inv C := by
    apply Subtype.ext
    exact C.2.choose_spec.symm
  right_inv q := by
    induction q using Quotient.inductionOn with
    | h u =>
      apply Quotient.sound
      intro w
      let C : leftOnlyBC L :=
        ⟨{ p : Presu T | p.2 = [] ∧ L.leftQuotient p.1 = L.leftQuotient u }, ⟨u, rfl⟩⟩
      have hmem : (C.2.choose, []) ∈
          { p : Presu T | p.2 = [] ∧ L.leftQuotient p.1 = L.leftQuotient C.2.choose } :=
        ⟨rfl, rfl⟩
      rw [← C.2.choose_spec] at hmem
      have hq : L.leftQuotient C.2.choose = L.leftQuotient u := hmem.2
      dsimp only [C] at hq
      have := congrArg (w ∈ ·) hq
      simpa [Language.mem_leftQuotient] using this

/-- **Corollary 1 (`corr`, `main.tex:723-725`)**: for regular (`0`-rated linear) languages,
Theorem 1 and Theorem 3 specialize directly to the classical Myhill–Nerode theorem:
`L` is regular iff `leftOnlyBC L` has finite index, iff there is a complete left-only BC of
finite index for `L`, iff `Set.range L.leftQuotient` is finite. -/
theorem corr_myhill_nerode {T : Type u} (L : Language T) :
    L.IsRegular ↔
      (leftOnlyBC L).Finite ∧
      (∃ Ω : Set (Set (Presu T)),
        IsBC L Ω ∧ IsCompleteBC Ω ∧ ¬ HasCrossingPair Ω ∧ Ω.Finite ∧
        ∀ p ∈ bcPresus Ω, p.2 = []) := by
  have hfin_iff : (leftOnlyBC L).Finite ↔ (Set.range L.leftQuotient).Finite := by
    constructor
    · intro h
      have : Finite (leftOnlyBC L) := h.to_subtype
      exact Set.finite_coe_iff.mp (Finite.of_equiv _ (leftOnlyBCEquivLeftQuotient L))
    · intro h
      have : Finite (Set.range L.leftQuotient) := h.to_subtype
      exact Set.finite_coe_iff.mp (Finite.of_equiv _ (leftOnlyBCEquivLeftQuotient L).symm)
  rw [Language.isRegular_iff_finite_range_leftQuotient, ← hfin_iff]
  constructor
  · intro hfin
    obtain ⟨hBC, hcomp, hnc, hpresus⟩ := leftOnlyBC_properties L
    exact ⟨hfin, leftOnlyBC L, hBC, hcomp, hnc, hfin, fun p hp ↦ (hpresus p).mp hp⟩
  · exact And.left

/-- Over `Type`, `leftOnlyBC L` has the same finiteness as Cslib's `L.NerodeQuotient`,
directly linking the `0`-rated border classification to Cslib's Myhill–Nerode theorem. -/
theorem isRegular_iff_finite_leftOnlyBC_cslib {T : Type} (L : Language T) :
    L.IsRegular ↔ Finite (leftOnlyBC L) := by
  rw [Language.IsRegular.iff_finite_nerodeQuotient]
  exact ⟨fun _ ↦ Finite.of_equiv _ (leftOnlyBCEquivNerodeQuotient L).symm,
    fun _ ↦ Finite.of_equiv _ (leftOnlyBCEquivNerodeQuotient L)⟩

/-- Remark (`main.tex:740-742`): for any non-regular language `L` (in particular, any
non-regular `2detLIN` language), `leftOnlyBC L` is a complete crossing-free BC for `L`
with infinite index. -/
theorem leftOnlyBC_infinite_of_not_isRegular {T : Type u} {L : Language T}
    (h : ¬ L.IsRegular) :
    IsBC L (leftOnlyBC L) ∧ IsCompleteBC (leftOnlyBC L) ∧
    ¬ HasCrossingPair (leftOnlyBC L) ∧ ¬ (leftOnlyBC L).Finite := by
  obtain ⟨hBC, hcomp, hnc, _⟩ := leftOnlyBC_properties L
  refine ⟨hBC, hcomp, hnc, fun hfin ↦ h ?_⟩
  have : Finite (leftOnlyBC L) := hfin.to_subtype
  have hrange : (Set.range L.leftQuotient).Finite :=
    Set.finite_coe_iff.mp (Finite.of_equiv _ (leftOnlyBCEquivLeftQuotient L))
  exact Language.isRegular_iff_finite_range_leftQuotient.mpr hrange

end Papers.arxiv_2507_15316

end
