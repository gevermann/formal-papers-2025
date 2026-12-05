module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anubhav Dhar, Ashlesha Hota, Palash Dey,
   Sudeshna Kolay, "Minimizing Envy and Maximizing Happiness in Graphical House Allocation",
   arXiv:2505.00296, https://arxiv.org/abs/2505.00296. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2505_00296.Defs
public import CslibFrontier.Computability.Complexity.Problems.Clique

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Shared Combinatorial & Polynomial-Time Lemmas for NP-Hardness Reductions

Reusable building blocks shared across Theorems 3, 8, and 9 (`thm:bip-d-2`, `thm:vc-bip`,
`thm:vc-split`):
1. `exists_chain_swap`: chain-exchange lemma converting allocations to nice allocations without
   increasing envy.
2. `canonicalEdgeList`, `card_incident_edges_regular`, `card_internal_edges_le_choose`: canonical
   undirected edge lists and clique edge-counting identities.
3. `graphOnFin`, `mem_Clique_iff_graphOnFin`: `SimpleGraph (Fin N)` view of
   `Cslib.Complexity.Graph`.
4. `computableInPolyTime_of_enc_eq`, `computableInPolyTime_unary_div`,
   `computableInPolyTime_unary_mod`: reusable polynomial-time Multi-Tape TM combinators.
-/

public section

namespace Papers.arxiv_2505_00296

open Turing.MultiTapeTM Cslib.Complexity

/-! ## Reusable Chain-Exchange Lemma for Nice-Allocation Reductions -/

/-- Given an injective allocation `φ : A → H`, primary agents `p : I ↪ A`, non-dummy houses
`h : I ↪ H`, and an agent `a₀ ∉ Set.range p` holding `φ a₀ = h i₀`, there exists a new
injective allocation `φ' : A → H`, a dummy house `d ∉ Set.range h`, and a finite set
`S : Finset I` with `i₀ ∈ S` such that:
- `φ' a₀ = d`,
- `∀ i ∈ S, φ' (p i) = h i` and `φ (p i) ≠ h i`,
- `∀ a, a ≠ a₀ → (∀ i ∈ S, a ≠ p i) → φ' a = φ a`,
- every house in `φ' '' (Set.range p)` is either `h i₀` or in `φ '' (Set.range p)`,
- every house in `φ' '' (Set.range p)ᶜ` is either `d` or in `φ '' (Set.range p)ᶜ`. -/
theorem exists_chain_swap {A H I : Type*} [Finite I]
    {φ : A → H} (hφ : Function.Injective φ)
    (p : I ↪ A) (h : I ↪ H) {a₀ : A} (ha₀ : ∀ i, p i ≠ a₀) {i₀ : I} (hφ₀ : φ a₀ = h i₀) :
    ∃ (φ' : A → H) (d : H) (S : Finset I),
      Function.Injective φ' ∧
      (∀ i, h i ≠ d) ∧
      i₀ ∈ S ∧
      φ' a₀ = d ∧
      (∀ i ∈ S, φ' (p i) = h i ∧ φ (p i) ≠ h i) ∧
      (∀ a, a ≠ a₀ → (∀ i ∈ S, a ≠ p i) → φ' a = φ a) ∧
      (∀ i : I, φ' (p i) = h i₀ ∨ ∃ j : I, φ' (p i) = φ (p j)) ∧
      (∀ a : A, (∀ i, p i ≠ a) → φ' a = d ∨ ∃ a' : A, (∀ i, p i ≠ a') ∧ φ' a = φ a') := by
  classical
  have : Fintype I := Fintype.ofFinite I
  -- Build a chain `c : List I` starting at `i₀` ending at an `i_end` with `φ (p i_end) ∉ range h`.
  have hchain : ∃ c : List I, c.Nodup ∧ ∃ hc : c ≠ [], c.head? = some i₀ ∧
      (∀ r (hr : r + 1 < c.length), φ (p c[r]) = h c[r + 1]) ∧
      ∀ i : I, h i ≠ φ (p (c.getLast hc)) := by
    suffices ∀ (k : ℕ) (c : List I),
        Fintype.card I - c.length ≤ k →
        c.Nodup → (hc : c ≠ []) → c.head? = some i₀ →
        (∀ r (hr : r + 1 < c.length), φ (p c[r]) = h c[r + 1]) →
        ∃ c' : List I, c'.Nodup ∧ ∃ hc' : c' ≠ [], c'.head? = some i₀ ∧
          (∀ r (hr : r + 1 < c'.length), φ (p c'[r]) = h c'[r + 1]) ∧
          ∀ i : I, h i ≠ φ (p (c'.getLast hc')) by
      exact this (Fintype.card I) [i₀] (by simp) (List.nodup_singleton _)
        (List.cons_ne_nil _ _) rfl (fun r hr => by simp at hr)
    intro k
    induction k with
    | zero =>
      intro c hk hnd hc hhd hstep
      have hlen : c.length ≤ Fintype.card I := by
        simpa [List.toFinset_card_of_nodup hnd] using Finset.card_le_univ c.toFinset
      have hfull : c.length = Fintype.card I := by omega
      refine ⟨c, hnd, hc, hhd, hstep, fun j hj => ?_⟩
      -- Every element of `I` lies in `c`, contradicting injectivity of `φ`
      have hmem : j ∈ c := by
        have hcard : c.toFinset.card = Fintype.card I := by
          rwa [List.toFinset_card_of_nodup hnd]
        have huniv : c.toFinset = Finset.univ := Finset.eq_univ_of_card _ hcard
        have : j ∈ c.toFinset := huniv ▸ Finset.mem_univ j
        exact List.mem_toFinset.mp this
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hmem
      cases idx with
      | zero =>
        have h0 : c[0] = i₀ := by
          cases c with
          | nil => exact absurd rfl hc
          | cons x xs => simp only [List.head?_cons, Option.some.injEq] at hhd; exact hhd
        rw [h0, ← hφ₀] at hj
        exact ha₀ _ (hφ hj).symm
      | succ r =>
        have hprev := hstep r hidx
        rw [← hprev] at hj
        have heq_p := hφ hj
        have heq_i := p.injective heq_p
        have hlast_eq : c.getLast hc = c[c.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hc)
            Nat.one_pos) := List.getLast_eq_getElem hc
        rw [hlast_eq] at heq_i
        have hidx_eq : (⟨r, by omega⟩ : Fin c.length) =
            ⟨c.length - 1, Nat.sub_lt (List.length_pos_of_ne_nil hc) Nat.one_pos⟩ :=
          (List.nodup_iff_injective_getElem.mp hnd) heq_i
        have : r = c.length - 1 := Fin.mk.inj hidx_eq
        omega
    | succ k ih =>
      intro c hk hnd hc hhd hstep
      by_cases hex : ∃ j : I, h j = φ (p (c.getLast hc))
      · obtain ⟨j, hj⟩ := hex
        have hj_not_mem : j ∉ c := by
          intro hmem
          obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hmem
          cases idx with
          | zero =>
            have h0 : c[0] = i₀ := by
              cases c with
              | nil => exact absurd rfl hc
              | cons x xs => simp only [List.head?_cons, Option.some.injEq] at hhd; exact hhd
            rw [h0, ← hφ₀] at hj
            exact ha₀ _ (hφ hj).symm
          | succ r =>
            have hprev := hstep r hidx
            rw [← hprev] at hj
            have heq_i := p.injective (hφ hj)
            have hlast_eq : c.getLast hc = c[c.length - 1]'(Nat.sub_lt
                (List.length_pos_of_ne_nil hc) Nat.one_pos) := List.getLast_eq_getElem hc
            rw [hlast_eq] at heq_i
            have hidx_eq : (⟨r, by omega⟩ : Fin c.length) =
                ⟨c.length - 1, Nat.sub_lt (List.length_pos_of_ne_nil hc) Nat.one_pos⟩ :=
              (List.nodup_iff_injective_getElem.mp hnd) heq_i
            have : r = c.length - 1 := Fin.mk.inj hidx_eq
            omega
        have hc'_nd : (c ++ [j]).Nodup := by
          rw [List.nodup_append]
          exact ⟨hnd, List.nodup_singleton _, fun x hx y hy hxy =>
            hj_not_mem (by rw [List.mem_singleton.mp hy] at hxy; rwa [← hxy])⟩
        have hc'_ne : c ++ [j] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
        have hc'_hd : (c ++ [j]).head? = some i₀ := by
          cases c with
          | nil => exact absurd rfl hc
          | cons x xs => simpa using hhd
        have hc'_step : ∀ r (hr : r + 1 < (c ++ [j]).length),
            φ (p (c ++ [j])[r]) = h (c ++ [j])[r + 1] := by
          intro r hr
          simp only [List.length_append, List.length_singleton] at hr
          by_cases hlt : r + 1 < c.length
          · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
            exact hstep r hlt
          · have hr_eq : r = c.length - 1 := by omega
            have hlen_pos : 0 < c.length := List.length_pos_of_ne_nil hc
            rw [List.getElem_append_left (by omega)]
            have hright : (c ++ [j])[r + 1]'(by simp; omega) = j := by
              rw [List.getElem_append_right (by omega)]
              have : r + 1 - c.length = 0 := by omega
              simp [this]
            rw [hright, hj]
            congr 2
            rw [List.getLast_eq_getElem hc]
            congr 1
        exact ih (c ++ [j]) (by simp; omega) hc'_nd hc'_ne hc'_hd hc'_step
      · push Not at hex
        exact ⟨c, hnd, hc, hhd, hstep, hex⟩
  obtain ⟨c, hnd, hc, hhd, hstep, hlast⟩ := hchain
  let d : H := φ (p (c.getLast hc))
  let S : Finset I := c.toFinset
  have hi₀_mem : i₀ ∈ S := by
    rw [List.mem_toFinset]
    cases c with
    | nil => exact absurd rfl hc
    | cons x xs =>
      simp only [List.head?_cons, Option.some.injEq] at hhd
      rw [hhd]; exact List.mem_cons_self ..
  -- Define `φ'`
  let φ' : A → H := fun a =>
    if a = a₀ then d
    else if hmem : ∃ i ∈ S, p i = a then h hmem.choose
    else φ a
  have hφ'_a₀ : φ' a₀ = d := by simp [φ']
  have hφ'_S : ∀ i ∈ S, φ' (p i) = h i := by
    intro i hi
    have hex : ∃ j ∈ S, p j = p i := ⟨i, hi, rfl⟩
    simp only [φ', ha₀ i, ↓reduceIte, hex, ↓reduceDIte]
    exact congrArg h (p.injective hex.choose_spec.2)
  have hφ'_other : ∀ a, a ≠ a₀ → (∀ i ∈ S, a ≠ p i) → φ' a = φ a := by
    intro a hne hnotS
    have hno : ¬ ∃ i ∈ S, p i = a := by
      rintro ⟨i, hi, hpi⟩
      exact hnotS i hi hpi.symm
    simp only [φ', hne, ↓reduceIte, hno, ↓reduceDIte]
  -- Helper: `φ (p i) ≠ h i` for `i ∈ S`
  have hnot_own : ∀ i ∈ S, φ (p i) ≠ h i := by
    intro i hi heq
    have him : i ∈ c := List.mem_toFinset.mp hi
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem him
    by_cases hlt : idx + 1 < c.length
    · have hst := hstep idx hlt
      rw [heq] at hst
      have hci := h.injective hst
      have hfin : (⟨idx, hidx⟩ : Fin c.length) = ⟨idx + 1, hlt⟩ :=
        (List.nodup_iff_injective_getElem.mp hnd) hci
      have : idx = idx + 1 := Fin.mk.inj hfin
      omega
    · have hidx_eq : idx = c.length - 1 := by omega
      have hlast_eq : c.getLast hc = c[idx] := by
        rw [List.getLast_eq_getElem hc]; congr 1; exact hidx_eq.symm
      exact hlast (c.getLast hc) (by rw [← hlast_eq] at heq; exact heq.symm)
  -- Helper: for any `i ∈ S`, `h i` equals `φ a₀` or `φ (p j)` for some `j ∈ S`
  have h_in_old : ∀ i ∈ S, h i = φ a₀ ∨ ∃ j ∈ S, h i = φ (p j) := by
    intro i hi
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hi)
    cases idx with
    | zero =>
      left
      have h0 : c[0] = i₀ := by
        cases c with
        | nil => exact absurd rfl hc
        | cons x xs => simp only [List.head?_cons, Option.some.injEq] at hhd; exact hhd
      rw [h0, hφ₀]
    | succ r =>
      right
      refine ⟨c[r]'(by omega), List.mem_toFinset.mpr (List.getElem_mem (by omega)), ?_⟩
      exact (hstep r hidx).symm
  -- Show `φ'` is injective
  have hφ'_inj : Function.Injective φ' := by
    intro a₁ a₂ heq
    by_cases h1 : a₁ = a₀ <;> by_cases h2 : a₂ = a₀
    · rw [h1, h2]
    · subst h1
      rw [hφ'_a₀] at heq
      by_cases hS2 : ∃ i ∈ S, p i = a₂
      · obtain ⟨i, hi, rfl⟩ := hS2
        rw [hφ'_S i hi] at heq
        exact absurd heq.symm (hlast i)
      · push Not at hS2
        rw [hφ'_other a₂ h2 (fun i hi heq' => hS2 i hi heq'.symm)] at heq
        have heq_a := hφ heq
        exact absurd heq_a (hS2 _ (List.mem_toFinset.mpr (List.getLast_mem hc)))
    · subst h2
      rw [hφ'_a₀] at heq
      by_cases hS1 : ∃ i ∈ S, p i = a₁
      · obtain ⟨i, hi, rfl⟩ := hS1
        rw [hφ'_S i hi] at heq
        exact absurd heq (hlast i)
      · push Not at hS1
        rw [hφ'_other a₁ h1 (fun i hi heq' => hS1 i hi heq'.symm)] at heq
        have heq_a := hφ heq
        exact absurd heq_a.symm (hS1 _ (List.mem_toFinset.mpr (List.getLast_mem hc)))
    · by_cases hS1 : ∃ i ∈ S, p i = a₁ <;> by_cases hS2 : ∃ j ∈ S, p j = a₂
      · obtain ⟨i, hi, rfl⟩ := hS1
        obtain ⟨j, hj, rfl⟩ := hS2
        rw [hφ'_S i hi, hφ'_S j hj] at heq
        rw [h.injective heq]
      · obtain ⟨i, hi, rfl⟩ := hS1
        push Not at hS2
        rw [hφ'_S i hi, hφ'_other a₂ h2 (fun j hj heq' => hS2 j hj heq'.symm)] at heq
        rcases h_in_old i hi with h0 | ⟨j, hj, hj_eq⟩
        · rw [h0] at heq; exact absurd (hφ heq).symm h2
        · rw [hj_eq] at heq; exact absurd (hφ heq) (hS2 j hj)
      · obtain ⟨j, hj, rfl⟩ := hS2
        push Not at hS1
        rw [hφ'_other a₁ h1 (fun i hi heq' => hS1 i hi heq'.symm), hφ'_S j hj] at heq
        rcases h_in_old j hj with h0 | ⟨i, hi, hi_eq⟩
        · rw [h0] at heq; exact absurd (hφ heq) h1
        · rw [hi_eq] at heq; exact absurd (hφ heq).symm (hS1 i hi)
      · push Not at hS1 hS2
        rw [hφ'_other a₁ h1 (fun i hi heq' => hS1 i hi heq'.symm),
          hφ'_other a₂ h2 (fun j hj heq' => hS2 j hj heq'.symm)] at heq
        exact hφ heq
  refine ⟨φ', d, S, hφ'_inj, hlast, hi₀_mem, hφ'_a₀,
    fun i hi => ⟨hφ'_S i hi, hnot_own i hi⟩, hφ'_other, ?_, ?_⟩
  · intro i
    by_cases hi : i ∈ S
    · rw [hφ'_S i hi]
      rcases h_in_old i hi with h0 | ⟨j, _, hj_eq⟩
      · left; rw [h0, hφ₀]
      · right; exact ⟨j, hj_eq⟩
    · right
      refine ⟨i, hφ'_other (p i) (ha₀ i) fun j hj heq => hi (p.injective heq ▸ hj)⟩
  · intro a ha
    by_cases ha0 : a = a₀
    · left; rw [ha0, hφ'_a₀]
    · right
      exact ⟨a, ha, hφ'_other a ha0 fun i _ heq => ha i heq.symm⟩


/-- Canonical list of undirected edges `(u, v)` with `u < v` of a simple graph on `Fin N`. -/
@[expose] def canonicalEdgeList {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    List (Fin N × Fin N) :=
  (List.finRange N).flatMap fun u =>
    ((List.finRange N).filter fun v => decide (u.val < v.val ∧ G.Adj u v)).map fun v => (u, v)

theorem nodup_canonicalEdgeList {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    (canonicalEdgeList G).Nodup := by
  unfold canonicalEdgeList
  rw [List.nodup_flatMap]
  refine ⟨fun u _ => (List.nodup_finRange N |>.filter _).map fun _ _ h => (Prod.mk.inj h).2, ?_⟩
  refine (List.nodup_finRange N).pairwise_of_forall_ne fun u₁ _ u₂ _ hne => ?_
  intro p hp1 hp2
  simp only [List.mem_map] at hp1 hp2
  obtain ⟨_, _, rfl⟩ := hp1
  obtain ⟨_, _, heq⟩ := hp2
  exact hne (Prod.mk.inj heq).1.symm

theorem mem_canonicalEdgeList {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (e : Fin N × Fin N) :
    e ∈ canonicalEdgeList G ↔ e.1.val < e.2.val ∧ G.Adj e.1 e.2 := by
  rcases e with ⟨u, v⟩
  simp [canonicalEdgeList]

/-- Counting edges incident to a `k`-subset `S` in a `δ`-regular graph `H`:
`#{e ∈ canonicalEdgeList H | e.1 ∈ S ∨ e.2 ∈ S} + #{e ∈ canonicalEdgeList H | e.1 ∈ S ∧ e.2 ∈ S}
  = k * δ`. -/
theorem card_incident_edges_regular {N δ : ℕ} (H : SimpleGraph (Fin N))
    [DecidableRel H.Adj] (hreg : ∀ v, H.degree v = δ) (S : Finset (Fin N)) :
    let E := (canonicalEdgeList H).toFinset
    (E.filter fun e => e.1 ∈ S ∨ e.2 ∈ S).card +
      (E.filter fun e => e.1 ∈ S ∧ e.2 ∈ S).card = S.card * δ := by
  intro E
  have hsum : ∑ v ∈ S, H.degree v = S.card * δ := by
    rw [Finset.sum_const_nat (fun v _ => hreg v)]
  rw [← hsum]
  -- Each vertex `v`'s degree equals `#{e ∈ E | e.1 = v} + #{e ∈ E | e.2 = v}`
  have hdeg : ∀ v : Fin N, H.degree v =
      (E.filter fun e => e.1 = v).card + (E.filter fun e => e.2 = v).card := by
    intro v
    have hdisj : Disjoint (E.filter fun e => e.1 = v) (E.filter fun e => e.2 = v) := by
      rw [Finset.disjoint_filter]
      intro e he h1 h2
      have hmem := (mem_canonicalEdgeList H e).mp (List.mem_toFinset.mp he)
      rw [h1, h2] at hmem; exact Nat.lt_irrefl _ hmem.1
    rw [← Finset.card_union_of_disjoint hdisj]
    -- Bijection with `H.neighborFinset v`
    refine Finset.card_bij (fun w _ => if v.val < w.val then (v, w) else (w, v)) ?_ ?_ ?_
    · intro w hw
      have hadj : H.Adj v w := (SimpleGraph.mem_neighborFinset H v w).mp hw
      have hne : v ≠ w := H.ne_of_adj hadj
      simp only [Finset.mem_union, Finset.mem_filter, E, List.mem_toFinset, mem_canonicalEdgeList]
      by_cases hlt : v.val < w.val
      · left; simp [hlt, hadj]
      · right
        have hgt : w.val < v.val :=
          lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Fin.val_ne_of_ne hne.symm)
        simp [hlt, hgt, (H.adj_comm v w).mp hadj]
    · intro w₁ hw₁ w₂ hw₂ heq
      have h1 : H.Adj v w₁ := (SimpleGraph.mem_neighborFinset H v w₁).mp hw₁
      have h2 : H.Adj v w₂ := (SimpleGraph.mem_neighborFinset H v w₂).mp hw₂
      split_ifs at heq with ha hb hb
      · exact (Prod.mk.inj heq).2
      · exfalso; have hEq := (Prod.mk.inj heq).2; rw [hEq] at h1; exact H.loopless.irrefl _ h1
      · exfalso; have hEq := (Prod.mk.inj heq).1; rw [hEq] at h1; exact H.loopless.irrefl _ h1
      · exact (Prod.mk.inj heq).1
    · intro e he
      simp only [Finset.mem_union, Finset.mem_filter, E, List.mem_toFinset,
        mem_canonicalEdgeList] at he
      rcases he with ⟨⟨hlt, hadj⟩, rfl⟩ | ⟨⟨hlt, hadj⟩, rfl⟩
      · refine ⟨e.2, (SimpleGraph.mem_neighborFinset H e.1 e.2).mpr hadj, ?_⟩
        simp [hlt]
      · refine ⟨e.1, (SimpleGraph.mem_neighborFinset H e.2 e.1).mpr ((H.adj_comm _ _).mp hadj), ?_⟩
        simp [not_lt.mpr hlt.le]
  simp_rw [hdeg, Finset.sum_add_distrib]
  have h1 : (∑ v ∈ S, (E.filter fun e => e.1 = v).card) = (E.filter fun e => e.1 ∈ S).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext e; simp [and_comm]
    · intro v₁ _ v₂ _ hne
      change Disjoint (E.filter fun e => e.1 = v₁) (E.filter fun e => e.1 = v₂)
      rw [Finset.disjoint_filter]; intro e _ ha hb; exact hne (ha.symm.trans hb)
  have h2 : (∑ v ∈ S, (E.filter fun e => e.2 = v).card) = (E.filter fun e => e.2 ∈ S).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext e; simp [and_comm]
    · intro v₁ _ v₂ _ hne
      change Disjoint (E.filter fun e => e.2 = v₁) (E.filter fun e => e.2 = v₂)
      rw [Finset.disjoint_filter]; intro e _ ha hb; exact hne (ha.symm.trans hb)
  rw [h1, h2]
  have hunion : (E.filter fun e => e.1 ∈ S ∨ e.2 ∈ S) =
      (E.filter fun e => e.1 ∈ S) ∪ (E.filter fun e => e.2 ∈ S) := by
    ext e; simp [and_or_left]
  have hinter : (E.filter fun e => e.1 ∈ S ∧ e.2 ∈ S) =
      (E.filter fun e => e.1 ∈ S) ∩ (E.filter fun e => e.2 ∈ S) := by
    ext e; simp; tauto
  rw [hunion, hinter, Finset.card_union_add_card_inter]

/-- Number of edges inside `S` is at most `S.card.choose 2`, with equality iff `S` is a clique. -/
theorem card_internal_edges_le_choose {N : ℕ} (H : SimpleGraph (Fin N))
    [DecidableRel H.Adj] (S : Finset (Fin N)) :
    let E := (canonicalEdgeList H).toFinset
    (E.filter fun e => e.1 ∈ S ∧ e.2 ∈ S).card ≤ S.card.choose 2 ∧
    ((E.filter fun e => e.1 ∈ S ∧ e.2 ∈ S).card = S.card.choose 2 ↔
      H.IsClique (S : Set (Fin N))) := by
  intro E
  let pairs : Finset (Fin N × Fin N) :=
    (S ×ˢ S).filter fun p => p.1.val < p.2.val
  have hsub : (E.filter fun e => e.1 ∈ S ∧ e.2 ∈ S) ⊆ pairs := by
    intro e he
    simp only [Finset.mem_filter, E, List.mem_toFinset, mem_canonicalEdgeList, pairs,
      Finset.mem_product] at he ⊢
    exact ⟨⟨he.2.1, he.2.2⟩, he.1.1⟩
  have hpairs_card : pairs.card = S.card.choose 2 := by
    rw [← Finset.card_powersetCard 2 S]
    refine Finset.card_bij (fun p _ => {p.1, p.2}) ?_ ?_ ?_
    · intro p hp
      simp only [pairs, Finset.mem_filter, Finset.mem_product] at hp
      have hne : p.1 ≠ p.2 := fun h => Nat.lt_irrefl _ (h ▸ hp.2)
      rw [Finset.mem_powersetCard]
      refine ⟨?_, Finset.card_pair hne⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hp.1.1
      · rw [Finset.mem_singleton.mp hx]; exact hp.1.2
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [pairs, Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
      have h1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin N)) := heq ▸ Finset.mem_insert_self ..
      have h2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin N)) :=
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exfalso; rw [h1, h2] at hp₁; exact Nat.lt_irrefl _ hp₁.2
      · exact Prod.ext h1 h2
      · exfalso; rw [h1, h2] at hp₁; omega
      · exfalso; rw [h1, h2] at hp₁; exact Nat.lt_irrefl _ hp₁.2
    · intro T hT
      rw [Finset.mem_powersetCard] at hT
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hT.2
      have ha : a ∈ S := hT.1 (Finset.mem_insert_self ..)
      have hb : b ∈ S := hT.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
      · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hlt⟩, rfl⟩
      · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, ha⟩, hgt⟩,
          Finset.pair_comm b a⟩
  refine ⟨(Finset.card_le_card hsub).trans_eq hpairs_card, ?_⟩
  rw [← hpairs_card]
  have hiff_eq : (E.filter fun e => e.1 ∈ S ∧ e.2 ∈ S).card = pairs.card ↔
      (E.filter fun e => e.1 ∈ S ∧ e.2 ∈ S) = pairs :=
    ⟨fun h => Finset.eq_of_subset_of_card_le hsub h.ge, fun h => congrArg Finset.card h⟩
  rw [hiff_eq]
  constructor
  · intro heq u hu v hv huv
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne huv) with hlt | hgt
    · have hp : (u, v) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, hlt⟩
      rw [← heq] at hp
      exact ((mem_canonicalEdgeList H (u, v)).mp
        (List.mem_toFinset.mp (Finset.mem_filter.mp hp).1)).2
    · have hp : (v, u) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hv, hu⟩, hgt⟩
      rw [← heq] at hp
      exact (H.adj_comm v u).mp ((mem_canonicalEdgeList H (v, u)).mp
        (List.mem_toFinset.mp (Finset.mem_filter.mp hp).1)).2
  · intro hcl
    refine Finset.Subset.antisymm hsub fun p hp => ?_
    simp only [pairs, Finset.mem_filter, Finset.mem_product] at hp
    have hne : p.1 ≠ p.2 := fun h => Nat.lt_irrefl _ (h ▸ hp.2)
    simp only [Finset.mem_filter, E, List.mem_toFinset, mem_canonicalEdgeList]
    exact ⟨⟨hp.2, hcl hp.1.1 hp.1.2 hne⟩, hp.1.1, hp.1.2⟩

/-- Graph induced by `Cslib.Complexity.Graph` on `Fin G.distinctVertices.length`. -/
@[expose] def graphOnFin (G : Cslib.Complexity.Graph) :
    SimpleGraph (Fin G.distinctVertices.length) where
  Adj u v := G.adjBool (G.distinctVertices[u.val]'u.isLt) (G.distinctVertices[v.val]'v.isLt) = true
  symm := ⟨fun u v h => by
    rw [Cslib.Complexity.Graph.adjBool_eq_true_iff] at h ⊢
    exact (G.toSimpleGraph.adj_comm _ _).mp h⟩
  loopless := ⟨fun u h => by
    rw [Cslib.Complexity.Graph.adjBool_eq_true_iff] at h
    exact G.toSimpleGraph.loopless.irrefl _ h⟩

instance instDecidableRelGraphOnFin (G : Cslib.Complexity.Graph) :
    DecidableRel (graphOnFin G).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ = true))

theorem canonicalEdgeList_eq {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    canonicalEdgeList G =
      (List.finRange N).flatMap fun u =>
        ((List.finRange N).filter fun v => decide (u.val < v.val ∧ G.Adj u v)).map fun v =>
          (u, v) :=
  rfl

theorem graphOnFin_adj_iff (G : Cslib.Complexity.Graph) (u v : Fin G.distinctVertices.length) :
    (graphOnFin G).Adj u v ↔
      G.adjBool (G.distinctVertices[u.val]'u.isLt) (G.distinctVertices[v.val]'v.isLt) = true :=
  Iff.rfl

/-- Membership in `Clique` is equivalent to having a clique in `graphOnFin x.graph`. -/
theorem mem_Clique_iff_graphOnFin (x : CliqueInstance) :
    x ∈ Clique ↔ ∃ S : Finset (Fin x.graph.distinctVertices.length),
      (graphOnFin x.graph).IsNClique x.m S := by
  have hiso : graphOnFin x.graph ≃g x.graph.induced :=
    { toEquiv := x.graph.vertexEquiv
      map_rel_iff' := by
        intro u v
        simp only [graphOnFin, Cslib.Complexity.Graph.induced_adj,
          Cslib.Complexity.Graph.adjBool_eq_true_iff, Cslib.Complexity.Graph.vertexEquiv_apply,
          List.getD_eq_getElem _ _ u.isLt, List.getD_eq_getElem _ _ v.isLt] }
  constructor
  · rintro ⟨S, hcl, hcard⟩
    refine ⟨S.map hiso.symm.toEquiv.toEmbedding, ?_, ?_⟩
    · intro u hu v hv huv
      simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at hu hv
      obtain ⟨u', hu', rfl⟩ := hu
      obtain ⟨v', hv', rfl⟩ := hv
      exact hiso.symm.map_rel_iff.mpr (hcl hu' hv' (fun h => huv (by rw [h])))
    · rw [Finset.card_map, hcard]
  · rintro ⟨S, hcl, hcard⟩
    refine ⟨S.map hiso.toEquiv.toEmbedding, ?_, ?_⟩
    · intro u hu v hv huv
      simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at hu hv
      obtain ⟨u', hu', rfl⟩ := hu
      obtain ⟨v', hv', rfl⟩ := hv
      exact hiso.map_rel_iff.mpr (hcl hu' hv' (fun h => huv (by rw [h])))
    · rw [Finset.card_map, hcard]

/-- Transfer `ComputableInPolyTime` across functions whose encoded outputs coincide. -/
theorem computableInPolyTime_of_enc_eq {α β γ : Type}
    {encIn : α ↪ List Bool} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    {f : α → β} {g : α → γ}
    (hf : ComputableInPolyTime f encIn encB) (heq : ∀ x, encB (f x) = encC (g x)) :
    ComputableInPolyTime g encIn encC := by
  rcases hf with ⟨t, s, ht, hs, k, S, hS, tm, htm⟩
  refine ⟨t, s, ht, hs, k, S, hS, tm, fun x => ?_⟩
  have hx := htm x
  rwa [heq x] at hx

theorem computableInPolyTime_unary_div :
    ComputableInPolyTime (fun p : ℕ × ℕ => p.1 / p.2) (encPair encUnary encUnary) encUnary := by
  have h1 : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 / p.2)
      (encPair encUnary encUnary) encNat :=
    ComputableInPolyTime.binary_div.comp
      ((ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.fst encUnary encUnary)).prod
        (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd encUnary encUnary)))
  have h2 := ComputableInPolyTime.binary_min_unary.comp
    ((ComputableInPolyTime.fst encUnary encUnary).prod h1)
  convert h2 using 1
  funext ⟨a, b⟩
  simp only [Function.comp_apply]
  exact (Nat.min_eq_right (Nat.div_le_self a b)).symm

theorem computableInPolyTime_unary_mod :
    ComputableInPolyTime (fun p : ℕ × ℕ => p.1 % p.2) (encPair encUnary encUnary) encUnary := by
  have h1 : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 - p.2 * (p.1 / p.2))
      (encPair encUnary encUnary) encUnary := by
    have hdiv := computableInPolyTime_unary_div
    have hmul : ComputableInPolyTime (fun p : ℕ × ℕ => p.2 * (p.1 / p.2))
        (encPair encUnary encUnary) encUnary :=
      ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.snd encUnary encUnary).prod hdiv)
    exact ComputableInPolyTime.unary_sub.comp
      ((ComputableInPolyTime.fst encUnary encUnary).prod hmul)
  convert h1 using 1
  funext ⟨a, b⟩
  dsimp only
  have := Nat.div_add_mod a b
  omega

end Papers.arxiv_2505_00296
