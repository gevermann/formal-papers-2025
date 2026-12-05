module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom-Lukas Breitkopf, Julien Dallot, Antoine
   El-Hayek, Stefan Schmid, "Brief Announcement: Minimizing Energy Solves Relative Majority with
   a Cubic Number of States in Population Protocols", arXiv:2505.02785,
   https://arxiv.org/abs/2505.02785. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_02785.GreedySets
public import Mathlib.SetTheory.Ordinal.Arithmetic

import Mathlib.Data.List.Lex
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.WellFounded

/-!
# Global Bra-ket Invariant and Stabilization

This module formalizes Lemma `lemma:global_braket_invariant` and Theorem `theorem:stabilization`
from Breitkopf, Dallot, El-Hayek, and Schmid (`arXiv:2505.02785`, Section 3, `main.tex:254-284`).

## Main definitions

* `Papers.arxiv_2505_02785.sortedWeights`: the list `w_1(C) ≤ w_2(C) ≤ ... ≤ w_n(C)` of
  bra-ket weights of a `Circles` configuration sorted in non-decreasing order (`main.tex:274`).
* `Papers.arxiv_2505_02785.listOrdinalPotential`: the ordinal polynomial
  `ω^(n-1) · w_1 + ... + ω · w_{n-1} + 1 · w_n` (`main.tex:277`).
* `Papers.arxiv_2505_02785.ordinalPotential`: the ordinal potential `g(C)` of a `Circles`
  configuration (`main.tex:277`).

## Main results

* `Papers.arxiv_2505_02785.bra_invariant`: each agent's bra remains its initial input color at
  every step.
* `Papers.arxiv_2505_02785.map_bra_braketConfiguration`,
  `Papers.arxiv_2505_02785.map_ket_braketConfiguration`: both the multiset of bras and the
  multiset of kets remain equal to the multiset of initial input colors.
* `Papers.arxiv_2505_02785.global_braket_invariant`: Lemma `lemma:global_braket_invariant`
  (`main.tex:254-264`): in every configuration and for every color `i`, the number of bras `⟨i|`
  equals the number of kets `|i⟩`.
* `Papers.arxiv_2505_02785.ordinalPotential_strict_decrease`: any ket exchange strictly decreases
  `ordinalPotential` (`main.tex:279-282`).
* `Papers.arxiv_2505_02785.stabilization`: Theorem `theorem:stabilization` (`main.tex:266-284`):
  agents exchange their kets only finitely many times.
* `Papers.arxiv_2505_02785.exists_stabilization_time`: there exists a stabilization time `T`
  after which no ket exchange ever occurs and every agent's bra-ket remains constant.
-/

public section

namespace Papers.arxiv_2505_02785

/-! ### Helper for Pair-Update Multiset Decomposition -/

private theorem univ_val_eq_cons_cons_erase {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a b : ι} (hab : a ≠ b) :
    (Finset.univ : Finset ι).val =
      a ::ₘ b ::ₘ (((Finset.univ : Finset ι).erase a).erase b).val := by
  have hb : b ∈ (Finset.univ : Finset ι).erase a :=
    Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  have h1 : (Finset.univ : Finset ι) = insert a ((Finset.univ : Finset ι).erase a) :=
    (Finset.insert_erase (Finset.mem_univ a)).symm
  have h2 : (Finset.univ : Finset ι).erase a =
      insert b (((Finset.univ : Finset ι).erase a).erase b) :=
    (Finset.insert_erase hb).symm
  have hnot_a : a ∉ (Finset.univ : Finset ι).erase a := Finset.notMem_erase a _
  have hnot_b : b ∉ ((Finset.univ : Finset ι).erase a).erase b := Finset.notMem_erase b _
  calc
    (Finset.univ : Finset ι).val
        = (insert a ((Finset.univ : Finset ι).erase a)).val := congrArg Finset.val h1
    _ = a ::ₘ ((Finset.univ : Finset ι).erase a).val := Finset.insert_val_of_notMem hnot_a
    _ = a ::ₘ (insert b (((Finset.univ : Finset ι).erase a).erase b)).val := by rw [← h2]
    _ = a ::ₘ b ::ₘ (((Finset.univ : Finset ι).erase a).erase b).val := by
        rw [Finset.insert_val_of_notMem hnot_b]

private theorem multiset_map_pair_split {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → α) {a b : ι} (hab : a ≠ b) :
    Finset.univ.val.map f =
      ({f a, f b} : Multiset α) + (((Finset.univ : Finset ι).erase a).erase b).val.map f := by
  rw [univ_val_eq_cons_cons_erase hab, Multiset.map_cons, Multiset.map_cons]
  simp [Multiset.cons_add]

private theorem multiset_map_erase_pair_eq {ι α : Type*} [Fintype ι] [DecidableEq ι]
    {f g : ι → α} {a b : ι} (h : ∀ x : ι, x ≠ a → x ≠ b → f x = g x) :
    (((Finset.univ : Finset ι).erase a).erase b).val.map f =
      (((Finset.univ : Finset ι).erase a).erase b).val.map g := by
  refine Multiset.map_congr rfl fun x hx ↦ ?_
  have hx' : x ∈ ((Finset.univ : Finset ι).erase a).erase b := hx
  rw [Finset.mem_erase, Finset.mem_erase] at hx'
  exact h x hx'.2.1 hx'.1

/-! ### Lemma 2: Global Bra-ket Invariant (`main.tex:254-264`) -/

/-- Each agent's bra remains equal to its initial input color at every step of `Circles`. -/
theorem bra_invariant {ι : Type*} [DecidableEq ι] {k : ℕ}
    (init : ι → Fin k) (σ : Schedule ι) (t : ℕ) (a : ι) :
    ((circlesProtocol k).run init σ t a).bra = init a := by
  induction t generalizing a with
  | zero => simp
  | succ t ih =>
    rw [PopulationProtocol.run_succ]
    set cfg := (circlesProtocol k).run init σ t
    set e := σ t
    by_cases ha₁ : a = e.initiator
    · subst ha₁
      rw [PopulationProtocol.step_initiator, circlesProtocol_transition, circlesTransition_bra_fst]
      exact ih e.initiator
    · by_cases ha₂ : a = e.responder
      · subst ha₂
        rw [PopulationProtocol.step_responder, circlesProtocol_transition,
          circlesTransition_bra_snd]
        exact ih e.responder
      · rw [PopulationProtocol.step_of_ne _ _ _ ha₁ ha₂]
        exact ih a

/-- At every time step, the multiset of bras in the population equals `inputColors init`. -/
theorem map_bra_braketConfiguration {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (init : ι → Fin k) (σ : Schedule ι) (t : ℕ) :
    (braketConfiguration ((circlesProtocol k).run init σ t)).map Braket.bra = inputColors init := by
  rw [braketConfiguration_eq_map, Multiset.map_map, inputColors_eq_map]
  have hfun : (Braket.bra ∘ fun a ↦ ((circlesProtocol k).run init σ t a).braket) = init := by
    funext a
    simp [bra_invariant]
  rw [hfun]

/-- At every time step, the multiset of kets in the population equals `inputColors init`. -/
theorem map_ket_braketConfiguration {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (init : ι → Fin k) (σ : Schedule ι) (t : ℕ) :
    (braketConfiguration ((circlesProtocol k).run init σ t)).map Braket.ket = inputColors init := by
  induction t with
  | zero =>
    rw [braketConfiguration_eq_map, Multiset.map_map, inputColors_eq_map]
    have hfun : (Braket.ket ∘ fun a ↦ ((circlesProtocol k).run init σ 0 a).braket) = init := by
      funext a
      simp
    rw [hfun]
  | succ t ih =>
    rw [← ih, braketConfiguration_eq_map, braketConfiguration_eq_map,
      Multiset.map_map, Multiset.map_map]
    set cfg := (circlesProtocol k).run init σ t
    set e := σ t
    have hsplit1 := multiset_map_pair_split
      (fun a ↦ (((circlesProtocol k).run init σ (t + 1) a).braket).ket) e.ne
    have hsplit2 := multiset_map_pair_split (fun a ↦ (cfg a).braket.ket) e.ne
    change Finset.univ.val.map (fun a ↦ (((circlesProtocol k).run init σ (t + 1) a).braket).ket) =
      Finset.univ.val.map (fun a ↦ (cfg a).braket.ket)
    rw [hsplit1, hsplit2]
    have hinit : ((circlesProtocol k).run init σ (t + 1) e.initiator).ket =
        (circlesTransition (cfg e.initiator) (cfg e.responder)).1.ket := by
      rw [PopulationProtocol.run_succ]
      change ((circlesProtocol k).step cfg e e.initiator).ket = _
      rw [PopulationProtocol.step_initiator, circlesProtocol_transition]
    have hresp : ((circlesProtocol k).run init σ (t + 1) e.responder).ket =
        (circlesTransition (cfg e.initiator) (cfg e.responder)).2.ket := by
      rw [PopulationProtocol.run_succ]
      change ((circlesProtocol k).step cfg e e.responder).ket = _
      rw [PopulationProtocol.step_responder, circlesProtocol_transition]
    have hpair : ({((circlesProtocol k).run init σ (t + 1) e.initiator).braket.ket,
        ((circlesProtocol k).run init σ (t + 1) e.responder).braket.ket} : Multiset (Fin k)) =
        {(cfg e.initiator).braket.ket, (cfg e.responder).braket.ket} := by
      simp only [CirclesState.braket_ket, hinit, hresp]
      exact circlesTransition_kets_multiset (cfg e.initiator) (cfg e.responder)
    have hrest := multiset_map_erase_pair_eq (a := e.initiator) (b := e.responder)
      (f := fun a ↦ (((circlesProtocol k).run init σ (t + 1) a).braket).ket)
      (g := fun a ↦ (cfg a).braket.ket)
      fun x hx₁ hx₂ ↦ by
        rw [PopulationProtocol.run_succ]
        change ((circlesProtocol k).step cfg e x).braket.ket = (cfg x).braket.ket
        rw [PopulationProtocol.step_of_ne _ _ _ hx₁ hx₂]
    rw [hpair, hrest]

/-- **Lemma 2 (Global Braket Invariant)** (`main.tex:254-264`, `lemma:global_braket_invariant`):
In every configuration and for every color `i ∈ [0, k-1]`, the number of bras `⟨i|` equals the
number of kets `|i⟩`. -/
theorem global_braket_invariant {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (init : ι → Fin k) (σ : Schedule ι) (t : ℕ) (i : Fin k) :
    ((braketConfiguration ((circlesProtocol k).run init σ t)).map Braket.bra).count i =
      ((braketConfiguration ((circlesProtocol k).run init σ t)).map Braket.ket).count i := by
  rw [map_bra_braketConfiguration, map_ket_braketConfiguration]

/-! ### Ordinal Potential and Theorem 1: Stabilization (`main.tex:266-284`) -/

/-- The list `w_1(C) ≤ w_2(C) ≤ ... ≤ w_n(C)` of bra-ket weights of a `Circles` population
sorted in non-decreasing order (`main.tex:274`). -/
def sortedWeights {ι : Type*} [Fintype ι] {k : ℕ} (cfg : ι → CirclesState k) : List ℕ :=
  ((braketConfiguration cfg).map braketWeight).sort (· ≤ ·)

/-- Length of `sortedWeights` equals the number of agents. -/
@[simp]
theorem length_sortedWeights {ι : Type*} [Fintype ι] {k : ℕ} (cfg : ι → CirclesState k) :
    (sortedWeights cfg).length = Fintype.card ι := by
  simp [sortedWeights, Multiset.length_sort]

/-- The ordinal potential `ω^(n-1) · w_1 + ... + ω · w_{n-1} + 1 · w_n` of a list of natural
number weights (`main.tex:277`). -/
noncomputable def listOrdinalPotential : List ℕ → Ordinal
  | [] => 0
  | w :: ws => (Ordinal.omega0 ^ ws.length) * (w : Ordinal) + listOrdinalPotential ws

/-- The ordinal potential `g(C)` of a `Circles` population configuration (`main.tex:277`). -/
noncomputable def ordinalPotential {ι : Type*} [Fintype ι] {k : ℕ}
    (cfg : ι → CirclesState k) : Ordinal :=
  listOrdinalPotential (sortedWeights cfg)

private theorem omega0_pow_pos (n : ℕ) : (0 : Ordinal) < Ordinal.omega0 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    have h0 : Ordinal.omega0 ^ n * (0 : Ordinal) < Ordinal.omega0 ^ n * Ordinal.omega0 :=
      mul_lt_mul_of_pos_left Ordinal.omega0_pos ih
    rw [mul_zero] at h0
    exact h0

private theorem listOrdinalPotential_lt_omega0_pow (ws : List ℕ) :
    listOrdinalPotential ws < Ordinal.omega0 ^ ws.length := by
  induction ws with
  | nil =>
    simp [listOrdinalPotential]
  | cons w ws ih =>
    simp only [listOrdinalPotential, List.length_cons, pow_succ]
    have h1 : Ordinal.omega0 ^ ws.length * (w : Ordinal) + listOrdinalPotential ws <
        Ordinal.omega0 ^ ws.length * (w : Ordinal) + Ordinal.omega0 ^ ws.length :=
      (add_lt_add_iff_left _).2 ih
    have h2 : Ordinal.omega0 ^ ws.length * (w : Ordinal) + Ordinal.omega0 ^ ws.length =
        Ordinal.omega0 ^ ws.length * ((w + 1 : ℕ) : Ordinal) := by
      rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    have h3 : Ordinal.omega0 ^ ws.length * ((w + 1 : ℕ) : Ordinal) <
        Ordinal.omega0 ^ ws.length * Ordinal.omega0 :=
      mul_lt_mul_of_pos_left (Ordinal.natCast_lt_omega0 (w + 1)) (omega0_pow_pos ws.length)
    exact lt_trans (h2 ▸ h1) h3

private theorem listOrdinalPotential_lt_of_lex {l₁ l₂ : List ℕ}
    (hlen : l₁.length = l₂.length) (hlex : List.Lex (· < ·) l₁ l₂) :
    listOrdinalPotential l₁ < listOrdinalPotential l₂ := by
  induction hlex with
  | nil =>
    simp at hlen
  | cons _ ih =>
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    simp only [listOrdinalPotential, hlen]
    exact (add_lt_add_iff_left _).2 (ih hlen)
  | rel hlt =>
    rename_i w₁ t₁ w₂ t₂
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    simp only [listOrdinalPotential, hlen]
    have h1 : Ordinal.omega0 ^ t₂.length * (w₁ : Ordinal) + listOrdinalPotential t₁ <
        Ordinal.omega0 ^ t₂.length * (w₁ : Ordinal) + Ordinal.omega0 ^ t₂.length := by
      have hlt' : listOrdinalPotential t₁ < Ordinal.omega0 ^ t₂.length :=
        hlen ▸ listOrdinalPotential_lt_omega0_pow t₁
      exact (add_lt_add_iff_left _).2 hlt'
    have h2 : Ordinal.omega0 ^ t₂.length * (w₁ : Ordinal) + Ordinal.omega0 ^ t₂.length =
        Ordinal.omega0 ^ t₂.length * ((w₁ + 1 : ℕ) : Ordinal) := by
      rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    have h3 : Ordinal.omega0 ^ t₂.length * ((w₁ + 1 : ℕ) : Ordinal) ≤
        Ordinal.omega0 ^ t₂.length * (w₂ : Ordinal) := by
      have hle : ((w₁ + 1 : ℕ) : Ordinal) ≤ (w₂ : Ordinal) := Nat.cast_le.mpr hlt
      exact mul_le_mul_right hle (Ordinal.omega0 ^ t₂.length)
    have h4 : Ordinal.omega0 ^ t₂.length * (w₂ : Ordinal) ≤
        Ordinal.omega0 ^ t₂.length * (w₂ : Ordinal) + listOrdinalPotential t₂ :=
      le_self_add
    exact lt_of_lt_of_le (h2 ▸ h1) (le_trans h3 h4)

private theorem lex_of_sorted_of_count_lt {l₁ l₂ : List ℕ}
    (hs₁ : l₁.Pairwise (· ≤ ·)) (hs₂ : l₂.Pairwise (· ≤ ·))
    (hlen : l₁.length = l₂.length) {m : ℕ}
    (heq : ∀ x < m, l₁.count x = l₂.count x) (hlt : l₂.count m < l₁.count m) :
    List.Lex (· < ·) l₁ l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => simp at hlt
    | cons _ _ => simp at hlen
  | cons x₁ t₁ ih =>
    cases l₂ with
    | nil => simp at hlen
    | cons x₂ t₂ =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      rw [List.pairwise_cons] at hs₁ hs₂
      rcases lt_trichotomy x₁ x₂ with hlt12 | rfl | hgt12
      · exact List.Lex.rel hlt12
      · refine List.Lex.cons (ih hs₁.2 hs₂.2 hlen ?_ ?_)
        · intro x hxm
          have h := heq x hxm
          simp only [List.count_cons] at h
          omega
        · simp only [List.count_cons] at hlt
          omega
      · exfalso
        have hnot1 : ∀ y, y < x₁ → (x₁ :: t₁).count y = 0 := by
          intro y hy
          rw [List.count_eq_zero]
          intro hmem
          rcases List.mem_cons.mp hmem with rfl | hmemt
          · exact lt_irrefl _ hy
          · have hle := hs₁.1 y hmemt
            omega
        rcases lt_trichotomy x₂ m with hx2m | rfl | hmx2
        · have h1 := heq x₂ hx2m
          rw [hnot1 x₂ hgt12] at h1
          have hpos : 0 < (x₂ :: t₂).count x₂ := List.count_pos_iff.mpr List.mem_cons_self
          omega
        · rw [hnot1 x₂ hgt12] at hlt
          omega
        · rw [hnot1 m (lt_trans hmx2 hgt12)] at hlt
          omega

private theorem count_sort_eq (s : Multiset ℕ) (x : ℕ) :
    (s.sort (· ≤ ·)).count x = s.count x := by
  have hcoe : ((s.sort (· ≤ ·) : List ℕ) : Multiset ℕ) = s := Multiset.sort_eq s (· ≤ ·)
  rw [← Multiset.coe_count x (s.sort (· ≤ ·)), hcoe]

/-- A ket exchange strictly decreases `ordinalPotential` (`main.tex:279-282`). -/
theorem ordinalPotential_strict_decrease {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    {init : ι → Fin k} {σ : Schedule ι} {t : ℕ} (hswap : ketExchangeAt init σ t) :
    ordinalPotential ((circlesProtocol k).run init σ (t + 1)) <
      ordinalPotential ((circlesProtocol k).run init σ t) := by
  unfold ordinalPotential
  refine listOrdinalPotential_lt_of_lex (by simp) ?_
  set cfg := (circlesProtocol k).run init σ t
  set cfg' := (circlesProtocol k).run init σ (t + 1)
  set e := σ t
  set W := (braketConfiguration cfg).map braketWeight
  set W' := (braketConfiguration cfg').map braketWeight
  change List.Lex (· < ·) (W'.sort (· ≤ ·)) (W.sort (· ≤ ·))
  have hs₁ : (W'.sort (· ≤ ·)).Pairwise (· ≤ ·) := Multiset.pairwise_sort W' (· ≤ ·)
  have hs₂ : (W.sort (· ≤ ·)).Pairwise (· ≤ ·) := Multiset.pairwise_sort W (· ≤ ·)
  have hlen : (W'.sort (· ≤ ·)).length = (W.sort (· ≤ ·)).length := by
    simp [W, W', Multiset.length_sort]
  set b₁ := (cfg e.initiator).braket
  set b₂ := (cfg e.responder).braket
  have hswap' : shouldSwapBraket b₁ b₂ := (ketExchangeAt_iff init σ t).mp hswap
  have hstep1 : stepOneBrakets b₁ b₂ = (⟨b₁.bra, b₂.ket⟩, ⟨b₂.bra, b₁.ket⟩) :=
    stepOneBrakets_of_shouldSwap hswap'
  have hbr := circlesTransition_brakets (cfg e.initiator) (cfg e.responder)
  rw [hstep1] at hbr
  have hb₁' : (cfg' e.initiator).braket = ⟨b₁.bra, b₂.ket⟩ := by
    change ((circlesProtocol k).run init σ (t + 1) e.initiator).braket = _
    rw [PopulationProtocol.run_succ]
    change ((circlesProtocol k).step cfg e e.initiator).braket = _
    rw [PopulationProtocol.step_initiator, circlesProtocol_transition]
    exact congrArg Prod.fst hbr
  have hb₂' : (cfg' e.responder).braket = ⟨b₂.bra, b₁.ket⟩ := by
    change ((circlesProtocol k).run init σ (t + 1) e.responder).braket = _
    rw [PopulationProtocol.run_succ]
    change ((circlesProtocol k).step cfg e e.responder).braket = _
    rw [PopulationProtocol.step_responder, circlesProtocol_transition]
    exact congrArg Prod.snd hbr
  set R : Multiset ℕ :=
    (((Finset.univ : Finset ι).erase e.initiator).erase e.responder).val.map
      (fun a ↦ braketWeight (cfg a).braket)
  have hW : W = ({braketWeight b₁, braketWeight b₂} : Multiset ℕ) + R := by
    change ((braketConfiguration cfg).map braketWeight) = _
    rw [braketConfiguration_eq_map, Multiset.map_map]
    exact multiset_map_pair_split (fun a ↦ braketWeight (cfg a).braket) e.ne
  have hW' : W' = ({braketWeight ⟨b₁.bra, b₂.ket⟩, braketWeight ⟨b₂.bra, b₁.ket⟩} : Multiset ℕ) +
      R := by
    change ((braketConfiguration cfg').map braketWeight) = _
    rw [braketConfiguration_eq_map, Multiset.map_map]
    change Finset.univ.val.map (fun a ↦ braketWeight (cfg' a).braket) = _
    have hsplit := multiset_map_pair_split (fun a ↦ braketWeight (cfg' a).braket) e.ne
    have hrest := multiset_map_erase_pair_eq (a := e.initiator) (b := e.responder)
      (f := fun a ↦ braketWeight (cfg' a).braket)
      (g := fun a ↦ braketWeight (cfg a).braket)
      fun x hx₁ hx₂ ↦ by
        change braketWeight ((circlesProtocol k).run init σ (t + 1) x).braket =
          braketWeight (cfg x).braket
        rw [PopulationProtocol.run_succ]
        change braketWeight ((circlesProtocol k).step cfg e x).braket = _
        rw [PopulationProtocol.step_of_ne _ _ _ hx₁ hx₂]
    rw [hsplit, hb₁', hb₂', hrest]
  set w₁ := braketWeight b₁
  set w₂ := braketWeight b₂
  set w₁' := braketWeight ⟨b₁.bra, b₂.ket⟩
  set w₂' := braketWeight ⟨b₂.bra, b₁.ket⟩
  have hmin : min w₁' w₂' < min w₁ w₂ := (shouldSwapBraket_iff b₁ b₂).mp hswap'
  refine lex_of_sorted_of_count_lt hs₁ hs₂ hlen (m := min w₁' w₂') ?_ ?_
  · intro x hx
    rw [count_sort_eq, count_sort_eq, hW', hW, Multiset.count_add, Multiset.count_add]
    have h1 : ({w₁', w₂'} : Multiset ℕ).count x = 0 := by
      rw [Multiset.count_eq_zero]
      intro hmem
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem
      rcases hmem with rfl | rfl <;> omega
    have h2 : ({w₁, w₂} : Multiset ℕ).count x = 0 := by
      rw [Multiset.count_eq_zero]
      intro hmem
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem
      rcases hmem with rfl | rfl <;> omega
    rw [h1, h2]
  · rw [count_sort_eq, count_sort_eq, hW', hW, Multiset.count_add, Multiset.count_add]
    have h1 : 1 ≤ ({w₁', w₂'} : Multiset ℕ).count (min w₁' w₂') := by
      have hmem : min w₁' w₂' ∈ ({w₁', w₂'} : Multiset ℕ) := by
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
        exact min_choice w₁' w₂'
      exact Nat.succ_le_of_lt (Multiset.count_pos.mpr hmem)
    have h2 : ({w₁, w₂} : Multiset ℕ).count (min w₁' w₂') = 0 := by
      rw [Multiset.count_eq_zero]
      intro hmem
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem
      rcases hmem with h | h <;> omega
    rw [h2]
    omega

/-- At any step without a ket exchange, `ordinalPotential` is unchanged. -/
theorem ordinalPotential_eq_of_not_ketExchangeAt {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    {init : ι → Fin k} {σ : Schedule ι} {t : ℕ} (hno : ¬ ketExchangeAt init σ t) :
    ordinalPotential ((circlesProtocol k).run init σ (t + 1)) =
      ordinalPotential ((circlesProtocol k).run init σ t) := by
  unfold ordinalPotential sortedWeights
  have hcfg : braketConfiguration ((circlesProtocol k).run init σ (t + 1)) =
      braketConfiguration ((circlesProtocol k).run init σ t) := by
    rw [braketConfiguration_eq_map, braketConfiguration_eq_map]
    exact Multiset.map_congr rfl fun a _ ↦ braket_eq_of_not_ketExchangeAt hno a
  rw [hcfg]

/-- `ordinalPotential` is antitone along every execution of `Circles`. -/
theorem ordinalPotential_antitone {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (init : ι → Fin k) (σ : Schedule ι) :
    Antitone (fun t ↦ ordinalPotential ((circlesProtocol k).run init σ t)) := by
  refine antitone_nat_of_succ_le fun t ↦ ?_
  by_cases hswap : ketExchangeAt init σ t
  · exact le_of_lt (ordinalPotential_strict_decrease hswap)
  · exact le_of_eq (ordinalPotential_eq_of_not_ketExchangeAt hswap)

/-- **Theorem 1 (Stabilization)** (`main.tex:266-284`, `theorem:stabilization`):
In any execution of `Circles`, agents exchange their kets only finitely many times. -/
theorem stabilization.{u} {ι : Type u} [Finite ι] [DecidableEq ι] {k : ℕ}
    (init : ι → Fin k) (σ : Schedule ι) :
    {t : ℕ | ketExchangeAt init σ t}.Finite := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let pot : ℕ → Ordinal.{u} := fun t ↦ ordinalPotential ((circlesProtocol k).run init σ t)
  by_contra hinf
  have hstep : ∀ n : ℕ, ∃ t ≥ n, ketExchangeAt init σ t := by
    intro n
    by_contra hno
    push Not at hno
    exact hinf ((Set.finite_lt_nat n).subset fun t ht ↦ by
      by_contra hlt
      exact hno t (Nat.le_of_not_lt hlt) ht)
  choose next hnext_ge hnext_swap using hstep
  let seq : ℕ → ℕ := Nat.rec (next 0) (fun _ prev ↦ next (prev + 1))
  have hseq_swap : ∀ m : ℕ, ketExchangeAt init σ (seq m) := by
    intro m
    cases m with
    | zero => exact hnext_swap 0
    | succ m => exact hnext_swap (seq m + 1)
  have hseq_lt : ∀ m : ℕ, seq m + 1 ≤ seq (m + 1) := by
    intro m
    exact hnext_ge (seq m + 1)
  have hanti : ∀ m : ℕ, pot (seq (m + 1)) < pot (seq m) := by
    intro m
    have hle : pot (seq (m + 1)) ≤ pot (seq m + 1) :=
      ordinalPotential_antitone init σ (hseq_lt m)
    exact lt_of_le_of_lt hle (ordinalPotential_strict_decrease (hseq_swap m))
  obtain ⟨m, hm⟩ := wellFounded_lt.not_rel_apply_succ (fun m ↦ pot (seq m))
  exact hm (hanti m)

/-- Corollary of Theorem 1: there exists a stabilization time `T` after which no ket exchange
ever occurs and every agent's bra-ket remains constant. -/
theorem exists_stabilization_time {ι : Type*} [Finite ι] [DecidableEq ι] {k : ℕ}
    (init : ι → Fin k) (σ : Schedule ι) :
    ∃ T : ℕ, (∀ t ≥ T, ¬ ketExchangeAt init σ t) ∧
      ∀ t ≥ T, ∀ a : ι,
        ((circlesProtocol k).run init σ t a).braket =
          ((circlesProtocol k).run init σ T a).braket := by
  have hfin := stabilization init σ
  obtain ⟨T, hT⟩ : ∃ T : ℕ, ∀ t ≥ T, ¬ ketExchangeAt init σ t := by
    refine ⟨hfin.toFinset.sup id + 1, fun t ht hswap ↦ ?_⟩
    have hmem : t ∈ hfin.toFinset := hfin.mem_toFinset.mpr hswap
    have hle : t ≤ hfin.toFinset.sup id := Finset.le_sup (f := id) hmem
    omega
  refine ⟨T, hT, ?_⟩
  intro t ht a
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, braket_eq_of_not_ketExchangeAt (hT (T + d) (Nat.le_add_right T d)) a]
    exact ih (Nat.le_add_right T d)

end Papers.arxiv_2505_02785
