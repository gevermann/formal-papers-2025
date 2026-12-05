module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Goedgebeur, Jorik Jooken, Michiel
   Provoost, Carol T. Zamfirescu, "On a conjecture of Faudree and Schelp", arXiv:2506.09667,
   https://arxiv.org/abs/2506.09667v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2506_09667.PorousHamiltonian

import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FinCases

/-!
# Cycle Spectrum of the Porous-Spectrum Family $F_k$ (`arXiv:2506.09667`)

This module formalizes Lemmas 5 and 6
and Theorem 2 of Jan Goedgebeur, Jorik Jooken, Michiel Provoost, and
Carol T. Zamfirescu, *On a conjecture of Faudree and Schelp* (`arXiv:2506.09667v1`), determining
the exact cycle spectrum of `FGraph k` (`k ≥ 2`) under standard Lean axioms:

1. **Missing cycle lengths**: every simple cycle in `FGraph k` of
   length `< 3 * k` avoids at least one inter-gadget boundary and has length `4` or `≡ 2 (mod 3)`
   (`eq_four_or_mod_three_eq_two_of_lt_three_mul`), excluding `3 * ℓ` (`1 ≤ ℓ ≤ k - 1`) and
   `3 * ℓ + 1` (`2 ≤ ℓ ≤ k - 1`).
2. **Present cycle lengths**: explicit construction of cycles of
   length `4`, `3 * m + 2` (`1 ≤ m ≤ k - 1`), and every `ℓ ∈ [3 * k, 6 * k]`
   (`fCycleSpectrumSet_subset_cycleSpectrum`).
3. **Theorem 2**: `(FGraph k).cycleSpectrum = fCycleSpectrumSet k`,
   `(FGraph k).cycleSpectrum.ncard = 4 * k + 1`, and the existential statement
   `exists_cubic_hamiltonianConnected_cycleSpectrum`.

## Main declarations

* `Papers.arxiv_2506_09667.fCycleSpectrumSet`,
  `Papers.arxiv_2506_09667.fCycleSpectrumSet_def`,
  `Papers.arxiv_2506_09667.mem_fCycleSpectrumSet_iff`.
* `Papers.arxiv_2506_09667.eq_four_or_mod_three_eq_two_of_lt_three_mul`,
  `Papers.arxiv_2506_09667.not_mem_cycleSpectrum_fGraph_mul_three`,
  `Papers.arxiv_2506_09667.not_mem_cycleSpectrum_fGraph_mul_three_add_one`.
* `Papers.arxiv_2506_09667.fCycleSpectrumSet_subset_cycleSpectrum`.
* `Papers.arxiv_2506_09667.cycleSpectrum_fGraph`,
  `Papers.arxiv_2506_09667.ncard_cycleSpectrum_fGraph`,
  `Papers.arxiv_2506_09667.exists_cubic_hamiltonianConnected_cycleSpectrum`.

## Source correspondence

* Section 3, Lemmas 5–6, Figures 8–10, and Theorem 2 (`\label{lem:FCycNotPresent}`,
  `revision.tex:1841-2149`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_09667

open Finset Function SimpleGraph

/-! ### 1. Target Cycle Spectrum Set `fCycleSpectrumSet` -/

/-- Target cycle spectrum `{4} ∪ {3m + 2 : 1 ≤ m ≤ k - 1} ∪ [3k, 6k]` of `FGraph k`. -/
def fCycleSpectrumSet (k : ℕ) : Set ℕ :=
  {4} ∪ {ℓ : ℕ | ∃ m ∈ Set.Icc 1 (k - 1), ℓ = 3 * m + 2} ∪ Set.Icc (3 * k) (6 * k)

/-- Definitional expansion of `fCycleSpectrumSet`. -/
theorem fCycleSpectrumSet_def (k : ℕ) :
    fCycleSpectrumSet k =
      {4} ∪ {ℓ : ℕ | ∃ m ∈ Set.Icc 1 (k - 1), ℓ = 3 * m + 2} ∪ Set.Icc (3 * k) (6 * k) := by rfl

/-- Membership characterization for `fCycleSpectrumSet`. -/
@[simp]
theorem mem_fCycleSpectrumSet_iff {k ℓ : ℕ} :
    ℓ ∈ fCycleSpectrumSet k ↔
      ℓ = 4 ∨ (∃ m ∈ Set.Icc 1 (k - 1), ℓ = 3 * m + 2) ∨ (3 * k ≤ ℓ ∧ ℓ ≤ 6 * k) := by
  simp [fCycleSpectrumSet, or_assoc]

/-! ### 2. Simple-Cycle Degree, Cut, and Walk-Parity Infrastructure -/

private lemma cycle_mem_tail_iff {V : Type*} {G : SimpleGraph V} {u : V} {c : G.Walk u u}
    (hc : c.IsCycle) (x : V) : x ∈ c.support.tail ↔ x ∈ c.support := by
  cases c with
  | nil => exact (Walk.not_isCycle_nil hc).elim
  | cons _ q =>
    simp only [Walk.support_cons, List.tail_cons, List.mem_cons]
    exact ⟨.inr, fun h ↦ h.elim (fun hx ↦ hx ▸ Walk.end_mem_support q) id⟩

private lemma cycle_card_tail_toFinset {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u : V}
    {c : G.Walk u u} (hc : c.IsCycle) : c.support.tail.toFinset.card = c.length := by
  rw [List.toFinset_card_of_nodup hc.support_nodup]
  cases c with
  | nil => exact (Walk.not_isCycle_nil hc).elim
  | cons _ q => simp

/-- Every vertex on a simple cycle `c` has exactly two incident edges in `c.edges`. -/
private lemma cycle_incident_edges_iff {V : Type*} {G : SimpleGraph V} {u₀ : V}
    {c : G.Walk u₀ u₀} (hc : c.IsCycle) {x : V} (hx : x ∈ c.support) :
    ∃ b₁ b₂ : V, b₁ ≠ b₂ ∧ ∀ y : V, s(x, y) ∈ c.edges ↔ y = b₁ ∨ y = b₂ := by
  classical
  have hc' : (c.rotate x hx).IsCycle := hc.rotate hx
  have he_iff : ∀ e, e ∈ (c.rotate x hx).edges ↔ e ∈ c.edges :=
    fun e ↦ (c.rotate_edges x hx).perm.mem_iff
  generalize hrot : c.rotate x hx = c' at hc' he_iff
  cases c' with
  | nil => exact (Walk.not_isCycle_nil hc').elim
  | @cons _ b₁ _ h1 q =>
    obtain ⟨_, hnot_q⟩ := (Walk.cons_isCycle_iff q h1).mp hc'
    have hq_nd : q.support.Nodup := hc'.support_nodup
    generalize hqrev : q.reverse = qrev
    cases qrev with
    | nil =>
      have hq0 := congrArg Walk.length hqrev
      have hlen3 := hc'.three_le_length
      simp only [Walk.length_reverse, Walk.length_cons, Walk.length_nil] at hq0 hlen3
      omega
    | @cons _ b₂ _ h2 rest =>
      have hrev_nd : (x :: rest.support).Nodup := by
        have := List.nodup_reverse.mpr hq_nd
        rwa [← Walk.support_reverse, hqrev, Walk.support_cons] at this
      have hx_not_rest : x ∉ rest.support := (List.nodup_cons.mp hrev_nd).1
      have hq_edges : ∀ e, e ∈ q.edges ↔ e = s(x, b₂) ∨ e ∈ rest.edges := fun e ↦ by
        rw [← List.mem_reverse, ← Walk.edges_reverse, hqrev, Walk.edges_cons, List.mem_cons]
      have hb2_in_q : s(x, b₂) ∈ q.edges := (hq_edges _).mpr (.inl rfl)
      have hb1_ne_b2 : b₁ ≠ b₂ := fun h ↦ hnot_q (h ▸ hb2_in_q)
      refine ⟨b₁, b₂, hb1_ne_b2, fun y ↦ ?_⟩
      rw [← he_iff, Walk.edges_cons, List.mem_cons, hq_edges]
      have hnot_rest : s(x, y) ∉ rest.edges := fun hm ↦
        hx_not_rest (Walk.fst_mem_support_of_mem_edges rest hm)
      have hs1 : s(x, y) = s(x, b₁) ↔ y = b₁ := by
        rw [Sym2.eq_iff]
        exact ⟨fun h ↦ h.elim (·.2) fun ⟨h', _⟩ ↦ (h1.ne h').elim, fun h ↦ .inl ⟨rfl, h⟩⟩
      have hs2 : s(x, y) = s(x, b₂) ↔ y = b₂ := by
        rw [Sym2.eq_iff]
        exact ⟨fun h ↦ h.elim (·.2) fun ⟨h', _⟩ ↦ (h2.ne h').elim, fun h ↦ .inl ⟨rfl, h⟩⟩
      tauto

private lemma exists_step_of_mem_support {V : Type*} {G : SimpleGraph V} (P : V → Prop) :
    ∀ {a b : V} (w : G.Walk a b), P a → (∃ z ∈ w.support, ¬ P z) →
      ∃ x y : V, P x ∧ ¬ P y ∧ s(x, y) ∈ w.edges
  | _, _, Walk.nil, ha, ⟨_, hz, hnz⟩ => (hnz ((List.mem_singleton.mp hz) ▸ ha)).elim
  | a, _, @Walk.cons _ _ _ b' _ _ rest, ha, ⟨z, hz, hnz⟩ => by
    by_cases hb' : P b'
    · have hz' : z ∈ rest.support := (List.mem_cons.mp hz).resolve_left fun h ↦ hnz (h ▸ ha)
      obtain ⟨x, y, hx, hy, hmem⟩ := exists_step_of_mem_support P rest hb' ⟨z, hz', hnz⟩
      exact ⟨x, y, hx, hy, List.mem_cons_of_mem _ hmem⟩
    · exact ⟨a, b', ha, hb', List.mem_cons_self⟩

/-- Cut property of a simple cycle `c`: any predicate separating two cycle vertices is crossed by
an edge of `c`. -/
private lemma cycle_cut_edge {V : Type*} {G : SimpleGraph V} {u₀ : V}
    {c : G.Walk u₀ u₀} (P : V → Prop) {u v : V} (hu : u ∈ c.support) (hv : v ∈ c.support)
    (hPu : P u) (hPv : ¬ P v) : ∃ x y : V, P x ∧ ¬ P y ∧ s(x, y) ∈ c.edges := by
  classical
  obtain ⟨x, y, hx, hy, hmem⟩ := exists_step_of_mem_support P (c.rotate u hu) hPu
    ⟨v, (c.mem_support_rotate_iff u hu).mpr hv, hPv⟩
  exact ⟨x, y, hx, hy, (c.rotate_edges u hu).perm.mem_iff.mp hmem⟩

private def walkCross {V : Type*} {G : SimpleGraph V} (P : V → Bool) :
    ∀ {a b : V}, G.Walk a b → ℕ
  | _, _, Walk.nil => 0
  | x, _, @Walk.cons _ _ _ y _ _ rest => (if (P x != P y) then 1 else 0) + walkCross P rest

private lemma walkCross_mod_two {V : Type*} {G : SimpleGraph V} (P : V → Bool) :
    ∀ {a b : V} (w : G.Walk a b), (walkCross P w) % 2 = if (P a != P b) then 1 else 0
  | _, _, Walk.nil => by simp [walkCross]
  | x, b, @Walk.cons _ _ _ y _ _ rest => by
    have ih := walkCross_mod_two P rest
    simp only [walkCross]; rw [Nat.add_mod, ih]
    cases P x <;> cases P y <;> cases P b <;> simp

private lemma walkCross_eq_countP {V : Type*} [DecidableEq V] {G : SimpleGraph V} (P : V → Bool)
    (e₁ e₂ : Sym2 V) : ∀ {a b : V} (w : G.Walk a b),
      (∀ {x y : V}, G.Adj x y → s(x, y) ∈ w.edges →
        ((P x != P y) = true ↔ (s(x, y) = e₁ ∨ s(x, y) = e₂))) →
      walkCross P w = w.edges.countP (fun e ↦ decide (e = e₁ ∨ e = e₂))
  | _, _, Walk.nil, _ => rfl
  | x, _, @Walk.cons _ _ _ y _ hadj rest, hiff => by
    simp only [walkCross, Walk.edges_cons, List.countP_cons]
    have h0 := hiff hadj List.mem_cons_self
    have ih := walkCross_eq_countP P e₁ e₂ rest fun h hm ↦ hiff h (List.mem_cons_of_mem _ hm)
    rw [ih]; by_cases hp : (P x != P y) = true
    · have h1 := h0.mp hp; simp [hp, h1]; omega
    · have h1 : ¬ (s(x, y) = e₁ ∨ s(x, y) = e₂) := fun h ↦ hp (h0.mpr h)
      cases hpxy : P x != P y
      · simp [h1]
      · exact (hp hpxy).elim

private lemma countP_pair_of_nodup {α : Type*} [DecidableEq α] {e₁ e₂ : α} (hne : e₁ ≠ e₂) :
    ∀ {L : List α}, L.Nodup →
      L.countP (fun e ↦ decide (e = e₁ ∨ e = e₂)) =
        (if e₁ ∈ L then 1 else 0) + (if e₂ ∈ L then 1 else 0)
  | [], _ => rfl
  | a :: rest, hnd => by
    obtain ⟨ha, hnd'⟩ := List.nodup_cons.mp hnd
    rw [List.countP_cons, countP_pair_of_nodup hne hnd']
    by_cases h1 : a = e₁
    · subst h1; simp [ha, hne, Ne.symm hne]; omega
    · by_cases h2 : a = e₂
      · subst h2; simp [ha, hne, Ne.symm hne]
      · simp [h1, h2, Ne.symm h1, Ne.symm h2]

private lemma deg2_both_of_not_third {V : Type*} {E : V → V → Prop} {x u v w : V}
    (hb : ∃ b₁ b₂ : V, b₁ ≠ b₂ ∧ ∀ y, E x y ↔ y = b₁ ∨ y = b₂)
    (hsub : ∀ y, E x y → y = u ∨ y = v ∨ y = w) (hnw : ¬ E x w) : E x u ∧ E x v := by
  obtain ⟨b₁, b₂, hne, hiff⟩ := hb
  have h1 : b₁ = u ∨ b₁ = v := (hsub b₁ ((hiff b₁).mpr (.inl rfl))).elim .inl fun h ↦
    h.elim .inr fun hw ↦ (hnw (hw ▸ (hiff b₁).mpr (.inl rfl))).elim
  have h2 : b₂ = u ∨ b₂ = v := (hsub b₂ ((hiff b₂).mpr (.inr rfl))).elim .inl fun h ↦
    h.elim .inr fun hw ↦ (hnw (hw ▸ (hiff b₂).mpr (.inr rfl))).elim
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  · exact (hne rfl).elim
  · exact ⟨(hiff b₁).mpr (.inl rfl), (hiff b₂).mpr (.inr rfl)⟩
  · exact ⟨(hiff b₂).mpr (.inr rfl), (hiff b₁).mpr (.inl rfl)⟩
  · exact (hne rfl).elim

private lemma deg2_xor_of_third {V : Type*} {E : V → V → Prop} {x u v w : V}
    (hb : ∃ b₁ b₂ : V, b₁ ≠ b₂ ∧ ∀ y, E x y ↔ y = b₁ ∨ y = b₂)
    (hsub : ∀ y, E x y → y = u ∨ y = v ∨ y = w)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (hw : E x w) :
    (E x u ∧ ¬ E x v) ∨ (¬ E x u ∧ E x v) := by
  obtain ⟨b₁, b₂, hne, hiff⟩ := hb
  rcases (hiff w).mp hw with rfl | rfl
  · have h2 : b₂ = u ∨ b₂ = v := (hsub b₂ ((hiff b₂).mpr (.inr rfl))).elim .inl fun h ↦
      h.elim .inr fun heq ↦ (hne heq.symm).elim
    rcases h2 with rfl | rfl
    · exact .inl ⟨(hiff b₂).mpr (.inr rfl), fun hv ↦ ((hiff v).mp hv).elim hvw huv.symm⟩
    · exact .inr ⟨fun hu ↦ ((hiff u).mp hu).elim huw huv, (hiff b₂).mpr (.inr rfl)⟩
  · have h1 : b₁ = u ∨ b₁ = v := (hsub b₁ ((hiff b₁).mpr (.inl rfl))).elim .inl fun h ↦
      h.elim .inr fun heq ↦ (hne heq).elim
    rcases h1 with rfl | rfl
    · exact .inl ⟨(hiff b₁).mpr (.inl rfl), fun hv ↦ ((hiff v).mp hv).elim huv.symm hvw⟩
    · exact .inr ⟨fun hu ↦ ((hiff u).mp hu).elim huv huw, (hiff b₁).mpr (.inl rfl)⟩

/-! ### 3. `FGraph k` Neighborhoods and Lemma 5 -/

private lemma ga_adj_cases : ∀ p q : Fin 6, gadgetGA.Adj p q ↔
    (p = 0 ∧ (q = 1 ∨ q = 4)) ∨ (p = 1 ∧ (q = 0 ∨ q = 2 ∨ q = 3)) ∨
    (p = 2 ∧ (q = 1 ∨ q = 5)) ∨ (p = 3 ∧ (q = 1 ∨ q = 4)) ∨
    (p = 4 ∧ (q = 0 ∨ q = 3 ∨ q = 5)) ∨ (p = 5 ∧ (q = 2 ∨ q = 4)) := by decide

private lemma fGraph_nbr_zero (k : ℕ) (r : Fin k) (y : Fin k × Fin 6) :
    (FGraph k).Adj (r, 0) y ↔ y = (r, 1) ∨ y = (r, 4) ∨ y = (fPrev k r, 2) := by
  rcases y with ⟨j, q⟩; rw [fGraph_adj, fInterDir_iff, fInterDir_iff, ga_adj_cases]
  dsimp only; fin_cases q <;> simp [Prod.ext_iff, eq_fNext_iff] <;> tauto
private lemma fGraph_nbr_one (k : ℕ) (r : Fin k) (y : Fin k × Fin 6) :
    (FGraph k).Adj (r, 1) y ↔ y = (r, 0) ∨ y = (r, 3) ∨ y = (r, 2) := by
  rcases y with ⟨j, q⟩; rw [fGraph_adj, fInterDir_iff, fInterDir_iff, ga_adj_cases]
  dsimp only; fin_cases q <;> simp [Prod.ext_iff] <;> tauto
private lemma fGraph_nbr_two (k : ℕ) (r : Fin k) (y : Fin k × Fin 6) :
    (FGraph k).Adj (r, 2) y ↔ y = (r, 1) ∨ y = (r, 5) ∨ y = (fNext k r, 0) := by
  rcases y with ⟨j, q⟩; rw [fGraph_adj, fInterDir_iff, fInterDir_iff, ga_adj_cases]
  dsimp only; fin_cases q <;> simp [Prod.ext_iff] <;> tauto
private lemma fGraph_nbr_three (k : ℕ) (r : Fin k) (y : Fin k × Fin 6) :
    (FGraph k).Adj (r, 3) y ↔ y = (r, 1) ∨ y = (r, 4) ∨ y = (fPrev k r, 5) := by
  rcases y with ⟨j, q⟩; rw [fGraph_adj, fInterDir_iff, fInterDir_iff, ga_adj_cases]
  dsimp only; fin_cases q <;> simp [Prod.ext_iff, eq_fNext_iff] <;> tauto
private lemma fGraph_nbr_four (k : ℕ) (r : Fin k) (y : Fin k × Fin 6) :
    (FGraph k).Adj (r, 4) y ↔ y = (r, 0) ∨ y = (r, 3) ∨ y = (r, 5) := by
  rcases y with ⟨j, q⟩; rw [fGraph_adj, fInterDir_iff, fInterDir_iff, ga_adj_cases]
  dsimp only; fin_cases q <;> simp [Prod.ext_iff] <;> tauto
private lemma fGraph_nbr_five (k : ℕ) (r : Fin k) (y : Fin k × Fin 6) :
    (FGraph k).Adj (r, 5) y ↔ y = (r, 2) ∨ y = (r, 4) ∨ y = (fNext k r, 3) := by
  rcases y with ⟨j, q⟩; rw [fGraph_adj, fInterDir_iff, fInterDir_iff, ga_adj_cases]
  dsimp only; fin_cases q <;> simp [Prod.ext_iff] <;> tauto

private def fShiftPow (k : ℕ) : ℕ → (FGraph k ≃g FGraph k)
  | 0 => SimpleGraph.Iso.refl
  | t + 1 => (fShiftPow k t).trans (fShiftIso k)

private lemma fShiftPow_apply (k t : ℕ) (i : Fin k) (q : Fin 6) :
    (fShiftPow k t (i, q)).1.val = (i.val + t) % k ∧ (fShiftPow k t (i, q)).2 = q := by
  induction t with
  | zero => exact ⟨(Nat.mod_eq_of_lt i.isLt).symm, rfl⟩
  | succ t ih =>
    let x := fShiftPow k t (i, q)
    have hx : fShiftPow k (t + 1) (i, q) = fShiftIso k (x.1, x.2) := rfl
    rw [hx, fShiftIso_apply]
    exact ⟨by rw [val_fNext, ih.1, Nat.mod_add_mod, Nat.add_assoc], ih.2⟩

private lemma val_fPrev_of_pos {k : ℕ} {i : Fin k} (hi : 0 < i.val) :
    (fPrev k i).val = i.val - 1 := by
  have hlt : i.val - 1 < k := by have := i.isLt; omega
  rw [val_fPrev, show i.val + k - 1 = i.val - 1 + k by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt hlt]

/-- Every simple cycle in `FGraph k` of length `< 3 * k` avoids both inter-gadget edges out of
some gadget copy `m`. -/
private lemma exists_unused_boundary_of_lt_three_mul {k : ℕ} {u₀ : Fin k × Fin 6}
    {c : (FGraph k).Walk u₀ u₀} (hc : c.IsCycle) (hlt : c.length < 3 * k) :
    ∃ m : Fin k, s((m, 2), (fNext k m, 0)) ∉ c.edges ∧ s((m, 5), (fNext k m, 3)) ∉ c.edges := by
  by_contra hall; push Not at hall
  have hlink : ∀ m : Fin k,
      s((m, 2), (fNext k m, 0)) ∈ c.edges ∨ s((m, 5), (fNext k m, 3)) ∈ c.edges := fun m ↦
    if h : s((m, 2), (fNext k m, 0)) ∈ c.edges then .inl h else .inr (hall m h)
  let S := c.support.tail.toFinset
  have hmemS : ∀ v, v ∈ S ↔ v ∈ c.support := fun v ↦
    (List.mem_toFinset).trans (cycle_mem_tail_iff hc v)
  let Sr (r : Fin k) : Finset (Fin 6) := Finset.univ.filter fun q ↦ (r, q) ∈ S
  have hcard_ge3 : ∀ r : Fin k, 3 ≤ (Sr r).card := fun r ↦ by
    have h03 : (r, 0) ∈ S ∨ (r, 3) ∈ S := by
      rcases hlink (fPrev k r) with hm | hm
      · rw [fNext_fPrev] at hm; exact .inl ((hmemS _).mpr (c.snd_mem_support_of_mem_edges hm))
      · rw [fNext_fPrev] at hm; exact .inr ((hmemS _).mpr (c.snd_mem_support_of_mem_edges hm))
    have h25 : (r, 2) ∈ S ∨ (r, 5) ∈ S :=
      (hlink r).imp (fun hm ↦ (hmemS _).mpr (c.fst_mem_support_of_mem_edges hm))
        (fun hm ↦ (hmemS _).mpr (c.fst_mem_support_of_mem_edges hm))
    have h14 : (r, 1) ∈ S ∨ (r, 4) ∈ S := by
      rcases h03 with h0 | h3
      · obtain ⟨b₁, b₂, hne, hiff⟩ := cycle_incident_edges_iff hc ((hmemS _).mp h0)
        have he1 := (hiff b₁).mpr (.inl rfl)
        have he2 := (hiff b₂).mpr (.inr rfl)
        have hb1 := (fGraph_nbr_zero k r b₁).mp (c.adj_of_mem_edges he1)
        have hb2 := (fGraph_nbr_zero k r b₂).mp (c.adj_of_mem_edges he2)
        have hmem1 : b₁ ∈ S := (hmemS _).mpr (c.snd_mem_support_of_mem_edges he1)
        have hmem2 : b₂ ∈ S := (hmemS _).mpr (c.snd_mem_support_of_mem_edges he2)
        rcases hb1 with rfl | rfl | rfl
        · exact .inl hmem1
        · exact .inr hmem1
        · rcases hb2 with rfl | rfl | rfl
          · exact .inl hmem2
          · exact .inr hmem2
          · exact (hne rfl).elim
      · obtain ⟨b₁, b₂, hne, hiff⟩ := cycle_incident_edges_iff hc ((hmemS _).mp h3)
        have he1 := (hiff b₁).mpr (.inl rfl)
        have he2 := (hiff b₂).mpr (.inr rfl)
        have hb1 := (fGraph_nbr_three k r b₁).mp (c.adj_of_mem_edges he1)
        have hb2 := (fGraph_nbr_three k r b₂).mp (c.adj_of_mem_edges he2)
        have hmem1 : b₁ ∈ S := (hmemS _).mpr (c.snd_mem_support_of_mem_edges he1)
        have hmem2 : b₂ ∈ S := (hmemS _).mpr (c.snd_mem_support_of_mem_edges he2)
        rcases hb1 with rfl | rfl | rfl
        · exact .inl hmem1
        · exact .inr hmem1
        · rcases hb2 with rfl | rfl | rfl
          · exact .inl hmem2
          · exact .inr hmem2
          · exact (hne rfl).elim
    obtain ⟨q₀, hq₀_eq, hq₀_in⟩ : ∃ q₀ : Fin 6, (q₀ = 0 ∨ q₀ = 3) ∧ q₀ ∈ Sr r :=
      h03.elim (fun h ↦ ⟨0, .inl rfl, by simp [Sr, h]⟩) (fun h ↦ ⟨3, .inr rfl, by simp [Sr, h]⟩)
    obtain ⟨q₁, hq₁_eq, hq₁_in⟩ : ∃ q₁ : Fin 6, (q₁ = 1 ∨ q₁ = 4) ∧ q₁ ∈ Sr r :=
      h14.elim (fun h ↦ ⟨1, .inl rfl, by simp [Sr, h]⟩) (fun h ↦ ⟨4, .inr rfl, by simp [Sr, h]⟩)
    obtain ⟨q₂, hq₂_eq, hq₂_in⟩ : ∃ q₂ : Fin 6, (q₂ = 2 ∨ q₂ = 5) ∧ q₂ ∈ Sr r :=
      h25.elim (fun h ↦ ⟨2, .inl rfl, by simp [Sr, h]⟩) (fun h ↦ ⟨5, .inr rfl, by simp [Sr, h]⟩)
    have hsub : ({q₀, q₁, q₂} : Finset (Fin 6)) ⊆ Sr r := fun q hq ↦ by
      simp only [mem_insert, mem_singleton] at hq
      rcases hq with rfl | rfl | rfl <;> assumption
    have hcard3 : ({q₀, q₁, q₂} : Finset (Fin 6)).card = 3 := by
      rcases hq₀_eq with rfl | rfl <;> rcases hq₁_eq with rfl | rfl <;>
        rcases hq₂_eq with rfl | rfl <;> decide
    exact hcard3 ▸ Finset.card_le_card hsub
  have hS_eq : S = Finset.univ.biUnion (fun r : Fin k ↦ (Sr r).image (r, ·)) := by
    ext ⟨r, q⟩; simp [Sr, Prod.ext_iff]
  have hS_card : S.card = ∑ r : Fin k, (Sr r).card := by
    rw [hS_eq, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun r _ ↦ Finset.card_image_of_injective _ fun _ _ h ↦ ?_
      exact (Prod.mk.inj h).2
    · intro r₁ _ r₂ _ hne
      change Disjoint _ _; rw [Finset.disjoint_left]
      intro v hv₁ hv₂; simp only [Finset.mem_image] at hv₁ hv₂
      obtain ⟨_, _, rfl⟩ := hv₁; obtain ⟨_, _, heq⟩ := hv₂
      exact hne (Prod.mk.inj heq).1.symm
  have hsum_le : ∀ s : Finset (Fin k), 3 * s.card ≤ ∑ r ∈ s, (Sr r).card := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s _ ih => rw [Finset.sum_cons, Finset.card_cons]; have := hcard_ge3 a; omega
  have hsum : 3 * k ≤ S.card := by
    rw [hS_card]; simpa [Finset.card_univ, Fintype.card_fin] using hsum_le Finset.univ
  rw [cycle_card_tail_toFinset hc] at hsum; omega

/-- Every simple cycle in `FGraph k` (`k ≥ 2`) avoiding the wrap-around boundary `(k - 1) ↔ 0` has
length `4` or length congruent to `2` modulo `3`. -/
private lemma eq_four_or_mod_three_of_no_wrap {k : ℕ} (hk : 2 ≤ k) {u₀ : Fin k × Fin 6}
    {c : (FGraph k).Walk u₀ u₀} (hc : c.IsCycle)
    (hnoTop : s((⟨k - 1, by omega⟩, 2), (⟨0, by omega⟩, 0)) ∉ c.edges)
    (hnoBot : s((⟨k - 1, by omega⟩, 5), (⟨0, by omega⟩, 3)) ∉ c.edges) :
    c.length = 4 ∨ c.length % 3 = 2 := by
  let S := c.support.tail.toFinset
  let Ec (x y : Fin k × Fin 6) : Prop := s(x, y) ∈ c.edges
  have hEc_symm : ∀ {x y}, Ec x y ↔ Ec y x := fun {x y} ↦ by simp only [Ec, Sym2.eq_swap]
  have hmemS : ∀ v, v ∈ S ↔ v ∈ c.support := fun v ↦
    (List.mem_toFinset).trans (cycle_mem_tail_iff hc v)
  have hEc_mem : ∀ {x y}, Ec x y → (FGraph k).Adj x y ∧ x ∈ S ∧ y ∈ S := fun h ↦
    ⟨c.adj_of_mem_edges h, (hmemS _).mpr (c.fst_mem_support_of_mem_edges h),
      (hmemS _).mpr (c.snd_mem_support_of_mem_edges h)⟩
  have hdeg2 : ∀ {x}, x ∈ S → ∃ b₁ b₂, b₁ ≠ b₂ ∧ ∀ y, Ec x y ↔ y = b₁ ∨ y = b₂ :=
    fun hx ↦ cycle_incident_edges_iff hc ((hmemS _).mp hx)
  have hno_inter_wrap : ∀ {u v : Fin k × Fin 6}, fInterDir k u v → Ec u v →
      v.1.val = u.1.val + 1 := by
    rintro ⟨r₁, q₁⟩ ⟨r₂, q₂⟩ hdir hec
    rw [fInterDir_iff] at hdir; dsimp only at hdir
    by_cases hlast : r₁.val = k - 1
    · have hr₁ : r₁ = ⟨k - 1, by omega⟩ := Fin.ext hlast
      have hr₂ : r₂ = ⟨0, by omega⟩ := Fin.ext <| by
        change r₂.val = 0
        rw [hdir.1, val_fNext, hlast, Nat.sub_add_cancel (by omega), Nat.mod_self]
      rcases hdir.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (hnoTop (hr₁ ▸ hr₂ ▸ hec)).elim
      · exact (hnoBot (hr₁ ▸ hr₂ ▸ hec)).elim
    · rw [hdir.1, val_fNext, Nat.mod_eq_of_lt (by have := r₁.isLt; omega)]
  have hpair_iff : ∀ (r : Fin k) (hr : r.val + 1 < k),
      Ec (r, 2) (⟨r.val + 1, hr⟩, 0) ↔ Ec (r, 5) (⟨r.val + 1, hr⟩, 3) := by
    intro r hr
    let r' : Fin k := ⟨r.val + 1, hr⟩
    let P : Fin k × Fin 6 → Bool := fun v ↦ decide (v.1.val ≤ r.val)
    let e₁ : Sym2 (Fin k × Fin 6) := s((r, 2), (r', 0))
    let e₂ : Sym2 (Fin k × Fin 6) := s((r, 5), (r', 3))
    have hne12 : e₁ ≠ e₂ := by simp [e₁, e₂]
    have hcross_step : ∀ {x y : Fin k × Fin 6}, (FGraph k).Adj x y → s(x, y) ∈ c.edges →
        ((P x != P y) = true ↔ (s(x, y) = e₁ ∨ s(x, y) = e₂)) := by
      intro x y hadj hmem
      refine ⟨fun hneP ↦ ?_, fun hor ↦ ?_⟩
      · rcases (fGraph_adj k x y).mp hadj with ⟨hfst, _⟩ | hd | hd
        · simp [P, hfst] at hneP
        · have hv := hno_inter_wrap hd hmem
          have hxle : x.1.val = r.val := by simp [P] at hneP; omega
          have hxr : x.1 = r := Fin.ext hxle
          have hyr : y.1 = r' := Fin.ext (by change y.1.val = r.val + 1; omega)
          rcases ((fInterDir_iff k x y).mp hd).2 with ⟨hx2, hy2⟩ | ⟨hx2, hy2⟩
          · exact .inl (by rw [show x = (r, 2) from Prod.ext hxr hx2,
              show y = (r', 0) from Prod.ext hyr hy2])
          · exact .inr (by rw [show x = (r, 5) from Prod.ext hxr hx2,
              show y = (r', 3) from Prod.ext hyr hy2])
        · have hv := hno_inter_wrap hd (hEc_symm.mp hmem)
          have hyle : y.1.val = r.val := by simp [P] at hneP; omega
          have hyr : y.1 = r := Fin.ext hyle
          have hxr : x.1 = r' := Fin.ext (by change x.1.val = r.val + 1; omega)
          rcases ((fInterDir_iff k y x).mp hd).2 with ⟨hy2, hx2⟩ | ⟨hy2, hx2⟩
          · exact .inl (by rw [show x = (r', 0) from Prod.ext hxr hx2,
              show y = (r, 2) from Prod.ext hyr hy2, Sym2.eq_swap])
          · exact .inr (by rw [show x = (r', 3) from Prod.ext hxr hx2,
              show y = (r, 5) from Prod.ext hyr hy2, Sym2.eq_swap])
      · rcases hor with h | h <;> rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp [P, r', Fin.lt_def]
    have hmod := walkCross_mod_two P c
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hmod
    rw [walkCross_eq_countP P e₁ e₂ c hcross_step, countP_pair_of_nodup hne12 hc.edges_nodup]
      at hmod
    change e₁ ∈ c.edges ↔ e₂ ∈ c.edges
    by_cases h1 : e₁ ∈ c.edges <;> by_cases h2 : e₂ ∈ c.edges <;> simp_all
  let copies : Finset (Fin k) := S.image Prod.fst
  have hS_ne : S.Nonempty := ⟨u₀, (hmemS u₀).mpr (Walk.start_mem_support c)⟩
  have hc_ne : copies.Nonempty := hS_ne.image Prod.fst
  let iMin : Fin k := copies.min' hc_ne
  let jMax : Fin k := copies.max' hc_ne
  have hi_le_j : iMin ≤ jMax := copies.min'_le _ (copies.max'_mem hc_ne)
  obtain ⟨uMin, huMinS, huMin1⟩ := Finset.mem_image.mp (copies.min'_mem hc_ne)
  obtain ⟨uMax, huMaxS, huMax1⟩ := Finset.mem_image.mp (copies.max'_mem hc_ne)
  have hrange : ∀ {v}, v ∈ S → iMin ≤ v.1 ∧ v.1 ≤ jMax := fun hv ↦
    ⟨copies.min'_le _ (Finset.mem_image_of_mem _ hv),
      copies.le_max' _ (Finset.mem_image_of_mem _ hv)⟩
  let Sr (r : Fin k) : Finset (Fin 6) := Finset.univ.filter fun q ↦ (r, q) ∈ S
  have hS_card : S.card = ∑ r : Fin k, (Sr r).card := by
    have hS_eq : S = Finset.univ.biUnion (fun r : Fin k ↦ (Sr r).image (r, ·)) := by
      ext ⟨r, q⟩; simp [Sr, Prod.ext_iff]
    rw [hS_eq, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun r _ ↦ Finset.card_image_of_injective _ fun _ _ h ↦ ?_
      exact (Prod.mk.inj h).2
    · intro r₁ _ r₂ _ hne
      change Disjoint _ _; rw [Finset.disjoint_left]
      intro v hv₁ hv₂; simp only [Finset.mem_image] at hv₁ hv₂
      obtain ⟨_, _, rfl⟩ := hv₁; obtain ⟨_, _, heq⟩ := hv₂
      exact hne (Prod.mk.inj heq).1.symm
  have hSr_empty_of_out : ∀ r : Fin k, (r < iMin ∨ jMax < r) → Sr r = ∅ := fun r hout ↦ by
    ext q; simp only [Sr, mem_filter, mem_univ, true_and, notMem_empty, iff_false]
    intro hmem; have ⟨h1, h2⟩ := hrange hmem
    rcases hout with hlt | hgt <;> [exact not_le_of_gt hlt h1; exact not_le_of_gt hgt h2]
  have hno_left_i : ¬ Ec (fPrev k iMin, 2) (iMin, 0) ∧ ¬ Ec (fPrev k iMin, 5) (iMin, 3) := by
    by_cases h0 : iMin.val = 0
    · have hi0 : iMin = ⟨0, by omega⟩ := Fin.ext h0
      have hprev : fPrev k iMin = ⟨k - 1, by omega⟩ := Fin.ext <| by
        rw [val_fPrev, h0]; simp [Nat.mod_eq_of_lt (by omega : k - 1 < k)]
      rw [hprev, hi0]; exact ⟨hnoTop, hnoBot⟩
    · have hlt : fPrev k iMin < iMin := by
        rw [Fin.lt_def, val_fPrev_of_pos (Nat.pos_of_ne_zero h0)]; omega
      exact ⟨fun h ↦ not_le_of_gt hlt (hrange (hEc_mem h).2.1).1,
        fun h ↦ not_le_of_gt hlt (hrange (hEc_mem h).2.1).1⟩
  have hno_right_j : ¬ Ec (jMax, 2) (fNext k jMax, 0) ∧ ¬ Ec (jMax, 5) (fNext k jMax, 3) := by
    by_cases hlast : jMax.val = k - 1
    · have hj : jMax = ⟨k - 1, by omega⟩ := Fin.ext hlast
      have hnext : fNext k jMax = ⟨0, by omega⟩ := Fin.ext <| by
        rw [val_fNext, hlast, Nat.sub_add_cancel (by omega), Nat.mod_self]
      rw [hnext, hj]; exact ⟨hnoTop, hnoBot⟩
    · have hgt : jMax < fNext k jMax := by
        rw [Fin.lt_def, val_fNext, Nat.mod_eq_of_lt (by have := jMax.isLt; omega)]; omega
      exact ⟨fun h ↦ not_le_of_gt hgt (hrange (hEc_mem h).2.2).2,
        fun h ↦ not_le_of_gt hgt (hrange (hEc_mem h).2.2).2⟩
  have hboth_between : ∀ r : Fin k, iMin ≤ r → r < jMax →
      Ec (r, 2) (fNext k r, 0) ∧ Ec (r, 5) (fNext k r, 3) := by
    intro r hir hrj
    have hr_lt : r.val + 1 < k := by have := jMax.isLt; rw [Fin.lt_def] at hrj; omega
    have hfnext : fNext k r = ⟨r.val + 1, hr_lt⟩ :=
      Fin.ext (by rw [val_fNext, Nat.mod_eq_of_lt hr_lt])
    rw [hfnext]
    obtain ⟨x, y, hxle, hygt, hxy⟩ := cycle_cut_edge (fun v : Fin k × Fin 6 ↦ v.1.val ≤ r.val)
      ((hmemS _).mp huMinS) ((hmemS _).mp huMaxS)
      (by rw [huMin1]; exact Fin.le_def.mp hir)
      (by rw [huMax1]; exact not_le_of_gt (Fin.lt_def.mp hrj))
    have hadj := c.adj_of_mem_edges hxy
    have hit : Ec (r, 2) (⟨r.val + 1, hr_lt⟩, 0) ∨ Ec (r, 5) (⟨r.val + 1, hr_lt⟩, 3) := by
      rcases (fGraph_adj k x y).mp hadj with ⟨hfst, _⟩ | hd | hd
      · exact (hygt (hfst ▸ hxle)).elim
      · have hv := hno_inter_wrap hd hxy
        have hxr : x.1 = r := Fin.ext (by omega)
        have hyr : y.1 = ⟨r.val + 1, hr_lt⟩ := Fin.ext (by change y.1.val = r.val + 1; omega)
        rcases ((fInterDir_iff k x y).mp hd).2 with ⟨hx2, hy2⟩ | ⟨hx2, hy2⟩
        · exact .inl (by rwa [← show x = (r, 2) from Prod.ext hxr hx2,
            ← show y = (⟨r.val + 1, hr_lt⟩, 0) from Prod.ext hyr hy2])
        · exact .inr (by rwa [← show x = (r, 5) from Prod.ext hxr hx2,
            ← show y = (⟨r.val + 1, hr_lt⟩, 3) from Prod.ext hyr hy2])
      · have hv := hno_inter_wrap hd (hEc_symm.mp hxy); omega
    have hiff := hpair_iff r hr_lt
    exact hit.elim (fun h ↦ ⟨h, hiff.mp h⟩) (fun h ↦ ⟨hiff.mpr h, h⟩)
  have hprev_ne : ∀ r : Fin k, fPrev k r ≠ r := fun r h ↦
    fNext_ne_self hk r (by simpa using (congrArg (fNext k) h).symm)
  have hOleft : ∀ r : Fin k, ¬ Ec (fPrev k r, 2) (r, 0) → ¬ Ec (fPrev k r, 5) (r, 3) →
      ((r, 0) ∈ S → Ec (r, 0) (r, 1) ∧ Ec (r, 0) (r, 4)) ∧
        ((r, 3) ∈ S → Ec (r, 3) (r, 1) ∧ Ec (r, 3) (r, 4)) := fun r hn0 hn3 ↦
    ⟨fun h0 ↦ deg2_both_of_not_third (hdeg2 h0)
      (fun y hy ↦ (fGraph_nbr_zero k r y).mp (hEc_mem hy).1) (fun h ↦ hn0 (hEc_symm.mp h)),
     fun h3 ↦ deg2_both_of_not_third (hdeg2 h3)
      (fun y hy ↦ (fGraph_nbr_three k r y).mp (hEc_mem hy).1) (fun h ↦ hn3 (hEc_symm.mp h))⟩
  have hOright : ∀ r : Fin k, ¬ Ec (r, 2) (fNext k r, 0) → ¬ Ec (r, 5) (fNext k r, 3) →
      ((r, 2) ∈ S → Ec (r, 2) (r, 1) ∧ Ec (r, 2) (r, 5)) ∧
        ((r, 5) ∈ S → Ec (r, 5) (r, 2) ∧ Ec (r, 5) (r, 4)) := fun r hn2 hn5 ↦
    ⟨fun h2 ↦ deg2_both_of_not_third (hdeg2 h2)
      (fun y hy ↦ (fGraph_nbr_two k r y).mp (hEc_mem hy).1) hn2,
     fun h5 ↦ deg2_both_of_not_third (hdeg2 h5)
      (fun y hy ↦ (fGraph_nbr_five k r y).mp (hEc_mem hy).1) hn5⟩
  have htail5 : ∀ r : Fin k, ¬ Ec (fPrev k r, 2) (r, 0) → ¬ Ec (fPrev k r, 5) (r, 3) →
      Ec (r, 2) (r, 1) → Ec (r, 5) (r, 4) → (Sr r).card = 5 := by
    intro r hn0 hn3 he21 he54
    obtain ⟨hl0, hl3⟩ := hOleft r hn0 hn3
    have h1S : (r, 1) ∈ S := (hEc_mem he21).2.2
    have hxor1 := deg2_xor_of_third (hdeg2 h1S)
      (fun y hy ↦ (fGraph_nbr_one k r y).mp (hEc_mem hy).1)
      (by simp) (by simp) (by simp) (hEc_symm.mp he21)
    rcases hxor1 with ⟨he10, hne13⟩ | ⟨hne10, he13⟩
    · have h3not : (r, 3) ∉ S := fun h3 ↦ hne13 (hEc_symm.mp (hl3 h3).1)
      have heq : Sr r = {0, 1, 2, 4, 5} := by
        ext q; fin_cases q <;> simp [Sr, (hEc_mem he10).2.2, h1S, (hEc_mem he21).2.1,
          h3not, (hEc_mem he54).2.2, (hEc_mem he54).2.1]
      rw [heq]; decide
    · have h0not : (r, 0) ∉ S := fun h0 ↦ hne10 (hEc_symm.mp (hl0 h0).1)
      have heq : Sr r = {1, 2, 3, 4, 5} := by
        ext q; fin_cases q <;> simp [Sr, h0not, h1S, (hEc_mem he21).2.1,
          (hEc_mem he13).2.2, (hEc_mem he54).2.2, (hEc_mem he54).2.1]
      rw [heq]; decide
  rw [← cycle_card_tail_toFinset hc]; change S.card = 4 ∨ S.card % 3 = 2
  rcases lt_or_eq_of_le hi_le_j with hij | hij_eq
  · right
    have hi_card : (Sr iMin).card = 2 ∨ (Sr iMin).card = 5 := by
      obtain ⟨hr2, hr5⟩ := hboth_between iMin le_rfl hij
      have h2S : (iMin, 2) ∈ S := (hEc_mem hr2).2.1
      have h5S : (iMin, 5) ∈ S := (hEc_mem hr5).2.1
      have hnext_ne := (fNext_ne_self hk iMin).symm
      have hxor2 := deg2_xor_of_third (hdeg2 h2S)
        (fun y hy ↦ (fGraph_nbr_two k iMin y).mp (hEc_mem hy).1)
        (by simp) (by simp [hnext_ne]) (by simp [hnext_ne]) hr2
      have hxor5 := deg2_xor_of_third (hdeg2 h5S)
        (fun y hy ↦ (fGraph_nbr_five k iMin y).mp (hEc_mem hy).1)
        (by simp) (by simp [hnext_ne]) (by simp [hnext_ne]) hr5
      rcases hxor2 with ⟨he21, hne25⟩ | ⟨hne21, he25⟩
      · have he54 : Ec (iMin, 5) (iMin, 4) :=
          hxor5.elim (fun ⟨h, _⟩ ↦ (hne25 (hEc_symm.mp h)).elim) (·.2)
        exact .inr (htail5 iMin hno_left_i.1 hno_left_i.2 he21 he54)
      · have hne54 : ¬ Ec (iMin, 5) (iMin, 4) :=
          hxor5.elim (·.2) (fun ⟨h, _⟩ ↦ (h (hEc_symm.mp he25)).elim)
        left
        let A (v : Fin k × Fin 6) : Prop := v.1 = iMin ∧ (v.2 = 0 ∨ v.2 = 1 ∨ v.2 = 3 ∨ v.2 = 4)
        have hnoA : ∀ q : Fin 6, q = 0 ∨ q = 1 ∨ q = 3 ∨ q = 4 → (iMin, q) ∉ S := by
          intro q hq hqS
          obtain ⟨x, y, hxA, hyA, hxy⟩ := cycle_cut_edge A ((hmemS _).mp hqS) ((hmemS _).mp h2S)
            ⟨rfl, hq⟩ (by simp [A])
          rcases hxA with ⟨hx1, hx2⟩
          have hx_eq : x = (iMin, x.2) := Prod.ext hx1 rfl
          have hec : Ec (iMin, x.2) y := hx_eq ▸ hxy
          have hadj : (FGraph k).Adj (iMin, x.2) y := (hEc_mem hec).1
          rcases hx2 with hx0 | hx0 | hx0 | hx0 <;> rw [hx0] at hadj hec
          · rcases (fGraph_nbr_zero k iMin y).mp hadj with rfl | rfl | rfl
            · exact hyA ⟨rfl, by simp⟩
            · exact hyA ⟨rfl, by simp⟩
            · exact hno_left_i.1 (hEc_symm.mp hec)
          · rcases (fGraph_nbr_one k iMin y).mp hadj with rfl | rfl | rfl
            · exact hyA ⟨rfl, by simp⟩
            · exact hyA ⟨rfl, by simp⟩
            · exact hne21 (hEc_symm.mp hec)
          · rcases (fGraph_nbr_three k iMin y).mp hadj with rfl | rfl | rfl
            · exact hyA ⟨rfl, by simp⟩
            · exact hyA ⟨rfl, by simp⟩
            · exact hno_left_i.2 (hEc_symm.mp hec)
          · rcases (fGraph_nbr_four k iMin y).mp hadj with rfl | rfl | rfl
            · exact hyA ⟨rfl, by simp⟩
            · exact hyA ⟨rfl, by simp⟩
            · exact hne54 (hEc_symm.mp hec)
        have heq : Sr iMin = {2, 5} := by
          ext q; fin_cases q <;> simp [Sr, h2S, h5S, hnoA 0 (by simp), hnoA 1 (by simp),
            hnoA 3 (by simp), hnoA 4 (by simp)]
        rw [heq]; decide
    have hdvd_other : ∀ r ∈ Finset.univ.erase iMin, 3 ∣ (Sr r).card := by
      intro r hr_er
      have hne_ri : r ≠ iMin := (Finset.mem_erase.mp hr_er).1
      rcases lt_trichotomy r iMin with hlt_i | rfl | hgt_i
      · rw [hSr_empty_of_out r (.inl hlt_i)]; simp
      · exact (hne_ri rfl).elim
      · rcases lt_trichotomy r jMax with hlt_j | hr_eq_j | hgt_j
        · -- `iMin < r < jMax`: `Sr r = univ` (card 6)
          have hr_pos : 0 < r.val := Nat.pos_of_ne_zero fun h0 ↦
            not_lt_of_ge (Nat.zero_le _) (h0 ▸ Fin.lt_def.mp hgt_i)
          have hr_prev_lt : fPrev k r < r := by
            rw [Fin.lt_def, val_fPrev_of_pos hr_pos]; omega
          have hi_le_prev : iMin ≤ fPrev k r := by
            rw [Fin.le_def, val_fPrev_of_pos hr_pos]; have := Fin.lt_def.mp hgt_i; omega
          obtain ⟨hl2, hl5⟩ := hboth_between (fPrev k r) hi_le_prev (hr_prev_lt.trans hlt_j)
          rw [fNext_fPrev] at hl2 hl5
          obtain ⟨hr2, hr5⟩ := hboth_between r hgt_i.le hlt_j
          have h0S : (r, 0) ∈ S := (hEc_mem hl2).2.2
          have h3S : (r, 3) ∈ S := (hEc_mem hl5).2.2
          have h2S : (r, 2) ∈ S := (hEc_mem hr2).2.1
          have h5S : (r, 5) ∈ S := (hEc_mem hr5).2.1
          have hp_ne := (hprev_ne r).symm
          have hxor0 := deg2_xor_of_third (hdeg2 h0S)
            (fun y hy ↦ (fGraph_nbr_zero k r y).mp (hEc_mem hy).1)
            (by simp) (by simp [hp_ne]) (by simp [hp_ne]) (hEc_symm.mp hl2)
          have hxor3 := deg2_xor_of_third (hdeg2 h3S)
            (fun y hy ↦ (fGraph_nbr_three k r y).mp (hEc_mem hy).1)
            (by simp) (by simp [hp_ne]) (by simp [hp_ne]) (hEc_symm.mp hl5)
          have hcross_r : Ec (r, 1) (r, 2) ∨ Ec (r, 4) (r, 5) := by
            by_contra hnone; push Not at hnone
            let B (v : Fin k × Fin 6) : Prop :=
              v.1.val < r.val ∨ (v.1 = r ∧ (v.2 = 0 ∨ v.2 = 1 ∨ v.2 = 3 ∨ v.2 = 4))
            obtain ⟨x, y, hxB, hyB, hxy⟩ := cycle_cut_edge B ((hmemS _).mp h0S) ((hmemS _).mp h2S)
              (.inr ⟨rfl, .inl rfl⟩) (by simp [B])
            have hadj := c.adj_of_mem_edges hxy
            rcases (fGraph_adj k x y).mp hadj with ⟨hfst, hga⟩ | hd | hd
            · rcases x with ⟨x₁, x₂⟩; rcases y with ⟨y₁, y₂⟩
              dsimp only at hfst hga
              subst hfst
              rcases hxB with hxlt | ⟨hx1, hx2⟩
              · exact hyB (.inl hxlt)
              · dsimp only at hx1 hx2; subst x₁
                rcases hx2 with rfl | rfl | rfl | rfl <;> fin_cases y₂ <;>
                  dsimp only at hga hyB hxy
                all_goals try exact absurd hga (by decide)
                all_goals try (refine hyB (.inr ⟨rfl, ?_⟩); simp; done)
                · exact hnone.1 hxy
                · exact hnone.2 hxy
            · have hv := hno_inter_wrap hd hxy
              rcases hxB with hxlt | ⟨_, hx2⟩
              · rcases Nat.lt_or_eq_of_le (show y.1.val ≤ r.val by omega) with hylt | hyeq
                · exact hyB (.inl hylt)
                · rcases ((fInterDir_iff k x y).mp hd).2 with ⟨_, hy2⟩ | ⟨_, hy2⟩ <;>
                    exact hyB (.inr ⟨Fin.ext hyeq, by simp [hy2]⟩)
              · rcases ((fInterDir_iff k x y).mp hd).2 with ⟨hx2', _⟩ | ⟨hx2', _⟩ <;>
                  simp [hx2'] at hx2
            · have hv := hno_inter_wrap hd (hEc_symm.mp hxy)
              have hle : x.1.val ≤ r.val := hxB.elim Nat.le_of_lt fun h ↦ by simp [h.1]
              exact hyB (.inl (by omega))
          have h14S : (r, 1) ∈ S ∧ (r, 4) ∈ S := by
            by_contra hnot14
            by_cases h1S : (r, 1) ∈ S
            · have h4not : (r, 4) ∉ S := fun h4 ↦ hnot14 ⟨h1S, h4⟩
              have he01 : Ec (r, 0) (r, 1) :=
                hxor0.elim (·.1) fun ⟨_, h⟩ ↦ (h4not (hEc_mem h).2.2).elim
              have he31 : Ec (r, 3) (r, 1) :=
                hxor3.elim (·.1) fun ⟨_, h⟩ ↦ (h4not (hEc_mem h).2.2).elim
              have hne12 : ¬ Ec (r, 1) (r, 2) := fun he12 ↦
                (deg2_xor_of_third (hdeg2 h1S)
                  (fun y hy ↦ (fGraph_nbr_one k r y).mp (hEc_mem hy).1)
                  (by simp) (by simp) (by simp) he12).elim
                  (fun ⟨_, hn⟩ ↦ hn (hEc_symm.mp he31)) (fun ⟨hn, _⟩ ↦ hn (hEc_symm.mp he01))
              exact hcross_r.elim hne12 fun he45 ↦ h4not (hEc_mem he45).2.1
            · have he04 : Ec (r, 0) (r, 4) :=
                hxor0.elim (fun ⟨h, _⟩ ↦ (h1S (hEc_mem h).2.2).elim) (·.2)
              have he34 : Ec (r, 3) (r, 4) :=
                hxor3.elim (fun ⟨h, _⟩ ↦ (h1S (hEc_mem h).2.2).elim) (·.2)
              have h4S : (r, 4) ∈ S := (hEc_mem he04).2.2
              have hne45 : ¬ Ec (r, 4) (r, 5) := fun he45 ↦
                (deg2_xor_of_third (hdeg2 h4S)
                  (fun y hy ↦ (fGraph_nbr_four k r y).mp (hEc_mem hy).1)
                  (by simp) (by simp) (by simp) he45).elim
                  (fun ⟨_, hn⟩ ↦ hn (hEc_symm.mp he34)) (fun ⟨hn, _⟩ ↦ hn (hEc_symm.mp he04))
              exact hcross_r.elim (fun he12 ↦ h1S (hEc_mem he12).2.1) hne45
          have heq : Sr r = Finset.univ := by
            ext q; fin_cases q <;> simp [Sr, h0S, h14S.1, h2S, h3S, h14S.2, h5S]
          rw [heq]; decide
        · -- `r = jMax > iMin`: `(Sr jMax).card ∈ {3, 6}`
          have hj_pos : 0 < r.val := Nat.pos_of_ne_zero fun h0 ↦
            not_lt_of_ge (Nat.zero_le _) (h0 ▸ Fin.lt_def.mp hgt_i)
          have hprev_lt : fPrev k r < r := by
            rw [Fin.lt_def, val_fPrev_of_pos hj_pos]; omega
          have hi_le_prev : iMin ≤ fPrev k r := by
            rw [Fin.le_def, val_fPrev_of_pos hj_pos]; have := Fin.lt_def.mp hgt_i; omega
          obtain ⟨hl2, hl5⟩ := hboth_between (fPrev k r) hi_le_prev (hr_eq_j ▸ hprev_lt)
          rw [fNext_fPrev] at hl2 hl5
          have h0S : (r, 0) ∈ S := (hEc_mem hl2).2.2
          have h3S : (r, 3) ∈ S := (hEc_mem hl5).2.2
          obtain ⟨hor2, hor5⟩ := hOright r (hr_eq_j ▸ hno_right_j.1) (hr_eq_j ▸ hno_right_j.2)
          by_cases h25 : (r, 2) ∈ S ∨ (r, 5) ∈ S
          · have h2S : (r, 2) ∈ S := h25.elim id fun h5 ↦ (hEc_mem (hor5 h5).1).2.2
            have h5S : (r, 5) ∈ S := (hEc_mem (hor2 h2S).2).2.2
            have h1S : (r, 1) ∈ S := (hEc_mem (hor2 h2S).1).2.2
            have h4S : (r, 4) ∈ S := (hEc_mem (hor5 h5S).2).2.2
            have heq : Sr r = Finset.univ := by
              ext q; fin_cases q <;> simp [Sr, h0S, h1S, h2S, h3S, h4S, h5S]
            rw [heq]; decide
          · push Not at h25
            have hp_ne := (hprev_ne r).symm
            have hxor0 := deg2_xor_of_third (hdeg2 h0S)
              (fun y hy ↦ (fGraph_nbr_zero k r y).mp (hEc_mem hy).1)
              (by simp) (by simp [hp_ne]) (by simp [hp_ne]) (hEc_symm.mp hl2)
            rcases hxor0 with ⟨he01, hne04⟩ | ⟨hne01, he04⟩
            · have h4not : (r, 4) ∉ S := fun h4 ↦ hne04 (hEc_symm.mp (deg2_both_of_not_third
                (hdeg2 h4) (fun y hy ↦ (fGraph_nbr_four k r y).mp (hEc_mem hy).1)
                (fun h ↦ h25.2 (hEc_mem h).2.2)).1)
              have heq : Sr r = {0, 1, 3} := by
                ext q
                fin_cases q <;> simp [Sr, h0S, (hEc_mem he01).2.2, h25.1, h3S, h4not, h25.2]
              rw [heq]; decide
            · have h1not : (r, 1) ∉ S := fun h1 ↦ hne01 (hEc_symm.mp (deg2_both_of_not_third
                (hdeg2 h1) (fun y hy ↦ (fGraph_nbr_one k r y).mp (hEc_mem hy).1)
                (fun h ↦ h25.1 (hEc_mem h).2.2)).1)
              have heq : Sr r = {0, 3, 4} := by
                ext q
                fin_cases q <;> simp [Sr, h0S, h1not, h25.1, h3S, (hEc_mem he04).2.2, h25.2]
              rw [heq]; decide
        · rw [hSr_empty_of_out r (.inr hgt_j)]; simp
    have hdvd_sum : ∀ s : Finset (Fin k), (∀ r ∈ s, 3 ∣ (Sr r).card) →
        3 ∣ ∑ r ∈ s, (Sr r).card := fun s hs ↦ by
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s _ ih =>
        rw [Finset.sum_cons]
        exact Nat.dvd_add (hs a (by simp)) (ih fun r hr ↦ hs r (by simp [hr]))
    obtain ⟨t, ht⟩ := hdvd_sum _ hdvd_other
    rw [hS_card, ← Finset.add_sum_erase _ _ (Finset.mem_univ iMin), ht]
    rcases hi_card with h2 | h5 <;> omega
  · -- `iMin = jMax`: single-copy cycle (`4` or `5`)
    have hsum_single : S.card = (Sr iMin).card := by
      rw [hS_card, ← Finset.add_sum_erase _ _ (Finset.mem_univ iMin)]
      have h0 : ∑ r ∈ Finset.univ.erase iMin, (Sr r).card = 0 :=
        Finset.sum_eq_zero fun r hr ↦ by
          have hne := (Finset.mem_erase.mp hr).1
          rcases lt_trichotomy r iMin with hlt | rfl | hgt
          · rw [hSr_empty_of_out r (.inl hlt)]; rfl
          · exact (hne rfl).elim
          · rw [hSr_empty_of_out r (.inr (hij_eq ▸ hgt))]; rfl
      omega
    rw [hsum_single]
    obtain ⟨hor2, hor5⟩ := hOright iMin (hij_eq ▸ hno_right_j.1) (hij_eq ▸ hno_right_j.2)
    obtain ⟨hol0, hol3⟩ := hOleft iMin hno_left_i.1 hno_left_i.2
    by_cases h25 : (iMin, 2) ∈ S ∨ (iMin, 5) ∈ S
    · have h2S : (iMin, 2) ∈ S := h25.elim id fun h5 ↦ (hEc_mem (hor5 h5).1).2.2
      have h5S : (iMin, 5) ∈ S := (hEc_mem (hor2 h2S).2).2.2
      have h5 := htail5 iMin hno_left_i.1 hno_left_i.2 (hor2 h2S).1 (hor5 h5S).2
      exact .inr (by omega)
    · push Not at h25
      have hexq : (iMin, 1) ∈ S := by
        obtain ⟨uMin₁, q₂⟩ := uMin
        change uMin₁ = iMin at huMin1
        subst uMin₁
        have hq : (iMin, q₂) ∈ S := huMinS
        fin_cases q₂
        · exact (hEc_mem (hol0 hq).1).2.2
        · exact hq
        · exact (h25.1 hq).elim
        · exact (hEc_mem (hol3 hq).1).2.2
        · have h40 := (deg2_both_of_not_third (hdeg2 hq)
            (fun y hy ↦ (fGraph_nbr_four k iMin y).mp (hEc_mem hy).1)
            (fun h ↦ h25.2 (hEc_mem h).2.2)).1
          exact (hEc_mem (hol0 (hEc_mem h40).2.2).1).2.2
        · exact (h25.2 hq).elim
      have h103 := deg2_both_of_not_third (hdeg2 hexq)
        (fun y hy ↦ (fGraph_nbr_one k iMin y).mp (hEc_mem hy).1) (fun h ↦ h25.1 (hEc_mem h).2.2)
      have h0S : (iMin, 0) ∈ S := (hEc_mem h103.1).2.2
      have h3S : (iMin, 3) ∈ S := (hEc_mem h103.2).2.2
      have h4S : (iMin, 4) ∈ S := (hEc_mem (hol0 h0S).2).2.2
      have heq : Sr iMin = {0, 1, 3, 4} := by
        ext q; fin_cases q <;> simp [Sr, h0S, hexq, h25.1, h3S, h4S, h25.2]
      left; rw [heq]; decide

/-- Every cycle length `ℓ < 3 * k` in `(FGraph k).cycleSpectrum` (`k ≥ 2`) equals `4` or satisfies
`ℓ % 3 = 2`. -/
theorem eq_four_or_mod_three_eq_two_of_lt_three_mul {k ℓ : ℕ} (hk : 2 ≤ k)
    (hmem : ℓ ∈ (FGraph k).cycleSpectrum) (hlt : ℓ < 3 * k) :
    ℓ = 4 ∨ ℓ % 3 = 2 := by
  obtain ⟨u₀, c, hc, rfl⟩ := SimpleGraph.mem_cycleSpectrum_iff.mp hmem
  obtain ⟨m, hmTop, hmBot⟩ := exists_unused_boundary_of_lt_three_mul hc hlt
  let t := k - 1 - m.val
  let φ := fShiftPow k t
  have hφ_m : ∀ q, φ (m, q) = (⟨k - 1, by omega⟩, q) := fun q ↦ by
    obtain ⟨h1, h2⟩ := fShiftPow_apply k t m q
    have hm_le : m.val < k := m.isLt
    exact Prod.ext (Fin.ext (by rw [h1, show m.val + t = k - 1 by omega,
      Nat.mod_eq_of_lt (by omega)])) h2
  have hφ_next : ∀ q, φ (fNext k m, q) = (⟨0, by omega⟩, q) := fun q ↦ by
    obtain ⟨h1, h2⟩ := fShiftPow_apply k t (fNext k m) q
    have hm_lt : m.val < k := m.isLt
    exact Prod.ext (Fin.ext (by rw [h1, val_fNext, Nat.mod_add_mod,
      show m.val + 1 + t = k by omega, Nat.mod_self])) h2
  let c' := c.map φ.toHom
  have hc' : c'.IsCycle := hc.map φ.injective
  have hinj : Function.Injective φ.toHom := φ.injective
  have hnoTop : s((⟨k - 1, by omega⟩, 2), (⟨0, by omega⟩, 0)) ∉ c'.edges := by
    rw [← hφ_m 2, ← hφ_next 0]
    change Sym2.map φ.toHom s((m, 2), (fNext k m, 0)) ∉ (c.map φ.toHom).edges
    rw [Walk.edges_map, List.mem_map_of_injective (Sym2.map.injective hinj)]
    exact hmTop
  have hnoBot : s((⟨k - 1, by omega⟩, 5), (⟨0, by omega⟩, 3)) ∉ c'.edges := by
    rw [← hφ_m 5, ← hφ_next 3]
    change Sym2.map φ.toHom s((m, 5), (fNext k m, 3)) ∉ (c.map φ.toHom).edges
    rw [Walk.edges_map, List.mem_map_of_injective (Sym2.map.injective hinj)]
    exact hmBot
  simpa only [c', Walk.length_map] using eq_four_or_mod_three_of_no_wrap hk hc' hnoTop hnoBot

/-- For `2 ≤ k` and `1 ≤ ℓ ≤ k - 1`, `FGraph k` has no cycle of length `3 * ℓ`. -/
theorem not_mem_cycleSpectrum_fGraph_mul_three {k ℓ : ℕ} (hk : 2 ≤ k) (hℓ1 : 1 ≤ ℓ)
    (hℓ2 : ℓ ≤ k - 1) : 3 * ℓ ∉ (FGraph k).cycleSpectrum := fun hmem ↦ by
  rw [← Nat.sub_add_cancel hℓ1] at hmem hℓ2
  have := eq_four_or_mod_three_eq_two_of_lt_three_mul hk hmem (by omega)
  omega

/-- For `2 ≤ k` and `2 ≤ ℓ ≤ k - 1`, `FGraph k` has no cycle of length `3 * ℓ + 1`. -/
theorem not_mem_cycleSpectrum_fGraph_mul_three_add_one {k ℓ : ℕ} (hk : 2 ≤ k) (hℓ1 : 2 ≤ ℓ)
    (hℓ2 : ℓ ≤ k - 1) : 3 * ℓ + 1 ∉ (FGraph k).cycleSpectrum := fun hmem ↦ by
  have := eq_four_or_mod_three_eq_two_of_lt_three_mul hk hmem (by omega); omega

/-! ### 4. Lemma 6: Cycle Constructions in `FGraph k` -/

private def IsChainAdj {V : Type*} (G : SimpleGraph V) : List V → Prop
  | [] | [_] => True
  | a :: b :: rest => G.Adj a b ∧ IsChainAdj G (b :: rest)

private instance instDecidableIsChainAdj {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] :
    DecidablePred (IsChainAdj G)
  | [] | [_] => isTrue trivial
  | _ :: b :: rest => @instDecidableAnd _ _ _ (instDecidableIsChainAdj G (b :: rest))

private lemma IsChainAdj.append {V : Type*} {G : SimpleGraph V} :
    ∀ {L₁ L₂ : List V} {a b : V}, IsChainAdj G L₁ → IsChainAdj G L₂ →
      L₁.getLast? = some a → L₂.head? = some b → G.Adj a b → IsChainAdj G (L₁ ++ L₂)
  | [], _, _, _, _, _, hlast, _, _ => by simp at hlast
  | [_], [], _, _, _, _, _, hhead, _ => by simp at hhead
  | [x], y :: ys, _, _, _, h₂, hlast, hhead, hadj => by
    simp only [Option.some.injEq, List.getLast?_singleton, List.head?_cons] at hlast hhead
    subst hlast; subst hhead; exact ⟨hadj, h₂⟩
  | x₁ :: x₂ :: xs, L₂, a, b, ⟨h12, h₁⟩, h₂, hlast, hhead, hadj =>
    ⟨h12, IsChainAdj.append h₁ h₂ (by rwa [List.getLast?_cons_cons] at hlast) hhead hadj⟩

private def PathSeg {V : Type*} (G : SimpleGraph V) (u w : V) (L : List V) : Prop :=
  L.head? = some u ∧ L.getLast? = some w ∧ IsChainAdj G L ∧ L.Nodup

private lemma PathSeg.ne_nil {V : Type*} {G : SimpleGraph V} {u w : V} {L : List V}
    (h : PathSeg G u w L) : L ≠ [] := fun hnil ↦ by have := h.1; simp [hnil] at this

private lemma PathSeg.append {V : Type*} {G : SimpleGraph V} {u v x w : V} {L₁ L₂ : List V}
    (h₁ : PathSeg G u v L₁) (h₂ : PathSeg G x w L₂) (hadj : G.Adj v x)
    (hdisj : ∀ z ∈ L₁, z ∉ L₂) : PathSeg G u w (L₁ ++ L₂) :=
  ⟨by rw [List.head?_append_of_ne_nil _ h₁.ne_nil]; exact h₁.1,
   by rw [List.getLast?_append_of_ne_nil _ h₂.ne_nil]; exact h₂.2.1,
   h₁.2.2.1.append h₂.2.2.1 h₁.2.1 h₂.1 hadj,
   List.nodup_append.mpr ⟨h₁.2.2.2, h₂.2.2.2, fun z₁ hz₁ _ hz₂ heq ↦ hdisj z₁ hz₁ (heq ▸ hz₂)⟩⟩

private def walkOfChainAdj {V : Type*} {G : SimpleGraph V} :
    ∀ (a : V) (l : List V), IsChainAdj G (a :: l) →
      G.Walk a ((a :: l).getLast (List.cons_ne_nil a l))
  | _, [], _ => Walk.nil
  | _, b :: rest, h => (Walk.cons h.1 (walkOfChainAdj b rest h.2)).copy rfl
      (List.getLast_cons (List.cons_ne_nil b rest)).symm

private lemma support_walkOfChainAdj {V : Type*} {G : SimpleGraph V} :
    ∀ {a : V} (l : List V) (h : IsChainAdj G (a :: l)),
      (walkOfChainAdj a l h).support = a :: l
  | _, [], _ => rfl
  | _, _ :: _, h => by
    simp only [walkOfChainAdj, Walk.support_copy, Walk.support_cons, support_walkOfChainAdj _ h.2]

private lemma end_start_notMem_edges {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} {p : G.Walk u v}, p.IsPath → 2 ≤ p.length → s(v, u) ∉ p.edges
  | _, _, Walk.nil, _, hlen => by simp at hlen
  | _, _, Walk.cons _ Walk.nil, _, hlen => by simp at hlen
  | _, _, Walk.cons _ (Walk.cons _ r), hp, _ => by
    intro hmem
    have hnd := hp.support_nodup
    simp only [Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
    simp only [Walk.edges_cons, List.mem_cons] at hmem
    rcases hmem with heq | heq | hrest
    · rcases Sym2.eq_iff.mp heq with ⟨hvu, _⟩ | ⟨hvw1, _⟩
      · exact hnd.1 (.inr (hvu ▸ Walk.end_mem_support r))
      · exact hnd.2.1 (hvw1 ▸ Walk.end_mem_support r)
    · rcases Sym2.eq_iff.mp heq with ⟨_, huw2⟩ | ⟨_, huw1⟩
      · exact hnd.1 (.inr (huw2 ▸ Walk.start_mem_support r))
      · exact hnd.1 (.inl huw1)
    · rw [Sym2.eq_swap] at hrest
      exact hnd.1 (.inr (Walk.fst_mem_support_of_mem_edges r hrest))

private lemma PathSeg.mem_cycleSpectrum {V : Type*} {G : SimpleGraph V} {u z : V} {L : List V}
    (h : PathSeg G u z L) (hlen3 : 3 ≤ L.length) (hclose : G.Adj z u) :
    L.length ∈ G.cycleSpectrum := by
  cases L with
  | nil => simp at hlen3
  | cons a tail =>
    have ha : a = u := by simpa using h.1
    subst ha
    have hlast : (a :: tail).getLast (List.cons_ne_nil a tail) = z := by
      have := h.2.1
      rwa [List.getLast?_eq_some_getLast (List.cons_ne_nil a tail), Option.some.injEq] at this
    let p : G.Walk a z := (walkOfChainAdj a tail h.2.2.1).copy rfl hlast
    have hsupp : p.support = a :: tail :=
      (Walk.support_copy _ _ _).trans (support_walkOfChainAdj tail h.2.2.1)
    have hp : p.IsPath := by rw [Walk.isPath_def, hsupp]; exact h.2.2.2
    have hplen : p.length = tail.length := by
      have h1 := p.length_support; rw [hsupp, List.length_cons] at h1; omega
    have hnot : s(z, a) ∉ p.edges := end_start_notMem_edges hp (by simp at hlen3; omega)
    exact SimpleGraph.mem_cycleSpectrum_iff.mpr
      ⟨z, Walk.cons hclose p, (Walk.cons_isCycle_iff p hclose).mpr ⟨hp, hnot⟩, by simp [hplen]⟩

private lemma isChainAdj_copy (k : ℕ) (c : Fin k) :
    ∀ {l : List (Fin 6)}, IsChainAdj gadgetGA l → IsChainAdj (FGraph k) (l.map fun q ↦ (c, q))
  | [], _ | [_], _ => trivial
  | _ :: _ :: _, ⟨hab, hr⟩ => ⟨(fGraph_adj k _ _).mpr (.inl ⟨rfl, hab⟩), isChainAdj_copy k c hr⟩

private lemma pathSeg_copy (k : ℕ) (c : Fin k) (l : List (Fin 6)) (a b : Fin 6)
    (ha : l.head? = some a := by rfl) (hb : l.getLast? = some b := by rfl)
    (hc : IsChainAdj gadgetGA l := by decide) (hnd : l.Nodup := by decide) :
    PathSeg (FGraph k) (c, a) (c, b) (l.map fun q ↦ (c, q)) :=
  ⟨by rw [List.head?_map, ha]; rfl, by rw [List.getLast?_map, hb]; rfl,
   isChainAdj_copy k c hc, hnd.map (fun _ _ h ↦ (Prod.mk.inj h).2)⟩

private lemma fAdj_step_top {k r : ℕ} (hr : r + 1 < k) :
    (FGraph k).Adj (⟨r, by omega⟩, 2) (⟨r + 1, hr⟩, 0) := by
  have hnext : fNext k ⟨r, by omega⟩ = ⟨r + 1, hr⟩ :=
    Fin.ext (by rw [val_fNext, Nat.mod_eq_of_lt hr])
  exact hnext ▸ (fGraph_adj k _ _).mpr
    (.inr (.inl ((fInterDir_iff k _ _).mpr ⟨rfl, .inl ⟨rfl, rfl⟩⟩)))

private lemma fAdj_step_bot {k r : ℕ} (hr : r + 1 < k) :
    (FGraph k).Adj (⟨r, by omega⟩, 5) (⟨r + 1, hr⟩, 3) := by
  have hnext : fNext k ⟨r, by omega⟩ = ⟨r + 1, hr⟩ :=
    Fin.ext (by rw [val_fNext, Nat.mod_eq_of_lt hr])
  exact hnext ▸ (fGraph_adj k _ _).mpr
    (.inr (.inl ((fInterDir_iff k _ _).mpr ⟨rfl, .inr ⟨rfl, rfl⟩⟩)))

private def uTurnFrom (k : ℕ) : ∀ (t r : ℕ), r + t < k → List (Fin k × Fin 6)
  | 0, r, hr => ([0, 1, 3] : List (Fin 6)).map fun q ↦ (⟨r, by omega⟩, q)
  | t + 1, r, _ =>
    (([0, 1, 2] : List (Fin 6)).map fun q ↦ (⟨r, by omega⟩, q)) ++
      uTurnFrom k t (r + 1) (by omega) ++
      (([5, 4, 3] : List (Fin 6)).map fun q ↦ (⟨r, by omega⟩, q))

private lemma uTurnFrom_spec (k : ℕ) :
    ∀ (t r : ℕ) (hr : r + t < k),
      PathSeg (FGraph k) (⟨r, by omega⟩, 0) (⟨r, by omega⟩, 3) (uTurnFrom k t r hr) ∧
        (uTurnFrom k t r hr).length = 6 * t + 3 ∧
        (∀ z ∈ uTurnFrom k t r hr, r ≤ z.1.val)
  | 0, r, _ =>
    ⟨pathSeg_copy k ⟨r, by omega⟩ [0, 1, 3] 0 3, rfl, fun z hz ↦ by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hz; exact le_rfl⟩
  | t + 1, r, hr => by
    obtain ⟨ihSeg, ihLen, ihGe⟩ := uTurnFrom_spec k t (r + 1) (by omega)
    have hdisj1 : ∀ z ∈ ([0, 1, 2] : List (Fin 6)).map (fun q ↦ ((⟨r, by omega⟩ : Fin k), q)),
        z ∉ uTurnFrom k t (r + 1) (by omega) := fun z hz1 hz2 ↦ by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hz1; have := ihGe _ hz2; dsimp only at this; omega
    have s01 := (pathSeg_copy k ⟨r, by omega⟩ [0, 1, 2] 0 2).append ihSeg
      (fAdj_step_top (by omega)) hdisj1
    have hdisj2 : ∀ z,
        z ∈ (([0, 1, 2] : List (Fin 6)).map fun q ↦ ((⟨r, by omega⟩ : Fin k), q)) ++
          uTurnFrom k t (r + 1) (by omega) →
        z ∉ ([5, 4, 3] : List (Fin 6)).map (fun q ↦ ((⟨r, by omega⟩ : Fin k), q)) := by
      intro z hz1 hz2
      obtain ⟨q₂, hq₂, rfl⟩ := List.mem_map.mp hz2
      rcases List.mem_append.mp hz1 with hzL | hzR
      · obtain ⟨q₁, hq₁, heq⟩ := List.mem_map.mp hzL
        have hqq : q₁ = q₂ := (Prod.mk.inj heq).2; subst hqq
        exact (by decide : ∀ q : Fin 6, ¬ (q ∈ ([0, 1, 2] : List (Fin 6)) ∧ q ∈ [5, 4, 3]))
          q₁ ⟨hq₁, hq₂⟩
      · have := ihGe _ hzR; dsimp only at this; omega
    refine ⟨s01.append (pathSeg_copy k ⟨r, by omega⟩ [5, 4, 3] 5 3)
      (fAdj_step_bot (by omega)).symm hdisj2, ?_, ?_⟩
    · simp only [uTurnFrom, List.length_append, List.length_map, ihLen, List.length_cons,
        List.length_nil]; omega
    · intro z hz; simp only [uTurnFrom, List.mem_append, List.mem_map] at hz
      rcases hz with (⟨_, _, rfl⟩ | hzM) | ⟨_, _, rfl⟩
      · exact le_rfl
      · have := ihGe z hzM; omega
      · exact le_rfl

private def longBlk : ℕ → List (Fin 6)
  | 0 => [0, 1, 2]
  | 1 => [0, 4, 5, 2]
  | 2 => [0, 4, 3, 1, 2]
  | _ => [0, 1, 3, 4, 5, 2]

private lemma longBlk_spec {k : ℕ} (c : Fin k) {d : ℕ} (hd : d ≤ 3) :
    PathSeg (FGraph k) (c, 0) (c, 2) ((longBlk d).map fun q ↦ (c, q)) ∧
      (longBlk d).length = 3 + d := by
  rcases d with _ | _ | _ | _ | d
  · exact ⟨pathSeg_copy k c [0, 1, 2] 0 2, rfl⟩
  · exact ⟨pathSeg_copy k c [0, 4, 5, 2] 0 2, rfl⟩
  · exact ⟨pathSeg_copy k c [0, 4, 3, 1, 2] 0 2, rfl⟩
  · exact ⟨pathSeg_copy k c [0, 1, 3, 4, 5, 2] 0 2, rfl⟩
  · omega

private def longChain (k : ℕ) : ∀ (n : ℕ), n < k → ℕ → List (Fin k × Fin 6)
  | 0, hn, s => (longBlk s).map fun q ↦ (⟨0, hn⟩, q)
  | n + 1, hn, s =>
    longChain k n (by omega) (s - min s 3) ++ (longBlk (min s 3)).map fun q ↦ (⟨n + 1, hn⟩, q)

private lemma longChain_spec (k : ℕ) :
    ∀ (n : ℕ) (hn : n < k) (s : ℕ), s ≤ 3 * (n + 1) →
      PathSeg (FGraph k) (⟨0, by omega⟩, 0) (⟨n, hn⟩, 2) (longChain k n hn s) ∧
        (longChain k n hn s).length = 3 * (n + 1) + s ∧
        (∀ z ∈ longChain k n hn s, z.1.val ≤ n)
  | 0, hn, s, hs => by
    obtain ⟨hseg, hlen⟩ := longBlk_spec ⟨0, hn⟩ (by omega : s ≤ 3)
    refine ⟨hseg, by simp [longChain, hlen], fun z hz ↦ ?_⟩
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hz; exact le_rfl
  | n + 1, hn, s, hs => by
    let d := min s 3
    obtain ⟨ihSeg, ihLen, ihLe⟩ := longChain_spec k n (by omega) (s - d) (by omega)
    obtain ⟨bSeg, bLen⟩ := longBlk_spec (⟨n + 1, hn⟩ : Fin k) (Nat.min_le_right s 3)
    have hdisj : ∀ z ∈ longChain k n (by omega) (s - d),
        z ∉ (longBlk d).map (fun q ↦ ((⟨n + 1, hn⟩ : Fin k), q)) := fun z hz1 hz2 ↦ by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hz2; have := ihLe _ hz1; dsimp only at this; omega
    refine ⟨ihSeg.append bSeg (fAdj_step_top hn) hdisj, ?_, ?_⟩
    · change (longChain k n (by omega) (s - d) ++ _).length = _
      rw [List.length_append, ihLen, List.length_map, bLen]; omega
    · intro z hz; change z ∈ longChain k n (by omega) (s - d) ++ _ at hz
      rcases List.mem_append.mp hz with hz1 | hz2
      · have := ihLe z hz1; omega
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hz2; exact le_rfl

/-- For every integer `k ≥ 2`, `FGraph k` contains a simple cycle of length `ℓ` for every
`ℓ ∈ fCycleSpectrumSet k`. -/
theorem fCycleSpectrumSet_subset_cycleSpectrum {k : ℕ} (hk : 2 ≤ k) :
    fCycleSpectrumSet k ⊆ (FGraph k).cycleSpectrum := by
  intro ℓ hℓ
  rw [mem_fCycleSpectrumSet_iff] at hℓ
  rcases hℓ with rfl | ⟨m, ⟨hm1, hm2⟩, rfl⟩ | ⟨hlo, hhi⟩
  · -- Length `4`: `[(0, 0), (0, 1), (0, 3), (0, 4)]` in copy `0`.
    have hseg := pathSeg_copy k ⟨0, by omega⟩ [0, 1, 3, 4] 0 4
    have hclose : (FGraph k).Adj (⟨0, by omega⟩, 4) (⟨0, by omega⟩, 0) :=
      (fGraph_adj k _ _).mpr (.inl ⟨rfl, (by decide : gadgetGA.Adj 4 0)⟩)
    exact hseg.mem_cycleSpectrum (by simp) hclose
  · -- Length `3 * m + 2` (`1 ≤ m ≤ k - 1`): start block in copy `0` + `uTurnFrom`.
    let q := (m - 1) / 2
    have hq_lt : 1 + q < k := by omega
    obtain ⟨uSeg, uLen, uGe⟩ := uTurnFrom_spec k q 1 hq_lt
    have hdisj0 : ∀ (l : List (Fin 6)) (z : Fin k × Fin 6),
        z ∈ l.map (fun p ↦ ((⟨0, by omega⟩ : Fin k), p)) → z ∉ uTurnFrom k q 1 hq_lt :=
      fun l z hz1 hz2 ↦ by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hz1; have := uGe _ hz2; dsimp only at this; omega
    have hstep0 : (FGraph k).Adj (⟨0, by omega⟩, 2) (⟨1, by omega⟩, 0) := fAdj_step_top (by omega)
    have hclose0 : (FGraph k).Adj (⟨1, by omega⟩, 3) (⟨0, by omega⟩, 5) :=
      (fAdj_step_bot (by omega : 1 < k)).symm
    by_cases hodd : m % 2 = 1
    · have hs := (pathSeg_copy k ⟨0, by omega⟩ [5, 2] 5 2).append uSeg hstep0 (hdisj0 [5, 2])
      have hlen : (([5, 2] : List (Fin 6)).map (fun p ↦ ((⟨0, by omega⟩ : Fin k), p)) ++
          uTurnFrom k q 1 hq_lt).length = 3 * m + 2 := by
        rw [List.length_append, List.length_map, uLen]; simp; omega
      exact hlen ▸ hs.mem_cycleSpectrum (by omega) hclose0
    · have hs := (pathSeg_copy k ⟨0, by omega⟩ [5, 4, 3, 1, 2] 5 2).append uSeg hstep0
        (hdisj0 [5, 4, 3, 1, 2])
      have hlen : (([5, 4, 3, 1, 2] : List (Fin 6)).map (fun p ↦ ((⟨0, by omega⟩ : Fin k), p)) ++
          uTurnFrom k q 1 hq_lt).length = 3 * m + 2 := by
        rw [List.length_append, List.length_map, uLen]; simp; omega
      exact hlen ▸ hs.mem_cycleSpectrum (by omega) hclose0
  · -- Length `ℓ ∈ [3 * k, 6 * k]`: `longChain` across copies `0 .. k - 1`.
    obtain ⟨cSeg, cLen, _⟩ :=
      longChain_spec k (k - 1) (by omega) (ℓ - 3 * k) (by omega)
    have hlen : (longChain k (k - 1) (by omega) (ℓ - 3 * k)).length = ℓ := by rw [cLen]; omega
    have hclose : (FGraph k).Adj (⟨k - 1, by omega⟩, 2) (⟨0, by omega⟩, 0) := by
      have hnext : fNext k ⟨k - 1, by omega⟩ = ⟨0, by omega⟩ :=
        Fin.ext (by rw [val_fNext, Nat.sub_add_cancel (by omega), Nat.mod_self])
      exact hnext ▸ (fGraph_adj k _ _).mpr
        (.inr (.inl ((fInterDir_iff k _ _).mpr ⟨rfl, .inl ⟨rfl, rfl⟩⟩)))
    exact hlen ▸ cSeg.mem_cycleSpectrum (by omega) hclose

/-! ### 5. Theorem 2: Exact Cycle Spectrum and Cardinality -/

/-- Exact cycle spectrum of `FGraph k` for `k ≥ 2`:
`(FGraph k).cycleSpectrum = fCycleSpectrumSet k`. -/
theorem cycleSpectrum_fGraph {k : ℕ} (hk : 2 ≤ k) :
    (FGraph k).cycleSpectrum = fCycleSpectrumSet k := by
  refine Set.Subset.antisymm (fun ℓ hℓ ↦ ?_) (fCycleSpectrumSet_subset_cycleSpectrum hk)
  have h3 : 3 ≤ ℓ := SimpleGraph.three_le_of_mem_cycleSpectrum hℓ
  have hle : ℓ ≤ 6 * k := by
    have := SimpleGraph.le_card_of_mem_cycleSpectrum hℓ
    simpa [Fintype.card_prod, mul_comm] using this
  rw [mem_fCycleSpectrumSet_iff]
  by_cases hge : 3 * k ≤ ℓ
  · exact .inr (.inr ⟨hge, hle⟩)
  · rcases eq_four_or_mod_three_eq_two_of_lt_three_mul hk hℓ (by omega) with rfl | hmod
    · exact .inl rfl
    · exact .inr (.inl ⟨ℓ / 3, ⟨by omega, by omega⟩, by omega⟩)

/-- Cardinality of `(FGraph k).cycleSpectrum` for `2 ≤ k`:
`1 + (k - 1) + (3 * k + 1) = 4 * k + 1`. -/
theorem ncard_cycleSpectrum_fGraph {k : ℕ} (hk : 2 ≤ k) :
    (FGraph k).cycleSpectrum.ncard = 4 * k + 1 := by
  let mid : Finset ℕ := (Finset.Icc 1 (k - 1)).image (fun m ↦ 3 * m + 2)
  let top : Finset ℕ := Finset.Icc (3 * k) (6 * k)
  let Sfin : Finset ℕ := insert 4 (mid ∪ top)
  have hcoe : (Sfin : Set ℕ) = fCycleSpectrumSet k := by
    ext ℓ
    simp only [Sfin, mid, top, Finset.coe_insert, Finset.coe_union, Finset.coe_image,
      Finset.coe_Icc, Set.mem_insert_iff, Set.mem_union, Set.mem_image, Set.mem_Icc,
      mem_fCycleSpectrumSet_iff]
    exact ⟨fun h ↦ h.elim .inl (·.elim (fun ⟨m, hm, he⟩ ↦ .inr (.inl ⟨m, hm, he.symm⟩))
        (.inr ∘ .inr)),
      fun h ↦ h.elim .inl (·.elim (fun ⟨m, hm, he⟩ ↦ .inr (.inl ⟨m, hm, he.symm⟩))
        (.inr ∘ .inr))⟩
  rw [cycleSpectrum_fGraph hk, ← hcoe, Set.ncard_coe_finset]
  have h4_not : 4 ∉ mid ∪ top := by
    simp only [mid, top, Finset.mem_union, Finset.mem_image, Finset.mem_Icc]
    rintro (⟨m, _, _⟩ | ⟨_, _⟩) <;> omega
  have hdisj : Disjoint mid top := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [mid, top, Finset.mem_image, Finset.mem_Icc] at hx1 hx2
    obtain ⟨m, _, _⟩ := hx1
    omega
  have hinj : Function.Injective (fun m : ℕ ↦ 3 * m + 2) := fun _ _ h ↦ by dsimp only at h; omega
  rw [Finset.card_insert_of_notMem h4_not, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ hinj, Nat.card_Icc, Nat.card_Icc]
  omega

/-- For every integer `k ≥ 2`, there exists a cubic Hamiltonian-connected graph on `6 * k`
vertices whose cycle spectrum is `{4} ∪ {3m + 2 : 1 ≤ m ≤ k - 1} ∪ [3k, 6k]`. -/
theorem exists_cubic_hamiltonianConnected_cycleSpectrum {k : ℕ} (hk : 2 ≤ k) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : G.LocallyFinite),
      Fintype.card V = 6 * k ∧ G.IsRegularOfDegree 3 ∧ G.IsHamiltonianConnected ∧
        G.cycleSpectrum =
          {4} ∪ {ℓ : ℕ | ∃ m ∈ Set.Icc 1 (k - 1), ℓ = 3 * m + 2} ∪ Set.Icc (3 * k) (6 * k) :=
  ⟨Fin k × Fin 6, inferInstance, FGraph k, inferInstance,
    by simp [Fintype.card_prod, mul_comm],
    isRegularOfDegree_fGraph k,
    isHamiltonianConnected_fGraph hk,
    cycleSpectrum_fGraph hk⟩

end Papers.arxiv_2506_09667
