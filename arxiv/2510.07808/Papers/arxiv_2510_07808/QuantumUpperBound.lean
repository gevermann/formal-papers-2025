module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Grier, Daniel M. Kane, Jackson
   Morris, Anthony Ostuni, Kewen Wu, "Quantum Advantage from Sampling Shallow Circuits: Beyond
   Hardness of Marginals", arXiv:2510.07808, https://arxiv.org/abs/2510.07808. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Papers.arxiv_2510_07808.Defs
public import Papers.arxiv_2510_07808.QuantumCircuitTools
public import Papers.arxiv_2510_07808.QuantumHostCircuit
import CslibFrontier.Computability.Circuit.Quantum.Parallel
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 2D-Grid-Local Degree-`3` Comb Tree and Parallel Depth-`7` Quantum Circuits

This module constructs the degree-`3` comb tree `combTree L` on `L (L + 2)` vertices with an
explicit injective 2D integer-grid layout (`combGridPos L`, exact Manhattan distance `1` on every
multi-qubit gate of `hostCircuit`), and lifts it to the parallel `k`-copy + `r`-padding depth-`7`
2D-grid-local `FH_2` circuit `parallelPadCircuit L k r` on `2 N` qubits used in
`thm:main_quantitative`.

## Main definitions

* `CombVert`, `combTree`, `combRoot`: degree-`3` comb tree on `L (L + 2)` vertices.
* `combGridPos`: injective 2D grid embedding of all `5 |V| - 1` qubits of
  `hostCircuit (combTree L)`.
* `copyWireEmb`, `parallelPadCircuit`: depth-`7`, 2D-grid-local, `FH_2` circuit on `2 N` qubits
  (`N = k * (3 |V| - 1) + r`) over `{H, CS, CNOT, Tof}`.

## Main results

* `combTree_isTree`, `combTree_degree_le_three`, `combTree_sum_dist_le_sq`.
* `combGridPos_gridLocal`, `combTree_hostCircuit_isGridLocal2D`: exact 2D-grid geometric locality.
* `parallelPadCircuit_spec`: depth `7`, `{H, CS, CNOT, Tof}`, `FH_2`, `IsGridLocal2D`, and exact
  first-`N`-qubit marginal matching `k` independent copies of `dHost (combTree L)` padded with `r`
  zeros.
-/

public section

namespace Papers.arxiv_2510_07808

open Cslib.Quantum Cslib.Probability.PMF
open scoped BigOperators ENNReal NNReal Cslib.Probability.PMF

/-! ### 2D-Grid-Local Degree-`3` Comb Tree `combTree L` -/

/-- Vertex type of the degree-`3` comb tree `combTree L` on `L (L + 2)` vertices:
`inl j` (`j < 2 L`) is the horizontal backbone; `inr (c, r)` (`c, r < L`) is depth `r + 1` on
vertical tine `c`, attached to `inl (2 c)`. -/
abbrev CombVert (L : ℕ) := Fin (2 * L) ⊕ (Fin L × Fin L)

/-- Adjacency relation of the comb tree `combTree L`. -/
@[expose] def combTree (L : ℕ) : SimpleGraph (CombVert L) where
  Adj u v :=
    match u, v with
    | Sum.inl i, Sum.inl j => i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
    | Sum.inl i, Sum.inr (c, r) => i.1 = 2 * c.1 ∧ r.1 = 0
    | Sum.inr (c, r), Sum.inl i => i.1 = 2 * c.1 ∧ r.1 = 0
    | Sum.inr (c₁, r₁), Sum.inr (c₂, r₂) =>
        c₁ = c₂ ∧ (r₁.1 + 1 = r₂.1 ∨ r₂.1 + 1 = r₁.1)
  symm := ⟨by
    rintro (i | ⟨c₁, r₁⟩) (j | ⟨c₂, r₂⟩) h
    · exact h.symm
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by rintro (i | ⟨c, r⟩) h <;> omega⟩

instance combTree_decidableRel (L : ℕ) : DecidableRel (combTree L).Adj := by
  intro u v
  cases u with
  | inl i =>
    cases v with
    | inl j => change Decidable (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1); infer_instance
    | inr p => change Decidable (i.1 = 2 * p.1.1 ∧ p.2.1 = 0); infer_instance
  | inr p =>
    cases v with
    | inl j => change Decidable (j.1 = 2 * p.1.1 ∧ p.2.1 = 0); infer_instance
    | inr q =>
      change Decidable (p.1 = q.1 ∧ (p.2.1 + 1 = q.2.1 ∨ q.2.1 + 1 = p.2.1)); infer_instance

theorem card_combVert (L : ℕ) : Fintype.card (CombVert L) = L * (L + 2) := by
  simp only [CombVert, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-- Every vertex of `combTree L` has degree at most `3`. -/
theorem combTree_degree_le_three (L : ℕ) (v : CombVert L) : (combTree L).degree v ≤ 3 := by
  classical
  cases v with
  | inl i =>
    have hsub : (combTree L).neighborFinset (Sum.inl i) ⊆
        (if h : i.1 + 1 < 2 * L then {Sum.inl ⟨i.1 + 1, h⟩} else ∅) ∪
        (if h : 0 < i.1 then {Sum.inl ⟨i.1 - 1, by omega⟩} else ∅) ∪
        (if h : i.1 / 2 < L ∧ 0 < L then {Sum.inr (⟨i.1 / 2, h.1⟩, ⟨0, h.2⟩)} else ∅) := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      simp only [Finset.mem_union]
      cases w with
      | inl j =>
        rcases hw with h1 | h2
        · left; left
          have hlt : i.1 + 1 < 2 * L := by omega
          rw [dite_eq_left hlt, Finset.mem_singleton]
          exact congrArg Sum.inl (Fin.ext h1.symm)
        · left; right
          have hpos : 0 < i.1 := by omega
          rw [dite_eq_left hpos, Finset.mem_singleton]
          exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
      | inr p =>
        right
        rcases p with ⟨c, r⟩
        obtain ⟨hi, hr⟩ := hw
        have hcond : i.1 / 2 < L ∧ 0 < L := ⟨by omega, by omega⟩
        rw [dite_eq_left hcond, Finset.mem_singleton]
        exact congrArg Sum.inr (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)))
    have hc1 : (if h : i.1 + 1 < 2 * L then
        ({Sum.inl ⟨i.1 + 1, h⟩} : Finset (CombVert L)) else ∅).card ≤ 1 := by split_ifs <;> simp
    have hc2 : (if h : 0 < i.1 then
        ({Sum.inl ⟨i.1 - 1, by omega⟩} : Finset (CombVert L)) else ∅).card ≤ 1 := by
      split_ifs <;> simp
    have hc3 : (if h : i.1 / 2 < L ∧ 0 < L then
        ({Sum.inr (⟨i.1 / 2, h.1⟩, ⟨0, h.2⟩)} : Finset (CombVert L)) else ∅).card ≤ 1 := by
      split_ifs <;> simp
    calc (combTree L).degree (Sum.inl i)
        ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ _ := Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ 3 := by omega
  | inr p =>
    rcases p with ⟨c, r⟩
    have hsub : (combTree L).neighborFinset (Sum.inr (c, r)) ⊆
        (if h : 2 * c.1 < 2 * L then {Sum.inl ⟨2 * c.1, h⟩} else ∅) ∪
        (if h : r.1 + 1 < L then {Sum.inr (c, ⟨r.1 + 1, h⟩)} else ∅) ∪
        (if h : 0 < r.1 then {Sum.inr (c, ⟨r.1 - 1, by omega⟩)} else ∅) := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      simp only [Finset.mem_union]
      cases w with
      | inl j =>
        left; left
        obtain ⟨hj, _⟩ := hw
        have hlt : 2 * c.1 < 2 * L := by omega
        rw [dite_eq_left hlt, Finset.mem_singleton]
        exact congrArg Sum.inl (Fin.ext hj)
      | inr q =>
        rcases q with ⟨c', r'⟩
        obtain ⟨rfl, hr | hr⟩ := hw
        · left; right
          have hlt : r.1 + 1 < L := by omega
          rw [dite_eq_left hlt, Finset.mem_singleton]
          exact congrArg Sum.inr (Prod.ext rfl (Fin.ext hr.symm))
        · right
          have hpos : 0 < r.1 := by omega
          rw [dite_eq_left hpos, Finset.mem_singleton]
          exact congrArg Sum.inr (Prod.ext rfl (Fin.ext (by dsimp; omega)))
    have hc1 : (if h : 2 * c.1 < 2 * L then
        ({Sum.inl ⟨2 * c.1, h⟩} : Finset (CombVert L)) else ∅).card ≤ 1 := by split_ifs <;> simp
    have hc2 : (if h : r.1 + 1 < L then
        ({Sum.inr (c, ⟨r.1 + 1, h⟩)} : Finset (CombVert L)) else ∅).card ≤ 1 := by
      split_ifs <;> simp
    have hc3 : (if h : 0 < r.1 then
        ({Sum.inr (c, ⟨r.1 - 1, by omega⟩)} : Finset (CombVert L)) else ∅).card ≤ 1 := by
      split_ifs <;> simp
    calc (combTree L).degree (Sum.inr (c, r))
        ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ _ := Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ 3 := by omega

/-- Root vertex `inl 0` of `combTree L` for `1 ≤ L`. -/
def combRoot (L : ℕ) (hL : 1 ≤ L) : CombVert L :=
  Sum.inl ⟨0, by omega⟩

private theorem combTree_dist_le (L : ℕ) (hL : 1 ≤ L) (v : CombVert L) :
    (combTree L).Reachable (combRoot L hL) v ∧
      (combTree L).dist (combRoot L hL) v ≤
        match v with
        | Sum.inl i => i.1
        | Sum.inr (c, r) => 2 * c.1 + r.1 + 1 := by
  have hstep : ∀ {u v : CombVert L},
      (combTree L).Reachable (combRoot L hL) u → (combTree L).Adj u v →
      (combTree L).dist (combRoot L hL) v ≤ (combTree L).dist (combRoot L hL) u + 1 := by
    intro u v hru hadj
    obtain ⟨w, hw⟩ := hru.exists_walk_length_eq_dist
    have hle := SimpleGraph.dist_le (w.append (.cons hadj .nil))
    simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
      SimpleGraph.Walk.length_nil, hw] at hle
    exact hle
  have hback : ∀ (k : ℕ) (hk : k < 2 * L),
      (combTree L).Reachable (combRoot L hL) (Sum.inl ⟨k, hk⟩) ∧
        (combTree L).dist (combRoot L hL) (Sum.inl ⟨k, hk⟩) ≤ k := by
    intro k
    induction k with
    | zero =>
      intro hk
      exact ⟨SimpleGraph.Reachable.refl _, by simp [combRoot]⟩
    | succ k ih =>
      intro hk
      obtain ⟨hreach, hdist⟩ := ih (by omega)
      have hadj : (combTree L).Adj (Sum.inl ⟨k, by omega⟩) (Sum.inl ⟨k + 1, hk⟩) := Or.inl rfl
      refine ⟨hreach.trans hadj.reachable, ?_⟩
      have htri := hstep hreach hadj
      omega
  cases v with
  | inl i => exact hback i.1 i.2
  | inr p =>
    rcases p with ⟨c, ⟨r, hr⟩⟩
    induction r with
    | zero =>
      obtain ⟨hreach, hdist⟩ := hback (2 * c.1) (by omega)
      have hadj : (combTree L).Adj (Sum.inl ⟨2 * c.1, by omega⟩) (Sum.inr (c, ⟨0, hr⟩)) :=
        ⟨rfl, rfl⟩
      refine ⟨hreach.trans hadj.reachable, ?_⟩
      have htri := hstep hreach hadj
      dsimp only at hdist ⊢
      omega
    | succ r ih =>
      obtain ⟨hreach, hdist⟩ := ih (by omega)
      have hadj : (combTree L).Adj (Sum.inr (c, ⟨r, by omega⟩)) (Sum.inr (c, ⟨r + 1, hr⟩)) :=
        ⟨rfl, Or.inl rfl⟩
      refine ⟨hreach.trans hadj.reachable, ?_⟩
      have htri := hstep hreach hadj
      dsimp only at hdist ⊢
      omega

/-- `combTree L` is a finite tree for every `1 ≤ L`. -/
theorem combTree_isTree (L : ℕ) (hL : 1 ≤ L) : (combTree L).IsTree := by
  classical
  have : Nonempty (CombVert L) := ⟨combRoot L hL⟩
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨⟨fun u v ↦ (combTree_dist_le L hL u).1.symm.trans (combTree_dist_le L hL v).1⟩, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, card_combVert]
  let eBack (i : Fin (2 * L - 1)) : (combTree L).edgeSet :=
    ⟨s(Sum.inl ⟨i.1, by omega⟩, Sum.inl ⟨i.1 + 1, by omega⟩), Or.inl rfl⟩
  let eBase (c : Fin L) : (combTree L).edgeSet :=
    ⟨s(Sum.inl ⟨2 * c.1, by omega⟩, Sum.inr (c, ⟨0, by omega⟩)), ⟨rfl, rfl⟩⟩
  let eVert (p : Fin L × Fin (L - 1)) : (combTree L).edgeSet :=
    ⟨s(Sum.inr (p.1, ⟨p.2.1, by omega⟩), Sum.inr (p.1, ⟨p.2.1 + 1, by omega⟩)),
      ⟨rfl, Or.inl rfl⟩⟩
  let f : Fin (2 * L - 1) ⊕ Fin L ⊕ (Fin L × Fin (L - 1)) → (combTree L).edgeSet
    | Sum.inl i => eBack i
    | Sum.inr (Sum.inl c) => eBase c
    | Sum.inr (Sum.inr p) => eVert p
  have hbij : Function.Bijective f := by
    constructor
    · rintro (i₁ | c₁ | ⟨c₁, r₁⟩) (i₂ | c₂ | ⟨c₂, r₂⟩) heq
      · have h := congrArg Subtype.val heq
        simp only [f, eBack, Sym2.eq_iff] at h
        rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩
        · injection h1 with h1'
          have hv := congrArg Fin.val h1'
          exact congrArg Sum.inl (Fin.ext (by dsimp at hv; omega))
        · injection h1 with h1'; injection h2 with h2'
          have hv1 := congrArg Fin.val h1'; have hv2 := congrArg Fin.val h2'
          dsimp at hv1 hv2; omega
      · have h := congrArg Subtype.val heq
        simp only [f, eBack, eBase, Sym2.eq_iff] at h
        rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
        · cases h2
        · cases h1
      · have h := congrArg Subtype.val heq
        simp only [f, eBack, eVert, Sym2.eq_iff] at h
        rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
      · have h := congrArg Subtype.val heq
        simp only [f, eBack, eBase, Sym2.eq_iff] at h
        rcases h with ⟨_, h2⟩ | ⟨_, h2⟩ <;> cases h2
      · have h := congrArg Subtype.val heq
        simp only [f, eBase, Sym2.eq_iff] at h
        rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
        · injection h1 with h1'
          have hv := congrArg Fin.val h1'
          exact congrArg (Sum.inr ∘ Sum.inl) (Fin.ext (by dsimp at hv; omega))
        · cases h1
      · have h := congrArg Subtype.val heq
        simp only [f, eBase, eVert, Sym2.eq_iff] at h
        rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
      · have h := congrArg Subtype.val heq
        simp only [f, eVert, eBack, Sym2.eq_iff] at h
        rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
      · have h := congrArg Subtype.val heq
        simp only [f, eVert, eBase, Sym2.eq_iff] at h
        rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
        · cases h1
        · cases h2
      · have h := congrArg Subtype.val heq
        simp only [f, eVert, Sym2.eq_iff] at h
        rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩
        · injection h1 with h1'
          have hc : c₁ = c₂ := congrArg Prod.fst h1'
          have hr : r₁.1 = r₂.1 := congrArg (fun p ↦ p.2.1) h1'
          exact congrArg (Sum.inr ∘ Sum.inr) (Prod.ext hc (Fin.ext hr))
        · injection h1 with h1'; injection h2 with h2'
          have hv1 := congrArg (fun p ↦ p.2.1) h1'; have hv2 := congrArg (fun p ↦ p.2.1) h2'
          dsimp at hv1 hv2; omega
    · rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u v =>
        cases u with
        | inl i =>
          cases v with
          | inl j =>
            rcases he with h1 | h2
            · refine ⟨Sum.inl ⟨i.1, by omega⟩, Subtype.ext ?_⟩
              simp [f, eBack, h1]
            · refine ⟨Sum.inl ⟨j.1, by omega⟩, Subtype.ext ?_⟩
              simp [f, eBack, Fin.ext_iff, h2]
          | inr p =>
            rcases p with ⟨c, r⟩
            obtain ⟨hi, hr⟩ := he
            refine ⟨Sum.inr (Sum.inl c), Subtype.ext ?_⟩
            simp [f, eBase, Fin.ext_iff, hi, hr]
        | inr p =>
          rcases p with ⟨c, r⟩
          cases v with
          | inl j =>
            obtain ⟨hj, hr⟩ := he
            refine ⟨Sum.inr (Sum.inl c), Subtype.ext ?_⟩
            simp [f, eBase, Fin.ext_iff, hj, hr]
          | inr q =>
            rcases q with ⟨c', r'⟩
            obtain ⟨rfl, h1 | h2⟩ := he
            · refine ⟨Sum.inr (Sum.inr (c, ⟨r.1, by omega⟩)), Subtype.ext ?_⟩
              simp [f, eVert, h1]
            · refine ⟨Sum.inr (Sum.inr (c, ⟨r'.1, by omega⟩)), Subtype.ext ?_⟩
              simp [f, eVert, Fin.ext_iff, h2]
  rw [← Fintype.card_of_bijective hbij]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  zify [show 1 ≤ L by omega, show 1 ≤ 2 * L by omega]
  ring

/-- Sum of root distances `K = ∑_{v} dist(v*, v)` in `combTree L` satisfies
`|V| + K ≤ |V| * (1 + 3 L)` for all `L ≥ 1`. -/
theorem combTree_sum_dist_le_mul (L : ℕ) (hL : 1 ≤ L) :
    Fintype.card (CombVert L) + ∑ v : CombVert L, (combTree L).dist (combRoot L hL) v ≤
      Fintype.card (CombVert L) * (1 + 3 * L) := by
  have hpt (v : CombVert L) : (combTree L).dist (combRoot L hL) v ≤ 3 * L := by
    have h := (combTree_dist_le L hL v).2
    cases v with
    | inl i => dsimp only at h; have := i.2; omega
    | inr p => rcases p with ⟨c, r⟩; dsimp only at h; have := c.2; have := r.2; omega
  have hsum : ∑ v : CombVert L, (combTree L).dist (combRoot L hL) v ≤
      Fintype.card (CombVert L) * (3 * L) := by
    calc ∑ v : CombVert L, (combTree L).dist (combRoot L hL) v
        ≤ ∑ _v : CombVert L, (3 * L) := Finset.sum_le_sum fun v _ ↦ hpt v
      _ = Fintype.card (CombVert L) * (3 * L) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  linarith

/-- Sum of root distances `K = ∑_{v} dist(v*, v)` in `combTree L` satisfies `|V| + K ≤ |V|²`
for all `L ≥ 2`. -/
theorem combTree_sum_dist_le_sq (L : ℕ) (hL : 2 ≤ L) :
    Fintype.card (CombVert L) + ∑ v : CombVert L, (combTree L).dist (combRoot L (by omega)) v ≤
      (Fintype.card (CombVert L)) ^ 2 := by
  have hcard := card_combVert L
  have hquad : 1 + 3 * L ≤ L * (L + 2) := by nlinarith
  calc Fintype.card (CombVert L) + ∑ v : CombVert L, (combTree L).dist (combRoot L (by omega)) v
      ≤ Fintype.card (CombVert L) * (1 + 3 * L) := combTree_sum_dist_le_mul L (by omega)
    _ ≤ Fintype.card (CombVert L) * Fintype.card (CombVert L) := by
        rw [hcard]; exact Nat.mul_le_mul_left _ hquad
    _ = (Fintype.card (CombVert L)) ^ 2 := (sq _).symm

/-- Explicit 2D grid coordinates for `Z_v`, `X_v`, `A1_v`, `A2_v`, `W_e` of `combTree L`. -/
private def combPosZ {L : ℕ} : CombVert L → ℤ × ℤ
  | Sum.inl i => (0, 2 * (i.1 : ℤ))
  | Sum.inr (c, r) => (2 * ((r.1 : ℤ) + 1), 4 * (c.1 : ℤ))

private def combPosX {L : ℕ} : CombVert L → ℤ × ℤ
  | Sum.inl i => (-1, 2 * (i.1 : ℤ))
  | Sum.inr (c, r) => (2 * ((r.1 : ℤ) + 1), 4 * (c.1 : ℤ) + 1)

private def combPosA1 {L : ℕ} : CombVert L → ℤ × ℤ
  | Sum.inl i => (-2, 2 * (i.1 : ℤ))
  | Sum.inr (c, r) => (2 * ((r.1 : ℤ) + 1), 4 * (c.1 : ℤ) + 2)

private def combPosA2 {L : ℕ} : CombVert L → ℤ × ℤ
  | Sum.inl i => (-1, 2 * (i.1 : ℤ) + 1)
  | Sum.inr (c, r) => (2 * ((r.1 : ℤ) + 1) + 1, 4 * (c.1 : ℤ) + 1)

private def combPosW {L : ℕ} (e : (combTree L).edgeSet) : ℤ × ℤ :=
  Sym2.lift
    ⟨fun u v ↦ (((combPosZ u).1 + (combPosZ v).1) / 2, ((combPosZ u).2 + (combPosZ v).2) / 2),
     fun u v ↦ by simp [add_comm]⟩
    (e : Sym2 (CombVert L))

private theorem combPosW_dist_left {L : ℕ} {u v : CombVert L} (h : (combTree L).Adj u v) :
    LayeredQuantumCircuit.gridDist (combPosW ⟨s(u, v), h⟩) (combPosZ u) = 1 ∧
    LayeredQuantumCircuit.gridDist (combPosW ⟨s(u, v), h⟩) (combPosZ v) = 1 := by
  rw [LayeredQuantumCircuit.gridDist_eq, LayeredQuantumCircuit.gridDist_eq]
  cases u with
  | inl i =>
    cases v with
    | inl j =>
      rcases h with h1 | h2 <;> simp only [combPosW, combPosZ, Sym2.lift_mk] <;> omega
    | inr p =>
      rcases p with ⟨c, r⟩; obtain ⟨hi, hr⟩ := h
      simp only [combPosW, combPosZ, Sym2.lift_mk]; omega
  | inr p =>
    rcases p with ⟨c, r⟩
    cases v with
    | inl j =>
      obtain ⟨hj, hr⟩ := h
      simp only [combPosW, combPosZ, Sym2.lift_mk]; omega
    | inr q =>
      rcases q with ⟨c', r'⟩; obtain ⟨rfl, h1 | h2⟩ := h <;>
        simp only [combPosW, combPosZ, Sym2.lift_mk] <;> omega

private noncomputable def combGridPosFn (L : ℕ) (hL : 1 ≤ L)
    (j : Fin (5 * Fintype.card (CombVert L) - 1)) : ℤ × ℤ :=
  have : Nonempty (CombVert L) := ⟨combRoot L hL⟩
  let hT := combTree_isTree L hL
  let n := Fintype.card (CombVert L)
  if h1 : j.1 < n then combPosX ((Fintype.equivFin (CombVert L)).symm ⟨j.1, h1⟩)
  else if h2 : j.1 < 2 * n then
    combPosZ ((Fintype.equivFin (CombVert L)).symm ⟨j.1 - n, by omega⟩)
  else if h3 : j.1 < 3 * n - 1 then
    combPosW ((treeEdgeEquiv (combTree L) hT).symm ⟨j.1 - 2 * n, by omega⟩)
  else if h4 : j.1 < 4 * n - 1 then
    combPosA1 ((Fintype.equivFin (CombVert L)).symm ⟨j.1 - (3 * n - 1), by omega⟩)
  else
    combPosA2 ((Fintype.equivFin (CombVert L)).symm ⟨j.1 - (4 * n - 1), by have := j.2; omega⟩)

private theorem combGridPosFn_injective (L : ℕ) (hL : 1 ≤ L) :
    Function.Injective (combGridPosFn L hL) := by
  have : Nonempty (CombVert L) := ⟨combRoot L hL⟩
  let hT := combTree_isTree L hL
  let n := Fintype.card (CombVert L)
  have hW_form : ∀ e : (combTree L).edgeSet,
      ((combPosW e).1 = 0 ∧ (combPosW e).2 % 2 = 1) ∨
      (1 ≤ (combPosW e).1 ∧ (combPosW e).1 % 2 = 1 ∧ (combPosW e).2 % 4 = 0) := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      cases u with
      | inl i =>
        cases v with
        | inl j =>
          rcases he with h1 | h2 <;>
            (left; simp only [combPosW, combPosZ, Sym2.lift_mk]; omega)
        | inr p =>
          rcases p with ⟨c, r⟩; obtain ⟨hi, hr⟩ := he
          right; simp only [combPosW, combPosZ, Sym2.lift_mk]; omega
      | inr p =>
        rcases p with ⟨c, r⟩
        cases v with
        | inl j =>
          obtain ⟨hj, hr⟩ := he
          right; simp only [combPosW, combPosZ, Sym2.lift_mk]; omega
        | inr q =>
          rcases q with ⟨c', r'⟩; obtain ⟨rfl, h1 | h2⟩ := he <;>
            (right; simp only [combPosW, combPosZ, Sym2.lift_mk]; omega)
  have hW_inj : Function.Injective (combPosW (L := L)) := by
    rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ h
    induction e₁ using Sym2.ind with
    | _ u₁ v₁ =>
      induction e₂ using Sym2.ind with
      | _ u₂ v₂ =>
        have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        simp only [combPosW, Sym2.lift_mk] at h1 h2
        apply Subtype.ext
        rw [Sym2.eq_iff]
        cases u₁ <;> cases v₁ <;> cases u₂ <;> cases v₂ <;>
          simp only [combPosZ] at h1 h2
        all_goals
          first
          | (exfalso; rcases he₁ with _ | _ <;> omega)
          | (exfalso; obtain ⟨_, _⟩ := he₁; omega)
          | (exfalso; obtain ⟨_, _⟩ := he₂; omega)
          | (rcases he₁ with ha | ha <;> rcases he₂ with hb | hb <;>
              first
              | (left; constructor <;> congr 1 <;> apply Fin.ext <;> omega)
              | (right; constructor <;> congr 1 <;> apply Fin.ext <;> omega))
          | (obtain ⟨ha1, ha2⟩ := he₁; obtain ⟨hb1, hb2⟩ := he₂
             first
             | (left; constructor
                · congr 1; apply Fin.ext; omega
                · congr 1; exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
             | (right; constructor
                · congr 1; apply Fin.ext; omega
                · congr 1; exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
             | (left; constructor
                · congr 1; exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
                · congr 1; apply Fin.ext; omega)
             | (right; constructor
                · congr 1; exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
                · congr 1; apply Fin.ext; omega)
             | omega)
          | (obtain ⟨hc₁, ha | ha⟩ := he₁ <;> obtain ⟨hc₂, hb | hb⟩ := he₂ <;>
             have hcv1 := congrArg Fin.val hc₁ <;> have hcv2 := congrArg Fin.val hc₂ <;>
              first
              | (left; constructor <;> congr 1 <;> exact Prod.ext (Fin.ext (by omega))
                  (Fin.ext (by omega)))
              | (right; constructor <;> congr 1 <;> exact Prod.ext (Fin.ext (by omega))
                  (Fin.ext (by omega))))
  have hX_inj : Function.Injective (combPosX (L := L)) := by
    rintro (i | ⟨c, r⟩) (j | ⟨c', r'⟩) h <;> simp only [combPosX, Prod.mk.injEq] at h
    · exact congrArg Sum.inl (Fin.ext (by omega))
    · omega
    · omega
    · exact congrArg Sum.inr (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)))
  have hZ_inj : Function.Injective (combPosZ (L := L)) := by
    rintro (i | ⟨c, r⟩) (j | ⟨c', r'⟩) h <;> simp only [combPosZ, Prod.mk.injEq] at h
    · exact congrArg Sum.inl (Fin.ext (by omega))
    · omega
    · omega
    · exact congrArg Sum.inr (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)))
  have hA1_inj : Function.Injective (combPosA1 (L := L)) := by
    rintro (i | ⟨c, r⟩) (j | ⟨c', r'⟩) h <;> simp only [combPosA1, Prod.mk.injEq] at h
    · exact congrArg Sum.inl (Fin.ext (by omega))
    · omega
    · omega
    · exact congrArg Sum.inr (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)))
  have hA2_inj : Function.Injective (combPosA2 (L := L)) := by
    rintro (i | ⟨c, r⟩) (j | ⟨c', r'⟩) h <;> simp only [combPosA2, Prod.mk.injEq] at h
    · exact congrArg Sum.inl (Fin.ext (by omega))
    · omega
    · omega
    · exact congrArg Sum.inr (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)))
  have hdisj_XZ : ∀ u v : CombVert L, combPosX u ≠ combPosZ v := by
    rintro (i | ⟨c, r⟩) (j | ⟨c', r'⟩) h <;> simp only [combPosX, combPosZ, Prod.mk.injEq] at h <;>
      omega
  have hdisj_XW : ∀ (u : CombVert L) (e : (combTree L).edgeSet), combPosX u ≠ combPosW e := by
    intro u e h
    have hw := hW_form e; rw [← h] at hw
    cases u with
    | inl i => simp [combPosX] at hw
    | inr p => rcases p with ⟨c, r⟩; simp [combPosX] at hw; omega
  have hdisj_XA1 : ∀ u v : CombVert L, combPosX u ≠ combPosA1 v := by
    rintro (i | ⟨c, r⟩) (j | ⟨c', r'⟩) h <;> simp only [combPosX, combPosA1, Prod.mk.injEq] at h <;>
      omega
  have hdisj_XA2 : ∀ u v : CombVert L, combPosX u ≠ combPosA2 v := by
    rintro (i | ⟨c, r⟩) (j | ⟨c', r'⟩) h <;> simp only [combPosX, combPosA2, Prod.mk.injEq] at h <;>
      omega
  have hdisj_ZW : ∀ (u : CombVert L) (e : (combTree L).edgeSet), combPosZ u ≠ combPosW e := by
    intro u e h
    have hw := hW_form e; rw [← h] at hw
    cases u with
    | inl i => simp [combPosZ] at hw
    | inr p => rcases p with ⟨c, r⟩; simp [combPosZ] at hw; omega
  have hdisj_ZA1 : ∀ u v : CombVert L, combPosZ u ≠ combPosA1 v := by
    rintro (i | ⟨c, r⟩) (j | ⟨c', r'⟩) h <;> simp only [combPosZ, combPosA1, Prod.mk.injEq] at h <;>
      omega
  have hdisj_ZA2 : ∀ u v : CombVert L, combPosZ u ≠ combPosA2 v := by
    rintro (i | ⟨c, r⟩) (j | ⟨c', r'⟩) h <;> simp only [combPosZ, combPosA2, Prod.mk.injEq] at h <;>
      omega
  have hdisj_WA1 : ∀ (e : (combTree L).edgeSet) (v : CombVert L), combPosW e ≠ combPosA1 v := by
    intro e v h
    have hw := hW_form e; rw [h] at hw
    cases v with
    | inl i => simp [combPosA1] at hw
    | inr p => rcases p with ⟨c, r⟩; simp [combPosA1] at hw; omega
  have hdisj_WA2 : ∀ (e : (combTree L).edgeSet) (v : CombVert L), combPosW e ≠ combPosA2 v := by
    intro e v h
    have hw := hW_form e; rw [h] at hw
    cases v with
    | inl i => simp [combPosA2] at hw
    | inr p => rcases p with ⟨c, r⟩; simp [combPosA2] at hw; omega
  have hdisj_A1A2 : ∀ u v : CombVert L, combPosA1 u ≠ combPosA2 v := by
    rintro (i | ⟨c, r⟩) (j | ⟨c', r'⟩) h <;>
      simp only [combPosA1, combPosA2, Prod.mk.injEq] at h <;> omega
  intro j₁ j₂ heq
  dsimp only [combGridPosFn] at heq
  split_ifs at heq with h1a h2a h3a h4a h1b h2b h3b h4b
  all_goals
    first
    | exact absurd heq (hdisj_XZ _ _)
    | exact absurd heq.symm (hdisj_XZ _ _)
    | exact absurd heq (hdisj_XW _ _)
    | exact absurd heq.symm (hdisj_XW _ _)
    | exact absurd heq (hdisj_XA1 _ _)
    | exact absurd heq.symm (hdisj_XA1 _ _)
    | exact absurd heq (hdisj_XA2 _ _)
    | exact absurd heq.symm (hdisj_XA2 _ _)
    | exact absurd heq (hdisj_ZW _ _)
    | exact absurd heq.symm (hdisj_ZW _ _)
    | exact absurd heq (hdisj_ZA1 _ _)
    | exact absurd heq.symm (hdisj_ZA1 _ _)
    | exact absurd heq (hdisj_ZA2 _ _)
    | exact absurd heq.symm (hdisj_ZA2 _ _)
    | exact absurd heq (hdisj_WA1 _ _)
    | exact absurd heq.symm (hdisj_WA1 _ _)
    | exact absurd heq (hdisj_WA2 _ _)
    | exact absurd heq.symm (hdisj_WA2 _ _)
    | exact absurd heq (hdisj_A1A2 _ _)
    | exact absurd heq.symm (hdisj_A1A2 _ _)
    | (have := congrArg Fin.val ((Fintype.equivFin (CombVert L)).symm.injective (hX_inj heq))
       exact Fin.ext (by dsimp at this; omega))
    | (have := congrArg Fin.val ((Fintype.equivFin (CombVert L)).symm.injective (hZ_inj heq))
       exact Fin.ext (by dsimp at this; omega))
    | (have := congrArg Fin.val ((treeEdgeEquiv (combTree L) hT).symm.injective (hW_inj heq))
       exact Fin.ext (by dsimp at this; omega))
    | (have := congrArg Fin.val ((Fintype.equivFin (CombVert L)).symm.injective (hA1_inj heq))
       exact Fin.ext (by dsimp at this; omega))
    | (have := congrArg Fin.val ((Fintype.equivFin (CombVert L)).symm.injective (hA2_inj heq))
       exact Fin.ext (by dsimp at this; omega))

/-- Full 2D grid embedding of all `5 |V| - 1` qubits of `hostCircuit (combTree L)`, landing inside
the horizontal strip `-2 ≤ x ≤ 2 L + 1`. -/
noncomputable def combGridPos (L : ℕ) (hL : 1 ≤ L) :
    Fin (5 * Fintype.card (CombVert L) - 1) ↪ ℤ × ℤ :=
  ⟨combGridPosFn L hL, combGridPosFn_injective L hL⟩

private theorem combGridPos_x_bounds (L : ℕ) (hL : 1 ≤ L)
    (j : Fin (5 * Fintype.card (CombVert L) - 1)) :
    -2 ≤ (combGridPos L hL j).1 ∧ (combGridPos L hL j).1 ≤ 2 * (L : ℤ) + 1 := by
  have hW_bnd : ∀ e : (combTree L).edgeSet,
      -2 ≤ (combPosW e).1 ∧ (combPosW e).1 ≤ 2 * (L : ℤ) + 1 := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      cases u <;> cases v <;> simp only [combPosW, combPosZ, Sym2.lift_mk] <;> omega
  change -2 ≤ (combGridPosFn L hL j).1 ∧ (combGridPosFn L hL j).1 ≤ 2 * (L : ℤ) + 1
  dsimp only [combGridPosFn]
  split_ifs
  · cases ((Fintype.equivFin (CombVert L)).symm _) with
    | inl i => simp [combPosX]; omega
    | inr p => rcases p with ⟨c, r⟩; have := r.2; simp [combPosX]; omega
  · cases ((Fintype.equivFin (CombVert L)).symm _) with
    | inl i => simp [combPosZ]; omega
    | inr p => rcases p with ⟨c, r⟩; have := r.2; simp [combPosZ]; omega
  · exact hW_bnd _
  · cases ((Fintype.equivFin (CombVert L)).symm _) with
    | inl i => simp [combPosA1]; omega
    | inr p => rcases p with ⟨c, r⟩; have := r.2; simp [combPosA1]; omega
  · cases ((Fintype.equivFin (CombVert L)).symm _) with
    | inl i => simp [combPosA2]; omega
    | inr p => rcases p with ⟨c, r⟩; have := r.2; simp [combPosA2]; omega

/-- Every gate of `hostCircuit (combTree L)` is Manhattan-adjacent under `combGridPos L hL`. -/
theorem combGridPos_gridLocal (L : ℕ) (hL : 1 ≤ L) :
    have : Nonempty (CombVert L) := ⟨combRoot L hL⟩
    ∀ g ∈ (hostCircuit (combTree L) (combTree_isTree L hL) 3 (by decide)
        (combTree_degree_le_three L)).toCircuit,
      1 ≤ g.arity → LayeredQuantumCircuit.GateGridLocal (combGridPos L hL) g.wires := by
  have : Nonempty (CombVert L) := ⟨combRoot L hL⟩
  let hT := combTree_isTree L hL
  set n := Fintype.card (CombVert L)
  have hpos : 1 ≤ n := Fintype.card_pos
  have hposX (v : CombVert L) : combGridPos L hL (wireX v) = combPosX v := by
    have h1 : (wireX v).1 < n := by rw [wireX_val]; exact (Fintype.equivFin (CombVert L) v).2
    change combGridPosFn L hL (wireX v) = combPosX v
    dsimp only [combGridPosFn]
    rw [dite_eq_left h1]
    have hfin : (⟨(wireX v).1, h1⟩ : Fin n) = Fintype.equivFin (CombVert L) v :=
      Fin.ext (by dsimp; exact wireX_val v)
    rw [hfin, Equiv.symm_apply_apply]
  have hposZ (v : CombVert L) : combGridPos L hL (wireZ v) = combPosZ v := by
    have hlt := (Fintype.equivFin (CombVert L) v).2
    have h1 : ¬((wireZ v).1 < n) := by rw [wireZ_val]; omega
    have h2 : (wireZ v).1 < 2 * n := by rw [wireZ_val]; omega
    change combGridPosFn L hL (wireZ v) = combPosZ v
    dsimp only [combGridPosFn]
    rw [dite_eq_right h1, dite_eq_left h2]
    have hfin : (⟨(wireZ v).1 - n, by omega⟩ : Fin n) = Fintype.equivFin (CombVert L) v :=
      Fin.ext (by dsimp; rw [wireZ_val]; omega)
    rw [hfin, Equiv.symm_apply_apply]
  have hposW (e : (combTree L).edgeSet) :
      combGridPos L hL (wireW (combTree L) hT e) = combPosW e := by
    have hlt := (treeEdgeEquiv (combTree L) hT e).2
    have h1 : ¬((wireW (combTree L) hT e).1 < n) := by rw [wireW_val]; omega
    have h2 : ¬((wireW (combTree L) hT e).1 < 2 * n) := by rw [wireW_val]; omega
    have h3 : (wireW (combTree L) hT e).1 < 3 * n - 1 := by rw [wireW_val]; omega
    change combGridPosFn L hL (wireW (combTree L) hT e) = combPosW e
    dsimp only [combGridPosFn]
    rw [dite_eq_right h1, dite_eq_right h2, dite_eq_left h3]
    have hfin : (⟨(wireW (combTree L) hT e).1 - 2 * n, by omega⟩ : Fin (n - 1)) =
        treeEdgeEquiv (combTree L) hT e := Fin.ext (by dsimp; rw [wireW_val]; omega)
    rw [hfin, Equiv.symm_apply_apply]
  have hposA1 (v : CombVert L) : combGridPos L hL (wireA1 v) = combPosA1 v := by
    have hlt := (Fintype.equivFin (CombVert L) v).2
    have h1 : ¬((wireA1 v).1 < n) := by rw [wireA1_val]; omega
    have h2 : ¬((wireA1 v).1 < 2 * n) := by rw [wireA1_val]; omega
    have h3 : ¬((wireA1 v).1 < 3 * n - 1) := by rw [wireA1_val]; omega
    have h4 : (wireA1 v).1 < 4 * n - 1 := by rw [wireA1_val]; omega
    change combGridPosFn L hL (wireA1 v) = combPosA1 v
    dsimp only [combGridPosFn]
    rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3, dite_eq_left h4]
    have hfin : (⟨(wireA1 v).1 - (3 * n - 1), by omega⟩ : Fin n) =
        Fintype.equivFin (CombVert L) v := Fin.ext (by dsimp; rw [wireA1_val]; omega)
    rw [hfin, Equiv.symm_apply_apply]
  have hposA2 (v : CombVert L) : combGridPos L hL (wireA2 v) = combPosA2 v := by
    have hlt := (Fintype.equivFin (CombVert L) v).2
    have h1 : ¬((wireA2 v).1 < n) := by rw [wireA2_val]; omega
    have h2 : ¬((wireA2 v).1 < 2 * n) := by rw [wireA2_val]; omega
    have h3 : ¬((wireA2 v).1 < 3 * n - 1) := by rw [wireA2_val]; omega
    have h4 : ¬((wireA2 v).1 < 4 * n - 1) := by rw [wireA2_val]; omega
    change combGridPosFn L hL (wireA2 v) = combPosA2 v
    dsimp only [combGridPosFn]
    rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3, dite_eq_right h4]
    have hfin : (⟨(wireA2 v).1 - (4 * n - 1), by have := (wireA2 v).2; omega⟩ : Fin n) =
        Fintype.equivFin (CombVert L) v := Fin.ext (by dsimp; rw [wireA2_val]; omega)
    rw [hfin, Equiv.symm_apply_apply]
  intro _ g hg _
  rcases mem_hostCircuit_toCircuit_iff (combTree L) hT 3 (by decide)
      (combTree_degree_le_three L) hg with
    ⟨a, rfl⟩ | ⟨v, rfl⟩ | ⟨e, u, hu, rfl⟩ | ⟨v, rfl⟩
  · rw [LayeredQuantumCircuit.gateGridLocal_iff]
    have h1 : (placedH a).arity = 1 := placedH_arity a
    refine ⟨⟨0, by omega⟩, fun i hi ↦ absurd (Fin.ext (by have := i.2; omega)) hi⟩
  · rw [LayeredQuantumCircuit.gateGridLocal_iff]
    change ∃ c : Fin 3, ∀ i : Fin 3, i ≠ c →
      LayeredQuantumCircuit.gridDist
        (combGridPos L hL (emb3 (wireA1 v) (wireA2 v) (wireX v) _ _ _ c))
        (combGridPos L hL (emb3 (wireA1 v) (wireA2 v) (wireX v) _ _ _ i)) = 1
    refine ⟨2, fun i hi ↦ ?_⟩
    fin_cases i
    · simp only [Fin.zero_eta, emb3_two, emb3_zero, hposX, hposA1,
        LayeredQuantumCircuit.gridDist_eq]
      cases v <;> simp [combPosX, combPosA1]
    · simp only [Fin.mk_one, emb3_two, emb3_one, hposX, hposA2,
        LayeredQuantumCircuit.gridDist_eq]
      cases v <;> simp [combPosX, combPosA2]
    · exact absurd rfl hi
  · rw [LayeredQuantumCircuit.gateGridLocal_iff]
    change ∃ c : Fin 2, ∀ i : Fin 2, i ≠ c →
      LayeredQuantumCircuit.gridDist
        (combGridPos L hL (emb2 (wireZ u) (wireW (combTree L) hT e) _ c))
        (combGridPos L hL (emb2 (wireZ u) (wireW (combTree L) hT e) _ i)) = 1
    refine ⟨1, fun i hi ↦ ?_⟩
    fin_cases i
    · simp only [Fin.zero_eta, emb2_one, emb2_zero, hposW, hposZ]
      rcases e with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ a b =>
        rcases Sym2.mem_iff.mp hu with rfl | rfl
        · exact (combPosW_dist_left he).1
        · exact (combPosW_dist_left he).2
    · exact absurd rfl hi
  · rw [LayeredQuantumCircuit.gateGridLocal_iff]
    change ∃ c : Fin 2, ∀ i : Fin 2, i ≠ c →
      LayeredQuantumCircuit.gridDist
        (combGridPos L hL (emb2 (wireX v) (wireZ v) _ c))
        (combGridPos L hL (emb2 (wireX v) (wireZ v) _ i)) = 1
    refine ⟨0, fun i hi ↦ ?_⟩
    fin_cases i
    · exact absurd rfl hi
    · simp only [Fin.mk_one, emb2_zero, emb2_one, hposX, hposZ,
        LayeredQuantumCircuit.gridDist_eq]
      cases v <;> simp [combPosX, combPosZ]

/-- `hostCircuit (combTree L)` is 2D-grid geometrically local. -/
theorem combTree_hostCircuit_isGridLocal2D (L : ℕ) (hL : 1 ≤ L) :
    have : Nonempty (CombVert L) := ⟨combRoot L hL⟩
    (hostCircuit (combTree L) (combTree_isTree L hL) 3 (by decide)
      (combTree_degree_le_three L)).IsGridLocal2D := by
  have : Nonempty (CombVert L) := ⟨combRoot L hL⟩
  rw [LayeredQuantumCircuit.isGridLocal2D_iff]
  exact ⟨combGridPos L hL, combGridPos_gridLocal L hL⟩

/-! ### Parallel `k`-Copy + `r`-Padding 2D-Grid-Local Circuit on `2 N` Qubits -/

private def copyWireFn (n k r : ℕ) (hn : 1 ≤ n) (c : Fin k) (j : Fin (5 * n - 1)) :
    Fin (2 * (k * (3 * n - 1) + r)) :=
  if h : j.1 < 3 * n - 1 then
    ⟨c.1 * (3 * n - 1) + j.1, by
      have hc : c.1 + 1 ≤ k := c.2
      have hmul : (c.1 + 1) * (3 * n - 1) ≤ k * (3 * n - 1) := Nat.mul_le_mul_right _ hc
      rw [Nat.add_mul, one_mul] at hmul
      omega⟩
  else
    ⟨k * (3 * n - 1) + r + c.1 * (2 * n) + (j.1 - (3 * n - 1)), by
      have hc : c.1 + 1 ≤ k := c.2
      have h23 : 2 * n ≤ 3 * n - 1 := by omega
      have hmul1 : (c.1 + 1) * (2 * n) ≤ k * (2 * n) := Nat.mul_le_mul_right _ hc
      have hmul2 : k * (2 * n) ≤ k * (3 * n - 1) := Nat.mul_le_mul_left k h23
      rw [Nat.add_mul, one_mul] at hmul1
      have hj := j.2
      omega⟩

private theorem copyWireFn_injective (n k r : ℕ) (hn : 1 ≤ n) (c : Fin k) :
    Function.Injective (copyWireFn n k r hn c) := by
  intro j₁ j₂ heq
  have hval := congrArg Fin.val heq
  have hc : c.1 + 1 ≤ k := c.2
  have hmul : (c.1 + 1) * (3 * n - 1) ≤ k * (3 * n - 1) := Nat.mul_le_mul_right _ hc
  rw [Nat.add_mul, one_mul] at hmul
  apply Fin.ext
  dsimp only [copyWireFn] at hval
  by_cases h1 : j₁.1 < 3 * n - 1 <;> by_cases h2 : j₂.1 < 3 * n - 1
  · simp only [dite_eq_left h1, dite_eq_left h2] at hval; omega
  · simp only [dite_eq_left h1, dite_eq_right h2] at hval; omega
  · simp only [dite_eq_right h1, dite_eq_left h2] at hval; omega
  · simp only [dite_eq_right h1, dite_eq_right h2] at hval; omega

/-- Wire embedding of copy `c : Fin k` of `hostCircuit (combTree L)` into `Fin (2 * N)` where
`N = k * (3 * |V| - 1) + r`:
outputs `0 .. 3|V|-2` go into `0 .. k*(3|V|-1) - 1`, and ancillas go into `N .. 2*N - 1`. -/
def copyWireEmb (n k r : ℕ) (hn : 1 ≤ n) (c : Fin k) :
    Fin (5 * n - 1) ↪ Fin (2 * (k * (3 * n - 1) + r)) :=
  ⟨copyWireFn n k r hn c, copyWireFn_injective n k r hn c⟩

private theorem copyWireEmb_val (n k r : ℕ) (hn : 1 ≤ n) (c : Fin k) (j : Fin (5 * n - 1)) :
    (copyWireEmb n k r hn c j).1 =
      if j.1 < 3 * n - 1 then c.1 * (3 * n - 1) + j.1
      else k * (3 * n - 1) + r + c.1 * (2 * n) + (j.1 - (3 * n - 1)) := by
  change (copyWireFn n k r hn c j).1 = _
  dsimp only [copyWireFn]
  split_ifs <;> rfl

private theorem copyWireEmb_disjoint (n k r : ℕ) (hn : 1 ≤ n) :
    ((List.finRange k).map (copyWireEmb n k r hn)).Pairwise
      fun e₁ e₂ ↦ ∀ i₁ i₂, e₁ i₁ ≠ e₂ i₂ := by
  rw [List.pairwise_map]
  refine (List.nodup_finRange k).imp fun {c₁ c₂} hne i₁ i₂ heq ↦ ?_
  have hval := congrArg Fin.val heq
  rw [copyWireEmb_val, copyWireEmb_val] at hval
  have hc₁ : c₁.1 + 1 ≤ k := c₁.2
  have hc₂ : c₂.1 + 1 ≤ k := c₂.2
  have hm1 : (c₁.1 + 1) * (3 * n - 1) ≤ k * (3 * n - 1) := Nat.mul_le_mul_right _ hc₁
  have hm2 : (c₂.1 + 1) * (3 * n - 1) ≤ k * (3 * n - 1) := Nat.mul_le_mul_right _ hc₂
  rw [Nat.add_mul, one_mul] at hm1 hm2
  have hi₁ := i₁.2; have hi₂ := i₂.2
  split_ifs at hval with h1 h2 h2
  · have hne' : c₁.1 ≠ c₂.1 := fun h ↦ hne (Fin.ext h)
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · have : (c₁.1 + 1) * (3 * n - 1) ≤ c₂.1 * (3 * n - 1) := Nat.mul_le_mul_right _ hlt
      rw [Nat.add_mul, one_mul] at this; omega
    · have : (c₂.1 + 1) * (3 * n - 1) ≤ c₁.1 * (3 * n - 1) := Nat.mul_le_mul_right _ hgt
      rw [Nat.add_mul, one_mul] at this; omega
  · omega
  · omega
  · have hne' : c₁.1 ≠ c₂.1 := fun h ↦ hne (Fin.ext h)
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · have : (c₁.1 + 1) * (2 * n) ≤ c₂.1 * (2 * n) := Nat.mul_le_mul_right _ hlt
      rw [Nat.add_mul, one_mul] at this; omega
    · have : (c₂.1 + 1) * (2 * n) ≤ c₁.1 * (2 * n) := Nat.mul_le_mul_right _ hgt
      rw [Nat.add_mul, one_mul] at this; omega

/-- Parallel `k`-copy + `r`-padding depth-`7`, 2D-grid-local, `FH_2` quantum circuit on `2 N` qubits
(`N = k * (3 |V| - 1) + r`) for `combTree L`. -/
noncomputable def parallelPadCircuit (L k r : ℕ) (hL : 1 ≤ L) :
    LayeredQuantumCircuit (2 * (k * (3 * Fintype.card (CombVert L) - 1) + r)) :=
  have : Nonempty (CombVert L) := ⟨combRoot L hL⟩
  let n := Fintype.card (CombVert L)
  have hn : 1 ≤ n := Fintype.card_pos
  let base := hostCircuit (combTree L) (combTree_isTree L hL) 3 (by decide)
    (combTree_degree_le_three L)
  let embs := (List.finRange k).map (copyWireEmb n k r hn)
  ⟨base.layers.map fun Lyr ↦ ⟨embs.flatMap fun e ↦ Circuit.mapWires e Lyr.gates, by
    have hpair : ∀ (es : List (Fin (5 * n - 1) ↪ Fin (2 * (k * (3 * n - 1) + r)))),
        es.Pairwise (fun e₁ e₂ ↦ ∀ i₁ i₂, e₁ i₁ ≠ e₂ i₂) →
        (es.flatMap fun e ↦ Circuit.mapWires e Lyr.gates).Pairwise
          (fun g₁ g₂ ↦ ∀ i j, g₁.wires i ≠ g₂.wires j) := by
      intro es hes
      induction es with
      | nil => exact List.Pairwise.nil
      | cons e es ih =>
        obtain ⟨he, hes'⟩ := List.pairwise_cons.mp hes
        rw [List.flatMap_cons, List.pairwise_append]
        refine ⟨?_, ih hes', ?_⟩
        · rw [Circuit.mapWires, List.pairwise_map]
          exact Lyr.disjoint.imp fun h i j heq ↦ h i j (e.injective heq)
        · intro g₁ hg₁ g₂ hg₂ i j heq
          obtain ⟨g₁', _, rfl⟩ := List.mem_map.mp hg₁
          obtain ⟨e', he', hg₂'⟩ := List.mem_flatMap.mp hg₂
          obtain ⟨g₂', _, rfl⟩ := List.mem_map.mp hg₂'
          exact he e' he' (g₁'.wires i) (g₂'.wires j) heq
    exact hpair embs (copyWireEmb_disjoint n k r hn)⟩⟩

private theorem pi_map_coordwise {ι α β : Type*} [Fintype ι] [Finite α] [Finite β]
    (μ : ι → PMF α) (f : α → β) :
    (pi μ).map (fun x i ↦ f (x i)) = pi (fun i ↦ (μ i).map f) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  ext outs
  rw [PMF.map_apply, tsum_fintype, pi_apply]
  have hfactor :
      ∏ c : ι, ((μ c).map f) (outs c) =
        ∑ x : ι → α, ∏ c : ι, if outs c = f (x c) then μ c (x c) else 0 := by
    simp only [PMF.map_apply, tsum_fintype]
    exact Fintype.prod_sum fun c a ↦ if outs c = f a then μ c a else 0
  rw [hfactor]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases h : outs = fun c ↦ f (x c)
  · rw [ite_eq_left h, pi_apply]
    refine Finset.prod_congr rfl fun c _ ↦ ?_
    rw [ite_eq_left (congrFun h c)]
  · rw [ite_eq_right h]
    have hex : ∃ c : ι, outs c ≠ f (x c) := by
      by_contra hall; push Not at hall; exact h (funext hall)
    obtain ⟨c₀, hc₀⟩ := hex
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ c₀) (ite_eq_right hc₀)

/-- Specification of `parallelPadCircuit L k r hL`:
depth `7`, gate set `{H, CS, CNOT, Tof}`, arity `≤ 3`, `FH_2`, 2D-grid-local, and exact marginal
on the first `N = k * (3 |V| - 1) + r` qubits equal to `k` independent copies of
`dHost (combTree L)` concatenated with `r` deterministic `false` bits. -/
theorem parallelPadCircuit_spec (L k r : ℕ) (hL : 1 ≤ L) :
    have : Nonempty (CombVert L) := ⟨combRoot L hL⟩
    let n := Fintype.card (CombVert L)
    let mOut := 3 * n - 1
    let N := k * mOut + r
    let C := parallelPadCircuit L k r hL
    let firstN (s : Fin (2 * N) → Bool) : Fin N → Bool := fun i ↦ s ⟨i.1, by have := i.2; omega⟩
    let packOut (copies : Fin k → Fin mOut → Bool) : Fin N → Bool := fun i ↦
      if h : i.1 < k * mOut then
        have hmpos : 0 < mOut := by have := Fintype.card_pos (α := CombVert L); omega
        copies ⟨i.1 / mOut, (Nat.div_lt_iff_lt_mul hmpos).mpr h⟩ ⟨i.1 % mOut, Nat.mod_lt _ hmpos⟩
      else false
    C.depth = 7 ∧
    C.IsOver paperGateSet ∧
    C.ArityAtMost 3 ∧
    C.IsFourierHierarchy2 ∧
    C.IsGridLocal2D ∧
    (C.sampleZero.map firstN) =
      (pi fun _ : Fin k ↦ (dHost (combTree L)).map (hostOutputEquiv (combTree L)
        (combTree_isTree L hL)).symm).map packOut := by
  have : Nonempty (CombVert L) := ⟨combRoot L hL⟩
  let hT := combTree_isTree L hL
  set n := Fintype.card (CombVert L)
  have hn : 1 ≤ n := Fintype.card_pos
  set mOut := 3 * n - 1
  have hmOut_pos : 0 < mOut := by omega
  set N := k * mOut + r
  set base := hostCircuit (combTree L) hT 3 (by decide) (combTree_degree_le_three L)
  set C := parallelPadCircuit L k r hL
  let firstN (s : Fin (2 * N) → Bool) : Fin N → Bool := fun i ↦ s ⟨i.1, by have := i.2; omega⟩
  let packOut (copies : Fin k → Fin mOut → Bool) : Fin N → Bool := fun i ↦
    if h : i.1 < k * mOut then
      copies ⟨i.1 / mOut, (Nat.div_lt_iff_lt_mul hmOut_pos).mpr h⟩
        ⟨i.1 % mOut, Nat.mod_lt _ hmOut_pos⟩
    else false
  let embs : List (Fin (5 * n - 1) ↪ Fin (2 * N)) :=
    (List.finRange k).map (copyWireEmb n k r hn)
  have hdepth : C.depth = 7 := by
    rw [LayeredQuantumCircuit.depth_eq]
    simp only [C, parallelPadCircuit, List.length_map]
    exact (LayeredQuantumCircuit.depth_eq _).symm.trans
      (hostCircuit_depth (combTree L) hT 3 (by decide) (combTree_degree_le_three L))
  have hisOver : C.IsOver paperGateSet := by
    rw [LayeredQuantumCircuit.isOver_iff]
    intro g hg
    rw [LayeredQuantumCircuit.toCircuit_eq] at hg
    obtain ⟨Lyr, hLyr, hgL⟩ := List.mem_flatMap.mp hg
    obtain ⟨Lyr₀, hLyr₀, rfl⟩ := List.mem_map.mp hLyr
    obtain ⟨e, _, hge⟩ := List.mem_flatMap.mp hgL
    obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hge
    exact LayeredQuantumCircuit.isOver_iff.mp
      (hostCircuit_isOver (combTree L) hT 3 (by decide) (combTree_degree_le_three L)) g₀
      ((LayeredQuantumCircuit.toCircuit_eq _).symm ▸ List.mem_flatMap.mpr ⟨Lyr₀, hLyr₀, hg₀⟩)
  have harity : C.ArityAtMost 3 := by
    rw [LayeredQuantumCircuit.arityAtMost_iff]
    intro g hg
    have hmem := (mem_paperGateSet_iff _).mp (LayeredQuantumCircuit.isOver_iff.mp hisOver g hg)
    rcases hmem with h | h | h | h <;>
      (have := congrArg Sigma.fst h; dsimp at this; omega)
  have hfh2 : C.IsFourierHierarchy2 := by
    rw [LayeredQuantumCircuit.isFourierHierarchy2_iff]
    intro idx hidx h0 hlast g hg
    have hidx' : idx < base.layers.length := by simpa [C, parallelPadCircuit] using hidx
    have hlast' : idx + 1 ≠ base.layers.length := by simpa [C, parallelPadCircuit] using hlast
    have hget : (C.layers[idx]'hidx).gates =
        embs.flatMap fun e ↦ Circuit.mapWires e (base.layers[idx]'hidx').gates := by
      simp [C, parallelPadCircuit, base, embs, n, mOut, N]
    rw [hget] at hg
    obtain ⟨e, _, hge⟩ := List.mem_flatMap.mp hg
    obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hge
    exact LayeredQuantumCircuit.isFourierHierarchy2_iff.mp
      (hostCircuit_isFH2 (combTree L) hT 3 (by decide) (combTree_degree_le_three L))
      idx hidx' h0 hlast' g₀ hg₀
  have hgrid : C.IsGridLocal2D := by
    rw [LayeredQuantumCircuit.isGridLocal2D_iff]
    let stride : ℤ := 2 * (L : ℤ) + 5
    let posFn : Fin (2 * N) → ℤ × ℤ := fun q ↦
      if h1 : q.1 < k * mOut then
        let c := q.1 / mOut
        let j := q.1 % mOut
        let p := combGridPos L hL ⟨j, by have := Nat.mod_lt q.1 hmOut_pos; omega⟩
        (p.1 + stride * (c : ℤ), p.2)
      else if h2 : N ≤ q.1 ∧ q.1 < N + k * (2 * n) then
        let off := q.1 - N
        let c := off / (2 * n)
        let j := off % (2 * n)
        let p := combGridPos L hL ⟨mOut + j, by
          have : 0 < 2 * n := by omega
          have := Nat.mod_lt off this; omega⟩
        (p.1 + stride * (c : ℤ), p.2)
      else (-4, (q.1 : ℤ))
    have hpos_inj : Function.Injective posFn := by
      intro q₁ q₂ heq
      have hxb (j : Fin (5 * n - 1)) : -2 ≤ (combGridPos L hL j).1 ∧
          (combGridPos L hL j).1 ≤ 2 * (L : ℤ) + 1 := combGridPos_x_bounds L hL j
      have hstrip {c₁ c₂ : ℕ} {j₁ j₂ : Fin (5 * n - 1)}
          (h : ((combGridPos L hL j₁).1 + stride * (c₁ : ℤ), (combGridPos L hL j₁).2) =
               ((combGridPos L hL j₂).1 + stride * (c₂ : ℤ), (combGridPos L hL j₂).2)) :
          c₁ = c₂ ∧ j₁ = j₂ := by
        have hx := congrArg Prod.fst h
        have hy := congrArg Prod.snd h
        have hb1 := hxb j₁; have hb2 := hxb j₂
        have hc : c₁ = c₂ := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : (c₁ : ℤ) + 1 ≤ (c₂ : ℤ) := by omega
            have : stride * ((c₁ : ℤ) + 1) ≤ stride * (c₂ : ℤ) :=
              mul_le_mul_of_nonneg_left this (by dsimp [stride]; omega)
            dsimp [stride] at *; linarith
          · have : (c₂ : ℤ) + 1 ≤ (c₁ : ℤ) := by omega
            have : stride * ((c₂ : ℤ) + 1) ≤ stride * (c₁ : ℤ) :=
              mul_le_mul_of_nonneg_left this (by dsimp [stride]; omega)
            dsimp [stride] at *; linarith
        subst hc
        have hp : combGridPos L hL j₁ = combGridPos L hL j₂ := Prod.ext (by linarith) hy
        exact ⟨rfl, (combGridPos L hL).injective hp⟩
      dsimp only [posFn] at heq
      split_ifs at heq with h1a h2a h1b h2b
      · obtain ⟨hc, hj⟩ := hstrip heq
        have hjv : q₁.1 % mOut = q₂.1 % mOut := congrArg Fin.val hj
        apply Fin.ext
        have hq1 := Nat.div_add_mod q₁.1 mOut
        have hq2 := Nat.div_add_mod q₂.1 mOut
        rw [hc, hjv] at hq1
        omega
      · obtain ⟨_, hj⟩ := hstrip heq
        have hjv : q₁.1 % mOut = mOut + (q₂.1 - N) % (2 * n) := congrArg Fin.val hj
        have := Nat.mod_lt q₁.1 hmOut_pos; omega
      · have hx := congrArg Prod.fst heq
        have hb := (hxb ⟨q₁.1 % mOut, by have := Nat.mod_lt q₁.1 hmOut_pos; omega⟩).1
        have hnn : 0 ≤ stride * ((q₁.1 / mOut : ℕ) : ℤ) := by dsimp [stride]; positivity
        omega
      · obtain ⟨_, hj⟩ := hstrip heq
        have hjv : mOut + (q₁.1 - N) % (2 * n) = q₂.1 % mOut := congrArg Fin.val hj
        have := Nat.mod_lt q₂.1 hmOut_pos; omega
      · obtain ⟨hc, hj⟩ := hstrip heq
        have hjv : mOut + (q₁.1 - N) % (2 * n) = mOut + (q₂.1 - N) % (2 * n) := congrArg Fin.val hj
        apply Fin.ext
        have hq1 := Nat.div_add_mod (q₁.1 - N) (2 * n)
        have hq2 := Nat.div_add_mod (q₂.1 - N) (2 * n)
        have hmod : (q₁.1 - N) % (2 * n) = (q₂.1 - N) % (2 * n) := by omega
        rw [hc, hmod] at hq1
        omega
      · have hx := congrArg Prod.fst heq
        have hb := (hxb ⟨mOut + (q₁.1 - N) % (2 * n), by
          have : 0 < 2 * n := by omega
          have := Nat.mod_lt (q₁.1 - N) this; omega⟩).1
        have hnn : 0 ≤ stride * (((q₁.1 - N) / (2 * n) : ℕ) : ℤ) := by dsimp [stride]; positivity
        omega
      · have hx := congrArg Prod.fst heq
        have hb := (hxb ⟨q₂.1 % mOut, by have := Nat.mod_lt q₂.1 hmOut_pos; omega⟩).1
        have hnn : 0 ≤ stride * ((q₂.1 / mOut : ℕ) : ℤ) := by dsimp [stride]; positivity
        omega
      · have hx := congrArg Prod.fst heq
        have hb := (hxb ⟨mOut + (q₂.1 - N) % (2 * n), by
          have : 0 < 2 * n := by omega
          have := Nat.mod_lt (q₂.1 - N) this; omega⟩).1
        have hnn : 0 ≤ stride * (((q₂.1 - N) / (2 * n) : ℕ) : ℤ) := by dsimp [stride]; positivity
        omega
      · have hy := congrArg Prod.snd heq; exact Fin.ext (by omega)
    let posEmb : Fin (2 * N) ↪ ℤ × ℤ := ⟨posFn, hpos_inj⟩
    have hpos_copy (c : Fin k) (j : Fin (5 * n - 1)) :
        posEmb (copyWireEmb n k r hn c j) =
          ((combGridPos L hL j).1 + stride * (c.1 : ℤ), (combGridPos L hL j).2) := by
      dsimp only [posEmb, Function.Embedding.coeFn_mk, posFn]
      have hcv := copyWireEmb_val n k r hn c j
      have hc : c.1 + 1 ≤ k := c.2
      have hmul : (c.1 + 1) * mOut ≤ k * mOut := Nat.mul_le_mul_right _ hc
      have h2n : (c.1 + 1) * (2 * n) ≤ k * (2 * n) := Nat.mul_le_mul_right _ hc
      rw [Nat.add_mul, one_mul] at hmul h2n
      by_cases hj : j.1 < mOut
      · have hval : (copyWireEmb n k r hn c j).1 = c.1 * mOut + j.1 := by
          simpa only [mOut, hj, ↓reduceIte] using hcv
        have h1 : (copyWireEmb n k r hn c j).1 < k * mOut := by omega
        rw [dite_eq_left h1]
        have hdiv : (copyWireEmb n k r hn c j).1 / mOut = c.1 := by
          rw [hval, Nat.mul_comm, Nat.mul_add_div hmOut_pos, Nat.div_eq_of_lt hj, add_zero]
        have hmod : (copyWireEmb n k r hn c j).1 % mOut = j.1 := by
          rw [hval, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
        have hfin : (⟨(copyWireEmb n k r hn c j).1 % mOut, by
            have := Nat.mod_lt (copyWireEmb n k r hn c j).1 hmOut_pos; omega⟩ :
            Fin (5 * n - 1)) = j :=
          Fin.ext (by dsimp; exact hmod)
        simp only [hdiv, hfin]
      · have hval : (copyWireEmb n k r hn c j).1 = N + c.1 * (2 * n) + (j.1 - mOut) := by
          simpa only [mOut, N, hj, ↓reduceIte] using hcv
        have hj2 := j.2
        have hnot1 : ¬((copyWireEmb n k r hn c j).1 < k * mOut) := by omega
        have h2 : N ≤ (copyWireEmb n k r hn c j).1 ∧
            (copyWireEmb n k r hn c j).1 < N + k * (2 * n) := by
          omega
        rw [dite_eq_right hnot1, dite_eq_left h2]
        have hsub : (copyWireEmb n k r hn c j).1 - N = c.1 * (2 * n) + (j.1 - mOut) := by omega
        have hjlt : j.1 - mOut < 2 * n := by omega
        have h2npos : 0 < 2 * n := by omega
        have hdiv : ((copyWireEmb n k r hn c j).1 - N) / (2 * n) = c.1 := by
          rw [hsub, Nat.mul_comm, Nat.mul_add_div h2npos, Nat.div_eq_of_lt hjlt, add_zero]
        have hmod : ((copyWireEmb n k r hn c j).1 - N) % (2 * n) = j.1 - mOut := by
          rw [hsub, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hjlt]
        have hfin : (⟨mOut + ((copyWireEmb n k r hn c j).1 - N) % (2 * n), by
            have := Nat.mod_lt ((copyWireEmb n k r hn c j).1 - N) h2npos; omega⟩ :
            Fin (5 * n - 1)) = j := Fin.ext (by dsimp; rw [hmod]; omega)
        simp only [hdiv, hfin]
    refine ⟨posEmb, fun g hg har ↦ ?_⟩
    rw [LayeredQuantumCircuit.toCircuit_eq] at hg
    obtain ⟨Lyr, hLyr, hgL⟩ := List.mem_flatMap.mp hg
    obtain ⟨Lyr₀, hLyr₀, rfl⟩ := List.mem_map.mp hLyr
    obtain ⟨e, he, hge⟩ := List.mem_flatMap.mp hgL
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp he
    obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hge
    rcases g₀ with ⟨ar, gt, wr⟩
    obtain ⟨ctr, hctr⟩ := LayeredQuantumCircuit.gateGridLocal_iff.mp
      (combGridPos_gridLocal L hL ⟨ar, gt, wr⟩
        ((LayeredQuantumCircuit.toCircuit_eq _).symm ▸ List.mem_flatMap.mpr ⟨Lyr₀, hLyr₀, hg₀⟩) har)
    rw [LayeredQuantumCircuit.gateGridLocal_iff]
    refine ⟨ctr, fun i hi ↦ ?_⟩
    have h1 := hctr i hi
    simp only [PlacedGate.mapWires, LayeredQuantumCircuit.gridDist_eq] at h1 ⊢
    change ((posEmb (copyWireEmb n k r hn c (wr ctr))).1 -
        (posEmb (copyWireEmb n k r hn c (wr i))).1).natAbs +
      ((posEmb (copyWireEmb n k r hn c (wr ctr))).2 -
        (posEmb (copyWireEmb n k r hn c (wr i))).2).natAbs = 1
    rw [hpos_copy, hpos_copy]
    dsimp only
    convert h1 using 2; omega
  refine ⟨hdepth, hisOver, harity, hfh2, hgrid, ?_⟩
  have hembs_disj := copyWireEmb_disjoint n k r hn
  have hmat_eq : Circuit.matrix C.toCircuit =
      Circuit.matrix (embs.flatMap fun e ↦ Circuit.mapWires e base.toCircuit) := by
    rw [LayeredQuantumCircuit.toCircuit_eq]
    simpa only [C, parallelPadCircuit, List.flatMap_map, Function.comp_def, base, embs, n, mOut, N]
      using layered_parallel_matrix_eq base embs hembs_disj
  have hbase_marg :
      base.sampleZero.map (firstHostCoords n) =
        (dHost (combTree L)).map (hostOutputEquiv (combTree L) hT).symm := by
    have hprop := (prop_qnc0 (combTree L) hT 3 (by decide) (combTree_degree_le_three L)).2.2.2.2
    calc base.sampleZero.map (firstHostCoords n)
        = (base.sampleZero.map (hostOutputEquiv (combTree L) hT ∘ firstHostCoords n)).map
            (hostOutputEquiv (combTree L) hT).symm := by
          rw [PMF.map_comp]
          have : (hostOutputEquiv (combTree L) hT).symm ∘
              (hostOutputEquiv (combTree L) hT ∘ firstHostCoords n) = firstHostCoords n := by
            funext s; simp
          rw [this]
      _ = (dHost (combTree L)).map (hostOutputEquiv (combTree L) hT).symm := by rw [hprop]
  let isUsed (q : Fin (2 * N)) : Prop := ∃ c : Fin k, ∃ j : Fin (5 * n - 1),
    copyWireEmb n k r hn c j = q
  let packFull (copies : Fin k → Fin (5 * n - 1) → Bool)
      (rest : {q : Fin (2 * N) // ¬isUsed q} → Bool) : Fin (2 * N) → Bool := fun q ↦
    if h1 : q.1 < k * mOut then
      copies ⟨q.1 / mOut, (Nat.div_lt_iff_lt_mul hmOut_pos).mpr h1⟩
        ⟨q.1 % mOut, by have := Nat.mod_lt q.1 hmOut_pos; omega⟩
    else if h2 : N ≤ q.1 ∧ q.1 < N + k * (2 * n) then
      have h2npos : 0 < 2 * n := by omega
      copies ⟨(q.1 - N) / (2 * n), (Nat.div_lt_iff_lt_mul h2npos).mpr (by omega)⟩
        ⟨mOut + (q.1 - N) % (2 * n), by have := Nat.mod_lt (q.1 - N) h2npos; omega⟩
    else
      rest ⟨q, by
        rintro ⟨c, j, hj⟩
        have hval := congrArg Fin.val hj
        rw [copyWireEmb_val] at hval
        have hc : c.1 + 1 ≤ k := c.2
        have hm : (c.1 + 1) * mOut ≤ k * mOut := Nat.mul_le_mul_right _ hc
        have h2n : (c.1 + 1) * (2 * n) ≤ k * (2 * n) := Nat.mul_le_mul_right _ hc
        rw [Nat.add_mul, one_mul] at hm h2n
        have hj2 := j.2
        dsimp only [mOut, N] at *
        split_ifs at hval <;> omega⟩
  have hused_iff (q : Fin (2 * N)) :
      isUsed q ↔ q.1 < k * mOut ∨ (N ≤ q.1 ∧ q.1 < N + k * (2 * n)) := by
    constructor
    · rintro ⟨c, j, rfl⟩
      rw [copyWireEmb_val]
      have hc : c.1 + 1 ≤ k := c.2
      have hm : (c.1 + 1) * mOut ≤ k * mOut := Nat.mul_le_mul_right _ hc
      have h2n : (c.1 + 1) * (2 * n) ≤ k * (2 * n) := Nat.mul_le_mul_right _ hc
      rw [Nat.add_mul, one_mul] at hm h2n
      have hj2 := j.2
      dsimp only [mOut, N] at *
      split_ifs <;> omega
    · rintro (h1 | ⟨h2a, h2b⟩)
      · refine ⟨⟨q.1 / mOut, (Nat.div_lt_iff_lt_mul hmOut_pos).mpr h1⟩,
          ⟨q.1 % mOut, by have := Nat.mod_lt q.1 hmOut_pos; omega⟩, ?_⟩
        apply Fin.ext
        rw [copyWireEmb_val]
        have hlt : q.1 % mOut < mOut := Nat.mod_lt q.1 hmOut_pos
        dsimp only [mOut] at hlt ⊢
        rw [ite_eq_left hlt]
        have := Nat.div_add_mod q.1 (3 * n - 1); rw [Nat.mul_comm]; omega
      · have h2npos : 0 < 2 * n := by omega
        refine ⟨⟨(q.1 - N) / (2 * n), (Nat.div_lt_iff_lt_mul h2npos).mpr (by omega)⟩,
          ⟨mOut + (q.1 - N) % (2 * n), by have := Nat.mod_lt (q.1 - N) h2npos; omega⟩, ?_⟩
        apply Fin.ext
        rw [copyWireEmb_val]
        have hnot : ¬(mOut + (q.1 - N) % (2 * n) < mOut) := by omega
        dsimp only [mOut, N] at hnot h2a ⊢
        rw [ite_eq_right hnot]
        have hdm := Nat.div_add_mod (q.1 - (k * (3 * n - 1) + r)) (2 * n)
        rw [Nat.mul_comm] at hdm; omega
  let splitFullEquiv : (Fin (2 * N) → Bool) ≃
      (Fin k → Fin (5 * n - 1) → Bool) × ({q : Fin (2 * N) // ¬isUsed q} → Bool) :=
    { toFun := fun s ↦ (fun c j ↦ s (copyWireEmb n k r hn c j), fun q ↦ s q.1)
      invFun := fun p ↦ packFull p.1 p.2
      left_inv := fun s ↦ by
        funext q
        dsimp only [packFull]
        split_ifs with h1 h2
        · congr 1; apply Fin.ext
          rw [copyWireEmb_val]
          have hlt := Nat.mod_lt q.1 hmOut_pos
          dsimp only [mOut] at hlt ⊢
          rw [ite_eq_left hlt]
          have hdm := Nat.div_add_mod q.1 (3 * n - 1); rw [Nat.mul_comm] at hdm; omega
        · congr 1; apply Fin.ext
          rw [copyWireEmb_val]
          have h2npos : 0 < 2 * n := by omega
          have hnot : ¬(mOut + (q.1 - N) % (2 * n) < mOut) := by omega
          dsimp only [mOut, N] at hnot h2 ⊢
          rw [ite_eq_right hnot]
          have hdm := Nat.div_add_mod (q.1 - (k * (3 * n - 1) + r)) (2 * n)
          rw [Nat.mul_comm] at hdm; omega
        · rfl
      right_inv := by
        rintro ⟨copies, rest⟩
        refine Prod.ext (funext fun c ↦ funext fun j ↦ ?_) (funext fun ⟨q, hq⟩ ↦ ?_)
        · dsimp only [packFull]
          have hcv := copyWireEmb_val n k r hn c j
          have hc : c.1 + 1 ≤ k := c.2
          have hm : (c.1 + 1) * mOut ≤ k * mOut := Nat.mul_le_mul_right _ hc
          have h2n : (c.1 + 1) * (2 * n) ≤ k * (2 * n) := Nat.mul_le_mul_right _ hc
          rw [Nat.add_mul, one_mul] at hm h2n
          have hj2 := j.2
          by_cases hj : j.1 < mOut
          · have hval : (copyWireEmb n k r hn c j).1 = c.1 * mOut + j.1 := by
              simpa only [mOut, hj, ↓reduceIte] using hcv
            have h1 : (copyWireEmb n k r hn c j).1 < k * mOut := by omega
            rw [dite_eq_left h1]
            have hdiv : (copyWireEmb n k r hn c j).1 / mOut = c.1 := by
              rw [hval, Nat.mul_comm, Nat.mul_add_div hmOut_pos, Nat.div_eq_of_lt hj, add_zero]
            have hmod : (copyWireEmb n k r hn c j).1 % mOut = j.1 := by
              rw [hval, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
            congr 1
            · exact Fin.ext hdiv
            · exact Fin.ext hmod
          · have hval : (copyWireEmb n k r hn c j).1 = N + c.1 * (2 * n) + (j.1 - mOut) := by
              simpa only [mOut, N, hj, ↓reduceIte] using hcv
            have hnot1 : ¬((copyWireEmb n k r hn c j).1 < k * mOut) := by omega
            have h2 : N ≤ (copyWireEmb n k r hn c j).1 ∧
                (copyWireEmb n k r hn c j).1 < N + k * (2 * n) := by
              omega
            rw [dite_eq_right hnot1, dite_eq_left h2]
            have h2npos : 0 < 2 * n := by omega
            have hsub : (copyWireEmb n k r hn c j).1 - N = c.1 * (2 * n) + (j.1 - mOut) := by omega
            have hjlt : j.1 - mOut < 2 * n := by omega
            have hdiv : ((copyWireEmb n k r hn c j).1 - N) / (2 * n) = c.1 := by
              rw [hsub, Nat.mul_comm, Nat.mul_add_div h2npos, Nat.div_eq_of_lt hjlt, add_zero]
            have hmod : ((copyWireEmb n k r hn c j).1 - N) % (2 * n) = j.1 - mOut := by
              rw [hsub, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hjlt]
            congr 1
            · exact Fin.ext hdiv
            · exact Fin.ext (by dsimp; rw [hmod]; omega)
        · rw [hused_iff, not_or] at hq
          dsimp only [packFull]
          rw [dite_eq_right hq.1, dite_eq_right hq.2] }
  have hsample_eq (s : Fin (2 * N) → Bool) :
      C.sampleZero s =
        if ∀ q : {q : Fin (2 * N) // ¬isUsed q}, s q.1 = false then
          ∏ c : Fin k, base.sampleZero (s ∘ copyWireEmb n k r hn c)
        else 0 := by
    rw [LayeredQuantumCircuit.sampleZero_eq, Circuit.measure_apply, Circuit.run,
      Circuit.eval_ket_apply, hmat_eq,
      Circuit.matrix_flatMap_mapWires base.toCircuit embs hembs_disj]
    have hcond_iff :
        (∀ q : Fin (2 * N), (∀ e ∈ embs, ∀ i, e i ≠ q) → s q = false) ↔
        (∀ q : {q : Fin (2 * N) // ¬isUsed q}, s q.1 = false) := by
      constructor
      · intro h ⟨q, hq⟩
        refine h q fun e he i hi ↦ hq ?_
        obtain ⟨c, _, rfl⟩ := List.mem_map.mp he
        exact ⟨c, i, hi⟩
      · intro h q hq
        refine h ⟨q, ?_⟩
        rintro ⟨c, i, hi⟩
        exact hq _ (List.mem_map.mpr ⟨c, List.mem_finRange c, rfl⟩) i hi
    rw [if_congr hcond_iff rfl rfl]
    split_ifs
    · have hprod_list :
          (embs.map fun (e : Fin (5 * n - 1) ↪ Fin (2 * N)) ↦
              (Circuit.matrix base.toCircuit).val (s ∘ ⇑e) ((fun _ ↦ false) ∘ ⇑e)).prod =
          ∏ c : Fin k, (Circuit.run base.toCircuit (fun _ ↦ false)).ofLp
            (s ∘ ⇑(copyWireEmb n k r hn c)) := by
        simp only [embs, List.map_map, Function.comp_def]
        have hfin : ∀ (l : List (Fin k)) (g : Fin k → ℂ),
            l.Nodup → (l.map g).prod = ∏ c ∈ l.toFinset, g c := by
          intro l g hnd
          induction l with
          | nil => simp
          | cons a l ih =>
            obtain ⟨ha, hnd'⟩ := List.nodup_cons.mp hnd
            rw [List.map_cons, List.prod_cons, List.toFinset_cons,
              Finset.prod_insert (by simpa using ha), ih hnd']
        rw [hfin (List.finRange k) _ (List.nodup_finRange k)]
        have hto : (List.finRange k).toFinset = Finset.univ := by
          ext c; simp
        rw [hto]
        refine Finset.prod_congr rfl fun c _ ↦ ?_
        rw [Circuit.run, Circuit.eval_ket_apply]
      rw [hprod_list, norm_prod, ← Finset.prod_pow,
        ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ by positivity)]
      refine Finset.prod_congr rfl fun c _ ↦ ?_
      rw [LayeredQuantumCircuit.sampleZero_eq, Circuit.measure_apply]
    · simp
  have hC_as_map :
      C.sampleZero =
        (pi fun _ : Fin k ↦ base.sampleZero).map
          (fun copies ↦ splitFullEquiv.symm (copies, fun _ ↦ false)) := by
    ext s
    rw [PMF.map_apply, tsum_fintype, hsample_eq]
    by_cases hoff : ∀ q : {q : Fin (2 * N) // ¬isUsed q}, s q.1 = false
    · rw [ite_eq_left hoff, Finset.sum_eq_single (fun c j ↦ s (copyWireEmb n k r hn c j))]
      · have heq : s = splitFullEquiv.symm ((fun c j ↦ s (copyWireEmb n k r hn c j)),
            fun _ ↦ false) := by
          have : (fun q : {q : Fin (2 * N) // ¬isUsed q} ↦ s q.1) = fun _ ↦ false :=
            funext hoff
          rw [← this]
          exact (splitFullEquiv.symm_apply_apply s).symm
        rw [ite_eq_left heq, pi_apply]
        rfl
      · intro copies _ hne
        rw [ite_eq_right]
        intro hs
        apply hne
        have := congrArg (fun x ↦ (splitFullEquiv x).1) hs
        rw [splitFullEquiv.apply_symm_apply] at this
        exact this.symm
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right hoff]
      symm
      refine Finset.sum_eq_zero fun copies _ ↦ ?_
      rw [ite_eq_right]
      intro hs
      apply hoff
      intro q
      have := congrArg (fun x ↦ (splitFullEquiv x).2 q) hs
      rw [splitFullEquiv.apply_symm_apply] at this
      exact this
  rw [hC_as_map, PMF.map_comp, ← hbase_marg]
  have hcomp : firstN ∘ (fun copies ↦ splitFullEquiv.symm (copies, fun _ ↦ false)) =
      packOut ∘ (fun copies c ↦ firstHostCoords n (copies c)) := by
    funext copies i
    dsimp only [Function.comp_apply, firstN, splitFullEquiv, Equiv.coe_fn_symm_mk, packFull,
      packOut]
    by_cases h1 : i.1 < k * mOut
    · rw [dite_eq_left h1, dite_eq_left h1, firstHostCoords_apply]
    · have hnot2 : ¬(N ≤ i.1 ∧ i.1 < N + k * (2 * n)) := by have := i.2; omega
      rw [dite_eq_right h1, dite_eq_right h1, dite_eq_right hnot2]
  rw [hcomp, ← PMF.map_comp]
  congr 1
  exact pi_map_coordwise (fun _ : Fin k ↦ base.sampleZero) (firstHostCoords n)

end Papers.arxiv_2510_07808
