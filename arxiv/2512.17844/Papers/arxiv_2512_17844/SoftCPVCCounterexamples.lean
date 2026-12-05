module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajni Dabas, Samir Khuller, Emilie Rivkin,
   "Capacitated Partition Vertex Cover and Partition Edge Cover", arXiv:2512.17844,
   https://arxiv.org/abs/2512.17844. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_17844.SoftCPVC

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 2 Proof-Discrepancy Counterexamples (`lem:phi` and `LP-S` Rounding)

This module provides two public, standard-Lean-axioms counterexample theorems documenting
proof-level discrepancies in Section 2 of Dabas–Khuller–Rivkin (`arXiv:2512.17844`):

## Main results

- `lem_phi_l302_counterexample`: verifies on `V = Fin 2` (`f = 2`, `ω = 1`, `k ≡ 2`, `w ≡ 1`,
  `ρ_0 = 1`, `V_1 = {0}`) that the formula `x̃_v = (1 / k_v) ∑_{e ∈ δ(v)} ỹ_{e, v}` written at
  `main.tex:302` violates both `ỹ_{e, v} ≤ x̃_v` and `x̃_{v'} ≥ 1` (`v' ∈ V_ω`), whereas
  `x̃_v = f · x'_v` (used at `main.tex:324, 328` and formalized in `lem_phi`) satisfies all four
  properties of Lemma `lem:phi`.
- `lps_rounding_infeasible_counterexample`: verifies on an 11-vertex graph (`f = 2`, `ω = 1`,
  `ρ_0 = 10`, `OPT = 31`, top-`1` guess `V_1 = {0}`) that even from a strictly optimal `LP-M({0})`
  solution `(x', y')`, a valid `lem:phi` output `(x̃, ỹ, φ)` using `x̃_v = f · x'_v`, and the
  unique optimal basic feasible vertex `α'` of `LP-S` (`≤ ω` fractional entries), the rounded
  multiplicity vector `x̂_v = m̃_v + ⌈α'_v⌉` (`main.tex:360-384`) admits **no** feasible C-PVC
  solution (`thm_CVC1` instead proves the `(f + 1)`-approximation unconditionally via the
  soft-capacitated iterative rounding driver `ir_driver`).
-/

public section

namespace Papers.arxiv_2512_17844

open Finset Matrix

section SoftCPVCCounterexamples

/-- **Public counterexample to the `x̃_v` formula at `main.tex:302`**: On `V = Fin 2` with a single
hyperedge `e₀ = {0, 1}` (`f = 2`), weights `w ≡ 1`, capacities `k ≡ 2`, group requirement `ρ_0 = 1`,
and top-`1` guess `V_1 = {0}`, the optimal `LP-M({0})` solution `x' = (1, 0)`, `y'(e₀, 0) = 1`
gives concentrated `ỹ(e₀, 0) = 1`, for which the formula `x̃_v = (1 / k_v) ∑_{e ∈ δ(v)} ỹ_{e, v}`
yields `x̃_0 = 1/2 < 1`, violating both `ỹ_{e₀, 0} ≤ x̃_0` and the `LP-M` constraint `x̃_0 ≥ 1`. -/
theorem lem_phi_l302_counterexample :
    ∃ (I : CPVCInstance (Fin 2) 1) (Vω : Finset (Fin 2))
      (x' : Fin 2 → ℝ) (y' ytilde : Set (Fin 2) → Fin 2 → ℝ),
      I.rank = 2 ∧
      Vω = {0} ∧
      I.IsLPMFeasible Vω x' y' ∧
      (∀ x y, I.IsLPMFeasible Vω x y → I.fracCost x' ≤ I.fracCost x) ∧
      ytilde = (fun e v ↦ if e = {(0 : Fin 2), 1} ∧ v = 0 then
        min 1 ((I.rank : ℝ) * y' e v) else 0) ∧
      let xtilde_L302 : Fin 2 → ℝ := fun v ↦
        (I.cap v : ℝ)⁻¹ * ∑ e ∈ I.edgeFinset, ytilde e v
      xtilde_L302 0 = 1 / 2 ∧
      ¬ I.IsFracFeasible xtilde_L302 ytilde ∧
      ¬ I.IsLPMFeasible Vω xtilde_L302 ytilde := by
  classical
  let e0 : Set (Fin 2) := {0, 1}
  let H : Hypergraph (Fin 2) :=
    { vertexSet := Set.univ
      edgeSet := {e0}
      subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _ }
  have hne : H.HasNonemptyEdges := fun e he ↦ by
    rw [Set.mem_singleton_iff.1 he]; exact ⟨0, Or.inl rfl⟩
  let I : CPVCInstance (Fin 2) 1 :=
    { H := H
      vertexSet_eq := rfl
      nonempty_edges := hne
      weight _ := 1
      weight_nonneg _ := zero_le_one
      cap _ := 2
      cap_pos _ := by decide
      group _ := 0
      req _ := 1 }
  have he0_card : e0.ncard = 2 := by
    have : e0 = (({0, 1} : Finset (Fin 2)) : Set (Fin 2)) := by ext x; simp [e0]
    rw [this, Set.ncard_coe_finset]; decide
  have hrank : I.rank = 2 := by
    refine le_antisymm ?_ ?_
    · refine I.rank_le_of_forall_card_le ⟨e0, rfl⟩ fun e he ↦ ?_
      rw [Set.mem_singleton_iff.1 he, he0_card]
    · calc (2 : ℕ) = e0.ncard := he0_card.symm
        _ ≤ I.rank := I.card_le_rank rfl
  have hedgeFin : I.edgeFinset = {e0} := by
    ext e; simp [I.mem_edgeFinset, I, H]
  have hgrp0 : I.groupEdges 0 = {e0} := by
    ext e; simp [I.mem_groupEdges, I, H]
  let x' : Fin 2 → ℝ := fun v ↦ if v = 0 then 1 else 0
  let y' : Set (Fin 2) → Fin 2 → ℝ := fun e v ↦ if e = e0 ∧ v = 0 then 1 else 0
  let ytilde : Set (Fin 2) → Fin 2 → ℝ := fun e v ↦
    if e = e0 ∧ v = 0 then min 1 ((I.rank : ℝ) * y' e v) else 0
  have hLPM : I.IsLPMFeasible {0} x' y' := by
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro v; dsimp only [x']; split_ifs <;> norm_num
    · intro e v; dsimp only [y']; split_ifs <;> norm_num
    · intro e v hor
      dsimp only [y']
      split_ifs with h
      · exfalso
        rcases hor with hE | hve
        · exact hE h.1
        · exact hve (h.1 ▸ h.2 ▸ Or.inl rfl)
      · rfl
    · intro e he
      rw [Set.mem_singleton_iff.1 he, Fin.sum_univ_two]
      simp [y']
    · intro g
      obtain rfl : g = 0 := Subsingleton.elim g 0
      rw [hgrp0, Finset.sum_singleton, Fin.sum_univ_two]
      simp [I, y']
    · intro v
      rw [hedgeFin, Finset.sum_singleton]
      fin_cases v <;> simp [I, x', y']
    · intro e he v _
      rw [Set.mem_singleton_iff.1 he]
      fin_cases v <;> simp [x', y']
    · intro v hv; rw [Finset.mem_singleton.1 hv]; simp [x']
    · intro v ⟨_, u, _, hlt⟩; simp [I] at hlt
  have hopt : ∀ x y, I.IsLPMFeasible {0} x y → I.fracCost x' ≤ I.fracCost x := by
    intro x y hf
    have hx0 : 1 ≤ x 0 := hf.one_le_guessed 0 (Finset.mem_singleton_self 0)
    have hx1 : 0 ≤ x 1 := hf.frac.x_nonneg 1
    simp only [CPVCInstance.fracCost_eq_sum, Fin.sum_univ_two, I, x', ↓reduceIte,
      Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, add_zero, one_mul]
    linarith
  refine ⟨I, {0}, x', y', ytilde, hrank, rfl, hLPM, hopt, rfl, ?_, ?_, ?_⟩
  · dsimp only
    rw [hedgeFin, Finset.sum_singleton]
    simp only [I, ytilde, y', hrank, and_self, ↓reduceIte, Nat.cast_ofNat, mul_one]
    norm_num
  · intro hf
    have hle := hf.y_le_x e0 rfl 0 (Or.inl rfl)
    rw [hedgeFin, Finset.sum_singleton] at hle
    simp only [I, ytilde, y', hrank, and_self, ↓reduceIte, Nat.cast_ofNat, mul_one] at hle
    norm_num at hle
  · intro hf
    have hge := hf.one_le_guessed 0 (Finset.mem_singleton_self 0)
    rw [hedgeFin, Finset.sum_singleton] at hge
    simp only [I, ytilde, y', hrank, and_self, ↓reduceIte, Nat.cast_ofNat, mul_one] at hge
    norm_num at hge

/-- Ordered endpoint pairs for the 11-vertex counterexample to `LP-S` rounding
(`main.tex:360-384`). -/
private def lpsCePair : Fin 11 → Fin 11 × Fin 11
  | 0 => (0, 2) | 1 => (0, 3) | 2 => (0, 4) | 3 => (0, 5)
  | 4 => (1, 2) | 5 => (1, 3) | 6 => (1, 4) | 7 => (1, 5) | 8 => (1, 6)
  | 9 => (7, 8) | 10 => (9, 10)

/-- The 11 two-element hyperedges of the `LP-S` rounding counterexample. -/
private def lpsCeEdge (k : Fin 11) : Set (Fin 11) :=
  {(lpsCePair k).1, (lpsCePair k).2}

private theorem lpsCeEdge_inj : Function.Injective lpsCeEdge := by
  have hlt : ∀ k : Fin 11, (lpsCePair k).1.1 < (lpsCePair k).2.1 := by decide
  have hpinj : Function.Injective lpsCePair := by decide
  intro k1 k2 h
  apply hpinj
  have h1a : (lpsCePair k1).1 ∈ lpsCeEdge k2 := h ▸ Or.inl rfl
  have h1b : (lpsCePair k1).2 ∈ lpsCeEdge k2 := h ▸ Or.inr rfl
  simp only [lpsCeEdge, Set.mem_insert_iff, Set.mem_singleton_iff] at h1a h1b
  have hlt1 := hlt k1
  have hlt2 := hlt k2
  rcases h1a with ha | ha <;> rcases h1b with hb | hb
  · exfalso; have := congrArg Fin.val ha; have := congrArg Fin.val hb; omega
  · exact Prod.ext ha hb
  · exfalso; have := congrArg Fin.val ha; have := congrArg Fin.val hb; omega
  · exfalso; have := congrArg Fin.val ha; have := congrArg Fin.val hb; omega

/-- **Public counterexample to the `LP-S` rounding step (`main.tex:360-384`)**: On an 11-vertex
graph (`ω = 1`, `f = 2`, `ρ_0 = 10`, weights `12` on `{0, 1}`, `3` on `{2..6}`, `4` on `{7..10}`,
capacities `4` on `{0, 1}` and `1` elsewhere, 11 edges `E_0 ∪ E_1 ∪ {{7,8}, {9,10}}`), `solOpt`
attains `I.softOpt = 31` with top-`1` guess `V_1 = {0}`. Even with a strictly optimal `LP-M({0})`
solution `(x', y')` (cost `31`), a valid `lem:phi` output `(x̃, ỹ, φ)` using `x̃_v = f · x'_v`,
and the unique optimal basic feasible vertex `α'` of `LP-S` (`α' 1 = 11/12`, `0` elsewhere, having
only `1 ≤ ω` fractional entry), the rounded vector `x̂_v = m̃_v + ⌈α'_v⌉` satisfies
`x̂ 7 = x̂ 8 = x̂ 9 = x̂ 10 = 0`, leaving at most `9 < 10 = ρ_0` coverable edges so **no feasible
C-PVC solution** exists with multiplicity vector `x̂`. -/
theorem lps_rounding_infeasible_counterexample :
    ∃ (I : CPVCInstance (Fin 11) 1) (Vω : Finset (Fin 11))
      (solOpt : CPVCSolution (Fin 11))
      (x' : Fin 11 → ℝ) (y' : Set (Fin 11) → Fin 11 → ℝ)
      (xtilde : Fin 11 → ℝ) (ytilde : Set (Fin 11) → Fin 11 → ℝ)
      (phi : {e : Set (Fin 11) // e ∈ I.H.edgeSet} → Fin 11)
      (α' : Fin 11 → ℝ),
      I.rank = 2 ∧
      I.IsSoftFeasibleSol solOpt ∧
      I.cost solOpt.x = I.softOpt ∧
      Vω = {0} ∧
      (∀ v ∈ Vω, 1 ≤ solOpt.x v) ∧
      (∀ v ∈ I.forbidden Vω, solOpt.x v = 0) ∧
      I.IsLPMFeasible Vω x' y' ∧
      (∀ x y, I.IsLPMFeasible Vω x y → I.fracCost x' ≤ I.fracCost x) ∧
      I.fracCost xtilde = (I.rank : ℝ) * I.fracCost x' ∧
      (∀ e, phi e ∈ e.1) ∧
      I.IsLPMFeasible Vω xtilde ytilde ∧
      (∀ (e : Set (Fin 11)) (he : e ∈ I.H.edgeSet) (v : Fin 11),
        v ≠ phi ⟨e, he⟩ → ytilde e v = 0) ∧
      (∀ (e : Set (Fin 11)) (he : e ∈ I.H.edgeSet),
        ytilde e (phi ⟨e, he⟩) = min 1 ((I.rank : ℝ) * y' e (phi ⟨e, he⟩))) ∧
      xtilde = (fun v ↦ (I.rank : ℝ) * x' v) ∧
      Matrix.IsVertex (lpsMatrix I xtilde ytilde 0) (lpsRhs I Vω xtilde ytilde 0) α' ∧
      IsLPSFeasible I Vω xtilde ytilde 0 α' ∧
      (∀ α, IsLPSFeasible I Vω xtilde ytilde 0 α →
        lpsObj I xtilde ytilde 0 ⬝ᵥ α ≤ lpsObj I xtilde ytilde 0 ⬝ᵥ α') ∧
      (Finset.univ.filter fun v : Fin 11 ↦ 0 < α' v ∧ α' v < 1).card ≤ 1 ∧
      ¬ ∃ sol : CPVCSolution (Fin 11),
        I.IsSoftFeasibleSol sol ∧
        sol.x = fun v ↦ lpsMTilde xtilde v + Nat.ceil (α' v) := by
  classical
  let edgeList : Finset (Set (Fin 11)) := Finset.univ.image lpsCeEdge
  have hlt_pair : ∀ k : Fin 11, (lpsCePair k).1 < (lpsCePair k).2 := by decide
  have hne_pair (k : Fin 11) : (lpsCePair k).1 ≠ (lpsCePair k).2 := (hlt_pair k).ne
  have hsum_edgeList (f : Set (Fin 11) → ℝ) :
      ∑ e ∈ edgeList, f e = ∑ k : Fin 11, f (lpsCeEdge k) :=
    Finset.sum_image fun _ _ _ _ h ↦ lpsCeEdge_inj h
  let H : Hypergraph (Fin 11) :=
    { vertexSet := Set.univ
      edgeSet := (edgeList : Set (Set (Fin 11)))
      subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _ }
  have hne : H.HasNonemptyEdges := by
    intro e he
    rcases Finset.mem_image.1 he with ⟨k, _, rfl⟩
    exact ⟨(lpsCePair k).1, Or.inl rfl⟩
  let wt : Fin 11 → ℝ := fun v ↦
    if v.1 < 2 then 12 else if v.1 < 7 then 3 else 4
  let cp : Fin 11 → ℕ := fun v ↦ if v.1 < 2 then 4 else 1
  let I : CPVCInstance (Fin 11) 1 :=
    { H := H
      vertexSet_eq := rfl
      nonempty_edges := hne
      weight := wt
      weight_nonneg v := by dsimp only [wt]; split_ifs <;> norm_num
      cap := cp
      cap_pos v := by dsimp only [cp]; split_ifs <;> decide
      group _ := 0
      req _ := 10 }
  have hedgeFin : I.edgeFinset = edgeList := by ext e; simp [I.mem_edgeFinset, I, H]
  have hgrp0 : I.groupEdges 0 = edgeList := by ext e; simp [I.mem_groupEdges, I, H]
  have hcard_e (k : Fin 11) : (lpsCeEdge k).ncard = 2 := by
    have hcoe : lpsCeEdge k =
        (({(lpsCePair k).1, (lpsCePair k).2} : Finset (Fin 11)) : Set (Fin 11)) := by
      ext v; simp [lpsCeEdge]
    rw [hcoe, Set.ncard_coe_finset, Finset.card_pair (hne_pair k)]
  have hrank : I.rank = 2 := by
    have he0 : lpsCeEdge 0 ∈ I.H.edgeSet := Finset.mem_image.2 ⟨0, Finset.mem_univ _, rfl⟩
    refine le_antisymm ?_ ?_
    · refine I.rank_le_of_forall_card_le ⟨lpsCeEdge 0, he0⟩ fun e he ↦ ?_
      rcases Finset.mem_image.1 he with ⟨k, _, rfl⟩
      rw [hcard_e k]
    · calc (2 : ℕ) = (lpsCeEdge 0).ncard := (hcard_e 0).symm
        _ ≤ I.rank := I.card_le_rank he0
  -- Universal fractional lower bound `31 ≤ I.fracCost x` for EVERY feasible `(x, y)`!
  have hfrac_lb (x : Fin 11 → ℝ) (y : Set (Fin 11) → Fin 11 → ℝ)
      (hF : I.IsFracFeasible x y) : 31 ≤ I.fracCost x := by
    let E01 : Finset (Set (Fin 11)) := (Finset.univ.filter fun k : Fin 11 ↦ k.1 < 9).image lpsCeEdge
    let EL : Finset (Set (Fin 11)) := (Finset.univ.filter fun k : Fin 11 ↦ 9 ≤ k.1).image lpsCeEdge
    have hpartE : edgeList = E01 ∪ EL := by
      ext e; simp only [edgeList, E01, EL, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨k, rfl⟩
        rcases lt_or_ge k.1 9 with h | h
        · exact Or.inl ⟨k, h, rfl⟩
        · exact Or.inr ⟨k, h, rfl⟩
      · rintro (⟨k, _, rfl⟩ | ⟨k, _, rfl⟩) <;> exact ⟨k, rfl⟩
    have hdisjE : Disjoint E01 EL := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      rcases Finset.mem_image.1 h1 with ⟨k1, hk1, rfl⟩
      rcases Finset.mem_image.1 h2 with ⟨k2, hk2, heq⟩
      have := lpsCeEdge_inj heq
      subst this
      have := (Finset.mem_filter.1 hk1).2
      have := (Finset.mem_filter.1 hk2).2
      omega
    let C1 : ℝ := ∑ e ∈ E01, ∑ v : Fin 11, y e v
    let C2 : ℝ := ∑ e ∈ EL, ∑ v : Fin 11, y e v
    have hC1_le : C1 ≤ 9 := by
      have hcard9 : E01.card = 9 := by
        rw [Finset.card_image_of_injective _ lpsCeEdge_inj]; decide
      calc C1 ≤ ∑ _e ∈ E01, (1 : ℝ) := Finset.sum_le_sum fun e he ↦
              hF.edge_sum_le e (by
                rcases Finset.mem_image.1 he with ⟨k, _, rfl⟩
                exact Finset.mem_image.2 ⟨k, Finset.mem_univ _, rfl⟩)
        _ = 9 := by rw [Finset.sum_const, hcard9]; norm_num
    have hC12 : 10 ≤ C1 + C2 := by
      have hcov := hF.group_cov 0
      rw [hgrp0, hpartE, Finset.sum_union hdisjE] at hcov
      simpa [I, C1, C2] using hcov
    let V01 : Finset (Fin 11) := Finset.univ.filter fun v : Fin 11 ↦ v.1 < 7
    let VL : Finset (Fin 11) := Finset.univ.filter fun v : Fin 11 ↦ 7 ≤ v.1
    have hC1_cap : C1 ≤ ∑ v ∈ V01, (I.cap v : ℝ) * x v := by
      have h1 : C1 = ∑ v ∈ V01, ∑ e ∈ E01, y e v := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e he ↦ ?_
        refine (Finset.sum_subset (Finset.subset_univ V01) fun v _ hvnot ↦ ?_).symm
        apply hF.y_zero e v
        right
        rcases Finset.mem_image.1 he with ⟨k, hk, rfl⟩
        have hk9 : k.1 < 9 := (Finset.mem_filter.1 hk).2
        have hv7 : 7 ≤ v.1 := by
          by_contra hlt; push Not at hlt
          exact hvnot (Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩)
        have hbd : ∀ k : Fin 11, k.1 < 9 →
            (lpsCePair k).1.1 < 7 ∧ (lpsCePair k).2.1 < 7 := by decide
        have := hbd k hk9
        rintro (rfl | rfl) <;> omega
      rw [h1]
      refine Finset.sum_le_sum fun v _ ↦ ?_
      have hsub : E01 ⊆ I.edgeFinset := by
        rw [hedgeFin, hpartE]; exact Finset.subset_union_left
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ ↦ hF.y_nonneg e v).trans
        (hF.cap_le v)
    have hC2_cap : C2 ≤ ∑ v ∈ VL, (I.cap v : ℝ) * x v := by
      have h1 : C2 = ∑ v ∈ VL, ∑ e ∈ EL, y e v := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e he ↦ ?_
        refine (Finset.sum_subset (Finset.subset_univ VL) fun v _ hvnot ↦ ?_).symm
        apply hF.y_zero e v
        right
        rcases Finset.mem_image.1 he with ⟨k, hk, rfl⟩
        have hk9 : 9 ≤ k.1 := (Finset.mem_filter.1 hk).2
        have hv7 : v.1 < 7 := by
          by_contra hge; push Not at hge
          exact hvnot (Finset.mem_filter.2 ⟨Finset.mem_univ _, hge⟩)
        have hbd : ∀ k : Fin 11, 9 ≤ k.1 →
            7 ≤ (lpsCePair k).1.1 ∧ 7 ≤ (lpsCePair k).2.1 := by decide
        have := hbd k hk9
        rintro (rfl | rfl) <;> omega
      rw [h1]
      refine Finset.sum_le_sum fun v _ ↦ ?_
      have hsub : EL ⊆ I.edgeFinset := by
        rw [hedgeFin, hpartE]; exact Finset.subset_union_right
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ ↦ hF.y_nonneg e v).trans
        (hF.cap_le v)
    have hpartV : (Finset.univ : Finset (Fin 11)) = V01 ∪ VL := by
      ext v; simp only [V01, VL, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
        true_iff]; omega
    have hdisjV : Disjoint V01 VL :=
      Finset.disjoint_left.2 fun v h1 h2 ↦ by
        have := (Finset.mem_filter.1 h1).2
        have := (Finset.mem_filter.1 h2).2
        omega
    have hcost_split : I.fracCost x =
        3 * (∑ v ∈ V01, (I.cap v : ℝ) * x v) + 4 * (∑ v ∈ VL, (I.cap v : ℝ) * x v) := by
      rw [CPVCInstance.fracCost_eq_sum]
      conv_lhs => rw [hpartV]
      rw [Finset.sum_union hdisjV, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun v hv ↦ ?_
        have hv7 : v.1 < 7 := (Finset.mem_filter.1 hv).2
        dsimp only [I, wt, cp]
        by_cases hv2 : v.1 < 2
        · simp [hv2]; ring
        · simp [hv2, hv7]
      · refine Finset.sum_congr rfl fun v hv ↦ ?_
        have hv7 : 7 ≤ v.1 := (Finset.mem_filter.1 hv).2
        have hnot2 : ¬ v.1 < 2 := by omega
        have hnot7 : ¬ v.1 < 7 := by omega
        dsimp only [I, wt, cp]
        rw [ite_eq_right hnot2, ite_eq_right hnot7, ite_eq_right hnot2]
        norm_num
    linarith
  -- Optimal integral solution `solOpt`: `x = [1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0]`, cost `31`.
  let assignOpt : Set (Fin 11) → Option (Fin 11) := fun e ↦
    if (0 : Fin 11) ∈ e then some 0
    else if (6 : Fin 11) ∈ e then some 6
    else if (1 : Fin 11) ∈ e then some 1
    else if (7 : Fin 11) ∈ e then some 7
    else none
  let covOpt : Finset (Set (Fin 11)) :=
    (Finset.univ.filter fun k : Fin 11 ↦ k.1 < 10).image lpsCeEdge
  let solOpt : CPVCSolution (Fin 11) :=
    { x := fun v ↦ if v = 0 ∨ v = 1 ∨ v = 6 ∨ v = 7 then 1 else 0
      covered := (covOpt : Set (Set (Fin 11)))
      assign := assignOpt }
  have hassign_eval (k : Fin 11) : assignOpt (lpsCeEdge k) =
      if k.1 < 4 then some 0
      else if k = 8 then some 6
      else if k.1 < 8 then some 1
      else if k = 9 then some 7
      else none := by
    have hdec : ∀ j : Fin 11,
        (if (0 : Fin 11) = (lpsCePair j).1 ∨ 0 = (lpsCePair j).2 then some (0 : Fin 11)
         else if 6 = (lpsCePair j).1 ∨ 6 = (lpsCePair j).2 then some 6
         else if 1 = (lpsCePair j).1 ∨ 1 = (lpsCePair j).2 then some 1
         else if 7 = (lpsCePair j).1 ∨ 7 = (lpsCePair j).2 then some 7
         else none) =
        (if j.1 < 4 then some 0 else if j = 8 then some 6
         else if j.1 < 8 then some 1 else if j = 9 then some 7 else none) := by decide
    simpa only [assignOpt, lpsCeEdge, Set.mem_insert_iff, Set.mem_singleton_iff] using hdec k
  have hsolOpt_feas : I.IsSoftFeasibleSol solOpt := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro e he
      rcases Finset.mem_image.1 he with ⟨k, _, rfl⟩
      exact Finset.mem_image.2 ⟨k, Finset.mem_univ _, rfl⟩
    · intro e he
      rcases Finset.mem_image.1 he with ⟨k, hk, rfl⟩
      have hk10 : k.1 < 10 := (Finset.mem_filter.1 hk).2
      have hmem_dec : ∀ j : Fin 11, j.1 < 10 →
          ((j.1 < 4 → (0 : Fin 11) = (lpsCePair j).1 ∨ 0 = (lpsCePair j).2) ∧
           (j = 8 → (6 : Fin 11) = (lpsCePair j).1 ∨ 6 = (lpsCePair j).2) ∧
           (4 ≤ j.1 ∧ j.1 < 8 → (1 : Fin 11) = (lpsCePair j).1 ∨ 1 = (lpsCePair j).2) ∧
           (j = 9 → (7 : Fin 11) = (lpsCePair j).1 ∨ 7 = (lpsCePair j).2)) := by decide
      have hm := hmem_dec k hk10
      by_cases hk4 : k.1 < 4
      · exact ⟨0, hm.1 hk4, by dsimp only [solOpt]; rw [hassign_eval k, ite_eq_left hk4]⟩
      · by_cases hk8eq : k = 8
        · exact ⟨6, hm.2.1 hk8eq, by
            dsimp only [solOpt]; rw [hassign_eval k, ite_eq_right hk4, ite_eq_left hk8eq]⟩
        · by_cases hk8 : k.1 < 8
          · exact ⟨1, hm.2.2.1 ⟨by omega, hk8⟩, by
              dsimp only [solOpt]
              rw [hassign_eval k, ite_eq_right hk4, ite_eq_right hk8eq, ite_eq_left hk8]⟩
          · have hk9 : k = 9 := by omega
            exact ⟨7, hm.2.2.2 hk9, by
              dsimp only [solOpt]
              rw [hassign_eval k, ite_eq_right hk4, ite_eq_right hk8eq, ite_eq_right hk8,
                ite_eq_left hk9]⟩
    · intro v
      have hcard_le (S : Finset (Fin 11)) (hsub : ∀ k : Fin 11, k.1 < 10 →
          assignOpt (lpsCeEdge k) = some v → k ∈ S) :
          {e ∈ solOpt.covered | solOpt.assign e = some v}.ncard ≤ S.card := by
        have hsubE : {e ∈ solOpt.covered | solOpt.assign e = some v} ⊆
            ((S.image lpsCeEdge : Finset (Set (Fin 11))) : Set (Set (Fin 11))) := by
          rintro e ⟨he, ha⟩
          rcases Finset.mem_image.1 he with ⟨k, hk, rfl⟩
          exact Finset.mem_image.2 ⟨k, hsub k (Finset.mem_filter.1 hk).2 ha, rfl⟩
        calc {e ∈ solOpt.covered | solOpt.assign e = some v}.ncard
            ≤ ((S.image lpsCeEdge : Finset (Set (Fin 11))) : Set (Set (Fin 11))).ncard :=
              Set.ncard_le_ncard hsubE (Set.toFinite _)
          _ = (S.image lpsCeEdge).card := Set.ncard_coe_finset _
          _ ≤ S.card := Finset.card_image_le
      by_cases hv0 : v = 0
      · subst hv0
        refine (hcard_le (Finset.univ.filter fun k : Fin 11 ↦ k.1 < 4) fun k _ ha ↦ ?_).trans ?_
        · rw [hassign_eval k] at ha
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
          by_contra h4; rw [ite_eq_right h4] at ha; split_ifs at ha <;> simp at ha
        · have h4 : (Finset.univ.filter fun k : Fin 11 ↦ k.1 < 4).card = 4 := by decide
          rw [h4]; simp [solOpt, I, cp]
      · by_cases hv1 : v = 1
        · subst hv1
          refine (hcard_le (Finset.univ.filter fun k : Fin 11 ↦ 4 ≤ k.1 ∧ k.1 < 8)
            fun k _ ha ↦ ?_).trans ?_
          · rw [hassign_eval k] at ha
            refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
            split_ifs at ha <;> simp at ha; omega
          · have h4 : (Finset.univ.filter fun k : Fin 11 ↦ 4 ≤ k.1 ∧ k.1 < 8).card = 4 := by
              decide
            rw [h4]; simp [solOpt, I, cp]
        · by_cases hv6 : v = 6
          · subst hv6
            refine (hcard_le {8} fun k _ ha ↦ ?_).trans ?_
            · rw [hassign_eval k] at ha
              rw [Finset.mem_singleton]
              split_ifs at ha <;> simp at ha; assumption
            · simp [solOpt, I, cp]
          · by_cases hv7 : v = 7
            · subst hv7
              refine (hcard_le {9} fun k _ ha ↦ ?_).trans ?_
              · rw [hassign_eval k] at ha
                rw [Finset.mem_singleton]
                split_ifs at ha <;> simp at ha; assumption
              · simp [solOpt, I, cp]
            · refine (hcard_le ∅ fun k _ ha ↦ ?_).trans (Nat.zero_le _)
              rw [hassign_eval k] at ha
              split_ifs at ha <;> cases ha <;> contradiction
    · intro g
      obtain rfl : g = 0 := Subsingleton.elim g 0
      have heq : {e ∈ solOpt.covered | I.group e = 0} = (covOpt : Set (Set (Fin 11))) := by
        ext e; simp [solOpt, I]
      rw [heq, Set.ncard_coe_finset, Finset.card_image_of_injective _ lpsCeEdge_inj]
      change 10 ≤ (Finset.univ.filter fun k : Fin 11 ↦ k.1 < 10).card
      decide
  have hsolOpt_cost : I.cost solOpt.x = 31 := by
    simp only [CPVCInstance.cost_eq_sum, Fin.sum_univ_succ, Fin.sum_univ_zero, I, wt, solOpt]
    norm_num
  have hsolOpt_opt : I.cost solOpt.x = I.softOpt := by
    obtain ⟨solMin, hMinF, hMinC⟩ := I.exists_softOpt_attained ⟨solOpt, hsolOpt_feas⟩
    have hlb : 31 ≤ I.cost solMin.x := by
      rw [I.cost_eq_fracCost]
      exact hfrac_lb _ _ (I.isFracFeasible_of_softSol hMinF).1
    have hle : I.softOpt ≤ I.cost solOpt.x := I.softOpt_le_cost hsolOpt_feas
    linarith
  have hforb_empty : I.forbidden {0} = ∅ := by
    ext v; simp only [CPVCInstance.mem_forbidden, Finset.mem_singleton,
      exists_eq_left, Set.mem_empty_iff_false, iff_false, not_and]
    intro _
    have h02 : (0 : Fin 11).1 < 2 := by decide
    dsimp only [I, wt]
    rw [ite_eq_left h02]
    split_ifs <;> norm_num
  -- Optimal `LP-M({0})` solution `(x', y')` of cost `31`.
  let x' : Fin 11 → ℝ := fun v ↦
    if v = 0 then 1 else if v = 1 then 5 / 8 else if v.1 < 7 then 1 / 2 else 1 / 4
  let y' : Set (Fin 11) → Fin 11 → ℝ := fun e v ↦
    if e ∈ edgeList then
      if (0 : Fin 11) ∈ e then (if v = 0 then 1 else 0)
      else if (1 : Fin 11) ∈ e then (if v ∈ e then 1 / 2 else 0)
      else (if v ∈ e then 1 / 4 else 0)
    else 0
  have hy'_eval (k v : Fin 11) : y' (lpsCeEdge k) v =
      if k.1 < 4 then (if v = 0 then 1 else 0)
      else if k.1 < 9 then (if v = (lpsCePair k).1 ∨ v = (lpsCePair k).2 then 1 / 2 else 0)
      else (if v = (lpsCePair k).1 ∨ v = (lpsCePair k).2 then 1 / 4 else 0) := by
    have h0_dec : ∀ j : Fin 11, (0 = (lpsCePair j).1 ∨ 0 = (lpsCePair j).2) ↔ j.1 < 4 := by decide
    have h1_dec : ∀ j : Fin 11,
        (1 = (lpsCePair j).1 ∨ 1 = (lpsCePair j).2) ↔ 4 ≤ j.1 ∧ j.1 < 9 := by decide
    have hkE : lpsCeEdge k ∈ edgeList := Finset.mem_image.2 ⟨k, Finset.mem_univ _, rfl⟩
    have h0_iff : (0 : Fin 11) ∈ lpsCeEdge k ↔ k.1 < 4 := by
      simpa only [lpsCeEdge, Set.mem_insert_iff, Set.mem_singleton_iff] using h0_dec k
    have h1_iff : (1 : Fin 11) ∈ lpsCeEdge k ↔ 4 ≤ k.1 ∧ k.1 < 9 := by
      simpa only [lpsCeEdge, Set.mem_insert_iff, Set.mem_singleton_iff] using h1_dec k
    dsimp only [y']
    rw [ite_eq_left hkE]
    by_cases hk4 : k.1 < 4
    · rw [ite_eq_left (h0_iff.2 hk4), ite_eq_left hk4]
    · rw [ite_eq_right (mt h0_iff.1 hk4), ite_eq_right hk4]
      by_cases hk9 : k.1 < 9
      · rw [ite_eq_left (h1_iff.2 ⟨by omega, hk9⟩), ite_eq_left hk9]
        simp only [lpsCeEdge, Set.mem_insert_iff, Set.mem_singleton_iff]
      · rw [ite_eq_right (fun h ↦ hk9 (h1_iff.1 h).2), ite_eq_right hk9]
        simp only [lpsCeEdge, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hLPM' : I.IsLPMFeasible {0} x' y' := by
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro v; dsimp only [x']; split_ifs <;> norm_num
    · intro e v; dsimp only [y']; split_ifs <;> norm_num
    · intro e v hor
      dsimp only [y']
      rcases hor with hE | hve
      · simp only [edgeList, I, H, Finset.mem_coe] at hE
        exact ite_eq_right hE
      · by_cases he : e ∈ edgeList
        · rw [ite_eq_left he]
          by_cases h0 : (0 : Fin 11) ∈ e
          · rw [ite_eq_left h0]
            have hne0 : v ≠ 0 := fun h ↦ hve (h ▸ h0)
            exact ite_eq_right hne0
          · rw [ite_eq_right h0]
            by_cases h1 : (1 : Fin 11) ∈ e
            · rw [ite_eq_left h1, ite_eq_right hve]
            · rw [ite_eq_right h1, ite_eq_right hve]
        · exact ite_eq_right he
    · intro e he
      rcases Finset.mem_image.1 he with ⟨k, _, rfl⟩
      have hterm : ∑ v : Fin 11, y' (lpsCeEdge k) v = if k.1 < 9 then 1 else 1 / 2 := by
        simp_rw [hy'_eval]
        by_cases hk4 : k.1 < 4
        · simp only [hk4, ↓reduceIte, show k.1 < 9 by omega, Finset.sum_ite_eq', Finset.mem_univ]
        · by_cases hk9 : k.1 < 9
          · simp only [hk4, hk9, ↓reduceIte]
            have hne := hne_pair k
            let pairS : Finset (Fin 11) := {(lpsCePair k).1, (lpsCePair k).2}
            rw [← Finset.sum_subset (Finset.subset_univ pairS)
              fun v _ hnot ↦ by
                have hno : ¬ (v = (lpsCePair k).1 ∨ v = (lpsCePair k).2) := by
                  rintro (rfl | rfl)
                  · exact hnot (Finset.mem_insert_self _ _)
                  · exact hnot (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
                exact ite_eq_right hno, Finset.sum_pair hne]
            norm_num
          · simp only [hk4, hk9, ↓reduceIte]
            have hne := hne_pair k
            let pairS : Finset (Fin 11) := {(lpsCePair k).1, (lpsCePair k).2}
            rw [← Finset.sum_subset (Finset.subset_univ pairS)
              fun v _ hnot ↦ by
                have hno : ¬ (v = (lpsCePair k).1 ∨ v = (lpsCePair k).2) := by
                  rintro (rfl | rfl)
                  · exact hnot (Finset.mem_insert_self _ _)
                  · exact hnot (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
                exact ite_eq_right hno, Finset.sum_pair hne]
            norm_num
      rw [hterm]; split_ifs <;> norm_num
    · intro g
      obtain rfl : g = 0 := Subsingleton.elim g 0
      rw [hgrp0, hsum_edgeList]
      have hterm (k : Fin 11) : ∑ v : Fin 11, y' (lpsCeEdge k) v =
          if k.1 < 9 then 1 else 1 / 2 := by
        simp_rw [hy'_eval]
        by_cases hk4 : k.1 < 4
        · simp only [hk4, ↓reduceIte, show k.1 < 9 by omega, Finset.sum_ite_eq', Finset.mem_univ]
        · by_cases hk9 : k.1 < 9
          · simp only [hk4, hk9, ↓reduceIte]
            have hne := hne_pair k
            let pairS : Finset (Fin 11) := {(lpsCePair k).1, (lpsCePair k).2}
            rw [← Finset.sum_subset (Finset.subset_univ pairS)
              fun v _ hnot ↦ by
                have hno : ¬ (v = (lpsCePair k).1 ∨ v = (lpsCePair k).2) := by
                  rintro (rfl | rfl)
                  · exact hnot (Finset.mem_insert_self _ _)
                  · exact hnot (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
                exact ite_eq_right hno, Finset.sum_pair hne]
            norm_num
          · simp only [hk4, hk9, ↓reduceIte]
            have hne := hne_pair k
            let pairS : Finset (Fin 11) := {(lpsCePair k).1, (lpsCePair k).2}
            rw [← Finset.sum_subset (Finset.subset_univ pairS)
              fun v _ hnot ↦ by
                have hno : ¬ (v = (lpsCePair k).1 ∨ v = (lpsCePair k).2) := by
                  rintro (rfl | rfl)
                  · exact hnot (Finset.mem_insert_self _ _)
                  · exact hnot (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
                exact ite_eq_right hno, Finset.sum_pair hne]
            norm_num
      simp only [hterm, Fin.sum_univ_succ, Fin.sum_univ_zero, I]
      norm_num
    · intro v
      rw [hedgeFin, hsum_edgeList]
      let q : Fin 11 → Fin 11 → ℕ := fun k u ↦
        if k.1 < 4 then (if u = 0 then 4 else 0)
        else if k.1 < 9 then (if u = (lpsCePair k).1 ∨ u = (lpsCePair k).2 then 2 else 0)
        else (if u = (lpsCePair k).1 ∨ u = (lpsCePair k).2 then 1 else 0)
      let rhsQ : Fin 11 → ℕ := fun u ↦
        if u = 0 then 16 else if u = 1 then 10 else if u.1 < 7 then 2 else 1
      have hq_le : ∀ u : Fin 11, ∑ k : Fin 11, q k u ≤ rhsQ u := by decide
      have hq_eq (k : Fin 11) : (q k v : ℝ) = 4 * y' (lpsCeEdge k) v := by
        rw [hy'_eval k v]; dsimp only [q]; split_ifs <;> norm_num
      have hrhs_eq : (rhsQ v : ℝ) = 4 * ((I.cap v : ℝ) * x' v) := by
        dsimp only [rhsQ, I, cp, x']
        by_cases h0 : v = 0
        · subst h0; have h02 : (0 : Fin 11).1 < 2 := by decide
          simp only [h02, ↓reduceIte]; norm_num
        · by_cases h1 : v = 1
          · subst h1; have h12 : (1 : Fin 11).1 < 2 := by decide
            simp only [h0, h12, ↓reduceIte]; norm_num
          · have hnot2 : ¬ v.1 < 2 := by omega
            by_cases h7 : v.1 < 7
            · simp only [h0, h1, hnot2, h7, ↓reduceIte]; norm_num
            · simp only [h0, h1, hnot2, h7, ↓reduceIte]; norm_num
      have hcast : ∑ k : Fin 11, (q k v : ℝ) ≤ (rhsQ v : ℝ) := by
        exact_mod_cast hq_le v
      simp_rw [hq_eq, ← Finset.mul_sum] at hcast
      rw [hrhs_eq] at hcast
      linarith
    · intro e he v hve
      rcases Finset.mem_image.1 he with ⟨k, _, rfl⟩
      rw [hy'_eval k v]
      have hx_ge_quarter : (1 / 4 : ℝ) ≤ x' v := by
        dsimp only [x']; split_ifs <;> norm_num
      by_cases hk4 : k.1 < 4
      · rw [ite_eq_left hk4]
        split_ifs with hv0
        · subst hv0; simp [x']
        · linarith
      · rw [ite_eq_right hk4]
        by_cases hk9 : k.1 < 9
        · rw [ite_eq_left hk9]
          have hv7 : v.1 < 7 := by
            have hbd : ∀ j : Fin 11, j.1 < 9 →
                (lpsCePair j).1.1 < 7 ∧ (lpsCePair j).2.1 < 7 := by decide
            have := hbd k hk9
            simp only [lpsCeEdge, Set.mem_insert_iff, Set.mem_singleton_iff] at hve
            rcases hve with rfl | rfl <;> omega
          split_ifs
          · dsimp only [x']; split_ifs <;> norm_num
          · linarith
        · rw [ite_eq_right hk9]
          split_ifs <;> linarith
    · intro v hv; rw [Finset.mem_singleton.1 hv]; simp [x']
    · intro v hv; rw [hforb_empty] at hv; exact False.elim hv
  have hx'_cost : I.fracCost x' = 31 := by
    simp only [CPVCInstance.fracCost_eq_sum, Fin.sum_univ_succ, Fin.sum_univ_zero, I, wt, x']
    norm_num
  have hx'_opt : ∀ x y, I.IsLPMFeasible {0} x y → I.fracCost x' ≤ I.fracCost x := by
    intro x y hf; rw [hx'_cost]; exact hfrac_lb x y hf.frac
  -- Valid `lem:phi` output `(xtilde, ytilde, phi)` with `xtilde = 2 · x'`.
  let phi : {e : Set (Fin 11) // e ∈ I.H.edgeSet} → Fin 11 := fun e ↦
    if (0 : Fin 11) ∈ e.1 then 0
    else if (1 : Fin 11) ∈ e.1 then 1
    else if (7 : Fin 11) ∈ e.1 then 7
    else 9
  have hphi_mem (e : {e : Set (Fin 11) // e ∈ I.H.edgeSet}) : phi e ∈ e.1 := by
    rcases Finset.mem_image.1 e.2 with ⟨k, _, hk⟩
    have h1 : phi e = if (0 : Fin 11) ∈ lpsCeEdge k then 0
        else if (1 : Fin 11) ∈ lpsCeEdge k then 1
        else if (7 : Fin 11) ∈ lpsCeEdge k then 7 else 9 := by simp [phi, hk]
    rw [h1, ← hk]
    fin_cases k <;> simp [lpsCeEdge, lpsCePair]
  let xtilde : Fin 11 → ℝ := fun v ↦ (I.rank : ℝ) * x' v
  let ytilde : Set (Fin 11) → Fin 11 → ℝ := fun e v ↦
    if he : e ∈ I.H.edgeSet then
      if v = phi ⟨e, he⟩ then min 1 ((I.rank : ℝ) * y' e v) else 0
    else 0
  have hytilde_eval (k v : Fin 11) : ytilde (lpsCeEdge k) v =
      if k.1 < 4 then (if v = 0 then 1 else 0)
      else if k.1 < 9 then (if v = 1 then 1 else 0)
      else if k = 9 then (if v = 7 then 1 / 2 else 0)
      else (if v = 9 then 1 / 2 else 0) := by
    have hphi_dec : ∀ j : Fin 11,
        (if (0 : Fin 11) = (lpsCePair j).1 ∨ 0 = (lpsCePair j).2 then (0 : Fin 11)
         else if 1 = (lpsCePair j).1 ∨ 1 = (lpsCePair j).2 then 1
         else if 7 = (lpsCePair j).1 ∨ 7 = (lpsCePair j).2 then 7 else 9) =
        (if j.1 < 4 then 0 else if j.1 < 9 then 1 else if j = 9 then 7 else 9) := by decide
    have h1_fst : ∀ j : Fin 11, 4 ≤ j.1 → j.1 < 9 → (lpsCePair j).1 = 1 := by decide
    have hkE : lpsCeEdge k ∈ I.H.edgeSet := Finset.mem_image.2 ⟨k, Finset.mem_univ _, rfl⟩
    have hphi_k : phi ⟨lpsCeEdge k, hkE⟩ =
        if k.1 < 4 then 0 else if k.1 < 9 then 1 else if k = 9 then 7 else 9 := by
      simpa only [phi, lpsCeEdge, Set.mem_insert_iff, Set.mem_singleton_iff] using hphi_dec k
    dsimp only [ytilde]
    rw [dite_eq_left hkE, hphi_k, hrank, hy'_eval]
    by_cases hk4 : k.1 < 4
    · rw [ite_eq_left hk4, ite_eq_left hk4, ite_eq_left hk4]
      by_cases hv0 : v = 0
      · rw [ite_eq_left hv0, ite_eq_left hv0]; norm_num
      · rw [ite_eq_right hv0, ite_eq_right hv0]
    · rw [ite_eq_right hk4, ite_eq_right hk4, ite_eq_right hk4]
      by_cases hk9 : k.1 < 9
      · rw [ite_eq_left hk9, ite_eq_left hk9, ite_eq_left hk9]
        have hf1 : (lpsCePair k).1 = 1 := h1_fst k (by omega) hk9
        by_cases hv1 : v = 1
        · rw [ite_eq_left hv1, ite_eq_left hv1, ite_eq_left (Or.inl (hv1.trans hf1.symm))]; norm_num
        · rw [ite_eq_right hv1, ite_eq_right hv1]
      · rw [ite_eq_right hk9, ite_eq_right hk9, ite_eq_right hk9]
        by_cases hk9eq : k = 9
        · subst hk9eq
          by_cases hv7 : v = 7
          · subst hv7; simp [lpsCePair]; norm_num
          · simp [hv7]
        · have hk10 : k = 10 := by omega
          subst hk10
          have h10ne9 : (10 : Fin 11) ≠ 9 := by decide
          by_cases hv9 : v = 9
          · subst hv9; simp [h10ne9, lpsCePair]; norm_num
          · simp [h10ne9, hv9]
  have hytilde_le_fy (e : Set (Fin 11)) (v : Fin 11) : ytilde e v ≤ 2 * y' e v := by
    dsimp only [ytilde]
    split_ifs with he hv
    · rw [hrank]; exact (min_le_right _ _).trans_eq (by norm_num)
    · linarith [hLPM'.frac.y_nonneg e v]
    · linarith [hLPM'.frac.y_nonneg e v]
  have hxtilde_cost : I.fracCost xtilde = (I.rank : ℝ) * I.fracCost x' :=
    I.fracCost_const_mul (I.rank : ℝ) x'
  have hLPM_tilde : I.IsLPMFeasible {0} xtilde ytilde := by
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro v; exact mul_nonneg (Nat.cast_nonneg _) (hLPM'.frac.x_nonneg v)
    · intro e v; dsimp only [ytilde]; split_ifs with he hv
      · exact le_min zero_le_one (mul_nonneg (Nat.cast_nonneg _) (hLPM'.frac.y_nonneg e v))
      · exact le_rfl
      · exact le_rfl
    · intro e v hor; dsimp only [ytilde]
      rcases hor with he | hve
      · simp [he]
      · split_ifs with he hv
        · exact absurd (hv ▸ hphi_mem ⟨e, he⟩) hve
        · rfl
        · rfl
    · intro e he
      rw [Finset.sum_eq_single (phi ⟨e, he⟩)]
      · simp only [ytilde, he, ↓reduceDIte, ↓reduceIte]; exact min_le_left _ _
      · intro v _ hne; simp [ytilde, he, hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro g
      obtain rfl : g = 0 := Subsingleton.elim g 0
      rw [hgrp0, hsum_edgeList]
      have hterm (k : Fin 11) : ∑ v : Fin 11, ytilde (lpsCeEdge k) v =
          if k.1 < 9 then 1 else 1 / 2 := by
        simp_rw [hytilde_eval]
        fin_cases k <;> simp [Finset.sum_ite_eq']
      simp only [hterm, Fin.sum_univ_succ, Fin.sum_univ_zero, I]
      norm_num
    · intro v
      calc ∑ e ∈ I.edgeFinset, ytilde e v
          ≤ ∑ e ∈ I.edgeFinset, 2 * y' e v := Finset.sum_le_sum fun e _ ↦ hytilde_le_fy e v
        _ = 2 * ∑ e ∈ I.edgeFinset, y' e v := (Finset.mul_sum _ _ _).symm
        _ ≤ 2 * ((I.cap v : ℝ) * x' v) :=
            mul_le_mul_of_nonneg_left (hLPM'.frac.cap_le v) (by norm_num)
        _ = (I.cap v : ℝ) * xtilde v := by dsimp only [xtilde]; rw [hrank]; norm_num; ring
    · intro e he v hve
      have := hLPM'.frac.y_le_x e he v hve
      have := hytilde_le_fy e v
      dsimp only [xtilde]; rw [hrank]; norm_num; linarith
    · intro v hv
      have := hLPM'.one_le_guessed v hv
      dsimp only [xtilde]; rw [hrank]; norm_num; linarith
    · intro v hv; rw [hforb_empty] at hv; exact False.elim hv
  -- Compute `lpsMTilde`, `lpsFTilde`, and `lpsObj` for `(xtilde, ytilde)`.
  have hxt_val (v : Fin 11) : xtilde v =
      if v = 0 then 2 else if v = 1 then 5 / 4 else if v.1 < 7 then 1 else 1 / 2 := by
    dsimp only [xtilde, x']; rw [hrank]; split_ifs <;> norm_num
  have hmt_val (v : Fin 11) : lpsMTilde xtilde v =
      if v = 0 then 2 else if v.1 < 7 then 1 else 0 := by
    rw [lpsMTilde_eq_floor, hxt_val v]
    by_cases h0 : v = 0
    · subst h0; simp only [↓reduceIte]; rw [Nat.floor_eq_iff (by norm_num)]; norm_num
    · by_cases h1 : v = 1
      · subst h1
        have h17 : (1 : Fin 11).1 < 7 := by decide
        simp only [h0, h17, ↓reduceIte]; rw [Nat.floor_eq_iff (by norm_num)]; norm_num
      · by_cases h7 : v.1 < 7
        · simp only [h0, h1, h7, ↓reduceIte]; rw [Nat.floor_eq_iff (by norm_num)]; norm_num
        · simp only [h0, h1, h7, ↓reduceIte]; rw [Nat.floor_eq_iff (by norm_num)]; norm_num
  have hft_val (v : Fin 11) : lpsFTilde xtilde v =
      if v = 1 then 1 / 4 else if v.1 < 7 then 0 else 1 / 2 := by
    rw [lpsFTilde_eq_sub, hxt_val v, hmt_val v]
    by_cases h0 : v = 0
    · subst h0; have h01 : (0 : Fin 11) ≠ 1 := by decide
      have h07 : (0 : Fin 11).1 < 7 := by decide
      simp only [h01, h07, ↓reduceIte]; norm_num
    · by_cases h1 : v = 1
      · subst h1; have h17 : (1 : Fin 11).1 < 7 := by decide
        simp only [h0, h17, ↓reduceIte]; norm_num
      · by_cases h7 : v.1 < 7
        · simp only [h0, h1, h7, ↓reduceIte]; norm_num
        · simp only [h0, h1, h7, ↓reduceIte]; norm_num
  have hbudget_val : ∑ v : Fin 11, I.weight v * lpsFTilde xtilde v = 11 := by
    simp only [hft_val, Fin.sum_univ_succ, Fin.sum_univ_zero, I, wt]
    norm_num
  have hobj_val (v : Fin 11) : lpsObj I xtilde ytilde 0 v =
      if v = 0 then 2 else if v = 1 then 4 else if v = 7 ∨ v = 9 then 1 else 0 := by
    have hmul := cap_mul_lpsGamma_mul_x I hLPM_tilde.frac 0 v
    have hsum_v : ∑ e ∈ I.groupEdges 0, ytilde e v =
        if v = 0 then 4 else if v = 1 then 5 else if v = 7 ∨ v = 9 then 1 / 2 else 0 := by
      rw [hgrp0, hsum_edgeList]
      let p : Fin 11 → Fin 11 → ℕ := fun k u ↦
        if k.1 < 4 then (if u = 0 then 2 else 0)
        else if k.1 < 9 then (if u = 1 then 2 else 0)
        else if k = 9 then (if u = 7 then 1 else 0)
        else (if u = 9 then 1 else 0)
      let rhsP : Fin 11 → ℕ := fun u ↦
        if u = 0 then 8 else if u = 1 then 10 else if u = 7 ∨ u = 9 then 1 else 0
      have hp_eq : ∀ u : Fin 11, ∑ k : Fin 11, p k u = rhsP u := by decide
      have hp_cast : ∑ k : Fin 11, (p k v : ℝ) = (rhsP v : ℝ) := by exact_mod_cast hp_eq v
      have hp_val (k : Fin 11) : (p k v : ℝ) = 2 * ytilde (lpsCeEdge k) v := by
        rw [hytilde_eval k v]; dsimp only [p]; split_ifs <;> norm_num
      simp_rw [hp_val, ← Finset.mul_sum] at hp_cast
      have hrhs_val : (rhsP v : ℝ) = 2 *
          (if v = 0 then 4 else if v = 1 then 5 else if v = 7 ∨ v = 9 then 1 / 2 else 0) := by
        dsimp only [rhsP]; split_ifs <;> norm_num
      linarith
    have heq : lpsObj I xtilde ytilde 0 v * xtilde v = ∑ e ∈ I.groupEdges 0, ytilde e v := hmul
    rw [hsum_v, hxt_val v] at heq
    by_cases h0 : v = 0
    · rw [ite_eq_left h0, ite_eq_left h0] at heq; rw [ite_eq_left h0]; linarith
    · rw [ite_eq_right h0, ite_eq_right h0] at heq; rw [ite_eq_right h0]
      by_cases h1 : v = 1
      · rw [ite_eq_left h1, ite_eq_left h1] at heq; rw [ite_eq_left h1]; linarith
      · rw [ite_eq_right h1, ite_eq_right h1] at heq; rw [ite_eq_right h1]
        by_cases h79 : v = 7 ∨ v = 9
        · have hnot7 : ¬ v.1 < 7 := by rcases h79 with rfl | rfl <;> decide
          rw [ite_eq_left h79, ite_eq_right hnot7] at heq; rw [ite_eq_left h79]; linarith
        · rw [ite_eq_right h79] at heq; rw [ite_eq_right h79]
          split_ifs at heq <;> linarith
  -- Unique optimal extreme point `α'` of `LP-S`: `α' 1 = 11/12`, `0` elsewhere.
  let α' : Fin 11 → ℝ := fun v ↦ if v = 1 then 11 / 12 else 0
  have hα'_wt : ∑ v : Fin 11, I.weight v * α' v = 11 := by
    rw [Finset.sum_eq_single (1 : Fin 11)]
    · have h12 : I.weight 1 = 12 := by simp [I, wt]
      simp only [h12, α', ↓reduceIte]; norm_num
    · intro v _ hne; simp [α', hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hα'_feas : IsLPSFeasible I {0} xtilde ytilde 0 α' := by
    refine ⟨fun g hg ↦ absurd (Subsingleton.elim g 0) hg, ?_, ?_, ?_, ?_⟩
    · rw [hα'_wt, hbudget_val]
    · intro v; dsimp only [α']; split_ifs <;> norm_num
    · intro v; dsimp only [α']; split_ifs <;> norm_num
    · intro v hv; rw [hforb_empty] at hv; exact False.elim hv
  have hα'_vtx :
      Matrix.IsVertex (lpsMatrix I xtilde ytilde 0) (lpsRhs I {0} xtilde ytilde 0) α' := by
    rw [Matrix.isVertex_iff]
    refine ⟨(lpsMatrix_mulVec_le_iff _ _ _ _ _ _).2 hα'_feas, fun d hd ↦ ?_⟩
    have hd_ne1 (v : Fin 11) (hv : v ≠ 1) : d v = 0 := by
      have htight : LPSRow.lb (ω := 1) (g0 := 0) v ∈
          Matrix.tightRows (lpsMatrix I xtilde ytilde 0) (lpsRhs I {0} xtilde ytilde 0) α' := by
        rw [Matrix.mem_tightRows, lpsMatrix_mulVec_lb, lpsRhs_lb]
        simp only [α', ite_eq_right hv, neg_zero]
      have h0 := hd (.lb v) htight
      rw [lpsMatrix_mulVec_lb, neg_eq_zero] at h0
      exact h0
    have hbud_tight : LPSRow.budget (V := Fin 11) (ω := 1) (g0 := 0) ∈
        Matrix.tightRows (lpsMatrix I xtilde ytilde 0) (lpsRhs I {0} xtilde ytilde 0) α' := by
      rw [Matrix.mem_tightRows, lpsMatrix_mulVec_budget, lpsRhs_budget, hbudget_val, hα'_wt]
    have hbud0 := hd .budget hbud_tight
    rw [lpsMatrix_mulVec_budget] at hbud0
    rw [Finset.sum_eq_single (1 : Fin 11)] at hbud0
    · have h12 : I.weight 1 = 12 := by simp [I, wt]
      rw [h12] at hbud0
      have hd1 : d 1 = 0 := by linarith
      funext v
      by_cases hv : v = 1
      · exact hv ▸ hd1
      · exact hd_ne1 v hv
    · intro v _ hne; simp [hd_ne1 v hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hα'_opt : ∀ α, IsLPSFeasible I {0} xtilde ytilde 0 α →
      lpsObj I xtilde ytilde 0 ⬝ᵥ α ≤ lpsObj I xtilde ytilde 0 ⬝ᵥ α' := by
    intro α hα
    have hα'_val : lpsObj I xtilde ytilde 0 ⬝ᵥ α' = 11 / 3 := by
      simp only [dotProduct]
      rw [Finset.sum_eq_single (1 : Fin 11)]
      · have h10 : (1 : Fin 11) ≠ 0 := by decide
        simp only [hobj_val 1, h10, α', ↓reduceIte]; norm_num
      · intro v _ hne; simp [α', hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hα'_val]
    have hpt (v : Fin 11) : lpsObj I xtilde ytilde 0 v * α v ≤ (1 / 3) * (I.weight v * α v) := by
      have hnn := hα.alpha_nonneg v
      have hcoef : lpsObj I xtilde ytilde 0 v ≤ (1 / 3) * I.weight v := by
        rw [hobj_val v]
        by_cases h0 : v = 0
        · subst h0
          have h02 : (0 : Fin 11).1 < 2 := by decide
          simp only [I, wt, h02, ↓reduceIte]; norm_num
        · by_cases h1 : v = 1
          · subst h1
            have h12 : (1 : Fin 11).1 < 2 := by decide
            simp only [h0, I, wt, h12, ↓reduceIte]; norm_num
          · by_cases h79 : v = 7 ∨ v = 9
            · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_left h79]
              dsimp only [I, wt]; split_ifs <;> norm_num
            · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h79]
              linarith [I.weight_nonneg v]
      nlinarith
    calc lpsObj I xtilde ytilde 0 ⬝ᵥ α
        ≤ ∑ v : Fin 11, (1 / 3) * (I.weight v * α v) := Finset.sum_le_sum fun v _ ↦ hpt v
      _ = (1 / 3) * ∑ v : Fin 11, I.weight v * α v := (Finset.mul_sum _ _ _).symm
      _ ≤ (1 / 3) * ∑ v : Fin 11, I.weight v * lpsFTilde xtilde v :=
          mul_le_mul_of_nonneg_left hα.budget (by norm_num)
      _ = 11 / 3 := by rw [hbudget_val]; norm_num
  have hα'_frac_card : (Finset.univ.filter fun v : Fin 11 ↦ 0 < α' v ∧ α' v < 1).card ≤ 1 := by
    have hsub : (Finset.univ.filter fun v : Fin 11 ↦ 0 < α' v ∧ α' v < 1) ⊆ {(1 : Fin 11)} := by
      intro v hv
      have hpos := (Finset.mem_filter.1 hv).2.1
      rw [Finset.mem_singleton]
      by_contra hne
      simp [α', hne] at hpos
    exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)
  -- Rounded vector `x̂ = m̃ + ⌈α'⌉` has `x̂ 7 = x̂ 8 = x̂ 9 = x̂ 10 = 0`, hence is INFEASIBLE!
  have hinfeas : ¬ ∃ sol : CPVCSolution (Fin 11),
      I.IsSoftFeasibleSol sol ∧
      sol.x = fun v ↦ lpsMTilde xtilde v + Nat.ceil (α' v) := by
    rintro ⟨sol, hsol, hsolx⟩
    have hx0_L (v : Fin 11) (hv7 : 7 ≤ v.1) : sol.x v = 0 := by
      rw [hsolx]
      have hne0 : v ≠ 0 := fun h ↦ by subst h; omega
      have hne1 : v ≠ 1 := fun h ↦ by subst h; omega
      have hnot7 : ¬ v.1 < 7 := by omega
      simp [hmt_val v, α', hne0, hne1, hnot7]
    have hsub9 : sol.covered ⊆
        (((Finset.univ.filter fun k : Fin 11 ↦ k.1 < 9).image lpsCeEdge : Finset (Set (Fin 11))) :
          Set (Set (Fin 11))) := by
      intro e he
      have heE : e ∈ edgeList := hsol.covered_subset he
      rcases Finset.mem_image.1 heE with ⟨k, _, rfl⟩
      refine Finset.mem_image.2 ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      by_contra hge
      push Not at hge
      obtain ⟨v, hve, ha⟩ := hsol.valid_assign (lpsCeEdge k) he
      have hbd : ∀ k : Fin 11, 9 ≤ k.1 →
          7 ≤ (lpsCePair k).1.1 ∧ 7 ≤ (lpsCePair k).2.1 := by decide
      have hv7 : 7 ≤ v.1 := by
        have := hbd k hge
        rcases hve with rfl | rfl <;> omega
      have hcap := hsol.cap_bound v
      rw [hx0_L v hv7, zero_mul] at hcap
      have hpos : 0 < {e' ∈ sol.covered | sol.assign e' = some v}.ncard :=
        (Set.ncard_pos (Set.toFinite _)).2 ⟨lpsCeEdge k, he, ha⟩
      omega
    have hpart := hsol.partition_bound 0
    have hcov_le : {e ∈ sol.covered | I.group e = 0}.ncard ≤ 9 := by
      calc {e ∈ sol.covered | I.group e = 0}.ncard
          ≤ sol.covered.ncard := Set.ncard_le_ncard (fun _ h ↦ h.1) (Set.toFinite _)
        _ ≤ (((Finset.univ.filter fun k : Fin 11 ↦ k.1 < 9).image lpsCeEdge :
              Finset (Set (Fin 11))) : Set (Set (Fin 11))).ncard :=
            Set.ncard_le_ncard hsub9 (Set.toFinite _)
        _ = ((Finset.univ.filter fun k : Fin 11 ↦ k.1 < 9).image lpsCeEdge).card :=
            Set.ncard_coe_finset _
        _ ≤ (Finset.univ.filter fun k : Fin 11 ↦ k.1 < 9).card := Finset.card_image_le
        _ = 9 := by decide
    have hreq10 : I.req 0 = 10 := rfl
    omega
  exact ⟨I, {0}, solOpt, x', y', xtilde, ytilde, phi, α',
    hrank, hsolOpt_feas, hsolOpt_opt, rfl,
    fun v hv ↦ by rw [Finset.mem_singleton.1 hv]; simp [solOpt],
    fun v hv ↦ by rw [hforb_empty] at hv; exact False.elim hv,
    hLPM', hx'_opt, hxtilde_cost, hphi_mem, hLPM_tilde,
    fun e he v hne ↦ by simp [ytilde, he, hne],
    fun e he ↦ by simp [ytilde, he],
    rfl, hα'_vtx, hα'_feas, hα'_opt, hα'_frac_card, hinfeas⟩

end SoftCPVCCounterexamples

end Papers.arxiv_2512_17844
