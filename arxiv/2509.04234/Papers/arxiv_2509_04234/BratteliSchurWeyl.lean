/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanjaye Ramgoolam, Michał Studziński,
   "Simple harmonic oscillators from non-semisimple walled Brauer algebras", arXiv:2509.04234
   (v1), https://arxiv.org/abs/2509.04234. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.ClassicalGroups.MixedTensorDimension
public import PaperLib.RepresentationTheory.ClassicalGroups.RationalPieri
public import Papers.arxiv_2509_04234.Defs

import PaperLib.RepresentationTheory.Symmetric.Plancherel
import Mathlib.LinearAlgebra.Trace
import TauCeti.RepresentationTheory.Symmetric.Specht.SumOfSquares

/-!
# Bratteli Path Counting, Mixed Schur–Weyl Character Identities, and Deficit Formulas

Formalizes Sections 2, 3, and Appendix B of `arXiv:2509.04234v1` (L580–666, 990–1020, 2492–2543):
* Bratteli path counting (`\eqref{eq:dimWBA}`): `pathCount_of_le`, `pathCount_eq_stableDim`.
* Admissible paths and Pieri expansions (`\eqref{eq:mixedSW}`, `\eqref{eq:mixedSW1}`):
  `admissiblePathCountAt`, `trace_pow_mul_trace_inv_pow_eq_sum`,
  `char_mixedTensorUnitaryRep_eq_sum`, `trace_pow_eq_sum_partition`.
* Power and dimension-square identities (`\eqref{NstablePowerIds}`, `\eqref{NunstablePowerIds}`,
  `\eqref{eq:Dim1}`, `\eqref{eq:Dim2}`, `\eqref{identityDims}`): `identity_admissible_power`,
  `NstablePowerIds`, `NunstablePowerIds`, `sum_sq_admissiblePathCount_eq_sum_sq_standardCount`,
  `finrank_range_walledBrauerAction_eq_sum_sq_admissiblePathCount`, `deficitDelta_eq_sub`,
  `deficitDelta_eq_sub_standardCount`, `sum_sq_stableDim_eq_factorial`.
-/

public section

namespace Papers.arxiv_2509_04234

open MeasureTheory TauCeti
open scoped Kronecker Nat

/-! ### 1. Bratteli Path Counting (`\eqref{eq:dimWBA}`) -/

section BratteliPathCounting

private def decEqYoungDiagram : DecidableEq YoungDiagram := fun μ ν ↦
  decidable_of_iff (μ.cells = ν.cells) (by simp [YoungDiagram.ext_iff, Finset.ext_iff])
private theorem exists_addCell_of_le_card_succ {a b : YoungDiagram} (hle : a ≤ b)
    (hcard : b.card = a.card + 1) : ∃ c ∈ a.addables, a.addCell c = b :=
  ⟨_, ((YoungDiagram.addablesEquivUpperCover a).symm ⟨⟨b, hcard⟩, hle⟩).2,
    YoungDiagram.addCell_addablesEquivUpperCover_symm a ⟨⟨b, hcard⟩, hle⟩⟩
private theorem sum_dite_eq_sum_subtype {α M : Type*} [Fintype α] [AddCommMonoid M]
    (p : α → Prop) [DecidablePred p] (f : (a : α) → p a → M) :
    (∑ a : α, if h : p a then f a h else 0) = ∑ a : { a : α // p a }, f a.1 a.2 := by
  have h2 : (∑ a ∈ Finset.univ.filter p, if h : p a then f a h else 0) =
      ∑ a : α, if h : p a then f a h else 0 := by
    rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun a _ ↦ by by_cases ha : p a <;> simp [ha]
  rw [← h2, Finset.sum_subtype (Finset.univ.filter p) (p := p) (fun _ ↦ by simp)]
  exact Finset.sum_congr rfl fun a _ ↦ dite_eq_left a.2
private theorem sum_ite_eq_sum_subtype {α M : Type*} [Fintype α] [AddCommMonoid M]
    (p : α → Prop) [DecidablePred p] (f : α → M) :
    (∑ a : α, if p a then f a else 0) = ∑ a : { a : α // p a }, f a.1 :=
  sum_dite_eq_sum_subtype p (fun a _ ↦ f a)
private theorem bratteliPath_heq {m L : ℕ} {a b : NodeAt m L} (hab : a = b)
    {p : BratteliPath m L a} {q : BratteliPath m L b} (hpq : ∀ i, p i = q i) : HEq p q := by
  subst hab; exact heq_of_eq (DFunLike.ext p q hpq)
private theorem bratteliPath_apply_eq_rootNode {m L : ℕ} {a : NodeAt m L} (q : BratteliPath m L a)
    (i : Fin (L + 1)) (hi : (i : ℕ) = 0) :
    (q i).k = (rootNode m).k ∧ (q i).pos = (rootNode m).pos ∧ (q i).neg = (rootNode m).neg := by
  obtain rfl : i = 0 := Fin.ext hi; rw [bratteliPath_apply_zero]; exact ⟨rfl, rfl, rfl⟩
private theorem bratteliPath_apply_eq_last {m L : ℕ} {a : NodeAt m L} (q : BratteliPath m L a)
    (i : Fin (L + 1)) (hi : (i : ℕ) = L) :
    (q i).k = a.k ∧ (q i).pos = a.pos ∧ (q i).neg = a.neg := by
  obtain rfl : i = Fin.last L := Fin.ext hi; rw [bratteliPath_apply_last]; exact ⟨rfl, rfl, rfl⟩
private theorem bratteliEdge_of_cast {m L k : ℕ} (hk : k = L) {a : NodeAt m L}
    {b : NodeAt m (L + 1)} (hab : BratteliEdge m L a b) {a' : NodeAt m k}
    {b' : NodeAt m (k + 1)} (ha' : a'.k = a.k ∧ a'.pos = a.pos ∧ a'.neg = a.neg)
    (hb' : b'.k = b.k ∧ b'.pos = b.pos ∧ b'.neg = b.neg) : BratteliEdge m k a' b' := by
  subst hk; exact (BrauerTriple.ext ha'.1 ha'.2.1 ha'.2.2).symm ▸
    (BrauerTriple.ext hb'.1 hb'.2.1 hb'.2.2).symm ▸ hab
private def bratteliPathSnoc {m L : ℕ} {a : NodeAt m L} {target : NodeAt m (L + 1)}
    (q : BratteliPath m L a) (ha : BratteliEdge m L a target) :
    BratteliPath m (L + 1) target where
  toFun i := if hi : (i : ℕ) < L + 1 then q ⟨i, hi⟩ else target.cast (by omega) (by omega)
  apply_zero' := by
    split_ifs with h0
    · have hq := bratteliPath_apply_eq_rootNode q ⟨_, h0⟩ (by simp)
      exact BrauerTriple.ext hq.1 hq.2.1 hq.2.2
    · simp at h0
  apply_last' := by
    split_ifs with hl
    · simp at hl
    · refine BrauerTriple.ext ?_ ?_ ?_ <;> simp
  step_edge' := fun ⟨k, hk⟩ ↦ by
    split_ifs with hk1 hk2
    · exact bratteliEdge_of_cast rfl (bratteliPath_step_edge q ⟨k, by simp at hk2; omega⟩)
        (by simp) (by simp)
    · have hkL : k = L := by simp at hk2; omega
      exact bratteliEdge_of_cast hkL ha
        (bratteliPath_apply_eq_last q _ (by simp [hkL])) (by simp)
    · simp at hk1; omega
    · simp at hk1; omega
private theorem bratteliPathSnoc_apply_lt {m L : ℕ} {a : NodeAt m L} {target : NodeAt m (L + 1)}
    (q : BratteliPath m L a) (ha : BratteliEdge m L a target) (i : Fin (L + 2))
    (hi : (i : ℕ) < L + 1) : bratteliPathSnoc q ha i = q ⟨i, hi⟩ := dite_eq_left hi
private theorem bratteliPathSnoc_apply_castSucc {m L : ℕ} {a : NodeAt m L}
    {target : NodeAt m (L + 1)} (q : BratteliPath m L a) (ha : BratteliEdge m L a target)
    (i : Fin (L + 1)) : bratteliPathSnoc q ha i.castSucc = q i := dite_eq_left i.isLt
private def bratteliPathSuccEquiv (m L : ℕ) (target : NodeAt m (L + 1)) :
    BratteliPath m (L + 1) target ≃
      Σ a : { a : NodeAt m L // BratteliEdge m L a target }, BratteliPath m L a.1 where
  toFun p := ⟨⟨p (Fin.last L).castSucc, by simpa only [Fin.val_last, Fin.succ_last,
    bratteliPath_apply_last] using bratteliPath_step_edge p (Fin.last L)⟩,
    ⟨fun i ↦ p i.castSucc, p.apply_zero', rfl, fun i ↦ p.step_edge' i.castSucc⟩⟩
  invFun x := bratteliPathSnoc x.2 x.1.2
  left_inv p := DFunLike.ext _ _ fun ⟨k, hk⟩ ↦ by
    by_cases hkl : k < L + 1
    · rw [bratteliPathSnoc_apply_lt _ _ ⟨k, hk⟩ hkl]; rfl
    · obtain rfl : k = L + 1 := by omega
      exact (bratteliPathSnoc _ _).apply_last'.trans p.apply_last'.symm
  right_inv := fun ⟨⟨a, ha⟩, q⟩ ↦ by
    have hfst : bratteliPathSnoc q ha (Fin.last L).castSucc = a := by
      rw [bratteliPathSnoc_apply_castSucc, bratteliPath_apply_last]
    exact Sigma.ext (Subtype.ext hfst)
      (bratteliPath_heq hfst fun i ↦ bratteliPathSnoc_apply_castSucc q ha i)
private theorem nodeAt_le_spec {m L : ℕ} (hL : L ≤ m) (x : NodeAt m L) :
    x.k = 0 ∧ x.neg = ⊥ ∧ x.pos.card = L := by
  have hk : x.k = 0 := by have := x.hk; omega
  have hc : x.neg.card = 0 := by rw [x.card_neg]; omega
  exact ⟨hk, by ext c; simp [Finset.card_eq_zero.mp hc], by rw [x.card_pos]; omega⟩
private def bratteliPathEquivLatticeChain {m L : ℕ} (hL : L ≤ m) (x : NodeAt m L) :
    BratteliPath m L x ≃ YoungDiagram.LatticeChain x.pos :=
  have hx := nodeAt_le_spec hL x
  { toFun := fun p ↦
      let step (j : Fin x.pos.card) := ((bratteliEdge_iff_lt (by omega : (j : ℕ) < m) _ _).mp
        (by have he := p.step_edge' (j.cast hx.2.2); simp only [Fin.val_cast] at he; exact he)).2.2
      ⟨fun j ↦ (p (j.cast (by omega))).pos,
        by rw [show (0 : Fin (x.pos.card + 1)).cast (by omega : x.pos.card + 1 = L + 1) = 0 from
          rfl, bratteliPath_apply_zero, rootNode_pos],
        by rw [show (Fin.last x.pos.card).cast (by omega : x.pos.card + 1 = L + 1) = Fin.last L
          from Fin.ext (by simp), bratteliPath_apply_last], fun j ↦ (step j).1, fun j ↦ (step j).2⟩
    invFun := fun γ ↦
      { toFun := fun i ↦ ⟨0, by omega, γ (i.cast (by omega)), ⊥,
          by rw [γ.card_apply]; dsimp; omega, by simp [YoungDiagram.card]; omega⟩
        apply_zero' := by refine BrauerTriple.ext ?_ ?_ ?_ <;> simp [γ.apply_zero]
        apply_last' := by
          refine BrauerTriple.ext hx.1.symm ?_ hx.2.1.symm; dsimp only
          rw [show (Fin.last L).cast (by omega : L + 1 = x.pos.card + 1) = Fin.last x.pos.card
            from Fin.ext (by simp [hx.2.2]), γ.apply_last]
        step_edge' := fun i ↦ by
          rw [bratteliEdge_iff_lt (by omega : (i : ℕ) < m)]
          exact ⟨rfl, rfl, γ.step_le (i.cast hx.2.2.symm), γ.step_card (i.cast hx.2.2.symm)⟩ }
    left_inv := fun p ↦ DFunLike.ext _ _ fun i ↦ by
      have hpi := nodeAt_le_spec (Nat.le_trans (Nat.le_of_lt_succ i.isLt) hL) (p i)
      exact BrauerTriple.ext hpi.1.symm rfl hpi.2.1.symm
    right_inv := fun _ ↦ DFunLike.ext _ _ fun _ ↦ rfl }

/-- For levels `L ≤ m`, the number of Bratteli paths to `x : NodeAt m L` equals `f^{x₊}`. -/
theorem pathCount_of_le {m L : ℕ} (hL : L ≤ m) (x : NodeAt m L) :
    pathCount m L x = standardCount x.pos := by
  rw [pathCount_def, Fintype.card_congr (bratteliPathEquivLatticeChain hL x),
    TauCeti.StandardYoungTableau.card_latticeChain_eq_standardCount]

private theorem standardCount_bot_eq_one : standardCount (⊥ : YoungDiagram) = 1 := by simp
private theorem pred_eq_corners_sum [DecidableEq YoungDiagram] (m n : ℕ)
    (γ : BrauerTriple m (n + 1)) :
    (∑ a : BrauerTriple m n,
      if γ.k = a.k ∧ γ.pos = a.pos ∧ a.neg ≤ γ.neg ∧ γ.neg.card = a.neg.card + 1 then
        stableDim a else 0) =
      Nat.choose m γ.k * Nat.choose n γ.k * γ.k ! * standardCount γ.pos * standardCount γ.neg := by
  by_cases hkn : n < γ.k
  · rw [Finset.sum_eq_zero fun a _ ↦ ite_eq_right fun h ↦ by have := a.hk; omega,
      Nat.choose_eq_zero_of_lt hkn]; ring
  · have hk_le := Nat.le_of_not_lt hkn; have hk_m := γ.hk.trans (min_le_left m (n + 1))
    have hcard_pos : 0 < γ.neg.card := by rw [γ.card_neg]; omega
    rw [← Finset.sum_filter, TauCeti.standardCount_eq_sum_corners hcard_pos, Finset.mul_sum]; symm
    refine Finset.sum_bij (fun c hc ↦ ⟨γ.k, le_min hk_m hk_le, γ.pos, γ.neg.erase c, γ.card_pos,
        by have := (YoungDiagram.mem_corners.mp hc).card_erase; have := γ.card_neg; omega⟩)
      (fun c hc ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl,
        YoungDiagram.erase_le γ.neg c, (YoungDiagram.mem_corners.mp hc).card_erase.symm⟩)
      (fun c₁ hc₁ c₂ hc₂ heq ↦ by
        have hneg : γ.neg.erase c₁ = γ.neg.erase c₂ := congrArg BrauerTriple.neg heq
        by_contra hne; exact (hneg ▸ YoungDiagram.notMem_erase : c₁ ∉ γ.neg.erase c₂)
          ((YoungDiagram.mem_corners.mp hc₂).mem_erase_iff.mpr
            ⟨(YoungDiagram.mem_corners.mp hc₁).mem, hne⟩))
      (fun a ha ↦ by
        rcases (Finset.mem_filter.mp ha).2 with ⟨hk_eq, hpos_eq, hle, hcard⟩
        obtain ⟨c, hc_mem, hadd⟩ := exists_addCell_of_le_card_succ hle hcard
        have hc_add := YoungDiagram.mem_addables.mp hc_mem
        refine ⟨c, by rw [YoungDiagram.mem_corners, ← hadd]; exact hc_add.isCorner_addCell,
          BrauerTriple.ext hk_eq hpos_eq ?_⟩
        change γ.neg.erase c = a.neg; rw [← hadd, hc_add.erase_addCell])
      (fun _ _ ↦ by rw [stableDim_eq_choose_mul_standardCount])
private theorem pred_eq_addables_sum [DecidableEq YoungDiagram] (m n : ℕ)
    (γ : BrauerTriple m (n + 1)) :
    (∑ a : BrauerTriple m n,
      if γ.k = a.k + 1 ∧ γ.neg = a.neg ∧ γ.pos ≤ a.pos ∧ a.pos.card = γ.pos.card + 1 then
        stableDim a else 0) =
      if γ.k = 0 then 0 else Nat.choose m γ.k * Nat.choose n (γ.k - 1) * γ.k ! *
        standardCount γ.pos * standardCount γ.neg := by
  by_cases hk0 : γ.k = 0
  · rw [ite_eq_left hk0, Finset.sum_eq_zero fun a _ ↦ ite_eq_right fun h ↦ by omega]
  · rw [ite_eq_right hk0]; obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    have hk_le := γ.hk; rw [← Finset.sum_filter]
    have hcard : γ.pos.card + 1 = m - k' := by rw [γ.card_pos]; omega
    trans ∑ c ∈ γ.pos.addables, Nat.choose m k' * Nat.choose n k' * k' ! *
        standardCount (γ.pos.addCell c) * standardCount γ.neg
    · symm; refine Finset.sum_bij (fun c hc ↦ ⟨k', by omega, γ.pos.addCell c, γ.neg,
          by rw [(YoungDiagram.mem_addables.mp hc).card_addCell, γ.card_pos]; omega,
          by rw [γ.card_neg]; omega⟩)
        (fun c hc ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk', rfl,
          YoungDiagram.le_addCell γ.pos c, (YoungDiagram.mem_addables.mp hc).card_addCell⟩)
        (fun c₁ hc₁ c₂ hc₂ heq ↦ by
          have hpos : γ.pos.addCell c₁ = γ.pos.addCell c₂ := congrArg BrauerTriple.pos heq
          have hmem : c₁ ∈ γ.pos.addCell c₂ := hpos ▸ YoungDiagram.mem_addCell_self _ _
          exact ((YoungDiagram.mem_addables.mp hc₂).mem_addCell_iff.mp hmem).resolve_left
            (YoungDiagram.mem_addables.mp hc₁).notMem)
        (fun a ha ↦ by
          rcases (Finset.mem_filter.mp ha).2 with ⟨hk_eq, hneg_eq, hle, hcard⟩
          obtain ⟨c, hc_mem, hadd⟩ := exists_addCell_of_le_card_succ hle hcard
          exact ⟨c, hc_mem, BrauerTriple.ext (by dsimp only; omega) hadd hneg_eq⟩)
        (fun _ _ ↦ by rw [stableDim_eq_choose_mul_standardCount])
    · rw [← Finset.sum_mul, ← Finset.mul_sum, ← YoungDiagram.mul_standardCount_eq_sum_addables,
        hcard, hk', Nat.succ_eq_add_one, Nat.add_sub_cancel]
      calc _ = (Nat.choose m k' * (m - k')) * Nat.choose n k' * k' ! *
            standardCount γ.pos * standardCount γ.neg := by ring
        _ = _ := by rw [← Nat.choose_succ_right_eq, Nat.factorial_succ]; ring

/-- **Bratteli path counting for walled Brauer algebras** (`\eqref{eq:dimWBA}`): the number of
Bratteli paths from `rootNode m` to `toNodeAtEnd m n γ` equals `stableDim γ`. -/
theorem pathCount_eq_stableDim (m n : ℕ) (γ : BrauerTriple m n) :
    pathCount m (m + n) (toNodeAtEnd m n γ) = stableDim γ := by
  induction n with
  | zero =>
    have hk : γ.k = 0 := by have := γ.hk; omega
    have hc : γ.neg.card = 0 := by rw [γ.card_neg]; omega
    rw [pathCount_of_le (Nat.le_of_eq (Nat.add_zero m)), toNodeAtEnd_pos,
      stableDim_eq_choose_mul_standardCount, hk,
      show γ.neg = ⊥ from by ext c; simp [Finset.card_eq_zero.mp hc], standardCount_bot_eq_one]
    simp
  | succ n ih =>
    let _ := decEqYoungDiagram
    have hsplit (a : BrauerTriple m n) :
        (if BratteliEdge m (m + n) (toNodeAtEnd m n a) (toNodeAtEnd m (n + 1) γ) then
          stableDim a else 0) =
          (if γ.k = a.k ∧ γ.pos = a.pos ∧ a.neg ≤ γ.neg ∧ γ.neg.card = a.neg.card + 1 then
            stableDim a else 0) +
          (if γ.k = a.k + 1 ∧ γ.neg = a.neg ∧ γ.pos ≤ a.pos ∧ a.pos.card = γ.pos.card + 1 then
            stableDim a else 0) := by
      have he := bratteliEdge_iff_ge (Nat.le_add_right m n) (toNodeAtEnd m n a)
        (toNodeAtEnd m (n + 1) γ)
      simp only [toNodeAtEnd_k, toNodeAtEnd_pos, toNodeAtEnd_neg] at he
      by_cases h1 : γ.k = a.k ∧ γ.pos = a.pos ∧ a.neg ≤ γ.neg ∧ γ.neg.card = a.neg.card + 1
      · simp [he.mpr (Or.inl h1), h1]
      · by_cases h2 :
            γ.k = a.k + 1 ∧ γ.neg = a.neg ∧ γ.pos ≤ a.pos ∧ a.pos.card = γ.pos.card + 1
        · simp [he.mpr (Or.inr h2), h2]
        · simp [mt he.mp (not_or.mpr ⟨h1, h2⟩), h1, h2]
    trans ∑ a : BrauerTriple m n, if BratteliEdge m (m + n) (toNodeAtEnd m n a)
        (toNodeAtEnd m (n + 1) γ) then stableDim a else 0
    · rw [pathCount_def]; change Fintype.card (BratteliPath m (m + n + 1) _) = _
      rw [Fintype.card_congr (bratteliPathSuccEquiv m (m + n) (toNodeAtEnd m (n + 1) γ)),
        Fintype.card_sigma]; simp_rw [← pathCount_def]
      rw [← sum_dite_eq_sum_subtype _ (fun x _ ↦ pathCount m (m + n) x),
        ← Fintype.sum_equiv (equivNodeAtEnd m n) _ (fun a : BrauerTriple m n ↦
          if BratteliEdge m (m + n) (toNodeAtEnd m n a) (toNodeAtEnd m (n + 1) γ) then
            stableDim a else 0) fun x ↦ ?_]
      have hto : toNodeAtEnd m n (equivNodeAtEnd m n x) = x := by simp [equivNodeAtEnd_apply]
      rw [hto]; split_ifs <;> [simpa only [hto] using ih (equivNodeAtEnd m n x); rfl]
    · simp_rw [hsplit, Finset.sum_add_distrib, pred_eq_corners_sum, pred_eq_addables_sum,
        stableDim_eq_choose_mul_standardCount]
      by_cases hk0 : γ.k = 0
      · simp [hk0]
      · rw [ite_eq_right hk0]; obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero hk0
        simp only [hk', Nat.succ_eq_add_one, Nat.add_sub_cancel, Nat.choose_succ_succ n k']; ring

end BratteliPathCounting

/-! ### 2. Admissible Paths, Mixed Schur–Weyl Character Expansions, and Deficit Identities -/

section AdmissiblePathsAndSchurWeyl

/-- Number of `N`-admissible paths in the Bratteli diagram from `rootNode m` to `x`. -/
noncomputable def admissiblePathCountAt (N m L : ℕ) (x : NodeAt m L) : ℕ :=
  Fintype.card { p : BratteliPath m L x // IsAdmissiblePath N p }

/-- Definitional expansion of `admissiblePathCountAt`. -/
theorem admissiblePathCountAt_def (N m L : ℕ) (x : NodeAt m L) : admissiblePathCountAt N m L x =
    Fintype.card { p : BratteliPath m L x // IsAdmissiblePath N p } := by rfl

/-- At the final layer `L = m + n`, `admissiblePathCountAt` equals `admissiblePathCount`. -/
theorem admissiblePathCountAt_end (N m n : ℕ) (γ : BrauerTriple m n) :
    admissiblePathCountAt N m (m + n) (toNodeAtEnd m n γ) = admissiblePathCount m n N γ := by
  rw [admissiblePathCountAt_def, admissiblePathCount_def]

/-- Inadmissible vertices at level `L` have zero `N`-admissible paths reaching them. -/
theorem admissiblePathCountAt_eq_zero_of_not_isAdmissible {N m L : ℕ} {x : NodeAt m L}
    (hx : ¬ IsAdmissible N x) : admissiblePathCountAt N m L x = 0 := by
  rw [admissiblePathCountAt_def, Fintype.card_eq_zero_iff]; refine ⟨fun ⟨p, hp⟩ ↦ hx ?_⟩
  simpa only [bratteliPath_apply_last] using (isAdmissiblePath_def N p).mp hp (Fin.last L)

/-- Every vertex at level `L = 0` is `rootNode m` and has exactly one `N`-admissible path. -/
theorem admissiblePathCountAt_zero (N m : ℕ) (x : NodeAt m 0) :
    admissiblePathCountAt N m 0 x = 1 := by
  rw [admissiblePathCountAt_def, Fintype.card_eq_one_iff]
  have hx0 := nodeAt_zero_eq_rootNode x
  have hadm : IsAdmissible N (rootNode m) := by simp [isAdmissible_def, ht_def]
  let p₀ : BratteliPath m 0 x :=
    ⟨fun i ↦ (rootNode m).cast (by have := i.isLt; omega) (by have := i.isLt; omega),
      by refine BrauerTriple.ext ?_ ?_ ?_ <;> simp,
      by subst hx0; refine BrauerTriple.ext ?_ ?_ ?_ <;> simp, fun i ↦ Fin.elim0 i⟩
  refine ⟨⟨p₀, (isAdmissiblePath_def N p₀).mpr fun _ ↦ (isAdmissible_cast _ _ N _).mpr hadm⟩,
    fun ⟨p, _⟩ ↦ Subtype.ext (DFunLike.ext _ _ fun i ↦ ?_)⟩
  rw [show i = 0 from Fin.ext (by have := i.isLt; omega), bratteliPath_apply_zero]
  refine BrauerTriple.ext ?_ ?_ ?_ <;> simp [p₀]

private theorem admissiblePath_heq {N m L : ℕ} {a b : NodeAt m L} (hab : a = b)
    {p : { p : BratteliPath m L a // IsAdmissiblePath N p }}
    {q : { q : BratteliPath m L b // IsAdmissiblePath N q }} (hpq : ∀ i, p.1 i = q.1 i) :
    HEq p q := by subst hab; exact heq_of_eq (Subtype.ext (DFunLike.ext p.1 q.1 hpq))
private def admissiblePathSuccEquiv {N m L : ℕ} {y : NodeAt m (L + 1)} (hy : IsAdmissible N y) :
    { p : BratteliPath m (L + 1) y // IsAdmissiblePath N p } ≃
      Σ x : { x : NodeAt m L // BratteliEdge m L x y },
        { q : BratteliPath m L x.1 // IsAdmissiblePath N q } where
  toFun p := let res := bratteliPathSuccEquiv m L y p.1
    ⟨res.1, ⟨res.2, (isAdmissiblePath_def N res.2).mpr fun i ↦
      (isAdmissiblePath_def N p.1).mp p.2 i.castSucc⟩⟩
  invFun z := ⟨bratteliPathSnoc z.2.1 z.1.2, (isAdmissiblePath_def N _).mpr fun i ↦ by
    by_cases hi : (i : ℕ) < L + 1
    · rw [bratteliPathSnoc_apply_lt _ _ i hi]; exact (isAdmissiblePath_def N z.2.1).mp z.2.2 ⟨i, hi⟩
    · obtain rfl : i = Fin.last (L + 1) := Fin.ext (by rw [Fin.val_last]; have := i.isLt; omega)
      rw [bratteliPath_apply_last]; exact hy⟩
  left_inv p := Subtype.ext ((bratteliPathSuccEquiv m L y).left_inv p.1)
  right_inv := fun ⟨⟨a, ha⟩, ⟨q, _⟩⟩ ↦ by
    have hfst : bratteliPathSnoc q ha (Fin.last L).castSucc = a := by
      rw [bratteliPathSnoc_apply_castSucc, bratteliPath_apply_last]
    exact Sigma.ext (Subtype.ext hfst)
      (admissiblePath_heq hfst fun i ↦ bratteliPathSnoc_apply_castSucc q ha i)

/-- One-step Bratteli recurrence for `admissiblePathCountAt`. -/
theorem admissiblePathCountAt_succ (N m L : ℕ) (y : NodeAt m (L + 1)) :
    admissiblePathCountAt N m (L + 1) y =
      if IsAdmissible N y then
        ∑ x : NodeAt m L, if BratteliEdge m L x y then admissiblePathCountAt N m L x else 0
      else 0 := by
  by_cases hy : IsAdmissible N y
  · rw [ite_eq_left hy, admissiblePathCountAt_def, Fintype.card_congr (admissiblePathSuccEquiv hy),
      Fintype.card_sigma]; simp_rw [← admissiblePathCountAt_def]
    exact (sum_dite_eq_sum_subtype (fun x : NodeAt m L ↦ BratteliEdge m L x y)
      (fun x _ ↦ admissiblePathCountAt N m L x)).symm
  · rw [ite_eq_right hy, admissiblePathCountAt_eq_zero_of_not_isAdmissible hy]

/-- In the stable regime `m + n ≤ N`, every `γ : BrauerTriple m n` is `N`-admissible. -/
theorem isAdmissible_of_le (N : ℕ) {m n : ℕ} (hN : m + n ≤ N) (γ : BrauerTriple m n) :
    IsAdmissible N γ := by rw [isAdmissible_def]; have := ht_le_sub_two_mul_k γ; omega

/-- In the stable regime `m + n ≤ N`, `deltaMod m n N γ = 0`. -/
theorem deltaMod_eq_zero_of_le {N m n : ℕ} (hN : m + n ≤ N) (γ : BrauerTriple m n) :
    deltaMod m n N γ = 0 := by
  rw [deltaMod_def, Fintype.card_eq_zero_iff]
  refine ⟨fun ⟨p, hp⟩ ↦ hp ((isAdmissiblePath_def N p).mpr fun i ↦ ?_)⟩
  rw [isAdmissible_def]; have := ht_le_sub_two_mul_k (p i); have := i.isLt; omega

/-- In the stable regime `m + n ≤ N`, every Brauer triple belongs to `Unmod(m, n, N)`. -/
theorem isUnmod_of_le {N m n : ℕ} (hN : m + n ≤ N) (γ : BrauerTriple m n) : IsUnmod m n N γ :=
  (isUnmod_def m n N γ).mpr ⟨isAdmissible_of_le N hN γ, deltaMod_eq_zero_of_le hN γ⟩

/-- Decomposition `admissiblePathCount m n N γ + deltaMod m n N γ = stableDim γ`. -/
theorem admissiblePathCount_add_deltaMod_eq_stableDim (m n N : ℕ) (γ : BrauerTriple m n) :
    admissiblePathCount m n N γ + deltaMod m n N γ = stableDim γ := by
  rw [admissiblePathCount_add_deltaMod, pathCount_eq_stableDim]

/-- For unmodified triples `γ ∈ Unmod(m, n, N)`, `admissiblePathCount m n N γ = stableDim γ`. -/
theorem admissiblePathCount_eq_stableDim_of_isUnmod {m n N : ℕ} {γ : BrauerTriple m n}
    (h : IsUnmod m n N γ) : admissiblePathCount m n N γ = stableDim γ := by
  have hsum := admissiblePathCount_add_deltaMod_eq_stableDim m n N γ
  rwa [((isUnmod_def m n N γ).mp h).2, add_zero] at hsum

/-- In the stable regime `m + n ≤ N`, `admissiblePathCount m n N γ = stableDim γ`. -/
theorem admissiblePathCount_eq_stableDim_of_le {N m n : ℕ} (hN : m + n ≤ N)
    (γ : BrauerTriple m n) : admissiblePathCount m n N γ = stableDim γ :=
  admissiblePathCount_eq_stableDim_of_isUnmod (isUnmod_of_le hN γ)

private theorem composite_shape {N : ℕ} {α β : YoungDiagram} (hN : α.colLen 0 + β.colLen 0 ≤ N) :
    (DominantWeight.composite N α β 0 hN).shape = α := by
  apply YoungDiagram.rowLen_injective; funext i; by_cases hi : i < N
  · change (DominantWeight.composite N α β 0 hN).shape.rowLen (⟨i, hi⟩ : Fin N) = α.rowLen i
    rw [DominantWeight.rowLen_shape, DominantWeight.composite_apply]; dsimp
    split_ifs with h1 <;> simp [α.rowLen_eq_zero_of_colLen_le, not_lt.mp, h1]
  · rw [DominantWeight.rowLen_shape_eq_zero_of_le _ (not_lt.mp hi),
      α.rowLen_eq_zero_of_colLen_le (by omega)]
private theorem composite_inj {N : ℕ} {α₁ β₁ α₂ β₂ : YoungDiagram}
    {h₁ : α₁.colLen 0 + β₁.colLen 0 ≤ N} {h₂ : α₂.colLen 0 + β₂.colLen 0 ≤ N}
    (heq : DominantWeight.composite N α₁ β₁ 0 h₁ = DominantWeight.composite N α₂ β₂ 0 h₂) :
    α₁ = α₂ ∧ β₁ = β₂ := by
  have hd := congrArg (·.dual.shape) heq
  rw [DominantWeight.dual_composite, DominantWeight.dual_composite, neg_zero,
    composite_shape, composite_shape] at hd
  exact ⟨by rw [← composite_shape h₁, ← composite_shape h₂, heq], hd⟩
private theorem nodeAt_eq_of_composite_eq {N m L : ℕ} {x y : NodeAt m L}
    (hx : IsAdmissible N x) (hy : IsAdmissible N y)
    (heq : DominantWeight.composite N x.pos x.neg 0 (isAdmissible_colLen_le hx) =
      DominantWeight.composite N y.pos y.neg 0 (isAdmissible_colLen_le hy)) : x = y := by
  obtain ⟨hp, hn⟩ := composite_inj heq
  have hxp := x.card_pos; have hyp := y.card_pos; have hpc := congrArg YoungDiagram.card hp
  have hxk := x.hk.trans (min_le_left _ _); have hyk := y.hk.trans (min_le_left _ _)
  exact BrauerTriple.ext (by omega) hp hn
private theorem colLen_le_of_rowLen_eq_zero {μ : YoungDiagram} {r : ℕ} (h : μ.rowLen r = 0) :
    μ.colLen 0 ≤ r := by
  by_contra hlt
  have := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr (not_le.mp hlt))
  omega
private theorem antitone_succ_le {N : ℕ} (ν : DominantWeight N) (i : Fin N) (hi : (i : ℕ) + 1 < N) :
    ν.1 ⟨(i : ℕ) + 1, hi⟩ ≤ ν.1 i := ν.antitone (Fin.le_def.mpr (Nat.le_succ i))
private theorem mem_upperCovers_weightOfShape_iff {N : ℕ} {α : YoungDiagram}
    (hα : α.colLen 0 ≤ N) (ν : DominantWeight N) :
    ν ∈ (weightOfShape N α).upperCovers ↔
      ∃ c ∈ α.addables, ∃ _ : (α.addCell c).colLen 0 ≤ N,
        ν = weightOfShape N (α.addCell c) := by
  rw [DominantWeight.mem_upperCovers, DominantWeight.covers_iff]; constructor
  · rintro ⟨i, hi, hne⟩
    have hiw : ν.1 i = (α.rowLen i : ℤ) + 1 := by simpa [weightOfShape_apply] using hi
    have hnew : ∀ j ≠ i, ν.1 j = (α.rowLen j : ℤ) :=
      fun j hj ↦ by simpa [weightOfShape_apply] using hne j hj
    let c : ℕ × ℕ := ((i : ℕ), α.rowLen i)
    have hc : α.IsAddable c := by
      rw [YoungDiagram.isAddable_iff_rowLen]; refine ⟨rfl, fun i' hi' ↦ ?_⟩
      let j : Fin N := ⟨i', by omega⟩
      have hant := ν.antitone (Fin.le_def.mpr (by dsimp [j]; omega : (j : ℕ) ≤ i))
      rw [hiw, hnew j (Fin.ne_of_val_ne (by dsimp [j]; omega))] at hant; dsimp [j] at hant; omega
    have hcol : (α.addCell c).colLen 0 ≤ N := by
      rw [hc.colLen_addCell 0]; split_ifs with hc0
      · have hle : α.colLen 0 ≤ (i : ℕ) := colLen_le_of_rowLen_eq_zero (by simpa [c] using hc0)
        omega
      · exact hα
    refine ⟨c, YoungDiagram.mem_addables.mpr hc, hcol, ?_⟩
    ext j; rw [weightOfShape_apply, hc.rowLen_addCell]; by_cases hj : j = i
    · subst hj; simp [c, hiw]
    · rw [ite_eq_right (fun h ↦ hj (Fin.ext h.symm)), hnew j hj]
  · rintro ⟨c, hc_mem, hcol, rfl⟩
    have hc := YoungDiagram.mem_addables.mp hc_mem
    have hci : c.1 < N := (YoungDiagram.mem_iff_lt_colLen.mp ((α.addCell c).up_left_mem le_rfl
      (Nat.zero_le c.2) (YoungDiagram.mem_addCell_self α c))).trans_le hcol
    refine ⟨⟨c.1, hci⟩, by simp [weightOfShape_apply, hc.rowLen_addCell], fun j hj ↦ ?_⟩
    rw [weightOfShape_apply, weightOfShape_apply, hc.rowLen_addCell,
      ite_eq_right (fun h ↦ hj (Fin.ext h.symm))]
private theorem mem_lowerCovers_composite_iff {N : ℕ} {α β : YoungDiagram}
    (hN : α.colLen 0 + β.colLen 0 ≤ N) (ν : DominantWeight N) :
    ν ∈ (DominantWeight.composite N α β 0 hN).lowerCovers ↔
      (∃ c ∈ α.corners, ∃ h' : (α.erase c).colLen 0 + β.colLen 0 ≤ N,
        ν = DominantWeight.composite N (α.erase c) β 0 h') ∨
      (∃ c ∈ β.addables, ∃ h' : α.colLen 0 + (β.addCell c).colLen 0 ≤ N,
        ν = DominantWeight.composite N α (β.addCell c) 0 h') := by
  have hcapp (μ ν' : YoungDiagram) (h : μ.colLen 0 + ν'.colLen 0 ≤ N) (j : Fin N) :
      (DominantWeight.composite N μ ν' 0 h).1 j = (μ.rowLen j : ℤ) - (ν'.rowLen (N - 1 - j) : ℤ) :=
    by rw [DominantWeight.composite_apply_eq_add_sub, add_zero]
  rw [DominantWeight.mem_lowerCovers, DominantWeight.covers_iff]; constructor
  · rintro ⟨i, hi, hne⟩
    have hic : ∀ j ≠ i, ν.1 j = (α.rowLen j : ℤ) - (β.rowLen (N - 1 - j) : ℤ) :=
      fun j hj ↦ by have := hne j hj; rw [hcapp] at this; exact this.symm
    have hii : ν.1 i = (α.rowLen i : ℤ) - (β.rowLen (N - 1 - i) : ℤ) - 1 := by
      rw [hcapp] at hi; omega
    by_cases hia : (i : ℕ) < α.colLen 0
    · left; have hpos : 0 < α.rowLen i :=
        YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hia)
      let c : ℕ × ℕ := ((i : ℕ), α.rowLen i - 1)
      have hc : α.IsCorner c := by
        rw [YoungDiagram.isCorner_def]
        refine ⟨YoungDiagram.mem_iff_lt_rowLen.mpr (by omega),
          YoungDiagram.mem_iff_lt_rowLen.not.mpr
            (by change ¬ α.rowLen i - 1 + 1 < α.rowLen i; omega),
          YoungDiagram.mem_iff_lt_rowLen.not.mpr ?_⟩
        change ¬ α.rowLen i - 1 < α.rowLen ((i : ℕ) + 1); by_cases hia1 : (i : ℕ) + 1 < α.colLen 0
        · have hant := antitone_succ_le ν i (by omega)
          rw [hii, hic _ (Fin.ne_of_val_ne (by dsimp; omega))] at hant; dsimp at hant
          rw [β.rowLen_eq_zero_of_colLen_le (by omega),
            β.rowLen_eq_zero_of_colLen_le (by omega)] at hant; omega
        · rw [α.rowLen_eq_zero_of_colLen_le (not_lt.mp hia1)]; omega
      refine ⟨c, YoungDiagram.mem_corners.mpr hc, by rw [hc.colLen_erase]; split_ifs <;> omega, ?_⟩
      ext j; rw [hcapp, hc.rowLen_erase]; by_cases hj : j = i
      · subst hj; rw [ite_eq_left (rfl : c.1 = (j : ℕ)), hii]; omega
      · rw [ite_eq_right (fun h ↦ hj (Fin.ext h.symm)), hic j hj]
    · right; have hia_ge := not_lt.mp hia; let r : ℕ := N - 1 - (i : ℕ); let c := (r, β.rowLen r)
      have hc : β.IsAddable c := by
        rw [YoungDiagram.isAddable_iff_rowLen]; refine ⟨rfl, fun r' hr' ↦ ?_⟩
        have hr_eq : r = r' + 1 := hr'
        have hant := antitone_succ_le ν i (by have := i.isLt; dsimp [r] at hr_eq; omega)
        rw [hii, hic _ (Fin.ne_of_val_ne (by dsimp; omega))] at hant; dsimp at hant
        rw [α.rowLen_eq_zero_of_colLen_le hia_ge, α.rowLen_eq_zero_of_colLen_le (by omega),
          show N - 1 - ((i : ℕ) + 1) = r' from by dsimp [r] at hr_eq; omega] at hant
        change β.rowLen (N - 1 - (i : ℕ)) < β.rowLen r'; omega
      have hcol : α.colLen 0 + (β.addCell c).colLen 0 ≤ N := by
        rw [hc.colLen_addCell 0]; split_ifs with hc0
        · have hle : β.colLen 0 ≤ r := colLen_le_of_rowLen_eq_zero (by simpa [c] using hc0)
          have := i.isLt; dsimp [r] at hle; omega
        · exact hN
      refine ⟨c, YoungDiagram.mem_addables.mpr hc, hcol, ?_⟩
      ext j; rw [hcapp, hc.rowLen_addCell]; by_cases hj : j = i
      · subst hj; rw [ite_eq_left (rfl : c.1 = N - 1 - (j : ℕ)), hii]; push_cast; ring
      · have := i.isLt; have := j.isLt
        rw [ite_eq_right (fun h ↦ hj (Fin.ext (by dsimp [c, r] at h; omega))), hic j hj]
  · rintro (⟨c, hc_mem, hcol, rfl⟩ | ⟨c, hc_mem, hcol, rfl⟩)
    · have hc := YoungDiagram.mem_corners.mp hc_mem
      have hrow : 0 < α.rowLen c.1 := hc.rowLen_eq_snd_add_one ▸ Nat.succ_pos _
      refine ⟨⟨c.1, hc.fst_lt_colLen_zero.trans_le (by omega)⟩,
        by simp only [hcapp, hc.rowLen_erase, ite_true]; omega, fun j hj ↦ ?_⟩
      simp only [hcapp, hc.rowLen_erase]; rw [ite_eq_right (fun h ↦ hj (Fin.ext h.symm))]
    · have hc := YoungDiagram.mem_addables.mp hc_mem
      have hc1 : c.1 < (β.addCell c).colLen 0 := YoungDiagram.mem_iff_lt_colLen.mp
        ((β.addCell c).up_left_mem le_rfl (Nat.zero_le c.2) (YoungDiagram.mem_addCell_self β c))
      refine ⟨⟨N - 1 - c.1, by omega⟩,
        by simp only [hcapp, hc.rowLen_addCell]; rw [ite_eq_left (by omega)]; push_cast; ring,
        fun j hj ↦ ?_⟩
      have := j.isLt; simp only [hcapp, hc.rowLen_addCell]
      rw [ite_eq_right (fun h ↦ hj (Fin.ext (by dsimp only; omega)))]
private theorem composite_bot_eq_weightOfShape {N : ℕ} {α β : YoungDiagram} (hβ : β = ⊥)
    (hN : α.colLen 0 + β.colLen 0 ≤ N) :
    DominantWeight.composite N α β 0 hN = weightOfShape N α := by
  subst hβ; exact DominantWeight.composite_bot_right N α hN
private theorem sum_adm_edge_eq_sum_covers {N m L : ℕ} (x : NodeAt m L)
    (S : Finset (DominantWeight N)) (U : Matrix.unitaryGroup (Fin N) ℂ)
    (hi : ∀ y : NodeAt m (L + 1), (hy : IsAdmissible N y) → BratteliEdge m L x y →
      DominantWeight.composite N y.pos y.neg 0 (isAdmissible_colLen_le hy) ∈ S)
    (hsurj : ∀ ν ∈ S, ∃ (y : NodeAt m (L + 1)) (hy : IsAdmissible N y),
      BratteliEdge m L x y ∧
        DominantWeight.composite N y.pos y.neg 0 (isAdmissible_colLen_le hy) = ν) :
    (∑ ν ∈ S, unitaryWeylChar N ν U) =
      ∑ y : NodeAt m (L + 1), if hy : IsAdmissible N y then if BratteliEdge m L x y then
        unitaryWeylChar N (DominantWeight.composite N y.pos y.neg 0 (isAdmissible_colLen_le hy)) U
        else 0 else 0 := by
  trans ∑ y ∈ Finset.univ.filter (fun y : NodeAt m (L + 1) ↦
      IsAdmissible N y ∧ BratteliEdge m L x y), if hy : IsAdmissible N y then
        unitaryWeylChar N (DominantWeight.composite N y.pos y.neg 0 (isAdmissible_colLen_le hy)) U
        else 0
  · symm; refine Finset.sum_bij (fun y hy ↦ DominantWeight.composite N y.pos y.neg 0
        (isAdmissible_colLen_le (Finset.mem_filter.mp hy).2.1))
      (fun y hy ↦ hi y (Finset.mem_filter.mp hy).2.1 (Finset.mem_filter.mp hy).2.2)
      (fun y₁ hy₁ y₂ hy₂ heq ↦ nodeAt_eq_of_composite_eq
        (Finset.mem_filter.mp hy₁).2.1 (Finset.mem_filter.mp hy₂).2.1 heq)
      (fun ν hν ↦ by
        rcases hsurj ν hν with ⟨y, hy, hedge, rfl⟩
        exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy, hedge⟩, rfl⟩)
      (fun y hy ↦ by rw [dite_eq_left (Finset.mem_filter.mp hy).2.1])
  · rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun y _ ↦ by
      by_cases hy : IsAdmissible N y <;> by_cases he : BratteliEdge m L x y <;> simp [hy, he]
private theorem sum_upperCovers_composite_bot {N m L : ℕ} (hL : L < m) (x : NodeAt m L)
    (hx : IsAdmissible N x) (U : Matrix.unitaryGroup (Fin N) ℂ) :
    (∑ ν ∈ (DominantWeight.composite N x.pos x.neg 0 (isAdmissible_colLen_le hx)).upperCovers,
        unitaryWeylChar N ν U) =
      ∑ y : NodeAt m (L + 1), if hy : IsAdmissible N y then if BratteliEdge m L x y then
        unitaryWeylChar N (DominantWeight.composite N y.pos y.neg 0 (isAdmissible_colLen_le hy)) U
        else 0 else 0 := by
  have hx_spec := nodeAt_le_spec hL.le x
  have hxpos_col : x.pos.colLen 0 ≤ N := by have := isAdmissible_colLen_le hx; omega
  rw [composite_bot_eq_weightOfShape hx_spec.2.1]
  refine sum_adm_edge_eq_sum_covers x _ U (fun y hy hedge ↦ ?_) (fun ν hν ↦ ?_)
  · have hy_spec := nodeAt_le_spec hL y; rw [bratteliEdge_iff_lt hL] at hedge
    obtain ⟨c, hc_mem, hadd⟩ := exists_addCell_of_le_card_succ hedge.2.2.1 hedge.2.2.2
    rw [composite_bot_eq_weightOfShape hy_spec.2.1, mem_upperCovers_weightOfShape_iff hxpos_col]
    exact ⟨c, hc_mem, by have := isAdmissible_colLen_le hy; rw [hadd]; omega, by rw [hadd]⟩
  · obtain ⟨c, hc_mem, hcol, rfl⟩ := (mem_upperCovers_weightOfShape_iff hxpos_col ν).mp hν
    exact ⟨⟨0, by omega, x.pos.addCell c, ⊥,
      by rw [(YoungDiagram.mem_addables.mp hc_mem).card_addCell, hx_spec.2.2]; omega,
      by simp [YoungDiagram.card]; omega⟩,
      by rw [isAdmissible_def, ht_def, YoungDiagram.colLen_bot, add_zero]; exact hcol,
      (bratteliEdge_iff_lt hL x _).mpr ⟨hx_spec.1.symm, hx_spec.2.1.symm,
        YoungDiagram.le_addCell x.pos c, (YoungDiagram.mem_addables.mp hc_mem).card_addCell⟩,
      composite_bot_eq_weightOfShape rfl _⟩
private theorem sum_lowerCovers_composite {N m L : ℕ} (hL : m ≤ L) (x : NodeAt m L)
    (hx : IsAdmissible N x) (U : Matrix.unitaryGroup (Fin N) ℂ) :
    (∑ ν ∈ (DominantWeight.composite N x.pos x.neg 0 (isAdmissible_colLen_le hx)).lowerCovers,
        unitaryWeylChar N ν U) =
      ∑ y : NodeAt m (L + 1), if hy : IsAdmissible N y then if BratteliEdge m L x y then
        unitaryWeylChar N (DominantWeight.composite N y.pos y.neg 0 (isAdmissible_colLen_le hy)) U
        else 0 else 0 := by
  refine sum_adm_edge_eq_sum_covers x _ U (fun y hy hedge ↦ ?_) (fun ν hν ↦ ?_)
  · rw [bratteliEdge_iff_ge hL] at hedge; rw [mem_lowerCovers_composite_iff]
    rcases hedge with ⟨_, hpos, hle, hcard⟩ | ⟨_, hneg, hle, hcard⟩
    · right; obtain ⟨c, hc_mem, hadd⟩ := exists_addCell_of_le_card_succ hle hcard
      refine ⟨c, hc_mem, by have := isAdmissible_colLen_le hy; rw [← hpos, hadd]; exact this,
        by ext i; simp only [DominantWeight.composite_apply_eq_add_sub, add_zero, hpos, hadd]⟩
    · left; obtain ⟨c, hc_mem, hadd⟩ := exists_addCell_of_le_card_succ hle hcard
      have hc_add := YoungDiagram.mem_addables.mp hc_mem
      have herase : x.pos.erase c = y.pos := by rw [← hadd, hc_add.erase_addCell]
      refine ⟨c, by rw [YoungDiagram.mem_corners, ← hadd]; exact hc_add.isCorner_addCell,
        by have := isAdmissible_colLen_le hy; rw [herase, ← hneg]; exact this,
        by ext i; simp only [DominantWeight.composite_apply_eq_add_sub, add_zero, herase, hneg]⟩
  · rw [mem_lowerCovers_composite_iff] at hν
    have hxp := x.card_pos; have hxn := x.card_neg; have hxk := x.hk
    rcases hν with ⟨c, hc_mem, hcol, rfl⟩ | ⟨c, hc_mem, hcol, rfl⟩
    · have hc := YoungDiagram.mem_corners.mp hc_mem
      have hcard_pos := hc.card_pos; have := hc.card_erase
      exact ⟨⟨x.k + 1, by omega, x.pos.erase c, x.neg, by omega, by omega⟩,
        (isAdmissible_def N _).mpr (by rw [ht_def]; exact hcol), (bratteliEdge_iff_ge hL x _).mpr
          (Or.inr ⟨rfl, rfl, YoungDiagram.erase_le x.pos c, hc.card_erase.symm⟩), rfl⟩
    · have hc := YoungDiagram.mem_addables.mp hc_mem
      exact ⟨⟨x.k, by omega, x.pos, x.neg.addCell c, by omega, by rw [hc.card_addCell]; omega⟩,
        (isAdmissible_def N _).mpr (by rw [ht_def]; exact hcol), (bratteliEdge_iff_ge hL x _).mpr
          (Or.inl ⟨rfl, rfl, YoungDiagram.le_addCell x.neg c, hc.card_addCell⟩), rfl⟩
private theorem trace_step_eq (N m L : ℕ) (c : ℂ) (w₀ : (x : NodeAt m L) → IsAdmissible N x → ℂ)
    (w₁ : (y : NodeAt m (L + 1)) → IsAdmissible N y → ℂ)
    (hc : ∀ x hx, c * w₀ x hx = ∑ y : NodeAt m (L + 1),
      if hy : IsAdmissible N y then if BratteliEdge m L x y then w₁ y hy else 0 else 0) :
    c * (∑ x : NodeAt m L, if hx : IsAdmissible N x then
        (admissiblePathCountAt N m L x : ℂ) * w₀ x hx else 0) =
      ∑ y : NodeAt m (L + 1), if hy : IsAdmissible N y then
        (admissiblePathCountAt N m (L + 1) y : ℂ) * w₁ y hy else 0 := by
  rw [Finset.mul_sum]
  trans ∑ x : NodeAt m L, ∑ y : NodeAt m (L + 1), if hy : IsAdmissible N y then
      (if BratteliEdge m L x y then (admissiblePathCountAt N m L x : ℂ) else 0) * w₁ y hy else 0
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : IsAdmissible N x
    · rw [dite_eq_left hx, mul_left_comm, hc x hx, Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ ↦ by
        by_cases hy : IsAdmissible N y <;> by_cases he : BratteliEdge m L x y <;> simp [hy, he]
    · simp [hx, admissiblePathCountAt_eq_zero_of_not_isAdmissible hx]
  · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy : IsAdmissible N y
    · simp_rw [dite_eq_left hy, ← Finset.sum_mul, admissiblePathCountAt_succ, ite_eq_left hy]
      push_cast; exact congrArg (· * w₁ y hy)
        (Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp)
    · simp [hy]

/-- **Level-`L` Pieri expansion for mixed unitary traces**: for every level `L` and `U ∈ U(N)`,
`tr(U)^{min L m} * tr(U⁻¹)^{L - m}` expands over `N`-admissible nodes at level `L`. -/
theorem trace_pow_mul_trace_inv_pow_eq_sum (N m L : ℕ) (U : Matrix.unitaryGroup (Fin N) ℂ) :
    (U : Matrix (Fin N) (Fin N) ℂ).trace ^ (min L m) *
        ((U⁻¹ : Matrix.unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ).trace ^ (L - m) =
      ∑ x : NodeAt m L, if hx : IsAdmissible N x then (admissiblePathCountAt N m L x : ℂ) *
        unitaryWeylChar N
          (DominantWeight.composite N x.pos x.neg 0 (isAdmissible_colLen_le hx)) U else 0 := by
  induction L with
  | zero =>
    simp only [Nat.zero_min, Nat.zero_sub, pow_zero, mul_one]
    have hadm0 : IsAdmissible N (rootNode m) := by
      rw [isAdmissible_def, ht_def, rootNode_pos, rootNode_neg, YoungDiagram.colLen_bot]
      exact Nat.zero_le N
    have hzero_wt : (DominantWeight.composite N (rootNode m).pos (rootNode m).neg 0
        (isAdmissible_colLen_le hadm0)).1 = 0 := funext fun i ↦ by
      rw [DominantWeight.composite_apply_eq_add_sub, rootNode_pos, rootNode_neg]; simp
    rw [Fintype.sum_eq_single (rootNode m) (fun x hx ↦ absurd (nodeAt_zero_eq_rootNode x) hx),
      dite_eq_left hadm0, admissiblePathCountAt_zero,
      TauCeti.unitaryWeylChar_eq_one_of_zero hzero_wt U]; simp
  | succ L ih =>
    by_cases hL : L < m
    · conv_lhs => rw [show min (L + 1) m = min L m + 1 from by omega,
        show (L + 1) - m = L - m from by omega, pow_succ', mul_assoc, ih]
      exact trace_step_eq N m L _ _ _ fun x hx ↦ by
        rw [TauCeti.trace_mul_unitaryWeylChar, sum_upperCovers_composite_bot hL x hx U]
    · have hmL := Nat.le_of_not_lt hL
      conv_lhs => rw [show min (L + 1) m = min L m from by omega,
        show (L + 1) - m = (L - m) + 1 from by omega, pow_succ', ← mul_assoc,
        mul_comm _ (((U⁻¹ : Matrix.unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ).trace),
        mul_assoc, ih]
      exact trace_step_eq N m L _ _ _ fun x hx ↦ by
        rw [TauCeti.trace_inv_mul_unitaryWeylChar, sum_lowerCovers_composite hmL x hx U]

/-- Specialization of `trace_pow_mul_trace_inv_pow_eq_sum` to `L = m + n` and `BrauerTriple m n`.
-/
theorem trace_pow_mul_trace_inv_pow_eq_sum_brauerTriple (N m n : ℕ)
    (U : Matrix.unitaryGroup (Fin N) ℂ) :
    (U : Matrix (Fin N) (Fin N) ℂ).trace ^ m *
        ((U⁻¹ : Matrix.unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ).trace ^ n =
      ∑ γ : BrauerTriple m n, if hγ : IsAdmissible N γ then
        (admissiblePathCount m n N γ : ℂ) * unitaryWeylChar N (mixedWeight N γ hγ) U else 0 := by
  have h := trace_pow_mul_trace_inv_pow_eq_sum N m (m + n) U
  conv_lhs at h => rw [show min (m + n) m = m from by omega, show (m + n) - m = n from by omega]
  rw [h, ← Fintype.sum_equiv (equivNodeAtEnd m n) _ (fun γ : BrauerTriple m n ↦
    if hγ : IsAdmissible N γ then
      (admissiblePathCount m n N γ : ℂ) * unitaryWeylChar N (mixedWeight N γ hγ) U
    else 0) fun x ↦ ?_]
  have hx_end : x = toNodeAtEnd m n (equivNodeAtEnd m n x) := by simp [equivNodeAtEnd_apply]
  by_cases hx : IsAdmissible N x
  · have hγ : IsAdmissible N (equivNodeAtEnd m n x) := by
      rwa [← isAdmissible_toNodeAtEnd m n N, ← hx_end]
    rw [dite_eq_left hx, dite_eq_left hγ, ← admissiblePathCountAt_end, ← hx_end]
    refine congrArg (_ * unitaryWeylChar N · U) ?_
    rw [mixedWeight_def]; ext i; rw [DominantWeight.composite_apply_eq_add_sub,
      DominantWeight.composite_apply_eq_add_sub]; simp [equivNodeAtEnd_apply]
  · have hγ : ¬ IsAdmissible N (equivNodeAtEnd m n x) := by
      rwa [← isAdmissible_toNodeAtEnd m n N, ← hx_end]
    rw [dite_eq_right hx, dite_eq_right hγ]

private theorem trace_kroneckerPower (N k : ℕ) (A : Matrix (Fin N) (Fin N) ℂ) :
    (A.kroneckerPower (Fin k)).trace = A.trace ^ k := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.kroneckerPower_apply]
  exact (Fintype.sum_pow (fun i : Fin N ↦ A i i) k).symm

/-- Character of `MixedTensor.mixedTensorUnitaryRep` (`tr(U)^m * tr(U⁻¹)^n`). -/
theorem char_mixedTensorUnitaryRep (N m n : ℕ) (U : Matrix.unitaryGroup (Fin N) ℂ) :
    (MixedTensor.mixedTensorUnitaryRep N m n).character U =
      (U : Matrix (Fin N) (Fin N) ℂ).trace ^ m *
        ((U⁻¹ : Matrix.unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ).trace ^ n := by
  change LinearMap.trace ℂ _ (MixedTensor.mixedTensorUnitaryRep N m n U) = _
  rw [MixedTensor.mixedTensorUnitaryRep_apply,
    LinearMap.trace_eq_matrix_trace ℂ (MixedTensor.mixedTensorBasis ℂ N m n),
    MixedTensor.toMatrix_mixedTensorRep, Matrix.trace_kronecker, Matrix.trace_transpose,
    trace_kroneckerPower, trace_kroneckerPower, ← map_inv]; rfl

/-- **Mixed Schur–Weyl character formula** (`\eqref{eq:mixedSW}`): character of `U(N)` on
`V_N^{⊗ m} ⊗ (V_N^*)^{⊗ n}` expanded over `N`-admissible Brauer triples. -/
theorem char_mixedTensorUnitaryRep_eq_sum (N m n : ℕ) (U : Matrix.unitaryGroup (Fin N) ℂ) :
    (MixedTensor.mixedTensorUnitaryRep N m n).character U =
      ∑ γ : BrauerTriple m n, if hγ : IsAdmissible N γ then
        (admissiblePathCount m n N γ : ℂ) * unitaryWeylChar N (mixedWeight N γ hγ) U else 0 := by
  rw [char_mixedTensorUnitaryRep, trace_pow_mul_trace_inv_pow_eq_sum_brauerTriple]

/-- **Stable mixed Schur–Weyl character formula** (`\eqref{eq:mixedSW1}`): for `m + n ≤ N`, the
character expands over all `γ : BrauerTriple m n` with multiplicities `stableDim γ`. -/
theorem char_mixedTensorUnitaryRep_eq_sum_of_le {N m n : ℕ} (hN : m + n ≤ N)
    (U : Matrix.unitaryGroup (Fin N) ℂ) :
    (MixedTensor.mixedTensorUnitaryRep N m n).character U =
      ∑ γ : BrauerTriple m n,
        (stableDim γ : ℂ) * unitaryWeylChar N (mixedWeight N γ (isAdmissible_of_le N hN γ)) U := by
  rw [char_mixedTensorUnitaryRep_eq_sum]; exact Finset.sum_congr rfl fun γ _ ↦ by
    rw [dite_eq_left (isAdmissible_of_le N hN γ), admissiblePathCount_eq_stableDim_of_le hN γ]

private def nodeAtDiagEquivPartition (d : ℕ) : NodeAt d d ≃ d.Partition where
  toFun x := x.pos.toPartition (nodeAt_le_spec (le_refl d) x).2.2
  invFun μ := ⟨0, by simp, YoungDiagram.ofPartition μ, ⊥, by simp, by simp [YoungDiagram.card]⟩
  left_inv x := by
    have hx := nodeAt_le_spec (le_refl d) x
    exact BrauerTriple.ext hx.1.symm (YoungDiagram.ofPartition_toPartition _) hx.2.1.symm
  right_inv μ := YoungDiagram.ofPartition_injective (by simp)

/-- **Covariant Schur–Weyl character expansion**: `tr(U)^d` expands over partitions `μ ⊢ d` with
`colLen 0 ≤ N` weighted by `standardCount (ofPartition μ)`. -/
theorem trace_pow_eq_sum_partition (N d : ℕ) (U : Matrix.unitaryGroup (Fin N) ℂ) :
    (U : Matrix (Fin N) (Fin N) ℂ).trace ^ d =
      ∑ μ : d.Partition, if (YoungDiagram.ofPartition μ).colLen 0 ≤ N then
        (standardCount (YoungDiagram.ofPartition μ) : ℂ) *
          unitaryWeylChar N (weightOfShape N (YoungDiagram.ofPartition μ)) U else 0 := by
  have h := trace_pow_mul_trace_inv_pow_eq_sum N d d U
  simp only [min_self, Nat.sub_self, pow_zero, mul_one] at h
  rw [h, ← Fintype.sum_equiv (nodeAtDiagEquivPartition d) _ (fun μ : d.Partition ↦
    if (YoungDiagram.ofPartition μ).colLen 0 ≤ N then
      (standardCount (YoungDiagram.ofPartition μ) : ℂ) *
        unitaryWeylChar N (weightOfShape N (YoungDiagram.ofPartition μ)) U else 0) fun x ↦ ?_]
  have hx_spec := nodeAt_le_spec (le_refl d) x
  have hpos_eq : YoungDiagram.ofPartition (nodeAtDiagEquivPartition d x) = x.pos :=
    YoungDiagram.ofPartition_toPartition hx_spec.2.2
  have hadm_iff : IsAdmissible N x ↔
      (YoungDiagram.ofPartition (nodeAtDiagEquivPartition d x)).colLen 0 ≤ N := by
    rw [hpos_eq, isAdmissible_def, ht_def, hx_spec.2.1, YoungDiagram.colLen_bot, add_zero]
  by_cases hx : IsAdmissible N x
  · rw [dite_eq_left hx, ite_eq_left (hadm_iff.mp hx)]
    have hadm_all : ∀ p : BratteliPath d d x, IsAdmissiblePath N p := fun p ↦
      (isAdmissiblePath_def N p).mpr fun i ↦ by
        have hle := (bratteliPathEquivLatticeChain (le_refl d) x p).apply_le_last
          (i.cast (by rw [hx_spec.2.2]))
        have hpi := nodeAt_le_spec (Nat.le_of_lt_succ i.isLt) (p i)
        rw [isAdmissible_def, ht_def, hpi.2.1, YoungDiagram.colLen_bot, add_zero]
        exact (YoungDiagram.colLen_le_of_le hle 0).trans (by rw [← hpos_eq]; exact hadm_iff.mp hx)
    rw [admissiblePathCountAt_def, Fintype.card_congr (Equiv.subtypeUnivEquiv hadm_all),
      ← pathCount_def, pathCount_of_le (le_refl d) x, hpos_eq,
      composite_bot_eq_weightOfShape hx_spec.2.1 (isAdmissible_colLen_le hx)]
  · rw [dite_eq_right hx, ite_eq_right (mt hadm_iff.mpr hx)]

private theorem unitaryWeylChar_one_eq_weylDimension (N : ℕ) (κ : DominantWeight N) :
    unitaryWeylChar N κ 1 = (weylDimension κ : ℂ) := by
  rw [unitaryWeylChar_apply, map_one, Representation.char_one, finrank_rationalWeylFDRep]

/-- Admissible dimension-product identity for `N ^ (m + n)` valid for all `N, m, n : ℕ`. -/
theorem identity_admissible_power (N m n : ℕ) :
    N ^ (m + n) = ∑ γ : BrauerTriple m n,
      if hγ : IsAdmissible N γ then weylDim N γ hγ * admissiblePathCount m n N γ else 0 := by
  have h := trace_pow_mul_trace_inv_pow_eq_sum_brauerTriple N m n 1
  simp only [OneMemClass.coe_one, Matrix.trace_one, Fintype.card_fin, inv_one,
    unitaryWeylChar_one_eq_weylDimension] at h
  refine Nat.cast_injective (R := ℂ) ?_; push_cast; rw [pow_add, h]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  by_cases hγ : IsAdmissible N γ
  · rw [dite_eq_left hγ, dite_eq_left hγ, weylDim_def]; push_cast; ring
  · rw [dite_eq_right hγ, dite_eq_right hγ]; simp

/-- **Stable-regime power identity** (`\eqref{NstablePowerIds}`): for `m + n ≤ N`,
`N ^ (m + n) = ∑ γ ∈ BRT(m, n), weylDim N γ * stableDim γ`. -/
theorem NstablePowerIds {N m n : ℕ} (hN : m + n ≤ N) :
    N ^ (m + n) =
      ∑ γ : BrauerTriple m n, weylDim N γ (isAdmissible_of_le N hN γ) * stableDim γ := by
  rw [identity_admissible_power]; exact Finset.sum_congr rfl fun γ _ ↦ by
    rw [dite_eq_left (isAdmissible_of_le N hN γ), admissiblePathCount_eq_stableDim_of_le hN γ]

/-- **Non-semisimple power identity** (`\eqref{NunstablePowerIds}`): splitting `N ^ (m + n)` over
`Unmod(m, n, N)` and `Mod(m, n, N)`. -/
theorem NunstablePowerIds (N m n : ℕ) :
    N ^ (m + n) =
      (∑ γ : BrauerTriple m n,
        if h : IsUnmod m n N γ then weylDim N γ ((isUnmod_def m n N γ).mp h).1 * stableDim γ
        else 0) +
      (∑ γ : BrauerTriple m n,
        if h : IsMod m n N γ then
          weylDim N γ ((isMod_def m n N γ).mp h).1 * admissiblePathCount m n N γ else 0) := by
  rw [identity_admissible_power, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  by_cases hγ : IsAdmissible N γ
  · rw [dite_eq_left hγ]
    rcases Nat.eq_zero_or_pos (deltaMod m n N γ) with h0 | hp
    · have hu : IsUnmod m n N γ := (isUnmod_def m n N γ).mpr ⟨hγ, h0⟩
      have hm : ¬ IsMod m n N γ := fun h ↦ by have := ((isMod_def m n N γ).mp h).2; omega
      rw [dite_eq_left hu, dite_eq_right hm, add_zero,
        admissiblePathCount_eq_stableDim_of_isUnmod hu]
    · have hu : ¬ IsUnmod m n N γ := fun h ↦ by have := ((isUnmod_def m n N γ).mp h).2; omega
      rw [dite_eq_right hu, dite_eq_left ((isMod_def m n N γ).mpr ⟨hγ, hp⟩), zero_add]
  · simp [hγ, isUnmod_def, isMod_def]

private theorem integrable_and_integral_finset_sum {α E ι : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) (f : ι → α → E)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a ↦ ∑ i ∈ s, f i a) μ ∧ ∫ a, (∑ i ∈ s, f i a) ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have ih' := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hfi := hf i (Finset.mem_insert_self i s)
    simp only [Finset.sum_insert hi]
    exact ⟨hfi.add ih'.1, by rw [MeasureTheory.integral_add hfi ih'.1, ih'.2]⟩
private theorem integral_unitaryWeylChar_sum_normSq {N : ℕ} {ι : Type*} [Fintype ι]
    (w : ι → DominantWeight N) (hw : Function.Injective w) (c : ι → ℕ) :
    ∫ U, (∑ i : ι, (c i : ℂ) * unitaryWeylChar N (w i) U) *
        starRingEnd ℂ (∑ i : ι, (c i : ℂ) * unitaryWeylChar N (w i) U)
        ∂haarProb (Matrix.unitaryGroup (Fin N) ℂ) = ∑ i : ι, (c i : ℂ) ^ 2 := by
  classical
  have hint (i j : ι) : Integrable (fun U : Matrix.unitaryGroup (Fin N) ℂ ↦
      ((c i : ℂ) * unitaryWeylChar N (w i) U) *
        ((c j : ℂ) * starRingEnd ℂ (unitaryWeylChar N (w j) U)))
      (haarProb (Matrix.unitaryGroup (Fin N) ℂ)) :=
    ((continuous_const.mul (unitaryWeylChar N (w i)).continuous).mul
      (continuous_const.mul (Complex.continuous_conj.comp
        (unitaryWeylChar N (w j)).continuous))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hexpand (U : Matrix.unitaryGroup (Fin N) ℂ) :
      (∑ i : ι, (c i : ℂ) * unitaryWeylChar N (w i) U) *
          starRingEnd ℂ (∑ i : ι, (c i : ℂ) * unitaryWeylChar N (w i) U) =
        ∑ i : ι, ∑ j : ι, ((c i : ℂ) * unitaryWeylChar N (w i) U) *
          ((c j : ℂ) * starRingEnd ℂ (unitaryWeylChar N (w j) U)) := by
    rw [map_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by simp [map_mul, map_natCast]
  simp_rw [hexpand]
  rw [(integrable_and_integral_finset_sum _ _ fun i _ ↦
    (integrable_and_integral_finset_sum _ _ fun j _ ↦ hint i j).1).2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [(integrable_and_integral_finset_sum _ _ fun j _ ↦ hint i j).2]
  trans ∑ j : ι, if i = j then (c i : ℂ) ^ 2 else 0
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [mul_mul_mul_comm (c i : ℂ) _ (c j : ℂ), integral_const_mul,
      TauCeti.integral_haarProb_unitaryWeylChar_mul_conj]
    by_cases hij : i = j
    · subst hij; simp only [ite_true, mul_one, sq]
    · rw [ite_eq_right hij, ite_eq_right (fun h ↦ hij (hw h)), mul_zero]
  · simp

/-- **Haar-orthogonality dimension-square identity**: the sum of squares of `N`-admissible
walled Brauer irrep dimensions equals the sum of squares of `N`-bounded symmetric-group irrep
dimensions. -/
theorem sum_sq_admissiblePathCount_eq_sum_sq_standardCount (N m n : ℕ) :
    (∑ γ : BrauerTriple m n,
      if IsAdmissible N γ then admissiblePathCount m n N γ ^ 2 else 0) =
      ∑ μ : (m + n).Partition,
        if (YoungDiagram.ofPartition μ).colLen 0 ≤ N then
          standardCount (YoungDiagram.ofPartition μ) ^ 2 else 0 := by
  let tr (U : Matrix.unitaryGroup (Fin N) ℂ) : ℂ := (U : Matrix (Fin N) (Fin N) ℂ).trace
  have hpt (U : Matrix.unitaryGroup (Fin N) ℂ) :
      (tr U ^ m * tr U⁻¹ ^ n) * starRingEnd ℂ (tr U ^ m * tr U⁻¹ ^ n) =
        tr U ^ (m + n) * starRingEnd ℂ (tr U ^ (m + n)) := by
    have hinv : tr U⁻¹ = starRingEnd ℂ (tr U) := by
      change (Matrix.conjTranspose (U : Matrix (Fin N) (Fin N) ℂ)).trace = _
      rw [Matrix.trace_conjTranspose]; rfl
    simp only [hinv, map_mul, map_pow, RingHomCompTriple.comp_apply, RingHom.id_apply, pow_add]
    ring
  have hL (U : Matrix.unitaryGroup (Fin N) ℂ) : tr U ^ m * tr U⁻¹ ^ n =
      ∑ γ : { γ : BrauerTriple m n // IsAdmissible N γ },
        (admissiblePathCount m n N γ.1 : ℂ) * unitaryWeylChar N (mixedWeight N γ.1 γ.2) U :=
    (trace_pow_mul_trace_inv_pow_eq_sum_brauerTriple N m n U).trans
      (sum_dite_eq_sum_subtype (IsAdmissible N) _)
  have hR (U : Matrix.unitaryGroup (Fin N) ℂ) : tr U ^ (m + n) =
      ∑ μ : { μ : (m + n).Partition // (YoungDiagram.ofPartition μ).colLen 0 ≤ N },
        (standardCount (YoungDiagram.ofPartition μ.1) : ℂ) *
          unitaryWeylChar N (weightOfShape N (YoungDiagram.ofPartition μ.1)) U :=
    (trace_pow_eq_sum_partition N (m + n) U).trans (sum_ite_eq_sum_subtype _ _)
  have hw1 : Function.Injective
      (fun γ : { γ : BrauerTriple m n // IsAdmissible N γ } ↦ mixedWeight N γ.1 γ.2) := by
    intro γ₁ γ₂ heq; dsimp only at heq; rw [mixedWeight_def, mixedWeight_def] at heq
    obtain ⟨hp, hn⟩ := composite_inj heq
    have := γ₁.1.card_pos; have := γ₂.1.card_pos; have := congrArg YoungDiagram.card hp
    have := γ₁.1.hk; have := γ₂.1.hk; exact Subtype.ext (BrauerTriple.ext (by omega) hp hn)
  have hw2 : Function.Injective
      (fun μ : { μ : (m + n).Partition // (YoungDiagram.ofPartition μ).colLen 0 ≤ N } ↦
        weightOfShape N (YoungDiagram.ofPartition μ.1)) := fun μ₁ μ₂ heq ↦ by
    have hs := congrArg DominantWeight.shape heq
    rw [shape_weightOfShape μ₁.2, shape_weightOfShape μ₂.2] at hs
    exact Subtype.ext (YoungDiagram.ofPartition_injective hs)
  refine Nat.cast_injective (R := ℂ) ?_; push_cast
  rw [sum_ite_eq_sum_subtype (IsAdmissible N) (fun γ ↦ (admissiblePathCount m n N γ : ℂ) ^ 2),
    sum_ite_eq_sum_subtype _ (fun μ ↦ (standardCount (YoungDiagram.ofPartition μ) : ℂ) ^ 2),
    ← integral_unitaryWeylChar_sum_normSq _ hw1, ← integral_unitaryWeylChar_sum_normSq _ hw2]
  exact integral_congr_ae (Filter.Eventually.of_forall fun U ↦ by dsimp; rw [← hL U, ← hR U, hpt U])

/-- **Equality of image-algebra dimensions** (`\eqref{eq:Dim1} = \eqref{eq:Dim2}`): the
dimension of `(MixedTensor.walledBrauerAction ℂ N m n).range` equals
`∑ γ ∈ \widehat{BRT}(m, n, N), \widehat{d}_{m, n, N}(γ)^2`. -/
theorem finrank_range_walledBrauerAction_eq_sum_sq_admissiblePathCount (N m n : ℕ) :
    Module.finrank ℂ (MixedTensor.walledBrauerAction ℂ N m n).range =
      ∑ γ : BrauerTriple m n,
        if IsAdmissible N γ then admissiblePathCount m n N γ ^ 2 else 0 := by
  rw [MixedTensor.finrank_range_walledBrauerAction ℂ N m n, Finset.sum_filter,
    sum_sq_admissiblePathCount_eq_sum_sq_standardCount]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  split_ifs
  · rw [TauCeti.finrank_spechtModule μ]
  · rfl

/-- **Deficit identity in terms of `walledBrauerAction`** (`\eqref{eq:Dim1}`,
`\eqref{identityDims}`): `deficitDelta m n N + dim (A_{m, n}^N)` equals the admissible sum of
squares of stable dimensions. -/
theorem deficitDelta_eq_sub (m n N : ℕ) :
    deficitDelta m n N + Module.finrank ℂ (MixedTensor.walledBrauerAction ℂ N m n).range =
      ∑ γ : BrauerTriple m n, if IsAdmissible N γ then stableDim γ ^ 2 else 0 := by
  rw [deficitDelta_def, finrank_range_walledBrauerAction_eq_sum_sq_admissiblePathCount,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  have hadd := admissiblePathCount_add_deltaMod_eq_stableDim m n N γ
  by_cases hγ : IsAdmissible N γ
  · rw [ite_eq_left hγ, ite_eq_left hγ]
    rcases Nat.eq_zero_or_pos (deltaMod m n N γ) with h0 | hp
    · have hm : ¬ IsMod m n N γ := fun h ↦ by have := ((isMod_def m n N γ).mp h).2; omega
      rw [ite_eq_right hm, zero_add, show admissiblePathCount m n N γ = stableDim γ by omega]
    · rw [ite_eq_left ((isMod_def m n N γ).mpr ⟨hγ, hp⟩),
        show stableDim γ - deltaMod m n N γ = admissiblePathCount m n N γ by omega,
        Nat.sub_add_cancel (Nat.pow_le_pow_left (by omega) 2)]
  · simp [hγ, isMod_def]

/-- **Deficit identity in symmetric-group partition form** (`\eqref{identityDims}`): additive
identity relating `deficitDelta m n N`, `S_{m+n}` irrep squares with `c₁(μ) ≤ N`, and
admissible stable-dimension squares. -/
theorem deficitDelta_add_sum_sq_standardCount (m n N : ℕ) :
    deficitDelta m n N +
      (∑ μ : (m + n).Partition, if (YoungDiagram.ofPartition μ).colLen 0 ≤ N then
        standardCount (YoungDiagram.ofPartition μ) ^ 2 else 0) =
      ∑ γ : BrauerTriple m n, if IsAdmissible N γ then stableDim γ ^ 2 else 0 := by
  rw [← sum_sq_admissiblePathCount_eq_sum_sq_standardCount,
    ← finrank_range_walledBrauerAction_eq_sum_sq_admissiblePathCount]
  exact deficitDelta_eq_sub m n N

/-- Monotonicity inequality
`∑_{μ ⊢ m+n, c₁(μ) ≤ N} (f^μ)^2 ≤ ∑_{γ ∈ \widehat{BRT}} d(γ)^2`. -/
theorem sum_sq_standardCount_le_sum_sq_stableDim (m n N : ℕ) :
    (∑ μ : (m + n).Partition, if (YoungDiagram.ofPartition μ).colLen 0 ≤ N then
      standardCount (YoungDiagram.ofPartition μ) ^ 2 else 0) ≤
      ∑ γ : BrauerTriple m n, if IsAdmissible N γ then stableDim γ ^ 2 else 0 := by
  rw [← deficitDelta_add_sum_sq_standardCount m n N]; exact Nat.le_add_left _ _

/-- **Explicit subtraction form of `\eqref{identityDims}`**:
`Δ(m, n; N) = ∑_{γ ∈ \widehat{BRT}(m, n, N)} d_{m, n}(γ)^2 - ∑_{μ ⊢ m+n, c₁(μ) ≤ N} (f^μ)^2`. -/
theorem deficitDelta_eq_sub_standardCount (m n N : ℕ) :
    deficitDelta m n N =
      (∑ γ : BrauerTriple m n, if IsAdmissible N γ then stableDim γ ^ 2 else 0) -
        ∑ μ : (m + n).Partition, if (YoungDiagram.ofPartition μ).colLen 0 ≤ N then
          standardCount (YoungDiagram.ofPartition μ) ^ 2 else 0 := by
  have h := deficitDelta_add_sum_sq_standardCount m n N; omega

/-- **Artin–Wedderburn sum-of-squares identity for stable walled Brauer dimensions**:
`∑_{γ ∈ BRT(m, n)} d_{m, n}(γ)^2 = (m + n)!`. -/
theorem sum_sq_stableDim_eq_factorial (m n : ℕ) :
    ∑ γ : BrauerTriple m n, stableDim γ ^ 2 = (m + n)! := by
  have h := deficitDelta_add_sum_sq_standardCount m n (m + n)
  have hdel : deficitDelta m n (m + n) = 0 := by
    rw [deficitDelta_def]; refine Finset.sum_eq_zero fun γ _ ↦ ite_eq_right fun hm ↦ ?_
    have := deltaMod_eq_zero_of_le (le_refl (m + n)) γ
    have := ((isMod_def m n (m + n) γ).mp hm).2; omega
  have hall (μ : (m + n).Partition) : (YoungDiagram.ofPartition μ).colLen 0 ≤ m + n :=
    (YoungDiagram.colLen_zero_ofPartition μ).symm ▸ Nat.Partition.card_parts_le μ
  have hL : (∑ μ : (m + n).Partition, if (YoungDiagram.ofPartition μ).colLen 0 ≤ m + n then
      standardCount (YoungDiagram.ofPartition μ) ^ 2 else 0) = (m + n)! := by
    simp_rw [ite_eq_left (hall _)]; exact TauCeti.sum_sq_standardCount (m + n)
  have hR : (∑ γ : BrauerTriple m n, if IsAdmissible (m + n) γ then stableDim γ ^ 2 else 0) =
      ∑ γ : BrauerTriple m n, stableDim γ ^ 2 :=
    Finset.sum_congr rfl fun γ _ ↦ ite_eq_left (isAdmissible_of_le (m + n) (le_refl (m + n)) γ)
  rw [hdel, zero_add, hL, hR] at h; exact h.symm

end AdmissiblePathsAndSchurWeyl

end Papers.arxiv_2509_04234
