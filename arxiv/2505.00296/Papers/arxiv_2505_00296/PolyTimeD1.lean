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
public import CslibFrontier.Algorithms.WordRAM.Hungarian.Programs
public import CslibFrontier.Computability.WordRAM.Turing.ListOutput

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.WordRAM.Native
import CslibFrontier.Tactic.EncLen
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Algorithms for Unique-Preference Graphical House Allocation (`d = 1`)

This module formalizes:
1. A reusable polynomial-time Multi-Tape Turing Machine wrapper around `CslibFrontier`'s
   Word-RAM Hungarian algorithm (`computableInPolyTime_hungarianAssignment`) for bounded
   nonnegative integer `m × m` assignment problems.
2. **Claim 1 (`clm:d-is-1-matching`)**: when every agent prefers at most one house (`|P_a| ≤ 1`),
   the envy of any allocation `φ` equals `∑ a, w(a, φ(a))` where `w(a, h) = |Y_{a, h}|`.
3. **Theorem 1 (`thm:d-is-1`)**: a polynomial-time algorithm (`solveD1`, `ComputableInPolyTime`)
   computing a minimum-envy allocation for **OHAAN** when every agent prefers exactly one house.
4. **Corollary 2 (`aspects-graphs.tex:70`)**: a polynomial-time algorithm (`solveD1Happy`,
   `ComputableInPolyTime`) computing a minimum-envy, maximum-happiness allocation for **OHHAAN**
   when every agent prefers exactly one house.
-/

public section

namespace Papers.arxiv_2505_00296

open Turing.MultiTapeTM Cslib.WordRAM Cslib.Algorithms.WordRAM.Hungarian
  Cslib.Algorithms.Lean.MaxFlow

/-! ## Reusable Polynomial-Time Hungarian Bridge (Multi-Tape TM) -/

/-- Build a square `m × m` Hungarian instance from a row-major flat nonnegative cost list `costs`,
clamping every entry to at most `cap` so that `maxMag ≤ cap`. -/
@[expose] def hungarianInstBounded (m cap : ℕ) (costs : List ℕ) :
    Cslib.Algorithms.WordRAM.Hungarian.Instance where
  n := m
  cost p := Int.ofNat (min (costs.getD (p.1.val * m + p.2.val) 0) cap)

private theorem hungarianInstBounded_maxMag_le (m cap : ℕ) (costs : List ℕ) :
    (hungarianInstBounded m cap costs).maxMag ≤ cap := by
  unfold Instance.maxMag hungarianInstBounded
  refine Finset.sup_le fun p _ => ?_
  change (Int.ofNat (min (costs.getD (p.1.val * m + p.2.val) 0) cap)).natAbs ≤ cap
  exact Nat.min_le_right _ _

private theorem map_finRange_val (m : ℕ) :
    (List.finRange m).map Fin.val = List.range m := by
  refine List.ext_getElem (by simp) fun i hi _ => by simp

private theorem hungarianInstBounded_encode_eq (m cap : ℕ) (costs : List ℕ) :
    (hungarianInstBounded m cap costs).encode =
      m :: (List.range m).flatMap fun u =>
        (List.range m).map fun v =>
          2 * min (costs.getD (u * m + v) 0) cap := by
  unfold Instance.encode hungarianInstBounded
  congr 1
  rw [← map_finRange_val m, List.flatMap_map]
  refine List.flatMap_congr fun u _ => ?_
  rw [List.map_map]
  refine List.map_congr_left fun v _ => ?_
  dsimp only [Function.comp_apply]
  unfold Signed.encode
  have hnotlt : ¬ Int.ofNat (min (costs.getD (u.val * m + v.val) 0) cap) < 0 :=
    Int.not_lt.mpr (Int.natCast_nonneg _)
  simp only [hnotlt, ↓reduceIte, add_zero]
  rfl

private theorem computableInPolyTime_hungarianInstBounded_encode :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List ℕ => (hungarianInstBounded p.1.1 p.1.2 p.2).encode)
      (encPair (encPair encUnary encUnary) (encList encNat))
      (encList encNat) := by
  let encP := encPair (encPair encUnary encUnary) (encList encNat)
  have heq : (fun p : (ℕ × ℕ) × List ℕ => (hungarianInstBounded p.1.1 p.1.2 p.2).encode) =
      fun p => p.1.1 :: (List.range p.1.1).flatMap fun u =>
        (List.range p.1.1).map fun v =>
          2 * min (p.2.getD (u * p.1.1 + v) 0) p.1.2 := by
    funext p
    exact hungarianInstBounded_encode_eq p.1.1 p.1.2 p.2
  rw [heq]
  have hm : ComputableInPolyTime (fun p : (ℕ × ℕ) × List ℕ => p.1.1) encP encUnary := by
    fun_prop
  have hmBin : ComputableInPolyTime (fun p : (ℕ × ℕ) × List ℕ => p.1.1) encP encNat :=
    ComputableInPolyTime.unary_to_binary.comp hm
  have hrange : ComputableInPolyTime (fun p : (ℕ × ℕ) × List ℕ => List.range p.1.1)
      encP (encList encUnary) := by fun_prop
  have hrange2 : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × List ℕ) × ℕ => List.range q.1.1.1)
      (encPair encP encUnary) (encList encUnary) := by fun_prop
  have hbinLe : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.1 ≤ p.2))
      (encPair encNat encNat) encBool := by fun_prop
  have hbinMul : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 * p.2)
      (encPair encNat encNat) encNat := by fun_prop
  have hcell : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × List ℕ) × ℕ) × ℕ =>
        2 * min (q.1.1.2.getD (q.1.2 * q.1.1.1.1 + q.2) 0) q.1.1.1.2)
      (encPair (encPair encP encUnary) encUnary) encNat := by
    have hidx : ComputableInPolyTime
        (fun q : (((ℕ × ℕ) × List ℕ) × ℕ) × ℕ => q.1.2 * q.1.1.1.1 + q.2)
        (encPair (encPair encP encUnary) encUnary) encUnary := by fun_prop
    have hlist : ComputableInPolyTime
        (fun q : (((ℕ × ℕ) × List ℕ) × ℕ) × ℕ => q.1.1.2)
        (encPair (encPair encP encUnary) encUnary) (encList encNat) := by fun_prop
    have hval : ComputableInPolyTime
        (fun q : (((ℕ × ℕ) × List ℕ) × ℕ) × ℕ => q.1.1.2.getD (q.1.2 * q.1.1.1.1 + q.2) 0)
        (encPair (encPair encP encUnary) encUnary) encNat :=
      ComputableInPolyTime.listGetDWithInput hlist hidx 0
    have hcap : ComputableInPolyTime
        (fun q : (((ℕ × ℕ) × List ℕ) × ℕ) × ℕ => q.1.1.1.2)
        (encPair (encPair encP encUnary) encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
    have hle : ComputableInPolyTime
        (fun q : (((ℕ × ℕ) × List ℕ) × ℕ) × ℕ =>
          decide (q.1.1.2.getD (q.1.2 * q.1.1.1.1 + q.2) 0 ≤ q.1.1.1.2))
        (encPair (encPair encP encUnary) encUnary) encBool :=
      hbinLe.comp (hval.prod hcap)
    have hmin : ComputableInPolyTime
        (fun q : (((ℕ × ℕ) × List ℕ) × ℕ) × ℕ =>
          min (q.1.1.2.getD (q.1.2 * q.1.1.1.1 + q.2) 0) q.1.1.1.2)
        (encPair (encPair encP encUnary) encUnary) encNat := by
      have heq_min : (fun q : (((ℕ × ℕ) × List ℕ) × ℕ) × ℕ =>
            min (q.1.1.2.getD (q.1.2 * q.1.1.1.1 + q.2) 0) q.1.1.1.2) =
          fun q => if decide (q.1.1.2.getD (q.1.2 * q.1.1.1.1 + q.2) 0 ≤ q.1.1.1.2) then
            q.1.1.2.getD (q.1.2 * q.1.1.1.1 + q.2) 0 else q.1.1.1.2 := by
        funext q
        simp only [Nat.min_def, decide_eq_true_eq]
      rw [heq_min]
      exact hle.ite hval hcap
    exact hbinMul.comp ((ComputableInPolyTime.const 2).prod hmin)
  have hrow : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × List ℕ) × ℕ =>
        (List.range q.1.1.1).map fun v =>
          2 * min (q.1.2.getD (q.2 * q.1.1.1 + v) 0) q.1.1.2)
      (encPair encP encUnary) (encList encNat) :=
    ComputableInPolyTime.mapWithInput hrange2 hcell
  have hflat : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List ℕ =>
        (List.range p.1.1).flatMap fun u =>
          (List.range p.1.1).map fun v =>
            2 * min (p.2.getD (u * p.1.1 + v) 0) p.1.2)
      encP (encList encNat) :=
    ComputableInPolyTime.flatMapWithInput hrange hrow
  exact (ComputableInPolyTime.cons encNat).comp (hmBin.prod hflat)

/-- **Polynomial-time Multi-Tape TM Hungarian assignment solver.** Given `(m, cap)` in unary and
a flat row-major cost list `costs` in binary, computes the optimal `m × m` assignment list
`[col_0, …, col_{m-1}]` for costs clamped by `cap` in polynomial time. -/
theorem computableInPolyTime_hungarianAssignment :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List ℕ => (hungarianInstBounded p.1.1 p.1.2 p.2).assignment)
      (encPair (encPair encUnary encUnary) (encList encNat))
      (encList encNat) := by
  let encIn : ((ℕ × ℕ) × List ℕ) ↪ List Bool :=
    encPair (encPair encUnary encUnary) (encList encNat)
  let encFn : ((ℕ × ℕ) × List ℕ) → List ℕ :=
    fun p => (hungarianInstBounded p.1.1 p.1.2 p.2).encode
  have henc : ComputableInPolyTime encFn encIn (encList encNat) :=
    computableInPolyTime_hungarianInstBounded_encode
  let wb : ((ℕ × ℕ) × List ℕ) → ℕ := fun p =>
    2 * p.1.1 * p.1.1 + 8 * p.1.1 + 4 * (p.1.1 + 1) * p.1.2 + 4
  have hwb_ge : ∀ p, (hungarianInstBounded p.1.1 p.1.2 p.2).wordBound ≤ wb p := by
    intro p
    unfold Instance.wordBound
    have hmag := hungarianInstBounded_maxMag_le p.1.1 p.1.2 p.2
    dsimp only [wb, hungarianInstBounded] at *
    nlinarith
  have hm_le : ∀ p, p.1.1 ≤ (encIn p).length := by
    intro p
    simp only [encIn, length_encPair, encUnary_apply, List.length_replicate]
    omega
  have hcap_le : ∀ p, p.1.2 ≤ (encIn p).length := by
    intro p
    simp only [encIn, length_encPair, encUnary_apply, List.length_replicate]
    omega
  have hwb_poly : PolyBounded (fun p => (encIn p).length) wb := by
    refine PolyBounded.of_forall_le 20 2 fun p => ?_
    have h1 := hm_le p
    have h2 := hcap_le p
    dsimp only [wb]
    nlinarith
  have hlen_enc_poly :
      PolyBounded (fun p => (encIn p).length) (fun p => (encList encNat (encFn p)).length) :=
    henc.polyBounded_length
  obtain ⟨width, hwidth, hge⟩ := exists_unary_majorant (encIn := encIn)
    (hwb_poly.add (hlen_enc_poly.add (PolyBounded.const 1)))
  have hprog : assignmentProgram.ComputesListInTime (fun _ p => encFn p)
      (fun p _ => hungarianTime p.1.1)
      (fun p w => Fits w (hungarianInstBounded p.1.1 p.1.2 p.2).wordBound)
      (fun p => (hungarianInstBounded p.1.1 p.1.2 p.2).assignment) :=
    fun p _ hw _ => executesList_assignment (hungarianInstBounded p.1.1 p.1.2 p.2) hw
  refine hprog.turingComputableInPolyTime_of_width checkedOp_polyTime hwidth
    (fun p => ?_) (fun p => ?_) henc ?_ ?_
  · have h1 := hge p
    have h2 := hwb_ge p
    have hlt : wb p < 2 ^ (width p) :=
      lt_of_le_of_lt (by omega : wb p ≤ width p) (Nat.lt_two_pow_self)
    exact lt_of_le_of_lt h2 hlt
  · exact inputFits_of_length_encList_le (by have := hge p; omega)
  · refine PolyBounded.of_forall_le 300 3 fun p => ?_
    have h1 : p.1.1 ≤ (encIn p).length := hm_le p
    dsimp only [encIn] at h1
    set L := (encPair (encPair encUnary encUnary) (encList encNat) p).length
    have hsq : p.1.1 ^ 2 ≤ (L + 1) ^ 2 := by nlinarith
    have hcu : p.1.1 ^ 3 ≤ (L + 1) ^ 3 := by nlinarith
    unfold hungarianTime
    nlinarith
  · refine PolyBounded.of_forall_le 1 1 fun p => ?_
    have h1 : p.1.1 ≤ (encIn p).length := hm_le p
    dsimp only [encIn] at h1
    rw [Instance.length_assignment]
    dsimp only [hungarianInstBounded]
    simp only [one_mul, pow_one]
    omega

/-- Given any `n ≤ m` and a cost matrix `cost : Fin n → Fin m → ℕ`, padding rows `n, …, m-1`
with `0` and taking the first `n` entries of a minimum-cost perfect matching of the padded
`m × m` matrix produces an injective function `φ : Fin n → Fin m` minimizing
`∑ a : Fin n, cost a (φ a)` over all injective `ψ : Fin n → Fin m`. -/
theorem hungarian_rectangular_optimal {n m : ℕ} (hnm : n ≤ m) (cost : Fin n → Fin m → ℕ)
    (cap : ℕ) (hcap : ∀ a h, cost a h ≤ cap) (costs : List ℕ)
    (hcosts : ∀ (u v : Fin m),
      costs.getD (u.val * m + v.val) 0 =
        if hu : u.val < n then cost ⟨u.val, hu⟩ v else 0) :
    let inst := hungarianInstBounded m cap costs
    let l := inst.assignment.take n
    l.length = n ∧ (∀ i (hi : i < l.length), l[i] < m) ∧ l.Nodup ∧
      ∀ (hl : l.length = n ∧ (∀ i (hi : i < l.length), l[i] < m) ∧ l.Nodup),
        let φ : Fin n → Fin m := fun a => ⟨l[a.val]'(hl.1.symm ▸ a.isLt),
          hl.2.1 a.val (hl.1.symm ▸ a.isLt)⟩
        Function.Injective φ ∧
        ∀ ψ : Fin n → Fin m, Function.Injective ψ →
          ∑ a : Fin n, cost a (φ a) ≤ ∑ a : Fin n, cost a (ψ a) := by
  intro inst l
  have hlen_ass : inst.assignment.length = m := inst.length_assignment
  have hl_len : l.length = n := by simp [l, hlen_ass, hnm]
  have hl_get : ∀ a : Fin n,
      l[a.val]'(hl_len.symm ▸ a.isLt) =
        (inst.assignedCol ⟨a.val, lt_of_lt_of_le a.isLt hnm⟩).val := by
    intro a
    simp only [l, List.getElem_take]
    exact inst.getElem_assignment ⟨a.val, lt_of_lt_of_le a.isLt hnm⟩
  have hcol_inj : Function.Injective inst.assignedCol := by
    intro u₁ u₂ heq
    obtain ⟨⟨⟨_, _, hright_inj⟩, _⟩, _⟩ := (hungarian_correct inst.cost).1
    exact hright_inj u₁ u₂ (inst.assignedCol u₁)
      (inst.mem_matching_assignedCol u₁)
      (heq.symm ▸ inst.mem_matching_assignedCol u₂)
  have hl_lt : ∀ i (hi : i < l.length), l[i] < m := by
    intro i hi
    have hi' : i < n := hl_len ▸ hi
    rw [hl_get ⟨i, hi'⟩]
    exact (inst.assignedCol ⟨i, lt_of_lt_of_le hi' hnm⟩).isLt
  have hl_nodup : l.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    have hi' : i.val < n := hl_len ▸ i.isLt
    have hj' : j.val < n := hl_len ▸ j.isLt
    have h1 := hl_get ⟨i.val, hi'⟩
    have h2 := hl_get ⟨j.val, hj'⟩
    have hval : (inst.assignedCol ⟨i.val, lt_of_lt_of_le hi' hnm⟩).val =
        (inst.assignedCol ⟨j.val, lt_of_lt_of_le hj' hnm⟩).val :=
      h1.symm.trans (hij.trans h2)
    have hfin := hcol_inj (Fin.ext hval)
    exact Fin.ext (Fin.mk.inj hfin)
  refine ⟨hl_len, hl_lt, hl_nodup, fun hl => ?_⟩
  intro φ
  have hφ_eq : ∀ a : Fin n, φ a = inst.assignedCol ⟨a.val, lt_of_lt_of_le a.isLt hnm⟩ := by
    intro a
    exact Fin.ext (hl_get a)
  have hφ_inj : Function.Injective φ := by
    intro a b hab
    rw [hφ_eq a, hφ_eq b] at hab
    exact Fin.ext (Fin.mk.inj (hcol_inj hab))
  refine ⟨hφ_inj, fun ψ hψ => ?_⟩
  -- Extend `ψ : Fin n → Fin m` to a permutation `σ : Fin m ≃ Fin m`
  let s : Finset (Fin m) := Finset.univ.image ψ
  have hs_card : s.card = n := by
    rw [Finset.card_image_of_injective _ hψ, Finset.card_fin]
  have heq_rem : Fintype.card {v : Fin m // v ∉ s} = Fintype.card (Fin (m - n)) := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_fin]
    have : Fintype.card {x // x ∈ s} = s.card := Fintype.card_coe s
    rw [this, hs_card]
  let eRem : Fin (m - n) ≃ {v : Fin m // v ∉ s} := (Fintype.equivOfCardEq heq_rem).symm
  let σ : Fin m → Fin m := fun u =>
    if hu : u.val < n then ψ ⟨u.val, hu⟩ else (eRem ⟨u.val - n, by omega⟩).val
  have hσ_inj : Function.Injective σ := by
    intro u₁ u₂ heq
    simp only [σ] at heq
    split_ifs at heq with h1 h2 h2
    · exact Fin.ext (Fin.mk.inj (hψ heq))
    · exfalso
      have hmem : ψ ⟨u₁.val, h1⟩ ∈ s := Finset.mem_image_of_mem ψ (Finset.mem_univ _)
      exact (eRem ⟨u₂.val - n, by omega⟩).2 (heq ▸ hmem)
    · exfalso
      have hmem : ψ ⟨u₂.val, h2⟩ ∈ s := Finset.mem_image_of_mem ψ (Finset.mem_univ _)
      exact (eRem ⟨u₁.val - n, by omega⟩).2 (heq.symm ▸ hmem)
    · have hsub : eRem ⟨u₁.val - n, by omega⟩ = eRem ⟨u₂.val - n, by omega⟩ := Subtype.ext heq
      have hfin := eRem.injective hsub
      have hval : u₁.val - n = u₂.val - n := Fin.mk.inj hfin
      exact Fin.ext (by omega)
  have hσ_bij : Function.Bijective σ := Finite.injective_iff_bijective.mp hσ_inj
  -- Matching induced by `σ` is a perfect matching
  let Mσ : Finset (Fin m × Fin m) := Finset.univ.image fun u => (u, σ u)
  have hMσ_perf : IsPerfectMatching (fun _ => true) Mσ := by
    refine ⟨⟨fun _ _ => rfl, ?_, ?_⟩, ?_, ?_⟩
    · intro u v₁ v₂ h1 h2
      simp only [Mσ, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq] at h1 h2
      obtain ⟨_, rfl, rfl⟩ := h1
      obtain ⟨_, rfl, rfl⟩ := h2
      rfl
    · intro v u₁ u₂ h1 h2
      simp only [Mσ, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq] at h1 h2
      obtain ⟨_, rfl, h1⟩ := h1
      obtain ⟨_, rfl, h2⟩ := h2
      exact hσ_inj (h1.trans h2.symm)
    · ext u
      simp only [mem_matchedLeft, Mσ, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq,
        iff_true]
      exact ⟨σ u, u, rfl, rfl⟩
    · ext v
      simp only [mem_matchedRight, Mσ, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq,
        iff_true]
      obtain ⟨u, hu⟩ := hσ_bij.2 v
      exact ⟨u, u, rfl, hu⟩
  -- Optimality of Hungarian matching
  have hopt := (inst.isMinCostPerfectMatching_assignment).2 Mσ hMσ_perf
  rw [inst.image_assignedCol_eq_matching, ← inst.sum_cost_assignedCol] at hopt
  let costFn : Fin m × Fin m → ℤ := fun p => inst.cost p
  have hcost_Mσ : matchingCost inst.cost Mσ = ∑ u : Fin m, costFn (u, σ u) := by
    unfold matchingCost
    change ∑ e ∈ Finset.univ.image (fun u : Fin m => (u, σ u)), costFn e = _
    rw [Finset.sum_image]
    intro u₁ _ u₂ _ h
    exact (Prod.mk.inj h).1
  rw [hcost_Mσ] at hopt
  have hcost_eq : ∀ (u v : Fin m),
      costFn (u, v) = if hu : u.val < n then (cost ⟨u.val, hu⟩ v : ℤ) else 0 := by
    intro u v
    change Int.ofNat (min (costs.getD (u.val * m + v.val) 0) cap) = _
    rw [hcosts u v]
    split_ifs with hu
    · rw [Nat.min_eq_left (hcap ⟨u.val, hu⟩ v)]; rfl
    · simp
  have hsum_left : (∑ u : Fin m, costFn (u, inst.assignedCol u)) =
      ((∑ a : Fin n, cost a (φ a) : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
    have hsplit : (∑ u : Fin m, costFn (u, inst.assignedCol u)) =
        ∑ u ∈ Finset.univ.filter (fun u : Fin m => u.val < n),
          costFn (u, inst.assignedCol u) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun u _ hu => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hu
      rw [hcost_eq u (inst.assignedCol u)]
      simp [not_lt.mpr hu]
    rw [hsplit]
    refine Finset.sum_bij (fun (u : Fin m) hu => ⟨u.val, (Finset.mem_filter.mp hu).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun u₁ _ u₂ _ h => Fin.ext (Fin.mk.inj h))
      (fun a _ => ⟨⟨a.val, lt_of_lt_of_le a.isLt hnm⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.isLt⟩, rfl⟩)
      (fun u hu => ?_)
    have hu' : u.val < n := (Finset.mem_filter.mp hu).2
    rw [hcost_eq u (inst.assignedCol u)]
    simp only [hu', ↓reduceDIte, hφ_eq]
    congr 2
  have hsum_right : (∑ u : Fin m, costFn (u, σ u)) =
      ((∑ a : Fin n, cost a (ψ a) : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
    have hsplit : (∑ u : Fin m, costFn (u, σ u)) =
        ∑ u ∈ Finset.univ.filter (fun u : Fin m => u.val < n), costFn (u, σ u) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun u _ hu => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hu
      rw [hcost_eq u (σ u)]
      simp [not_lt.mpr hu]
    rw [hsplit]
    refine Finset.sum_bij (fun (u : Fin m) hu => ⟨u.val, (Finset.mem_filter.mp hu).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun u₁ _ u₂ _ h => Fin.ext (Fin.mk.inj h))
      (fun a _ => ⟨⟨a.val, lt_of_lt_of_le a.isLt hnm⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.isLt⟩, rfl⟩)
      (fun u hu => ?_)
    have hu' : u.val < n := (Finset.mem_filter.mp hu).2
    rw [hcost_eq u (σ u)]
    simp [σ, hu']
  change (∑ u : Fin m, costFn (u, inst.assignedCol u)) ≤ ∑ u : Fin m, costFn (u, σ u) at hopt
  rw [hsum_left, hsum_right] at hopt
  exact_mod_cast hopt

/-! ## Claim 1 (`clm:d-is-1-matching`): Envy Equals Bipartite Matching Cost when `d = 1` -/

section Claim1

variable {A H : Type*} [Fintype A] [DecidableEq H]

/-- Weight `w(a, h) = |Y_{a, h}| = |{a' ∈ N_{G_A}(a) | P_{a'} = {h}}|` in Algorithm 1
(`aspects-graphs.tex:28`). -/
@[expose] def d1Weight (G : SimpleGraph A) [DecidableRel G.Adj] (P : A → Finset H)
    (a : A) (h : H) : ℕ :=
  (Finset.univ.filter fun a' => G.Adj a a' ∧ P a' = {h}).card

/-- **Claim 1 (`clm:d-is-1-matching`, `aspects-graphs.tex:31`)**: when every agent prefers at
most one house (`∀ a, |P_a| ≤ 1`, in particular `d = 1`), the number of envious agents under any
allocation `φ` equals the matching cost `∑ a, d1Weight G P a (φ a)`. -/
theorem envy_eq_sum_d1Weight (G : SimpleGraph A) [DecidableRel G.Adj] (P : A → Finset H)
    (hd : ∀ a : A, (P a).card ≤ 1) {φ : A → H} (hφ : IsAllocation φ) :
    envy G P φ = ∑ a : A, d1Weight G P a (φ a) := by
  classical
  let Y : A → Finset A := fun a => Finset.univ.filter fun a' => G.Adj a a' ∧ P a' = {φ a}
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset A) : Set A) Y := by
    intro a₁ _ a₂ _ hne
    change Disjoint (Y a₁) (Y a₂)
    rw [Finset.disjoint_left]
    intro a' h1 h2
    simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    have hsing : ({φ a₁} : Finset H) = {φ a₂} := h1.2.symm.trans h2.2
    exact hne (hφ (Finset.singleton_injective hsing))
  have hunion : Finset.univ.biUnion Y = Finset.univ.filter fun a' => IsEnvious G P φ a' := by
    ext a'
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Y, Finset.mem_filter,
      isEnvious_iff]
    constructor
    · rintro ⟨a, hadj, hPa'⟩
      have hne : a' ≠ a := (G.ne_of_adj hadj).symm
      refine ⟨?_, a, (G.adj_comm a a').mp hadj, by rw [hPa']; exact Finset.mem_singleton_self _⟩
      rw [hPa', Finset.mem_singleton]
      exact fun heq => hne (hφ heq)
    · rintro ⟨_, a, hadj, hmem⟩
      refine ⟨a, (G.adj_comm a' a).mp hadj, ?_⟩
      have hcard : (P a').card = 1 :=
        le_antisymm (hd a') (Finset.card_pos.mpr ⟨φ a, hmem⟩)
      obtain ⟨h₀, hh₀⟩ := Finset.card_eq_one.mp hcard
      rw [hh₀] at hmem ⊢
      rw [Finset.mem_singleton.mp hmem]
  rw [envy_eq_card]; unfold d1Weight
  rw [← hunion, Finset.card_biUnion hdisj]

/-- Modified weight for **OHHAAN** (`aspects-graphs.tex:61`, scaled by `n + 1` and shifted by
`+1` to stay nonnegative): `w'(a, h) = (n + 1) * w(a, h) + (if h ∈ P_a then 0 else 1)`. -/
@[expose] def d1HappyWeight (G : SimpleGraph A) [DecidableRel G.Adj] (P : A → Finset H)
    (a : A) (h : H) : ℕ :=
  (Fintype.card A + 1) * d1Weight G P a h + if h ∈ P a then 0 else 1

theorem sum_d1HappyWeight (G : SimpleGraph A) [DecidableRel G.Adj] (P : A → Finset H)
    (hd : ∀ a : A, (P a).card ≤ 1) {φ : A → H} (hφ : IsAllocation φ) :
    ∑ a : A, d1HappyWeight G P a (φ a) =
      (Fintype.card A + 1) * envy G P φ + (Fintype.card A - happiness P φ) := by
  classical
  simp only [d1HappyWeight, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← envy_eq_sum_d1Weight G P hd hφ]
  congr 1
  have hpart : (Finset.univ.filter fun a : A => φ a ∈ P a).card +
      (Finset.univ.filter fun a : A => φ a ∉ P a).card = Fintype.card A := by
    rw [← Finset.card_union_of_disjoint]
    · convert Finset.card_univ
      ext a; simp [em]
    · rw [Finset.disjoint_filter]
      intro a _ h1 h2; exact h2 h1
  have hsum_unhappy : (∑ a : A, if φ a ∈ P a then (0 : ℕ) else 1) =
      (Finset.univ.filter fun a : A => φ a ∉ P a).card := by
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul, mul_one]
  rw [hsum_unhappy]
  change (Finset.univ.filter fun a : A => φ a ∉ P a).card =
    Fintype.card A - (Finset.univ.filter fun a : A => φ a ∈ P a).card
  omega

/-- Minimizing `(n + 1) * envy + (n - happiness)` is equivalent to solving **OHHAAN**. -/
theorem isOptimallyHappy_of_min_lex (G : SimpleGraph A) [DecidableRel G.Adj]
    (P : A → Finset H) {φ : A → H} (hφ : IsAllocation φ)
    (hmin : ∀ ψ : A → H, IsAllocation ψ →
      (Fintype.card A + 1) * envy G P φ + (Fintype.card A - happiness P φ) ≤
        (Fintype.card A + 1) * envy G P ψ + (Fintype.card A - happiness P ψ)) :
    IsOptimallyHappy G P φ := by
  have hminE : IsMinEnvy G P φ := by
    refine ⟨hφ, fun ψ hψ => ?_⟩
    have hle := hmin ψ hψ
    have h1 := happiness_le_card P φ
    have h2 := happiness_le_card P ψ
    by_contra hlt
    push Not at hlt
    have hstep : envy G P ψ + 1 ≤ envy G P φ := hlt
    have hmul : (Fintype.card A + 1) * (envy G P ψ + 1) ≤ (Fintype.card A + 1) * envy G P φ :=
      Nat.mul_le_mul_left _ hstep
    rw [Nat.mul_add, mul_one] at hmul
    omega
  refine ⟨hminE, fun ψ hψ => ?_⟩
  have hle := hmin ψ hψ.1
  have heq : envy G P φ = envy G P ψ :=
    le_antisymm (hminE.2 ψ hψ.1) (hψ.2 φ hφ)
  have h1 := happiness_le_card P φ
  have h2 := happiness_le_card P ψ
  rw [heq] at hle
  omega

end Claim1

/-! ## Algorithm 1 (`thm:d-is-1`) and Corollary 2 (`OHHAAN` for `d = 1`) -/

/-- Executable weight table for Algorithm 1 on a `RawGHA` input `((n, m), (adjBits, prefBits))`:
flat `m × m` cost list with row `a < n` weighted by `|Y_{a, h}|` and padding rows `a ≥ n`
weighted by `0`. -/
@[expose] def rawD1CostList (r : GHAInstance.RawGHA) : List ℕ :=
  let n := r.1.1
  let m := r.1.2
  let adjB := r.2.1
  let prefB := r.2.2
  (List.range m).flatMap fun a =>
    (List.range m).map fun h =>
      if decide (a < n) then
        (List.range n).countP fun a' =>
          adjB.getD (a * n + a') false &&
          prefB.getD (a' * m + h) false
      else 0

/-- Executable weight table for the **OHHAAN** modification of Algorithm 1:
`(n + 1) * |Y_{a, h}| + (if h ∈ P_a then 0 else 1)` for `a < n`, `0` for padding rows. -/
@[expose] def rawD1HappyCostList (r : GHAInstance.RawGHA) : List ℕ :=
  let n := r.1.1
  let m := r.1.2
  let adjB := r.2.1
  let prefB := r.2.2
  (List.range m).flatMap fun a =>
    (List.range m).map fun h =>
      if decide (a < n) then
        (n + 1) * ((List.range n).countP fun a' =>
          adjB.getD (a * n + a') false &&
          prefB.getD (a' * m + h) false) +
          if prefB.getD (a * m + h) false then 0 else 1
      else 0

private theorem computableInPolyTime_rawD1Cell :
    ComputableInPolyTime
      (fun q : (GHAInstance.RawGHA × ℕ) × ℕ =>
        (List.range q.1.1.1.1).countP fun a' =>
          q.1.1.2.1.getD (q.1.2 * q.1.1.1.1 + a') false &&
          q.1.1.2.2.getD (a' * q.1.1.1.2 + q.2) false)
      (encPair (encPair GHAInstance.encRawGHA encUnary) encUnary) encUnary := by
  let encQ := encPair (encPair GHAInstance.encRawGHA encUnary) encUnary
  have hrng : ComputableInPolyTime
      (fun q : (GHAInstance.RawGHA × ℕ) × ℕ => List.range q.1.1.1.1)
      encQ (encList encUnary) := by fun_prop
  have hboolAnd : ComputableInPolyTime (fun p : Bool × Bool => p.1 && p.2)
      (encPair encBool encBool) encBool := by fun_prop
  have hpred : ComputableInPolyTime
      (fun s : ((GHAInstance.RawGHA × ℕ) × ℕ) × ℕ =>
        s.1.1.1.2.1.getD (s.1.1.2 * s.1.1.1.1.1 + s.2) false &&
        s.1.1.1.2.2.getD (s.2 * s.1.1.1.1.2 + s.1.2) false)
      (encPair encQ encUnary) encBool := by
    have h1 : ComputableInPolyTime
        (fun s : ((GHAInstance.RawGHA × ℕ) × ℕ) × ℕ =>
          s.1.1.1.2.1.getD (s.1.1.2 * s.1.1.1.1.1 + s.2) false)
        (encPair encQ encUnary) encBool :=
      ComputableInPolyTime.bitsGetDWithInput (by fun_prop) (by fun_prop) false
    have h2 : ComputableInPolyTime
        (fun s : ((GHAInstance.RawGHA × ℕ) × ℕ) × ℕ =>
          s.1.1.1.2.2.getD (s.2 * s.1.1.1.1.2 + s.1.2) false)
        (encPair encQ encUnary) encBool :=
      ComputableInPolyTime.bitsGetDWithInput (by fun_prop) (by fun_prop) false
    exact hboolAnd.comp (h1.prod h2)
  exact ComputableInPolyTime.countPWithInput hrng hpred

private theorem computableInPolyTime_rawD1CostList :
    ComputableInPolyTime rawD1CostList GHAInstance.encRawGHA (encList encNat) := by
  unfold rawD1CostList
  have hr1 : ComputableInPolyTime (fun r : GHAInstance.RawGHA => List.range r.1.2)
      GHAInstance.encRawGHA (encList encUnary) := by fun_prop
  have hr2 : ComputableInPolyTime (fun q : GHAInstance.RawGHA × ℕ => List.range q.1.1.2)
      (encPair GHAInstance.encRawGHA encUnary) (encList encUnary) := by fun_prop
  have hcond : ComputableInPolyTime
      (fun q : (GHAInstance.RawGHA × ℕ) × ℕ => decide (q.1.2 < q.1.1.1.1))
      (encPair (encPair GHAInstance.encRawGHA encUnary) encUnary) encBool := by fun_prop
  have hthen : ComputableInPolyTime
      (fun q : (GHAInstance.RawGHA × ℕ) × ℕ =>
        (List.range q.1.1.1.1).countP fun a' =>
          q.1.1.2.1.getD (q.1.2 * q.1.1.1.1 + a') false &&
          q.1.1.2.2.getD (a' * q.1.1.1.2 + q.2) false)
      (encPair (encPair GHAInstance.encRawGHA encUnary) encUnary) encNat :=
    ComputableInPolyTime.unary_to_binary.comp computableInPolyTime_rawD1Cell
  have hcell : ComputableInPolyTime
      (fun q : (GHAInstance.RawGHA × ℕ) × ℕ =>
        if decide (q.1.2 < q.1.1.1.1) then
          (List.range q.1.1.1.1).countP fun a' =>
            q.1.1.2.1.getD (q.1.2 * q.1.1.1.1 + a') false &&
            q.1.1.2.2.getD (a' * q.1.1.1.2 + q.2) false
        else 0)
      (encPair (encPair GHAInstance.encRawGHA encUnary) encUnary) encNat :=
    hcond.ite hthen (ComputableInPolyTime.const 0)
  have hrow : ComputableInPolyTime
      (fun q : GHAInstance.RawGHA × ℕ =>
        (List.range q.1.1.2).map fun h =>
          if decide (q.2 < q.1.1.1) then
            (List.range q.1.1.1).countP fun a' =>
              q.1.2.1.getD (q.2 * q.1.1.1 + a') false &&
              q.1.2.2.getD (a' * q.1.1.2 + h) false
          else 0)
      (encPair GHAInstance.encRawGHA encUnary) (encList encNat) :=
    ComputableInPolyTime.mapWithInput hr2 hcell
  exact ComputableInPolyTime.flatMapWithInput hr1 hrow

private theorem computableInPolyTime_rawD1HappyCostList :
    ComputableInPolyTime rawD1HappyCostList GHAInstance.encRawGHA (encList encNat) := by
  unfold rawD1HappyCostList
  have hbinMul : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 * p.2)
      (encPair encNat encNat) encNat := by fun_prop
  have hbinAdd : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 + p.2)
      (encPair encNat encNat) encNat := by fun_prop
  have hr1 : ComputableInPolyTime (fun r : GHAInstance.RawGHA => List.range r.1.2)
      GHAInstance.encRawGHA (encList encUnary) := by fun_prop
  have hr2 : ComputableInPolyTime (fun q : GHAInstance.RawGHA × ℕ => List.range q.1.1.2)
      (encPair GHAInstance.encRawGHA encUnary) (encList encUnary) := by fun_prop
  have hcond : ComputableInPolyTime
      (fun q : (GHAInstance.RawGHA × ℕ) × ℕ => decide (q.1.2 < q.1.1.1.1))
      (encPair (encPair GHAInstance.encRawGHA encUnary) encUnary) encBool := by fun_prop
  have hcnt : ComputableInPolyTime
      (fun q : (GHAInstance.RawGHA × ℕ) × ℕ =>
        (List.range q.1.1.1.1).countP fun a' =>
          q.1.1.2.1.getD (q.1.2 * q.1.1.1.1 + a') false &&
          q.1.1.2.2.getD (a' * q.1.1.1.2 + q.2) false)
      (encPair (encPair GHAInstance.encRawGHA encUnary) encUnary) encNat :=
    ComputableInPolyTime.unary_to_binary.comp computableInPolyTime_rawD1Cell
  have hn1 : ComputableInPolyTime
      (fun q : (GHAInstance.RawGHA × ℕ) × ℕ => q.1.1.1.1 + 1)
      (encPair (encPair GHAInstance.encRawGHA encUnary) encUnary) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
  have hmul : ComputableInPolyTime
      (fun q : (GHAInstance.RawGHA × ℕ) × ℕ =>
        (q.1.1.1.1 + 1) * ((List.range q.1.1.1.1).countP fun a' =>
          q.1.1.2.1.getD (q.1.2 * q.1.1.1.1 + a') false &&
          q.1.1.2.2.getD (a' * q.1.1.1.2 + q.2) false))
      (encPair (encPair GHAInstance.encRawGHA encUnary) encUnary) encNat :=
    hbinMul.comp (hn1.prod hcnt)
  have hpref : ComputableInPolyTime
      (fun q : (GHAInstance.RawGHA × ℕ) × ℕ =>
        q.1.1.2.2.getD (q.1.2 * q.1.1.1.2 + q.2) false)
      (encPair (encPair GHAInstance.encRawGHA encUnary) encUnary) encBool :=
    ComputableInPolyTime.bitsGetDWithInput (by fun_prop) (by fun_prop) false
  have hpen : ComputableInPolyTime
      (fun q : (GHAInstance.RawGHA × ℕ) × ℕ =>
        if q.1.1.2.2.getD (q.1.2 * q.1.1.1.2 + q.2) false then (0 : ℕ) else 1)
      (encPair (encPair GHAInstance.encRawGHA encUnary) encUnary) encNat :=
    hpref.ite (ComputableInPolyTime.const 0) (ComputableInPolyTime.const 1)
  have hthen : ComputableInPolyTime
      (fun q : (GHAInstance.RawGHA × ℕ) × ℕ =>
        (q.1.1.1.1 + 1) * ((List.range q.1.1.1.1).countP fun a' =>
          q.1.1.2.1.getD (q.1.2 * q.1.1.1.1 + a') false &&
          q.1.1.2.2.getD (a' * q.1.1.1.2 + q.2) false) +
        if q.1.1.2.2.getD (q.1.2 * q.1.1.1.2 + q.2) false then 0 else 1)
      (encPair (encPair GHAInstance.encRawGHA encUnary) encUnary) encNat :=
    hbinAdd.comp (hmul.prod hpen)
  have hcell : ComputableInPolyTime
      (fun q : (GHAInstance.RawGHA × ℕ) × ℕ =>
        if decide (q.1.2 < q.1.1.1.1) then
          (q.1.1.1.1 + 1) * ((List.range q.1.1.1.1).countP fun a' =>
            q.1.1.2.1.getD (q.1.2 * q.1.1.1.1 + a') false &&
            q.1.1.2.2.getD (a' * q.1.1.1.2 + q.2) false) +
          if q.1.1.2.2.getD (q.1.2 * q.1.1.1.2 + q.2) false then 0 else 1
        else 0)
      (encPair (encPair GHAInstance.encRawGHA encUnary) encUnary) encNat :=
    hcond.ite hthen (ComputableInPolyTime.const 0)
  have hrow : ComputableInPolyTime
      (fun q : GHAInstance.RawGHA × ℕ =>
        (List.range q.1.1.2).map fun h =>
          if decide (q.2 < q.1.1.1) then
            (q.1.1.1 + 1) * ((List.range q.1.1.1).countP fun a' =>
              q.1.2.1.getD (q.2 * q.1.1.1 + a') false &&
              q.1.2.2.getD (a' * q.1.1.2 + h) false) +
            if q.1.2.2.getD (q.2 * q.1.1.2 + h) false then 0 else 1
          else 0)
      (encPair GHAInstance.encRawGHA encUnary) (encList encNat) :=
    ComputableInPolyTime.mapWithInput hr2 hcell
  exact ComputableInPolyTime.flatMapWithInput hr1 hrow

/-- Executable solver for **Theorem 1 (`thm:d-is-1`)**: runs Algorithm 1 via Hungarian on
`rawD1CostList` and returns the optimal allocation as a `List ℕ` when `n ≤ m`. -/
@[expose] def solveD1Raw (r : GHAInstance.RawGHA) : Option (List ℕ) :=
  let n := r.1.1
  let m := r.1.2
  if decide (n ≤ m) then
    some ((hungarianInstBounded m n (rawD1CostList r)).assignment.take n)
  else none

/-- Executable solver for **Corollary 2 (`OHHAAN` for `d = 1`)**: runs the modified-weight
Hungarian algorithm on `rawD1HappyCostList` and returns the optimal allocation when `n ≤ m`. -/
@[expose] def solveD1HappyRaw (r : GHAInstance.RawGHA) : Option (List ℕ) :=
  let n := r.1.1
  let m := r.1.2
  if decide (n ≤ m) then
    some ((hungarianInstBounded m ((n + 1) * n + 1) (rawD1HappyCostList r)).assignment.take n)
  else none

/-- Algorithm 1 on `GHAInstance` (`thm:d-is-1`). -/
@[expose] def solveD1 (x : GHAInstance) : Option (List ℕ) :=
  solveD1Raw x.toRaw

/-- Modified Algorithm 1 for **OHHAAN** on `GHAInstance` (Corollary 2). -/
@[expose] def solveD1Happy (x : GHAInstance) : Option (List ℕ) :=
  solveD1HappyRaw x.toRaw

private theorem countP_range_eq_d1Weight (x : GHAInstance) (hd : ∀ a, (x.prefs a).card = 1)
    (a : Fin x.numAgents) (v : Fin x.numHouses) :
    ((List.range x.numAgents).countP fun a' =>
        x.adjBits.getD (a.val * x.numAgents + a') false &&
        x.prefBits.getD (a' * x.numHouses + v.val) false) =
      d1Weight x.graph x.prefs a v := by
  unfold d1Weight
  rw [← map_finRange_val x.numAgents, List.countP_map]
  have hpred : (fun a' : Fin x.numAgents =>
      x.adjBits.getD (a.val * x.numAgents + a'.val) false &&
      x.prefBits.getD (a'.val * x.numHouses + v.val) false) =
      fun a' : Fin x.numAgents => decide (x.graph.Adj a a' ∧ x.prefs a' = {v}) := by
    funext a'
    rw [x.getD_adjBits a a', x.getD_prefBits a' v]
    refine Bool.eq_iff_iff.mpr ?_
    rw [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨hadj, hpref⟩
      refine ⟨hadj, ?_⟩
      have hmem : v ∈ x.prefs a' := (x.mem_prefs_iff a' v).mpr hpref
      obtain ⟨h₀, hh₀⟩ := Finset.card_eq_one.mp (hd a')
      rw [hh₀] at hmem ⊢
      rw [Finset.mem_singleton.mp hmem]
    · rintro ⟨hadj, hsing⟩
      refine ⟨hadj, (x.mem_prefs_iff a' v).mp ?_⟩
      rw [hsing]
      exact Finset.mem_singleton_self v
  have hcomp : ((fun a' =>
      x.adjBits.getD (a.val * x.numAgents + a') false &&
      x.prefBits.getD (a' * x.numHouses + v.val) false) ∘ Fin.val) =
      fun a' : Fin x.numAgents => decide (x.graph.Adj a a' ∧ x.prefs a' = {v}) := hpred
  rw [hcomp, List.countP_eq_length_filter]
  have hnd : (List.finRange x.numAgents).Nodup := List.nodup_finRange _
  rw [← List.toFinset_card_of_nodup (hnd.filter _)]
  congr 1
  ext a'
  simp

private theorem getD_rawD1CostList (x : GHAInstance) (hd : ∀ a, (x.prefs a).card = 1)
    (u v : Fin x.numHouses) :
    (rawD1CostList x.toRaw).getD (u.val * x.numHouses + v.val) 0 =
      if hu : u.val < x.numAgents then
        d1Weight x.graph x.prefs ⟨u.val, hu⟩ v
      else 0 := by
  let f : ℕ → List ℕ := fun a => (List.range x.numHouses).map fun h =>
    if decide (a < x.numAgents) then
      (List.range x.numAgents).countP fun a' =>
        x.adjBits.getD (a * x.numAgents + a') false &&
        x.prefBits.getD (a' * x.numHouses + h) false
    else 0
  have hraw_eq : rawD1CostList x.toRaw = (List.range x.numHouses).flatMap f := rfl
  have hlen : ∀ a ∈ List.range x.numHouses, (f a).length = x.numHouses := fun a _ => by simp [f]
  have hlt : u.val * x.numHouses + v.val < ((List.range x.numHouses).flatMap f).length := by
    simp only [List.length_flatMap, f, List.length_map, List.length_range,
      List.map_const', List.sum_replicate, smul_eq_mul]
    have h1 : (u.val + 1) * x.numHouses ≤ x.numHouses * x.numHouses :=
      Nat.mul_le_mul_right _ u.isLt
    nlinarith [v.isLt]
  rw [hraw_eq, List.getD_eq_getElem _ _ hlt]
  rw [getElem_flatMap_const_len (l := List.range x.numHouses) (f := f) (k := x.numHouses)
    hlen (i := u.val) (j := v.val) (by simp) v.isLt]
  simp only [f, List.getElem_map, List.getElem_range]
  by_cases hu : u.val < x.numAgents
  · simp only [hu, decide_true, ↓reduceIte, ↓reduceDIte]
    exact countP_range_eq_d1Weight x hd ⟨u.val, hu⟩ v
  · simp [hu]

private theorem getD_rawD1HappyCostList (x : GHAInstance) (hd : ∀ a, (x.prefs a).card = 1)
    (u v : Fin x.numHouses) :
    (rawD1HappyCostList x.toRaw).getD (u.val * x.numHouses + v.val) 0 =
      if hu : u.val < x.numAgents then
        d1HappyWeight x.graph x.prefs ⟨u.val, hu⟩ v
      else 0 := by
  let f : ℕ → List ℕ := fun a => (List.range x.numHouses).map fun h =>
    if decide (a < x.numAgents) then
      (x.numAgents + 1) * ((List.range x.numAgents).countP fun a' =>
        x.adjBits.getD (a * x.numAgents + a') false &&
        x.prefBits.getD (a' * x.numHouses + h) false) +
        if x.prefBits.getD (a * x.numHouses + h) false then 0 else 1
    else 0
  have hraw_eq : rawD1HappyCostList x.toRaw = (List.range x.numHouses).flatMap f := rfl
  have hlen : ∀ a ∈ List.range x.numHouses, (f a).length = x.numHouses := fun a _ => by simp [f]
  have hlt : u.val * x.numHouses + v.val < ((List.range x.numHouses).flatMap f).length := by
    simp only [List.length_flatMap, f, List.length_map, List.length_range,
      List.map_const', List.sum_replicate, smul_eq_mul]
    have h1 : (u.val + 1) * x.numHouses ≤ x.numHouses * x.numHouses :=
      Nat.mul_le_mul_right _ u.isLt
    nlinarith [v.isLt]
  rw [hraw_eq, List.getD_eq_getElem _ _ hlt]
  rw [getElem_flatMap_const_len (l := List.range x.numHouses) (f := f) (k := x.numHouses)
    hlen (i := u.val) (j := v.val) (by simp) v.isLt]
  simp only [f, List.getElem_map, List.getElem_range]
  by_cases hu : u.val < x.numAgents
  · simp only [hu, decide_true, ↓reduceIte, ↓reduceDIte]
    unfold d1HappyWeight
    simp only [Fintype.card_fin]
    rw [countP_range_eq_d1Weight x hd ⟨u.val, hu⟩ v]
    congr 1
    rw [x.getD_prefBits ⟨u.val, hu⟩ v]
    by_cases hmem : v ∈ x.prefs ⟨u.val, hu⟩
    · simp [hmem, (x.mem_prefs_iff ⟨u.val, hu⟩ v).mp hmem]
    · have hfalse : x.pref ⟨u.val, hu⟩ v = false :=
        Bool.eq_false_iff.mpr fun ht => hmem ((x.mem_prefs_iff ⟨u.val, hu⟩ v).mpr ht)
      simp [hmem, hfalse]
  · simp [hu]

/-- Helper transferring `ComputableInPolyTime` from `GHAInstance.RawGHA` to `GHAInstance`. -/
theorem computableInPolyTime_of_rawGHA {β : Type} {encOut : β ↪ List Bool}
    {f : GHAInstance.RawGHA → β}
    (hf : ComputableInPolyTime f GHAInstance.encRawGHA encOut) :
    ComputableInPolyTime (fun x : GHAInstance => f x.toRaw)
      GHAInstance.encGHAInstance encOut := by
  rcases hf with ⟨t, s, ht, hs, k, S, hS, tm, htm⟩
  exact ⟨t, s, ht, hs, k, S, hS, tm, fun x => htm x.toRaw⟩

/-- **Theorem 1 (`thm:d-is-1`, `aspects-graphs.tex:9`) — Polynomial Time**: `solveD1` is
computable in polynomial time on a Multi-Tape Turing Machine. -/
theorem computableInPolyTime_solveD1 :
    ComputableInPolyTime solveD1 GHAInstance.encGHAInstance (encOption (encList encNat)) := by
  have hraw : ComputableInPolyTime solveD1Raw GHAInstance.encRawGHA
      (encOption (encList encNat)) := by
    unfold solveD1Raw
    have hn : ComputableInPolyTime (fun r : GHAInstance.RawGHA => r.1.1)
        GHAInstance.encRawGHA encUnary := by fun_prop
    have hm : ComputableInPolyTime (fun r : GHAInstance.RawGHA => r.1.2)
        GHAInstance.encRawGHA encUnary := by fun_prop
    have hhung := computableInPolyTime_hungarianAssignment.comp
      ((hm.prod hn).prod computableInPolyTime_rawD1CostList)
    have hle : ComputableInPolyTime (fun r : GHAInstance.RawGHA => decide (r.1.1 ≤ r.1.2))
        GHAInstance.encRawGHA encBool := by fun_prop
    have htake : ComputableInPolyTime
        (fun r : GHAInstance.RawGHA =>
          some ((hungarianInstBounded r.1.2 r.1.1 (rawD1CostList r)).assignment.take r.1.1))
        GHAInstance.encRawGHA (encOption (encList encNat)) := by
      have h1 : ComputableInPolyTime
          (fun r : GHAInstance.RawGHA =>
            (hungarianInstBounded r.1.2 r.1.1 (rawD1CostList r)).assignment.take r.1.1)
          GHAInstance.encRawGHA (encList encNat) :=
        ComputableInPolyTime.listTakeWithInput hhung hn
      exact (ComputableInPolyTime.optionSome (encList encNat)).comp h1
    exact hle.ite htake (ComputableInPolyTime.const none)
  exact computableInPolyTime_of_rawGHA hraw

/-- **Theorem 1 (`thm:d-is-1`, `aspects-graphs.tex:9`) — Correctness**: whenever `n ≤ m` and
every agent prefers exactly one house (`|P_a| = 1`), `solveD1 x` outputs a valid allocation
achieving minimum envy (**OHAAN**). -/
theorem solveD1_correct (x : GHAInstance) (hnm : x.numAgents ≤ x.numHouses)
    (hd : ∀ a : Fin x.numAgents, (x.prefs a).card = 1) :
    ∃ l, solveD1 x = some l ∧ ∃ hl : x.ListIsAllocation l,
      IsMinEnvy x.graph x.prefs (x.listToAlloc l hl) := by
  have hcap : ∀ a h, d1Weight x.graph x.prefs a h ≤ x.numAgents := fun a h =>
    (Finset.card_filter_le _ _).trans_eq (by simp)
  have hopt := hungarian_rectangular_optimal hnm (d1Weight x.graph x.prefs) x.numAgents hcap
    (rawD1CostList x.toRaw) (getD_rawD1CostList x hd)
  let l := (hungarianInstBounded x.numHouses x.numAgents
    (rawD1CostList x.toRaw)).assignment.take x.numAgents
  refine ⟨l, ?_, ?_⟩
  · simp [l, solveD1, solveD1Raw, GHAInstance.toRaw_eq, hnm]
  · obtain ⟨h1, h2, h3, h4⟩ := hopt
    have hl : x.ListIsAllocation l := ⟨h1, h2, h3⟩
    refine ⟨hl, ?_⟩
    obtain ⟨hinj, hmin⟩ := h4 ⟨h1, h2, h3⟩
    have hφ_eq : x.listToAlloc l hl =
        (fun a : Fin x.numAgents => ⟨l[a.val]'(h1.symm ▸ a.isLt), h2 a.val (h1.symm ▸ a.isLt)⟩) :=
      rfl
    rw [hφ_eq]
    refine ⟨hinj, fun ψ hψ => ?_⟩
    have hd' : ∀ a, (x.prefs a).card ≤ 1 := fun a => le_of_eq (hd a)
    rw [envy_eq_sum_d1Weight x.graph x.prefs hd' hinj,
      envy_eq_sum_d1Weight x.graph x.prefs hd' hψ]
    exact hmin ψ hψ

/-- **Corollary 2 (`aspects-graphs.tex:70`) — Polynomial Time**: `solveD1Happy` is computable
in polynomial time on a Multi-Tape Turing Machine. -/
theorem computableInPolyTime_solveD1Happy :
    ComputableInPolyTime solveD1Happy GHAInstance.encGHAInstance
      (encOption (encList encNat)) := by
  have hraw : ComputableInPolyTime solveD1HappyRaw GHAInstance.encRawGHA
      (encOption (encList encNat)) := by
    unfold solveD1HappyRaw
    have hn : ComputableInPolyTime (fun r : GHAInstance.RawGHA => r.1.1)
        GHAInstance.encRawGHA encUnary := by fun_prop
    have hm : ComputableInPolyTime (fun r : GHAInstance.RawGHA => r.1.2)
        GHAInstance.encRawGHA encUnary := by fun_prop
    have hcap_poly : ComputableInPolyTime
        (fun r : GHAInstance.RawGHA => (r.1.1 + 1) * r.1.1 + 1)
        GHAInstance.encRawGHA encUnary := by fun_prop
    have hhung := computableInPolyTime_hungarianAssignment.comp
      ((hm.prod hcap_poly).prod computableInPolyTime_rawD1HappyCostList)
    have hle : ComputableInPolyTime (fun r : GHAInstance.RawGHA => decide (r.1.1 ≤ r.1.2))
        GHAInstance.encRawGHA encBool := by fun_prop
    have htake : ComputableInPolyTime
        (fun r : GHAInstance.RawGHA =>
          some ((hungarianInstBounded r.1.2 ((r.1.1 + 1) * r.1.1 + 1)
            (rawD1HappyCostList r)).assignment.take r.1.1))
        GHAInstance.encRawGHA (encOption (encList encNat)) := by
      have h1 : ComputableInPolyTime
          (fun r : GHAInstance.RawGHA =>
            (hungarianInstBounded r.1.2 ((r.1.1 + 1) * r.1.1 + 1)
              (rawD1HappyCostList r)).assignment.take r.1.1)
          GHAInstance.encRawGHA (encList encNat) :=
        ComputableInPolyTime.listTakeWithInput hhung hn
      exact (ComputableInPolyTime.optionSome (encList encNat)).comp h1
    exact hle.ite htake (ComputableInPolyTime.const none)
  exact computableInPolyTime_of_rawGHA hraw

/-- **Corollary 2 (`aspects-graphs.tex:70`) — Correctness**: whenever `n ≤ m` and every agent
prefers exactly one house (`|P_a| = 1`), `solveD1Happy x` outputs a valid allocation solving
**OHHAAN** (minimum envy and maximum happiness among minimum-envy allocations). -/
theorem solveD1Happy_correct (x : GHAInstance) (hnm : x.numAgents ≤ x.numHouses)
    (hd : ∀ a : Fin x.numAgents, (x.prefs a).card = 1) :
    ∃ l, solveD1Happy x = some l ∧ ∃ hl : x.ListIsAllocation l,
      IsOptimallyHappy x.graph x.prefs (x.listToAlloc l hl) := by
  have hcap : ∀ a h, d1HappyWeight x.graph x.prefs a h ≤ (x.numAgents + 1) * x.numAgents + 1 := by
    intro a h
    unfold d1HappyWeight
    have hw : d1Weight x.graph x.prefs a h ≤ x.numAgents :=
      (Finset.card_filter_le _ _).trans_eq (by simp)
    simp only [Fintype.card_fin]
    split_ifs <;> nlinarith
  have hopt := hungarian_rectangular_optimal hnm (d1HappyWeight x.graph x.prefs)
    ((x.numAgents + 1) * x.numAgents + 1) hcap
    (rawD1HappyCostList x.toRaw) (getD_rawD1HappyCostList x hd)
  let l := (hungarianInstBounded x.numHouses ((x.numAgents + 1) * x.numAgents + 1)
    (rawD1HappyCostList x.toRaw)).assignment.take x.numAgents
  refine ⟨l, ?_, ?_⟩
  · simp [l, solveD1Happy, solveD1HappyRaw, GHAInstance.toRaw_eq, hnm]
  · obtain ⟨h1, h2, h3, h4⟩ := hopt
    have hl : x.ListIsAllocation l := ⟨h1, h2, h3⟩
    refine ⟨hl, ?_⟩
    obtain ⟨hinj, hmin⟩ := h4 ⟨h1, h2, h3⟩
    have hφ_eq : x.listToAlloc l hl =
        (fun a : Fin x.numAgents => ⟨l[a.val]'(h1.symm ▸ a.isLt), h2 a.val (h1.symm ▸ a.isLt)⟩) :=
      rfl
    rw [hφ_eq]
    have hd' : ∀ a, (x.prefs a).card ≤ 1 := fun a => le_of_eq (hd a)
    refine isOptimallyHappy_of_min_lex x.graph x.prefs hinj fun ψ hψ => ?_
    rw [← sum_d1HappyWeight x.graph x.prefs hd' hinj,
      ← sum_d1HappyWeight x.graph x.prefs hd' hψ]
    exact hmin ψ hψ

end Papers.arxiv_2505_00296
