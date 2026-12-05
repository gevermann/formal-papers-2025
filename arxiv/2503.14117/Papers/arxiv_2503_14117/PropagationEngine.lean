module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno P. Cavalar, Igor C. Oliveira,
   "Boolean Circuit Complexity and Two-Dimensional Cover Problems", arXiv:2503.14117,
   https://arxiv.org/abs/2503.14117, DOI: https://doi.org/10.1145/3718746. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_14117.DiscreteExamples
public import Papers.arxiv_2503_14117.CyclicComplexity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Propagation Compilation, Cyclic-vs-Acyclic Bounds, and the Fusion Problem

This module completes Section 2.5 (`ss:cyclic`) of Bruno P. Cavalar and Igor C. Oliveira,
*"Boolean Circuit Complexity and Two-Dimensional Cover Problems"* (`arXiv:2503.14117`),
establishing the bidirectional equivalence between cyclic programs and `PropSpec` networks,
Corollary 17 (`c:circ_versus_disc`), and the cyclic monotone circuit for the Fusion Problem `Π_R`.

## Main definitions

* `Papers.arxiv_2503_14117.FusionRule`, `fusionClosureStep`, `fusionClosureAt`,
  `fusionClosure`, `assignSupport`, `fusionProblem`: the Fusion Problem `Π_R`.

## Main results

* `propSpec_cyclic_realization`, `extract_propSpec_of_cyclicProg`: exact equivalence
  between `CyclicProg` with `k` intersections and `PropSpec B k`.
* Corollary 17 (`c:circ_versus_disc`): `interComp_le_cyclicInterComp_sq`,
  `cyclicInterComp_bounds_of_nonempty`, and the `A = ∅` formalization-note counterexample
  `corollary_cyclic_vs_disc_empty_counterexample`.
* Section 2.5 example (`main.tex:747`): `fusionProblem_cyclicInterComp_le`.
-/

public section

namespace Papers.arxiv_2503_14117

/-- Every `PropSpec B k` compiles into a `CyclicProg` over `B` with **exactly `k`**
intersection instructions whose output wire evaluates to `evalPropSpec S`. -/
theorem propSpec_cyclic_realization {Γ : Type*} [DecidableEq Γ]
    {B : Finset (Finset Γ)} {k : ℕ} (S : PropSpec B k) :
    ∃ (t : ℕ) (ht : 0 < t) (P : CyclicProg Γ t),
      CyclicGenerates B (evalPropSpec S) ht P ∧ cyclicInterCount P = k := by
  classical
  let m := Fintype.card {G : Finset Γ // G ∈ B}
  let eB : Fin m ≃ {G : Finset Γ // G ∈ B} := (Fintype.equivFin _).symm
  let W := m + k
  let t := k + 1 + (2 * k + 1) * (W + 1)
  have ht : 0 < t := by dsimp [t]; omega
  let zIdx : Fin t := ⟨k, by dsimp [t]; omega⟩
  let blockStart : Fin (2 * k + 1) → ℕ := fun r ↦ k + 1 + r.val * (W + 1)
  have hblock_bound : ∀ (r : Fin (2 * k + 1)) (u : ℕ), u ≤ W → blockStart r + u < t := by
    intro r u hu
    have hr := r.isLt
    have hmul : (r.val + 1) * (W + 1) ≤ (2 * k + 1) * (W + 1) :=
      Nat.mul_le_mul_right (W + 1) hr
    dsimp [blockStart, t]
    nlinarith
  let blockEnd : Fin (2 * k + 1) → Fin t := fun r ↦ ⟨blockStart r + W, hblock_bound r W (le_refl W)⟩
  have hdiv_bound : ∀ u : ℕ, u < t → (u - (k + 1)) / (W + 1) < 2 * k + 1 := by
    intro u hu
    apply Nat.div_lt_of_lt_mul
    rw [Nat.mul_comm]
    dsimp [t] at hu
    have hpos : 0 < (2 * k + 1) * (W + 1) := Nat.mul_pos (by omega) (by omega)
    omega
  let selBase : Fin (2 * k + 1) → ({G : Finset Γ // G ∈ B} → Bool) := fun r ↦
    if hr1 : r.val < k then S.baseE ⟨r.val, hr1⟩
    else if hr2 : r.val < 2 * k then S.baseH ⟨r.val - k, by omega⟩
    else S.baseOut
  let selRule : Fin (2 * k + 1) → (Fin k → Bool) := fun r ↦
    if hr1 : r.val < k then S.ruleE ⟨r.val, hr1⟩
    else if hr2 : r.val < 2 * k then S.ruleH ⟨r.val - k, by omega⟩
    else S.ruleOut
  let opd : Fin (2 * k + 1) → Fin W → CyclicOperand Γ t := fun r s ↦
    if hs : s.val < m then
      let g := eB ⟨s.val, hs⟩
      if selBase r g then .inr g.val else .inl zIdx
    else
      if selRule r ⟨s.val - m, by have := s.isLt; dsimp [W] at this; omega⟩ then
        .inl ⟨s.val - m, by have := s.isLt; dsimp [W, t] at *; omega⟩
      else .inl zIdx
  let P : CyclicProg Γ t := fun w ↦
    if hw0 : w.val < k then
      { op := .inter
        lhs := .inl (blockEnd ⟨w.val, by omega⟩)
        rhs := .inl (blockEnd ⟨k + w.val, by omega⟩) }
    else if hwz : w.val = k then
      { op := .union, lhs := .inl zIdx, rhs := .inl zIdx }
    else
      let idx := w.val - (k + 1)
      let r : Fin (2 * k + 1) := ⟨idx / (W + 1), hdiv_bound w.val w.isLt⟩
      let u := idx % (W + 1)
      if hu0 : u = 0 then
        { op := .union, lhs := .inl zIdx, rhs := .inl zIdx }
      else
        have huW : u - 1 < W := by
          have hmod : u < W + 1 := Nat.mod_lt idx (by omega); omega
        have hprev : w.val - 1 < t := by have := w.isLt; omega
        { op := .union
          lhs := .inl ⟨w.val - 1, hprev⟩
          rhs := opd r ⟨u - 1, huW⟩ }
  have hopd_inr : ∀ (r : Fin (2 * k + 1)) (s : Fin W) (G : Finset Γ),
      opd r s = .inr G → G ∈ B := by
    intro r s G hG
    dsimp only [opd] at hG
    by_cases hs : s.val < m
    · rw [dite_eq_left hs] at hG
      by_cases hsb : selBase r (eB ⟨s.val, hs⟩) = true
      · rw [ite_eq_left hsb] at hG
        injection hG with hG'
        exact hG' ▸ (eB ⟨s.val, hs⟩).2
      · rw [ite_eq_right hsb] at hG; cases hG
    · rw [dite_eq_right hs] at hG
      split_ifs at hG
  have hgens : CyclicUsesGens B P := by
    rw [cyclicUsesGens_iff]
    intro w
    constructor
    · intro G hG; dsimp only [P] at hG; split_ifs at hG
    · intro G hG; dsimp only [P] at hG; split_ifs at hG with hw0 hwz hu0
      exact hopd_inr _ _ G hG
  have hcnt : cyclicInterCount P = k := by
    rw [cyclicInterCount_eq]
    let embFin : Fin k → Fin t := fun i ↦ ⟨i.val, by dsimp [t]; omega⟩
    have hemb_inj : Function.Injective embFin := fun _ _ heq ↦
      Fin.ext (congrArg (@Fin.val t) heq)
    have hfilt : (Finset.univ.filter fun w : Fin t ↦ (P w).op == .inter) =
        (Finset.univ : Finset (Fin k)).image embFin := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, embFin]
      constructor
      · intro hw
        by_cases hwk : w.val < k
        · exact ⟨⟨w.val, hwk⟩, Fin.ext rfl⟩
        · dsimp only [P] at hw
          rw [dite_eq_right hwk] at hw
          split_ifs at hw <;> simp at hw
      · rintro ⟨i, rfl⟩
        dsimp only [P]
        rw [dite_eq_left i.isLt]
        rfl
    rw [hfilt, Finset.card_image_of_injective _ hemb_inj, Finset.card_fin]
  let st := evalAt P t
  have hst_step : ∀ w : Fin t, st w = evalInst st (P w) := evalAt_t_eq_evalInst P
  have hz_empty : ∀ j : ℕ, evalAt P j zIdx = ∅ := by
    intro j
    induction j with
    | zero => exact evalAt_zero P zIdx
    | succ d ih =>
      rw [evalAt_succ]
      have hPz : P zIdx = ⟨.union, .inl zIdx, .inl zIdx⟩ := by
        dsimp only [P, zIdx]
        rw [dite_eq_right (Nat.lt_irrefl k), dite_eq_left rfl]
      rw [hPz, evalInst_union, evalOperand_inl, ih]; simp
  have hst_z : st zIdx = ∅ := hz_empty t
  have hP_block : ∀ (r : Fin (2 * k + 1)) (u : ℕ) (hu : u ≤ W),
      P ⟨blockStart r + u, hblock_bound r u hu⟩ =
        if hu0 : u = 0 then
          ⟨.union, .inl zIdx, .inl zIdx⟩
        else
          ⟨.union, .inl ⟨blockStart r + (u - 1), hblock_bound r (u - 1) (by omega)⟩,
            opd r ⟨u - 1, by omega⟩⟩ := by
    intro r u hu
    have hnot_lt : ¬ (blockStart r + u < k) := by dsimp [blockStart]; omega
    have hnot_eq : ¬ (blockStart r + u = k) := by dsimp [blockStart]; omega
    have hsub_idx : (blockStart r + u) - (k + 1) = r.val * (W + 1) + u := by
      dsimp [blockStart]; omega
    have hdiv : (r.val * (W + 1) + u) / (W + 1) = r.val := by
      rw [Nat.mul_comm r.val (W + 1), Nat.mul_add_div (by omega),
          Nat.div_eq_of_lt (by omega : u < W + 1), Nat.add_zero]
    have hmod : (r.val * (W + 1) + u) % (W + 1) = u := by
      rw [Nat.mul_comm r.val (W + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : u < W + 1)]
    dsimp only [P]
    rw [dite_eq_right hnot_lt, dite_eq_right hnot_eq]
    by_cases hu0 : u = 0
    · subst hu0
      have hmod0 : ((blockStart r + 0) - (k + 1)) % (W + 1) = 0 := by rw [hsub_idx]; simp
      rw [dite_eq_left hmod0, dite_eq_left rfl]
    · have hmod_ne : ((blockStart r + u) - (k + 1)) % (W + 1) ≠ 0 := by
        rw [hsub_idx, hmod]; exact hu0
      rw [dite_eq_right hmod_ne, dite_eq_right hu0]
      congr 1
      · apply congrArg Sum.inl; apply Fin.ext; dsimp; omega
      · have hr_eq : (⟨((blockStart r + u) - (k + 1)) / (W + 1),
            hdiv_bound (blockStart r + u) (hblock_bound r u hu)⟩ : Fin (2 * k + 1)) = r := by
          apply Fin.ext; dsimp; exact hsub_idx ▸ hdiv
        have hu_eq : (⟨((blockStart r + u) - (k + 1)) % (W + 1) - 1,
            by have := Nat.mod_lt ((blockStart r + u) - (k + 1)) (by omega : 0 < W + 1); omega⟩ :
            Fin W) = ⟨u - 1, by omega⟩ := by
          apply Fin.ext; dsimp; rw [hsub_idx, hmod]
        rw [hr_eq, hu_eq]
  have hblock_val : ∀ (r : Fin (2 * k + 1)) (u : ℕ) (hu : u ≤ W),
      st ⟨blockStart r + u, hblock_bound r u hu⟩ =
        (Finset.univ.filter fun s : Fin W ↦ s.val < u).biUnion
          (fun s ↦ evalOperand st (opd r s)) := by
    intro r u hu
    induction u with
    | zero =>
      rw [hst_step, hP_block r 0 hu, dite_eq_left rfl, evalInst_union, evalOperand_inl, hst_z]
      simp
    | succ d ih =>
      rw [hst_step, hP_block r (d + 1) hu, dite_eq_right (Nat.succ_ne_zero d), evalInst_union,
        evalOperand_inl]
      have hprev_eq : st ⟨blockStart r + (d + 1 - 1), hblock_bound r (d + 1 - 1) (by omega)⟩ =
          st ⟨blockStart r + d, hblock_bound r d (by omega)⟩ :=
        congrArg st (Fin.ext (by dsimp))
      have hopd_eq2 : opd r ⟨d + 1 - 1, by omega⟩ = opd r ⟨d, by omega⟩ :=
        congrArg (opd r) (Fin.ext (by dsimp))
      rw [hprev_eq, hopd_eq2, ih (by omega)]
      have hdW : d < W := Nat.lt_of_succ_le hu
      ext x
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨s, hsd, hxs⟩ | hxd)
        · exact ⟨s, by omega, hxs⟩
        · exact ⟨⟨d, hdW⟩, Nat.lt_succ_self d, hxd⟩
      · rintro ⟨s, hsd1, hxs⟩
        by_cases hsd : s.val < d
        · exact Or.inl ⟨s, hsd, hxs⟩
        · have hseq : s = ⟨d, hdW⟩ := Fin.ext (by dsimp; omega)
          rw [hseq] at hxs
          exact Or.inr hxs
  let F_cyc : Fin k → Finset Γ := fun i ↦ st ⟨i.val, by dsimp [t]; omega⟩
  have hblockEnd_eq : ∀ r : Fin (2 * k + 1),
      st (blockEnd r) = evalBaseSel (selBase r) ∪
        (Finset.univ.filter fun j : Fin k ↦ selRule r j).biUnion F_cyc := by
    intro r
    dsimp only [blockEnd]
    rw [hblock_val r W (le_refl W)]
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, mem_evalBaseSel]
    constructor
    · rintro ⟨s, _, hxs⟩
      dsimp only [opd] at hxs
      split_ifs at hxs with hs hsb hsr
      · exact Or.inl ⟨eB ⟨s.val, hs⟩, hsb, by simpa using hxs⟩
      · simp [hst_z] at hxs
      · exact Or.inr ⟨⟨s.val - m, by have := s.isLt; dsimp [W] at this; omega⟩, hsr,
          by simpa [F_cyc] using hxs⟩
      · simp [hst_z] at hxs
    · rintro (⟨g, hgb, hxg⟩ | ⟨j, hjr, hxj⟩)
      · let s_idx := eB.symm g
        refine ⟨⟨s_idx.val, by have := s_idx.isLt; dsimp [W]; omega⟩,
          s_idx.isLt.trans_le (by dsimp [W]; omega), ?_⟩
        dsimp only [opd]
        rw [dite_eq_left s_idx.isLt]
        have heB : eB ⟨s_idx.val, s_idx.isLt⟩ = g := eB.apply_symm_apply g
        rw [heB, ite_eq_left hgb, evalOperand_inr]
        exact hxg
      · refine ⟨⟨m + j.val, by have := j.isLt; dsimp [W]; omega⟩,
          by have := j.isLt; dsimp [W]; omega, ?_⟩
        dsimp only [opd]
        rw [dite_eq_right (by omega : ¬ (m + j.val < m))]
        have hjeq : (⟨m + j.val - m, by omega⟩ : Fin k) = j := Fin.ext (by dsimp; omega)
        rw [hjeq, ite_eq_left hjr, evalOperand_inl]
        have hfin_t : (⟨m + j.val - m, by dsimp [t]; omega⟩ : Fin t) =
            ⟨j.val, by dsimp [t]; omega⟩ := Fin.ext (by dsimp; omega)
        rwa [hfin_t]
  have hF_cyc_eq : ∀ i : Fin k, F_cyc i = evalPropLHS S F_cyc i ∩ evalPropRHS S F_cyc i := by
    intro i
    dsimp only [F_cyc]
    rw [hst_step]
    have hPi : P ⟨i.val, by dsimp [t]; omega⟩ =
        ⟨.inter, .inl (blockEnd ⟨i.val, by omega⟩), .inl (blockEnd ⟨k + i.val, by omega⟩)⟩ := by
      dsimp only [P]; rw [dite_eq_left i.isLt]
    rw [hPi, evalInst_inter, evalOperand_inl, evalOperand_inl,
      hblockEnd_eq ⟨i.val, by omega⟩, hblockEnd_eq ⟨k + i.val, by omega⟩]
    have hsel1 : selBase ⟨i.val, by omega⟩ = S.baseE i := by
      dsimp [selBase]; rw [dite_eq_left i.isLt]
    have hru1 : selRule ⟨i.val, by omega⟩ = S.ruleE i := by
      dsimp [selRule]; rw [dite_eq_left i.isLt]
    have hnotk : ¬ (k + i.val < k) := by omega
    have hlt2k : k + i.val < 2 * k := by have := i.isLt; omega
    have hfin_sub : (⟨k + i.val - k, by omega⟩ : Fin k) = i := Fin.ext (by dsimp; omega)
    have hsel2 : selBase ⟨k + i.val, by omega⟩ = S.baseH i := by
      dsimp [selBase]; rw [dite_eq_right hnotk, dite_eq_left hlt2k, hfin_sub]
    have hru2 : selRule ⟨k + i.val, by omega⟩ = S.ruleH i := by
      dsimp [selRule]; rw [dite_eq_right hnotk, dite_eq_left hlt2k, hfin_sub]
    rw [hsel1, hru1, hsel2, hru2, evalPropLHS_eq, evalPropRHS_eq]
  have hprop_sub_cyc : ∀ (r : ℕ) (i : Fin k), propAt S r i ⊆ F_cyc i := by
    intro r
    induction r with
    | zero => intro _; rw [propAt_zero]; exact Finset.empty_subset _
    | succ d ih =>
      intro i
      rw [propAt_succ]
      refine Finset.union_subset (ih i) ?_
      rw [hF_cyc_eq i]
      refine Finset.inter_subset_inter ?_ ?_
      · intro x hx
        rw [mem_evalPropLHS] at hx ⊢
        exact hx.imp id fun ⟨j, hj, hxj⟩ ↦ ⟨j, hj, ih j hxj⟩
      · intro x hx
        rw [mem_evalPropRHS] at hx ⊢
        exact hx.imp id fun ⟨j, hj, hxj⟩ ↦ ⟨j, hj, ih j hxj⟩
  let F_inf := propAt S k
  let opdVal : Fin (2 * k + 1) → Fin W → Finset Γ := fun r s ↦
    if hs : s.val < m then
      let g := eB ⟨s.val, hs⟩
      if selBase r g then g.val else ∅
    else
      if selRule r ⟨s.val - m, by have := s.isLt; dsimp [W] at this; omega⟩ then
        F_inf ⟨s.val - m, by have := s.isLt; dsimp [W] at this; omega⟩
      else ∅
  let target : Fin t → Finset Γ := fun w ↦
    if hw0 : w.val < k then F_inf ⟨w.val, hw0⟩
    else if hwz : w.val = k then ∅
    else
      let idx := w.val - (k + 1)
      let r : Fin (2 * k + 1) := ⟨idx / (W + 1), hdiv_bound w.val w.isLt⟩
      let u := idx % (W + 1)
      (Finset.univ.filter fun s : Fin W ↦ s.val < u).biUnion (opdVal r)
  have htarget_z : target zIdx = ∅ := by
    dsimp only [target, zIdx]; rw [dite_eq_right (Nat.lt_irrefl k), dite_eq_left rfl]
  have hopd_target : ∀ (r : Fin (2 * k + 1)) (s : Fin W),
      evalOperand target (opd r s) = opdVal r s := by
    intro r s
    dsimp only [opd, opdVal]
    split_ifs with hs hsb hsr
    · exact evalOperand_inr target _
    · rw [evalOperand_inl]; exact htarget_z
    · rw [evalOperand_inl]
      dsimp only [target]
      rw [dite_eq_left (by have := s.isLt; dsimp [W] at this; omega)]
    · rw [evalOperand_inl]; exact htarget_z
  have htarget_block : ∀ (r : Fin (2 * k + 1)) (u : ℕ) (hu : u ≤ W),
      target ⟨blockStart r + u, hblock_bound r u hu⟩ =
        (Finset.univ.filter fun s : Fin W ↦ s.val < u).biUnion (opdVal r) := by
    intro r u hu
    have hnot_lt : ¬ (blockStart r + u < k) := by dsimp [blockStart]; omega
    have hnot_eq : ¬ (blockStart r + u = k) := by dsimp [blockStart]; omega
    have hsub_idx : (blockStart r + u) - (k + 1) = r.val * (W + 1) + u := by
      dsimp [blockStart]; omega
    have hdiv : (r.val * (W + 1) + u) / (W + 1) = r.val := by
      rw [Nat.mul_comm r.val (W + 1), Nat.mul_add_div (by omega),
          Nat.div_eq_of_lt (by omega : u < W + 1), Nat.add_zero]
    have hmod : (r.val * (W + 1) + u) % (W + 1) = u := by
      rw [Nat.mul_comm r.val (W + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : u < W + 1)]
    dsimp only [target]
    rw [dite_eq_right hnot_lt, dite_eq_right hnot_eq]
    have hr_eq : (⟨((blockStart r + u) - (k + 1)) / (W + 1),
        hdiv_bound (blockStart r + u) (hblock_bound r u hu)⟩ : Fin (2 * k + 1)) = r := by
      apply Fin.ext; dsimp; exact hsub_idx ▸ hdiv
    rw [hr_eq]
    simp only [hsub_idx, hmod]
  have htarget_blockEnd : ∀ r : Fin (2 * k + 1),
      target (blockEnd r) = evalBaseSel (selBase r) ∪
        (Finset.univ.filter fun j : Fin k ↦ selRule r j).biUnion F_inf := by
    intro r
    dsimp only [blockEnd]
    rw [htarget_block r W (le_refl W)]
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, mem_evalBaseSel]
    constructor
    · rintro ⟨s, _, hxs⟩
      dsimp only [opdVal] at hxs
      split_ifs at hxs with hs hsb hsr
      · exact Or.inl ⟨eB ⟨s.val, hs⟩, hsb, hxs⟩
      · simp at hxs
      · exact Or.inr ⟨⟨s.val - m, by have := s.isLt; dsimp [W] at this; omega⟩, hsr, hxs⟩
      · simp at hxs
    · rintro (⟨g, hgb, hxg⟩ | ⟨j, hjr, hxj⟩)
      · let s_idx := eB.symm g
        refine ⟨⟨s_idx.val, by have := s_idx.isLt; dsimp [W]; omega⟩,
          s_idx.isLt.trans_le (by dsimp [W]; omega), ?_⟩
        dsimp only [opdVal]
        rw [dite_eq_left s_idx.isLt, eB.apply_symm_apply g, ite_eq_left hgb]
        exact hxg
      · refine ⟨⟨m + j.val, by have := j.isLt; dsimp [W]; omega⟩,
          by have := j.isLt; dsimp [W]; omega, ?_⟩
        dsimp only [opdVal]
        rw [dite_eq_right (by omega : ¬ (m + j.val < m))]
        have hjeq : (⟨m + j.val - m, by omega⟩ : Fin k) = j := Fin.ext (by dsimp; omega)
        rw [hjeq, ite_eq_left hjr]
        exact hxj
  have hpost : ∀ w : Fin t, evalInst target (P w) ⊆ target w := by
    intro w
    by_cases hw0 : w.val < k
    · let i : Fin k := ⟨w.val, hw0⟩
      have hPw : P w =
          ⟨.inter, .inl (blockEnd ⟨i.val, by omega⟩), .inl (blockEnd ⟨k + i.val, by omega⟩)⟩ := by
        dsimp only [P, i]; rw [dite_eq_left hw0]
      have htw : target w = F_inf i := by dsimp only [target, i]; rw [dite_eq_left hw0]
      rw [hPw, htw, evalInst_inter, evalOperand_inl, evalOperand_inl,
        htarget_blockEnd ⟨i.val, by omega⟩, htarget_blockEnd ⟨k + i.val, by omega⟩]
      have hsel1 : selBase ⟨i.val, by omega⟩ = S.baseE i := by
        dsimp [selBase]; rw [dite_eq_left i.isLt]
      have hru1 : selRule ⟨i.val, by omega⟩ = S.ruleE i := by
        dsimp [selRule]; rw [dite_eq_left i.isLt]
      have hnotk : ¬ (k + i.val < k) := by omega
      have hlt2k : k + i.val < 2 * k := by have := i.isLt; omega
      have hfin_sub : (⟨k + i.val - k, by omega⟩ : Fin k) = i := Fin.ext (by dsimp; omega)
      have hsel2 : selBase ⟨k + i.val, by omega⟩ = S.baseH i := by
        dsimp [selBase]; rw [dite_eq_right hnotk, dite_eq_left hlt2k, hfin_sub]
      have hru2 : selRule ⟨k + i.val, by omega⟩ = S.ruleH i := by
        dsimp [selRule]; rw [dite_eq_right hnotk, dite_eq_left hlt2k, hfin_sub]
      rw [hsel1, hru1, hsel2, hru2, ← evalPropLHS_eq, ← evalPropRHS_eq]
      have hconv_i := congrFun (propAt_eq_of_ge S) i
      rw [propAt_succ] at hconv_i
      dsimp only [F_inf]
      rw [← hconv_i]
      exact Finset.subset_union_right
    · by_cases hwz : w.val = k
      · have hweq : w = zIdx := Fin.ext hwz
        subst hweq
        have hPz : P zIdx = ⟨.union, .inl zIdx, .inl zIdx⟩ := by
          dsimp only [P, zIdx]; rw [dite_eq_right (Nat.lt_irrefl k), dite_eq_left rfl]
        rw [hPz, evalInst_union, evalOperand_inl, htarget_z, Finset.union_empty]
      · let idx := w.val - (k + 1)
        let r : Fin (2 * k + 1) := ⟨idx / (W + 1), hdiv_bound w.val w.isLt⟩
        let u := idx % (W + 1)
        have hu : u ≤ W := Nat.le_of_lt_succ (Nat.mod_lt idx (by omega))
        have hweq : w = ⟨blockStart r + u, hblock_bound r u hu⟩ := by
          apply Fin.ext
          dsimp only [blockStart, r, u, idx]
          have hdivmod := Nat.div_add_mod (w.val - (k + 1)) (W + 1)
          rw [Nat.mul_comm] at hdivmod
          omega
        rw [hweq, hP_block r u hu, htarget_block r u hu]
        by_cases hu0 : u = 0
        · rw [dite_eq_left hu0, evalInst_union, evalOperand_inl, htarget_z, Finset.union_empty]
          exact Finset.empty_subset _
        · rw [dite_eq_right hu0, evalInst_union, evalOperand_inl,
            htarget_block r (u - 1) (by omega), hopd_target r ⟨u - 1, by omega⟩]
          have hu1W : u - 1 < W := by omega
          intro x hx
          rcases Finset.mem_union.mp hx with hprev | hcur
          · rcases Finset.mem_biUnion.mp hprev with ⟨s, hs, hxs⟩
            exact Finset.mem_biUnion.mpr ⟨s, Finset.mem_filter.mpr
              ⟨Finset.mem_univ s, Nat.lt_of_lt_of_le (Finset.mem_filter.mp hs).2 (by omega)⟩, hxs⟩
          · exact Finset.mem_biUnion.mpr ⟨⟨u - 1, hu1W⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, hcur⟩
  have hcyc_eq_inf : F_cyc = F_inf := by
    funext i
    apply Finset.Subset.antisymm
    · have hsub := evalAt_subset_of_postfixed P hpost t ⟨i.val, by dsimp [t]; omega⟩
      dsimp only [target] at hsub
      rwa [dite_eq_left i.isLt] at hsub
    · exact hprop_sub_cyc k i
  let rOut : Fin (2 * k + 1) := ⟨2 * k, by omega⟩
  have hout_idx : (⟨t - 1, Nat.sub_lt ht Nat.one_pos⟩ : Fin t) = blockEnd rOut := by
    apply Fin.ext; dsimp [blockEnd, blockStart, rOut, t]; ring_nf; omega
  have hout_val : evalAt P t ⟨t - 1, Nat.sub_lt ht Nat.one_pos⟩ = evalPropSpec S := by
    change st ⟨t - 1, Nat.sub_lt ht Nat.one_pos⟩ = evalPropSpec S
    rw [hout_idx, hblockEnd_eq rOut, hcyc_eq_inf]
    have hn1 : ¬ (2 * k < k) := by omega
    have hn2 : ¬ (2 * k < 2 * k) := Nat.lt_irrefl _
    have hsb : selBase rOut = S.baseOut := by
      dsimp [selBase, rOut]; rw [dite_eq_right hn1, dite_eq_right hn2]
    have hsr : selRule rOut = S.ruleOut := by
      dsimp [selRule, rOut]; rw [dite_eq_right hn1, dite_eq_right hn2]
    rw [hsb, hsr, evalPropSpec_eq]
  exact ⟨t, ht, P,
    (cyclicGenerates_iff_evalAt_t B (evalPropSpec S) ht P).mpr ⟨hgens, hout_val⟩, hcnt⟩

/-! ## 5. Union-Path Compression and Corollary 17 (`c:circ_versus_disc`) -/

/-- Reachability of operand `dst` from `src` through zero or more union wires of `P`. -/
private inductive UnionPath {Γ : Type*} {t : ℕ} (P : CyclicProg Γ t) (src : CyclicOperand Γ t) :
    CyclicOperand Γ t → Prop
  | refl : UnionPath P src src
  | step_l {w : Fin t} : (P w).op = .union → UnionPath P src (P w).lhs → UnionPath P src (.inl w)
  | step_r {w : Fin t} : (P w).op = .union → UnionPath P src (P w).rhs → UnionPath P src (.inl w)

private theorem evalOperand_subset_of_unionPath {Γ : Type*} [DecidableEq Γ] {t : ℕ}
    (P : CyclicProg Γ t) {src dst : CyclicOperand Γ t} (h : UnionPath P src dst) :
    evalOperand (evalAt P t) src ⊆ evalOperand (evalAt P t) dst := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | @step_l w hop _ ih =>
    rw [evalOperand_inl, evalAt_t_eq_evalInst P w]
    have heq : P w = ⟨.union, (P w).lhs, (P w).rhs⟩ := by
      rcases hP : P w with ⟨op, l, r⟩; rw [hP] at hop; dsimp only at hop; subst hop; rfl
    rw [heq, evalInst_union]
    exact ih.trans Finset.subset_union_left
  | @step_r w hop _ ih =>
    rw [evalOperand_inl, evalAt_t_eq_evalInst P w]
    have heq : P w = ⟨.union, (P w).lhs, (P w).rhs⟩ := by
      rcases hP : P w with ⟨op, l, r⟩; rw [hP] at hop; dsimp only at hop; subst hop; rfl
    rw [heq, evalInst_union]
    exact ih.trans Finset.subset_union_right

/-- Every cyclic program `P` generating `A` from `B` compresses to a canonical
`PropSpec B (cyclicInterCount P)` computing the exact same set `A`. -/
theorem extract_propSpec_of_cyclicProg {Γ : Type*} [DecidableEq Γ]
    {B : Finset (Finset Γ)} {A : Finset Γ} {t : ℕ} {ht : 0 < t} {P : CyclicProg Γ t}
    (hP : CyclicGenerates B A ht P) :
    ∃ S : PropSpec B (cyclicInterCount P), evalPropSpec S = A := by
  classical
  rcases (cyclicGenerates_iff_evalAt_t B A ht P).mp hP with ⟨hgens, hout⟩
  let interWires : Finset (Fin t) := Finset.univ.filter fun w ↦ (P w).op == .inter
  let k := cyclicInterCount P
  have hcard : Fintype.card {w : Fin t // w ∈ interWires} = k := by
    dsimp only [k, interWires]; rw [Fintype.card_coe, cyclicInterCount_eq]
  let eI : Fin k ≃ {w : Fin t // w ∈ interWires} := (Fintype.equivFinOfCardEq hcard).symm
  have heI_op : ∀ i : Fin k, (P (eI i).1).op = .inter := fun i ↦ by
    have hmem : (eI i).1 ∈ interWires := (eI i).2
    simpa [interWires] using (Finset.mem_filter.mp hmem).2
  let outWire : Fin t := ⟨t - 1, Nat.sub_lt ht Nat.one_pos⟩
  let S : PropSpec B k :=
    { baseE := fun i g ↦ decide (UnionPath P (.inr g.1) (P (eI i).1).lhs)
      baseH := fun i g ↦ decide (UnionPath P (.inr g.1) (P (eI i).1).rhs)
      baseOut := fun g ↦ decide (UnionPath P (.inr g.1) (.inl outWire))
      ruleE := fun i j ↦ decide (UnionPath P (.inl (eI j).1) (P (eI i).1).lhs)
      ruleH := fun i j ↦ decide (UnionPath P (.inl (eI j).1) (P (eI i).1).rhs)
      ruleOut := fun j ↦ decide (UnionPath P (.inl (eI j).1) (.inl outWire)) }
  refine ⟨S, Finset.Subset.antisymm ?_ ?_⟩
  · -- Soundness: `propAt S r j ⊆ evalAt P t (eI j).1`, hence `evalPropSpec S ⊆ A`.
    have hprop_sub : ∀ (r : ℕ) (i : Fin k), propAt S r i ⊆ evalAt P t (eI i).1 := by
      intro r
      induction r with
      | zero => intro _; rw [propAt_zero]; exact Finset.empty_subset _
      | succ d ih =>
        intro i
        rw [propAt_succ]
        refine Finset.union_subset (ih i) ?_
        rw [evalAt_t_eq_evalInst P (eI i).1]
        have hop := heI_op i
        have hPi : P (eI i).1 = ⟨.inter, (P (eI i).1).lhs, (P (eI i).1).rhs⟩ := by
          rcases hQ : P (eI i).1 with ⟨op, l, r⟩; rw [hQ] at hop; dsimp only at hop; subst hop; rfl
        rw [hPi, evalInst_inter]
        refine Finset.inter_subset_inter ?_ ?_
        · intro x hx
          rw [mem_evalPropLHS] at hx
          rcases hx with ⟨g, hg, hxg⟩ | ⟨j, hj, hxj⟩
          · have hpath : UnionPath P (.inr g.1) (P (eI i).1).lhs := by simpa [S] using hg
            exact evalOperand_subset_of_unionPath P hpath (by simpa using hxg)
          · have hpath : UnionPath P (.inl (eI j).1) (P (eI i).1).lhs := by simpa [S] using hj
            exact evalOperand_subset_of_unionPath P hpath (by simpa using ih j hxj)
        · intro x hx
          rw [mem_evalPropRHS] at hx
          rcases hx with ⟨g, hg, hxg⟩ | ⟨j, hj, hxj⟩
          · have hpath : UnionPath P (.inr g.1) (P (eI i).1).rhs := by simpa [S] using hg
            exact evalOperand_subset_of_unionPath P hpath (by simpa using hxg)
          · have hpath : UnionPath P (.inl (eI j).1) (P (eI i).1).rhs := by simpa [S] using hj
            exact evalOperand_subset_of_unionPath P hpath (by simpa using ih j hxj)
    intro x hx
    rw [← hout]
    rw [mem_evalPropSpec] at hx
    rcases hx with ⟨g, hg, hxg⟩ | ⟨j, hj, hxj⟩
    · have hpath : UnionPath P (.inr g.1) (.inl outWire) := by simpa [S] using hg
      simpa using evalOperand_subset_of_unionPath P hpath (by simpa using hxg)
    · have hpath : UnionPath P (.inl (eI j).1) (.inl outWire) := by simpa [S] using hj
      simpa using evalOperand_subset_of_unionPath P hpath (by simpa using hprop_sub k j hxj)
  · -- Completeness via post-fixed point `target w = reachVal (.inl w)`.
    let reachVal : CyclicOperand Γ t → Finset Γ := fun opd ↦
      (B.attach.filter fun g ↦ decide (UnionPath P (.inr g.1) opd)).biUnion Subtype.val ∪
      (Finset.univ.filter fun j : Fin k ↦ decide (UnionPath P (.inl (eI j).1) opd)).biUnion
        (propAt S k)
    let target : Fin t → Finset Γ := fun w ↦ reachVal (.inl w)
    have hopd_sub : ∀ (opd : CyclicOperand Γ t),
        (∀ G : Finset Γ, opd = .inr G → G ∈ B) →
        evalOperand target opd ⊆ reachVal opd := by
      rintro (w | G) hG
      · rw [evalOperand_inl]
      · intro x hx
        rw [evalOperand_inr] at hx
        have hGB : G ∈ B := hG G rfl
        refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨⟨G, hGB⟩, ?_, hx⟩)
        exact Finset.mem_filter.mpr ⟨Finset.mem_attach B _, by simp [UnionPath.refl]⟩
    have hgens' := (cyclicUsesGens_iff B P).mp hgens
    have hpost : ∀ w : Fin t, evalInst target (P w) ⊆ target w := by
      intro w
      rcases hPw : P w with ⟨op, l, r⟩
      cases op with
      | union =>
        rw [evalInst_union]
        have hl := hopd_sub l fun G hG ↦ (hgens' w).1 G (by rw [hPw]; exact hG)
        have hr := hopd_sub r fun G hG ↦ (hgens' w).2 G (by rw [hPw]; exact hG)
        have hstepL : reachVal l ⊆ reachVal (.inl w) := by
          intro x hx
          rcases Finset.mem_union.mp hx with h1 | h2
          · rcases Finset.mem_biUnion.mp h1 with ⟨g, hg, hxg⟩
            have hp : UnionPath P (.inr g.1) l := by simpa using (Finset.mem_filter.mp hg).2
            refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨g, Finset.mem_filter.mpr
              ⟨Finset.mem_attach B g, ?_⟩, hxg⟩)
            simpa using UnionPath.step_l (w := w) (by simp [hPw]) (by simpa [hPw] using hp)
          · rcases Finset.mem_biUnion.mp h2 with ⟨j, hj, hxj⟩
            have hp : UnionPath P (.inl (eI j).1) l := by simpa using (Finset.mem_filter.mp hj).2
            refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr
              ⟨Finset.mem_univ j, ?_⟩, hxj⟩)
            simpa using UnionPath.step_l (w := w) (by simp [hPw]) (by simpa [hPw] using hp)
        have hstepR : reachVal r ⊆ reachVal (.inl w) := by
          intro x hx
          rcases Finset.mem_union.mp hx with h1 | h2
          · rcases Finset.mem_biUnion.mp h1 with ⟨g, hg, hxg⟩
            have hp : UnionPath P (.inr g.1) r := by simpa using (Finset.mem_filter.mp hg).2
            refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨g, Finset.mem_filter.mpr
              ⟨Finset.mem_attach B g, ?_⟩, hxg⟩)
            simpa using UnionPath.step_r (w := w) (by simp [hPw]) (by simpa [hPw] using hp)
          · rcases Finset.mem_biUnion.mp h2 with ⟨j, hj, hxj⟩
            have hp : UnionPath P (.inl (eI j).1) r := by simpa using (Finset.mem_filter.mp hj).2
            refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr
              ⟨Finset.mem_univ j, ?_⟩, hxj⟩)
            simpa using UnionPath.step_r (w := w) (by simp [hPw]) (by simpa [hPw] using hp)
        exact Finset.union_subset (hl.trans hstepL) (hr.trans hstepR)
      | inter =>
        rw [evalInst_inter]
        have hl := hopd_sub l fun G hG ↦ (hgens' w).1 G (by rw [hPw]; exact hG)
        have hr := hopd_sub r fun G hG ↦ (hgens' w).2 G (by rw [hPw]; exact hG)
        have hw_mem : w ∈ interWires := Finset.mem_filter.mpr ⟨Finset.mem_univ w, by simp [hPw]⟩
        let i : Fin k := eI.symm ⟨w, hw_mem⟩
        have hi_eq : (eI i).1 = w := congrArg Subtype.val (eI.apply_symm_apply ⟨w, hw_mem⟩)
        have hL_eq : reachVal l = evalPropLHS S (propAt S k) i := by
          ext x
          rw [mem_evalPropLHS]
          simp only [reachVal, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
            Finset.mem_attach, true_and, Finset.mem_univ, S, hi_eq, hPw, decide_eq_true_eq]
        have hR_eq : reachVal r = evalPropRHS S (propAt S k) i := by
          ext x
          rw [mem_evalPropRHS]
          simp only [reachVal, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
            Finset.mem_attach, true_and, Finset.mem_univ, S, hi_eq, hPw, decide_eq_true_eq]
        intro x hx
        have hxL : x ∈ evalPropLHS S (propAt S k) i := hL_eq ▸ hl (Finset.mem_inter.mp hx).1
        have hxR : x ∈ evalPropRHS S (propAt S k) i := hR_eq ▸ hr (Finset.mem_inter.mp hx).2
        have hxk : x ∈ propAt S k i := by
          have hconv := congrFun (propAt_eq_of_ge S) i
          rw [← hconv, propAt_succ]
          exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hxL, hxR⟩)
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr
          ⟨Finset.mem_univ i, ?_⟩, hxk⟩)
        simp [hi_eq, UnionPath.refl]
    have hsub := evalAt_subset_of_postfixed P hpost t outWire
    rw [hout] at hsub
    refine hsub.trans ?_
    intro x hx
    rw [mem_evalPropSpec]
    simpa [target, reachVal, S] using hx

/-- **Corollary 17 (upper half, `c:circ_versus_disc`)**:
for every non-empty `A ⊆ Γ` and generator family `B`,
`D_∩(A | B) ≤ (D_∩^∘(A | B)) ^ 2`. -/
theorem interComp_le_cyclicInterComp_sq {Γ : Type*} [DecidableEq Γ]
    {A : Finset Γ} (hA : A.Nonempty) (B : Finset (Finset Γ)) :
    interComp A B ≤ (cyclicInterComp A B) ^ 2 := by
  by_cases htop : cyclicInterComp A B = ⊤
  · simp [htop]
  · obtain ⟨t, ht, P, hP, hcnt⟩ :=
      exists_cyclicGenerates_interCount_eq_cyclicInterComp (cyclicInterComp_ne_top_iff.mp htop)
    obtain ⟨S, hS⟩ := extract_propSpec_of_cyclicProg hP
    obtain ⟨Q, hvQ, hmQ, hcQ, _⟩ := propSpec_acyclic_bounds S
    rw [hS] at hmQ
    have hle : interComp A (insert ∅ B) ≤ (cyclicInterCount P ^ 2 : ℕ) :=
      (interComp_le_of_mem_endPool hvQ hmQ).trans (by exact_mod_cast hcQ)
    rw [interComp_insert_empty B hA] at hle
    calc interComp A B ≤ ((cyclicInterCount P ^ 2 : ℕ) : ℕ∞) := hle
      _ = (cyclicInterCount P : ℕ∞) ^ 2 := by push_cast; rfl
      _ = (cyclicInterComp A B) ^ 2 := by rw [hcnt]

/-- **Corollary 17 (`c:circ_versus_disc`, combined form for all non-empty `A`)**:
`D_∩^∘(A | B) ≤ D_∩(A | B) ≤ (D_∩^∘(A | B)) ^ 2`. -/
theorem cyclicInterComp_bounds_of_nonempty {Γ : Type*} [DecidableEq Γ]
    {A : Finset Γ} (hA : A.Nonempty) (B : Finset (Finset Γ)) :
    cyclicInterComp A B ≤ interComp A B ∧ interComp A B ≤ (cyclicInterComp A B) ^ 2 :=
  ⟨cyclicInterComp_le_interComp A B, interComp_le_cyclicInterComp_sq hA B⟩

/-- Formalization note witness for Corollary 17 (`c:circ_versus_disc`, `main.tex:713`):
on `Γ = Fin 2` with `B = {{0}, {1}}` (satisfying `⋃ B = Γ` and `D(∅ | B) = 1 < ⊤`),
the cyclic self-loop `I₁ := I₁ ∪ I₁` generates `∅` with `0` intersections
(`D_∩^∘(∅ | B) = 0`), whereas every acyclic sequence generating `∅` requires at least
`1` intersection (`D_∩(∅ | B) = 1 ≰ 0 ^ 2`). -/
theorem corollary_cyclic_vs_disc_empty_counterexample :
    let B : Finset (Finset (Fin 2)) := {{0}, {1}}
    B.biUnion id = Finset.univ ∧
    discComp (∅ : Finset (Fin 2)) B = 1 ∧
    cyclicInterComp (∅ : Finset (Fin 2)) B = 0 ∧
    interComp (∅ : Finset (Fin 2)) B = 1 ∧
    ¬ (interComp (∅ : Finset (Fin 2)) B ≤ (cyclicInterComp (∅ : Finset (Fin 2)) B) ^ 2) := by
  let B : Finset (Finset (Fin 2)) := {{0}, {1}}
  have hcov : B.biUnion id = Finset.univ := by
    ext x; fin_cases x <;> simp [B]
  have hgen1 : GeneratesFrom B (∅ : Finset (Fin 2)) [⟨.inter, {0}, {1}⟩] := by
    rw [generatesFrom_iff]
    refine ⟨List.cons_ne_nil _ _, (validSteps_singleton B _).mpr
      ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩, ?_⟩
    ext x; fin_cases x <;> simp
  have hdisc : discComp (∅ : Finset (Fin 2)) B = 1 :=
    le_antisymm (by simpa using discComp_le hgen1) (one_le_discComp ∅ B)
  have hcyc : cyclicInterComp (∅ : Finset (Fin 2)) B = 0 := by
    let P : CyclicProg (Fin 2) 1 := fun _ ↦ ⟨.union, .inl 0, .inl 0⟩
    have hP : CyclicGenerates B ∅ Nat.one_pos P := by
      rw [cyclicGenerates_iff_evalAt_t]
      refine ⟨(cyclicUsesGens_iff B P).mpr
        (fun _ ↦ ⟨fun _ h ↦ (by cases h), fun _ h ↦ (by cases h)⟩), ?_⟩
      simp [P]
    have hcnt : cyclicInterCount P = 0 := by
      rw [cyclicInterCount_eq]
      have hemp : (Finset.univ.filter fun i : Fin 1 ↦ (P i).op == .inter) = ∅ := by
        ext i; simp [P]
      rw [hemp, Finset.card_empty]
    exact nonpos_iff_eq_zero.mp (by simpa [hcnt] using cyclicInterComp_le hP)
  have hinter : interComp (∅ : Finset (Fin 2)) B = 1 := by
    apply le_antisymm
    · simpa using interComp_le hgen1
    · rw [le_interComp_iff]
      intro P hP
      by_contra hlt
      have h0 : interCount P = 0 := by
        have hlt' : (interCount P : ℕ∞) < (1 : ℕ∞) := not_le.mp hlt
        have : interCount P < 1 := by exact_mod_cast hlt'
        omega
      -- Every set constructed from non-empty generators using only unions is non-empty.
      have hne_all : ∀ (avail : Finset (Finset (Fin 2))) (Q : List (GenStep (Fin 2))),
          ValidSteps avail Q → interCount Q = 0 →
          (∀ X ∈ avail, X.Nonempty) → ∀ X ∈ endPool avail Q, X.Nonempty := by
        intro avail Q hv hq hinit
        induction Q generalizing avail with
        | nil => simpa using hinit
        | cons s rest ih =>
          rw [validSteps_cons] at hv
          rw [interCount_cons] at hq
          have hhop : s.op = .union := by cases h : s.op <;> simp [h] at hq ⊢
          have hrest0 : interCount rest = 0 := by simpa [hhop] using hq
          rw [endPool_cons]
          refine ih (insert s.eval avail) hv.2.2 hrest0 fun X hX ↦ ?_
          rcases Finset.mem_insert.mp hX with rfl | hXa
          · have hse : s.eval = s.lhs ∪ s.rhs := by
              rcases s with ⟨op, l, r⟩; dsimp at hhop; subst hhop; exact GenStep.eval_union l r
            rw [hse]
            exact (hinit s.lhs hv.1).mono Finset.subset_union_left
          · exact hinit X hXa
      have hBne : ∀ X ∈ B, X.Nonempty := by
        intro X hX
        rcases Finset.mem_insert.mp hX with rfl | hX1
        · exact Finset.singleton_nonempty 0
        · rw [Finset.mem_singleton.mp hX1]; exact Finset.singleton_nonempty 1
      have := hne_all B P hP.validSteps h0 hBne ∅ (mem_endPool_of_generatesFrom hP)
      exact Finset.not_nonempty_empty this
  refine ⟨hcov, hdisc, hcyc, hinter, ?_⟩
  rw [hinter, hcyc]
  decide

/-! ## 6. Example: The Fusion Problem `Π_R` (`main.tex:734–747`) -/

/-- A rule `(a, b, c)` of the Fusion Problem `Π_R` over `Fin m`: if both `a` and `b`
are present in `Y`, add `c` to `Y`. -/
@[ext] structure FusionRule (m : ℕ) where
  /-- First premise element `a ∈ Fin m`. -/
  a : Fin m
  /-- Second premise element `b ∈ Fin m`. -/
  b : Fin m
  /-- Conclusion element `c ∈ Fin m`. -/
  c : Fin m
  deriving DecidableEq

/-- One closure step for the Fusion Problem `Π_R`: add `r.c` whenever `r ∈ R` and
`r.a, r.b ∈ Y`. -/
def fusionClosureStep {m : ℕ} (R : Finset (FusionRule m)) (Y : Finset (Fin m)) : Finset (Fin m) :=
  Y ∪ (R.filter fun r ↦ r.a ∈ Y ∧ r.b ∈ Y).image FusionRule.c

/-- Iterative closure `fusionClosureAt R Y k` after `k` steps of applying rules in `R`. -/
def fusionClosureAt {m : ℕ} (R : Finset (FusionRule m)) (Y : Finset (Fin m)) : ℕ → Finset (Fin m)
  | 0 => Y
  | k + 1 => fusionClosureStep R (fusionClosureAt R Y k)

/-- Final closure of `Y ⊆ Fin m` under rule set `R` (converges within `m` steps). -/
def fusionClosure {m : ℕ} (R : Finset (FusionRule m)) (Y : Finset (Fin m)) : Finset (Fin m) :=
  fusionClosureAt R Y m

/-- Support set `{i : Fin m | y i = true}` of an assignment `y : Assignment m`. -/
def assignSupport {m : ℕ} (y : Assignment m) : Finset (Fin m) :=
  Finset.univ.filter fun i : Fin m ↦ y i = true

/-- **The Fusion Problem `Π_R` (`main.tex:734–747`)**: given `y : Assignment m` encoding
`Y ⊆ Fin m`, decide whether the top element `⟨m - 1, _⟩` belongs to `fusionClosure R Y`. -/
def fusionProblem (m : ℕ) (hm : 0 < m) (R : Finset (FusionRule m)) : Assignment m → Bool :=
  fun y ↦ decide (⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ ∈ fusionClosure R (assignSupport y))

/-- Monotonicity of `fusionClosureAt` in the step counter. -/
private theorem fusionClosureAt_subset_succ {m : ℕ} (R : Finset (FusionRule m))
    (Y : Finset (Fin m)) (k : ℕ) :
    fusionClosureAt R Y k ⊆ fusionClosureAt R Y (k + 1) :=
  Finset.subset_union_left

private theorem fusionClosureAt_mono {m : ℕ} (R : Finset (FusionRule m))
    {Y₁ Y₂ : Finset (Fin m)} (h : Y₁ ⊆ Y₂) (k : ℕ) :
    fusionClosureAt R Y₁ k ⊆ fusionClosureAt R Y₂ k := by
  induction k with
  | zero => exact h
  | succ d ih =>
    intro x hx
    rcases Finset.mem_union.mp hx with h1 | h2
    · exact Finset.mem_union_left _ (ih h1)
    · rcases Finset.mem_image.mp h2 with ⟨r, hr, rfl⟩
      rcases Finset.mem_filter.mp hr with ⟨hrR, ha, hb⟩
      exact Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hrR, ih ha, ih hb⟩))

/-- `fusionClosureAt R Y` stabilizes after at most `m` rounds. -/
theorem fusionClosure_fixed {m : ℕ} (R : Finset (FusionRule m)) (Y : Finset (Fin m)) :
    fusionClosureStep R (fusionClosure R Y) = fusionClosure R Y := by
  by_contra hne
  have hstrict : ∀ k ≤ m, fusionClosureAt R Y k ≠ fusionClosureAt R Y (k + 1) := by
    intro k hk heq
    apply hne
    have hconst : ∀ d ≥ k, fusionClosureAt R Y d = fusionClosureAt R Y k := by
      intro d hd
      induction hd with
      | refl => rfl
      | @step n _ ihn =>
        change fusionClosureStep R (fusionClosureAt R Y n) = fusionClosureAt R Y k
        rw [ihn]
        exact heq.symm
    change fusionClosureAt R Y (m + 1) = fusionClosureAt R Y m
    rw [hconst (m + 1) (by omega), hconst m hk]
  have hgrow : ∀ k ≤ m + 1, k ≤ (fusionClosureAt R Y k).card := by
    intro k hk
    induction k with
    | zero => exact Nat.zero_le _
    | succ d ih =>
      have hssub : fusionClosureAt R Y d ⊂ fusionClosureAt R Y (d + 1) :=
        Finset.ssubset_iff_subset_ne.mpr ⟨fusionClosureAt_subset_succ R Y d, hstrict d (by omega)⟩
      have hlt := Finset.card_lt_card hssub
      have ihd := ih (by omega)
      omega
  have hbig : m + 1 ≤ (fusionClosureAt R Y (m + 1)).card := hgrow (m + 1) (le_refl _)
  have hsmall : (fusionClosureAt R Y (m + 1)).card ≤ m := by
    calc (fusionClosureAt R Y (m + 1)).card ≤ (Finset.univ : Finset (Fin m)).card :=
          Finset.card_le_univ _
      _ = m := Fintype.card_fin m
  omega

/-- **Section 2.5 example (`main.tex:747`)**: for every rule set `R` over `Fin m` (`0 < m`),
the Fusion Problem `Π_R` is computed by a cyclic monotone circuit (cyclic syntactic sequence
over `monotoneGens m`) with at most `|R|` intersection (AND) gates. -/
theorem fusionProblem_cyclicInterComp_le {m : ℕ} (hm : 0 < m) (R : Finset (FusionRule m)) :
    cyclicInterComp (boolTrueSet (fusionProblem m hm R)) (monotoneGens m) ≤ R.card := by
  classical
  have hlit_mon : ∀ i : Fin m, litSet i true ∈ monotoneGens m := litSet_mem_monotoneGens
  let k := R.card
  let eR : Fin k ≃ {r : FusionRule m // r ∈ R} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe R)).symm
  let topElem : Fin m := ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩
  let S : PropSpec (monotoneGens m) k :=
    { baseE := fun i g ↦ decide (g.1 = litSet (eR i).1.a true)
      baseH := fun i g ↦ decide (g.1 = litSet (eR i).1.b true)
      baseOut := fun g ↦ decide (g.1 = litSet topElem true)
      ruleE := fun i j ↦ decide ((eR j).1.c = (eR i).1.a)
      ruleH := fun i j ↦ decide ((eR j).1.c = (eR i).1.b)
      ruleOut := fun j ↦ decide ((eR j).1.c = topElem) }
  have hspec : evalPropSpec S = boolTrueSet (fusionProblem m hm R) := by
    ext y
    rw [mem_evalPropSpec, mem_boolTrueSet]
    simp only [fusionProblem, decide_eq_true_eq]
    constructor
    · -- Soundness: every `i` reached by `propAt S r` has `(eR i).1.c ∈ fusionClosure`.
      have hprop_cl : ∀ (r : ℕ) (i : Fin k),
          y ∈ propAt S r i → (eR i).1.c ∈ fusionClosure R (assignSupport y) := by
        intro r
        induction r with
        | zero => intro _ h0; simp at h0
        | succ d ih =>
          intro i hy
          rw [propAt_succ] at hy
          rcases Finset.mem_union.mp hy with hyd | hint
          · exact ih i hyd
          · rcases Finset.mem_inter.mp hint with ⟨hl, hr⟩
            have ha : (eR i).1.a ∈ fusionClosure R (assignSupport y) := by
              rw [mem_evalPropLHS] at hl
              rcases hl with ⟨g, hg, hyg⟩ | ⟨j, hj, hyj⟩
              · have hgeq : g.1 = litSet (eR i).1.a true := by simpa [S] using hg
                rw [hgeq, mem_litSet] at hyg
                have hbase : assignSupport y ⊆ fusionClosure R (assignSupport y) := by
                  have hle : ∀ t, assignSupport y ⊆ fusionClosureAt R (assignSupport y) t := by
                    intro t
                    induction t with
                    | zero => exact Finset.Subset.refl _
                    | succ n ihn => exact ihn.trans (fusionClosureAt_subset_succ R _ n)
                  exact hle m
                exact hbase (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyg⟩)
              · have hceq : (eR j).1.c = (eR i).1.a := by simpa [S] using hj
                rw [← hceq]; exact ih j hyj
            have hb : (eR i).1.b ∈ fusionClosure R (assignSupport y) := by
              rw [mem_evalPropRHS] at hr
              rcases hr with ⟨g, hg, hyg⟩ | ⟨j, hj, hyj⟩
              · have hgeq : g.1 = litSet (eR i).1.b true := by simpa [S] using hg
                rw [hgeq, mem_litSet] at hyg
                have hbase : assignSupport y ⊆ fusionClosure R (assignSupport y) := by
                  have hle : ∀ t, assignSupport y ⊆ fusionClosureAt R (assignSupport y) t := by
                    intro t
                    induction t with
                    | zero => exact Finset.Subset.refl _
                    | succ n ihn => exact ihn.trans (fusionClosureAt_subset_succ R _ n)
                  exact hle m
                exact hbase (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyg⟩)
              · have hceq : (eR j).1.c = (eR i).1.b := by simpa [S] using hj
                rw [← hceq]; exact ih j hyj
            rw [← fusionClosure_fixed R (assignSupport y)]
            exact Finset.mem_union_right _
              (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨(eR i).2, ha, hb⟩))
      rintro (⟨g, hg, hyg⟩ | ⟨j, hj, hyj⟩)
      · have hgeq : g.1 = litSet topElem true := by simpa [S] using hg
        rw [hgeq, mem_litSet] at hyg
        have hbase : assignSupport y ⊆ fusionClosure R (assignSupport y) := by
          have hle : ∀ t, assignSupport y ⊆ fusionClosureAt R (assignSupport y) t := by
            intro t
            induction t with
            | zero => exact Finset.Subset.refl _
            | succ n ihn => exact ihn.trans (fusionClosureAt_subset_succ R _ n)
          exact hle m
        exact hbase (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyg⟩)
      · have hceq : (eR j).1.c = topElem := by simpa [S] using hj
        change topElem ∈ fusionClosure R (assignSupport y)
        rw [← hceq]; exact hprop_cl k j hyj
    · -- Completeness: every `x ∈ fusionClosureAt R (assignSupport y) d` is in `assignSupport y`
      -- or equals `(eR j).1.c` for some `j` with `y ∈ propAt S k j`.
      have hcl_prop : ∀ (d : ℕ) (x : Fin m),
          x ∈ fusionClosureAt R (assignSupport y) d →
          y x = true ∨ ∃ j : Fin k, (eR j).1.c = x ∧ y ∈ propAt S k j := by
        intro d
        induction d with
        | zero =>
          intro x hx
          exact Or.inl (Finset.mem_filter.mp hx).2
        | succ n ih =>
          intro x hx
          rcases Finset.mem_union.mp hx with hprev | hnew
          · exact ih x hprev
          · rcases Finset.mem_image.mp hnew with ⟨r, hr, rfl⟩
            rcases Finset.mem_filter.mp hr with ⟨hrR, ha, hb⟩
            let i : Fin k := eR.symm ⟨r, hrR⟩
            have hi : (eR i).1 = r := congrArg Subtype.val (eR.apply_symm_apply ⟨r, hrR⟩)
            have hyL : y ∈ evalPropLHS S (propAt S k) i := by
              rw [mem_evalPropLHS]
              rcases ih r.a ha with hya | ⟨j, hcj, hyj⟩
              · exact Or.inl ⟨⟨litSet r.a true, hlit_mon r.a⟩, by simp [S, hi], by simp [hya]⟩
              · exact Or.inr ⟨j, by simp [S, hi, hcj], hyj⟩
            have hyR : y ∈ evalPropRHS S (propAt S k) i := by
              rw [mem_evalPropRHS]
              rcases ih r.b hb with hyb | ⟨j, hcj, hyj⟩
              · exact Or.inl ⟨⟨litSet r.b true, hlit_mon r.b⟩, by simp [S, hi], by simp [hyb]⟩
              · exact Or.inr ⟨j, by simp [S, hi, hcj], hyj⟩
            have hyk : y ∈ propAt S k i := by
              have hconv := congrFun (propAt_eq_of_ge S) i
              rw [← hconv, propAt_succ]
              exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hyL, hyR⟩)
            exact Or.inr ⟨i, by rw [hi], hyk⟩
      intro htop
      rcases hcl_prop m topElem htop with hyt | ⟨j, hcj, hyj⟩
      · exact Or.inl ⟨⟨litSet topElem true, hlit_mon topElem⟩, by simp [S], by simp [hyt]⟩
      · exact Or.inr ⟨j, by simp [S, hcj], hyj⟩
  obtain ⟨t, ht, P, hP, hcnt⟩ := propSpec_cyclic_realization S
  rw [hspec] at hP
  simpa [hcnt, k] using cyclicInterComp_le hP

end Papers.arxiv_2503_14117
