module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maurice Wenig, Paul G. Rump, Mark Blacher,
   Joachim Giesen, "The Syntax and Semantics of einsum", arXiv:2509.20020,
   https://arxiv.org/abs/2509.20020. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Nat
public import Mathlib.GroupTheory.Perm.Basic
public import Papers.arxiv_2509_20020.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.FinCases

/-!
# Algebraic Properties and Restricted Nesting/Denesting of `einsum`

This module formalizes Section 5 (`sec:properties`) and Section 6.1 (`sec:nesting:simple`) of
Maurice Wenig, Paul G. Rump, Mark Blacher, and Joachim Giesen,
*"The Syntax and Semantics of einsum"* (`arXiv:2509.20020`):

- **Section 5.1 (`sec:properties:commutativity`)**: Commutativity of `einsum` under arbitrary
  operand permutations (`einsum_comm`, `einsum_perm`).
- **Section 5.3 (`thm:distributivity`)**: Distributivity of `einsum` over elementwise aggregation
  (`einsum_distrib_agg`).
- **Section 6.1 (`thm:nesting:simple`)**: Restricted nesting and denesting of `einsum` expressions
  (`restricted_nesting_denesting`).
- **Section 5.2 (`thm:associativity`)**: Sharp repaired associativity of `einsum`
  (`einsum_assoc`), deduced from restricted denesting and commutativity as indicated in the paper,
  together with a concrete counterexample (`associativity_literal_counterexample`) showing that
  the literal hypothesis `σ(I) = σ(I₄) ∪ σ(I₅)` in `main.tex:464` is insufficient on its own.
-/

public section

namespace Papers.arxiv_2509_20020

/-! ### Section 5.1: Commutativity -/

/-- Permute the input `(index string, tensor)` pairs of an `einsum` expression by a permutation
`π` of `Fin e.inputs.length` (`main.tex:423-429`). -/
@[expose] public def EinsumExpr.permute {σ R : Type*} (e : EinsumExpr σ R)
    (π : Equiv.Perm (Fin e.inputs.length)) : EinsumExpr σ R where
  inputs := List.ofFn (fun i => e.inputs[π i])
  outIdx := e.outIdx

/-- Permuting operands preserves membership in `inputs`. -/
theorem EinsumExpr.mem_permute_inputs_iff {σ R : Type*} (e : EinsumExpr σ R)
    (π : Equiv.Perm (Fin e.inputs.length)) (p : List σ × Tensor R) :
    p ∈ (e.permute π).inputs ↔ p ∈ e.inputs := by
  simp only [EinsumExpr.permute, List.mem_ofFn]
  constructor
  · rintro ⟨i, rfl⟩
    exact List.getElem_mem (π i).2
  · intro hp
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
    refine ⟨π.symm ⟨k, hk⟩, ?_⟩
    simp

/-- Permuting operands preserves the set of used index symbols. -/
theorem EinsumExpr.usedSymbols_permute {σ R : Type*} [DecidableEq σ]
    (e : EinsumExpr σ R) (π : Equiv.Perm (Fin e.inputs.length)) :
    (e.permute π).usedSymbols = e.usedSymbols := by
  ext s
  simp only [EinsumExpr.mem_usedSymbols, EinsumExpr.mem_permute_inputs_iff]

/-- Permuting operands preserves syntactic validity. -/
theorem EinsumExpr.Valid.permute {σ R : Type*} {e : EinsumExpr σ R}
    (he : e.Valid) (π : Equiv.Perm (Fin e.inputs.length)) :
    (e.permute π).Valid := by
  classical
  refine EinsumExpr.Valid.of_hasAxisLen (d := e.axisLen) ?_ ?_
  · intro p hp
    exact he.hasAxisLen_axisLen p ((e.mem_permute_inputs_iff π p).mp hp)
  · intro s hs
    obtain ⟨p, hp, hsp⟩ := he.out_subset s hs
    exact ⟨p, (e.mem_permute_inputs_iff π p).mpr hp, hsp⟩

/-- **Theorem (Commutativity of `einsum`)** (`main.tex:423-443`):
Applying any permutation `π` to the input `(index string, tensor)` pairs of a valid `einsum`
expression leaves its semantic value unchanged. -/
theorem einsum_comm {σ R : Type*} [DecidableEq σ] [CommSemiring R]
    (e : EinsumExpr σ R) (he : e.Valid) (π : Equiv.Perm (Fin e.inputs.length)) :
    (e.permute π).eval (he.permute π) = e.eval he := by
  have hd : HasAxisLen (e.permute π).inputs e.axisLen := fun p hp =>
    he.hasAxisLen_axisLen p ((e.mem_permute_inputs_iff π p).mp hp)
  rw [(e.permute π).eval_eq_evalWith (he.permute π) hd]
  have hS : (e.permute π).usedSymbols = e.usedSymbols := e.usedSymbols_permute π
  refine Tensor.ext (by rfl) fun x y hxy => ?_
  let x₀ : Pos ((e.permute π).outIdx.map e.axisLen) := x
  let y₀ : Pos (e.outIdx.map e.axisLen) := y
  change ((e.permute π).evalWith e.axisLen hd (he.permute π).out_subset_usedSymbols).entry x₀ =
    (e.eval he).entry y₀
  rw [EinsumExpr.evalWith_entry, EinsumExpr.eval_entry]
  refine Finset.sum_bij
    (fun (xhat : GlobalPos (e.permute π).usedSymbols e.axisLen) _ =>
      fun s : e.usedSymbols => xhat ⟨s.1, hS.symm ▸ s.2⟩) ?_ ?_ ?_ ?_
  · intro xhat hxhat
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxhat ⊢
    apply Pos.eq_of_val_eq
    intro k
    have h1 := congrArg (fun p : Pos ((e.permute π).outIdx.map e.axisLen) => (p k : ℕ)) hxhat
    simp only [proj_val] at h1 ⊢
    exact (GlobalPos.val_congr xhat rfl).trans (h1.trans (hxy k.1 k.2 k.2))
  · intro x₁ _ x₂ _ h
    funext s
    have hfun := congrFun h ⟨s.1, hS ▸ s.2⟩
    exact Fin.ext (by
      have hv := congrArg Fin.val hfun
      exact (GlobalPos.val_congr x₁ rfl).trans (hv.trans (GlobalPos.val_congr x₂ rfl)))
  · intro yhat hyhat
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hyhat
    refine ⟨fun s => yhat ⟨s.1, hS ▸ s.2⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      apply Pos.eq_of_val_eq
      intro k
      have h2 := congrArg (fun p : Pos (e.outIdx.map e.axisLen) => (p k : ℕ)) hyhat
      simp only [proj_val] at h2 ⊢
      exact (GlobalPos.val_congr yhat rfl).trans (h2.trans (hxy k.1 k.2 k.2).symm)
    · funext s
      exact Fin.ext (GlobalPos.val_congr yhat rfl)
  · intro xhat _
    let eFin : Fin (e.permute π).inputs.length ≃ Fin e.inputs.length :=
      (finCongr (by simp [EinsumExpr.permute])).trans π
    refine Fintype.prod_equiv eFin _ _ fun i => ?_
    have hpair : (e.permute π).inputs[i] = e.inputs[eFin i] := by
      change (List.ofFn (fun j => e.inputs[π j]))[i.1] = _
      rw [List.getElem_ofFn]
      rfl
    have hT : ((e.permute π).inputs[i]).2 = (e.inputs[eFin i]).2 := by rw [hpair]
    apply Tensor.entry_congr hT
    intro k hk₁ hk₂
    simp only [Pos.cast_val, proj_val]
    have hI : ((e.permute π).inputs[i]).1 = (e.inputs[eFin i]).1 := by rw [hpair]
    have hk₁' : k < ((e.permute π).inputs[i]).1.length := by
      have hlen := (he.permute π).lengths_match _ (List.getElem_mem i.2)
      change ((e.permute π).inputs[i]).1.length = ((e.permute π).inputs[i]).2.shape.length at hlen
      omega
    have hk₂' : k < (e.inputs[eFin i]).1.length := by
      have hlen := he.lengths_match _ (List.getElem_mem (eFin i).2)
      change (e.inputs[eFin i]).1.length = (e.inputs[eFin i]).2.shape.length at hlen
      omega
    have hsym : ((e.permute π).inputs[i]).1[k]'hk₁' = (e.inputs[eFin i]).1[k]'hk₂' := by
      simp only [hI]
    exact GlobalPos.val_congr xhat hsym

private theorem eval_congr_expr {σ R : Type*} [DecidableEq σ] [CommSemiring R]
    {e₁ e₂ : EinsumExpr σ R} (h : e₁ = e₂) (h₁ : e₁.Valid) (h₂ : e₂.Valid) :
    e₁.eval h₁ = e₂.eval h₂ := by
  subst h
  rfl

private theorem perm_exists_fin_equiv {α : Type*} {l₁ l₂ : List α} (h : l₁.Perm l₂) :
    ∃ π : Fin l₁.length ≃ Fin l₂.length, ∀ i : Fin l₁.length, l₁[i] = l₂[π i] := by
  induction h with
  | nil => exact ⟨Equiv.refl _, fun i => Fin.elim0 i⟩
  | @cons x l₁ l₂ _ ih =>
    obtain ⟨π, hπ⟩ := ih
    refine ⟨Equiv.ofBijective
      (fun i : Fin (l₁.length + 1) =>
        Fin.cases (⟨0, Nat.zero_lt_succ _⟩ : Fin (l₂.length + 1))
          (fun j => (π j).succ) i) ?_, ?_⟩
    · refine ⟨fun i j => ?_, fun k => ?_⟩
      · refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;>
          intro hij
        · rfl
        · exact absurd (congrArg Fin.val hij) (Nat.succ_ne_zero _).symm
        · exact absurd (congrArg Fin.val hij) (Nat.succ_ne_zero _)
        · exact congrArg Fin.succ (π.injective (Fin.succ_inj.mp hij))
      · refine Fin.cases ⟨0, by simp⟩ (fun k' => ⟨(π.symm k').succ, by simp⟩) k
    · intro i
      refine Fin.cases rfl (fun j => ?_) i
      simpa using hπ j
  | @swap x y l =>
    let sw : Fin (l.length + 2) ≃ Fin (l.length + 2) :=
      Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
    refine ⟨sw, fun i => ?_⟩
    rcases i with ⟨n, hn⟩
    match n with
    | 0 =>
      have hsw : sw ⟨0, hn⟩ = ⟨1, by omega⟩ := Equiv.swap_apply_left _ _
      exact (congrArg (fun j : Fin (x :: y :: l).length => (x :: y :: l)[j]) hsw).symm
    | 1 =>
      have hsw : sw ⟨1, hn⟩ = ⟨0, by omega⟩ := Equiv.swap_apply_right _ _
      exact (congrArg (fun j : Fin (x :: y :: l).length => (x :: y :: l)[j]) hsw).symm
    | k + 2 =>
      have hne0 : (⟨k + 2, hn⟩ : Fin (l.length + 2)) ≠ ⟨0, by omega⟩ := by simp
      have hne1 : (⟨k + 2, hn⟩ : Fin (l.length + 2)) ≠ ⟨1, by omega⟩ := by simp
      have hsw : sw ⟨k + 2, hn⟩ = ⟨k + 2, hn⟩ := Equiv.swap_apply_of_ne_of_ne hne0 hne1
      exact (congrArg (fun j : Fin (x :: y :: l).length => (x :: y :: l)[j]) hsw).symm
  | @trans l₁ l₂ l₃ _ _ ih₁ ih₂ =>
    obtain ⟨π₁, h₁⟩ := ih₁
    obtain ⟨π₂, h₂⟩ := ih₂
    exact ⟨π₁.trans π₂, fun i => (h₁ i).trans (h₂ (π₁ i))⟩

/-- List-permutation form of commutativity: any two valid `einsum` expressions with the same
output string whose input lists are permutations of each other evaluate to the same tensor. -/
theorem einsum_perm {σ R : Type*} [DecidableEq σ] [CommSemiring R]
    {e₁ e₂ : EinsumExpr σ R} (hperm : e₁.inputs.Perm e₂.inputs) (hout : e₁.outIdx = e₂.outIdx)
    (he₁ : e₁.Valid) (he₂ : e₂.Valid) :
    e₁.eval he₁ = e₂.eval he₂ := by
  obtain ⟨π, hπ⟩ := perm_exists_fin_equiv hperm
  have hlen : e₁.inputs.length = e₂.inputs.length := hperm.length_eq
  let π' : Equiv.Perm (Fin e₂.inputs.length) := (finCongr hlen).symm.trans π
  have h1 : e₁ = e₂.permute π' := by
    cases e₁ with
    | mk in₁ out₁ =>
      cases e₂ with
      | mk in₂ out₂ =>
        dsimp only at hout hlen hπ ⊢
        subst hout
        congr 1
        apply List.ext_getElem
        · simp [hlen]
        · intro k hk₁ hk₂
          simp only [List.getElem_ofFn]
          have := hπ ⟨k, hk₁⟩
          simpa [π', finCongr_apply] using this
  exact (eval_congr_expr h1 he₁ (he₂.permute π')).trans (einsum_comm e₂ he₂ π')

/-! ### Section 5.3: Distributivity over Elementwise Aggregation -/

/-- **Theorem (Distributivity of `einsum` over aggregations)** (`main.tex:488-523`,
`thm:distributivity`):
Evaluating an `einsum` expression whose first operand is `P ⊕ Q` equals the elementwise
aggregation of evaluating it with `P` and with `Q`. -/
theorem einsum_distrib_agg {σ R : Type*} [DecidableEq σ] [CommSemiring R]
    (I₁ : List σ) (P Q : Tensor R) (hPQ : P.shape = Q.shape)
    (rest : List (List σ × Tensor R)) (I : List σ)
    (hP : (EinsumExpr.mk ((I₁, P) :: rest) I).Valid)
    (hQ : (EinsumExpr.mk ((I₁, Q) :: rest) I).Valid)
    (hPQe : (EinsumExpr.mk ((I₁, P.agg Q hPQ) :: rest) I).Valid) :
    ((EinsumExpr.mk ((I₁, P) :: rest) I).eval hP).agg
        ((EinsumExpr.mk ((I₁, Q) :: rest) I).eval hQ)
        (by
          let eP := EinsumExpr.mk ((I₁, P) :: rest) I
          let eQ := EinsumExpr.mk ((I₁, Q) :: rest) I
          have hdQ : HasAxisLen eQ.inputs eP.axisLen := by
            intro p hp
            rcases List.mem_cons.mp hp with rfl | hrest
            · rw [← hPQ]
              exact hP.hasAxisLen_axisLen (I₁, P) List.mem_cons_self
            · exact hP.hasAxisLen_axisLen p (List.mem_cons_of_mem _ hrest)
          rw [eP.eval_shape hP, eQ.eval_shape_of_hasAxisLen hQ hdQ]) =
      (EinsumExpr.mk ((I₁, P.agg Q hPQ) :: rest) I).eval hPQe := by
  let eP : EinsumExpr σ R := ⟨(I₁, P) :: rest, I⟩
  let eQ : EinsumExpr σ R := ⟨(I₁, Q) :: rest, I⟩
  let eU : EinsumExpr σ R := ⟨(I₁, P.agg Q hPQ) :: rest, I⟩
  have hdP : HasAxisLen eP.inputs eP.axisLen := hP.hasAxisLen_axisLen
  have hdQ : HasAxisLen eQ.inputs eP.axisLen := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hrest
    · rw [← hPQ]; exact hdP (I₁, P) List.mem_cons_self
    · exact hdP p (List.mem_cons_of_mem _ hrest)
  have hdU : HasAxisLen eU.inputs eP.axisLen := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hrest
    · exact hdP (I₁, P) List.mem_cons_self
    · exact hdP p (List.mem_cons_of_mem _ hrest)
  have hSU : eU.usedSymbols = eP.usedSymbols := by
    ext s; simp only [EinsumExpr.mem_usedSymbols, eU, eP, List.mem_cons, exists_eq_or_imp]
  have hSQ : eQ.usedSymbols = eP.usedSymbols := by
    ext s; simp only [EinsumExpr.mem_usedSymbols, eQ, eP, List.mem_cons, exists_eq_or_imp]
  have hshapeQ : (eP.eval hP).shape = (eQ.eval hQ).shape := by
    rw [eP.eval_shape hP, eQ.eval_shape_of_hasAxisLen hQ hdQ]
  have hshapeU : ((eP.eval hP).agg (eQ.eval hQ) hshapeQ).shape = (eU.eval hPQe).shape := by
    rw [Tensor.agg_shape, eP.eval_shape hP, eU.eval_shape_of_hasAxisLen hPQe hdU]
  refine Tensor.ext hshapeU fun x y hxy => ?_
  let xP : Pos (eP.eval hP).shape := x
  let x₀ : Pos (I.map eP.axisLen) := xP
  change (eP.eval hP).entry xP + (eQ.eval hQ).entry (Pos.cast hshapeQ xP) = (eU.eval hPQe).entry y
  have heQ_eq := eQ.eval_eq_evalWith hQ hdQ
  have heU_eq := eU.eval_eq_evalWith hPQe hdU
  have hQ_ent : (eQ.eval hQ).entry (Pos.cast hshapeQ xP) =
      (eQ.evalWith eP.axisLen hdQ hQ.out_subset_usedSymbols).entry x₀ :=
    Tensor.entry_congr heQ_eq (fun k _ _ => by
      simp only [Pos.cast_val]
      exact Pos.val_congr x₀ rfl)
  have hU_ent : (eU.eval hPQe).entry y =
      (eU.evalWith eP.axisLen hdU hPQe.out_subset_usedSymbols).entry x₀ :=
    Tensor.entry_congr heU_eq (fun k hk₁ hk₂ => (hxy k hk₂ hk₁).symm)
  rw [hQ_ent, hU_ent]
  have hP_ent : (eP.eval hP).entry xP =
      (eP.evalWith eP.axisLen hdP hP.out_subset_usedSymbols).entry x₀ := rfl
  rw [hP_ent]
  rw [EinsumExpr.evalWith_entry, EinsumExpr.evalWith_entry, EinsumExpr.evalWith_entry]
  have hsumQ :
      (∑ xhat ∈ Finset.univ.filter (fun xhat : GlobalPos eQ.usedSymbols eP.axisLen =>
          proj xhat I hQ.out_subset_usedSymbols = x₀),
        ∏ i : Fin eQ.inputs.length,
          (eQ.inputs[i]).2.entry
            (Pos.cast (hdQ _ (List.getElem_mem i.2)).symm
              (proj xhat (eQ.inputs[i]).1 (fun _ hs => eQ.mem_usedSymbols_of_getElem i hs)))) =
      ∑ xhat ∈ Finset.univ.filter (fun xhat : GlobalPos eP.usedSymbols eP.axisLen =>
          proj xhat I hP.out_subset_usedSymbols = x₀),
        Q.entry (Pos.cast (hdQ _ List.mem_cons_self).symm
          (proj xhat I₁ (fun _ hs => EinsumExpr.mem_usedSymbols.mpr ⟨_, List.mem_cons_self, hs⟩))) *
        ∏ i : Fin rest.length,
          (rest[i]).2.entry
            (Pos.cast (hdP _ (List.mem_cons_of_mem _ (List.getElem_mem i.2))).symm
              (proj xhat (rest[i]).1
                (fun _ hs => EinsumExpr.mem_usedSymbols.mpr
                  ⟨_, List.mem_cons_of_mem _ (List.getElem_mem i.2), hs⟩))) := by
    refine Finset.sum_bij
      (fun xhat _ => fun s : eP.usedSymbols => xhat ⟨s.1, by rw [hSQ]; exact s.2⟩) ?_ ?_ ?_ ?_
    · intro xhat hxhat
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxhat ⊢
      apply Pos.eq_of_val_eq
      intro k
      have h1 := congrArg (fun p : Pos (I.map eP.axisLen) => (p k : ℕ)) hxhat
      simp only [proj_val] at h1 ⊢
      exact (GlobalPos.val_congr xhat rfl).trans h1
    · intro x₁ _ x₂ _ h
      funext s
      have hv := congrArg Fin.val (congrFun h ⟨s.1, by rw [← hSQ]; exact s.2⟩)
      exact Fin.ext ((GlobalPos.val_congr x₁ rfl).trans (hv.trans (GlobalPos.val_congr x₂ rfl)))
    · intro yhat hyhat
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hyhat
      refine ⟨fun s => yhat ⟨s.1, by rw [← hSQ]; exact s.2⟩, ?_, funext fun s =>
        Fin.ext (GlobalPos.val_congr yhat rfl)⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      apply Pos.eq_of_val_eq
      intro k
      have h2 := congrArg (fun p : Pos (I.map eP.axisLen) => (p k : ℕ)) hyhat
      simp only [proj_val] at h2 ⊢
      exact (GlobalPos.val_congr yhat rfl).trans h2
    · intro xhat _
      change ∏ i : Fin (rest.length + 1), _ = _
      rw [Fin.prod_univ_succ]
      refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun i _ => ?_)
      · apply Tensor.entry_congr rfl
        intro k _ _
        simp only [Pos.cast_val, proj_val]
        exact GlobalPos.val_congr xhat rfl
      · apply Tensor.entry_congr rfl
        intro k _ _
        simp only [Pos.cast_val, proj_val]
        exact GlobalPos.val_congr xhat rfl
  have hsumU :
      (∑ xhat ∈ Finset.univ.filter (fun xhat : GlobalPos eU.usedSymbols eP.axisLen =>
          proj xhat I hPQe.out_subset_usedSymbols = x₀),
        ∏ i : Fin eU.inputs.length,
          (eU.inputs[i]).2.entry
            (Pos.cast (hdU _ (List.getElem_mem i.2)).symm
              (proj xhat (eU.inputs[i]).1 (fun _ hs => eU.mem_usedSymbols_of_getElem i hs)))) =
      ∑ xhat ∈ Finset.univ.filter (fun xhat : GlobalPos eP.usedSymbols eP.axisLen =>
          proj xhat I hP.out_subset_usedSymbols = x₀),
        (P.entry (Pos.cast (hdP _ List.mem_cons_self).symm
            (proj xhat I₁ (fun _ hs => EinsumExpr.mem_usedSymbols.mpr
              ⟨_, List.mem_cons_self, hs⟩))) +
          Q.entry (Pos.cast (hdQ _ List.mem_cons_self).symm
            (proj xhat I₁ (fun _ hs => EinsumExpr.mem_usedSymbols.mpr
              ⟨_, List.mem_cons_self, hs⟩)))) *
        ∏ i : Fin rest.length,
          (rest[i]).2.entry
            (Pos.cast (hdP _ (List.mem_cons_of_mem _ (List.getElem_mem i.2))).symm
              (proj xhat (rest[i]).1
                (fun _ hs => EinsumExpr.mem_usedSymbols.mpr
                  ⟨_, List.mem_cons_of_mem _ (List.getElem_mem i.2), hs⟩))) := by
    refine Finset.sum_bij
      (fun xhat _ => fun s : eP.usedSymbols => xhat ⟨s.1, by rw [hSU]; exact s.2⟩) ?_ ?_ ?_ ?_
    · intro xhat hxhat
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxhat ⊢
      apply Pos.eq_of_val_eq
      intro k
      have h1 := congrArg (fun p : Pos (I.map eP.axisLen) => (p k : ℕ)) hxhat
      simp only [proj_val] at h1 ⊢
      exact (GlobalPos.val_congr xhat rfl).trans h1
    · intro x₁ _ x₂ _ h
      funext s
      have hv := congrArg Fin.val (congrFun h ⟨s.1, by rw [← hSU]; exact s.2⟩)
      exact Fin.ext ((GlobalPos.val_congr x₁ rfl).trans (hv.trans (GlobalPos.val_congr x₂ rfl)))
    · intro yhat hyhat
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hyhat
      refine ⟨fun s => yhat ⟨s.1, by rw [← hSU]; exact s.2⟩, ?_, funext fun s =>
        Fin.ext (GlobalPos.val_congr yhat rfl)⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      apply Pos.eq_of_val_eq
      intro k
      have h2 := congrArg (fun p : Pos (I.map eP.axisLen) => (p k : ℕ)) hyhat
      simp only [proj_val] at h2 ⊢
      exact (GlobalPos.val_congr yhat rfl).trans h2
    · intro xhat _
      change ∏ i : Fin (rest.length + 1), _ = _
      rw [Fin.prod_univ_succ]
      refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun i _ => ?_)
      · change P.entry _ + Q.entry (Pos.cast hPQ _) = _
        refine congrArg₂ (· + ·) ?_ ?_
        · apply Tensor.entry_congr rfl
          intro k _ _
          simp only [Pos.cast_val, proj_val]
          exact GlobalPos.val_congr xhat rfl
        · apply Tensor.entry_congr rfl
          intro k _ _
          simp only [Pos.cast_val, proj_val]
          exact GlobalPos.val_congr xhat rfl
      · apply Tensor.entry_congr rfl
        intro k _ _
        simp only [Pos.cast_val, proj_val]
        exact GlobalPos.val_congr xhat rfl
  have hsumP :
      (∑ xhat ∈ Finset.univ.filter (fun xhat : GlobalPos eP.usedSymbols eP.axisLen =>
          proj xhat I hP.out_subset_usedSymbols = x₀),
        ∏ i : Fin eP.inputs.length,
          (eP.inputs[i]).2.entry
            (Pos.cast (hdP _ (List.getElem_mem i.2)).symm
              (proj xhat (eP.inputs[i]).1 (fun _ hs => eP.mem_usedSymbols_of_getElem i hs)))) =
      ∑ xhat ∈ Finset.univ.filter (fun xhat : GlobalPos eP.usedSymbols eP.axisLen =>
          proj xhat I hP.out_subset_usedSymbols = x₀),
        P.entry (Pos.cast (hdP _ List.mem_cons_self).symm
          (proj xhat I₁ (fun _ hs => EinsumExpr.mem_usedSymbols.mpr ⟨_, List.mem_cons_self, hs⟩))) *
        ∏ i : Fin rest.length,
          (rest[i]).2.entry
            (Pos.cast (hdP _ (List.mem_cons_of_mem _ (List.getElem_mem i.2))).symm
              (proj xhat (rest[i]).1
                (fun _ hs => EinsumExpr.mem_usedSymbols.mpr
                  ⟨_, List.mem_cons_of_mem _ (List.getElem_mem i.2), hs⟩))) := by
    refine Finset.sum_congr rfl fun xhat _ => ?_
    change ∏ i : Fin (rest.length + 1), _ = _
    rw [Fin.prod_univ_succ]
    rfl
  rw [hsumP, hsumQ, hsumU, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun xhat _ => ?_
  rw [add_mul]

/-! ### Section 6.1: Restricted Nesting and Denesting -/

/-- Under the restricted-nesting disjointness condition (`main.tex:574`), the flattened
`einsum` expression is syntactically valid. -/
theorem valid_restricted_denest {σ R : Type*} [DecidableEq σ] [CommSemiring R]
    (innerInputs outerRest : List (List σ × Tensor R)) (Iu Iv : List σ)
    (hU : (EinsumExpr.mk innerInputs Iu).Valid)
    (hV : (EinsumExpr.mk ((Iu, (EinsumExpr.mk innerInputs Iu).eval hU) :: outerRest) Iv).Valid)
    (hdisj : ∀ s, (∃ p ∈ innerInputs, s ∈ p.1) → (∃ q ∈ outerRest, s ∈ q.1) → s ∈ Iu) :
    (EinsumExpr.mk (innerInputs ++ outerRest) Iv).Valid := by
  let eU : EinsumExpr σ R := ⟨innerInputs, Iu⟩
  let eV : EinsumExpr σ R := ⟨(Iu, eU.eval hU) :: outerRest, Iv⟩
  let d : σ → ℕ := fun s => if s ∈ eU.usedSymbols then eU.axisLen s else eV.axisLen s
  have hd_on_Iu : ∀ s ∈ Iu, eU.axisLen s = eV.axisLen s := by
    intro s hs
    have hshapeU : (eU.eval hU).shape = Iu.map eU.axisLen := eU.eval_shape hU
    have hshapeV : (eU.eval hU).shape = Iu.map eV.axisLen :=
      hV.hasAxisLen_axisLen (Iu, eU.eval hU) List.mem_cons_self
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hs
    have heq := congrArg (fun l : List ℕ => l.getD k 0) (hshapeU.symm.trans hshapeV)
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem, hk] using heq
  refine EinsumExpr.Valid.of_hasAxisLen (d := d) ?_ ?_
  · intro p hp
    rcases List.mem_append.mp hp with hpU | hpV
    · rw [hU.hasAxisLen_axisLen p hpU]
      refine List.map_congr_left fun s hs => ?_
      have hmem : s ∈ eU.usedSymbols := EinsumExpr.mem_usedSymbols.mpr ⟨p, hpU, hs⟩
      simp only [d, hmem, ↓reduceIte]
      rfl
    · rw [hV.hasAxisLen_axisLen p (List.mem_cons_of_mem _ hpV)]
      refine List.map_congr_left fun s hs => ?_
      by_cases hmem : s ∈ eU.usedSymbols
      · have hsIu : s ∈ Iu := hdisj s (EinsumExpr.mem_usedSymbols.mp hmem) ⟨p, hpV, hs⟩
        simp only [d, hmem, ↓reduceIte]
        exact (hd_on_Iu s hsIu).symm
      · simp only [d, hmem, ↓reduceIte]
        rfl
  · intro s hs
    obtain ⟨p, hp, hsp⟩ := hV.out_subset s hs
    rcases List.mem_cons.mp hp with rfl | hpRest
    · obtain ⟨q, hq, hsq⟩ := hU.out_subset s hsp
      exact ⟨q, List.mem_append_left _ hq, hsq⟩
    · exact ⟨p, List.mem_append_right _ hpRest, hsp⟩

/-- **Theorem (Restricted nesting and denesting of `einsum` expressions)** (`main.tex:561-593`,
`thm:nesting:simple`):
If the inner expression `U = #(I₁, ..., Iₘ → Iᵤ; T₁, ..., Tₘ)` and the outer expression
`V = #(Iᵤ, I_{m+1}, ..., I_{m+n} → Iᵥ; U, T_{m+1}, ..., T_{m+n})` share no index symbols outside
`σ(Iᵤ)`, then `V` is semantically equal to the flattened expression
`#(I₁, ..., I_{m+n} → Iᵥ; T₁, ..., T_{m+n})`. -/
theorem restricted_nesting_denesting {σ R : Type*} [DecidableEq σ] [CommSemiring R]
    (innerInputs outerRest : List (List σ × Tensor R)) (Iu Iv : List σ)
    (hU : (EinsumExpr.mk innerInputs Iu).Valid)
    (hV : (EinsumExpr.mk ((Iu, (EinsumExpr.mk innerInputs Iu).eval hU) :: outerRest) Iv).Valid)
    (hdisj : ∀ s, (∃ p ∈ innerInputs, s ∈ p.1) → (∃ q ∈ outerRest, s ∈ q.1) → s ∈ Iu) :
    (EinsumExpr.mk ((Iu, (EinsumExpr.mk innerInputs Iu).eval hU) :: outerRest) Iv).eval hV =
      (EinsumExpr.mk (innerInputs ++ outerRest) Iv).eval
        (valid_restricted_denest innerInputs outerRest Iu Iv hU hV hdisj) := by
  let eU : EinsumExpr σ R := ⟨innerInputs, Iu⟩
  let U : Tensor R := eU.eval hU
  let eV : EinsumExpr σ R := ⟨(Iu, U) :: outerRest, Iv⟩
  let eF : EinsumExpr σ R := ⟨innerInputs ++ outerRest, Iv⟩
  have hF : eF.Valid := valid_restricted_denest innerInputs outerRest Iu Iv hU hV hdisj
  let d : σ → ℕ := fun s => if s ∈ eU.usedSymbols then eU.axisLen s else eV.axisLen s
  have hd_on_Iu : ∀ s ∈ Iu, eU.axisLen s = eV.axisLen s := by
    intro s hs
    have hshapeU : U.shape = Iu.map eU.axisLen := eU.eval_shape hU
    have hshapeV : U.shape = Iu.map eV.axisLen := hV.hasAxisLen_axisLen (Iu, U) List.mem_cons_self
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hs
    have heq := congrArg (fun l : List ℕ => l.getD k 0) (hshapeU.symm.trans hshapeV)
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem, hk] using heq
  have hdU : HasAxisLen eU.inputs d := by
    intro p hp
    rw [hU.hasAxisLen_axisLen p hp]
    refine List.map_congr_left fun s hs => ?_
    have hmem : s ∈ eU.usedSymbols := EinsumExpr.mem_usedSymbols.mpr ⟨p, hp, hs⟩
    simp only [d, hmem, ↓reduceIte]
    rfl
  have hdV : HasAxisLen eV.inputs d := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hpRest
    · rw [eU.eval_shape hU]
      refine List.map_congr_left fun s hs => ?_
      have hmem : s ∈ eU.usedSymbols := hU.out_subset_usedSymbols s hs
      simp only [d, hmem, ↓reduceIte]
    · rw [hV.hasAxisLen_axisLen p (List.mem_cons_of_mem _ hpRest)]
      refine List.map_congr_left fun s hs => ?_
      by_cases hmem : s ∈ eU.usedSymbols
      · have hsIu : s ∈ Iu := hdisj s (EinsumExpr.mem_usedSymbols.mp hmem) ⟨p, hpRest, hs⟩
        simp only [d, hmem, ↓reduceIte]
        exact (hd_on_Iu s hsIu).symm
      · simp only [d, hmem, ↓reduceIte]
        rfl
  have hdF : HasAxisLen eF.inputs d := by
    intro p hp
    rcases List.mem_append.mp hp with hpU | hpV
    · exact hdU p hpU
    · exact hdV p (List.mem_cons_of_mem _ hpV)
  have hSF : eF.usedSymbols = eU.usedSymbols ∪ eV.usedSymbols := by
    ext s
    simp only [EinsumExpr.mem_usedSymbols, Finset.mem_union, eF, eU, eV,
      List.mem_append, List.mem_cons, exists_eq_or_imp]
    constructor
    · rintro ⟨p, hpU | hpV, hsp⟩
      · exact Or.inl ⟨p, hpU, hsp⟩
      · exact Or.inr (Or.inr ⟨p, hpV, hsp⟩)
    · rintro (⟨p, hpU, hsp⟩ | hsIu | ⟨p, hpV, hsp⟩)
      · exact ⟨p, Or.inl hpU, hsp⟩
      · obtain ⟨p, hpU, hsp⟩ := hU.out_subset s hsIu
        exact ⟨p, Or.inl hpU, hsp⟩
      · exact ⟨p, Or.inr hpV, hsp⟩
  have hInter : ∀ s, s ∈ eU.usedSymbols → s ∈ eV.usedSymbols → s ∈ Iu := by
    intro s hsU hsV
    obtain ⟨p, hp, hsp⟩ := EinsumExpr.mem_usedSymbols.mp hsV
    rcases List.mem_cons.mp hp with rfl | hpRest
    · exact hsp
    · exact hdisj s (EinsumExpr.mem_usedSymbols.mp hsU) ⟨p, hpRest, hsp⟩
  have hU_eq : U = eU.evalWith d hdU hU.out_subset_usedSymbols := eU.eval_eq_evalWith hU hdU
  rw [eV.eval_eq_evalWith hV hdV, eF.eval_eq_evalWith hF hdF]
  refine Tensor.ext (by rfl) fun x y hxy => ?_
  let x₀ : Pos (Iv.map d) := x
  let y₀ : Pos (Iv.map d) := y
  have hxy_eq : x₀ = y₀ := Pos.eq_of_val_eq fun k => hxy k.1 k.2 k.2
  change (∑ xv ∈ Finset.univ.filter (fun xv : GlobalPos eV.usedSymbols d =>
        proj xv Iv hV.out_subset_usedSymbols = x₀), _) =
      ∑ xhat ∈ Finset.univ.filter (fun xhat : GlobalPos eF.usedSymbols d =>
        proj xhat Iv hF.out_subset_usedSymbols = y₀), _
  rw [← hxy_eq]
  -- Step 1: Expand `U` inside the outer sum and distribute multiplication over the inner sum.
  have hstep1 :
      (∑ xv ∈ Finset.univ.filter (fun xv : GlobalPos eV.usedSymbols d =>
          proj xv Iv hV.out_subset_usedSymbols = x₀),
        ∏ i : Fin eV.inputs.length,
          (eV.inputs[i]).2.entry
            (Pos.cast (hdV _ (List.getElem_mem i.2)).symm
              (proj xv (eV.inputs[i]).1 (fun _ hs => eV.mem_usedSymbols_of_getElem i hs)))) =
      ∑ xv ∈ Finset.univ.filter (fun xv : GlobalPos eV.usedSymbols d =>
          proj xv Iv hV.out_subset_usedSymbols = x₀),
        ∑ xu ∈ Finset.univ.filter (fun xu : GlobalPos eU.usedSymbols d =>
            proj xu Iu hU.out_subset_usedSymbols =
              proj xv Iu (fun _ hs => eV.mem_usedSymbols_of_getElem ⟨0, by simp [eV]⟩ hs)),
          (∏ j : Fin innerInputs.length,
            (innerInputs[j]).2.entry
              (Pos.cast (hdU _ (List.getElem_mem j.2)).symm
                (proj xu (innerInputs[j]).1 (fun _ hs => eU.mem_usedSymbols_of_getElem j hs)))) *
          (∏ i : Fin outerRest.length,
            (outerRest[i]).2.entry
              (Pos.cast (hdV _ (List.mem_cons_of_mem _ (List.getElem_mem i.2))).symm
                (proj xv (outerRest[i]).1
                  (fun _ hs => eV.mem_usedSymbols_of_getElem ⟨i.1 + 1, by simp [eV]⟩ hs)))) := by
    refine Finset.sum_congr rfl fun xv _ => ?_
    change ∏ i : Fin (outerRest.length + 1), _ = _
    rw [Fin.prod_univ_succ]
    have hUent :
        U.entry (Pos.cast (hdV _ List.mem_cons_self).symm
          (proj xv Iu (fun _ hs => eV.mem_usedSymbols_of_getElem ⟨0, by simp [eV]⟩ hs))) =
        (eU.evalWith d hdU hU.out_subset_usedSymbols).entry
          (proj xv Iu (fun _ hs => eV.mem_usedSymbols_of_getElem ⟨0, by simp [eV]⟩ hs)) :=
      Tensor.entry_congr hU_eq (fun k _ _ => by
        simp only [Pos.cast_val]
        exact Pos.val_congr _ rfl)
    calc _ * _ = (eU.evalWith d hdU hU.out_subset_usedSymbols).entry
          (proj xv Iu (fun _ hs => eV.mem_usedSymbols_of_getElem ⟨0, by simp [eV]⟩ hs)) * _ :=
        congrArg (· * _) hUent
      _ = _ := by
        rw [EinsumExpr.evalWith_entry, Finset.sum_mul]
        refine Finset.sum_congr rfl fun xu _ => congrArg₂ (· * ·) rfl ?_
        refine Finset.prod_congr rfl fun i _ => ?_
        apply Tensor.entry_congr rfl
        intro k _ _
        simp only [Pos.cast_val, proj_val]
        exact GlobalPos.val_congr xv rfl
  rw [hstep1, Finset.sum_sigma']
  -- Step 2: Biject compatible pairs `(xv, xu)` with global positions `xhat` on `S_U ∪ S_V`.
  let S_pairs := (Finset.univ.filter (fun xv : GlobalPos eV.usedSymbols d =>
      proj xv Iv hV.out_subset_usedSymbols = x₀)).sigma (fun xv =>
    Finset.univ.filter (fun xu : GlobalPos eU.usedSymbols d =>
      proj xu Iu hU.out_subset_usedSymbols =
        proj xv Iu (fun _ hs => eV.mem_usedSymbols_of_getElem ⟨0, by simp [eV]⟩ hs)))
  let S_flat := Finset.univ.filter (fun xhat : GlobalPos eF.usedSymbols d =>
      proj xhat Iv hF.out_subset_usedSymbols = x₀)
  change ∑ p ∈ S_pairs, _ = ∑ xhat ∈ S_flat, _
  refine Finset.sum_bij
    (fun p _ => fun s : eF.usedSymbols =>
      if h : s.1 ∈ eU.usedSymbols then p.2 ⟨s.1, h⟩
      else p.1 ⟨s.1, by
        have hm : s.1 ∈ eU.usedSymbols ∪ eV.usedSymbols := by rw [← hSF]; exact s.2
        rcases Finset.mem_union.mp hm with hU' | hV'
        · exact absurd hU' h
        · exact hV'⟩) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [S_pairs, S_flat, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ,
      true_and] at hp ⊢
    rcases hp with ⟨hxv, hxu⟩
    have hagree : ∀ (s : σ) (hsU : s ∈ eU.usedSymbols) (hsV : s ∈ eV.usedSymbols),
        (p.2 ⟨s, hsU⟩ : ℕ) = (p.1 ⟨s, hsV⟩ : ℕ) := by
      intro s hsU hsV
      have hsIu : s ∈ Iu := hInter s hsU hsV
      have h := (proj_eq_proj_iff p.2 p.1 Iu _ _).mp hxu s hsIu
      exact (GlobalPos.val_congr p.2 rfl).trans (h.trans (GlobalPos.val_congr p.1 rfl))
    apply Pos.eq_of_val_eq
    intro k
    have h1 := congrArg (fun q : Pos (Iv.map d) => (q k : ℕ)) hxv
    simp only [proj_val] at h1 ⊢
    split
    · rename_i hmemU
      have hkI : k.1 < Iv.length := by simpa only [List.length_map] using k.2
      have hmemV : Iv[k.1] ∈ eV.usedSymbols := hV.out_subset_usedSymbols _ (List.getElem_mem hkI)
      exact (hagree _ hmemU hmemV).trans h1
    · exact h1
  · intro p₁ hp₁ p₂ hp₂ h
    simp only [S_pairs, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    have hagree₁ : ∀ (s : σ) (hsU : s ∈ eU.usedSymbols) (hsV : s ∈ eV.usedSymbols),
        (p₁.2 ⟨s, hsU⟩ : ℕ) = (p₁.1 ⟨s, hsV⟩ : ℕ) := fun s hsU hsV =>
      (proj_eq_proj_iff p₁.2 p₁.1 Iu _ _).mp hp₁.2 s (hInter s hsU hsV)
    have hagree₂ : ∀ (s : σ) (hsU : s ∈ eU.usedSymbols) (hsV : s ∈ eV.usedSymbols),
        (p₂.2 ⟨s, hsU⟩ : ℕ) = (p₂.1 ⟨s, hsV⟩ : ℕ) := fun s hsU hsV =>
      (proj_eq_proj_iff p₂.2 p₂.1 Iu _ _).mp hp₂.2 s (hInter s hsU hsV)
    have hfst : p₁.1 = p₂.1 := by
      funext s
      have hsF : s.1 ∈ eF.usedSymbols := hSF.symm ▸ Finset.mem_union_right _ s.2
      have hfun := congrFun h ⟨s.1, hsF⟩
      by_cases hmemU : s.1 ∈ eU.usedSymbols
      · simp only [hmemU, ↓reduceDIte] at hfun
        exact Fin.ext ((hagree₁ s.1 hmemU s.2).symm.trans
          ((congrArg Fin.val hfun).trans (hagree₂ s.1 hmemU s.2)))
      · simp only [hmemU, ↓reduceDIte] at hfun
        exact hfun
    have hsnd : p₁.2 = p₂.2 := by
      funext s
      have hsF : s.1 ∈ eF.usedSymbols := hSF.symm ▸ Finset.mem_union_left _ s.2
      have hfun := congrFun h ⟨s.1, hsF⟩
      simp only [s.2, ↓reduceDIte] at hfun
      exact hfun
    cases p₁; cases p₂
    simp only at hfst hsnd
    subst hfst; subst hsnd; rfl
  · intro xhat hxhat
    simp only [S_flat, Finset.mem_filter, Finset.mem_univ, true_and] at hxhat
    let xv : GlobalPos eV.usedSymbols d := fun s =>
      xhat ⟨s.1, hSF.symm ▸ Finset.mem_union_right _ s.2⟩
    let xu : GlobalPos eU.usedSymbols d := fun s =>
      xhat ⟨s.1, hSF.symm ▸ Finset.mem_union_left _ s.2⟩
    refine ⟨⟨xv, xu⟩, ?_, ?_⟩
    · simp only [S_pairs, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · apply Pos.eq_of_val_eq
        intro k
        have h1 := congrArg (fun q : Pos (Iv.map d) => (q k : ℕ)) hxhat
        simpa only [proj_val, xv] using h1
      · rw [proj_eq_proj_iff]
        intro s _
        rfl
    · funext s
      by_cases hmemU : s.1 ∈ eU.usedSymbols
      · simp only [hmemU, ↓reduceDIte, xu]
      · simp only [hmemU, ↓reduceDIte, xv]
  · intro p hp
    simp only [S_pairs, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hagree : ∀ (s : σ) (hsU : s ∈ eU.usedSymbols) (hsV : s ∈ eV.usedSymbols),
        (p.2 ⟨s, hsU⟩ : ℕ) = (p.1 ⟨s, hsV⟩ : ℕ) := fun s hsU hsV =>
      (proj_eq_proj_iff p.2 p.1 Iu _ _).mp hp.2 s (hInter s hsU hsV)
    symm
    let eIdx : Fin (innerInputs ++ outerRest).length ≃
        Fin innerInputs.length ⊕ Fin outerRest.length :=
      (finCongr (List.length_append)).trans finSumFinEquiv.symm
    rw [Fintype.prod_equiv eIdx _ (fun z => Sum.elim
      (fun j : Fin innerInputs.length =>
        (innerInputs[j]).2.entry
          (Pos.cast (hdU _ (List.getElem_mem j.2)).symm
            (proj p.2 (innerInputs[j]).1 (fun _ hs => eU.mem_usedSymbols_of_getElem j hs))))
      (fun i : Fin outerRest.length =>
        (outerRest[i]).2.entry
          (Pos.cast (hdV _ (List.mem_cons_of_mem _ (List.getElem_mem i.2))).symm
            (proj p.1 (outerRest[i]).1
              (fun _ hs => eV.mem_usedSymbols_of_getElem ⟨i.1 + 1, by simp [eV]⟩ hs)))) z)]
    · exact Fintype.prod_sum_type _
    · intro i
      by_cases hlt : i.1 < innerInputs.length
      · have hsum : eIdx i = Sum.inl ⟨i.1, hlt⟩ := by
          simp only [eIdx, Equiv.trans_apply, finCongr_apply]
          rw [Equiv.symm_apply_eq]
          simp [finSumFinEquiv_apply_left, Fin.ext_iff]
        rw [hsum, Sum.elim_inl]
        have hpair : eF.inputs[i] = innerInputs[(⟨i.1, hlt⟩ : Fin innerInputs.length)] :=
          List.getElem_append_left hlt
        apply Tensor.entry_congr (congrArg Prod.snd hpair)
        intro k hk₁ hk₂
        simp only [Pos.cast_val, proj_val]
        have hI : (eF.inputs[i]).1 = (innerInputs[(⟨i.1, hlt⟩ : Fin innerInputs.length)]).1 :=
          congrArg Prod.fst hpair
        have hkF : k < (eF.inputs[i]).1.length := by
          have := hF.lengths_match _ (List.getElem_mem i.2)
          change (eF.inputs[i]).1.length = (eF.inputs[i]).2.shape.length at this
          omega
        have hkU : k < (innerInputs[(⟨i.1, hlt⟩ : Fin innerInputs.length)]).1.length := by
          have := hU.lengths_match _ (List.getElem_mem hlt)
          change (innerInputs[(⟨i.1, hlt⟩ : Fin innerInputs.length)]).1.length =
            (innerInputs[(⟨i.1, hlt⟩ : Fin innerInputs.length)]).2.shape.length at this
          omega
        have hsym : (eF.inputs[i]).1[k]'hkF =
            (innerInputs[(⟨i.1, hlt⟩ : Fin innerInputs.length)]).1[k]'hkU := by
          simp only [hI]
        have hmemU : (eF.inputs[i]).1[k]'hkF ∈ eU.usedSymbols := by
          rw [hsym]
          exact eU.mem_usedSymbols_of_getElem ⟨i.1, hlt⟩ (List.getElem_mem _)
        simp only [hmemU, ↓reduceDIte]
        exact GlobalPos.val_congr p.2 hsym
      · have hle : innerInputs.length ≤ i.1 := Nat.le_of_not_lt hlt
        have hsub : i.1 - innerInputs.length < outerRest.length := by
          have hi := i.2; simp only [List.length_append] at hi; omega
        have hsum : eIdx i = Sum.inr ⟨i.1 - innerInputs.length, hsub⟩ := by
          simp only [eIdx, Equiv.trans_apply, finCongr_apply]
          rw [Equiv.symm_apply_eq]
          simp only [finSumFinEquiv_apply_right, Fin.natAdd_mk, Fin.ext_iff, Fin.val_cast]
          omega
        rw [hsum, Sum.elim_inr]
        have hpair : eF.inputs[i] =
            outerRest[(⟨i.1 - innerInputs.length, hsub⟩ : Fin outerRest.length)] :=
          List.getElem_append_right hle
        apply Tensor.entry_congr (congrArg Prod.snd hpair)
        intro k hk₁ hk₂
        simp only [Pos.cast_val, proj_val]
        have hI : (eF.inputs[i]).1 =
            (outerRest[(⟨i.1 - innerInputs.length, hsub⟩ : Fin outerRest.length)]).1 :=
          congrArg Prod.fst hpair
        have hkF : k < (eF.inputs[i]).1.length := by
          have := hF.lengths_match _ (List.getElem_mem i.2)
          change (eF.inputs[i]).1.length = (eF.inputs[i]).2.shape.length at this
          omega
        have hkV :
            k < (outerRest[(⟨i.1 - innerInputs.length, hsub⟩ :
              Fin outerRest.length)]).1.length := by
          have := hV.lengths_match _ (List.mem_cons_of_mem _ (List.getElem_mem hsub))
          change (outerRest[(⟨i.1 - innerInputs.length, hsub⟩ : Fin outerRest.length)]).1.length =
            (outerRest[(⟨i.1 - innerInputs.length, hsub⟩ : Fin outerRest.length)]).2.shape.length
            at this
          omega
        have hsym : (eF.inputs[i]).1[k]'hkF =
            (outerRest[(⟨i.1 - innerInputs.length, hsub⟩ : Fin outerRest.length)]).1[k]'hkV := by
          simp only [hI]
        have hmemV : (eF.inputs[i]).1[k]'hkF ∈ eV.usedSymbols := by
          rw [hsym]
          exact eV.mem_usedSymbols_of_getElem ⟨i.1 - innerInputs.length + 1, by simp [eV]; omega⟩
            (List.getElem_mem _)
        by_cases hmemU : (eF.inputs[i]).1[k]'hkF ∈ eU.usedSymbols
        · simp only [hmemU, ↓reduceDIte]
          exact (hagree _ hmemU hmemV).trans (GlobalPos.val_congr p.1 hsym)
        · simp only [hmemU, ↓reduceDIte]
          exact GlobalPos.val_congr p.1 hsym

/-! ### Section 5.2: Associativity (Sharp Repair & Counterexample to Literal Condition) -/

/-- **Theorem (Associativity of `einsum`, sharp form)** (`main.tex:462-470`, `thm:associativity`):
Under the Section 6.1 disjointness conditions
`(σ(I₁) ∪ σ(I₂)) ∩ σ(I₃) ⊆ σ(I₄)` and `σ(I₁) ∩ (σ(I₂) ∪ σ(I₃)) ⊆ σ(I₅)`,
both binary nestings equal the ternary expression `#(I₁, I₂, I₃ → I; T₁, T₂, T₃)`.
(See `associativity_literal_counterexample` below for why the literal condition
`σ(I) = σ(I₄) ∪ σ(I₅)` printed in `main.tex:464` does not suffice.) -/
theorem einsum_assoc {σ R : Type*} [DecidableEq σ] [CommSemiring R]
    (I₁ I₂ I₃ I I₄ I₅ : List σ) (T₁ T₂ T₃ : Tensor R)
    (h₁₂ : (EinsumExpr.mk [(I₁, T₁), (I₂, T₂)] I₄).Valid)
    (hL : (EinsumExpr.mk [(I₄, (EinsumExpr.mk [(I₁, T₁), (I₂, T₂)] I₄).eval h₁₂),
        (I₃, T₃)] I).Valid)
    (h₂₃ : (EinsumExpr.mk [(I₂, T₂), (I₃, T₃)] I₅).Valid)
    (hR : (EinsumExpr.mk [(I₁, T₁),
        (I₅, (EinsumExpr.mk [(I₂, T₂), (I₃, T₃)] I₅).eval h₂₃)] I).Valid)
    (hdisjL : ∀ s, (s ∈ I₁ ∨ s ∈ I₂) → s ∈ I₃ → s ∈ I₄)
    (hdisjR : ∀ s, s ∈ I₁ → (s ∈ I₂ ∨ s ∈ I₃) → s ∈ I₅) :
    let hFlat : (EinsumExpr.mk [(I₁, T₁), (I₂, T₂), (I₃, T₃)] I).Valid :=
      valid_restricted_denest [(I₁, T₁), (I₂, T₂)] [(I₃, T₃)] I₄ I h₁₂ hL
        (by
          intro s hs₁ hs₂
          simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
            exists_eq_left] at hs₁ hs₂
          exact hdisjL s hs₁ hs₂)
    (EinsumExpr.mk [(I₁, T₁), (I₂, T₂), (I₃, T₃)] I).eval hFlat =
      (EinsumExpr.mk [(I₄, (EinsumExpr.mk [(I₁, T₁), (I₂, T₂)] I₄).eval h₁₂),
        (I₃, T₃)] I).eval hL ∧
    (EinsumExpr.mk [(I₁, T₁), (I₂, T₂), (I₃, T₃)] I).eval hFlat =
      (EinsumExpr.mk [(I₁, T₁),
        (I₅, (EinsumExpr.mk [(I₂, T₂), (I₃, T₃)] I₅).eval h₂₃)] I).eval hR := by
  have hdisjL' : ∀ s, (∃ p ∈ [(I₁, T₁), (I₂, T₂)], s ∈ p.1) →
      (∃ q ∈ [(I₃, T₃)], s ∈ q.1) → s ∈ I₄ := by
    intro s hs₁ hs₂
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
      exists_eq_left] at hs₁ hs₂
    exact hdisjL s hs₁ hs₂
  have hdisjR' : ∀ s, (∃ p ∈ [(I₂, T₂), (I₃, T₃)], s ∈ p.1) →
      (∃ q ∈ [(I₁, T₁)], s ∈ q.1) → s ∈ I₅ := by
    intro s hs₁ hs₂
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
      exists_eq_left] at hs₁ hs₂
    exact hdisjR s hs₂ hs₁
  have hFlat : (EinsumExpr.mk [(I₁, T₁), (I₂, T₂), (I₃, T₃)] I).Valid :=
    valid_restricted_denest [(I₁, T₁), (I₂, T₂)] [(I₃, T₃)] I₄ I h₁₂ hL hdisjL'
  constructor
  · exact (restricted_nesting_denesting [(I₁, T₁), (I₂, T₂)] [(I₃, T₃)] I₄ I h₁₂ hL hdisjL').symm
  · let U₂₃ := (EinsumExpr.mk [(I₂, T₂), (I₃, T₃)] I₅).eval h₂₃
    have hRswap : (EinsumExpr.mk [(I₅, U₂₃), (I₁, T₁)] I).Valid := by
      refine EinsumExpr.Valid.of_hasAxisLen (d := (EinsumExpr.mk [(I₁, T₁), (I₅, U₂₃)] I).axisLen)
        ?_ ?_
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact hR.hasAxisLen_axisLen _ (List.mem_cons_of_mem _ List.mem_cons_self)
        · rcases List.mem_cons.mp hp' with rfl | hp''
          · exact hR.hasAxisLen_axisLen _ List.mem_cons_self
          · simp at hp''
      · intro s hs
        obtain ⟨p, hp, hsp⟩ := hR.out_subset s hs
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, hsp⟩
        · rcases List.mem_cons.mp hp' with rfl | hp''
          · exact ⟨_, List.mem_cons_self, hsp⟩
          · simp at hp''
    have hstep_comm : (EinsumExpr.mk [(I₁, T₁), (I₅, U₂₃)] I).eval hR =
        (EinsumExpr.mk [(I₅, U₂₃), (I₁, T₁)] I).eval hRswap :=
      einsum_perm (e₁ := ⟨[(I₁, T₁), (I₅, U₂₃)], I⟩) (e₂ := ⟨[(I₅, U₂₃), (I₁, T₁)], I⟩)
        (List.Perm.swap (I₅, U₂₃) (I₁, T₁) []) rfl hR hRswap
    have hstep_denest := restricted_nesting_denesting [(I₂, T₂), (I₃, T₃)] [(I₁, T₁)] I₅ I
      h₂₃ hRswap hdisjR'
    have hstep_perm :
        (EinsumExpr.mk [(I₁, T₁), (I₂, T₂), (I₃, T₃)] I).eval hFlat =
          (EinsumExpr.mk [(I₂, T₂), (I₃, T₃), (I₁, T₁)] I).eval
            (valid_restricted_denest [(I₂, T₂), (I₃, T₃)] [(I₁, T₁)] I₅ I h₂₃ hRswap hdisjR') := by
      refine einsum_perm
        (e₁ := ⟨[(I₁, T₁), (I₂, T₂), (I₃, T₃)], I⟩)
        (e₂ := ⟨[(I₂, T₂), (I₃, T₃), (I₁, T₁)], I⟩) ?_ rfl hFlat _
      exact (List.Perm.swap (I₂, T₂) (I₁, T₁) [(I₃, T₃)]).trans
        (List.Perm.cons (I₂, T₂) (List.Perm.swap (I₃, T₃) (I₁, T₁) []))
    rw [hstep_comm, hstep_denest]
    exact hstep_perm

private theorem nat_finset_prod_pos {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (h : ∀ i ∈ s, 0 < f i) : 0 < ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha]
    exact Nat.mul_pos (h a (Finset.mem_insert_self a t))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem evalWith_nat_entry_pos_of_witness {σ : Type*} [DecidableEq σ]
    (e : EinsumExpr σ ℕ) (d : σ → ℕ) (hd : HasAxisLen e.inputs d)
    (hout : ∀ s ∈ e.outIdx, s ∈ e.usedSymbols) (x : Pos (e.outIdx.map d))
    (xhat : GlobalPos e.usedSymbols d) (hproj : proj xhat e.outIdx hout = x)
    (hpos : ∀ i : Fin e.inputs.length,
      0 < (e.inputs[i]).2.entry
        (Pos.cast (hd _ (List.getElem_mem i.2)).symm
          (proj xhat (e.inputs[i]).1 (fun _ hs => e.mem_usedSymbols_of_getElem i hs)))) :
    0 < (e.evalWith d hd hout).entry x := by
  rw [EinsumExpr.evalWith_entry]
  have hmem : xhat ∈ Finset.univ.filter (fun y : GlobalPos e.usedSymbols d =>
      proj y e.outIdx hout = x) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hproj
  let g : GlobalPos e.usedSymbols d → ℕ := fun y =>
    ∏ i : Fin e.inputs.length,
      (e.inputs[i]).2.entry
        (Pos.cast (hd _ (List.getElem_mem i.2)).symm
          (proj y (e.inputs[i]).1 (fun _ hs => e.mem_usedSymbols_of_getElem i hs)))
  have hprod : 0 < g xhat := nat_finset_prod_pos Finset.univ _ fun i _ => hpos i
  exact Nat.lt_of_lt_of_le hprod (Finset.single_le_sum (f := g) (fun _ _ => Nat.zero_le _) hmem)

private theorem unitMatrix_nat_entry_of_shape {n : ℕ}
    (x : Pos (Tensor.unitMatrix (R := ℕ) n).shape) :
    (Tensor.unitMatrix (R := ℕ) n).entry x =
      if (x ⟨0, by simp⟩ : ℕ) = (x ⟨1, by simp⟩ : ℕ) then 1 else 0 :=
  Tensor.unitMatrix_entry n x

/-- **Counterexample to the literal hypothesis of Theorem (Associativity of `einsum`)**
(`main.tex:462-470`, `thm:associativity`):
Taking `T₁ = T₂ = T₃ = δ₁` (the `2 × 2` identity matrix over `ℕ`), `I₁ = [0, 1]`, `I₂ = [1, 2]`,
`I₃ = [2, 3]`, `I = [0, 3]`, `I₄ = [0]`, and `I₅ = [3]`, all five expressions are syntactically
valid (with positive axis lengths `2`) and satisfy the literal paper condition
`σ(I) = σ(I₄) ∪ σ(I₅)` (`{0, 3} = {0} ∪ {3}`), yet the flattened ternary expression does not equal
either nested expression (at position `(0, 1)`, the ternary product evaluates to `0`, whereas both
nested expressions evaluate to `1`). -/
theorem associativity_literal_counterexample :
    ∃ (I₁ I₂ I₃ I I₄ I₅ : List ℕ) (T₁ T₂ T₃ : Tensor ℕ)
      (hFlat : (EinsumExpr.mk [(I₁, T₁), (I₂, T₂), (I₃, T₃)] I).Valid)
      (h₁₂ : (EinsumExpr.mk [(I₁, T₁), (I₂, T₂)] I₄).Valid)
      (hL : (EinsumExpr.mk [(I₄, (EinsumExpr.mk [(I₁, T₁), (I₂, T₂)] I₄).eval h₁₂),
          (I₃, T₃)] I).Valid)
      (h₂₃ : (EinsumExpr.mk [(I₂, T₂), (I₃, T₃)] I₅).Valid)
      (hR : (EinsumExpr.mk [(I₁, T₁),
          (I₅, (EinsumExpr.mk [(I₂, T₂), (I₃, T₃)] I₅).eval h₂₃)] I).Valid),
      (∀ d ∈ T₁.shape, 0 < d) ∧ (∀ d ∈ T₂.shape, 0 < d) ∧ (∀ d ∈ T₃.shape, 0 < d) ∧
      I.toFinset = I₄.toFinset ∪ I₅.toFinset ∧
      (EinsumExpr.mk [(I₁, T₁), (I₂, T₂), (I₃, T₃)] I).eval hFlat ≠
        (EinsumExpr.mk [(I₄, (EinsumExpr.mk [(I₁, T₁), (I₂, T₂)] I₄).eval h₁₂),
          (I₃, T₃)] I).eval hL ∧
      (EinsumExpr.mk [(I₁, T₁), (I₂, T₂), (I₃, T₃)] I).eval hFlat ≠
        (EinsumExpr.mk [(I₁, T₁),
          (I₅, (EinsumExpr.mk [(I₂, T₂), (I₃, T₃)] I₅).eval h₂₃)] I).eval hR := by
  let A : Tensor ℕ := Tensor.unitMatrix 2
  let I₁ : List ℕ := [0, 1]
  let I₂ : List ℕ := [1, 2]
  let I₃ : List ℕ := [2, 3]
  let I : List ℕ := [0, 3]
  let I₄ : List ℕ := [0]
  let I₅ : List ℕ := [3]
  let d : ℕ → ℕ := fun _ => 2
  have hdFlat : HasAxisLen [(I₁, A), (I₂, A), (I₃, A)] d := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · rfl
    · rcases List.mem_cons.mp hp with rfl | hp
      · rfl
      · rcases List.mem_cons.mp hp with rfl | hp
        · rfl
        · simp at hp
  have hd₁₂ : HasAxisLen [(I₁, A), (I₂, A)] d := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · rfl
    · rcases List.mem_cons.mp hp with rfl | hp
      · rfl
      · simp at hp
  have hd₂₃ : HasAxisLen [(I₂, A), (I₃, A)] d := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · rfl
    · rcases List.mem_cons.mp hp with rfl | hp
      · rfl
      · simp at hp
  have hFlat : (EinsumExpr.mk [(I₁, A), (I₂, A), (I₃, A)] I).Valid := by
    refine EinsumExpr.Valid.of_hasAxisLen hdFlat fun s hs => ?_
    rcases List.mem_cons.mp hs with rfl | hs
    · exact ⟨(I₁, A), List.mem_cons_self, by simp [I₁]⟩
    · rcases List.mem_cons.mp hs with rfl | hs
      · exact ⟨(I₃, A), by simp, by simp [I₃]⟩
      · simp at hs
  have h₁₂ : (EinsumExpr.mk [(I₁, A), (I₂, A)] I₄).Valid := by
    refine EinsumExpr.Valid.of_hasAxisLen hd₁₂ fun s hs => ?_
    rcases List.mem_cons.mp hs with rfl | hs
    · exact ⟨(I₁, A), List.mem_cons_self, by simp [I₁]⟩
    · simp at hs
  have hU₁₂_shape : ((EinsumExpr.mk [(I₁, A), (I₂, A)] I₄).eval h₁₂).shape = [2] :=
    (EinsumExpr.mk [(I₁, A), (I₂, A)] I₄).eval_shape_of_hasAxisLen h₁₂ hd₁₂
  have hdL : HasAxisLen [(I₄, (EinsumExpr.mk [(I₁, A), (I₂, A)] I₄).eval h₁₂), (I₃, A)] d := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hU₁₂_shape
    · rcases List.mem_cons.mp hp with rfl | hp
      · rfl
      · simp at hp
  have hL : (EinsumExpr.mk [(I₄, (EinsumExpr.mk [(I₁, A), (I₂, A)] I₄).eval h₁₂),
      (I₃, A)] I).Valid := by
    refine EinsumExpr.Valid.of_hasAxisLen hdL fun s hs => ?_
    rcases List.mem_cons.mp hs with rfl | hs
    · exact ⟨_, List.mem_cons_self, by simp [I₄]⟩
    · rcases List.mem_cons.mp hs with rfl | hs
      · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by simp [I₃]⟩
      · simp at hs
  have h₂₃ : (EinsumExpr.mk [(I₂, A), (I₃, A)] I₅).Valid := by
    refine EinsumExpr.Valid.of_hasAxisLen hd₂₃ fun s hs => ?_
    rcases List.mem_cons.mp hs with rfl | hs
    · exact ⟨(I₃, A), List.mem_cons_of_mem _ List.mem_cons_self, by simp [I₃]⟩
    · simp at hs
  have hU₂₃_shape : ((EinsumExpr.mk [(I₂, A), (I₃, A)] I₅).eval h₂₃).shape = [2] :=
    (EinsumExpr.mk [(I₂, A), (I₃, A)] I₅).eval_shape_of_hasAxisLen h₂₃ hd₂₃
  have hdR : HasAxisLen [(I₁, A),
      (I₅, (EinsumExpr.mk [(I₂, A), (I₃, A)] I₅).eval h₂₃)] d := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · rfl
    · rcases List.mem_cons.mp hp with rfl | hp
      · exact hU₂₃_shape
      · simp at hp
  have hR : (EinsumExpr.mk [(I₁, A),
      (I₅, (EinsumExpr.mk [(I₂, A), (I₃, A)] I₅).eval h₂₃)] I).Valid := by
    refine EinsumExpr.Valid.of_hasAxisLen hdR fun s hs => ?_
    rcases List.mem_cons.mp hs with rfl | hs
    · exact ⟨_, List.mem_cons_self, by simp [I₁]⟩
    · rcases List.mem_cons.mp hs with rfl | hs
      · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by simp [I₅]⟩
      · simp at hs
  let pos01 : Pos [2, 2] := fun k =>
    match k with
    | ⟨0, _⟩ => ⟨0, Nat.zero_lt_two⟩
    | ⟨1, _⟩ => ⟨1, Nat.one_lt_two⟩
  have hFlat_shape :
      ((EinsumExpr.mk [(I₁, A), (I₂, A), (I₃, A)] I).eval hFlat).shape = [2, 2] :=
    (EinsumExpr.mk [(I₁, A), (I₂, A), (I₃, A)] I).eval_shape_of_hasAxisLen hFlat hdFlat
  have hFlat_zero :
      ((EinsumExpr.mk [(I₁, A), (I₂, A), (I₃, A)] I).eval hFlat).entry
          (Pos.cast hFlat_shape.symm pos01) = 0 := by
    let eF : EinsumExpr ℕ ℕ := ⟨[(I₁, A), (I₂, A), (I₃, A)], I⟩
    have hF_ent :
        (eF.eval hFlat).entry (Pos.cast hFlat_shape.symm pos01) =
          (eF.evalWith d hdFlat hFlat.out_subset_usedSymbols).entry pos01 :=
      Tensor.entry_congr (eF.eval_eq_evalWith hFlat hdFlat)
        (fun k _ _ => by simp only [Pos.cast_val]; exact Pos.val_congr pos01 rfl)
    change (eF.eval hFlat).entry (Pos.cast hFlat_shape.symm pos01) = 0
    rw [hF_ent]
    rw [EinsumExpr.evalWith_entry]
    refine Finset.sum_eq_zero fun xhat hxhat => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxhat
    have h0m : 0 ∈ eF.usedSymbols := EinsumExpr.mem_usedSymbols.mpr
      ⟨(I₁, A), List.mem_cons_self, by simp [I₁]⟩
    have h1m : 1 ∈ eF.usedSymbols := EinsumExpr.mem_usedSymbols.mpr
      ⟨(I₁, A), List.mem_cons_self, by simp [I₁]⟩
    have h2m : 2 ∈ eF.usedSymbols := EinsumExpr.mem_usedSymbols.mpr
      ⟨(I₂, A), List.mem_cons_of_mem _ List.mem_cons_self, by simp [I₂]⟩
    have h3m : 3 ∈ eF.usedSymbols := EinsumExpr.mem_usedSymbols.mpr
      ⟨(I₃, A), by simp [eF], by simp [I₃]⟩
    have h0 : (xhat ⟨0, h0m⟩ : ℕ) = 0 := by
      have h := congrArg (fun p : Pos [2, 2] => (p ⟨0, Nat.zero_lt_two⟩ : ℕ)) hxhat
      exact (GlobalPos.val_congr xhat rfl).trans h
    have h3 : (xhat ⟨3, h3m⟩ : ℕ) = 1 := by
      have h := congrArg (fun p : Pos [2, 2] => (p ⟨1, Nat.one_lt_two⟩ : ℕ)) hxhat
      exact (GlobalPos.val_congr xhat rfl).trans h
    change ∏ i : Fin 3, _ = 0
    rw [Fin.prod_univ_three]
    change (Tensor.unitMatrix (R := ℕ) 2).entry _ *
        (Tensor.unitMatrix (R := ℕ) 2).entry _ *
        (Tensor.unitMatrix (R := ℕ) 2).entry _ = 0
    rw [unitMatrix_nat_entry_of_shape, unitMatrix_nat_entry_of_shape, unitMatrix_nat_entry_of_shape]
    simp only [Pos.cast_val, proj_val]
    change (if (xhat ⟨0, h0m⟩ : ℕ) = (xhat ⟨1, h1m⟩ : ℕ) then 1 else 0) *
        (if (xhat ⟨1, h1m⟩ : ℕ) = (xhat ⟨2, h2m⟩ : ℕ) then 1 else 0) *
        (if (xhat ⟨2, h2m⟩ : ℕ) = (xhat ⟨3, h3m⟩ : ℕ) then 1 else 0) = 0
    by_cases h01 : (xhat ⟨0, h0m⟩ : ℕ) = (xhat ⟨1, h1m⟩ : ℕ)
    · by_cases h12 : (xhat ⟨1, h1m⟩ : ℕ) = (xhat ⟨2, h2m⟩ : ℕ)
      · have h23 : (xhat ⟨2, h2m⟩ : ℕ) ≠ (xhat ⟨3, h3m⟩ : ℕ) := by omega
        simp [h01, h12, h23]
      · simp [h12]
    · simp [h01]
  refine ⟨I₁, I₂, I₃, I, I₄, I₅, A, A, A, hFlat, h₁₂, hL, h₂₃, hR,
    by decide, by decide, by decide, by decide, ?_, ?_⟩
  · -- Compare entries at `(0, 1)`: flattened gives `0`, left-nested gives `≥ 1`.
    intro heq
    let eL : EinsumExpr ℕ ℕ :=
      ⟨[(I₄, (EinsumExpr.mk [(I₁, A), (I₂, A)] I₄).eval h₁₂), (I₃, A)], I⟩
    have hL_shape : (eL.eval hL).shape = [2, 2] := eL.eval_shape_of_hasAxisLen hL hdL
    have hval_eq :
        ((EinsumExpr.mk [(I₁, A), (I₂, A), (I₃, A)] I).eval hFlat).entry
            (Pos.cast hFlat_shape.symm pos01) =
          (eL.eval hL).entry (Pos.cast hL_shape.symm pos01) :=
      Tensor.entry_congr heq (fun k _ _ => by simp only [Pos.cast_val])
    have hL_pos : 0 < (eL.eval hL).entry (Pos.cast hL_shape.symm pos01) := by
      have hL_ent : (eL.eval hL).entry (Pos.cast hL_shape.symm pos01) =
          (eL.evalWith d hdL hL.out_subset_usedSymbols).entry pos01 :=
        Tensor.entry_congr (eL.eval_eq_evalWith hL hdL)
          (fun k _ _ => by simp only [Pos.cast_val]; exact Pos.val_congr pos01 rfl)
      rw [hL_ent]
      let xv0 : GlobalPos eL.usedSymbols d := fun s =>
        if s.1 = 0 then ⟨0, Nat.zero_lt_two⟩ else ⟨1, Nat.one_lt_two⟩
      refine evalWith_nat_entry_pos_of_witness eL d hdL hL.out_subset_usedSymbols pos01 xv0 ?_ ?_
      · apply Pos.eq_of_val_eq
        intro k
        fin_cases k <;> rfl
      · intro i
        fin_cases i
        · let e₁₂ : EinsumExpr ℕ ℕ := ⟨[(I₁, A), (I₂, A)], I₄⟩
          let x₀ : Pos [2] :=
            proj xv0 I₄ (fun _ hs => eL.mem_usedSymbols_of_getElem ⟨0, by simp [eL]⟩ hs)
          change 0 < (e₁₂.eval h₁₂).entry (Pos.cast hU₁₂_shape.symm x₀)
          have h12_ent : (e₁₂.eval h₁₂).entry (Pos.cast hU₁₂_shape.symm x₀) =
              (e₁₂.evalWith d hd₁₂ h₁₂.out_subset_usedSymbols).entry x₀ :=
            Tensor.entry_congr (e₁₂.eval_eq_evalWith h₁₂ hd₁₂)
              (fun k _ _ => by simp only [Pos.cast_val]; exact Pos.val_congr x₀ rfl)
          rw [h12_ent]
          let xu0 : GlobalPos e₁₂.usedSymbols d := fun _ => ⟨0, Nat.zero_lt_two⟩
          refine evalWith_nat_entry_pos_of_witness e₁₂ d hd₁₂ h₁₂.out_subset_usedSymbols x₀
            xu0 ?_ ?_
          · apply Pos.eq_of_val_eq
            intro k
            fin_cases k
            rfl
          · intro j
            fin_cases j
            · change 0 < (Tensor.unitMatrix (R := ℕ) 2).entry _
              rw [unitMatrix_nat_entry_of_shape]
              simp only [Pos.cast_val, proj_val, xu0, ↓reduceIte]
              exact Nat.zero_lt_one
            · change 0 < (Tensor.unitMatrix (R := ℕ) 2).entry _
              rw [unitMatrix_nat_entry_of_shape]
              simp only [Pos.cast_val, proj_val, xu0, ↓reduceIte]
              exact Nat.zero_lt_one
        · change 0 < (Tensor.unitMatrix (R := ℕ) 2).entry _
          rw [unitMatrix_nat_entry_of_shape]
          simp only [Pos.cast_val, proj_val, xv0]
          exact Nat.zero_lt_one
    omega
  · -- Compare entries at `(0, 1)`: flattened gives `0`, right-nested gives `≥ 1`.
    intro heq
    let eR : EinsumExpr ℕ ℕ :=
      ⟨[(I₁, A), (I₅, (EinsumExpr.mk [(I₂, A), (I₃, A)] I₅).eval h₂₃)], I⟩
    have hR_shape : (eR.eval hR).shape = [2, 2] := eR.eval_shape_of_hasAxisLen hR hdR
    have hval_eq :
        ((EinsumExpr.mk [(I₁, A), (I₂, A), (I₃, A)] I).eval hFlat).entry
            (Pos.cast hFlat_shape.symm pos01) =
          (eR.eval hR).entry (Pos.cast hR_shape.symm pos01) :=
      Tensor.entry_congr heq (fun k _ _ => by simp only [Pos.cast_val])
    have hR_pos : 0 < (eR.eval hR).entry (Pos.cast hR_shape.symm pos01) := by
      have hR_ent : (eR.eval hR).entry (Pos.cast hR_shape.symm pos01) =
          (eR.evalWith d hdR hR.out_subset_usedSymbols).entry pos01 :=
        Tensor.entry_congr (eR.eval_eq_evalWith hR hdR)
          (fun k _ _ => by simp only [Pos.cast_val]; exact Pos.val_congr pos01 rfl)
      rw [hR_ent]
      let xv0 : GlobalPos eR.usedSymbols d := fun s =>
        if s.1 = 3 then ⟨1, Nat.one_lt_two⟩ else ⟨0, Nat.zero_lt_two⟩
      refine evalWith_nat_entry_pos_of_witness eR d hdR hR.out_subset_usedSymbols pos01 xv0 ?_ ?_
      · apply Pos.eq_of_val_eq
        intro k
        fin_cases k <;> rfl
      · intro i
        fin_cases i
        · change 0 < (Tensor.unitMatrix (R := ℕ) 2).entry _
          rw [unitMatrix_nat_entry_of_shape]
          simp only [Pos.cast_val, proj_val, xv0]
          exact Nat.zero_lt_one
        · let e₂₃ : EinsumExpr ℕ ℕ := ⟨[(I₂, A), (I₃, A)], I₅⟩
          let x₀ : Pos [2] :=
            proj xv0 I₅ (fun _ hs => eR.mem_usedSymbols_of_getElem ⟨1, by simp [eR]⟩ hs)
          change 0 < (e₂₃.eval h₂₃).entry (Pos.cast hU₂₃_shape.symm x₀)
          have h23_ent : (e₂₃.eval h₂₃).entry (Pos.cast hU₂₃_shape.symm x₀) =
              (e₂₃.evalWith d hd₂₃ h₂₃.out_subset_usedSymbols).entry x₀ :=
            Tensor.entry_congr (e₂₃.eval_eq_evalWith h₂₃ hd₂₃)
              (fun k _ _ => by simp only [Pos.cast_val]; exact Pos.val_congr x₀ rfl)
          rw [h23_ent]
          let xu0 : GlobalPos e₂₃.usedSymbols d := fun _ => ⟨1, Nat.one_lt_two⟩
          refine evalWith_nat_entry_pos_of_witness e₂₃ d hd₂₃ h₂₃.out_subset_usedSymbols x₀
            xu0 ?_ ?_
          · apply Pos.eq_of_val_eq
            intro k
            fin_cases k
            rfl
          · intro j
            fin_cases j
            · change 0 < (Tensor.unitMatrix (R := ℕ) 2).entry _
              rw [unitMatrix_nat_entry_of_shape]
              simp only [Pos.cast_val, proj_val, xu0, ↓reduceIte]
              exact Nat.zero_lt_one
            · change 0 < (Tensor.unitMatrix (R := ℕ) 2).entry _
              rw [unitMatrix_nat_entry_of_shape]
              simp only [Pos.cast_val, proj_val, xu0, ↓reduceIte]
              exact Nat.zero_lt_one
    omega

end Papers.arxiv_2509_20020
