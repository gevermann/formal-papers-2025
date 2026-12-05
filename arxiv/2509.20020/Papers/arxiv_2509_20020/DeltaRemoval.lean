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
public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2509_20020.Defs
public import Papers.arxiv_2509_20020.Nesting
public import Papers.arxiv_2509_20020.Simplification

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases

/-!
# Delta Removal and Concrete Intended-Domain Witnesses

This module formalizes Corollary (Delta removal) (`main.tex:897-904`) of Maurice Wenig,
Paul G. Rump, Mark Blacher, and Joachim Giesen, *"The Syntax and Semantics of einsum"*
(`arXiv:2509.20020`), together with concrete intended-domain verification theorems matching
Table 1 and Figure 1 of the paper:

- **Corollary (Delta removal)** (`main.tex:897-904`): `DeltaOperand`, `ConstOperand`, and
  `delta_const_removal`, removing arbitrary delta tensors and constant tensors simultaneously
  while leaving a single scalar (omitted when `1`) and exactly one all-ones vector per surviving
  index symbol not appearing elsewhere.
- **Concrete witnesses**: matrix multiplication (`matrix_mul_eq_einsum`, Table 1 row 1),
  matrix transposition (`matrix_transpose_eq_einsum`, Table 1 row 2), and the Figure 1
  nine-vector denesting example (`figure1_denesting_example`, `main.tex:685-696`).
-/

public section

namespace Papers.arxiv_2509_20020

private theorem eval_congr_eq'' {σ R : Type*} [DecidableEq σ] [CommSemiring R]
    {e₁ e₂ : EinsumExpr σ R} (heq : e₁ = e₂) (h₁ : e₁.Valid) (h₂ : e₂.Valid) :
    e₁.eval h₁ = e₂.eval h₂ := by
  subst heq
  rfl

/-! ### Corollary (Delta Removal, `main.tex:897-904`) -/

/-- Specification of a delta-tensor operand `((Jp ++ Jq), δ_o)` in an `einsum` expression. -/
public structure DeltaOperand (σ : Type*) where
  /-- First half `Jp` of the delta tensor's index string. -/
  leftIdx : List σ
  /-- Second half `Jq` of the delta tensor's index string. -/
  rightIdx : List σ
  /-- Axis lengths `[d₁, ..., dₒ]` of each half. -/
  dims : List ℕ
  /-- Length of `leftIdx` matches `dims.length`. -/
  left_len : leftIdx.length = dims.length
  /-- Length of `rightIdx` matches `dims.length`. -/
  right_len : rightIdx.length = dims.length

/-- Convert a `DeltaOperand` into an `(index string, delta tensor)` input pair. -/
@[expose] public def DeltaOperand.toInput {σ R : Type*} [Zero R] [One R]
    (op : DeltaOperand σ) : List σ × Tensor R :=
  (op.leftIdx ++ op.rightIdx, Tensor.delta op.dims)

/-- Specification of a constant-tensor operand `(I, const shape c)` in an `einsum` expression. -/
public structure ConstOperand (σ R : Type*) where
  /-- Index string of the constant tensor. -/
  idx : List σ
  /-- Shape of the constant tensor. -/
  shape : List ℕ
  /-- Constant entry value `c ∈ R`. -/
  val : R

/-- Convert a `ConstOperand` into an `(index string, constant tensor)` input pair. -/
@[expose] public def ConstOperand.toInput {σ R : Type*}
    (op : ConstOperand σ R) : List σ × Tensor R :=
  (op.idx, Tensor.const op.shape op.val)

private def deltaPairedRel {σ : Type*} (deltas : List (DeltaOperand σ)) : σ → σ → Prop :=
  fun a b =>
    ∃ op ∈ deltas, ∃ k : Fin op.dims.length,
      a = op.leftIdx[k.cast op.left_len.symm] ∧ b = op.rightIdx[k.cast op.right_len.symm]

private theorem delta_entry_eq {σ R : Type*} [DecidableEq σ] [CommSemiring R]
    (rest : List (List σ × Tensor R))
    (deltas : List (DeltaOperand σ))
    (consts : List (ConstOperand σ R))
    (outIdx : List σ)
    (he : (EinsumExpr.mk (rest ++ deltas.map DeltaOperand.toInput ++
        consts.map ConstOperand.toInput) outIdx).Valid)
    (xhat : GlobalPos
      (EinsumExpr.mk (rest ++ deltas.map DeltaOperand.toInput ++
        consts.map ConstOperand.toInput) outIdx).usedSymbols
      (EinsumExpr.mk (rest ++ deltas.map DeltaOperand.toInput ++
        consts.map ConstOperand.toInput) outIdx).axisLen)
    (hlen_d : (deltas.map (DeltaOperand.toInput (R := R))).length = deltas.length)
    (j : Fin deltas.length)
    {P : Prop} [Decidable P]
    (hP : P ↔ ∀ k : Fin (deltas[j]).dims.length,
        (xhat ⟨(deltas[j]).leftIdx[k.cast (deltas[j]).left_len.symm],
          EinsumExpr.mem_usedSymbols.mpr
            ⟨(deltas[j]).toInput, List.mem_append_left _ (List.mem_append_right _
              (List.mem_map_of_mem (List.getElem_mem j.2))),
              List.mem_append_left _ (List.getElem_mem _)⟩⟩ : ℕ) =
        (xhat ⟨(deltas[j]).rightIdx[k.cast (deltas[j]).right_len.symm],
          EinsumExpr.mem_usedSymbols.mpr
            ⟨(deltas[j]).toInput, List.mem_append_left _ (List.mem_append_right _
              (List.mem_map_of_mem (List.getElem_mem j.2))),
              List.mem_append_right _ (List.getElem_mem _)⟩⟩ : ℕ)) :
    ((deltas.map DeltaOperand.toInput)[j.cast hlen_d.symm]).2.entry
      (Pos.cast (he.hasAxisLen_axisLen _
        (List.mem_append_left _ (List.mem_append_right _
          (List.getElem_mem (j.cast hlen_d.symm).2)))).symm
        (proj xhat ((deltas.map DeltaOperand.toInput)[j.cast hlen_d.symm]).1
          (fun _ hs => EinsumExpr.mem_usedSymbols.mpr
            ⟨_, List.mem_append_left _ (List.mem_append_right _
              (List.getElem_mem (j.cast hlen_d.symm).2)), hs⟩))) =
    if P then (1 : R) else 0 := by
  let op := deltas[j]
  have hget : (deltas.map DeltaOperand.toInput)[j.cast hlen_d.symm] = op.toInput :=
    List.getElem_map ..
  have hT : ((deltas.map DeltaOperand.toInput)[j.cast hlen_d.symm]).2 =
      Tensor.delta (R := R) op.dims := congrArg Prod.snd hget
  have hI : ((deltas.map DeltaOperand.toInput)[j.cast hlen_d.symm]).1 =
      op.leftIdx ++ op.rightIdx := congrArg Prod.fst hget
  let pj : Pos (Tensor.delta (R := R) op.dims).shape :=
    Pos.cast (congrArg Tensor.shape hT)
      (Pos.cast (he.hasAxisLen_axisLen _
        (List.mem_append_left _ (List.mem_append_right _
          (List.getElem_mem (j.cast hlen_d.symm).2)))).symm
        (proj xhat ((deltas.map DeltaOperand.toInput)[j.cast hlen_d.symm]).1
          (fun _ hs => EinsumExpr.mem_usedSymbols.mpr
            ⟨_, List.mem_append_left _ (List.mem_append_right _
              (List.getElem_mem (j.cast hlen_d.symm).2)), hs⟩)))
  have hent :
      ((deltas.map DeltaOperand.toInput)[j.cast hlen_d.symm]).2.entry
        (Pos.cast (he.hasAxisLen_axisLen _
          (List.mem_append_left _ (List.mem_append_right _
            (List.getElem_mem (j.cast hlen_d.symm).2)))).symm
          (proj xhat ((deltas.map DeltaOperand.toInput)[j.cast hlen_d.symm]).1
            (fun _ hs => EinsumExpr.mem_usedSymbols.mpr
              ⟨_, List.mem_append_left _ (List.mem_append_right _
                (List.getElem_mem (j.cast hlen_d.symm).2)), hs⟩))) =
      (Tensor.delta (R := R) op.dims).entry pj :=
    Tensor.entry_congr hT fun _ _ _ => by simp only [pj, Pos.cast_val]
  let pj' : Pos (op.dims ++ op.dims) := pj
  rw [hent]
  change (Tensor.delta (R := R) op.dims).entry pj' = _
  rw [Tensor.delta_entry]
  have hsym1 : ∀ k : Fin op.dims.length,
      ((deltas.map DeltaOperand.toInput)[j.cast hlen_d.symm]).1[k.1]'(by
        rw [hI, List.length_append, op.left_len, op.right_len]; omega) =
      op.leftIdx[k.cast op.left_len.symm] := fun k => by
    simp only [hI]
    exact List.getElem_append_left (op.left_len.symm ▸ k.2)
  have hsym2 : ∀ k : Fin op.dims.length,
      ((deltas.map DeltaOperand.toInput)[j.cast hlen_d.symm]).1[op.dims.length + k.1]'(by
        rw [hI, List.length_append, op.left_len, op.right_len]; omega) =
      op.rightIdx[k.cast op.right_len.symm] := fun k => by
    simp only [hI]
    rw [List.getElem_append_right (by rw [op.left_len]; omega)]
    have hidx : (⟨op.dims.length + k.1 - op.leftIdx.length, by
        rw [op.left_len, op.right_len]; omega⟩ : Fin op.rightIdx.length) =
        k.cast op.right_len.symm :=
      Fin.ext (by simp only [Fin.val_cast, op.left_len]; omega)
    exact congrArg (fun m : Fin op.rightIdx.length => op.rightIdx[m]) hidx
  have hiff : Pos.fstHalf (s₁ := op.dims) (s₂ := op.dims) pj' =
      Pos.sndHalf (s₁ := op.dims) (s₂ := op.dims) pj' ↔
      ∀ k : Fin op.dims.length,
        (xhat ⟨op.leftIdx[k.cast op.left_len.symm],
          EinsumExpr.mem_usedSymbols.mpr
            ⟨op.toInput, List.mem_append_left _ (List.mem_append_right _
              (List.mem_map_of_mem (List.getElem_mem j.2))),
              List.mem_append_left _ (List.getElem_mem _)⟩⟩ : ℕ) =
        (xhat ⟨op.rightIdx[k.cast op.right_len.symm],
          EinsumExpr.mem_usedSymbols.mpr
            ⟨op.toInput, List.mem_append_left _ (List.mem_append_right _
              (List.mem_map_of_mem (List.getElem_mem j.2))),
              List.mem_append_right _ (List.getElem_mem _)⟩⟩ : ℕ) := by
    constructor
    · intro h k
      have hk := congrArg (fun p : Pos op.dims => (p k : ℕ)) h
      simp only [pj', pj] at hk
      exact (GlobalPos.val_congr xhat (hsym1 k).symm).trans
        (hk.trans (GlobalPos.val_congr xhat (hsym2 k)))
    · intro h
      apply Pos.eq_of_val_eq
      intro k
      simp only [pj', pj]
      exact (GlobalPos.val_congr xhat (hsym1 k)).trans
        ((h k).trans (GlobalPos.val_congr xhat (hsym2 k).symm))
  split_ifs with h₁ h₂ h₃
  · rfl
  · exact absurd (hP.mpr (hiff.mp h₁)) h₂
  · exact absurd (hiff.mpr (hP.mp h₃)) h₁
  · rfl

private theorem delta_prod_split {σ R : Type*} [DecidableEq σ] [CommSemiring R]
    (rest : List (List σ × Tensor R))
    (deltas : List (DeltaOperand σ))
    (consts : List (ConstOperand σ R))
    (outIdx : List σ)
    (he : (EinsumExpr.mk (rest ++ deltas.map DeltaOperand.toInput ++
        consts.map ConstOperand.toInput) outIdx).Valid)
    (xhat : GlobalPos
      (EinsumExpr.mk (rest ++ deltas.map DeltaOperand.toInput ++
        consts.map ConstOperand.toInput) outIdx).usedSymbols
      (EinsumExpr.mk (rest ++ deltas.map DeltaOperand.toInput ++
        consts.map ConstOperand.toInput) outIdx).axisLen)
    [Decidable (∀ (s t : (EinsumExpr.mk (rest ++ deltas.map DeltaOperand.toInput ++
        consts.map ConstOperand.toInput) outIdx).usedSymbols),
      Relation.EqvGen (deltaPairedRel deltas) s.1 t.1 → (xhat s : ℕ) = (xhat t : ℕ))] :
    let e : EinsumExpr σ R :=
      ⟨rest ++ deltas.map DeltaOperand.toInput ++ consts.map ConstOperand.toInput, outIdx⟩
    (∏ i : Fin e.inputs.length,
      (e.inputs[i]).2.entry
        (Pos.cast (he.hasAxisLen_axisLen _ (List.getElem_mem i.2)).symm
          (proj xhat (e.inputs[i]).1 (fun _ hs => e.mem_usedSymbols_of_getElem i hs)))) =
    (∏ j : Fin rest.length,
      (rest[j]).2.entry
        (Pos.cast (he.hasAxisLen_axisLen _
          (List.mem_append_left _ (List.mem_append_left _ (List.getElem_mem j.2)))).symm
          (proj xhat (rest[j]).1
            (fun _ hs => EinsumExpr.mem_usedSymbols.mpr
              ⟨rest[j], List.mem_append_left _
                (List.mem_append_left _ (List.getElem_mem j.2)), hs⟩)))) *
    (if ∀ (s t : e.usedSymbols), Relation.EqvGen (deltaPairedRel deltas) s.1 t.1 →
        (xhat s : ℕ) = (xhat t : ℕ)
      then (1 : R) else 0) * (consts.map ConstOperand.val).prod := by
  classical
  dsimp only
  let e : EinsumExpr σ R :=
    ⟨rest ++ deltas.map DeltaOperand.toInput ++ consts.map ConstOperand.toInput, outIdx⟩
  let δEqv := Relation.EqvGen (deltaPairedRel deltas)
  let c : R := (consts.map ConstOperand.val).prod
  let eIdx1 : Fin e.inputs.length ≃
      Fin (rest ++ deltas.map DeltaOperand.toInput).length ⊕
        Fin (consts.map ConstOperand.toInput).length :=
    (finCongr List.length_append).trans finSumFinEquiv.symm
  rw [Fintype.prod_equiv eIdx1 _ (fun z => Sum.elim
    (fun i : Fin (rest ++ deltas.map DeltaOperand.toInput).length =>
      ((rest ++ deltas.map DeltaOperand.toInput)[i]).2.entry
        (Pos.cast (he.hasAxisLen_axisLen _ (List.mem_append_left _ (List.getElem_mem i.2))).symm
          (proj xhat ((rest ++ deltas.map DeltaOperand.toInput)[i]).1
            (fun _ hs => EinsumExpr.mem_usedSymbols.mpr
              ⟨_, List.mem_append_left _ (List.getElem_mem i.2), hs⟩))))
    (fun j : Fin (consts.map ConstOperand.toInput).length =>
      ((consts.map ConstOperand.toInput)[j]).2.entry
        (Pos.cast (he.hasAxisLen_axisLen _
          (List.mem_append_right _ (List.getElem_mem j.2))).symm
          (proj xhat ((consts.map ConstOperand.toInput)[j]).1
            (fun _ hs => EinsumExpr.mem_usedSymbols.mpr
              ⟨_, List.mem_append_right _ (List.getElem_mem j.2), hs⟩)))) z)]
  · rw [Fintype.prod_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have hconsts :
        (∏ j : Fin (consts.map ConstOperand.toInput).length,
          ((consts.map ConstOperand.toInput)[j]).2.entry
            (Pos.cast (he.hasAxisLen_axisLen _
              (List.mem_append_right _ (List.getElem_mem j.2))).symm
              (proj xhat ((consts.map ConstOperand.toInput)[j]).1
                (fun _ hs => EinsumExpr.mem_usedSymbols.mpr
                  ⟨_, List.mem_append_right _ (List.getElem_mem j.2), hs⟩)))) = c := by
      have hlen_c : (consts.map ConstOperand.toInput).length = consts.length := List.length_map ..
      have h1c : (∏ j : Fin (consts.map ConstOperand.toInput).length,
          ((consts.map ConstOperand.toInput)[j]).2.entry
            (Pos.cast (he.hasAxisLen_axisLen _
              (List.mem_append_right _ (List.getElem_mem j.2))).symm
              (proj xhat ((consts.map ConstOperand.toInput)[j]).1
                (fun _ hs => EinsumExpr.mem_usedSymbols.mpr
                  ⟨_, List.mem_append_right _ (List.getElem_mem j.2), hs⟩)))) =
          ∏ j : Fin consts.length, (consts[j]).val := by
        refine Fintype.prod_equiv (finCongr hlen_c) _ _ fun j => ?_
        have hget : (consts.map ConstOperand.toInput)[j] =
            (consts[j.cast hlen_c]).toInput := List.getElem_map ..
        have hT : ((consts.map ConstOperand.toInput)[j]).2 =
            Tensor.const (consts[j.cast hlen_c]).shape
              (consts[j.cast hlen_c]).val := congrArg Prod.snd hget
        have hent :
            ((consts.map ConstOperand.toInput)[j]).2.entry
              (Pos.cast (he.hasAxisLen_axisLen _
                (List.mem_append_right _ (List.getElem_mem j.2))).symm
                (proj xhat ((consts.map ConstOperand.toInput)[j]).1
                  (fun _ hs => EinsumExpr.mem_usedSymbols.mpr
                    ⟨_, List.mem_append_right _ (List.getElem_mem j.2), hs⟩))) =
            (Tensor.const (consts[j.cast hlen_c]).shape
              (consts[j.cast hlen_c]).val).entry
              (Pos.cast (congrArg Tensor.shape hT)
                (Pos.cast (he.hasAxisLen_axisLen _
                  (List.mem_append_right _ (List.getElem_mem j.2))).symm
                  (proj xhat ((consts.map ConstOperand.toInput)[j]).1
                    (fun _ hs => EinsumExpr.mem_usedSymbols.mpr
                      ⟨_, List.mem_append_right _ (List.getElem_mem j.2), hs⟩)))) :=
          Tensor.entry_congr hT fun _ _ _ => by simp only [Pos.cast_val]
        exact hent.trans rfl
      rw [h1c]
      change _ = (consts.map ConstOperand.val).prod
      rw [← List.prod_ofFn]
      congr 1
      apply List.ext_getElem
      · simp
      · intro k _ _
        simp
    let eIdx2 : Fin (rest ++ deltas.map DeltaOperand.toInput).length ≃
        Fin rest.length ⊕ Fin (deltas.map DeltaOperand.toInput).length :=
      (finCongr List.length_append).trans finSumFinEquiv.symm
    rw [Fintype.prod_equiv eIdx2 _ (fun z => Sum.elim
      (fun j : Fin rest.length =>
        (rest[j]).2.entry
          (Pos.cast (he.hasAxisLen_axisLen _
            (List.mem_append_left _ (List.mem_append_left _ (List.getElem_mem j.2)))).symm
            (proj xhat (rest[j]).1
              (fun _ hs => EinsumExpr.mem_usedSymbols.mpr
                ⟨rest[j], List.mem_append_left _
                  (List.mem_append_left _ (List.getElem_mem j.2)), hs⟩))))
      (fun j : Fin (deltas.map DeltaOperand.toInput).length =>
        ((deltas.map DeltaOperand.toInput)[j]).2.entry
          (Pos.cast (he.hasAxisLen_axisLen _
            (List.mem_append_left _ (List.mem_append_right _ (List.getElem_mem j.2)))).symm
            (proj xhat ((deltas.map DeltaOperand.toInput)[j]).1
              (fun _ hs => EinsumExpr.mem_usedSymbols.mpr
                ⟨_, List.mem_append_left _ (List.mem_append_right _ (List.getElem_mem j.2)),
                  hs⟩)))) z)]
    · rw [Fintype.prod_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [hconsts]
      congr 1
      congr 1
      have hlen_d : (deltas.map (DeltaOperand.toInput (R := R))).length = deltas.length :=
        List.length_map ..
      rw [Fintype.prod_equiv (finCongr hlen_d) _ (fun j : Fin deltas.length =>
        if ∀ k : Fin (deltas[j]).dims.length,
            (xhat ⟨(deltas[j]).leftIdx[k.cast (deltas[j]).left_len.symm],
              EinsumExpr.mem_usedSymbols.mpr
                ⟨(deltas[j]).toInput, List.mem_append_left _ (List.mem_append_right _
                  (List.mem_map_of_mem (List.getElem_mem j.2))),
                  List.mem_append_left _ (List.getElem_mem _)⟩⟩ : ℕ) =
            (xhat ⟨(deltas[j]).rightIdx[k.cast (deltas[j]).right_len.symm],
              EinsumExpr.mem_usedSymbols.mpr
                ⟨(deltas[j]).toInput, List.mem_append_left _ (List.mem_append_right _
                  (List.mem_map_of_mem (List.getElem_mem j.2))),
                  List.mem_append_right _ (List.getElem_mem _)⟩⟩ : ℕ)
        then (1 : R) else 0) (fun j => by
        dsimp only [finCongr_apply]
        exact delta_entry_eq rest deltas consts outIdx he xhat hlen_d (j.cast hlen_d) Iff.rfl)]
      split_ifs with hconst
      · refine Finset.prod_eq_one fun j _ => ?_
        split_ifs with hall
        · rfl
        · exfalso
          exact hall fun k => hconst _ _
            (Relation.EqvGen.rel _ _ ⟨deltas[j], List.getElem_mem j.2, k, rfl, rfl⟩)
      · have hex_bad : ∃ j : Fin deltas.length, ¬ ∀ k : Fin (deltas[j]).dims.length,
            (xhat ⟨(deltas[j]).leftIdx[k.cast (deltas[j]).left_len.symm],
              EinsumExpr.mem_usedSymbols.mpr
                ⟨(deltas[j]).toInput, List.mem_append_left _ (List.mem_append_right _
                  (List.mem_map_of_mem (List.getElem_mem j.2))),
                  List.mem_append_left _ (List.getElem_mem _)⟩⟩ : ℕ) =
            (xhat ⟨(deltas[j]).rightIdx[k.cast (deltas[j]).right_len.symm],
              EinsumExpr.mem_usedSymbols.mpr
                ⟨(deltas[j]).toInput, List.mem_append_left _ (List.mem_append_right _
                  (List.mem_map_of_mem (List.getElem_mem j.2))),
                  List.mem_append_right _ (List.getElem_mem _)⟩⟩ : ℕ) := by
          by_contra hall_j
          push Not at hall_j
          apply hconst
          intro s t heqv
          have hstep : ∀ a b, δEqv a b →
              ∀ (ha : a ∈ e.usedSymbols) (hb : b ∈ e.usedSymbols),
                (xhat ⟨a, ha⟩ : ℕ) = (xhat ⟨b, hb⟩ : ℕ) := by
            intro a b h
            induction h with
            | rel x y hxy =>
              intro hx hy
              obtain ⟨op, hop, k, rfl, rfl⟩ := hxy
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hop
              exact (GlobalPos.val_congr xhat rfl).trans
                ((hall_j ⟨j, hj⟩ k).trans (GlobalPos.val_congr xhat rfl))
            | refl _ => intro _ _; rfl
            | symm _ _ _ ih => intro hx hy; exact (ih hy hx).symm
            | trans x y z h₁ h₂ ih₁ ih₂ =>
              intro hx hz
              have hy : y ∈ e.usedSymbols := by
                have hgen_mem : ∀ u v, δEqv u v →
                    (u ∈ e.usedSymbols ↔ v ∈ e.usedSymbols) := by
                  intro u v h'
                  induction h' with
                  | rel p q hpq =>
                    obtain ⟨op, hop, k, rfl, rfl⟩ := hpq
                    have hp : op.leftIdx[k.cast op.left_len.symm] ∈ e.usedSymbols :=
                      EinsumExpr.mem_usedSymbols.mpr
                        ⟨op.toInput, List.mem_append_left _ (List.mem_append_right _
                          (List.mem_map_of_mem hop)),
                          List.mem_append_left _ (List.getElem_mem _)⟩
                    have hq : op.rightIdx[k.cast op.right_len.symm] ∈ e.usedSymbols :=
                      EinsumExpr.mem_usedSymbols.mpr
                        ⟨op.toInput, List.mem_append_left _ (List.mem_append_right _
                          (List.mem_map_of_mem hop)),
                          List.mem_append_right _ (List.getElem_mem _)⟩
                    exact ⟨fun _ => hq, fun _ => hp⟩
                  | refl _ => rfl
                  | symm _ _ _ ih => exact ih.symm
                  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
                exact (hgen_mem x y h₁).mp hx
              exact (ih₁ hx hy).trans (ih₂ hy hz)
          exact hstep s.1 t.1 heqv s.2 t.2
        obtain ⟨j₀, hj₀⟩ := hex_bad
        refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
        split_ifs
        rfl
    · intro i
      by_cases hlt : i.1 < rest.length
      · have hsum : eIdx2 i = Sum.inl ⟨i.1, hlt⟩ := by
          simp only [eIdx2, Equiv.trans_apply, finCongr_apply]
          rw [Equiv.symm_apply_eq]
          simp [finSumFinEquiv_apply_left, Fin.ext_iff]
        rw [hsum, Sum.elim_inl]
        have hpair : (rest ++ deltas.map DeltaOperand.toInput)[i] = rest[i.1]'hlt :=
          List.getElem_append_left hlt
        apply Tensor.entry_congr (congrArg Prod.snd hpair)
        intro k _ _
        simp only [Pos.cast_val, proj_val]
        have hI : ((rest ++ deltas.map DeltaOperand.toInput)[i]).1 =
            (rest[i.1]'hlt).1 := congrArg Prod.fst hpair
        exact GlobalPos.val_congr xhat (by simp only [hI]; rfl)
      · have hle : rest.length ≤ i.1 := Nat.le_of_not_lt hlt
        have hsub : i.1 - rest.length < (deltas.map (DeltaOperand.toInput (R := R))).length := by
          have hi := i.2; simp only [List.length_append] at hi; omega
        have hsum : eIdx2 i = Sum.inr ⟨i.1 - rest.length, hsub⟩ := by
          simp only [eIdx2, Equiv.trans_apply, finCongr_apply]
          rw [Equiv.symm_apply_eq]
          simp only [finSumFinEquiv_apply_right, Fin.natAdd_mk, Fin.ext_iff, Fin.val_cast]
          omega
        rw [hsum, Sum.elim_inr]
        have hpair : (rest ++ deltas.map DeltaOperand.toInput)[i] =
            (deltas.map DeltaOperand.toInput)[i.1 - rest.length]'hsub :=
          List.getElem_append_right hle
        apply Tensor.entry_congr (congrArg Prod.snd hpair)
        intro k _ _
        simp only [Pos.cast_val, proj_val]
        have hI : ((rest ++ deltas.map DeltaOperand.toInput)[i]).1 =
            ((deltas.map DeltaOperand.toInput)[i.1 - rest.length]'hsub).1 :=
          congrArg Prod.fst hpair
        exact GlobalPos.val_congr xhat (by simp only [hI]; rfl)
  · intro i
    by_cases hlt : i.1 < (rest ++ deltas.map DeltaOperand.toInput).length
    · have hsum : eIdx1 i = Sum.inl ⟨i.1, hlt⟩ := by
        simp only [eIdx1, Equiv.trans_apply, finCongr_apply]
        rw [Equiv.symm_apply_eq]
        simp [finSumFinEquiv_apply_left, Fin.ext_iff]
      rw [hsum, Sum.elim_inl]
      have hpair : e.inputs[i] = (rest ++ deltas.map DeltaOperand.toInput)[i.1]'hlt :=
        List.getElem_append_left hlt
      apply Tensor.entry_congr (congrArg Prod.snd hpair)
      intro k hk₁ _
      simp only [Pos.cast_val, proj_val]
      have hI : (e.inputs[i]).1 =
          ((rest ++ deltas.map DeltaOperand.toInput)[i.1]'hlt).1 := congrArg Prod.fst hpair
      have hke : k < (e.inputs[i]).1.length := (he.lengths_match _ (List.getElem_mem i.2)) ▸ hk₁
      exact GlobalPos.val_congr xhat (by
        change (e.inputs[i]).1[k]'hke = _
        simp only [hI]
        rfl)
    · have hle : (rest ++ deltas.map DeltaOperand.toInput).length ≤ i.1 := Nat.le_of_not_lt hlt
      have hsub : i.1 - (rest ++ deltas.map DeltaOperand.toInput).length <
          (consts.map ConstOperand.toInput).length := by
        have hlen_eq : e.inputs.length =
            (rest ++ deltas.map DeltaOperand.toInput).length +
            (consts.map ConstOperand.toInput).length := List.length_append
        have hi : i.1 < e.inputs.length := i.2
        omega
      have hsum : eIdx1 i =
          Sum.inr ⟨i.1 - (rest ++ deltas.map DeltaOperand.toInput).length, hsub⟩ := by
        simp only [eIdx1, Equiv.trans_apply, finCongr_apply]
        rw [Equiv.symm_apply_eq]
        simp only [finSumFinEquiv_apply_right, Fin.natAdd_mk, Fin.ext_iff, Fin.val_cast]
        omega
      rw [hsum, Sum.elim_inr]
      have hpair : e.inputs[i] =
          (consts.map ConstOperand.toInput)[
            i.1 - (rest ++ deltas.map DeltaOperand.toInput).length]'hsub :=
        List.getElem_append_right hle
      apply Tensor.entry_congr (congrArg Prod.snd hpair)
      intro k hk₁ _
      simp only [Pos.cast_val, proj_val]
      have hI : (e.inputs[i]).1 =
          ((consts.map ConstOperand.toInput)[
            i.1 - (rest ++ deltas.map DeltaOperand.toInput).length]'hsub).1 :=
        congrArg Prod.fst hpair
      have hke : k < (e.inputs[i]).1.length := (he.lengths_match _ (List.getElem_mem i.2)) ▸ hk₁
      exact GlobalPos.val_congr xhat (by
        change (e.inputs[i]).1[k]'hke = _
        simp only [hI]
        rfl)

private theorem delta_removal_rhs_prod {σ R : Type*} [DecidableEq σ] [CommSemiring R]
    (rest : List (List σ × Tensor R))
    (deltas : List (DeltaOperand σ))
    (consts : List (ConstOperand σ R))
    (outIdx : List σ)
    (he : (EinsumExpr.mk (rest ++ deltas.map DeltaOperand.toInput ++
        consts.map ConstOperand.toInput) outIdx).Valid)
    (ρ : σ → σ) (extra : List σ) (c : R)
    (hρ_axis : ∀ s ∈ (EinsumExpr.mk (rest ++ deltas.map DeltaOperand.toInput ++
        consts.map ConstOperand.toInput) outIdx).usedSymbols,
      (EinsumExpr.mk (rest ++ deltas.map DeltaOperand.toInput ++
        consts.map ConstOperand.toInput) outIdx).axisLen (ρ s) =
      (EinsumExpr.mk (rest ++ deltas.map DeltaOperand.toInput ++
        consts.map ConstOperand.toInput) outIdx).axisLen s)
    (hd_withScalar : HasAxisLen
      (([], Tensor.scalar c) ::
        (extra.map (fun s => ([s], Tensor.onesVec (R := R)
          ((EinsumExpr.mk (rest ++ deltas.map DeltaOperand.toInput ++
            consts.map ConstOperand.toInput) outIdx).axisLen s))) ++
        rest.map (fun q => (q.1.map ρ, q.2))))
      (EinsumExpr.mk (rest ++ deltas.map DeltaOperand.toInput ++
        consts.map ConstOperand.toInput) outIdx).axisLen)
    (hS_withScalar :
      (EinsumExpr.mk (([], Tensor.scalar c) ::
        (extra.map (fun s => ([s], Tensor.onesVec (R := R)
          ((EinsumExpr.mk (rest ++ deltas.map DeltaOperand.toInput ++
            consts.map ConstOperand.toInput) outIdx).axisLen s))) ++
        rest.map (fun q => (q.1.map ρ, q.2)))) (outIdx.map ρ)).usedSymbols =
      (EinsumExpr.mk (rest ++ deltas.map DeltaOperand.toInput ++
        consts.map ConstOperand.toInput) outIdx).usedSymbols.image ρ)
    (yhat : GlobalPos
      (EinsumExpr.mk (([], Tensor.scalar c) ::
        (extra.map (fun s => ([s], Tensor.onesVec (R := R)
          ((EinsumExpr.mk (rest ++ deltas.map DeltaOperand.toInput ++
            consts.map ConstOperand.toInput) outIdx).axisLen s))) ++
        rest.map (fun q => (q.1.map ρ, q.2)))) (outIdx.map ρ)).usedSymbols
      (EinsumExpr.mk (rest ++ deltas.map DeltaOperand.toInput ++
        consts.map ConstOperand.toInput) outIdx).axisLen) :
    let e : EinsumExpr σ R :=
      ⟨rest ++ deltas.map DeltaOperand.toInput ++ consts.map ConstOperand.toInput, outIdx⟩
    let extraVecs := extra.map (fun s => ([s], Tensor.onesVec (R := R) (e.axisLen s)))
    let rest' := rest.map (fun q => (q.1.map ρ, q.2))
    let eWithScalar : EinsumExpr σ R :=
      ⟨([], Tensor.scalar c) :: (extraVecs ++ rest'), outIdx.map ρ⟩
    (∏ i : Fin eWithScalar.inputs.length,
      (eWithScalar.inputs[i]).2.entry
        (Pos.cast (hd_withScalar _ (List.getElem_mem i.2)).symm
          (proj yhat (eWithScalar.inputs[i]).1
            (fun _ hs => eWithScalar.mem_usedSymbols_of_getElem i hs)))) =
    (∏ j : Fin rest.length,
      (rest[j]).2.entry
        (Pos.cast (he.hasAxisLen_axisLen _
          (List.mem_append_left _ (List.mem_append_left _ (List.getElem_mem j.2)))).symm
          (proj (fun s : e.usedSymbols =>
            Fin.cast (hρ_axis s.1 s.2)
              (yhat ⟨ρ s.1, (by rw [hS_withScalar]; exact Finset.mem_image_of_mem ρ s.2)⟩))
            (rest[j]).1
            (fun _ hs => EinsumExpr.mem_usedSymbols.mpr
              ⟨rest[j], List.mem_append_left _
                (List.mem_append_left _ (List.getElem_mem j.2)), hs⟩)))) * c := by
  dsimp only
  let e : EinsumExpr σ R :=
    ⟨rest ++ deltas.map DeltaOperand.toInput ++ consts.map ConstOperand.toInput, outIdx⟩
  let extraVecs := extra.map (fun s => ([s], Tensor.onesVec (R := R) (e.axisLen s)))
  let rest' := rest.map (fun q => (q.1.map ρ, q.2))
  let eWithScalar : EinsumExpr σ R :=
    ⟨([], Tensor.scalar c) :: (extraVecs ++ rest'), outIdx.map ρ⟩
  change ∏ i : Fin ((extraVecs ++ rest').length + 1), _ = _
  rw [Fin.prod_univ_succ]
  have hhead :
      (eWithScalar.inputs[(⟨0, by simp [eWithScalar]⟩ : Fin eWithScalar.inputs.length)]).2.entry
        (Pos.cast (hd_withScalar _ (List.getElem_mem _)).symm
          (proj yhat
            (eWithScalar.inputs[(⟨0, by simp [eWithScalar]⟩ : Fin eWithScalar.inputs.length)]).1
            (fun _ hs =>
              eWithScalar.mem_usedSymbols_of_getElem ⟨0, by simp [eWithScalar]⟩ hs))) = c :=
    rfl
  let eIdxR : Fin (extraVecs ++ rest').length ≃ Fin extraVecs.length ⊕ Fin rest'.length :=
    (finCongr List.length_append).trans finSumFinEquiv.symm
  have htail :
      (∏ i : Fin (extraVecs ++ rest').length,
        (eWithScalar.inputs[i.succ]).2.entry
          (Pos.cast (hd_withScalar _ (List.getElem_mem i.succ.2)).symm
            (proj yhat (eWithScalar.inputs[i.succ]).1
              (fun _ hs => eWithScalar.mem_usedSymbols_of_getElem i.succ hs)))) =
      ∏ j : Fin rest.length,
        (rest[j]).2.entry
          (Pos.cast (he.hasAxisLen_axisLen _
            (List.mem_append_left _ (List.mem_append_left _ (List.getElem_mem j.2)))).symm
            (proj (fun s : e.usedSymbols =>
              Fin.cast (hρ_axis s.1 s.2)
                (yhat ⟨ρ s.1,
                  (by rw [hS_withScalar]; exact Finset.mem_image_of_mem ρ s.2)⟩))
              (rest[j]).1
              (fun _ hs => EinsumExpr.mem_usedSymbols.mpr
                ⟨rest[j], List.mem_append_left _
                  (List.mem_append_left _ (List.getElem_mem j.2)), hs⟩))) := by
    have hlen_r : rest'.length = rest.length := List.length_map ..
    rw [Fintype.prod_equiv eIdxR _ (fun z => Sum.elim
      (fun _ : Fin extraVecs.length => (1 : R))
      (fun j : Fin rest'.length =>
        (rest[j.cast hlen_r]).2.entry
          (Pos.cast (he.hasAxisLen_axisLen _
            (List.mem_append_left _ (List.mem_append_left _
              (List.getElem_mem (j.cast hlen_r).2)))).symm
            (proj (fun s : e.usedSymbols =>
              Fin.cast (hρ_axis s.1 s.2)
                (yhat ⟨ρ s.1,
                  (by rw [hS_withScalar]; exact Finset.mem_image_of_mem ρ s.2)⟩))
              (rest[j.cast hlen_r]).1
              (fun _ hs => EinsumExpr.mem_usedSymbols.mpr
                ⟨rest[j.cast hlen_r],
                  List.mem_append_left _ (List.mem_append_left _
                    (List.getElem_mem (j.cast hlen_r).2)), hs⟩)))) z)]
    · rw [Fintype.prod_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, Finset.prod_const_one, one_mul]
      exact Fintype.prod_equiv (finCongr hlen_r) _ _ fun _ => rfl
    · intro i
      by_cases hlt : i.1 < extraVecs.length
      · have hsum : eIdxR i = Sum.inl ⟨i.1, hlt⟩ := by
          simp only [eIdxR, Equiv.trans_apply, finCongr_apply]
          rw [Equiv.symm_apply_eq]
          simp [finSumFinEquiv_apply_left, Fin.ext_iff]
        rw [hsum, Sum.elim_inl]
        have hk_e : i.1 < extra.length := by simpa [extraVecs] using hlt
        have hpair : eWithScalar.inputs[i.succ] =
            ([extra[i.1]], Tensor.onesVec (e.axisLen extra[i.1])) := by
          change (extraVecs ++ rest')[i.1] = _
          rw [List.getElem_append_left hlt]
          simp [extraVecs]
        have hT : (eWithScalar.inputs[i.succ]).2 = Tensor.onesVec (e.axisLen extra[i.1]) :=
          congrArg Prod.snd hpair
        have hent :
            (eWithScalar.inputs[i.succ]).2.entry
              (Pos.cast (hd_withScalar _ (List.getElem_mem i.succ.2)).symm
                (proj yhat (eWithScalar.inputs[i.succ]).1
                  (fun _ hs => eWithScalar.mem_usedSymbols_of_getElem i.succ hs))) =
            (Tensor.onesVec (R := R) (e.axisLen extra[i.1])).entry
              (Pos.cast (congrArg Tensor.shape hT)
                (Pos.cast (hd_withScalar _ (List.getElem_mem i.succ.2)).symm
                  (proj yhat (eWithScalar.inputs[i.succ]).1
                    (fun _ hs => eWithScalar.mem_usedSymbols_of_getElem i.succ hs)))) :=
          Tensor.entry_congr hT fun _ _ _ => by simp only [Pos.cast_val]
        exact hent.trans rfl
      · have hle : extraVecs.length ≤ i.1 := Nat.le_of_not_lt hlt
        have hsub : i.1 - extraVecs.length < rest'.length := by
          have hi := i.2; simp only [List.length_append] at hi; omega
        have hsum : eIdxR i = Sum.inr ⟨i.1 - extraVecs.length, hsub⟩ := by
          simp only [eIdxR, Equiv.trans_apply, finCongr_apply]
          rw [Equiv.symm_apply_eq]
          simp only [finSumFinEquiv_apply_right, Fin.natAdd_mk, Fin.ext_iff, Fin.val_cast]
          omega
        rw [hsum, Sum.elim_inr]
        have hsub_r : i.1 - extraVecs.length < rest.length := by simpa [rest'] using hsub
        let q := rest[i.1 - extraVecs.length]'hsub_r
        have hpair : eWithScalar.inputs[i.succ] = (q.1.map ρ, q.2) := by
          change (extraVecs ++ rest')[i.1] = _
          rw [List.getElem_append_right hle]
          simp [rest', q]
        apply Tensor.entry_congr (congrArg Prod.snd hpair)
        intro k hk₁ hk₂
        simp only [Pos.cast_val, proj_val]
        have hI : (eWithScalar.inputs[i.succ]).1 = q.1.map ρ := congrArg Prod.fst hpair
        have hk_r : k < q.1.length := by
          have := he.lengths_match _ (List.mem_append_left _
            (List.mem_append_left _ (List.getElem_mem hsub_r)))
          change q.1.length = q.2.shape.length at this
          rw [this]
          exact hk₂
        have hsym :
            (eWithScalar.inputs[i.succ]).1[k]'(by rw [hI, List.length_map]; exact hk_r) =
            ρ (q.1[k]'hk_r) := by
          simp only [hI, List.getElem_map]
        exact GlobalPos.val_congr yhat hsym
  calc _ * _ = c * _ := congrArg₂ (· * ·) hhead htail
    _ = _ * c := mul_comm c _

/-- **Corollary (Delta removal)** (`main.tex:897-904`):
Any collection of delta tensors and constant tensors can be simultaneously removed from a valid
`einsum` expression, yielding a semantically equivalent expression consisting of:
1. the remaining non-delta/non-constant operands `rest` with symbols renamed by `ρ` (merging
   paired indices of all removed delta tensors),
2. a single scalar `c = ∏ cⱼ` (which can be omitted whenever `c = 1`), and
3. a nodup list `extra` containing **exactly** one all-ones vector `([s], 1_{d_s})` for every
   surviving index symbol `s` that does not appear elsewhere in the renamed `rest` operands. -/
theorem delta_const_removal {σ R : Type*} [DecidableEq σ] [CommSemiring R]
    (rest : List (List σ × Tensor R))
    (deltas : List (DeltaOperand σ))
    (consts : List (ConstOperand σ R))
    (outIdx : List σ)
    (he : (EinsumExpr.mk (rest ++ deltas.map DeltaOperand.toInput ++
        consts.map ConstOperand.toInput) outIdx).Valid) :
    let e : EinsumExpr σ R :=
      ⟨rest ++ deltas.map DeltaOperand.toInput ++ consts.map ConstOperand.toInput, outIdx⟩
    ∃ (ρ : σ → σ) (extra : List σ) (c : R),
      extra.Nodup ∧
      (∀ s, s ∈ extra ↔
        s ∈ e.usedSymbols.image ρ ∧
          ¬ ∃ p ∈ rest.map (fun q => (q.1.map ρ, q.2)), s ∈ p.1) ∧
      c = (consts.map ConstOperand.val).prod ∧
      let extraVecs := extra.map (fun s => ([s], Tensor.onesVec (R := R) (e.axisLen s)))
      let rest' := rest.map (fun q => (q.1.map ρ, q.2))
      let eWithScalar : EinsumExpr σ R :=
        ⟨([], Tensor.scalar c) :: (extraVecs ++ rest'), outIdx.map ρ⟩
      let eNoScalar : EinsumExpr σ R := ⟨extraVecs ++ rest', outIdx.map ρ⟩
      ∃ (h1 : eWithScalar.Valid) (h2 : eNoScalar.Valid),
        e.eval he = eWithScalar.eval h1 ∧
        (c = 1 → e.eval he = eNoScalar.eval h2) := by
  classical
  let e : EinsumExpr σ R :=
    ⟨rest ++ deltas.map DeltaOperand.toInput ++ consts.map ConstOperand.toInput, outIdx⟩
  let δEqv : σ → σ → Prop := Relation.EqvGen (deltaPairedRel deltas)
  let setoid := Relation.EqvGen.setoid (deltaPairedRel deltas)
  have haxis_eqv : ∀ a b, δEqv a b → e.axisLen a = e.axisLen b := by
    intro a b h
    induction h with
    | rel x y hxy =>
      obtain ⟨op, hop, k, rfl, rfl⟩ := hxy
      have hmem : op.toInput (R := R) ∈ e.inputs :=
        List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hop))
      have hsh : op.dims ++ op.dims = op.leftIdx.map e.axisLen ++ op.rightIdx.map e.axisLen := by
        simpa only [DeltaOperand.toInput, Tensor.delta_shape, List.map_append] using
          he.hasAxisLen_axisLen _ hmem
      have ⟨hleft, hright⟩ := List.append_inj hsh (by simp [op.left_len])
      have he1 : op.dims[k.1] = e.axisLen op.leftIdx[k.cast op.left_len.symm] := by
        have hk' := (List.ext_getElem_iff.mp hleft).2 k.1 k.2 (by simp [op.left_len])
        change op.dims[k.1] = e.axisLen (op.leftIdx[k.1]'(op.left_len.symm ▸ k.2))
        simpa only [List.getElem_map] using hk'
      have he2 : op.dims[k.1] = e.axisLen op.rightIdx[k.cast op.right_len.symm] := by
        have hk' := (List.ext_getElem_iff.mp hright).2 k.1 k.2 (by simp [op.right_len])
        change op.dims[k.1] = e.axisLen (op.rightIdx[k.1]'(op.right_len.symm ▸ k.2))
        simpa only [List.getElem_map] using hk'
      exact he1.symm.trans he2
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  let rep : (q : Quotient setoid) →
      (∃ t ∈ e.usedSymbols, Quotient.mk setoid t = q) → σ := fun _ h => h.choose
  let ρ : σ → σ := fun s =>
    if h : ∃ t ∈ e.usedSymbols, Quotient.mk setoid t = Quotient.mk setoid s then rep _ h else s
  have hρ_mem : ∀ s ∈ e.usedSymbols, ρ s ∈ e.usedSymbols := by
    intro s hs
    have hex : ∃ t ∈ e.usedSymbols, Quotient.mk setoid t = Quotient.mk setoid s := ⟨s, hs, rfl⟩
    simp only [ρ, hex, ↓reduceDIte]
    exact hex.choose_spec.1
  have hρ_eqv : ∀ s ∈ e.usedSymbols, δEqv (ρ s) s := by
    intro s hs
    have hex : ∃ t ∈ e.usedSymbols, Quotient.mk setoid t = Quotient.mk setoid s := ⟨s, hs, rfl⟩
    simp only [ρ, hex, ↓reduceDIte]
    exact Quotient.exact hex.choose_spec.2
  have hρ_iff : ∀ s ∈ e.usedSymbols, ∀ t ∈ e.usedSymbols, ρ s = ρ t ↔ δEqv s t := by
    intro s hs t ht
    constructor
    · intro h
      exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (hρ_eqv s hs))
        (h ▸ hρ_eqv t ht)
    · intro heqv
      have hq : Quotient.mk setoid s = Quotient.mk setoid t := Quotient.sound heqv
      have hex_s : ∃ u ∈ e.usedSymbols, Quotient.mk setoid u = Quotient.mk setoid s := ⟨s, hs, rfl⟩
      have hex_t : ∃ u ∈ e.usedSymbols, Quotient.mk setoid u = Quotient.mk setoid t := ⟨t, ht, rfl⟩
      simp only [ρ, hex_s, hex_t, ↓reduceDIte]
      generalize hqs : Quotient.mk setoid s = q₁ at hex_s hq
      subst hq
      rfl
  have hρ_axis : ∀ s ∈ e.usedSymbols, e.axisLen (ρ s) = e.axisLen s := fun s hs =>
    haxis_eqv _ _ (hρ_eqv s hs)
  let rest' : List (List σ × Tensor R) := rest.map (fun q => (q.1.map ρ, q.2))
  let restUsed : Finset σ := (EinsumExpr.mk rest' (outIdx.map ρ)).usedSymbols
  let extraSet : Finset σ := e.usedSymbols.image ρ \ restUsed
  let extra : List σ := extraSet.toList
  let c : R := (consts.map ConstOperand.val).prod
  let extraVecs := extra.map (fun s => ([s], Tensor.onesVec (R := R) (e.axisLen s)))
  let eWithScalar : EinsumExpr σ R := ⟨([], Tensor.scalar c) :: (extraVecs ++ rest'), outIdx.map ρ⟩
  let eNoScalar : EinsumExpr σ R := ⟨extraVecs ++ rest', outIdx.map ρ⟩
  have hextra_mem : ∀ s, s ∈ extra ↔
      s ∈ e.usedSymbols.image ρ ∧ ¬ ∃ p ∈ rest', s ∈ p.1 := by
    intro s
    simp only [extra, Finset.mem_toList, extraSet, Finset.mem_sdiff, restUsed,
      EinsumExpr.mem_usedSymbols]
  have hS_noScalar : eNoScalar.usedSymbols = e.usedSymbols.image ρ := by
    ext s
    rw [EinsumExpr.mem_usedSymbols]
    constructor
    · rintro ⟨p, hp, hsp⟩
      rcases List.mem_append.mp hp with hpE | hpR
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hpE
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hsp
        exact ((hextra_mem s).mp (hsp ▸ ht)).1
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hpR
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hsp
        exact Finset.mem_image_of_mem ρ (EinsumExpr.mem_usedSymbols.mpr
          ⟨q, List.mem_append_left _ (List.mem_append_left _ hq), hu⟩)
    · intro hs
      by_cases hR : ∃ p ∈ rest', s ∈ p.1
      · obtain ⟨p, hp, hsp⟩ := hR
        exact ⟨p, List.mem_append_right _ hp, hsp⟩
      · have hsE : s ∈ extra := (hextra_mem s).mpr ⟨hs, hR⟩
        exact ⟨([s], Tensor.onesVec (e.axisLen s)),
          List.mem_append_left _ (List.mem_map_of_mem hsE), by simp⟩
  have hS_withScalar : eWithScalar.usedSymbols = e.usedSymbols.image ρ := by
    rw [← hS_noScalar]
    ext s
    simp only [EinsumExpr.mem_usedSymbols, eWithScalar, eNoScalar, List.mem_cons, exists_eq_or_imp,
      List.not_mem_nil, false_or]
  have hd_noScalar : HasAxisLen eNoScalar.inputs e.axisLen := by
    intro p hp
    rcases List.mem_append.mp hp with hpE | hpR
    · obtain ⟨s, _, rfl⟩ := List.mem_map.mp hpE
      rfl
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hpR
      have hq_e : q ∈ e.inputs := List.mem_append_left _ (List.mem_append_left _ hq)
      rw [he.hasAxisLen_axisLen q hq_e, List.map_map]
      refine List.map_congr_left fun s hs => ?_
      exact (hρ_axis s (EinsumExpr.mem_usedSymbols.mpr ⟨q, hq_e, hs⟩)).symm
  have hd_withScalar : HasAxisLen eWithScalar.inputs e.axisLen := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · rfl
    · exact hd_noScalar p hp'
  have hout_noScalar : ∀ s ∈ eNoScalar.outIdx, ∃ p ∈ eNoScalar.inputs, s ∈ p.1 := by
    intro s hs
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
    have hmem : ρ t ∈ eNoScalar.usedSymbols := by
      rw [hS_noScalar]
      exact Finset.mem_image_of_mem ρ (he.out_subset_usedSymbols t ht)
    exact EinsumExpr.mem_usedSymbols.mp hmem
  have h2 : eNoScalar.Valid := EinsumExpr.Valid.of_hasAxisLen hd_noScalar hout_noScalar
  have h1 : eWithScalar.Valid :=
    EinsumExpr.Valid.of_hasAxisLen hd_withScalar fun s hs => by
      obtain ⟨p, hp, hsp⟩ := hout_noScalar s hs
      exact ⟨p, List.mem_cons_of_mem _ hp, hsp⟩
  have heq_main : e.eval he = eWithScalar.eval h1 := by
    have hshape_map : outIdx.map e.axisLen = (outIdx.map ρ).map e.axisLen := by
      rw [List.map_map]
      refine List.map_congr_left fun s hs => ?_
      exact (hρ_axis s (he.out_subset_usedSymbols s hs)).symm
    have hshape : (e.eval he).shape = (eWithScalar.evalWith e.axisLen hd_withScalar
        h1.out_subset_usedSymbols).shape := by
      rw [e.eval_shape he, EinsumExpr.evalWith_shape]
      exact hshape_map
    rw [eWithScalar.eval_eq_evalWith h1 hd_withScalar]
    refine Tensor.ext hshape fun x y hxy => ?_
    let x₀ : Pos (outIdx.map e.axisLen) := x
    let y₀ : Pos ((outIdx.map ρ).map e.axisLen) := y
    change (∑ xhat ∈ Finset.univ.filter (fun xhat : GlobalPos e.usedSymbols e.axisLen =>
          proj xhat outIdx he.out_subset_usedSymbols = x₀),
        ∏ i : Fin e.inputs.length,
          (e.inputs[i]).2.entry
            (Pos.cast (he.hasAxisLen_axisLen _ (List.getElem_mem i.2)).symm
              (proj xhat (e.inputs[i]).1 (fun _ hs => e.mem_usedSymbols_of_getElem i hs)))) =
        ∑ yhat ∈ Finset.univ.filter (fun yhat : GlobalPos eWithScalar.usedSymbols e.axisLen =>
          proj yhat (outIdx.map ρ) h1.out_subset_usedSymbols = y₀),
        ∏ i : Fin eWithScalar.inputs.length,
          (eWithScalar.inputs[i]).2.entry
            (Pos.cast (hd_withScalar _ (List.getElem_mem i.2)).symm
              (proj yhat (eWithScalar.inputs[i]).1
                (fun _ hs => eWithScalar.mem_usedSymbols_of_getElem i hs)))
    have hfilt_lhs :
        (∑ xhat ∈ Finset.univ.filter (fun xhat : GlobalPos e.usedSymbols e.axisLen =>
            proj xhat outIdx he.out_subset_usedSymbols = x₀),
          ∏ i : Fin e.inputs.length,
            (e.inputs[i]).2.entry
              (Pos.cast (he.hasAxisLen_axisLen _ (List.getElem_mem i.2)).symm
                (proj xhat (e.inputs[i]).1 (fun _ hs => e.mem_usedSymbols_of_getElem i hs)))) =
        ∑ xhat ∈ (Finset.univ.filter (fun xhat : GlobalPos e.usedSymbols e.axisLen =>
            proj xhat outIdx he.out_subset_usedSymbols = x₀)).filter
            (fun xhat => ∀ (s t : e.usedSymbols), δEqv s.1 t.1 → (xhat s : ℕ) = (xhat t : ℕ)),
          (∏ j : Fin rest.length,
            (rest[j]).2.entry
              (Pos.cast (he.hasAxisLen_axisLen _
                (List.mem_append_left _ (List.mem_append_left _ (List.getElem_mem j.2)))).symm
                (proj xhat (rest[j]).1
                  (fun _ hs => EinsumExpr.mem_usedSymbols.mpr
                    ⟨rest[j], List.mem_append_left _
                      (List.mem_append_left _ (List.getElem_mem j.2)), hs⟩)))) * c := by
      symm
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun xhat _ => ?_
      rw [delta_prod_split rest deltas consts outIdx he xhat]
      split_ifs
      · rw [mul_one]
      · rw [mul_zero, zero_mul]
    rw [hfilt_lhs]
    symm
    refine Finset.sum_bij
      (fun (yhat : GlobalPos eWithScalar.usedSymbols e.axisLen) _ =>
        fun s : e.usedSymbols =>
          Fin.cast (hρ_axis s.1 s.2)
            (yhat ⟨ρ s.1, (by rw [hS_withScalar]; exact Finset.mem_image_of_mem ρ s.2)⟩))
      ?_ ?_ ?_ ?_
    · intro yhat hyhat
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hyhat ⊢
      refine ⟨?_, fun s t heqv => ?_⟩
      · apply Pos.eq_of_val_eq
        intro k
        have hk₂ : k.1 < ((outIdx.map ρ).map e.axisLen).length := by rw [← hshape_map]; exact k.2
        have hkI : k.1 < outIdx.length := by simpa only [List.length_map] using k.2
        have h2 := congrArg (fun p : Pos ((outIdx.map ρ).map e.axisLen) =>
          (p ⟨k.1, hk₂⟩ : ℕ)) hyhat
        simp only [proj_val] at h2 ⊢
        have hget : (outIdx.map ρ)[k.1]'(by simpa only [List.length_map] using hkI) =
            ρ outIdx[k.1] := List.getElem_map ..
        exact (GlobalPos.val_congr yhat hget.symm).trans (h2.trans (hxy k.1 k.2 hk₂).symm)
      · exact GlobalPos.val_congr yhat ((hρ_iff s.1 s.2 t.1 t.2).mpr heqv)
    · intro y₁ _ y₂ _ h
      funext r
      have hr : r.1 ∈ e.usedSymbols.image ρ := by rw [← hS_withScalar]; exact r.2
      obtain ⟨s, hs, hρs⟩ := Finset.mem_image.mp hr
      have hv := congrArg Fin.val (congrFun h ⟨s, hs⟩)
      exact Fin.ext ((GlobalPos.val_congr y₁ hρs.symm).trans
        (hv.trans (GlobalPos.val_congr y₂ hρs)))
    · intro xhat hxhat
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxhat
      let yhat : GlobalPos eWithScalar.usedSymbols e.axisLen := fun r =>
        have hr_mem : r.1 ∈ e.usedSymbols := by
          have hr : r.1 ∈ e.usedSymbols.image ρ := by rw [← hS_withScalar]; exact r.2
          obtain ⟨s, hs, hρs⟩ := Finset.mem_image.mp hr
          exact hρs ▸ hρ_mem s hs
        xhat ⟨r.1, hr_mem⟩
      refine ⟨yhat, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        apply Pos.eq_of_val_eq
        intro k
        have hk₁ : k.1 < (outIdx.map e.axisLen).length := by rw [hshape_map]; exact k.2
        have hkI : k.1 < outIdx.length := by simpa only [List.length_map] using hk₁
        have h1 := congrArg (fun p : Pos (outIdx.map e.axisLen) => (p ⟨k.1, hk₁⟩ : ℕ)) hxhat.1
        simp only [proj_val, yhat] at h1 ⊢
        have hget : (outIdx.map ρ)[k.1]'(by simpa only [List.length_map] using hkI) =
            ρ outIdx[k.1] := List.getElem_map ..
        have hs_mem : outIdx[k.1] ∈ e.usedSymbols :=
          he.out_subset_usedSymbols _ (List.getElem_mem hkI)
        have heqv : δEqv (ρ outIdx[k.1]) outIdx[k.1] := hρ_eqv _ hs_mem
        exact (GlobalPos.val_congr xhat hget).trans
          ((hxhat.2 ⟨ρ outIdx[k.1], hρ_mem _ hs_mem⟩ ⟨outIdx[k.1], hs_mem⟩ heqv).trans
            (h1.trans (hxy k.1 hk₁ k.2)))
      · funext s
        exact Fin.ext (hxhat.2 ⟨ρ s.1, hρ_mem s.1 s.2⟩ s (hρ_eqv s.1 s.2))
    · intro yhat _
      exact delta_removal_rhs_prod rest deltas consts outIdx he ρ extra c hρ_axis
        hd_withScalar hS_withScalar yhat
  refine ⟨ρ, extra, c, Finset.nodup_toList _, hextra_mem, rfl, h1, h2, heq_main, fun hc1 => ?_⟩
  have hneut := einsum_neutral_combination_cons eNoScalar h2 [] (fun _ hs => by simp at hs)
  have hsame : eWithScalar =
      ⟨([], Tensor.ones (R := R) ([].map eNoScalar.axisLen)) :: eNoScalar.inputs,
        eNoScalar.outIdx⟩ := by
    simp only [eWithScalar, eNoScalar, hc1]
    rfl
  have heval_eq : eWithScalar.eval h1 =
      (EinsumExpr.mk (([], Tensor.ones (R := R) ([].map eNoScalar.axisLen)) :: eNoScalar.inputs)
        eNoScalar.outIdx).eval (valid_neutral_combination_cons eNoScalar h2 []) :=
    eval_congr_eq'' hsame _ _
  exact heq_main.trans (heval_eq.trans hneut)

/-! ### Concrete Intended-Domain Witnesses (Table 1 & Figure 1 of `main.tex`) -/

/-- Convert a Mathlib matrix `M : Matrix (Fin m) (Fin n) R` into a 2nd-order `Tensor R`. -/
@[expose] public def matrixToTensor {m n : ℕ} {R : Type*} (M : Matrix (Fin m) (Fin n) R) :
    Tensor R where
  shape := [m, n]
  entry := fun x => M (x ⟨0, by simp⟩) (x ⟨1, by simp⟩)

/-- **Table 1, Row 1 (`main.tex:333`)**: Matrix multiplication `A * B` coincides with the `einsum`
expression `#(ij, jk → ik; A, B)` over any commutative semiring `R`. -/
theorem matrix_mul_eq_einsum {m n p : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin n) (Fin p) R) :
    let e : EinsumExpr ℕ R := ⟨[([0, 1], matrixToTensor A), ([1, 2], matrixToTensor B)], [0, 2]⟩
    ∃ hValid : e.Valid, e.eval hValid = matrixToTensor (A * B) := by
  let d : ℕ → ℕ := fun s => if s = 0 then m else if s = 1 then n else p
  let e : EinsumExpr ℕ R := ⟨[([0, 1], matrixToTensor A), ([1, 2], matrixToTensor B)], [0, 2]⟩
  have hd : HasAxisLen e.inputs d := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq'
    · rfl
    · rcases List.mem_cons.mp hq' with rfl | hq''
      · rfl
      · simp at hq''
  have hValid : e.Valid := by
    refine EinsumExpr.Valid.of_hasAxisLen hd fun s hs => ?_
    rcases List.mem_cons.mp hs with rfl | hs'
    · exact ⟨([0, 1], matrixToTensor A), List.mem_cons_self, by simp⟩
    · rcases List.mem_cons.mp hs' with rfl | hs''
      · exact ⟨([1, 2], matrixToTensor B), List.mem_cons_of_mem _ List.mem_cons_self, by simp⟩
      · simp at hs''
  refine ⟨hValid, ?_⟩
  rw [e.eval_eq_evalWith hValid hd]
  refine Tensor.ext (by rfl) fun x y hxy => ?_
  let x₀ : Pos [m, p] := x
  have hxy_eq : x₀ = y := Pos.eq_of_val_eq fun k => hxy k.1 k.2 k.2
  subst hxy_eq
  change (e.evalWith d hd hValid.out_subset_usedSymbols).entry x₀ =
    (matrixToTensor (A * B)).entry x₀
  rw [EinsumExpr.evalWith_entry]
  dsimp only [matrixToTensor]
  rw [Matrix.mul_apply]
  change (∑ xhat ∈ Finset.univ.filter (fun xhat : GlobalPos e.usedSymbols d =>
      proj xhat [0, 2] hValid.out_subset_usedSymbols = x₀), _) = _
  have h1m : 1 ∈ e.usedSymbols := EinsumExpr.mem_usedSymbols.mpr
    ⟨([0, 1], matrixToTensor A), List.mem_cons_self, by simp⟩
  refine Finset.sum_bij (fun xhat _ => (xhat ⟨1, h1m⟩ : Fin n)) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro x₁ hx₁ x₂ hx₂ h1eq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
    funext s
    have hs : s.1 = 0 ∨ s.1 = 1 ∨ s.1 = 2 := by
      have hm := EinsumExpr.mem_usedSymbols.mp s.2
      simp only [e, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left] at hm
      omega
    rcases hs with h0 | h1 | h2
    · have ha := congrArg (fun p : Pos [m, p] => (p ⟨0, by simp⟩ : ℕ)) (hx₁.trans hx₂.symm)
      simp only [proj_val] at ha
      exact Fin.ext ((GlobalPos.val_congr x₁ h0).trans (ha.trans (GlobalPos.val_congr x₂ h0.symm)))
    · exact Fin.ext ((GlobalPos.val_congr x₁ h1).trans
        ((congrArg Fin.val h1eq).trans (GlobalPos.val_congr x₂ h1.symm)))
    · have hb := congrArg (fun p : Pos [m, p] => (p ⟨1, by simp⟩ : ℕ)) (hx₁.trans hx₂.symm)
      simp only [proj_val] at hb
      exact Fin.ext ((GlobalPos.val_congr x₁ h2).trans (hb.trans (GlobalPos.val_congr x₂ h2.symm)))
  · intro j _
    let xhat : GlobalPos e.usedSymbols d := fun s =>
      if h0 : s.1 = 0 then Fin.cast (by simp [d, h0]) (x₀ ⟨0, by simp⟩)
      else if h1 : s.1 = 1 then Fin.cast (by simp [d, h1]) j
      else Fin.cast (by
        have h2 : s.1 = 2 := by
          have hm := EinsumExpr.mem_usedSymbols.mp s.2
          simp only [e, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
            exists_eq_left] at hm
          omega
        simp [d, h2]) (x₀ ⟨1, by simp⟩)
    refine ⟨xhat, ?_, Fin.ext (by simp [xhat])⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    apply Pos.eq_of_val_eq
    intro k
    fin_cases k
    · exact Pos.val_congr x₀ rfl
    · exact Pos.val_congr x₀ rfl
  · intro xhat hxhat
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxhat
    change ∏ i : Fin 2, _ = _
    rw [Fin.prod_univ_two]
    have h0 := congrArg (fun p : Pos [m, p] => (p ⟨0, by simp⟩ : ℕ)) hxhat
    have h2 := congrArg (fun p : Pos [m, p] => (p ⟨1, by simp⟩ : ℕ)) hxhat
    simp only [proj_val] at h0 h2
    change (matrixToTensor A).entry _ * (matrixToTensor B).entry _ = _
    dsimp only [matrixToTensor]
    refine congrArg₂ (· * ·) ?_ ?_
    · refine congrArg₂ A ?_ ?_
      · exact Fin.ext ((GlobalPos.val_congr xhat rfl).trans h0)
      · exact Fin.ext (GlobalPos.val_congr xhat rfl)
    · refine congrArg₂ B ?_ ?_
      · exact Fin.ext (GlobalPos.val_congr xhat rfl)
      · exact Fin.ext ((GlobalPos.val_congr xhat rfl).trans h2)

/-- **Table 1, Row 2 (`main.tex:334`)**: Matrix transposition `A.transpose` coincides with
`#(ij → ji; A)`. -/
theorem matrix_transpose_eq_einsum {m n : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin m) (Fin n) R) :
    let e : EinsumExpr ℕ R := ⟨[([0, 1], matrixToTensor A)], [1, 0]⟩
    ∃ hValid : e.Valid, e.eval hValid = matrixToTensor A.transpose := by
  let d : ℕ → ℕ := fun s => if s = 0 then m else n
  let e : EinsumExpr ℕ R := ⟨[([0, 1], matrixToTensor A)], [1, 0]⟩
  have hd : HasAxisLen e.inputs d := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq'
    · rfl
    · simp at hq'
  have hValid : e.Valid := by
    refine EinsumExpr.Valid.of_hasAxisLen hd fun s hs => ?_
    rcases List.mem_cons.mp hs with rfl | hs'
    · exact ⟨([0, 1], matrixToTensor A), List.mem_cons_self, by simp⟩
    · rcases List.mem_cons.mp hs' with rfl | hs''
      · exact ⟨([0, 1], matrixToTensor A), List.mem_cons_self, by simp⟩
      · simp at hs''
  refine ⟨hValid, ?_⟩
  rw [e.eval_eq_evalWith hValid hd]
  refine Tensor.ext (by rfl) fun x y hxy => ?_
  let x₀ : Pos [n, m] := x
  have hxy_eq : x₀ = y := Pos.eq_of_val_eq fun k => hxy k.1 k.2 k.2
  subst hxy_eq
  change (e.evalWith d hd hValid.out_subset_usedSymbols).entry x₀ =
    (matrixToTensor A.transpose).entry x₀
  rw [EinsumExpr.evalWith_entry]
  dsimp only [matrixToTensor]
  let xhat₀ : GlobalPos e.usedSymbols d := fun s =>
    if h0 : s.1 = 0 then Fin.cast (by simp [d, h0]) (x₀ ⟨1, by simp⟩)
    else Fin.cast (by simp [d, h0]) (x₀ ⟨0, by simp⟩)
  have hfilt : Finset.univ.filter (fun xhat : GlobalPos e.usedSymbols d =>
      proj xhat [1, 0] hValid.out_subset_usedSymbols = x₀) = {xhat₀} := by
    ext xhat
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hxhat
      funext s
      have hs : s.1 = 0 ∨ s.1 = 1 := by
        have hm := EinsumExpr.mem_usedSymbols.mp s.2
        simp only [e, List.mem_cons, List.not_mem_nil, or_false, exists_eq_left] at hm
        omega
      rcases hs with h0 | h1
      · have h := congrArg (fun p : Pos [n, m] => (p ⟨1, by simp⟩ : ℕ)) hxhat
        simp only [proj_val] at h
        exact Fin.ext ((GlobalPos.val_congr xhat h0).trans (h.trans (by simp [xhat₀, h0])))
      · have h := congrArg (fun p : Pos [n, m] => (p ⟨0, by simp⟩ : ℕ)) hxhat
        simp only [proj_val] at h
        exact Fin.ext ((GlobalPos.val_congr xhat h1).trans (h.trans (by simp [xhat₀, h1])))
    · rintro rfl
      apply Pos.eq_of_val_eq
      intro k
      fin_cases k
      · exact Pos.val_congr x₀ rfl
      · exact Pos.val_congr x₀ rfl
  change (∑ xhat ∈ Finset.univ.filter (fun xhat : GlobalPos e.usedSymbols d =>
      proj xhat [1, 0] hValid.out_subset_usedSymbols = x₀), _) = _
  rw [hfilt, Finset.sum_singleton]
  change ∏ i : Fin 1, _ = _
  rw [Fin.prod_univ_one]
  change (matrixToTensor A).entry _ = _
  dsimp only [matrixToTensor, Matrix.transpose_apply]
  refine congrArg₂ A ?_ ?_
  · exact Fin.ext (Pos.val_congr x₀ rfl)
  · exact Fin.ext (Pos.val_congr x₀ rfl)

/-- **Figure 1 denesting example (`main.tex:685-696`)**:
Verifies `RespectsIndexSymbolGraph` and `general_nesting_denesting` on the paper's 9-vector
benchmark expression with `I_u = [i, i, j, k, k, l]`, `I_u' = [a, b, b, c, d, e]`, `I_v = [b, c]`,
and component map `ν(a, b, i, j) = x`, `ν(c, d, k) = y`, `ν(e, l) = z`, over any commutative
semiring `R` and arbitrary vector lengths `dx, dy, dz`. -/
theorem figure1_denesting_example {R : Type*} [CommSemiring R] (dx dy dz : ℕ)
    (v1 v2 v6 v7 : Tensor R) (v3 v4 v8 : Tensor R) (v5 v9 : Tensor R)
    (hv1 : v1.shape = [dx]) (hv2 : v2.shape = [dx]) (hv6 : v6.shape = [dx]) (hv7 : v7.shape = [dx])
    (hv3 : v3.shape = [dy]) (hv4 : v4.shape = [dy]) (hv8 : v8.shape = [dy])
    (hv5 : v5.shape = [dz]) (hv9 : v9.shape = [dz]) :
    let innerInputs : List (List ℕ × Tensor R) := [([0], v6), ([1], v7), ([2], v8), ([3], v9)]
    let outerRest : List (List ℕ × Tensor R) :=
      [([4], v1), ([5], v2), ([6], v3), ([7], v4), ([8], v5)]
    let Iu : List ℕ := [0, 0, 1, 2, 2, 3]
    let Iu' : List ℕ := [4, 5, 5, 6, 7, 8]
    let Iv : List ℕ := [5, 6]
    let ν : ℕ → ℕ := fun s =>
      if s ∈ ([0, 1, 4, 5] : List ℕ) then 0
      else if s ∈ ([2, 6, 7] : List ℕ) then 1
      else 2
    ∃ (hU : (EinsumExpr.mk innerInputs Iu).Valid)
      (hV : (EinsumExpr.mk ((Iu', (EinsumExpr.mk innerInputs Iu).eval hU) :: outerRest) Iv).Valid)
      (hD : (EinsumExpr.mk [([0], v6), ([0], v7), ([1], v8), ([2], v9),
          ([0], v1), ([0], v2), ([1], v3), ([1], v4), ([2], v5)] [0, 1]).Valid),
      RespectsIndexSymbolGraph (EinsumExpr.mk innerInputs Iu).usedSymbols
        (EinsumExpr.mk ((Iu', (EinsumExpr.mk innerInputs Iu).eval hU) :: outerRest) Iv).usedSymbols
        Iu Iu' rfl ν ∧
      (EinsumExpr.mk ((Iu', (EinsumExpr.mk innerInputs Iu).eval hU) :: outerRest) Iv).eval hV =
        (EinsumExpr.mk [([0], v6), ([0], v7), ([1], v8), ([2], v9),
          ([0], v1), ([0], v2), ([1], v3), ([1], v4), ([2], v5)] [0, 1]).eval hD := by
  let innerInputs : List (List ℕ × Tensor R) := [([0], v6), ([1], v7), ([2], v8), ([3], v9)]
  let outerRest : List (List ℕ × Tensor R) :=
    [([4], v1), ([5], v2), ([6], v3), ([7], v4), ([8], v5)]
  let Iu : List ℕ := [0, 0, 1, 2, 2, 3]
  let Iu' : List ℕ := [4, 5, 5, 6, 7, 8]
  let Iv : List ℕ := [5, 6]
  let ν : ℕ → ℕ := fun s =>
    if s ∈ ([0, 1, 4, 5] : List ℕ) then 0
    else if s ∈ ([2, 6, 7] : List ℕ) then 1
    else 2
  let d : ℕ → ℕ := fun s =>
    if s ∈ ([0, 1, 4, 5] : List ℕ) then dx
    else if s ∈ ([2, 6, 7] : List ℕ) then dy
    else dz
  have hdU : HasAxisLen innerInputs d := by
    intro p hp
    simp only [innerInputs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> simp [d, hv6, hv7, hv8, hv9]
  have hU : (EinsumExpr.mk innerInputs Iu).Valid := by
    refine EinsumExpr.Valid.of_hasAxisLen hdU fun s hs => ?_
    simp only [Iu, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨([0], v6), by simp [innerInputs], by simp⟩
    · exact ⟨([0], v6), by simp [innerInputs], by simp⟩
    · exact ⟨([1], v7), by simp [innerInputs], by simp⟩
    · exact ⟨([2], v8), by simp [innerInputs], by simp⟩
    · exact ⟨([2], v8), by simp [innerInputs], by simp⟩
    · exact ⟨([3], v9), by simp [innerInputs], by simp⟩
  have hU_shape : ((EinsumExpr.mk innerInputs Iu).eval hU).shape = [dx, dx, dx, dy, dy, dz] := by
    simpa [Iu, d] using (EinsumExpr.mk innerInputs Iu).eval_shape_of_hasAxisLen hU hdU
  have hdV : HasAxisLen ((Iu', (EinsumExpr.mk innerInputs Iu).eval hU) :: outerRest) d := by
    intro p hp
    simp only [outerRest, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · simpa [Iu', d] using hU_shape
    · simp [d, hv1]
    · simp [d, hv2]
    · simp [d, hv3]
    · simp [d, hv4]
    · simp [d, hv5]
  have hV :
      (EinsumExpr.mk ((Iu', (EinsumExpr.mk innerInputs Iu).eval hU) :: outerRest) Iv).Valid := by
    refine EinsumExpr.Valid.of_hasAxisLen hdV fun s hs => ?_
    simp only [Iv, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact ⟨([5], v2), by simp [outerRest], by simp⟩
    · exact ⟨([6], v3), by simp [outerRest], by simp⟩
  let G := indexSymbolGraph Iu Iu' rfl
  have r_u0_v0 : G.Reachable (.u 0) (.v 0) :=
    indexSymbolGraph_reachable_u_v (Iu := Iu) (Iu' := Iu') rfl 0
  have r_u0_u1 : G.Reachable (.u 0) (.u 1) :=
    indexSymbolGraph_reachable_u_u_of_eq (Iu := Iu) (Iu' := Iu') rfl rfl
  have r_u1_v1 : G.Reachable (.u 1) (.v 1) :=
    indexSymbolGraph_reachable_u_v (Iu := Iu) (Iu' := Iu') rfl 1
  have r_v1_v2 : G.Reachable (.v 1) (.v 2) :=
    indexSymbolGraph_reachable_v_v_of_eq (Iu := Iu) (Iu' := Iu') rfl rfl
  have r_v2_u2 : G.Reachable (.v 2) (.u 2) :=
    (indexSymbolGraph_reachable_u_v (Iu := Iu) (Iu' := Iu') rfl 2).symm
  have r_u3_v3 : G.Reachable (.u 3) (.v 3) :=
    indexSymbolGraph_reachable_u_v (Iu := Iu) (Iu' := Iu') rfl 3
  have r_u3_u4 : G.Reachable (.u 3) (.u 4) :=
    indexSymbolGraph_reachable_u_u_of_eq (Iu := Iu) (Iu' := Iu') rfl rfl
  have r_u4_v4 : G.Reachable (.u 4) (.v 4) :=
    indexSymbolGraph_reachable_u_v (Iu := Iu) (Iu' := Iu') rfl 4
  have r_u5_v5 : G.Reachable (.u 5) (.v 5) :=
    indexSymbolGraph_reachable_u_v (Iu := Iu) (Iu' := Iu') rfl 5
  let color : IndexGraphVertex 6 → ℕ
    | .u i => ν Iu[i]
    | .v i => ν Iu'[i]
    | .x i => ν Iu[i]
  have hcolor_inv : ∀ {w₁ w₂ : IndexGraphVertex 6}, G.Reachable w₁ w₂ → color w₁ = color w₂ := by
    intro w₁ w₂ hr
    have h := indexSymbolGraph_reachable_color (Iu := Iu) (Iu' := Iu') rfl ν ν
      (fun i => by fin_cases i <;> rfl) hr
    dsimp only at h
    cases w₁ <;> cases w₂ <;> exact h
  have hreach_rep : ∀ w : IndexGraphVertex 6,
      (match w with | .x _ => False | _ => True) →
      (color w = 0 → G.Reachable (.u 0) w) ∧
      (color w = 1 → G.Reachable (.u 3) w) ∧
      (color w = 2 → G.Reachable (.u 5) w) ∧
      (color w = 0 ∨ color w = 1 ∨ color w = 2) := by
    intro w hw
    cases w with
    | u i =>
      fin_cases i
      · exact ⟨fun _ => SimpleGraph.Reachable.refl _,
          fun h => absurd h (by decide), fun h => absurd h (by decide), Or.inl rfl⟩
      · exact ⟨fun _ => r_u0_u1,
          fun h => absurd h (by decide), fun h => absurd h (by decide), Or.inl rfl⟩
      · exact ⟨fun _ => r_u0_u1.trans (r_u1_v1.trans (r_v1_v2.trans r_v2_u2)),
          fun h => absurd h (by decide), fun h => absurd h (by decide), Or.inl rfl⟩
      · exact ⟨fun h => absurd h (by decide),
          fun _ => SimpleGraph.Reachable.refl _, fun h => absurd h (by decide), Or.inr (Or.inl rfl)⟩
      · exact ⟨fun h => absurd h (by decide),
          fun _ => r_u3_u4, fun h => absurd h (by decide), Or.inr (Or.inl rfl)⟩
      · exact ⟨fun h => absurd h (by decide),
          fun h => absurd h (by decide), fun _ => SimpleGraph.Reachable.refl _,
          Or.inr (Or.inr rfl)⟩
    | v i =>
      fin_cases i
      · exact ⟨fun _ => r_u0_v0,
          fun h => absurd h (by decide), fun h => absurd h (by decide), Or.inl rfl⟩
      · exact ⟨fun _ => r_u0_u1.trans r_u1_v1,
          fun h => absurd h (by decide), fun h => absurd h (by decide), Or.inl rfl⟩
      · exact ⟨fun _ => r_u0_u1.trans (r_u1_v1.trans r_v1_v2),
          fun h => absurd h (by decide), fun h => absurd h (by decide), Or.inl rfl⟩
      · exact ⟨fun h => absurd h (by decide),
          fun _ => r_u3_v3, fun h => absurd h (by decide), Or.inr (Or.inl rfl)⟩
      · exact ⟨fun h => absurd h (by decide),
          fun _ => r_u3_u4.trans r_u4_v4, fun h => absurd h (by decide), Or.inr (Or.inl rfl)⟩
      · exact ⟨fun h => absurd h (by decide),
          fun h => absurd h (by decide), fun _ => r_u5_v5, Or.inr (Or.inr rfl)⟩
    | x _ => exact False.elim hw
  have hsame : ∀ w₁ w₂ : IndexGraphVertex 6,
      (match w₁ with | .x _ => False | _ => True) →
      (match w₂ with | .x _ => False | _ => True) →
      color w₁ = color w₂ → G.Reachable w₁ w₂ := by
    intro w₁ w₂ hw₁ hw₂ hc
    have ⟨h10, h11, h12, h1c⟩ := hreach_rep w₁ hw₁
    have ⟨h20, h21, h22, _⟩ := hreach_rep w₂ hw₂
    rcases h1c with h0 | h1 | h2
    · exact (h10 h0).symm.trans (h20 (hc ▸ h0))
    · exact (h11 h1).symm.trans (h21 (hc ▸ h1))
    · exact (h12 h2).symm.trans (h22 (hc ▸ h2))
  have hresp : RespectsIndexSymbolGraph (EinsumExpr.mk innerInputs Iu).usedSymbols
      (EinsumExpr.mk ((Iu', (EinsumExpr.mk innerInputs Iu).eval hU) :: outerRest) Iv).usedSymbols
      Iu Iu' rfl ν := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i j
      exact ⟨fun heq => hsame (.u i) (.u j) trivial trivial heq, fun hr => hcolor_inv hr⟩
    · intro i j
      exact ⟨fun heq => hsame (.v i) (.v j) trivial trivial heq, fun hr => hcolor_inv hr⟩
    · intro i j
      exact ⟨fun heq => hsame (.u i) (.v j) trivial trivial heq, fun hr => hcolor_inv hr⟩
    · intro s hs hnot
      exfalso
      have hm := EinsumExpr.mem_usedSymbols.mp hs
      simp only [innerInputs, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left] at hm
      rcases hm with rfl | rfl | rfl | rfl <;> exact hnot (by simp [Iu])
    · intro t ht hnot
      exfalso
      have hm := EinsumExpr.mem_usedSymbols.mp ht
      simp only [outerRest, Iu', List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left] at hm
      rcases hm with (rfl | rfl | rfl | rfl | rfl | rfl) | rfl | rfl | rfl | rfl | rfl <;>
        exact hnot (by simp [Iu'])
  have hgen := general_nesting_denesting innerInputs outerRest Iu Iu' Iv hU hV rfl ν hresp
  have hD : (EinsumExpr.mk [([0], v6), ([0], v7), ([1], v8), ([2], v9),
      ([0], v1), ([0], v2), ([1], v3), ([1], v4), ([2], v5)] [0, 1]).Valid := by
    simpa [innerInputs, outerRest, Iv, extendSymbolMap_nil, extendSymbolMap_cons, ν] using
      valid_general_denest_pair innerInputs outerRest Iu Iu' Iv hU hV rfl ν ν hresp
  refine ⟨hU, hV, hD, hresp, ?_⟩
  exact hgen.trans (eval_congr_eq''
    (by simp [innerInputs, outerRest, Iv, extendSymbolMap_nil, extendSymbolMap_cons, ν]) _ _)

end Papers.arxiv_2509_20020
