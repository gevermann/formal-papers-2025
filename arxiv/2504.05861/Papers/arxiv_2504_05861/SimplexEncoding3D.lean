module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sujoy Bhore, Timothy M. Chan, Zhengcheng
   Huang, Shakhar Smorodinsky, Csaba D. Toth, "Sparse Bounded Hop-Spanners for Geometric
   Intersection Graphs", arXiv:2504.05861, https://arxiv.org/abs/2504.05861. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05861.Defs
public import Papers.arxiv_2504_05861.SimplexEncoding

import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2504_05861.SemiAlgebraic3Hop
import Papers.arxiv_2504_05861.Simplex3DGeom
import TauCeti.Geometry.RealAlgebraic.CAD.Existence
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Image

/-!
# Section 2.3: Exact 4D Semi-Algebraic Encoding of 3D Simplices & Polyhedra (`O*(n^{10/7})`)

This module proves the sharp `d = 3` (`D = 4`) part of **Corollary 2.5**
(`cor:3hop:simplices`, `main.tex:462, 468-479`): the intersection relation between any two
(possibly degenerate) tetrahedra or `K`-tetrahedron polyhedra in `ℝ^3` is realized as an
`ℓ`-variate Boolean combination of point-in-semialgebraic-set predicates in `ℝ^4` with constant
description complexity `(s, Δ)`.

## Main results

* `exists_simplex3_semialg4_encoding`: exact symmetric `D = 4` semi-algebraic encoding of 3D
  tetrahedron intersection (with zero degeneracy assumptions).
* `exists_polyhedron3_semialg4_encoding`: exact symmetric `D = 4` semi-algebraic encoding of
  `K`-tetrahedron polyhedron intersection.
* `cor_3hop_simplices_d3`, `cor_3hop_polyhedra_d3`: **Corollary 2.5 (`d = 3`)** giving
  `O*(n^{10/7})` 3-hop spanners for 3D simplices and constant-complexity 3D polyhedra.
-/

namespace Papers.arxiv_2504_05861

public section

open SimpleGraph

/-! ### 1. Monotonicity & Compositional Combinators for `D = 4` Semi-Algebraic Predicates -/

private lemma hasBoundedDescriptionComplexity_mono {D s₁ s₂ Δ₁ Δ₂ : ℕ} {S : Set (Fin D → ℝ)}
    (hs : s₁ ≤ s₂) (hΔ : Δ₁ ≤ Δ₂) (h : HasBoundedDescriptionComplexity s₁ Δ₁ S) :
    HasBoundedDescriptionComplexity s₂ Δ₂ S := by
  obtain ⟨p, Ψ, hp, rfl⟩ := h
  let p' : Fin s₂ → MvPolynomial (Fin D) ℝ :=
    fun j ↦ if hj : j.1 < s₁ then p ⟨j.1, hj⟩ else 0
  let Ψ' : (Fin s₂ → SignType) → Prop :=
    fun sig ↦ Ψ fun i ↦ sig ⟨i.1, Nat.lt_of_lt_of_le i.2 hs⟩
  refine ⟨p', Ψ', fun j ↦ ?_, ?_⟩
  · dsimp only [p']
    split_ifs with hj
    · exact (hp ⟨j.1, hj⟩).trans hΔ
    · simp
  · ext x
    simp only [Set.mem_ofPred_eq, Ψ', p']
    have hEq : (fun i : Fin s₁ ↦
        SignType.sign (MvPolynomial.eval x
          (if hj : i.1 < s₁ then p ⟨i.1, hj⟩ else 0))) =
        (fun i : Fin s₁ ↦ SignType.sign (MvPolynomial.eval x (p i))) := by
      funext i; simp [i.2]
    rw [hEq]

/-- A binary relation `R : α → β → Prop` realized as an `ℓ`-variate Boolean combination of
point-in-semialgebraic-set predicates in `ℝ^4` of uniform description complexity `(s, Δ)`. -/
private structure Semialg4Pred {α β : Type*} (R : α → β → Prop) where
  ℓ : ℕ
  s : ℕ
  Δ : ℕ
  P : Fin ℓ → α → (Fin 4 → ℝ)
  S : Fin ℓ → β → Set (Fin 4 → ℝ)
  Φ : (Fin ℓ → Bool) → Bool
  hS : ∀ t b, HasBoundedDescriptionComplexity s Δ (S t b)
  hiff : ∀ a b, R a b ↔ Φ (fun t ↦ @decide (P t a ∈ S t b) (Classical.propDecidable _)) = true

private noncomputable def Semialg4Pred.congr {α β : Type*} {R₁ R₂ : α → β → Prop}
    (h : ∀ a b, R₁ a b ↔ R₂ a b) (E : Semialg4Pred R₁) : Semialg4Pred R₂ where
  ℓ := E.ℓ
  s := E.s
  Δ := E.Δ
  P := E.P
  S := E.S
  Φ := E.Φ
  hS := E.hS
  hiff := fun a b ↦ (h a b).symm.trans (E.hiff a b)

private noncomputable def Semialg4Pred.comap {α α' β β' : Type*} {R : α → β → Prop}
    (f : α' → α) (g : β' → β) (E : Semialg4Pred R) :
    Semialg4Pred (fun a b ↦ R (f a) (g b)) where
  ℓ := E.ℓ
  s := E.s
  Δ := E.Δ
  P := fun t a ↦ E.P t (f a)
  S := fun t b ↦ E.S t (g b)
  Φ := E.Φ
  hS := fun t b ↦ E.hS t (g b)
  hiff := fun a b ↦ E.hiff (f a) (g b)

private noncomputable def Semialg4Pred.of_isSemialgebraic {α β τ : Type*}
    {Q : Set (Fin 4 ⊕ τ → ℝ)} (hQ : TauCeti.IsSemialgebraic Q)
    (f : α → (Fin 4 → ℝ)) (g : β → (τ → ℝ)) :
    Semialg4Pred (fun a b ↦ Sum.elim (f a) (g b) ∈ Q) := by
  classical
  let ex := exists_hasBoundedDescriptionComplexity_slices hQ
  exact
    { ℓ := 1
      s := Classical.choose ex
      Δ := Classical.choose (Classical.choose_spec ex)
      P := fun _ a ↦ f a
      S := fun _ b ↦ {x : Fin 4 → ℝ | Sum.elim x (g b) ∈ Q}
      Φ := fun vec ↦ vec 0
      hS := fun _ b ↦ Classical.choose_spec (Classical.choose_spec ex) (g b)
      hiff := fun a b ↦ by simp }

private noncomputable def Semialg4Pred.of_left {α β : Type*} (Q : α → Prop) :
    Semialg4Pred (fun a (_ : β) ↦ Q a) := by
  classical
  have hsem : TauCeti.IsSemialgebraic
      {z : Fin 4 ⊕ Fin 0 → ℝ | 0 < MvPolynomial.eval z (MvPolynomial.X (Sum.inl 0))} :=
    TauCeti.isSemialgebraic_eval_pos _
  refine (Semialg4Pred.of_isSemialgebraic hsem
    (fun a ↦ ![if Q a then (1 : ℝ) else 0, 0, 0, 0]) (fun (_ : β) ↦ Fin.elim0)).congr ?_
  intro a _
  simp only [Set.mem_ofPred_eq, MvPolynomial.eval_X, Sum.elim_inl, Matrix.cons_val_zero]
  by_cases h : Q a <;> simp [h]

private noncomputable def Semialg4Pred.not {α β : Type*} {R : α → β → Prop}
    (E : Semialg4Pred R) : Semialg4Pred (fun a b ↦ ¬ R a b) where
  ℓ := E.ℓ
  s := E.s
  Δ := E.Δ
  P := E.P
  S := E.S
  Φ := fun vec ↦ !E.Φ vec
  hS := E.hS
  hiff := fun a b ↦ by
    classical
    rw [E.hiff a b]
    cases E.Φ (fun t ↦ decide (E.P t a ∈ E.S t b)) <;> simp

private noncomputable def Semialg4Pred.and {α β : Type*} {R₁ R₂ : α → β → Prop}
    (E₁ : Semialg4Pred R₁) (E₂ : Semialg4Pred R₂) :
    Semialg4Pred (fun a b ↦ R₁ a b ∧ R₂ a b) := by
  classical
  let e : Fin E₁.ℓ ⊕ Fin E₂.ℓ ≃ Fin (E₁.ℓ + E₂.ℓ) := finSumFinEquiv
  exact
    { ℓ := E₁.ℓ + E₂.ℓ
      s := max E₁.s E₂.s
      Δ := max E₁.Δ E₂.Δ
      P := fun t a ↦ Sum.elim (fun t₁ ↦ E₁.P t₁ a) (fun t₂ ↦ E₂.P t₂ a) (e.symm t)
      S := fun t b ↦ Sum.elim (fun t₁ ↦ E₁.S t₁ b) (fun t₂ ↦ E₂.S t₂ b) (e.symm t)
      Φ := fun vec ↦
        E₁.Φ (fun t₁ ↦ vec (e (Sum.inl t₁))) && E₂.Φ (fun t₂ ↦ vec (e (Sum.inr t₂)))
      hS := fun t b ↦ by
        rcases h : e.symm t with t₁ | t₂
        · exact hasBoundedDescriptionComplexity_mono (le_max_left _ _) (le_max_left _ _)
            (E₁.hS t₁ b)
        · exact hasBoundedDescriptionComplexity_mono (le_max_right _ _) (le_max_right _ _)
            (E₂.hS t₂ b)
      hiff := fun a b ↦ by
        simp only [Bool.and_eq_true, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
        exact and_congr (E₁.hiff a b) (E₂.hiff a b) }

private noncomputable def Semialg4Pred.or {α β : Type*} {R₁ R₂ : α → β → Prop}
    (E₁ : Semialg4Pred R₁) (E₂ : Semialg4Pred R₂) :
    Semialg4Pred (fun a b ↦ R₁ a b ∨ R₂ a b) :=
  (E₁.not.and E₂.not).not.congr fun a b ↦ by tauto

private noncomputable def Semialg4Pred.exists_fin {α β : Type*} {k : ℕ}
    {R : Fin k → α → β → Prop} (E : ∀ i : Fin k, Semialg4Pred (R i)) :
    Semialg4Pred (fun a b ↦ ∃ i : Fin k, R i a b) := by
  classical
  let e : (Σ i : Fin k, Fin (E i).ℓ) ≃ Fin (Fintype.card (Σ i : Fin k, Fin (E i).ℓ)) :=
    Fintype.equivFin _
  let sMax : ℕ := Finset.univ.sup fun i : Fin k ↦ (E i).s
  let ΔMax : ℕ := Finset.univ.sup fun i : Fin k ↦ (E i).Δ
  exact
    { ℓ := Fintype.card (Σ i : Fin k, Fin (E i).ℓ)
      s := sMax
      Δ := ΔMax
      P := fun t a ↦ (E (e.symm t).1).P (e.symm t).2 a
      S := fun t b ↦ (E (e.symm t).1).S (e.symm t).2 b
      Φ := fun vec ↦
        decide (∃ i : Fin k, (E i).Φ (fun j ↦ vec (e ⟨i, j⟩)) = true)
      hS := fun t b ↦ by
        let i := (e.symm t).1
        exact hasBoundedDescriptionComplexity_mono
          (Finset.le_sup (f := fun i : Fin k ↦ (E i).s) (Finset.mem_univ i))
          (Finset.le_sup (f := fun i : Fin k ↦ (E i).Δ) (Finset.mem_univ i))
          ((E i).hS (e.symm t).2 b)
      hiff := fun a b ↦ by
        simp only [decide_eq_true_eq]
        refine exists_congr fun i ↦ ?_
        rw [(E i).hiff a b]
        have hfun : (fun j : Fin (E i).ℓ ↦
            decide ((E (e.symm (e ⟨i, j⟩)).1).P (e.symm (e ⟨i, j⟩)).2 a ∈
              (E (e.symm (e ⟨i, j⟩)).1).S (e.symm (e ⟨i, j⟩)).2 b)) =
            (fun j : Fin (E i).ℓ ↦ decide ((E i).P j a ∈ (E i).S j b)) := by
          funext j
          have hpair : e.symm (e ⟨i, j⟩) = ⟨i, j⟩ := e.symm_apply_apply ⟨i, j⟩
          rw [hpair]
        rw [hfun] }

private noncomputable def Semialg4Pred.forall_fin {α β : Type*} {k : ℕ}
    {R : Fin k → α → β → Prop} (E : ∀ i : Fin k, Semialg4Pred (R i)) :
    Semialg4Pred (fun a b ↦ ∀ i : Fin k, R i a b) :=
  (Semialg4Pred.exists_fin fun i ↦ (E i).not).not.congr fun a b ↦ by
    push Not; rfl

/-! ### 4. Building All `D = 4` `Semialg4Pred` Atoms and Composite Encodings -/

/-- Helper: polynomial evaluation for `dot3 n x - offset` when `z = hsPt n offset ∈ ℝ^4` and
`x ∈ ℝ^3`. -/
private noncomputable def hsEvalPoly : MvPolynomial (Fin 4 ⊕ Fin 3) ℝ :=
  MvPolynomial.X (Sum.inl 0) * MvPolynomial.X (Sum.inr 0) +
  MvPolynomial.X (Sum.inl 1) * MvPolynomial.X (Sum.inr 1) +
  MvPolynomial.X (Sum.inl 2) * MvPolynomial.X (Sum.inr 2) -
  MvPolynomial.X (Sum.inl 3)

private lemma eval_hsEvalPoly (n : Fin 3 → ℝ) (offset : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    MvPolynomial.eval (Sum.elim (hsPt n offset) (fun k ↦ x k)) hsEvalPoly =
      dot3 n (fun k ↦ x k) - offset := by
  simp [hsEvalPoly, hsPt_zero, hsPt_one, hsPt_two, hsPt_three, dot3_eq_sum]

private noncomputable def pred_hs_nonneg :
    Semialg4Pred (fun (hd : (Fin 3 → ℝ) × ℝ) (x : EuclideanSpace ℝ (Fin 3)) ↦
      0 ≤ dot3 hd.1 (fun k ↦ x k) - hd.2) :=
  (Semialg4Pred.of_isSemialgebraic (TauCeti.isSemialgebraic_eval_nonneg hsEvalPoly)
    (fun hd ↦ hsPt hd.1 hd.2) (fun x k ↦ x k)).congr fun hd x ↦ by
      simp only [Set.mem_ofPred_eq, eval_hsEvalPoly]

private noncomputable def pred_hs_nonpos :
    Semialg4Pred (fun (hd : (Fin 3 → ℝ) × ℝ) (x : EuclideanSpace ℝ (Fin 3)) ↦
      dot3 hd.1 (fun k ↦ x k) - hd.2 ≤ 0) :=
  (Semialg4Pred.of_isSemialgebraic (TauCeti.isSemialgebraic_eval_nonpos hsEvalPoly)
    (fun hd ↦ hsPt hd.1 hd.2) (fun x k ↦ x k)).congr fun hd x ↦ by
      simp only [Set.mem_ofPred_eq, eval_hsEvalPoly]

private noncomputable def pred_hs_eq_zero :
    Semialg4Pred (fun (hd : (Fin 3 → ℝ) × ℝ) (x : EuclideanSpace ℝ (Fin 3)) ↦
      dot3 hd.1 (fun k ↦ x k) - hd.2 = 0) :=
  (Semialg4Pred.of_isSemialgebraic (TauCeti.isSemialgebraic_eval_eq_zero hsEvalPoly)
    (fun hd ↦ hsPt hd.1 hd.2) (fun x k ↦ x k)).congr fun hd x ↦ by
      simp only [Set.mem_ofPred_eq, eval_hsEvalPoly]

private noncomputable def pred_hs_pos :
    Semialg4Pred (fun (hd : (Fin 3 → ℝ) × ℝ) (x : EuclideanSpace ℝ (Fin 3)) ↦
      0 < dot3 hd.1 (fun k ↦ x k) - hd.2) :=
  (Semialg4Pred.of_isSemialgebraic (TauCeti.isSemialgebraic_eval_pos hsEvalPoly)
    (fun hd ↦ hsPt hd.1 hd.2) (fun x k ↦ x k)).congr fun hd x ↦ by
      simp only [Set.mem_ofPred_eq, eval_hsEvalPoly]

private noncomputable def pred_hs_neg :
    Semialg4Pred (fun (hd : (Fin 3 → ℝ) × ℝ) (x : EuclideanSpace ℝ (Fin 3)) ↦
      dot3 hd.1 (fun k ↦ x k) - hd.2 < 0) :=
  (Semialg4Pred.of_isSemialgebraic (TauCeti.isSemialgebraic_eval_neg hsEvalPoly)
    (fun hd ↦ hsPt hd.1 hd.2) (fun x k ↦ x k)).congr fun hd x ↦ by
      simp only [Set.mem_ofPred_eq, eval_hsEvalPoly]

private lemma dot3_sub_eq (n : Fin 3 → ℝ) (x a : EuclideanSpace ℝ (Fin 3)) :
    dot3 n (sub3 x a) = dot3 n (fun k ↦ x k) - dot3 n (fun k ↦ a k) := by
  simp only [dot3_eq_sum, sub3_coord]; ring

/-- Predicate `x = y` (`x` on LEFT, `y` on RIGHT) in `ℝ^4`. -/
private noncomputable def pred_eq3 :
    Semialg4Pred (fun (x y : EuclideanSpace ℝ (Fin 3)) ↦ x = y) := by
  have hsem : TauCeti.IsSemialgebraic
      (⋂ k : Fin 3, {z : Fin 4 ⊕ Fin 3 → ℝ |
        MvPolynomial.eval z (MvPolynomial.X (Sum.inl k.castSucc)) =
          MvPolynomial.eval z (MvPolynomial.X (Sum.inr k))}) :=
    TauCeti.IsSemialgebraic.iInter fun _ ↦ TauCeti.isSemialgebraic_eval_eq _ _
  refine (Semialg4Pred.of_isSemialgebraic hsem emb3 (fun y k ↦ y k)).congr fun x y ↦ ?_
  simp only [Set.mem_iInter, Set.mem_ofPred_eq, MvPolynomial.eval_X, Sum.elim_inl, Sum.elim_inr]
  constructor
  · intro h; ext k; have hk := h k; simpa [emb3_castSucc] using hk
  · intro h k; subst h; simp [emb3_castSucc]

/-- Predicate `x ∈ decodedLine c z` (`z ∈ ℝ^4` on LEFT, `x ∈ ℝ^3` on RIGHT). -/
private noncomputable def pred_pt_mem_decodedLine (c : Fin 3) :
    Semialg4Pred (fun (z : Fin 4 → ℝ) (x : EuclideanSpace ℝ (Fin 3)) ↦ x ∈ decodedLine c z) := by
  let p1 : MvPolynomial (Fin 4 ⊕ Fin 3) ℝ :=
    MvPolynomial.X (Sum.inr (c.succAbove 0)) -
      (MvPolynomial.X (Sum.inl 0) * MvPolynomial.X (Sum.inr c) + MvPolynomial.X (Sum.inl 1))
  let p2 : MvPolynomial (Fin 4 ⊕ Fin 3) ℝ :=
    MvPolynomial.X (Sum.inr (c.succAbove 1)) -
      (MvPolynomial.X (Sum.inl 2) * MvPolynomial.X (Sum.inr c) + MvPolynomial.X (Sum.inl 3))
  have hsem : TauCeti.IsSemialgebraic
      ({q | MvPolynomial.eval q p1 = 0} ∩ {q | MvPolynomial.eval q p2 = 0}) :=
    (TauCeti.isSemialgebraic_eval_eq_zero p1).inter (TauCeti.isSemialgebraic_eval_eq_zero p2)
  refine (Semialg4Pred.of_isSemialgebraic hsem id (fun x k ↦ x k)).congr fun z x ↦ ?_
  simp only [mem_decodedLine_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, p1, p2, map_sub, map_add,
    map_mul, MvPolynomial.eval_X, Sum.elim_inl, Sum.elim_inr, id_eq, sub_eq_zero]

/-- Predicate `x ∈ seg3 a b` (`(a, b)` on LEFT, `x` on RIGHT) in `ℝ^4`. -/
private noncomputable def pred_pt_in_left_seg3 :
    Semialg4Pred (fun (ab : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
      (x : EuclideanSpace ℝ (Fin 3)) ↦ x ∈ seg3 ab.1 ab.2) := by
  let P2 := EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)
  let eqCase := (Semialg4Pred.of_left (β := EuclideanSpace ℝ (Fin 3))
    fun ab : P2 ↦ ab.1 = ab.2).and (pred_eq3.comap (fun ab : P2 ↦ ab.1) id)
  let lineEx := Semialg4Pred.exists_fin fun c : Fin 3 ↦
    (Semialg4Pred.of_left (β := EuclideanSpace ℝ (Fin 3)) fun ab : P2 ↦ ab.1 c ≠ ab.2 c).and
      ((pred_pt_mem_decodedLine c).comap (fun ab : P2 ↦ lineCode c ab.1 ab.2) id)
  let h1 := pred_hs_nonneg.comap
    (fun ab : P2 ↦ (sub3 ab.2 ab.1, dot3 (sub3 ab.2 ab.1) (fun k ↦ ab.1 k))) id
  let h2 := pred_hs_nonneg.comap
    (fun ab : P2 ↦ (sub3 ab.1 ab.2, dot3 (sub3 ab.1 ab.2) (fun k ↦ ab.2 k))) id
  let neCase := (Semialg4Pred.of_left (β := EuclideanSpace ℝ (Fin 3))
    fun ab : P2 ↦ ab.1 ≠ ab.2).and (lineEx.and (h1.and h2))
  refine (eqCase.or neCase).congr fun ab x ↦ ?_
  by_cases hab : ab.1 = ab.2
  · have hseg : seg3 ab.1 ab.2 = {ab.1} := by
      ext y; rw [mem_seg3_iff]; simp only [hab, Set.mem_singleton_iff]
      constructor
      · rintro ⟨t, _, _, hco⟩; ext k; rw [hco k]; ring
      · rintro rfl; exact ⟨0, le_rfl, zero_le_one, fun k ↦ by ring⟩
    rw [hseg]
    simp only [Set.mem_singleton_iff, id_eq, ne_eq, hab, not_true_eq_false, false_and, or_false,
      true_and, eq_comm]
  · simp only [id_eq, ne_eq, hab, false_and, false_or, not_false_eq_true, true_and]
    simpa only [dot3_sub_eq] using (mem_seg3_of_ne_iff hab x).symm

/-- Predicate `x ∈ tri3 w` (`w` on LEFT, `x` on RIGHT) in `ℝ^4`. -/
private noncomputable def pred_pt_in_left_tri3 :
    Semialg4Pred (fun (w : Fin 3 → EuclideanSpace ℝ (Fin 3))
      (x : EuclideanSpace ℝ (Fin 3)) ↦ x ∈ tri3 w) := by
  let degCase := (Semialg4Pred.of_left fun w ↦ triNormal w = 0).and
    (Semialg4Pred.exists_fin fun i : Fin 3 ↦ Semialg4Pred.exists_fin fun j : Fin 3 ↦
      pred_pt_in_left_seg3.comap (fun w ↦ (w i, w j)) id)
  let hPlane := pred_hs_eq_zero.comap
    (fun w : Fin 3 → EuclideanSpace ℝ (Fin 3) ↦
      (triNormal w, dot3 (triNormal w) (fun k ↦ w 0 k))) id
  let hE0 := pred_hs_nonneg.comap
    (fun w : Fin 3 → EuclideanSpace ℝ (Fin 3) ↦
      let n := cross3 (triNormal w) (sub3 (w 2) (w 1))
      (n, dot3 n (fun k ↦ w 1 k))) id
  let hE1 := pred_hs_nonneg.comap
    (fun w : Fin 3 → EuclideanSpace ℝ (Fin 3) ↦
      let n := cross3 (triNormal w) (sub3 (w 0) (w 2))
      (n, dot3 n (fun k ↦ w 2 k))) id
  let hE2 := pred_hs_nonneg.comap
    (fun w : Fin 3 → EuclideanSpace ℝ (Fin 3) ↦
      let n := cross3 (triNormal w) (sub3 (w 1) (w 0))
      (n, dot3 n (fun k ↦ w 0 k))) id
  let ndegCase := (Semialg4Pred.of_left fun w ↦ triNormal w ≠ 0).and
    (hPlane.and (hE0.and (hE1.and hE2)))
  refine (degCase.or ndegCase).congr fun w x ↦ ?_
  by_cases hN : triNormal w = 0
  · simp only [id_eq, ne_eq, hN, true_and, not_true_eq_false, false_and, or_false]
    exact (mem_tri3_of_normal_eq_zero hN x).symm
  · simp only [id_eq, ne_eq, hN, false_and, false_or, not_false_eq_true, true_and]
    simpa only [triHeight_eq_dot3, dot3_sub_eq] using (mem_tri3_of_normal_ne_zero hN x).symm

/-- Predicate `x ∈ geomSimplex u` (`u` on LEFT, `x` on RIGHT) in `ℝ^4`. -/
private noncomputable def pred_pt_in_left_tet :
    Semialg4Pred (fun (u : Fin 4 → EuclideanSpace ℝ (Fin 3))
      (x : EuclideanSpace ℝ (Fin 3)) ↦ x ∈ geomSimplex u) := by
  let degCase := (Semialg4Pred.of_left fun u ↦ tetDet u = 0).and
    (Semialg4Pred.exists_fin fun i : Fin 4 ↦
      pred_pt_in_left_tri3.comap (fun u ↦ u ∘ i.succAbove) id)
  let n1 (u : Fin 4 → EuclideanSpace ℝ (Fin 3)) := cross3 (sub3 (u 2) (u 0)) (sub3 (u 3) (u 0))
  let n2 (u : Fin 4 → EuclideanSpace ℝ (Fin 3)) := cross3 (sub3 (u 3) (u 0)) (sub3 (u 1) (u 0))
  let n3 (u : Fin 4 → EuclideanSpace ℝ (Fin 3)) := cross3 (sub3 (u 1) (u 0)) (sub3 (u 2) (u 0))
  let n0 (u : Fin 4 → EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℝ := fun k ↦ -(n1 u k + n2 u k + n3 u k)
  let d0 (u : Fin 4 → EuclideanSpace ℝ (Fin 3)) : ℝ :=
    -(tetDet u + dot3 (fun k ↦ n1 u k + n2 u k + n3 u k) (fun k ↦ u 0 k))
  have hν0 : ∀ u x, dot3 (n0 u) (fun k ↦ x k) - d0 u =
      tetDet u - dot3 (n1 u) (sub3 x (u 0)) - dot3 (n2 u) (sub3 x (u 0)) -
        dot3 (n3 u) (sub3 x (u 0)) := fun u x ↦ by
    simp only [n0, d0, dot3_eq_sum, sub3_coord]; ring
  let posCase := (Semialg4Pred.of_left fun u ↦ 0 < tetDet u).and
    ((pred_hs_nonneg.comap (fun u ↦ (n0 u, d0 u)) id).and
      ((pred_hs_nonneg.comap (fun u ↦ (n1 u, dot3 (n1 u) (fun k ↦ u 0 k))) id).and
        ((pred_hs_nonneg.comap (fun u ↦ (n2 u, dot3 (n2 u) (fun k ↦ u 0 k))) id).and
          (pred_hs_nonneg.comap (fun u ↦ (n3 u, dot3 (n3 u) (fun k ↦ u 0 k))) id))))
  let negCase := (Semialg4Pred.of_left fun u ↦ tetDet u < 0).and
    ((pred_hs_nonpos.comap (fun u ↦ (n0 u, d0 u)) id).and
      ((pred_hs_nonpos.comap (fun u ↦ (n1 u, dot3 (n1 u) (fun k ↦ u 0 k))) id).and
        ((pred_hs_nonpos.comap (fun u ↦ (n2 u, dot3 (n2 u) (fun k ↦ u 0 k))) id).and
          (pred_hs_nonpos.comap (fun u ↦ (n3 u, dot3 (n3 u) (fun k ↦ u 0 k))) id))))
  refine (degCase.or (posCase.or negCase)).congr fun u x ↦ ?_
  by_cases hΔ : tetDet u = 0
  · simp only [id_eq, hΔ, lt_self_iff_false, false_and, or_self, or_false, true_and]
    exact (mem_geomSimplex3_of_det_eq_zero hΔ x).symm
  · simp only [id_eq, hΔ, false_and, false_or]
    simpa only [hν0, dot3_sub_eq, n1, n2, n3] using (mem_geomSimplex3_of_det_ne_zero hΔ x).symm

/-- Predicate `x ∈ geomSimplex v` (`x` on LEFT, `v` on RIGHT) in `ℝ^4` via Tarski–Seidenberg. -/
private noncomputable def pred_pt_in_right_tet :
    Semialg4Pred (fun (x : EuclideanSpace ℝ (Fin 3)) (v : Fin 4 → EuclideanSpace ℝ (Fin 3)) ↦
      x ∈ geomSimplex v) := by
  let σ := (Fin 4 ⊕ (Fin 4 × Fin 3)) ⊕ Fin 4
  let S_nn : Set (σ → ℝ) :=
    ⋂ i : Fin 4, {q | 0 ≤ MvPolynomial.eval q (MvPolynomial.X (Sum.inr i))}
  let S_sum : Set (σ → ℝ) :=
    {q | MvPolynomial.eval q (∑ i : Fin 4, MvPolynomial.X (Sum.inr i)) =
      MvPolynomial.eval q (1 : MvPolynomial σ ℝ)}
  let S_eq : Set (σ → ℝ) :=
    ⋂ c : Fin 3,
      {q | MvPolynomial.eval q
          (∑ i : Fin 4, MvPolynomial.X (Sum.inr i) * MvPolynomial.X (Sum.inl (Sum.inr (i, c)))) =
        MvPolynomial.eval q (MvPolynomial.X (Sum.inl (Sum.inl c.castSucc)))}
  have hsem : TauCeti.IsSemialgebraic
      {z : Fin 4 ⊕ (Fin 4 × Fin 3) → ℝ |
        ∃ w : Fin 4 → ℝ, Sum.elim z w ∈ (S_nn ∩ S_sum ∩ S_eq)} :=
    (((TauCeti.IsSemialgebraic.iInter fun _ ↦ TauCeti.isSemialgebraic_eval_nonneg _).inter
      (TauCeti.isSemialgebraic_eval_eq _ _)).inter
      (TauCeti.IsSemialgebraic.iInter fun _ ↦
        TauCeti.isSemialgebraic_eval_eq _ _)).setOf_exists_sumElim
  refine (Semialg4Pred.of_isSemialgebraic hsem emb3
    (fun v (p : Fin 4 × Fin 3) ↦ v p.1 p.2)).congr fun x v ↦ ?_
  rw [mem_geomSimplex_iff]
  simp only [S_nn, S_sum, S_eq, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
    map_sum, map_mul, map_one, MvPolynomial.eval_X]
  refine exists_congr fun w ↦ ?_
  have hco : (∀ c : Fin 3, ∑ i : Fin 4, w i * v i c = emb3 x c.castSucc) ↔
      (∀ c : Fin 3, ∑ i : Fin 4, w i * v i c = x c) :=
    forall_congr' fun c ↦ by simp [emb3_castSucc]
  tauto

/-- Predicate `x ∈ tri3 w` (`x` on LEFT, `w` on RIGHT) in `ℝ^4`. -/
private noncomputable def pred_pt_in_right_tri3 :
    Semialg4Pred (fun (x : EuclideanSpace ℝ (Fin 3)) (w : Fin 3 → EuclideanSpace ℝ (Fin 3)) ↦
      x ∈ tri3 w) :=
  pred_pt_in_right_tet.comap id (fun w ↦ ![w 0, w 1, w 2, w 0]) |>.congr fun x w ↦ by
    have hEq : Set.range (![w 0, w 1, w 2, w 0] : Fin 4 → _) = Set.range w := by
      ext y; simp only [Set.mem_range]
      constructor
      · rintro ⟨i, rfl⟩; fin_cases i
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨0, rfl⟩
      · rintro ⟨i, rfl⟩; fin_cases i
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
    simp only [geomSimplex_eq_convexHull, tri3_eq_convexHull, hEq, id_eq]

/-- Predicate `x ∈ seg3 a b` (`x` on LEFT, `(a, b)` on RIGHT) in `ℝ^4`. -/
private noncomputable def pred_pt_in_right_seg3 :
    Semialg4Pred (fun (x : EuclideanSpace ℝ (Fin 3))
      (ab : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ↦ x ∈ seg3 ab.1 ab.2) :=
  pred_pt_in_right_tri3.comap id (fun ab ↦ ![ab.1, ab.2, ab.1]) |>.congr fun x ab ↦ by
    have hEq : Set.range (![ab.1, ab.2, ab.1] : Fin 3 → _) = Set.range ![ab.1, ab.2] := by
      ext y; simp only [Set.mem_range]
      constructor
      · rintro ⟨i, rfl⟩; fin_cases i
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨0, rfl⟩
      · rintro ⟨i, rfl⟩; fin_cases i
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
    simp only [tri3_eq_convexHull, seg3_eq_convexHull, hEq, id_eq]

/-- Predicate `(decodedLine c z ∩ seg3 a b).Nonempty` (`z ∈ ℝ^4` on LEFT, `(a, b)` on RIGHT). -/
private noncomputable def pred_decodedLine_inter_seg3 (c : Fin 3) :
    Semialg4Pred (fun (z : Fin 4 → ℝ)
      (ab : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ↦
      (decodedLine c z ∩ seg3 ab.1 ab.2).Nonempty) := by
  let σ := (Fin 4 ⊕ (Fin 2 × Fin 3)) ⊕ Fin 1
  let coordP (k : Fin 3) : MvPolynomial σ ℝ :=
    (1 - MvPolynomial.X (Sum.inr 0)) * MvPolynomial.X (Sum.inl (Sum.inr (0, k))) +
      MvPolynomial.X (Sum.inr 0) * MvPolynomial.X (Sum.inl (Sum.inr (1, k)))
  let S_01 : Set (σ → ℝ) :=
    {q | 0 ≤ MvPolynomial.eval q (MvPolynomial.X (Sum.inr 0))} ∩
    {q | MvPolynomial.eval q (MvPolynomial.X (Sum.inr 0)) ≤ MvPolynomial.eval q 1}
  let S_line : Set (σ → ℝ) :=
    {q | MvPolynomial.eval q (coordP (c.succAbove 0)) =
      MvPolynomial.eval q (MvPolynomial.X (Sum.inl (Sum.inl 0)) * coordP c +
        MvPolynomial.X (Sum.inl (Sum.inl 1)))} ∩
    {q | MvPolynomial.eval q (coordP (c.succAbove 1)) =
      MvPolynomial.eval q (MvPolynomial.X (Sum.inl (Sum.inl 2)) * coordP c +
        MvPolynomial.X (Sum.inl (Sum.inl 3)))}
  have hsem : TauCeti.IsSemialgebraic
      {z : Fin 4 ⊕ (Fin 2 × Fin 3) → ℝ | ∃ w : Fin 1 → ℝ, Sum.elim z w ∈ S_01 ∩ S_line} :=
    (((TauCeti.isSemialgebraic_eval_nonneg _).inter (TauCeti.isSemialgebraic_eval_le _ _)).inter
      ((TauCeti.isSemialgebraic_eval_eq _ _).inter
        (TauCeti.isSemialgebraic_eval_eq _ _))).setOf_exists_sumElim
  refine (Semialg4Pred.of_isSemialgebraic hsem id
    (fun ab (p : Fin 2 × Fin 3) ↦
      match p.1 with | 0 => ab.1 p.2 | 1 => ab.2 p.2)).congr fun z ab ↦ ?_
  simp only [S_01, S_line, coordP, Set.mem_inter_iff, Set.mem_ofPred_eq, map_add, map_sub,
    map_mul, map_one, MvPolynomial.eval_X, id_eq]
  constructor
  · rintro ⟨w, ⟨hw0, hw1⟩, h1, h2⟩
    let x : EuclideanSpace ℝ (Fin 3) :=
      WithLp.toLp 2 fun k ↦ (1 - w 0) * ab.1 k + w 0 * ab.2 k
    exact ⟨x, ⟨h1, h2⟩, (mem_seg3_iff ab.1 ab.2 x).mpr ⟨w 0, hw0, hw1, fun _ ↦ rfl⟩⟩
  · rintro ⟨x, ⟨h1, h2⟩, hxab⟩
    rw [mem_seg3_iff] at hxab
    obtain ⟨t, ht0, ht1, hxt⟩ := hxab
    refine ⟨fun _ ↦ t, ⟨ht0, ht1⟩, ?_, ?_⟩
    · change (1 - t) * ab.1 (c.succAbove 0) + t * ab.2 (c.succAbove 0) =
        z 0 * ((1 - t) * ab.1 c + t * ab.2 c) + z 1
      rw [← hxt (c.succAbove 0), ← hxt c]; exact h1
    · change (1 - t) * ab.1 (c.succAbove 1) + t * ab.2 (c.succAbove 1) =
        z 2 * ((1 - t) * ab.1 c + t * ab.2 c) + z 3
      rw [← hxt (c.succAbove 1), ← hxt c]; exact h2

/-- Predicate `(decodedLine c z ∩ tri3 w).Nonempty` (`z ∈ ℝ^4` on LEFT, `w` on RIGHT). -/
private noncomputable def pred_decodedLine_inter_tri3 (c : Fin 3) :
    Semialg4Pred (fun (z : Fin 4 → ℝ) (w : Fin 3 → EuclideanSpace ℝ (Fin 3)) ↦
      (decodedLine c z ∩ tri3 w).Nonempty) := by
  let σ := (Fin 4 ⊕ (Fin 3 × Fin 3)) ⊕ Fin 3
  let coordP (k : Fin 3) : MvPolynomial σ ℝ :=
    ∑ i : Fin 3, MvPolynomial.X (Sum.inr i) * MvPolynomial.X (Sum.inl (Sum.inr (i, k)))
  let S_nn : Set (σ → ℝ) :=
    ⋂ i : Fin 3, {q | 0 ≤ MvPolynomial.eval q (MvPolynomial.X (Sum.inr i))}
  let S_sum : Set (σ → ℝ) :=
    {q | MvPolynomial.eval q (∑ i : Fin 3, MvPolynomial.X (Sum.inr i)) = MvPolynomial.eval q 1}
  let S_line : Set (σ → ℝ) :=
    {q | MvPolynomial.eval q (coordP (c.succAbove 0)) =
      MvPolynomial.eval q (MvPolynomial.X (Sum.inl (Sum.inl 0)) * coordP c +
        MvPolynomial.X (Sum.inl (Sum.inl 1)))} ∩
    {q | MvPolynomial.eval q (coordP (c.succAbove 1)) =
      MvPolynomial.eval q (MvPolynomial.X (Sum.inl (Sum.inl 2)) * coordP c +
        MvPolynomial.X (Sum.inl (Sum.inl 3)))}
  have hsem : TauCeti.IsSemialgebraic
      {z : Fin 4 ⊕ (Fin 3 × Fin 3) → ℝ |
        ∃ μ : Fin 3 → ℝ, Sum.elim z μ ∈ S_nn ∩ S_sum ∩ S_line} :=
    (((TauCeti.IsSemialgebraic.iInter fun _ ↦ TauCeti.isSemialgebraic_eval_nonneg _).inter
      (TauCeti.isSemialgebraic_eval_eq _ _)).inter
      ((TauCeti.isSemialgebraic_eval_eq _ _).inter
        (TauCeti.isSemialgebraic_eval_eq _ _))).setOf_exists_sumElim
  refine (Semialg4Pred.of_isSemialgebraic hsem id
    (fun w (p : Fin 3 × Fin 3) ↦ w p.1 p.2)).congr fun z w ↦ ?_
  simp only [S_nn, S_sum, S_line, coordP, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
    map_sum, map_add, map_mul, map_one, MvPolynomial.eval_X, id_eq]
  constructor
  · rintro ⟨μ, ⟨hnn, hsum⟩, h1, h2⟩
    let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun k ↦ ∑ i : Fin 3, μ i * w i k
    exact ⟨x, ⟨h1, h2⟩, (mem_convexHull_range_fin_iff w x).mpr ⟨μ, hnn, hsum, fun _ ↦ rfl⟩⟩
  · rintro ⟨x, ⟨h1, h2⟩, hxw⟩
    rw [tri3_eq_convexHull, mem_convexHull_range_fin_iff] at hxw
    obtain ⟨μ, hnn, hsum, hco⟩ := hxw
    refine ⟨μ, ⟨hnn, hsum⟩, ?_, ?_⟩
    · change ∑ i : Fin 3, μ i * w i (c.succAbove 0) =
        z 0 * (∑ i : Fin 3, μ i * w i c) + z 1
      rw [hco (c.succAbove 0), hco c]; exact h1
    · change ∑ i : Fin 3, μ i * w i (c.succAbove 1) =
        z 2 * (∑ i : Fin 3, μ i * w i c) + z 3
      rw [hco (c.succAbove 1), hco c]; exact h2

/-- Helper for `segPlane a b c x` signs (`x` on LEFT, `(a, b)` on RIGHT) in `ℝ^4`. -/
private noncomputable def segPlanePoly (c : Fin 3) :
    MvPolynomial (Fin 4 ⊕ (Fin 2 × Fin 3)) ℝ :=
  let a (k : Fin 3) : MvPolynomial (Fin 4 ⊕ (Fin 2 × Fin 3)) ℝ :=
    MvPolynomial.X (Sum.inr (0, k))
  let b (k : Fin 3) : MvPolynomial (Fin 4 ⊕ (Fin 2 × Fin 3)) ℝ :=
    MvPolynomial.X (Sum.inr (1, k))
  let x (k : Fin 3) : MvPolynomial (Fin 4 ⊕ (Fin 2 × Fin 3)) ℝ :=
    MvPolynomial.X (Sum.inl k.castSucc)
  match c with
  | 0 => (b 2 - a 2) * (x 1 - a 1) - (b 1 - a 1) * (x 2 - a 2)
  | 1 => (b 0 - a 0) * (x 2 - a 2) - (b 2 - a 2) * (x 0 - a 0)
  | 2 => (b 1 - a 1) * (x 0 - a 0) - (b 0 - a 0) * (x 1 - a 1)

private lemma eval_segPlanePoly (c : Fin 3) (x a b : EuclideanSpace ℝ (Fin 3)) :
    MvPolynomial.eval (Sum.elim (emb3 x) (fun p : Fin 2 × Fin 3 ↦ if p.1 = 0 then a p.2 else b p.2))
      (segPlanePoly c) = segPlane a b c x := by
  fin_cases c <;>
    simp only [segPlanePoly, segPlane_eq_dot3, dot3_eq_sum, cross3_zero, cross3_one, cross3_two,
      sub3_coord, emb3_castSucc, Pi.single_apply, map_sub, map_mul, MvPolynomial.eval_X,
      Sum.elim_inl, Sum.elim_inr, ↓reduceIte, Fin.one_eq_zero_iff] <;> norm_num <;> ring

private noncomputable def pred_segPlane_opp (c : Fin 3) :
    Semialg4Pred (fun (pq ab : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ↦
      (segPlane ab.1 ab.2 c pq.1 < 0 ∧ 0 ≤ segPlane ab.1 ab.2 c pq.2) ∨
      (segPlane ab.1 ab.2 c pq.1 ≤ 0 ∧ 0 < segPlane ab.1 ab.2 c pq.2) ∨
      (0 < segPlane ab.1 ab.2 c pq.1 ∧ segPlane ab.1 ab.2 c pq.2 ≤ 0) ∨
      (0 ≤ segPlane ab.1 ab.2 c pq.1 ∧ segPlane ab.1 ab.2 c pq.2 < 0)) := by
  let P2 := EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)
  let g (ab : P2) : Fin 2 × Fin 3 → ℝ := fun p ↦ if p.1 = 0 then ab.1 p.2 else ab.2 p.2
  let lt0 : Semialg4Pred (fun (x : EuclideanSpace ℝ (Fin 3)) (ab : P2) ↦
      segPlane ab.1 ab.2 c x < 0) :=
    (Semialg4Pred.of_isSemialgebraic
      (TauCeti.isSemialgebraic_eval_neg (segPlanePoly c)) emb3 g).congr fun x ab ↦ by
        simp only [Set.mem_ofPred_eq, g, eval_segPlanePoly]
  let le0 : Semialg4Pred (fun (x : EuclideanSpace ℝ (Fin 3)) (ab : P2) ↦
      segPlane ab.1 ab.2 c x ≤ 0) :=
    (Semialg4Pred.of_isSemialgebraic
      (TauCeti.isSemialgebraic_eval_nonpos (segPlanePoly c)) emb3 g).congr fun x ab ↦ by
        simp only [Set.mem_ofPred_eq, g, eval_segPlanePoly]
  let gt0 : Semialg4Pred (fun (x : EuclideanSpace ℝ (Fin 3)) (ab : P2) ↦
      0 < segPlane ab.1 ab.2 c x) :=
    (Semialg4Pred.of_isSemialgebraic
      (TauCeti.isSemialgebraic_eval_pos (segPlanePoly c)) emb3 g).congr fun x ab ↦ by
        simp only [Set.mem_ofPred_eq, g, eval_segPlanePoly]
  let ge0 : Semialg4Pred (fun (x : EuclideanSpace ℝ (Fin 3)) (ab : P2) ↦
      0 ≤ segPlane ab.1 ab.2 c x) :=
    (Semialg4Pred.of_isSemialgebraic
      (TauCeti.isSemialgebraic_eval_nonneg (segPlanePoly c)) emb3 g).congr fun x ab ↦ by
        simp only [Set.mem_ofPred_eq, g, eval_segPlanePoly]
  exact (((lt0.comap (fun pq : P2 ↦ pq.1) id).and (ge0.comap (fun pq : P2 ↦ pq.2) id)).or
    ((((le0.comap (fun pq : P2 ↦ pq.1) id).and (gt0.comap (fun pq : P2 ↦ pq.2) id)).or
      ((((gt0.comap (fun pq : P2 ↦ pq.1) id).and (le0.comap (fun pq : P2 ↦ pq.2) id)).or
        ((ge0.comap (fun pq : P2 ↦ pq.1) id).and (lt0.comap (fun pq : P2 ↦ pq.2) id))))))).congr
    fun _ _ ↦ by simp only [id_eq]

/-- Predicate `(seg3 pq.1 pq.2 ∩ seg3 ab.1 ab.2).Nonempty` in `ℝ^4`! -/
private noncomputable def pred_seg3_inter_seg3 :
    Semialg4Pred (fun (pq ab : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ↦
      (seg3 pq.1 pq.2 ∩ seg3 ab.1 ab.2).Nonempty) := by
  let P2 := EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)
  let pIn := pred_pt_in_right_seg3.comap (fun pq : P2 ↦ pq.1) id
  let qIn := pred_pt_in_right_seg3.comap (fun pq : P2 ↦ pq.2) id
  let aIn := pred_pt_in_left_seg3.comap id (fun ab : P2 ↦ ab.1)
  let bIn := pred_pt_in_left_seg3.comap id (fun ab : P2 ↦ ab.2)
  let lineCross := Semialg4Pred.exists_fin fun c : Fin 3 ↦
    (Semialg4Pred.exists_fin fun k : Fin 3 ↦
      (Semialg4Pred.of_left (β := P2) fun pq : P2 ↦ pq.1 k ≠ pq.2 k).and
        ((pred_decodedLine_inter_seg3 k).comap (fun pq : P2 ↦ lineCode k pq.1 pq.2) id)).and
      (pred_segPlane_opp c)
  refine (pIn.or (qIn.or (aIn.or (bIn.or lineCross)))).congr fun pq ab ↦ ?_
  rw [seg3_inter_seg3_iff]
  simp only [id_eq]
  refine or_congr_right (or_congr_right (or_congr_right (or_congr_right (exists_congr fun c ↦ ?_))))
  constructor
  · rintro ⟨⟨k, hne, hdec⟩, hopp⟩
    rw [decodedLine_lineCode hne] at hdec
    exact ⟨hdec, hopp⟩
  · rintro ⟨hl, hopp⟩
    have hne_pq : pq.1 ≠ pq.2 := by
      intro hEq; rw [hEq] at hopp
      rcases hopp with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
    have ⟨k, hk⟩ : ∃ k : Fin 3, pq.1 k ≠ pq.2 k := by
      by_contra hall; push Not at hall; exact hne_pq (by ext k; exact hall k)
    exact ⟨⟨k, hk, by rwa [decodedLine_lineCode hk]⟩, hopp⟩

/-- Polynomial for `triHeight w x` with `x` on LEFT (`emb3 x`) and `w` on RIGHT. -/
private noncomputable def triHeightRightPoly : MvPolynomial (Fin 4 ⊕ (Fin 3 × Fin 3)) ℝ :=
  let w (i k : Fin 3) : MvPolynomial (Fin 4 ⊕ (Fin 3 × Fin 3)) ℝ :=
    MvPolynomial.X (Sum.inr (i, k))
  let x (k : Fin 3) : MvPolynomial (Fin 4 ⊕ (Fin 3 × Fin 3)) ℝ :=
    MvPolynomial.X (Sum.inl k.castSucc)
  let e1 (k : Fin 3) := w 1 k - w 0 k
  let e2 (k : Fin 3) := w 2 k - w 0 k
  (e1 1 * e2 2 - e1 2 * e2 1) * (x 0 - w 0 0) +
  (e1 2 * e2 0 - e1 0 * e2 2) * (x 1 - w 0 1) +
  (e1 0 * e2 1 - e1 1 * e2 0) * (x 2 - w 0 2)

private lemma eval_triHeightRightPoly (x : EuclideanSpace ℝ (Fin 3))
    (w : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    MvPolynomial.eval (Sum.elim (emb3 x) (fun p : Fin 3 × Fin 3 ↦ w p.1 p.2))
      triHeightRightPoly = triHeight w x := by
  simp only [triHeightRightPoly, triHeight_eq_dot3, triNormal_eq_cross3, dot3_eq_sum,
    cross3_zero, cross3_one, cross3_two, sub3_coord, emb3_castSucc,
    map_add, map_sub, map_mul, MvPolynomial.eval_X, Sum.elim_inl, Sum.elim_inr]

/-- Predicate `(seg3 pq.1 pq.2 ∩ tri3 w).Nonempty` (`pq` on LEFT, `w` on RIGHT) in `ℝ^4`! -/
private noncomputable def pred_seg3_inter_tri3 :
    Semialg4Pred (fun (pq : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
      (w : Fin 3 → EuclideanSpace ℝ (Fin 3)) ↦ (seg3 pq.1 pq.2 ∩ tri3 w).Nonempty) := by
  let P2 := EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)
  let Tri := Fin 3 → EuclideanSpace ℝ (Fin 3)
  let g (w : Tri) : Fin 3 × Fin 3 → ℝ := fun p ↦ w p.1 p.2
  let lt0 : Semialg4Pred (fun (x : EuclideanSpace ℝ (Fin 3)) (w : Tri) ↦ triHeight w x < 0) :=
    (Semialg4Pred.of_isSemialgebraic
      (TauCeti.isSemialgebraic_eval_neg triHeightRightPoly) emb3 g).congr fun x w ↦ by
        simp only [Set.mem_ofPred_eq, g, eval_triHeightRightPoly]
  let le0 : Semialg4Pred (fun (x : EuclideanSpace ℝ (Fin 3)) (w : Tri) ↦ triHeight w x ≤ 0) :=
    (Semialg4Pred.of_isSemialgebraic
      (TauCeti.isSemialgebraic_eval_nonpos triHeightRightPoly) emb3 g).congr fun x w ↦ by
        simp only [Set.mem_ofPred_eq, g, eval_triHeightRightPoly]
  let gt0 : Semialg4Pred (fun (x : EuclideanSpace ℝ (Fin 3)) (w : Tri) ↦ 0 < triHeight w x) :=
    (Semialg4Pred.of_isSemialgebraic
      (TauCeti.isSemialgebraic_eval_pos triHeightRightPoly) emb3 g).congr fun x w ↦ by
        simp only [Set.mem_ofPred_eq, g, eval_triHeightRightPoly]
  let ge0 : Semialg4Pred (fun (x : EuclideanSpace ℝ (Fin 3)) (w : Tri) ↦ 0 ≤ triHeight w x) :=
    (Semialg4Pred.of_isSemialgebraic
      (TauCeti.isSemialgebraic_eval_nonneg triHeightRightPoly) emb3 g).congr fun x w ↦ by
        simp only [Set.mem_ofPred_eq, g, eval_triHeightRightPoly]
  let oppH := ((lt0.comap (fun pq : P2 ↦ pq.1) id).and (ge0.comap (fun pq : P2 ↦ pq.2) id)).or
    (((le0.comap (fun pq : P2 ↦ pq.1) id).and (gt0.comap (fun pq : P2 ↦ pq.2) id)).or
      (((gt0.comap (fun pq : P2 ↦ pq.1) id).and (le0.comap (fun pq : P2 ↦ pq.2) id)).or
        ((ge0.comap (fun pq : P2 ↦ pq.1) id).and (lt0.comap (fun pq : P2 ↦ pq.2) id))))
  let lineEx := Semialg4Pred.exists_fin fun k : Fin 3 ↦
    (Semialg4Pred.of_left (β := Tri) fun pq : P2 ↦ pq.1 k ≠ pq.2 k).and
      ((pred_decodedLine_inter_tri3 k).comap (fun pq : P2 ↦ lineCode k pq.1 pq.2) id)
  let edgeEx := Semialg4Pred.exists_fin fun i : Fin 3 ↦ Semialg4Pred.exists_fin fun j : Fin 3 ↦
    pred_seg3_inter_seg3.comap id (fun w : Tri ↦ (w i, w j))
  refine ((pred_pt_in_right_tri3.comap (fun pq : P2 ↦ pq.1) id).or
    ((pred_pt_in_right_tri3.comap (fun pq : P2 ↦ pq.2) id).or
      ((lineEx.and oppH).or edgeEx))).congr fun pq w ↦ ?_
  rw [seg3_inter_tri3_iff]
  simp only [id_eq]
  refine or_congr_right (or_congr_right (or_congr_left ?_))
  constructor
  · rintro ⟨⟨k, hne, hdec⟩, hopp⟩
    rw [decodedLine_lineCode hne] at hdec
    exact ⟨hdec, hopp⟩
  · rintro ⟨hl, hopp⟩
    have hne_pq : pq.1 ≠ pq.2 := by
      intro hEq; rw [hEq] at hopp
      rcases hopp with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
    have ⟨k, hk⟩ : ∃ k : Fin 3, pq.1 k ≠ pq.2 k := by
      by_contra hall; push Not at hall; exact hne_pq (by ext k; exact hall k)
    exact ⟨⟨k, hk, by rwa [decodedLine_lineCode hk]⟩, hopp⟩

/-- Plücker polynomial `det3 (dirVec c z) (p - basePt c z) (q - p)` (`z ∈ ℝ^4` on LEFT, `(p, q)`
on RIGHT). -/
private noncomputable def pluckerPoly (c : Fin 3) :
    MvPolynomial (Fin 4 ⊕ (Fin 2 × Fin 3)) ℝ :=
  let d : Fin 3 → MvPolynomial (Fin 4 ⊕ (Fin 2 × Fin 3)) ℝ :=
    match c with
    | 0 => fun k ↦ match k with
        | 0 => 1 | 1 => MvPolynomial.X (Sum.inl 0) | 2 => MvPolynomial.X (Sum.inl 2)
    | 1 => fun k ↦ match k with
        | 0 => MvPolynomial.X (Sum.inl 0) | 1 => 1 | 2 => MvPolynomial.X (Sum.inl 2)
    | 2 => fun k ↦ match k with
        | 0 => MvPolynomial.X (Sum.inl 0) | 1 => MvPolynomial.X (Sum.inl 2) | 2 => 1
  let b0 : Fin 3 → MvPolynomial (Fin 4 ⊕ (Fin 2 × Fin 3)) ℝ :=
    match c with
    | 0 => fun k ↦ match k with
        | 0 => 0 | 1 => MvPolynomial.X (Sum.inl 1) | 2 => MvPolynomial.X (Sum.inl 3)
    | 1 => fun k ↦ match k with
        | 0 => MvPolynomial.X (Sum.inl 1) | 1 => 0 | 2 => MvPolynomial.X (Sum.inl 3)
    | 2 => fun k ↦ match k with
        | 0 => MvPolynomial.X (Sum.inl 1) | 1 => MvPolynomial.X (Sum.inl 3) | 2 => 0
  let p (k : Fin 3) : MvPolynomial (Fin 4 ⊕ (Fin 2 × Fin 3)) ℝ :=
    MvPolynomial.X (Sum.inr (0, k))
  let q (k : Fin 3) : MvPolynomial (Fin 4 ⊕ (Fin 2 × Fin 3)) ℝ :=
    MvPolynomial.X (Sum.inr (1, k))
  let u (k : Fin 3) := p k - b0 k
  let v (k : Fin 3) := q k - p k
  (d 1 * u 2 - d 2 * u 1) * v 0 + (d 2 * u 0 - d 0 * u 2) * v 1 + (d 0 * u 1 - d 1 * u 0) * v 2

private lemma eval_pluckerPoly (c : Fin 3) (z : Fin 4 → ℝ) (p q : EuclideanSpace ℝ (Fin 3)) :
    MvPolynomial.eval
      (Sum.elim z (fun r : Fin 2 × Fin 3 ↦ match r.1 with | 0 => p r.2 | 1 => q r.2))
      (pluckerPoly c) =
      det3 (dirVec c z) (fun i ↦ p i - basePt c z i) (sub3 q p) := by
  match c with
  | 0 =>
    simp only [pluckerPoly, det3_eq_dot3_cross3, dot3_eq_sum, cross3_zero, cross3_one, cross3_two,
      dirVec_zero_coord, basePt_zero_coord, sub3_coord,
      map_add, map_sub, map_mul, map_one, map_zero, MvPolynomial.eval_X,
      Sum.elim_inl, Sum.elim_inr]
  | 1 =>
    simp only [pluckerPoly, det3_eq_dot3_cross3, dot3_eq_sum, cross3_zero, cross3_one, cross3_two,
      dirVec_one_coord, basePt_one_coord, sub3_coord,
      map_add, map_sub, map_mul, map_one, map_zero, MvPolynomial.eval_X,
      Sum.elim_inl, Sum.elim_inr]
  | 2 =>
    simp only [pluckerPoly, det3_eq_dot3_cross3, dot3_eq_sum, cross3_zero, cross3_one, cross3_two,
      dirVec_two_coord, basePt_two_coord, sub3_coord,
      map_add, map_sub, map_mul, map_one, map_zero, MvPolynomial.eval_X,
      Sum.elim_inl, Sum.elim_inr]

/-- Predicate `0 ≤ det3 (b - a) (p - a) (q - p)` assuming `a ≠ b` (`(a, b)` on LEFT, `(p, q)` on
RIGHT) in `ℝ^4`, via Plücker line coordinates. -/
private noncomputable def pred_plucker_nonneg :
    Semialg4Pred (fun (ab pq : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ↦
      ab.1 ≠ ab.2 ∧ 0 ≤ det3 (sub3 ab.2 ab.1) (sub3 pq.1 ab.1) (sub3 pq.2 pq.1)) := by
  let P2 := EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)
  let g (pq : P2) : Fin 2 × Fin 3 → ℝ :=
    fun r ↦ match r.1 with | 0 => pq.1 r.2 | 1 => pq.2 r.2
  let ex := Semialg4Pred.exists_fin fun c : Fin 3 ↦
    let plGe : Semialg4Pred (fun (ab pq : P2) ↦
        0 ≤ det3 (dirVec c (lineCode c ab.1 ab.2))
          (fun i ↦ pq.1 i - basePt c (lineCode c ab.1 ab.2) i) (sub3 pq.2 pq.1)) :=
      (Semialg4Pred.of_isSemialgebraic
        (TauCeti.isSemialgebraic_eval_nonneg (pluckerPoly c))
        (fun ab : P2 ↦ lineCode c ab.1 ab.2) g).congr fun ab pq ↦ by
          simp only [Set.mem_ofPred_eq, g, eval_pluckerPoly]
    let plLe : Semialg4Pred (fun (ab pq : P2) ↦
        det3 (dirVec c (lineCode c ab.1 ab.2))
          (fun i ↦ pq.1 i - basePt c (lineCode c ab.1 ab.2) i) (sub3 pq.2 pq.1) ≤ 0) :=
      (Semialg4Pred.of_isSemialgebraic
        (TauCeti.isSemialgebraic_eval_nonpos (pluckerPoly c))
        (fun ab : P2 ↦ lineCode c ab.1 ab.2) g).congr fun ab pq ↦ by
          simp only [Set.mem_ofPred_eq, g, eval_pluckerPoly]
    ((Semialg4Pred.of_left (β := P2) fun ab : P2 ↦ ab.1 c < ab.2 c).and plGe).or
      ((Semialg4Pred.of_left (β := P2) fun ab : P2 ↦ ab.2 c < ab.1 c).and plLe)
  refine ex.congr fun ab pq ↦ ?_
  constructor
  · rintro ⟨c, ⟨hlt, hnn⟩ | ⟨hgt, hnp⟩⟩
    · have hne : ab.1 c ≠ ab.2 c := ne_of_lt hlt
      refine ⟨fun hEq ↦ hne (congrFun (congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ (z : Fin 3 → ℝ))
        hEq) c), ?_⟩
      rw [plucker_lineCode hne]
      exact mul_nonneg (by linarith) hnn
    · have hne : ab.1 c ≠ ab.2 c := ne_of_gt hgt
      refine ⟨fun hEq ↦ hne (congrFun (congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ (z : Fin 3 → ℝ))
        hEq) c), ?_⟩
      rw [plucker_lineCode hne]
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) hnp
  · rintro ⟨hab, hnn⟩
    have ⟨c, hc⟩ : ∃ c : Fin 3, ab.1 c ≠ ab.2 c := by
      by_contra hall; push Not at hall; exact hab (by ext k; exact hall k)
    rw [plucker_lineCode hc] at hnn
    refine ⟨c, ?_⟩
    rcases lt_or_gt_of_ne hc with hlt | hgt
    · left; exact ⟨hlt, nonneg_of_mul_nonneg_right hnn (by linarith)⟩
    · right; exact ⟨hgt, nonpos_of_mul_nonneg_right hnn (by linarith)⟩

private noncomputable def pred_plucker_nonpos :
    Semialg4Pred (fun (ab pq : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ↦
      ab.1 ≠ ab.2 ∧ det3 (sub3 ab.2 ab.1) (sub3 pq.1 ab.1) (sub3 pq.2 pq.1) ≤ 0) := by
  let P2 := EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)
  let g (pq : P2) : Fin 2 × Fin 3 → ℝ :=
    fun r ↦ match r.1 with | 0 => pq.1 r.2 | 1 => pq.2 r.2
  let ex := Semialg4Pred.exists_fin fun c : Fin 3 ↦
    let plLe : Semialg4Pred (fun (ab pq : P2) ↦
        det3 (dirVec c (lineCode c ab.1 ab.2))
          (fun i ↦ pq.1 i - basePt c (lineCode c ab.1 ab.2) i) (sub3 pq.2 pq.1) ≤ 0) :=
      (Semialg4Pred.of_isSemialgebraic
        (TauCeti.isSemialgebraic_eval_nonpos (pluckerPoly c))
        (fun ab : P2 ↦ lineCode c ab.1 ab.2) g).congr fun ab pq ↦ by
          simp only [Set.mem_ofPred_eq, g, eval_pluckerPoly]
    let plGe : Semialg4Pred (fun (ab pq : P2) ↦
        0 ≤ det3 (dirVec c (lineCode c ab.1 ab.2))
          (fun i ↦ pq.1 i - basePt c (lineCode c ab.1 ab.2) i) (sub3 pq.2 pq.1)) :=
      (Semialg4Pred.of_isSemialgebraic
        (TauCeti.isSemialgebraic_eval_nonneg (pluckerPoly c))
        (fun ab : P2 ↦ lineCode c ab.1 ab.2) g).congr fun ab pq ↦ by
          simp only [Set.mem_ofPred_eq, g, eval_pluckerPoly]
    ((Semialg4Pred.of_left (β := P2) fun ab : P2 ↦ ab.1 c < ab.2 c).and plLe).or
      ((Semialg4Pred.of_left (β := P2) fun ab : P2 ↦ ab.2 c < ab.1 c).and plGe)
  refine ex.congr fun ab pq ↦ ?_
  constructor
  · rintro ⟨c, ⟨hlt, hnp⟩ | ⟨hgt, hnn⟩⟩
    · have hne : ab.1 c ≠ ab.2 c := ne_of_lt hlt
      refine ⟨fun hEq ↦ hne (congrFun (congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ (z : Fin 3 → ℝ))
        hEq) c), ?_⟩
      rw [plucker_lineCode hne]
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith) hnp
    · have hne : ab.1 c ≠ ab.2 c := ne_of_gt hgt
      refine ⟨fun hEq ↦ hne (congrFun (congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ (z : Fin 3 → ℝ))
        hEq) c), ?_⟩
      rw [plucker_lineCode hne]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hnn
  · rintro ⟨hab, hnp⟩
    have ⟨c, hc⟩ : ∃ c : Fin 3, ab.1 c ≠ ab.2 c := by
      by_contra hall; push Not at hall; exact hab (by ext k; exact hall k)
    rw [plucker_lineCode hc] at hnp
    refine ⟨c, ?_⟩
    rcases lt_or_gt_of_ne hc with hlt | hgt
    · left; exact ⟨hlt, nonpos_of_mul_nonpos_right hnp (by linarith)⟩
    · right; exact ⟨hgt, nonneg_of_mul_nonpos_right hnp (by linarith)⟩

/-- Predicate `(tri3 w ∩ seg3 pq.1 pq.2).Nonempty` (`w` on LEFT, `pq` on RIGHT) in `ℝ^4`! -/
private noncomputable def pred_tri3_inter_seg3 :
    Semialg4Pred (fun (w : Fin 3 → EuclideanSpace ℝ (Fin 3))
      (pq : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ↦
      (tri3 w ∩ seg3 pq.1 pq.2).Nonempty) := by
  let P2 := EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)
  let Tri := Fin 3 → EuclideanSpace ℝ (Fin 3)
  let wHs (w : Tri) : (Fin 3 → ℝ) × ℝ := (triNormal w, dot3 (triNormal w) (fun k ↦ w 0 k))
  let hpLt := pred_hs_neg.comap wHs (fun pq : P2 ↦ pq.1)
  let hpLe := pred_hs_nonpos.comap wHs (fun pq : P2 ↦ pq.1)
  let hpGt := pred_hs_pos.comap wHs (fun pq : P2 ↦ pq.1)
  let hpGe := pred_hs_nonneg.comap wHs (fun pq : P2 ↦ pq.1)
  let hqLt := pred_hs_neg.comap wHs (fun pq : P2 ↦ pq.2)
  let hqLe := pred_hs_nonpos.comap wHs (fun pq : P2 ↦ pq.2)
  let hqGt := pred_hs_pos.comap wHs (fun pq : P2 ↦ pq.2)
  let hqGe := pred_hs_nonneg.comap wHs (fun pq : P2 ↦ pq.2)
  let pIn := pred_pt_in_left_tri3.comap id (fun pq : P2 ↦ pq.1)
  let qIn := pred_pt_in_left_tri3.comap id (fun pq : P2 ↦ pq.2)
  let plPos :=
    (pred_plucker_nonneg.comap (fun w : Tri ↦ (w 0, w 1)) id).and
      ((pred_plucker_nonneg.comap (fun w : Tri ↦ (w 1, w 2)) id).and
        (pred_plucker_nonneg.comap (fun w : Tri ↦ (w 2, w 0)) id))
  let plNeg :=
    (pred_plucker_nonpos.comap (fun w : Tri ↦ (w 0, w 1)) id).and
      ((pred_plucker_nonpos.comap (fun w : Tri ↦ (w 1, w 2)) id).and
        (pred_plucker_nonpos.comap (fun w : Tri ↦ (w 2, w 0)) id))
  let crossUp := ((hpLt.and hqGe).or (hpLe.and hqGt)).and plPos
  let crossDn := ((hpGt.and hqLe).or (hpGe.and hqLt)).and plNeg
  let edgeEx := Semialg4Pred.exists_fin fun i : Fin 3 ↦ Semialg4Pred.exists_fin fun j : Fin 3 ↦
    pred_seg3_inter_seg3.comap (fun w : Tri ↦ (w i, w j)) id
  refine (pIn.or (qIn.or (crossUp.or (crossDn.or edgeEx)))).congr fun w pq ↦ ?_
  rw [Set.inter_comm, seg3_inter_tri3_iff]
  simp only [id_eq]
  have hEdges : (∃ i j : Fin 3, (seg3 (w i) (w j) ∩ seg3 pq.1 pq.2).Nonempty) ↔
      ∃ i j : Fin 3, (seg3 pq.1 pq.2 ∩ seg3 (w i) (w j)).Nonempty :=
    exists_congr fun i ↦ exists_congr fun j ↦ by rw [Set.inter_comm]
  refine or_congr_right (or_congr_right ?_)
  constructor
  · rintro (⟨hup, h0, h1, h2⟩ | ⟨hdn, h0, h1, h2⟩ | hedge)
    · left
      have hlt : triHeight w pq.1 < triHeight w pq.2 := by
        simp only [wHs, ← dot3_sub_eq, ← triHeight_eq_dot3] at hup
        rcases hup with ⟨a, b⟩ | ⟨a, b⟩ <;> linarith
      refine ⟨(line3_inter_tri3_iff_plucker hlt.ne).mpr (Or.inl ⟨hlt, h0.2, h1.2, h2.2⟩), ?_⟩
      simp only [wHs, ← dot3_sub_eq, ← triHeight_eq_dot3] at hup
      rcases hup with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · left
      have hgt : triHeight w pq.2 < triHeight w pq.1 := by
        simp only [wHs, ← dot3_sub_eq, ← triHeight_eq_dot3] at hdn
        rcases hdn with ⟨a, b⟩ | ⟨a, b⟩ <;> linarith
      refine ⟨(line3_inter_tri3_iff_plucker hgt.ne').mpr (Or.inr ⟨hgt, h0.2, h1.2, h2.2⟩), ?_⟩
      simp only [wHs, ← dot3_sub_eq, ← triHeight_eq_dot3] at hdn
      rcases hdn with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (hEdges.mp hedge)
  · rintro (⟨hl, hopp⟩ | hedge)
    · rcases hopp with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hlt : triHeight w pq.1 < triHeight w pq.2 := by linarith
        have hN : triNormal w ≠ 0 := fun h0 ↦
          hlt.ne (by rw [triHeight_of_triNormal_eq_zero h0, triHeight_of_triNormal_eq_zero h0])
        obtain ⟨hn01, hn12, hn20⟩ := triNormal_ne_zero_vertices_ne hN
        have hpl := (line3_inter_tri3_iff_plucker hlt.ne).mp hl
        rcases hpl with ⟨_, o0, o1, o2⟩ | ⟨hbad, _⟩
        · left
          refine ⟨Or.inl ⟨?_, ?_⟩, ⟨hn01, o0⟩, ⟨hn12, o1⟩, ⟨hn20, o2⟩⟩ <;>
            simpa only [wHs, ← dot3_sub_eq, ← triHeight_eq_dot3]
        · linarith
      · have hlt : triHeight w pq.1 < triHeight w pq.2 := by linarith
        have hN : triNormal w ≠ 0 := fun h0 ↦
          hlt.ne (by rw [triHeight_of_triNormal_eq_zero h0, triHeight_of_triNormal_eq_zero h0])
        obtain ⟨hn01, hn12, hn20⟩ := triNormal_ne_zero_vertices_ne hN
        have hpl := (line3_inter_tri3_iff_plucker hlt.ne).mp hl
        rcases hpl with ⟨_, o0, o1, o2⟩ | ⟨hbad, _⟩
        · left
          refine ⟨Or.inr ⟨?_, ?_⟩, ⟨hn01, o0⟩, ⟨hn12, o1⟩, ⟨hn20, o2⟩⟩ <;>
            simpa only [wHs, ← dot3_sub_eq, ← triHeight_eq_dot3]
        · linarith
      · have hgt : triHeight w pq.2 < triHeight w pq.1 := by linarith
        have hN : triNormal w ≠ 0 := fun h0 ↦
          hgt.ne (by rw [triHeight_of_triNormal_eq_zero h0, triHeight_of_triNormal_eq_zero h0])
        obtain ⟨hn01, hn12, hn20⟩ := triNormal_ne_zero_vertices_ne hN
        have hpl := (line3_inter_tri3_iff_plucker hgt.ne').mp hl
        rcases hpl with ⟨hbad, _⟩ | ⟨_, o0, o1, o2⟩
        · linarith
        · right; left
          refine ⟨Or.inl ⟨?_, ?_⟩, ⟨hn01, o0⟩, ⟨hn12, o1⟩, ⟨hn20, o2⟩⟩ <;>
            simpa only [wHs, ← dot3_sub_eq, ← triHeight_eq_dot3]
      · have hgt : triHeight w pq.2 < triHeight w pq.1 := by linarith
        have hN : triNormal w ≠ 0 := fun h0 ↦
          hgt.ne (by rw [triHeight_of_triNormal_eq_zero h0, triHeight_of_triNormal_eq_zero h0])
        obtain ⟨hn01, hn12, hn20⟩ := triNormal_ne_zero_vertices_ne hN
        have hpl := (line3_inter_tri3_iff_plucker hgt.ne').mp hl
        rcases hpl with ⟨hbad, _⟩ | ⟨_, o0, o1, o2⟩
        · linarith
        · right; left
          refine ⟨Or.inr ⟨?_, ?_⟩, ⟨hn01, o0⟩, ⟨hn12, o1⟩, ⟨hn20, o2⟩⟩ <;>
            simpa only [wHs, ← dot3_sub_eq, ← triHeight_eq_dot3]
    · exact Or.inr (Or.inr (hEdges.mpr hedge))

/-- Complete symmetric `D = 4` `Semialg4Pred` for 3D tetrahedron intersection! -/
private noncomputable def pred_tet3_inter :
    Semialg4Pred (fun (u v : Fin 4 → EuclideanSpace ℝ (Fin 3)) ↦
      (geomSimplex u ∩ geomSimplex v).Nonempty) := by
  let Tet := Fin 4 → EuclideanSpace ℝ (Fin 3)
  let c1 := Semialg4Pred.exists_fin fun a : Fin 4 ↦
    pred_pt_in_right_tet.comap (fun u : Tet ↦ u a) id
  let c2 := Semialg4Pred.exists_fin fun b : Fin 4 ↦
    pred_pt_in_left_tet.comap id (fun v : Tet ↦ v b)
  let c3 := Semialg4Pred.exists_fin fun a₁ : Fin 4 ↦
    Semialg4Pred.exists_fin fun a₂ : Fin 4 ↦
      Semialg4Pred.exists_fin fun b₀ : Fin 4 ↦
        pred_seg3_inter_tri3.comap (fun u : Tet ↦ (u a₁, u a₂)) (fun v : Tet ↦ v ∘ b₀.succAbove)
  let c4 := Semialg4Pred.exists_fin fun b₁ : Fin 4 ↦
    Semialg4Pred.exists_fin fun b₂ : Fin 4 ↦
      Semialg4Pred.exists_fin fun a₀ : Fin 4 ↦
        pred_tri3_inter_seg3.comap (fun u : Tet ↦ u ∘ a₀.succAbove) (fun v : Tet ↦ (v b₁, v b₂))
  exact (c1.or (c2.or (c3.or c4))).congr fun u v ↦ by
    simpa only [id_eq] using (geomSimplex3_inter_iff u v).symm

/-! ### 5. Public 4D Encoding Theorems & Corollary 2.5 (`d = 3`, `O*(n^{10/7})`) -/

/-- Exact symmetric `D = 4` semi-algebraic encoding of 3D tetrahedron intersection
(`main.tex:468-478`, zero degeneracy assumptions). -/
theorem exists_simplex3_semialg4_encoding :
    ∃ (ℓ s Δ : ℕ)
      (P : Fin ℓ → (Fin 4 → EuclideanSpace ℝ (Fin 3)) → (Fin 4 → ℝ))
      (S : Fin ℓ → (Fin 4 → EuclideanSpace ℝ (Fin 3)) → Set (Fin 4 → ℝ))
      (Φ : (Fin ℓ → Bool) → Bool),
      (∀ t v, HasBoundedDescriptionComplexity s Δ (S t v)) ∧
      ∀ u v,
        (geomSimplex u ∩ geomSimplex v).Nonempty ↔
          Φ (fun t ↦ @decide (P t u ∈ S t v) (Classical.propDecidable _)) = true :=
  ⟨pred_tet3_inter.ℓ, pred_tet3_inter.s, pred_tet3_inter.Δ,
    pred_tet3_inter.P, pred_tet3_inter.S, pred_tet3_inter.Φ,
    pred_tet3_inter.hS, pred_tet3_inter.hiff⟩

/-- Exact symmetric `D = 4` semi-algebraic encoding of `K`-tetrahedron polyhedron intersection
in `ℝ^3` (`main.tex:465-478`). -/
theorem exists_polyhedron3_semialg4_encoding (K : ℕ) :
    ∃ (ℓ s Δ : ℕ)
      (P : Fin ℓ → (Fin K → Fin 4 → EuclideanSpace ℝ (Fin 3)) → (Fin 4 → ℝ))
      (S : Fin ℓ → (Fin K → Fin 4 → EuclideanSpace ℝ (Fin 3)) → Set (Fin 4 → ℝ))
      (Φ : (Fin ℓ → Bool) → Bool),
      (∀ t V, HasBoundedDescriptionComplexity s Δ (S t V)) ∧
      ∀ U V,
        (geomPolyhedron U ∩ geomPolyhedron V).Nonempty ↔
          Φ (fun t ↦ @decide (P t U ∈ S t V) (Classical.propDecidable _)) = true := by
  let Poly := Fin K → Fin 4 → EuclideanSpace ℝ (Fin 3)
  let E := (Semialg4Pred.exists_fin fun a : Fin K ↦
    Semialg4Pred.exists_fin fun b : Fin K ↦
      pred_tet3_inter.comap (fun U : Poly ↦ U a) (fun V : Poly ↦ V b)).congr
    fun U V ↦ (geomPolyhedron_inter_nonempty_iff U V).symm
  exact ⟨E.ℓ, E.s, E.Δ, E.P, E.S, E.Φ, E.hS, E.hiff⟩

/-- **Corollary 2.5 (`d = 3`, polyhedra)** (`cor:3hop:simplices`, `main.tex:460-479`):
for every constant complexity `K` and `ε > 0`, the intersection graph of any `n` `K`-tetrahedron
polyhedra in `ℝ^3` admits a 3-hop spanner with `O_{K,ε}(n ^ (10 / 7 + ε))` edges. -/
theorem cor_3hop_polyhedra_d3 (K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (U : Fin n → Fin K → Fin 4 → EuclideanSpace ℝ (Fin 3)),
        ∃ H : SimpleGraph (Fin n),
          IsHopSpanner (intersectionGraph fun i ↦ geomPolyhedron (U i)) 3 H ∧
          (H.edgeSet.ncard : ℝ) ≤ C * (n : ℝ) ^ ((10 : ℝ) / 7 + ε) := by
  classical
  obtain ⟨ℓ, s, Δ, P, S, Φ, hS, henc⟩ := exists_polyhedron3_semialg4_encoding K
  obtain ⟨C, hC, h3hop⟩ := thm_3hop 4 s Δ ℓ (by omega) hε
  refine ⟨C, hC, fun n U ↦ ?_⟩
  obtain ⟨Hbip, hBspan, hBcard⟩ := h3hop n (fun t i ↦ P t (U i)) (fun t j ↦ S t (U j)) Φ
    (fun t j ↦ hS t (U j))
  obtain ⟨H, hHspan, hHcard⟩ := exists_hopSpanner_of_bipartite_double
    (intersectionGraph fun i ↦ geomPolyhedron (U i))
    (fun u v huv ↦ by rw [intersectionGraph_adj, and_iff_right huv, henc (U u) (U v)])
    hBspan
  have hexp : (3 * ((4 : ℕ) : ℝ) - 2) / (2 * ((4 : ℕ) : ℝ) - 1) + ε = (10 : ℝ) / 7 + ε := by
    norm_num
  rw [hexp] at hBcard
  exact ⟨H, hHspan, (Nat.cast_le.mpr hHcard).trans hBcard⟩

/-- **Corollary 2.5 (`d = 3`, simplices)** (`cor:3hop:simplices`, `main.tex:460-479`):
for every `ε > 0`, the intersection graph of any `n` tetrahedra in `ℝ^3` admits a 3-hop spanner
with `O_ε(n ^ (10 / 7 + ε))` edges. -/
theorem cor_3hop_simplices_d3 {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (S : Fin n → Fin 4 → EuclideanSpace ℝ (Fin 3)),
        ∃ H : SimpleGraph (Fin n),
          IsHopSpanner (intersectionGraph fun i ↦ geomSimplex (S i)) 3 H ∧
          (H.edgeSet.ncard : ℝ) ≤ C * (n : ℝ) ^ ((10 : ℝ) / 7 + ε) := by
  obtain ⟨C, hC, hpoly⟩ := cor_3hop_polyhedra_d3 1 hε
  refine ⟨C, hC, fun n S ↦ ?_⟩
  have hEq : (fun i : Fin n ↦ geomPolyhedron (fun (_ : Fin 1) ↦ S i)) =
      (fun i : Fin n ↦ geomSimplex (S i)) := by
    funext i; ext x; simp [mem_geomPolyhedron_iff]
  obtain ⟨H, hHspan, hHcard⟩ := hpoly n (fun i _ ↦ S i)
  rw [hEq] at hHspan
  exact ⟨H, hHspan, hHcard⟩

end

end Papers.arxiv_2504_05861
