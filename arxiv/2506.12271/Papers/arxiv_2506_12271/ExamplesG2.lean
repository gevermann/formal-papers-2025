module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Blake Dvarishkis, Josephine Reynes, Lucas
   J. Rusnak, "Oriented hypergraphs and generalizing the Harary-Sachs theorem to integer
   matrices", arXiv:2506.12271, https://arxiv.org/abs/2506.12271. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_12271.Examples
public import Papers.arxiv_2506_12271.Equivalence

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Tail-Equivalence Classes and Total-Minor Examples on $G_2$

This module formalizes all $G_2$ contributor and minor-coefficient examples from
`arXiv:2506.12271` (`OHMonic.tex`) under standard Lean axioms:

1. **Tail-equivalence classes of $G_2$ (Sections 2.1–2.2, `Fig5OHAllContsEx.pdf`)**:
   explicit classification showing `12` tail-equivalence classes, `3! = 6` contributors in the
   all-$e_1$ class `(1)`, and exactly `3` edge-monic classes `(4)`, `(7)`, and `(10)`
   (`g2_tailClass_counts`).
2. **Main theorem examples on $G_2$ (Section 2.3, `Fig6`–`Fig8`)**: explicit enumerations and
   `csgn` sums for the minor specifications `[(0, 0), (1, 1)]` (`x₁₁ x₂₂`, coefficient `-3`),
   `[(0, 0), (1, 2)]` (`x₁₁ x₂₃`, coefficient `-2`), and `[(1, 0)]` (`x₂₁`, `7` reduced
   contributors summing to `-3` with the `2` non-edge-monic terms canceling).

## Main declarations

- `g2AllE1Rep`, `g2_tailClass_counts`.
- `g2Ex1Spec`, `g2Ex2Spec`, `g2Ex3Spec`, `g2Ex3List`, `g2_ex1_example`, `g2_ex2_example`,
  `g2_ex3_example`.

## Source correspondence

Corresponds to `OHMonic.tex` (`arXiv:2506.12271`):
- Sections 2.1–2.2 (`OHMonic.tex` lines 313–340): `fig:tec3` (`g2AllE1Rep`,
  `g2_tailClass_counts`).
- Section 2.3 (`OHMonic.tex` lines 411–440): `fig:TMP1` (`g2_ex1_example`), `fig:TMP2`
  (`g2_ex2_example`), `fig:TMP3` (`g2_ex3_example`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_12271

open scoped Finset

/-! ### Tail-Equivalence Classes of $G_2$ (Sections 2.1 and 2.2, `fig:tec3`) -/

private def g2TailChoice0 : Fin 2 → {i : Fin 7 // g2Graph.port i = 0}
  | 0 => ⟨0, rfl⟩ | 1 => ⟨5, rfl⟩

private def g2TailChoice1 : Fin 2 → {i : Fin 7 // g2Graph.port i = 1}
  | 0 => ⟨1, rfl⟩ | 1 => ⟨3, rfl⟩

private def g2TailChoice2 : Fin 3 → {i : Fin 7 // g2Graph.port i = 2}
  | 0 => ⟨2, rfl⟩ | 1 => ⟨4, rfl⟩ | 2 => ⟨6, rfl⟩

private def g2BackstepOfTuple (a : Fin 2) (b : Fin 2) (c : Fin 3) : Contributor g2Graph where
  step v := match v with
    | 0 => ⟨(g2TailChoice0 a).1, (g2TailChoice0 a).1, rfl⟩
    | 1 => ⟨(g2TailChoice1 b).1, (g2TailChoice1 b).1, rfl⟩
    | 2 => ⟨(g2TailChoice2 c).1, (g2TailChoice2 c).1, rfl⟩
  tail_port v := by
    fin_cases v
    · exact (g2TailChoice0 a).2
    · exact (g2TailChoice1 b).2
    · exact (g2TailChoice2 c).2
  bijective_head := by
    have hfun : (fun v : Fin 3 ↦
        ((match v with
          | 0 => ⟨(g2TailChoice0 a).1, (g2TailChoice0 a).1, rfl⟩
          | 1 => ⟨(g2TailChoice1 b).1, (g2TailChoice1 b).1, rfl⟩
          | 2 => ⟨(g2TailChoice2 c).1, (g2TailChoice2 c).1, rfl⟩ : g2Graph.P1Map).headVertex)) =
        id := funext fun v ↦ by
      fin_cases v
      · exact (g2TailChoice0 a).2
      · exact (g2TailChoice1 b).2
      · exact (g2TailChoice2 c).2
    rw [hfun]; exact Function.bijective_id

private def g2TailQuotEquiv :
    Quotient (Contributor.tailSetoid g2Graph) ≃ Fin 2 × Fin 2 × Fin 3 where
  toFun := Quotient.lift
    (fun c ↦
      (if (c.step 0).tailInc = 0 then 0 else 1,
       if (c.step 1).tailInc = 1 then 0 else 1,
       if (c.step 2).tailInc = 2 then 0 else if (c.step 2).tailInc = 4 then 1 else 2))
    fun _ _ h ↦ by simp only [Contributor.tailSetoid_r] at h; rw [h 0, h 1, h 2]
  invFun x := ⟦g2BackstepOfTuple x.1 x.2.1 x.2.2⟧
  left_inv q := Quotient.inductionOn q fun c ↦ Quotient.sound <| by
    intro v
    have hcases : ∀ i : Fin 7,
        (g2Graph.port i = 0 → i = 0 ∨ i = 5) ∧
        (g2Graph.port i = 1 → i = 1 ∨ i = 3) ∧
        (g2Graph.port i = 2 → i = 2 ∨ i = 4 ∨ i = 6) := by decide
    have ht0 := (hcases (c.step 0).tailInc).1 (c.tail_port 0)
    have ht1 := (hcases (c.step 1).tailInc).2.1 (c.tail_port 1)
    have ht2 := (hcases (c.step 2).tailInc).2.2 (c.tail_port 2)
    fin_cases v
    · rcases ht0 with h | h <;> simp [h, g2BackstepOfTuple, g2TailChoice0]
    · rcases ht1 with h | h <;> simp [h, g2BackstepOfTuple, g2TailChoice1]
    · rcases ht2 with h | h | h <;> simp [h, g2BackstepOfTuple, g2TailChoice2]
  right_inv x := by rcases x with ⟨a, b, c⟩; fin_cases a <;> fin_cases b <;> fin_cases c <;> rfl

/-- All-`e₁` (`0`) backstep representative of tail-equivalence class `(1)` in `g2Graph`. -/
def g2AllE1Rep : Contributor g2Graph := g2BackstepOfTuple 0 0 0

private theorem g2_headInc_of_attach0 : ∀ (i : Fin 7) (p : Fin 3),
    g2Graph.attach i = 0 → g2Graph.port i = p →
    i = match p with | 0 => 0 | 1 => 1 | 2 => 2 := by decide

private theorem g2_port_of_match : ∀ p : Fin 3,
    g2Graph.port (match p with | 0 => 0 | 1 => 1 | 2 => 2) = p := by decide

private theorem g2BackstepOfTuple_isEdgeMonic (a : Fin 2) (b : Fin 2) (c : Fin 3) :
    (g2BackstepOfTuple a b c).IsEdgeMonic ↔
      (a, b, c) = (0, 1, 2) ∨ (a, b, c) = (1, 0, 1) ∨ (a, b, c) = (1, 1, 0) := by
  rw [Contributor.isEdgeMonic_iff]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

/-- `g2Graph` has `12` tail-equivalence classes, the all-`e₁` class has `3! = 6` contributors, and
exactly `3` tail-equivalence classes are edge-monic (classes `(4)`, `(7)`, `(10)`). -/
theorem g2_tailClass_counts :
    Fintype.card (Quotient (Contributor.tailSetoid g2Graph)) = 12 ∧
      Fintype.card {c : Contributor g2Graph // c.TailEquiv g2AllE1Rep} = Nat.factorial 3 ∧
      (Finset.univ.filter fun q : Quotient (Contributor.tailSetoid g2Graph) ↦
        Quotient.liftOn q Contributor.IsEdgeMonic fun _ _ h ↦
          propext (Contributor.isEdgeMonic_iff_of_tailEquiv h)).card = 3 := by
    have h12 : Fintype.card (Quotient (Contributor.tailSetoid g2Graph)) = 12 := by
      simp only [Fintype.card_congr g2TailQuotEquiv, Fintype.card_prod, Fintype.card_fin]
    let e1Perm : {c : Contributor g2Graph // c.TailEquiv g2AllE1Rep} ≃ Equiv.Perm (Fin 3) :=
      { toFun := fun c ↦ c.1.perm
        invFun := fun π ↦
          ⟨{ step := fun v ↦
              { tailInc := match v with | 0 => 0 | 1 => 1 | 2 => 2
                headInc := match π v with | 0 => 0 | 1 => 1 | 2 => 2
                attach_eq := by
                  obtain ⟨x, hx⟩ : ∃ x, π v = x := ⟨_, rfl⟩
                  rw [hx]; fin_cases v <;> fin_cases x <;> rfl }
             tail_port := fun v ↦ by fin_cases v <;> rfl
             bijective_head := by
               change Function.Bijective fun v : Fin 3 ↦
                 g2Graph.port (match π v with | 0 => 0 | 1 => 1 | 2 => 2)
               have hhd' : (fun v : Fin 3 ↦
                   g2Graph.port (match π v with | 0 => 0 | 1 => 1 | 2 => 2)) = π :=
                 funext fun v ↦ g2_port_of_match (π v)
               rw [hhd']; exact π.bijective },
           fun v ↦ by fin_cases v <;> rfl⟩
        left_inv := fun ⟨c, hc⟩ ↦ by
          apply Subtype.ext; apply Contributor.ext; funext v
          have htv : (c.step v).tailInc = match v with | 0 => 0 | 1 => 1 | 2 => 2 :=
            (hc v).trans (by fin_cases v <;> rfl)
          apply SignedIncidenceHypergraph.P1Map.ext
          · exact htv.symm
          · have hha : g2Graph.attach (c.step v).headInc = 0 := by
              rw [← (c.step v).attach_eq, htv]; fin_cases v <;> rfl
            have hhv : g2Graph.port (c.step v).headInc = c.perm v := rfl
            exact (g2_headInc_of_attach0 (c.step v).headInc (c.perm v) hha hhv).symm
        right_inv := fun π ↦ Equiv.Perm.ext fun v ↦ by
          rw [Contributor.perm_apply, SignedIncidenceHypergraph.P1Map.headVertex_def]
          exact g2_port_of_match (π v) }
    have h6 :
        Fintype.card {c : Contributor g2Graph // c.TailEquiv g2AllE1Rep} = Nat.factorial 3 := by
      rw [Fintype.card_congr e1Perm, Fintype.card_perm, Fintype.card_fin]
    have h3 : (Finset.univ.filter fun q : Quotient (Contributor.tailSetoid g2Graph) ↦
        Quotient.liftOn q Contributor.IsEdgeMonic fun _ _ h ↦
          propext (Contributor.isEdgeMonic_iff_of_tailEquiv h)).card = 3 := by
      let P : Fin 2 × Fin 2 × Fin 3 → Prop := fun x ↦
        (g2BackstepOfTuple x.1 x.2.1 x.2.2).IsEdgeMonic
      have hbij : (Finset.univ.filter fun q : Quotient (Contributor.tailSetoid g2Graph) ↦
          Quotient.liftOn q Contributor.IsEdgeMonic fun _ _ h ↦
            propext (Contributor.isEdgeMonic_iff_of_tailEquiv h)).card =
          (Finset.univ.filter P).card := by
        refine Finset.card_bij (fun q _ ↦ g2TailQuotEquiv q) (fun q hq ↦ ?_)
          (fun _ _ _ _ h ↦ g2TailQuotEquiv.injective h) (fun x hx ↦ ?_)
        · rw [Finset.mem_filter] at hq ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          obtain ⟨c, rfl⟩ := Quotient.exists_rep q
          have heqv : c.TailEquiv (g2BackstepOfTuple (g2TailQuotEquiv ⟦c⟧).1
              (g2TailQuotEquiv ⟦c⟧).2.1 (g2TailQuotEquiv ⟦c⟧).2.2) :=
            (Contributor.tailSetoid_r _ _).mp
              (Quotient.exact (g2TailQuotEquiv.left_inv ⟦c⟧).symm)
          exact (Contributor.isEdgeMonic_iff_of_tailEquiv heqv).mp hq.2
        · rw [Finset.mem_filter] at hx
          refine ⟨g2TailQuotEquiv.symm x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
            g2TailQuotEquiv.apply_symm_apply x⟩
          exact hx.2
      rw [hbij]
      have hP : (Finset.univ.filter P) = {(0, 1, 2), (1, 0, 1), (1, 1, 0)} := by
        ext ⟨a, b, c⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, P, g2BackstepOfTuple_isEdgeMonic]
      rw [hP]
      decide
    exact ⟨h12, h6, h3⟩

/-! ### Section 2.3 Minor-Coefficient Examples on $G_2$ (`fig:TMP1`–`fig:TMP3`) -/

/-- Minor specification `[(0, 0), (1, 1)]` (Section 2.3 Example 1, coefficient of `x₁₁ x₂₂`). -/
@[expose] def g2Ex1Spec : MinorSpec (Fin 3) :=
  MinorSpec.ofList [0, 1] [0, 1] (by decide) (by decide) rfl

/-- Minor specification `[(0, 0), (1, 2)]` (Section 2.3 Example 2, coefficient of `x₁₁ x₂₃`). -/
@[expose] def g2Ex2Spec : MinorSpec (Fin 3) :=
  MinorSpec.ofList [0, 1] [0, 2] (by decide) (by decide) rfl

/-- Minor specification `[(1, 0)]` (Section 2.3 Example 3, coefficient of `x₂₁`). -/
@[expose] def g2Ex3Spec : MinorSpec (Fin 3) :=
  MinorSpec.ofList [1] [0] (by decide) (by decide) rfl

private theorem g2_p1_at_0_ne0 {m : g2Graph.P1Map} (ht : m.tailVertex = 0)
    (hh : m.headVertex ≠ 0) :
    (m.tailInc = 0 ∧ m.headInc = 1) ∨ (m.tailInc = 0 ∧ m.headInc = 2) ∨
      (m.tailInc = 5 ∧ m.headInc = 6) := by
  rcases m with ⟨t, h, hatt⟩
  rw [SignedIncidenceHypergraph.P1Map.tailVertex_def] at ht
  rw [SignedIncidenceHypergraph.P1Map.headVertex_def] at hh
  dsimp only at ht hh ⊢
  revert hatt ht hh
  fin_cases t <;> fin_cases h <;> decide

private theorem g2_p1_at_2_ne0 {m : g2Graph.P1Map} (ht : m.tailVertex = 2)
    (hh : m.headVertex ≠ 0) :
    (m.tailInc = 2 ∧ m.headInc = 2) ∨ (m.tailInc = 2 ∧ m.headInc = 1) ∨
      (m.tailInc = 4 ∧ m.headInc = 4) ∨ (m.tailInc = 4 ∧ m.headInc = 3) ∨
      (m.tailInc = 6 ∧ m.headInc = 6) := by
  rcases m with ⟨t, h, hatt⟩
  rw [SignedIncidenceHypergraph.P1Map.tailVertex_def] at ht
  rw [SignedIncidenceHypergraph.P1Map.headVertex_def] at hh
  dsimp only at ht hh ⊢
  revert hatt ht hh
  fin_cases t <;> fin_cases h <;> decide

private theorem g2Ex1_notMem_2 : (2 : Fin 3) ∉ g2Ex1Spec.rowSet := by decide

private def g2Ex1List (k : Fin 3) : ReducedContributor g2Graph g2Ex1Spec :=
  let m : g2Graph.P1Map := match k with
    | 0 => ⟨2, 2, rfl⟩ | 1 => ⟨4, 4, rfl⟩ | 2 => ⟨6, 6, rfl⟩
  { step := fun _ ↦ m
    tail_port := fun v ↦ by
      rcases v with ⟨⟨x, hlt⟩, hx⟩
      match x with
      | 0 => exact False.elim (hx (by decide : (0 : Fin 3) ∈ g2Ex1Spec.rowSet))
      | 1 => exact False.elim (hx (by decide : (1 : Fin 3) ∈ g2Ex1Spec.rowSet))
      | 2 => fin_cases k <;> rfl
      | n + 3 => omega
    head_notMem := fun _ ↦ by fin_cases k <;> decide
    bijective_head := ⟨fun a b _ ↦ Subtype.ext (by
        rcases a with ⟨⟨xa, ha_lt⟩, ha⟩; rcases b with ⟨⟨xb, hb_lt⟩, hb⟩
        match xa, xb with
        | 0, _ => exact False.elim (ha (by decide : (0 : Fin 3) ∈ g2Ex1Spec.rowSet))
        | 1, _ => exact False.elim (ha (by decide : (1 : Fin 3) ∈ g2Ex1Spec.rowSet))
        | _, 0 => exact False.elim (hb (by decide : (0 : Fin 3) ∈ g2Ex1Spec.rowSet))
        | _, 1 => exact False.elim (hb (by decide : (1 : Fin 3) ∈ g2Ex1Spec.rowSet))
        | n + 3, _ => omega
        | _, n + 3 => omega
        | 2, 2 => rfl),
      fun w ↦ ⟨⟨2, g2Ex1_notMem_2⟩, Subtype.ext (by
        rcases w with ⟨⟨xw, hw_lt⟩, hw⟩
        match xw with
        | 0 => exact False.elim (hw (by decide : (0 : Fin 3) ∈ g2Ex1Spec.colSet))
        | 1 => exact False.elim (hw (by decide : (1 : Fin 3) ∈ g2Ex1Spec.colSet))
        | 2 => fin_cases k <;> rfl
        | n + 3 => omega)⟩⟩ }

/-- Section 2.3 Example 1: `ReducedContributor g2Graph g2Ex1Spec` has `3` elements (all
edge-monic backsteps at `v₃`, each with `csgn = -1`), summing to `-3` for `x₁₁ x₂₂`. -/
theorem g2_ex1_example :
    Fintype.card (ReducedContributor g2Graph g2Ex1Spec) = 3 ∧
      (∀ c : ReducedContributor g2Graph g2Ex1Spec, c.csgn = -1) ∧
      (∑ c : ReducedContributor g2Graph g2Ex1Spec, c.csgn) = -3 := by
  let e : Fin 3 ≃ ReducedContributor g2Graph g2Ex1Spec :=
    { toFun := g2Ex1List
      invFun := fun c ↦ if (c.step ⟨2, g2Ex1_notMem_2⟩).tailInc = 2 then 0
        else if (c.step ⟨2, g2Ex1_notMem_2⟩).tailInc = 4 then 1 else 2
      left_inv := fun k ↦ by fin_cases k <;> rfl
      right_inv := fun c ↦ by
        have ht : (c.step ⟨2, g2Ex1_notMem_2⟩).tailVertex = 2 := c.tail_port _
        have hh : (c.step ⟨2, g2Ex1_notMem_2⟩).headVertex ≠ 0 := fun h0 ↦
          c.head_notMem _ (by rw [h0]; decide)
        have hh1 : (c.step ⟨2, g2Ex1_notMem_2⟩).headVertex ≠ 1 := fun h1 ↦
          c.head_notMem _ (by rw [h1]; decide)
        rcases g2_p1_at_2_ne0 ht hh with ⟨ht2, hh2⟩ | ⟨ht2, hh2⟩ | ⟨ht2, hh2⟩ | ⟨ht2, hh2⟩ |
            ⟨ht2, hh2⟩
        · simp only [ht2]; rw [ite_true]
          apply ReducedContributor.ext; funext ⟨⟨x, hlt⟩,
            hx⟩; apply SignedIncidenceHypergraph.P1Map.ext
          · match x with
            | 0 => exact False.elim (hx (by decide : (0 : Fin 3) ∈ g2Ex1Spec.rowSet))
            | 1 => exact False.elim (hx (by decide : (1 : Fin 3) ∈ g2Ex1Spec.rowSet))
            | 2 => exact ht2.symm
            | n + 3 => omega
          · match x with
            | 0 => exact False.elim (hx (by decide : (0 : Fin 3) ∈ g2Ex1Spec.rowSet))
            | 1 => exact False.elim (hx (by decide : (1 : Fin 3) ∈ g2Ex1Spec.rowSet))
            | 2 => exact hh2.symm
            | n + 3 => omega
        · exfalso; apply hh1; rw [SignedIncidenceHypergraph.P1Map.headVertex_def, hh2]; rfl
        · simp only [ht2]; rw [ite_eq_right (by decide), ite_true]
          apply ReducedContributor.ext; funext ⟨⟨x, hlt⟩,
            hx⟩; apply SignedIncidenceHypergraph.P1Map.ext
          · match x with
            | 0 => exact False.elim (hx (by decide : (0 : Fin 3) ∈ g2Ex1Spec.rowSet))
            | 1 => exact False.elim (hx (by decide : (1 : Fin 3) ∈ g2Ex1Spec.rowSet))
            | 2 => exact ht2.symm
            | n + 3 => omega
          · match x with
            | 0 => exact False.elim (hx (by decide : (0 : Fin 3) ∈ g2Ex1Spec.rowSet))
            | 1 => exact False.elim (hx (by decide : (1 : Fin 3) ∈ g2Ex1Spec.rowSet))
            | 2 => exact hh2.symm
            | n + 3 => omega
        · exfalso; apply hh1; rw [SignedIncidenceHypergraph.P1Map.headVertex_def, hh2]; rfl
        · simp only [ht2]; rw [ite_eq_right (by decide), ite_eq_right (by decide)]
          apply ReducedContributor.ext; funext ⟨⟨x, hlt⟩,
            hx⟩; apply SignedIncidenceHypergraph.P1Map.ext
          · match x with
            | 0 => exact False.elim (hx (by decide : (0 : Fin 3) ∈ g2Ex1Spec.rowSet))
            | 1 => exact False.elim (hx (by decide : (1 : Fin 3) ∈ g2Ex1Spec.rowSet))
            | 2 => exact ht2.symm
            | n + 3 => omega
          · match x with
            | 0 => exact False.elim (hx (by decide : (0 : Fin 3) ∈ g2Ex1Spec.rowSet))
            | 1 => exact False.elim (hx (by decide : (1 : Fin 3) ∈ g2Ex1Spec.rowSet))
            | 2 => exact hh2.symm
            | n + 3 => omega }
  have hcsgn : ∀ k : Fin 3, (g2Ex1List k).csgn = -1 := fun k ↦ by
    have hperm : (g2Ex1List k).unreducedPerm = 1 := by
      ext v; fin_cases k <;> fin_cases v <;> decide
    rw [ReducedContributor.csgn_eq_perm_sign_mul_prod, hperm, Equiv.Perm.sign_one,
      Finset.prod_eq_single ⟨2, g2Ex1_notMem_2⟩
        (fun ⟨⟨x, _⟩, hx⟩ _ hne ↦ match x with
          | 0 => False.elim (hx (by decide : (0 : Fin 3) ∈ g2Ex1Spec.rowSet))
          | 1 => False.elim (hx (by decide : (1 : Fin 3) ∈ g2Ex1Spec.rowSet))
          | 2 => False.elim (hne rfl)
          | n + 3 => by omega)
        (fun h ↦ False.elim (h (Finset.mem_univ _)))]
    fin_cases k <;> decide
  have hall : ∀ c : ReducedContributor g2Graph g2Ex1Spec, c.csgn = -1 := fun c ↦ by
    rw [← e.apply_symm_apply c]; exact hcsgn (e.symm c)
  have hcard : Fintype.card (ReducedContributor g2Graph g2Ex1Spec) = 3 := by
    rw [← Fintype.card_congr e, Fintype.card_fin]
  have hsum : (∑ c : ReducedContributor g2Graph g2Ex1Spec, c.csgn) = -3 := by
    rw [Finset.sum_congr rfl fun c _ ↦ hall c, Finset.sum_const, Finset.card_univ, hcard]
    norm_num
  exact ⟨hcard, hall, hsum⟩

private theorem g2Ex2_notMem_2 : (2 : Fin 3) ∉ g2Ex2Spec.rowSet := by decide

private def g2Ex2List (k : Fin 2) : ReducedContributor g2Graph g2Ex2Spec :=
  let m : g2Graph.P1Map := match k with | 0 => ⟨2, 1, rfl⟩ | 1 => ⟨4, 3, rfl⟩
  { step := fun _ ↦ m
    tail_port := fun v ↦ by
      rcases v with ⟨⟨x, hlt⟩, hx⟩
      match x with
      | 0 => exact False.elim (hx (by decide : (0 : Fin 3) ∈ g2Ex2Spec.rowSet))
      | 1 => exact False.elim (hx (by decide : (1 : Fin 3) ∈ g2Ex2Spec.rowSet))
      | 2 => fin_cases k <;> rfl
      | n + 3 => omega
    head_notMem := fun _ ↦ by fin_cases k <;> decide
    bijective_head := ⟨fun a b _ ↦ Subtype.ext (by
        rcases a with ⟨⟨xa, ha_lt⟩, ha⟩; rcases b with ⟨⟨xb, hb_lt⟩, hb⟩
        match xa, xb with
        | 0, _ => exact False.elim (ha (by decide : (0 : Fin 3) ∈ g2Ex2Spec.rowSet))
        | 1, _ => exact False.elim (ha (by decide : (1 : Fin 3) ∈ g2Ex2Spec.rowSet))
        | _, 0 => exact False.elim (hb (by decide : (0 : Fin 3) ∈ g2Ex2Spec.rowSet))
        | _, 1 => exact False.elim (hb (by decide : (1 : Fin 3) ∈ g2Ex2Spec.rowSet))
        | n + 3, _ => omega
        | _, n + 3 => omega
        | 2, 2 => rfl),
      fun w ↦ ⟨⟨2, g2Ex2_notMem_2⟩, Subtype.ext (by
        rcases w with ⟨⟨xw, hw_lt⟩, hw⟩
        match xw with
        | 0 => exact False.elim (hw (by decide : (0 : Fin 3) ∈ g2Ex2Spec.colSet))
        | 2 => exact False.elim (hw (by decide : (2 : Fin 3) ∈ g2Ex2Spec.colSet))
        | 1 => fin_cases k <;> rfl
        | n + 3 => omega)⟩⟩ }

/-- Section 2.3 Example 2: `ReducedContributor g2Graph g2Ex2Spec` has `2` elements (both
adjacencies `v₃ → v₂` on `e₁, e₂`, each with `csgn = -1`), summing to `-2` for `x₁₁ x₂₃`. -/
theorem g2_ex2_example :
    Fintype.card (ReducedContributor g2Graph g2Ex2Spec) = 2 ∧
      (∀ c : ReducedContributor g2Graph g2Ex2Spec, c.csgn = -1) ∧
      (∑ c : ReducedContributor g2Graph g2Ex2Spec, c.csgn) = -2 := by
  let e : Fin 2 ≃ ReducedContributor g2Graph g2Ex2Spec :=
    { toFun := g2Ex2List
      invFun := fun c ↦ if (c.step ⟨2, g2Ex2_notMem_2⟩).tailInc = 2 then 0 else 1
      left_inv := fun k ↦ by fin_cases k <;> rfl
      right_inv := fun c ↦ by
        have ht : (c.step ⟨2, g2Ex2_notMem_2⟩).tailVertex = 2 := c.tail_port _
        have hh0 : (c.step ⟨2, g2Ex2_notMem_2⟩).headVertex ≠ 0 := fun h0 ↦
          c.head_notMem _ (by rw [h0]; decide)
        have hh2 : (c.step ⟨2, g2Ex2_notMem_2⟩).headVertex ≠ 2 := fun h2' ↦
          c.head_notMem _ (by rw [h2']; decide)
        rcases g2_p1_at_2_ne0 ht hh0 with ⟨ht2, hhd⟩ | ⟨ht2, hhd⟩ | ⟨ht2, hhd⟩ | ⟨ht2, hhd⟩ |
            ⟨ht2, hhd⟩
        · exfalso; apply hh2; rw [SignedIncidenceHypergraph.P1Map.headVertex_def, hhd]; rfl
        · simp only [ht2]; rw [ite_true]
          apply ReducedContributor.ext; funext ⟨⟨x, hlt⟩,
            hx⟩; apply SignedIncidenceHypergraph.P1Map.ext
          · match x with
            | 0 => exact False.elim (hx (by decide : (0 : Fin 3) ∈ g2Ex2Spec.rowSet))
            | 1 => exact False.elim (hx (by decide : (1 : Fin 3) ∈ g2Ex2Spec.rowSet))
            | 2 => exact ht2.symm
            | n + 3 => omega
          · match x with
            | 0 => exact False.elim (hx (by decide : (0 : Fin 3) ∈ g2Ex2Spec.rowSet))
            | 1 => exact False.elim (hx (by decide : (1 : Fin 3) ∈ g2Ex2Spec.rowSet))
            | 2 => exact hhd.symm
            | n + 3 => omega
        · exfalso; apply hh2; rw [SignedIncidenceHypergraph.P1Map.headVertex_def, hhd]; rfl
        · simp only [ht2]; rw [ite_eq_right (by decide)]
          apply ReducedContributor.ext; funext ⟨⟨x, hlt⟩,
            hx⟩; apply SignedIncidenceHypergraph.P1Map.ext
          · match x with
            | 0 => exact False.elim (hx (by decide : (0 : Fin 3) ∈ g2Ex2Spec.rowSet))
            | 1 => exact False.elim (hx (by decide : (1 : Fin 3) ∈ g2Ex2Spec.rowSet))
            | 2 => exact ht2.symm
            | n + 3 => omega
          · match x with
            | 0 => exact False.elim (hx (by decide : (0 : Fin 3) ∈ g2Ex2Spec.rowSet))
            | 1 => exact False.elim (hx (by decide : (1 : Fin 3) ∈ g2Ex2Spec.rowSet))
            | 2 => exact hhd.symm
            | n + 3 => omega
        · exfalso; apply hh2; rw [SignedIncidenceHypergraph.P1Map.headVertex_def, hhd]; rfl }
  have hcsgn : ∀ k : Fin 2, (g2Ex2List k).csgn = -1 := fun k ↦ by
    have hperm : (g2Ex2List k).unreducedPerm = Equiv.swap 1 2 := by
      ext v; fin_cases k <;> fin_cases v <;> decide
    rw [ReducedContributor.csgn_eq_perm_sign_mul_prod, hperm, Equiv.Perm.sign_swap (by decide),
      Finset.prod_eq_single ⟨2, g2Ex2_notMem_2⟩
        (fun ⟨⟨x, _⟩, hx⟩ _ hne ↦ match x with
          | 0 => False.elim (hx (by decide : (0 : Fin 3) ∈ g2Ex2Spec.rowSet))
          | 1 => False.elim (hx (by decide : (1 : Fin 3) ∈ g2Ex2Spec.rowSet))
          | 2 => False.elim (hne rfl)
          | n + 3 => by omega)
        (fun h ↦ False.elim (h (Finset.mem_univ _)))]
    fin_cases k <;> decide
  have hall : ∀ c : ReducedContributor g2Graph g2Ex2Spec, c.csgn = -1 := fun c ↦ by
    rw [← e.apply_symm_apply c]; exact hcsgn (e.symm c)
  have hcard : Fintype.card (ReducedContributor g2Graph g2Ex2Spec) = 2 := by
    rw [← Fintype.card_congr e, Fintype.card_fin]
  have hsum : (∑ c : ReducedContributor g2Graph g2Ex2Spec, c.csgn) = -2 := by
    rw [Finset.sum_congr rfl fun c _ ↦ hall c, Finset.sum_const, Finset.card_univ, hcard]
    norm_num
  exact ⟨hcard, hall, hsum⟩

private theorem g2Ex3Spec_colSet : g2Ex3Spec.colSet = {0} := by
  ext w; simp [g2Ex3Spec, MinorSpec.mem_colSet]

private def mkG2Ex3 (m0 m2 : g2Graph.P1Map) (ht0 : m0.tailVertex = 0) (ht2 : m2.tailVertex = 2)
    (hh0 : m0.headVertex ≠ 0) (hh2 : m2.headVertex ≠ 0) (hd : m0.headVertex ≠ m2.headVertex) :
    ReducedContributor g2Graph g2Ex3Spec where
  step v := match v.1.1 with | 0 => m0 | _ => m2
  tail_port v := by
    rcases v with ⟨⟨x, hlt⟩, hx⟩
    match x with
    | 0 => exact ht0
    | 1 => exact False.elim (hx (by decide : (1 : Fin 3) ∈ g2Ex3Spec.rowSet))
    | 2 => exact ht2
    | n + 3 => omega
  head_notMem v := by
    rcases v with ⟨⟨x, hlt⟩, hx⟩
    rw [g2Ex3Spec_colSet, Finset.mem_singleton]
    match x with
    | 0 => exact hh0
    | 1 => exact False.elim (hx (by decide : (1 : Fin 3) ∈ g2Ex3Spec.rowSet))
    | 2 => exact hh2
    | n + 3 => omega
  bijective_head := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b h ↦ ?_, rfl⟩
    have hv := congrArg Subtype.val h
    rcases a with ⟨⟨xa, _⟩, ha⟩; rcases b with ⟨⟨xb, _⟩, hb⟩
    match xa, xb with
    | 1, _ => exact False.elim (ha (by decide : (1 : Fin 3) ∈ g2Ex3Spec.rowSet))
    | _, 1 => exact False.elim (hb (by decide : (1 : Fin 3) ∈ g2Ex3Spec.rowSet))
    | n + 3, _ => omega
    | _, n + 3 => omega
    | 0, 0 | 2, 2 => rfl
    | 0, 2 => exact absurd hv hd
    | 2, 0 => exact absurd hv.symm hd

/-- Explicit list of the `7` reduced contributors in `ReducedContributor g2Graph g2Ex3Spec`
(`Fig8TMPExample3.pdf`). -/
def g2Ex3List (k : Fin 7) : ReducedContributor g2Graph g2Ex3Spec :=
  match k with
  | 0 => mkG2Ex3 ⟨0, 1, rfl⟩ ⟨4, 4, rfl⟩ rfl rfl (by decide) (by decide) (by decide)
  | 1 => mkG2Ex3 ⟨0, 1, rfl⟩ ⟨6, 6, rfl⟩ rfl rfl (by decide) (by decide) (by decide)
  | 2 => mkG2Ex3 ⟨0, 1, rfl⟩ ⟨2, 2, rfl⟩ rfl rfl (by decide) (by decide) (by decide)
  | 3 => mkG2Ex3 ⟨5, 6, rfl⟩ ⟨2, 1, rfl⟩ rfl rfl (by decide) (by decide) (by decide)
  | 4 => mkG2Ex3 ⟨5, 6, rfl⟩ ⟨4, 3, rfl⟩ rfl rfl (by decide) (by decide) (by decide)
  | 5 => mkG2Ex3 ⟨0, 2, rfl⟩ ⟨4, 3, rfl⟩ rfl rfl (by decide) (by decide) (by decide)
  | 6 => mkG2Ex3 ⟨0, 2, rfl⟩ ⟨2, 1, rfl⟩ rfl rfl (by decide) (by decide) (by decide)

/-- Section 2.3 Example 3: `ReducedContributor g2Graph g2Ex3Spec` has `7` elements (`5` with
`csgn = -1`, `2` with `csgn = 1`), the `5` edge-monic ones satisfy `4 * (-1) + 1 = -3`, and the
`2` non-edge-monic ones (`k = 2, 6`) share a tail-equivalence class and cancel (`-1 + 1 = 0`). -/
theorem g2_ex3_example :
    Fintype.card (ReducedContributor g2Graph g2Ex3Spec) = 7 ∧
      (∑ c : ReducedContributor g2Graph g2Ex3Spec, c.csgn) = -3 ∧
      Fintype.card {c : ReducedContributor g2Graph g2Ex3Spec // c.IsEdgeMonic} = 5 ∧
      (∑ c : ReducedContributor g2Graph g2Ex3Spec with c.IsEdgeMonic, c.csgn) = -3 ∧
      (g2Ex3List 2).TailEquiv (g2Ex3List 6) ∧ ¬ (g2Ex3List 2).IsEdgeMonic ∧
      (g2Ex3List 2).csgn + (g2Ex3List 6).csgn = 0 := by
  have h0 : (0 : Fin 3) ∉ g2Ex3Spec.rowSet := by decide
  have h2 : (2 : Fin 3) ∉ g2Ex3Spec.rowSet := by decide
  let cls (c : ReducedContributor g2Graph g2Ex3Spec) : Fin 7 :=
    if (c.step ⟨0, h0⟩).headInc = 1 then
      if (c.step ⟨2, h2⟩).tailInc = 4 then 0 else if (c.step ⟨2, h2⟩).tailInc = 6 then 1 else 2
    else if (c.step ⟨0, h0⟩).tailInc = 5 then
      if (c.step ⟨2, h2⟩).tailInc = 2 then 3 else 4
    else if (c.step ⟨2, h2⟩).tailInc = 4 then 5 else 6
  let e : Fin 7 ≃ ReducedContributor g2Graph g2Ex3Spec :=
    { toFun := g2Ex3List
      invFun := cls
      left_inv := fun k ↦ by fin_cases k <;> rfl
      right_inv := fun c ↦ by
        have ht0 : (c.step ⟨0, h0⟩).tailVertex = 0 := c.tail_port _
        have ht2 : (c.step ⟨2, h2⟩).tailVertex = 2 := c.tail_port _
        have hh0 : (c.step ⟨0, h0⟩).headVertex ≠ 0 := fun h ↦
          c.head_notMem _ (by rw [h]; decide)
        have hh2 : (c.step ⟨2, h2⟩).headVertex ≠ 0 := fun h ↦
          c.head_notMem _ (by rw [h]; decide)
        have hd : (c.step ⟨0, h0⟩).headVertex ≠ (c.step ⟨2, h2⟩).headVertex := fun h ↦
          (by decide : (0 : Fin 3) ≠ 2)
            (congrArg Subtype.val (c.headEquiv.injective (Subtype.ext h)))
        rw [SignedIncidenceHypergraph.P1Map.headVertex_def,
          SignedIncidenceHypergraph.P1Map.headVertex_def] at hd
        rcases g2_p1_at_0_ne0 ht0 hh0 with ⟨ha0, hb0⟩ | ⟨ha0, hb0⟩ | ⟨ha0, hb0⟩ <;>
          rcases g2_p1_at_2_ne0 ht2 hh2 with
            ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩ <;>
          try (exfalso; apply hd; first | (rw [hb0, hb2]; done) | (rw [hb0, hb2]; decide))
        all_goals
          dsimp only [cls]
          simp only [ha0, hb0, ha2]
          repeat (first | rw [ite_true] | rw [ite_eq_right (by decide)])
          apply ReducedContributor.ext; funext ⟨⟨x, hlt⟩,
            hx⟩; apply SignedIncidenceHypergraph.P1Map.ext
          · match x with
            | 0 => exact ha0.symm
            | 1 => exact False.elim (hx (by decide : (1 : Fin 3) ∈ g2Ex3Spec.rowSet))
            | 2 => exact ha2.symm
            | n + 3 => omega
          · match x with
            | 0 => exact hb0.symm
            | 1 => exact False.elim (hx (by decide : (1 : Fin 3) ∈ g2Ex3Spec.rowSet))
            | 2 => exact hb2.symm
            | n + 3 => omega }
  have hcsgn : ∀ k : Fin 7, (g2Ex3List k).csgn = match k with | 5 | 6 => 1 | _ => -1 := fun k ↦ by
    have hperm : ∀ k : Fin 7, (g2Ex3List k).unreducedPerm = match k with
        | 0 | 1 | 2 => Equiv.swap 0 1
        | _ => Equiv.swap 1 0 * Equiv.swap 0 2 := fun k ↦ by
      ext v; fin_cases k <;> fin_cases v <;> decide
    fin_cases k
    all_goals
      rw [ReducedContributor.csgn_eq_perm_sign_mul_prod, hperm]
      rw [Finset.prod_eq_mul_prod_sdiff_singleton
        (⟨0, h0⟩ : {v : Fin 3 // v ∉ g2Ex3Spec.rowSet}) _
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      have hrest : (Finset.univ \ {⟨0, h0⟩} : Finset {v : Fin 3 // v ∉ g2Ex3Spec.rowSet}) =
          {⟨2, h2⟩} := by
        ext ⟨⟨x, _⟩, hx⟩; match x with
        | 0 => simp
        | 1 => exact False.elim (hx (by decide : (1 : Fin 3) ∈ g2Ex3Spec.rowSet))
        | 2 => simp
        | n + 3 => omega
      rw [hrest, Finset.prod_singleton]
      dsimp only [g2Ex3List, mkG2Ex3, SignedIncidenceHypergraph.P1Map.stepSign_def]
      decide
  have hm : ∀ k : Fin 7, (g2Ex3List k).IsEdgeMonic ↔ (k ≠ 2 ∧ k ≠ 6) := fun k ↦ by
    fin_cases k <;> simp only [g2Ex3List, mkG2Ex3, ReducedContributor.isEdgeMonic_iff]
    all_goals first
    | (refine ⟨fun _ ↦ by decide, fun _ a b he ↦ ?_⟩
       rcases a with ⟨⟨xa, _⟩, ha⟩; rcases b with ⟨⟨xb, _⟩, hb⟩
       match xa, xb with
       | 1, _ => exact False.elim (ha (by decide : (1 : Fin 3) ∈ g2Ex3Spec.rowSet))
       | _, 1 => exact False.elim (hb (by decide : (1 : Fin 3) ∈ g2Ex3Spec.rowSet))
       | n + 3, _ => omega
       | _, n + 3 => omega
       | 0, 0 | 2, 2 => rfl
       | 0, 2 | 2, 0 =>
         simp [SignedIncidenceHypergraph.P1Map.edge_def, g2Graph_attach] at he)
    | (refine ⟨fun h ↦ False.elim ?_, fun h ↦ False.elim (by simp at h)⟩
       have h02 : (⟨0, h0⟩ : {v : Fin 3 // v ∉ g2Ex3Spec.rowSet}) = ⟨2, h2⟩ :=
         @h ⟨0, h0⟩ ⟨2, h2⟩
           (by simp [SignedIncidenceHypergraph.P1Map.edge_def, g2Graph_attach])
       exact (by decide : (0 : Fin 3) ≠ 2) (congrArg Subtype.val h02))
  have hcard : Fintype.card (ReducedContributor g2Graph g2Ex3Spec) = 7 := by
    rw [← Fintype.card_congr e, Fintype.card_fin]
  have hsum : (∑ c : ReducedContributor g2Graph g2Ex3Spec, c.csgn) = -3 := by
    rw [Fintype.sum_equiv e.symm (fun c ↦ c.csgn) (fun k ↦ (g2Ex3List k).csgn)
      (fun c ↦ congrArg ReducedContributor.csgn (e.apply_symm_apply c).symm)]
    simp_rw [hcsgn]; decide
  have hm5 : Fintype.card {c : ReducedContributor g2Graph g2Ex3Spec // c.IsEdgeMonic} = 5 := by
    have heqv := Equiv.subtypeEquiv e (fun k ↦ (hm k).symm)
    rw [← Fintype.card_congr heqv]; decide
  have hmsum : (∑ c : ReducedContributor g2Graph g2Ex3Spec with c.IsEdgeMonic, c.csgn) = -3 := by
    rw [sum_csgn_edgeMonic_eq_sum_csgn, hsum]
  have htail26 : (g2Ex3List 2).TailEquiv (g2Ex3List 6) := fun ⟨⟨x, _⟩, hx⟩ ↦
    match x with
    | 0 | 2 => rfl
    | 1 => False.elim (hx (by decide : (1 : Fin 3) ∈ g2Ex3Spec.rowSet))
    | n + 3 => by omega
  have hnm2 : ¬ (g2Ex3List 2).IsEdgeMonic := by simp [hm 2]
  have hcancel : (g2Ex3List 2).csgn + (g2Ex3List 6).csgn = 0 := by
    rw [hcsgn 2, hcsgn 6]; norm_num
  exact ⟨hcard, hsum, hm5, hmsum, htail26, hnm2, hcancel⟩

end Papers.arxiv_2506_12271
