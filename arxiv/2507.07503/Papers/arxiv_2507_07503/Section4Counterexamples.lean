module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Gorazd, "Cocompact unfolding trees",
   arXiv:2507.07503, https://arxiv.org/abs/2507.07503. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_07503.MainTheorem

import Mathlib.Data.Fin.VecNotation

/-!
# Section 4 Counterexamples: Root-Target Inclusion and Step 4 Completeness

This module formalizes two explicit finite counterexamples under standard Lean axioms to claims
in Section 4 (`main.tex` lines 1434, 1436, and 1447–1449) of Roman Gorazd's
*Cocompact unfolding trees* (`arXiv:2507.07503`):

1. **`SevenCounterVertex` (`sevenCounter_refutes_subset_targets`, `main.tex` lines 1434, 1436)**:
   a 7-vertex rooted, sink-free, non-redundant quiver `(H, S)` with `t⁻¹(S) = ∅`, strongly
   connected non-redundant `H \ {S}`, and a 4-label `ActualLabelling`, where every `v ∈ H \ {S}`
   (including `a0, a1, a2` sharing neighbours with `S`) fails `t(o⁻¹(S)) ⊆ t(o⁻¹(v))`.
2. **`NoVpVertex` (`noVp_refutes_step4_completeness`, `main.tex` lines 1447–1449)**:
   a 20-vertex strongly connected, source-free, sink-free, non-redundant quiver whose spider
   attachment `noVpGamma` at class `0` yields a rooted, sink-free, non-redundant, actually
   labelled (hence cocompact) quiver `SpiderGraph NoVpVertex noVpGamma`, yet *no* vertex
   `v : NoVpVertex` has an outgoing neighbour `v_p` satisfying `L.label v_p = L.prevLabel v` under
   *any* `PreActualLabelling` `L` (in particular under `coarsestPreActualLabelling`).

## Formalization notes
1. `main.tex` lines 1434 and 1436 assert that in an actually labelled non-redundant rooted graph
   `(H, S)`, any `v ∈ VH` sharing a neighbour with `S` must satisfy `t(o⁻¹(S)) ⊆ t(o⁻¹(v))`, and
   likewise `γ([n]) ⊆ t(o⁻¹(v))` for a spider extension (`sevenCounter_refutes_subset_targets`).
2. `main.tex` lines 1447–1449 restrict the Step 4 search over spider attachments to vertices
   `v ∈ VG` possessing an outgoing neighbour `v_p` with `l(v_p) = l_p(v)`.
   `noVp_refutes_step4_completeness` constructs a 20-vertex witness where `SpiderGraph NoVpVertex
   noVpGamma` is cocompact while no such `(v, v_p)` exists.
-/

public section

namespace Papers.arxiv_2507_07503

universe w

/-! ### 1. 7-Vertex Counterexample to Target-Inclusion (`main.tex` lines 1434, 1436) -/

section SubsetTargetsCounterexample

/-- Local `Finite` instance on outgoing stars in a complement subquiver. -/
local instance instFiniteStarComplSubquiverSec4 {V : Type*} [Quiver V]
    [∀ u : V, Finite (Quiver.Star u)] (H : Set V) (u : Quiver.ComplSubquiver H) :
    Finite (Quiver.Star u) := Quiver.ComplSubquiver.finite_star u

/-- 7-vertex quiver `H = {S, a0, a1, a2, v0, v1, v2}` refuting the forward assertions of
`main.tex` lines 1434 and 1436 (`S → {v0, v1, v2}`, `vi →^{i+1} ai`, `ai → {vj | j ≠ i}`). -/
inductive SevenCounterVertex : Type
  /-- Root vertex `S` with one arrow to each `v0, v1, v2`. -/
  | S : SevenCounterVertex
  /-- Vertex `a0` with arrows to `v1` and `v2`. -/
  | a0 : SevenCounterVertex
  /-- Vertex `a1` with arrows to `v0` and `v2`. -/
  | a1 : SevenCounterVertex
  /-- Vertex `a2` with arrows to `v0` and `v1`. -/
  | a2 : SevenCounterVertex
  /-- Vertex `v0` with `1` arrow to `a0`. -/
  | v0 : SevenCounterVertex
  /-- Vertex `v1` with `2` arrows to `a1`. -/
  | v1 : SevenCounterVertex
  /-- Vertex `v2` with `3` arrows to `a2`. -/
  | v2 : SevenCounterVertex
  deriving DecidableEq

/-- `Fintype` instance on `SevenCounterVertex`. -/
instance instFintypeSevenCounterVertex : Fintype SevenCounterVertex :=
  ⟨{.S, .a0, .a1, .a2, .v0, .v1, .v2}, fun x ↦ by cases x <;> simp⟩

/-- Quiver instance on `SevenCounterVertex`. -/
instance instQuiverSevenCounterVertex : Quiver.{0} SevenCounterVertex where
  Hom
    | .S, .v0 | .S, .v1 | .S, .v2 => Unit
    | .v0, .a0 => Unit
    | .v1, .a1 => Fin 2
    | .v2, .a2 => Fin 3
    | .a0, .v1 | .a0, .v2 => Unit
    | .a1, .v0 | .a1, .v2 => Unit
    | .a2, .v0 | .a2, .v1 => Unit
    | _, _ => Empty

/-- `Fintype` instance on hom-types of `SevenCounterVertex`. -/
instance instFintypeHomSevenCounterVertex (x y : SevenCounterVertex) :
    Fintype (@Quiver.Hom SevenCounterVertex instQuiverSevenCounterVertex x y) := by
  cases x <;> cases y <;> dsimp [Quiver.Hom] <;> infer_instance

private def sevenStarEquivS : Quiver.Star SevenCounterVertex.S ≃ Fin 3 where
  toFun
    | ⟨.v0, ()⟩ => 0 | ⟨.v1, ()⟩ => 1 | ⟨.v2, ()⟩ => 2
    | ⟨.S, e⟩ | ⟨.a0, e⟩ | ⟨.a1, e⟩ | ⟨.a2, e⟩ => Empty.elim e
  invFun | 0 => ⟨.v0, ()⟩ | 1 => ⟨.v1, ()⟩ | 2 => ⟨.v2, ()⟩
  left_inv
    | ⟨.v0, ()⟩ | ⟨.v1, ()⟩ | ⟨.v2, ()⟩ => rfl
    | ⟨.S, e⟩ | ⟨.a0, e⟩ | ⟨.a1, e⟩ | ⟨.a2, e⟩ => Empty.elim e
  right_inv i := by fin_cases i <;> rfl

private def sevenStarEquivA0 : Quiver.Star SevenCounterVertex.a0 ≃ Bool where
  toFun
    | ⟨.v1, ()⟩ => true | ⟨.v2, ()⟩ => false
    | ⟨.S, e⟩ | ⟨.a0, e⟩ | ⟨.a1, e⟩ | ⟨.a2, e⟩ | ⟨.v0, e⟩ => Empty.elim e
  invFun | true => ⟨.v1, ()⟩ | false => ⟨.v2, ()⟩
  left_inv
    | ⟨.v1, ()⟩ | ⟨.v2, ()⟩ => rfl
    | ⟨.S, e⟩ | ⟨.a0, e⟩ | ⟨.a1, e⟩ | ⟨.a2, e⟩ | ⟨.v0, e⟩ => Empty.elim e
  right_inv | true | false => rfl

private def sevenStarEquivA1 : Quiver.Star SevenCounterVertex.a1 ≃ Bool where
  toFun
    | ⟨.v0, ()⟩ => true | ⟨.v2, ()⟩ => false
    | ⟨.S, e⟩ | ⟨.a0, e⟩ | ⟨.a1, e⟩ | ⟨.a2, e⟩ | ⟨.v1, e⟩ => Empty.elim e
  invFun | true => ⟨.v0, ()⟩ | false => ⟨.v2, ()⟩
  left_inv
    | ⟨.v0, ()⟩ | ⟨.v2, ()⟩ => rfl
    | ⟨.S, e⟩ | ⟨.a0, e⟩ | ⟨.a1, e⟩ | ⟨.a2, e⟩ | ⟨.v1, e⟩ => Empty.elim e
  right_inv | true | false => rfl

private def sevenStarEquivA2 : Quiver.Star SevenCounterVertex.a2 ≃ Bool where
  toFun
    | ⟨.v0, ()⟩ => true | ⟨.v1, ()⟩ => false
    | ⟨.S, e⟩ | ⟨.a0, e⟩ | ⟨.a1, e⟩ | ⟨.a2, e⟩ | ⟨.v2, e⟩ => Empty.elim e
  invFun | true => ⟨.v0, ()⟩ | false => ⟨.v1, ()⟩
  left_inv
    | ⟨.v0, ()⟩ | ⟨.v1, ()⟩ => rfl
    | ⟨.S, e⟩ | ⟨.a0, e⟩ | ⟨.a1, e⟩ | ⟨.a2, e⟩ | ⟨.v2, e⟩ => Empty.elim e
  right_inv | true | false => rfl

private def sevenStarEquivV0 : Quiver.Star SevenCounterVertex.v0 ≃ Unit where
  toFun
    | ⟨.a0, ()⟩ => ()
    | ⟨.S, e⟩ | ⟨.a1, e⟩ | ⟨.a2, e⟩ | ⟨.v0, e⟩ | ⟨.v1, e⟩ | ⟨.v2, e⟩ => Empty.elim e
  invFun _ := ⟨.a0, ()⟩
  left_inv
    | ⟨.a0, ()⟩ => rfl
    | ⟨.S, e⟩ | ⟨.a1, e⟩ | ⟨.a2, e⟩ | ⟨.v0, e⟩ | ⟨.v1, e⟩ | ⟨.v2, e⟩ => Empty.elim e
  right_inv _ := rfl

private def sevenStarEquivV1 : Quiver.Star SevenCounterVertex.v1 ≃ Fin 2 where
  toFun
    | ⟨.a1, i⟩ => i
    | ⟨.S, e⟩ | ⟨.a0, e⟩ | ⟨.a2, e⟩ | ⟨.v0, e⟩ | ⟨.v1, e⟩ | ⟨.v2, e⟩ => Empty.elim e
  invFun i := ⟨.a1, i⟩
  left_inv
    | ⟨.a1, _⟩ => rfl
    | ⟨.S, e⟩ | ⟨.a0, e⟩ | ⟨.a2, e⟩ | ⟨.v0, e⟩ | ⟨.v1, e⟩ | ⟨.v2, e⟩ => Empty.elim e
  right_inv _ := rfl

private def sevenStarEquivV2 : Quiver.Star SevenCounterVertex.v2 ≃ Fin 3 where
  toFun
    | ⟨.a2, i⟩ => i
    | ⟨.S, e⟩ | ⟨.a0, e⟩ | ⟨.a1, e⟩ | ⟨.v0, e⟩ | ⟨.v1, e⟩ | ⟨.v2, e⟩ => Empty.elim e
  invFun i := ⟨.a2, i⟩
  left_inv
    | ⟨.a2, _⟩ => rfl
    | ⟨.S, e⟩ | ⟨.a0, e⟩ | ⟨.a1, e⟩ | ⟨.v0, e⟩ | ⟨.v1, e⟩ | ⟨.v2, e⟩ => Empty.elim e
  right_inv _ := rfl

private lemma seven_star_card (x : SevenCounterVertex) :
    Fintype.card (Quiver.Star x) = match x with
      | .S => 3 | .a0 => 2 | .a1 => 2 | .a2 => 2 | .v0 => 1 | .v1 => 2 | .v2 => 3 := by
  cases x
  · exact (Fintype.card_congr sevenStarEquivS).trans (by decide)
  · exact (Fintype.card_congr sevenStarEquivA0).trans (by decide)
  · exact (Fintype.card_congr sevenStarEquivA1).trans (by decide)
  · exact (Fintype.card_congr sevenStarEquivA2).trans (by decide)
  · exact (Fintype.card_congr sevenStarEquivV0).trans (by decide)
  · exact (Fintype.card_congr sevenStarEquivV1).trans (by decide)
  · exact (Fintype.card_congr sevenStarEquivV2).trans (by decide)

private def sevenDepth2Hash (x : SevenCounterVertex) : ℕ :=
  let d1 (y : SevenCounterVertex) : ℕ := match y with
    | .S => 3 | .a0 => 2 | .a1 => 2 | .a2 => 2 | .v0 => 1 | .v1 => 2 | .v2 => 3
  let step (z : ℕ) : ℕ := z * z + 7 * z + 1
  (Finset.univ.sum fun s : Quiver.Star x ↦ step (d1 s.1)) * 10 + d1 x

private lemma seven_nonRedundant : Quiver.IsNonRedundant SevenCounterVertex := by
  intro rel u w h
  have hd1 : ∀ a b : SevenCounterVertex, rel.vertSetoid.r a b →
      (match a with | .S => 3 | .a0 => 2 | .a1 => 2 | .a2 => 2 | .v0 => 1 | .v1 => 2 | .v2 => 3) =
      (match b with | .S => 3 | .a0 => 2 | .a1 => 2 | .a2 => 2 | .v0 => 1 | .v1 => 2 | .v2 => 3) :=
    fun a b hab ↦ by
      rw [← seven_star_card a, ← seven_star_card b]; exact Fintype.card_congr (rel.starEquiv hab)
  have hsum : sevenDepth2Hash u = sevenDepth2Hash w := by
    simp only [sevenDepth2Hash, hd1 u w h]
    congr 2
    exact Fintype.sum_equiv (rel.starEquiv h) _ _ fun s ↦ by rw [hd1 s.1 _ (rel.target_rel h s)]
  have hinj : ∀ a b : SevenCounterVertex, sevenDepth2Hash a = sevenDepth2Hash b → a = b := by
    decide
  exact hinj u w hsum

private def sevenLbl : SevenCounterVertex → Fin 4
  | .S | .a0 | .a1 | .a2 => 0 | .v0 => 1 | .v1 => 2 | .v2 => 3

private def sevenPrev : { x : SevenCounterVertex // x ≠ .S } → Fin 4
  | ⟨.S, h⟩ => (h rfl).elim
  | ⟨.a0, _⟩ => 1 | ⟨.a1, _⟩ => 2 | ⟨.a2, _⟩ => 3
  | ⟨.v0, _⟩ | ⟨.v1, _⟩ | ⟨.v2, _⟩ => 0

private def sevenMultiset : Fin 4 → Multiset (Fin 4)
  | 0 => {1, 2, 3} | 1 => {0, 0} | 2 => {0, 0, 0} | 3 => {0, 0, 0, 0}

/-- **Refutation of `main.tex` lines 1434 and 1436**: `SevenCounterVertex` rooted at `.S` is
sink-free, non-redundant (with strongly connected non-redundant complement `G := H \ {S}`), and
admits a 4-label actual labelling (hence cocompact unfolding tree), yet *no* non-root vertex `v`
(including `a0, a1, a2` sharing neighbours with `.S`) satisfies `t(o⁻¹(S)) ⊆ t(o⁻¹(v))`. -/
theorem sevenCounter_refutes_subset_targets :
    Quiver.IsRootedGraph SevenCounterVertex .S ∧
      Quiver.HasNoSinks SevenCounterVertex ∧
      (∀ u : SevenCounterVertex, IsEmpty (u ⟶ .S)) ∧
      Quiver.IsNonRedundant SevenCounterVertex ∧
      Quiver.IsNonRedundant
        (Quiver.ComplSubquiver ({SevenCounterVertex.S} : Set SevenCounterVertex)) ∧
      Quiver.IsStronglyConnected
        (Quiver.ComplSubquiver ({SevenCounterVertex.S} : Set SevenCounterVertex)) ∧
      HasActualLabelling SevenCounterVertex .S ∧
      (∀ v : Quiver.ComplSubquiver ({SevenCounterVertex.S} : Set SevenCounterVertex),
        ¬ ∀ w : Quiver.ComplSubquiver ({SevenCounterVertex.S} : Set SevenCounterVertex),
          Nonempty (SevenCounterVertex.S ⟶ w.1) → Nonempty (v ⟶ w)) := by
  have hNoIn : ∀ u : SevenCounterVertex, IsEmpty (u ⟶ .S) := fun u ↦
    ⟨fun e ↦ by cases u <;> exact Empty.elim e⟩
  let eSv0 : SevenCounterVertex.S ⟶ .v0 := ()
  let eSv1 : SevenCounterVertex.S ⟶ .v1 := ()
  let eSv2 : SevenCounterVertex.S ⟶ .v2 := ()
  let ev0a0 : SevenCounterVertex.v0 ⟶ .a0 := ()
  let ev1a1 : SevenCounterVertex.v1 ⟶ .a1 := (0 : Fin 2)
  let ev2a2 : SevenCounterVertex.v2 ⟶ .a2 := (0 : Fin 3)
  have hRoot : Quiver.IsRootedGraph SevenCounterVertex .S
    | .S => ⟨.nil⟩
    | .v0 => ⟨eSv0.toPath⟩ | .v1 => ⟨eSv1.toPath⟩ | .v2 => ⟨eSv2.toPath⟩
    | .a0 => ⟨eSv0.toPath.cons ev0a0⟩
    | .a1 => ⟨eSv1.toPath.cons ev1a1⟩
    | .a2 => ⟨eSv2.toPath.cons ev2a2⟩
  have hNS : Quiver.HasNoSinks SevenCounterVertex :=
    (Quiver.hasNoSinks_iff_nonempty_star SevenCounterVertex).mpr fun
      | .S => ⟨⟨.v0, ()⟩⟩ | .a0 => ⟨⟨.v1, ()⟩⟩ | .a1 => ⟨⟨.v0, ()⟩⟩ | .a2 => ⟨⟨.v0, ()⟩⟩
      | .v0 => ⟨⟨.a0, ()⟩⟩ | .v1 => ⟨⟨.a1, (0 : Fin 2)⟩⟩ | .v2 => ⟨⟨.a2, (0 : Fin 3)⟩⟩
  have hNR_compl : Quiver.IsNonRedundant
      (Quiver.ComplSubquiver ({SevenCounterVertex.S} : Set SevenCounterVertex)) := by
    intro rel ⟨u, hu⟩ ⟨w, hw⟩ h
    let complEqv (a : SevenCounterVertex) (ha : ¬ a = .S) :
        Quiver.Star a ≃ Quiver.Star
          (⟨a, ha⟩ : Quiver.ComplSubquiver ({SevenCounterVertex.S} : Set SevenCounterVertex)) :=
      (Equiv.ofBijective _ (complRoot_incl_star_bijective hNoIn ⟨a, ha⟩)).symm
    let habS {a b : SevenCounterVertex}
        (h : (a = .S ∧ b = .S) ∨ ∃ (ha : ¬ a = .S) (hb : ¬ b = .S),
          rel.vertSetoid.r ⟨a, ha⟩ ⟨b, hb⟩) (ha : a = .S) : b = .S := by
      rcases h with ⟨_, hb⟩ | ⟨ha', _, _⟩
      · exact hb
      · exact (ha' ha).elim
    let habC {a b : SevenCounterVertex}
        (h : (a = .S ∧ b = .S) ∨ ∃ (ha : ¬ a = .S) (hb : ¬ b = .S),
          rel.vertSetoid.r ⟨a, ha⟩ ⟨b, hb⟩) (ha : ¬ a = .S) :
        ∃ hb : ¬ b = .S, rel.vertSetoid.r ⟨a, ha⟩ ⟨b, hb⟩ := by
      rcases h with ⟨ha', _⟩ | ⟨_, hb, hrel⟩
      · exact (ha ha').elim
      · exact ⟨hb, hrel⟩
    let rel' : Quiver.NonEdgeCollapsingRel SevenCounterVertex :=
      { vertSetoid :=
          { r a b := (a = .S ∧ b = .S) ∨
              ∃ (ha : a ∉ ({SevenCounterVertex.S} : Set SevenCounterVertex))
                (hb : b ∉ ({SevenCounterVertex.S} : Set SevenCounterVertex)),
                rel.vertSetoid.r ⟨a, ha⟩ ⟨b, hb⟩
            iseqv :=
              { refl a := if ha : a = .S then .inl ⟨ha, ha⟩ else
                  .inr ⟨ha, ha, rel.vertSetoid.iseqv.refl _⟩
                symm {a b} := fun
                  | .inl ⟨ha, hb⟩ => .inl ⟨hb, ha⟩
                  | .inr ⟨ha, hb, hab⟩ => .inr ⟨hb, ha, rel.vertSetoid.iseqv.symm hab⟩
                trans {a b c} := fun
                  | .inl ⟨ha, hb⟩, .inl ⟨_, hc⟩ => .inl ⟨ha, hc⟩
                  | .inl ⟨_, hb⟩, .inr ⟨hb', _, _⟩ => (hb' hb).elim
                  | .inr ⟨_, hb, _⟩, .inl ⟨hb', _⟩ => (hb hb').elim
                  | .inr ⟨ha, _, hab⟩, .inr ⟨_, hc, hbc⟩ =>
                    .inr ⟨ha, hc, rel.vertSetoid.iseqv.trans hab hbc⟩ } }
        starEquiv {a b} hab :=
          if ha : a = .S then Equiv.cast (by subst ha; rw [habS hab rfl])
          else ((complEqv a ha).trans (rel.starEquiv (habC hab ha).2)).trans
            (complEqv b (habC hab ha).1).symm
        starEquiv_refl a := by
          by_cases ha : a = .S
          · subst ha; simp
          · simp only [dite_eq_right ha]
            exact Equiv.ext fun s ↦ by
              dsimp only [Equiv.trans_apply, Equiv.refl_apply]
              rw [rel.starEquiv_refl]
              exact (complEqv a ha).symm_apply_apply s
        starEquiv_trans {a b c} hab hbc s := by
          by_cases ha : a = .S
          · have hb := habS hab ha
            have hc := habS hbc hb
            subst ha hb hc; rfl
          · have hb := (habC hab ha).1
            simp only [dite_eq_right ha, dite_eq_right hb, Equiv.trans_apply]
            rw [rel.starEquiv_trans _ _, (complEqv b hb).apply_symm_apply]
        target_rel {a b} hab s := by
          by_cases ha : a = .S
          · have hb := habS hab ha
            subst ha hb
            by_cases hs : s.1 = .S
            · exact .inl ⟨hs, hs⟩
            · exact .inr ⟨hs, hs, rel.vertSetoid.iseqv.refl _⟩
          · simp only [dite_eq_right ha, Equiv.trans_apply]
            have hs_ne : s.1 ∉ ({SevenCounterVertex.S} : Set SevenCounterVertex) :=
              fun h ↦ (hNoIn a).false (Quiver.homOfEq s.2 rfl (Set.mem_singleton_iff.mp h))
            have hca : (complEqv a ha s).1 = ⟨s.1, hs_ne⟩ := Subtype.ext <|
              congrArg Sigma.fst ((Equiv.ofBijective _
                (complRoot_incl_star_bijective hNoIn ⟨a, ha⟩)).apply_symm_apply s)
            have ht := rel.target_rel (habC hab ha).2 (complEqv a ha s)
            rw [hca] at ht
            exact .inr ⟨hs_ne, (rel.starEquiv (habC hab ha).2 (complEqv a ha s)).1.2, ht⟩ }
    exact Subtype.ext (seven_nonRedundant rel' u w (.inr ⟨hu, hw, h⟩))
  have hSC : Quiver.IsStronglyConnected
      (Quiver.ComplSubquiver ({SevenCounterVertex.S} : Set SevenCounterVertex)) := by
    rw [Quiver.isStronglyConnected_iff]
    let cyc : Fin 6 → Quiver.ComplSubquiver ({SevenCounterVertex.S} : Set SevenCounterVertex)
      | 0 => ⟨.v0, by simp⟩ | 1 => ⟨.a0, by simp⟩ | 2 => ⟨.v1, by simp⟩
      | 3 => ⟨.a1, by simp⟩ | 4 => ⟨.v2, by simp⟩ | 5 => ⟨.a2, by simp⟩
    have hstep (i : Fin 6) : Nonempty (cyc i ⟶ cyc (i + 1)) := by
      fin_cases i
      · exact ⟨Quiver.ComplSubquiver.ofHom _ _ ()⟩
      · exact ⟨Quiver.ComplSubquiver.ofHom _ _ ()⟩
      · exact ⟨Quiver.ComplSubquiver.ofHom _ _ (0 : Fin 2)⟩
      · exact ⟨Quiver.ComplSubquiver.ofHom _ _ ()⟩
      · exact ⟨Quiver.ComplSubquiver.ofHom _ _ (0 : Fin 3)⟩
      · exact ⟨Quiver.ComplSubquiver.ofHom _ _ ()⟩
    have hreach_succ (k : ℕ) (i : Fin 6) :
        Nonempty (Quiver.Path (cyc i) (cyc (i + ⟨k % 6, Nat.mod_lt _ (by omega)⟩))) := by
      induction k generalizing i with
      | zero => exact ⟨Quiver.Path.cast rfl (congrArg cyc (by simp)) .nil⟩
      | succ k ih =>
        obtain ⟨p⟩ := ih (i + 1)
        have heq : (i + 1) + ⟨k % 6, Nat.mod_lt _ (by omega)⟩ =
            i + ⟨(k + 1) % 6, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by
          simp only [Fin.val_add, Fin.val_one]; omega)
        exact ⟨(hstep i).some.toPath.comp (Quiver.Path.cast rfl (congrArg cyc heq) p)⟩
    intro x y
    have hmem (z : Quiver.ComplSubquiver ({SevenCounterVertex.S} : Set SevenCounterVertex)) :
        ∃ i : Fin 6, cyc i = z := by
      rcases z with ⟨_ | _ | _ | _ | _ | _ | _, h⟩
      · exact (h rfl).elim
      · exact ⟨1, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨5, rfl⟩
      · exact ⟨0, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨4, rfl⟩
    obtain ⟨i, rfl⟩ := hmem x
    obtain ⟨j, rfl⟩ := hmem y
    obtain ⟨p⟩ := hreach_succ ((j - i).val) i
    have hj : i + ⟨(j - i).val % 6, Nat.mod_lt _ (by omega)⟩ = j := Fin.ext (by
      simp only [Fin.val_add, Fin.val_sub]; omega)
    exact ⟨Quiver.Path.cast rfl (congrArg cyc hj) p⟩
  let L : ActualLabelling SevenCounterVertex .S (Fin 4) :=
    { no_incoming_root := hNoIn
      label := sevenLbl
      prevLabel := sevenPrev
      multiset := sevenMultiset
      out_add_prev := fun ⟨v, hv⟩ ↦ by
        rcases v with _ | _ | _ | _ | _ | _ | _
        · exact (hv rfl).elim
        · change (outTargetMultiset SevenCounterVertex.a0).map sevenLbl + {1} = {1, 2, 3}
          rw [outTargetMultiset_eq_of_equiv sevenStarEquivA0.symm]; decide
        · change (outTargetMultiset SevenCounterVertex.a1).map sevenLbl + {2} = {1, 2, 3}
          rw [outTargetMultiset_eq_of_equiv sevenStarEquivA1.symm]; decide
        · change (outTargetMultiset SevenCounterVertex.a2).map sevenLbl + {3} = {1, 2, 3}
          rw [outTargetMultiset_eq_of_equiv sevenStarEquivA2.symm]; decide
        · change (outTargetMultiset SevenCounterVertex.v0).map sevenLbl + {0} = {0, 0}
          rw [outTargetMultiset_eq_of_equiv sevenStarEquivV0.symm]; decide
        · change (outTargetMultiset SevenCounterVertex.v1).map sevenLbl + {0} = {0, 0, 0}
          rw [outTargetMultiset_eq_of_equiv sevenStarEquivV1.symm]; decide
        · change (outTargetMultiset SevenCounterVertex.v2).map sevenLbl + {0} = {0, 0, 0, 0}
          rw [outTargetMultiset_eq_of_equiv sevenStarEquivV2.symm]; decide
      incoming_eq := fun {u} v e ↦ by
        rcases v with ⟨_ | _ | _ | _ | _ | _ | _, hv⟩ <;>
          rcases u with _ | _ | _ | _ | _ | _ | _ <;>
          first | exact (hv rfl).elim | exact Empty.elim e | rfl
      root_multiset := by
        change (outTargetMultiset SevenCounterVertex.S).map sevenLbl = {1, 2, 3}
        rw [outTargetMultiset_eq_of_equiv sevenStarEquivS.symm]; decide }
  refine ⟨hRoot, hNS, hNoIn, seven_nonRedundant, hNR_compl, hSC,
    hasActualLabelling_of_nonempty L, fun ⟨v, hv⟩ hSub ↦ ?_⟩
  rcases v with _ | _ | _ | _ | _ | _ | _
  · exact hv rfl
  · obtain ⟨e⟩ := hSub ⟨.v0, by simp⟩ ⟨()⟩; exact Empty.elim e
  · obtain ⟨e⟩ := hSub ⟨.v1, by simp⟩ ⟨()⟩; exact Empty.elim e
  · obtain ⟨e⟩ := hSub ⟨.v2, by simp⟩ ⟨()⟩; exact Empty.elim e
  · obtain ⟨e⟩ := hSub ⟨.v0, by simp⟩ ⟨()⟩; exact Empty.elim e
  · obtain ⟨e⟩ := hSub ⟨.v0, by simp⟩ ⟨()⟩; exact Empty.elim e
  · obtain ⟨e⟩ := hSub ⟨.v0, by simp⟩ ⟨()⟩; exact Empty.elim e

end SubsetTargetsCounterexample

/-! ### 2. 20-Vertex Counterexample to Step 4 Completeness (`main.tex` lines 1447–1449) -/

section NoVpCounterexample

/-- Vertex type of the 20-vertex strongly connected, non-redundant counterexample to Step 4 of
Section 4 (`main.tex` lines 1447–1449). -/
@[ext]
structure NoVpVertex : Type where
  /-- Index `0 ≤ val < 20`. -/
  val : Fin 20
  deriving DecidableEq

/-- Predecessor-class index `0..7` assigned to each vertex of `NoVpVertex`. -/
@[expose] def noVpPrevVec : Fin 20 → Fin 8 :=
  ![1, 3, 7, 0, 2, 5, 1, 6, 0, 5, 6, 6, 7, 1, 3, 2, 3, 4, 0, 4]

/-- Current-class index `0..7` assigned to each vertex of `NoVpVertex`. -/
@[expose] def noVpClsVec : Fin 20 → Fin 8 :=
  ![0, 0, 0, 1, 1, 1, 2, 2, 3, 3, 3, 4, 4, 5, 5, 6, 6, 6, 7, 7]

/-- Boolean adjacency predicate of `NoVpVertex`: an arrow from `a` to `b` exists iff
`noVpClsVec a = noVpPrevVec b` and `noVpPrevVec a ≠ noVpClsVec b`. -/
@[expose] def noVpAdj (a b : Fin 20) : Bool :=
  (noVpClsVec a == noVpPrevVec b) && (noVpPrevVec a != noVpClsVec b)

/-- Arrow type of `NoVpVertex`: at most one arrow between `a` and `b`, present iff
`noVpAdj a.val b.val = true`. -/
inductive NoVpHom (a b : NoVpVertex) : Type
  /-- Witness that `noVpAdj a.val b.val = true`. -/
  | mk : noVpAdj a.val b.val = true → NoVpHom a b

/-- `Fintype` instance on `NoVpVertex`. -/
instance instFintypeNoVpVertex : Fintype NoVpVertex :=
  Fintype.ofEquiv (Fin 20) ⟨NoVpVertex.mk, NoVpVertex.val, fun _ ↦ rfl, fun ⟨_⟩ ↦ rfl⟩

/-- Quiver instance on `NoVpVertex`. -/
instance instQuiverNoVpVertex : Quiver.{0} NoVpVertex where
  Hom := NoVpHom

/-- Computable `Fintype` instance on `NoVpHom a b`. -/
instance instFintypeNoVpHom (a b : NoVpVertex) : Fintype (a ⟶ b) :=
  if h : noVpAdj a.val b.val = true then
    ⟨{⟨h⟩}, fun ⟨_⟩ ↦ by simp⟩
  else
    ⟨∅, fun ⟨h'⟩ ↦ False.elim (h h')⟩

private def noVpFindPred : Fin 20 → Fin 20 :=
  ![4, 9, 19, 1, 7, 14, 3, 16, 0, 13, 15, 15, 18, 3, 8, 6, 8, 12, 0, 11]

private lemma noVpFindPred_spec : ∀ i : Fin 20, noVpAdj (noVpFindPred i) i = true := by decide

private def noVpFindSucc : Fin 20 → Fin 20 :=
  ![8, 3, 3, 6, 0, 0, 15, 4, 14, 1, 1, 19, 17, 9, 5, 10, 7, 7, 12, 2]

private lemma noVpFindSucc_spec : ∀ i : Fin 20, noVpAdj i (noVpFindSucc i) = true := by decide

private def noVpOutIdx (i : Fin 20) : List (Fin 20) :=
  (List.finRange 20).filter (noVpAdj i)

private def noVpReaches0 : ℕ → Fin 20 → Bool
  | 0, i => i == 0
  | k + 1, i => noVpReaches0 k i || (noVpOutIdx i).any (noVpReaches0 k)

private def noVpFrom0 : ℕ → Fin 20 → Bool
  | 0, i => i == 0
  | k + 1, i => noVpFrom0 k i || (List.finRange 20).any fun j ↦ noVpFrom0 k j && noVpAdj j i

private lemma noVpReaches0_spec : ∀ i : Fin 20, noVpReaches0 6 i = true := by decide
private lemma noVpFrom0_spec : ∀ i : Fin 20, noVpFrom0 6 i = true := by decide

private lemma noVp_path_to_zero (k : ℕ) : ∀ i : Fin 20, noVpReaches0 k i = true →
    Nonempty (Quiver.Path (NoVpVertex.mk i) ⟨0⟩) := by
  induction k with
  | zero =>
    intro i hi
    obtain rfl : i = 0 := Fin.ext (Nat.eq_of_beq_eq_true hi)
    exact ⟨.nil⟩
  | succ k ih =>
    intro i hi
    simp only [noVpReaches0, Bool.or_eq_true] at hi
    rcases hi with hk | hany
    · exact ih i hk
    · rw [List.any_eq_true] at hany
      obtain ⟨j, hj_mem, hj_rec⟩ := hany
      have hadj : noVpAdj i j = true := (List.mem_filter.mp hj_mem).2
      obtain ⟨p⟩ := ih j hj_rec
      exact ⟨(Quiver.Hom.toPath (NoVpHom.mk hadj : NoVpVertex.mk i ⟶ ⟨j⟩)).comp p⟩

private lemma noVp_path_from_zero (k : ℕ) : ∀ i : Fin 20, noVpFrom0 k i = true →
    Nonempty (Quiver.Path (NoVpVertex.mk 0) ⟨i⟩) := by
  induction k with
  | zero =>
    intro i hi
    obtain rfl : i = 0 := Fin.ext (Nat.eq_of_beq_eq_true hi)
    exact ⟨.nil⟩
  | succ k ih =>
    intro i hi
    simp only [noVpFrom0, Bool.or_eq_true] at hi
    rcases hi with hk | hany
    · exact ih i hk
    · rw [List.any_eq_true] at hany
      obtain ⟨j, _, hj_and⟩ := hany
      rw [Bool.and_eq_true] at hj_and
      obtain ⟨p⟩ := ih j hj_and.1
      exact ⟨(p.comp (Quiver.Hom.toPath (NoVpHom.mk hj_and.2 :
        NoVpVertex.mk j ⟶ ⟨i⟩))).cast rfl rfl⟩

private def noVpHashStep (x : ℕ) : ℕ := (x * x + 131 * x + 17) % 1000003

private def noVpHash : ℕ → Fin 20 → ℕ
  | 0, i => (noVpOutIdx i).length
  | d + 1, i =>
      (((noVpOutIdx i).map (fun j ↦ noVpHashStep (noVpHash d j))).sum * 7 +
        (noVpOutIdx i).length) % 1000003

private def noVpStarEquiv (u : NoVpVertex) :
    Quiver.Star u ≃ { j : Fin 20 // j ∈ noVpOutIdx u.val } where
  toFun s := ⟨s.1.val, List.mem_filter.mpr ⟨List.mem_finRange _, s.2.1⟩⟩
  invFun j := ⟨⟨j.1⟩, ⟨(List.mem_filter.mp j.2).2⟩⟩
  left_inv | ⟨⟨_⟩, ⟨_⟩⟩ => rfl
  right_inv _ := rfl

private lemma noVpOutIdx_nodup (i : Fin 20) : (noVpOutIdx i).Nodup :=
  (List.nodup_finRange 20).filter _

private lemma noVpHash_length_eq_card (u : NoVpVertex) :
    (noVpOutIdx u.val).length = Fintype.card (Quiver.Star u) := by
  have hnodup : (noVpOutIdx u.val).Nodup := noVpOutIdx_nodup u.val
  have h1 : Fintype.card { j : Fin 20 // j ∈ noVpOutIdx u.val } = (noVpOutIdx u.val).length := by
    rw [← List.toFinset_card_of_nodup hnodup]
    exact Fintype.card_of_subtype (noVpOutIdx u.val).toFinset fun _ ↦ List.mem_toFinset
  exact h1.symm.trans (Fintype.card_congr (noVpStarEquiv u)).symm

private lemma noVpHash_sum_eq (u : NoVpVertex) (f : Fin 20 → ℕ) :
    ((noVpOutIdx u.val).map f).sum = ∑ s : Quiver.Star u, f s.1.val := by
  have hnodup := noVpOutIdx_nodup u.val
  have hlist : ((noVpOutIdx u.val).map f).sum = ∑ j ∈ (noVpOutIdx u.val).toFinset, f j :=
    (List.sum_toFinset f hnodup).symm
  rw [hlist, ← Finset.sum_coe_sort (noVpOutIdx u.val).toFinset f]
  let eqv : Quiver.Star u ≃ { j : Fin 20 // j ∈ (noVpOutIdx u.val).toFinset } :=
    (noVpStarEquiv u).trans ⟨fun ⟨j, hj⟩ ↦ ⟨j, List.mem_toFinset.mpr hj⟩,
      fun ⟨j, hj⟩ ↦ ⟨j, List.mem_toFinset.mp hj⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  exact (Fintype.sum_equiv eqv _ _ fun _ ↦ rfl).symm

private lemma noVpHash_invariant (rel : Quiver.NonEdgeCollapsingRel NoVpVertex) (d : ℕ) :
    ∀ u w : NoVpVertex, rel.vertSetoid.r u w → noVpHash d u.val = noVpHash d w.val := by
  induction d with
  | zero =>
    intro u w h
    change (noVpOutIdx u.val).length = (noVpOutIdx w.val).length
    rw [noVpHash_length_eq_card u, noVpHash_length_eq_card w]
    exact Fintype.card_congr (rel.starEquiv h)
  | succ d ih =>
    intro u w h
    change (((noVpOutIdx u.val).map (fun j ↦ noVpHashStep (noVpHash d j))).sum * 7 +
        (noVpOutIdx u.val).length) % 1000003 =
      (((noVpOutIdx w.val).map (fun j ↦ noVpHashStep (noVpHash d j))).sum * 7 +
        (noVpOutIdx w.val).length) % 1000003
    rw [noVpHash_length_eq_card u, noVpHash_length_eq_card w,
      noVpHash_sum_eq u, noVpHash_sum_eq w, Fintype.card_congr (rel.starEquiv h)]
    have hsum : ∑ s : Quiver.Star u, noVpHashStep (noVpHash d s.1.val) =
        ∑ t : Quiver.Star w, noVpHashStep (noVpHash d t.1.val) :=
      Fintype.sum_equiv (rel.starEquiv h) _ _ fun s ↦
        congrArg noVpHashStep (ih s.1 (rel.starEquiv h s).1 (rel.target_rel h s))
    rw [hsum]

private lemma injOn_of_nodup_map {α β : Type*} {f : α → β} {l : List α}
    (h : (l.map f).Nodup) : ∀ ⦃a⦄, a ∈ l → ∀ ⦃b⦄, b ∈ l → f a = f b → a = b := by
  induction l with
  | nil => intro _ ha; cases ha
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at h
    intro a ha b hb hfab
    rcases List.mem_cons.mp ha with rfl | hax <;> rcases List.mem_cons.mp hb with rfl | hbx
    · rfl
    · exact (h.1 b hbx hfab.symm).elim
    · exact (h.1 a hax hfab).elim
    · exact ih h.2 hax hbx hfab

private lemma noVpHash4_nodup : ((List.finRange 20).map (noVpHash 4)).Nodup := by decide

private lemma noVp_isNonRedundant : Quiver.IsNonRedundant NoVpVertex := by
  intro rel ⟨u⟩ ⟨w⟩ h
  have hhash := noVpHash_invariant rel 4 ⟨u⟩ ⟨w⟩ h
  have hinj : u = w :=
    injOn_of_nodup_map noVpHash4_nodup (List.mem_finRange u) (List.mem_finRange w) hhash
  exact congrArg NoVpVertex.mk hinj

/-- Spider attachment `noVpGamma : Fin 3 → NoVpVertex` connecting `.root` to the three vertices
`(0, 1)`, `(0, 3)`, `(0, 7)` (indices `3, 8, 18`) of `NoVpVertex`. -/
@[expose] def noVpGamma : Fin 3 → NoVpVertex
  | 0 => ⟨3⟩
  | 1 => ⟨8⟩
  | 2 => ⟨18⟩

private def noVpM : Fin 8 → Multiset (Fin 8)
  | 0 => {1, 3, 7} | 1 => {0, 2, 5} | 2 => {1, 6} | 3 => {0, 5, 6}
  | 4 => {6, 7} | 5 => {1, 3} | 6 => {2, 3, 4} | 7 => {0, 4}

private lemma noVp_outTargetMultiset_eq (u : NoVpVertex) :
    outTargetMultiset u = Multiset.ofList ((noVpOutIdx u.val).map NoVpVertex.mk) := by
  let s := (noVpOutIdx u.val).toFinset
  let eqv : Quiver.Star u ≃ { j : Fin 20 // j ∈ s } :=
    (noVpStarEquiv u).trans ⟨fun ⟨j, hj⟩ ↦ ⟨j, List.mem_toFinset.mpr hj⟩,
      fun ⟨j, hj⟩ ↦ ⟨j, List.mem_toFinset.mp hj⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have huniv : (Finset.univ : Finset (Quiver.Star u)) =
      (Finset.univ : Finset { j : Fin 20 // j ∈ s }).map eqv.symm.toEmbedding := by
    ext t; simp
  rw [outTargetMultiset_eq_univ_map u, huniv, Finset.map_val, Multiset.map_map]
  have hcongr : Multiset.map (Sigma.fst ∘ ⇑eqv.symm.toEmbedding) Finset.univ.val =
      (Finset.univ.val.map (Subtype.val : { j : Fin 20 // j ∈ s } → Fin 20)).map
        NoVpVertex.mk := by
    rw [Multiset.map_map]; exact Multiset.map_congr rfl fun j _ ↦ rfl
  have hval : (Finset.univ : Finset { j : Fin 20 // j ∈ s }).val.map Subtype.val = s.val := by
    change ((s.attach.map ⟨Subtype.val, Subtype.val_injective⟩) : Finset (Fin 20)).val = s.val
    congr 1; exact Finset.attach_map_val
  rw [hcongr, hval, ← Multiset.map_coe]
  congr 1
  exact (Multiset.Nodup.ext s.nodup (Multiset.coe_nodup.mpr (noVpOutIdx_nodup u.val))).mpr
    fun x ↦ List.mem_toFinset

private lemma noVp_out_add_prev_check :
    ∀ i : Fin 20, Multiset.ofList ((noVpOutIdx i).map noVpClsVec) + {noVpPrevVec i} =
      noVpM (noVpClsVec i) := by
  decide

private def noVpBaseLabelling : PreActualLabelling NoVpVertex (Fin 8) where
  label v := noVpClsVec v.val
  prevLabel v := noVpPrevVec v.val
  multiset := noVpM
  out_add_prev v := by
    change (outTargetMultiset v).map (fun x : NoVpVertex ↦ noVpClsVec x.val) + {noVpPrevVec v.val} =
      noVpM (noVpClsVec v.val)
    rw [noVp_outTargetMultiset_eq v, ← Multiset.map_coe, Multiset.map_map]
    exact noVp_out_add_prev_check v.val
  incoming_eq {u v} e := by
    rcases e with ⟨hadj⟩
    simp only [noVpAdj, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hadj
    exact hadj.1

private lemma noVp_star_le_two_check : ∀ i : Fin 20, (noVpOutIdx i).length ≤ 2 := by decide

private lemma noVp_star_le_two (u : NoVpVertex) : Nat.card (Quiver.Star u) ≤ 2 := by
  rw [Nat.card_eq_fintype_card, ← noVpHash_length_eq_card u]
  exact noVp_star_le_two_check u.val

private lemma noVp_inv1_check :
    ∀ i : Fin 20, (noVpOutIdx i).length + 1 = (noVpM (noVpClsVec i)).card := by decide

private def noVpInv2Val : Fin 8 → ℕ := ![1121, 985, 838, 1121, 702, 838, 985, 702]

private lemma noVp_inv2_check : ∀ i : Fin 20,
    ((noVpOutIdx i).map fun j ↦ noVpHashStep (noVpM (noVpClsVec j)).card).sum +
      noVpHashStep (noVpM (noVpClsVec (noVpFindPred i))).card =
    noVpInv2Val (noVpClsVec i) := by decide

private def noVpInv3Val : Fin 8 → ℕ :=
  ![1087563, 2027584, 198548, 1314819, 684057, 502780, 1800328, 988289]

private lemma noVp_inv3_check : ∀ i : Fin 20,
    ((noVpOutIdx i).map fun j ↦ noVpHashStep (noVpInv2Val (noVpClsVec j))).sum +
      noVpHashStep (noVpInv2Val (noVpClsVec (noVpFindPred i))) =
    noVpInv3Val (noVpClsVec i) := by decide

private lemma noVpInv3Val_nodup : ((List.finRange 8).map noVpInv3Val).Nodup := by decide

private lemma noVp_label_eq_implies_cls_eq {X : Type w} [Finite X]
    (L : PreActualLabelling NoVpVertex X) (u w : NoVpVertex) (h : L.label u = L.label w) :
    noVpClsVec u.val = noVpClsVec w.val := by
  let inv1 (x : X) : ℕ := (L.multiset x).card
  let inv2 (x : X) : ℕ := ((L.multiset x).map fun y ↦ noVpHashStep (inv1 y)).sum
  let inv3 (x : X) : ℕ := ((L.multiset x).map fun y ↦ noVpHashStep (inv2 y)).sum
  have hinv1 (a : NoVpVertex) : inv1 (L.label a) = (noVpM (noVpClsVec a.val)).card := by
    have hcard := L.card_multiset a
    rw [Nat.card_eq_fintype_card, ← noVpHash_length_eq_card a] at hcard
    exact hcard.trans (noVp_inv1_check a.val)
  have hinv2 (a : NoVpVertex) : inv2 (L.label a) = noVpInv2Val (noVpClsVec a.val) := by
    let p : NoVpVertex := ⟨noVpFindPred a.val⟩
    have hp_hom : p ⟶ a := ⟨noVpFindPred_spec a.val⟩
    have hsum : inv2 (L.label a) =
        ((outTargetMultiset a).map fun z ↦ noVpHashStep (inv1 (L.label z))).sum +
          noVpHashStep (inv1 (L.label p)) := by
      dsimp only [inv2]
      rw [← L.out_add_prev a, Multiset.map_add, Multiset.map_map, Multiset.map_singleton,
        Multiset.sum_add, Multiset.sum_singleton, L.incoming_eq hp_hom]
      rfl
    have hstar : ((outTargetMultiset a).map fun z ↦ noVpHashStep (inv1 (L.label z))).sum =
        ∑ s : Quiver.Star a, noVpHashStep (noVpM (noVpClsVec s.1.val)).card := by
      rw [outTargetMultiset_eq_univ_map a, Multiset.map_map]
      simp only [Function.comp_def, hinv1]
      rfl
    rw [hsum, hstar, ← noVpHash_sum_eq a (fun j ↦ noVpHashStep (noVpM (noVpClsVec j)).card),
      hinv1 p]
    exact noVp_inv2_check a.val
  have hinv3 (a : NoVpVertex) : inv3 (L.label a) = noVpInv3Val (noVpClsVec a.val) := by
    let p : NoVpVertex := ⟨noVpFindPred a.val⟩
    have hp_hom : p ⟶ a := ⟨noVpFindPred_spec a.val⟩
    have hsum : inv3 (L.label a) =
        ((outTargetMultiset a).map fun z ↦ noVpHashStep (inv2 (L.label z))).sum +
          noVpHashStep (inv2 (L.label p)) := by
      dsimp only [inv3]
      rw [← L.out_add_prev a, Multiset.map_add, Multiset.map_map, Multiset.map_singleton,
        Multiset.sum_add, Multiset.sum_singleton, L.incoming_eq hp_hom]
      rfl
    have hstar : ((outTargetMultiset a).map fun z ↦ noVpHashStep (inv2 (L.label z))).sum =
        ∑ s : Quiver.Star a, noVpHashStep (noVpInv2Val (noVpClsVec s.1.val)) := by
      rw [outTargetMultiset_eq_univ_map a, Multiset.map_map]
      simp only [Function.comp_def, hinv2]
      rfl
    rw [hsum, hstar, ← noVpHash_sum_eq a (fun j ↦ noVpHashStep (noVpInv2Val (noVpClsVec j))),
      hinv2 p]
    exact noVp_inv3_check a.val
  have heq := congrArg inv3 h
  rw [hinv3 u, hinv3 w] at heq
  exact injOn_of_nodup_map noVpInv3Val_nodup (List.mem_finRange _) (List.mem_finRange _) heq

private lemma noVp_no_vp_all {X : Type w} [Finite X] (L : PreActualLabelling NoVpVertex X)
    (v v_p : NoVpVertex) (hvp : Nonempty (v ⟶ v_p)) : L.label v_p ≠ L.prevLabel v := by
  intro hEq
  obtain ⟨e⟩ := hvp
  have hp_hom : NoVpVertex.mk (noVpFindPred v.val) ⟶ v := ⟨noVpFindPred_spec v.val⟩
  have hlab : L.label v_p = L.label ⟨noVpFindPred v.val⟩ := hEq.trans (L.incoming_eq hp_hom).symm
  have hcls : noVpClsVec v_p.val = noVpClsVec (noVpFindPred v.val) :=
    noVp_label_eq_implies_cls_eq L v_p ⟨noVpFindPred v.val⟩ hlab
  rcases e with ⟨he_adj⟩
  rcases hp_hom with ⟨hp_adj⟩
  simp only [noVpAdj, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at he_adj hp_adj
  exact he_adj.2 (hp_adj.1.symm.trans hcls.symm)

private def noVpSpiderRootStarEquiv {V : Type*} [Quiver V] {m : ℕ} (γ : Fin m → V) :
    Fin m ≃ Quiver.Star (Quiver.SpiderGraph.root : Quiver.SpiderGraph V γ) where
  toFun j := ⟨.inl (γ j), ULift.up ⟨j, rfl⟩⟩
  invFun | ⟨.root, emp⟩ => PEmpty.elim emp | ⟨.inl _, e⟩ => e.down.1
  left_inv _ := rfl
  right_inv | ⟨.root, emp⟩ => PEmpty.elim emp | ⟨.inl _, ⟨⟨_, rfl⟩⟩⟩ => rfl

private def noVpSpiderInlStarEquiv {V : Type*} [Quiver V] {m : ℕ} (γ : Fin m → V) (u : V) :
    Quiver.Star u ≃ Quiver.Star (Quiver.SpiderGraph.inl u : Quiver.SpiderGraph V γ) where
  toFun s := ⟨.inl s.1, s.2⟩
  invFun | ⟨.root, emp⟩ => PEmpty.elim emp | ⟨.inl b, e⟩ => ⟨b, e⟩
  left_inv := fun ⟨_, _⟩ ↦ rfl
  right_inv | ⟨.root, emp⟩ => PEmpty.elim emp | ⟨.inl _, _⟩ => rfl

/-- **Refutation of Step 4 completeness (`main.tex` lines 1447–1449)**:
- `NoVpVertex` is finite, strongly connected, source-free, sink-free, and non-redundant;
- `Quiver.SpiderGraph NoVpVertex noVpGamma` is rooted, sink-free, non-redundant, admits an actual
  labelling (hence cocompact unfolding tree and trivially almost isomorphic to a cocompact
  unfolding tree);
- yet Algorithm 1 stabilizes on `NoVpVertex` with *no* vertex `v : NoVpVertex` admitting an
  outgoing neighbour `v_p` with `L₀.label v_p = L₀.prevLabel v` (and in fact this fails for
  *every* `PreActualLabelling` `L` on `NoVpVertex`). -/
theorem noVp_refutes_step4_completeness :
    Quiver.IsStronglyConnected NoVpVertex ∧
      Quiver.HasNoSinks NoVpVertex ∧
      Quiver.IsSourceFree NoVpVertex ∧
      Quiver.IsNonRedundant NoVpVertex ∧
      Quiver.IsRootedGraph (Quiver.SpiderGraph NoVpVertex noVpGamma) .root ∧
      Quiver.HasNoSinks (Quiver.SpiderGraph NoVpVertex noVpGamma) ∧
      Quiver.IsNonRedundant (Quiver.SpiderGraph NoVpVertex noVpGamma) ∧
      HasActualLabelling (Quiver.SpiderGraph NoVpVertex noVpGamma) .root ∧
      IsCocompactRootedTree (Quiver.UnfoldingVertex (Quiver.SpiderGraph.root :
          Quiver.SpiderGraph NoVpVertex noVpGamma))
        (isDirectedTree_unfoldingVertex _) ∧
      (∀ (X : Type w) [Finite X] (L : PreActualLabelling NoVpVertex X) (v v_p : NoVpVertex),
        Nonempty (v ⟶ v_p) → L.label v_p ≠ L.prevLabel v) ∧
      ∃ (hSrc : Quiver.IsSourceFree NoVpVertex)
        (cls : NoVpVertex → Finset NoVpVertex)
        (hN : preActualIter (V := NoVpVertex) (Fintype.card NoVpVertex) = some cls)
        (hstab : preActualStep cls = some cls),
        ∀ (v v_p : NoVpVertex), Nonempty (v ⟶ v_p) →
          (coarsestPreActualLabelling hSrc hN hstab).label v_p ≠
          (coarsestPreActualLabelling hSrc hN hstab).prevLabel v := by
  have hSC : Quiver.IsStronglyConnected NoVpVertex := by
    rw [Quiver.isStronglyConnected_iff]
    intro a b
    obtain ⟨pa⟩ := noVp_path_to_zero 6 a.val (noVpReaches0_spec a.val)
    obtain ⟨pb⟩ := noVp_path_from_zero 6 b.val (noVpFrom0_spec b.val)
    exact ⟨pa.comp pb⟩
  have hNS : Quiver.HasNoSinks NoVpVertex :=
    (Quiver.hasNoSinks_iff_nonempty_star NoVpVertex).mpr
      fun v ↦ ⟨⟨⟨noVpFindSucc v.val⟩, ⟨noVpFindSucc_spec v.val⟩⟩⟩
  have hSrc : Quiver.IsSourceFree NoVpVertex := fun v ↦
    ⟨⟨⟨noVpFindPred v.val⟩, ⟨noVpFindPred_spec v.val⟩⟩⟩
  have hRootSp : Quiver.IsRootedGraph (Quiver.SpiderGraph NoVpVertex noVpGamma) .root :=
    Quiver.SpiderGraph.isRootedGraph_of_isStronglyConnected (by omega) noVpGamma hSC
  have hNSSp : Quiver.HasNoSinks (Quiver.SpiderGraph NoVpVertex noVpGamma) :=
    (Quiver.hasNoSinks_iff_nonempty_star _).mpr fun
      | .root => ⟨⟨.inl (noVpGamma 0), ULift.up ⟨0, rfl⟩⟩⟩
      | .inl v =>
        let ⟨⟨w, e⟩⟩ := (Quiver.hasNoSinks_iff_nonempty_star NoVpVertex).mp hNS v
        ⟨⟨.inl w, e⟩⟩
  have hNRSp : Quiver.IsNonRedundant (Quiver.SpiderGraph NoVpVertex noVpGamma) := by
    intro rel x y hxy
    have hcard_root : Nat.card (Quiver.Star (Quiver.SpiderGraph.root :
        Quiver.SpiderGraph NoVpVertex noVpGamma)) = 3 := by
      rw [Nat.card_eq_fintype_card]
      exact (Fintype.card_congr (noVpSpiderRootStarEquiv noVpGamma).symm).trans (by simp)
    have hnot_root : ∀ u : NoVpVertex, ¬ rel.vertSetoid.r .root (.inl u) := fun u hr ↦ by
      have hcard := Nat.card_congr (rel.starEquiv hr)
      have hinl : Nat.card (Quiver.Star (Quiver.SpiderGraph.inl u :
          Quiver.SpiderGraph NoVpVertex noVpGamma)) = Nat.card (Quiver.Star u) :=
        Nat.card_congr (noVpSpiderInlStarEquiv noVpGamma u).symm
      have hle := noVp_star_le_two u
      omega
    rcases x with _ | u <;> rcases y with _ | w
    · rfl
    · exact (hnot_root w hxy).elim
    · exact (hnot_root u (rel.vertSetoid.iseqv.symm hxy)).elim
    · let rel' : Quiver.NonEdgeCollapsingRel NoVpVertex :=
        { vertSetoid :=
            { r a b := rel.vertSetoid.r (.inl a) (.inl b)
              iseqv :=
                { refl _ := rel.vertSetoid.iseqv.refl _
                  symm h := rel.vertSetoid.iseqv.symm h
                  trans h₁ h₂ := rel.vertSetoid.iseqv.trans h₁ h₂ } }
          starEquiv {a b} hab :=
            ((noVpSpiderInlStarEquiv noVpGamma a).trans (rel.starEquiv hab)).trans
              (noVpSpiderInlStarEquiv noVpGamma b).symm
          starEquiv_refl a := Equiv.ext fun s ↦ by
            dsimp only [Equiv.trans_apply, Equiv.refl_apply]
            rw [rel.starEquiv_refl]
            exact (noVpSpiderInlStarEquiv noVpGamma a).symm_apply_apply s
          starEquiv_trans {a b c} hab hbc s := by
            dsimp only [Equiv.trans_apply]
            rw [rel.starEquiv_trans hab hbc,
              (noVpSpiderInlStarEquiv noVpGamma b).apply_symm_apply]
          target_rel {a b} hab s := by
            let t := rel.starEquiv hab (noVpSpiderInlStarEquiv noVpGamma a s)
            have htr : rel.vertSetoid.r (.inl s.1) t.1 :=
              rel.target_rel hab (noVpSpiderInlStarEquiv noVpGamma a s)
            change rel.vertSetoid.r (.inl s.1)
              (.inl ((noVpSpiderInlStarEquiv noVpGamma b).symm t).1)
            rcases hst : t with ⟨_ | z, ez⟩
            · rw [hst] at htr; exact False.elim (hnot_root s.1 (rel.vertSetoid.iseqv.symm htr))
            · rw [hst] at htr; exact htr }
      exact congrArg Quiver.SpiderGraph.inl (noVp_isNonRedundant rel' u w hxy)
  have hActSp : HasActualLabelling (Quiver.SpiderGraph NoVpVertex noVpGamma) .root := by
    refine hasActualLabelling_of_nonempty
      (extendPreActualLabellingOnSpiderGraph noVpBaseLabelling 0
        (fun j ↦ by fin_cases j <;> rfl) ?_)
    decide
  have hCocSp : IsCocompactRootedTree (Quiver.UnfoldingVertex (Quiver.SpiderGraph.root :
      Quiver.SpiderGraph NoVpVertex noVpGamma)) (isDirectedTree_unfoldingVertex _) :=
    isCocompactRootedTree_unfolding_of_hasActualLabelling hActSp
  obtain ⟨cls, hN⟩ := Option.isSome_iff_exists.mp
    ((algorithm1_correct_and_coarsest.{0, 0, 0} hSrc).1.mp
      (hasPreActualLabelling_of_nonempty noVpBaseLabelling))
  obtain ⟨hstab, _⟩ := (algorithm1_correct_and_coarsest.{0, 0, 0} hSrc).2 hN
  exact ⟨hSC, hNS, hSrc, noVp_isNonRedundant, hRootSp, hNSSp, hNRSp, hActSp, hCocSp,
    fun X _ L v v_p hvp ↦ noVp_no_vp_all L v v_p hvp,
    hSrc, cls, hN, hstab, fun v v_p hvp ↦
      noVp_no_vp_all (coarsestPreActualLabelling hSrc hN hstab) v v_p hvp⟩

end NoVpCounterexample

end Papers.arxiv_2507_07503
