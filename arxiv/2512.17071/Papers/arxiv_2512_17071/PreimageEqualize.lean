module

public import Papers.arxiv_2512_17071.BoundarySurgery
public import Papers.arxiv_2512_17071.ExtensionAssemble

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gábor Kun, László Márton Tóth,
   "Graphings with few circulations", arXiv:2512.17071, https://arxiv.org/abs/2512.17071.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Single-Pass `Gad(1)` Edge-Preimage Equalization

Formalizes the single-pass `Gad(1)` edge-preimage equalization step of Kun–Tóth
(`arXiv:2512.17071`, Section 3.3.2, proof of `\label{lemma:extension}`):
1. Evaluation of `gadStepMult d 1 t` (`1, d - 1, (d - 1)^2, d - 1, 1`, summing to `d^2 + 1`) and
   5-step alternating walks `alternatingFiveWalk`.
2. Selection of `(P_max - |edgePreimage f e|) / deg^2` preimage edges per base edge `e`
   (`eqSubdivSet`, `EqIdx`, `eqU`, `eqV`), the `Gad(1)`-subdivided graph `eqGraph`, and the
   homomorphism `eqHom` with uniform directed edge-preimage cardinality `P_max`
   (`eqHom_dirEdgePreimage_ncard`).
3. Regularity (`eqGraph_degree`), connectivity (`eqGraph_connected`), non-bipartiteness
   (`eqGraph_not_isBipartite`), exact vertex-count formulas (`card_eqVert`, `card_eqIdx_le`),
   and localization outside `eqSubdivBadVerts`.
4. Combinatorial and flow lifts across `eqGraph`: rational circulations (`eqFlow`), balanced
   orientations (`eqBalancedOrient`), Schreier `d`-label flows (`eqSchreierFlow`), bipartite
   2-colorings (`eqBicol`), proper `deg`-edge-colorings (`eqEdgeColor`), and `M`-Lipschitz
   linear potentials (`eqPotential`).

Proven under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2512_17071

section GadOneStepMult

private def stepTestGraph : SimpleGraph (Fin 6) where
  Adj i j := (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) ∨ (i = 0 ∧ j = 5) ∨ (i = 5 ∧ j = 0)
  symm := ⟨fun _ _ h ↦ by rcases h with (h | h) | h | h <;> tauto⟩
  loopless := ⟨fun i h ↦ by
    rcases h with (h | h) | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · omega
    · omega
    · rw [h1] at h2; exact absurd h2 (by decide)
    · rw [h1] at h2; exact absurd h2 (by decide)⟩

private def stepTestHom : (⊤ : SimpleGraph (Fin 2)) →g stepTestGraph where
  toFun a := if a = 0 then (0 : Fin 6) else 5
  map_rel' := by
    intro a b hab; fin_cases a <;> fin_cases b
    · exact absurd rfl hab
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact absurd rfl hab

private def stepTestWalk : stepTestGraph.Walk (stepTestHom 0) (stepTestHom 1) :=
  SimpleGraph.Walk.cons (v := (1 : Fin 6)) (Or.inl (Or.inl rfl))
    (SimpleGraph.Walk.cons (v := (2 : Fin 6)) (Or.inl (Or.inl rfl))
      (SimpleGraph.Walk.cons (v := (3 : Fin 6)) (Or.inl (Or.inl rfl))
        (SimpleGraph.Walk.cons (v := (4 : Fin 6)) (Or.inl (Or.inl rfl))
          (SimpleGraph.Walk.cons (v := (5 : Fin 6)) (Or.inl (Or.inl rfl))
            SimpleGraph.Walk.nil))))

private lemma stepTestWalk_length : stepTestWalk.length = 2 * 1 + 3 := by rfl

private lemma stepTestWalk_getVert (k : ℕ) (hk : k ≤ 5) :
    stepTestWalk.getVert k = ⟨k, by omega⟩ := by
  interval_cases k <;> rfl

private abbrev stepTestPhi (d : ℕ) :=
  gadSubdivHom (d := d) (H := (⊤ : SimpleGraph (Fin 2))) (G_base := stepTestGraph)
    (R := Unit) (eU := fun _ ↦ 0) (eV := fun _ ↦ 1) (m := fun _ ↦ 1) (fun _ ↦ le_rfl)
    stepTestHom (fun _ ↦ stepTestWalk) (fun _ ↦ stepTestWalk_length)

private lemma stepTestHom_eq_ncard {d : ℕ} (hd : 2 ≤ d) (t : Fin 5) :
    {p : GadSubdivVert (Fin 2) d Unit (fun _ ↦ 1) × GadSubdivVert (Fin 2) d Unit (fun _ ↦ 1) |
      (gadSubdivGraph (d := d) (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ 0) (fun _ ↦ 1)
        (fun _ ↦ le_rfl)).Adj p.1 p.2 ∧
      stepTestPhi d p.1 = ⟨t.1, by omega⟩ ∧ stepTestPhi d p.2 = ⟨t.1 + 1, by omega⟩}.ncard =
      gadStepMult d 1 t.1 := by
  have hnc := gadSubdivHom_edgePreimage_ncard (d := d) hd
    (H := (⊤ : SimpleGraph (Fin 2))) (G_base := stepTestGraph)
    (R := Unit) (eU := fun _ ↦ 0) (eV := fun _ ↦ 1) (hadj := fun _ ↦ by decide)
    (m := fun _ ↦ 1) (hm := fun _ ↦ le_rfl) stepTestHom (fun _ ↦ stepTestWalk)
    (fun _ ↦ stepTestWalk_length) (x := ⟨t.1, by omega⟩) (y := ⟨t.1 + 1, by omega⟩)
  rw [hnc]
  have hsurv : {p : Fin 2 × Fin 2 | (⊤ : SimpleGraph (Fin 2)).Adj p.1 p.2 ∧
      (∀ _ : Unit, s(p.1, p.2) ≠ s((0 : Fin 2), 1)) ∧
      stepTestHom p.1 = ⟨t.1, by omega⟩ ∧ stepTestHom p.2 = ⟨t.1 + 1, by omega⟩} = ∅ := by
    ext ⟨a, b⟩; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hab hne _ _; fin_cases a <;> fin_cases b
    exacts [hab rfl, hne () rfl, hne () Sym2.eq_swap, hab rfl]
  rw [hsurv, Set.ncard_empty, zero_add, Fintype.sum_unique, Finset.sum_eq_single t]
  · rw [stepTestWalk_getVert t.1 (by omega), stepTestWalk_getVert (t.1 + 1) (by omega)]
    split_ifs with h1 h2 h2
    · have := congrArg Fin.val h2.1; dsimp at this; omega
    · simp
    · exact absurd ⟨rfl, rfl⟩ h1
    · exact absurd ⟨rfl, rfl⟩ h1
  · intro t' _ hne
    rw [stepTestWalk_getVert t'.1 (by omega), stepTestWalk_getVert (t'.1 + 1) (by omega)]
    split_ifs with h1 h2 h2
    · exact absurd (Fin.ext (by simpa using congrArg Fin.val h1.1) : t' = t) hne
    · exact absurd (Fin.ext (by simpa using congrArg Fin.val h1.1) : t' = t) hne
    · have ha := congrArg Fin.val h2.1; have hb := congrArg Fin.val h2.2; dsimp at ha hb; omega
    · simp
  · intro h; exact absurd (Finset.mem_univ t) h

private lemma stepTestHom_eq_iff {d : ℕ} (p : GadSubdivVert (Fin 2) d Unit (fun _ ↦ 1)) :
    (stepTestPhi d p = 0 ↔ p = Sum.inl 0) ∧
    (stepTestPhi d p = 1 ↔ p = Sum.inr ⟨(), gadLeft d 1⟩) ∧
    (stepTestPhi d p = 2 ↔ ∃ j : Fin (d - 1), p = Sum.inr ⟨(), gadLayer ⟨0, Nat.zero_lt_two⟩ j⟩) ∧
    (stepTestPhi d p = 3 ↔ ∃ j : Fin (d - 1), p = Sum.inr ⟨(), gadLayer ⟨1, Nat.one_lt_two⟩ j⟩) ∧
    (stepTestPhi d p = 4 ↔ p = Sum.inr ⟨(), gadRight d 1⟩) ∧
    (stepTestPhi d p = 5 ↔ p = Sum.inl 1) := by
  rcases p with a | ⟨⟨⟩, z⟩
  · have ha : stepTestPhi d (Sum.inl a) = stepTestHom a :=
      gadSubdivHom_inl (d := d) (fun _ ↦ le_rfl) stepTestHom (fun _ ↦ stepTestWalk)
        (fun _ ↦ stepTestWalk_length) a
    rw [ha]
    fin_cases a
    · simp only [stepTestHom, Sum.inl.injEq, reduceCtorEq, exists_false]
      exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
    · simp only [stepTestHom, Fin.isValue, Sum.inl.injEq, reduceCtorEq, exists_false]
      exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
  · induction z using gadVert_cases with
    | hL =>
      simp only [stepTestPhi, gadSubdivHom_inr, gadDepth_left, zero_add,
        stepTestWalk_getVert 1 (by omega), Sum.inr.injEq, Sigma.mk.injEq, heq_eq_eq, true_and,
        gadLeft_ne_gadLayer, gadLeft_ne_gadRight, reduceCtorEq, exists_false]
      exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
    | hR =>
      simp only [stepTestPhi, gadSubdivHom_inr, gadDepth_right, show 2 * 1 + 1 + 1 = 4 by norm_num,
        stepTestWalk_getVert 4 (by omega), Sum.inr.injEq, Sigma.mk.injEq, heq_eq_eq, true_and,
        gadRight_ne_gadLeft, gadRight_ne_gadLayer, reduceCtorEq, exists_false]
      exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
    | hM l j =>
      fin_cases l
      · simp only [stepTestPhi, gadSubdivHom_inr, gadDepth_layer, zero_add,
          show 1 + 1 = 2 by norm_num, stepTestWalk_getVert 2 (by omega), Sum.inr.injEq,
          Sigma.mk.injEq, heq_eq_eq, true_and, gadLayer_ne_gadLeft, gadLayer_ne_gadRight,
          gadLayer_inj, reduceCtorEq]
        refine ⟨by decide, by decide, iff_of_true rfl ⟨j, rfl⟩,
          iff_of_false (by decide) fun ⟨_, h1, _⟩ ↦ absurd h1 (by decide), by decide, by decide⟩
      · simp only [stepTestPhi, gadSubdivHom_inr, gadDepth_layer, show 1 + 1 + 1 = 3 by norm_num,
          stepTestWalk_getVert 3 (by omega), Sum.inr.injEq, Sigma.mk.injEq, heq_eq_eq, true_and,
          gadLayer_ne_gadLeft, gadLayer_ne_gadRight, gadLayer_inj, reduceCtorEq]
        refine ⟨by decide, by decide,
          iff_of_false (by decide) fun ⟨_, h1, _⟩ ↦ absurd h1 (by decide),
          iff_of_true rfl ⟨j, rfl⟩, by decide, by decide⟩

private lemma gadStepMult_one_eval {d : ℕ} (hd : 2 ≤ d) :
    gadStepMult d 1 0 = 1 ∧ gadStepMult d 1 1 = d - 1 ∧ gadStepMult d 1 2 = (d - 1) ^ 2 ∧
    gadStepMult d 1 3 = d - 1 ∧ gadStepMult d 1 4 = 1 := by
  let V := GadSubdivVert (Fin 2) d Unit (fun _ ↦ 1)
  have gadLayer_inr_inj : ∀ {l : Fin (2 * 1)} {j₁ j₂ : Fin (d - 1)},
      (Sum.inr ⟨(), gadLayer l j₁⟩ : V) = Sum.inr ⟨(), gadLayer l j₂⟩ → j₁ = j₂ :=
    fun h ↦ (gadLayer_inj.mp (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2)).2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← stepTestHom_eq_ncard hd ⟨0, by omega⟩]
    have hs : {p : V × V |
        (gadSubdivGraph (d := d) (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ 0) (fun _ ↦ 1)
          (fun _ ↦ le_rfl)).Adj p.1 p.2 ∧
        stepTestPhi d p.1 = 0 ∧ stepTestPhi d p.2 = 1} =
        {(Sum.inl 0, Sum.inr ⟨(), gadLeft d 1⟩)} := by
      ext ⟨p₁, p₂⟩
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq,
        (stepTestHom_eq_iff p₁).1, (stepTestHom_eq_iff p₂).2.1]
      exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨by rw [h1, h2]; simp, h1, h2⟩⟩
    exact (congrArg Set.ncard hs).trans (Set.ncard_singleton _)
  · rw [← stepTestHom_eq_ncard hd ⟨1, by omega⟩]
    let g : Fin (d - 1) → V × V :=
      fun j ↦ (Sum.inr ⟨(), gadLeft d 1⟩, Sum.inr ⟨(), gadLayer ⟨0, Nat.zero_lt_two⟩ j⟩)
    have hs : {p : V × V |
        (gadSubdivGraph (d := d) (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ 0) (fun _ ↦ 1)
          (fun _ ↦ le_rfl)).Adj p.1 p.2 ∧
        stepTestPhi d p.1 = 1 ∧ stepTestPhi d p.2 = 2} = g '' Set.univ := by
      ext ⟨p₁, p₂⟩
      simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_univ, true_and, Prod.mk.injEq, g,
        (stepTestHom_eq_iff p₁).2.1, (stepTestHom_eq_iff p₂).2.2.1]
      exact ⟨fun ⟨_, h1, j, h2⟩ ↦ ⟨j, h1.symm, h2.symm⟩, fun ⟨j, h1, h2⟩ ↦ by
        rw [← h1, ← h2]; exact ⟨by simp, rfl, j, rfl⟩⟩
    rw [show (⟨1, by omega⟩ : Fin 6) = 1 from rfl, show (⟨1 + 1, by omega⟩ : Fin 6) = 2 from rfl,
      hs, Set.InjOn.ncard_image (fun _ _ _ _ h ↦ gadLayer_inr_inj (congrArg Prod.snd h)),
      Set.ncard_univ, Nat.card_fin]
  · rw [← stepTestHom_eq_ncard hd ⟨2, by omega⟩]
    let g : Fin (d - 1) × Fin (d - 1) → V × V :=
      fun jp ↦ (Sum.inr ⟨(), gadLayer ⟨0, Nat.zero_lt_two⟩ jp.1⟩,
        Sum.inr ⟨(), gadLayer ⟨1, Nat.one_lt_two⟩ jp.2⟩)
    have hs : {p : V × V |
        (gadSubdivGraph (d := d) (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ 0) (fun _ ↦ 1)
          (fun _ ↦ le_rfl)).Adj p.1 p.2 ∧
        stepTestPhi d p.1 = 2 ∧ stepTestPhi d p.2 = 3} = g '' Set.univ := by
      ext ⟨p₁, p₂⟩
      simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_univ, true_and, Prod.mk.injEq, g,
        (stepTestHom_eq_iff p₁).2.2.1, (stepTestHom_eq_iff p₂).2.2.2.1]
      refine ⟨fun ⟨_, ⟨j₁, h1⟩, ⟨j₂, h2⟩⟩ ↦ ⟨(j₁, j₂), h1.symm, h2.symm⟩, ?_⟩
      rintro ⟨⟨j₁, j₂⟩, rfl, rfl⟩
      refine ⟨?_, ⟨j₁, rfl⟩, ⟨j₂, rfl⟩⟩
      rw [gadSubdivGraph_adj_inr_inr_same, gadGraph_adj_layer_layer]
      exact Or.inl ⟨⟨0, rfl⟩, rfl⟩
    rw [show (⟨2, by omega⟩ : Fin 6) = 2 from rfl, show (⟨2 + 1, by omega⟩ : Fin 6) = 3 from rfl,
      hs, Set.InjOn.ncard_image (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦
        Prod.ext (gadLayer_inr_inj (congrArg Prod.fst h))
          (gadLayer_inr_inj (congrArg Prod.snd h))),
      Set.ncard_univ, Nat.card_prod, Nat.card_fin, sq]
  · rw [← stepTestHom_eq_ncard hd ⟨3, by omega⟩]
    let g : Fin (d - 1) → V × V :=
      fun j ↦ (Sum.inr ⟨(), gadLayer ⟨1, Nat.one_lt_two⟩ j⟩, Sum.inr ⟨(), gadRight d 1⟩)
    have hs : {p : V × V |
        (gadSubdivGraph (d := d) (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ 0) (fun _ ↦ 1)
          (fun _ ↦ le_rfl)).Adj p.1 p.2 ∧
        stepTestPhi d p.1 = 3 ∧ stepTestPhi d p.2 = 4} = g '' Set.univ := by
      ext ⟨p₁, p₂⟩
      simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_univ, true_and, Prod.mk.injEq, g,
        (stepTestHom_eq_iff p₁).2.2.2.1, (stepTestHom_eq_iff p₂).2.2.2.2.1]
      exact ⟨fun ⟨_, ⟨j, h1⟩, h2⟩ ↦ ⟨j, h1.symm, h2.symm⟩, fun ⟨j, h1, h2⟩ ↦ by
        rw [← h1, ← h2]; exact ⟨by simp, ⟨j, rfl⟩, rfl⟩⟩
    rw [show (⟨3, by omega⟩ : Fin 6) = 3 from rfl, show (⟨3 + 1, by omega⟩ : Fin 6) = 4 from rfl,
      hs, Set.InjOn.ncard_image (fun _ _ _ _ h ↦ gadLayer_inr_inj (congrArg Prod.fst h)),
      Set.ncard_univ, Nat.card_fin]
  · rw [← stepTestHom_eq_ncard hd ⟨4, by omega⟩]
    have hs : {p : V × V |
        (gadSubdivGraph (d := d) (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ 0) (fun _ ↦ 1)
          (fun _ ↦ le_rfl)).Adj p.1 p.2 ∧
        stepTestPhi d p.1 = 4 ∧ stepTestPhi d p.2 = 5} =
        {(Sum.inr ⟨(), gadRight d 1⟩, Sum.inl 1)} := by
      ext ⟨p₁, p₂⟩
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq,
        (stepTestHom_eq_iff p₁).2.2.2.2.1, (stepTestHom_eq_iff p₂).2.2.2.2.2]
      exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨by rw [h1, h2]; simp, h1, h2⟩⟩
    exact (congrArg Set.ncard hs).trans (Set.ncard_singleton _)

/-- Alternating 5-step walk `u - v - u - v - u - v` along an edge `u ~ v`. -/
def alternatingFiveWalk {V : Type*} {G : SimpleGraph V} {u v : V} (h : G.Adj u v) : G.Walk u v :=
  SimpleGraph.Walk.cons h
    (SimpleGraph.Walk.cons h.symm
      (SimpleGraph.Walk.cons h
        (SimpleGraph.Walk.cons h.symm
          (SimpleGraph.Walk.cons h SimpleGraph.Walk.nil))))

lemma alternatingFiveWalk_length {V : Type*} {G : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    (alternatingFiveWalk h).length = 2 * 1 + 3 := by rfl

private lemma sum_alternatingFiveWalk_stepMult {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {d : ℕ} (hd : 2 ≤ d) {u v : V} (huv : G.Adj u v) (x y : V) :
    ∑ t : Fin (2 * 1 + 3),
      ((if (alternatingFiveWalk huv).getVert t.1 = x ∧
            (alternatingFiveWalk huv).getVert (t.1 + 1) = y
          then gadStepMult d 1 t.1 else 0) +
       (if (alternatingFiveWalk huv).getVert (t.1 + 1) = x ∧
            (alternatingFiveWalk huv).getVert t.1 = y
          then gadStepMult d 1 t.1 else 0)) =
      if s(u, v) = s(x, y) then d ^ 2 + 1 else 0 := by
  have hne : u ≠ v := huv.ne
  have hsum : 1 + (d - 1) + (d - 1) ^ 2 + (d - 1) + 1 = d ^ 2 + 1 := by
    obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring
  have ⟨h0, h1m, h2m, h3m, h4m⟩ := gadStepMult_one_eval hd
  rw [show (2 * 1 + 3 : ℕ) = 5 from rfl, Fin.sum_univ_five]
  change ((if u = x ∧ v = y then gadStepMult d 1 0 else 0) +
      (if v = x ∧ u = y then gadStepMult d 1 0 else 0)) +
    ((if v = x ∧ u = y then gadStepMult d 1 1 else 0) +
      (if u = x ∧ v = y then gadStepMult d 1 1 else 0)) +
    ((if u = x ∧ v = y then gadStepMult d 1 2 else 0) +
      (if v = x ∧ u = y then gadStepMult d 1 2 else 0)) +
    ((if v = x ∧ u = y then gadStepMult d 1 3 else 0) +
      (if u = x ∧ v = y then gadStepMult d 1 3 else 0)) +
    ((if u = x ∧ v = y then gadStepMult d 1 4 else 0) +
      (if v = x ∧ u = y then gadStepMult d 1 4 else 0)) = _
  rw [h0, h1m, h2m, h3m, h4m]
  by_cases h1 : u = x ∧ v = y
  · rcases h1 with ⟨rfl, rfl⟩; simp [hne, hne.symm, hsum]
  · by_cases h2 : v = x ∧ u = y
    · rcases h2 with ⟨rfl, rfl⟩; simp [hne, hne.symm, Sym2.eq_swap, hsum]
    · have hs : s(u, v) ≠ s(x, y) := fun h ↦ by
        rcases Sym2.eq_iff.mp h with h' | h'
        exacts [h1 h', h2 ⟨h'.2, h'.1⟩]
      simp [h1, h2, hs]

end GadOneStepMult

section PreimageEqualizeCore

variable {W V : Type*} [Fintype W] {H : SimpleGraph W} {G : SimpleGraph V}
variable (f : H →g G) (deg P_max : ℕ)
variable (hquot : ∀ e : G.edgeSet,
  (P_max - (edgePreimage f e).card) / deg ^ 2 ≤ (edgePreimage f e).card)

/-- Chosen subset of `edgePreimage f e` of size `(P_max - |edgePreimage f e|) / deg ^ 2` to be
subdivided by `Gad(1)`. -/
noncomputable def eqSubdivSet (e : G.edgeSet) : Finset H.edgeSet :=
  Classical.choose (Finset.exists_subset_card_eq (hquot e))

lemma eqSubdivSet_subset (e : G.edgeSet) : eqSubdivSet f deg P_max hquot e ⊆ edgePreimage f e :=
  (Classical.choose_spec (Finset.exists_subset_card_eq (hquot e))).1

lemma card_eqSubdivSet (e : G.edgeSet) :
    (eqSubdivSet f deg P_max hquot e).card = (P_max - (edgePreimage f e).card) / deg ^ 2 :=
  (Classical.choose_spec (Finset.exists_subset_card_eq (hquot e))).2

/-- Index type of all edges of `H` selected for single-pass `Gad(1)` subdivision. -/
abbrev EqIdx := Σ e : G.edgeSet, ↥(eqSubdivSet f deg P_max hquot e)

/-- First deterministic endpoint of the selected `H`-edge `r : EqIdx`. -/
noncomputable def eqU (r : EqIdx f deg P_max hquot) : W := r.2.1.1.out.1

/-- Second deterministic endpoint of the selected `H`-edge `r : EqIdx`. -/
noncomputable def eqV (r : EqIdx f deg P_max hquot) : W := r.2.1.1.out.2

lemma eqU_eqV_mk (r : EqIdx f deg P_max hquot) :
    s(eqU f deg P_max hquot r, eqV f deg P_max hquot r) = r.2.1.1 :=
  Quot.out_eq r.2.1.1

lemma eqU_adj_eqV (r : EqIdx f deg P_max hquot) :
    H.Adj (eqU f deg P_max hquot r) (eqV f deg P_max hquot r) := by
  have hmem : s(eqU f deg P_max hquot r, eqV f deg P_max hquot r) ∈ H.edgeSet := by
    rw [eqU_eqV_mk]; exact r.2.1.2
  exact hmem

lemma eqMapEdgeSet (r : EqIdx f deg P_max hquot) : f.mapEdgeSet r.2.1 = r.1 :=
  (mem_edgePreimage_iff f r.1 r.2.1).mp (eqSubdivSet_subset f deg P_max hquot r.1 r.2.2)

lemma eqHom_edge_eq (r : EqIdx f deg P_max hquot) :
    s(f (eqU f deg P_max hquot r), f (eqV f deg P_max hquot r)) = r.1.1 := by
  have h := congrArg Subtype.val (eqMapEdgeSet f deg P_max hquot r)
  change Sym2.map f r.2.1.1 = r.1.1 at h
  rw [← eqU_eqV_mk f deg P_max hquot r] at h
  exact h

lemma eqHom_eqU_ne_eqV (r : EqIdx f deg P_max hquot) :
    f (eqU f deg P_max hquot r) ≠ f (eqV f deg P_max hquot r) :=
  (f.map_rel (eqU_adj_eqV f deg P_max hquot r)).ne

lemma eqEdge_injective :
    Function.Injective (fun r : EqIdx f deg P_max hquot ↦
      s(eqU f deg P_max hquot r, eqV f deg P_max hquot r)) := by
  intro r₁ r₂ heq
  dsimp only at heq
  rw [eqU_eqV_mk, eqU_eqV_mk] at heq
  have he' : r₁.2.1 = r₂.2.1 := Subtype.ext heq
  have he : r₁.1 = r₂.1 :=
    (eqMapEdgeSet f deg P_max hquot r₁).symm.trans
      ((congrArg f.mapEdgeSet he').trans (eqMapEdgeSet f deg P_max hquot r₂))
  rcases r₁ with ⟨e₁, ⟨a₁, ha₁⟩⟩; rcases r₂ with ⟨e₂, ⟨a₂, ha₂⟩⟩
  dsimp only at he he'; subst he; subst he'; rfl

/-- Vertex type of the single-pass `Gad(1)`-equalized graph. -/
abbrev EqVert := GadSubdivVert W deg (EqIdx f deg P_max hquot) (fun _ ↦ 1)

/-- Single-pass `Gad(1)` edge-preimage equalized graph `eqGraph` on `EqVert`. -/
noncomputable abbrev eqGraph : SimpleGraph (EqVert f deg P_max hquot) :=
  gadSubdivGraph (d := deg) H (eqU f deg P_max hquot) (eqV f deg P_max hquot) (fun _ ↦ le_rfl)

/-- Alternating 5-step walk in `G` assigned to each subdivided edge `r : EqIdx`. -/
noncomputable def eqWalk (r : EqIdx f deg P_max hquot) :
    G.Walk (f (eqU f deg P_max hquot r)) (f (eqV f deg P_max hquot r)) :=
  alternatingFiveWalk (f.map_rel (eqU_adj_eqV f deg P_max hquot r))

lemma eqWalk_len (r : EqIdx f deg P_max hquot) :
    (eqWalk f deg P_max hquot r).length = 2 * 1 + 3 :=
  alternatingFiveWalk_length _

/-- Graph homomorphism `eqHom : eqGraph →g G` extending `f` via 5-step alternating walks across
every `Gad(1)` gadget. -/
noncomputable def eqHom : eqGraph f deg P_max hquot →g G :=
  gadSubdivHom (d := deg) (fun _ ↦ le_rfl) f (eqWalk f deg P_max hquot)
    (eqWalk_len f deg P_max hquot)

@[simp] lemma eqHom_inl (a : W) : eqHom f deg P_max hquot (Sum.inl a) = f a :=
  gadSubdivHom_inl (fun _ ↦ le_rfl) f _ _ a

/-- `eqGraph` preserves `deg`-regularity when `2 ≤ deg`. -/
theorem eqGraph_degree (hd : 2 ≤ deg) [H.LocallyFinite]
    [(eqGraph f deg P_max hquot).LocallyFinite] (hdeg : ∀ w : W, H.degree w = deg)
    (x : EqVert f deg P_max hquot) : (eqGraph f deg P_max hquot).degree x = deg := by
  rcases x with a | ⟨r, z⟩
  · rw [gadSubdivGraph_degree_inl (eqU_adj_eqV f deg P_max hquot)
      (eqEdge_injective f deg P_max hquot) (fun _ ↦ le_rfl) a, hdeg a]
  · exact gadSubdivGraph_degree_inr hd (fun _ ↦ le_rfl) r z

theorem eqGraph_isRegularOfDegree (hd : 2 ≤ deg) [H.LocallyFinite]
    [(eqGraph f deg P_max hquot).LocallyFinite] (hdeg : ∀ w : W, H.degree w = deg) :
    (eqGraph f deg P_max hquot).IsRegularOfDegree deg :=
  fun x ↦ eqGraph_degree f deg P_max hquot hd hdeg x

/-- `eqGraph` preserves connectivity when `2 ≤ deg`. -/
theorem eqGraph_connected (hd : 2 ≤ deg) (hH : H.Connected) :
    (eqGraph f deg P_max hquot).Connected :=
  gadSubdivGraph_connected hd hH (eqU_adj_eqV f deg P_max hquot) (fun _ ↦ le_rfl)

/-- `eqGraph` preserves non-bipartiteness when `2 ≤ deg`. -/
theorem eqGraph_not_isBipartite (hd : 2 ≤ deg) (hnb : ¬ IsBipartiteGraph H) :
    ¬ IsBipartiteGraph (eqGraph f deg P_max hquot) :=
  gadSubdivGraph_not_isBipartite hd hnb (fun _ ↦ le_rfl)

/-- Exact count of subdivided edges `EqIdx`. -/
theorem card_eqIdx [Fintype G.edgeSet] :
    Fintype.card (EqIdx f deg P_max hquot) =
      ∑ e : G.edgeSet, (P_max - (edgePreimage f e).card) / deg ^ 2 := by
  rw [Fintype.card_sigma]
  exact Finset.sum_congr rfl fun e _ ↦ by rw [Fintype.card_coe, card_eqSubdivSet]

/-- Upper bound `|EqIdx| ≤ (∑ e, (P_max - |edgePreimage f e|)) / deg ^ 2`. -/
theorem card_eqIdx_le [Fintype G.edgeSet] (hdeg : 1 ≤ deg) :
    Fintype.card (EqIdx f deg P_max hquot) ≤
      (∑ e : G.edgeSet, (P_max - (edgePreimage f e).card)) / deg ^ 2 := by
  rw [card_eqIdx, Nat.le_div_iff_mul_le (Nat.pow_pos hdeg), Finset.sum_mul]
  exact Finset.sum_le_sum fun e _ ↦ Nat.div_mul_le_self _ _

/-- Exact sum-division identity for `|EqIdx|` when `deg ^ 2 ∣ P_max - |edgePreimage f e|`. -/
theorem card_eqIdx_eq_sum_div [Fintype G.edgeSet] (hdeg : 1 ≤ deg)
    (hdvd : ∀ e : G.edgeSet, deg ^ 2 ∣ P_max - (edgePreimage f e).card) :
    Fintype.card (EqIdx f deg P_max hquot) =
      (∑ e : G.edgeSet, (P_max - (edgePreimage f e).card)) / deg ^ 2 := by
  have hmul : (∑ e : G.edgeSet, (P_max - (edgePreimage f e).card) / deg ^ 2) * deg ^ 2 =
      ∑ e : G.edgeSet, (P_max - (edgePreimage f e).card) := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun e _ ↦ Nat.div_mul_cancel (hdvd e)
  rw [card_eqIdx, ← hmul, Nat.mul_div_cancel _ (Nat.pow_pos hdeg)]

/-- Exact vertex count of `EqVert`: each `Gad(1)` contributes `2 + 2 * (deg - 1)` vertices. -/
theorem card_eqVert_exact [Fintype G.edgeSet] :
    Fintype.card (EqVert f deg P_max hquot) =
      Fintype.card W + (2 + 2 * (deg - 1)) * Fintype.card (EqIdx f deg P_max hquot) := by
  have hgad : Fintype.card (GadVert deg 1) = 2 + 2 * (deg - 1) := by
    simp [Fintype.card_sum, Fintype.card_prod]; omega
  rw [Fintype.card_sum, Fintype.card_sigma]
  simp only [hgad, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

/-- Vertex count of `EqVert` for `1 ≤ deg`: each `Gad(1)` contributes `2 * deg` vertices. -/
theorem card_eqVert [Fintype G.edgeSet] (hdeg : 1 ≤ deg) :
    Fintype.card (EqVert f deg P_max hquot) =
      Fintype.card W + 2 * deg * Fintype.card (EqIdx f deg P_max hquot) := by
  rw [card_eqVert_exact f deg P_max hquot, show 2 + 2 * (deg - 1) = 2 * deg by omega]

/-- Every directed edge `(x, y)` of `G` has exactly `P_max` directed preimage edges under `eqHom`
in `eqGraph`. -/
theorem eqHom_dirEdgePreimage_ncard [Finite V] (hd : 2 ≤ deg)
    (hle : ∀ e : G.edgeSet, (edgePreimage f e).card ≤ P_max)
    (hdvd : ∀ e : G.edgeSet, deg ^ 2 ∣ P_max - (edgePreimage f e).card)
    {x y : V} (hxy : G.Adj x y) :
    {p : EqVert f deg P_max hquot × EqVert f deg P_max hquot |
      (eqGraph f deg P_max hquot).Adj p.1 p.2 ∧
      eqHom f deg P_max hquot p.1 = x ∧ eqHom f deg P_max hquot p.2 = y}.ncard = P_max := by
  classical
  have := Fintype.ofFinite V
  let e : G.edgeSet := ⟨s(x, y), hxy⟩
  have hnc := gadSubdivHom_edgePreimage_ncard (d := deg) hd (eqU_adj_eqV f deg P_max hquot)
    (fun _ ↦ le_rfl) f (eqWalk f deg P_max hquot) (eqWalk_len f deg P_max hquot) (x := x) (y := y)
  change {p : EqVert f deg P_max hquot × EqVert f deg P_max hquot |
      (eqGraph f deg P_max hquot).Adj p.1 p.2 ∧
      eqHom f deg P_max hquot p.1 = x ∧ eqHom f deg P_max hquot p.2 = y}.ncard = _ at hnc
  rw [hnc]
  have hsurv : {p : W × W | H.Adj p.1 p.2 ∧
      (∀ r : EqIdx f deg P_max hquot,
        s(p.1, p.2) ≠ s(eqU f deg P_max hquot r, eqV f deg P_max hquot r)) ∧
      f p.1 = x ∧ f p.2 = y}.ncard =
      (edgePreimage f e).card - (eqSubdivSet f deg P_max hquot e).card := by
    rw [← Finset.inter_eq_left.mpr (eqSubdivSet_subset f deg P_max hquot e), ← Finset.card_sdiff]
    have hset : {p : W × W | H.Adj p.1 p.2 ∧
        (∀ r : EqIdx f deg P_max hquot,
          s(p.1, p.2) ≠ s(eqU f deg P_max hquot r, eqV f deg P_max hquot r)) ∧
        f p.1 = x ∧ f p.2 = y} =
        ((Finset.univ.filter fun p : W × W ↦ H.Adj p.1 p.2 ∧
          (∀ r : EqIdx f deg P_max hquot,
            s(p.1, p.2) ≠ s(eqU f deg P_max hquot r, eqV f deg P_max hquot r)) ∧
          f p.1 = x ∧ f p.2 = y) : Set (W × W)) := by ext; simp
    rw [hset, Set.ncard_coe_finset]
    refine Finset.card_bij
      (fun (p : W × W) (hp : p ∈ Finset.univ.filter _) ↦
        (⟨s(p.1, p.2), (Finset.mem_filter.mp hp).2.1⟩ : H.edgeSet))
      (fun ⟨a, b⟩ hp ↦ ?_) (fun ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq ↦ ?_) (fun e' he' ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine Finset.mem_sdiff.mpr ⟨(mem_edgePreimage_iff f e _).mpr ?_, fun hsub ↦ ?_⟩
      · exact Subtype.ext (show s(f a, f b) = s(x, y) by rw [hp.2.2.1, hp.2.2.2])
      · exact hp.2.1 ⟨e, ⟨⟨s(a, b), hp.1⟩, hsub⟩⟩
          (eqU_eqV_mk f deg P_max hquot ⟨e, ⟨⟨s(a, b), hp.1⟩, hsub⟩⟩).symm
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact absurd (h1.2.2.1.symm.trans h2.2.2.2) hxy.ne
    · rcases Finset.mem_sdiff.mp he' with ⟨hpre, hnsub⟩
      have hmap : f.mapEdgeSet e' = e := (mem_edgePreimage_iff f e e').mp hpre
      rcases e' with ⟨z, hz⟩
      induction z using Sym2.ind with
      | _ a b =>
        have hadj : H.Adj a b := hz
        have hfeq : s(f a, f b) = s(x, y) := congrArg Subtype.val hmap
        have hnotr : ∀ r : EqIdx f deg P_max hquot,
            s(a, b) ≠ s(eqU f deg P_max hquot r, eqV f deg P_max hquot r) := fun r hr ↦ by
          rw [eqU_eqV_mk] at hr
          have he'eq : (⟨s(a, b), hz⟩ : H.edgeSet) = r.2.1 := Subtype.ext hr
          have hr1 : r.1 = e :=
            (eqMapEdgeSet f deg P_max hquot r).symm.trans (by rw [← he'eq]; exact hmap)
          exact hnsub (by rw [he'eq, ← hr1]; exact r.2.2)
        rcases Sym2.eq_iff.mp hfeq with ⟨hfa, hfb⟩ | ⟨hfa, hfb⟩
        · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj, hnotr, hfa, hfb⟩, rfl⟩
        · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.symm,
            fun r hr ↦ hnotr r (Sym2.eq_swap.trans hr), hfb, hfa⟩, Subtype.ext Sym2.eq_swap⟩
  have hsum : (∑ r : EqIdx f deg P_max hquot, ∑ t : Fin (2 * 1 + 3),
      ((if (eqWalk f deg P_max hquot r).getVert t.1 = x ∧
            (eqWalk f deg P_max hquot r).getVert (t.1 + 1) = y
          then gadStepMult deg 1 t.1 else 0) +
       (if (eqWalk f deg P_max hquot r).getVert (t.1 + 1) = x ∧
            (eqWalk f deg P_max hquot r).getVert t.1 = y
          then gadStepMult deg 1 t.1 else 0))) =
      (eqSubdivSet f deg P_max hquot e).card * (deg ^ 2 + 1) := by
    have hterm : ∀ r : EqIdx f deg P_max hquot,
        (∑ t : Fin (2 * 1 + 3),
          ((if (eqWalk f deg P_max hquot r).getVert t.1 = x ∧
                (eqWalk f deg P_max hquot r).getVert (t.1 + 1) = y
              then gadStepMult deg 1 t.1 else 0) +
           (if (eqWalk f deg P_max hquot r).getVert (t.1 + 1) = x ∧
                (eqWalk f deg P_max hquot r).getVert t.1 = y
              then gadStepMult deg 1 t.1 else 0))) =
          if r.1 = e then deg ^ 2 + 1 else 0 := fun r ↦ by
      rw [eqWalk, sum_alternatingFiveWalk_stepMult hd _ x y, eqHom_edge_eq]
      congr 1; exact propext (show r.1.1 = e.1 ↔ r.1 = e from Subtype.ext_iff.symm)
    simp_rw [hterm]
    rw [Fintype.sum_sigma, Finset.sum_eq_single e]
    · simp
    · intro e' _ hne; exact Finset.sum_eq_zero fun _ _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hne
    · intro h; exact absurd (Finset.mem_univ e) h
  rw [hsurv, hsum]
  have hsub_le := Finset.card_le_card (eqSubdivSet_subset f deg P_max hquot e)
  have hmul : (eqSubdivSet f deg P_max hquot e).card * deg ^ 2 =
      P_max - (edgePreimage f e).card := by
    rw [card_eqSubdivSet, Nat.div_mul_cancel (hdvd e)]
  have hle_e := hle e
  have hexpand : (eqSubdivSet f deg P_max hquot e).card * (deg ^ 2 + 1) =
      (eqSubdivSet f deg P_max hquot e).card * deg ^ 2 +
        (eqSubdivSet f deg P_max hquot e).card := by ring
  omega

/-- For `deg`-regular `H` and `G`, `eqHom` is a proper `P_max`-to-`1` vertex covering map. -/
theorem eqHom_proper_of_regular [Fintype V] [Fintype G.edgeSet] (hd : 2 ≤ deg)
    [H.LocallyFinite] [G.LocallyFinite] [(eqGraph f deg P_max hquot).LocallyFinite]
    (hH : ∀ w : W, H.degree w = deg) (hG : G.IsRegularOfDegree deg)
    (hle : ∀ e : G.edgeSet, (edgePreimage f e).card ≤ P_max)
    (hdvd : ∀ e : G.edgeSet, deg ^ 2 ∣ P_max - (edgePreimage f e).card) :
    (∀ u : V, {a : EqVert f deg P_max hquot | eqHom f deg P_max hquot a = u}.ncard = P_max) ∧
    Fintype.card (EqVert f deg P_max hquot) = P_max * Fintype.card V :=
  proper_of_regular_edgePreimage (by omega) (eqGraph_isRegularOfDegree f deg P_max hquot hd hH) hG
    (eqHom f deg P_max hquot)
    (fun _ _ hxy ↦ eqHom_dirEdgePreimage_ncard f deg P_max hquot hd hle hdvd hxy)

/-- Vertices of `H` incident to at least one edge subdivided during equalization. -/
def eqSubdivBadVerts : Set W :=
  {w : W | ∃ r : EqIdx f deg P_max hquot,
    w = eqU f deg P_max hquot r ∨ w = eqV f deg P_max hquot r}

@[simp] lemma mem_eqSubdivBadVerts_iff (w : W) :
    w ∈ eqSubdivBadVerts f deg P_max hquot ↔
      ∃ r : EqIdx f deg P_max hquot,
        w = eqU f deg P_max hquot r ∨ w = eqV f deg P_max hquot r := by rfl

/-- At most `2 * |EqIdx|` vertices of `H` are touched by `Gad(1)` edge subdivisions. -/
theorem eqSubdivBadVerts_ncard_le [Fintype G.edgeSet] :
    (eqSubdivBadVerts f deg P_max hquot).ncard ≤ 2 * Fintype.card (EqIdx f deg P_max hquot) := by
  have hunion : eqSubdivBadVerts f deg P_max hquot =
      (eqU f deg P_max hquot '' Set.univ) ∪ (eqV f deg P_max hquot '' Set.univ) := by
    ext w
    simp only [mem_eqSubdivBadVerts_iff, Set.mem_union, Set.mem_image, Set.mem_univ, true_and]
    constructor
    · rintro ⟨r, rfl | rfl⟩; exacts [Or.inl ⟨r, rfl⟩, Or.inr ⟨r, rfl⟩]
    · rintro (⟨r, rfl⟩ | ⟨r, rfl⟩); exacts [⟨r, Or.inl rfl⟩, ⟨r, Or.inr rfl⟩]
  rw [hunion]
  calc ((eqU f deg P_max hquot '' Set.univ) ∪ (eqV f deg P_max hquot '' Set.univ)).ncard
      ≤ (eqU f deg P_max hquot '' Set.univ).ncard + (eqV f deg P_max hquot '' Set.univ).ncard :=
        Set.ncard_union_le _ _
    _ ≤ (Set.univ : Set (EqIdx f deg P_max hquot)).ncard +
          (Set.univ : Set (EqIdx f deg P_max hquot)).ncard :=
        Nat.add_le_add (Set.ncard_image_le Set.finite_univ) (Set.ncard_image_le Set.finite_univ)
    _ = 2 * Fintype.card (EqIdx f deg P_max hquot) := by
        rw [Set.ncard_univ, Nat.card_eq_fintype_card]; ring

/-- Any edge of `H` having an endpoint outside `eqSubdivBadVerts` survives unchanged in `eqGraph`.
-/
theorem eqGraph_adj_inl_inl_of_not_mem_bad {w₁ w₂ : W}
    (hw₁ : w₁ ∉ eqSubdivBadVerts f deg P_max hquot) :
    H.Adj w₁ w₂ ↔ (eqGraph f deg P_max hquot).Adj (Sum.inl w₁) (Sum.inl w₂) := by
  rw [gadSubdivGraph_adj_inl_inl]
  refine ⟨fun h ↦ ⟨h, fun r hr ↦ hw₁ ?_⟩, fun h ↦ h.1⟩
  rcases Sym2.eq_iff.mp hr with ⟨h1, _⟩ | ⟨h1, _⟩
  exacts [⟨r, Or.inl h1⟩, ⟨r, Or.inr h1⟩]

/-- Every vertex `w ∉ eqSubdivBadVerts` has its entire neighborhood preserved as `Sum.inl ''`. -/
theorem eqGraph_neighborSet_inl_of_not_mem_bad {w : W}
    (hw : w ∉ eqSubdivBadVerts f deg P_max hquot) :
    (eqGraph f deg P_max hquot).neighborSet (Sum.inl w) = Sum.inl '' H.neighborSet w := by
  ext x
  rcases x with w₂ | ⟨r, z⟩
  · simp only [SimpleGraph.mem_neighborSet, Set.mem_image, Sum.inl.injEq, exists_eq_right]
    exact (eqGraph_adj_inl_inl_of_not_mem_bad f deg P_max hquot hw).symm
  · simp only [SimpleGraph.mem_neighborSet, gadSubdivGraph_adj_inl_inr, Set.mem_image,
      reduceCtorEq, and_false, exists_false, iff_false, not_or]
    exact ⟨fun ⟨h1, _⟩ ↦ hw ⟨r, Or.inl h1⟩, fun ⟨h1, _⟩ ↦ hw ⟨r, Or.inr h1⟩⟩

end PreimageEqualizeCore

section GeneralLifts

variable {W V : Type*} [Fintype W] {H : SimpleGraph W} {G : SimpleGraph V}
variable (f : H →g G) (deg P_max : ℕ)
variable (hquot : ∀ e : G.edgeSet,
  (P_max - (edgePreimage f e).card) / deg ^ 2 ≤ (edgePreimage f e).card)

/-- Local transparent lift across `eqGraph` matching `gadSubdivLift`, used for `eqFlow` and
`eqSchreierFlow` to expose surviving-edge agreement and full Schreier invariants. -/
private noncomputable def eqLift (α : W × W → ℝ)
    (g : EqIdx f deg P_max hquot → GadVert deg 1 → GadVert deg 1 → ℝ) :
    EqVert f deg P_max hquot × EqVert f deg P_max hquot → ℝ
  | (Sum.inl a, Sum.inl b) => by
      classical
      exact if H.Adj a b ∧ ∀ r : EqIdx f deg P_max hquot,
        s(a, b) ≠ s(eqU f deg P_max hquot r, eqV f deg P_max hquot r) then α (a, b) else 0
  | (Sum.inl a, Sum.inr ⟨r, z⟩) => by
      classical
      exact if a = eqU f deg P_max hquot r ∧ z = gadLeft deg 1
        then α (eqU f deg P_max hquot r, eqV f deg P_max hquot r)
        else if a = eqV f deg P_max hquot r ∧ z = gadRight deg 1
        then -α (eqU f deg P_max hquot r, eqV f deg P_max hquot r) else 0
  | (Sum.inr ⟨r, z⟩, Sum.inl a) => by
      classical
      exact if a = eqU f deg P_max hquot r ∧ z = gadLeft deg 1
        then -α (eqU f deg P_max hquot r, eqV f deg P_max hquot r)
        else if a = eqV f deg P_max hquot r ∧ z = gadRight deg 1
        then α (eqU f deg P_max hquot r, eqV f deg P_max hquot r) else 0
  | (Sum.inr ⟨r₁, z₁⟩, Sum.inr ⟨r₂, z₂⟩) => by
      classical exact if r₁ = r₂ then g r₁ z₁ z₂ else 0

private lemma eqLift_antisymm (α : W × W → ℝ)
    (g : EqIdx f deg P_max hquot → GadVert deg 1 → GadVert deg 1 → ℝ)
    (hα : ∀ u v, H.Adj u v → α (v, u) = -α (u, v))
    (hg : ∀ r z₁ z₂, g r z₂ z₁ = -g r z₁ z₂) (x y : EqVert f deg P_max hquot) :
    eqLift f deg P_max hquot α g (y, x) = -eqLift f deg P_max hquot α g (x, y) := by
  classical
  rcases x with a | ⟨r₁, z₁⟩ <;> rcases y with b | ⟨r₂, z₂⟩ <;> dsimp only [eqLift]
  · split_ifs with h1 h2 h2
    · exact hα a b h2.1
    · exact absurd ⟨h1.1.symm, fun r hr ↦ h1.2 r (by rwa [Sym2.eq_swap] at hr)⟩ h2
    · exact absurd ⟨h2.1.symm, fun r hr ↦ h2.2 r (by rwa [Sym2.eq_swap] at hr)⟩ h1
    · ring
  · split_ifs <;> ring
  · split_ifs <;> ring
  · split_ifs with h1 h2 h2
    · subst h1; exact hg _ z₁ z₂
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · ring

private lemma eqLift_eq_zero_of_not_adj (α : W × W → ℝ)
    (g : EqIdx f deg P_max hquot → GadVert deg 1 → GadVert deg 1 → ℝ)
    (hg : ∀ r z₁ z₂, ¬ (gadGraph deg 1 le_rfl).Adj z₁ z₂ → g r z₁ z₂ = 0)
    {x y : EqVert f deg P_max hquot} (hnot : ¬ (eqGraph f deg P_max hquot).Adj x y) :
    eqLift f deg P_max hquot α g (x, y) = 0 := by
  classical
  rcases x with a | ⟨r₁, z₁⟩ <;> rcases y with b | ⟨r₂, z₂⟩ <;> dsimp only [eqLift]
  · split_ifs with h
    · exact absurd ((gadSubdivGraph_adj_inl_inl (fun _ ↦ le_rfl) a b).mpr h) hnot
    · rfl
  · rw [gadSubdivGraph_adj_inl_inr, not_or] at hnot
    split_ifs with h1 h2; exacts [absurd h1 hnot.1, absurd h2 hnot.2, rfl]
  · rw [gadSubdivGraph_adj_inr_inl, not_or] at hnot
    split_ifs with h1 h2; exacts [absurd h1 hnot.1, absurd h2 hnot.2, rfl]
  · split_ifs with h
    · subst h; exact hg r₁ z₁ z₂ fun ha ↦ hnot ((gadSubdivGraph_adj_inr_inr_same ..).mpr ha)
    · rfl

private lemma eqLift_inl_edge_val (α : W × W → ℝ)
    (g : EqIdx f deg P_max hquot → GadVert deg 1 → GadVert deg 1 → ℝ)
    (hα : ∀ u v, H.Adj u v → α (v, u) = -α (u, v)) (a : W) (nb : H.neighborSet a) :
    eqLift f deg P_max hquot α g (Sum.inl a,
      (gadSubdivNeighborEquiv (d := deg) H (eqU f deg P_max hquot) (eqV f deg P_max hquot)
        (eqU_adj_eqV f deg P_max hquot) (eqEdge_injective f deg P_max hquot)
        (fun _ ↦ le_rfl) a nb).1) = α (a, nb.1) := by
  classical
  let φ := gadSubdivNeighborEquiv (d := deg) H (eqU f deg P_max hquot) (eqV f deg P_max hquot)
    (eqU_adj_eqV f deg P_max hquot) (eqEdge_injective f deg P_max hquot) (fun _ ↦ le_rfl) a
  have hval := gadSubdivNeighborEquiv_symm_val (d := deg) H (eqU f deg P_max hquot)
    (eqV f deg P_max hquot) (eqU_adj_eqV f deg P_max hquot) (eqEdge_injective f deg P_max hquot)
    (fun _ ↦ le_rfl) a (φ nb)
  rw [φ.symm_apply_apply nb] at hval
  change eqLift f deg P_max hquot α g (Sum.inl a, (φ nb).1) = α (a, nb.1)
  have hadj' := (φ nb).2
  rcases hnb' : (φ nb).1 with b' | ⟨r, z⟩
  · simp only [hnb'] at hadj' hval
    have hadj'' := (gadSubdivGraph_adj_inl_inl (d := deg) (fun _ ↦ le_rfl) a b').mp hadj'
    dsimp only [eqLift]; split_ifs; rw [hval]
  · simp only [hnb'] at hval
    rcases hval with ⟨rfl, rfl, hb⟩ | ⟨rfl, rfl, hb⟩ <;> dsimp only [eqLift]
    · simp only [and_self, ↓reduceIte]; rw [hb]
    · have hne := (eqU_adj_eqV f deg P_max hquot r).ne.symm
      simp only [hne, false_and, ↓reduceIte, and_self, hb, hα _ _ (eqU_adj_eqV f deg P_max hquot r)]

private lemma eqLift_inl_sum [Fintype G.edgeSet] (α : W × W → ℝ)
    (g : EqIdx f deg P_max hquot → GadVert deg 1 → GadVert deg 1 → ℝ)
    (hα : ∀ u v, H.Adj u v → α (v, u) = -α (u, v)) (a : W) :
    finiteVertexSum (eqGraph f deg P_max hquot) (eqLift f deg P_max hquot α g) (Sum.inl a) =
      finiteVertexSum H α a := by
  classical
  rw [finiteVertexSum_eq_sum_neighborFinset, finiteVertexSum_eq_sum_neighborFinset,
    ← Finset.sum_coe_sort (H.neighborFinset a),
    ← Finset.sum_coe_sort ((eqGraph f deg P_max hquot).neighborFinset (Sum.inl a))]
  let e1 : H.neighborSet a ≃ {b // b ∈ H.neighborFinset a} :=
    Equiv.subtypeEquivRight fun b ↦ (H.mem_neighborFinset a b).symm
  let e2 : (eqGraph f deg P_max hquot).neighborSet (Sum.inl a) ≃
      {y // y ∈ (eqGraph f deg P_max hquot).neighborFinset (Sum.inl a)} :=
    Equiv.subtypeEquivRight fun y ↦
      ((eqGraph f deg P_max hquot).mem_neighborFinset (Sum.inl a) y).symm
  rw [← Equiv.sum_comp e1, ← Equiv.sum_comp e2]
  have hphi := Equiv.sum_comp (gadSubdivNeighborEquiv (d := deg) H (eqU f deg P_max hquot)
    (eqV f deg P_max hquot) (eqU_adj_eqV f deg P_max hquot)
    (eqEdge_injective f deg P_max hquot) (fun _ ↦ le_rfl) a)
    (fun y : (eqGraph f deg P_max hquot).neighborSet (Sum.inl a) ↦
      eqLift f deg P_max hquot α g (Sum.inl a, (e2 y).1))
  rw [← hphi]
  exact Finset.sum_congr rfl fun nb _ ↦ eqLift_inl_edge_val f deg P_max hquot α g hα a nb

private lemma eqLift_inr_sum [Fintype G.edgeSet] (α : W × W → ℝ)
    (g : EqIdx f deg P_max hquot → GadVert deg 1 → GadVert deg 1 → ℝ)
    (hg0 : ∀ r z₁ z₂, ¬ (gadGraph deg 1 le_rfl).Adj z₁ z₂ → g r z₁ z₂ = 0)
    (hsum : ∀ r z, ∑ z' : GadVert deg 1, g r z z' =
      if z = gadLeft deg 1 then α (eqU f deg P_max hquot r, eqV f deg P_max hquot r)
      else if z = gadRight deg 1 then -α (eqU f deg P_max hquot r, eqV f deg P_max hquot r) else 0)
    (r : EqIdx f deg P_max hquot) (z : GadVert deg 1) :
    finiteVertexSum (eqGraph f deg P_max hquot) (eqLift f deg P_max hquot α g) (Sum.inr ⟨r, z⟩) =
      0 := by
  classical
  rw [finiteVertexSum_def, Fintype.sum_sum_type, Fintype.sum_sigma]
  have hinl : (∑ a : W, if (eqGraph f deg P_max hquot).Adj (Sum.inr ⟨r, z⟩) (Sum.inl a)
      then eqLift f deg P_max hquot α g (Sum.inr ⟨r, z⟩, Sum.inl a) else 0) =
      if z = gadLeft deg 1 then -α (eqU f deg P_max hquot r, eqV f deg P_max hquot r)
      else if z = gadRight deg 1 then α (eqU f deg P_max hquot r, eqV f deg P_max hquot r)
      else 0 := by
    induction z using gadVert_cases with
    | hL =>
      rw [ite_eq_left_iff.mpr fun hc ↦ absurd rfl hc,
        Finset.sum_eq_single (eqU f deg P_max hquot r)]
      · dsimp only [eqLift]; split_ifs <;> simp_all
      · intro a _ ha; exact ite_eq_right_iff.mpr fun h ↦ by simp [ha, gadLeft_ne_gadRight] at h
      · intro h; exact absurd (Finset.mem_univ _) h
    | hR =>
      rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc (gadRight_ne_gadLeft deg 1),
        ite_eq_left_iff.mpr fun hc ↦ absurd rfl hc, Finset.sum_eq_single (eqV f deg P_max hquot r)]
      · have hne := (eqU_adj_eqV f deg P_max hquot r).ne.symm
        dsimp only [eqLift]; split_ifs <;> simp_all
      · intro a _ ha; exact ite_eq_right_iff.mpr fun h ↦ by simp [ha, gadRight_ne_gadLeft] at h
      · intro h; exact absurd (Finset.mem_univ _) h
    | hM l j =>
      rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc (gadLayer_ne_gadLeft l j),
        ite_eq_right_iff.mpr fun hc ↦ absurd hc (gadLayer_ne_gadRight l j)]
      exact Finset.sum_eq_zero fun a _ ↦
        ite_eq_right_iff.mpr fun h ↦ by
          simp [gadLayer_ne_gadLeft l j, gadLayer_ne_gadRight l j] at h
  have hinr : (∑ r' : EqIdx f deg P_max hquot, ∑ z' : GadVert deg 1,
      if (eqGraph f deg P_max hquot).Adj (Sum.inr ⟨r, z⟩) (Sum.inr ⟨r', z'⟩)
      then eqLift f deg P_max hquot α g (Sum.inr ⟨r, z⟩, Sum.inr ⟨r', z'⟩) else 0) =
      if z = gadLeft deg 1 then α (eqU f deg P_max hquot r, eqV f deg P_max hquot r)
      else if z = gadRight deg 1 then -α (eqU f deg P_max hquot r, eqV f deg P_max hquot r)
      else 0 := by
    rw [Finset.sum_eq_single r]
    · have hterm : ∀ z' : GadVert deg 1,
          (if (eqGraph f deg P_max hquot).Adj (Sum.inr ⟨r, z⟩) (Sum.inr ⟨r, z'⟩)
           then eqLift f deg P_max hquot α g (Sum.inr ⟨r, z⟩, Sum.inr ⟨r, z'⟩) else 0) =
          g r z z' := fun z' ↦ by
        dsimp only [eqLift]; split_ifs with h1 h2
        · rfl
        · exact absurd rfl h2
        · exact (hg0 r z z' fun ha ↦ h1 ((gadSubdivGraph_adj_inr_inr_same ..).mpr ha)).symm
      simp_rw [hterm, hsum r z]
    · intro r' _ hr'
      exact Finset.sum_eq_zero fun z' _ ↦ ite_eq_right_iff.mpr fun h ↦
        absurd (gadSubdivGraph_adj_inr_inr (fun _ ↦ le_rfl) r r' z z' |>.mp h).1.symm hr'
    · intro h; exact absurd (Finset.mem_univ r) h
  calc _ =
      (if z = gadLeft deg 1 then -α (eqU f deg P_max hquot r, eqV f deg P_max hquot r)
        else if z = gadRight deg 1 then α (eqU f deg P_max hquot r, eqV f deg P_max hquot r)
        else 0) +
      (if z = gadLeft deg 1 then α (eqU f deg P_max hquot r, eqV f deg P_max hquot r)
        else if z = gadRight deg 1 then -α (eqU f deg P_max hquot r, eqV f deg P_max hquot r)
        else 0) := congrArg₂ (· + ·) (by convert hinl) (by convert hinr)
    _ = 0 := by split_ifs <;> ring

/-! ### Rational Circulation Lift `eqFlow` -/

/-- Rational circulation extension across `eqGraph` routing each subdivided edge's flow through
`gadUnitFlow`. -/
noncomputable def eqFlow (hd : 3 ≤ deg) (α : W × W → ℝ) :
    EqVert f deg P_max hquot × EqVert f deg P_max hquot → ℝ :=
  eqLift f deg P_max hquot α fun r z₁ z₂ ↦
    α (eqU f deg P_max hquot r, eqV f deg P_max hquot r) * (gadUnitFlow hd z₁ z₂ : ℝ)

theorem eqFlow_antisymm (hd : 3 ≤ deg) {α : W × W → ℝ}
    (hα : ∀ u v, H.Adj u v → α (v, u) = -α (u, v)) (x y : EqVert f deg P_max hquot) :
    eqFlow f deg P_max hquot hd α (y, x) = -eqFlow f deg P_max hquot hd α (x, y) :=
  eqLift_antisymm f deg P_max hquot α _ hα
    (fun _ z₁ z₂ ↦ by rw [gadUnitFlow_antisymm hd z₁ z₂, Int.cast_neg]; ring) x y

theorem eqFlow_eq_zero_of_not_adj (hd : 3 ≤ deg) (α : W × W → ℝ)
    {x y : EqVert f deg P_max hquot} (hnot : ¬ (eqGraph f deg P_max hquot).Adj x y) :
    eqFlow f deg P_max hquot hd α (x, y) = 0 :=
  eqLift_eq_zero_of_not_adj f deg P_max hquot α _
    (fun _ _ _ h ↦ by rw [gadUnitFlow_eq_zero_of_not_adj hd le_rfl h, Int.cast_zero, mul_zero]) hnot

private lemma eqFlow_val_mem (hd : 3 ≤ deg) (α : W × W → ℝ) (x y : EqVert f deg P_max hquot) :
    eqFlow f deg P_max hquot hd α (x, y) = 0 ∨
    ∃ a b : W, H.Adj a b ∧
      (eqFlow f deg P_max hquot hd α (x, y) = α (a, b) ∨
       eqFlow f deg P_max hquot hd α (x, y) = -α (a, b)) := by
  classical
  rcases x with a | ⟨r₁, z₁⟩ <;> rcases y with b | ⟨r₂, z₂⟩ <;> dsimp only [eqFlow, eqLift]
  · split_ifs with h; exacts [Or.inr ⟨a, b, h.1, Or.inl rfl⟩, Or.inl rfl]
  · split_ifs; exacts [Or.inr ⟨_, _, eqU_adj_eqV f deg P_max hquot r₂, Or.inl rfl⟩,
      Or.inr ⟨_, _, eqU_adj_eqV f deg P_max hquot r₂, Or.inr rfl⟩, Or.inl rfl]
  · split_ifs; exacts [Or.inr ⟨_, _, eqU_adj_eqV f deg P_max hquot r₁, Or.inr rfl⟩,
      Or.inr ⟨_, _, eqU_adj_eqV f deg P_max hquot r₁, Or.inl rfl⟩, Or.inl rfl]
  · split_ifs with h
    · subst h; have hmem := gadUnitFlow_mem hd z₁ z₂
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      rcases hmem with hneg | h0 | hpos
      · rw [hneg]; exact Or.inr ⟨_, _, eqU_adj_eqV f deg P_max hquot r₁, Or.inr (by norm_num)⟩
      · exact Or.inl (by simp [h0])
      · rw [hpos]; exact Or.inr ⟨_, _, eqU_adj_eqV f deg P_max hquot r₁, Or.inl (by norm_num)⟩
    · exact Or.inl rfl

theorem isFiniteCirculation_eqFlow [Fintype G.edgeSet] (hd : 3 ≤ deg) {α : W × W → ℝ}
    (hα : IsFiniteCirculation H α) :
    IsFiniteCirculation (eqGraph f deg P_max hquot) (eqFlow f deg P_max hquot hd α) := by
  have hα' := isFiniteCirculation_iff.mp hα
  refine isFiniteCirculation_iff.mpr
    ⟨fun x y _ ↦ eqFlow_antisymm f deg P_max hquot hd hα'.1 x y, fun x ↦ ?_⟩
  rcases x with a | ⟨r, z⟩
  · rw [eqFlow, eqLift_inl_sum f deg P_max hquot α _ hα'.1 a, hα'.2 a]
  · exact eqLift_inr_sum f deg P_max hquot α _
      (fun _ _ _ h ↦ by rw [gadUnitFlow_eq_zero_of_not_adj hd le_rfl h, Int.cast_zero, mul_zero])
      (fun _ z' ↦ by rw [← Finset.mul_sum, ← Int.cast_sum,
        gadUnitFlow_sum hd z']; split_ifs <;> simp)
      r z

theorem abs_eqFlow_le (hd : 3 ≤ deg) {α : W × W → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hα : ∀ a b, H.Adj a b → |α (a, b)| ≤ M) (x y : EqVert f deg P_max hquot) :
    |eqFlow f deg P_max hquot hd α (x, y)| ≤ M := by
  rcases eqFlow_val_mem f deg P_max hquot hd α x y with h0 | ⟨a, b, hab, h1 | h1⟩
  · simpa [h0]
  · rw [h1]; exact hα a b hab
  · rw [h1, abs_neg]; exact hα a b hab

theorem eqFlow_denom (hd : 3 ≤ deg) {α : W × W → ℝ} {D : ℝ}
    (hD : ∀ a b, H.Adj a b → ∃ k : ℤ, α (a, b) = (k : ℝ) / D) (x y : EqVert f deg P_max hquot) :
    ∃ k : ℤ, eqFlow f deg P_max hquot hd α (x, y) = (k : ℝ) / D := by
  rcases eqFlow_val_mem f deg P_max hquot hd α x y with h0 | ⟨a, b, hab, h1 | h1⟩
  · exact ⟨0, by simp [h0]⟩
  · obtain ⟨k, hk⟩ := hD a b hab; exact ⟨k, h1.trans hk⟩
  · obtain ⟨k, hk⟩ := hD a b hab; exact ⟨-k, by rw [h1, hk, Int.cast_neg, neg_div]⟩

theorem eqFlow_inl_inl_of_adj_not_mem_bad (hd : 3 ≤ deg) (α : W × W → ℝ) {w₁ w₂ : W}
    (hadj : H.Adj w₁ w₂) (hw₁ : w₁ ∉ eqSubdivBadVerts f deg P_max hquot) :
    eqFlow f deg P_max hquot hd α (Sum.inl w₁, Sum.inl w₂) = α (w₁, w₂) := by
  classical
  have hsurv := (gadSubdivGraph_adj_inl_inl (fun _ ↦ le_rfl) w₁ w₂).mp
    ((eqGraph_adj_inl_inl_of_not_mem_bad f deg P_max hquot hw₁).mp hadj)
  dsimp only [eqFlow, eqLift]; split_ifs; rfl

theorem eqFlow_inl_inl_of_not_mem_bad (hd : 3 ≤ deg) {α : W × W → ℝ}
    (hzero : ∀ a b, ¬ H.Adj a b → α (a, b) = 0) {w₁ w₂ : W}
    (hw₁ : w₁ ∉ eqSubdivBadVerts f deg P_max hquot) :
    eqFlow f deg P_max hquot hd α (Sum.inl w₁, Sum.inl w₂) = α (w₁, w₂) := by
  by_cases hadj : H.Adj w₁ w₂
  · exact eqFlow_inl_inl_of_adj_not_mem_bad f deg P_max hquot hd α hadj hw₁
  · rw [eqFlow_eq_zero_of_not_adj f deg P_max hquot hd α
      (mt (eqGraph_adj_inl_inl_of_not_mem_bad f deg P_max hquot hw₁).mpr hadj), hzero _ _ hadj]

/-! ### Bipartite 2-Coloring `eqBicol`, Proper Edge Coloring `eqEdgeColor`, Potential `eqPotential`
-/

/-- Proper 2-coloring extension across `eqGraph`. -/
noncomputable def eqBicol (col : W → Bool) : EqVert f deg P_max hquot → Bool :=
  gadSubdivColor (d := deg) (eqU f deg P_max hquot) (fun _ ↦ 1) col

theorem eqBicol_ne_of_adj {col : W → Bool} (hcol : ∀ u v, H.Adj u v → col u ≠ col v)
    {x y : EqVert f deg P_max hquot} (hxy : (eqGraph f deg P_max hquot).Adj x y) :
    eqBicol f deg P_max hquot col x ≠ eqBicol f deg P_max hquot col y :=
  gadSubdivBipartite (eqU_adj_eqV f deg P_max hquot) (fun _ ↦ le_rfl) hcol hxy

theorem isBipartiteGraph_eqGraph (hbip : IsBipartiteGraph H) :
    IsBipartiteGraph (eqGraph f deg P_max hquot) := by
  obtain ⟨col, hcol⟩ := (isBipartiteGraph_iff H).mp hbip
  exact (isBipartiteGraph_iff _).mpr
    ⟨eqBicol f deg P_max hquot col, fun _ _ h ↦ eqBicol_ne_of_adj f deg P_max hquot hcol h⟩

/-- Proper `deg`-edge-coloring extension across `eqGraph`. -/
noncomputable def eqEdgeColor (col : H.EdgeLabeling (Fin deg)) :
    (eqGraph f deg P_max hquot).EdgeLabeling (Fin deg) :=
  gadSubdivEdgeColor (d := deg) (eqU_adj_eqV f deg P_max hquot) (fun _ ↦ le_rfl) col

theorem isProperEdgeColoring_eqEdgeColor {col : H.EdgeLabeling (Fin deg)}
    (hcol : H.IsProperEdgeColoring col) :
    (eqGraph f deg P_max hquot).IsProperEdgeColoring (eqEdgeColor f deg P_max hquot col) :=
  isProperEdgeColoring_gadSubdivEdgeColor (d := deg) (eqU_adj_eqV f deg P_max hquot)
    (eqEdge_injective f deg P_max hquot) (fun _ ↦ le_rfl) hcol

theorem eqEdgeColor_get_inl_inl_of_not_mem_bad (col : H.EdgeLabeling (Fin deg))
    {w₁ w₂ : W} (hadj : (eqGraph f deg P_max hquot).Adj (Sum.inl w₁) (Sum.inl w₂)) :
    (eqEdgeColor f deg P_max hquot col).get (Sum.inl w₁) (Sum.inl w₂) hadj =
      col.get w₁ w₂ ((gadSubdivGraph_adj_inl_inl (fun _ ↦ le_rfl) w₁ w₂).mp hadj).1 :=
  gadSubdivEdgeColor_get_inl_inl (eqU_adj_eqV f deg P_max hquot) (fun _ ↦ le_rfl) col hadj

/-- Linear potential extension across `eqGraph` interpolating linearly along each `Gad(1)` gadget.
-/
noncomputable def eqPotential (h : W → ℝ) : EqVert f deg P_max hquot → ℝ :=
  gadSubdivPotential (d := deg) (eqU f deg P_max hquot) (eqV f deg P_max hquot) (fun _ ↦ 1) h

@[simp] lemma eqPotential_inl (h : W → ℝ) (a : W) :
    eqPotential f deg P_max hquot h (Sum.inl a) = h a :=
  gadSubdivPotential_inl (eqU f deg P_max hquot) (eqV f deg P_max hquot) (fun _ ↦ 1) h a

theorem eqPotential_mem_Icc {h : W → ℝ} {lo hi : ℝ} (hh : ∀ a, h a ∈ Set.Icc lo hi)
    (x : EqVert f deg P_max hquot) : eqPotential f deg P_max hquot h x ∈ Set.Icc lo hi :=
  gadSubdivPotential_mem_Icc (eqU f deg P_max hquot) (eqV f deg P_max hquot) (fun _ ↦ 1) hh x

theorem abs_eqPotential_le {h : W → ℝ} {B : ℝ} (hh : ∀ a, |h a| ≤ B)
    (x : EqVert f deg P_max hquot) : |eqPotential f deg P_max hquot h x| ≤ B :=
  abs_gadSubdivPotential_le (eqU f deg P_max hquot) (eqV f deg P_max hquot) (fun _ ↦ 1) hh x

theorem abs_eqPotential_sub_le {h : W → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hlip : ∀ a b, H.Adj a b → |h b - h a| ≤ M) {x y : EqVert f deg P_max hquot}
    (hadj : (eqGraph f deg P_max hquot).Adj x y) :
    |eqPotential f deg P_max hquot h y - eqPotential f deg P_max hquot h x| ≤ M := by
  have hgad : ∀ r : EqIdx f deg P_max hquot,
      |h (eqV f deg P_max hquot r) - h (eqU f deg P_max hquot r)| /
        (2 * ((fun _ : EqIdx f deg P_max hquot ↦ (1 : ℕ)) r : ℝ) + 3) ≤ M := fun r ↦ by
    have h1 := hlip _ _ (eqU_adj_eqV f deg P_max hquot r)
    norm_num; linarith
  simpa [eqPotential] using abs_gadSubdivPotential_sub_le (d := deg) (fun _ ↦ le_rfl) h
    (C_surv := M) (C_gad := M) (fun a b hab _ ↦ hlip a b hab) hgad hadj

end GeneralLifts

section EvenDegreeLifts

variable {W V : Type*} [Fintype W] {H : SimpleGraph W} {G : SimpleGraph V}
variable (f : H →g G) (d P_max : ℕ)
variable (hquot : ∀ e : G.edgeSet,
  (P_max - (edgePreimage f e).card) / (2 * d) ^ 2 ≤ (edgePreimage f e).card)

/-! ### Balanced Orientation Lift `eqBalancedOrient` -/

/-- Balanced orientation extension across `eqGraph` of even degree `2 * d`. -/
noncomputable def eqBalancedOrient (β : W × W → ℝ) :
    EqVert f (2 * d) P_max hquot × EqVert f (2 * d) P_max hquot → ℝ :=
  gadSubdivBalancedOrient (d := d) H (eqU f (2 * d) P_max hquot) (eqV f (2 * d) P_max hquot) β

theorem isBalancedOrientation_eqBalancedOrient [Finite V] (hd : 2 ≤ d)
    {β : W × W → ℝ} (hβ : H.IsBalancedOrientation β) :
    (eqGraph f (2 * d) P_max hquot).IsBalancedOrientation
      (eqBalancedOrient f d P_max hquot β) := by
  classical
  have := Fintype.ofFinite V
  have hβ' := (SimpleGraph.isBalancedOrientation_iff_locallyFinite H β).mp hβ
  rw [SimpleGraph.isBalancedOrientation_iff_locallyFinite]
  refine ⟨fun x y ↦ gadSubdivBalancedOrient_antisymm H _ _ β (fun u v _ ↦ hβ'.1 u v) x y,
    fun x y hxy ↦ ?_, fun x ↦ ?_⟩
  · have hmem := gadSubdivBalancedOrient_mem_pm_one H _ _ (eqU_adj_eqV f (2 * d) P_max hquot)
      (fun _ ↦ le_rfl) (fun u v huv ↦ by simpa using hβ'.2.1 u v huv) hxy
    simpa [eqBalancedOrient] using hmem
  · rw [← finiteVertexSum_eq_sum_neighborFinset]
    rcases x with a | ⟨r, z⟩
    · rw [eqBalancedOrient, gadSubdivBalancedOrient_inl_sum H _ _
        (eqU_adj_eqV f (2 * d) P_max hquot) (eqEdge_injective f (2 * d) P_max hquot)
        (fun _ ↦ le_rfl) β (fun u v _ ↦ hβ'.1 u v) a,
        finiteVertexSum_eq_sum_neighborFinset, hβ'.2.2 a]
    · exact gadSubdivBalancedOrient_inr_sum hd H _ _
        (eqU_adj_eqV f (2 * d) P_max hquot) (fun _ ↦ le_rfl) β r z

theorem eqBalancedOrient_eq_zero_of_not_adj (β : W × W → ℝ)
    {x y : EqVert f (2 * d) P_max hquot}
    (hnot : ¬ (eqGraph f (2 * d) P_max hquot).Adj x y) :
    eqBalancedOrient f d P_max hquot β (x, y) = 0 :=
  gadSubdivBalancedOrient_eq_zero_of_not_adj H _ _ (fun _ ↦ le_rfl) β hnot

theorem eqBalancedOrient_inl_inl_of_adj_not_mem_bad (β : W × W → ℝ)
    {w₁ w₂ : W} (hadj : H.Adj w₁ w₂)
    (hw₁ : w₁ ∉ eqSubdivBadVerts f (2 * d) P_max hquot) :
    eqBalancedOrient f d P_max hquot β (Sum.inl w₁, Sum.inl w₂) = β (w₁, w₂) :=
  gadSubdivBalancedOrient_inl_inl d H _ _ (fun _ ↦ 1) β
    ((gadSubdivGraph_adj_inl_inl (fun _ ↦ le_rfl) w₁ w₂).mp
      ((eqGraph_adj_inl_inl_of_not_mem_bad f (2 * d) P_max hquot hw₁).mp hadj))

/-! ### Schreier `d`-Label Flow Lift `eqSchreierFlow` -/

/-- Unique active Schreier label on subdivided edge `r`. -/
noncomputable def eqSchreierLbl (α : Fin d → W × W → ℝ)
    (hα_disj : ∀ u v, H.Adj u v → ∃! c : Fin d, α c (u, v) ≠ 0)
    (r : EqIdx f (2 * d) P_max hquot) : Fin d :=
  Classical.choose (hα_disj _ _ (eqU_adj_eqV f (2 * d) P_max hquot r))

/-- Sign (`±1`) of the active Schreier label along `(eqU r, eqV r)`. -/
noncomputable def eqSchreierSgn (α : Fin d → W × W → ℝ)
    (hα_disj : ∀ u v, H.Adj u v → ∃! c : Fin d, α c (u, v) ≠ 0)
    (r : EqIdx f (2 * d) P_max hquot) : ℝ :=
  α (eqSchreierLbl f d P_max hquot α hα_disj r)
    (eqU f (2 * d) P_max hquot r, eqV f (2 * d) P_max hquot r)

private lemma eqSchreierSgn_pm (α : Fin d → W × W → ℝ)
    (hα_mem : ∀ c u v, α c (u, v) ∈ ({-1, 0, 1} : Set ℝ))
    (hα_disj : ∀ u v, H.Adj u v → ∃! c : Fin d, α c (u, v) ≠ 0)
    (r : EqIdx f (2 * d) P_max hquot) :
    eqSchreierSgn f d P_max hquot α hα_disj r = 1 ∨
    eqSchreierSgn f d P_max hquot α hα_disj r = -1 := by
  have hne : eqSchreierSgn f d P_max hquot α hα_disj r ≠ 0 :=
    (Classical.choose_spec (hα_disj _ _ (eqU_adj_eqV f (2 * d) P_max hquot r))).1
  have hm := hα_mem (eqSchreierLbl f d P_max hquot α hα_disj r)
    (eqU f (2 * d) P_max hquot r) (eqV f (2 * d) P_max hquot r)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
  rcases hm with h | h | h
  exacts [Or.inr h, absurd h hne, Or.inl h]

private lemma eqSchreier_edge_eq (α : Fin d → W × W → ℝ)
    (hα_disj : ∀ u v, H.Adj u v → ∃! c : Fin d, α c (u, v) ≠ 0)
    (r : EqIdx f (2 * d) P_max hquot) (c : Fin d) :
    α c (eqU f (2 * d) P_max hquot r, eqV f (2 * d) P_max hquot r) =
      if c = eqSchreierLbl f d P_max hquot α hα_disj r then
        eqSchreierSgn f d P_max hquot α hα_disj r else 0 := by
  by_cases hc : c = eqSchreierLbl f d P_max hquot α hα_disj r
  · subst hc; simp [eqSchreierSgn]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc]
    by_contra hne
    exact hc ((Classical.choose_spec (hα_disj _ _ (eqU_adj_eqV f (2 * d) P_max hquot r))).2 c hne)

/-- Schreier `d`-label flow extension across `eqGraph` of even degree `2 * d`. -/
noncomputable def eqSchreierFlow (α : Fin d → W × W → ℝ)
    (hα_disj : ∀ u v, H.Adj u v → ∃! c : Fin d, α c (u, v) ≠ 0) (c : Fin d) :
    EqVert f (2 * d) P_max hquot × EqVert f (2 * d) P_max hquot → ℝ :=
  eqLift f (2 * d) P_max hquot (α c) fun r z₁ z₂ ↦
    eqSchreierSgn f d P_max hquot α hα_disj r *
      gadSchreierFlow d 1 (eqSchreierLbl f d P_max hquot α hα_disj r) c z₁ z₂

theorem eqSchreierFlow_antisymm {α : Fin d → W × W → ℝ}
    (hα_anti : ∀ c u v, H.Adj u v → α c (v, u) = -α c (u, v))
    (hα_disj : ∀ u v, H.Adj u v → ∃! c : Fin d, α c (u, v) ≠ 0)
    (c : Fin d) (x y : EqVert f (2 * d) P_max hquot) :
    eqSchreierFlow f d P_max hquot α hα_disj c (y, x) =
      -eqSchreierFlow f d P_max hquot α hα_disj c (x, y) :=
  eqLift_antisymm f (2 * d) P_max hquot (α c) _ (hα_anti c)
    (fun _ z₁ z₂ ↦ by rw [gadSchreierFlow_antisymm]; ring) x y

theorem eqSchreierFlow_eq_zero_of_not_adj (α : Fin d → W × W → ℝ)
    (hα_disj : ∀ u v, H.Adj u v → ∃! c : Fin d, α c (u, v) ≠ 0)
    (c : Fin d) {x y : EqVert f (2 * d) P_max hquot}
    (hnot : ¬ (eqGraph f (2 * d) P_max hquot).Adj x y) :
    eqSchreierFlow f d P_max hquot α hα_disj c (x, y) = 0 :=
  eqLift_eq_zero_of_not_adj f (2 * d) P_max hquot (α c) _
    (fun _ _ _ h ↦ by rw [gadSchreierFlow_eq_zero_of_not_adj le_rfl _ c h, mul_zero]) hnot

theorem eqSchreierFlow_mem {α : Fin d → W × W → ℝ}
    (hα_mem : ∀ c u v, α c (u, v) ∈ ({-1, 0, 1} : Set ℝ))
    (hα_disj : ∀ u v, H.Adj u v → ∃! c : Fin d, α c (u, v) ≠ 0)
    (c : Fin d) (x y : EqVert f (2 * d) P_max hquot) :
    eqSchreierFlow f d P_max hquot α hα_disj c (x, y) ∈ ({-1, 0, 1} : Set ℝ) := by
  classical
  have hneg : ∀ t : ℝ, t ∈ ({-1, 0, 1} : Set ℝ) → -t ∈ ({-1, 0, 1} : Set ℝ) := fun t ht ↦ by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht ⊢
    rcases ht with rfl | rfl | rfl <;> simp
  rcases x with a | ⟨r₁, z₁⟩ <;> rcases y with b | ⟨r₂, z₂⟩ <;> dsimp only [eqSchreierFlow, eqLift]
  · split_ifs; exacts [hα_mem c a b, by simp]
  · split_ifs; exacts [hα_mem c _ _, hneg _ (hα_mem c _ _), by simp]
  · split_ifs; exacts [hneg _ (hα_mem c _ _), hα_mem c _ _, by simp]
  · split_ifs with h
    · subst h
      have h1 := eqSchreierSgn_pm f d P_max hquot α hα_mem hα_disj r₁
      have h2 := gadSchreierFlow_mem_neg_one_zero_one d 1
        (eqSchreierLbl f d P_max hquot α hα_disj r₁) c z₁ z₂
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h2 ⊢
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> simp [h1, h2]
    · simp

theorem eqSchreierFlow_disj {α : Fin d → W × W → ℝ}
    (hα_mem : ∀ c u v, α c (u, v) ∈ ({-1, 0, 1} : Set ℝ))
    (hα_disj : ∀ u v, H.Adj u v → ∃! c : Fin d, α c (u, v) ≠ 0)
    {x y : EqVert f (2 * d) P_max hquot} (hxy : (eqGraph f (2 * d) P_max hquot).Adj x y) :
    ∃! c : Fin d, eqSchreierFlow f d P_max hquot α hα_disj c (x, y) ≠ 0 := by
  classical
  rcases x with a | ⟨r₁, z₁⟩ <;> rcases y with b | ⟨r₂, z₂⟩
  · rw [gadSubdivGraph_adj_inl_inl] at hxy
    have hval : ∀ c, eqSchreierFlow f d P_max hquot α hα_disj c (Sum.inl a, Sum.inl b) =
        α c (a, b) := fun c ↦ by dsimp only [eqSchreierFlow, eqLift]; split_ifs; rfl
    simp_rw [hval]; exact hα_disj a b hxy.1
  · have hpm := eqSchreierSgn_pm f d P_max hquot α hα_mem hα_disj r₂
    have hsne : eqSchreierSgn f d P_max hquot α hα_disj r₂ ≠ 0 := by
      rcases hpm with h | h <;> rw [h] <;> norm_num
    refine ⟨eqSchreierLbl f d P_max hquot α hα_disj r₂, ?_, fun c hc ↦ by_contra fun hne ↦ hc ?_⟩
    · rcases (gadSubdivGraph_adj_inl_inr (fun _ ↦ le_rfl) a r₂ z₂).mp hxy with ⟨rfl, rfl⟩ | ⟨rfl,
      rfl⟩
      · dsimp only [eqSchreierFlow, eqLift]
        simp only [and_self, ↓reduceIte, eqSchreier_edge_eq f d P_max hquot α hα_disj r₂]
        exact hsne
      · have hu := (eqU_adj_eqV f (2 * d) P_max hquot r₂).ne.symm
        dsimp only [eqSchreierFlow, eqLift]
        simp only [hu, false_and, ↓reduceIte, and_self,
          eqSchreier_edge_eq f d P_max hquot α hα_disj r₂]
        exact neg_ne_zero.mpr hsne
    · dsimp only [eqSchreierFlow, eqLift]
      rw [eqSchreier_edge_eq f d P_max hquot α hα_disj r₂ c,
        ite_eq_right_iff.mpr fun h ↦ absurd h hne]; split_ifs <;> simp
  · have hpm := eqSchreierSgn_pm f d P_max hquot α hα_mem hα_disj r₁
    have hsne : eqSchreierSgn f d P_max hquot α hα_disj r₁ ≠ 0 := by
      rcases hpm with h | h <;> rw [h] <;> norm_num
    refine ⟨eqSchreierLbl f d P_max hquot α hα_disj r₁, ?_, fun c hc ↦ by_contra fun hne ↦ hc ?_⟩
    · rcases (gadSubdivGraph_adj_inr_inl (fun _ ↦ le_rfl) r₁ z₁ b).mp hxy with ⟨rfl, rfl⟩ | ⟨rfl,
      rfl⟩
      · dsimp only [eqSchreierFlow, eqLift]
        simp only [and_self, ↓reduceIte, eqSchreier_edge_eq f d P_max hquot α hα_disj r₁]
        exact neg_ne_zero.mpr hsne
      · have hu := (eqU_adj_eqV f (2 * d) P_max hquot r₁).ne.symm
        dsimp only [eqSchreierFlow, eqLift]
        simp only [hu, false_and, ↓reduceIte, and_self,
          eqSchreier_edge_eq f d P_max hquot α hα_disj r₁]
        exact hsne
    · dsimp only [eqSchreierFlow, eqLift]
      rw [eqSchreier_edge_eq f d P_max hquot α hα_disj r₁ c,
        ite_eq_right_iff.mpr fun h ↦ absurd h hne]; split_ifs <;> simp
  · rcases (gadSubdivGraph_adj_inr_inr (fun _ ↦ le_rfl) r₁ r₂ z₁ z₂).mp hxy with ⟨rfl, hz⟩
    dsimp only at hz
    have hpm := eqSchreierSgn_pm f d P_max hquot α hα_mem hα_disj r₁
    have hsne : eqSchreierSgn f d P_max hquot α hα_disj r₁ ≠ 0 := by
      rcases hpm with h | h <;> rw [h] <;> norm_num
    have hval : ∀ c, eqSchreierFlow f d P_max hquot α hα_disj c
        (Sum.inr ⟨r₁, z₁⟩, Sum.inr ⟨r₁, z₂⟩) ≠ 0 ↔
        gadSchreierFlow d 1 (eqSchreierLbl f d P_max hquot α hα_disj r₁) c z₁ z₂ ≠ 0 :=
      fun c ↦ by
        dsimp only [eqSchreierFlow, eqLift]; simp only [↓reduceIte, mul_ne_zero_iff]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨hsne, h⟩⟩
    simp_rw [hval]; exact gadSchreierFlow_existsUnique_ne_zero le_rfl _ hz

theorem eqSchreierFlow_unique_val (hd : 2 ≤ d) {α : Fin d → W × W → ℝ}
    (hα_anti : ∀ c u v, H.Adj u v → α c (v, u) = -α c (u, v))
    (hα_mem : ∀ c u v, α c (u, v) ∈ ({-1, 0, 1} : Set ℝ))
    (hα_disj : ∀ u v, H.Adj u v → ∃! c : Fin d, α c (u, v) ≠ 0)
    (huniq_H : ∀ (c : Fin d) (a : W) (v : ℝ), v = 1 ∨ v = -1 →
      ∃! b : W, H.Adj a b ∧ α c (a, b) = v)
    (c : Fin d) (x : EqVert f (2 * d) P_max hquot) (v : ℝ) (hv : v = 1 ∨ v = -1) :
    ∃! y : EqVert f (2 * d) P_max hquot,
      (eqGraph f (2 * d) P_max hquot).Adj x y ∧
      eqSchreierFlow f d P_max hquot α hα_disj c (x, y) = v := by
  classical
  rcases x with a | ⟨r, z⟩
  · let φ := gadSubdivNeighborEquiv (d := 2 * d) H (eqU f (2 * d) P_max hquot)
      (eqV f (2 * d) P_max hquot) (eqU_adj_eqV f (2 * d) P_max hquot)
      (eqEdge_injective f (2 * d) P_max hquot) (fun _ ↦ le_rfl) a
    obtain ⟨b₀, ⟨hb₀, hα₀⟩, hub₀⟩ := huniq_H c a v hv
    refine ⟨(φ ⟨b₀, hb₀⟩).1, ⟨(φ ⟨b₀, hb₀⟩).2,
      (eqLift_inl_edge_val f (2 * d) P_max hquot (α c) _ (hα_anti c) a ⟨b₀, hb₀⟩).trans hα₀⟩,
      fun y ⟨hy, hfy⟩ ↦ ?_⟩
    let nb := φ.symm ⟨y, hy⟩
    have hny : (φ nb).1 = y := congrArg Subtype.val (φ.apply_symm_apply ⟨y, hy⟩)
    have hval := eqLift_inl_edge_val f (2 * d) P_max hquot (α c)
      (fun r z₁ z₂ ↦ eqSchreierSgn f d P_max hquot α hα_disj r *
        gadSchreierFlow d 1 (eqSchreierLbl f d P_max hquot α hα_disj r) c z₁ z₂) (hα_anti c) a nb
    change eqSchreierFlow f d P_max hquot α hα_disj c (Sum.inl a, (φ nb).1) = α c (a, nb.1) at hval
    rw [← hny, hval] at hfy
    exact hny.symm.trans (congrArg (fun z : H.neighborSet a ↦ (φ z).1)
      (Subtype.ext (hub₀ nb.1 ⟨nb.2, hfy⟩)))
  · let lbl := eqSchreierLbl f d P_max hquot α hα_disj r
    let sgn := eqSchreierSgn f d P_max hquot α hα_disj r
    have hsgn_pm : sgn = 1 ∨ sgn = -1 := eqSchreierSgn_pm f d P_max hquot α hα_mem hα_disj r
    have hedge : ∀ c', α c' (eqU f (2 * d) P_max hquot r, eqV f (2 * d) P_max hquot r) =
        if c' = lbl then sgn else 0 := eqSchreier_edge_eq f d P_max hquot α hα_disj r
    have hmul_inv : ∀ z', (sgn * gadSchreierFlow d 1 lbl c z z' = v ↔
        gadSchreierFlow d 1 lbl c z z' = sgn * v) := fun z' ↦ by
      rcases hsgn_pm with hs | hs <;> rw [hs] <;> constructor <;> intro h <;> linarith
    have hsv_pm : sgn * v = 1 ∨ sgn * v = -1 := by
      rcases hsgn_pm with hs | hs <;> rcases hv with hv' | hv' <;> simp [hs, hv']
    have h_inr : (∀ a', (eqGraph f (2 * d) P_max hquot).Adj (Sum.inr ⟨r, z⟩) (Sum.inl a') →
          eqSchreierFlow f d P_max hquot α hα_disj c (Sum.inr ⟨r, z⟩, Sum.inl a') ≠ v) →
        (∃! z₀ : GadVert (2 * d) 1,
          (gadGraph (2 * d) 1 le_rfl).Adj z z₀ ∧ gadSchreierFlow d 1 lbl c z z₀ = sgn * v) →
        ∃! y : EqVert f (2 * d) P_max hquot,
          (eqGraph f (2 * d) P_max hquot).Adj (Sum.inr ⟨r, z⟩) y ∧
          eqSchreierFlow f d P_max hquot α hα_disj c (Sum.inr ⟨r, z⟩, y) = v := by
      intro hno_inl ⟨z₀, ⟨hz₀, hfz₀⟩, huz₀⟩
      refine ⟨Sum.inr ⟨r, z₀⟩, ⟨by simp [hz₀], by
        dsimp only [eqSchreierFlow, eqLift]; simp only [↓reduceIte]
        exact (hmul_inv z₀).mpr hfz₀⟩, fun y ⟨hy, hfy⟩ ↦ ?_⟩
      rcases y with a' | ⟨r', z'⟩
      · exact absurd hfy (hno_inl a' hy)
      · rcases (gadSubdivGraph_adj_inr_inr (fun _ ↦ le_rfl) r r' z z').mp hy with ⟨rfl, hgz⟩
        dsimp only at hgz
        dsimp only [eqSchreierFlow, eqLift] at hfy; simp only [↓reduceIte] at hfy
        exact congrArg (fun q : GadVert (2 * d) 1 ↦
          (Sum.inr ⟨r, q⟩ : EqVert f (2 * d) P_max hquot)) (huz₀ z' ⟨hgz, (hmul_inv z').mp hfy⟩)
    induction z using gadVert_cases with
    | hL =>
      by_cases hc : c = lbl
      · subst hc; by_cases hsv : sgn * v = 1
        · refine h_inr (fun a' hy hfy ↦ ?_) (hsv ▸ gadSchreierFlow_left_out_unique le_rfl lbl lbl)
          rcases (gadSubdivGraph_adj_inr_inl (fun _ ↦ le_rfl) r _ a').mp hy with
            ⟨rfl, _⟩ | ⟨_, hbad⟩
          · dsimp only [eqSchreierFlow, eqLift] at hfy
            simp only [and_self, ↓reduceIte, hedge lbl] at hfy
            rcases hsgn_pm with hs | hs <;> rcases hv with hv' | hv' <;>
              rw [hs, hv'] at hfy hsv <;> linarith
          · exact gadLeft_ne_gadRight (2 * d) 1 hbad
        · have hsv_neg : sgn * v = -1 := hsv_pm.resolve_left hsv
          refine ⟨Sum.inl (eqU f (2 * d) P_max hquot r), ⟨by simp, by
            dsimp only [eqSchreierFlow, eqLift]
            simp only [and_self, ↓reduceIte, hedge lbl]
            rcases hsgn_pm with hs | hs <;> rcases hv with hv' | hv' <;>
              rw [hs, hv'] at hsv_neg ⊢ <;> linarith⟩, fun y ⟨hy, hfy⟩ ↦ ?_⟩
          rcases y with a' | ⟨r', z'⟩
          · rcases (gadSubdivGraph_adj_inr_inl (fun _ ↦ le_rfl) r _ a').mp hy with
              ⟨rfl, _⟩ | ⟨_, hbad⟩
            exacts [rfl, absurd hbad (gadLeft_ne_gadRight (2 * d) 1)]
          · exfalso
            rcases (gadSubdivGraph_adj_inr_inr (fun _ ↦ le_rfl) r r' _ z').mp hy with ⟨rfl, _⟩
            dsimp only [eqSchreierFlow, eqLift] at hfy; simp only [↓reduceIte] at hfy
            exact gadSchreierFlow_left_in_eq_zero le_rfl lbl z'
              (((hmul_inv z').mp hfy).trans hsv_neg)
      · refine h_inr (fun a' _ hfy ↦ ?_) ?_
        · dsimp only [eqSchreierFlow, eqLift] at hfy
          rw [hedge c, ite_eq_right_iff.mpr fun h ↦ absurd h hc] at hfy
          split_ifs at hfy <;> rcases hv with rfl | rfl <;> norm_num at hfy
        · rcases hsv_pm with h | h <;> rw [h]
          exacts [gadSchreierFlow_left_out_unique le_rfl lbl c,
            gadSchreierFlow_left_in_unique le_rfl hc]
    | hR =>
      by_cases hc : c = lbl
      · subst hc; by_cases hsv : sgn * v = -1
        · refine h_inr (fun a' hy hfy ↦ ?_) (hsv ▸ gadSchreierFlow_right_in_unique le_rfl lbl lbl)
          rcases (gadSubdivGraph_adj_inr_inl (fun _ ↦ le_rfl) r _ a').mp hy with
            ⟨_, hbad⟩ | ⟨rfl, _⟩
          · exact gadRight_ne_gadLeft (2 * d) 1 hbad
          · dsimp only [eqSchreierFlow, eqLift] at hfy
            simp only [gadRight_ne_gadLeft (2 * d) 1, and_false, and_self, ↓reduceIte,
              hedge lbl] at hfy
            rcases hsgn_pm with hs | hs <;> rcases hv with hv' | hv' <;>
              rw [hs, hv'] at hfy hsv <;> linarith
        · have hsv_pos : sgn * v = 1 := hsv_pm.resolve_right hsv
          refine ⟨Sum.inl (eqV f (2 * d) P_max hquot r), ⟨by simp, by
            dsimp only [eqSchreierFlow, eqLift]
            simp only [gadRight_ne_gadLeft (2 * d) 1, and_false, and_self, ↓reduceIte, hedge lbl]
            rcases hsgn_pm with hs | hs <;> rcases hv with hv' | hv' <;>
              rw [hs, hv'] at hsv_pos ⊢ <;> linarith⟩, fun y ⟨hy, hfy⟩ ↦ ?_⟩
          rcases y with a' | ⟨r', z'⟩
          · rcases (gadSubdivGraph_adj_inr_inl (fun _ ↦ le_rfl) r _ a').mp hy with
              ⟨_, hbad⟩ | ⟨rfl, _⟩
            exacts [absurd hbad (gadRight_ne_gadLeft (2 * d) 1), rfl]
          · exfalso
            rcases (gadSubdivGraph_adj_inr_inr (fun _ ↦ le_rfl) r r' _ z').mp hy with ⟨rfl, _⟩
            dsimp only [eqSchreierFlow, eqLift] at hfy; simp only [↓reduceIte] at hfy
            exact gadSchreierFlow_right_out_eq_zero le_rfl lbl z'
              (((hmul_inv z').mp hfy).trans hsv_pos)
      · refine h_inr (fun a' _ hfy ↦ ?_) ?_
        · dsimp only [eqSchreierFlow, eqLift] at hfy
          rw [hedge c, ite_eq_right_iff.mpr fun h ↦ absurd h hc] at hfy
          split_ifs at hfy <;> rcases hv with rfl | rfl <;> norm_num at hfy
        · rcases hsv_pm with h | h <;> rw [h]
          exacts [gadSchreierFlow_right_out_unique le_rfl hc,
            gadSchreierFlow_right_in_unique le_rfl lbl c]
    | hM l j =>
      refine h_inr (fun a' hy _ ↦ ?_) ?_
      · rcases (gadSubdivGraph_adj_inr_inl (fun _ ↦ le_rfl) r _ a').mp hy with ⟨_, h⟩ | ⟨_, h⟩
        exacts [gadLayer_ne_gadLeft l j h, gadLayer_ne_gadRight l j h]
      · rcases hsv_pm with h | h <;> rw [h]
        exacts [gadSchreierFlow_layer_out_unique hd le_rfl lbl c l j,
          gadSchreierFlow_layer_in_unique hd le_rfl lbl c l j]

theorem isFiniteCirculation_eqSchreierFlow [Fintype G.edgeSet] (hd : 2 ≤ d)
    {α : Fin d → W × W → ℝ} (hα_circ : ∀ c, IsFiniteCirculation H (α c))
    (hα_disj : ∀ u v, H.Adj u v → ∃! c : Fin d, α c (u, v) ≠ 0) (c : Fin d) :
    IsFiniteCirculation (eqGraph f (2 * d) P_max hquot)
      (eqSchreierFlow f d P_max hquot α hα_disj c) := by
  have hα_anti : ∀ c' u v, H.Adj u v → α c' (v, u) = -α c' (u, v) :=
    fun c' ↦ (isFiniteCirculation_iff.mp (hα_circ c')).1
  refine isFiniteCirculation_iff.mpr
    ⟨fun x y _ ↦ eqSchreierFlow_antisymm f d P_max hquot hα_anti hα_disj c x y, fun x ↦ ?_⟩
  rcases x with a | ⟨r, z⟩
  · rw [eqSchreierFlow, eqLift_inl_sum f (2 * d) P_max hquot (α c) _ (hα_anti c) a,
      (isFiniteCirculation_iff.mp (hα_circ c)).2 a]
  · exact eqLift_inr_sum f (2 * d) P_max hquot (α c) _
      (fun _ _ _ h ↦ by rw [gadSchreierFlow_eq_zero_of_not_adj le_rfl _ c h, mul_zero])
      (fun r' z' ↦ by
        rw [← Finset.mul_sum, eqSchreier_edge_eq f d P_max hquot α hα_disj r' c]
        induction z' using gadVert_cases with
        | hL =>
          rw [gadSchreierFlow_left_sum le_rfl _ c, ite_eq_left_iff.mpr fun hc ↦ absurd rfl hc]
          split_ifs <;> ring
        | hR =>
          rw [gadSchreierFlow_right_sum le_rfl _ c,
            ite_eq_right_iff.mpr fun hc ↦ absurd hc (gadRight_ne_gadLeft (2 * d) 1),
            ite_eq_left_iff.mpr fun hc ↦ absurd rfl hc]
          split_ifs <;> ring
        | hM l j =>
          rw [gadSchreierFlow_layer_sum hd le_rfl _ c l j, mul_zero,
            ite_eq_right_iff.mpr fun hc ↦ absurd hc (gadLayer_ne_gadLeft l j),
            ite_eq_right_iff.mpr fun hc ↦ absurd hc (gadLayer_ne_gadRight l j)]) r z

theorem eqSchreierFlow_inl_inl_of_adj_not_mem_bad (α : Fin d → W × W → ℝ)
    (hα_disj : ∀ u v, H.Adj u v → ∃! c : Fin d, α c (u, v) ≠ 0)
    (c : Fin d) {w₁ w₂ : W} (hadj : H.Adj w₁ w₂)
    (hw₁ : w₁ ∉ eqSubdivBadVerts f (2 * d) P_max hquot) :
    eqSchreierFlow f d P_max hquot α hα_disj c (Sum.inl w₁, Sum.inl w₂) = α c (w₁, w₂) := by
  classical
  have hsurv := (gadSubdivGraph_adj_inl_inl (fun _ ↦ le_rfl) w₁ w₂).mp
    ((eqGraph_adj_inl_inl_of_not_mem_bad f (2 * d) P_max hquot hw₁).mp hadj)
  dsimp only [eqSchreierFlow, eqLift]; split_ifs; rfl

end EvenDegreeLifts

end Papers.arxiv_2512_17071
