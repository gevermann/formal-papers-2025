module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Emmanuel Pazmiño Pullas, Mark
   Siggers, "Reflexive Digraph Reconfiguration by Orientation Strings", arXiv:2501.01599,
   https://arxiv.org/abs/2501.01599. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_01599.CycleStepHelpers
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases

import Mathlib.Tactic.IntervalCases

/-!
# Section 2 Non-Refinability, Up/Down Reduction, and Monotone Refinement

This submodule proves:
- `lemma_2_4_mz_literal_refuted` (`auxDigraphPaper` counterexample),
- `lemma_2_4_mz_repaired` and `lemma_2_4_mz_terminal_scc` (`auxDigraphMZ` Maróti–Zádori theorem),
- `lemma_2_5_bls21_up_or_down` (`BLS21` Lemma 5.2),
- `lemma_2_6_refine_part1`, `lemma_2_6_refine_literal_part2_refuted`, and
  `lemma_2_6_refine_part2_repaired` (`\label{lem:refine}`, `main.tex:439-490`),
strictly inside `namespace Papers.arxiv_2501_01599`.
-/

@[expose] public section

namespace Papers.arxiv_2501_01599

open Finset Function Relation

/-! ### Lemma 2.4: Maróti–Zádori (2012, Lemma 2.10) & Literal Refutation -/

private lemma spliceFun_hom_iff {U V : Type*} {G : Digraph U} {H : Digraph V}
    (φ φ' : G.Hom H) (hadj : (homGraph G H).Adj φ φ') (T : Set U) :
    (∀ ⦃u v : U⦄, G.Adj u v →
      H.Adj (if Classical.propDecidable (u ∈ T) |>.decide then φ' u else φ u)
            (if Classical.propDecidable (v ∈ T) |>.decide then φ' v else φ v)) ↔
    (∀ ⦃u : neqSet φ φ'⦄ ⦃v : U⦄, u.1 ∈ T → G.Adj u.1 v → ¬ H.Adj (φ' u.1) (φ v) → v ∈ T) := by
  classical
  have hdec : ∀ (P : Prop) (a b : V),
      (if (Classical.propDecidable P).decide then a else b) = if P then a else b := by
    intro P a b
    by_cases hP : P <;> simp [hP]
  constructor
  · intro hhom u v huT huv hnadj
    by_contra hvT
    have hadj_uv := hhom huv
    rw [hdec, hdec] at hadj_uv
    simp only [huT, ↓reduceIte, hvT] at hadj_uv
    exact hnadj hadj_uv
  · intro hclosed u v huv
    rw [hdec, hdec]
    by_cases huT : u ∈ T <;> by_cases hvT : v ∈ T
    · simp only [huT, hvT, ↓reduceIte]; exact φ'.map_rel huv
    · simp only [huT, hvT, ↓reduceIte]
      by_cases hu_neq : φ u = φ' u
      · rw [← hu_neq]; exact φ.map_rel huv
      · by_contra hnadj
        exact hvT (hclosed (u := ⟨u, hu_neq⟩) huT huv hnadj)
    · simp only [huT, hvT, ↓reduceIte]; exact hadj huv
    · simp only [huT, hvT, ↓reduceIte]; exact φ.map_rel huv

/-- **Lemma 2.4 (`\label{MZ}`, repaired)**: For an arc `φ → φ'` in `homGraph G H`, the edge
`φ → φ'` is non-refinable (`IsNonRefinableEdge G H φ φ'`) if and only if the Maróti–Zádori
auxiliary digraph `auxDigraphMZ G H φ φ'` on `neqSet φ φ'` is strongly connected. -/
theorem lemma_2_4_mz_repaired {U V : Type*} {G : Digraph U} {H : Digraph V}
    {φ φ' : G.Hom H} (hadj : (homGraph G H).Adj φ φ') :
    IsNonRefinableEdge G H φ φ' ↔ (auxDigraphMZ G H φ φ').IsStronglyConnected := by
  classical
  constructor
  · intro hnonref u v
    by_contra hnreach
    let R : Set (neqSet φ φ') := {w | Relation.ReflTransGen (auxDigraphMZ G H φ φ').Adj u w}
    let T : Set U := Subtype.val '' R
    have hT_sub_neq : T ⊆ neqSet φ φ' := by
      rintro x ⟨w, _, rfl⟩; exact w.2
    have hT_ne : T.Nonempty := ⟨u.1, u, Relation.ReflTransGen.refl, rfl⟩
    have hT_neq : T ≠ neqSet φ φ' := by
      intro heq
      have hv_in : v.1 ∈ T := by rw [heq]; exact v.2
      rcases hv_in with ⟨w, hw, hweq⟩
      have hw_eq : w = v := Subtype.ext hweq
      rw [hw_eq] at hw
      exact hnreach hw
    have hT_ssub : T ⊂ neqSet φ φ' := ssubset_iff_subset_ne.mpr ⟨hT_sub_neq, hT_neq⟩
    have hT_hom : ∀ ⦃a b : U⦄, G.Adj a b →
        H.Adj (if Classical.propDecidable (a ∈ T) |>.decide then φ' a else φ a)
              (if Classical.propDecidable (b ∈ T) |>.decide then φ' b else φ b) := by
      refine (spliceFun_hom_iff φ φ' hadj T).mpr fun a b haT hab hnadj ↦ ?_
      rcases haT with ⟨w, hw, hwa⟩
      have hwa' : w = a := Subtype.ext hwa
      rw [hwa'] at hw
      have hb_neq : b ∈ neqSet φ φ' := by
        intro heq
        apply hnadj
        rw [heq]
        exact φ'.map_rel hab
      refine ⟨⟨b, hb_neq⟩, Relation.ReflTransGen.tail hw ⟨hab, hnadj⟩, rfl⟩
    exact hnonref.2 ⟨T, hT_ne, hT_ssub, hT_hom⟩
  · intro hsc
    refine ⟨hadj, ?_⟩
    rintro ⟨T, hT_ne, hT_ssub, hT_hom⟩
    have hclosed := (spliceFun_hom_iff φ φ' hadj T).mp hT_hom
    let S : Set (neqSet φ φ') := Subtype.val ⁻¹' T
    have hS_ne : S.Nonempty := by
      rcases hT_ne with ⟨u, hu⟩
      exact ⟨⟨u, hT_ssub.1 hu⟩, hu⟩
    have hS_nu : S ≠ Set.univ := by
      intro heq
      apply hT_ssub.2
      intro x hx
      have hxS : (⟨x, hx⟩ : neqSet φ φ') ∈ S := by rw [heq]; exact Set.mem_univ _
      exact hxS
    obtain ⟨u, huS, v, hvS, huv⟩ := hsc.exists_adj_mem_notMem hS_ne hS_nu
    exact hvS (hclosed huS huv.1 huv.2)

/-- **Lemma 2.4 (`\label{MZ}`, moreover)**: If `φ → φ'` in `homGraph G H` and `T` is a terminal
strong component (`Digraph.SCC.IsSink`) of `auxDigraphMZ G H φ φ'`, then
`spliceFun φ φ' (Subtype.val '' T.carrier)` is a homomorphism `φ_T : G.Hom H` forming a `2`-step
path `φ → φ_T → φ'` in `homGraph G H`. -/
theorem lemma_2_4_mz_terminal_scc {U V : Type*} {G : Digraph U} {H : Digraph V}
    {φ φ' : G.Hom H} (hadj : (homGraph G H).Adj φ φ')
    (T : (auxDigraphMZ G H φ φ').SCC) (hT : T.IsSink) :
    ∃ φT : G.Hom H,
      (∀ u : U, φT u = if Classical.propDecidable (u ∈ Subtype.val '' T.carrier) |>.decide
        then φ' u else φ u) ∧
      (homGraph G H).Adj φ φT ∧ (homGraph G H).Adj φT φ' := by
  classical
  let T' : Set U := Subtype.val '' T.carrier
  have hdec : ∀ (P : Prop) (a b : V),
      (if (Classical.propDecidable P).decide then a else b) = if P then a else b := by
    intro P a b
    by_cases hP : P <;> simp [hP]
  have hT_hom : ∀ ⦃u v : U⦄, G.Adj u v →
      H.Adj (if Classical.propDecidable (u ∈ T') |>.decide then φ' u else φ u)
            (if Classical.propDecidable (v ∈ T') |>.decide then φ' v else φ v) := by
    refine (spliceFun_hom_iff φ φ' hadj T').mpr fun u v huT huv hnadj ↦ ?_
    rcases huT with ⟨w, hw, hwu⟩
    have hwu' : w = u := Subtype.ext hwu
    rw [hwu'] at hw
    have hv_neq : v ∈ neqSet φ φ' := by
      intro heq
      apply hnadj
      rw [heq]
      exact φ'.map_rel huv
    have hv_mem := (Digraph.SCC.isSink_iff_forall_adj.mp hT) u hw ⟨v, hv_neq⟩ ⟨huv, hnadj⟩
    exact ⟨⟨v, hv_neq⟩, hv_mem, rfl⟩
  let φT : G.Hom H :=
    ⟨fun u ↦ if Classical.propDecidable (u ∈ T') |>.decide then φ' u else φ u,
      fun {u v} huv ↦ hT_hom huv⟩
  refine ⟨φT, fun _ ↦ rfl, fun {u v} huv ↦ ?_, fun {u v} huv ↦ ?_⟩
  · change H.Adj (φ u) (if Classical.propDecidable (v ∈ T') |>.decide then φ' v else φ v)
    rw [hdec]
    split_ifs with hv
    · exact hadj huv
    · exact φ.map_rel huv
  · change H.Adj (if Classical.propDecidable (u ∈ T') |>.decide then φ' u else φ u) (φ' v)
    rw [hdec]
    split_ifs with hu
    · exact φ'.map_rel huv
    · exact hadj huv

/-- Explicit counterexample refuting the literal statement of `Lemma 3.4` (`\label{MZ}`,
`main.tex:421-425`) for `auxDigraphPaper` on `V(G)`: on `G = reflexiveCycle 6 +++---`,
`H = reflexiveCycle 5 +++++`, `φ = (0,0,1,2,1,0)`, `φ' = (0,1,1,2,1,0)`, the arc `φ → φ'` is
non-refinable (`|neqSet φ φ'| = 1`), yet `auxDigraphPaper φ φ'` is NOT strongly connected
(`¬ (auxDigraphPaper φ φ').IsStronglyConnected` because vertex `3` only reaches `{3}` in
`auxDigraphPaper`, never reaching `0`). -/
theorem lemma_2_4_mz_literal_refuted :
    ∃ (G : Digraph (ZMod 6)) (H : Digraph (ZMod 5)) (φ φ' : G.Hom H),
      (homGraph G H).Adj φ φ' ∧
      IsNonRefinableEdge G H φ φ' ∧
      ¬ (auxDigraphPaper φ φ').IsStronglyConnected := by
  let x : ZMod 6 → OrientationSym := fun i ↦
    match i.val with
    | 0 | 1 | 2 => .fwd
    | _ => .bwd
  let y : ZMod 5 → OrientationSym := fun _ ↦ .fwd
  let G := reflexiveCycle 6 x
  let H := reflexiveCycle 5 y
  let f : ZMod 6 → ZMod 5 := fun i ↦
    match i.val with
    | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 1 | _ => 0
  let f' : ZMod 6 → ZMod 5 := fun i ↦
    match i.val with
    | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2 | 4 => 1 | _ => 0
  have hf_hom : ∀ ⦃u v : ZMod 6⦄, G.Adj u v → H.Adj (f u) (f v) := by
    intro u v huv; revert u v huv; decide
  have hf'_hom : ∀ ⦃u v : ZMod 6⦄, G.Adj u v → H.Adj (f' u) (f' v) := by
    intro u v huv; revert u v huv; decide
  let φ : G.Hom H := ⟨f, @hf_hom⟩
  let φ' : G.Hom H := ⟨f', @hf'_hom⟩
  have hadj : (homGraph G H).Adj φ φ' := by
    intro u v huv
    change H.Adj (f u) (f' v)
    revert u v huv; decide
  refine ⟨G, H, φ, φ', hadj, ⟨hadj, ?_⟩, ?_⟩
  · rintro ⟨T, hT_ne, hT_ssub, _⟩
    have hneq : neqSet φ φ' = {1} := by
      ext u
      rw [Set.mem_singleton_iff]
      change f u ≠ f' u ↔ u = 1
      have hdec : ∀ u : ZMod 6, f u ≠ f' u ↔ u = 1 := by decide
      exact hdec u
    rw [hneq] at hT_ssub
    rcases hT_ne with ⟨u, hu⟩
    have hu1 : u = 1 := hT_ssub.1 hu
    subst hu1
    apply hT_ssub.2
    intro v hv
    rw [hv]; exact hu
  · intro hsc
    have h30 : Relation.ReflTransGen (auxDigraphPaper φ φ').Adj 3 0 := hsc 3 0
    have hstep3 : ∀ b : ZMod 6, H.Adj (f 3) (f' b) → b = 3 := by
      intro b hb; revert b hb; decide
    have hclosed' : ∀ u v : ZMod 6,
        Relation.ReflTransGen (auxDigraphPaper φ φ').Adj u v → u = 3 → v = 3 := by
      intro u v huv hu3
      induction huv with
      | refl => exact hu3
      | @tail b c _ hbc ih =>
        rw [ih] at hbc
        exact hstep3 c hbc
    exact absurd (hclosed' 3 0 h30 rfl) (by decide)

/-! ### Lemma 2.5: Non-Refinable Edges are Up or Down Edges -/

private lemma hom_of_adj_zmod_steps {n : ℕ} (y : ZMod n → OrientationSym)
    {a b : ZMod n} (hab : (reflexiveCycle n y).Adj a b) :
    b = a ∨ b = a + 1 ∨ a = b + 1 :=
  reflexiveCycle_step_cases y (.inl hab)

private lemma auxMZ_no_up_to_down_of_adj_four {n : ℕ} (hn : 4 ≤ n) (y : ZMod n → OrientationSym)
    {a b : ZMod n}
    (h1 : (reflexiveCycle n y).Adj a (b + 1))
    (h2 : (reflexiveCycle n y).Adj (a + 1) b)
    (h3 : (reflexiveCycle n y).Adj a b)
    (h4 : ¬ (reflexiveCycle n y).Adj (a + 1) (b + 1)) : False := by
  have h1' := hom_of_adj_zmod_steps y h1
  have h2' := hom_of_adj_zmod_steps y h2
  have h3' := hom_of_adj_zmod_steps y h3
  have hne1 : ∀ z : ZMod n, z ≠ z + 1 := fun z ↦ zmod_ne_add_one (by omega) z
  have hne2 : ∀ z : ZMod n, z ≠ z + 2 := fun z ↦ zmod_ne_add_two (by omega) z
  have hne3 : ∀ z : ZMod n, z ≠ z + 3 := by
    intro z h
    have h30 : ((3 : ℕ) : ZMod n) = 0 := by
      have : z + ((3 : ℕ) : ZMod n) = z + 0 := by
        calc z + ((3 : ℕ) : ZMod n) = z + 3 := by norm_num
          _ = z := h.symm
          _ = z + 0 := by ring
      exact add_left_cancel this
    have hv := congrArg ZMod.val h30
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hv
    omega
  rcases h1' with hba | hba | hba
  · rw [← hba] at h2'
    rcases h2' with h2a | h2a | h2a
    · exact hne2 b (by
        calc b = b + 1 + 1 := h2a
          _ = b + 2 := by ring)
    · exact hne3 b (by
        calc b = b + 1 + 1 + 1 := h2a
          _ = b + 3 := by ring)
    · exact hne1 (b + 1) (by
        have h' : b + 1 = (b + 1) + 1 := by
          calc b + 1 = b + 1 + 1 := h2a.symm
            _ = (b + 1) + 1 := rfl
        exact h')
  · have haeq : a = b := add_right_cancel hba.symm
    subst haeq
    exact h4 (reflexiveCycle_isReflexive n y _)
  · have h_eq : a = b + 2 := by rw [hba]; ring
    rw [h_eq] at h3'
    rcases h3' with h3a | h3a | h3a
    · exact hne2 b h3a
    · exact hne3 b (by
        calc b = b + 2 + 1 := h3a
          _ = b + 3 := by ring)
    · exact hne1 (b + 1) (by
        calc b + 1 = b + 2 := h3a.symm
          _ = (b + 1) + 1 := by ring)

private lemma zmod3_isOriented_of_nc (y : ZMod 3 → OrientationSym)
    (hnc : IsNonContractibleCycle (reflexiveCycle 3 y)) :
    (reflexiveCycle 3 y).loopless.IsOriented := by
  rcases hnc.2 with h4 | hor
  · simp at h4
  · exact hor.1

/-- Any non-contractible `3`-cycle `reflexiveCycle 3 y` has no symmetric arcs and no transitive
triangles, so it must be uniformly directed (`∀ j, y j = .fwd` or `∀ j, y j = .bwd`). -/
theorem zmod3_directed_of_isNonContractibleCycle (y : ZMod 3 → OrientationSym)
    (hnc : IsNonContractibleCycle (reflexiveCycle 3 y)) :
    (∀ j : ZMod 3, y j = .fwd) ∨ (∀ j : ZMod 3, y j = .bwd) := by
  rcases hnc.2 with h4 | ⟨hor, hnt⟩
  · simp at h4
  · have hy_ns : ∀ i : ZMod 3, y i ≠ .sym := by
      intro i hi
      have h1 := hor ((Digraph.loopless_adj _ _ _).mpr
        ⟨(reflexiveCycle_adj_succ_iff (by decide) y i).mpr (by rw [hi]; decide),
         (zmod_ne_add_one (by decide) i)⟩)
      exact h1 ((Digraph.loopless_adj _ _ _).mpr
        ⟨(reflexiveCycle_adj_pred_iff (by decide) y i).mpr (by rw [hi]; decide),
         (zmod_ne_add_one (by decide) i).symm⟩)
    let f : Bool → OrientationSym := fun b ↦ if b then .fwd else .bwd
    have hy_bool : ∀ i : ZMod 3, ∃ b : Bool, y i = f b := by
      intro i
      cases hi : y i with
      | fwd => exact ⟨true, rfl⟩
      | bwd => exact ⟨false, rfl⟩
      | sym => exact absurd hi (hy_ns i)
    obtain ⟨b0, hb0⟩ := hy_bool 0
    obtain ⟨b1, hb1⟩ := hy_bool 1
    obtain ⟨b2, hb2⟩ := hy_bool 2
    have hy_eq : y = fun i : ZMod 3 ↦
        if i = 0 then f b0 else if i = 1 then f b1 else f b2 := by
      ext i
      fin_cases i
      · change y 0 = if (0 : ZMod 3) = 0 then f b0 else if (0 : ZMod 3) = 1 then f b1 else f b2
        simp [hb0]
      · change y 1 = if (1 : ZMod 3) = 0 then f b0 else if (1 : ZMod 3) = 1 then f b1 else f b2
        simp [hb1]
      · change y 2 = if (2 : ZMod 3) = 0 then f b0 else if (2 : ZMod 3) = 1 then f b1 else f b2
        simp [hb2]
        have h20 : (2 : ZMod 3) ≠ 0 := by decide
        have h21 : (2 : ZMod 3) ≠ 1 := by decide
        simp [h20, h21]
    rw [hy_eq] at hnt
    have hdec : ∀ b0 b1 b2 : Bool,
        let y0 : ZMod 3 → OrientationSym := fun i ↦
          if i = 0 then f b0 else if i = 1 then f b1 else f b2
        (∀ a b c : ZMod 3, a ≠ b → b ≠ c → a ≠ c →
          (reflexiveCycle 3 y0).Adj a b → (reflexiveCycle 3 y0).Adj b c →
          ¬ (reflexiveCycle 3 y0).Adj a c) →
        (∀ j : ZMod 3, y0 j = .fwd) ∨ (∀ j : ZMod 3, y0 j = .bwd) := by
      decide
    rw [hy_eq]
    exact hdec b0 b1 b2 hnt

private lemma zmod3_meta_pair_lt (y : ZMod 3 → OrientationSym)
    (hor : (reflexiveCycle 3 y).loopless.IsOriented) :
    ∃ r : ZMod 3 × ZMod 3 → ℕ,
      ∀ a b c d : ZMod 3, a ≠ b → c ≠ d → (a, b) ≠ (c, d) →
        (reflexiveCycle 3 y).Adj a b → (reflexiveCycle 3 y).Adj c d →
        (reflexiveCycle 3 y).Adj a c → (reflexiveCycle 3 y).Adj b d →
        (reflexiveCycle 3 y).Adj a d → ¬ (reflexiveCycle 3 y).Adj b c →
        r (a, b) < r (c, d) := by
  have hy_ns : ∀ i : ZMod 3, y i ≠ .sym := by
    intro i hi
    have h1 := hor ((Digraph.loopless_adj _ _ _).mpr
      ⟨(reflexiveCycle_adj_succ_iff (by decide) y i).mpr (by rw [hi]; decide),
       (zmod_ne_add_one (by decide) i)⟩)
    exact h1 ((Digraph.loopless_adj _ _ _).mpr
      ⟨(reflexiveCycle_adj_pred_iff (by decide) y i).mpr (by rw [hi]; decide),
       (zmod_ne_add_one (by decide) i).symm⟩)
  refine ⟨fun p ↦
    (Finset.univ.filter fun w : ZMod 3 ↦ (reflexiveCycle 3 y).Adj w p.1).card +
    (Finset.univ.filter fun w : ZMod 3 ↦ (reflexiveCycle 3 y).Adj w p.2).card,
    fun a b c d hab hcd hne_pair h1 h2 h3 h4 h5 h6 ↦ ?_⟩
  let f : Bool → OrientationSym := fun b ↦ if b then .fwd else .bwd
  have hdec : ∀ b0 b1 b2 : Bool,
      let y0 : ZMod 3 → OrientationSym := fun i ↦
        if i = 0 then f b0 else if i = 1 then f b1 else f b2
      ∀ a b c d : ZMod 3, a ≠ b → c ≠ d → (a, b) ≠ (c, d) →
        (reflexiveCycle 3 y0).Adj a b → (reflexiveCycle 3 y0).Adj c d →
        (reflexiveCycle 3 y0).Adj a c → (reflexiveCycle 3 y0).Adj b d →
        (reflexiveCycle 3 y0).Adj a d → ¬ (reflexiveCycle 3 y0).Adj b c →
        (Finset.univ.filter fun w : ZMod 3 ↦ (reflexiveCycle 3 y0).Adj w a).card +
        (Finset.univ.filter fun w : ZMod 3 ↦ (reflexiveCycle 3 y0).Adj w b).card <
        (Finset.univ.filter fun w : ZMod 3 ↦ (reflexiveCycle 3 y0).Adj w c).card +
        (Finset.univ.filter fun w : ZMod 3 ↦ (reflexiveCycle 3 y0).Adj w d).card := by
    decide
  have hy_bool : ∀ i : ZMod 3, ∃ b : Bool, y i = f b := by
    intro i
    cases hi : y i with
    | fwd => exact ⟨true, rfl⟩
    | bwd => exact ⟨false, rfl⟩
    | sym => exact absurd hi (hy_ns i)
  obtain ⟨b0, hb0⟩ := hy_bool 0
  obtain ⟨b1, hb1⟩ := hy_bool 1
  obtain ⟨b2, hb2⟩ := hy_bool 2
  have hy_eq : y = fun i : ZMod 3 ↦
      if i = 0 then f b0 else if i = 1 then f b1 else f b2 := by
    ext i
    fin_cases i
    · change y 0 = if (0 : ZMod 3) = 0 then f b0 else if (0 : ZMod 3) = 1 then f b1 else f b2
      simp [hb0]
    · change y 1 = if (1 : ZMod 3) = 0 then f b0 else if (1 : ZMod 3) = 1 then f b1 else f b2
      simp [hb1]
    · change y 2 = if (2 : ZMod 3) = 0 then f b0 else if (2 : ZMod 3) = 1 then f b1 else f b2
      simp [hb2]
      have h20 : (2 : ZMod 3) ≠ 0 := by decide
      have h21 : (2 : ZMod 3) ≠ 1 := by decide
      simp [h20, h21]
  rw [hy_eq] at h1 h2 h3 h4 h5 h6 ⊢
  exact hdec b0 b1 b2 a b c d hab hcd hne_pair h1 h2 h3 h4 h5 h6

private lemma r_le_of_auxMZ_reflTransGen {U : Type*} {G : Digraph U}
    {y : ZMod 3 → OrientationSym} {φ φ' : G.Hom (reflexiveCycle 3 y)}
    (r : ZMod 3 × ZMod 3 → ℕ)
    (hmono : ∀ ⦃w₁ w₂ : neqSet φ φ'⦄,
      (auxDigraphMZ G (reflexiveCycle 3 y) φ φ').Adj w₁ w₂ →
      r (φ w₁.1, φ' w₁.1) ≤ r (φ w₂.1, φ' w₂.1)) :
    ∀ ⦃a b : neqSet φ φ'⦄,
      Relation.ReflTransGen (auxDigraphMZ G (reflexiveCycle 3 y) φ φ').Adj a b →
      r (φ a.1, φ' a.1) ≤ r (φ b.1, φ' b.1) := by
  intro a b hab
  induction hab with
  | refl => exact le_rfl
  | @tail c d _ hcd ih => exact ih.trans (hmono hcd)

private lemma eq_pair_of_auxMZ_reflTransGen {U : Type*} {G : Digraph U}
    {y : ZMod 3 → OrientationSym} {φ φ' : G.Hom (reflexiveCycle 3 y)}
    (hnone : ∀ w₁ w₂ : neqSet φ φ',
      (auxDigraphMZ G (reflexiveCycle 3 y) φ φ').Adj w₁ w₂ →
      (φ w₁.1, φ' w₁.1) = (φ w₂.1, φ' w₂.1)) :
    ∀ ⦃a b : neqSet φ φ'⦄,
      Relation.ReflTransGen (auxDigraphMZ G (reflexiveCycle 3 y) φ φ').Adj a b →
      (φ a.1, φ' a.1) = (φ b.1, φ' b.1) := by
  intro a b hab
  induction hab with
  | refl => rfl
  | @tail c d _ hcd ih => exact ih.trans (hnone c d hcd)

/-- **Lemma 2.5 (`\label{BLS21}`, `main.tex:430-432`)**: Any non-refinable edge `φ ~ φ'` of
`homGraph G (reflexiveCycle n y)` (for reflexive `G` and non-contractible `D`) is either an up
edge (`IsUpEdge φ φ'`) or a down edge (`IsDownEdge φ φ'`). -/
theorem lemma_2_5_bls21_up_or_down {U : Type*} (G : Digraph U) (hG : G.IsReflexive)
    {n : ℕ} [NeZero n] (y : ZMod n → OrientationSym)
    (hnc : IsNonContractibleCycle (reflexiveCycle n y))
    (φ φ' : G.Hom (reflexiveCycle n y))
    (hnonref : IsNonRefinableEdge G (reflexiveCycle n y) φ φ')
    (hne : φ ≠ φ') :
    IsUpEdge φ φ' ∨ IsDownEdge φ φ' := by
  classical
  have hn3 : 3 ≤ n := by simpa using hnc.1.2.1
  have hadj := hnonref.1
  have hsc := (lemma_2_4_mz_repaired hadj).mp hnonref
  have hstep : ∀ u : U, φ' u = φ u ∨ φ' u = φ u + 1 ∨ φ' u + 1 = φ u := by
    intro u
    have := reflexiveCycle_step_cases y (.inl (hadj (hG u)))
    rcases this with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr h.symm)
  by_contra hneither
  push Not at hneither
  have hup_not : ¬ ∀ u : U, φ' u = φ u ∨ φ' u = φ u + 1 := by
    intro h
    exact hneither.1 ⟨⟨hne, .inl hadj⟩, h⟩
  have hdn_not : ¬ ∀ u : U, φ' u = φ u ∨ φ' u + 1 = φ u := by
    intro h
    exact hneither.2 ⟨⟨hne, .inl hadj⟩, h⟩
  push Not at hup_not hdn_not
  obtain ⟨v₀, hv₀_ne, hv₀_nup⟩ := hup_not
  obtain ⟨u₀, hu₀_ne, hu₀_ndn⟩ := hdn_not
  have hu₀_up : φ' u₀ = φ u₀ + 1 := by
    rcases hstep u₀ with h | h | h
    · exact absurd h hu₀_ne
    · exact h
    · exact absurd h hu₀_ndn
  have hv₀_dn : φ' v₀ + 1 = φ v₀ := by
    rcases hstep v₀ with h | h | h
    · exact absurd h hv₀_ne
    · exact absurd h hv₀_nup
    · exact h
  let u₀' : neqSet φ φ' := ⟨u₀, Ne.symm hu₀_ne⟩
  let v₀' : neqSet φ φ' := ⟨v₀, Ne.symm hv₀_ne⟩
  rcases Nat.eq_or_lt_of_le hn3 with hn_eq | hn4
  · subst hn_eq
    have hor := zmod3_isOriented_of_nc y hnc
    obtain ⟨r, hr⟩ := zmod3_meta_pair_lt y hor
    have hr_mono : ∀ ⦃w₁ w₂ : neqSet φ φ'⦄,
        (auxDigraphMZ G (reflexiveCycle 3 y) φ φ').Adj w₁ w₂ →
        r (φ w₁.1, φ' w₁.1) ≤ r (φ w₂.1, φ' w₂.1) := by
      intro w₁ w₂ hw12
      by_cases heq : (φ w₁.1, φ' w₁.1) = (φ w₂.1, φ' w₂.1)
      · rw [heq]
      · exact le_of_lt (hr (φ w₁.1) (φ' w₁.1) (φ w₂.1) (φ' w₂.1) w₁.2 w₂.2 heq
          (hadj (hG w₁.1)) (hadj (hG w₂.1))
          (φ.map_rel hw12.1) (φ'.map_rel hw12.1) (hadj hw12.1) hw12.2)
    have hr_strict : ∃ w₁ w₂ : neqSet φ φ',
        (auxDigraphMZ G (reflexiveCycle 3 y) φ φ').Adj w₁ w₂ ∧
        (φ w₁.1, φ' w₁.1) ≠ (φ w₂.1, φ' w₂.1) := by
      by_contra hnone
      push Not at hnone
      have heq_pair := eq_pair_of_auxMZ_reflTransGen hnone (hsc u₀' v₀')
      have hu_eq : φ u₀ = φ v₀ := congrArg Prod.fst heq_pair
      have hv_eq : φ' u₀ = φ' v₀ := congrArg Prod.snd heq_pair
      have h2 : φ' v₀ = φ v₀ := by
        have hne2 := zmod_ne_add_two (by decide : 3 ≤ 3) (φ' v₀)
        have heq2 : φ' v₀ = φ' v₀ + 2 := by
          calc φ' v₀ = φ' u₀ := hv_eq.symm
            _ = φ u₀ + 1 := hu₀_up
            _ = φ v₀ + 1 := by rw [hu_eq]
            _ = (φ' v₀ + 1) + 1 := by rw [hv₀_dn]
            _ = φ' v₀ + 2 := by ring
        exact absurd heq2 hne2
      exact hv₀_ne h2
    obtain ⟨w₁, w₂, hw12, hne_p⟩ := hr_strict
    have hlt := hr (φ w₁.1) (φ' w₁.1) (φ w₂.1) (φ' w₂.1) w₁.2 w₂.2 hne_p
      (hadj (hG w₁.1)) (hadj (hG w₂.1))
      (φ.map_rel hw12.1) (φ'.map_rel hw12.1) (hadj hw12.1) hw12.2
    have hle : r (φ w₂.1, φ' w₂.1) ≤ r (φ w₁.1, φ' w₁.1) :=
      r_le_of_auxMZ_reflTransGen r hr_mono (hsc w₂ w₁)
    omega
  · have huv := hsc u₀' v₀'
    let P : neqSet φ φ' → Prop := fun w ↦ φ' w.1 = φ w.1 + 1
    have hPu : P u₀' := hu₀_up
    have hPv : ¬ P v₀' := by
      intro hP
      have h2 : φ' v₀ = φ v₀ := by
        have := zmod_ne_add_two (by omega : 3 ≤ n) (φ' v₀)
        have heq : φ' v₀ = φ' v₀ + 2 := by
          calc φ' v₀ = φ v₀ + 1 := hP
            _ = (φ' v₀ + 1) + 1 := by rw [hv₀_dn]
            _ = φ' v₀ + 2 := by ring
        exact absurd heq this
      exact hv₀_ne h2
    have hex_arc : ∀ {a b : neqSet φ φ'},
        Relation.ReflTransGen (auxDigraphMZ G (reflexiveCycle n y) φ φ').Adj a b →
        P a → ¬ P b →
        ∃ w1 w2 : neqSet φ φ',
          (auxDigraphMZ G (reflexiveCycle n y) φ φ').Adj w1 w2 ∧ P w1 ∧ ¬ P w2 := by
      intro a b hab hPa hPb
      induction hab with
      | refl => exact absurd hPa hPb
      | @tail c d _ hcd ih =>
        by_cases hPc : P c
        · exact ⟨c, d, hcd, hPc, hPb⟩
        · exact ih hPc
    obtain ⟨w1, w2, hw12, hPw1, hnPw2⟩ := hex_arc huv hPu hPv
    have hw2_dn : φ' w2.1 + 1 = φ w2.1 := by
      rcases hstep w2.1 with h | h | h
      · exact absurd h.symm w2.2
      · exact absurd h hnPw2
      · exact h
    have h1 : (reflexiveCycle n y).Adj (φ w1.1) (φ' w2.1 + 1) := by
      rw [hw2_dn]; exact φ.map_rel hw12.1
    have h2 : (reflexiveCycle n y).Adj (φ w1.1 + 1) (φ' w2.1) := by
      rw [← hPw1]; exact φ'.map_rel hw12.1
    have h3 : (reflexiveCycle n y).Adj (φ w1.1) (φ' w2.1) := hadj hw12.1
    have h4 : ¬ (reflexiveCycle n y).Adj (φ w1.1 + 1) (φ' w2.1 + 1) := by
      rw [← hPw1, hw2_dn]; exact hw12.2
    exact auxMZ_no_up_to_down_of_adj_four hn4 y h1 h2 h3 h4

end Papers.arxiv_2501_01599
