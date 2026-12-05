module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabian Egidy, Christian Glaßer, and Fynn
   Godau, "The Complexity of Computing Second Solutions", lipics-mfcs-2025-43, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2025.43. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_mfcs_2025_43.Beta
public import Papers.lipics_mfcs_2025_43.Degrees
public import Papers.lipics_mfcs_2025_43.MachineTraces

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Padding

/-!
# Machine Translation and Accepting-Path Interpretations

This module formalizes **Definition 2.11**, **Remark 4.7**, and **Remark 4.10** of Fabian Egidy,
Christian Glaßer, and Fynn Godau, *"The Complexity of Computing Second Solutions"* (MFCS 2025,
DOI `10.4230/LIPIcs.MFCS.2025.43`), translating between `FNP` search relations and nondeterministic
polynomial-time counting machines (`MultiTapeCTM`):

* **Definition 2.11 (`exists_machineOfSearch`)**: Every `g ∈ FNP` admits a nonblocking fanout-`≤ 2`
  polynomial-time `MultiTapeCTM` `M_g` whose accepting-path search problem `f_{M_g}` preserves the
  exact domain (`dom f_{M_g} = dom g`), exact solution counts (`M_g.acceptCount = Nat.card (g x)`),
  first-solution search degree (`f_{M_g} ≡_{1-T}^p g`), second-solution search degree
  (`(f_{M_g})_[1] ≡_{1-T}^p g_[1]`), and second-solution domain
  (`dom((f_{M_g})_[1]) ≡ₘ dom(g_[1])`).
* **Remark 4.7 (`remark_4_7`)**: Machine-level interpretation of Theorem 4.6 for accepting paths of
  nondeterministic polynomial-time machines `M₁` (deciding a 1-paddable language `A`) and `M₂`
  (deciding `B`), with exact domain guards `B.Nonempty` and `Bᶜ.Nonempty` on item 3 (plus
  `remark_4_7_3_counterexample` proving sharpness when `B = Σ*`).
* **Remark 4.10 (`remark_4_10`)**: Machine-level interpretation of Corollary 4.9 when `M₂` always
  has at least one accepting path, yielding a machine `M` that never has exactly one accepting path
  and satisfies `(f_M)_[1]t ∈ TFNP`.
-/

public section

namespace Papers.lipics_mfcs_2025_43

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM Turing.MultiTapeMachine

section BijectionEquivalences

private theorem tupleEncode_ne_nil (x : List Bool) (ys : List (List Bool)) :
    tupleEncode x ys ≠ [] := by
  intro h
  simp only [tupleEncode_eq, encPair_apply, encBits_apply, List.append_eq_nil_iff] at h
  exact frame_ne_nil x h.1

private theorem nil_notMem_dom_additionalSolution (C : SearchRel) :
    [] ∉ dom (additionalSolution 1 C) := by
  rintro ⟨_, x, ys, hu, _⟩
  exact tupleEncode_ne_nil x ys hu.symm

/-- A polynomial-time family of bijections between `R₁ x` and `R₂ x` preserves `dom`, first- and
second-solution `1-T` degrees, second-solution many-one domain equivalence, and exact solution
counts. -/
private theorem searchEquivs_of_polyTime_bij {R₁ R₂ : SearchRel}
    (hR₁ : R₁ ∈ FNPClass) (hR₂ : R₂ ∈ FNPClass)
    (fwd bwd : List Bool × List Bool → List Bool)
    (hfwd_pt : ComputableInPolyTime fwd (encPair encBits encBits) encBits)
    (hbwd_pt : ComputableInPolyTime bwd (encPair encBits encBits) encBits)
    (hfwd_rel : ∀ x y, R₁ x y → R₂ x (fwd (x, y)))
    (hbwd_rel : ∀ x z, R₂ x z → R₁ x (bwd (x, z)))
    (hleft : ∀ x y, R₁ x y → bwd (x, fwd (x, y)) = y)
    (hright : ∀ x z, R₂ x z → fwd (x, bwd (x, z)) = z) :
    dom R₁ = dom R₂ ∧
      OneTuringSearchEquiv R₁ R₂ ∧
      ManyOneEquiv (dom (additionalSolution 1 R₁)) (dom (additionalSolution 1 R₂)) ∧
      OneTuringSearchEquiv (additionalSolution 1 R₁) (additionalSolution 1 R₂) := by
  have hdom : dom R₁ = dom R₂ := by
    ext x
    exact ⟨fun ⟨y, hy⟩ => ⟨fwd (x, y), hfwd_rel x y hy⟩,
      fun ⟨z, hz⟩ => ⟨bwd (x, z), hbwd_rel x z hz⟩⟩
  have h1T_12 : OneTuringSearchReducible R₁ R₂ := by
    let post (r : List Bool × Option (List Bool)) : Option (List Bool) :=
      r.2.elim none fun z => some (bwd (r.1, z))
    have hpost : ComputableInPolyTime post (encPair encBits (encOption encBits))
        (encOption encBits) := by
      refine (ComputableInPolyTime.snd encBits (encOption encBits)).optionElimWithInput
        (ComputableInPolyTime.const none) ?_
      have hx := (ComputableInPolyTime.fst encBits (encOption encBits)).comp
        (ComputableInPolyTime.fst _ encBits)
      have hz := ComputableInPolyTime.snd (encPair encBits (encOption encBits)) encBits
      exact (ComputableInPolyTime.optionSome encBits).comp (hbwd_pt.comp (hx.prod hz))
    refine OneTuringSearchReducible.of_query_in_FNP hR₂ some (fun _ => none) post
      (ComputableInPolyTime.optionSome encBits) (ComputableInPolyTime.const none) hpost
      fun g' hg' x => ?_
    dsimp only [post]
    refine ⟨fun y hy => ?_, fun hnone ⟨y, hy⟩ => ?_⟩
    · cases hgx : g' x with
      | none => simp [hgx] at hy
      | some z =>
        simp only [hgx, Option.elim_some, Option.some.injEq] at hy
        subst hy
        exact hbwd_rel x z (hg'.rel hgx)
    · cases hgx : g' x with
      | none => exact hg'.notMem hgx ⟨fwd (x, y), hfwd_rel x y hy⟩
      | some _ => simp [hgx] at hnone
  have h1T_21 : OneTuringSearchReducible R₂ R₁ := by
    let post (r : List Bool × Option (List Bool)) : Option (List Bool) :=
      r.2.elim none fun y => some (fwd (r.1, y))
    have hpost : ComputableInPolyTime post (encPair encBits (encOption encBits))
        (encOption encBits) := by
      refine (ComputableInPolyTime.snd encBits (encOption encBits)).optionElimWithInput
        (ComputableInPolyTime.const none) ?_
      have hx := (ComputableInPolyTime.fst encBits (encOption encBits)).comp
        (ComputableInPolyTime.fst _ encBits)
      have hy := ComputableInPolyTime.snd (encPair encBits (encOption encBits)) encBits
      exact (ComputableInPolyTime.optionSome encBits).comp (hfwd_pt.comp (hx.prod hy))
    refine OneTuringSearchReducible.of_query_in_FNP hR₁ some (fun _ => none) post
      (ComputableInPolyTime.optionSome encBits) (ComputableInPolyTime.const none) hpost
      fun g' hg' x => ?_
    dsimp only [post]
    refine ⟨fun z hz => ?_, fun hnone ⟨z, hz⟩ => ?_⟩
    · cases hgx : g' x with
      | none => simp [hgx] at hz
      | some y =>
        simp only [hgx, Option.elim_some, Option.some.injEq] at hz
        subst hz
        exact hfwd_rel x y (hg'.rel hgx)
    · cases hgx : g' x with
      | none => exact hg'.notMem hgx ⟨bwd (x, z), hbwd_rel x z hz⟩
      | some _ => simp [hgx] at hnone
  obtain ⟨_, V₁, hV₁, hRV₁⟩ := mem_FNP.mp hR₁
  obtain ⟨_, V₂, hV₂, hRV₂⟩ := mem_FNP.mp hR₂
  let map12 (u : List Bool) : List Bool :=
    (decodeFirstSol V₁ u).elim [] fun xy => tupleEncode xy.1 [fwd (xy.1, xy.2)]
  let map21 (u : List Bool) : List Bool :=
    (decodeFirstSol V₂ u).elim [] fun xz => tupleEncode xz.1 [bwd (xz.1, xz.2)]
  have hmap12_pt : ComputableInPolyTime map12 encBits encBits := by
    refine (computableInPolyTime_decodeFirstSol hV₁).optionElimWithInput
      (ComputableInPolyTime.const []) ?_
    have hxy := ComputableInPolyTime.snd encBits (encPair encBits encBits)
    have hx := (ComputableInPolyTime.fst encBits encBits).comp hxy
    have hlist : ComputableInPolyTime (fun q : List Bool × (List Bool × List Bool) =>
        [fwd q.2]) (encPair encBits (encPair encBits encBits)) (encList encBits) :=
      (ComputableInPolyTime.cons encBits).comp
        ((hfwd_pt.comp hxy).prod (ComputableInPolyTime.const []))
    exact computableInPolyTime_tupleEncode.comp (hx.prod hlist)
  have hmap21_pt : ComputableInPolyTime map21 encBits encBits := by
    refine (computableInPolyTime_decodeFirstSol hV₂).optionElimWithInput
      (ComputableInPolyTime.const []) ?_
    have hxz := ComputableInPolyTime.snd encBits (encPair encBits encBits)
    have hx := (ComputableInPolyTime.fst encBits encBits).comp hxz
    have hlist : ComputableInPolyTime (fun q : List Bool × (List Bool × List Bool) =>
        [bwd q.2]) (encPair encBits (encPair encBits encBits)) (encList encBits) :=
      (ComputableInPolyTime.cons encBits).comp
        ((hbwd_pt.comp hxz).prod (ComputableInPolyTime.const []))
    exact computableInPolyTime_tupleEncode.comp (hx.prod hlist)
  have hdom12 : ManyOneReducible (dom (additionalSolution 1 R₁))
      (dom (additionalSolution 1 R₂)) := by
    refine ⟨map12, hmap12_pt, fun u => ?_⟩
    dsimp only [map12]
    cases hdec : decodeFirstSol V₁ u with
    | none =>
      simp only [Option.elim_none]
      refine iff_of_false ?_ (nil_notMem_dom_additionalSolution R₂)
      rintro ⟨w, hw⟩
      exact decodeFirstSol_eq_none_notMem hRV₁ hdec w hw
    | some xy =>
      rcases xy with ⟨x, y⟩
      obtain ⟨_, hxy⟩ := (decodeFirstSol_eq_some_iff hRV₁).mp hdec
      have hdec2 : decodeFirstSol V₂ (tupleEncode x [fwd (x, y)]) = some (x, fwd (x, y)) :=
        (decodeFirstSol_eq_some_iff hRV₂).mpr ⟨rfl, hfwd_rel x y hxy⟩
      simp only [Option.elim_some, mem_dom,
        additionalSolution_one_iff_of_decodeFirstSol hRV₁ hdec,
        additionalSolution_one_iff_of_decodeFirstSol hRV₂ hdec2]
      constructor
      · rintro ⟨y', hne, hy'⟩
        refine ⟨fwd (x, y'), fun heq => hne ?_, hfwd_rel x y' hy'⟩
        have := congrArg (fun z => bwd (x, z)) heq
        simpa [hleft x y' hy', hleft x y hxy] using this
      · rintro ⟨z', hne, hz'⟩
        refine ⟨bwd (x, z'), fun heq => hne ?_, hbwd_rel x z' hz'⟩
        have := congrArg (fun w => fwd (x, w)) heq
        simpa [hright x z' hz'] using this
  have hdom21 : ManyOneReducible (dom (additionalSolution 1 R₂))
      (dom (additionalSolution 1 R₁)) := by
    refine ⟨map21, hmap21_pt, fun u => ?_⟩
    dsimp only [map21]
    cases hdec : decodeFirstSol V₂ u with
    | none =>
      simp only [Option.elim_none]
      refine iff_of_false ?_ (nil_notMem_dom_additionalSolution R₁)
      rintro ⟨w, hw⟩
      exact decodeFirstSol_eq_none_notMem hRV₂ hdec w hw
    | some xz =>
      rcases xz with ⟨x, z⟩
      obtain ⟨_, hxz⟩ := (decodeFirstSol_eq_some_iff hRV₂).mp hdec
      have hdec1 : decodeFirstSol V₁ (tupleEncode x [bwd (x, z)]) = some (x, bwd (x, z)) :=
        (decodeFirstSol_eq_some_iff hRV₁).mpr ⟨rfl, hbwd_rel x z hxz⟩
      simp only [Option.elim_some, mem_dom,
        additionalSolution_one_iff_of_decodeFirstSol hRV₂ hdec,
        additionalSolution_one_iff_of_decodeFirstSol hRV₁ hdec1]
      constructor
      · rintro ⟨z', hne, hz'⟩
        refine ⟨bwd (x, z'), fun heq => hne ?_, hbwd_rel x z' hz'⟩
        have := congrArg (fun w => fwd (x, w)) heq
        simpa [hright x z' hz', hright x z hxz] using this
      · rintro ⟨y', hne, hy'⟩
        refine ⟨fwd (x, y'), fun heq => hne ?_, hfwd_rel x y' hy'⟩
        have := congrArg (fun z => bwd (x, z)) heq
        simpa [hleft x y' hy'] using this
  have hsec12 : OneTuringSearchReducible (additionalSolution 1 R₁) (additionalSolution 1 R₂) := by
    let q (u : List Bool) : Option (List Bool) :=
      (decodeFirstSol V₁ u).elim none fun xy => some (tupleEncode xy.1 [fwd (xy.1, xy.2)])
    let post (r : List Bool × Option (List Bool)) : Option (List Bool) :=
      (decodeFirstSol V₁ r.1).elim none fun xy =>
        r.2.elim none fun z => some (bwd (xy.1, z))
    have hq : ComputableInPolyTime q encBits (encOption encBits) := by
      refine (computableInPolyTime_decodeFirstSol hV₁).optionElimWithInput
        (ComputableInPolyTime.const none) ?_
      have hxy := ComputableInPolyTime.snd encBits (encPair encBits encBits)
      have hx := (ComputableInPolyTime.fst encBits encBits).comp hxy
      have hlist : ComputableInPolyTime (fun p : List Bool × (List Bool × List Bool) =>
          [fwd p.2]) (encPair encBits (encPair encBits encBits)) (encList encBits) :=
        (ComputableInPolyTime.cons encBits).comp
          ((hfwd_pt.comp hxy).prod (ComputableInPolyTime.const []))
      exact (ComputableInPolyTime.optionSome encBits).comp
        (computableInPolyTime_tupleEncode.comp (hx.prod hlist))
    have hpost : ComputableInPolyTime post (encPair encBits (encOption encBits))
        (encOption encBits) := by
      refine ((computableInPolyTime_decodeFirstSol hV₁).comp
        (ComputableInPolyTime.fst encBits (encOption encBits))).optionElimWithInput
        (ComputableInPolyTime.const none) ?_
      have hr2 := (ComputableInPolyTime.snd encBits (encOption encBits)).comp
        (ComputableInPolyTime.fst _ (encPair encBits encBits))
      refine hr2.optionElimWithInput (ComputableInPolyTime.const none) ?_
      have hx := (ComputableInPolyTime.fst encBits encBits).comp
        ((ComputableInPolyTime.snd (encPair encBits (encOption encBits))
          (encPair encBits encBits)).comp
          (ComputableInPolyTime.fst
            (encPair (encPair encBits (encOption encBits)) (encPair encBits encBits)) encBits))
      have hz := ComputableInPolyTime.snd
        (encPair (encPair encBits (encOption encBits)) (encPair encBits encBits)) encBits
      exact (ComputableInPolyTime.optionSome encBits).comp (hbwd_pt.comp (hx.prod hz))
    refine OneTuringSearchReducible.of_query_in_FNP (additionalSolution_mem_FNP 1 hR₂)
      q (fun _ => none) post hq (ComputableInPolyTime.const none) hpost fun g' hg' u => ?_
    dsimp only [q, post]
    cases hdec : decodeFirstSol V₁ u with
    | none =>
      simp only [Option.elim_none]
      exact ⟨fun _ h => (by cases h), fun _ ⟨w, hw⟩ => decodeFirstSol_eq_none_notMem hRV₁ hdec w hw⟩
    | some xy =>
      rcases xy with ⟨x, y⟩
      obtain ⟨_, hxy⟩ := (decodeFirstSol_eq_some_iff hRV₁).mp hdec
      have hdec2 : decodeFirstSol V₂ (tupleEncode x [fwd (x, y)]) = some (x, fwd (x, y)) :=
        (decodeFirstSol_eq_some_iff hRV₂).mpr ⟨rfl, hfwd_rel x y hxy⟩
      simp only [Option.elim_some]
      refine ⟨fun w hw => ?_, fun hnone ⟨y', hy'⟩ => ?_⟩
      · cases hgq : g' (tupleEncode x [fwd (x, y)]) with
        | none => simp [hgq] at hw
        | some z' =>
          simp only [hgq, Option.elim_some, Option.some.injEq] at hw
          subst hw
          obtain ⟨hne, hz'⟩ :=
            (additionalSolution_one_iff_of_decodeFirstSol hRV₂ hdec2 z').mp (hg'.rel hgq)
          refine (additionalSolution_one_iff_of_decodeFirstSol hRV₁ hdec _).mpr
            ⟨fun heq => hne ?_, hbwd_rel x z' hz'⟩
          have := congrArg (fun t => fwd (x, t)) heq
          simpa [hright x z' hz'] using this
      · obtain ⟨hne, hy'R⟩ := (additionalSolution_one_iff_of_decodeFirstSol hRV₁ hdec y').mp hy'
        cases hgq : g' (tupleEncode x [fwd (x, y)]) with
        | none =>
          refine hg'.notMem hgq ⟨fwd (x, y'),
            (additionalSolution_one_iff_of_decodeFirstSol hRV₂ hdec2 _).mpr
              ⟨fun heq => hne ?_, hfwd_rel x y' hy'R⟩⟩
          have := congrArg (fun z => bwd (x, z)) heq
          simpa [hleft x y' hy'R, hleft x y hxy] using this
        | some _ => simp [hgq] at hnone
  have hsec21 : OneTuringSearchReducible (additionalSolution 1 R₂) (additionalSolution 1 R₁) := by
    let q (u : List Bool) : Option (List Bool) :=
      (decodeFirstSol V₂ u).elim none fun xz => some (tupleEncode xz.1 [bwd (xz.1, xz.2)])
    let post (r : List Bool × Option (List Bool)) : Option (List Bool) :=
      (decodeFirstSol V₂ r.1).elim none fun xz =>
        r.2.elim none fun y => some (fwd (xz.1, y))
    have hq : ComputableInPolyTime q encBits (encOption encBits) := by
      refine (computableInPolyTime_decodeFirstSol hV₂).optionElimWithInput
        (ComputableInPolyTime.const none) ?_
      have hxz := ComputableInPolyTime.snd encBits (encPair encBits encBits)
      have hx := (ComputableInPolyTime.fst encBits encBits).comp hxz
      have hlist : ComputableInPolyTime (fun p : List Bool × (List Bool × List Bool) =>
          [bwd p.2]) (encPair encBits (encPair encBits encBits)) (encList encBits) :=
        (ComputableInPolyTime.cons encBits).comp
          ((hbwd_pt.comp hxz).prod (ComputableInPolyTime.const []))
      exact (ComputableInPolyTime.optionSome encBits).comp
        (computableInPolyTime_tupleEncode.comp (hx.prod hlist))
    have hpost : ComputableInPolyTime post (encPair encBits (encOption encBits))
        (encOption encBits) := by
      refine ((computableInPolyTime_decodeFirstSol hV₂).comp
        (ComputableInPolyTime.fst encBits (encOption encBits))).optionElimWithInput
        (ComputableInPolyTime.const none) ?_
      have hr2 := (ComputableInPolyTime.snd encBits (encOption encBits)).comp
        (ComputableInPolyTime.fst (encPair encBits (encOption encBits)) (encPair encBits encBits))
      refine hr2.optionElimWithInput (ComputableInPolyTime.const none) ?_
      have hx := (ComputableInPolyTime.fst encBits encBits).comp
        ((ComputableInPolyTime.snd (encPair encBits (encOption encBits))
          (encPair encBits encBits)).comp
          (ComputableInPolyTime.fst
            (encPair (encPair encBits (encOption encBits)) (encPair encBits encBits)) encBits))
      have hy := ComputableInPolyTime.snd
        (encPair (encPair encBits (encOption encBits)) (encPair encBits encBits)) encBits
      exact (ComputableInPolyTime.optionSome encBits).comp (hfwd_pt.comp (hx.prod hy))
    refine OneTuringSearchReducible.of_query_in_FNP (additionalSolution_mem_FNP 1 hR₁)
      q (fun _ => none) post hq (ComputableInPolyTime.const none) hpost fun g' hg' u => ?_
    dsimp only [q, post]
    cases hdec : decodeFirstSol V₂ u with
    | none =>
      simp only [Option.elim_none]
      exact ⟨fun _ h => (by cases h), fun _ ⟨w, hw⟩ => decodeFirstSol_eq_none_notMem hRV₂ hdec w hw⟩
    | some xz =>
      rcases xz with ⟨x, z⟩
      obtain ⟨_, hxz⟩ := (decodeFirstSol_eq_some_iff hRV₂).mp hdec
      have hdec1 : decodeFirstSol V₁ (tupleEncode x [bwd (x, z)]) = some (x, bwd (x, z)) :=
        (decodeFirstSol_eq_some_iff hRV₁).mpr ⟨rfl, hbwd_rel x z hxz⟩
      simp only [Option.elim_some]
      refine ⟨fun w hw => ?_, fun hnone ⟨z', hz'⟩ => ?_⟩
      · cases hgq : g' (tupleEncode x [bwd (x, z)]) with
        | none => simp [hgq] at hw
        | some y' =>
          simp only [hgq, Option.elim_some, Option.some.injEq] at hw
          subst hw
          obtain ⟨hne, hy'⟩ :=
            (additionalSolution_one_iff_of_decodeFirstSol hRV₁ hdec1 y').mp (hg'.rel hgq)
          refine (additionalSolution_one_iff_of_decodeFirstSol hRV₂ hdec _).mpr
            ⟨fun heq => hne ?_, hfwd_rel x y' hy'⟩
          have := congrArg (fun t => bwd (x, t)) heq
          simpa [hleft x y' hy'] using this
      · obtain ⟨hne, hz'R⟩ := (additionalSolution_one_iff_of_decodeFirstSol hRV₂ hdec z').mp hz'
        cases hgq : g' (tupleEncode x [bwd (x, z)]) with
        | none =>
          refine hg'.notMem hgq ⟨bwd (x, z'),
            (additionalSolution_one_iff_of_decodeFirstSol hRV₁ hdec1 _).mpr
              ⟨fun heq => hne ?_, hbwd_rel x z' hz'R⟩⟩
          have := congrArg (fun t => fwd (x, t)) heq
          simpa [hright x z' hz'R, hright x z hxz] using this
        | some _ => simp [hgq] at hnone
  exact ⟨hdom, ⟨h1T_12, h1T_21⟩, ⟨hdom12, hdom21⟩, ⟨hsec12, hsec21⟩⟩

end BijectionEquivalences

section Definition211

private theorem unframe_padWord (bound : ℕ) (word : List Bool) :
    unframe (Cslib.BitString.padWord bound word) = word := by
  simp [Cslib.BitString.padWord]

/-- **Definition 2.11**: Every search problem `g ∈ FNP` admits a nonblocking fanout-`≤ 2`
polynomial-time counting Turing machine `M` with polynomial clock `clock` such that:
1. every branch halts within `clock(|x|)` steps;
2. `dom(f_M) = dom(g)`;
3. `f_M ≡_{1-T}^p g`;
4. `dom((f_M)_[1]) ≡ₘ dom(g_[1])`;
5. `(f_M)_[1] ≡_{1-T}^p g_[1]`;
6. `M.acceptCount (clock.eval |x|) (Cfg.init M.initial x) = Nat.card {y // g x y}`. -/
theorem exists_machineOfSearch {g : SearchRel} (hg : g ∈ FNPClass) :
    ∃ (k : ℕ) (State : Type) (_ : Finite State) (M : MultiTapeCTM k Bool State)
      (clock : Polynomial ℕ),
      M.Nonblocking ∧
      (∀ x (cfg : Cfg k Bool State x), (M.actions cfg).length ≤ 2) ∧
      (∀ x, M.HaltsWithin (clock.eval x.length) (Cfg.init M.initial x)) ∧
      dom (machinePathSearch M clock 1) = dom g ∧
      OneTuringSearchEquiv (machinePathSearch M clock 1) g ∧
      ManyOneEquiv (dom (additionalSolution 1 (machinePathSearch M clock 1)))
        (dom (additionalSolution 1 g)) ∧
      OneTuringSearchEquiv (additionalSolution 1 (machinePathSearch M clock 1))
        (additionalSolution 1 g) ∧
      (∀ x, M.acceptCount (clock.eval x.length) (Cfg.init M.initial x) =
        Nat.card {y : List Bool // g x y}) := by
  obtain ⟨⟨p, hp⟩, V, hV, hRV⟩ := mem_FNP.mp hg
  let q : Polynomial ℕ := Polynomial.C 2 * p + 1
  let Vpad (xw : List Bool × List Bool) : Bool :=
    let y := unframe xw.2
    decide (y.length ≤ p.eval xw.1.length) &&
      decide (Cslib.BitString.padWord (p.eval xw.1.length) y = xw.2) &&
      V (xw.1, y)
  have hVpad : ComputableInPolyTime Vpad (encPair encBits encBits) encBool := by
    have hx := ComputableInPolyTime.fst encBits encBits
    have hw := ComputableInPolyTime.snd encBits encBits
    have hy : ComputableInPolyTime (fun xw : List Bool × List Bool => unframe xw.2)
        (encPair encBits encBits) encBits := ComputableInPolyTime.unframe.comp hw
    have hbound : ComputableInPolyTime (fun xw : List Bool × List Bool => p.eval xw.1.length)
        (encPair encBits encBits) encUnary :=
      (ComputableInPolyTime.unary_eval p).comp (ComputableInPolyTime.length_bits.comp hx)
    have hle : ComputableInPolyTime
        (fun xw : List Bool × List Bool => decide ((unframe xw.2).length ≤ p.eval xw.1.length))
        (encPair encBits encBits) encBool :=
      ComputableInPolyTime.unary_le.comp ((ComputableInPolyTime.length_bits.comp hy).prod hbound)
    have hpad : ComputableInPolyTime
        (fun xw : List Bool × List Bool =>
          Cslib.BitString.padWord (p.eval xw.1.length) (unframe xw.2))
        (encPair encBits encBits) encBits :=
      ComputableInPolyTime.bitsPadWord hbound hy
    have heq := hpad.decide_eq' hw
    exact (hle.bool_and' heq).bool_and' (hV.comp (hx.prod hy))
  have hVpad_iff : ∀ x w, Vpad (x, w) = true ↔
      ∃ y, g x y ∧ w = Cslib.BitString.padWord (p.eval x.length) y := by
    intro x w
    simp only [Vpad, Bool.and_eq_true, decide_eq_true_eq, ← hRV]
    constructor
    · rintro ⟨⟨_, hpad⟩, hgy⟩
      exact ⟨unframe w, hgy, hpad.symm⟩
    · rintro ⟨y, hgy, rfl⟩
      have hyl : y.length ≤ p.eval x.length := by simpa [encBits_apply] using hp x y hgy
      simp only [unframe_padWord, hyl, hgy, and_true]
  obtain ⟨k, State, hFin, M, clock, hnon, hbd, hspec⟩ := exists_verifier_trace_machine q Vpad hVpad
  have hM_fnp : machinePathSearch M clock 1 ∈ FNPClass := machinePathSearch_mem_FNP M clock 1
  let fwd (xr : List Bool × List Bool) : List Bool := unframe (extractBinaryBits M xr)
  let bwd (xy : List Bool × List Bool) : List Bool :=
    fillBinaryCert M clock (xy.1, Cslib.BitString.padWord (p.eval xy.1.length) xy.2)
  have hfwd_pt : ComputableInPolyTime fwd (encPair encBits encBits) encBits :=
    ComputableInPolyTime.unframe.comp (computableInPolyTime_extractBinaryBits M)
  have hbwd_pt : ComputableInPolyTime bwd (encPair encBits encBits) encBits := by
    have hx := ComputableInPolyTime.fst encBits encBits
    have hy := ComputableInPolyTime.snd encBits encBits
    have hbound : ComputableInPolyTime (fun xy : List Bool × List Bool => p.eval xy.1.length)
        (encPair encBits encBits) encUnary :=
      (ComputableInPolyTime.unary_eval p).comp (ComputableInPolyTime.length_bits.comp hx)
    have hpad := ComputableInPolyTime.bitsPadWord hbound hy
    exact (computableInPolyTime_fillBinaryCert M clock).comp (hx.prod hpad)
  have hfwd_rel : ∀ x r, machinePathSearch M clock 1 x r → g x (fwd (x, r)) := by
    intro x r hr
    have hrlen : r.length = clock.eval x.length * 1 := hr.1
    have hcb := hr.2
    rw [MultiTapeCTM.Checker.checkBinary_eq_certificateAccepts M (by decide) true x hrlen] at hcb
    unfold MultiTapeCTM.certificateAccepts at hcb
    cases hdec : M.decodeCertificate (Cfg.init M.initial x)
        (MultiTapeCTM.binaryIndices (clock.eval x.length) 1 r) with
    | none =>
      rw [hdec] at hcb
      simp at hcb
    | some res =>
      rcases res with ⟨choices, final⟩
      simp only [hdec, Option.any_some, beq_true, beq_iff_eq] at hcb
      obtain ⟨hrun, hhalt, hword⟩ := M.decodeCertificate_sound hdec
      obtain ⟨_, hout⟩ := (hspec x).2.2 choices final hrun hhalt
      have hv : Vpad (x, extractBitsCfg M (Cfg.init M.initial x) choices) = true := by
        have hout' : encBool (Vpad (x, extractBitsCfg M (Cfg.init M.initial x) choices)) = [true] :=
          hout.symm.trans hcb
        cases hb : Vpad (x, extractBitsCfg M (Cfg.init M.initial x) choices) with
        | true => rfl
        | false =>
          rw [hb] at hout'
          change [false] = [true] at hout'
          cases hout'
      have hext_eq : extractBinaryBits M (x, r) =
          extractBitsCfg M (Cfg.init M.initial x) choices := by
        rw [extractBinaryBits_eq]
        have hrlen' : r.length = clock.eval x.length := by simpa using hrlen
        rw [hrlen', hword, extractBitsCfg_append_replicate M hrun hhalt]
      obtain ⟨y, hgy, hy_eq⟩ := (hVpad_iff x _).mp hv
      dsimp only [fwd]
      rw [hext_eq, hy_eq, unframe_padWord]
      exact hgy
  have hbwd_spec : ∀ x y, g x y →
      machinePathSearch M clock 1 x (bwd (x, y)) ∧ fwd (x, bwd (x, y)) = y := by
    intro x y hgy
    have hyl : y.length ≤ p.eval x.length := by simpa [encBits_apply] using hp x y hgy
    let w := Cslib.BitString.padWord (p.eval x.length) y
    have hwlen : w.length = q.eval x.length := by
      rw [Cslib.BitString.length_padWord hyl]
      simp [q]
    obtain ⟨choices, final, hclen, hrun, hhalt, hext, hout⟩ := (hspec x).2.1 w hwlen
    have hfill : fillCfg M (clock.eval x.length) (Cfg.init M.initial x) w =
        MultiTapeCTM.padCertificate (clock.eval x.length) choices := by
      simpa only [hext, List.append_nil] using
        fillCfg_extractBitsCfg_eq_padCertificate M (hbd x) hrun hhalt hclen []
    have hbwd_eq : bwd (x, y) =
        MultiTapeCTM.binaryCertificate 1 (MultiTapeCTM.padCertificate (clock.eval x.length) choices)
          := by
      dsimp only [bwd]
      rw [fillBinaryCert_eq, hfill]
    have hidx_lt : ∀ i ∈ MultiTapeCTM.padCertificate (clock.eval x.length) choices, i < 2 ^ 1 := by
      intro i hi
      simp only [MultiTapeCTM.padCertificate, List.mem_append, List.mem_replicate] at hi
      rcases hi with hi | ⟨_, rfl⟩
      · exact M.runBranch_indices_lt (hbd x) hrun i hi
      · decide
    have hpad_len : (MultiTapeCTM.padCertificate (clock.eval x.length) choices).length =
        clock.eval x.length := by
      simp [MultiTapeCTM.padCertificate, Nat.add_sub_of_le hclen]
    have hblen : (bwd (x, y)).length = clock.eval x.length * 1 := by
      rw [hbwd_eq, MultiTapeCTM.length_binaryCertificate hidx_lt, hpad_len]
    have hbi : MultiTapeCTM.binaryIndices (clock.eval x.length) 1 (bwd (x, y)) =
        MultiTapeCTM.padCertificate (clock.eval x.length) choices := by
      rw [hbwd_eq]
      have hbi0 := MultiTapeCTM.binaryIndices_binaryCertificate hidx_lt
      rwa [hpad_len] at hbi0
    have hv : Vpad (x, w) = true := (hVpad_iff x w).mpr ⟨y, hgy, rfl⟩
    have hcheck : MultiTapeCTM.Checker.checkBinary M 1 true (x, bwd (x, y)) = true := by
      rw [MultiTapeCTM.Checker.checkBinary_eq_certificateAccepts M (by decide) true x hblen, hbi]
      unfold MultiTapeCTM.certificateAccepts MultiTapeCTM.padCertificate
      rw [M.decodeCertificate_append_replicate hrun hhalt]
      simp only [Option.any_some, beq_true, beq_iff_eq, hout, hv]
      rfl
    have hround : fwd (x, bwd (x, y)) = y := by
      dsimp only [fwd]
      rw [extractBinaryBits_eq]
      have hblen' : (bwd (x, y)).length = clock.eval x.length := by simpa using hblen
      rw [hblen', hbi]
      unfold MultiTapeCTM.padCertificate
      rw [extractBitsCfg_append_replicate M hrun hhalt, hext, unframe_padWord]
    exact ⟨⟨hblen, hcheck⟩, hround⟩
  have hleft : ∀ x r, machinePathSearch M clock 1 x r → bwd (x, fwd (x, r)) = r := by
    intro x r hr
    have hrlen : r.length = clock.eval x.length * 1 := hr.1
    have hcb := hr.2
    rw [MultiTapeCTM.Checker.checkBinary_eq_certificateAccepts M (by decide) true x hrlen] at hcb
    unfold MultiTapeCTM.certificateAccepts at hcb
    cases hdec : M.decodeCertificate (Cfg.init M.initial x)
        (MultiTapeCTM.binaryIndices (clock.eval x.length) 1 r) with
    | none =>
      rw [hdec] at hcb
      simp at hcb
    | some res =>
      rcases res with ⟨choices, final⟩
      simp only [hdec, Option.any_some, beq_true, beq_iff_eq] at hcb
      obtain ⟨hrun, hhalt, hword⟩ := M.decodeCertificate_sound hdec
      obtain ⟨_, hout⟩ := (hspec x).2.2 choices final hrun hhalt
      have hv : Vpad (x, extractBitsCfg M (Cfg.init M.initial x) choices) = true := by
        have hout' : encBool (Vpad (x, extractBitsCfg M (Cfg.init M.initial x) choices)) = [true] :=
          hout.symm.trans hcb
        cases hb : Vpad (x, extractBitsCfg M (Cfg.init M.initial x) choices) with
        | true => rfl
        | false =>
          rw [hb] at hout'
          change [false] = [true] at hout'
          cases hout'
      have hrlen' : r.length = clock.eval x.length := by simpa using hrlen
      have hext_eq : extractBinaryBits M (x, r) =
          extractBitsCfg M (Cfg.init M.initial x) choices := by
        rw [extractBinaryBits_eq, hrlen', hword, extractBitsCfg_append_replicate M hrun hhalt]
      obtain ⟨y, _, hy_eq⟩ := (hVpad_iff x _).mp hv
      have hpad_fwd : Cslib.BitString.padWord (p.eval x.length) (fwd (x, r)) =
          extractBitsCfg M (Cfg.init M.initial x) choices := by
        dsimp only [fwd]
        rw [hext_eq, hy_eq, unframe_padWord]
      have hclen : choices.length ≤ clock.eval x.length := by
        have hl := congrArg List.length hword
        simp only [MultiTapeCTM.length_binaryIndices, List.length_append,
          List.length_replicate] at hl
        omega
      dsimp only [bwd]
      rw [hpad_fwd, fillBinaryCert_eq]
      have hfill : fillCfg M (clock.eval x.length) (Cfg.init M.initial x)
          (extractBitsCfg M (Cfg.init M.initial x) choices) =
          MultiTapeCTM.padCertificate (clock.eval x.length) choices := by
        simpa only [List.append_nil] using
          fillCfg_extractBitsCfg_eq_padCertificate M (hbd x) hrun hhalt hclen []
      rw [hfill]
      have hpad_eq : MultiTapeCTM.padCertificate (clock.eval x.length) choices =
          MultiTapeCTM.binaryIndices (clock.eval x.length) 1 r := by
        simpa only [MultiTapeCTM.padCertificate, MultiTapeCTM.length_binaryIndices] using hword.symm
      rw [hpad_eq]
      exact MultiTapeCTM.binaryCertificate_binaryIndices hrlen
  obtain ⟨hdom, h1T, hdomSec, h1TSec⟩ := searchEquivs_of_polyTime_bij hM_fnp hg fwd bwd
    hfwd_pt hbwd_pt hfwd_rel (fun x y hgy => (hbwd_spec x y hgy).1)
    hleft (fun x y hgy => (hbwd_spec x y hgy).2)
  refine ⟨k, State, hFin, M, clock, hnon, hbd, fun x => (hspec x).1, hdom, h1T, hdomSec, h1TSec,
    fun x => ?_⟩
  rw [acceptCount_eq_card_machinePathSearch M clock (width := 1) (by decide)
    (by simpa using hbd) x]
  refine Nat.card_congr
    { toFun := fun r => ⟨fwd (x, List.ofFn r.1), hfwd_rel x _ r.2⟩
      invFun := fun y =>
        ⟨Cslib.BitString.ofList (clock.eval x.length * 1) (bwd (x, y.1)), by
          have hb := (hbwd_spec x y.1 y.2).1
          rwa [Cslib.BitString.ofFn_ofList hb.1]⟩
      left_inv := fun r => by
        apply Subtype.ext
        apply List.ofFn_injective
        dsimp only
        have hb := (hbwd_spec x _ (hfwd_rel x _ r.2)).1
        rw [Cslib.BitString.ofFn_ofList hb.1, hleft x _ r.2]
      right_inv := fun y => by
        apply Subtype.ext
        dsimp only
        have hb := (hbwd_spec x y.1 y.2).1
        rw [Cslib.BitString.ofFn_ofList hb.1, (hbwd_spec x y.1 y.2).2] }

end Definition211

section MachineRemarks

/-- **Remark 4.7 (interpretation as machines)**: Given a 1-paddable language `A` accepted by a
polynomial-time counting machine `M₁` and a second machine `M₂` accepting `B`, there exists a
nonblocking fanout-`≤ 2` polynomial-time machine `M` such that:
1. `M` decides `A` (i.e., `0 < M.acceptCount ↔ x ∈ A` and `dom(f_M) = A`);
2. finding an accepting path in `M` is `1-T` equivalent to finding an accepting path in `M₁`;
3. under the sharp guards `B.Nonempty` and `Bᶜ.Nonempty`, testing whether `M` has a second
   accepting path is many-one equivalent to deciding `B`;
4. finding a second accepting path in `M` is `1-T` equivalent to finding an accepting path in `M₂`.
-/
theorem remark_4_7 {k₁ k₂ : ℕ} {State₁ State₂ : Type} [Finite State₁] [Finite State₂]
    (M₁ : MultiTapeCTM k₁ Bool State₁) (clock₁ : Polynomial ℕ) {width₁ : ℕ} (hw₁ : 0 < width₁)
    (hbd₁ : ∀ x (cfg : Cfg k₁ Bool State₁ x), (M₁.actions cfg).length ≤ 2 ^ width₁)
    (M₂ : MultiTapeCTM k₂ Bool State₂) (clock₂ : Polynomial ℕ) {width₂ : ℕ} (hw₂ : 0 < width₂)
    (hbd₂ : ∀ x (cfg : Cfg k₂ Bool State₂ x), (M₂.actions cfg).length ≤ 2 ^ width₂)
    {A : Set (List Bool)} (hA_pad : IsOnePaddable A)
    (hM₁_acc : ∀ x, 0 < M₁.acceptCount (clock₁.eval x.length) (Cfg.init M₁.initial x) ↔ x ∈ A) :
    let B : Set (List Bool) :=
      {x | 0 < M₂.acceptCount (clock₂.eval x.length) (Cfg.init M₂.initial x)}
    ∃ (k : ℕ) (State : Type) (_ : Finite State) (M : MultiTapeCTM k Bool State)
      (clock : Polynomial ℕ),
      M.Nonblocking ∧
      (∀ x (cfg : Cfg k Bool State x), (M.actions cfg).length ≤ 2) ∧
      (∀ x, M.HaltsWithin (clock.eval x.length) (Cfg.init M.initial x)) ∧
      (∀ x, 0 < M.acceptCount (clock.eval x.length) (Cfg.init M.initial x) ↔ x ∈ A) ∧
      OneTuringSearchEquiv (machinePathSearch M clock 1) (machinePathSearch M₁ clock₁ width₁) ∧
      (B.Nonempty → Bᶜ.Nonempty →
        ManyOneEquiv (dom (additionalSolution 1 (machinePathSearch M clock 1))) B) ∧
      OneTuringSearchEquiv (additionalSolution 1 (machinePathSearch M clock 1))
        (machinePathSearch M₂ clock₂ width₂) := by
  intro B
  let f₁ := machinePathSearch M₁ clock₁ width₁
  let f₂ := machinePathSearch M₂ clock₂ width₂
  have hf₁ : f₁ ∈ FNPClass := machinePathSearch_mem_FNP M₁ clock₁ width₁
  have hf₂ : f₂ ∈ FNPClass := machinePathSearch_mem_FNP M₂ clock₂ width₂
  have hdom₁ : dom f₁ = A := by
    ext x
    rw [mem_dom_machinePathSearch_iff_acceptCount_pos M₁ clock₁ hw₁ hbd₁ x, hM₁_acc x]
  have hdom₂ : dom f₂ = B := by
    ext x
    exact mem_dom_machinePathSearch_iff_acceptCount_pos M₂ clock₂ hw₂ hbd₂ x
  obtain ⟨p, hp⟩ := hA_pad
  have hp₁ : IsOnePaddableVia (dom f₁) p := hdom₁.symm ▸ hp
  let C := betaRel p f₁ f₂
  have hC : C ∈ FNPClass := betaRel_mem_FNP hf₁ hf₂ hp.1
  obtain ⟨k, State, hFin, M, clock, hnon, hbd, hhalt, hdomM, h1TM, hdomSecM, h1TSecM, _⟩ :=
    exists_machineOfSearch hC
  refine ⟨k, State, hFin, M, clock, hnon, hbd, hhalt, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [← mem_dom_machinePathSearch_iff_acceptCount_pos M clock (width := 1) (by decide)
      (by simpa using hbd) x, hdomM, theorem_4_6_1 hp₁, hdom₁]
  · exact h1TM.trans (theorem_4_6_2 hf₁ hf₂ hp₁)
  · intro hb_ne hb_c
    rw [← hdom₂] at hb_ne hb_c ⊢
    exact hdomSecM.trans (theorem_4_6_3 hf₁ hf₂ hp.1 hb_ne hb_c)
  · exact h1TSecM.trans (theorem_4_6_4 hf₁ hf₂ hp.1)

/-- Sharpness of the non-universality guard `Bᶜ.Nonempty` in Remark 4.7 (3): for ANY finite-state
polynomial-time counting machine `M`, the second-path existence domain `dom((f_M)_[1])` can never
many-one reduce to `B = Σ*`. -/
theorem remark_4_7_3_counterexample {k : ℕ} {State : Type} [Finite State]
    (M : MultiTapeCTM k Bool State) (clock : Polynomial ℕ) (width : ℕ) :
    ¬ ManyOneEquiv (dom (additionalSolution 1 (machinePathSearch M clock width))) Set.univ := by
  intro h
  exact not_dom_additionalSolution_eq_univ 1 (machinePathSearch_mem_FNP M clock width)
    (eq_univ_of_manyOneReducible_univ rfl h.1)

/-- **Remark 4.10 (interpretation as machines)**: Under the hypotheses of Remark 4.7 when `M₂`
always has at least one accepting path on every input, there exists a nonblocking fanout-`≤ 2`
polynomial-time machine `M` satisfying Remark 4.7 (1), (2), (4) such that additionally:
- `(f_M)_[1]t ∈ TFNP`; and
- whenever `M` accepts on an input `x`, it has at least two accepting paths on `x`. -/
theorem remark_4_10 {k₁ k₂ : ℕ} {State₁ State₂ : Type} [Finite State₁] [Finite State₂]
    (M₁ : MultiTapeCTM k₁ Bool State₁) (clock₁ : Polynomial ℕ) {width₁ : ℕ} (hw₁ : 0 < width₁)
    (hbd₁ : ∀ x (cfg : Cfg k₁ Bool State₁ x), (M₁.actions cfg).length ≤ 2 ^ width₁)
    (M₂ : MultiTapeCTM k₂ Bool State₂) (clock₂ : Polynomial ℕ) {width₂ : ℕ} (hw₂ : 0 < width₂)
    (hbd₂ : ∀ x (cfg : Cfg k₂ Bool State₂ x), (M₂.actions cfg).length ≤ 2 ^ width₂)
    {A : Set (List Bool)} (hA_pad : IsOnePaddable A)
    (hM₁_acc : ∀ x, 0 < M₁.acceptCount (clock₁.eval x.length) (Cfg.init M₁.initial x) ↔ x ∈ A)
    (hM₂_tot : ∀ x, 0 < M₂.acceptCount (clock₂.eval x.length) (Cfg.init M₂.initial x)) :
    ∃ (k : ℕ) (State : Type) (_ : Finite State) (M : MultiTapeCTM k Bool State)
      (clock : Polynomial ℕ),
      M.Nonblocking ∧
      (∀ x (cfg : Cfg k Bool State x), (M.actions cfg).length ≤ 2) ∧
      (∀ x, M.HaltsWithin (clock.eval x.length) (Cfg.init M.initial x)) ∧
      (∀ x, 0 < M.acceptCount (clock.eval x.length) (Cfg.init M.initial x) ↔ x ∈ A) ∧
      OneTuringSearchEquiv (machinePathSearch M clock 1) (machinePathSearch M₁ clock₁ width₁) ∧
      OneTuringSearchEquiv (additionalSolution 1 (machinePathSearch M clock 1))
        (machinePathSearch M₂ clock₂ width₂) ∧
      totalAdditionalSolution 1 (machinePathSearch M clock 1) ∈ TFNPClass ∧
      (∀ x, 0 < M.acceptCount (clock.eval x.length) (Cfg.init M.initial x) →
        2 ≤ M.acceptCount (clock.eval x.length) (Cfg.init M.initial x)) := by
  let f₁ := machinePathSearch M₁ clock₁ width₁
  let f₂ := machinePathSearch M₂ clock₂ width₂
  have hf₁ : f₁ ∈ FNPClass := machinePathSearch_mem_FNP M₁ clock₁ width₁
  have hf₂ : f₂ ∈ TFNPClass := mem_TFNP.mpr ⟨machinePathSearch_mem_FNP M₂ clock₂ width₂, fun x =>
    (mem_dom_machinePathSearch_iff_acceptCount_pos M₂ clock₂ hw₂ hbd₂ x).mpr (hM₂_tot x)⟩
  have hdom₁ : dom f₁ = A := by
    ext x
    rw [mem_dom_machinePathSearch_iff_acceptCount_pos M₁ clock₁ hw₁ hbd₁ x, hM₁_acc x]
  obtain ⟨p, hp⟩ := hA_pad
  have hp₁ : IsOnePaddableVia (dom f₁) p := hdom₁.symm ▸ hp
  let C := betaRel p f₁ f₂
  have hC : C ∈ FNPClass := betaRel_mem_FNP hf₁ hf₂.1 hp.1
  have hC_tot : totalAdditionalSolution 1 C ∈ TFNPClass := corollary_4_9 hf₁ hf₂ hp.1
  obtain ⟨k, State, hFin, M, clock, hnon, hbd, hhalt, hdomM, h1TM, hdomSecM, h1TSecM, hcardM⟩ :=
    exists_machineOfSearch hC
  have hM_two : ∀ x, 0 < M.acceptCount (clock.eval x.length) (Cfg.init M.initial x) →
      2 ≤ M.acceptCount (clock.eval x.length) (Cfg.init M.initial x) := by
    intro x hpos
    have hxm : x ∈ dom (machinePathSearch M clock 1) :=
      (mem_dom_machinePathSearch_iff_acceptCount_pos M clock (width := 1) (by decide)
        (by simpa using hbd) x).mpr hpos
    rw [hdomM] at hxm
    obtain ⟨y₁, hy₁⟩ := hxm
    have htot := hC_tot.2 (tupleEncode x [y₁])
    obtain ⟨y₂, hy₂⟩ := htot
    rcases hy₂ with hadd | ⟨⟨x', ys', hu, _, hbad⟩, _⟩ | ⟨hnot, _⟩
    · obtain ⟨x', ys', hu, _, _, hne, _, hy₂C⟩ := hadd
      rcases Prod.mk.inj (tupleEncode_injective hu) with ⟨rfl, rfl⟩
      have hne' : y₁ ≠ y₂ := fun heq => hne (by simp [heq])
      rw [hcardM x]
      have hfin : Finite {y : List Bool // C x y} := by
        obtain ⟨⟨pC, hpC⟩, _⟩ := mem_FNP.mp hC
        let hsub : {y : List Bool // C x y} → {l : List Bool // l.length ≤ pC.eval x.length} :=
          fun y => ⟨y.1, by simpa [encBits_apply] using hpC x y.1 y.2⟩
        have hinj : Function.Injective hsub := fun a b h => Subtype.ext (Subtype.mk.inj h)
        have : Finite {l : List Bool // l.length ≤ pC.eval x.length} := by
          have : Set.Finite {l : List Bool | l.length ≤ pC.eval x.length} := by
            have hfin_k : ∀ n : ℕ, Set.Finite {l : List Bool | l.length = n} := fun n => by
              have hsurj : Set.SurjOn List.ofFn Set.univ {l : List Bool | l.length = n} :=
                fun l hl => ⟨Cslib.BitString.ofList n l, Set.mem_univ _,
                  Cslib.BitString.ofFn_ofList hl⟩
              exact Set.Finite.of_surjOn List.ofFn hsurj Set.finite_univ
            have hunion : {l : List Bool | l.length ≤ pC.eval x.length} =
                ⋃ n ∈ Set.Iic (pC.eval x.length), {l : List Bool | l.length = n} := by
              ext l; simp
            rw [hunion]
            exact (Set.finite_Iic _).biUnion fun n _ => hfin_k n
          exact this.to_subtype
        exact Finite.of_injective hsub hinj
      classical
      have := Fintype.ofFinite {y : List Bool // C x y}
      rw [Nat.card_eq_fintype_card]
      have hpair : ({⟨y₁, hy₁⟩, ⟨y₂, hy₂C⟩} : Finset {y : List Bool // C x y}).card = 2 := by
        rw [Finset.card_pair]
        intro h
        exact hne' (congrArg Subtype.val h)
      exact hpair ▸ Finset.card_le_univ _
    · rcases Prod.mk.inj (tupleEncode_injective hu) with ⟨rfl, rfl⟩
      exact (hbad ⟨List.nodup_singleton _, by simpa using hy₁⟩).elim
    · exact (hnot ⟨x, [y₁], rfl, rfl⟩).elim
  refine ⟨k, State, hFin, M, clock, hnon, hbd, hhalt, ?_, h1TM.trans (theorem_4_6_2 hf₁ hf₂.1 hp₁),
    h1TSecM.trans (theorem_4_6_4 hf₁ hf₂.1 hp.1), ?_, hM_two⟩
  · intro x
    rw [← mem_dom_machinePathSearch_iff_acceptCount_pos M clock (width := 1) (by decide)
      (by simpa using hbd) x, hdomM, theorem_4_6_1 hp₁, hdom₁]
  · refine totalAdditionalSolution_mem_TFNP 1 (machinePathSearch_mem_FNP M clock 1)
      fun x ys hlen _ hy => ?_
    have hy_eq : ys = [ys.headD []] := by
      cases ys with
      | nil => simp at hlen
      | cons a t =>
        cases t with
        | nil => simp
        | cons _ _ => simp at hlen
    have hfirst : machinePathSearch M clock 1 x (ys.headD []) := hy _ (by rw [hy_eq]; simp)
    have hpos : 0 < M.acceptCount (clock.eval x.length) (Cfg.init M.initial x) :=
      (mem_dom_machinePathSearch_iff_acceptCount_pos M clock (width := 1) (by decide)
        (by simpa using hbd) x).mp ⟨_, hfirst⟩
    obtain ⟨r₁, r₂, hne, hr₁, hr₂⟩ :=
      (two_le_acceptCount_iff_exists_two_paths M clock (width := 1) (by decide)
        (by simpa using hbd) x).mp (hM_two x hpos)
    by_cases h1 : r₁ = ys.headD []
    · refine ⟨r₂, ?_, hr₂⟩
      rw [hy_eq, List.mem_singleton]
      exact fun heq => hne (h1.trans heq.symm)
    · refine ⟨r₁, ?_, hr₁⟩
      rw [hy_eq, List.mem_singleton]
      exact h1

end MachineRemarks

end Papers.lipics_mfcs_2025_43
