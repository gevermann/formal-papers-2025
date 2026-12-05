module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Augusto Rizzi Salvadori, "$Δ$-Nets:
   Interaction-Based System for Optimal Parallel $λ$-Reduction", arXiv:2505.20314,
   https://arxiv.org/abs/2505.20314. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_20314.AffineCanonical

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup

/-!
# $\Delta A$-Nets: `AffNet` Step Infrastructure and Fan–Fan Annihilation

This module provides shared transport, dead-wrapping, and `applySpec` infrastructure for
$\Delta A$-reductions together with `AffNet` preservation under fan–fan annihilation (`fanAnn`).
The four pure-canonicalization rules (`eraAnn`, `fvarEra`, `fanEra`, `fanDecay`) and the unified
5-rule theorem `affRootedNet_of_deltaAStepWith` are proved in `AffineStepDecay`.

## Main definitions

- `wrapDeads`: wrap a list of dead `AffTerm` subterms around a head term.

## Main results

- `applySpec_unwire_only`, `applySpec_fan_split_erasers`: closed-form characterizations of
  `applySpec` for 2-node unwiring and 1-fan-to-2-eraser rules.
- `affNet_dead_arg_deads_lift`, `affNet_wrapDeads_lift`: lifting local rewrites across dead
  wrappers.
- `affNet_of_annSpec_activePair`: `AffNet` preservation under `fanAnn` with `DirectBeta`
  or equality on `liveTerm`.
-/

public section

namespace Papers.arxiv_2505_20314

open Cslib
open Cslib.LambdaCalculus.LocallyNameless.Untyped
open Cslib.LambdaCalculus.LocallyNameless.Untyped.Term

universe u

/-! ### Common Transport, `wrapDeads`, and `applySpec` Helpers -/

/-- Any port whose node lies in `N.nodes` has mate whose node also lies in `N.nodes`. -/
theorem mate_fst_mem_nodes {Var : Type u} (N : DeltaNet Var) {x : Port}
    (hx : x.1 ∈ N.nodes) : (N.mate x).1 ∈ N.nodes := by
  by_cases hL : N.livePort x
  · exact (N.mate_live x hL.1 hL.2).1
  · rw [N.mate_dead x hL]; exact hx

/-- Eraser–eraser annihilation `annSpec a b 0` is symmetric in `a` and `b`. -/
theorem applySpec_annSpec0_symm {Var : Type u} {N : DeltaNet Var} {a b : ℕ}
    (hv₁ : ValidSpec N (annSpec a b 0)) (hv₂ : ValidSpec N (annSpec b a 0)) :
    applySpec N (annSpec a b 0) hv₁ = applySpec N (annSpec b a 0) hv₂ := by
  apply DeltaNet.ext
  · simp [applySpec_nodes, Finset.pair_comm]
  · funext v; simp [applySpec_kind]
  · funext x
    simp only [applySpec_mate, unionWiring_eval, annSpec_gluePairs, annSpec_boundaryMap,
      annSpec_internalWires, annSpec_unwireEdges, pairPorts_nil, List.toFinset_nil,
      Finset.notMem_empty, ↓reduceIte, swapList_nil, conjWiring_fst, Equiv.refl_symm,
      Equiv.refl_apply, List.range_zero, List.map_nil, glueList_nil, List.foldl_cons,
      List.foldl_nil, unwireOne_eval]
    by_cases h1 : x = (a, 0) <;> by_cases h2 : x = (b, 0) <;> simp [h1, h2]
  · simp [applySpec_loops]

/-- Wrap a list of dead `AffTerm` arguments around `body`. -/
@[expose] def wrapDeads {Var : Type u} (body : AffTerm Var) : List (AffTerm Var) → AffTerm Var
  | [] => body
  | d :: ds => .dead (wrapDeads body ds) d

/-- `wrapDeads` on the empty list is the body itself. -/
@[simp] theorem wrapDeads_nil {Var : Type u} (body : AffTerm Var) :
    wrapDeads body [] = body := rfl

/-- `wrapDeads` on a cons list wraps one outer `.dead` layer. -/
@[simp] theorem wrapDeads_cons {Var : Type u} (body d : AffTerm Var) (ds : List (AffTerm Var)) :
    wrapDeads body (d :: ds) = .dead (wrapDeads body ds) d := rfl

/-- `LiveNoEra` ignores outer `wrapDeads` wrappers. -/
theorem liveNoEra_wrapDeads {Var : Type u} (body : AffTerm Var) (ds : List (AffTerm Var)) :
    LiveNoEra (wrapDeads body ds) ↔ LiveNoEra body := by
  induction ds with
  | nil => rfl
  | cons _ _ ih => exact ih

/-- `liveTerm` ignores outer `wrapDeads` wrappers. -/
theorem liveTerm_wrapDeads {Var : Type u} (body : AffTerm Var) (ds : List (AffTerm Var)) :
    liveTerm (wrapDeads body ds) = liveTerm body := by
  induction ds with
  | nil => rfl
  | cons _ _ ih => exact ih

/-- Bound-variable count across `wrapDeads`. -/
theorem countBVarAff_wrapDeads {Var : Type u} (body : AffTerm Var)
    (ds : List (AffTerm Var)) (k : ℕ) :
    countBVarAff k (wrapDeads body ds) =
      countBVarAff k body + (ds.map (countBVarAff k)).sum := by
  induction ds with
  | nil => simp [wrapDeads]
  | cons d tl ih =>
    simp only [wrapDeads, countBVarAff_dead, ih, List.map_cons, List.sum_cons]
    omega

/-- Float a list of dead wrappers out of the left child of `app`. -/
theorem affNet_float_app_left_deads {Var : Type u} {N : DeltaNet Var}
    {entry : Port} {env : List Port} {M R : AffTerm Var} :
    ∀ {ds : List (AffTerm Var)} {V : Finset ℕ},
      AffNet N V entry env (.app (wrapDeads M ds) R) →
      AffNet N V entry env (wrapDeads (.app M R) ds)
  | [], _, h => h
  | _ :: _, _, h => by
    have hf := affNet_float_app_left h
    cases hf with
    | dead he hk heB heA hdisj hB hA =>
      exact AffNet.dead he hk heB heA hdisj (affNet_float_app_left_deads hB) hA

/-- Push an outer `dead` argument inside a `wrapDeads` stack. -/
theorem affNet_wrapDeads_comm_head_inv {Var : Type u} {N : DeltaNet Var}
    {entry : Port} {env : List Port} {body a : AffTerm Var} :
    ∀ {ds : List (AffTerm Var)} {V : Finset ℕ},
      AffNet N V entry env (.dead (wrapDeads body ds) a) →
      AffNet N V entry env (wrapDeads (.dead body a) ds)
  | [], _, h => h
  | _ :: _, _, h => by
    have hc := affNet_dead_comm h
    cases hc with
    | dead he hk heB heA hdisj hB hA =>
      exact AffNet.dead he hk heB heA hdisj (affNet_wrapDeads_comm_head_inv hB) hA

/-- Float a list of dead wrappers with `countBVarAff 0 = 0` out of `abs`. -/
theorem affNet_float_abs_deads_zero {Var : Type u} {N : DeltaNet Var}
    {entry : Port} {env : List Port} {body : AffTerm Var} :
    ∀ {ds : List (AffTerm Var)} {V : Finset ℕ},
      (∀ d ∈ ds, countBVarAff 0 d = 0) →
      AffNet N V entry env (.abs (wrapDeads body ds)) →
      (∀ p ∈ env, p.1 ∉ V) →
      AffNet N V entry env (wrapDeads (.abs body) (ds.map (dbSubstAff 0 .era)))
  | [], _, _, h, _ => h
  | d :: ds, _, h0s, h, henv => by
    have hd0 : countBVarAff 0 d = 0 := h0s d List.mem_cons_self
    have hf := affNet_float_abs h hd0 henv
    cases hf with
    | dead he hk heB heA hdisj hB hA =>
      have henvB : ∀ p ∈ env, p.1 ∉ _ := fun p hp hpB ↦
        henv p hp (Finset.mem_insert_of_mem (Finset.mem_union_left _ hpB))
      exact AffNet.dead he hk heB heA hdisj
        (affNet_float_abs_deads_zero (fun x hx ↦ h0s x (List.mem_cons_of_mem _ hx)) hB henvB) hA

/-- Peel all outer `dead` wrappers from an `AffTerm` into a non-`dead` head and list of deads. -/
theorem affNet_peel_deads {Var : Type u} {N : DeltaNet Var}
    {V : Finset ℕ} {entry : Port} {env : List Port} {T : AffTerm Var}
    (h : AffNet N V entry env T) :
    ∃ (head : AffTerm Var) (ds : List (AffTerm Var)),
      (∀ b a, head ≠ .dead b a) ∧ T = wrapDeads head ds := by
  induction T generalizing V with
  | bvar _ => exact ⟨_, [], fun _ _ hc ↦ (by cases hc), rfl⟩
  | fvar _ => exact ⟨_, [], fun _ _ hc ↦ (by cases hc), rfl⟩
  | era => exact ⟨_, [], fun _ _ hc ↦ (by cases hc), rfl⟩
  | app _ _ => exact ⟨_, [], fun _ _ hc ↦ (by cases hc), rfl⟩
  | abs _ => exact ⟨_, [], fun _ _ hc ↦ (by cases hc), rfl⟩
  | dead b a ihb _ =>
    cases h with
    | dead _ _ _ _ _ hB _ =>
      obtain ⟨head, ds, hne, rfl⟩ := ihb hB
      exact ⟨head, a :: ds, hne, rfl⟩

/-- Extract the inner `AffNet` for the head of a `wrapDeads` stack on a subset `V₀ ⊆ V`. -/
theorem affNet_wrapDeads_head {Var : Type u} {N : DeltaNet Var}
    {entry : Port} {env : List Port} {head : AffTerm Var} :
    ∀ {ds : List (AffTerm Var)} {V : Finset ℕ},
      AffNet N V entry env (wrapDeads head ds) →
      ∃ V₀ ⊆ V, AffNet N V₀ entry env head
  | [], V, h => ⟨V, Finset.Subset.refl _, h⟩
  | _ :: _, _, h => by
    cases h with
    | dead _ _ _ _ _ hB _ =>
      obtain ⟨V₀, hsub, h0⟩ := affNet_wrapDeads_head hB
      exact ⟨V₀, fun x hx ↦ Finset.mem_insert_of_mem (Finset.mem_union_left _ (hsub hx)), h0⟩

/-- Frame-transport an `AffNet` disjoint from an active region `V_act`. -/
theorem affNet_reentry_out {Var : Type u} {N N' : DeltaNet Var}
    {W V_act S_rem S_add : Finset ℕ} {e : Port} {env : List Port} {U : AffTerm Var}
    (h : AffNet N W e env U)
    (henv_W : ∀ p ∈ env, p.1 ∉ W)
    (hnodes : N'.nodes = (N.nodes \ S_rem) ∪ S_add)
    (hsub : S_rem ⊆ V_act)
    (hkind : ∀ v ∈ N.nodes \ S_rem, N'.kind v = N.kind v)
    (hout : ∀ x : Port, x.1 ∈ N.nodes → x.1 ∉ V_act → (N.mate x).1 ∉ V_act →
      N'.mate x = N.mate x)
    (hdisj : Disjoint W V_act) (he_in : e.1 ∈ N.nodes) (he_out : e.1 ∉ V_act)
    (henv_out : ∀ p ∈ env, p.1 ∉ V_act) :
    AffNet N' W e env U := by
  have hw_sdiff : ∀ w ∈ W, w ∈ N.nodes \ S_rem := fun w hw ↦
    Finset.mem_sdiff.2 ⟨affNet_subset_nodes h hw,
      fun hsr ↦ Finset.disjoint_left.1 hdisj hw (hsub hsr)⟩
  refine affNet_reentry h henv_W
    (fun w hw ↦ by rw [hnodes]; exact Finset.mem_union_left _ (hw_sdiff w hw))
    (fun w hw ↦ hkind w (hw_sdiff w hw))
    (hout e he_in he_out (by
      rcases affNet_top_mate h with h1 | h2
      · exact Finset.disjoint_left.1 hdisj h1
      · exact henv_out _ h2))
    (fun w hw j hj _ ↦ hout (w, j) (affNet_subset_nodes h hw)
      (Finset.disjoint_left.1 hdisj hw) (by
        rcases affNet_mate_mem h (p := (w, j)) hw hj with h1 | h2 | h3
        · rw [h1]; exact he_out
        · exact Finset.disjoint_left.1 hdisj h2
        · exact henv_out _ h3))

/-- Lift a local rewrite on the head of a `wrapDeads` stack across all outer dead wrappers. -/
theorem affNet_wrapDeads_lift {Var : Type u} {N N' : DeltaNet Var}
    {entry : Port} {env : List Port} {head head' : AffTerm Var}
    {S_rem S_add : Finset ℕ}
    (hnodes : N'.nodes = (N.nodes \ S_rem) ∪ S_add)
    (hkind : ∀ v ∈ N.nodes \ S_rem, N'.kind v = N.kind v)
    (hadd_fresh : ∀ v ∈ S_add, v ∉ N.nodes) :
    ∀ {ds : List (AffTerm Var)} {V : Finset ℕ},
      AffNet N V entry env (wrapDeads head ds) →
      (∀ p ∈ env, p.1 ∉ V) →
      (∀ {V₀ : Finset ℕ}, V₀ ⊆ V → AffNet N V₀ entry env head →
        (∀ x : Port, x.1 ∈ N.nodes → x.1 ∉ V₀ → (N.mate x).1 ∉ V₀ → N'.mate x = N.mate x) ∧
        S_rem ⊆ V₀ ∧
        AffNet N' ((V₀ \ S_rem) ∪ S_add) entry env head') →
      ∃ V₀ ⊆ V,
        S_rem ⊆ V₀ ∧
        (∀ x : Port, x.1 ∈ N.nodes → x.1 ∉ V₀ → (N.mate x).1 ∉ V₀ → N'.mate x = N.mate x) ∧
        AffNet N' ((V \ S_rem) ∪ S_add) entry env (wrapDeads head' ds)
  | [], V, h, _, hbase => by
    obtain ⟨hout, hsub, h'⟩ := hbase (Finset.Subset.refl _) h
    exact ⟨V, Finset.Subset.refl _, hsub, hout, h'⟩
  | d :: ds, _, h, henv, hbase => by
    cases h with
    | @dead _ _ _ _ ed VB VA hed hke hedB hedA hdisj hB hA =>
      have henvB : ∀ p ∈ env, p.1 ∉ VB := fun p hp hpB ↦
        henv p hp (Finset.mem_insert_of_mem (Finset.mem_union_left _ hpB))
      obtain ⟨V₀, hV0_sub, hSrem, hout, hB'⟩ :=
        affNet_wrapDeads_lift hnodes hkind hadd_fresh hB henvB
          (fun hsub h0 ↦ hbase
            (fun x hx ↦ Finset.mem_insert_of_mem (Finset.mem_union_left _ (hsub hx))) h0)
      have hed_not_V0 : ed ∉ V₀ := fun h ↦ hedB (hV0_sub h)
      have hdisj_AV0 : Disjoint VA V₀ :=
        Finset.disjoint_of_subset_right hV0_sub hdisj.symm
      have hed_sdiff : ed ∈ N.nodes \ S_rem :=
        Finset.mem_sdiff.2 ⟨hed, fun h ↦ hed_not_V0 (hSrem h)⟩
      have hed_N' : ed ∈ N'.nodes := by rw [hnodes]; exact Finset.mem_union_left _ hed_sdiff
      have hed_not_add : ed ∉ S_add := fun h ↦ hadd_fresh ed h hed
      have hA' : AffNet N' VA (ed, 0) env d :=
        affNet_reentry_out hA
          (fun p hp hpA ↦ henv p hp (Finset.mem_insert_of_mem (Finset.mem_union_right _ hpA)))
          hnodes hSrem hkind hout hdisj_AV0 hed hed_not_V0
          (fun p hp hp0 ↦ henvB p hp (hV0_sub hp0))
      have hdisj_A_add : Disjoint VA S_add := by
        rw [Finset.disjoint_left]
        intro x hxA hxAdd
        exact hadd_fresh x hxAdd (affNet_subset_nodes hA hxA)
      have hSet : ((insert ed (VB ∪ VA)) \ S_rem) ∪ S_add =
          insert ed (((VB \ S_rem) ∪ S_add) ∪ VA) := by
        ext x
        simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert]
        constructor
        · rintro (⟨rfl | h1 | h2, hnr⟩ | hadd)
          · exact Or.inl rfl
          · exact Or.inr (Or.inl (Or.inl ⟨h1, hnr⟩))
          · exact Or.inr (Or.inr h2)
          · exact Or.inr (Or.inl (Or.inr hadd))
        · rintro (rfl | (⟨h1, hnr⟩ | hadd) | h2)
          · exact Or.inl ⟨Or.inl rfl, fun h ↦ hed_not_V0 (hSrem h)⟩
          · exact Or.inl ⟨Or.inr (Or.inl h1), hnr⟩
          · exact Or.inr hadd
          · exact Or.inl ⟨Or.inr (Or.inr h2),
              fun h ↦ Finset.disjoint_left.1 hdisj_AV0 h2 (hSrem h)⟩
      refine ⟨V₀, fun x hx ↦ Finset.mem_insert_of_mem (Finset.mem_union_left _ (hV0_sub hx)),
        hSrem, hout, ?_⟩
      rw [hSet]
      exact AffNet.dead hed_N' (by rw [hkind ed hed_sdiff, hke])
        (Finset.notMem_union.2 ⟨fun h ↦ hedB (Finset.mem_sdiff.1 h).1, hed_not_add⟩) hedA
        (Finset.disjoint_union_left.2 ⟨Finset.disjoint_of_subset_left Finset.sdiff_subset hdisj,
          hdisj_A_add.symm⟩) hB' hA'

/-- Closed-form characterization of `applySpec` for 2-node unwiring-only specs (`eraAnn`,
`fvarEra`). -/
theorem applySpec_unwire_only {Var : Type u} {N : DeltaNet Var}
    {sp : LocalSpec Var} {a b : ℕ} (hv : ValidSpec N sp)
    (hrem : sp.removed = {a, b}) (hunw : sp.unwireEdges = [((a, 0), (b, 0))])
    (hgl : sp.gluePairs = []) (hadd : sp.addedNodes = [])
    (hbmap : sp.boundaryMap = []) (hint : sp.internalWires = []) :
    let N' := applySpec N sp hv
    N'.nodes = N.nodes \ {a, b} ∧ N'.loops = N.loops ∧
    (∀ v, N'.kind v = N.kind v) ∧
    (∀ x : Port, x ≠ (a, 0) → x ≠ (b, 0) → N'.mate x = N.mate x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [applySpec_nodes, hrem, hadd]
  · simp [applySpec_loops, hgl]
  · intro v; simp [applySpec_kind, hadd]
  · intro x hxa hxb
    simp only [applySpec_mate, unionWiring_eval, hgl, hbmap, hint, pairPorts_nil,
      List.toFinset_nil, Finset.notMem_empty, ↓reduceIte, swapList_nil, conjWiring_fst,
      Equiv.refl_symm, Equiv.refl_apply, glueList_nil, hunw, List.foldl_cons, List.foldl_nil,
      unwireOne_eval, hxa, hxb, or_self]

/-- Closed-form characterization of `applySpec` for 1-fan + 1-eraser to 2-eraser rules (`fanEra`
and `fanDecay`). -/
theorem applySpec_fan_split_erasers {Var : Type u} {N : DeltaNet Var}
    {sp : LocalSpec Var} {f e base i_unw i₀ i₁ : ℕ} (hv : ValidSpec N sp)
    (hne : f ≠ e) (hu0 : i_unw ≠ i₀) (hu1 : i_unw ≠ i₁)
    (hb0 : base ∉ N.nodes) (hb1 : base + 1 ∉ N.nodes)
    (hrem : sp.removed = {f, e}) (hunw : sp.unwireEdges = [((f, i_unw), (e, 0))])
    (hgl : sp.gluePairs = [])
    (hadd : sp.addedNodes = [(base, .eraser), (base + 1, .eraser)])
    (hbmap : sp.boundaryMap = [((f, i₀), (base, 0)), ((f, i₁), (base + 1, 0))])
    (hint : sp.internalWires = []) :
    let N' := applySpec N sp hv
    N'.nodes = (N.nodes \ {f, e}) ∪ {base, base + 1} ∧ N'.loops = N.loops ∧
    N'.kind base = .eraser ∧ N'.kind (base + 1) = .eraser ∧
    (∀ v ∈ N.nodes \ {f, e}, N'.kind v = N.kind v) ∧
    N'.mate (base, 0) = (if N.mate (f, i₀) = (f, i₁) then (base + 1, 0) else N.mate (f, i₀)) ∧
    N'.mate (base + 1, 0) = (if N.mate (f, i₁) = (f, i₀) then (base, 0) else N.mate (f, i₁)) ∧
    (∀ x : Port, x.1 ∈ N.nodes → x.1 ≠ f → x.1 ≠ e →
      (N.mate x = (f, i₀) → N'.mate x = (base, 0)) ∧
      (N.mate x = (f, i₁) → N'.mate x = (base + 1, 0)) ∧
      ((N.mate x).1 ≠ f → (N.mate x).1 ≠ e → N'.mate x = N.mate x)) := by
  have hfe_mem : f ∈ N.nodes ∧ e ∈ N.nodes :=
    ⟨hv.removed_sub (by rw [hrem]; simp), hv.removed_sub (by rw [hrem]; simp)⟩
  have hnd_bmap : (pairPorts [((f, i₀), (base, 0)), ((f, i₁), (base + 1, 0))]).Nodup := by
    rw [← hbmap]; exact hv.bmap_nodup
  set sw := swapList [((f, i₀), (base, 0)), ((f, i₁), (base + 1, 0))]
  have hsw_f0 : sw (f, i₀) = (base, 0) :=
    swapList_left _ hnd_bmap List.mem_cons_self
  have hsw_b0 : sw (base, 0) = (f, i₀) :=
    swapList_right _ hnd_bmap List.mem_cons_self
  have hsw_f1 : sw (f, i₁) = (base + 1, 0) :=
    swapList_left _ hnd_bmap (List.mem_cons_of_mem _ List.mem_cons_self)
  have hsw_b1 : sw (base + 1, 0) = (f, i₁) :=
    swapList_right _ hnd_bmap (List.mem_cons_of_mem _ List.mem_cons_self)
  have hsw_other : ∀ p : Port, p ≠ (f, i₀) → p ≠ (f, i₁) →
      p ≠ (base, 0) → p ≠ (base + 1, 0) → sw p = p := fun p h1 h2 h3 h4 ↦
    swapList_apply_of_not_mem _ (by simp [h1, h2, h3, h4])
  have hsw_inv : ∀ y, sw.symm y = sw y := fun y ↦ (Equiv.symm_apply_eq sw).2 (by
    by_cases h1 : y = (f, i₀)
    · subst h1; rw [hsw_f0, hsw_b0]
    · by_cases h2 : y = (base, 0)
      · subst h2; rw [hsw_b0, hsw_f0]
      · by_cases h3 : y = (f, i₁)
        · subst h3; rw [hsw_f1, hsw_b1]
        · by_cases h4 : y = (base + 1, 0)
          · subst h4; rw [hsw_b1, hsw_f1]
          · rw [hsw_other y h1 h3 h2 h4, hsw_other y h1 h3 h2 h4])
  have hmate_form : ∀ x, (applySpec N sp hv).mate x =
      sw (unwireOne (f, i_unw) (e, 0) N.mate (sw x)) := fun x ↦ by
    simp only [applySpec_mate, unionWiring_eval, hgl, hint, pairPorts_nil, List.toFinset_nil,
      Finset.notMem_empty, ↓reduceIte, glueList_nil, hunw, List.foldl_cons, List.foldl_nil,
      conjWiring_fst, hbmap, sw]
    rw [hsw_inv]
  have hm_f0_ne_self : N.mate (f, i₀) ≠ (f, i₀) := by
    have hL : N.livePort (f, i₀) := (hv.bmap_sides ((f, i₀), (base, 0)) (by rw [hbmap]; simp)).2.1
    exact N.mate_ne_self _ hL.1 hL.2
  have hm_f1_ne_self : N.mate (f, i₁) ≠ (f, i₁) := by
    have hL : N.livePort (f, i₁) :=
      (hv.bmap_sides ((f, i₁), (base + 1, 0)) (by rw [hbmap]; simp)).2.1
    exact N.mate_ne_self _ hL.1 hL.2
  have hm_f0_in : (N.mate (f, i₀)).1 ∈ N.nodes := mate_fst_mem_nodes N hfe_mem.1
  have hm_f1_in : (N.mate (f, i₁)).1 ∈ N.nodes := mate_fst_mem_nodes N hfe_mem.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [applySpec_nodes, hrem, hadd]
  · simp [applySpec_loops, hgl]
  · simp [applySpec_kind, hadd]
  · simp [applySpec_kind, hadd, List.find?]
  · intro v hvS
    have hvN : v ∈ N.nodes := (Finset.mem_sdiff.1 hvS).1
    have hvb0 : base ≠ v := fun h ↦ hb0 (h ▸ hvN)
    have hvb1 : base + 1 ≠ v := fun h ↦ hb1 (h ▸ hvN)
    simp [applySpec_kind, hadd, List.find?, hvb0, hvb1]
  · rw [hmate_form, hsw_b0]
    have hu : unwireOne (f, i_unw) (e, 0) N.mate (f, i₀) = N.mate (f, i₀) := by
      simp [unwireOne_eval, hu0.symm, hne]
    rw [hu]
    split_ifs with h
    · rw [h, hsw_f1]
    · exact hsw_other _ hm_f0_ne_self h
        (fun hc ↦ hb0 (by rw [hc] at hm_f0_in; exact hm_f0_in))
        (fun hc ↦ hb1 (by rw [hc] at hm_f0_in; exact hm_f0_in))
  · rw [hmate_form, hsw_b1]
    have hu : unwireOne (f, i_unw) (e, 0) N.mate (f, i₁) = N.mate (f, i₁) := by
      simp [unwireOne_eval, hu1.symm, hne]
    rw [hu]
    split_ifs with h
    · rw [h, hsw_f0]
    · exact hsw_other _ h hm_f1_ne_self
        (fun hc ↦ hb0 (by rw [hc] at hm_f1_in; exact hm_f1_in))
        (fun hc ↦ hb1 (by rw [hc] at hm_f1_in; exact hm_f1_in))
  · intro x hxN hxf hxe
    have hswx : sw x = x := hsw_other x (fun h ↦ hxf (congrArg Prod.fst h))
      (fun h ↦ hxf (congrArg Prod.fst h))
      (fun h ↦ hb0 (by rw [h] at hxN; exact hxN))
      (fun h ↦ hb1 (by rw [h] at hxN; exact hxN))
    have hxf' : x ≠ (f, i_unw) := fun h ↦ hxf (congrArg Prod.fst h)
    have hxe' : x ≠ (e, 0) := fun h ↦ hxe (congrArg Prod.fst h)
    have hunwx : unwireOne (f, i_unw) (e, 0) N.mate x = N.mate x := by
      simp [unwireOne_eval, hxf', hxe']
    have hmx_in : (N.mate x).1 ∈ N.nodes := mate_fst_mem_nodes N hxN
    refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_, fun hmf hme ↦ ?_⟩
    · rw [hmate_form, hswx, hunwx, h0, hsw_f0]
    · rw [hmate_form, hswx, hunwx, h1, hsw_f1]
    · rw [hmate_form, hswx, hunwx]
      exact hsw_other _ (fun h ↦ hmf (congrArg Prod.fst h)) (fun h ↦ hmf (congrArg Prod.fst h))
        (fun h ↦ hb0 (by rw [h] at hmx_in; exact hmx_in))
        (fun h ↦ hb1 (by rw [h] at hmx_in; exact hmx_in))

/-! ### Rule 1: Fan–Fan Annihilation (`fanAnn`) on `AffNet` -/

private theorem affNet_annSpec_beta_redex_exact {Var : Type u} {N : DeltaNet Var}
    {V VM VN VB : Finset ℕ} {entry : Port} {env : List Port} {body arg : AffTerm Var} {a b : ℕ}
    (ha : a ∈ N.nodes) (hka : N.kind a = .fan) (hma : N.mate entry = (a, 1))
    (haM : a ∉ VM) (haN : a ∉ VN) (hdisj : Disjoint VM VN)
    (hb : b ∈ N.nodes) (hkb : N.kind b = .fan) (hmb : N.mate (a, 0) = (b, 0))
    (hbB : b ∉ VB) (hcnt : countBVarAff 0 body = 1)
    (hVM : VM = insert b VB) (hV : V = insert a (VM ∪ VN))
    (hB : AffNet N VB (b, 1) ((b, 2) :: env) body)
    (hN : AffNet N VN (a, 2) env arg)
    (he_out : entry.1 ∉ V) (henv_out : ∀ p ∈ env, p.1 ∉ V) :
    ∃ (_ : IsActivePair N a b) (hv : ValidSpec N (annSpec a b 2)),
      let N' := applySpec N (annSpec a b 2) hv
      N'.nodes = N.nodes \ {a, b} ∧ N'.loops = N.loops ∧
      (∀ v ∈ N'.nodes, N'.kind v = N.kind v) ∧
      (∀ x : Port, x.1 ∉ V → (N.mate x).1 ∉ V → N'.mate x = N.mate x) ∧
      AffNet N' (V \ {a, b}) entry env (dbSubstAff 0 arg body) := by
  subst hVM; subst hV
  have hab : a ≠ b := fun heq ↦ haM (heq ▸ Finset.mem_insert_self b VB)
  have haB : a ∉ VB := fun hmem ↦ haM (Finset.mem_insert_of_mem hmem)
  have hbN : b ∉ VN := Finset.disjoint_left.1 hdisj (Finset.mem_insert_self b VB)
  have hdisjBN : Disjoint VB VN :=
    Finset.disjoint_of_subset_left (fun x hx ↦ Finset.mem_insert_of_mem hx) hdisj
  have hap : IsActivePair N a b :=
    ⟨ha, hb, hab, by simp [hka], by simp [hkb], hmb⟩
  have hv : ValidSpec N (annSpec a b 2) :=
    validSpec_annSpec hap (by simp [hka]) (by simp [hkb])
  let N' := applySpec N (annSpec a b 2) hv
  have haV : a ∈ insert a (insert b VB ∪ VN) := Finset.mem_insert_self a _
  have hbV : b ∈ insert a (insert b VB ∪ VN) :=
    Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_insert_self b _))
  have hV_sdiff : insert a (insert b VB ∪ VN) \ {a, b} = VB ∪ VN := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_union,
      Finset.mem_singleton, not_or]
    constructor
    · rintro ⟨(rfl | (rfl | h1) | h2), hna, hnb⟩
      · exact absurd rfl hna
      · exact absurd rfl hnb
      · exact Or.inl h1
      · exact Or.inr h2
    · rintro (h1 | h2)
      · exact ⟨Or.inr (Or.inl (Or.inr h1)), fun h ↦ haB (h ▸ h1), fun h ↦ hbB (h ▸ h1)⟩
      · exact ⟨Or.inr (Or.inr h2), fun h ↦ haN (h ▸ h2), fun h ↦ hbN (h ▸ h2)⟩
  have hnodes_eq : N'.nodes = N.nodes \ {a, b} := by
    simp [N', applySpec_nodes]
  have hkind_eq : ∀ v ∈ N'.nodes, N'.kind v = N.kind v := fun v _ ↦ by
    simp [N', applySpec_kind]
  set m0 := unwireOne (a, 0) (b, 0) N.mate
  set g1 := glueOne (a, 1) (b, 1) (m0, N.loops)
  have hmate_eq : ∀ x, N'.mate x = (glueOne (a, 2) (b, 2) g1).1 x := fun x ↦ by
    simp only [N', applySpec_mate, unionWiring_eval, annSpec_gluePairs, annSpec_boundaryMap,
      annSpec_internalWires, annSpec_unwireEdges, pairPorts_nil, List.toFinset_nil,
      Finset.notMem_empty, ↓reduceIte, swapList_nil, conjWiring_fst, Equiv.refl_symm,
      Equiv.refl_apply, List.range_succ, List.range_zero, List.map_cons, List.map_nil,
      List.nil_append, List.cons_append, glueList_cons, glueList_nil, List.foldl_cons,
      List.foldl_nil, g1, m0]
  have hloops_pair : N'.loops = (glueOne (a, 2) (b, 2) g1).2 := by
    simp only [N', applySpec_loops, annSpec_gluePairs, annSpec_unwireEdges,
      List.range_succ, List.range_zero, List.map_cons, List.map_nil, List.nil_append,
      List.cons_append, glueList_cons, glueList_nil, List.foldl_cons, List.foldl_nil, g1, m0]
  have hma1 : N.mate (a, 1) = entry := by rw [← hma, N.mate_involutive]
  have hm0_eq : ∀ x : Port, x ≠ (a, 0) → x ≠ (b, 0) → m0 x = N.mate x := fun x h1 h2 ↦ by
    simp [m0, unwireOne_eval, h1, h2]
  have he_ne_a : entry.1 ≠ a := fun h ↦ he_out (h ▸ haV)
  have he_ne_b : entry.1 ≠ b := fun h ↦ he_out (h ▸ hbV)
  have hm0_a1 : m0 (a, 1) = entry := by rw [hm0_eq (a, 1) (by simp) (by simp [hab]), hma1]
  have hm0_b1 : m0 (b, 1) = N.mate (b, 1) := hm0_eq (b, 1) (by simp [hab.symm]) (by simp)
  have hm0_a2 : m0 (a, 2) = N.mate (a, 2) := hm0_eq (a, 2) (by simp) (by simp [hab])
  have hm0_b2 : m0 (b, 2) = N.mate (b, 2) := hm0_eq (b, 2) (by simp [hab.symm]) (by simp)
  have hne_e_b1 : entry ≠ (b, 1) := fun h ↦ he_ne_b (congrArg Prod.fst h)
  have hne_b2_e : (b, 2) ≠ entry := fun h ↦ he_ne_b (congrArg Prod.fst h).symm
  have hne_e_a1 : entry ≠ (a, 1) := fun h ↦ he_ne_a (congrArg Prod.fst h)
  have hne_e_a2 : entry ≠ (a, 2) := fun h ↦ he_ne_a (congrArg Prod.fst h)
  have hne_e_b2 : entry ≠ (b, 2) := fun h ↦ he_ne_b (congrArg Prod.fst h)
  have hqb_ne_a : (N.mate (b, 1)).1 ≠ a := by
    rcases affNet_top_mate hB with h1 | h2
    · exact fun h ↦ haB (h ▸ h1)
    · simp only [List.mem_cons] at h2
      rcases h2 with h2 | h2
      · rw [h2]; exact hab.symm
      · exact fun h ↦ henv_out _ h2 (by rw [h]; exact haV)
  have hqa_ne_a : (N.mate (a, 2)).1 ≠ a := by
    rcases affNet_top_mate hN with h1 | h2
    · exact fun h ↦ haN (h ▸ h1)
    · exact fun h ↦ henv_out _ h2 (by rw [h]; exact haV)
  have hqa_ne_b : (N.mate (a, 2)).1 ≠ b := by
    rcases affNet_top_mate hN with h1 | h2
    · exact fun h ↦ hbN (h ▸ h1)
    · exact fun h ↦ henv_out _ h2 (by rw [h]; exact hbV)
  have hqa_ne_e : N.mate (a, 2) ≠ entry := fun h ↦ by
    have := congrArg N.mate (h.trans hma1.symm)
    rw [N.mate_involutive, N.mate_involutive] at this; simp at this
  have hqa_ne_b2 : N.mate (a, 2) ≠ (b, 2) := fun h ↦ hqa_ne_b (congrArg Prod.fst h)
  have hg1_l : g1.2 = N.loops := by simp [g1, glueOne_snd_eval, hm0_a1, hne_e_b1]
  have hg1_a2 : g1.1 (a, 2) = N.mate (a, 2) := by
    have h1 : (a, 2) ≠ entry := fun h ↦ he_ne_a (congrArg Prod.fst h).symm
    have h2 : (a, 2) ≠ N.mate (b, 1) := fun h ↦ hqb_ne_a (congrArg Prod.fst h).symm
    simp [g1, glueOne_fst_eval, hm0_a1, hne_e_b1, hab, h1, hm0_b1, h2, hm0_a2]
  have hloops_eq : N'.loops = N.loops :=
    hloops_pair.trans (by simp [glueOne_snd_eval, hg1_a2, hqa_ne_b2, hg1_l])
  have hN'_other : ∀ x : Port, x.1 ≠ a → x.1 ≠ b → x ≠ entry →
      x ≠ N.mate (b, 1) → x ≠ N.mate (a, 2) → x ≠ N.mate (b, 2) →
      N'.mate x = N.mate x := by
    intro x hxa hxb hxe hxqb hxqa hxpb
    have h1 : g1.1 x = N.mate x := by
      have hna1 : x ≠ (a, 1) := fun h ↦ hxa (congrArg Prod.fst h)
      have hnb1 : x ≠ (b, 1) := fun h ↦ hxb (congrArg Prod.fst h)
      simp [g1, glueOne_fst_eval, hm0_a1, hne_e_b1, hna1, hnb1, hxe, hm0_b1, hxqb,
        hm0_eq x (fun h ↦ hxa (congrArg Prod.fst h)) (fun h ↦ hxb (congrArg Prod.fst h))]
    have hg1_b2 : g1.1 (b, 2) = if N.mate (b, 1) = (b, 2) then entry else N.mate (b, 2) := by
      split_ifs with heqb
      · simp [g1, glueOne_fst_eval, hm0_a1, hne_e_b1, hab.symm, hm0_b1, heqb]
      · simp [g1, glueOne_fst_eval, hm0_a1, hne_e_b1, hab.symm, hne_b2_e, hm0_b1, Ne.symm heqb,
          hm0_b2]
    have hna2 : x ≠ (a, 2) := fun h ↦ hxa (congrArg Prod.fst h)
    have hnb2 : x ≠ (b, 2) := fun h ↦ hxb (congrArg Prod.fst h)
    rw [hmate_eq]
    simp only [glueOne_fst_eval, hg1_a2, hqa_ne_b2, ↓reduceIte, hna2, hnb2, or_self, hxqa]
    by_cases heqb : N.mate (b, 1) = (b, 2)
    · rw [hg1_b2]; simp only [heqb, ↓reduceIte, hxe, h1]
    · rw [hg1_b2]; simp only [heqb, ↓reduceIte, hxpb, h1]
  have hout_pres : ∀ x : Port, x.1 ∉ insert a (insert b VB ∪ VN) →
      (N.mate x).1 ∉ insert a (insert b VB ∪ VN) → N'.mate x = N.mate x := by
    intro x hxV hmxV
    refine hN'_other x (fun h ↦ hxV (h ▸ haV)) (fun h ↦ hxV (h ▸ hbV))
      (fun h ↦ hmxV (by rw [h, hma]; exact haV))
      (fun h ↦ hmxV (by rw [h, N.mate_involutive]; exact hbV))
      (fun h ↦ hmxV (by rw [h, N.mate_involutive]; exact haV))
      (fun h ↦ hmxV (by rw [h, N.mate_involutive]; exact hbV))
  refine ⟨hap, hv, hnodes_eq, hloops_eq, hkind_eq, hout_pres, ?_⟩
  rw [hV_sdiff]
  obtain ⟨q, hq, hmq⟩ := affNet_bvar_port hB hcnt rfl
  have hmb2 : N.mate (b, 2) = q := by rw [← hmq, N.mate_involutive]
  by_cases hb0 : N.mate (b, 1) = (b, 2)
  · have hq_eq : q = (b, 1) := by rw [← hmb2, ← hb0, N.mate_involutive]
    have hm'_e : N'.mate entry = N.mate (a, 2) := by
      have hg1_b2 : g1.1 (b, 2) = entry := by
        simp [g1, glueOne_fst_eval, hm0_a1, hne_e_b1, hab.symm, hm0_b1, hb0]
      rw [hmate_eq]
      simp [glueOne_fst_eval, hg1_a2, hqa_ne_b2, hg1_b2, hqa_ne_e.symm, hne_e_a2, hne_e_b2]
    have hN'_arg : AffNet N' VN entry env arg := by
      refine affNet_reentry hN
        (fun p hp hpN ↦ henv_out p hp (Finset.mem_insert_of_mem (Finset.mem_union_right _ hpN)))
        (fun w hw ↦ by
          rw [hnodes_eq]; exact Finset.mem_sdiff.2 ⟨affNet_subset_nodes hN hw, by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun h ↦ haN (h ▸ hw), fun h ↦ hbN (h ▸ hw)⟩⟩)
        (fun w hw ↦ hkind_eq w (by
          rw [hnodes_eq]; exact Finset.mem_sdiff.2 ⟨affNet_subset_nodes hN hw, by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun h ↦ haN (h ▸ hw), fun h ↦ hbN (h ▸ hw)⟩⟩))
        hm'_e (fun w hw j _ hne_qa ↦ ?_)
      exact hN'_other (w, j) (fun h ↦ haN (h ▸ hw)) (fun h ↦ hbN (h ▸ hw))
        (fun h ↦ he_out (Finset.mem_insert_of_mem (Finset.mem_union_right _
          (by rw [show entry.1 = w from (congrArg Prod.fst h).symm]; exact hw))))
        (by rw [hb0]; intro h; exact hbN ((Prod.mk.inj h).1 ▸ hw)) hne_qa
        (by rw [hmb2, hq_eq]; intro h; exact hbN ((Prod.mk.inj h).1 ▸ hw))
    exact affNet_subst_var (env_pre := []) (e_old := (b, 1)) (e_new := entry)
      (p_var := q) hB hcnt hmq (by simp only [hq_eq.symm, ↓reduceIte]; exact hN'_arg) hdisjBN
      (fun w hw ↦ by
        rw [hnodes_eq]; exact Finset.mem_sdiff.2 ⟨affNet_subset_nodes hB hw, by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h ↦ haB (h ▸ hw), fun h ↦ hbB (h ▸ hw)⟩⟩)
      (fun w hw ↦ hkind_eq w (by
        rw [hnodes_eq]; exact Finset.mem_sdiff.2 ⟨affNet_subset_nodes hB hw, by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h ↦ haB (h ▸ hw), fun h ↦ hbB (h ▸ hw)⟩⟩))
      (fun hne ↦ absurd hq_eq.symm hne)
      (fun w hw j _ _ _ ↦ by
        have hwqa : (w, j) ≠ N.mate (a, 2) := by
          intro h; rcases affNet_top_mate hN with h1 | h2
          · exact Finset.disjoint_left.1 hdisjBN hw
              (by rw [show w = (N.mate (a, 2)).1 from congrArg Prod.fst h]; exact h1)
          · exact henv_out _ h2 (Finset.mem_insert_of_mem (Finset.mem_union_left _
              (Finset.mem_insert_of_mem
                (by rw [show (N.mate (a, 2)).1 = w from (congrArg Prod.fst h).symm]; exact hw))))
        exact hN'_other (w, j) (fun h ↦ haB (h ▸ hw)) (fun h ↦ hbB (h ▸ hw))
          (fun h ↦ he_out (Finset.mem_insert_of_mem (Finset.mem_union_left _
            (Finset.mem_insert_of_mem
              (by rw [show entry.1 = w from (congrArg Prod.fst h).symm]; exact hw)))))
          (by rw [hb0]; intro h; exact hbB ((Prod.mk.inj h).1 ▸ hw)) hwqa
          (by rw [hmb2, hq_eq]; intro h; exact hbB ((Prod.mk.inj h).1 ▸ hw)))
      hbB
      (fun p hp hpB ↦ by
        simp only [List.nil_append, List.mem_cons] at hp
        rcases hp with rfl | hp'
        · exact hbB hpB
        · exact henv_out p hp' (Finset.mem_insert_of_mem (Finset.mem_union_left _
            (Finset.mem_insert_of_mem hpB))))
  · have hq_in_VB : q.1 ∈ VB := by
      rcases hq with rfl | hqB
      · exact absurd hmq hb0
      · exact hqB
    have hq_ne_b1 : (b, 1) ≠ q := fun h ↦
      hbB (by rw [show b = q.1 from congrArg Prod.fst h]; exact hq_in_VB)
    have hqa_ne_q : q ≠ N.mate (a, 2) := fun h ↦ by
      have h1 : N.mate (N.mate (a, 2)) = (b, 2) := by rw [← h, hmq]
      rw [N.mate_involutive] at h1
      exact hab (congrArg Prod.fst h1)
    have hq_ne_a : q.1 ≠ a := fun h ↦ haB (h ▸ hq_in_VB)
    have hq_ne_b : q.1 ≠ b := fun h ↦ hbB (h ▸ hq_in_VB)
    have hq_ne_a2 : q ≠ (a, 2) := fun h ↦ hq_ne_a (congrArg Prod.fst h)
    have hq_ne_b2 : q ≠ (b, 2) := fun h ↦ hq_ne_b (congrArg Prod.fst h)
    have hq_ne_e : q ≠ entry := fun h ↦ he_out (Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_insert_of_mem
        (by rw [show entry.1 = q.1 from (congrArg Prod.fst h).symm]; exact hq_in_VB))))
    have hg1_b2 : g1.1 (b, 2) = q := by
      simp [g1, glueOne_fst_eval, hm0_a1, hne_e_b1, hab.symm, hne_b2_e, hm0_b1, Ne.symm hb0,
        hm0_b2, hmb2]
    have hm'_q : N'.mate q = N.mate (a, 2) := by
      rw [hmate_eq]
      simp [glueOne_fst_eval, hg1_a2, hqa_ne_b2, hg1_b2, hqa_ne_q, hq_ne_a2, hq_ne_b2]
    have hm'_e : N'.mate entry = N.mate (b, 1) := by
      have hg1_e : g1.1 entry = N.mate (b, 1) := by
        simp [g1, glueOne_fst_eval, hm0_a1, hne_e_b1, hne_e_a1, hm0_b1]
      rw [hmate_eq]
      simp [glueOne_fst_eval, hg1_a2, hqa_ne_b2, hg1_b2, hqa_ne_e.symm, hq_ne_e.symm,
        hne_e_a2, hne_e_b2, hg1_e]
    have hN'_arg : AffNet N' VN q env arg := by
      refine affNet_reentry hN
        (fun p hp hpN ↦ henv_out p hp (Finset.mem_insert_of_mem (Finset.mem_union_right _ hpN)))
        (fun w hw ↦ by
          rw [hnodes_eq]; exact Finset.mem_sdiff.2 ⟨affNet_subset_nodes hN hw, by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun h ↦ haN (h ▸ hw), fun h ↦ hbN (h ▸ hw)⟩⟩)
        (fun w hw ↦ hkind_eq w (by
          rw [hnodes_eq]; exact Finset.mem_sdiff.2 ⟨affNet_subset_nodes hN hw, by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun h ↦ haN (h ▸ hw), fun h ↦ hbN (h ▸ hw)⟩⟩))
        hm'_q (fun w hw j _ hne_qa ↦ ?_)
      have hwqb : (w, j) ≠ N.mate (b, 1) := by
        intro h; rcases affNet_top_mate hB with h1 | h2
        · exact Finset.disjoint_left.1 hdisjBN
            (by rw [show w = (N.mate (b, 1)).1 from congrArg Prod.fst h]; exact h1) hw
        · simp only [List.mem_cons] at h2
          rcases h2 with h2 | h2
          · exact hbN ((Prod.mk.inj (h.trans h2)).1 ▸ hw)
          · exact henv_out _ h2 (Finset.mem_insert_of_mem (Finset.mem_union_right _
              (by rw [show (N.mate (b, 1)).1 = w from (congrArg Prod.fst h).symm]; exact hw)))
      have hwq : (w, j) ≠ N.mate (b, 2) := by
        rw [hmb2]; intro h
        exact Finset.disjoint_left.1 hdisjBN
          (by rw [show w = q.1 from congrArg Prod.fst h]; exact hq_in_VB) hw
      exact hN'_other (w, j) (fun h ↦ haN (h ▸ hw)) (fun h ↦ hbN (h ▸ hw))
        (fun h ↦ he_out (Finset.mem_insert_of_mem (Finset.mem_union_right _
          (by rw [show entry.1 = w from (congrArg Prod.fst h).symm]; exact hw))))
        hwqb hne_qa hwq
    exact affNet_subst_var (env_pre := []) (e_old := (b, 1)) (e_new := entry)
      (p_var := q) hB hcnt hmq (by simp only [hq_ne_b1, ↓reduceIte]; exact hN'_arg) hdisjBN
      (fun w hw ↦ by
        rw [hnodes_eq]; exact Finset.mem_sdiff.2 ⟨affNet_subset_nodes hB hw, by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h ↦ haB (h ▸ hw), fun h ↦ hbB (h ▸ hw)⟩⟩)
      (fun w hw ↦ hkind_eq w (by
        rw [hnodes_eq]; exact Finset.mem_sdiff.2 ⟨affNet_subset_nodes hB hw, by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h ↦ haB (h ▸ hw), fun h ↦ hbB (h ▸ hw)⟩⟩))
      (fun _ ↦ hm'_e)
      (fun w hw j _ hnqb hnq ↦ by
        have hwqa : (w, j) ≠ N.mate (a, 2) := by
          intro h; rcases affNet_top_mate hN with h1 | h2
          · exact Finset.disjoint_left.1 hdisjBN hw
              (by rw [show w = (N.mate (a, 2)).1 from congrArg Prod.fst h]; exact h1)
          · exact henv_out _ h2 (Finset.mem_insert_of_mem (Finset.mem_union_left _
              (Finset.mem_insert_of_mem
                (by rw [show (N.mate (a, 2)).1 = w from (congrArg Prod.fst h).symm]; exact hw))))
        exact hN'_other (w, j) (fun h ↦ haB (h ▸ hw)) (fun h ↦ hbB (h ▸ hw))
          (fun h ↦ he_out (Finset.mem_insert_of_mem (Finset.mem_union_left _
            (Finset.mem_insert_of_mem
              (by rw [show entry.1 = w from (congrArg Prod.fst h).symm]; exact hw)))))
          hnqb hwqa (by rwa [hmb2]))
      hbB
      (fun p hp hpB ↦ by
        simp only [List.nil_append, List.mem_cons] at hp
        rcases hp with rfl | hp'
        · exact hbB hpB
        · exact henv_out p hp' (Finset.mem_insert_of_mem (Finset.mem_union_left _
            (Finset.mem_insert_of_mem hpB))))

private theorem affNet_app_fanAnn_head {Var : Type u} {N : DeltaNet Var}
    {V VM VN : Finset ℕ} {entry : Port} {env : List Port} {M Nterm : AffTerm Var} {a b : ℕ}
    (ha : a ∈ N.nodes) (hka : N.kind a = .fan) (hma : N.mate entry = (a, 1))
    (haM : a ∉ VM) (haN : a ∉ VN) (hdisj : Disjoint VM VN)
    (hM : AffNet N VM (a, 0) env M) (hN : AffNet N VN (a, 2) env Nterm)
    (hV : V = insert a (VM ∪ VN))
    (hap : IsActivePair N a b) (hkb : N.kind b = .fan) (hvs : ValidSpec N (annSpec a b 2))
    (he_out : entry.1 ∉ V) (henv_out : ∀ p ∈ env, p.1 ∉ V) (henv_p2 : ∀ p ∈ env, p.2 = 2) :
    ∃ T' : AffTerm Var,
      (∀ k, countBVarAff k T' = countBVarAff k (.app M Nterm)) ∧
      (LiveNoEra (.app M Nterm) →
        LiveNoEra T' ∧ (DirectBeta (liveTerm (.app M Nterm)) (liveTerm T') ∨
          liveTerm T' = liveTerm (.app M Nterm))) ∧
      let N' := applySpec N (annSpec a b 2) hvs
      N'.nodes = N.nodes \ {a, b} ∧ N'.loops = N.loops ∧
      (∀ v ∈ N'.nodes, N'.kind v = N.kind v) ∧
      (∀ x : Port, x.1 ∈ N.nodes → x.1 ∉ V → (N.mate x).1 ∉ V → N'.mate x = N.mate x) ∧
      AffNet N' (V \ {a, b}) entry env T' := by
  subst hV
  obtain ⟨head, ds, hne_dead, rfl⟩ := affNet_peel_deads hM
  obtain ⟨V₀, _, h0⟩ := affNet_wrapDeads_head hM
  have hhead_abs : ∃ body, head = .abs body ∧ countBVarAff 0 body = 1 := by
    cases h0 with
    | bvar hget hmb0 =>
      rw [hap.2.2.2.2.2] at hmb0
      have h2 := henv_p2 _ (List.mem_of_getElem? hget)
      rw [← hmb0] at h2; simp at h2
    | fvar _ hkf hmb0 =>
      rw [hap.2.2.2.2.2] at hmb0
      have := (Prod.mk.inj hmb0).1; subst this; rw [hkf] at hkb; cases hkb
    | era _ hke hmb0 =>
      rw [hap.2.2.2.2.2] at hmb0
      have := (Prod.mk.inj hmb0).1; subst this; rw [hke] at hkb; cases hkb
    | app _ _ hmb0 =>
      rw [hap.2.2.2.2.2] at hmb0; simp at hmb0
    | dead => exact False.elim (hne_dead _ _ rfl)
    | abs _ _ _ _ hcnt _ => exact ⟨_, rfl, hcnt⟩
  obtain ⟨body, rfl, hcnt0⟩ := hhead_abs
  have hfl : AffNet N (insert a (VM ∪ VN)) entry env (wrapDeads (.app (.abs body) Nterm) ds) :=
    affNet_float_app_left_deads (AffNet.app ha hka hma haM haN hdisj hM hN)
  let N' := applySpec N (annSpec a b 2) hvs
  have hnodes : N'.nodes = (N.nodes \ {a, b}) ∪ ∅ := by
    simp [N', applySpec_nodes]
  have hkind : ∀ v ∈ N.nodes \ {a, b}, N'.kind v = N.kind v := fun _ _ ↦ by
    simp [N', applySpec_kind]
  have hlift := affNet_wrapDeads_lift (S_rem := {a, b}) (S_add := ∅)
    (head := .app (.abs body) Nterm) (head' := dbSubstAff 0 Nterm body)
    hnodes hkind (by simp) hfl henv_out (fun {W} hWsub hW ↦ by
      cases hW with
      | @app _ _ _ _ v₀ WM₀ VN₀ hv₀ hk₀ hm₀ hvM₀ hvN₀ hdisj₀ hM₀ hN₀ =>
        have hv0 : v₀ = a := (Prod.mk.inj (hm₀.symm.trans hma)).1
        subst v₀
        cases hM₀ with
        | @abs _ _ _ b₀ VB₀ hb₀ hkb₀ hmb₀ hbB₀ hcntB₀ hB₀ =>
          have hb0 : b₀ = b := (Prod.mk.inj (hmb₀.symm.trans hap.2.2.2.2.2)).1
          subst b₀
          obtain ⟨_, hv', _, _, _, hout₀, htr₀⟩ := affNet_annSpec_beta_redex_exact
            hv₀ hk₀ hm₀ hvM₀ hvN₀ hdisj₀ hb₀ hkb₀ hmb₀ hbB₀ hcntB₀ rfl rfl hB₀ hN₀
            (fun h ↦ he_out (hWsub h)) (fun p hp hp0 ↦ henv_out p hp (hWsub hp0))
          refine ⟨fun x _ hx hmx ↦ hout₀ x hx hmx, ?_, ?_⟩
          · intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact Finset.mem_insert_self x _
            · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_insert_self x _))
          · simpa [Finset.union_empty] using htr₀)
  obtain ⟨W₀, hW0_sub, _, hout₀, htr⟩ := hlift
  have hloops : N'.loops = N.loops := by
    obtain ⟨W₁, hW1_sub, hW1⟩ := affNet_wrapDeads_head hfl
    cases hW1 with
    | @app _ _ _ _ v₀ WM₀ VN₀ hv₀ hk₀ hm₀ hvM₀ hvN₀ hdisj₀ hM₀ hN₀ =>
      have hv0 : v₀ = a := (Prod.mk.inj (hm₀.symm.trans hma)).1
      subst v₀
      cases hM₀ with
      | @abs _ _ _ b₀ VB₀ hb₀ hkb₀ hmb₀ hbB₀ hcntB₀ hB₀ =>
        have hb0 : b₀ = b := (Prod.mk.inj (hmb₀.symm.trans hap.2.2.2.2.2)).1
        subst b₀
        exact (affNet_annSpec_beta_redex_exact hv₀ hk₀ hm₀ hvM₀ hvN₀ hdisj₀ hb₀ hkb₀ hmb₀
          hbB₀ hcntB₀ rfl rfl hB₀ hN₀ (fun h ↦ he_out (hW1_sub h))
          (fun p hp hp0 ↦ henv_out p hp (hW1_sub hp0))).2.2.2.1
  refine ⟨wrapDeads (dbSubstAff 0 Nterm body) ds, fun k ↦ ?_, fun hl ↦ ?_,
    by simpa [Finset.union_empty] using hnodes, hloops,
    fun v _ ↦ by simp [applySpec_kind],
    fun x hxN hxV hmxV ↦ hout₀ x hxN (fun h ↦ hxV (hW0_sub h)) (fun h ↦ hmxV (hW0_sub h)),
    by simpa [Finset.union_empty] using htr⟩
  · simp only [countBVarAff_wrapDeads, countBVarAff_app, countBVarAff_abs,
      countBVarAff_dbSubstAff_ge body Nterm 0 k (Nat.zero_le k), hcnt0, one_mul]
    omega
  · simp only [liveNoEra_app_iff, liveNoEra_wrapDeads, liveNoEra_abs] at hl ⊢
    refine ⟨liveNoEra_dbSubstAff hl.1 hl.2, Or.inl ?_⟩
    simp only [liveTerm_wrapDeads, liveTerm_app, liveTerm_abs, liveTerm_dbSubstAff hl.1 hl.2]
    exact DirectBeta.beta (liveTerm body) (liveTerm Nterm)

/-- Preservation of `AffNet` under fan–fan annihilation (`annSpec a b 2`), advancing `liveTerm`
by at most one `DirectBeta` step and preserving `countBVarAff` and `LiveNoEra`. -/
theorem affNet_of_annSpec_activePair {Var : Type u} {N : DeltaNet Var}
    {V : Finset ℕ} {entry : Port} {env : List Port} {T : AffTerm Var} {a b : ℕ}
    (h : AffNet N V entry env T)
    (hap : IsActivePair N a b) (hka : N.kind a = .fan) (hkb : N.kind b = .fan)
    (hvs : ValidSpec N (annSpec a b 2))
    (haV : a ∈ V) (hbV : b ∈ V)
    (he_in : entry.1 ∈ N.nodes) (he_out : entry.1 ∉ V)
    (henv_out : ∀ p ∈ env, p.1 ∉ V) (henv_p2 : ∀ p ∈ env, p.2 = 2) :
    ∃ T' : AffTerm Var,
      (∀ k, countBVarAff k T' = countBVarAff k T) ∧
      (LiveNoEra T →
        LiveNoEra T' ∧ (DirectBeta (liveTerm T) (liveTerm T') ∨ liveTerm T' = liveTerm T)) ∧
      let N' := applySpec N (annSpec a b 2) hvs
      N'.nodes = N.nodes \ {a, b} ∧ N'.loops = N.loops ∧
      (∀ v ∈ N'.nodes, N'.kind v = N.kind v) ∧
      (∀ x : Port, x.1 ∈ N.nodes → x.1 ∉ V → (N.mate x).1 ∉ V → N'.mate x = N.mate x) ∧
      AffNet N' (V \ {a, b}) entry env T' := by
  induction h generalizing a b with
  | bvar => cases haV
  | fvar _ hk => rw [Finset.mem_singleton.1 haV, hk] at hka; cases hka
  | era _ hk => rw [Finset.mem_singleton.1 haV, hk] at hka; cases hka
  | @abs entry env body v VB hv hk hm hvB hcnt hB ihB =>
    have hav : a ≠ v := by
      intro h; subst h
      have h0 : N.mate (a, 0) = entry := by rw [← hm, N.mate_involutive]
      rw [hap.2.2.2.2.2] at h0
      exact he_out (by rw [← congrArg Prod.fst h0]; exact hbV)
    have hbv : b ≠ v := by
      intro h; subst h
      have h0 : N.mate (b, 0) = entry := by rw [← hm, N.mate_involutive]
      have hmba : N.mate (b, 0) = (a, 0) := by rw [← hap.2.2.2.2.2, N.mate_involutive]
      rw [hmba] at h0
      exact he_out (by rw [← congrArg Prod.fst h0]; exact haV)
    have haB : a ∈ VB := (Finset.mem_insert.1 haV).resolve_left hav
    have hbB : b ∈ VB := (Finset.mem_insert.1 hbV).resolve_left hbv
    have henvB : ∀ p ∈ (v, 2) :: env, p.1 ∉ VB := by
      intro p hp hpB; simp only [List.mem_cons] at hp
      rcases hp with rfl | hp'
      · exact hvB hpB
      · exact henv_out p hp' (Finset.mem_insert_of_mem hpB)
    have henv2 : ∀ p ∈ (v, 2) :: env, p.2 = 2 := by
      intro p hp; simp only [List.mem_cons] at hp
      rcases hp with rfl | hp'
      · rfl
      · exact henv_p2 p hp'
    obtain ⟨bd', hcnt', hlive', hnodes, hloops, hkind, hout, hB'⟩ :=
      ihB hap hka hkb hvs haB hbB hv hvB henvB henv2
    let N' := applySpec N (annSpec a b 2) hvs
    have hv_N' : v ∈ N'.nodes := by
      rw [hnodes]; exact Finset.mem_sdiff.2 ⟨hv, by simp [Ne.symm hav, Ne.symm hbv]⟩
    have hSet : insert v VB \ {a, b} = insert v (VB \ {a, b}) := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
      constructor
      · rintro ⟨rfl | h1, hna, hnb⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h1, hna, hnb⟩
      · rintro (rfl | ⟨h1, hna, hnb⟩)
        · exact ⟨Or.inl rfl, Ne.symm hav, Ne.symm hbv⟩
        · exact ⟨Or.inr h1, hna, hnb⟩
    refine ⟨.abs bd', fun k ↦ hcnt' (k + 1), fun hl ↦ ?_, hnodes, hloops, hkind,
      fun x hxN hxV hmxV ↦ hout x hxN (fun h ↦ hxV (Finset.mem_insert_of_mem h))
        (fun h ↦ hmxV (Finset.mem_insert_of_mem h)), ?_⟩
    · obtain ⟨hl', hstep⟩ := hlive' hl
      refine ⟨hl', ?_⟩
      rcases hstep with hdb | heq
      · exact Or.inl (DirectBeta.abs hdb)
      · exact Or.inr (congrArg Term.abs heq)
    · rw [hSet]
      exact AffNet.abs hv_N' (by rw [hkind v hv_N', hk])
        ((hout entry he_in (fun h ↦ he_out (Finset.mem_insert_of_mem h))
          (by rw [hm]; exact hvB)).trans hm)
        (fun h ↦ hvB (Finset.mem_sdiff.1 h).1) (by rw [hcnt' 0, hcnt]) hB'
  | @app entry env M Nterm v VM VN hvn hk hm hvM hvN hdisj hM hN ihM ihN =>
    by_cases hav : a = v
    · subst hav
      exact affNet_app_fanAnn_head hvn hk hm hvM hvN hdisj hM hN rfl hap hkb hvs he_out henv_out
        henv_p2
    · by_cases hbv : b = v
      · subst hbv
        have hap' : IsActivePair N b a :=
          ⟨hap.2.1, hap.1, hap.2.2.1.symm, hap.2.2.2.2.1, hap.2.2.2.1,
            by rw [← hap.2.2.2.2.2, N.mate_involutive]⟩
        have hvs' : ValidSpec N (annSpec b a 2) :=
          validSpec_annSpec hap' (by simp [hkb]) (by simp [hka])
        have hsym := applySpec_annSpec_symm hvs hvs'
        obtain ⟨T', hcnt', hlive', hnodes, hloops, hkind, hout, htr⟩ :=
          affNet_app_fanAnn_head hvn hk hm hvM hvN hdisj hM hN rfl hap' hka hvs' he_out henv_out
            henv_p2
        rw [← hsym] at hnodes hloops hkind hout htr
        rw [Finset.pair_comm] at hnodes htr
        exact ⟨T', hcnt', hlive', hnodes, hloops, hkind, hout, htr⟩
      · have haU : a ∈ VM ∨ a ∈ VN :=
          Finset.mem_union.1 ((Finset.mem_insert.1 haV).resolve_left hav)
        rcases haU with haM | haN
        · have hbM : b ∈ VM := by
            rcases affNet_mate_mem hM (p := (a, 0)) haM (by simp [hka]) with
              h1 | h2 | h3
            · rw [hap.2.2.2.2.2] at h1; exact absurd (Prod.mk.inj h1).1 hbv
            · rwa [hap.2.2.2.2.2] at h2
            · rw [hap.2.2.2.2.2] at h3; exact absurd hbV (henv_out _ h3)
          obtain ⟨M', hcnt', hlive', hnodes, hloops, hkind, hout, hM'⟩ :=
            ihM hap hka hkb hvs haM hbM hvn hvM
              (fun p hp hpM ↦
                henv_out p hp (Finset.mem_insert_of_mem (Finset.mem_union_left _ hpM)))
              henv_p2
          let N' := applySpec N (annSpec a b 2) hvs
          have hv_N' : v ∈ N'.nodes := by
            rw [hnodes]; exact Finset.mem_sdiff.2 ⟨hvn, by simp [Ne.symm hav, Ne.symm hbv]⟩
          have hSet : insert v (VM ∪ VN) \ {a, b} = insert v ((VM \ {a, b}) ∪ VN) := by
            ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_union,
              Finset.mem_singleton, not_or]
            constructor
            · rintro ⟨rfl | h1 | h2, h1', h2'⟩
              · exact Or.inl rfl
              · exact Or.inr (Or.inl ⟨h1, h1', h2'⟩)
              · exact Or.inr (Or.inr h2)
            · rintro (rfl | ⟨h1, h1', h2'⟩ | h2)
              · exact ⟨Or.inl rfl, Ne.symm hav, Ne.symm hbv⟩
              · exact ⟨Or.inr (Or.inl h1), h1', h2'⟩
              · exact ⟨Or.inr (Or.inr h2), fun h ↦ Finset.disjoint_left.1 hdisj (h ▸ haM) h2,
                  fun h ↦ Finset.disjoint_left.1 hdisj (h ▸ hbM) h2⟩
          have hN' : AffNet N' VN (v, 2) env Nterm :=
            affNet_reentry_out (V_act := VM) (S_rem := {a, b}) (S_add := ∅) hN
              (fun p hp hpN ↦
                henv_out p hp (Finset.mem_insert_of_mem (Finset.mem_union_right _ hpN)))
              (by simpa [Finset.union_empty] using hnodes)
              (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                  rcases hx with rfl | rfl <;> assumption)
              (fun w hw ↦ hkind w (by rwa [hnodes])) hout hdisj.symm hvn hvM
              (fun p hp hpM ↦
                henv_out p hp (Finset.mem_insert_of_mem (Finset.mem_union_left _ hpM)))
          refine ⟨.app M' Nterm, fun k ↦ by simp [hcnt' k], fun hl ↦ ?_,
            hnodes, hloops, hkind,
            fun x hxN hxV hmxV ↦ hout x hxN
              (fun h ↦ hxV (Finset.mem_insert_of_mem (Finset.mem_union_left _ h)))
              (fun h ↦ hmxV (Finset.mem_insert_of_mem (Finset.mem_union_left _ h))), ?_⟩
          · obtain ⟨hl', hstep⟩ := hlive' hl.1
            refine ⟨⟨hl', hl.2⟩, ?_⟩
            rcases hstep with hdb | heq
            · exact Or.inl (DirectBeta.appL hdb)
            · exact Or.inr (by simp [heq])
          · rw [hSet]
            exact AffNet.app hv_N' (by rw [hkind v hv_N', hk])
              ((hout entry he_in
                (fun h ↦ he_out (Finset.mem_insert_of_mem (Finset.mem_union_left _ h)))
                (by rw [hm]; exact hvM)).trans hm)
              (fun h ↦ hvM (Finset.mem_sdiff.1 h).1) hvN
              (Finset.disjoint_of_subset_left Finset.sdiff_subset hdisj) hM' hN'
        · have hbN : b ∈ VN := by
            rcases affNet_mate_mem hN (p := (a, 0)) haN (by simp [hka]) with
              h1 | h2 | h3
            · rw [hap.2.2.2.2.2] at h1; simp at h1
            · rwa [hap.2.2.2.2.2] at h2
            · rw [hap.2.2.2.2.2] at h3; exact absurd hbV (henv_out _ h3)
          obtain ⟨Nterm', hcnt', hlive', hnodes, hloops, hkind, hout, hN'⟩ :=
            ihN hap hka hkb hvs haN hbN hvn hvN
              (fun p hp hpN ↦
                henv_out p hp (Finset.mem_insert_of_mem (Finset.mem_union_right _ hpN)))
              henv_p2
          let N' := applySpec N (annSpec a b 2) hvs
          have hv_N' : v ∈ N'.nodes := by
            rw [hnodes]; exact Finset.mem_sdiff.2 ⟨hvn, by simp [Ne.symm hav, Ne.symm hbv]⟩
          have hSet : insert v (VM ∪ VN) \ {a, b} = insert v (VM ∪ (VN \ {a, b})) := by
            ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_union,
              Finset.mem_singleton, not_or]
            constructor
            · rintro ⟨rfl | h1 | h2, h1', h2'⟩
              · exact Or.inl rfl
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr ⟨h2, h1', h2'⟩)
            · rintro (rfl | h1 | ⟨h2, h1', h2'⟩)
              · exact ⟨Or.inl rfl, Ne.symm hav, Ne.symm hbv⟩
              · exact ⟨Or.inr (Or.inl h1), fun h ↦ Finset.disjoint_left.1 hdisj h1 (h ▸ haN),
                  fun h ↦ Finset.disjoint_left.1 hdisj h1 (h ▸ hbN)⟩
              · exact ⟨Or.inr (Or.inr h2), h1', h2'⟩
          have hM' : AffNet N' VM (v, 0) env M :=
            affNet_reentry_out (V_act := VN) (S_rem := {a, b}) (S_add := ∅) hM
              (fun p hp hpM ↦
                henv_out p hp (Finset.mem_insert_of_mem (Finset.mem_union_left _ hpM)))
              (by simpa [Finset.union_empty] using hnodes)
              (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                  rcases hx with rfl | rfl <;> assumption)
              (fun w hw ↦ hkind w (by rwa [hnodes])) hout hdisj hvn hvN
              (fun p hp hpN ↦
                henv_out p hp (Finset.mem_insert_of_mem (Finset.mem_union_right _ hpN)))
          refine ⟨.app M Nterm', fun k ↦ by simp [hcnt' k], fun hl ↦ ?_,
            hnodes, hloops, hkind,
            fun x hxN hxV hmxV ↦ hout x hxN
              (fun h ↦ hxV (Finset.mem_insert_of_mem (Finset.mem_union_right _ h)))
              (fun h ↦ hmxV (Finset.mem_insert_of_mem (Finset.mem_union_right _ h))), ?_⟩
          · obtain ⟨hl', hstep⟩ := hlive' hl.2
            refine ⟨⟨hl.1, hl'⟩, ?_⟩
            rcases hstep with hdb | heq
            · exact Or.inl (DirectBeta.appR hdb)
            · exact Or.inr (by simp [heq])
          · rw [hSet]
            exact AffNet.app hv_N' (by rw [hkind v hv_N', hk])
              ((hout entry he_in
                (fun h ↦ he_out (Finset.mem_insert_of_mem (Finset.mem_union_right _ h)))
                (by rw [hm]; exact hvN)).trans hm)
              hvM (fun h ↦ hvN (Finset.mem_sdiff.1 h).1)
              (Finset.disjoint_of_subset_right Finset.sdiff_subset hdisj) hM' hN'
  | @dead entry env body arg ed VB VA hed hk hedB hedA hdisj hB hA ihB ihA =>
    have hae : a ≠ ed := by intro h; subst h; rw [hk] at hka; cases hka
    have hbe : b ≠ ed := by intro h; subst h; rw [hk] at hkb; cases hkb
    have haU : a ∈ VB ∨ a ∈ VA := Finset.mem_union.1 ((Finset.mem_insert.1 haV).resolve_left hae)
    rcases haU with haB | haA
    · have hbB : b ∈ VB := by
        rcases affNet_mate_mem hB (p := (a, 0)) haB (by simp [hka]) with
          h1 | h2 | h3
        · rw [hap.2.2.2.2.2] at h1
          exact absurd (by rw [← congrArg Prod.fst h1]; exact hbV) he_out
        · rwa [hap.2.2.2.2.2] at h2
        · rw [hap.2.2.2.2.2] at h3; exact absurd hbV (henv_out _ h3)
      obtain ⟨bd', hcnt', hlive', hnodes, hloops, hkind, hout, hB'⟩ :=
        ihB hap hka hkb hvs haB hbB he_in
          (fun h ↦ he_out (Finset.mem_insert_of_mem (Finset.mem_union_left _ h)))
          (fun p hp hpB ↦ henv_out p hp (Finset.mem_insert_of_mem (Finset.mem_union_left _ hpB)))
          henv_p2
      let N' := applySpec N (annSpec a b 2) hvs
      have hed_N' : ed ∈ N'.nodes := by
        rw [hnodes]; exact Finset.mem_sdiff.2 ⟨hed, by simp [Ne.symm hae, Ne.symm hbe]⟩
      have hSet : insert ed (VB ∪ VA) \ {a, b} = insert ed ((VB \ {a, b}) ∪ VA) := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_union,
          Finset.mem_singleton, not_or]
        constructor
        · rintro ⟨rfl | h1 | h2, h1', h2'⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl ⟨h1, h1', h2'⟩)
          · exact Or.inr (Or.inr h2)
        · rintro (rfl | ⟨h1, h1', h2'⟩ | h2)
          · exact ⟨Or.inl rfl, Ne.symm hae, Ne.symm hbe⟩
          · exact ⟨Or.inr (Or.inl h1), h1', h2'⟩
          · exact ⟨Or.inr (Or.inr h2), fun h ↦ Finset.disjoint_left.1 hdisj (h ▸ haB) h2,
              fun h ↦ Finset.disjoint_left.1 hdisj (h ▸ hbB) h2⟩
      have hA' : AffNet N' VA (ed, 0) env arg :=
        affNet_reentry_out (V_act := VB) (S_rem := {a, b}) (S_add := ∅) hA
          (fun p hp hpA ↦ henv_out p hp (Finset.mem_insert_of_mem (Finset.mem_union_right _ hpA)))
          (by simpa [Finset.union_empty] using hnodes)
          (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> assumption)
          (fun w hw ↦ hkind w (by rwa [hnodes])) hout hdisj.symm hed hedB
          (fun p hp hpB ↦ henv_out p hp (Finset.mem_insert_of_mem (Finset.mem_union_left _ hpB)))
      refine ⟨.dead bd' arg, fun k ↦ by simp [hcnt' k], hlive',
        hnodes, hloops, hkind,
        fun x hxN hxV hmxV ↦ hout x hxN
          (fun h ↦ hxV (Finset.mem_insert_of_mem (Finset.mem_union_left _ h)))
          (fun h ↦ hmxV (Finset.mem_insert_of_mem (Finset.mem_union_left _ h))), ?_⟩
      rw [hSet]
      exact AffNet.dead hed_N' (by rw [hkind ed hed_N', hk])
        (fun h ↦ hedB (Finset.mem_sdiff.1 h).1) hedA
        (Finset.disjoint_of_subset_left Finset.sdiff_subset hdisj) hB' hA'
    · have hbA : b ∈ VA := by
        rcases affNet_mate_mem hA (p := (a, 0)) haA (by simp [hka]) with
          h1 | h2 | h3
        · rw [hap.2.2.2.2.2] at h1; exact absurd (Prod.mk.inj h1).1 hbe
        · rwa [hap.2.2.2.2.2] at h2
        · rw [hap.2.2.2.2.2] at h3; exact absurd hbV (henv_out _ h3)
      obtain ⟨arg', hcnt', _, hnodes, hloops, hkind, hout, hA'⟩ :=
        ihA hap hka hkb hvs haA hbA hed hedA
          (fun p hp hpA ↦ henv_out p hp (Finset.mem_insert_of_mem (Finset.mem_union_right _ hpA)))
          henv_p2
      let N' := applySpec N (annSpec a b 2) hvs
      have hed_N' : ed ∈ N'.nodes := by
        rw [hnodes]; exact Finset.mem_sdiff.2 ⟨hed, by simp [Ne.symm hae, Ne.symm hbe]⟩
      have hSet : insert ed (VB ∪ VA) \ {a, b} = insert ed (VB ∪ (VA \ {a, b})) := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_union,
          Finset.mem_singleton, not_or]
        constructor
        · rintro ⟨rfl | h1 | h2, h1', h2'⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr ⟨h2, h1', h2'⟩)
        · rintro (rfl | h1 | ⟨h2, h1', h2'⟩)
          · exact ⟨Or.inl rfl, Ne.symm hae, Ne.symm hbe⟩
          · exact ⟨Or.inr (Or.inl h1), fun h ↦ Finset.disjoint_left.1 hdisj h1 (h ▸ haA),
              fun h ↦ Finset.disjoint_left.1 hdisj h1 (h ▸ hbA)⟩
          · exact ⟨Or.inr (Or.inr h2), h1', h2'⟩
      have hB' : AffNet N' VB entry env body :=
        affNet_reentry_out (V_act := VA) (S_rem := {a, b}) (S_add := ∅) hB
          (fun p hp hpB ↦ henv_out p hp (Finset.mem_insert_of_mem (Finset.mem_union_left _ hpB)))
          (by simpa [Finset.union_empty] using hnodes)
          (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> assumption)
          (fun w hw ↦ hkind w (by rwa [hnodes])) hout hdisj he_in
          (fun h ↦ he_out (Finset.mem_insert_of_mem (Finset.mem_union_right _ h)))
          (fun p hp hpA ↦ henv_out p hp (Finset.mem_insert_of_mem (Finset.mem_union_right _ hpA)))
      refine ⟨.dead body arg', fun k ↦ by simp [hcnt' k],
        fun hl ↦ ⟨hl, Or.inr rfl⟩, hnodes, hloops, hkind,
        fun x hxN hxV hmxV ↦ hout x hxN
          (fun h ↦ hxV (Finset.mem_insert_of_mem (Finset.mem_union_right _ h)))
          (fun h ↦ hmxV (Finset.mem_insert_of_mem (Finset.mem_union_right _ h))), ?_⟩
      rw [hSet]
      exact AffNet.dead hed_N' (by rw [hkind ed hed_N', hk]) hedB
        (fun h ↦ hedA (Finset.mem_sdiff.1 h).1)
        (Finset.disjoint_of_subset_right Finset.sdiff_subset hdisj) hB' hA'

/-- Lift a rewrite on `.dead body head` across outer dead wrappers inside `arg = wrapDeads head ds`,
keeping the outer eraser node `ed` fixed. -/
theorem affNet_dead_arg_deads_lift {Var : Type u} {N N' : DeltaNet Var}
    {entry : Port} {env : List Port} {body head head' : AffTerm Var}
    {S_rem S_add : Finset ℕ} {ed : ℕ} {VB : Finset ℕ}
    (hnodes : N'.nodes = (N.nodes \ S_rem) ∪ S_add)
    (hkind : ∀ v ∈ N.nodes \ S_rem, N'.kind v = N.kind v)
    (hadd_fresh : ∀ v ∈ S_add, v ∉ N.nodes)
    (hed : ed ∈ N.nodes) (hke : N.kind ed = .eraser) (hedB : ed ∉ VB)
    (hB : AffNet N VB entry env body) :
    ∀ {ds : List (AffTerm Var)} {VA : Finset ℕ},
      ed ∉ VA → Disjoint VB VA →
      AffNet N VA (ed, 0) env (wrapDeads head ds) →
      (∀ p ∈ env, p.1 ∉ insert ed (VB ∪ VA)) →
      (∀ {VA₀ : Finset ℕ}, VA₀ ⊆ VA → AffNet N VA₀ (ed, 0) env head →
        S_rem ⊆ insert ed (VB ∪ VA₀) ∧
        (∀ x : Port, x.1 ∈ N.nodes → x.1 ∉ insert ed (VB ∪ VA₀) →
          (N.mate x).1 ∉ insert ed (VB ∪ VA₀) → N'.mate x = N.mate x) ∧
        AffNet N' (((insert ed (VB ∪ VA₀)) \ S_rem) ∪ S_add) entry env head') →
      ∃ V₀ ⊆ insert ed (VB ∪ VA),
        S_rem ⊆ V₀ ∧
        (∀ x : Port, x.1 ∈ N.nodes → x.1 ∉ V₀ → (N.mate x).1 ∉ V₀ → N'.mate x = N.mate x) ∧
        AffNet N' (((insert ed (VB ∪ VA)) \ S_rem) ∪ S_add) entry env (wrapDeads head' ds)
  | [], VA, _, _, hA, _, hbase => by
    obtain ⟨hsub, hout, h'⟩ := hbase (Finset.Subset.refl _) hA
    exact ⟨insert ed (VB ∪ VA), Finset.Subset.refl _, hsub, hout, h'⟩
  | d :: ds, _, hedA, hdisj, hA, henv, hbase => by
    cases hA with
    | @dead _ _ _ _ ed' VA' VD hed' hke' hed'A hed'D hdisjAD hA' hD =>
      have hed_ne : ed ≠ ed' := fun h ↦ hedA (by rw [h]; exact Finset.mem_insert_self ed' _)
      have hedA' : ed ∉ VA' := fun h ↦
        hedA (Finset.mem_insert_of_mem (Finset.mem_union_left _ h))
      have hdisjBA' : Disjoint VB VA' := Finset.disjoint_of_subset_right
        (fun x hx ↦ Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)) hdisj
      have hdisjBD : Disjoint VB VD := Finset.disjoint_of_subset_right
        (fun x hx ↦ Finset.mem_insert_of_mem (Finset.mem_union_right _ hx)) hdisj
      have hed'B : ed' ∉ VB := Finset.disjoint_right.1 hdisj (Finset.mem_insert_self ed' _)
      have hsub_inner : insert ed (VB ∪ VA') ⊆ insert ed (VB ∪ insert ed' (VA' ∪ VD)) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_union] at hx ⊢
        rcases hx with rfl | h1 | h2
        · exact Or.inl rfl
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr (Or.inr (Or.inl h2)))
      obtain ⟨V₀, hV0_sub, hSrem, hout, hres⟩ :=
        affNet_dead_arg_deads_lift hnodes hkind hadd_fresh hed hke hedB hB hedA' hdisjBA' hA'
          (fun p hp hp0 ↦ henv p hp (hsub_inner hp0))
          (fun hsub h0 ↦ hbase
            (fun x hx ↦ Finset.mem_insert_of_mem (Finset.mem_union_left _ (hsub hx))) h0)
      have hed'_not_in : ed' ∉ insert ed (VB ∪ VA') := by
        simp only [Finset.mem_insert, Finset.mem_union, not_or]
        exact ⟨hed_ne.symm, hed'B, hed'A⟩
      have hed'_not_V0 : ed' ∉ V₀ := fun h ↦ hed'_not_in (hV0_sub h)
      have hdisj_D_in : Disjoint VD (insert ed (VB ∪ VA')) :=
        Finset.disjoint_insert_right.2 ⟨fun h ↦ hedA (Finset.mem_insert_of_mem
          (Finset.mem_union_right _ h)), Finset.disjoint_union_right.2 ⟨hdisjBD.symm, hdisjAD.symm⟩⟩
      have hdisj_DV0 : Disjoint VD V₀ := Finset.disjoint_of_subset_right hV0_sub hdisj_D_in
      have hed'_sdiff : ed' ∈ N.nodes \ S_rem :=
        Finset.mem_sdiff.2 ⟨hed', fun h ↦ hed'_not_V0 (hSrem h)⟩
      have hed'_N' : ed' ∈ N'.nodes := by rw [hnodes]; exact Finset.mem_union_left _ hed'_sdiff
      have hed'_not_add : ed' ∉ S_add := fun h ↦ hadd_fresh ed' h hed'
      have hD' : AffNet N' VD (ed', 0) env d :=
        affNet_reentry_out hD
          (fun p hp hpD ↦ henv p hp (Finset.mem_insert_of_mem (Finset.mem_union_right _
            (Finset.mem_insert_of_mem (Finset.mem_union_right _ hpD)))))
          hnodes hSrem hkind hout hdisj_DV0 hed' hed'_not_V0
          (fun p hp hp0 ↦ henv p hp (hsub_inner (hV0_sub hp0)))
      have hdisj_D_add : Disjoint VD S_add := by
        rw [Finset.disjoint_left]
        intro x hxD hxAdd
        exact hadd_fresh x hxAdd (affNet_subset_nodes hD hxD)
      have hSet : ((insert ed (VB ∪ insert ed' (VA' ∪ VD))) \ S_rem) ∪ S_add =
          insert ed' ((((insert ed (VB ∪ VA')) \ S_rem) ∪ S_add) ∪ VD) := by
        ext x
        simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert]
        constructor
        · rintro (⟨rfl | h1 | (rfl | h2 | h3), hnr⟩ | hadd)
          · exact Or.inr (Or.inl (Or.inl ⟨Or.inl rfl, hnr⟩))
          · exact Or.inr (Or.inl (Or.inl ⟨Or.inr (Or.inl h1), hnr⟩))
          · exact Or.inl rfl
          · exact Or.inr (Or.inl (Or.inl ⟨Or.inr (Or.inr h2), hnr⟩))
          · exact Or.inr (Or.inr h3)
          · exact Or.inr (Or.inl (Or.inr hadd))
        · rintro (rfl | (⟨rfl | h1 | h2, hnr⟩ | hadd) | h3)
          · exact Or.inl ⟨Or.inr (Or.inr (Or.inl rfl)), fun h ↦ hed'_not_V0 (hSrem h)⟩
          · exact Or.inl ⟨Or.inl rfl, hnr⟩
          · exact Or.inl ⟨Or.inr (Or.inl h1), hnr⟩
          · exact Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inl h2))), hnr⟩
          · exact Or.inr hadd
          · exact Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inr h3))),
              fun h ↦ Finset.disjoint_left.1 hdisj_DV0 h3 (hSrem h)⟩
      refine ⟨V₀, fun x hx ↦ hsub_inner (hV0_sub hx), hSrem, hout, ?_⟩
      rw [hSet]
      exact AffNet.dead hed'_N' (by rw [hkind ed' hed'_sdiff, hke'])
        (Finset.notMem_union.2 ⟨fun h ↦ hed'_not_in (Finset.mem_sdiff.1 h).1, hed'_not_add⟩) hed'D
        (Finset.disjoint_union_left.2 ⟨Finset.disjoint_of_subset_left Finset.sdiff_subset
          hdisj_D_in.symm, hdisj_D_add.symm⟩) hres hD'

end Papers.arxiv_2505_20314

end
