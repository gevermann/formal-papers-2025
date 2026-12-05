module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katzper Michno, "On Boolean PCSPs with
   Polynomial Threshold Polymorphisms", arXiv:2509.26248, https://arxiv.org/abs/2509.26248.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_26248.BBKOIndicator
import CslibFrontier.Computability.PCP.Approximation.LabelCover.SmallSoundness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Layered Choice Condition Hardness & `PromiseNP` Membership (Theorem 1.11)

This module proves:

1. `pcsp_mem_promiseNP`: every finite-domain, finite-signature promise CSP `PCSP T` belongs to
   `PromiseNP (encCSP encRel encNat)`.
2. `theorem_layeredChoice_npHard` (**Theorem 1.11**, BWZ21 Corollary 4.2): if the polymorphism
   minion `Pol(A, B)` of a finite nonempty PCSP template `(A, B)` satisfies the layered choice
   condition (`LayeredChoiceCondition`), then `PCSP(A, B)` is NP-hard under polynomial-time
   many-one reductions (`PromiseProblem.NPHard (encCSP encRel encNat) (PCSP T)`).

The hardness proof reduces arbitrarily-small-soundness Label Cover
(`Cslib.Complexity.exists_GapLabelCover_npHard`) to `GeneralPMC n (Pol T.left T.right)` via the
Dinur–Guruswami–Khot–Regev `K`-layered Label Cover construction, and composes with the BBKO21
indicator-structure reduction (`polyTimeReducible_generalPMC_pcsp`).

## Main results

- `pcsp_mem_promiseNP`: `PCSP T ∈ PromiseNP (encCSP encRel encNat)`.
- `theorem_layeredChoice_npHard`: **Theorem 1.11** (BWZ21 Corollary 4.2).
-/

public section

namespace Papers.arxiv_2509_26248

open Finset Function
open Cslib.Logic.PL Cslib.Complexity Cslib.PCP Cslib.PCP.Encoded Turing.MultiTapeTM
open scoped BigOperators

/-! ### `PCSP T ∈ PromiseNP` -/

private def firstIdx (l : List ℕ) (v : ℕ) : ℕ :=
  ((l.zipIdx.find? fun p ↦ p.1 == v).getD (0, 0)).2

private theorem firstIdx_spec {l : List ℕ} {v : ℕ} (hv : v ∈ l) :
    firstIdx l v < l.length ∧ l.getD (firstIdx l v) 0 = v := by
  unfold firstIdx
  cases hfind : l.zipIdx.find? (fun p ↦ p.1 == v) with
  | none =>
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    have hmem : (l[i], i) ∈ l.zipIdx := by
      rw [List.mem_iff_getElem]
      exact ⟨i, by simp [hi], by simp⟩
    have hno := List.find?_eq_none.1 hfind (l[i], i) hmem
    simp at hno
  | some p =>
    have hmem := List.mem_of_find?_eq_some hfind
    have hpred := List.find?_some hfind
    simp only [beq_iff_eq] at hpred
    rw [List.mem_iff_getElem] at hmem
    rcases hmem with ⟨i, hi, hp⟩
    simp only [List.length_zipIdx] at hi
    simp only [List.getElem_zipIdx, Nat.zero_add] at hp
    have hp1 : p.1 = l[i] := by rw [← hp]
    have hp2 : p.2 = i := by rw [← hp]
    simp only [Option.getD_some, hp2]
    refine ⟨hi, ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact hp1.symm.trans hpred

private theorem polyTime_firstIdx {γ : Type} {encIn : γ ↪ List Bool}
    {l : γ → List ℕ} {v : γ → ℕ}
    (hl : ComputableInPolyTime l encIn (encList encNat))
    (hv : ComputableInPolyTime v encIn encNat) :
    ComputableInPolyTime (fun x ↦ firstIdx (l x) (v x)) encIn encUnary := by
  have hzip : ComputableInPolyTime (fun x ↦ (l x).zipIdx)
      encIn (encList (encPair encNat encUnary)) :=
    (ComputableInPolyTime.zipIdx encNat).comp hl
  have htest : ComputableInPolyTime (fun q : ℕ × (ℕ × ℕ) ↦ q.2.1 == q.1)
      (encPair encNat (encPair encNat encUnary)) encBool :=
    ComputableInPolyTime.beq
      ((ComputableInPolyTime.fst encNat encUnary).comp
        (ComputableInPolyTime.snd encNat (encPair encNat encUnary)))
      (ComputableInPolyTime.fst encNat (encPair encNat encUnary))
  have hfind : ComputableInPolyTime
      (fun x ↦ (l x).zipIdx.find? (fun p ↦ p.1 == v x))
      encIn (encOption (encPair encNat encUnary)) :=
    ComputableInPolyTime.findWith htest hv hzip
  have hconst : ComputableInPolyTime (fun _ : γ ↦ ((0 : ℕ), (0 : ℕ)))
      encIn (encPair encNat encUnary) :=
    ComputableInPolyTime.const (0, 0)
  have hget : ComputableInPolyTime
      (fun x ↦ ((l x).zipIdx.find? (fun p ↦ p.1 == v x)).getD (0, 0))
      encIn (encPair encNat encUnary) :=
    ComputableInPolyTime.optionGetDWithInput hfind hconst
  have hsnd : ComputableInPolyTime
      (fun x ↦ (((l x).zipIdx.find? (fun p ↦ p.1 == v x)).getD (0, 0)).2)
      encIn encUnary :=
    (ComputableInPolyTime.snd encNat encUnary).comp hget
  exact hsnd

private theorem length_flatMap_scope_le_encCSP {Rel : Type} (encRel : Rel ↪ List Bool)
    (F : CSP Rel ℕ) :
    (F.flatMap fun c ↦ c.scope).length ≤ (encCSP encRel encNat F).length := by
  induction F with
  | nil => simp [encCSP]
  | cons c F ih =>
    simp only [List.flatMap_cons, List.length_append, encCSP, encList_cons] at ih ⊢
    have hframe : c.scope.length ≤ (frame (encConstraint encRel encNat c)).length := by
      have h1 : (encConstraint encRel encNat c).length ≤
          (frame (encConstraint encRel encNat c)).length := by
        rw [length_frame]; omega
      have h2 : (encList encNat c.scope).length ≤ (encConstraint encRel encNat c).length := by
        rw [encConstraint_apply, encPair_apply, List.length_append]
        dsimp only
        omega
      have h3 : c.scope.length ≤ (encList encNat c.scope).length := by
        rw [length_encList]
        clear h1 h2 ih
        induction c.scope with
        | nil => simp
        | cons x xs ihs => simp; omega
      exact le_trans h3 (le_trans h2 h1)
    omega

private theorem polyTime_allConst {γ ι : Type} {encIn : γ ↪ List Bool}
    (l : List ι) {test : γ → ι → Bool}
    (htest : ∀ i ∈ l, ComputableInPolyTime (fun x ↦ test x i) encIn encBool) :
    ComputableInPolyTime (fun x ↦ l.all (test x)) encIn encBool := by
  induction l with
  | nil => simpa using ComputableInPolyTime.const (encIn := encIn) (encOut := encBool) true
  | cons a t ih =>
    have ha := htest a List.mem_cons_self
    have ht := ih fun i hi ↦ htest i (List.mem_cons_of_mem a hi)
    simpa [List.all_cons] using ha.bool_and' ht

/-- Every finite-domain, finite-signature promise CSP `PCSP T` belongs to `PromiseNP` under the
canonical binary variable encoding `encCSP encRel encNat`. -/
theorem pcsp_mem_promiseNP {Rel : Type} {arity : Rel → ℕ} {A B : Type}
    [Finite A] [Finite Rel] (T : PCSPTemplate Rel arity A B) (encRel : Rel ↪ List Bool) :
    PCSP T ∈ PromiseNP (encCSP encRel encNat) := by
  classical
  rw [mem_PromiseNP_iff]
  by_cases hAne : Nonempty A
  · have : Fintype A := Fintype.ofFinite A
    have : Fintype Rel := Fintype.ofFinite Rel
    let N : ℕ := Fintype.card A
    have hN : 0 < N := Fintype.card_pos
    let eA : A ≃ Fin N := Fintype.equivFin A
    let allRels : List Rel := (Finset.univ : Finset Rel).toList
    let validTuples : (r : Rel) → List (Fin (arity r) → Fin N) := fun r ↦
      ((Finset.univ : Finset (Fin (arity r) → Fin N)).filter
        fun t ↦ (fun j ↦ eA.symm (t j)) ∈ T.left.rel r).toList
    let checkConstraint : (List ℕ × List Bool) × Constraint Rel ℕ → Bool := fun q ↦
      let vars := q.1.1
      let w := q.1.2
      let c := q.2
      allRels.any fun r ↦
        (c.rel == r) && (c.scope.length == arity r) &&
          (validTuples r).any fun t ↦
            (List.finRange (arity r)).all fun j ↦
              let idx := firstIdx vars (c.scope.getD j.1 0)
              (List.finRange N).all fun k ↦
                w.getD (idx * N + k.1) false == decide (k = t j)
    let V : CSP Rel ℕ × List Bool → Bool := fun p ↦
      let vars := p.1.flatMap fun c ↦ c.scope
      p.1.all fun c ↦ checkConstraint ((vars, p.2), c)
    let encIn := encPair (encCSP encRel encNat) encBits
    let encPar := encPair (encList encNat) encBits
    let encCtx := encPair encPar (encConstraint encRel encNat)
    have hvars : ComputableInPolyTime (fun p : CSP Rel ℕ × List Bool ↦ p.1.flatMap (·.scope))
        encIn (encList encNat) := by
      have hmap : ComputableInPolyTime
          (fun p : CSP Rel ℕ × List Bool ↦ p.1.map fun c ↦ c.scope)
          encIn (encList (encList encNat)) :=
        ComputableInPolyTime.mapWith
          (f := fun q : Bool × Constraint Rel ℕ ↦ q.2.scope)
          (encConstraint_scope_polyTime
            (ComputableInPolyTime.snd encBool (encConstraint encRel encNat)))
          (ComputableInPolyTime.const (encIn := encIn) true)
          (ComputableInPolyTime.fst (encCSP encRel encNat) encBits)
      exact (ComputableInPolyTime.flatten encNat).comp hmap
    have hcheck : ComputableInPolyTime checkConstraint encCtx encBool := by
      refine ComputableInPolyTime.anyConst allRels fun r _ ↦ ?_
      have hc : ComputableInPolyTime (fun q : (List ℕ × List Bool) × Constraint Rel ℕ ↦ q.2)
          encCtx (encConstraint encRel encNat) := ComputableInPolyTime.snd encPar _
      have hvars_q : ComputableInPolyTime
          (fun q : (List ℕ × List Bool) × Constraint Rel ℕ ↦ q.1.1) encCtx (encList encNat) :=
        (ComputableInPolyTime.fst encPar _).fst'
      have hw_q : ComputableInPolyTime
          (fun q : (List ℕ × List Bool) × Constraint Rel ℕ ↦ q.1.2) encCtx encBits :=
        (ComputableInPolyTime.fst encPar _).snd'
      have hrel : ComputableInPolyTime (fun q : (List ℕ × List Bool) × Constraint Rel ℕ ↦
          q.2.rel == r) encCtx encBool :=
        ComputableInPolyTime.beq (encConstraint_rel_polyTime hc) (ComputableInPolyTime.const r)
      have hlen : ComputableInPolyTime (fun q : (List ℕ × List Bool) × Constraint Rel ℕ ↦
          q.2.scope.length == arity r) encCtx encBool :=
        ComputableInPolyTime.unary_beq
          ((ComputableInPolyTime.length_list encNat).comp (encConstraint_scope_polyTime hc))
          (ComputableInPolyTime.const (arity r))
      have htup : ComputableInPolyTime
          (fun q : (List ℕ × List Bool) × Constraint Rel ℕ ↦
            (validTuples r).any fun t ↦
              (List.finRange (arity r)).all fun j ↦
                let idx := firstIdx q.1.1 (q.2.scope.getD j.1 0)
                (List.finRange N).all fun k ↦
                  q.1.2.getD (idx * N + k.1) false == decide (k = t j))
          encCtx encBool := by
        refine ComputableInPolyTime.anyConst (validTuples r) fun t _ ↦ ?_
        refine polyTime_allConst (List.finRange (arity r)) fun j _ ↦ ?_
        have hv_j : ComputableInPolyTime
            (fun q : (List ℕ × List Bool) × Constraint Rel ℕ ↦ q.2.scope.getD j.1 0)
            encCtx encNat :=
          ComputableInPolyTime.listGetDWithInput (encConstraint_scope_polyTime hc)
            (ComputableInPolyTime.const j.1) 0
        have hidx_j := polyTime_firstIdx hvars_q hv_j
        refine polyTime_allConst (List.finRange N) fun k _ ↦ ?_
        have hpos : ComputableInPolyTime
            (fun q : (List ℕ × List Bool) × Constraint Rel ℕ ↦
              firstIdx q.1.1 (q.2.scope.getD j.1 0) * N + k.1) encCtx encUnary :=
          ComputableInPolyTime.unary_add'
            (ComputableInPolyTime.unary_mul' hidx_j (ComputableInPolyTime.const N))
            (ComputableInPolyTime.const k.1)
        exact ComputableInPolyTime.beq
          (ComputableInPolyTime.bitsGetDWithInput hw_q hpos false)
          (ComputableInPolyTime.const (decide (k = t j)))
      exact (hrel.bool_and' hlen).bool_and' htup
    have hV : ComputableInPolyTime V encIn encBool :=
      ComputableInPolyTime.allWith hcheck (hvars.prod (ComputableInPolyTime.snd _ _))
        (ComputableInPolyTime.fst _ _)
    refine ⟨Polynomial.C N * Polynomial.X, V, hV, fun F hF ↦ ?_, fun F hF w _ ↦ ?_⟩
    · rw [mem_pcsp_yes_iff, cspHasHom_iff] at hF
      obtain ⟨hwf, φ, hφ⟩ := hF
      let vars := F.flatMap (·.scope)
      let M := (encCSP encRel encNat F).length
      have hlen_le : vars.length ≤ M := length_flatMap_scope_le_encCSP encRel F
      let w : List Bool := (List.range (N * M)).map fun pos ↦
        let i := pos / N
        let k := pos % N
        decide (k = (eA (φ (vars.getD i 0))).1)
      have hw_len : w.length = (Polynomial.C N * Polynomial.X).eval M := by
        simp [w, Polynomial.eval_mul, Polynomial.eval_X]
      refine ⟨w, hw_len, ?_⟩
      simp only [V, List.all_eq_true]
      intro c hc
      have hclen : c.scope.length = arity c.rel := hwf c hc
      have hcsat := hφ c hc hclen
      simp only [checkConstraint, List.any_eq_true]
      refine ⟨c.rel, Finset.mem_toList.2 (Finset.mem_univ _), ?_⟩
      simp only [beq_self_eq_true, Bool.true_and, hclen, List.any_eq_true]
      let t : Fin (arity c.rel) → Fin N := fun j ↦ eA (φ (c.scope[j.1]'(hclen.symm ▸ j.2)))
      refine ⟨t, ?_, ?_⟩
      · simp only [validTuples, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
        have hteq : (fun j : Fin (arity c.rel) ↦ eA.symm (t j)) =
            fun j : Fin (arity c.rel) ↦ φ (c.scope[j.1]'(hclen.symm ▸ j.2)) := by
          funext j; simp [t]
        rw [hteq]; exact hcsat
      · rw [List.all_eq_true]
        intro j _
        rw [List.all_eq_true]
        intro k _
        have hjlt : j.1 < c.scope.length := hclen.symm ▸ j.2
        have hget : c.scope.getD j.1 0 = c.scope[j.1]'hjlt := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjlt, Option.getD_some]
        have hvmem : c.scope[j.1]'hjlt ∈ vars :=
          List.mem_flatMap.2 ⟨c, hc, List.getElem_mem hjlt⟩
        obtain ⟨hidx_lt, hvars_idx⟩ := firstIdx_spec hvmem
        have hpos_lt : firstIdx vars (c.scope.getD j.1 0) * N + k.1 < N * M := by
          rw [hget]
          have h1 : firstIdx vars (c.scope[j.1]'hjlt) + 1 ≤ M := by omega
          have h2 := Nat.mul_le_mul_right N h1
          have hk := k.2
          nlinarith
        have hw_get : w.getD (firstIdx vars (c.scope.getD j.1 0) * N + k.1) false =
            decide (k = t j) := by
          have hltw : firstIdx vars (c.scope.getD j.1 0) * N + k.1 < w.length := by
            simpa [w] using hpos_lt
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hltw, Option.getD_some]
          simp only [w, List.getElem_map, List.getElem_range]
          have hdiv : (firstIdx vars (c.scope.getD j.1 0) * N + k.1) / N =
              firstIdx vars (c.scope.getD j.1 0) := by
            rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt k.2, Nat.add_zero]
          have hmod : (firstIdx vars (c.scope.getD j.1 0) * N + k.1) % N = k.1 := by
            rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt k.2]
          rw [hdiv, hmod, hget, hvars_idx]
          simp only [t, Fin.ext_iff]
        rw [beq_iff_eq]
        exact hw_get
    · rw [← Bool.not_eq_true]
      intro hVt
      rw [mem_pcsp_no_iff] at hF
      let vars := F.flatMap (·.scope)
      have hwf : F.WellFormed arity := by
        intro c hc
        have hct := (List.all_eq_true.1 hVt) c hc
        simp only [checkConstraint, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hct
        rcases hct with ⟨r, _, ⟨rfl, hlen⟩, _⟩
        exact hlen
      have hnotR : ¬ CSPHasHom T.right F := hF.resolve_left (not_not.2 hwf)
      let φ : ℕ → A := fun v ↦
        eA.symm (((List.finRange N).find?
          fun k ↦ w.getD (firstIdx vars v * N + k.1) false).getD ⟨0, hN⟩)
      have hhomL : CSPHasHom T.left F := by
        rw [cspHasHom_iff]
        refine ⟨φ, fun c hc hclen ↦ ?_⟩
        have hct := (List.all_eq_true.1 hVt) c hc
        simp only [checkConstraint, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hct
        rcases hct with ⟨r, _, ⟨rfl, _⟩, htup⟩
        rcases htup with ⟨t, htmem, hbits⟩
        simp only [validTuples, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ,
          true_and] at htmem
        have hφ_eq : (fun j : Fin (arity c.rel) ↦ φ (c.scope[j.1]'(hclen.symm ▸ j.2))) =
            fun j : Fin (arity c.rel) ↦ eA.symm (t j) := by
          funext j
          have hjbits := (List.all_eq_true.1 hbits) j (List.mem_finRange j)
          have hjlt : j.1 < c.scope.length := hclen.symm ▸ j.2
          have hget : c.scope.getD j.1 0 = c.scope[j.1]'hjlt := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjlt, Option.getD_some]
          have hbit_k : ∀ k : Fin N,
              w.getD (firstIdx vars (c.scope[j.1]'hjlt) * N + k.1) false = decide (k = t j) := by
            intro k
            have hk := (List.all_eq_true.1 hjbits) k (List.mem_finRange k)
            rw [beq_iff_eq, hget] at hk
            exact hk
          have hfind : ((List.finRange N).find?
              fun k ↦ w.getD (firstIdx vars (c.scope[j.1]'hjlt) * N + k.1) false) = some (t j) := by
            cases hf : (List.finRange N).find?
                (fun k ↦ w.getD (firstIdx vars (c.scope[j.1]'hjlt) * N + k.1) false) with
            | none =>
              have hno := List.find?_eq_none.1 hf (t j) (List.mem_finRange (t j))
              have h1 := hbit_k (t j)
              rw [List.getD_eq_getElem?_getD] at h1
              simp [h1] at hno
            | some k =>
              have hpk := List.find?_some hf
              rw [hbit_k k, decide_eq_true_eq] at hpk
              exact congrArg some hpk
          simp only [φ, hfind, Option.getD_some]
        rw [hφ_eq]
        exact htmem
      obtain ⟨hT⟩ := T.hom
      rw [cspHasHom_iff] at hhomL
      obtain ⟨ψ, hψ⟩ := hhomL
      exact hnotR (cspHasHom_iff.2 ⟨hT.toFun ∘ ψ, fun c hc hlen ↦
        hT.map_rel' c.rel _ (hψ c hc hlen)⟩)
  · have hEmpty : IsEmpty A := not_nonempty_iff.1 hAne
    refine ⟨0, fun _ ↦ false, ComputableInPolyTime.const false, fun F hF ↦ ?_,
      fun _ _ _ _ ↦ rfl⟩
    rw [mem_pcsp_yes_iff, cspHasHom_iff] at hF
    obtain ⟨_, φ, _⟩ := hF
    exact (hEmpty.false (φ 0)).elim

/-! ### Dinur–Guruswami–Khot–Regev `K`-Layered Label Cover → `GeneralPMC` -/

section LayeredReduction

/-- A label tuple at layer `ℓ` of the `(m + 1)`-layer Label Cover instance: the first `min ℓ m`
coordinates carry right labels in `γ`, and the remaining `m - ℓ` coordinates carry left labels in
`β`. -/
private abbrev LayerLabel (β γ : Type) (m ℓ : ℕ) : Type :=
  (Fin (min ℓ m) → γ) × (Fin (m - ℓ) → β)

private abbrev layerArity (β γ : Type) [Fintype β] [Fintype γ] (m ℓ : ℕ) : ℕ :=
  Fintype.card (LayerLabel β γ m ℓ)

private theorem layerArity_pos {β γ : Type} [Fintype β] [Nonempty β] [Fintype γ] [Nonempty γ]
    (m ℓ : ℕ) : 0 < layerArity β γ m ℓ :=
  Fintype.card_pos

private def maxLayerArity (β γ : Type) [Fintype β] [Fintype γ] (m : ℕ) : ℕ :=
  (max (Fintype.card β) (Fintype.card γ)) ^ m

private theorem layerArity_le_max {β γ : Type} [Fintype β] [Fintype γ] (m ℓ : ℕ) :
    layerArity β γ m ℓ ≤ maxLayerArity β γ m := by
  unfold layerArity maxLayerArity
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have h1 : Fintype.card γ ^ min ℓ m ≤ (max (Fintype.card β) (Fintype.card γ)) ^ min ℓ m :=
    Nat.pow_le_pow_left (le_max_right _ _) _
  have h2 : Fintype.card β ^ (m - ℓ) ≤ (max (Fintype.card β) (Fintype.card γ)) ^ (m - ℓ) :=
    Nat.pow_le_pow_left (le_max_left _ _) _
  calc Fintype.card γ ^ min ℓ m * Fintype.card β ^ (m - ℓ)
      ≤ (max (Fintype.card β) (Fintype.card γ)) ^ min ℓ m *
          (max (Fintype.card β) (Fintype.card γ)) ^ (m - ℓ) := Nat.mul_le_mul h1 h2
    _ = (max (Fintype.card β) (Fintype.card γ)) ^ (min ℓ m + (m - ℓ)) := (pow_add _ _ _).symm
    _ = (max (Fintype.card β) (Fintype.card γ)) ^ m := by congr 1; omega

private def stepLabel {β γ : Type} {m ℓ : ℕ} (hℓ : ℓ < m) (π : β → γ)
    (x : LayerLabel β γ m ℓ) : LayerLabel β γ m (ℓ + 1) :=
  (fun t ↦ if ht : t.1 < ℓ then x.1 ⟨t.1, by omega⟩ else π (x.2 ⟨0, by omega⟩),
   fun t ↦ x.2 ⟨t.1 + 1, by omega⟩)

private noncomputable def stepLabelFin {β γ : Type} [Fintype β] [Fintype γ] {m ℓ : ℕ}
    (hℓ : ℓ < m) (π : β → γ) :
    Fin (layerArity β γ m ℓ) → Fin (layerArity β γ m (ℓ + 1)) :=
  fun i ↦ Fintype.equivFin (LayerLabel β γ m (ℓ + 1))
    (stepLabel hℓ π ((Fintype.equivFin (LayerLabel β γ m ℓ)).symm i))

private def readLeftCoord {β γ : Type} {m ℓ : ℕ} (hℓ : ℓ < m)
    (x : LayerLabel β γ m ℓ) : β :=
  x.2 ⟨0, by omega⟩

private def readRightCoord {β γ : Type} {m ℓ : ℕ} (i : ℕ) (hi : i < ℓ) (him : i < m)
    (x : LayerLabel β γ m ℓ) : γ :=
  x.1 ⟨i, by omega⟩

private theorem readRightCoord_stepLabel_eq {β γ : Type} {m ℓ : ℕ} (hℓ : ℓ < m) (π : β → γ)
    (x : LayerLabel β γ m ℓ) :
    readRightCoord ℓ (Nat.lt_succ_self ℓ) hℓ (stepLabel hℓ π x) =
      π (readLeftCoord hℓ x) := by
  simp [readRightCoord, readLeftCoord, stepLabel]

private theorem readRightCoord_stepLabel_lt {β γ : Type} {m ℓ : ℕ} (hℓ : ℓ < m) (π : β → γ)
    (x : LayerLabel β γ m ℓ) {i : ℕ} (hi : i < ℓ) :
    readRightCoord i (Nat.lt_succ_of_lt hi) (lt_trans hi hℓ) (stepLabel hℓ π x) =
      readRightCoord i hi (lt_trans hi hℓ) x := by
  simp [readRightCoord, stepLabel, hi]

private def graphVertexBound {C : Type} (g : Graph C) : ℕ :=
  g.edges.foldl (fun acc e ↦ max acc (max e.src e.dst + 1)) 1

private theorem graphVertexBound_pos {C : Type} (g : Graph C) : 0 < graphVertexBound g := by
  unfold graphVertexBound
  suffices ∀ (l : List (Edge C)) (acc : ℕ), 0 < acc →
      0 < l.foldl (fun a e ↦ max a (max e.src e.dst + 1)) acc from
    this g.edges 1 Nat.zero_lt_one
  intro l
  induction l with
  | nil => intro acc h; exact h
  | cons e es ih =>
    intro acc h
    exact ih _ (lt_of_lt_of_le h (le_max_left _ _))

private theorem lt_graphVertexBound {C : Type} (g : Graph C) {e : Edge C} (he : e ∈ g.edges) :
    e.src < graphVertexBound g ∧ e.dst < graphVertexBound g := by
  unfold graphVertexBound
  have hmono : ∀ (l : List (Edge C)) (acc : ℕ),
      acc ≤ l.foldl (fun a e ↦ max a (max e.src e.dst + 1)) acc := by
    intro l
    induction l with
    | nil => intro acc; exact le_rfl
    | cons x xs ih =>
      intro acc
      exact le_trans (le_max_left _ _) (ih _)
  suffices ∀ (l : List (Edge C)) (acc : ℕ), e ∈ l →
      max e.src e.dst + 1 ≤ l.foldl (fun a x ↦ max a (max x.src x.dst + 1)) acc by
    have h := this g.edges 1 he
    exact ⟨by omega, by omega⟩
  intro l
  induction l with
  | nil => intro _ h; cases h
  | cons x xs ih =>
    intro acc h
    rcases List.mem_cons.1 h with rfl | hxs
    · exact le_trans (le_max_right _ _) (hmono xs _)
    · exact ih _ hxs

private theorem polyTime_graphVertexBound {C : Type} (encC : C ↪ List Bool) :
    ComputableInPolyTime (graphVertexBound (C := C)) (Graph.encoding encC) encUnary := by
  have hstep : ComputableInPolyTime
      (fun p : ℕ × Edge C ↦ max p.1 (max p.2.src p.2.dst + 1))
      (encPair encUnary (Edge.encoding encC)) encUnary := by
    have hsrc : ComputableInPolyTime (fun p : ℕ × Edge C ↦ p.2.src)
        (encPair encUnary (Edge.encoding encC)) encUnary :=
      Edge.isPolyTime_src (ComputableInPolyTime.snd encUnary (Edge.encoding encC))
    have hdst : ComputableInPolyTime (fun p : ℕ × Edge C ↦ p.2.dst)
        (encPair encUnary (Edge.encoding encC)) encUnary :=
      Edge.isPolyTime_dst (ComputableInPolyTime.snd encUnary (Edge.encoding encC))
    have hm1 := ComputableInPolyTime.unary_max.comp (hsrc.prod hdst)
    have hm2 := ComputableInPolyTime.unary_add' hm1 (ComputableInPolyTime.const 1)
    exact ComputableInPolyTime.unary_max.comp ((ComputableInPolyTime.fst _ _).prod hm2)
  have hed : ComputableInPolyTime (fun g : Graph C ↦ g.edges)
      (Graph.encoding encC) (encList (Edge.encoding encC)) :=
    Graph.isPolyTime_edges ComputableInPolyTime.id'
  have hfold := (ComputableInPolyTime.foldl_spec
    (encIn := encList (Edge.encoding encC)) (encA := Edge.encoding encC) (encB := encUnary)
    (list := id) (init := fun _ ↦ 1)
    (step := fun acc e ↦ max acc (max e.src e.dst + 1))
    ComputableInPolyTime.id' (ComputableInPolyTime.const 1) hstep
    (fun es _ acc ↦ acc ≤ (encList (Edge.encoding encC) es).length + 1)
    (fun _ ↦ by omega)
    (fun es _ acc e hpref hacc ↦ by
      have he_mem : e ∈ es := hpref.subset (by simp)
      have he_len : (Edge.encoding encC e).length ≤ (encList (Edge.encoding encC) es).length :=
        (inferInstance : SizedListEncoding (Edge.encoding encC)
          (encList (Edge.encoding encC))).length_elem_le es e he_mem
      have hsrc_le : e.src ≤ (Edge.encoding encC e).length := by
        change e.src ≤
          (encPair encUnary (encPair encUnary encC) (e.src, e.dst, e.constraint)).length
        simp only [length_encPair, encUnary_apply, List.length_replicate]; omega
      have hdst_le : e.dst ≤ (Edge.encoding encC e).length := by
        change e.dst ≤
          (encPair encUnary (encPair encUnary encC) (e.src, e.dst, e.constraint)).length
        simp only [length_encPair, encUnary_apply, List.length_replicate]; omega
      omega)
    (size := fun es ↦ (encList (Edge.encoding encC) es).length + 1)
    (PolyBounded.self.add (PolyBounded.const 1))
    (fun _ _ _ _ hle ↦ by simpa using hle)).1
  exact hfold.comp hed

/-- Base-`V` encoding of a tuple `v : Fin m → ℕ`. -/
private def baseV (V : ℕ) {m : ℕ} (v : Fin m → ℕ) : ℕ :=
  ∑ t : Fin m, v t * V ^ t.1

private theorem baseV_lt {V m : ℕ} (v : Fin m → ℕ) (hv : ∀ t, v t < V) :
    baseV V v < V ^ m := by
  induction m with
  | zero => simp [baseV]
  | succ m ih =>
    unfold baseV
    rw [Fin.sum_univ_castSucc]
    have hprev : ∑ i : Fin m, v i.castSucc * V ^ (i.castSucc : Fin (m + 1)).1 < V ^ m :=
      ih (fun i ↦ v i.castSucc) (fun i ↦ hv i.castSucc)
    have hlast : v (Fin.last m) + 1 ≤ V := hv (Fin.last m)
    have h1 : (v (Fin.last m) + 1) * V ^ m ≤ V * V ^ m := Nat.mul_le_mul_right _ hlast
    simp only [Fin.val_last, pow_succ']
    linarith

private def insertCoord (V ℓ lo hi u : ℕ) : ℕ :=
  lo + u * V ^ ℓ + hi * V ^ (ℓ + 1)

private theorem insertCoord_lt {V m ℓ lo hi u : ℕ} (hℓ : ℓ < m)
    (hlo : lo < V ^ ℓ) (hhi : hi < V ^ (m - 1 - ℓ)) (hu : u < V) :
    insertCoord V ℓ lo hi u < V ^ m := by
  unfold insertCoord
  have h1 : (u + 1) * V ^ ℓ ≤ V * V ^ ℓ := Nat.mul_le_mul_right _ hu
  rw [add_mul, one_mul] at h1
  have h2 : lo + u * V ^ ℓ < V ^ (ℓ + 1) := by
    rw [pow_succ']
    linarith
  have h3 : (hi + 1) * V ^ (ℓ + 1) ≤ V ^ (m - 1 - ℓ) * V ^ (ℓ + 1) :=
    Nat.mul_le_mul_right _ hhi
  have h4 : V ^ (m - 1 - ℓ) * V ^ (ℓ + 1) = V ^ m := by
    rw [← pow_add]
    congr 1; omega
  linarith

private theorem baseV_split {V m ℓ : ℕ} (hℓ : ℓ < m) (v : Fin m → ℕ)
    (hv : ∀ t, v t < V) :
    ∃ lo hi,
      lo < V ^ ℓ ∧ hi < V ^ (m - 1 - ℓ) ∧
      (∀ (u : ℕ), baseV V (Function.update v ⟨ℓ, hℓ⟩ u) = insertCoord V ℓ lo hi u) := by
  let lo : ℕ := baseV V (fun i : Fin ℓ ↦ v ⟨i.1, lt_trans i.2 hℓ⟩)
  let hi : ℕ := baseV V (fun j : Fin (m - 1 - ℓ) ↦ v ⟨ℓ + 1 + j.1, by omega⟩)
  refine ⟨lo, hi, baseV_lt _ (fun i ↦ hv _), baseV_lt _ (fun j ↦ hv _), fun u ↦ ?_⟩
  unfold baseV insertCoord
  have hpart : (Finset.univ : Finset (Fin m)) =
      (Finset.univ.filter fun t : Fin m ↦ t.1 < ℓ) ∪
      ({⟨ℓ, hℓ⟩} ∪ (Finset.univ.filter fun t : Fin m ↦ ℓ < t.1)) := by
    ext t
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton,
      true_and, true_iff, Fin.ext_iff]
    omega
  have hd1 : Disjoint (Finset.univ.filter fun t : Fin m ↦ t.1 < ℓ)
      ({⟨ℓ, hℓ⟩} ∪ (Finset.univ.filter fun t : Fin m ↦ ℓ < t.1)) := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht1
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
      true_and, Fin.ext_iff] at ht2
    omega
  have hd2 : Disjoint ({⟨ℓ, hℓ⟩} : Finset (Fin m))
      (Finset.univ.filter fun t : Fin m ↦ ℓ < t.1) := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    simp only [Finset.mem_singleton, Fin.ext_iff] at ht1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht2
    omega
  rw [hpart, Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_singleton]
  have hmid : Function.update v ⟨ℓ, hℓ⟩ u ⟨ℓ, hℓ⟩ * V ^ ℓ = u * V ^ ℓ := by
    simp
  have hlow : ∑ t ∈ Finset.univ.filter (fun t : Fin m ↦ t.1 < ℓ),
      Function.update v ⟨ℓ, hℓ⟩ u t * V ^ t.1 = lo := by
    refine Finset.sum_bij (fun t ht ↦ (⟨t.1, (Finset.mem_filter.1 ht).2⟩ : Fin ℓ))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a _ b _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun i _ ↦ ⟨⟨i.1, lt_trans i.2 hℓ⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, i.2⟩, rfl⟩)
      (fun t ht ↦ ?_)
    have hlt : t.1 < ℓ := (Finset.mem_filter.1 ht).2
    have hne : t ≠ ⟨ℓ, hℓ⟩ := fun h ↦ by rw [h] at hlt; exact lt_irrefl _ hlt
    simp [Function.update_of_ne hne]
  have hhigh : ∑ t ∈ Finset.univ.filter (fun t : Fin m ↦ ℓ < t.1),
      Function.update v ⟨ℓ, hℓ⟩ u t * V ^ t.1 = hi * V ^ (ℓ + 1) := by
    rw [show hi * V ^ (ℓ + 1) =
        ∑ j : Fin (m - 1 - ℓ), v ⟨ℓ + 1 + j.1, by omega⟩ * V ^ j.1 * V ^ (ℓ + 1) from
      Finset.sum_mul _ _ _]
    refine Finset.sum_bij (fun t ht ↦ (⟨t.1 - (ℓ + 1), by
        have := (Finset.mem_filter.1 ht).2; have := t.2; omega⟩ : Fin (m - 1 - ℓ)))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a ha b hb h ↦ by
        have ha' := (Finset.mem_filter.1 ha).2
        have hb' := (Finset.mem_filter.1 hb).2
        have hv' : a.1 - (ℓ + 1) = b.1 - (ℓ + 1) := by simpa using congrArg Fin.val h
        exact Fin.ext (by omega))
      (fun j _ ↦ ⟨⟨ℓ + 1 + j.1, by omega⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp; omega⟩,
        Fin.ext (by dsimp; omega)⟩)
      (fun t ht ↦ ?_)
    have hgt : ℓ < t.1 := (Finset.mem_filter.1 ht).2
    have hne : t ≠ ⟨ℓ, hℓ⟩ := fun h ↦ by rw [h] at hgt; exact lt_irrefl _ hgt
    rw [Function.update_of_ne hne, mul_assoc, ← pow_add]
    have hidx : (⟨ℓ + 1 + (t.1 - (ℓ + 1)), by have := t.2; omega⟩ : Fin m) = t :=
      Fin.ext (by dsimp; omega)
    dsimp only
    rw [hidx]
    congr 2; omega
  rw [hlow, hmid, hhigh]
  ring

private def decodeBaseV (V m idx : ℕ) (t : Fin m) : ℕ :=
  (idx / V ^ t.1) % V

private theorem decodeBaseV_insertCoord_eq {V m ℓ lo hi u : ℕ} (hV : 0 < V) (hℓ : ℓ < m)
    (hlo : lo < V ^ ℓ) (hu : u < V) :
    decodeBaseV V m (insertCoord V ℓ lo hi u) ⟨ℓ, hℓ⟩ = u := by
  unfold decodeBaseV insertCoord
  have h1 : lo + u * V ^ ℓ + hi * V ^ (ℓ + 1) = lo + (u + hi * V) * V ^ ℓ := by
    rw [pow_succ]; ring
  rw [h1, Nat.add_mul_div_right _ _ (pow_pos hV ℓ), Nat.div_eq_of_lt hlo, Nat.zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hu]

private theorem decodeBaseV_insertCoord_lt {V m ℓ lo hi u : ℕ} (hV : 0 < V)
    (t : Fin m) (ht : t.1 < ℓ) :
    decodeBaseV V m (insertCoord V ℓ lo hi u) t = (lo / V ^ t.1) % V := by
  unfold decodeBaseV insertCoord
  have hpow1 : V ^ ℓ = V ^ (ℓ - t.1) * V ^ t.1 := by rw [← pow_add]; congr 1; omega
  have hpow2 : V ^ (ℓ + 1) = V ^ (ℓ + 1 - t.1) * V ^ t.1 := by rw [← pow_add]; congr 1; omega
  have hsplit : lo + u * V ^ ℓ + hi * V ^ (ℓ + 1) =
      lo + (u * V ^ (ℓ - t.1) + hi * V ^ (ℓ + 1 - t.1)) * V ^ t.1 := by
    rw [hpow1, hpow2]; ring
  rw [hsplit, Nat.add_mul_div_right _ _ (pow_pos hV t.1)]
  have hpow3 : V ^ (ℓ - t.1) = V ^ (ℓ - t.1 - 1) * V := by rw [← pow_succ]; congr 1; omega
  have hpow4 : V ^ (ℓ + 1 - t.1) = V ^ (ℓ - t.1) * V := by rw [← pow_succ]; congr 1; omega
  rw [hpow3, hpow4]
  have hmul : u * (V ^ (ℓ - t.1 - 1) * V) + hi * (V ^ (ℓ - t.1) * V) =
      (u * V ^ (ℓ - t.1 - 1) + hi * V ^ (ℓ - t.1)) * V := by ring
  rw [hmul, Nat.add_mul_mod_self_right]

private theorem decodeBaseV_insertCoord_gt {V m ℓ lo hi u : ℕ} (hV : 0 < V)
    (hlo : lo < V ^ ℓ) (hu : u < V) (t : Fin m) (ht : ℓ < t.1) :
    decodeBaseV V m (insertCoord V ℓ lo hi u) t = (hi / V ^ (t.1 - (ℓ + 1))) % V := by
  unfold decodeBaseV insertCoord
  have hsmall : lo + u * V ^ ℓ < V ^ (ℓ + 1) := by
    have h1 : (u + 1) * V ^ ℓ ≤ V * V ^ ℓ := Nat.mul_le_mul_right _ hu
    rw [add_mul, one_mul] at h1
    rw [pow_succ']; linarith
  have hpow : V ^ t.1 = V ^ (ℓ + 1) * V ^ (t.1 - (ℓ + 1)) := by
    rw [← pow_add]; congr 1; omega
  rw [hpow, ← Nat.div_div_eq_div_mul,
    Nat.add_mul_div_right _ _ (pow_pos hV (ℓ + 1)), Nat.div_eq_of_lt hsmall, Nat.zero_add]

/-- The `(m + 1)`-layer minor condition constructed from a 2-layer Label Cover graph `g`. -/
private noncomputable def layeredMC (β γ : Type) [Fintype β] [Fintype γ]
    (m : ℕ) (g : Graph (β → γ)) : MinorCondition (maxLayerArity β γ m) :=
  let V := graphVertexBound g
  (List.finRange m).flatMap fun ℓ ↦
    let pLow := V ^ ℓ.1
    let pHigh := V ^ (m - 1 - ℓ.1)
    let pAll := V ^ m
    (List.range pLow).flatMap fun lo ↦
      (List.range pHigh).flatMap fun hi ↦
        g.edges.map fun e ↦
          let mapL : List ℕ :=
            (List.finRange (layerArity β γ m ℓ.1)).map fun i ↦
              (stepLabelFin (β := β) (γ := γ) ℓ.2 e.constraint i).1
          ⟨ℓ.1 * pAll + insertCoord V ℓ.1 lo hi e.src,
           (ℓ.1 + 1) * pAll + insertCoord V ℓ.1 lo hi e.dst,
           layerArity β γ m ℓ.1,
           layerArity β γ m (ℓ.1 + 1),
           mapL⟩

private theorem layeredMC_wellFormed {β γ : Type} [Fintype β] [Nonempty β] [Fintype γ] [Nonempty γ]
    (m : ℕ) (g : Graph (β → γ)) :
    GeneralMinorCondition.WellFormed (layeredMC β γ m g) := by
  rw [generalMinorCondition_wellFormed_iff]
  have hV : 0 < graphVertexBound g := graphVertexBound_pos g
  have hmem : ∀ idn ∈ layeredMC β γ m g,
      ∃ (ℓ : Fin m) (lo hi : ℕ) (e : Edge (β → γ)),
        lo < graphVertexBound g ^ ℓ.1 ∧
        hi < graphVertexBound g ^ (m - 1 - ℓ.1) ∧
        e ∈ g.edges ∧
        idn = ⟨ℓ.1 * graphVertexBound g ^ m + insertCoord (graphVertexBound g) ℓ.1 lo hi e.src,
          (ℓ.1 + 1) * graphVertexBound g ^ m + insertCoord (graphVertexBound g) ℓ.1 lo hi e.dst,
          layerArity β γ m ℓ.1, layerArity β γ m (ℓ.1 + 1),
          (List.finRange (layerArity β γ m ℓ.1)).map fun i ↦
            (stepLabelFin (β := β) (γ := γ) ℓ.2 e.constraint i).1⟩ := by
    intro idn hidn
    simp only [layeredMC, List.mem_flatMap, List.mem_range, List.mem_map] at hidn
    rcases hidn with ⟨ℓ, _, lo, hlo, hi, hhi, e, he, rfl⟩
    exact ⟨ℓ, lo, hi, e, hlo, hhi, he, rfl⟩
  have hlayer_div : ∀ (ℓ : Fin m) (lo hi : ℕ) (e : Edge (β → γ)),
      lo < graphVertexBound g ^ ℓ.1 → hi < graphVertexBound g ^ (m - 1 - ℓ.1) → e ∈ g.edges →
      (ℓ.1 * graphVertexBound g ^ m + insertCoord (graphVertexBound g) ℓ.1 lo hi e.src) /
        graphVertexBound g ^ m = ℓ.1 ∧
      ((ℓ.1 + 1) * graphVertexBound g ^ m + insertCoord (graphVertexBound g) ℓ.1 lo hi e.dst) /
        graphVertexBound g ^ m = ℓ.1 + 1 := by
    intro ℓ lo hi e hlo hhi he
    obtain ⟨hsrc, hdst⟩ := lt_graphVertexBound g he
    have hlt1 := insertCoord_lt ℓ.2 hlo hhi hsrc
    have hlt2 := insertCoord_lt ℓ.2 hlo hhi hdst
    have hp : 0 < graphVertexBound g ^ m := pow_pos hV m
    refine ⟨?_, ?_⟩
    · rw [Nat.mul_comm, Nat.mul_add_div hp, Nat.div_eq_of_lt hlt1, Nat.add_zero]
    · rw [Nat.mul_comm, Nat.mul_add_div hp, Nat.div_eq_of_lt hlt2, Nat.add_zero]
  refine ⟨fun idn hidn ↦ ?_, fun e₁ he₁ e₂ he₂ ↦ ?_⟩
  · rcases hmem idn hidn with ⟨ℓ, _, _, e, _, _, _, rfl⟩
    rw [minorIdentity_wellFormed_iff]
    refine ⟨layerArity_pos (β := β) (γ := γ) m ℓ.1, layerArity_le_max (β := β) (γ := γ) m ℓ.1,
      layerArity_pos (β := β) (γ := γ) m (ℓ.1 + 1),
      layerArity_le_max (β := β) (γ := γ) m (ℓ.1 + 1),
      by simp, fun y hy ↦ ?_⟩
    simp only [List.mem_map] at hy
    rcases hy with ⟨i, _, rfl⟩
    exact (stepLabelFin (β := β) (γ := γ) ℓ.2 e.constraint i).2
  · rcases hmem e₁ he₁ with ⟨ℓ₁, lo₁, hi₁, ed₁, hlo₁, hhi₁, hed₁, rfl⟩
    rcases hmem e₂ he₂ with ⟨ℓ₂, lo₂, hi₂, ed₂, hlo₂, hhi₂, hed₂, rfl⟩
    obtain ⟨hd1L, hd1R⟩ := hlayer_div ℓ₁ lo₁ hi₁ ed₁ hlo₁ hhi₁ hed₁
    obtain ⟨hd2L, hd2R⟩ := hlayer_div ℓ₂ lo₂ hi₂ ed₂ hlo₂ hhi₂ hed₂
    refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
    · dsimp only at h ⊢
      have hℓ : ℓ₁.1 = ℓ₂.1 := by rw [← hd1L, ← hd2L, h]
      rw [hℓ]
    · dsimp only at h ⊢
      have hℓ : ℓ₁.1 + 1 = ℓ₂.1 + 1 := by rw [← hd1R, ← hd2R, h]
      rw [hℓ]
    · dsimp only at h ⊢
      have hℓ : ℓ₁.1 = ℓ₂.1 + 1 := by rw [← hd1L, ← hd2R, h]
      rw [hℓ]

private theorem polyTime_layeredMC {β γ : Type} [Fintype β] [Fintype γ]
    (encProj : (β → γ) ↪ List Bool) (m : ℕ) :
    ComputableInPolyTime (layeredMC β γ m) (Graph.encoding encProj)
      (encMinorCondition (maxLayerArity β γ m)) := by
  rw [encMinorCondition_eq]
  let encG := Graph.encoding encProj
  let encE := Edge.encoding encProj
  refine ComputableInPolyTime.flatMapConst (List.finRange m) fun ℓ _ ↦ ?_
  have hV : ComputableInPolyTime (graphVertexBound (C := β → γ)) encG encUnary :=
    polyTime_graphVertexBound encProj
  have hpLow : ComputableInPolyTime (fun g : Graph (β → γ) ↦ graphVertexBound g ^ ℓ.1)
      encG encUnary := (ComputableInPolyTime.unary_pow ℓ.1).comp hV
  have hpHigh : ComputableInPolyTime (fun g : Graph (β → γ) ↦ graphVertexBound g ^ (m - 1 - ℓ.1))
      encG encUnary := (ComputableInPolyTime.unary_pow (m - 1 - ℓ.1)).comp hV
  have hmapL : ComputableInPolyTime
      (fun π : β → γ ↦ (List.finRange (layerArity β γ m ℓ.1)).map fun i ↦
        (stepLabelFin (β := β) (γ := γ) ℓ.2 π i).1)
      encProj (encList encUnary) :=
    ComputableInPolyTime.of_finite (α := β → γ) _
  let encP1 := encPair encG encUnary
  let encP2 := encPair encP1 encUnary
  let encP3 := encPair encP2 encE
  have hstep3 : ComputableInPolyTime
      (fun q : ((Graph (β → γ) × ℕ) × ℕ) × Edge (β → γ) ↦
        let g := q.1.1.1
        let lo := q.1.1.2
        let hi := q.1.2
        let e := q.2
        let V := graphVertexBound g
        let mapL := (List.finRange (layerArity β γ m ℓ.1)).map fun i ↦
          (stepLabelFin (β := β) (γ := γ) ℓ.2 e.constraint i).1
        (⟨ℓ.1 * V ^ m + insertCoord V ℓ.1 lo hi e.src,
          (ℓ.1 + 1) * V ^ m + insertCoord V ℓ.1 lo hi e.dst,
          layerArity β γ m ℓ.1, layerArity β γ m (ℓ.1 + 1), mapL⟩ :
          MinorIdentity (maxLayerArity β γ m)))
      encP3 (encMinorIdentity (maxLayerArity β γ m)) := by
    have hg : ComputableInPolyTime (fun q : ((Graph (β → γ) × ℕ) × ℕ) × Edge (β → γ) ↦ q.1.1.1)
        encP3 encG := ((ComputableInPolyTime.fst encP2 encE).fst').fst'
    have hlo : ComputableInPolyTime (fun q : ((Graph (β → γ) × ℕ) × ℕ) × Edge (β → γ) ↦ q.1.1.2)
        encP3 encUnary := ((ComputableInPolyTime.fst encP2 encE).fst').snd'
    have hhi : ComputableInPolyTime (fun q : ((Graph (β → γ) × ℕ) × ℕ) × Edge (β → γ) ↦ q.1.2)
        encP3 encUnary := (ComputableInPolyTime.fst encP2 encE).snd'
    have he : ComputableInPolyTime (fun q : ((Graph (β → γ) × ℕ) × ℕ) × Edge (β → γ) ↦ q.2)
        encP3 encE := ComputableInPolyTime.snd encP2 encE
    have hVq := hV.comp hg
    have hpAll := (ComputableInPolyTime.unary_pow m).comp hVq
    have hpL := (ComputableInPolyTime.unary_pow ℓ.1).comp hVq
    have hpN := (ComputableInPolyTime.unary_pow (ℓ.1 + 1)).comp hVq
    have hsrc := Edge.isPolyTime_src he
    have hdst := Edge.isPolyTime_dst he
    have hcon := Edge.isPolyTime_constraint he
    have hhiMul := ComputableInPolyTime.unary_mul' hhi hpN
    have hlhs : ComputableInPolyTime
        (fun q : ((Graph (β → γ) × ℕ) × ℕ) × Edge (β → γ) ↦
          ℓ.1 * graphVertexBound q.1.1.1 ^ m +
            insertCoord (graphVertexBound q.1.1.1) ℓ.1 q.1.1.2 q.1.2 q.2.src)
        encP3 encUnary :=
      ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const ℓ.1) hpAll)
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_add' hlo (ComputableInPolyTime.unary_mul' hsrc hpL))
          hhiMul)
    have hrhs : ComputableInPolyTime
        (fun q : ((Graph (β → γ) × ℕ) × ℕ) × Edge (β → γ) ↦
          (ℓ.1 + 1) * graphVertexBound q.1.1.1 ^ m +
            insertCoord (graphVertexBound q.1.1.1) ℓ.1 q.1.1.2 q.1.2 q.2.dst)
        encP3 encUnary :=
      ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const (ℓ.1 + 1)) hpAll)
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_add' hlo (ComputableInPolyTime.unary_mul' hdst hpL))
          hhiMul)
    exact polyTime_minorId_mk hlhs hrhs
      (ComputableInPolyTime.const (layerArity β γ m ℓ.1))
      (ComputableInPolyTime.const (layerArity β γ m (ℓ.1 + 1)))
      (hmapL.comp hcon)
  have hstep2 : ComputableInPolyTime
      (fun q : (Graph (β → γ) × ℕ) × ℕ ↦
        q.1.1.edges.map fun e ↦
          let V := graphVertexBound q.1.1
          let mapL := (List.finRange (layerArity β γ m ℓ.1)).map fun i ↦
            (stepLabelFin (β := β) (γ := γ) ℓ.2 e.constraint i).1
          (⟨ℓ.1 * V ^ m + insertCoord V ℓ.1 q.1.2 q.2 e.src,
            (ℓ.1 + 1) * V ^ m + insertCoord V ℓ.1 q.1.2 q.2 e.dst,
            layerArity β γ m ℓ.1, layerArity β γ m (ℓ.1 + 1), mapL⟩ :
            MinorIdentity (maxLayerArity β γ m)))
      encP2 (encList (encMinorIdentity (maxLayerArity β γ m))) :=
    ComputableInPolyTime.mapWith hstep3 ComputableInPolyTime.id'
      (Graph.isPolyTime_edges ((ComputableInPolyTime.fst encP1 encUnary).fst'))
  have hstep1 : ComputableInPolyTime
      (fun q : Graph (β → γ) × ℕ ↦
        (List.range (graphVertexBound q.1 ^ (m - 1 - ℓ.1))).flatMap fun hi ↦
          q.1.edges.map fun e ↦
            let V := graphVertexBound q.1
            let mapL := (List.finRange (layerArity β γ m ℓ.1)).map fun i ↦
              (stepLabelFin (β := β) (γ := γ) ℓ.2 e.constraint i).1
            (⟨ℓ.1 * V ^ m + insertCoord V ℓ.1 q.2 hi e.src,
              (ℓ.1 + 1) * V ^ m + insertCoord V ℓ.1 q.2 hi e.dst,
              layerArity β γ m ℓ.1, layerArity β γ m (ℓ.1 + 1), mapL⟩ :
              MinorIdentity (maxLayerArity β γ m)))
      encP1 (encList (encMinorIdentity (maxLayerArity β γ m))) :=
    ComputableInPolyTime.flatMapWith hstep2 ComputableInPolyTime.id'
      (ComputableInPolyTime.range.comp (hpHigh.comp (ComputableInPolyTime.fst encG encUnary)))
  exact ComputableInPolyTime.flatMapWith hstep1 ComputableInPolyTime.id'
    (ComputableInPolyTime.range.comp hpLow)

private theorem layeredMC_isTrivial_of_satisfiable {β γ : Type} [Fintype β] [Nonempty β]
    [Fintype γ] [Nonempty γ] [DecidableEq γ] (m : ℕ) {g : Graph (β → γ)}
    (hsat : (g.toGraph projectionEval).Satisfiable) :
    GeneralMinorCondition.IsTrivial (layeredMC β γ m g) := by
  rw [satisfiable_toGraph_projectionEval_iff] at hsat
  obtain ⟨ℓL, rR, hlr⟩ := hsat
  rw [generalMinorCondition_isTrivial_iff, generalMinorCondition_satisfiedIn_iff]
  refine ⟨layeredMC_wellFormed m g, ?_⟩
  let V := graphVertexBound g
  have hV : 0 < V := graphVertexBound_pos g
  have hVm : 0 < V ^ m := pow_pos hV m
  let labAt : (ℓ idx : ℕ) → LayerLabel β γ m ℓ := fun ℓ idx ↦
    (fun t ↦ rR (decodeBaseV V m idx ⟨t.1, lt_of_lt_of_le t.2 (Nat.min_le_right _ _)⟩),
     fun t ↦ ℓL (decodeBaseV V m idx ⟨ℓ + t.1, by omega⟩))
  let ζ : ∀ (_s ar : ℕ), 0 < ar → (Fin ar → Bool) → Bool := fun s ar har x ↦
    let ℓ := s / V ^ m
    let idx := s % V ^ m
    if h : ar = layerArity β γ m ℓ then
      let i : Fin (layerArity β γ m ℓ) := Fintype.equivFin (LayerLabel β γ m ℓ) (labAt ℓ idx)
      x ⟨i.1, h ▸ i.2⟩
    else
      x ⟨0, har⟩
  refine ⟨ζ, fun idn hidn hwfe ↦ ?_⟩
  simp only [layeredMC, List.mem_flatMap, List.mem_range, List.mem_map] at hidn
  rcases hidn with ⟨ℓ, _, lo, hlo, hi, hhi, e, he, rfl⟩
  obtain ⟨hsrc, hdst⟩ := lt_graphVertexBound g he
  have hlt1 := insertCoord_lt ℓ.2 hlo hhi hsrc
  have hlt2 := insertCoord_lt ℓ.2 hlo hhi hdst
  have hdiv1 : (ℓ.1 * V ^ m + insertCoord V ℓ.1 lo hi e.src) / V ^ m = ℓ.1 := by
    rw [Nat.mul_comm, Nat.mul_add_div hVm, Nat.div_eq_of_lt hlt1, Nat.add_zero]
  have hmod1 : (ℓ.1 * V ^ m + insertCoord V ℓ.1 lo hi e.src) % V ^ m =
      insertCoord V ℓ.1 lo hi e.src := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt1]
  have hdiv2 : ((ℓ.1 + 1) * V ^ m + insertCoord V ℓ.1 lo hi e.dst) / V ^ m = ℓ.1 + 1 := by
    rw [Nat.mul_comm, Nat.mul_add_div hVm, Nat.div_eq_of_lt hlt2, Nat.add_zero]
  have hmod2 : ((ℓ.1 + 1) * V ^ m + insertCoord V ℓ.1 lo hi e.dst) % V ^ m =
      insertCoord V ℓ.1 lo hi e.dst := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt2]
  have hζ_eval : ∀ (s ℓ idx : ℕ) (_hs1 : s / V ^ m = ℓ) (_hs2 : s % V ^ m = idx)
      (har : 0 < layerArity β γ m ℓ),
      ζ s (layerArity β γ m ℓ) har =
        fun x ↦ x (Fintype.equivFin (LayerLabel β γ m ℓ) (labAt ℓ idx)) := by
    rintro s _ _ rfl rfl har
    funext x
    simp only [ζ, ↓reduceDIte, Fin.eta]
  have hproj1 : ζ (ℓ.1 * V ^ m + insertCoord V ℓ.1 lo hi e.src) (layerArity β γ m ℓ.1) hwfe.1 =
      fun x ↦ x (Fintype.equivFin (LayerLabel β γ m ℓ.1)
        (labAt ℓ.1 (insertCoord V ℓ.1 lo hi e.src))) :=
    hζ_eval _ _ _ hdiv1 hmod1 hwfe.1
  have hproj2 : ζ ((ℓ.1 + 1) * V ^ m + insertCoord V ℓ.1 lo hi e.dst)
      (layerArity β γ m (ℓ.1 + 1)) hwfe.2.2.1 =
      fun x ↦ x (Fintype.equivFin (LayerLabel β γ m (ℓ.1 + 1))
        (labAt (ℓ.1 + 1) (insertCoord V ℓ.1 lo hi e.dst))) :=
    hζ_eval _ _ _ hdiv2 hmod2 hwfe.2.2.1
  refine ⟨mem_projMinion_iff.2 ⟨_, hproj1⟩, mem_projMinion_iff.2 ⟨_, hproj2⟩, ?_⟩
  rw [hproj1, hproj2]
  funext x
  simp only [minor]
  refine congrArg x (Fin.ext ?_)
  rw [minorIdentity_toMap_val]
  simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk, Fin.eta]
  have hstep_eq : stepLabel ℓ.2 e.constraint (labAt ℓ.1 (insertCoord V ℓ.1 lo hi e.src)) =
      labAt (ℓ.1 + 1) (insertCoord V ℓ.1 lo hi e.dst) := by
    refine Prod.ext ?_ ?_
    · funext t
      simp only [stepLabel, labAt]
      split_ifs with ht
      · have hd1 := decodeBaseV_insertCoord_lt hV
          ⟨t.1, lt_of_lt_of_le t.2 (Nat.min_le_right _ _)⟩ ht (lo := lo) (hi := hi) (u := e.src)
        have hd2 := decodeBaseV_insertCoord_lt hV
          ⟨t.1, lt_of_lt_of_le t.2 (Nat.min_le_right _ _)⟩ ht (lo := lo) (hi := hi) (u := e.dst)
        dsimp only at hd1 hd2 ⊢
        rw [hd1, hd2]
      · have hteq : t.1 = ℓ.1 := by have := t.2; omega
        have hfin1 : (⟨ℓ.1 + 0, by omega⟩ : Fin m) = ⟨ℓ.1, ℓ.2⟩ := Fin.ext (by simp)
        have hfin2 : (⟨t.1, lt_of_lt_of_le t.2 (Nat.min_le_right _ _)⟩ : Fin m) = ⟨ℓ.1, ℓ.2⟩ :=
          Fin.ext hteq
        rw [hfin1, hfin2, decodeBaseV_insertCoord_eq hV ℓ.2 hlo hsrc,
          decodeBaseV_insertCoord_eq hV ℓ.2 hlo hdst, hlr e he]
    · funext t
      simp only [stepLabel, labAt]
      have hgt : ℓ.1 < ℓ.1 + (t.1 + 1) := by omega
      have hfin : (⟨ℓ.1 + (t.1 + 1), by omega⟩ : Fin m) = ⟨ℓ.1 + 1 + t.1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hfin]
      have hd1 := decodeBaseV_insertCoord_gt hV hlo hsrc
        (⟨ℓ.1 + 1 + t.1, by have := t.2; omega⟩ : Fin m)
        (by dsimp; omega) (hi := hi)
      have hd2 := decodeBaseV_insertCoord_gt hV hlo hdst
        (⟨ℓ.1 + 1 + t.1, by have := t.2; omega⟩ : Fin m)
        (by dsimp; omega) (hi := hi)
      rw [hd1, hd2]
  simp only [stepLabelFin, Equiv.symm_apply_apply, hstep_eq]

private theorem chainMap_stepLabel_coord {β γ : Type} [Fintype β] [Nonempty β] [Fintype γ]
    [Nonempty γ] {m : ℕ} (π : Fin m → β → γ)
    {i d : ℕ} (hd : 0 < d) (hid : i + d ≤ m)
    (x : LayerLabel β γ m i) :
    readRightCoord i (by omega) (by omega)
      ((Fintype.equivFin (LayerLabel β γ m (i + d))).symm
        (chainMap (fun j ↦ layerArity β γ m j)
          (fun j ↦ if hj : j < m then stepLabelFin (β := β) (γ := γ) hj (π ⟨j, hj⟩)
            else fun _ ↦ ⟨0, layerArity_pos (β := β) (γ := γ) m (j + 1)⟩)
          i d (Fintype.equivFin (LayerLabel β γ m i) x))) =
    π ⟨i, by omega⟩ (readLeftCoord (by omega) x) := by
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
  have haux : ∀ d' : ℕ, i + (d' + 1) ≤ m →
      readRightCoord i (by omega) (by omega)
        ((Fintype.equivFin (LayerLabel β γ m (i + (d' + 1)))).symm
          (chainMap (fun j ↦ layerArity β γ m j)
            (fun j ↦ if hj : j < m then stepLabelFin (β := β) (γ := γ) hj (π ⟨j, hj⟩)
              else fun _ ↦ ⟨0, layerArity_pos (β := β) (γ := γ) m (j + 1)⟩)
            i (d' + 1) (Fintype.equivFin (LayerLabel β γ m i) x))) =
      π ⟨i, by omega⟩ (readLeftCoord (by omega) x) := by
    intro d'
    induction d' with
    | zero =>
      intro hid'
      rw [chainMap_succ, chainMap_zero]
      have hi : i + 0 < m := by omega
      simp only [hi, ↓reduceDIte, stepLabelFin]
      have h1 : (Fintype.equivFin (LayerLabel β γ m (i + 0))).symm
          (Fintype.equivFin (LayerLabel β γ m i) x) = x := Equiv.symm_apply_apply _ _
      have h2 : (Fintype.equivFin (LayerLabel β γ m (i + (0 + 1)))).symm
          (Fintype.equivFin (LayerLabel β γ m (i + 0 + 1))
            (stepLabel hi (π ⟨i + 0, hi⟩) x)) = stepLabel hi (π ⟨i + 0, hi⟩) x :=
        Equiv.symm_apply_apply _ _
      rw [h1, h2]
      exact readRightCoord_stepLabel_eq hi (π ⟨i + 0, hi⟩) x
    | succ k ih =>
      intro hid'
      rw [chainMap_succ]
      have hik : i + (k + 1) < m := by omega
      simp only [hik, ↓reduceDIte, stepLabelFin]
      have h2 : ∀ y : LayerLabel β γ m (i + (k + 1) + 1),
          (Fintype.equivFin (LayerLabel β γ m (i + (k + 1 + 1)))).symm
            (Fintype.equivFin (LayerLabel β γ m (i + (k + 1) + 1)) y) = y :=
        fun y ↦ Equiv.symm_apply_apply _ y
      rw [h2]
      have hlt : i < i + (k + 1) := by omega
      rw [readRightCoord_stepLabel_lt hik _ _ hlt]
      exact ih (by omega)
  exact haux d' hid

/-- Auxiliary helper: from a tuple of `K - 1` edges and a `LayeredChoiceCondition` satisfaction,
extract a layer pair `p.1 < p.2` with matching choice elements. -/
private theorem layered_exists_goodPair {β γ : Type} [Fintype β] [Nonempty β]
    [Fintype γ] [Nonempty γ] {A B : Type*} {M : Minion A B}
    {K : ℕ} {C : ChoiceFn M} (hK2 : 2 ≤ K)
    (hchain : ∀ (ar : ℕ → ℕ), (∀ k < K, 0 < ar k) →
      ∀ (fs : ∀ k : ℕ, (Fin (ar k) → A) → B) (hfs : ∀ k < K, fs k ∈ M.ops (ar k))
        (maps : ∀ k : ℕ, Fin (ar k) → Fin (ar (k + 1))),
        (∀ k, k + 1 < K → minor (fs k) (maps k) = fs (k + 1)) →
        ∃ (i d : ℕ) (_hd : 0 < d) (hid : i + d < K),
          ((C (ar i) (fs i) (hfs i (by omega))).image (chainMap ar maps i d) ∩
            C (ar (i + d)) (fs (i + d)) (hfs (i + d) hid)).Nonempty)
    (g : Graph (β → γ))
    (ζ : ∀ (_s ar : ℕ), 0 < ar → (Fin ar → A) → B)
    (hζ : ∀ e ∈ layeredMC β γ (K - 1) g, ∀ hwf : e.WellFormed,
      ζ e.lhs e.lhsAr hwf.1 ∈ M.ops e.lhsAr ∧
      ζ e.rhs e.rhsAr hwf.2.2.1 ∈ M.ops e.rhsAr ∧
      minor (ζ e.lhs e.lhsAr hwf.1) (e.toMap hwf) = ζ e.rhs e.rhsAr hwf.2.2.1)
    (es : Fin (K - 1) → Fin g.edges.length) :
    let m := K - 1
    let V := graphVertexBound g
    let vVec : Fin K → Fin m → ℕ := fun ℓ t ↦
      if t.1 < ℓ.1 then (g.edges[es t]).dst else (g.edges[es t]).src
    let symOf : Fin K → (Fin m → ℕ) → ℕ := fun ℓ v ↦ ℓ.1 * V ^ m + baseV V v
    ∃ (p : Fin K × Fin K) (hp : p.1.1 < p.2.1)
      (hL : ζ (symOf p.1 (vVec p.1)) (layerArity β γ m p.1.1)
        (layerArity_pos (β := β) (γ := γ) m p.1.1) ∈ M.ops (layerArity β γ m p.1.1))
      (hR : ζ (symOf p.2 (vVec p.2)) (layerArity β γ m p.2.1)
        (layerArity_pos (β := β) (γ := γ) m p.2.1) ∈ M.ops (layerArity β γ m p.2.1))
      (a : Fin (layerArity β γ m p.1.1)) (b : Fin (layerArity β γ m p.2.1)),
      a ∈ C (layerArity β γ m p.1.1) _ hL ∧
      b ∈ C (layerArity β γ m p.2.1) _ hR ∧
      (g.edges[es ⟨p.1.1, by have := p.2.2; omega⟩]).constraint
        (readLeftCoord (by have := p.2.2; omega)
          ((Fintype.equivFin (LayerLabel β γ m p.1.1)).symm a)) =
      readRightCoord p.1.1 hp (by have := p.2.2; omega)
        ((Fintype.equivFin (LayerLabel β γ m p.2.1)).symm b) := by
  dsimp only
  let m : ℕ := K - 1
  let V := graphVertexBound g
  let vVec : Fin K → Fin m → ℕ := fun ℓ t ↦
    if t.1 < ℓ.1 then (g.edges[es t]).dst else (g.edges[es t]).src
  let symOf : Fin K → (Fin m → ℕ) → ℕ := fun ℓ v ↦ ℓ.1 * V ^ m + baseV V v
  have hvVec_lt : ∀ ℓ t, vVec ℓ t < V := by
    intro ℓ t
    dsimp only [vVec, V]
    split_ifs
    · exact (lt_graphVertexBound g (List.getElem_mem (es t).2)).2
    · exact (lt_graphVertexBound g (List.getElem_mem (es t).2)).1
  have hstep_mem : ∀ (ℓ : ℕ) (hℓ : ℓ + 1 < K),
      ∃ idn ∈ layeredMC β γ m g,
        idn = ⟨symOf ⟨ℓ, by omega⟩ (vVec ⟨ℓ, by omega⟩),
          symOf ⟨ℓ + 1, hℓ⟩ (vVec ⟨ℓ + 1, hℓ⟩),
          layerArity β γ m ℓ, layerArity β γ m (ℓ + 1),
          (List.finRange (layerArity β γ m ℓ)).map fun i ↦
            (stepLabelFin (β := β) (γ := γ) (by omega)
              (g.edges[es ⟨ℓ, by omega⟩]).constraint i).1⟩ := by
    intro ℓ hℓ
    have hℓm : ℓ < m := by omega
    obtain ⟨lo, hi, hlo, hhi, hbase⟩ :=
      baseV_split hℓm (vVec ⟨ℓ, by omega⟩) (hvVec_lt ⟨ℓ, by omega⟩)
    have hv1 : Function.update (vVec ⟨ℓ, by omega⟩) ⟨ℓ, hℓm⟩
        (g.edges[es ⟨ℓ, hℓm⟩]).src = vVec ⟨ℓ, by omega⟩ := by
      funext t
      by_cases ht : t = ⟨ℓ, hℓm⟩
      · subst ht; simp [vVec]
      · rw [Function.update_of_ne ht]
    have hv2 : Function.update (vVec ⟨ℓ, by omega⟩) ⟨ℓ, hℓm⟩
        (g.edges[es ⟨ℓ, hℓm⟩]).dst = vVec ⟨ℓ + 1, hℓ⟩ := by
      funext t
      by_cases ht : t = ⟨ℓ, hℓm⟩
      · subst ht; simp [vVec]
      · rw [Function.update_of_ne ht]
        have hne : t.1 ≠ ℓ := fun h ↦ ht (Fin.ext h)
        have hiff : (t.1 < ℓ) ↔ (t.1 < ℓ + 1) := by omega
        simp [vVec, hiff]
    refine ⟨_, ?_, rfl⟩
    simp only [layeredMC, List.mem_flatMap, List.mem_range, List.mem_map]
    refine ⟨⟨ℓ, hℓm⟩, List.mem_finRange _, lo, hlo, hi, hhi, g.edges[es ⟨ℓ, hℓm⟩],
      List.getElem_mem _, ?_⟩
    have hb1 : baseV V (vVec ⟨ℓ, by omega⟩) =
        insertCoord V ℓ lo hi (g.edges[es ⟨ℓ, hℓm⟩]).src := by rw [← hv1, hbase]
    have hb2 : baseV V (vVec ⟨ℓ + 1, hℓ⟩) =
        insertCoord V ℓ lo hi (g.edges[es ⟨ℓ, hℓm⟩]).dst := by rw [← hv2, hbase]
    dsimp only [symOf, V]
    rw [hb1, hb2]
  have hζ_mem : ∀ ℓ : Fin K,
      ζ (symOf ℓ (vVec ℓ)) (layerArity β γ m ℓ.1) (layerArity_pos (β := β) (γ := γ) m ℓ.1) ∈
        M.ops (layerArity β γ m ℓ.1) := by
    intro ℓ
    by_cases hlt : ℓ.1 + 1 < K
    · obtain ⟨idn, hidn, hEq⟩ := hstep_mem ℓ.1 hlt
      have hwfe : idn.WellFormed := (generalMinorCondition_wellFormed_iff.1
        (layeredMC_wellFormed m g)).1 idn hidn
      have hsat_e := (hζ idn hidn hwfe).1
      subst hEq
      exact hsat_e
    · have hprev : (ℓ.1 - 1) + 1 < K := by omega
      have hℓeq : ℓ = ⟨(ℓ.1 - 1) + 1, hprev⟩ := Fin.ext (by dsimp; omega)
      rw [hℓeq]
      obtain ⟨idn, hidn, hEq⟩ := hstep_mem (ℓ.1 - 1) hprev
      have hwfe : idn.WellFormed := (generalMinorCondition_wellFormed_iff.1
        (layeredMC_wellFormed m g)).1 idn hidn
      have hsat_e := (hζ idn hidn hwfe).2.1
      subst hEq
      exact hsat_e
  let fs : ∀ k : ℕ, (Fin (layerArity β γ m k) → A) → B := fun k ↦
    if hk : k < K then
      ζ (symOf ⟨k, hk⟩ (vVec ⟨k, hk⟩)) (layerArity β γ m k)
        (layerArity_pos (β := β) (γ := γ) m k)
    else ζ 0 (layerArity β γ m k) (layerArity_pos (β := β) (γ := γ) m k)
  let maps : ∀ k : ℕ, Fin (layerArity β γ m k) → Fin (layerArity β γ m (k + 1)) := fun k ↦
    if hk : k < m then stepLabelFin (β := β) (γ := γ) hk (g.edges[es ⟨k, hk⟩]).constraint
    else fun _ ↦ ⟨0, layerArity_pos (β := β) (γ := γ) m (k + 1)⟩
  have hfs : ∀ k < K, fs k ∈ M.ops (layerArity β γ m k) := by
    intro k hk; simp only [fs, hk, ↓reduceDIte]; exact hζ_mem ⟨k, hk⟩
  have hminor : ∀ k, k + 1 < K → minor (fs k) (maps k) = fs (k + 1) := by
    intro k hk
    have hk1 : k < K := by omega
    have hkm : k < m := by omega
    simp only [fs, maps, hk, hk1, hkm, ↓reduceDIte]
    obtain ⟨idn, hidn, hEq⟩ := hstep_mem k hk
    have hwfe : idn.WellFormed := (generalMinorCondition_wellFormed_iff.1
      (layeredMC_wellFormed m g)).1 idn hidn
    have hid := (hζ idn hidn hwfe).2.2
    have hcast : ∀ {a₁ a₂ b₁ b₂ : ℕ} {ha₁ : 0 < a₁} {ha₂ : 0 < a₂} {hb₁ : 0 < b₁} {hb₂ : 0 < b₂}
        {sL₁ sL₂ sR₁ sR₂ : ℕ} {π₁ : Fin a₁ → Fin b₁} {π₂ : Fin a₂ → Fin b₂},
        sL₁ = sL₂ → sR₁ = sR₂ → (ha : a₁ = a₂) → b₁ = b₂ →
        (∀ i : Fin a₁, (π₁ i).1 = (π₂ ⟨i.1, ha ▸ i.2⟩).1) →
        minor (ζ sL₁ a₁ ha₁) π₁ = ζ sR₁ b₁ hb₁ →
        minor (ζ sL₂ a₂ ha₂) π₂ = ζ sR₂ b₂ hb₂ := by
      rintro a₁ _ b₁ _ ha₁ ha₂ hb₁ hb₂ sL₁ _ sR₁ _ π₁ π₂ rfl rfl rfl rfl hπ h
      have hπeq : π₁ = π₂ := funext fun i ↦ Fin.ext (hπ i)
      rwa [← hπeq]
    exact hcast (congrArg MinorIdentity.lhs hEq) (congrArg MinorIdentity.rhs hEq)
      (congrArg MinorIdentity.lhsAr hEq) (congrArg MinorIdentity.rhsAr hEq)
      (fun i ↦ by rw [minorIdentity_toMap_val]; simp [hEq]) hid
  obtain ⟨i, d, hd, hid, ⟨b, hb⟩⟩ :=
    hchain (fun j ↦ layerArity β γ m j) (fun j _ ↦ layerArity_pos (β := β) (γ := γ) m j)
      fs hfs maps hminor
  rw [Finset.mem_inter, Finset.mem_image] at hb
  obtain ⟨⟨a, ha, rfl⟩, hbC⟩ := hb
  have hiK : i < K := by omega
  have ha' : a ∈ C (layerArity β γ m i)
      (ζ (symOf ⟨i, hiK⟩ (vVec ⟨i, hiK⟩)) (layerArity β γ m i)
        (layerArity_pos (β := β) (γ := γ) m i))
      (hζ_mem ⟨i, hiK⟩) := by
    simpa only [fs, hiK, ↓reduceDIte] using ha
  have hb' : chainMap (fun j ↦ layerArity β γ m j) maps i d a ∈ C (layerArity β γ m (i + d))
      (ζ (symOf ⟨i + d, hid⟩ (vVec ⟨i + d, hid⟩)) (layerArity β γ m (i + d))
        (layerArity_pos (β := β) (γ := γ) m (i + d)))
      (hζ_mem ⟨i + d, hid⟩) := by
    simpa only [fs, hid, ↓reduceDIte] using hbC
  refine ⟨(⟨i, hiK⟩, ⟨i + d, hid⟩), by dsimp; omega, hζ_mem ⟨i, hiK⟩, hζ_mem ⟨i + d, hid⟩,
    a, _, ha', hb', ?_⟩
  have hcoord := chainMap_stepLabel_coord (β := β) (γ := γ) (m := m)
    (fun t ↦ (g.edges[es t]).constraint) hd (by omega)
    ((Fintype.equivFin (LayerLabel β γ m i)).symm a)
  simp only [Equiv.apply_symm_apply] at hcoord
  exact hcoord.symm

/-- Averaging helper: given candidate label sets of size `≤ K` for each vertex such that at least
`|E| / K^2` edges have a compatible pair, some single labeling satisfies `≥ |E| / K^4` edges. -/
private theorem unsatVal_le_of_candidateSets {β γ : Type} [DecidableEq γ]
    {K : ℕ} (hK2 : 2 ≤ K) (g : Graph (β → γ)) (hEpos : 0 < g.edges.length)
    (pickL : ℕ → Fin K → β) (pickR : ℕ → Fin K → γ)
    (hgood : g.edges.length ≤ K ^ 2 *
      (Finset.univ.filter fun eIdx : Fin g.edges.length ↦
        ∃ q : Fin K × Fin K,
          (g.edges[eIdx]).constraint (pickL (g.edges[eIdx]).src q.1) =
            pickR (g.edges[eIdx]).dst q.2).card) :
    1 - (g.toGraph projectionEval).unsatVal ≥ 1 / ((K : ℝ) ^ 4) := by
  classical
  let E := g.edges.length
  have : Nonempty (Fin K × Fin K) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  let satQ (q : Fin K × Fin K) : Finset (Fin E) :=
    Finset.univ.filter fun eIdx : Fin E ↦
      (g.edges[eIdx]).constraint (pickL (g.edges[eIdx]).src q.1) =
        pickR (g.edges[eIdx]).dst q.2
  let goodE := Finset.univ.filter fun eIdx : Fin E ↦ ∃ q : Fin K × Fin K,
    (g.edges[eIdx]).constraint (pickL (g.edges[eIdx]).src q.1) =
      pickR (g.edges[eIdx]).dst q.2
  have hsum_satQ : goodE.card ≤ ∑ q : Fin K × Fin K, (satQ q).card := by
    calc goodE.card
        ≤ (Finset.univ.biUnion satQ).card := by
          refine Finset.card_le_card fun eIdx heIdx ↦ Finset.mem_biUnion.2 ?_
          obtain ⟨q, hq⟩ := (Finset.mem_filter.1 heIdx).2
          exact ⟨q, Finset.mem_univ q, Finset.mem_filter.2 ⟨Finset.mem_univ _, hq⟩⟩
      _ ≤ ∑ q : Fin K × Fin K, (satQ q).card := Finset.card_biUnion_le
  obtain ⟨qStar, -, hqStar⟩ : ∃ q ∈ (Finset.univ : Finset (Fin K × Fin K)),
      goodE.card ≤ K ^ 2 * (satQ q).card := by
    by_contra hall
    push Not at hall
    have hlt : ∑ q : Fin K × Fin K, K ^ 2 * (satQ q).card <
        ∑ _q : Fin K × Fin K, goodE.card :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun q hq ↦ hall q hq
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      smul_eq_mul, ← sq] at hlt
    have hle := Nat.mul_le_mul_left (K ^ 2) hsum_satQ
    omega
  have hsat_bound : E ≤ K ^ 4 * (satQ qStar).card := by
    have hgood' : E ≤ K ^ 2 * goodE.card := hgood
    have h1 := Nat.mul_le_mul_left (K ^ 2) hqStar
    have h2 : K ^ 2 * (K ^ 2 * (satQ qStar).card) = K ^ 4 * (satQ qStar).card := by ring
    omega
  let σ : ℕ → β × γ := fun u ↦ (pickL u qStar.1, pickR u qStar.2)
  have hdisj : Disjoint ((g.toGraph projectionEval).unsatEdges σ) (satQ qStar) := by
    rw [Finset.disjoint_left]
    intro eIdx h1 h2
    rw [ConstraintGraph.mem_unsatEdges, satisfies_toGraph_projectionEval_iff] at h1
    rw [Finset.mem_filter] at h2
    exact h1 h2.2
  have hcard_add : ((g.toGraph projectionEval).unsatEdges σ).card + (satQ qStar).card ≤ E := by
    calc ((g.toGraph projectionEval).unsatEdges σ).card + (satQ qStar).card
        = (((g.toGraph projectionEval).unsatEdges σ) ∪ satQ qStar).card :=
          (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ (Finset.univ : Finset (Fin E)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = E := by rw [Finset.card_univ, Fintype.card_fin]
  have hfrac := ConstraintGraph.card_mul_unsatFrac (G := g.toGraph projectionEval) σ
  have hE_cast : (Fintype.card (Fin g.edges.length) : ℝ) = (E : ℝ) := by rw [Fintype.card_fin]
  rw [hE_cast] at hfrac
  have hEposR : (0 : ℝ) < (E : ℝ) := Nat.cast_pos.2 hEpos
  have hK4posR : (0 : ℝ) < (K : ℝ) ^ 4 := by positivity
  have hsat_R : (E : ℝ) ≤ (K : ℝ) ^ 4 * ((satQ qStar).card : ℝ) := by exact_mod_cast hsat_bound
  have hadd_R : (((g.toGraph projectionEval).unsatEdges σ).card : ℝ) + ((satQ qStar).card : ℝ) ≤
      (E : ℝ) := by exact_mod_cast hcard_add
  have hval_le : (g.toGraph projectionEval).unsatVal ≤ (g.toGraph projectionEval).unsatFrac σ :=
    ConstraintGraph.unsatVal_le (G := g.toGraph projectionEval) σ
  have h1 : (E : ℝ) * (1 - (g.toGraph projectionEval).unsatFrac σ) ≥ ((satQ qStar).card : ℝ) := by
    linarith
  have h2 : 1 / (K : ℝ) ^ 4 ≤ 1 - (g.toGraph projectionEval).unsatFrac σ := by
    rw [div_le_iff₀ hK4posR]
    nlinarith
  linarith

private theorem sound_of_layeredChoiceCondition {β γ : Type} [Fintype β] [Nonempty β]
    [Fintype γ] [Nonempty γ] [DecidableEq γ] {A B : Type*} {M : Minion A B}
    {K : ℕ} {C : ChoiceFn M} (hK2 : 2 ≤ K)
    (hcard : ∀ n f hf, (C n f hf).card ≤ K)
    (hchain : ∀ (ar : ℕ → ℕ), (∀ k < K, 0 < ar k) →
      ∀ (fs : ∀ k : ℕ, (Fin (ar k) → A) → B) (hfs : ∀ k < K, fs k ∈ M.ops (ar k))
        (maps : ∀ k : ℕ, Fin (ar k) → Fin (ar (k + 1))),
        (∀ k, k + 1 < K → minor (fs k) (maps k) = fs (k + 1)) →
        ∃ (i d : ℕ) (_hd : 0 < d) (hid : i + d < K),
          ((C (ar i) (fs i) (hfs i (by omega))).image (chainMap ar maps i d) ∩
            C (ar (i + d)) (fs (i + d)) (hfs (i + d) hid)).Nonempty)
    {g : Graph (β → γ)}
    (hsat : GeneralMinorCondition.SatisfiedIn M (layeredMC β γ (K - 1) g)) :
    1 - (g.toGraph projectionEval).unsatVal ≥ 1 / ((K : ℝ) ^ 4) := by
  classical
  let m : ℕ := K - 1
  by_cases hE0 : g.edges.length = 0
  · have : IsEmpty (Fin g.edges.length) := by rw [hE0]; infer_instance
    have hu : (g.toGraph projectionEval).unsatVal = 0 :=
      ConstraintGraph.unsatVal_of_isEmpty (G := g.toGraph projectionEval)
    rw [hu, sub_zero]
    have hK4 : (1 : ℝ) ≤ (K : ℝ) ^ 4 := by
      have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 1 ≤ K)
      exact one_le_pow₀ hK1
    exact (div_le_one (by positivity)).2 hK4
  have hEpos : 0 < g.edges.length := Nat.pos_of_ne_zero hE0
  let E : ℕ := g.edges.length
  let V := graphVertexBound g
  rw [generalMinorCondition_satisfiedIn_iff] at hsat
  obtain ⟨_, ζ, hζ⟩ := hsat
  let vVec : (Fin m → Fin E) → Fin K → Fin m → ℕ := fun es ℓ t ↦
    if t.1 < ℓ.1 then (g.edges[es t]).dst else (g.edges[es t]).src
  let symOf : Fin K → (Fin m → ℕ) → ℕ := fun ℓ v ↦ ℓ.1 * V ^ m + baseV V v
  let goodPair (p : Fin K × Fin K) (es : Fin m → Fin E) : Prop :=
    ∃ (hp : p.1.1 < p.2.1)
      (hL : ζ (symOf p.1 (vVec es p.1)) (layerArity β γ m p.1.1)
        (layerArity_pos (β := β) (γ := γ) m p.1.1) ∈ M.ops (layerArity β γ m p.1.1))
      (hR : ζ (symOf p.2 (vVec es p.2)) (layerArity β γ m p.2.1)
        (layerArity_pos (β := β) (γ := γ) m p.2.1) ∈ M.ops (layerArity β γ m p.2.1))
      (a : Fin (layerArity β γ m p.1.1)) (b : Fin (layerArity β γ m p.2.1)),
      a ∈ C (layerArity β γ m p.1.1) _ hL ∧
      b ∈ C (layerArity β γ m p.2.1) _ hR ∧
      (g.edges[es ⟨p.1.1, by have := p.2.2; omega⟩]).constraint
        (readLeftCoord (by have := p.2.2; omega)
          ((Fintype.equivFin (LayerLabel β γ m p.1.1)).symm a)) =
      readRightCoord p.1.1 hp (by have := p.2.2; omega)
        ((Fintype.equivFin (LayerLabel β γ m p.2.1)).symm b)
  have hcover_sum : Fintype.card (Fin m → Fin E) ≤
      ∑ p : Fin K × Fin K, (Finset.univ.filter fun es ↦ goodPair p es).card := by
    calc Fintype.card (Fin m → Fin E)
        = (Finset.univ : Finset (Fin m → Fin E)).card := (Finset.card_univ).symm
      _ ≤ (Finset.univ.biUnion fun p : Fin K × Fin K ↦
            Finset.univ.filter fun es ↦ goodPair p es).card := by
          refine Finset.card_le_card fun es _ ↦ Finset.mem_biUnion.2 ?_
          obtain ⟨p, hp⟩ := layered_exists_goodPair hK2 hchain g ζ hζ es
          exact ⟨p, Finset.mem_univ p, Finset.mem_filter.2 ⟨Finset.mem_univ _, hp⟩⟩
      _ ≤ ∑ p : Fin K × Fin K, (Finset.univ.filter fun es ↦ goodPair p es).card :=
          Finset.card_biUnion_le
  have : Nonempty (Fin K × Fin K) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  obtain ⟨p, -, hp_ge⟩ : ∃ p ∈ (Finset.univ : Finset (Fin K × Fin K)),
      Fintype.card (Fin m → Fin E) ≤
        K ^ 2 * (Finset.univ.filter fun es ↦ goodPair p es).card := by
    by_contra hall
    push Not at hall
    have hsum_lt : ∑ p : Fin K × Fin K, K ^ 2 * (Finset.univ.filter fun es ↦ goodPair p es).card <
        ∑ _p : Fin K × Fin K, Fintype.card (Fin m → Fin E) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun p hp ↦ hall p hp
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      smul_eq_mul, ← sq] at hsum_lt
    have hle := Nat.mul_le_mul_left (K ^ 2) hcover_sum
    omega
  have hp_nonempty : (Finset.univ.filter fun es ↦ goodPair p es).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.card_empty, Nat.mul_zero] at hp_ge
    have hpos : 0 < Fintype.card (Fin m → Fin E) := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      exact pow_pos hEpos m
    omega
  obtain ⟨es₀, hes₀⟩ := hp_nonempty
  obtain ⟨hp_lt, _⟩ := (Finset.mem_filter.1 hes₀).2
  let iIdx : Fin m := ⟨p.1.1, by have := p.2.2; omega⟩
  have hsum_upd : ∑ es : Fin m → Fin E,
      (Finset.univ.filter fun eIdx : Fin E ↦ goodPair p (Function.update es iIdx eIdx)).card =
      E * (Finset.univ.filter fun es ↦ goodPair p es).card := by
    have hinner : ∀ eIdx : Fin E,
        (Finset.univ.filter fun es : Fin m → Fin E ↦
          goodPair p (Function.update es iIdx eIdx)).card =
        E * (Finset.univ.filter fun es : Fin m → Fin E ↦
          es iIdx = eIdx ∧ goodPair p es).card := by
      intro eIdx
      let S := Finset.univ.filter fun es : Fin m → Fin E ↦ es iIdx = eIdx ∧ goodPair p es
      have hcard_prod : (S ×ˢ (Finset.univ : Finset (Fin E))).card = E * S.card := by
        rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, Nat.mul_comm]
      rw [← hcard_prod]
      refine Finset.card_bij (fun es _ ↦ (Function.update es iIdx eIdx, es iIdx)) ?_ ?_ ?_
      · intro es hes
        rw [Finset.mem_filter] at hes
        exact Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _,
          by simp, hes.2⟩, Finset.mem_univ _⟩
      · intro es₁ _ es₂ _ h
        have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        funext t
        by_cases ht : t = iIdx
        · subst ht; exact h2
        · simpa [Function.update_of_ne ht] using congrFun h1 t
      · intro q hq
        rw [Finset.mem_product, Finset.mem_filter] at hq
        refine ⟨Function.update q.1 iIdx q.2, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · have hu : Function.update (Function.update q.1 iIdx q.2) iIdx eIdx = q.1 := by
            funext t
            by_cases ht : t = iIdx
            · subst ht; simp [hq.1.2.1]
            · simp [Function.update_of_ne ht]
          rw [hu]; exact hq.1.2.2
        · refine Prod.ext ?_ (by simp)
          funext t
          by_cases ht : t = iIdx
          · subst ht; simp [hq.1.2.1]
          · simp [Function.update_of_ne ht]
    have hlhs : ∑ es : Fin m → Fin E,
        (Finset.univ.filter fun eIdx : Fin E ↦ goodPair p (Function.update es iIdx eIdx)).card =
        ∑ eIdx : Fin E, (Finset.univ.filter fun es ↦
          goodPair p (Function.update es iIdx eIdx)).card := by
      simp_rw [Finset.card_filter]; exact Finset.sum_comm
    rw [hlhs]
    simp_rw [hinner, ← Finset.mul_sum]
    congr 1
    rw [← Finset.card_biUnion]
    · congr 1; ext es; simp
    · intro e₁ _ e₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro es h1 h2
      rw [Finset.mem_filter] at h1 h2
      exact hne (h1.2.1.symm.trans h2.2.1)
  obtain ⟨esStar, -, hesStar⟩ : ∃ es ∈ (Finset.univ : Finset (Fin m → Fin E)),
      E ≤ K ^ 2 * (Finset.univ.filter fun eIdx : Fin E ↦
        goodPair p (Function.update es iIdx eIdx)).card := by
    by_contra hall
    push Not at hall
    have hne : (Finset.univ : Finset (Fin m → Fin E)).Nonempty :=
      ⟨fun _ ↦ ⟨0, hEpos⟩, Finset.mem_univ _⟩
    have hlt : ∑ es : Fin m → Fin E,
        K ^ 2 * (Finset.univ.filter fun eIdx : Fin E ↦
          goodPair p (Function.update es iIdx eIdx)).card <
        ∑ _es : Fin m → Fin E, E :=
      Finset.sum_lt_sum_of_nonempty hne fun es hes ↦ hall es hes
    rw [← Finset.mul_sum, hsum_upd, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hlt
    have hmul : Fintype.card (Fin m → Fin E) * E ≤
        K ^ 2 * (E * (Finset.univ.filter fun es ↦ goodPair p es).card) := by
      have h1 := Nat.mul_le_mul_right E hp_ge
      linarith
    omega
  let vL (u : ℕ) : Fin m → ℕ := Function.update (vVec esStar p.1) iIdx u
  let vR (v : ℕ) : Fin m → ℕ := Function.update (vVec esStar p.2) iIdx v
  have hvL_eq : ∀ eIdx : Fin E,
      vVec (Function.update esStar iIdx eIdx) p.1 = vL (g.edges[eIdx]).src := by
    intro eIdx; funext t
    by_cases ht : t = iIdx
    · subst ht; simp [vVec, vL, iIdx]
    · simp [vVec, vL, Function.update_of_ne ht]
  have hvR_eq : ∀ eIdx : Fin E,
      vVec (Function.update esStar iIdx eIdx) p.2 = vR (g.edges[eIdx]).dst := by
    intro eIdx; funext t
    by_cases ht : t = iIdx
    · subst ht; simp [vVec, vR, iIdx, hp_lt]
    · simp [vVec, vR, Function.update_of_ne ht]
  let pickL (u : ℕ) : Fin K → β :=
    if hmem : ζ (symOf p.1 (vL u)) (layerArity β γ m p.1.1)
        (layerArity_pos (β := β) (γ := γ) m p.1.1) ∈ M.ops (layerArity β γ m p.1.1) then
      let S := (C (layerArity β γ m p.1.1) _ hmem).toList
      fun q ↦ match S[q.1]? with
        | some a => readLeftCoord (by have := p.2.2; omega)
            ((Fintype.equivFin (LayerLabel β γ m p.1.1)).symm a)
        | none => Classical.arbitrary β
    else fun _ ↦ Classical.arbitrary β
  let pickR (v : ℕ) : Fin K → γ :=
    if hmem : ζ (symOf p.2 (vR v)) (layerArity β γ m p.2.1)
        (layerArity_pos (β := β) (γ := γ) m p.2.1) ∈ M.ops (layerArity β γ m p.2.1) then
      let S := (C (layerArity β γ m p.2.1) _ hmem).toList
      fun q ↦ match S[q.1]? with
        | some b => readRightCoord p.1.1 hp_lt (by have := p.2.2; omega)
            ((Fintype.equivFin (LayerLabel β γ m p.2.1)).symm b)
        | none => Classical.arbitrary γ
    else fun _ ↦ Classical.arbitrary γ
  refine unsatVal_le_of_candidateSets hK2 g hEpos pickL pickR (hesStar.trans ?_)
  refine Nat.mul_le_mul_left (K ^ 2) (Finset.card_le_card fun eIdx heIdx ↦ ?_)
  rw [Finset.mem_filter] at heIdx ⊢
  refine ⟨Finset.mem_univ _, ?_⟩
  obtain ⟨_, hL, hR, a, b, ha, hb, heq⟩ := heIdx.2
  have hmemL : ζ (symOf p.1 (vL (g.edges[eIdx]).src)) (layerArity β γ m p.1.1)
      (layerArity_pos (β := β) (γ := γ) m p.1.1) ∈ M.ops (layerArity β γ m p.1.1) := by
    rw [← hvL_eq eIdx]; exact hL
  have hmemR : ζ (symOf p.2 (vR (g.edges[eIdx]).dst)) (layerArity β γ m p.2.1)
      (layerArity_pos (β := β) (γ := γ) m p.2.1) ∈ M.ops (layerArity β γ m p.2.1) := by
    rw [← hvR_eq eIdx]; exact hR
  have ha' : a ∈ C (layerArity β γ m p.1.1) _ hmemL := by simpa only [hvL_eq eIdx] using ha
  have hb' : b ∈ C (layerArity β γ m p.2.1) _ hmemR := by simpa only [hvR_eq eIdx] using hb
  obtain ⟨iL, hiL_lt, hiL_eq⟩ := List.getElem_of_mem (Finset.mem_toList.2 ha')
  obtain ⟨iR, hiR_lt, hiR_eq⟩ := List.getElem_of_mem (Finset.mem_toList.2 hb')
  have hlenL : (C (layerArity β γ m p.1.1) _ hmemL).toList.length ≤ K := by
    rw [Finset.length_toList]; exact hcard _ _ _
  have hlenR : (C (layerArity β γ m p.2.1) _ hmemR).toList.length ≤ K := by
    rw [Finset.length_toList]; exact hcard _ _ _
  refine ⟨(⟨iL, lt_of_lt_of_le hiL_lt hlenL⟩, ⟨iR, lt_of_lt_of_le hiR_lt hlenR⟩), ?_⟩
  simp only [pickL, pickR, hmemL, hmemR, ↓reduceDIte, List.getElem?_eq_getElem hiL_lt,
    List.getElem?_eq_getElem hiR_lt, hiL_eq, hiR_eq]
  simpa [Function.update_self, iIdx] using heq

end LayeredReduction

/-- **Theorem 1.11** (BWZ21 Corollary 4.2, `s.introduction.tex:128-130`): if the polymorphism
minion `Pol(A, B)` of a finite nonempty PCSP template `(A, B)` satisfies the layered choice
condition (`Condition 1.10`), then `PCSP(A, B)` is NP-hard (with respect to the canonical binary
variable encoding `encCSP encRel encNat`). -/
theorem theorem_layeredChoice_npHard {Rel : Type} {arity : Rel → ℕ} {A B : Type}
    [Finite A] [Nonempty A] [Finite Rel]
    (T : PCSPTemplate Rel arity A B) (encRel : Rel ↪ List Bool)
    (hL : LayeredChoiceCondition (Pol T.left T.right)) :
    PromiseProblem.NPHard (encCSP encRel encNat) (PCSP T) := by
  have : Nonempty Rel := nonempty_rel_of_layeredChoiceCondition T hL
  rw [layeredChoiceCondition_iff] at hL
  obtain ⟨K, C, hK2, hcard, hchain⟩ := hL
  let δ : ℝ := 1 / (2 * (K : ℝ) ^ 4)
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hδpos : 0 < δ := by positivity
  have hδlt1 : δ < 1 := by
    dsimp only [δ]
    rw [div_lt_one (by positivity)]
    have hK2R : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK2
    have hK4 : (2 : ℝ) ^ 4 ≤ (K : ℝ) ^ 4 := by gcongr
    norm_num at hK4
    linarith
  obtain ⟨k, _, hLC⟩ := Cslib.Complexity.exists_GapLabelCover_npHard hδpos hδlt1
  let β := Fin k → (Bool × (Fin 6 → Bool)) × (Bool × (Fin 6 → Bool))
  let γ := Fin k → Bool × (Fin 6 → Bool)
  let encProj : (β → γ) ↪ List Bool := encPi (encPi (encPair encBool (encPi encBool)))
  let m : ℕ := K - 1
  let n : ℕ := maxLayerArity β γ m
  have hn : 0 < n := pow_pos (lt_of_lt_of_le Fintype.card_pos (le_max_left _ _)) m
  have hred1 : PromiseProblem.PolyTimeReducible (Graph.encoding encProj) (encMinorCondition n)
      (GapLabelCover β γ 1 δ) (GeneralPMC n (Pol T.left T.right) T.pol_isNonempty) := by
    refine ⟨layeredMC β γ m, polyTime_layeredMC encProj m, fun g hg ↦ ?_, fun g hg ↦ ?_⟩
    · rw [mem_generalPMC_yes_iff]
      rw [GapLabelCover, PromiseProblem.mem_yes_gapMax] at hg
      have hu0 : (g.toGraph projectionEval).unsatVal = 0 := by
        have hge := ConstraintGraph.unsatVal_nonneg (G := g.toGraph projectionEval)
        linarith
      exact layeredMC_isTrivial_of_satisfiable m
        ((ConstraintGraph.unsatVal_eq_zero_iff (G := g.toGraph projectionEval)).1 hu0)
    · rw [mem_generalPMC_no_iff]
      right
      intro hsat
      have hge := sound_of_layeredChoiceCondition (β := β) (γ := γ) hK2 hcard hchain hsat
      rw [GapLabelCover, PromiseProblem.mem_no_gapMax] at hg
      have hstrict : δ < 1 / (K : ℝ) ^ 4 := by
        dsimp only [δ]
        have hpos4 : (0 : ℝ) < (K : ℝ) ^ 4 := by positivity
        rw [div_lt_div_iff₀ (by positivity) hpos4]
        linarith
      linarith
  have hred2 : PromiseProblem.PolyTimeReducible (encMinorCondition n) (encCSP encRel encNat)
      (GeneralPMC n (Pol T.left T.right) T.pol_isNonempty) (PCSP T) :=
    polyTimeReducible_generalPMC_pcsp n hn T encRel
  exact hLC.trans (hred1.trans hred2)

end Papers.arxiv_2509_26248
