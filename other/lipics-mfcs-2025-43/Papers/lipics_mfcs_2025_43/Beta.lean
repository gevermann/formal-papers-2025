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

public import Papers.lipics_mfcs_2025_43.Construction

import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.OutputLength

/-!
# Construction `β(A, B)` and Main Equivalence Theorems

This module formalizes Subsections 4.1–4.4 (from Definition 4.5 through Corollary 4.11) of
Fabian Egidy, Christian Glaßer, and Fynn Godau, *"The Complexity of Computing Second Solutions"*
(MFCS 2025, DOI `10.4230/LIPIcs.MFCS.2025.43`):

* **Definition 4.5**: The split construction `β(A, B)` (`betaRel`), combining difficulty `A` for
  first solutions and independent difficulty `B` for second solutions.
* **Theorem 4.6**: `dom(β) = dom(A)`, `β ≡_{1-T}^p A`, `dom(β_[1]) ≡ₘ dom(B)` (with exact
  nonemptiness and non-universality guards `(dom B).Nonempty` and `(dom B)ᶜ.Nonempty`), and
  `β_[1] ≡_{1-T}^p B`.
* **Corollary 4.8**: Realizing arbitrary `B ∈ FNP` as `C_[1]` on any given 1-paddable `NP`
  domain `X`.
* **Corollary 4.9**: `B ∈ TFNP → β(A, B)_[1]t ∈ TFNP` (proved directly via second-solution
  existence rather than via the faulty unguarded many-one domain claim).
* **Corollary 4.11**: Lifting Theorem 4.6 and Corollary 4.9 to arbitrary search problems without a
  1-paddability hypothesis via `Proposition 3.6`.
-/

public section

namespace Papers.lipics_mfcs_2025_43

open Cslib Cslib.Complexity Turing.MultiTapeTM

section BetaConstruction

/-- Main construction `β(A, B)` (Definition 4.5), splitting `ran(p)` into `ran(p₀)`,
`ran(p₁)`, and `{p([])}`. -/
@[expose] def betaRel (p : List Bool → List Bool) (A B : SearchRel) : SearchRel :=
  fun x y =>
    ((x ∉ Set.range p ∨ x = p []) ∧ ∃ b : Bool, ∃ t, y = b :: t ∧ A x t) ∨
    (x ∈ Set.range (padZero p) ∧
      (y = [false] ∨ ∃ z t, padZero p z = x ∧ y = true :: t ∧ B z t)) ∨
    (x ∈ Set.range (padOne p) ∧ ∃ z b t, padOne p z = x ∧ y = b :: t ∧ A (p z) t)

theorem betaRel_of_notMem_range_or_eq_nil {p : List Bool → List Bool} (hinj : Function.Injective p)
    {A B : SearchRel} {x y : List Bool} (hx : x ∉ Set.range p ∨ x = p []) :
    betaRel p A B x y ↔ ∃ b : Bool, ∃ t, y = b :: t ∧ A x t := by
  have hx0 : x ∉ Set.range (padZero p) := by
    rintro ⟨z, rfl⟩
    rcases hx with h | h
    · exact h ⟨false :: z, rfl⟩
    · exact padZero_ne_nil hinj z h
  have hx1 : x ∉ Set.range (padOne p) := by
    rintro ⟨z, rfl⟩
    rcases hx with h | h
    · exact h ⟨true :: z, rfl⟩
    · exact padOne_ne_nil hinj z h
  simp only [betaRel, hx0, hx1, false_and, or_false]
  exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩

theorem betaRel_of_padZero_eq {p : List Bool → List Bool} (hinj : Function.Injective p)
    {A B : SearchRel} {x y z : List Bool} (hz : padZero p z = x) :
    betaRel p A B x y ↔ y = [false] ∨ ∃ t, y = true :: t ∧ B z t := by
  have hx_range : x ∈ Set.range p := ⟨false :: z, hz⟩
  have hx_ne_nil : x ≠ p [] := hz ▸ padZero_ne_nil hinj z
  have hx0 : x ∈ Set.range (padZero p) := ⟨z, hz⟩
  have hx1 : x ∉ Set.range (padOne p) := by
    rintro ⟨w, hw⟩
    exact padZero_ne_padOne hinj z w (hz.trans hw.symm)
  simp only [betaRel, hx_range, not_true_eq_false, hx_ne_nil, or_self, false_and, hx0, true_and,
    hx1, false_or, or_false]
  constructor
  · rintro (rfl | ⟨z', t, hz', rfl, hBz⟩)
    · exact Or.inl rfl
    · have hzinj := (hinj.comp List.cons_injective) (hz.trans hz'.symm)
      subst hzinj
      exact Or.inr ⟨t, rfl, hBz⟩
  · rintro (rfl | ⟨t, rfl, hBz⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨z, t, hz, rfl, hBz⟩

theorem betaRel_of_padOne_eq {p : List Bool → List Bool} (hinj : Function.Injective p)
    {A B : SearchRel} {x y z : List Bool} (hz : padOne p z = x) :
    betaRel p A B x y ↔ ∃ b : Bool, ∃ t, y = b :: t ∧ A (p z) t := by
  have hx_range : x ∈ Set.range p := ⟨true :: z, hz⟩
  have hx_ne_nil : x ≠ p [] := hz ▸ padOne_ne_nil hinj z
  have hx0 : x ∉ Set.range (padZero p) := by
    rintro ⟨w, hw⟩
    exact padZero_ne_padOne hinj w z (hw.trans hz.symm)
  have hx1 : x ∈ Set.range (padOne p) := ⟨z, hz⟩
  simp only [betaRel, hx_range, not_true_eq_false, hx_ne_nil, or_self, false_and, hx0, hx1,
    true_and, false_or]
  constructor
  · rintro ⟨z', b, t, hz', rfl, hAz⟩
    have hzinj := (hinj.comp List.cons_injective) (hz.trans hz'.symm)
    subst hzinj
    exact ⟨b, t, rfl, hAz⟩
  · rintro ⟨b, t, rfl, hAz⟩
    exact ⟨z, b, t, hz, rfl, hAz⟩

theorem betaRel_flip_of_notMem_padZero {p : List Bool → List Bool} (hinj : Function.Injective p)
    {A B : SearchRel} {x y : List Bool} (hx0 : x ∉ Set.range (padZero p))
    (hy : betaRel p A B x y) :
    ∃ b : Bool, ∃ t, y = b :: t ∧ ((!b) :: t) ≠ y ∧ betaRel p A B x ((!b) :: t) := by
  rcases hy with ⟨hx, b, t, rfl, hAx⟩ | ⟨hx0', _⟩ | ⟨_, z, b, t, hz, rfl, hAz⟩
  · refine ⟨b, t, rfl, ?_, ?_⟩
    · intro h; cases b <;> cases (List.cons.inj h).1
    · exact (betaRel_of_notMem_range_or_eq_nil hinj hx).mpr ⟨!b, t, rfl, hAx⟩
  · exact (hx0 hx0').elim
  · refine ⟨b, t, rfl, ?_, ?_⟩
    · intro h; cases b <;> cases (List.cons.inj h).1
    · exact (betaRel_of_padOne_eq hinj hz).mpr ⟨!b, t, rfl, hAz⟩

/-- `β(A, B) ∈ FNP` whenever `A, B ∈ FNP` and `p` is polynomial-time invertible. -/
theorem betaRel_mem_FNP {p : List Bool → List Bool} {A B : SearchRel}
    (hA : A ∈ FNPClass) (hB : B ∈ FNPClass) (hp : PolyTimeInvertible p) :
    betaRel p A B ∈ FNPClass := by
  obtain ⟨⟨pA, hpA⟩, VA, hVA, hRVA⟩ := mem_FNP.mp hA
  obtain ⟨⟨pB, hpB⟩, VB, hVB, hRVB⟩ := mem_FNP.mp hB
  obtain ⟨hinj, hp_pt, inv, hinv_pt, hinv⟩ := hp
  have hinv0_pt : ComputableInPolyTime (invZero inv) encBits (encOption encBits) :=
    computableInPolyTime_invZero hinv_pt
  have hinv1_pt : ComputableInPolyTime (invOne inv) encBits (encOption encBits) :=
    computableInPolyTime_invOne hinv_pt
  have hinv0 := invZero_isTotalPartialInverse hinv
  have hinv1 := invOne_isTotalPartialInverse hinv
  obtain ⟨Q, hQ⟩ := ComputableInPolyTime.exists_polynomial_eval_length_le hinv0_pt pB
  obtain ⟨Qp, hQp⟩ := ComputableInPolyTime.exists_polynomial_eval_length_le hp_pt pA
  obtain ⟨R, hR⟩ := ComputableInPolyTime.exists_polynomial_eval_length_le hinv1_pt Qp
  let checkPair (x y : List Bool) : Bool :=
    (invZero inv x).elim
      ((invOne inv x).elim
        (!(y.isEmpty) && VA (x, y.tail))
        (fun z => !(y.isEmpty) && VA (p z, y.tail)))
      (fun z => decide (y = [false]) || (decide (y.head? = some true) && VB (z, y.tail)))
  have hcheckPair : ComputableInPolyTime (fun q : List Bool × List Bool => checkPair q.1 q.2)
      (encPair encBits encBits) encBool := by
    have hinv0x := hinv0_pt.comp (ComputableInPolyTime.fst encBits encBits)
    have hx0 : ComputableInPolyTime (fun q : List Bool × List Bool => q.1)
        (encPair encBits encBits) encBits := ComputableInPolyTime.fst encBits encBits
    have hy0 : ComputableInPolyTime (fun q : List Bool × List Bool => q.2)
        (encPair encBits encBits) encBits := ComputableInPolyTime.snd encBits encBits
    have hnone0 : ComputableInPolyTime (fun q : List Bool × List Bool =>
        (invOne inv q.1).elim
          (!(q.2.isEmpty) && VA (q.1, q.2.tail))
          (fun z => !(q.2.isEmpty) && VA (p z, q.2.tail)))
        (encPair encBits encBits) encBool := by
      have hinv1x := hinv1_pt.comp hx0
      have hnone1 : ComputableInPolyTime (fun q : List Bool × List Bool =>
          !(q.2.isEmpty) && VA (q.1, q.2.tail)) (encPair encBits encBits) encBool :=
        (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.bitsIsEmpty.comp hy0)).bool_and'
          (hVA.comp (hx0.prod (ComputableInPolyTime.bitsTail.comp hy0)))
      refine hinv1x.optionElimWithInput hnone1 ?_
      have hy1 : ComputableInPolyTime
          (fun q : (List Bool × List Bool) × List Bool => q.1.2)
          (encPair (encPair encBits encBits) encBits) encBits :=
        hy0.comp (ComputableInPolyTime.fst _ _)
      have hz1 : ComputableInPolyTime
          (fun q : (List Bool × List Bool) × List Bool => q.2)
          (encPair (encPair encBits encBits) encBits) encBits :=
        ComputableInPolyTime.snd _ _
      exact (ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.bitsIsEmpty.comp hy1)).bool_and'
        (hVA.comp ((hp_pt.comp hz1).prod (ComputableInPolyTime.bitsTail.comp hy1)))
    refine hinv0x.optionElimWithInput hnone0 ?_
    have hy2 : ComputableInPolyTime
        (fun q : (List Bool × List Bool) × List Bool => q.1.2)
        (encPair (encPair encBits encBits) encBits) encBits :=
      hy0.comp (ComputableInPolyTime.fst _ _)
    have hz2 : ComputableInPolyTime
        (fun q : (List Bool × List Bool) × List Bool => q.2)
        (encPair (encPair encBits encBits) encBits) encBits :=
      ComputableInPolyTime.snd _ _
    have hzero := hy2.decide_eq' (ComputableInPolyTime.const [false])
    have hhead := (computableInPolyTime_bitsHead?.comp hy2).decide_eq'
      (ComputableInPolyTime.const (some true))
    exact hzero.bool_or'
      (hhead.bool_and' (hVB.comp (hz2.prod (ComputableInPolyTime.bitsTail.comp hy2))))
  refine mem_FNP.mpr ⟨⟨pA + Q + R + 1, fun x y hy => ?_⟩,
    fun q => checkPair q.1 q.2, hcheckPair, fun x y => ?_⟩
  · rcases hy with ⟨_, _, t, rfl, hAt⟩ | ⟨⟨z, rfl⟩, rfl | ⟨z', t, hz', rfl, hBt⟩⟩ |
        ⟨⟨z, rfl⟩, z', b, t, hz', rfl, hAt⟩
    · have ht := hpA x t hAt
      simp only [encBits_apply] at ht
      simp only [Polynomial.eval_add, Polynomial.eval_one, encBits_apply, List.length_cons]
      omega
    · simp only [Polynomial.eval_add, Polynomial.eval_one, encBits_apply, List.length_singleton]
      omega
    · obtain rfl := (hinj.comp List.cons_injective) hz'
      have ht := hpB z' t hBt
      have hz_le : z'.length ≤ (encOption encBits (invZero inv (padZero p z'))).length := by
        simp [hinv0.apply_self z']
      have hq := (Polynomial.eval_mono pB hz_le).trans (hQ (padZero p z'))
      simp only [encBits_apply] at ht hq ⊢
      simp only [Polynomial.eval_add, Polynomial.eval_one, List.length_cons]
      omega
    · obtain rfl := (hinj.comp List.cons_injective) hz'
      have ht := hpA (p z') t hAt
      have hqp := hQp z'
      have hz_le : z'.length ≤ (encOption encBits (invOne inv (padOne p z'))).length := by
        simp [hinv1.apply_self z']
      have hr := (Polynomial.eval_mono Qp hz_le).trans (hR (padOne p z'))
      simp only [encBits_apply] at ht hqp hr ⊢
      simp only [Polynomial.eval_add, Polynomial.eval_one, List.length_cons]
      omega
  · simp only [checkPair]
    cases hd0 : invZero inv x with
    | none =>
      have hx0 : x ∉ Set.range (padZero p) := (hinv0.eq_none_iff x).mp hd0
      simp only [Option.elim_none]
      cases hd1 : invOne inv x with
      | none =>
        have hx1 : x ∉ Set.range (padOne p) := (hinv1.eq_none_iff x).mp hd1
        have hx_case1 : x ∉ Set.range p ∨ x = p [] := by
          by_cases hmem : x ∈ Set.range p
          · right
            rw [← range_padZero_union_padOne_union_singleton_nil p] at hmem
            rcases hmem with (h0 | h1) | hnil
            · exact (hx0 h0).elim
            · exact (hx1 h1).elim
            · exact hnil
          · exact Or.inl hmem
        rw [betaRel_of_notMem_range_or_eq_nil hinj hx_case1]
        simp only [Option.elim_none, Bool.and_eq_true, Bool.not_eq_true']
        cases y with
        | nil => simp
        | cons b t => simpa [List.isEmpty_cons, List.tail_cons] using hRVA x t
      | some z =>
        have hz : padOne p z = x := (hinv1 x z).mp hd1
        rw [betaRel_of_padOne_eq hinj hz]
        simp only [Option.elim_some, Bool.and_eq_true, Bool.not_eq_true']
        cases y with
        | nil => simp
        | cons b t => simpa [List.isEmpty_cons, List.tail_cons] using hRVA (p z) t
    | some z =>
      have hz : padZero p z = x := (hinv0 x z).mp hd0
      rw [betaRel_of_padZero_eq hinj hz]
      simp only [Option.elim_some, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      cases y with
      | nil => simp
      | cons b t =>
        cases b with
        | false =>
          simp only [List.head?_cons, Option.some.injEq, Bool.false_eq_true, false_and, or_false]
          constructor
          · rintro (h | ⟨_, h, _⟩)
            · exact h
            · cases h
          · exact Or.inl
        | true =>
          simp only [List.head?_cons, List.tail_cons, true_and]
          constructor
          · rintro (h | ⟨t', ht, hBz⟩)
            · cases h
            · obtain rfl := (List.cons.inj ht).2
              exact Or.inr ((hRVB z t).mp hBz)
          · rintro (h | hvb)
            · cases h
            · exact Or.inr ⟨t, rfl, (hRVB z t).mpr hvb⟩

/-- **Theorem 4.6 (1)**: `dom(β(A, B)) = dom(A)` whenever `dom(A)` is 1-paddable via `p`
(holds even when `B = ∅`). -/
theorem theorem_4_6_1 {p : List Bool → List Bool} {A B : SearchRel}
    (hp : IsOnePaddableVia (dom A) p) :
    dom (betaRel p A B) = dom A := by
  obtain ⟨⟨hinj, _⟩, hsub⟩ := hp
  ext x
  simp only [mem_dom]
  by_cases h0 : x ∈ Set.range (padZero p)
  · obtain ⟨z, rfl⟩ := h0
    refine iff_of_true ⟨[false], (betaRel_of_padZero_eq hinj rfl).mpr (Or.inl rfl)⟩ ?_
    exact hsub ⟨false :: z, rfl⟩
  · by_cases h1 : x ∈ Set.range (padOne p)
    · obtain ⟨z, hz⟩ := h1
      have hpz : p z ∈ dom A := hsub ⟨z, rfl⟩
      obtain ⟨t, hAt⟩ := hpz
      refine iff_of_true ⟨false :: t, (betaRel_of_padOne_eq hinj hz).mpr ⟨false, t, rfl, hAt⟩⟩ ?_
      exact hz ▸ hsub ⟨true :: z, rfl⟩
    · have hx : x ∉ Set.range p ∨ x = p [] := by
        by_cases hmem : x ∈ Set.range p
        · right
          rw [← range_padZero_union_padOne_union_singleton_nil p] at hmem
          rcases hmem with (h0' | h1') | hnil
          · exact (h0 h0').elim
          · exact (h1 h1').elim
          · exact hnil
        · exact Or.inl hmem
      constructor
      · rintro ⟨y, hy⟩
        obtain ⟨_, t, _, hAt⟩ := (betaRel_of_notMem_range_or_eq_nil hinj hx).mp hy
        exact ⟨t, hAt⟩
      · rintro ⟨t, hAt⟩
        exact ⟨false :: t, (betaRel_of_notMem_range_or_eq_nil hinj hx).mpr ⟨false, t, rfl, hAt⟩⟩

/-- **Theorem 4.6 (2)**: `β(A, B) ≡_{1-T}^p A` for every `A, B ∈ FNP` with `dom(A)` 1-paddable
via `p` (holds even when `B = ∅`). -/
theorem theorem_4_6_2 {p : List Bool → List Bool} {A B : SearchRel}
    (hA : A ∈ FNPClass) (hB : B ∈ FNPClass) (hp : IsOnePaddableVia (dom A) p) :
    OneTuringSearchEquiv (betaRel p A B) A := by
  obtain ⟨⟨hinj, hp_pt, inv, hinv_pt, hinv⟩, hsub⟩ := hp
  have hinv0_pt : ComputableInPolyTime (invZero inv) encBits (encOption encBits) :=
    computableInPolyTime_invZero hinv_pt
  have hinv1_pt : ComputableInPolyTime (invOne inv) encBits (encOption encBits) :=
    computableInPolyTime_invOne hinv_pt
  have hinv0 := invZero_isTotalPartialInverse hinv
  have hinv1 := invOne_isTotalPartialInverse hinv
  constructor
  · let q (x : List Bool) : Option (List Bool) :=
      (invZero inv x).elim ((invOne inv x).elim (some x) (fun z => some (p z))) (fun _ => none)
    let direct (_ : List Bool) : Option (List Bool) := some [false]
    let post (r : List Bool × Option (List Bool)) : Option (List Bool) :=
      r.2.elim none fun t => some (false :: t)
    have hq : ComputableInPolyTime q encBits (encOption encBits) := by
      refine hinv0_pt.optionElimWithInput ?_ (ComputableInPolyTime.const none)
      refine hinv1_pt.optionElimWithInput
        ((ComputableInPolyTime.optionSome encBits).comp ComputableInPolyTime.id') ?_
      exact (ComputableInPolyTime.optionSome encBits).comp
        (hp_pt.comp (ComputableInPolyTime.snd encBits encBits))
    have hpost : ComputableInPolyTime post (encPair encBits (encOption encBits))
        (encOption encBits) := by
      refine (ComputableInPolyTime.snd encBits (encOption encBits)).optionElimWithInput
        (ComputableInPolyTime.const (encOut := encOption encBits) none) ?_
      exact (ComputableInPolyTime.optionSome encBits).comp
        (ComputableInPolyTime.bitsCons (ComputableInPolyTime.const false)
          (ComputableInPolyTime.snd (encPair encBits (encOption encBits)) encBits))
    refine OneTuringSearchReducible.of_query_in_FNP hA q direct post hq
      (ComputableInPolyTime.const (some [false])) hpost fun g' hg' x => ?_
    dsimp only [q, direct, post]
    cases hd0 : invZero inv x with
    | some z =>
      have hz : padZero p z = x := (hinv0 x z).mp hd0
      simp only [Option.elim_some]
      exact ⟨fun y hy => (Option.some.inj hy) ▸ (betaRel_of_padZero_eq hinj hz).mpr (Or.inl rfl),
        fun h => by simp at h⟩
    | none =>
      have hx0 : x ∉ Set.range (padZero p) := (hinv0.eq_none_iff x).mp hd0
      simp only [Option.elim_none]
      cases hd1 : invOne inv x with
      | some z =>
        have hz : padOne p z = x := (hinv1 x z).mp hd1
        simp only [Option.elim_some]
        refine ⟨fun y hy => ?_, fun hnone h => ?_⟩
        · cases hgp : g' (p z) with
          | none => simp [hgp] at hy
          | some t =>
            simp only [hgp, Option.elim_some, Option.some.injEq] at hy
            subst hy
            exact (betaRel_of_padOne_eq hinj hz).mpr ⟨false, t, rfl, hg'.rel hgp⟩
        · cases hgp : g' (p z) with
          | none => exact hg'.notMem hgp (hsub ⟨z, rfl⟩)
          | some _ => simp [hgp] at hnone
      | none =>
        have hx1 : x ∉ Set.range (padOne p) := (hinv1.eq_none_iff x).mp hd1
        have hx_case1 : x ∉ Set.range p ∨ x = p [] := by
          by_cases hmem : x ∈ Set.range p
          · right
            rw [← range_padZero_union_padOne_union_singleton_nil p] at hmem
            rcases hmem with (h0' | h1') | hnil
            · exact (hx0 h0').elim
            · exact (hx1 h1').elim
            · exact hnil
          · exact Or.inl hmem
        simp only [Option.elim_none]
        refine ⟨fun y hy => ?_, fun hnone h => ?_⟩
        · cases hgx : g' x with
          | none => simp [hgx] at hy
          | some t =>
            simp only [hgx, Option.elim_some, Option.some.injEq] at hy
            subst hy
            exact (betaRel_of_notMem_range_or_eq_nil hinj hx_case1).mpr ⟨false, t, rfl, hg'.rel hgx⟩
        · obtain ⟨y, hy⟩ := h
          obtain ⟨_, t, _, hAt⟩ := (betaRel_of_notMem_range_or_eq_nil hinj hx_case1).mp hy
          cases hgx : g' x with
          | none => exact hg'.notMem hgx ⟨t, hAt⟩
          | some _ => simp [hgx] at hnone
  · let q (x : List Bool) : Option (List Bool) :=
      some ((inv x).elim x (padOne p))
    let post (r : List Bool × Option (List Bool)) : Option (List Bool) :=
      r.2.elim none fun y => some y.tail
    have hq : ComputableInPolyTime q encBits (encOption encBits) := by
      refine (ComputableInPolyTime.optionSome encBits).comp ?_
      refine hinv_pt.optionElimWithInput ComputableInPolyTime.id' ?_
      exact hp_pt.comp (ComputableInPolyTime.bitsCons (ComputableInPolyTime.const true)
        (ComputableInPolyTime.snd encBits encBits))
    have hpost : ComputableInPolyTime post (encPair encBits (encOption encBits))
        (encOption encBits) := by
      refine (ComputableInPolyTime.snd encBits (encOption encBits)).optionElimWithInput
        (ComputableInPolyTime.const (encOut := encOption encBits) none) ?_
      exact (ComputableInPolyTime.optionSome encBits).comp
        (ComputableInPolyTime.bitsTail.comp
          (ComputableInPolyTime.snd (encPair encBits (encOption encBits)) encBits))
    refine OneTuringSearchReducible.of_query_in_FNP
      (betaRel_mem_FNP hA hB ⟨hinj, hp_pt, inv, hinv_pt, hinv⟩) q (fun _ => none) post
      hq (ComputableInPolyTime.const none) hpost fun h' hh' x => ?_
    dsimp only [q, post]
    cases hd : inv x with
    | none =>
      have hx : x ∉ Set.range p := (hinv.eq_none_iff x).mp hd
      simp only [Option.elim_none]
      refine ⟨fun t ht => ?_, fun hnone ⟨t, hAt⟩ => ?_⟩
      · cases hhx : h' x with
        | none => simp [hhx] at ht
        | some y =>
          simp only [hhx, Option.elim_some, Option.some.injEq] at ht
          subst ht
          obtain ⟨_, t', rfl, hAt⟩ :=
            (betaRel_of_notMem_range_or_eq_nil hinj (Or.inl hx)).mp (hh'.rel hhx)
          exact hAt
      · cases hhx : h' x with
        | none =>
          exact hh'.notMem hhx
            ⟨false :: t, (betaRel_of_notMem_range_or_eq_nil hinj (Or.inl hx)).mpr
              ⟨false, t, rfl, hAt⟩⟩
        | some _ => simp [hhx] at hnone
    | some z =>
      have hz : p z = x := (hinv x z).mp hd
      simp only [Option.elim_some]
      refine ⟨fun t ht => ?_, fun hnone _ => ?_⟩
      · cases hhp : h' (padOne p z) with
        | none => simp [hhp] at ht
        | some y =>
          simp only [hhp, Option.elim_some, Option.some.injEq] at ht
          subst ht
          obtain ⟨_, t', rfl, hAt⟩ :=
            (betaRel_of_padOne_eq hinj (x := padOne p z) rfl).mp (hh'.rel hhp)
          exact hz ▸ hAt
      · obtain ⟨t, hAt⟩ := hsub ⟨z, rfl⟩
        cases hhp : h' (padOne p z) with
        | none =>
          exact hh'.notMem hhp
            ⟨false :: t, (betaRel_of_padOne_eq hinj (x := padOne p z) rfl).mpr
              ⟨false, t, rfl, hAt⟩⟩
        | some _ => simp [hhp] at hnone

/-- **Theorem 4.6 (3)** (exact domain hypotheses `(dom B).Nonempty` and `(dom B)ᶜ.Nonempty`):
`dom(β(A, B)_[1]) ≡ₘ dom(B)`. Both extra conditions are sharp: when `dom B = Σ*`, a many-one
reduction from the non-universal set `dom(β(A, B)_[1])` to `Σ*` cannot exist. -/
theorem theorem_4_6_3 {p : List Bool → List Bool} {A B : SearchRel}
    (hA : A ∈ FNPClass) (hB : B ∈ FNPClass) (hp : PolyTimeInvertible p)
    (hb_ne : (dom B).Nonempty) (hb_c : (dom B)ᶜ.Nonempty) :
    ManyOneEquiv (dom (additionalSolution 1 (betaRel p A B))) (dom B) := by
  obtain ⟨hinj, hp_pt, inv, hinv_pt, hinv⟩ := hp
  have hinv0_pt : ComputableInPolyTime (invZero inv) encBits (encOption encBits) :=
    computableInPolyTime_invZero hinv_pt
  have hinv0 := invZero_isTotalPartialInverse hinv
  obtain ⟨_, VC, hVC, hRVC⟩ :=
    mem_FNP.mp (betaRel_mem_FNP hA hB ⟨hinj, hp_pt, inv, hinv_pt, hinv⟩)
  obtain ⟨bYes, hbYes⟩ := hb_ne
  obtain ⟨bNo, hbNo⟩ := hb_c
  constructor
  · let r (u : List Bool) : List Bool :=
      (decodeFirstSol VC u).elim bNo fun xy =>
        (invZero inv xy.1).elim bYes fun z => if xy.2 = [false] then z else bYes
    have hr_pt : ComputableInPolyTime r encBits encBits := by
      refine (computableInPolyTime_decodeFirstSol hVC).optionElimWithInput
        (ComputableInPolyTime.const bNo) ?_
      have hx := (ComputableInPolyTime.fst encBits encBits).comp
        (ComputableInPolyTime.snd encBits (encPair encBits encBits))
      have hy := (ComputableInPolyTime.snd encBits encBits).comp
        (ComputableInPolyTime.snd encBits (encPair encBits encBits))
      refine (hinv0_pt.comp hx).optionElimWithInput (ComputableInPolyTime.const bYes) ?_
      have hy' := hy.comp (ComputableInPolyTime.fst _ encBits)
      exact ComputableInPolyTime.ite_decide (hy'.decide_eq' (ComputableInPolyTime.const [false]))
        (ComputableInPolyTime.snd _ encBits) (ComputableInPolyTime.const bYes)
    refine ⟨r, hr_pt, fun u => ?_⟩
    simp only [r]
    cases hdec : decodeFirstSol VC u with
    | none =>
      simp only [Option.elim_none]
      refine iff_of_false ?_ hbNo
      rintro ⟨w, hw⟩
      exact decodeFirstSol_eq_none_notMem hRVC hdec w hw
    | some xy =>
      rcases xy with ⟨x, y⟩
      obtain ⟨-, hxy⟩ := (decodeFirstSol_eq_some_iff hRVC).mp hdec
      simp only [Option.elim_some, mem_dom,
        additionalSolution_one_iff_of_decodeFirstSol hRVC hdec]
      cases hd0 : invZero inv x with
      | none =>
        have hx0 : x ∉ Set.range (padZero p) := (hinv0.eq_none_iff x).mp hd0
        obtain ⟨_, _, _, hne, hnext⟩ := betaRel_flip_of_notMem_padZero hinj hx0 hxy
        simp only [Option.elim_none]
        exact iff_of_true ⟨_, hne, hnext⟩ hbYes
      | some z =>
        have hz : padZero p z = x := (hinv0 x z).mp hd0
        simp only [Option.elim_some]
        by_cases hy0 : y = [false]
        · subst hy0
          simp only [↓reduceIte]
          constructor
          · rintro ⟨w, hne, hnext⟩
            rcases (betaRel_of_padZero_eq hinj hz).mp hnext with hnil | ⟨t, _, hBt⟩
            · exact (hne hnil).elim
            · exact ⟨t, hBt⟩
          · rintro ⟨t, hBt⟩
            exact ⟨true :: t, by simp, (betaRel_of_padZero_eq hinj hz).mpr (Or.inr ⟨t, rfl, hBt⟩)⟩
        · simp only [hy0, ↓reduceIte]
          exact iff_of_true ⟨[false], Ne.symm hy0, (betaRel_of_padZero_eq hinj hz).mpr (Or.inl rfl)⟩
            hbYes
  · refine ⟨fun z => tupleEncode (padZero p z) [[false]], ?_, fun z => ?_⟩
    · exact computableInPolyTime_tupleEncode.comp
        ((hp_pt.comp (ComputableInPolyTime.bitsCons (ComputableInPolyTime.const false)
          ComputableInPolyTime.id')).prod (ComputableInPolyTime.const [[false]]))
    · simp only [mem_dom, additionalSolution_iff]
      constructor
      · rintro ⟨w, hBw⟩
        exact ⟨true :: w, padZero p z, [[false]], rfl, rfl, List.nodup_singleton _, by simp,
          by simpa using (betaRel_of_padZero_eq hinj rfl).mpr (Or.inl rfl),
          (betaRel_of_padZero_eq hinj rfl).mpr (Or.inr ⟨w, rfl, hBw⟩)⟩
      · rintro ⟨yNext, x, ys, hu, _, _, hnot, _, hnext⟩
        rcases Prod.mk.inj (tupleEncode_injective hu) with ⟨hx, hys⟩
        subst hys
        rcases (betaRel_of_padZero_eq hinj hx).mp hnext with rfl | ⟨t, _, hBt⟩
        · exact (hnot List.mem_cons_self).elim
        · exact ⟨t, hBt⟩

/-- **Theorem 4.6 (4)**: `β(A, B)_[1] ≡_{1-T}^p B` for all `A, B ∈ FNP` and polynomial-time
invertible `p` (holds unconditionally, even when `B = ∅` or `dom(B) = Σ*`). -/
theorem theorem_4_6_4 {p : List Bool → List Bool} {A B : SearchRel}
    (hA : A ∈ FNPClass) (hB : B ∈ FNPClass) (hp : PolyTimeInvertible p) :
    OneTuringSearchEquiv (additionalSolution 1 (betaRel p A B)) B := by
  obtain ⟨hinj, hp_pt, inv, hinv_pt, hinv⟩ := hp
  have hinv0_pt : ComputableInPolyTime (invZero inv) encBits (encOption encBits) :=
    computableInPolyTime_invZero hinv_pt
  have hinv0 := invZero_isTotalPartialInverse hinv
  obtain ⟨_, VC, hVC, hRVC⟩ :=
    mem_FNP.mp (betaRel_mem_FNP hA hB ⟨hinj, hp_pt, inv, hinv_pt, hinv⟩)
  constructor
  · let q (u : List Bool) : Option (List Bool) :=
      (decodeFirstSol VC u).elim none fun xy =>
        if xy.2 = [false] then invZero inv xy.1 else none
    let direct (u : List Bool) : Option (List Bool) :=
      (decodeFirstSol VC u).elim none fun xy =>
        (invZero inv xy.1).elim (some ((!(xy.2.headD false)) :: xy.2.tail))
          (fun _ => if xy.2 = [false] then none else some [false])
    let post (r : List Bool × Option (List Bool)) : Option (List Bool) :=
      r.2.elim none fun w => some (true :: w)
    have hq : ComputableInPolyTime q encBits (encOption encBits) := by
      refine (computableInPolyTime_decodeFirstSol hVC).optionElimWithInput
        (ComputableInPolyTime.const none) ?_
      have hx := (ComputableInPolyTime.fst encBits encBits).comp
        (ComputableInPolyTime.snd encBits (encPair encBits encBits))
      have hy := (ComputableInPolyTime.snd encBits encBits).comp
        (ComputableInPolyTime.snd encBits (encPair encBits encBits))
      exact ComputableInPolyTime.ite_decide (hy.decide_eq' (ComputableInPolyTime.const [false]))
        (hinv0_pt.comp hx) (ComputableInPolyTime.const (encOut := encOption encBits) none)
    have hdirect : ComputableInPolyTime direct encBits (encOption encBits) := by
      refine (computableInPolyTime_decodeFirstSol hVC).optionElimWithInput
        (ComputableInPolyTime.const none) ?_
      have hx := (ComputableInPolyTime.fst encBits encBits).comp
        (ComputableInPolyTime.snd encBits (encPair encBits encBits))
      have hy := (ComputableInPolyTime.snd encBits encBits).comp
        (ComputableInPolyTime.snd encBits (encPair encBits encBits))
      have hflip := (ComputableInPolyTime.optionSome encBits).comp
        (computableInPolyTime_flipHead.comp hy)
      have hsome0 := ComputableInPolyTime.ite_decide
        (hy.decide_eq' (ComputableInPolyTime.const [false]))
        (ComputableInPolyTime.const (encOut := encOption encBits) none)
        (ComputableInPolyTime.const (encOut := encOption encBits) (some [false]))
      exact (hinv0_pt.comp hx).optionElimWithInput hflip
        (hsome0.comp (ComputableInPolyTime.fst _ encBits))
    have hpost : ComputableInPolyTime post (encPair encBits (encOption encBits))
        (encOption encBits) := by
      refine (ComputableInPolyTime.snd encBits (encOption encBits)).optionElimWithInput
        (ComputableInPolyTime.const (encOut := encOption encBits) none) ?_
      exact (ComputableInPolyTime.optionSome encBits).comp
        (ComputableInPolyTime.bitsCons (ComputableInPolyTime.const true)
          (ComputableInPolyTime.snd (encPair encBits (encOption encBits)) encBits))
    refine OneTuringSearchReducible.of_query_in_FNP hB q direct post hq hdirect hpost
      fun g' hg' u => ?_
    dsimp only [q, direct, post]
    cases hdec : decodeFirstSol VC u with
    | none =>
      simp only [Option.elim_none]
      constructor
      · intro w hw; cases hw
      · intro _ ⟨w, hw⟩; exact decodeFirstSol_eq_none_notMem hRVC hdec w hw
    | some xy =>
      rcases xy with ⟨x, y⟩
      obtain ⟨-, hxy⟩ := (decodeFirstSol_eq_some_iff hRVC).mp hdec
      simp only [Option.elim_some]
      by_cases hy0 : y = [false]
      · subst hy0
        simp only [↓reduceIte]
        cases hd0 : invZero inv x with
        | none =>
          have hx0 : x ∉ Set.range (padZero p) := (hinv0.eq_none_iff x).mp hd0
          obtain ⟨b, t, hb, hne, hnext⟩ := betaRel_flip_of_notMem_padZero hinj hx0 hxy
          have hbe : b = false := by cases hb; rfl
          have hte : t = [] := by cases hb; rfl
          subst hbe hte
          simp only [Option.elim_none, List.headD_cons, List.tail_cons, Bool.not_false]
          refine ⟨fun w hw => ?_, fun h => by simp at h⟩
          obtain rfl := Option.some.inj hw
          exact (additionalSolution_one_iff_of_decodeFirstSol hRVC hdec _).mpr ⟨hne, hnext⟩
        | some z =>
          have hz : padZero p z = x := (hinv0 x z).mp hd0
          refine ⟨fun w hw => ?_, fun hnone h => ?_⟩
          · cases hgz : g' z with
            | none => simp [hgz] at hw
            | some t =>
              simp only [hgz, Option.elim_some, Option.some.injEq] at hw
              subst hw
              exact (additionalSolution_one_iff_of_decodeFirstSol hRVC hdec _).mpr
                ⟨by simp, (betaRel_of_padZero_eq hinj hz).mpr (Or.inr ⟨t, rfl, hg'.rel hgz⟩)⟩
          · obtain ⟨w, hw⟩ := h
            obtain ⟨hne, hnext⟩ := (additionalSolution_one_iff_of_decodeFirstSol hRVC hdec w).mp hw
            rcases (betaRel_of_padZero_eq hinj hz).mp hnext with hnil | ⟨t, _, hBt⟩
            · exact hne hnil
            · cases hgz : g' z with
              | none => exact hg'.notMem hgz ⟨t, hBt⟩
              | some _ => simp [hgz] at hnone
      · simp only [hy0, ↓reduceIte]
        cases hd0 : invZero inv x with
        | none =>
          have hx0 : x ∉ Set.range (padZero p) := (hinv0.eq_none_iff x).mp hd0
          obtain ⟨b, t, hb, hne, hnext⟩ := betaRel_flip_of_notMem_padZero hinj hx0 hxy
          simp only [Option.elim_none]
          refine ⟨fun w hw => ?_, fun h => by simp at h⟩
          obtain rfl := Option.some.inj hw
          rw [hb]
          exact (additionalSolution_one_iff_of_decodeFirstSol hRVC hdec _).mpr
            ⟨by simpa using hne, by simpa using hnext⟩
        | some z =>
          have hz : padZero p z = x := (hinv0 x z).mp hd0
          simp only [Option.elim_some]
          refine ⟨fun w hw => ?_, fun h => by simp at h⟩
          obtain rfl := Option.some.inj hw
          exact (additionalSolution_one_iff_of_decodeFirstSol hRVC hdec _).mpr
            ⟨Ne.symm hy0, (betaRel_of_padZero_eq hinj hz).mpr (Or.inl rfl)⟩
  · refine OneTuringSearchReducible.of_query_in_FNP
      (additionalSolution_mem_FNP 1 (betaRel_mem_FNP hA hB ⟨hinj, hp_pt, inv, hinv_pt, hinv⟩))
      (fun z => some (tupleEncode (padZero p z) [[false]]))
      (fun _ => none)
      (fun r => r.2.elim none fun w => some w.tail)
      ((ComputableInPolyTime.optionSome encBits).comp
        (computableInPolyTime_tupleEncode.comp
          ((hp_pt.comp (ComputableInPolyTime.bitsCons (ComputableInPolyTime.const false)
            ComputableInPolyTime.id')).prod (ComputableInPolyTime.const [[false]]))))
      (ComputableInPolyTime.const none)
      ((ComputableInPolyTime.snd encBits (encOption encBits)).optionElimWithInput
        (ComputableInPolyTime.const (encOut := encOption encBits) none)
        ((ComputableInPolyTime.optionSome encBits).comp
          (ComputableInPolyTime.bitsTail.comp
            (ComputableInPolyTime.snd (encPair encBits (encOption encBits)) encBits))))
      fun h' hh' z => ?_
    refine ⟨fun w hw => ?_, fun hnone h => ?_⟩
    · cases hq : h' (tupleEncode (padZero p z) [[false]]) with
      | none => simp [hq] at hw
      | some yNext =>
        simp only [hq, Option.elim_some, Option.some.injEq] at hw
        subst hw
        obtain ⟨x', ys', hu', _, _, hnot, _, hnext⟩ := hh'.rel hq
        rcases Prod.mk.inj (tupleEncode_injective hu') with ⟨hx, hys⟩
        subst hys
        rcases (betaRel_of_padZero_eq hinj hx).mp hnext with rfl | ⟨t, rfl, hBt⟩
        · exact (hnot List.mem_cons_self).elim
        · exact hBt
    · obtain ⟨t, hBt⟩ := h
      have hmem : additionalSolution 1 (betaRel p A B)
          (tupleEncode (padZero p z) [[false]]) (true :: t) :=
        ⟨padZero p z, [[false]], rfl, rfl, List.nodup_singleton _, by simp,
          by simpa using (betaRel_of_padZero_eq hinj rfl).mpr (Or.inl rfl),
          (betaRel_of_padZero_eq hinj rfl).mpr (Or.inr ⟨t, rfl, hBt⟩)⟩
      cases hq : h' (tupleEncode (padZero p z) [[false]]) with
      | none => exact hh'.notMem hq ⟨true :: t, hmem⟩
      | some _ => simp [hq] at hnone

/-- **Theorem 4.6** (combined statement with exact domain hypotheses `(dom B).Nonempty` and
`(dom B)ᶜ.Nonempty` for the many-one domain equivalence). -/
theorem theorem_4_6 {p : List Bool → List Bool} {A B : SearchRel}
    (hA : A ∈ FNPClass) (hB : B ∈ FNPClass) (hp : IsOnePaddableVia (dom A) p)
    (hb_ne : (dom B).Nonempty) (hb_c : (dom B)ᶜ.Nonempty) :
    betaRel p A B ∈ FNPClass ∧
      dom (betaRel p A B) = dom A ∧
      OneTuringSearchEquiv (betaRel p A B) A ∧
      ManyOneEquiv (dom (additionalSolution 1 (betaRel p A B))) (dom B) ∧
      OneTuringSearchEquiv (additionalSolution 1 (betaRel p A B)) B :=
  ⟨betaRel_mem_FNP hA hB hp.1, theorem_4_6_1 hp, theorem_4_6_2 hA hB hp,
    theorem_4_6_3 hA hB hp.1 hb_ne hb_c, theorem_4_6_4 hA hB hp.1⟩

/-- **Corollary 4.8**: For every 1-paddable `X ∈ NP` and every `B ∈ FNP`, there exists
`C ∈ FNP` with `dom C = X` and `C_[1] ≡_{1-T}^p B`. -/
theorem corollary_4_8 {X : Set (List Bool)} (hX_np : X ∈ NP encBits)
    (hX_pad : IsOnePaddable X) {B : SearchRel} (hB : B ∈ FNPClass) :
    ∃ C ∈ FNPClass, dom C = X ∧ OneTuringSearchEquiv (additionalSolution 1 C) B := by
  obtain ⟨A, hA, hAX⟩ := mem_NP_iff_exists_FNP.mp hX_np
  obtain ⟨p, hp⟩ := hX_pad
  have hpA : IsOnePaddableVia (dom A) p := by simpa [hAX] using hp
  refine ⟨betaRel p A B, betaRel_mem_FNP hA hB hp.1, ?_, theorem_4_6_4 hA hB hp.1⟩
  exact (theorem_4_6_1 hpA).trans hAX

/-- **Corollary 4.9**: If `A ∈ FNP` (with `p` polynomial-time invertible) and `B ∈ TFNP`, then
`β(A, B)_[1]t ∈ TFNP`. Proved directly via second-solution existence on `β(A, B)` rather than
via the unguarded many-one domain claim for `dom B = Σ*`. -/
theorem corollary_4_9 {p : List Bool → List Bool} {A B : SearchRel}
    (hA : A ∈ FNPClass) (hB : B ∈ TFNPClass) (hp : PolyTimeInvertible p) :
    totalAdditionalSolution 1 (betaRel p A B) ∈ TFNPClass := by
  refine totalAdditionalSolution_mem_TFNP 1 (betaRel_mem_FNP hA hB.1 hp) fun x ys hlen _ hy => ?_
  have hy_eq : ys = [ys.headD []] := by
    cases ys with
    | nil => simp at hlen
    | cons a t =>
      cases t with
      | nil => simp
      | cons _ _ => simp at hlen
  have hfirst : betaRel p A B x (ys.headD []) := hy _ (by rw [hy_eq]; simp)
  by_cases hx0 : x ∈ Set.range (padZero p)
  · obtain ⟨z, hz⟩ := hx0
    by_cases hzero : ys.headD [] = [false]
    · obtain ⟨t, hBt⟩ := hB.2 z
      refine ⟨true :: t, ?_, (betaRel_of_padZero_eq hp.1 hz).mpr (Or.inr ⟨t, rfl, hBt⟩)⟩
      rw [hy_eq, hzero]
      simp
    · refine ⟨[false], ?_, (betaRel_of_padZero_eq hp.1 hz).mpr (Or.inl rfl)⟩
      rw [hy_eq, List.mem_singleton]
      exact Ne.symm hzero
  · obtain ⟨b, t, _, hne, hnext⟩ := betaRel_flip_of_notMem_padZero hp.1 hx0 hfirst
    refine ⟨(!b) :: t, ?_, hnext⟩
    rw [hy_eq, List.mem_singleton]
    exact hne

/-- **Corollary 4.11** (parts 1, 2, 4): Dropping the 1-paddability hypothesis on `dom A`, every
`A, B ∈ FNP` with `(dom A).Nonempty` admit `C ∈ FNP` with `dom C ≡ₘ dom A`, `C ≡_{1-T}^p A`,
and `C_[1] ≡_{1-T}^p B`. -/
theorem corollary_4_11_124 {A B : SearchRel} (hA : A ∈ FNPClass) (hB : B ∈ FNPClass)
    (ha_ne : (dom A).Nonempty) :
    ∃ C ∈ FNPClass,
      ManyOneEquiv (dom C) (dom A) ∧
      OneTuringSearchEquiv C A ∧
      OneTuringSearchEquiv (additionalSolution 1 C) B := by
  obtain ⟨A', hA', hAA', hA'_pad, hdom_eq⟩ := exists_onePaddable_in_degree hA ha_ne
  obtain ⟨p, hp⟩ := hA'_pad
  refine ⟨betaRel p A' B, betaRel_mem_FNP hA' hB hp.1, ?_, ?_, theorem_4_6_4 hA' hB hp.1⟩
  · rw [theorem_4_6_1 hp]
    exact hdom_eq.symm
  · exact (theorem_4_6_2 hA' hB hp).trans hAA'.symm

/-- **Corollary 4.11** (full statement with exact domain hypotheses `(dom B).Nonempty` and
`(dom B)ᶜ.Nonempty` for part 3). -/
theorem corollary_4_11 {A B : SearchRel} (hA : A ∈ FNPClass) (hB : B ∈ FNPClass)
    (ha_ne : (dom A).Nonempty) (hb_ne : (dom B).Nonempty) (hb_c : (dom B)ᶜ.Nonempty) :
    ∃ C ∈ FNPClass,
      ManyOneEquiv (dom C) (dom A) ∧
      OneTuringSearchEquiv C A ∧
      ManyOneEquiv (dom (additionalSolution 1 C)) (dom B) ∧
      OneTuringSearchEquiv (additionalSolution 1 C) B := by
  obtain ⟨A', hA', hAA', hA'_pad, hdom_eq⟩ := exists_onePaddable_in_degree hA ha_ne
  obtain ⟨p, hp⟩ := hA'_pad
  exact ⟨betaRel p A' B, betaRel_mem_FNP hA' hB hp.1,
    (theorem_4_6_1 hp) ▸ hdom_eq.symm,
    (theorem_4_6_2 hA' hB hp).trans hAA'.symm,
    theorem_4_6_3 hA' hB hp.1 hb_ne hb_c,
    theorem_4_6_4 hA' hB hp.1⟩

/-- Transfer of Corollary 4.9 noted at the end of Subsection 4.4: for all `A ∈ FNP` and
`B ∈ TFNP`, there exists `C ∈ FNP` with `C ≡_{1-T}^p A`, `C_[1] ≡_{1-T}^p B`, and
`C_[1]t ∈ TFNP`. -/
theorem corollary_4_11_tfnp {A B : SearchRel} (hA : A ∈ FNPClass) (hB : B ∈ TFNPClass) :
    ∃ C ∈ FNPClass,
      OneTuringSearchEquiv C A ∧
      OneTuringSearchEquiv (additionalSolution 1 C) B ∧
      totalAdditionalSolution 1 C ∈ TFNPClass := by
  obtain ⟨p, hp⟩ := (isOnePaddable_dom_padDomainRel A)
  have hAp : padDomainRel A ∈ FNPClass := padDomainRel_mem_FNP hA
  exact ⟨betaRel p (padDomainRel A) B, betaRel_mem_FNP hAp hB.1 hp.1,
    (theorem_4_6_2 hAp hB.1 hp).trans (oneTuringSearchEquiv_padDomainRel hA).symm,
    theorem_4_6_4 hAp hB.1 hp.1,
    corollary_4_9 hAp hB hp.1⟩

end BetaConstruction

end Papers.lipics_mfcs_2025_43
