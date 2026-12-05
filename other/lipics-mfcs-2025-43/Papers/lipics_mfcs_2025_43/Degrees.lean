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
public import CslibFrontier.Computability.Complexity.Problems.SAT.Paddable
public import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime

import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip

/-!
# Shared Degree Structure, Refutation Counterexamples, and Non-Vacuity Witnesses

This module formalizes Subsection 4.5 (**Corollary 4.12**) of Fabian Egidy, Christian Glaßer,
and Fynn Godau, *"The Complexity of Computing Second Solutions"* (MFCS 2025, DOI
`10.4230/LIPIcs.MFCS.2025.43`), together with sharpness counterexamples and joint non-vacuity
witnesses on standard complexity-theoretic problems:

* **Shared degree structures (`corollary_4_12`)**: `FNP`, `{C_[1] | C ∈ FNP}`,
  `{C_[1] | C ∈ FNP, dom(C) = X}` (for every 1-paddable `X ∈ NP`), and
  `{C_[1] | C ∈ FNP, C ≡_{1-T}^p A}` (for every `A ∈ FNP`, including `dom(A) = ∅`) all share the
  exact same degree structure with respect to `≤_{1-T}^p`.
* **Counterexamples to unguarded many-one domain equivalences**: Every `f_[n]` with `n ≥ 1` has
  non-universal domain `dom(f_[n]) ≠ Σ*`, refuting the unguarded claims
  `dom(α(A, B)_[1]) ≡ₘ dom(B)`, `dom(β(A, B)_[1]) ≡ₘ dom(B)`, and `dom(C_[1]) ≡ₘ dom(B)` when
  `dom(B) = Σ*` (e.g. `B = trivTotalSearch ∈ TFNP`), as well as the empty-`B` direction when
  `dom(B) = ∅`.
* **Joint non-vacuity witnesses**: Explicit witnesses built from `SAT` (`wordSAT := encCNF '' SAT`)
  and integer factorization (`divisorSearchBits`, `totalDivisorSearch`).
-/

public section

namespace Papers.lipics_mfcs_2025_43

open Cslib Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

section SharedDegreeStructure

/-- Total trivial search problem mapping every input to the unique empty witness `[]`. -/
@[expose] def trivTotalSearch : SearchRel := fun _ y => y = []

/-- Empty search problem with empty domain. -/
@[expose] def emptySearch : SearchRel := fun _ _ => False

theorem trivTotalSearch_mem_TFNP : trivTotalSearch ∈ TFNPClass := by
  refine mem_TFNP.mpr ⟨?_, fun _ => ⟨[], rfl⟩⟩
  refine mem_FNP.mpr ⟨⟨0, fun _ _ h => by subst h; simp⟩,
    fun q => decide (q.2 = []),
    (ComputableInPolyTime.snd encBits encBits).decide_eq' (ComputableInPolyTime.const []),
    fun _ _ => by simp [trivTotalSearch]⟩

theorem trivTotalSearch_dom : dom trivTotalSearch = Set.univ :=
  tfnpClass_eq_dom_univ ▸ trivTotalSearch_mem_TFNP |>.2

theorem emptySearch_mem_FNP : emptySearch ∈ FNPClass :=
  mem_FNP.mpr ⟨⟨0, fun _ _ h => h.elim⟩, fun _ => false, ComputableInPolyTime.const false,
    fun _ _ => by simp [emptySearch]⟩

theorem emptySearch_dom : dom emptySearch = ∅ := by
  ext x
  simp [mem_dom, emptySearch]

/-- Any two search problems with empty domain are `1-T` equivalent to `trivTotalSearch` (via
zero-query algorithms). -/
theorem oneTuringSearchEquiv_trivTotalSearch_of_dom_empty {A : SearchRel} (hA : dom A = ∅) :
    OneTuringSearchEquiv A trivTotalSearch := by
  constructor
  · refine OneTuringSearchReducible.of_zeroQuery (fun _ => none)
      (ComputableInPolyTime.const none) fun x => ?_
    constructor
    · intro _ h; cases h
    · intro _
      change x ∉ dom A
      rw [hA]
      exact Set.notMem_empty x
  · refine OneTuringSearchReducible.of_zeroQuery (fun _ => some [])
      (ComputableInPolyTime.const (some [])) fun x => ?_
    exact ⟨fun w hw => (Option.some.inj hw).symm, fun h _ => by cases h⟩

/-- `{C_[1] | C ∈ FNP}`. -/
@[expose] def FNPSecondSolutions : Set SearchRel :=
  {R | ∃ C ∈ FNPClass, R = additionalSolution 1 C}

/-- `{C_[1] | C ∈ FNP ∧ dom C = X}`. -/
@[expose] def FNPSecondSolutionsWithDom (X : Set (List Bool)) : Set SearchRel :=
  {R | ∃ C ∈ FNPClass, dom C = X ∧ R = additionalSolution 1 C}

/-- `{C_[1] | C ∈ FNP ∧ C ≡_{1-T}^p A}`. -/
@[expose] def FNPSecondSolutionsWithDeg (A : SearchRel) : Set SearchRel :=
  {R | ∃ C ∈ FNPClass, OneTuringSearchEquiv C A ∧ R = additionalSolution 1 C}

private theorem searchDegree_eq_of_equiv {R B : SearchRel} (h : OneTuringSearchEquiv R B) :
    searchDegree R = searchDegree B := by
  ext T
  exact ⟨fun hTR => hTR.trans h, fun hTB => hTB.trans h.symm⟩

private theorem sharesDegreeStructure_of_subset_FNP {S : Set SearchRel}
    (hsub : S ⊆ FNPClass)
    (hcover : ∀ B ∈ FNPClass, ∃ R ∈ S, OneTuringSearchEquiv R B) :
    SharesDegreeStructure FNPClass S := by
  ext D
  simp only [mem_degreeStructure]
  constructor
  · rintro ⟨B, hB, rfl⟩
    obtain ⟨R, hRS, hRB⟩ := hcover B hB
    exact ⟨R, hRS, searchDegree_eq_of_equiv hRB⟩
  · rintro ⟨R, hRS, rfl⟩
    exact ⟨R, hsub hRS, rfl⟩

/-- Every `B ∈ FNP` matches `C_[1]` for some `C ∈ FNP` in the `1-T` degree of `A`, with no
nonemptiness hypothesis needed on `dom A`. -/
theorem exists_secondSolution_in_degree {A B : SearchRel} (hA : A ∈ FNPClass) (hB : B ∈ FNPClass) :
    ∃ C ∈ FNPClass, OneTuringSearchEquiv C A ∧
      OneTuringSearchEquiv (additionalSolution 1 C) B := by
  by_cases ha_ne : (dom A).Nonempty
  · obtain ⟨C, hC, _, hCA, hC1B⟩ := corollary_4_11_124 hA hB ha_ne
    exact ⟨C, hC, hCA, hC1B⟩
  · rw [Set.not_nonempty_iff_eq_empty] at ha_ne
    obtain ⟨C, hC, _, hCT, hC1B⟩ :=
      corollary_4_11_124 trivTotalSearch_mem_TFNP.1 hB ⟨[], trivTotalSearch_dom ▸ Set.mem_univ _⟩
    exact ⟨C, hC, hCT.trans (oneTuringSearchEquiv_trivTotalSearch_of_dom_empty ha_ne).symm, hC1B⟩

/-- **Corollary 4.12**: For every 1-paddable `X ∈ NP` and every `A ∈ FNP`, the four classes
`FNP`, `{C_[1] | C ∈ FNP}`, `{C_[1] | C ∈ FNP, dom(C) = X}`, and
`{C_[1] | C ∈ FNP, C ≡_{1-T}^p A}` share the exact same degree structure under `≤_{1-T}^p`. -/
theorem corollary_4_12 {X : Set (List Bool)} (hX_np : X ∈ NP encBits)
    (hX_pad : IsOnePaddable X) {A : SearchRel} (hA : A ∈ FNPClass) :
    SharesDegreeStructure FNPClass FNPSecondSolutions ∧
      SharesDegreeStructure FNPClass (FNPSecondSolutionsWithDom X) ∧
      SharesDegreeStructure FNPClass (FNPSecondSolutionsWithDeg A) ∧
      SharesDegreeStructure FNPSecondSolutions (FNPSecondSolutionsWithDom X) ∧
      SharesDegreeStructure FNPSecondSolutions (FNPSecondSolutionsWithDeg A) ∧
      SharesDegreeStructure (FNPSecondSolutionsWithDom X) (FNPSecondSolutionsWithDeg A) := by
  have h1 : SharesDegreeStructure FNPClass FNPSecondSolutions := by
    refine sharesDegreeStructure_of_subset_FNP ?_ fun B hB => ?_
    · rintro _ ⟨C, hC, rfl⟩
      exact additionalSolution_mem_FNP 1 hC
    · obtain ⟨C, hC, _, hC1B⟩ := corollary_4_8 hX_np hX_pad hB
      exact ⟨additionalSolution 1 C, ⟨C, hC, rfl⟩, hC1B⟩
  have h2 : SharesDegreeStructure FNPClass (FNPSecondSolutionsWithDom X) := by
    refine sharesDegreeStructure_of_subset_FNP ?_ fun B hB => ?_
    · rintro _ ⟨C, hC, _, rfl⟩
      exact additionalSolution_mem_FNP 1 hC
    · obtain ⟨C, hC, hdom, hC1B⟩ := corollary_4_8 hX_np hX_pad hB
      exact ⟨additionalSolution 1 C, ⟨C, hC, hdom, rfl⟩, hC1B⟩
  have h3 : SharesDegreeStructure FNPClass (FNPSecondSolutionsWithDeg A) := by
    refine sharesDegreeStructure_of_subset_FNP ?_ fun B hB => ?_
    · rintro _ ⟨C, hC, _, rfl⟩
      exact additionalSolution_mem_FNP 1 hC
    · obtain ⟨C, hC, hCA, hC1B⟩ := exists_secondSolution_in_degree hA hB
      exact ⟨additionalSolution 1 C, ⟨C, hC, hCA, rfl⟩, hC1B⟩
  exact ⟨h1, h2, h3, h1.symm.trans h2, h1.symm.trans h3, h2.symm.trans h3⟩

end SharedDegreeStructure

section DiscrepancyCounterexamples

/-- For every `n : ℕ` and every `C ∈ FNP`, `dom(C_[n])` is strictly smaller than `Σ*`. -/
theorem not_dom_additionalSolution_eq_univ (n : ℕ) {C : SearchRel}
    (hC : C ∈ FNPClass) : dom (additionalSolution n C) ≠ Set.univ := by
  obtain ⟨⟨p, hp⟩, _⟩ := mem_FNP.mp hC
  let yBad : List Bool := List.replicate (p.eval 0 + 1) false
  let ys : List (List Bool) := yBad :: List.replicate (n - 1) []
  let u : List Bool := tupleEncode [] ys
  intro huniv
  have hmem : u ∈ dom (additionalSolution n C) := huniv ▸ Set.mem_univ u
  obtain ⟨w, x', ys', hu, _, _, _, hall, _⟩ := hmem
  rcases Prod.mk.inj (tupleEncode_injective hu) with ⟨rfl, rfl⟩
  have hCyBad : C [] yBad := hall yBad (by simp)
  have hlen := hp [] yBad hCyBad
  simp only [yBad, encBits_apply, List.length_replicate, List.length_nil] at hlen
  omega

/-- No problem `C_[n]` (`C ∈ FNP`) can many-one reduce to a total search domain `dom B = Σ*`. -/
theorem not_manyOneReducible_additionalSolution_to_univ (n : ℕ)
    {C B : SearchRel} (hC : C ∈ FNPClass) (hB_univ : dom B = Set.univ) :
    ¬ ManyOneReducible (dom (additionalSolution n C)) (dom B) := fun h =>
  not_dom_additionalSolution_eq_univ n hC (eq_univ_of_manyOneReducible_univ hB_univ h)

private theorem polyTimeInvertible_id : PolyTimeInvertible id :=
  ⟨Function.injective_id, ComputableInPolyTime.id',
    some, ComputableInPolyTime.optionSome encBits, fun y x => by simp [eq_comm]⟩

/-- Counterexample refuting unguarded `Lemma 4.2 (2)`: all hypotheses of Lemma 4.2
(`A, B ∈ FNP`, `B ≠ ∅`, `dom(A)` 1-paddable) hold for `A = B = trivTotalSearch ∈ TFNP`, yet
`¬ (dom(α(A, B)_[1]) ≡ₘ dom(B))`. -/
theorem lemma_4_2_2_counterexample :
    let A := trivTotalSearch
    let B := trivTotalSearch
    A ∈ FNPClass ∧ B ∈ FNPClass ∧ (dom B).Nonempty ∧ IsOnePaddableVia (dom A) id ∧
      ¬ ManyOneEquiv (dom (additionalSolution 1 (alphaRel id A B))) (dom B) := by
  intro A B
  have hA : A ∈ FNPClass := trivTotalSearch_mem_TFNP.1
  refine ⟨hA, hA, ⟨[], trivTotalSearch_dom ▸ Set.mem_univ []⟩,
    ⟨polyTimeInvertible_id, by dsimp only [A]; rw [trivTotalSearch_dom]; simp⟩, fun h => ?_⟩
  exact not_manyOneReducible_additionalSolution_to_univ 1
    (alphaRel_mem_FNP hA hA polyTimeInvertible_id) trivTotalSearch_dom h.1

/-- Counterexample refuting unguarded `Theorem 4.6 (3)`: all hypotheses of Theorem 4.6 hold for
`A = B = trivTotalSearch ∈ TFNP`, yet `¬ (dom(β(A, B)_[1]) ≡ₘ dom(B))`. -/
theorem theorem_4_6_3_counterexample :
    let A := trivTotalSearch
    let B := trivTotalSearch
    A ∈ FNPClass ∧ B ∈ FNPClass ∧ (dom B).Nonempty ∧ IsOnePaddableVia (dom A) id ∧
      ¬ ManyOneEquiv (dom (additionalSolution 1 (betaRel id A B))) (dom B) := by
  intro A B
  have hA : A ∈ FNPClass := trivTotalSearch_mem_TFNP.1
  refine ⟨hA, hA, ⟨[], trivTotalSearch_dom ▸ Set.mem_univ []⟩,
    ⟨polyTimeInvertible_id, by dsimp only [A]; rw [trivTotalSearch_dom]; simp⟩, fun h => ?_⟩
  exact not_manyOneReducible_additionalSolution_to_univ 1
    (betaRel_mem_FNP hA hA polyTimeInvertible_id) trivTotalSearch_dom h.1

/-- Counterexample refuting unguarded `Corollary 4.11 (3)`: for `A = B = trivTotalSearch ∈ TFNP`,
there does not exist ANY `C ∈ FNP` satisfying `dom(C_[1]) ≡ₘ dom(B)`. -/
theorem corollary_4_11_3_counterexample :
    let A := trivTotalSearch
    let B := trivTotalSearch
    A ∈ FNPClass ∧ B ∈ FNPClass ∧ (dom A).Nonempty ∧ (dom B).Nonempty ∧
      ¬ ∃ C ∈ FNPClass, ManyOneEquiv (dom (additionalSolution 1 C)) (dom B) := by
  intro A B
  have hA : A ∈ FNPClass := trivTotalSearch_mem_TFNP.1
  refine ⟨hA, hA, ⟨[], trivTotalSearch_dom ▸ Set.mem_univ []⟩,
    ⟨[], trivTotalSearch_dom ▸ Set.mem_univ []⟩, fun ⟨C, hC, h⟩ => ?_⟩
  exact not_manyOneReducible_additionalSolution_to_univ 1 hC trivTotalSearch_dom h.1

/-- Sharpness of the second guard `(dom B).Nonempty` in Theorem 4.6 (3): when `B = emptySearch`
and `(dom A).Nonempty`, `dom(β(A, B)_[1])` is still nonempty (so it cannot many-one reduce to
`dom B = ∅`). -/
theorem theorem_4_6_3_empty_B_counterexample :
    let A := trivTotalSearch
    let B := emptySearch
    A ∈ FNPClass ∧ B ∈ FNPClass ∧ (dom B)ᶜ.Nonempty ∧ IsOnePaddableVia (dom A) id ∧
      ¬ ManyOneEquiv (dom (additionalSolution 1 (betaRel id A B))) (dom B) := by
  intro A B
  refine ⟨trivTotalSearch_mem_TFNP.1, emptySearch_mem_FNP,
    ⟨[], by dsimp only [B]; rw [emptySearch_dom]; simp⟩,
    ⟨polyTimeInvertible_id, by dsimp only [A]; rw [trivTotalSearch_dom]; simp⟩,
    fun ⟨⟨r, _, hr⟩, _⟩ => ?_⟩
  let u := tupleEncode [] [[false]]
  have hu : u ∈ dom (additionalSolution 1 (betaRel id A B)) := by
    refine ⟨[true], [], [[false]], rfl, rfl, List.nodup_singleton _, by simp, ?_, ?_⟩
    · intro _ hy
      simp only [List.mem_singleton] at hy
      subst hy
      exact (betaRel_of_notMem_range_or_eq_nil Function.injective_id (Or.inr rfl)).mpr
        ⟨false, [], rfl, rfl⟩
    · exact (betaRel_of_notMem_range_or_eq_nil Function.injective_id (Or.inr rfl)).mpr
        ⟨true, [], rfl, rfl⟩
  have hBu := (hr u).mp hu
  rw [emptySearch_dom] at hBu
  exact hBu

end DiscrepancyCounterexamples

section NonVacuityWitnesses

/-- Bitstring image of `SAT`: words encoding satisfiable CNF formulas. -/
@[expose] def wordSAT : Set (List Bool) :=
  {w | ∃ φ : CNF ℕ, encCNF φ = w ∧ φ ∈ SAT}

/-- Exact binary-search variant of `Cslib.Complexity.divisorSearch`, nonempty yet non-universal. -/
@[expose] def divisorSearchBits : SearchRel :=
  fun x w => 1 < ofBits x ∧ ¬ (ofBits x).Prime ∧ divisorSearch (ofBits x) w

theorem wordSAT_mem_NP : wordSAT ∈ NP encBits := by
  let V (p : List Bool × List Bool) : Bool :=
    decide (encCNF (cnfDecoder.decode p.1) = p.1) && SAT.verifier (cnfDecoder.decode p.1, p.2)
  have hV : ComputableInPolyTime V (encPair encBits encBits) encBool := by
    have h1 := ComputableInPolyTime.fst encBits encBits
    have h2 := ComputableInPolyTime.snd encBits encBits
    have hdec := cnfDecoder.computableInPolyTime.comp h1
    have henc : ComputableInPolyTime encCNF encCNF encBits :=
      ComputableInPolyTime.of_eq fun _ => rfl
    have heq := (henc.comp hdec).decide_eq' h1
    exact heq.bool_and' (SAT.computableInPolyTime_verifier.comp (hdec.prod h2))
  refine mem_NP.mpr ⟨Polynomial.X, V, hV, fun w => ?_⟩
  simp only [V, Bool.and_eq_true, decide_eq_true_eq, Polynomial.eval_X, encBits_apply]
  constructor
  · rintro ⟨φ, rfl, hsat⟩
    obtain ⟨cert, hlen, hsat_v⟩ := (SAT.isVerifier φ).mp hsat
    rw [Polynomial.eval_X] at hlen
    refine ⟨cert, hlen, ?_, ?_⟩ <;> simp [cnfDecoder.decode_enc φ, hsat_v]
  · rintro ⟨cert, hlen, henc, hsat_v⟩
    let φ := cnfDecoder.decode w
    have hsat : φ ∈ SAT := by
      refine (SAT.isVerifier φ).mpr ⟨cert, ?_, hsat_v⟩
      simpa [φ, henc] using hlen
    exact ⟨φ, henc, hsat⟩

theorem isOnePaddable_wordSAT : IsOnePaddable wordSAT := by
  let pSat (y : List Bool) : List Bool := encCNF (SAT.pad [] y)
  let unpadSat (w : List Bool) : List Bool := SAT.unpad (cnfDecoder.decode w)
  have hunpad_p : ∀ y, unpadSat (pSat y) = y := fun y => by
    simp [unpadSat, pSat, cnfDecoder.decode_enc, SAT.unpad_pad]
  have hinj : Function.Injective pSat := fun y₁ y₂ hy => by
    simpa [hunpad_p] using congrArg unpadSat hy
  have hpSat_pt : ComputableInPolyTime pSat encBits encBits := by
    have henc : ComputableInPolyTime encCNF encCNF encBits :=
      ComputableInPolyTime.of_eq (encIn := encCNF) (encOut := encBits) fun _ => rfl
    have hpair : ComputableInPolyTime (fun y : List Bool => (([] : CNF ℕ), y))
        encBits (encPair encCNF encBits) :=
      ComputableInPolyTime.prod
        (ComputableInPolyTime.const (encIn := encBits) (encOut := encCNF) ([] : CNF ℕ))
        (ComputableInPolyTime.id' (encIn := encBits))
    have hpad : ComputableInPolyTime (fun y : List Bool => SAT.pad [] y) encBits encCNF :=
      (SAT.computableInPolyTime_pad.comp hpair).of_enc_eq fun _ => rfl
    exact (henc.comp hpad).of_enc_eq fun _ => rfl
  have hunpadSat_pt : ComputableInPolyTime unpadSat encBits encBits :=
    SAT.computableInPolyTime_unpad.comp cnfDecoder.computableInPolyTime
  let invSat (w : List Bool) : Option (List Bool) :=
    if pSat (unpadSat w) = w then some (unpadSat w) else none
  have hinvSat_pt : ComputableInPolyTime invSat encBits (encOption encBits) := by
    have htest := (hpSat_pt.comp hunpadSat_pt).decide_eq' ComputableInPolyTime.id'
    exact ComputableInPolyTime.ite_decide htest
      ((ComputableInPolyTime.optionSome encBits).comp hunpadSat_pt)
      (ComputableInPolyTime.const (encOut := encOption encBits) none)
  refine ⟨pSat, ⟨hinj, hpSat_pt, invSat, hinvSat_pt, fun w y => ?_⟩, ?_⟩
  · dsimp only [invSat]
    split_ifs with heq
    · simp only [Option.some.injEq]
      refine ⟨by rintro rfl; exact heq, fun hpy => by rw [← hpy, hunpad_p y]⟩
    · simp only [false_iff]
      intro hpy
      apply heq
      rw [← hpy, hunpad_p y]
  · rintro _ ⟨y, rfl⟩
    refine ⟨SAT.pad [] y, rfl, (SAT.satisfiable_pad [] y).mpr ⟨fun _ => false, by
      simp [CNF.eval]⟩⟩

theorem wordSAT_nonempty_and_compl : wordSAT.Nonempty ∧ wordSATᶜ.Nonempty := by
  refine ⟨⟨encCNF [], [], rfl, fun _ => false, by simp [CNF.eval]⟩, ?_⟩
  refine ⟨encCNF [[]], ?_⟩
  rintro ⟨φ, henc, τ, hτ⟩
  have rfl_φ := encCNF.injective henc
  subst rfl_φ
  simp [CNF.eval, Clause.eval] at hτ

theorem divisorSearchBits_mem_FNP : divisorSearchBits ∈ FNPClass := by
  obtain ⟨c, hc_pt, hc⟩ := mem_P.mp setOf_composite_mem_P
  obtain ⟨⟨pDiv, hpDiv⟩, VDiv, hVDiv, hRVDiv⟩ := mem_FNP.mp divisorSearch_mem_FNP
  let checkPair (x w : List Bool) : Bool := c (ofBits x) && VDiv (ofBits x, w)
  have hcheck : ComputableInPolyTime (fun q : List Bool × List Bool => checkPair q.1 q.2)
      (encPair encBits encBits) encBool := by
    have h1 := ComputableInPolyTime.bitsToNat.comp (ComputableInPolyTime.fst encBits encBits)
    have h2 := ComputableInPolyTime.snd encBits encBits
    exact (hc_pt.comp h1).bool_and' (hVDiv.comp (h1.prod h2))
  refine mem_FNP.mpr ⟨⟨pDiv, fun x w h => ?_⟩,
    fun q => checkPair q.1 q.2, hcheck, fun x w => ?_⟩
  · have hlen := hpDiv (ofBits x) w h.2.2
    have hnat_le : (encNat (ofBits x)).length ≤ x.length := by
      rw [encNat_apply, bits_ofBits]
      exact (List.rdropWhile_prefix _ _).length_le
    exact hlen.trans (Polynomial.eval_mono pDiv hnat_le)
  · simp only [divisorSearchBits, checkPair, Bool.and_eq_true, ← hRVDiv]
    have hcomp : (1 < ofBits x ∧ ¬ (ofBits x).Prime) ↔ c (ofBits x) = true := by
      simpa using hc (ofBits x)
    rw [← and_assoc, hcomp]

theorem divisorSearchBits_dom_nonempty_and_compl :
    (dom divisorSearchBits).Nonempty ∧ (dom divisorSearchBits)ᶜ.Nonempty := by
  constructor
  · have h4 : 1 < 4 ∧ ¬ Nat.Prime 4 := by decide
    have hmem : 4 ∈ searchDomain divisorSearch := searchDomain_divisorSearch ▸ h4
    obtain ⟨w, hw⟩ := hmem
    refine ⟨encNat 4, w, ?_, ?_, ?_⟩
    · simp [encNat_apply]
    · simp only [encNat_apply, ofBits_bits]; exact h4.2
    · simpa [encNat_apply] using hw
  · refine ⟨encNat 2, fun ⟨_, _, hnot, _⟩ => ?_⟩
    simp only [encNat_apply, ofBits_bits] at hnot
    exact hnot (by decide)

/-- **Joint non-vacuity witness**: simultaneously inhabits the hypotheses of Corollary 4.8,
Corollary 4.9, Corollary 4.11, and Corollary 4.12 with nontrivial objects (`wordSAT` 1-paddable in
`NP` with nonempty complement, `divisorSearchBits ∈ FNP` with nonempty proper domain, and
`totalDivisorSearch ∈ TFNP`). -/
theorem joint_nonvacuity_witness :
    ∃ (X : Set (List Bool)) (A B Btot : SearchRel),
      X ∈ NP encBits ∧ IsOnePaddable X ∧ X.Nonempty ∧ Xᶜ.Nonempty ∧
      A ∈ FNPClass ∧ (dom A).Nonempty ∧
      B ∈ FNPClass ∧ (dom B).Nonempty ∧ (dom B)ᶜ.Nonempty ∧
      Btot ∈ TFNPClass ∧
      (∃ C1 ∈ FNPClass, dom C1 = X ∧ OneTuringSearchEquiv (additionalSolution 1 C1) B) ∧
      (∃ C2 ∈ FNPClass,
        ManyOneEquiv (dom C2) (dom A) ∧
        OneTuringSearchEquiv C2 A ∧
        ManyOneEquiv (dom (additionalSolution 1 C2)) (dom B) ∧
        OneTuringSearchEquiv (additionalSolution 1 C2) B) ∧
      (∃ C3 ∈ FNPClass,
        OneTuringSearchEquiv C3 A ∧
        OneTuringSearchEquiv (additionalSolution 1 C3) Btot ∧
        totalAdditionalSolution 1 C3 ∈ TFNPClass) := by
  obtain ⟨A, hA, hAX⟩ := mem_NP_iff_exists_FNP.mp wordSAT_mem_NP
  obtain ⟨xSat, hxSat⟩ := wordSAT_nonempty_and_compl.1
  have ha_ne : (dom A).Nonempty := ⟨xSat, by rwa [← hAX] at hxSat⟩
  refine ⟨wordSAT, A, divisorSearchBits, totalDivisorSearch, wordSAT_mem_NP, isOnePaddable_wordSAT,
    wordSAT_nonempty_and_compl.1, wordSAT_nonempty_and_compl.2, hA, ha_ne,
    divisorSearchBits_mem_FNP, divisorSearchBits_dom_nonempty_and_compl.1,
    divisorSearchBits_dom_nonempty_and_compl.2, totalDivisorSearch_mem_TFNP,
    corollary_4_8 wordSAT_mem_NP isOnePaddable_wordSAT divisorSearchBits_mem_FNP,
    corollary_4_11 hA divisorSearchBits_mem_FNP ha_ne
      divisorSearchBits_dom_nonempty_and_compl.1 divisorSearchBits_dom_nonempty_and_compl.2,
    corollary_4_11_tfnp hA totalDivisorSearch_mem_TFNP⟩

end NonVacuityWitnesses

end Papers.lipics_mfcs_2025_43
