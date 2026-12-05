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

public import CslibFrontier.Computability.Complexity.Classes.Oracle
public import CslibFrontier.Computability.Complexity.Classes.TFNP
public import CslibFrontier.Computability.Complexity.Reduction.Turing
public import CslibFrontier.Computability.Probabilistic.Oracle

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Partial
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.Oracle.Substitution
import CslibFrontier.Computability.Probabilistic.QueryBounds
import Cslib.Foundations.Data.Polynomial.Monotone

/-!
# Preliminaries for the Complexity of Computing Second Solutions

This module formalizes Section 2 of Fabian Egidy, Christian Glaßer, and Fynn Godau,
*"The Complexity of Computing Second Solutions"* (MFCS 2025, DOI `10.4230/LIPIcs.MFCS.2025.43`),
grounded directly in the upstream `Cslib.Complexity` and `Turing.MultiTapeTM` libraries:

* **Definition 2.1**: Partial inverses and polynomial-time invertibility for partial and total
  injective bitstring functions.
* **Definitions 2.2–2.7**: Multivalued search relations, refinements (`SolvesSearch`), domains
  (`searchDomain`), `FNP`, `TFNP`, many-one reducibility (`PolyTimeReducible`), and the remark
  that `B = Set.univ ∧ A ≤ₘ B → A = Set.univ`.
* **Definition 2.8**: One-query metric reducibility (`≤_{1-T}^p`) and unbounded-query Turing
  reducibility (`≤_T^p`) for search problems, along with search degrees and shared degree
  structures.
* **Definition 2.9**: Additional-solution search problems `f_[n]` and totalized variants `f_[n]t`,
  together with `FNP` and `TFNP` closure.
-/

public section

namespace Papers.lipics_mfcs_2025_43

open Cslib Cslib.Complexity Turing.MultiTapeTM

/-! ### Definition 2.1: Partial inverses and polynomial-time invertibility -/

/-- Partial inverse predicate of a partial function `f : α → Option β`:
`inv y = some x ↔ f x = some y`. Notice that when `f` is injective and `inv` is computable in
polynomial time, membership in `ran(f)` is decidable in polynomial time via `(inv y).isSome`. -/
@[expose] def IsPartialInverse {α β : Type*} (f : α → Option β) (inv : β → Option α) : Prop :=
  ∀ y x, inv y = some x ↔ f x = some y

/-- Partial inverse predicate of a total function `f : α → β`: `inv y = some x ↔ f x = y`. -/
@[expose] def IsTotalPartialInverse {α β : Type*} (f : α → β) (inv : β → Option α) : Prop :=
  ∀ y x, inv y = some x ↔ f x = y

/-- A total function admitting a partial inverse is injective. -/
theorem IsTotalPartialInverse.injective {α β : Type*} {f : α → β} {inv : β → Option α}
    (h : IsTotalPartialInverse f inv) : Function.Injective f := by
  intro x₁ x₂ hx
  have h1 : inv (f x₁) = some x₁ := (h (f x₁) x₁).mpr rfl
  have h2 : inv (f x₁) = some x₂ := (h (f x₁) x₂).mpr hx.symm
  exact Option.some.inj (h1.symm.trans h2)

/-- `inv` evaluates to `none` off the range of `f`. -/
theorem IsTotalPartialInverse.eq_none_iff {α β : Type*} {f : α → β} {inv : β → Option α}
    (h : IsTotalPartialInverse f inv) (y : β) : inv y = none ↔ y ∉ Set.range f := by
  rw [Option.eq_none_iff_forall_not_mem]
  simp only [Option.mem_def, Set.mem_range, not_exists]
  exact forall_congr' fun a => not_congr (h y a)

/-- Evaluating a partial inverse on `f x` returns `some x`. -/
theorem IsTotalPartialInverse.apply_self {α β : Type*} {f : α → β} {inv : β → Option α}
    (h : IsTotalPartialInverse f inv) (x : α) : inv (f x) = some x :=
  (h (f x) x).mpr rfl

/-- A total function `p : List Bool → List Bool` is polynomial-time invertible if it is injective,
polynomial-time computable, and has a polynomial-time partial inverse. -/
@[expose] def PolyTimeInvertible (p : List Bool → List Bool) : Prop :=
  Function.Injective p ∧ ComputableInPolyTime p encBits encBits ∧
    ∃ inv : List Bool → Option (List Bool),
      ComputableInPolyTime inv encBits (encOption encBits) ∧ IsTotalPartialInverse p inv

/-- A partial function `f : List Bool → Option (List Bool)` is polynomial-time invertible if it is
injective on its domain, polynomial-time computable, and admits a polynomial-time partial inverse.
-/
@[expose] def PartialPolyTimeInvertible (f : List Bool → Option (List Bool)) : Prop :=
  (∀ x₁ x₂ y, f x₁ = some y → f x₂ = some y → x₁ = x₂) ∧
    ComputableInPolyTime f encBits (encOption encBits) ∧
    ∃ inv : List Bool → Option (List Bool),
      ComputableInPolyTime inv encBits (encOption encBits) ∧ IsPartialInverse f inv

/-- If `f` is polynomial-time invertible with inverse `inv`, the range of `f` is in `P`. -/
theorem range_mem_P_of_totalPartialInverse {p : List Bool → List Bool}
    {inv : List Bool → Option (List Bool)}
    (hinv_pt : ComputableInPolyTime inv encBits (encOption encBits))
    (hinv : IsTotalPartialInverse p inv) : Set.range p ∈ P encBits := by
  refine mem_P.mpr ⟨fun y => (inv y).isSome, by fun_prop, fun y => ?_⟩
  simp only [Set.mem_range, Option.isSome_iff_exists]
  exact ⟨fun ⟨x, hx⟩ => ⟨x, (hinv y x).mpr hx⟩, fun ⟨x, hx⟩ => ⟨x, (hinv y x).mp hx⟩⟩

/-! ### Definitions 2.2–2.7: Multivalued search problems, refinements, `FNP`, `TFNP`, `≤ₘ` -/

/-- Multivalued (partial) function on bitstrings `Σ* = List Bool` (Definition 2.2). -/
abbrev SearchRel := List Bool → List Bool → Prop

/-- The set of function values `A(x) = {y | (x, y) ∈ A}` (Definition 2.2). -/
@[expose] def valSet (A : SearchRel) (x : List Bool) : Set (List Bool) := {y | A x y}

/-- A single-valued refinement `f'` of `f` (Definition 2.3), identified with
`Cslib.Complexity.SolvesSearch f f'`. -/
abbrev IsRefinement (f : SearchRel) (f' : List Bool → Option (List Bool)) : Prop :=
  SolvesSearch f f'

/-- Equivalence of `IsRefinement` with the three conditions of Definition 2.3. -/
theorem isRefinement_iff_paper {f : SearchRel} {f' : List Bool → Option (List Bool)} :
    IsRefinement f f' ↔
      (∀ x, (f' x = none ↔ valSet f x = ∅) ∧ ∀ y, f' x = some y → y ∈ valSet f x) := by
  constructor
  · intro h x
    refine ⟨⟨fun hx => Set.eq_empty_iff_forall_notMem.mpr fun y hy => h.notMem hx ⟨y, hy⟩,
      fun hx => ?_⟩, fun y hy => h.rel hy⟩
    cases hfx : f' x with
    | none => rfl
    | some y => exact False.elim (hx.subset (h.rel hfx))
  · intro h x
    refine ⟨fun y hy => (h x).2 y hy, fun hx ⟨y, hy⟩ => ?_⟩
    have hnone : valSet f x = ∅ := (h x).1.mp hx
    exact (Set.eq_empty_iff_forall_notMem.mp hnone y hy).elim

/-- Domain `dom(f) = {x | ∃ y ∈ f(x)}` (Definition 2.4). -/
abbrev dom (f : SearchRel) : Set (List Bool) := searchDomain f

theorem mem_dom {f : SearchRel} {x : List Bool} : x ∈ dom f ↔ ∃ y, f x y := Iff.rfl

/-- The complexity class `FNP` over bitstrings (Definition 2.5). -/
abbrev FNPClass : Set SearchRel := FNP encBits

/-- The complexity class `TFNP` over bitstrings (Definition 2.6). -/
abbrev TFNPClass : Set SearchRel := TFNP encBits

/-- `TFNPClass` equals `{f ∈ FNPClass | dom f = Set.univ}` (Definition 2.6). -/
theorem tfnpClass_eq_dom_univ : TFNPClass = {f ∈ FNPClass | dom f = Set.univ} := by
  ext f
  simp only [TFNPClass, FNPClass, mem_TFNP, Set.mem_ofPred_eq,
    isTotalSearch_iff_searchDomain_eq_univ, dom]

/-- Polynomial-time many-one reducibility `A ≤ₘ B` on bitstring languages (Definition 2.7). -/
abbrev ManyOneReducible (A B : Set (List Bool)) : Prop := PolyTimeReducible encBits encBits A B

/-- Polynomial-time many-one equivalence `A ≡ₘ B` (Definition 2.7). -/
@[expose] def ManyOneEquiv (A B : Set (List Bool)) : Prop :=
  ManyOneReducible A B ∧ ManyOneReducible B A

@[refl]
theorem ManyOneEquiv.refl (A : Set (List Bool)) : ManyOneEquiv A A :=
  ⟨PolyTimeReducible.refl encBits A, PolyTimeReducible.refl encBits A⟩

@[symm]
theorem ManyOneEquiv.symm {A B : Set (List Bool)} (h : ManyOneEquiv A B) : ManyOneEquiv B A :=
  ⟨h.2, h.1⟩

@[trans]
theorem ManyOneEquiv.trans {A B C : Set (List Bool)} (h₁ : ManyOneEquiv A B)
    (h₂ : ManyOneEquiv B C) : ManyOneEquiv A C :=
  ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩

/-- Inline remark after Definition 2.7: if `B = Σ*` and `A ≤ₘ B`, then `A = Σ*`. -/
theorem eq_univ_of_manyOneReducible_univ {A B : Set (List Bool)} (hB : B = Set.univ)
    (h : ManyOneReducible A B) : A = Set.univ := by
  obtain ⟨r, _, hr⟩ := h
  exact Set.eq_univ_iff_forall.mpr fun x => (hr x).mpr (hB ▸ Set.mem_univ (r x))

/-! ### Definition 2.8: Metric and Turing reductions for search problems -/

/-- Encode an optional bitstring oracle reply via `encOption encBits`. -/
@[expose] def searchOracleHandler (g' : List Bool → Option (List Bool)) :
    Unit × List Bool → List Bool :=
  fun q => encOption encBits (g' q.2)

/-- Evaluate a deterministic oracle algorithm `prog` against a refinement `g'`. -/
@[expose] def evalSearchOracle (prog : List Bool → WordQueryComp Unit (Option (List Bool)))
    (g' : List Bool → Option (List Bool)) (x : List Bool) : Option (List Bool) :=
  OracleComp.interpret (m := Id) (searchOracleHandler g') (prog x)

/-- List of oracle queries made by `prog` on input `x` when answered by `g'`. -/
@[expose] def searchOracleQueries (prog : List Bool → WordQueryComp Unit (Option (List Bool)))
    (g' : List Bool → Option (List Bool)) (x : List Bool) : List (Unit × List Bool) :=
  OracleComp.queriesWith (searchOracleHandler g') (prog x)

/-- `prog` is a deterministic polynomial-time oracle algorithm returning `Option (List Bool)`. -/
abbrev IsPolyTimeSearchAlg (prog : List Bool → WordQueryComp Unit (Option (List Bool))) : Prop :=
  Probability.IsOraclePPTOn encBits (encOption encBits)
    (fun x => OracleComp.interpret ProbOracleComp.query (prog x))

/-- `f ≤_{1-T}^p g`: one-query polynomial-time metric reduction between multivalued search
problems (Definition 2.8). -/
@[expose] def OneTuringSearchReducible (f g : SearchRel) : Prop :=
  ∃ prog : List Bool → WordQueryComp Unit (Option (List Bool)),
    IsPolyTimeSearchAlg prog ∧
      ∀ g' : List Bool → Option (List Bool), IsRefinement g g' →
        (∀ x, (searchOracleQueries prog g' x).length ≤ 1) ∧
          IsRefinement f (evalSearchOracle prog g')

/-- `f ≡_{1-T}^p g`: mutual one-query metric equivalence (Definition 2.8). -/
@[expose] def OneTuringSearchEquiv (f g : SearchRel) : Prop :=
  OneTuringSearchReducible f g ∧ OneTuringSearchReducible g f

/-- `f ≤_T^p g`: polynomial-time Turing reduction between search problems with an unbounded
number of oracle queries. -/
@[expose] def TuringSearchReducible (f g : SearchRel) : Prop :=
  ∃ prog : List Bool → WordQueryComp Unit (Option (List Bool)),
    IsPolyTimeSearchAlg prog ∧
      ∀ g' : List Bool → Option (List Bool), IsRefinement g g' →
        IsRefinement f (evalSearchOracle prog g')

/-- Inline remark after Definition 2.8: `f ≤_{1-T}^p g → f ≤_T^p g`. -/
theorem OneTuringSearchReducible.turingSearchReducible {f g : SearchRel}
    (h : OneTuringSearchReducible f g) : TuringSearchReducible f g :=
  let ⟨prog, hprog, hspec⟩ := h
  ⟨prog, hprog, fun g' hg' => (hspec g' hg').2⟩

/-- Search degree `deg(A) = {A' | A' ≡_{1-T}^p A}` (Section 2.1). -/
@[expose] def searchDegree (A : SearchRel) : Set SearchRel :=
  {A' | OneTuringSearchEquiv A' A}

/-- Degree structure `{deg(A) | A ∈ C}` of a class `C` of search problems. -/
@[expose] def degreeStructure (C : Set SearchRel) : Set (Set SearchRel) :=
  searchDegree '' C

theorem mem_degreeStructure {C : Set SearchRel} {D : Set SearchRel} :
    D ∈ degreeStructure C ↔ ∃ A ∈ C, searchDegree A = D :=
  Iff.rfl

/-- Two classes share a degree structure iff they realize the exact same set of search degrees. -/
@[expose] def SharesDegreeStructure (C D : Set SearchRel) : Prop :=
  degreeStructure C = degreeStructure D

section SearchReductionComposability

private theorem interpret_id_congr_wordQuery {β : Type}
    (answer₁ answer₂ : Unit × List Bool → List Bool)
    (G : Unit × List Bool → WordQueryComp Unit (List Bool))
    (prog : WordQueryComp Unit β)
    (hG : ∀ q ∈ OracleComp.queriesWith answer₁ prog,
      OracleComp.interpret (m := Id) answer₂ (G q) = answer₁ q) :
    OracleComp.interpret (m := Id) answer₂ (OracleComp.interpret G prog) =
        OracleComp.interpret (m := Id) answer₁ prog ∧
      OracleComp.queriesWith answer₂ (OracleComp.interpret G prog) =
        (OracleComp.queriesWith answer₁ prog).flatMap fun q =>
          OracleComp.queriesWith answer₂ (G q) := by
  induction prog using PFunctor.FreeM.induction with
  | pure x => exact ⟨rfl, rfl⟩
  | lift_bind q cont ih =>
    change OracleComp.interpret (m := Id) answer₂
        (OracleComp.interpret G (OracleComp.query q >>= cont)) =
      OracleComp.interpret (m := Id) answer₁ (OracleComp.query q >>= cont) ∧
      OracleComp.queriesWith answer₂
        (OracleComp.interpret G (OracleComp.query q >>= cont)) =
      (OracleComp.queriesWith answer₁ (OracleComp.query q >>= cont)).flatMap _
    rw [OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.interpret_bind,
      OracleComp.queriesWith_bind, OracleComp.queriesWith_query_bind, List.flatMap_cons,
      hG q List.mem_cons_self]
    obtain ⟨heval, hqs⟩ := ih (answer₁ q) fun q' hq' => hG q' (List.mem_cons_of_mem _ hq')
    exact ⟨heval, congrArg (_ ++ ·) hqs⟩

private theorem forall_queriesWith_of_queriesSatisfy {β : Type}
    {p : Unit × List Bool → Prop} (answer : Unit × List Bool → List Bool)
    (prog : WordQueryComp Unit β)
    (h : (OracleComp.interpret ProbOracleComp.query prog).QueriesSatisfy p) :
    ∀ q ∈ OracleComp.queriesWith answer prog, p q := by
  induction prog using PFunctor.FreeM.induction with
  | pure _ => simp
  | lift_bind q cont ih =>
    change (OracleComp.interpret ProbOracleComp.query
      (OracleComp.query q >>= cont)).QueriesSatisfy p at h
    rw [OracleComp.interpret_bind, OracleComp.interpret_query, ProbOracleComp.query] at h
    obtain ⟨hpq, hcont⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp h
    intro q' hq'
    rcases List.mem_cons.mp
      ((OracleComp.queriesWith_query_bind answer q cont) ▸ hq') with rfl | hq'
    · exact hpq
    · exact ih (answer q) (hcont (answer q)) q' hq'

private theorem polyTime_compBound (c₁ d₁ c₂ d₂ : ℕ) :
    ComputableInPolyTime (fun x : List Bool => c₂ * (c₁ * (x.length + 1) ^ d₁ + 1) ^ d₂)
      encBits encUnary := by
  have h1 : ComputableInPolyTime (fun n : ℕ => c₂ * (c₁ * (n + 1) ^ d₁ + 1) ^ d₂)
      encUnary encUnary := by fun_prop
  exact h1.comp (ComputableInPolyTime.encoding_length encBits)

private theorem runWith_pure_interpret_query {β : Type}
    (answer : Unit × List Bool → List Bool) (prog : WordQueryComp Unit β) :
    ProbOracleComp.runWith (fun q () => PMF.pure (answer q, ()))
      (OracleComp.interpret ProbOracleComp.query prog) () =
      PMF.pure (OracleComp.interpret (m := Id) answer prog, ()) := by
  induction prog using PFunctor.FreeM.induction with
  | pure b =>
    rw [OracleComp.interpret_pure, ProbOracleComp.runWith_pure]
    rfl
  | lift_bind q cont ih =>
    change ProbOracleComp.runWith (fun q () => PMF.pure (answer q, ()))
        (OracleComp.interpret ProbOracleComp.query (OracleComp.query q >>= cont)) () =
      PMF.pure (OracleComp.interpret (m := Id) answer (OracleComp.query q >>= cont), ())
    rw [OracleComp.interpret_bind, OracleComp.interpret_query, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query, PMF.pure_bind]
    exact ih (answer q)

private theorem isOraclePPTOn_take_comp
    {prog₂ : List Bool → WordQueryComp Unit (Option (List Bool))}
    (h₂ : IsPolyTimeSearchAlg prog₂) (cap : List Bool → ℕ)
    (hcap : ComputableInPolyTime cap encBits encUnary) :
    Probability.IsOraclePPTOn (encPair encBits (encPair encUnit encBits)) encBits
      (fun p : List Bool × (Unit × List Bool) =>
        (fun y => List.take (cap p.1) (encOption encBits y)) <$>
          OracleComp.interpret ProbOracleComp.query (prog₂ p.2.2)) := by
  have hc : ComputableInPolyTime
      (fun p : (List Bool × (Unit × List Bool)) × Option (List Bool) => cap p.1.1)
      (encPair (encPair encBits (encPair encUnit encBits)) (encOption encBits)) encUnary :=
    hcap.comp ((ComputableInPolyTime.fst encBits (encPair encUnit encBits)).comp
      (ComputableInPolyTime.fst (encPair encBits (encPair encUnit encBits)) (encOption encBits)))
  have he : ComputableInPolyTime
      (fun p : (List Bool × (Unit × List Bool)) × Option (List Bool) => encOption encBits p.2)
      (encPair (encPair encBits (encPair encUnit encBits)) (encOption encBits)) encBits :=
    (ComputableInPolyTime.snd (encPair encBits (encPair encUnit encBits))
      (encOption encBits)).of_enc_eq fun _ => rfl
  have htake : ComputableInPolyTime
      (fun p : (List Bool × (Unit × List Bool)) × Option (List Bool) =>
        List.take (cap p.1.1) (encOption encBits p.2))
      (encPair (encPair encBits (encPair encUnit encBits)) (encOption encBits)) encBits :=
    ComputableInPolyTime.bitsTakeWithInput he hc
  have hprep : ComputableInPolyTime (fun p : List Bool × (Unit × List Bool) => p.2.2)
      (encPair encBits (encPair encUnit encBits)) encBits :=
    (ComputableInPolyTime.snd encUnit encBits).comp
      (ComputableInPolyTime.snd encBits (encPair encUnit encBits))
  have h₂_pre := h₂.preprocess hprep
  have hres := Probability.IsOraclePPTOn.map_with (output := encBits)
    (f := fun (p : List Bool × (Unit × List Bool)) (y : Option (List Bool)) =>
      List.take (cap p.1) (encOption encBits y))
    h₂_pre htake
  exact hres

private theorem composed_alg_isPolyTime
    {prog₁ prog₂ : List Bool → WordQueryComp Unit (Option (List Bool))}
    (h₁ : IsPolyTimeSearchAlg prog₁) (h₂ : IsPolyTimeSearchAlg prog₂) :
    ∃ cap : List Bool → ℕ,
      ComputableInPolyTime cap encBits encUnary ∧
      (∀ (h' : List Bool → Option (List Bool)) (q : List Bool),
        ∀ qx ∈ OracleComp.queriesWith (searchOracleHandler (evalSearchOracle prog₂ h'))
          (prog₁ q),
          (encOption encBits (evalSearchOracle prog₂ h' qx.2)).length ≤ cap q) ∧
      IsPolyTimeSearchAlg (fun x =>
        OracleComp.interpret
          (fun q : Unit × List Bool => (List.take (cap x) ∘ encOption encBits) <$> prog₂ q.2)
          (prog₁ x)) := by
  obtain ⟨c₁, d₁, hqb⟩ := Probability.IsOraclePPTOn.query_bounds h₁
  obtain ⟨c₂, d₂, hlen⟩ := Probability.IsOraclePPTOn.length_le h₂
  let cap : List Bool → ℕ := fun x => c₂ * (c₁ * (x.length + 1) ^ d₁ + 1) ^ d₂
  refine ⟨cap, polyTime_compBound c₁ d₁ c₂ d₂, ?_, ?_⟩
  · intro h' q qx hqx
    have hq_len : qx.2.length ≤ c₁ * (q.length + 1) ^ d₁ :=
      forall_queriesWith_of_queriesSatisfy (searchOracleHandler (evalSearchOracle prog₂ h'))
        (prog₁ q) (hqb q).2 qx hqx
    have hrun : (evalSearchOracle prog₂ h' qx.2, ()) ∈
        (ProbOracleComp.runWith
          (fun p _ => PMF.pure (searchOracleHandler h' p, ()))
          (OracleComp.interpret ProbOracleComp.query (prog₂ qx.2)) ()).support := by
      rw [runWith_pure_interpret_query (searchOracleHandler h') (prog₂ qx.2),
        PMF.mem_support_pure_iff]
      rfl
    have hout_le := hlen qx.2 Unit (fun p _ => PMF.pure (searchOracleHandler h' p, ()))
      () () (evalSearchOracle prog₂ h' qx.2) hrun
    exact hout_le.trans
      (Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_left (Nat.add_le_add_right hq_len 1) d₂))
  · have hhandler := isOraclePPTOn_take_comp h₂ cap (polyTime_compBound c₁ d₁ c₂ d₂)
    have hsub := h₁.interpret_preprocess_open'
      (operationEncoding := encUnit)
      (handler := fun x q =>
        (fun y => List.take (cap x) (encOption encBits y)) <$>
          OracleComp.interpret ProbOracleComp.query (prog₂ q.2))
      (prepare := id) (resources := fun x _ => cap x)
      ComputableInPolyTime.id' hhandler
      ((polyTime_compBound c₁ d₁ c₂ d₂).comp (ComputableInPolyTime.fst encBits encBits))
      fun x _ reply hreply => by
        obtain ⟨_, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hreply
        exact List.length_take_le _ _
    simpa only [IsPolyTimeSearchAlg, id, OracleComp.interpret_interpret,
      OracleComp.interpret_map, ProbOracleComp.interpret_query, Function.comp_def]
      using hsub

end SearchReductionComposability

/-- Composition (`trans`) of one-query metric reductions holds unconditionally. -/
@[trans]
theorem OneTuringSearchReducible.trans {f g h : SearchRel}
    (hfg : OneTuringSearchReducible f g) (hgh : OneTuringSearchReducible g h) :
    OneTuringSearchReducible f h := by
  obtain ⟨prog₁, hp₁, hs₁⟩ := hfg
  obtain ⟨prog₂, hp₂, hs₂⟩ := hgh
  obtain ⟨cap, _, hcap, hp₁₂⟩ := composed_alg_isPolyTime hp₁ hp₂
  let G (x : List Bool) (q : Unit × List Bool) : WordQueryComp Unit (List Bool) :=
    (List.take (cap x) ∘ encOption encBits) <$> prog₂ q.2
  refine ⟨fun x => OracleComp.interpret (G x) (prog₁ x), hp₁₂, fun h' hh' => ?_⟩
  have hg'_ref : IsRefinement g (evalSearchOracle prog₂ h') := (hs₂ h' hh').2
  obtain ⟨hq₁, hf₁⟩ := hs₁ _ hg'_ref
  have hG (x : List Bool) (q : Unit × List Bool)
      (hq : q ∈ OracleComp.queriesWith (searchOracleHandler (evalSearchOracle prog₂ h'))
        (prog₁ x)) :
      OracleComp.interpret (m := Id) (searchOracleHandler h') (G x q) =
        searchOracleHandler (evalSearchOracle prog₂ h') q := by
    simp only [G, OracleComp.interpret_map]
    change List.take (cap x) (encOption encBits (evalSearchOracle prog₂ h' q.2)) = _
    exact List.take_of_length_le (hcap h' x q hq)
  constructor
  · intro x
    have hqs := (interpret_id_congr_wordQuery (searchOracleHandler (evalSearchOracle prog₂ h'))
      (searchOracleHandler h') (G x) (prog₁ x) (hG x)).2
    change (OracleComp.queriesWith (searchOracleHandler h')
      (OracleComp.interpret (G x) (prog₁ x))).length ≤ 1
    rw [hqs, List.length_flatMap]
    have hsub : ∀ q ∈ OracleComp.queriesWith
        (searchOracleHandler (evalSearchOracle prog₂ h')) (prog₁ x),
        (OracleComp.queriesWith (searchOracleHandler h') (G x q)).length ≤ 1 := by
      intro q _
      simpa [G, OracleComp.queriesWith_map, searchOracleQueries] using (hs₂ h' hh').1 q.2
    have hsum_le : ((OracleComp.queriesWith
        (searchOracleHandler (evalSearchOracle prog₂ h')) (prog₁ x)).map
        fun q => (OracleComp.queriesWith (searchOracleHandler h') (G x q)).length).sum ≤
        ((OracleComp.queriesWith
          (searchOracleHandler (evalSearchOracle prog₂ h')) (prog₁ x)).map fun _ => 1).sum :=
      List.sum_le_sum fun q hq => hsub q hq
    simp only [List.map_const', List.sum_replicate, smul_eq_mul, mul_one] at hsum_le
    exact hsum_le.trans (hq₁ x)
  · intro x
    have heval := (interpret_id_congr_wordQuery (searchOracleHandler (evalSearchOracle prog₂ h'))
      (searchOracleHandler h') (G x) (prog₁ x) (hG x)).1
    exact (by simpa [evalSearchOracle, heval] using hf₁ x)

/-- Composition (`trans`) of unbounded-query search Turing reductions holds unconditionally. -/
@[trans]
theorem TuringSearchReducible.trans {f g h : SearchRel}
    (hfg : TuringSearchReducible f g) (hgh : TuringSearchReducible g h) :
    TuringSearchReducible f h := by
  obtain ⟨prog₁, hp₁, hs₁⟩ := hfg
  obtain ⟨prog₂, hp₂, hs₂⟩ := hgh
  obtain ⟨cap, _, hcap, hp₁₂⟩ := composed_alg_isPolyTime hp₁ hp₂
  let G (x : List Bool) (q : Unit × List Bool) : WordQueryComp Unit (List Bool) :=
    (List.take (cap x) ∘ encOption encBits) <$> prog₂ q.2
  refine ⟨fun x => OracleComp.interpret (G x) (prog₁ x), hp₁₂, fun h' hh' x => ?_⟩
  have hg'_ref : IsRefinement g (evalSearchOracle prog₂ h') := hs₂ h' hh'
  have hG (q : Unit × List Bool)
      (hq : q ∈ OracleComp.queriesWith (searchOracleHandler (evalSearchOracle prog₂ h'))
        (prog₁ x)) :
      OracleComp.interpret (m := Id) (searchOracleHandler h') (G x q) =
        searchOracleHandler (evalSearchOracle prog₂ h') q := by
    simp only [G, OracleComp.interpret_map]
    change List.take (cap x) (encOption encBits (evalSearchOracle prog₂ h' q.2)) = _
    exact List.take_of_length_le (hcap h' x q hq)
  have heval := (interpret_id_congr_wordQuery (searchOracleHandler (evalSearchOracle prog₂ h'))
    (searchOracleHandler h') (G x) (prog₁ x) hG).1
  simpa [evalSearchOracle, heval] using hs₁ _ hg'_ref x

@[symm]
theorem OneTuringSearchEquiv.symm {f g : SearchRel} (h : OneTuringSearchEquiv f g) :
    OneTuringSearchEquiv g f :=
  ⟨h.2, h.1⟩

@[trans]
theorem OneTuringSearchEquiv.trans {f g h : SearchRel}
    (h₁ : OneTuringSearchEquiv f g) (h₂ : OneTuringSearchEquiv g h) :
    OneTuringSearchEquiv f h :=
  ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩

/-- Helper constructor for zero-query polynomial-time reductions `f ≤_{1-T}^p g`. -/
theorem OneTuringSearchReducible.of_zeroQuery {f g : SearchRel}
    (solve : List Bool → Option (List Bool))
    (hsolve : ComputableInPolyTime solve encBits (encOption encBits))
    (hcorr : IsRefinement f solve) : OneTuringSearchReducible f g := by
  refine ⟨fun x => pure (solve x), ?_, fun g' _ => ⟨fun x => by
    simp [searchOracleQueries], ?_⟩⟩
  · simp only [IsPolyTimeSearchAlg, OracleComp.interpret_pure]
    exact hsolve.isOraclePPTOn (Operation := Unit)
  · intro x
    exact hcorr x

/-- Helper constructor for deterministic polynomial-time 0-or-1 query reductions `f ≤_{1-T}^p g`. -/
theorem OneTuringSearchReducible.of_zeroOrOneQuery {f g : SearchRel}
    (q : List Bool → Option (List Bool))
    (direct : List Bool → Option (List Bool))
    (post : List Bool × Option (List Bool) → Option (List Bool))
    (cap : List Bool → ℕ)
    (hq : ComputableInPolyTime q encBits (encOption encBits))
    (hdirect : ComputableInPolyTime direct encBits (encOption encBits))
    (hpost : ComputableInPolyTime post (encPair encBits (encOption encBits)) (encOption encBits))
    (hcap : ComputableInPolyTime cap encBits encUnary)
    (hcap_spec : ∀ g' x qx, IsRefinement g g' → q x = some qx →
      (encOption encBits (g' qx)).length ≤ cap x)
    (hcorr : ∀ g', IsRefinement g g' →
      IsRefinement f fun x => match q x with
        | none => direct x
        | some qx => post (x, g' qx)) :
    OneTuringSearchReducible f g := by
  let dec : List Bool → Option (List Bool) :=
    (Decoder.option Decoder.bits).decode
  have hdec : ComputableInPolyTime dec encBits (encOption encBits) :=
    (Decoder.option Decoder.bits).computableInPolyTime
  let prog (x : List Bool) : WordQueryComp Unit (Option (List Bool)) :=
    if (q x).isSome then
      (fun reply => post (x, dec reply)) <$>
        (List.take (cap x) <$> OracleComp.query ((), (q x).getD []))
    else pure (direct x)
  have hcond : ComputableInPolyTime (fun x => (q x).isSome) encBits encBool := by fun_prop
  have hreq : ComputableInPolyTime (fun x => (q x).getD []) encBits encBits := by fun_prop
  have hpost_dec : ComputableInPolyTime (fun p : List Bool × List Bool => post (p.1, dec p.2))
      (encPair encBits encBits) (encOption encBits) :=
    hpost.comp ((ComputableInPolyTime.fst encBits encBits).prod
      (hdec.comp (ComputableInPolyTime.snd encBits encBits)))
  have heq_prog : (fun x => OracleComp.interpret ProbOracleComp.query (prog x)) =
      fun x => if (q x).isSome then
        (fun reply => post (x, dec reply)) <$>
          (List.take (cap x) <$> ProbOracleComp.query ((), (q x).getD []))
      else pure (direct x) := by
    funext x
    dsimp only [prog]
    split_ifs <;> simp [OracleComp.interpret_map, OracleComp.interpret_query,
      OracleComp.interpret_pure]
  have hppt : IsPolyTimeSearchAlg prog := by
    rw [IsPolyTimeSearchAlg, heq_prog]
    refine Probability.IsOraclePPTOn.cond hcond ?_ (hdirect.isOraclePPTOn (Operation := Unit))
    have hq_take := Probability.IsOraclePPTOn.query_take () hreq hcap
    simpa only [Functor.map_map] using
      hq_take.map_with (f := fun x reply => post (x, dec reply)) hpost_dec
  refine ⟨prog, hppt, fun g' hg' => ⟨fun x => ?_, fun x => ?_⟩⟩
  · dsimp only [searchOracleQueries, prog]
    cases hqx : q x with
    | none => simp
    | some qx => simp [OracleComp.queriesWith_map]
  · have heval : evalSearchOracle prog g' x =
        match q x with | none => direct x | some qx => post (x, g' qx) := by
      dsimp only [evalSearchOracle, prog]
      cases hqx : q x with
      | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
          OracleComp.interpret_pure]
        rfl
      | some qx =>
        have hlen := hcap_spec g' x qx hg' hqx
        simp only [Option.isSome_some, Option.getD_some, ↓reduceIte, OracleComp.interpret_map,
          Functor.map_map, OracleComp.interpret_query]
        change post (x, dec (List.take (cap x) (encOption encBits (g' qx)))) = _
        rw [List.take_of_length_le hlen]
        exact congrArg (fun r => post (x, r)) ((Decoder.option Decoder.bits).decode_enc (g' qx))
    rw [heval]
    exact hcorr g' hg' x

/-- Specialization of `of_zeroOrOneQuery` when the target problem `g` is in `FNP`. -/
theorem OneTuringSearchReducible.of_query_in_FNP {f g : SearchRel}
    (hg : g ∈ FNPClass)
    (q : List Bool → Option (List Bool))
    (direct : List Bool → Option (List Bool))
    (post : List Bool × Option (List Bool) → Option (List Bool))
    (hq : ComputableInPolyTime q encBits (encOption encBits))
    (hdirect : ComputableInPolyTime direct encBits (encOption encBits))
    (hpost : ComputableInPolyTime post (encPair encBits (encOption encBits)) (encOption encBits))
    (hcorr : ∀ g', IsRefinement g g' →
      IsRefinement f fun x => match q x with
        | none => direct x
        | some qx => post (x, g' qx)) :
    OneTuringSearchReducible f g := by
  obtain ⟨⟨p, hp⟩, _⟩ := mem_FNP.mp hg
  let cap (x : List Bool) : ℕ := p.eval ((q x).getD []).length + 1
  have hcap : ComputableInPolyTime cap encBits encUnary := by
    have hget : ComputableInPolyTime (fun x => (q x).getD []) encBits encBits := by fun_prop
    have hlen := ComputableInPolyTime.length_bits.comp hget
    have heval := (ComputableInPolyTime.unary_eval p).comp hlen
    exact ComputableInPolyTime.unary_add.comp (heval.prod (ComputableInPolyTime.const 1))
  refine OneTuringSearchReducible.of_zeroOrOneQuery q direct post cap hq hdirect hpost hcap ?_ hcorr
  intro g' x qx hg' hqx
  cases hgy : g' qx with
  | none => simp [cap]
  | some y =>
    have hy := hp qx y (hg'.rel hgy)
    simp only [encBits_apply] at hy
    simp only [encOption_some, List.length_cons, encBits_apply, cap, hqx, Option.getD_some]
    omega

/-- Reflexivity of `≤_{1-T}^p` on `FNP` search problems. -/
theorem OneTuringSearchReducible.refl_of_mem_FNP {f : SearchRel} (hf : f ∈ FNPClass) :
    OneTuringSearchReducible f f :=
  OneTuringSearchReducible.of_query_in_FNP hf some (fun _ => none) Prod.snd
    (ComputableInPolyTime.optionSome encBits) (ComputableInPolyTime.const none)
    (ComputableInPolyTime.snd encBits (encOption encBits)) fun _ hg' => hg'

/-- Reflexivity of `≡_{1-T}^p` on `FNP` search problems. -/
theorem OneTuringSearchEquiv.refl_of_mem_FNP {f : SearchRel} (hf : f ∈ FNPClass) :
    OneTuringSearchEquiv f f :=
  ⟨OneTuringSearchReducible.refl_of_mem_FNP hf, OneTuringSearchReducible.refl_of_mem_FNP hf⟩

/-! ### Definition 2.9: Additional-solution search problems `f_[n]` and `f_[n]t` -/

/-- Canonical list encoding `⟨x, y₁, ..., yₙ⟩` using framed pairs and framed lists. -/
@[expose] def tupleEncode (x : List Bool) (ys : List (List Bool)) : List Bool :=
  encPair encBits (encList encBits) (x, ys)

theorem tupleEncode_eq (x : List Bool) (ys : List (List Bool)) :
    tupleEncode x ys = encPair encBits (encList encBits) (x, ys) := rfl

/-- Strict polynomial-time partial decoder for `tupleEncode`. -/
private def tuplePartialDecoder : PartialDecoder (encPair encBits (encList encBits)) :=
  PartialDecoder.pair (PartialDecoder.ofDecoder Decoder.bits)
    (PartialDecoder.list (PartialDecoder.ofDecoder Decoder.bits))

/-- Strict polynomial-time partial decoder `tupleDecode` for `tupleEncode x ys`. -/
def tupleDecode (u : List Bool) : Option (List Bool × List (List Bool)) :=
  tuplePartialDecoder.decode u

theorem tupleEncode_injective : Function.Injective (fun p : List Bool × List (List Bool) =>
    tupleEncode p.1 p.2) :=
  (encPair encBits (encList encBits)).injective

theorem computableInPolyTime_tupleEncode :
    ComputableInPolyTime (fun p : List Bool × List (List Bool) => tupleEncode p.1 p.2)
      (encPair encBits (encList encBits)) encBits :=
  ComputableInPolyTime.of_eq fun _ => rfl

theorem computableInPolyTime_tupleDecode :
    ComputableInPolyTime tupleDecode encBits (encOption (encPair encBits (encList encBits))) :=
  tuplePartialDecoder.computable

theorem tupleDecode_eq_some_iff (u : List Bool) (pxy : List Bool × List (List Bool)) :
    tupleDecode u = some pxy ↔ tupleEncode pxy.1 pxy.2 = u :=
  tuplePartialDecoder.decode_eq_some_iff u pxy

theorem tupleDecode_eq_none_iff (u : List Bool) :
    tupleDecode u = none ↔ ¬ ∃ x ys, tupleEncode x ys = u := by
  rw [tupleDecode, tuplePartialDecoder.decode_eq_none_iff u]
  simp only [tupleEncode, Prod.exists]

/-- Checking whether `ys` has pairwise distinct elements. -/
private def nodupBool (ys : List (List Bool)) : Bool :=
  ys.all fun y => decide (ys.count y = 1)

private theorem nodupBool_eq_true_iff (ys : List (List Bool)) : nodupBool ys = true ↔ ys.Nodup := by
  simp only [nodupBool, List.all_eq_true, decide_eq_true_eq]
  rw [List.nodup_iff_count_le_one]
  constructor
  · intro h y
    by_cases hy : y ∈ ys
    · exact (h y hy).le
    · simp [List.count_eq_zero.mpr hy]
  · intro h y hy
    have hle := h y
    have hpos := List.count_pos_iff.mpr hy
    omega

private theorem computableInPolyTime_tuplePartialDecoder :
    ComputableInPolyTime tuplePartialDecoder.decode encBits
      (encOption (encPair encBits (encList encBits))) :=
  tuplePartialDecoder.computable

private theorem computableInPolyTime_nodupBool :
    ComputableInPolyTime nodupBool (encList encBits) encBool := by
  unfold nodupBool
  refine ComputableInPolyTime.allWith
    (htest := (ComputableInPolyTime.countWithInput
      (ComputableInPolyTime.fst (encList encBits) encBits)
      (ComputableInPolyTime.snd (encList encBits) encBits)).decide_eq'
      (ComputableInPolyTime.const 1))
    (ComputableInPolyTime.id') (ComputableInPolyTime.id')

/-- `f_[n]`: finding an `(n+1)`-th distinct solution when given an instance `x` and `n` distinct
valid solutions (Definition 2.9). Invalid encodings and tuples without `n` distinct valid
solutions have no outputs. -/
@[expose] def additionalSolution (n : ℕ) (f : SearchRel) : SearchRel :=
  fun u yNext =>
    ∃ x ys, u = tupleEncode x ys ∧ ys.length = n ∧ ys.Nodup ∧ yNext ∉ ys ∧
      (∀ y ∈ ys, f x y) ∧ f x yNext

theorem additionalSolution_iff (n : ℕ) (f : SearchRel) (u yNext : List Bool) :
    additionalSolution n f u yNext ↔
      ∃ x ys, u = tupleEncode x ys ∧ ys.length = n ∧ ys.Nodup ∧ yNext ∉ ys ∧
        (∀ y ∈ ys, f x y) ∧ f x yNext :=
  Iff.rfl

/-- `f_[n]t`: totalized additional-solution problem providing `[]` as a unique fallback output on
invalid inputs or tuples without `n` distinct valid solutions (Definition 2.9). -/
@[expose] def totalAdditionalSolution (n : ℕ) (f : SearchRel) : SearchRel :=
  fun u yNext =>
    additionalSolution n f u yNext ∨
      ((∃ x ys, u = tupleEncode x ys ∧ ys.length = n ∧
        ¬ (ys.Nodup ∧ ∀ y ∈ ys, f x y)) ∧ yNext = []) ∨
      ((¬ ∃ x ys, u = tupleEncode x ys ∧ ys.length = n) ∧ yNext = [])

/-- `f_[n]` is in `FNP` whenever `f ∈ FNP` (inline proposition following Definition 2.9). -/
theorem additionalSolution_mem_FNP (n : ℕ) {f : SearchRel} (hf : f ∈ FNPClass) :
    additionalSolution n f ∈ FNPClass := by
  obtain ⟨⟨p, hp⟩, V, hV, hRV⟩ := mem_FNP.mp hf
  let checkValid (x : List Bool) (ys : List (List Bool)) : Bool :=
    decide (ys.length = n) && nodupBool ys && ys.all (fun y => V (x, y))
  have hcheckValid : ComputableInPolyTime (fun q : List Bool × List (List Bool) =>
      checkValid q.1 q.2) (encPair encBits (encList encBits)) encBool := by
    have hlen : ComputableInPolyTime (fun q : List Bool × List (List Bool) =>
        decide (q.2.length = n)) (encPair encBits (encList encBits)) encBool :=
      (ComputableInPolyTime.length_list encBits |>.comp
        (ComputableInPolyTime.snd encBits (encList encBits))).decide_eq'
        (ComputableInPolyTime.const n)
    have hnodup : ComputableInPolyTime (fun q : List Bool × List (List Bool) => nodupBool q.2)
        (encPair encBits (encList encBits)) encBool :=
      computableInPolyTime_nodupBool.comp (ComputableInPolyTime.snd encBits (encList encBits))
    have hall : ComputableInPolyTime (fun q : List Bool × List (List Bool) =>
        q.2.all (fun y => V (q.1, y))) (encPair encBits (encList encBits)) encBool :=
      ComputableInPolyTime.allWith hV (ComputableInPolyTime.fst encBits (encList encBits))
        (ComputableInPolyTime.snd encBits (encList encBits))
    exact (hlen.bool_and' hnodup).bool_and' hall
  let checkPair (u yNext : List Bool) : Bool :=
    (tuplePartialDecoder.decode u).elim false fun pxy =>
      checkValid pxy.1 pxy.2 && !(pxy.2.any (fun y => y == yNext)) && V (pxy.1, yNext)
  have hcheckPair : ComputableInPolyTime (fun w : List Bool × List Bool => checkPair w.1 w.2)
      (encPair encBits encBits) encBool := by
    have hdec := computableInPolyTime_tuplePartialDecoder.comp
      (ComputableInPolyTime.fst encBits encBits)
    refine hdec.optionElimWithInput (ComputableInPolyTime.const false) ?_
    have hxy := ComputableInPolyTime.snd (encPair encBits encBits)
      (encPair encBits (encList encBits))
    have hyNext : ComputableInPolyTime
        (fun q : (List Bool × List Bool) × List Bool × List (List Bool) => q.1.2)
        (encPair (encPair encBits encBits) (encPair encBits (encList encBits))) encBits :=
      (ComputableInPolyTime.snd encBits encBits).comp (ComputableInPolyTime.fst _ _)
    have hcv := hcheckValid.comp hxy
    have hcontains : ComputableInPolyTime
        (fun q : (List Bool × List Bool) × List Bool × List (List Bool) =>
          !(q.2.2.any (fun y => y == q.1.2)))
        (encPair (encPair encBits encBits) (encPair encBits (encList encBits))) encBool := by
      have hys := (ComputableInPolyTime.snd encBits (encList encBits)).comp hxy
      have hany : ComputableInPolyTime
          (fun q : (List Bool × List Bool) × List Bool × List (List Bool) =>
            q.2.2.any (fun y => y == q.1.2))
          (encPair (encPair encBits encBits) (encPair encBits (encList encBits))) encBool :=
        ComputableInPolyTime.anyWithInput hys
          ((ComputableInPolyTime.snd _ encBits).beq
            (hyNext.comp (ComputableInPolyTime.fst _ _)))
      exact ComputableInPolyTime.bool_not.comp hany
    have hvy :=
      hV.comp ((ComputableInPolyTime.fst encBits (encList encBits) |>.comp hxy).prod hyNext)
    exact (hcv.bool_and' hcontains).bool_and' hvy
  refine mem_FNP.mpr ⟨⟨p, fun u yNext h => ?_⟩,
    fun w => checkPair w.1 w.2, hcheckPair, fun u yNext => ?_⟩
  · rcases h with ⟨x, ys, rfl, _, _, _, _, hfy⟩
    have hlen_x : x.length ≤ (tupleEncode x ys).length :=
      length_le_encPair_left encBits (encList encBits) (x, ys)
    exact (hp x yNext hfy).trans (Polynomial.eval_mono p hlen_x)
  · simp only [additionalSolution, checkPair]
    cases hd : tuplePartialDecoder.decode u with
    | none =>
      have hnone := (tuplePartialDecoder.decode_eq_none_iff u).mp hd
      simp only [Option.elim_none, Bool.false_eq_true]
      exact ⟨fun ⟨x, ys, hu, _⟩ => (hnone ⟨(x, ys), hu.symm⟩).elim, False.elim⟩
    | some pxy =>
      have hpxy : tupleEncode pxy.1 pxy.2 = u :=
        (tuplePartialDecoder.decode_eq_some_iff u pxy).mp hd
      simp only [Option.elim_some, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_true_eq, nodupBool_eq_true_iff, List.all_eq_true, List.any_eq_false,
        beq_iff_eq, checkValid]
      constructor
      · rintro ⟨x, ys, hu, hlen, hnodup, hnot, hall, hfy⟩
        have heq := (encPair encBits (encList encBits)).injective (hpxy.trans hu)
        rcases Prod.mk.inj heq with ⟨hx, hys⟩
        rw [hx, hys]
        exact ⟨⟨⟨⟨hlen, hnodup⟩, fun y hy => (hRV _ _).mp (hall y hy)⟩,
          fun y hy heq' => hnot (heq' ▸ hy)⟩, (hRV _ _).mp hfy⟩
      · rintro ⟨⟨⟨⟨hlen, hnodup⟩, hall⟩, hnot⟩, hv⟩
        exact ⟨pxy.1, pxy.2, hpxy.symm, hlen, hnodup, fun hy => hnot yNext hy rfl,
          fun y hy => (hRV _ _).mpr (hall y hy), (hRV _ _).mpr hv⟩

/-- `f_[n]t` is in `FNP` whenever `f ∈ FNP` (inline proposition following Definition 2.9). -/
theorem totalAdditionalSolution_mem_FNP (n : ℕ) {f : SearchRel} (hf : f ∈ FNPClass) :
    totalAdditionalSolution n f ∈ FNPClass := by
  obtain ⟨⟨p, hp⟩, V, hV, hRV⟩ := mem_FNP.mp hf
  obtain ⟨_, Vadd, hVadd, hRVadd⟩ := mem_FNP.mp (additionalSolution_mem_FNP n hf)
  let isProperTuple (u : List Bool) : Option (List Bool × List (List Bool)) :=
    (tuplePartialDecoder.decode u).elim none fun pxy =>
      if pxy.2.length = n then some pxy else none
  have hisProper : ComputableInPolyTime isProperTuple encBits
      (encOption (encPair encBits (encList encBits))) := by
    refine (computableInPolyTime_tuplePartialDecoder).optionElimWithInput
      (ComputableInPolyTime.const none) ?_
    have hlen := (ComputableInPolyTime.length_list encBits |>.comp
      (ComputableInPolyTime.snd encBits (encList encBits) |>.comp
        (ComputableInPolyTime.snd encBits _))).decide_eq' (ComputableInPolyTime.const n)
    exact ComputableInPolyTime.ite_decide hlen
      ((ComputableInPolyTime.optionSome (encPair encBits (encList encBits))).comp
        (ComputableInPolyTime.snd encBits _))
      (ComputableInPolyTime.const none)
  let validTupleBool (pxy : List Bool × List (List Bool)) : Bool :=
    nodupBool pxy.2 && pxy.2.all (fun y => V (pxy.1, y))
  have hvalidTupleBool : ComputableInPolyTime validTupleBool
      (encPair encBits (encList encBits)) encBool := by
    have hnodup := computableInPolyTime_nodupBool.comp
      (ComputableInPolyTime.snd encBits (encList encBits))
    have hall := ComputableInPolyTime.allWith hV
      (ComputableInPolyTime.fst encBits (encList encBits))
      (ComputableInPolyTime.snd encBits (encList encBits))
    exact hnodup.bool_and' hall
  let checkTotal (u yNext : List Bool) : Bool :=
    Vadd (u, yNext) ||
      (decide (yNext = []) &&
        (isProperTuple u).elim true fun pxy => !validTupleBool pxy)
  have hcheckTotal : ComputableInPolyTime (fun w : List Bool × List Bool => checkTotal w.1 w.2)
      (encPair encBits encBits) encBool := by
    have h1 := hVadd
    have h2 : ComputableInPolyTime (fun w : List Bool × List Bool => decide (w.2 = []))
        (encPair encBits encBits) encBool :=
      (ComputableInPolyTime.snd encBits encBits).decide_eq' (ComputableInPolyTime.const [])
    have h3 : ComputableInPolyTime (fun w : List Bool × List Bool =>
        (isProperTuple w.1).elim true fun pxy => !validTupleBool pxy)
        (encPair encBits encBits) encBool :=
      (hisProper.comp (ComputableInPolyTime.fst encBits encBits)).optionElimWithInput
        (ComputableInPolyTime.const true)
        (ComputableInPolyTime.bool_not.comp
          (hvalidTupleBool.comp (ComputableInPolyTime.snd (encPair encBits encBits) _)))
    exact h1.bool_or' (h2.bool_and' h3)
  refine mem_FNP.mpr ⟨⟨p, fun u yNext h => ?_⟩,
    fun w => checkTotal w.1 w.2, hcheckTotal, fun u yNext => ?_⟩
  · rcases h with hadd | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · rcases hadd with ⟨x, ys, rfl, _, _, _, _, hfy⟩
      exact (hp x yNext hfy).trans
        (Polynomial.eval_mono p (length_le_encPair_left encBits (encList encBits) (x, ys)))
    · simp
    · simp
  · have hproper_some : ∀ pxy, isProperTuple u = some pxy ↔
        u = tupleEncode pxy.1 pxy.2 ∧ pxy.2.length = n := by
      intro pxy
      simp only [isProperTuple]
      cases hd : tuplePartialDecoder.decode u with
      | none =>
        have hnone := (tuplePartialDecoder.decode_eq_none_iff u).mp hd
        simp only [Option.elim_none]
        exact ⟨by rintro ⟨⟩, fun ⟨hu, _⟩ => (hnone ⟨pxy, hu.symm⟩).elim⟩
      | some q =>
        have hq : tupleEncode q.1 q.2 = u := (tuplePartialDecoder.decode_eq_some_iff u q).mp hd
        simp only [Option.elim_some]
        split_ifs with hlen
        · simp only [Option.some.injEq]
          constructor
          · rintro rfl; exact ⟨hq.symm, hlen⟩
          · rintro ⟨hu, _⟩
            exact (encPair encBits (encList encBits)).injective (hq.trans hu)
        · constructor
          · rintro ⟨⟩
          · rintro ⟨hu, hqlen⟩
            have heq := (encPair encBits (encList encBits)).injective (hq.trans hu)
            exact (hlen ((congrArg (fun z : List Bool × List (List Bool) => z.2.length) heq).trans
              hqlen)).elim
    have hproper_none : isProperTuple u = none ↔
        ¬ ∃ x ys, u = tupleEncode x ys ∧ ys.length = n := by
      rw [Option.eq_none_iff_forall_not_mem]
      simp only [Option.mem_def, hproper_some, not_exists, Prod.forall]
    have hvalid_eq : ∀ pxy : List Bool × List (List Bool), validTupleBool pxy = true ↔
        pxy.2.Nodup ∧ ∀ y ∈ pxy.2, f pxy.1 y := by
      intro pxy
      simp only [validTupleBool, Bool.and_eq_true, nodupBool_eq_true_iff, List.all_eq_true,
        hRV]
    simp only [totalAdditionalSolution, checkTotal, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, hRVadd]
    cases hp : isProperTuple u with
    | none =>
      have hnone := hproper_none.mp hp
      simp only [Option.elim_none, and_true]
      constructor
      · rintro (hadd | ⟨⟨x, ys, hu, hlen, _⟩, _⟩ | ⟨_, hnil⟩)
        · exact Or.inl hadd
        · exact (hnone ⟨x, ys, hu, hlen⟩).elim
        · exact Or.inr hnil
      · rintro (hadd | hnil)
        · exact Or.inl hadd
        · exact Or.inr (Or.inr ⟨hnone, hnil⟩)
    | some pxy =>
      obtain ⟨hu, hlen⟩ := (hproper_some pxy).mp hp
      simp only [Option.elim_some, Bool.not_eq_true']
      constructor
      · rintro (hadd | ⟨⟨x, ys, hu', hlen', hbad⟩, hy⟩ | ⟨hnone, _⟩)
        · exact Or.inl hadd
        · refine Or.inr ⟨hy, ?_⟩
          have hpxy_eq : pxy = (x, ys) :=
            (encPair encBits (encList encBits)).injective (hu.symm.trans hu')
          subst hpxy_eq
          by_cases hv : validTupleBool (x, ys) = true
          · exact False.elim (hbad ((hvalid_eq (x, ys)).mp hv))
          · exact Bool.eq_false_iff.mpr hv
        · exact (hnone ⟨pxy.1, pxy.2, hu, hlen⟩).elim
      · rintro (hadd | ⟨hy, hbad⟩)
        · exact Or.inl hadd
        · refine Or.inr (Or.inl ⟨⟨pxy.1, pxy.2, hu, hlen, ?_⟩, hy⟩)
          intro hv
          exact (Bool.eq_false_iff.mp hbad) ((hvalid_eq pxy).mpr hv)

/-- `f_[n]t` is in `TFNP` when `f ∈ FNP` and every `n` distinct solutions admit an `(n+1)`-th
distinct solution (inline proposition following Definition 2.9). -/
theorem totalAdditionalSolution_mem_TFNP (n : ℕ) {f : SearchRel} (hf : f ∈ FNPClass)
    (hext : ∀ x (ys : List (List Bool)), ys.length = n → ys.Nodup → (∀ y ∈ ys, f x y) →
      ∃ yNext, yNext ∉ ys ∧ f x yNext) :
    totalAdditionalSolution n f ∈ TFNPClass := by
  refine mem_TFNP.mpr ⟨totalAdditionalSolution_mem_FNP n hf, fun u => ?_⟩
  by_cases hprop : ∃ x ys, u = tupleEncode x ys ∧ ys.length = n
  · rcases hprop with ⟨x, ys, hu, hlen⟩
    by_cases hv : ys.Nodup ∧ ∀ y ∈ ys, f x y
    · obtain ⟨yNext, hnot, hfy⟩ := hext x ys hlen hv.1 hv.2
      exact ⟨yNext, Or.inl ⟨x, ys, hu, hlen, hv.1, hnot, hv.2, hfy⟩⟩
    · exact ⟨[], Or.inr (Or.inl ⟨⟨x, ys, hu, hlen, hv⟩, rfl⟩)⟩
  · exact ⟨[], Or.inr (Or.inr ⟨hprop, rfl⟩)⟩

end Papers.lipics_mfcs_2025_43
