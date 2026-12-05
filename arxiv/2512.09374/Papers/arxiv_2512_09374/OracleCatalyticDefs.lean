module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind, Srijan Chakraborty, Samir Datta,
   "Derandomizing Isolation In Catalytic Logspace", arXiv:2512.09374,
   https://arxiv.org/abs/2512.09374. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_09374.OneWayInPlace
public import Papers.arxiv_2512_09374.CatalyticSearch
public import CslibFrontier.Computability.Complexity.Classes.ZPP
public import CslibFrontier.Computability.Complexity.Classes.Oracle.BoundedQuery
public import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin
public import CslibFrontier.Computability.Complexity.Problems.SAT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Simps.Basic

/-!
# Definitions for Catalytic Logspace with Oracle Access

This module defines the relativized randomized and non-adaptive catalytic logspace complexity
classes studied in `oracle.tex`:

* `ZPPWithOracle`, `ZPPWithOracleQueries`, `ZPPWithNP`, `ZPPWithNP1`, `ZPPWithNPLog`:
  zero-error probabilistic polynomial time relative to an oracle language `A`, with optional
  query-count bounds (`oracle.tex:3-4`, `229-235`, `285-299`).
* `coMA`: complements of problems in `Cslib.Complexity.MA` (`oracle.tex:297`).
* `InPlaceFLStep`, `NonAdaptiveRound`, `NonAdaptiveStrongRound`, `CatalyticNonAdaptiveMachine`,
  `CLNonAdaptiveRoundsFun`, `CLNonAdaptiveRounds`, `CLNonAdaptiveRoundsSearch`,
  `CLNonAdaptiveRoundsNP`, `CLNonAdaptiveRoundsStrong`: the `k`-round non-adaptive oracle
  catalytic logspace model `CL^A_{k-round}` (`def:or`, `oracle.tex:90-186`) using `FL` query
  generation and `1way-inplaceFL` (`OneWayInPlaceTM`) answer processing, together with the
  stronger `inplaceFL` variant of Remark 1 (`oracle.tex:223-227`).
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM Cslib Cslib.Complexity Cslib.Probability

/-! ### 1. Relativized `ZPP`, Bounded-Query `ZPP`, and `coMA` -/

section RelativizedZPP

/-- Problems decided with zero error in polynomial time relative to oracle language `A`
(`ZPP^A`, `oracle.tex:3-4`, `285-286`). -/
@[expose] def ZPPWithOracle (A : Set (List Bool)) {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  {L | ∃ (p : Polynomial ℕ) (V : α × List Bool → Option Bool),
    ComputableInPolyTimeWithOracle A V (encPair enc encBits) (encOption encBool) ∧
    DecidesWithZeroError enc p V L}

/-- Problems decided with zero error in polynomial time relative to oracle language `A` while
making at most `r (enc a).length` oracle requests on every `(a, w)` with `|w| = p(|a|)`
(`ZPP^{A[r(n)]}`, `oracle.tex:229-235`, `298`). -/
@[expose] def ZPPWithOracleQueries (A : Set (List Bool)) (r : ℕ → ℕ) {α : Type}
    (enc : α ↪ List Bool) : Set (Set α) :=
  {L | ∃ (p : Polynomial ℕ) (V : α × List Bool → Option Bool)
    (prog : α × List Bool → WordQueryComp Unit (Option Bool)),
    IsOraclePPTOn (encPair enc encBits) (encOption encBool)
      (fun x => OracleComp.interpret ProbOracleComp.query (prog x)) ∧
    (∀ x, OracleComp.interpret (m := Id) (languageOracle A) (prog x) = V x) ∧
    (∀ a (w : Fin (p.eval (enc a).length) → Bool),
      (OracleComp.queriesWith (languageOracle A) (prog (a, List.ofFn w))).length ≤
        r (enc a).length) ∧
    DecidesWithZeroError enc p V L}

/-- High-probability zero-error acceptance (`Pr[V(a, r) ≠ none] ≥ 2/3`), matching `oracle.tex:312`
("with high probability, M answers x ∈ L (Yes) or x ∉ L (No) correctly, and with negligible
probability outputs 'Do Not Know'") and the standard Cai–Chakaravarthy bounded-query `ZPP^{NP[1]}`
hypothesis (`2/3` is strictly weaker than `1 - negl(n)` and suffices for
`ZPP^{NP[1]} ⊆ CL^{NP}_2`). -/
@[expose] def DecidesWithZeroErrorTwoThirds {α : Type} (enc : α ↪ List Bool) (p : Polynomial ℕ)
    (V : α × List Bool → Option Bool) (A : Set α) : Prop :=
  ∀ a,
    (∀ r : Fin (p.eval (enc a).length) → Bool, ∀ b : Bool,
      V (a, List.ofFn r) = some b → (b = true ↔ a ∈ A)) ∧
    2 * 2 ^ p.eval (enc a).length ≤
      3 * acceptCount (fun x => (V x).isSome) a (p.eval (enc a).length)

theorem DecidesWithZeroErrorTwoThirds.decidesWithZeroError {α : Type} {enc : α ↪ List Bool}
    {p : Polynomial ℕ} {V : α × List Bool → Option Bool} {A : Set α}
    (h : DecidesWithZeroErrorTwoThirds enc p V A) : DecidesWithZeroError enc p V A :=
  fun a => ⟨(h a).1, by have := (h a).2; omega⟩

/-- Problems decided with zero error and halting probability `≥ 2/3` in polynomial time relative
to oracle language `A` with at most `r (enc a).length` oracle requests (`oracle.tex:312`). -/
@[expose] def ZPPWithOracleQueriesTwoThirds (A : Set (List Bool)) (r : ℕ → ℕ) {α : Type}
    (enc : α ↪ List Bool) : Set (Set α) :=
  {L | ∃ (p : Polynomial ℕ) (V : α × List Bool → Option Bool)
    (prog : α × List Bool → WordQueryComp Unit (Option Bool)),
    IsOraclePPTOn (encPair enc encBits) (encOption encBool)
      (fun x => OracleComp.interpret ProbOracleComp.query (prog x)) ∧
    (∀ x, OracleComp.interpret (m := Id) (languageOracle A) (prog x) = V x) ∧
    (∀ a (w : Fin (p.eval (enc a).length) → Bool),
      (OracleComp.queriesWith (languageOracle A) (prog (a, List.ofFn w))).length ≤
        r (enc a).length) ∧
    DecidesWithZeroErrorTwoThirds enc p V L}

/-- `ZPP^{NP}`: `⋃ A ∈ NP, ZPP^A` (`oracle.tex:285-286`). -/
@[expose] def ZPPWithNP {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  ⋃ A ∈ NP encBits, ZPPWithOracle A enc

/-- `ZPP^{NP[1]}` (`oracle.tex:298, 312`): `⋃ A ∈ NP, ZPP^{A[1]}` with zero-error halting
probability at least `2/3` (matching `oracle.tex:312`'s high-probability requirement). -/
@[expose] def ZPPWithNP1 {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  ⋃ A ∈ NP encBits, ZPPWithOracleQueriesTwoThirds A (fun _ => 1) enc

/-- `ZPP^{NP[O(k · log n)]}` (`oracle.tex:229-235`). -/
@[expose] def ZPPWithNPLog (k : ℕ) {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  ⋃ A ∈ NP encBits, ⋃ c : ℕ,
    ZPPWithOracleQueries A (fun n => c * (k * (Nat.log 2 n + 1)) + c) enc

/-- `coMA`: complements of languages in `Cslib.Complexity.MA` (`oracle.tex:297`). -/
@[expose] def coMA {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  {L | Lᶜ ∈ MA enc}

theorem mem_ZPPWithOracle {A : Set (List Bool)} {α : Type} {enc : α ↪ List Bool} {L : Set α} :
    L ∈ ZPPWithOracle A enc ↔ ∃ (p : Polynomial ℕ) (V : α × List Bool → Option Bool),
      ComputableInPolyTimeWithOracle A V (encPair enc encBits) (encOption encBool) ∧
      DecidesWithZeroError enc p V L :=
  Iff.rfl

theorem mem_ZPPWithNP {α : Type} {enc : α ↪ List Bool} {L : Set α} :
    L ∈ ZPPWithNP enc ↔ ∃ A ∈ NP encBits, L ∈ ZPPWithOracle A enc := by
  simp only [ZPPWithNP, Set.mem_iUnion, exists_prop]

theorem mem_ZPPWithNP1 {α : Type} {enc : α ↪ List Bool} {L : Set α} :
    L ∈ ZPPWithNP1 enc ↔
      ∃ A ∈ NP encBits, L ∈ ZPPWithOracleQueriesTwoThirds A (fun _ => 1) enc := by
  simp only [ZPPWithNP1, Set.mem_iUnion, exists_prop]

theorem ZPPWithNP1_subset_ZPPWithNP {α : Type} (enc : α ↪ List Bool) :
    ZPPWithNP1 enc ⊆ ZPPWithNP enc := by
  rintro L hL
  obtain ⟨A, hA, p, V, prog, hppt, hval, _, hdec⟩ := mem_ZPPWithNP1.mp hL
  exact mem_ZPPWithNP.mpr ⟨A, hA, p, V, ⟨prog, hppt, hval⟩, hdec.decidesWithZeroError⟩

theorem mem_ZPPWithNPLog {k : ℕ} {α : Type} {enc : α ↪ List Bool} {L : Set α} :
    L ∈ ZPPWithNPLog k enc ↔ ∃ A ∈ NP encBits, ∃ c : ℕ,
      L ∈ ZPPWithOracleQueries A (fun n => c * (k * (Nat.log 2 n + 1)) + c) enc := by
  simp only [ZPPWithNPLog, Set.mem_iUnion, exists_prop]

theorem ZPP_subset_ZPPWithOracle (A : Set (List Bool)) {α : Type} (enc : α ↪ List Bool) :
    ZPP enc ⊆ ZPPWithOracle A enc :=
  fun _ ⟨p, V, hV, hdec⟩ => ⟨p, V, hV.computableInPolyTimeWithOracle A, hdec⟩

theorem ZPPWithOracleQueries_subset_ZPPWithOracle {A : Set (List Bool)} {r : ℕ → ℕ}
    {α : Type} {enc : α ↪ List Bool} :
    ZPPWithOracleQueries A r enc ⊆ ZPPWithOracle A enc :=
  fun _ ⟨p, V, prog, hppt, hval, _, hdec⟩ => ⟨p, V, ⟨prog, hppt, hval⟩, hdec⟩

theorem ZPPWithOracleQueries_mono {A : Set (List Bool)} {r₁ r₂ : ℕ → ℕ}
    {α : Type} {enc : α ↪ List Bool} (hr : ∀ n, r₁ n ≤ r₂ n) :
    ZPPWithOracleQueries A r₁ enc ⊆ ZPPWithOracleQueries A r₂ enc :=
  fun _ ⟨p, V, prog, hppt, hval, hq, hdec⟩ =>
    ⟨p, V, prog, hppt, hval, fun a w => (hq a w).trans (hr _), hdec⟩

theorem compl_mem_ZPPWithOracle {A : Set (List Bool)} {α : Type} {enc : α ↪ List Bool}
    {L : Set α} (hL : L ∈ ZPPWithOracle A enc) : Lᶜ ∈ ZPPWithOracle A enc := by
  obtain ⟨p, V, ⟨prog, hppt, hval⟩, hdec⟩ := hL
  have hnot : ComputableInPolyTime (fun o : Option Bool => o.map Bool.not)
      (encOption encBool) (encOption encBool) := by fun_prop
  refine ⟨p, fun x => (V x).map Bool.not, ⟨fun x => (Option.map Bool.not) <$> prog x, ?_, ?_⟩,
    hdec.compl⟩
  · simpa only [OracleComp.interpret_map] using hppt.map hnot
  · intro x; rw [OracleComp.interpret_map, hval x]; rfl

theorem compl_mem_ZPPWithOracleQueries {A : Set (List Bool)} {r : ℕ → ℕ} {α : Type}
    {enc : α ↪ List Bool} {L : Set α} (hL : L ∈ ZPPWithOracleQueries A r enc) :
    Lᶜ ∈ ZPPWithOracleQueries A r enc := by
  obtain ⟨p, V, prog, hppt, hval, hq, hdec⟩ := hL
  have hnot : ComputableInPolyTime (fun o : Option Bool => o.map Bool.not)
      (encOption encBool) (encOption encBool) := by fun_prop
  refine ⟨p, fun x => (V x).map Bool.not, fun x => (Option.map Bool.not) <$> prog x, ?_, ?_, ?_,
    hdec.compl⟩
  · simpa only [OracleComp.interpret_map] using hppt.map hnot
  · intro x; rw [OracleComp.interpret_map, hval x]; rfl
  · intro a w; rw [OracleComp.queriesWith_map]; exact hq a w

theorem PWithOracle_subset_ZPPWithOracle (A : Set (List Bool)) {α : Type} (enc : α ↪ List Bool) :
    PWithOracle A enc ⊆ ZPPWithOracle A enc := by
  rintro L ⟨f, ⟨prog, hppt, hval⟩, hf⟩
  have hsome : ComputableInPolyTime (Option.some : Bool → Option Bool) encBool
      (encOption encBool) := by fun_prop
  have hfst : ComputableInPolyTime (Prod.fst : α × List Bool → α) (encPair enc encBits) enc :=
    ComputableInPolyTime.fst enc encBits
  refine ⟨0, fun x => some (f x.1), ⟨fun x => Option.some <$> prog x.1, ?_, ?_⟩, fun a => ?_⟩
  · simpa only [OracleComp.interpret_map] using (hppt.preprocess hfst).map hsome
  · intro x; rw [OracleComp.interpret_map, hval x.1]; rfl
  · refine ⟨fun _ b hb => ?_, ?_⟩
    · cases hb; exact (hf a).symm
    · simp [acceptCount]

end RelativizedZPP

/-! ### 2. `1way-inplaceFL` vs. `inplaceFL` Answer Steps & `CL^A_{k-round}` (`def:or`) -/

section NonAdaptiveCatalytic

/-- An `inplaceFL` (polynomial-time read-write in-place logspace) transducer step acting on
`(aux, z)` where `z : Fin p → Bool` is a shared read-write tape of length `p` (modeled by a
`CatalyticTM` without the restoration constraint, running in polynomial time and `O(log n)` work
space — Remark 1, `oracle.tex:226`). -/
structure InPlaceFLTransform (f : List Bool × List Bool → List Bool) : Prop where
  /-- Length preservation on the shared tape. -/
  length_eq : ∀ aux z, (f (aux, z)).length = z.length
  /-- Witnessing polynomial-time, logarithmic-workspace read-write in-place machine. -/
  inPlace : ∃ (k : ℕ) (State : Type) (_ : Finite State) (M : CatalyticTM k State)
    (pt : Polynomial ℕ) (cs : ℕ),
    ∀ (aux : List Bool) (z : List Bool),
      let zf : Fin z.length → Bool := fun i => z[i.val]'i.isLt
      let t := pt.eval (aux.length + z.length)
      (M.run aux zf t).tapes.state = none ∧
      List.ofFn (M.run aux zf t).catTape = f (aux, z) ∧
      M.workSpace (M.initCfg aux zf) t ≤ cs * (Nat.log2 (aux.length + z.length) + 1)

/-- Every `1way-inplaceFL` transform with auxiliary input (`OneWayInPlaceFLWithAux`) is also an
`inplaceFL` transform (`InPlaceFLTransform`), since a `OneWayInPlaceTM` halts in polynomial time
(via `oneWayInPlaceFLWithAux_subset_FL` / work-configuration counting) and can be simulated by a
`CatalyticTM` whose catalytic head implements both heads using `O(log p)` work space. -/
structure OneWayInPlaceRoundStep where
  /-- Auxiliary-input-plus-catalytic-tape transform executed by a `OneWayInPlaceTM`. -/
  tapeFn : List Bool × List Bool → List Bool
  /-- `1way-inplaceFL` witness for `tapeFn`. -/
  tape_oneWay : OneWayInPlaceFLWithAux tapeFn
  /-- Logspace work-state update `u' = stateFn ((x, u), (idx, bit), τ)` (`|u'| ≤ O(log n)`). -/
  stateFn : ((List Bool × List Bool) × (ℕ × Bool)) × List Bool → List Bool
  /-- `FL` witness for `stateFn`. -/
  state_inLogSpace : ComputableInLogSpace stateFn
    (encPair (encPair (encPair encBits encBits) (encPair encNat encBool)) encBits) encBits

/-- Stronger `inplaceFL` round step (Remark 1, `oracle.tex:226`). -/
structure InPlaceRoundStep where
  /-- Auxiliary-input-plus-catalytic-tape transform executed in `inplaceFL`. -/
  tapeFn : List Bool × List Bool → List Bool
  /-- Polynomial-time witness for `tapeFn` (satisfied by both `1way-inplaceFL` and `inplaceFL`). -/
  tape_poly : ComputableInPolyTime tapeFn (encPair encBits encBits) encBits
  /-- Length preservation on the catalytic tape. -/
  tape_len : ∀ aux z, (tapeFn (aux, z)).length = z.length
  /-- Polynomial-time work-state update `u' = stateFn ((x, u), (idx, bit), τ)`. -/
  stateFn : ((List Bool × List Bool) × (ℕ × Bool)) × List Bool → List Bool
  /-- Polynomial-time witness for `stateFn`. -/
  state_poly : ComputableInPolyTime stateFn
    (encPair (encPair (encPair encBits encBits) (encPair encNat encBool)) encBits) encBits

/-- Convert any `OneWayInPlaceRoundStep` (`1way-inplaceFL`) to an `InPlaceRoundStep` via our
already-proved `oneWayInPlaceFLWithAux_subset_FL` (`OneWayInPlace.lean`) and `FL ⊆ FP`. -/
theorem OneWayInPlaceRoundStep.length_eq (S : OneWayInPlaceRoundStep) (aux z : List Bool) :
    (S.tapeFn (aux, z)).length = z.length :=
  S.tape_oneWay.1 (aux, z)

/-- Convert any `OneWayInPlaceRoundStep` to an `InPlaceRoundStep`. -/
@[simps -isSimp, expose] def OneWayInPlaceRoundStep.toInPlace
    (S : OneWayInPlaceRoundStep) : InPlaceRoundStep where
  tapeFn := S.tapeFn
  tape_poly := (oneWayInPlaceFLWithAux_subset_FL S.tape_oneWay).computableInPolyTime
  tape_len := S.length_eq
  stateFn := S.stateFn
  state_poly := S.state_inLogSpace.computableInPolyTime

/-- One non-adaptive oracle round (`def:or`, `oracle.tex:90-186`):
1. Query phase (`qGen`): `FL` computation on `((x, u), τ)` producing a list of queries
   `q_1, ..., q_m` (`m = poly(|x|)`).
2. Pre-answer `1way-inplaceFL` step `L₀` on `((x, u), τ)` before reading `A(q_1)`.
3. Per-answer `1way-inplaceFL` step `LStep` read once left-to-right over `i = 0 .. m - 1`
   with answer bit `A(q_i)`. -/
structure NonAdaptiveRound where
  /-- `FL` query-list generator mapping `((x, u), τ)` to `[q_1, ..., q_m]`. -/
  qGen : (List Bool × List Bool) × List Bool → List (List Bool)
  /-- `FL` witness for `qGen`. -/
  qGen_inLogSpace : ComputableInLogSpace qGen
    (encPair (encPair encBits encBits) encBits) (encList encBits)
  /-- Initial `1way-inplaceFL` step `L₀` before reading the first answer bit. -/
  initStep : OneWayInPlaceRoundStep
  /-- Per-answer `1way-inplaceFL` step `Lᵢ` executed once per answer bit left-to-right. -/
  ansStep : OneWayInPlaceRoundStep

/-- Stronger non-adaptive oracle round using `inplaceFL` (Remark 1, `oracle.tex:226`). -/
structure NonAdaptiveStrongRound where
  /-- Polynomial-time query-list generator mapping `((x, u), τ)` to `[q_1, ..., q_m]`. -/
  qGen : (List Bool × List Bool) × List Bool → List (List Bool)
  /-- Polynomial-time witness for `qGen`. -/
  qGen_poly : ComputableInPolyTime qGen
    (encPair (encPair encBits encBits) encBits) (encList encBits)
  /-- Initial `inplaceFL` step before reading the first answer bit. -/
  initStep : InPlaceRoundStep
  /-- Per-answer `inplaceFL` step executed once per answer bit left-to-right. -/
  ansStep : InPlaceRoundStep

/-- Lift a `NonAdaptiveRound` (`1way-inplaceFL` + `FL`) to a `NonAdaptiveStrongRound`. -/
@[simps -isSimp, expose] def NonAdaptiveRound.toStrong
    (R : NonAdaptiveRound) : NonAdaptiveStrongRound where
  qGen := R.qGen
  qGen_poly := R.qGen_inLogSpace.computableInPolyTime
  initStep := R.initStep.toInPlace
  ansStep := R.ansStep.toInPlace

/-- Apply a single `InPlaceRoundStep` to `(u, τ)` given `(x, idx, bit)`. -/
@[expose] def InPlaceRoundStep.apply (S : InPlaceRoundStep) (x : List Bool)
    (idx : ℕ) (bit : Bool) (u τ : List Bool) : List Bool × List Bool :=
  let aux := encPair (encPair encBits encBits) (encPair encNat encBool) ((x, u), (idx, bit))
  (S.stateFn (((x, u), (idx, bit)), τ), S.tapeFn (aux, τ))

theorem InPlaceRoundStep.apply_eq (S : InPlaceRoundStep) (x : List Bool)
    (idx : ℕ) (bit : Bool) (u τ : List Bool) :
    S.apply x idx bit u τ =
      (S.stateFn (((x, u), (idx, bit)), τ),
        S.tapeFn (encPair (encPair encBits encBits) (encPair encNat encBool) ((x, u), (idx, bit)),
          τ)) := rfl

theorem InPlaceRoundStep.apply_snd_length (S : InPlaceRoundStep) (x : List Bool)
    (idx : ℕ) (bit : Bool) (u τ : List Bool) :
    (S.apply x idx bit u τ).2.length = τ.length :=
  S.tape_len _ τ

/-- Execute the answer-processing phase of a `NonAdaptiveStrongRound` on a supplied list of
answer bits `ans : List Bool` left-to-right (`oracle.tex:128-137`). -/
@[expose] def NonAdaptiveStrongRound.processAnswers (R : NonAdaptiveStrongRound)
    (x u τ : List Bool) (ans : List Bool) : List Bool × List Bool :=
  let init := R.initStep.apply x 0 false u τ
  (ans.zipIdx.foldl (fun st p => R.ansStep.apply x p.2 p.1 st.1 st.2) init)

theorem NonAdaptiveStrongRound.processAnswers_eq (R : NonAdaptiveStrongRound)
    (x u τ : List Bool) (ans : List Bool) :
    R.processAnswers x u τ ans =
      ans.zipIdx.foldl (fun st p => R.ansStep.apply x p.2 p.1 st.1 st.2)
        (R.initStep.apply x 0 false u τ) := rfl

theorem NonAdaptiveStrongRound.processAnswers_snd_length (R : NonAdaptiveStrongRound)
    (x u τ ans : List Bool) : (R.processAnswers x u τ ans).2.length = τ.length := by
  unfold processAnswers
  have hfold : ∀ (l : List (Bool × ℕ)) (st : List Bool × List Bool),
      st.2.length = τ.length →
      (l.foldl (fun s p => R.ansStep.apply x p.2 p.1 s.1 s.2) st).2.length = τ.length := by
    intro l
    induction l with
    | nil => intro st h; exact h
    | cons a l ih =>
      intro st h
      exact ih _ ((R.ansStep.apply_snd_length x a.2 a.1 st.1 st.2).trans h)
  exact hfold _ _ (R.initStep.apply_snd_length x 0 false u τ)

/-- Execute one complete `NonAdaptiveStrongRound` against oracle language `A`: generate queries
`qs = R.qGen ((x, u), τ)`, query `A` in parallel to obtain `ans = qs.map (fun q => decide (q ∈ A))`,
and process `ans` left-to-right. -/
@[expose] noncomputable def NonAdaptiveStrongRound.exec (R : NonAdaptiveStrongRound)
    (A : Set (List Bool)) (x u τ : List Bool) : List Bool × List Bool :=
  let _ := Classical.propDecidable
  let qs := R.qGen ((x, u), τ)
  R.processAnswers x u τ (qs.map fun q => decide (q ∈ A))

theorem NonAdaptiveStrongRound.exec_eq (R : NonAdaptiveStrongRound)
    (A : Set (List Bool)) (x u τ : List Bool) :
    R.exec A x u τ =
      R.processAnswers x u τ
        ((R.qGen ((x, u), τ)).map fun q => @decide (q ∈ A) (Classical.propDecidable _)) := rfl

theorem NonAdaptiveStrongRound.exec_snd_length (R : NonAdaptiveStrongRound)
    (A : Set (List Bool)) (x u τ : List Bool) : (R.exec A x u τ).2.length = τ.length :=
  R.processAnswers_snd_length x u τ _

/-- A `k`-round non-adaptive oracle catalytic logspace machine (`def:or`, `oracle.tex:167-186`):
`k + 1` ordinary `CatalyticTM` stages interleaved with `k` non-adaptive `FL` + `1way-inplaceFL`
query rounds. -/
structure CatalyticNonAdaptiveMachine (k kWork : ℕ) (State : Type*) where
  /-- The `k + 1` catalytic logspace stages (`0 .. k`). Each stage `j` takes
  `encPair encBits encBits (x, u_j)` on its read-only input tape and catalytic tape `τ_j`. -/
  stage : Fin (k + 1) → CatalyticTM kWork State
  /-- The `k` non-adaptive oracle rounds (`0 .. k - 1`) between consecutive catalytic stages. -/
  round : Fin k → NonAdaptiveRound

/-- Stronger `k`-round non-adaptive oracle catalytic machine using `inplaceFL` answer phases
(Remark 1, `oracle.tex:226`). -/
structure CatalyticNonAdaptiveStrongMachine (k kWork : ℕ) (State : Type*) where
  /-- The `k + 1` catalytic logspace stages (`0 .. k`). -/
  stage : Fin (k + 1) → CatalyticTM kWork State
  /-- The `k` non-adaptive oracle rounds (`0 .. k - 1`) with `inplaceFL` answer processing. -/
  round : Fin k → NonAdaptiveStrongRound

/-- Embed any `CatalyticNonAdaptiveMachine` into `CatalyticNonAdaptiveStrongMachine`. -/
@[simps -isSimp, expose] def CatalyticNonAdaptiveMachine.toStrong {k kWork : ℕ} {State : Type*}
    (M : CatalyticNonAdaptiveMachine k kWork State) :
    CatalyticNonAdaptiveStrongMachine k kWork State where
  stage := M.stage
  round r := (M.round r).toStrong

/-- Convert a `List Bool` of exact length `catLen` to `Fin catLen → Bool`. -/
@[expose] def listToTape (catLen : ℕ) (l : List Bool) : Fin catLen → Bool :=
  fun i => l.getD i.val false

theorem listToTape_ofFn {catLen : ℕ} (τ : Fin catLen → Bool) :
    listToTape catLen (List.ofFn τ) = τ := by
  funext i; simp [listToTape, List.getD_eq_getElem?_getD]

theorem ofFn_listToTape {catLen : ℕ} {l : List Bool} (hl : l.length = catLen) :
    List.ofFn (listToTape catLen l) = l := by
  refine List.ext_getElem (by simp [hl]) fun i h1 h2 => ?_
  simp [listToTape, List.getD_eq_getElem?_getD, h2]

/-- Semantics of a `CatalyticNonAdaptiveStrongMachine` on input `x`, catalytic tape length
`catLen`, work-space bound `s`, handoff-state length bound `uBound`, and per-stage halting times
`stageTime : Fin (k + 1) → (Fin catLen → Bool) → ℕ`: starting from `(u_0 = [], τ_0 = τ)`, each
stage `j` runs `M.stage j` on `(encPair encBits encBits (x, u_j), τ_j)` within work space `s` to
produce `(out_j, τ'_j)`; for `j < k`, `|out_j| ≤ uBound` and round `j` transforms `(out_j, τ'_j)`
deterministically relative to `A` into `(u_{j+1}, τ_{j+1})` with `|u_{j+1}| ≤ uBound`; after the
final stage `k`, `τ'_k = τ` (catalytic tape restored identically!) and `out_k` is the final
output. -/
@[expose] noncomputable def CatalyticNonAdaptiveStrongMachine.stageRun {k kWork : ℕ} {State : Type*}
    (M : CatalyticNonAdaptiveStrongMachine k kWork State) (A : Set (List Bool)) (x : List Bool)
    (catLen : ℕ) (stageTime : Fin (k + 1) → (Fin catLen → Bool) → ℕ)
    (τ₀ : Fin catLen → Bool) : ∀ j : ℕ, j ≤ k + 1 → List Bool × (Fin catLen → Bool)
  | 0, _ => ([], τ₀)
  | j + 1, hj =>
    let prev := M.stageRun A x catLen stageTime τ₀ j (by omega)
    let jFin : Fin (k + 1) := ⟨j, by omega⟩
    let inp := encPair encBits encBits (x, prev.1)
    let cfg := (M.stage jFin).run inp prev.2 (stageTime jFin τ₀)
    if hlt : j < k then
      let after := (M.round ⟨j, hlt⟩).exec A x cfg.tapes.output (List.ofFn cfg.catTape)
      (after.1, listToTape catLen after.2)
    else
      (cfg.tapes.output, cfg.catTape)

theorem CatalyticNonAdaptiveStrongMachine.stageRun_zero {k kWork : ℕ} {State : Type*}
    (M : CatalyticNonAdaptiveStrongMachine k kWork State) (A : Set (List Bool)) (x : List Bool)
    (catLen : ℕ) (stageTime : Fin (k + 1) → (Fin catLen → Bool) → ℕ)
    (τ₀ : Fin catLen → Bool) (h0 : 0 ≤ k + 1) :
    M.stageRun A x catLen stageTime τ₀ 0 h0 = ([], τ₀) := rfl

theorem CatalyticNonAdaptiveStrongMachine.stageRun_succ {k kWork : ℕ} {State : Type*}
    (M : CatalyticNonAdaptiveStrongMachine k kWork State) (A : Set (List Bool)) (x : List Bool)
    (catLen : ℕ) (stageTime : Fin (k + 1) → (Fin catLen → Bool) → ℕ)
    (τ₀ : Fin catLen → Bool) (j : ℕ) (hj : j + 1 ≤ k + 1) :
    M.stageRun A x catLen stageTime τ₀ (j + 1) hj =
      (let prev := M.stageRun A x catLen stageTime τ₀ j (by omega)
      let jFin : Fin (k + 1) := ⟨j, by omega⟩
      let inp := encPair encBits encBits (x, prev.1)
      let cfg := (M.stage jFin).run inp prev.2 (stageTime jFin τ₀)
      if hlt : j < k then
        let after := (M.round ⟨j, hlt⟩).exec A x cfg.tapes.output (List.ofFn cfg.catTape)
        (after.1, listToTape catLen after.2)
      else
        (cfg.tapes.output, cfg.catTape)) := rfl

/-- Validity predicate that a `CatalyticNonAdaptiveStrongMachine` halts cleanly on every initial
catalytic tape `τ₀ : Fin catLen → Bool`, stays within work space `s` and handoff length `uBound`
at every stage, restores `τ₀` identically at the end of stage `k`, and produces output satisfying
`POut`. -/
@[expose] def CatalyticNonAdaptiveStrongMachine.ValidOn {k kWork : ℕ} {State : Type*}
    (M : CatalyticNonAdaptiveStrongMachine k kWork State) (A : Set (List Bool)) (x : List Bool)
    (catLen s uBound : ℕ) (POut : List Bool → Prop) : Prop :=
  ∃ stageTime : Fin (k + 1) → (Fin catLen → Bool) → ℕ,
    ∀ τ₀ : Fin catLen → Bool,
      (∀ (j : Fin (k + 1)),
        let prev := M.stageRun A x catLen stageTime τ₀ j.val (by omega)
        let inp := encPair encBits encBits (x, prev.1)
        let cfg := (M.stage j).run inp prev.2 (stageTime j τ₀)
        prev.1.length ≤ uBound ∧
        cfg.tapes.state = none ∧
        (M.stage j).workSpace ((M.stage j).initCfg inp prev.2) (stageTime j τ₀) ≤ s ∧
        (∀ hl : j.val < k,
          cfg.tapes.output.length ≤ uBound ∧
          let R := M.round ⟨j.val, hl⟩
          let qs := R.qGen ((x, cfg.tapes.output), List.ofFn cfg.catTape)
          let ans := qs.map fun q => @decide (q ∈ A) (Classical.propDecidable _)
          let init := R.initStep.apply x 0 false cfg.tapes.output (List.ofFn cfg.catTape)
          ∀ i ≤ ans.length,
            ((ans.zipIdx.take i).foldl
              (fun st p => R.ansStep.apply x p.2 p.1 st.1 st.2) init).1.length ≤ uBound)) ∧
      (M.stageRun A x catLen stageTime τ₀ (k + 1) le_rfl).2 = τ₀ ∧
      POut (M.stageRun A x catLen stageTime τ₀ (k + 1) le_rfl).1

/-- Functions computable in `k`-round non-adaptive `CL^A_{k-round}` (`def:or`,
`oracle.tex:167-186`). -/
@[expose] def CLNonAdaptiveRoundsFun (k : ℕ) (A : Set (List Bool)) {α β : Type} (f : α → β)
    (enc : α ↪ List Bool) (encOut : β ↪ List Bool) : Prop :=
  ∃ (pc : Polynomial ℕ) (kWork : ℕ) (State : Type) (_ : Finite State)
    (M : CatalyticNonAdaptiveMachine k kWork State) (cs₁ cs₂ cu₁ cu₂ cc₁ cc₂ : ℕ),
    ∀ a, M.toStrong.ValidOn A (enc a)
      (cc₁ * pc.eval (enc a).length + cc₂)
      (cs₁ * Nat.log2 (enc a).length + cs₂)
      (cu₁ * Nat.log2 (enc a).length + cu₂)
      (· = encOut (f a))

/-- Languages decided in `CL^A_{k-round}` (`def:or`, `oracle.tex:167-186`). -/
@[expose] def CLNonAdaptiveRounds (k : ℕ) (A : Set (List Bool)) {α : Type}
    (enc : α ↪ List Bool) : Set (Set α) :=
  {L | ∃ f : α → Bool, CLNonAdaptiveRoundsFun k A f enc encBool ∧ ∀ a, a ∈ L ↔ f a = true}

/-- Search problems solved in `CL^A_{k-round}` (used for Unique-SAT Lemma `oracle.tex:248-254` and
`thm:fsat`, `oracle.tex:266-275`). -/
@[expose] def CLNonAdaptiveRoundsSearch (k : ℕ) (A : Set (List Bool)) {α β : Type}
    (R : α → β → Prop) (enc : α ↪ List Bool) (encOut : β ↪ List Bool) : Prop :=
  ∃ (pc : Polynomial ℕ) (kWork : ℕ) (State : Type) (_ : Finite State)
    (M : CatalyticNonAdaptiveMachine k kWork State) (cs₁ cs₂ cu₁ cu₂ cc₁ cc₂ : ℕ),
    ∀ a, M.toStrong.ValidOn A (enc a)
      (cc₁ * pc.eval (enc a).length + cc₂)
      (cs₁ * Nat.log2 (enc a).length + cs₂)
      (cu₁ * Nat.log2 (enc a).length + cu₂)
      (ValidSearchOutput encOut (R a))

/-- `CL^{NP}_{k-round}`: `⋃ A ∈ NP, CL^A_{k-round}` (`oracle.tex:229-300`). -/
@[expose] def CLNonAdaptiveRoundsNP (k : ℕ) {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  ⋃ A ∈ NP encBits, CLNonAdaptiveRounds k A enc

/-- Stronger `inplaceFL` variant of `CL^A_{k-round}` (Remark 1, `oracle.tex:226`). -/
@[expose] def CLNonAdaptiveRoundsStrong (k : ℕ) (A : Set (List Bool)) {α : Type}
    (enc : α ↪ List Bool) : Set (Set α) :=
  {L | ∃ (f : α → Bool) (pc : Polynomial ℕ) (kWork : ℕ) (State : Type) (_ : Finite State)
    (M : CatalyticNonAdaptiveStrongMachine k kWork State) (cs₁ cs₂ cu₁ cu₂ cc₁ cc₂ : ℕ),
    (∀ a, a ∈ L ↔ f a = true) ∧
    ∀ a, M.ValidOn A (enc a)
      (cc₁ * pc.eval (enc a).length + cc₂)
      (cs₁ * Nat.log2 (enc a).length + cs₂)
      (cu₁ * Nat.log2 (enc a).length + cu₂)
      (· = encBool (f a))}

theorem CLNonAdaptiveRounds_subset_Strong (k : ℕ) (A : Set (List Bool)) {α : Type}
    (enc : α ↪ List Bool) :
    CLNonAdaptiveRounds k A enc ⊆ CLNonAdaptiveRoundsStrong k A enc :=
  fun _ ⟨f, ⟨pc, kWork, State, hfin, M, cs₁, cs₂, cu₁, cu₂, cc₁, cc₂, hM⟩, hL⟩ =>
    ⟨f, pc, kWork, State, hfin, M.toStrong, cs₁, cs₂, cu₁, cu₂, cc₁, cc₂, hL, hM⟩

theorem mem_CLNonAdaptiveRoundsNP {k : ℕ} {α : Type} {enc : α ↪ List Bool} {L : Set α} :
    L ∈ CLNonAdaptiveRoundsNP k enc ↔ ∃ A ∈ NP encBits, L ∈ CLNonAdaptiveRounds k A enc := by
  simp only [CLNonAdaptiveRoundsNP, Set.mem_iUnion, exists_prop]

/-- Flip the single-bit Boolean output of a `CatalyticTM` (used for complement closure of
`CL^A_{k-round}`, `oracle.tex:311`). -/
@[expose] def CatalyticTM.flipOutputBit {kWork : ℕ} {State : Type*}
    (M : CatalyticTM kWork State) : CatalyticTM kWork State where
  q₀ := M.q₀
  tr q inp work cat :=
    let act := M.tr q inp work cat
    { act with base := { act.base with output := act.base.output.map Bool.not } }

theorem CatalyticTM.runFrom_flipOutputBit {kWork catLen : ℕ} {State : Type*} {inp : List Bool}
    (M : CatalyticTM kWork State) (cfg : CatalyticCfg kWork State inp catLen) (t : ℕ) :
    M.flipOutputBit.runFrom
        ⟨{ cfg.tapes with output := cfg.tapes.output.map Bool.not }, cfg.catTape, cfg.catPos⟩ t =
      ⟨{ (M.runFrom cfg t).tapes with output := (M.runFrom cfg t).tapes.output.map Bool.not },
        (M.runFrom cfg t).catTape, (M.runFrom cfg t).catPos⟩ := by
  induction t with
  | zero => simp [CatalyticTM.runFrom_eq]
  | succ t ih =>
    rw [CatalyticTM.runFrom_succ, ih, CatalyticTM.runFrom_succ]
    rw [CatalyticTM.step_eq, CatalyticTM.step_eq]; unfold CatalyticTM.flipOutputBit
    cases hq : (M.runFrom cfg t).tapes.state with
    | none => simp [hq]
    | some q =>
      have hin : ({ (M.runFrom cfg t).tapes with
          output := (M.runFrom cfg t).tapes.output.map Bool.not }).inputSymbol =
          (M.runFrom cfg t).tapes.inputSymbol := rfl
      have hwk : ({ (M.runFrom cfg t).tapes with
          output := (M.runFrom cfg t).tapes.output.map Bool.not }).workTapeSymbols =
          (M.runFrom cfg t).tapes.workTapeSymbols := rfl
      have hct : (CatalyticCfg.mk { (M.runFrom cfg t).tapes with
          output := (M.runFrom cfg t).tapes.output.map Bool.not }
          (M.runFrom cfg t).catTape (M.runFrom cfg t).catPos).catSymbol =
          (M.runFrom cfg t).catSymbol := rfl
      simp only [hq] at hin hwk hct ⊢
      rw [hin, hwk, hct, CatalyticAction.apply_eq, CatalyticAction.apply_eq]
      dsimp only [Action.apply]
      set act := M.tr q (M.runFrom cfg t).tapes.inputSymbol
        (M.runFrom cfg t).tapes.workTapeSymbols (M.runFrom cfg t).catSymbol
      cases act.base.output <;> simp

/-- **`CL^A_{k-round}` is closed under complement** (`oracle.tex:311`): negate the Boolean output
bits emitted by the final catalytic stage `k`. -/
theorem compl_mem_CLNonAdaptiveRounds {k : ℕ} {A : Set (List Bool)} {α : Type}
    {enc : α ↪ List Bool} {L : Set α} (hL : L ∈ CLNonAdaptiveRounds k A enc) :
    Lᶜ ∈ CLNonAdaptiveRounds k A enc := by
  obtain ⟨f, ⟨pc, kWork, State, hfin, M, cs₁, cs₂, cu₁, cu₂, cc₁, cc₂, hM⟩, hf⟩ := hL
  let M' : CatalyticNonAdaptiveMachine k kWork State :=
    { stage := fun j => if j.val = k then (M.stage j).flipOutputBit else M.stage j
      round := M.round }
  refine ⟨fun a => !f a, ⟨pc, kWork, State, hfin, M', cs₁, cs₂, cu₁, cu₂, cc₁, cc₂, fun a => ?_⟩,
    fun a => by simp [hf a]⟩
  obtain ⟨stTime, hst⟩ := hM a
  refine ⟨stTime, fun τ₀ => ?_⟩
  obtain ⟨hstages, hcat, hout⟩ := hst τ₀
  have hrun_le : ∀ j (hj : j ≤ k),
      M'.toStrong.stageRun A (enc a) (cc₁ * pc.eval (enc a).length + cc₂) stTime τ₀ j (by omega) =
      M.toStrong.stageRun A (enc a) (cc₁ * pc.eval (enc a).length + cc₂) stTime τ₀ j
        (by omega) := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      unfold CatalyticNonAdaptiveStrongMachine.stageRun
      rw [ih (by omega)]
      have hne : j ≠ k := by omega
      have hst_eq : M'.toStrong.stage ⟨j, by omega⟩ = M.toStrong.stage ⟨j, by omega⟩ := by
        simp [M', CatalyticNonAdaptiveMachine.toStrong, hne]
      dsimp only
      rw [hst_eq]
      rfl
  have hlast_cfg :
      let prev := M.toStrong.stageRun A (enc a) (cc₁ * pc.eval (enc a).length + cc₂) stTime τ₀
        k (by omega)
      let inp := encPair encBits encBits (enc a, prev.1)
      let cfg := (M.stage ⟨k, Nat.lt_succ_self k⟩).run inp prev.2
        (stTime ⟨k, Nat.lt_succ_self k⟩ τ₀)
      (M'.stage ⟨k, Nat.lt_succ_self k⟩).run inp prev.2 (stTime ⟨k, Nat.lt_succ_self k⟩ τ₀) =
        ⟨{ cfg.tapes with output := cfg.tapes.output.map Bool.not }, cfg.catTape, cfg.catPos⟩ := by
    intro prev inp cfg
    have hst_eq : M'.stage ⟨k, Nat.lt_succ_self k⟩ =
        (M.stage ⟨k, Nat.lt_succ_self k⟩).flipOutputBit := by simp [M']
    rw [hst_eq]
    dsimp only [cfg]
    simpa [CatalyticTM.run_eq, CatalyticTM.initCfg_eq, CatalyticCfg.init_eq, Cfg.init,
      CatalyticTM.flipOutputBit] using
      (M.stage ⟨k, Nat.lt_succ_self k⟩).runFrom_flipOutputBit
        ((M.stage ⟨k, Nat.lt_succ_self k⟩).initCfg inp prev.2)
        (stTime ⟨k, Nat.lt_succ_self k⟩ τ₀)
  refine ⟨fun j => ?_, ?_, ?_⟩
  · have hprev := hrun_le j.val (Nat.le_of_lt_succ j.isLt)
    by_cases hjk : j.val = k
    · have hj_eq : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hjk
      subst hj_eq
      obtain ⟨hu, hhalt, hws, _⟩ := hstages ⟨k, Nat.lt_succ_self k⟩
      rw [hprev]
      refine ⟨hu, ?_, ?_, fun h => absurd h (Nat.lt_irrefl k)⟩
      · change ((M'.stage ⟨k, Nat.lt_succ_self k⟩).run _ _ _).tapes.state = none
        rw [hlast_cfg]; exact hhalt
      · have hst_eq : M'.toStrong.stage ⟨k, Nat.lt_succ_self k⟩ =
            (M.stage ⟨k, Nat.lt_succ_self k⟩).flipOutputBit := by
          simp [M', CatalyticNonAdaptiveMachine.toStrong]
        rw [hst_eq]
        have hws_eq : ∀ (inp0 : List Bool)
            (τ1 : Fin (cc₁ * pc.eval (enc a).length + cc₂) → Bool) (t : ℕ),
            (M.stage ⟨k, Nat.lt_succ_self k⟩).flipOutputBit.workSpace
              ((M.stage ⟨k, Nat.lt_succ_self k⟩).flipOutputBit.initCfg inp0 τ1) t =
            (M.stage ⟨k, Nat.lt_succ_self k⟩).workSpace
              ((M.stage ⟨k, Nat.lt_succ_self k⟩).initCfg inp0 τ1) t := fun inp0 τ1 t => by
          refine Finset.sum_congr rfl fun i _ => congrArg Finset.card ?_
          ext z; simp only [CatalyticTM.visitedByTape_eq, Finset.mem_image, Finset.mem_range]
          constructor <;> rintro ⟨m, hm, rfl⟩ <;> refine ⟨m, hm, ?_⟩
          · have hr := (M.stage ⟨k, Nat.lt_succ_self k⟩).runFrom_flipOutputBit
              ((M.stage ⟨k, Nat.lt_succ_self k⟩).initCfg inp0 τ1) m
            have hr' := congrArg (fun c => c.tapes.workTapePos i) hr
            dsimp only at hr'
            exact hr'.symm
          · have hr := (M.stage ⟨k, Nat.lt_succ_self k⟩).runFrom_flipOutputBit
              ((M.stage ⟨k, Nat.lt_succ_self k⟩).initCfg inp0 τ1) m
            have hr' := congrArg (fun c => c.tapes.workTapePos i) hr
            dsimp only at hr'
            exact hr'
        rw [hws_eq]; exact hws
    · have hst_eq : M'.toStrong.stage j = M.toStrong.stage j := by
        simp [M', CatalyticNonAdaptiveMachine.toStrong, hjk]
      rw [hprev, hst_eq]; exact hstages j
  · unfold CatalyticNonAdaptiveStrongMachine.stageRun
    rw [hrun_le k le_rfl]
    simp only [Nat.lt_irrefl, ↓reduceDIte]
    change ((M'.stage ⟨k, Nat.lt_succ_self k⟩).run _ _ _).catTape = τ₀
    rw [hlast_cfg]
    simpa [CatalyticNonAdaptiveStrongMachine.stageRun, CatalyticNonAdaptiveMachine.toStrong]
      using hcat
  · unfold CatalyticNonAdaptiveStrongMachine.stageRun
    rw [hrun_le k le_rfl]
    simp only [Nat.lt_irrefl, ↓reduceDIte]
    change ((M'.stage ⟨k, Nat.lt_succ_self k⟩).run _ _ _).tapes.output = encBool (!f a)
    rw [hlast_cfg]
    let prevK := M.toStrong.stageRun A (enc a) (cc₁ * pc.eval (enc a).length + cc₂) stTime τ₀
      k (by omega)
    let inpK := encPair encBits encBits (enc a, prevK.1)
    have hout' : ((M.stage ⟨k, Nat.lt_succ_self k⟩).run inpK prevK.2
        (stTime ⟨k, Nat.lt_succ_self k⟩ τ₀)).tapes.output = encBool (f a) := by
      simpa [CatalyticNonAdaptiveStrongMachine.stageRun, CatalyticNonAdaptiveMachine.toStrong,
        prevK, inpK] using hout
    dsimp only; rw [hout']; cases f a <;> rfl

theorem compl_mem_CLNonAdaptiveRoundsNP {k : ℕ} {α : Type} {enc : α ↪ List Bool} {L : Set α}
    (hL : L ∈ CLNonAdaptiveRoundsNP k enc) : Lᶜ ∈ CLNonAdaptiveRoundsNP k enc := by
  obtain ⟨A, hA, hLA⟩ := mem_CLNonAdaptiveRoundsNP.mp hL
  exact mem_CLNonAdaptiveRoundsNP.mpr ⟨A, hA, compl_mem_CLNonAdaptiveRounds hLA⟩

end NonAdaptiveCatalytic

end Papers.arxiv_2512_09374
