module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Flavio T. Principato, Javier Esparza,
   Philipp Czerner, "Undecidability of the Emptiness Problem for Weak Models of Distributed
   Computing", arXiv:2504.07339, https://arxiv.org/abs/2504.07339. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_07339.GraphRecognizers
public import Papers.arxiv_2504_07339.SnowballHarmonious
public import Papers.arxiv_2504_07339.HeadSim
public import Papers.arxiv_2504_07339.EncodedHead
import Mathlib.Data.ZMod.Basic

/-!
# Main Undecidability Theorem (`thm:reduction`) and Non-Vacuity Witnesses

This module proves Theorem `thm:reduction` (`main.tex:257-261`) of Principato, Esparza, and
Czerner (`arXiv:2504.07339`) for all six non-trivial equivalence classes
`xyz ∈ {DAf, DAF, dAf, dAF, Daf, DaF}`:

1. **Semantic reduction** (`reduceTM`, `thm_reduction`): for any Turing machine `T` in arbitrary
   universes and any non-trivial class `cls`, constructs an explicit `cls`-distributed automaton
   `reduceTM cls hcls T` whose language is nonempty iff `T.HaltsOnBlankTape`.
2. **Primitive-recursive computable reduction** (`encodeReduction`, `primrec_encodeReduction`):
   constructs a primitive-recursive map `Nat.Partrec.Code → EncodedMachine` producing valid
   `cls`-distributed automata whose emptiness is equivalent to non-termination of `c.eval 0`.
3. **Formal undecidability** (`emptiness_undecidable`, `not_computablePred_emptiness`,
   `not_computablePred_valid_and_empty`): derives undecidability of the emptiness problem for all
   six non-trivial classes unconditionally under standard Lean axioms from
   `ComputablePred.halting_problem`.
4. **Non-degenerate non-vacuity witnesses**: exhibits concrete halting and looping Turing machines,
   a non-linear 4-vertex `NQLG`, and joint non-vacuity witnesses for `thm_reduction` and
   `snowballAut`.

## Main definitions

* `Papers.arxiv_2504_07339.reduceLabel`, `reduceTM`: semantic TM-to-automaton reduction.
* `Papers.arxiv_2504_07339.encodeReduction`: primitive-recursive `EncodedMachine` reduction.
* `Papers.arxiv_2504_07339.haltTM`, `loopTM`, `diamondNQLG`: concrete non-vacuity witnesses.

## Main results

* `Papers.arxiv_2504_07339.thm_reduction`: Theorem `thm:reduction` (`main.tex:257-261`).
* `Papers.arxiv_2504_07339.primrec_encodeReduction`, `encodeReduction_isValid`,
  `not_languageEmpty_encodeReduction_iff`: effectiveness and correctness of `encodeReduction`.
* `Papers.arxiv_2504_07339.emptiness_undecidable`, `not_computablePred_emptiness`,
  `not_computablePred_valid_and_empty`: formal undecidability of emptiness for all six non-trivial
  classes.
-/

namespace Papers.arxiv_2504_07339

public section

universe u v w uQ uΓ

/-! ### Part 1: Semantic Reduction (`thm:reduction`, `main.tex:257-261`) -/

/-- Monotonicity of `TuringMachine.HaltsWithinCells` in the tape-cell bound. -/
theorem TuringMachine.haltsWithinCells_mono {T : TuringMachine.{uQ, uΓ}} {m₁ m₂ : ℕ}
    (hm : m₁ ≤ m₂) (h : T.HaltsWithinCells m₁) : T.HaltsWithinCells m₂ := by
  rcases (T.haltsWithinCells_iff m₁).mp h with ⟨n, hn, hbound⟩
  exact (T.haltsWithinCells_iff m₂).mpr
    ⟨n, hn, fun k hk c hrc ↦ lt_of_lt_of_le (hbound k hk c hrc) hm⟩

private theorem le_two_pow_sub_one (m : ℕ) (hm : 1 ≤ m) : m ≤ 2 ^ m - 1 := by
  induction m, hm using Nat.le_induction with
  | base => omega
  | succ k hk ih =>
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [Nat.pow_succ]
    omega

private def pathSimpleGraph (m : ℕ) : SimpleGraph (ULift.{u} (Fin m)) where
  Adj a b := a.down.val + 1 = b.down.val ∨ b.down.val + 1 = a.down.val
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by omega⟩

private def pathGraphLift (m : ℕ) (hm : 1 ≤ m) : LabelledGraph.{u} (ZMod 3) where
  V := ULift.{u} (Fin m)
  finiteV := inferInstance
  graph := pathSimpleGraph.{u} m
  connected := by
    have : Nonempty (ULift.{u} (Fin m)) := ⟨ULift.up ⟨0, hm⟩⟩
    have hreach0 : ∀ k : ℕ, (hk : k < m) →
        (pathSimpleGraph.{u} m).Reachable (ULift.up ⟨0, hm⟩) (ULift.up ⟨k, hk⟩) := by
      intro k
      induction k with
      | zero => intro _; exact SimpleGraph.Reachable.refl _
      | succ k ih =>
        intro hk
        have hstep : (pathSimpleGraph.{u} m).Adj (ULift.up ⟨k, by omega⟩) (ULift.up ⟨k + 1, hk⟩) :=
          Or.inl rfl
        exact (ih (by omega)).trans hstep.reachable
    exact ⟨fun a b ↦ (hreach0 a.down.val a.down.isLt).symm.trans
      (hreach0 b.down.val b.down.isLt)⟩
  label a := (a.down.val : ZMod 3)

private theorem isNLG_pathGraphLift (m : ℕ) (hm : 1 ≤ m) : IsNLG (pathGraphLift.{u} m hm) :=
  (isNLG_iff _).mpr ⟨m, hm, Equiv.ulift.symm, fun _ _ ↦ Iff.rfl, fun _ ↦ rfl⟩

/-- Transport a restricted automaton across an equality of domain graph classes. -/
def RestrictedAutomaton.castDomain {Λ : Type v} {C₁ C₂ : Set (LabelledGraph.{u, v} Λ)}
    (A : RestrictedAutomaton.{u, v, w} Λ C₁) (h : C₁ = C₂) :
    RestrictedAutomaton.{u, v, w} Λ C₂ :=
  h ▸ A

/-- `castDomain` preserves automaton class membership. -/
theorem RestrictedAutomaton.castDomain_inClass {Λ : Type v}
    {C₁ C₂ : Set (LabelledGraph.{u, v} Λ)} (A : RestrictedAutomaton.{u, v, w} Λ C₁)
    (h : C₁ = C₂) {cls : AutomatonClass} (hA : A.InClass cls) :
    (A.castDomain h).InClass cls := by
  subst h; exact hA

/-- `castDomain` preserves the accepted language. -/
theorem RestrictedAutomaton.castDomain_language {Λ : Type v}
    {C₁ C₂ : Set (LabelledGraph.{u, v} Λ)} (A : RestrictedAutomaton.{u, v, w} Λ C₁)
    (h : C₁ = C₂) : (A.castDomain h).language = A.language := by
  subst h; rfl

/-- Graph labelling alphabet used by the reduction for equivalence class `cls`:
`ZMod 3` for `DAf, DAF, dAf, dAF`, and `SFLabel` for `Daf, DaF`. -/
@[expose] def reduceLabel (cls : EquivClass) : Type :=
  match cls.acc with
  | .stable => ZMod 3
  | .halt => SFLabel

/-- Synchronous `DA$f`-automaton accepting `NLG` graphs on which `T` halts within their length. -/
noncomputable def reduceSyncDA (T : TuringMachine.{uQ, uΓ}) :
    DistributedAutomaton.{u} (ZMod 3) :=
  intersectAutomaton nlgAut.{u}
    ((headAutNLG.{u} T).castDomain nlgAut_spec.{u}.2.symm)
    nlgAut_spec.{u}.1
    ((headAutNLG.{u} T).castDomain_inClass nlgAut_spec.{u}.2.symm (headAutNLG_spec.{u} T).1)

/-- `reduceSyncDA T` belongs to `DA$f` and has nonempty language iff `T.HaltsOnBlankTape`. -/
theorem reduceSyncDA_spec (T : TuringMachine.{uQ, uΓ}) :
    (reduceSyncDA.{u} T).InClass ⟨.count, .stable, .sync, .weak⟩ ∧
    ((reduceSyncDA.{u} T).language.Nonempty ↔ T.HaltsOnBlankTape) := by
  have hinter := lem_intersection nlgAut.{u}
    ((headAutNLG.{u} T).castDomain nlgAut_spec.{u}.2.symm)
    nlgAut_spec.{u}.1
    ((headAutNLG.{u} T).castDomain_inClass nlgAut_spec.{u}.2.symm (headAutNLG_spec.{u} T).1)
  refine ⟨hinter.1, ?_⟩
  change (intersectAutomaton _ _ _ _).language.Nonempty ↔ _
  rw [hinter.2, RestrictedAutomaton.castDomain_language, nlgAut_spec.{u}.2]
  constructor
  · rintro ⟨G, hNLG, hHead⟩
    rcases (isNLG_iff G).mp hNLG with ⟨m, hm, e, hadj, hlab⟩
    have hwc := ((headAutNLG_spec.{u} T).2 G m hm e hadj hlab).mp hHead
    exact T.haltsOnBlankTape_iff_exists_haltsWithinCells.mpr ⟨m, hm, hwc⟩
  · intro hhalt
    obtain ⟨m, hm, hwc⟩ := T.haltsOnBlankTape_iff_exists_haltsWithinCells.mp hhalt
    refine ⟨pathGraphLift.{u} m hm, isNLG_pathGraphLift.{u} m hm, ?_⟩
    exact ((headAutNLG_spec.{u} T).2 (pathGraphLift.{u} m hm) m hm Equiv.ulift.symm
      (fun _ _ ↦ Iff.rfl) (fun _ ↦ rfl)).mpr hwc

/-- Synchronous `dA$f`-automaton accepting `NQLG` graphs on which `T` halts within their layers. -/
noncomputable def reduceSyncdA (T : TuringMachine.{uQ, uΓ}) :
    DistributedAutomaton.{u} (ZMod 3) :=
  intersectAutomaton nqlgAut.{u}
    ((headAutNQLG.{u} T).castDomain nqlgAut_spec.{u}.2.symm)
    nqlgAut_spec.{u}.1
    ((headAutNQLG.{u} T).castDomain_inClass nqlgAut_spec.{u}.2.symm
      (RestrictedAutomaton.haltToStable_inClass _ (headAutNQLG_spec.{u} T).1))

/-- `reduceSyncdA T` belongs to `dA$f` and has nonempty language iff `T.HaltsOnBlankTape`. -/
theorem reduceSyncdA_spec (T : TuringMachine.{uQ, uΓ}) :
    (reduceSyncdA.{u} T).InClass ⟨.exist, .stable, .sync, .weak⟩ ∧
    ((reduceSyncdA.{u} T).language.Nonempty ↔ T.HaltsOnBlankTape) := by
  have hinter := lem_intersection nqlgAut.{u}
    ((headAutNQLG.{u} T).castDomain nqlgAut_spec.{u}.2.symm)
    nqlgAut_spec.{u}.1
    ((headAutNQLG.{u} T).castDomain_inClass nqlgAut_spec.{u}.2.symm
      (RestrictedAutomaton.haltToStable_inClass _ (headAutNQLG_spec.{u} T).1))
  refine ⟨hinter.1, ?_⟩
  change (intersectAutomaton _ _ _ _).language.Nonempty ↔ _
  rw [hinter.2, RestrictedAutomaton.castDomain_language, nqlgAut_spec.{u}.2]
  constructor
  · rintro ⟨G, hNQLG, hHead⟩
    rcases (isNQLG_iff G).mp hNQLG with ⟨m, hm, layer, hlab, hedge, hpred, hsucc⟩
    have hwc := ((headAutNQLG_spec.{u} T).2 G m hm layer hlab hedge hpred hsucc).mp hHead
    exact T.haltsOnBlankTape_iff_exists_haltsWithinCells.mpr ⟨m, hm, hwc⟩
  · intro hhalt
    obtain ⟨m, hm, hwc⟩ := T.haltsOnBlankTape_iff_exists_haltsWithinCells.mp hhalt
    refine ⟨pathGraphLift.{u} m hm, (isNLG_pathGraphLift.{u} m hm).isNQLG, ?_⟩
    refine ((headAutNQLG_spec.{u} T).2 (pathGraphLift.{u} m hm) m hm Equiv.ulift
      (fun _ ↦ rfl) (fun _ _ h ↦ h) ?_ ?_).mpr hwc
    · intro (v : ULift.{u} (Fin m)) hv
      have hlt := v.down.isLt
      have hv0 : 0 < v.down.val := hv
      exact ⟨ULift.up ⟨v.down.val - 1, by omega⟩, Or.inr (by dsimp only []; omega),
        show v.down.val - 1 + 1 = v.down.val by omega⟩
    · intro (v : ULift.{u} (Fin m)) hv
      exact ⟨ULift.up ⟨v.down.val + 1, hv⟩, Or.inl rfl, rfl⟩

/-- Synchronous `Da$f`-automaton intersecting `snowballAut` with `headAutSFNLG T`. -/
noncomputable def reduceSyncDa (T : TuringMachine.{uQ, uΓ}) :
    DistributedAutomaton.{u} SFLabel :=
  intersectAutomaton snowballAut.{u}
    ((headAutSFNLG.{u} T).restrictSubset snowballAut_spec.{u}.2)
    snowballAut_spec.{u}.1
    ((headAutSFNLG.{u} T).restrictSubset_inClass snowballAut_spec.{u}.2 (headAutSFNLG_spec.{u} T).1)

/-- `reduceSyncDa T` belongs to `Da$f` and has nonempty language iff `T.HaltsOnBlankTape`. -/
theorem reduceSyncDa_spec (T : TuringMachine.{uQ, uΓ}) :
    (reduceSyncDa.{u} T).InClass ⟨.count, .halt, .sync, .weak⟩ ∧
    ((reduceSyncDa.{u} T).language.Nonempty ↔ T.HaltsOnBlankTape) := by
  have hinter := lem_intersection snowballAut.{u}
    ((headAutSFNLG.{u} T).restrictSubset snowballAut_spec.{u}.2)
    snowballAut_spec.{u}.1
    ((headAutSFNLG.{u} T).restrictSubset_inClass snowballAut_spec.{u}.2 (headAutSFNLG_spec.{u} T).1)
  refine ⟨hinter.1, ?_⟩
  change (intersectAutomaton _ _ _ _).language.Nonempty ↔ _
  rw [hinter.2, RestrictedAutomaton.restrictSubset_language]
  constructor
  · rintro ⟨G, hSnow, _, hHead⟩
    have hSF : IsSFNLG G := snowballAut_spec.{u}.2 hSnow
    rcases (isNLG_iff _).mp ((isSFNLG_iff G).mp hSF) with ⟨m, hm, e, hadj, hlab⟩
    have hwc := ((headAutSFNLG_spec.{u} T).2 G m hm e hadj hlab).mp hHead
    exact T.haltsOnBlankTape_iff_exists_haltsWithinCells.mpr ⟨m, hm, hwc⟩
  · intro hhalt
    obtain ⟨m, hm, hwc⟩ := T.haltsOnBlankTape_iff_exists_haltsWithinCells.mp hhalt
    have hmem_snow : harmoniousGraphLift.{u} m hm ∈ snowballAut.{u}.language :=
      harmoniousGraphLift_mem_snowballAut.{u} m hm
    obtain ⟨e, hadj, hlab⟩ := harmoniousGraphLift_isNLG_length.{u} m hm
    have hle : m ≤ 2 ^ m - 1 := le_two_pow_sub_one m hm
    have hwc' : T.HaltsWithinCells (2 ^ m - 1) := T.haltsWithinCells_mono hle hwc
    have hmem_head : harmoniousGraphLift.{u} m hm ∈ (headAutSFNLG.{u} T).language :=
      ((headAutSFNLG_spec.{u} T).2 (harmoniousGraphLift.{u} m hm) (2 ^ m - 1)
        (le_trans hm hle) e hadj hlab).mpr hwc'
    exact ⟨harmoniousGraphLift.{u} m hm, hmem_snow, hmem_snow, hmem_head⟩

/-- Constructive TM-to-distributed-automaton reduction for every non-trivial equivalence class
`cls ∈ {DAf, DAF, dAf, dAF, Daf, DaF}` (`main.tex:257-261`). -/
noncomputable def reduceTM (cls : EquivClass) (hcls : cls.isNonTrivial)
    (T : TuringMachine.{uQ, uΓ}) : DistributedAutomaton.{u} (reduceLabel cls) :=
  match cls, hcls with
  | ⟨.count, .stable, .weak⟩, _ =>
    syncToLiberal (reduceSyncDA.{u} T) (reduceSyncDA_spec.{u} T).1
  | ⟨.count, .stable, .strong⟩, _ =>
    (syncToLiberal (reduceSyncDA.{u} T) (reduceSyncDA_spec.{u} T).1).weakToStrong
      (syncToLiberal_spec _ _).1
  | ⟨.exist, .stable, .weak⟩, _ =>
    syncToLiberal (reduceSyncdA.{u} T) (reduceSyncdA_spec.{u} T).1
  | ⟨.exist, .stable, .strong⟩, _ =>
    (syncToLiberal (reduceSyncdA.{u} T) (reduceSyncdA_spec.{u} T).1).weakToStrong
      (syncToLiberal_spec _ _).1
  | ⟨.count, .halt, .weak⟩, _ =>
    syncToLiberal (reduceSyncDa.{u} T) (reduceSyncDa_spec.{u} T).1
  | ⟨.count, .halt, .strong⟩, _ =>
    (syncToLiberal (reduceSyncDa.{u} T) (reduceSyncDa_spec.{u} T).1).weakToStrong
      (syncToLiberal_spec _ _).1
  | ⟨.exist, .halt, _⟩, hcls => False.elim (hcls ⟨rfl, rfl⟩)

/-- **Theorem `thm:reduction`** (`main.tex:257-261`, semantic reduction): for every non-trivial
equivalence class `xyz ∈ {d, D}{a, A}{f, F}` (`xy ≠ da`) and every Turing machine `T`,
`reduceTM cls hcls T` is an `xyz`-distributed automaton whose language is nonempty iff `T` halts
on the blank tape. -/
theorem thm_reduction (cls : EquivClass) (hcls : cls.isNonTrivial)
    (T : TuringMachine.{uQ, uΓ}) :
    (reduceTM.{u} cls hcls T).InClass cls.toAutomatonClass ∧
    ((reduceTM.{u} cls hcls T).language.Nonempty ↔ T.HaltsOnBlankTape) := by
  rcases cls with ⟨det, acc, fair⟩
  cases det <;> cases acc <;> cases fair
  · exact False.elim (hcls ⟨rfl, rfl⟩)
  · exact False.elim (hcls ⟨rfl, rfl⟩)
  · have hs := syncToLiberal_spec (reduceSyncdA.{u} T) (reduceSyncdA_spec.{u} T).1
    refine ⟨hs.1, ?_⟩
    dsimp only [reduceTM, reduceLabel]
    rw [hs.2]; exact (reduceSyncdA_spec.{u} T).2
  · have hs := syncToLiberal_spec (reduceSyncdA.{u} T) (reduceSyncdA_spec.{u} T).1
    refine ⟨RestrictedAutomaton.weakToStrong_inClass _ hs.1, ?_⟩
    dsimp only [reduceTM, reduceLabel]
    rw [RestrictedAutomaton.weakToStrong_language, hs.2]; exact (reduceSyncdA_spec.{u} T).2
  · have hs := syncToLiberal_spec (reduceSyncDa.{u} T) (reduceSyncDa_spec.{u} T).1
    refine ⟨hs.1, ?_⟩
    dsimp only [reduceTM, reduceLabel]
    rw [hs.2]; exact (reduceSyncDa_spec.{u} T).2
  · have hs := syncToLiberal_spec (reduceSyncDa.{u} T) (reduceSyncDa_spec.{u} T).1
    refine ⟨RestrictedAutomaton.weakToStrong_inClass _ hs.1, ?_⟩
    dsimp only [reduceTM, reduceLabel]
    rw [RestrictedAutomaton.weakToStrong_language, hs.2]; exact (reduceSyncDa_spec.{u} T).2
  · have hs := syncToLiberal_spec (reduceSyncDA.{u} T) (reduceSyncDA_spec.{u} T).1
    refine ⟨hs.1, ?_⟩
    dsimp only [reduceTM, reduceLabel]
    rw [hs.2]; exact (reduceSyncDA_spec.{u} T).2
  · have hs := syncToLiberal_spec (reduceSyncDA.{u} T) (reduceSyncDA_spec.{u} T).1
    refine ⟨RestrictedAutomaton.weakToStrong_inClass _ hs.1, ?_⟩
    dsimp only [reduceTM, reduceLabel]
    rw [RestrictedAutomaton.weakToStrong_language, hs.2]; exact (reduceSyncDA_spec.{u} T).2

/-! ### Part 2: Constant Encodings of Fixed Recognizer Automata -/

private noncomputable def constCard {Λ Q : Type} (M : DistributedMachine Λ Q) : ℕ :=
  (have := M.finiteQ; Finite.exists_equiv_fin Q).choose

private noncomputable def constEquivQ {Λ Q : Type} (M : DistributedMachine Λ Q) :
    Q ≃ Fin (constCard M) :=
  (have := M.finiteQ; Finite.exists_equiv_fin Q).choose_spec.some

private theorem constCard_pos {Λ Q : Type} (M : DistributedMachine Λ Q) {nΛ : ℕ}
    (eΛ : Λ ≃ Fin nΛ) (hΛ : 0 < nΛ) : 0 < constCard M :=
  Fin.pos (constEquivQ M (M.init (eΛ.symm ⟨0, hΛ⟩)))

private noncomputable def encodeConstMachine {Λ Q : Type} (M : DistributedMachine Λ Q) {nΛ : ℕ}
    (eΛ : Λ ≃ Fin nΛ) : EncodedMachine :=
  let eQ := constEquivQ M
  let nQ := constCard M
  { numQ := nQ
    numΛ := nΛ
    beta := M.beta
    initTable := List.ofFn fun l : Fin nΛ ↦ (eQ (M.init (eΛ.symm l))).val
    acceptTable := List.ofFn fun q : Fin nQ ↦
      @decide (eQ.symm q ∈ M.accept) (Classical.propDecidable _)
    rejectTable := List.ofFn fun q : Fin nQ ↦
      @decide (eQ.symm q ∈ M.reject) (Classical.propDecidable _)
    deltaTable := List.ofFn fun q : Fin nQ ↦
      List.ofFn fun nc : Fin ((M.beta + 1) ^ nQ) ↦
        (eQ (M.delta (eQ.symm q) fun q' ↦ decodeNbhd M.beta nQ nc.val (eQ q'))).val }

private theorem encodeConstMachine_wellFormed {Λ Q : Type} (M : DistributedMachine Λ Q) {nΛ : ℕ}
    (eΛ : Λ ≃ Fin nΛ) (hΛ : 0 < nΛ) : (encodeConstMachine M eΛ).WellFormed where
  numQ_pos := constCard_pos M eΛ hΛ
  beta_pos := M.beta_pos
  initTable_length := List.length_ofFn
  initTable_lt x hx := by
    rw [encodeConstMachine] at hx
    rcases List.mem_ofFn.mp hx with ⟨l, rfl⟩
    exact (constEquivQ M _).isLt
  acceptTable_length := List.length_ofFn
  rejectTable_length := List.length_ofFn
  disjoint_accept_reject q := by
    let eQ := constEquivQ M
    let nQ := constCard M
    let q' : Fin nQ := q
    change ¬ ((List.ofFn fun x : Fin nQ ↦
        @decide (eQ.symm x ∈ M.accept) (Classical.propDecidable _)).getD q'.val false = true ∧
      (List.ofFn fun x : Fin nQ ↦
        @decide (eQ.symm x ∈ M.reject) (Classical.propDecidable _)).getD q'.val false = true)
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_ofFn, List.getElem?_ofFn]
    simp only [q'.isLt, ↓reduceDIte, Option.getD_some, decide_eq_true_eq]
    rintro ⟨ha, hr⟩
    exact Set.disjoint_left.mp M.disjoint_accept_reject ha hr
  deltaTable_length := List.length_ofFn
  deltaTable_spec row hrow := by
    rw [encodeConstMachine] at hrow
    rcases List.mem_ofFn.mp hrow with ⟨q, rfl⟩
    refine ⟨List.length_ofFn, fun x hx ↦ ?_⟩
    rcases List.mem_ofFn.mp hx with ⟨nc, rfl⟩
    exact (constEquivQ M _).isLt

private noncomputable def encodeConstMachine_iso {Λ Q : Type} (M : DistributedMachine Λ Q)
    {nΛ : ℕ} (eΛ : Λ ≃ Fin nΛ) (hΛ : 0 < nΛ) :
    M.Iso ((encodeConstMachine M eΛ).toMachine (encodeConstMachine_wellFormed M eΛ hΛ)) where
  eΛ := eΛ
  eQ := constEquivQ M
  map_beta := rfl
  map_init l := by
    apply Fin.ext
    rw [EncodedMachine.toMachine_init_val]
    simp only [encodeConstMachine, List.getElem_ofFn, Fin.eta]
    change (constEquivQ M (M.init l)).val = (constEquivQ M (M.init (eΛ.symm (eΛ l)))).val
    rw [Equiv.symm_apply_apply]
  map_delta q N₁ N₂ hN := by
    let N₂' : Fin (constCard M) → Fin (M.beta + 1) := N₂
    let q₂ : Fin (encodeConstMachine M eΛ).numQ := constEquivQ M q
    have hval := EncodedMachine.toMachine_delta_val
      (encodeConstMachine_wellFormed M eΛ hΛ) q₂ N₂
    apply Fin.ext
    change (constEquivQ M (M.delta q N₁)).val =
      (((encodeConstMachine M eΛ).toMachine
        (encodeConstMachine_wellFormed M eΛ hΛ)).delta q₂ N₂).val
    rw [hval]
    simp only [encodeConstMachine, List.getElem_ofFn]
    change (constEquivQ M (M.delta q N₁)).val =
      (constEquivQ M (M.delta ((constEquivQ M).symm (constEquivQ M q))
        (fun q' ↦ decodeNbhd M.beta (constCard M) (encodeNbhd M.beta N₂') (constEquivQ M q')))).val
    rw [Equiv.symm_apply_apply, decodeNbhd_encodeNbhd]
    congr 3
    funext q'
    exact Fin.ext (hN q')
  map_accept q := by
    let eQ := constEquivQ M
    let nQ := constCard M
    have hlt : (eQ q).val < nQ := (eQ q).isLt
    change q ∈ M.accept ↔
      (List.ofFn fun x : Fin nQ ↦
        @decide (eQ.symm x ∈ M.accept) (Classical.propDecidable _)).getD (eQ q).val false = true
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    simp only [hlt, ↓reduceDIte, Option.getD_some, Fin.eta, Equiv.symm_apply_apply,
      decide_eq_true_eq]
  map_reject q := by
    let eQ := constEquivQ M
    let nQ := constCard M
    have hlt : (eQ q).val < nQ := (eQ q).isLt
    change q ∈ M.reject ↔
      (List.ofFn fun x : Fin nQ ↦
        @decide (eQ.symm x ∈ M.reject) (Classical.propDecidable _)).getD (eQ q).val false = true
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    simp only [hlt, ↓reduceDIte, Option.getD_some, Fin.eta, Equiv.symm_apply_apply,
      decide_eq_true_eq]

/-- Constant `EncodedMachine` representing the `DA$f` recognizer `nlgAut`. -/
noncomputable def encNlgAut : EncodedMachine :=
  encodeConstMachine nlgAut.{0}.machine zmod3EquivFin3

/-- Constant `EncodedMachine` representing the `dA$f` recognizer `nqlgAut`. -/
noncomputable def encNqlgAut : EncodedMachine :=
  encodeConstMachine nqlgAut.{0}.machine zmod3EquivFin3

/-- Constant `EncodedMachine` representing the `Da$f` recognizer `snowballAut`. -/
noncomputable def encSnowballAut : EncodedMachine :=
  encodeConstMachine snowballAut.{0}.machine sfLabelEquivFin12

/-! ### Part 3: Primitive-Recursive Reduction and Undecidability -/

private theorem liberal_strong_of_weak {Λ Q : Type} {M : DistributedMachine Λ Q}
    (hcons : IsConsistentOn M (stdScheduler.{0} .liberal .weak) Set.univ) :
    IsConsistentOn M (stdScheduler.{0} .liberal .strong) Set.univ ∧
    ∀ G : LabelledGraph.{0} Λ,
      (∀ σ ∈ (stdScheduler.{0} .liberal .strong).fair G,
        IsAcceptingRun M (inducedRun M G σ)) ↔
      (∀ σ ∈ (stdScheduler.{0} .liberal .weak).fair G,
        IsAcceptingRun M (inducedRun M G σ)) := by
  refine ⟨?_, fun G ↦ ?_⟩
  · rw [isConsistentOn_iff] at hcons ⊢
    intro G hG
    rcases hcons G hG with hacc | hrej
    · exact Or.inl fun σ hσ ↦ hacc σ (strongFair_subset_weakFair .liberal G hσ)
    · exact Or.inr fun σ hσ ↦ hrej σ (strongFair_subset_weakFair .liberal G hσ)
  · constructor
    · intro hstrong
      rcases (isConsistentOn_iff _ _ _).mp hcons G (Set.mem_univ G) with hacc | hrej
      · exact hacc
      · exfalso
        obtain ⟨σ, hσ⟩ := stdScheduler_fair_nonempty .liberal .strong G
        exact not_acceptingRun_and_rejectingRun M (hstrong σ hσ)
          (hrej σ (strongFair_subset_weakFair .liberal G hσ))
    · intro hweak σ hσ
      exact hweak σ (strongFair_subset_weakFair .liberal G hσ)

private theorem headMachine_nqlg_consistent_aux (T : TuringMachine.{0, 0})
    (G : LabelledGraph.{0} (ZMod 3)) (hG : IsNQLG G) :
    IsAcceptingRun (headMachine T.toFin) (syncRun (headMachine T.toFin) G) ∨
      IsRejectingRun (headMachine T.toFin) (syncRun (headMachine T.toFin) G) := by
  rcases (isNQLG_iff G).mp hG with ⟨m, hm, layer, hlab, hedge, hpred, hsucc⟩
  have hbisim := headMachine_nqlg_bisim T.toFin hm layer hlab hedge hpred hsucc
  by_cases hh : T.toFin.HaltsWithinCells m
  · left
    rcases (isAcceptingRun_iff _ _).mp ((headMachine_path_spec T.toFin hm).1 hh) with ⟨I, hI⟩
    exact (isAcceptingRun_iff _ _).mpr
      ⟨I, fun t ht v ↦ by rw [hbisim t v]; exact hI t ht (headPathV hm (layer v))⟩
  · right
    rcases (isRejectingRun_iff _ _).mp ((headMachine_path_spec T.toFin hm).2 hh) with ⟨I, hI⟩
    exact (isRejectingRun_iff _ _).mpr
      ⟨I, fun t ht v ↦ by rw [hbisim t v]; exact hI t ht (headPathV hm (layer v))⟩

private theorem detHeadMachine_nqlg_mem_iff (T : TuringMachine.{0, 0}) {nQ : ℕ}
    (eQ : T.Q ≃ Fin nQ) {G : LabelledGraph.{0} (ZMod 3)} (hG : IsNQLG G) :
    IsAcceptingRun (detHeadMachine T eQ) (syncRun (detHeadMachine T eQ) G) ↔
      G ∈ (headAutNQLG.{0} T).language := by
  rcases (isNQLG_iff G).mp hG with ⟨m, hm, layer, hlab, hedge, hpred, hsucc⟩
  rw [(headAutNQLG_spec.{0} T).2 G m hm layer hlab hedge hpred hsucc,
    ← T.toFin_haltsWithinCells_iff m, detHeadMachine_nqlg_accept_iff T eQ hG]
  have hbisim := headMachine_nqlg_bisim T.toFin hm layer hlab hedge hpred hsucc
  constructor
  · intro hacc; by_contra hno
    have hrej := (headMachine_path_spec T.toFin hm).2 hno
    rcases (isAcceptingRun_iff _ _).mp hacc with ⟨I₁, hI₁⟩
    rcases (isRejectingRun_iff _ _).mp hrej with ⟨I₂, hI₂⟩
    obtain ⟨v⟩ := G.connected.nonempty
    have h1 := hI₁ (max I₁ I₂) (le_max_left _ _) v
    have h2 := hI₂ (max I₁ I₂) (le_max_right _ _) (headPathV hm (layer v))
    rw [hbisim] at h1
    exact Set.disjoint_left.mp (headMachine T.toFin).disjoint_accept_reject h1 h2
  · intro hh
    rcases (isAcceptingRun_iff _ _).mp ((headMachine_path_spec T.toFin hm).1 hh) with ⟨I, hI⟩
    exact (isAcceptingRun_iff _ _).mpr
      ⟨I, fun t ht v ↦ by rw [hbisim t v]; exact hI t ht (headPathV hm (layer v))⟩

private noncomputable def detHeadOnNqlg (T : TuringMachine.{0, 0}) {nQ : ℕ} (eQ : T.Q ≃ Fin nQ) :
    RestrictedAutomaton.{0} (ZMod 3) nqlgAut.{0}.language where
  Q := HeadState T
  machine := detHeadMachine T eQ
  scheduler := stdScheduler .sync .weak
  consistent := by
    rw [isConsistentOn_sync_iff]
    intro G hG
    have hNQLG : IsNQLG G := by rwa [nqlgAut_spec.{0}.2] at hG
    rw [detHeadMachine_nqlg_accept_iff T eQ hNQLG, detHeadMachine_nqlg_reject_iff T eQ hNQLG]
    exact headMachine_nqlg_consistent_aux T G hNQLG

private theorem detHeadOnNqlg_spec (T : TuringMachine.{0, 0}) {nQ : ℕ} (eQ : T.Q ≃ Fin nQ) :
    (detHeadOnNqlg T eQ).InClass ⟨.exist, .stable, .sync, .weak⟩ ∧
    (detHeadOnNqlg T eQ).language = (headAutNQLG.{0} T).language := by
  refine ⟨?_, ?_⟩
  · rw [RestrictedAutomaton.inClass_iff, machineMatchesClass_iff]
    exact ⟨⟨((machineMatchesClass_iff _ _ _).mp (detHeadMachine_matchesClass T eQ)).1,
      machineMatchesAcc_stable _⟩, rfl⟩
  · ext G
    rw [RestrictedAutomaton.mem_language_iff,
      RestrictedAutomaton.accepts_iff_of_sync (fair := .weak) rfl]
    dsimp only [detHeadOnNqlg]
    rw [nqlgAut_spec.{0}.2]
    simp only [Set.mem_ofPred_eq]
    by_cases hG : IsNQLG G
    · simp only [hG, true_and]
      exact detHeadMachine_nqlg_mem_iff T eQ hG
    · simp only [hG, false_and, false_iff]
      intro hmem
      exact hG ((RestrictedAutomaton.accepts_iff _ _).mp
        ((RestrictedAutomaton.mem_language_iff (headAutNQLG.{0} T) G).mp hmem)).1

private noncomputable def detHeadOnNlg (T : TuringMachine.{0, 0}) {nQ : ℕ} (eQ : T.Q ≃ Fin nQ) :
    RestrictedAutomaton.{0} (ZMod 3) nlgAut.{0}.language where
  Q := HeadState T
  machine := (detHeadMachine T eQ).raiseBeta2
  scheduler := stdScheduler .sync .weak
  consistent := by
    rw [isConsistentOn_sync_iff]
    intro G hG
    have hNLG : IsNLG G := by rwa [nlgAut_spec.{0}.2] at hG
    have hrun : syncRun (detHeadMachine T eQ).raiseBeta2 G = syncRun (detHeadMachine T eQ) G := by
      funext t v
      rw [syncRun_eq_inducedRun, syncRun_eq_inducedRun]
      exact (detHeadMachine T eQ).raiseBeta2_inducedRun G _ t v
    have hcon := headMachine_nqlg_consistent_aux T G hNLG.isNQLG
    rw [← detHeadMachine_nqlg_accept_iff T eQ hNLG.isNQLG,
      ← detHeadMachine_nqlg_reject_iff T eQ hNLG.isNQLG] at hcon
    simp only [isAcceptingRun_iff, isRejectingRun_iff, hrun,
      DistributedMachine.raiseBeta2_mem_accept_iff,
      DistributedMachine.raiseBeta2_mem_reject_iff] at hcon ⊢
    exact hcon

private theorem detHeadOnNlg_spec (T : TuringMachine.{0, 0}) {nQ : ℕ} (eQ : T.Q ≃ Fin nQ) :
    (detHeadOnNlg T eQ).InClass ⟨.count, .stable, .sync, .weak⟩ ∧
    (detHeadOnNlg T eQ).language = (headAutNLG.{0} T).language := by
  refine ⟨?_, ?_⟩
  · rw [RestrictedAutomaton.inClass_iff]
    exact ⟨(detHeadMachine T eQ).raiseBeta2_matchesClass (machineMatchesAcc_stable _), rfl⟩
  · ext G
    rw [RestrictedAutomaton.mem_language_iff,
      RestrictedAutomaton.accepts_iff_of_sync (fair := .weak) rfl]
    dsimp only [detHeadOnNlg]
    rw [nlgAut_spec.{0}.2]
    simp only [Set.mem_ofPred_eq]
    by_cases hG : IsNLG G
    · simp only [hG, true_and]
      have hrun : syncRun (detHeadMachine T eQ).raiseBeta2 G = syncRun (detHeadMachine T eQ) G := by
        funext t v
        rw [syncRun_eq_inducedRun, syncRun_eq_inducedRun]
        exact (detHeadMachine T eQ).raiseBeta2_inducedRun G _ t v
      have heq_acc : IsAcceptingRun (detHeadMachine T eQ).raiseBeta2
          (syncRun (detHeadMachine T eQ).raiseBeta2 G) ↔
          IsAcceptingRun (detHeadMachine T eQ) (syncRun (detHeadMachine T eQ) G) := by
        simp only [isAcceptingRun_iff, hrun, DistributedMachine.raiseBeta2_mem_accept_iff]
      change IsAcceptingRun (detHeadMachine T eQ).raiseBeta2
        (syncRun (detHeadMachine T eQ).raiseBeta2 G) ↔ _
      rw [heq_acc, detHeadMachine_nqlg_mem_iff T eQ hG.isNQLG]
      rcases (isNLG_iff G).mp hG with ⟨m, hm, e, hadj, hlab⟩
      rw [(headAutNLG_spec.{0} T).2 G m hm e hadj hlab]
      exact (headAutNQLG_spec.{0} T).2 G m hm e.symm
        (fun v ↦ by simpa only [Equiv.apply_symm_apply] using hlab (e.symm v))
        (fun u w hwu ↦ (hadj (e.symm u) (e.symm w)).mp
          (by simpa only [Equiv.apply_symm_apply] using hwu))
        (fun v hv ↦ ⟨e ⟨(e.symm v).val - 1, by omega⟩, by
          have h1 := (hadj (e.symm v) ⟨(e.symm v).val - 1, by omega⟩).mpr
            (Or.inr (by dsimp only []; omega))
          simpa only [Equiv.apply_symm_apply] using h1,
          by simp only [Equiv.symm_apply_apply]; omega⟩)
        (fun v hv ↦ ⟨e ⟨(e.symm v).val + 1, hv⟩, by
          have h1 := (hadj (e.symm v) ⟨(e.symm v).val + 1, hv⟩).mpr (Or.inl rfl)
          simpa only [Equiv.apply_symm_apply] using h1,
          by simp only [Equiv.symm_apply_apply]⟩)
    · simp only [hG, false_and, false_iff]
      intro hmem
      exact hG ((RestrictedAutomaton.accepts_iff _ _).mp
        ((RestrictedAutomaton.mem_language_iff (headAutNLG.{0} T) G).mp hmem)).1

private noncomputable def detHeadOnSnowball (T : TuringMachine.{0, 0}) {nQ : ℕ}
    (eQ : T.Q ≃ Fin nQ) :
    RestrictedAutomaton.{0} SFLabel snowballAut.{0}.language where
  Q := HeadState T
  machine := (detHeadMachine T eQ).liftSF
  scheduler := stdScheduler .sync .weak
  consistent := by
    rw [isConsistentOn_sync_iff]
    intro G hG
    have hSF : IsSFNLG G := snowballAut_spec.{0}.2 hG
    have hrun : syncRun (detHeadMachine T eQ).liftSF G =
        syncRun (detHeadMachine T eQ) (G.mapLabel Prod.fst) :=
      funext fun t ↦ funext fun v ↦ (detHeadMachine T eQ).liftSF_syncRun G t v
    have hNQLG : IsNQLG (G.mapLabel Prod.fst) := ((isSFNLG_iff G).mp hSF).isNQLG
    have hcon := headMachine_nqlg_consistent_aux T (G.mapLabel Prod.fst) hNQLG
    rw [← detHeadMachine_nqlg_accept_iff T eQ hNQLG,
      ← detHeadMachine_nqlg_reject_iff T eQ hNQLG] at hcon
    rw [isAcceptingRun_iff, isRejectingRun_iff] at hcon ⊢
    simp only [hrun, DistributedMachine.liftSF_mem_accept_iff,
      DistributedMachine.liftSF_mem_reject_iff]
    exact hcon

private theorem detHeadOnSnowball_spec (T : TuringMachine.{0, 0}) {nQ : ℕ}
    (eQ : T.Q ≃ Fin nQ) :
    (detHeadOnSnowball T eQ).InClass ⟨.count, .halt, .sync, .weak⟩ ∧
    (detHeadOnSnowball T eQ).language = snowballAut.{0}.language ∩ (headAutSFNLG.{0} T).language :=
    by
  refine ⟨?_, ?_⟩
  · rw [RestrictedAutomaton.inClass_iff]
    exact ⟨(detHeadMachine T eQ).liftSF_matchesClass
      ((machineMatchesClass_iff _ _ _).mp (detHeadMachine_matchesClass T eQ)).2, rfl⟩
  · ext G
    rw [Set.mem_inter_iff, RestrictedAutomaton.mem_language_iff,
      RestrictedAutomaton.accepts_iff_of_sync (fair := .weak) rfl]
    refine and_congr_right fun hSnow ↦ ?_
    have hSF : IsSFNLG G := snowballAut_spec.{0}.2 hSnow
    have hNLG : IsNLG (G.mapLabel Prod.fst) := (isSFNLG_iff G).mp hSF
    have hrun : syncRun (detHeadMachine T eQ).liftSF G =
        syncRun (detHeadMachine T eQ) (G.mapLabel Prod.fst) :=
      funext fun t ↦ funext fun v ↦ (detHeadMachine T eQ).liftSF_syncRun G t v
    have heq_acc : IsAcceptingRun (detHeadMachine T eQ).liftSF
        (syncRun (detHeadMachine T eQ).liftSF G) ↔
        IsAcceptingRun (detHeadMachine T eQ) (syncRun (detHeadMachine T eQ) (G.mapLabel Prod.fst))
        := by
      rw [isAcceptingRun_iff, isAcceptingRun_iff]
      simp only [hrun, DistributedMachine.liftSF_mem_accept_iff]
      exact Iff.rfl
    change IsAcceptingRun (detHeadMachine T eQ).liftSF
      (syncRun (detHeadMachine T eQ).liftSF G) ↔ _
    rw [heq_acc, detHeadMachine_nqlg_mem_iff T eQ hNLG.isNQLG]
    rcases (isNLG_iff _).mp hNLG with ⟨m, hm, e, hadj, hlab⟩
    rw [(headAutSFNLG_spec.{0} T).2 G m hm e hadj hlab]
    exact (headAutNQLG_spec.{0} T).2 (G.mapLabel Prod.fst) m hm e.symm
      (fun v ↦ by simpa only [Equiv.apply_symm_apply] using hlab (e.symm v))
      (fun u w hwu ↦ (hadj (e.symm u) (e.symm w)).mp
        (by simpa only [Equiv.apply_symm_apply] using hwu))
      (fun v hv ↦ ⟨e ⟨(e.symm v).val - 1, by omega⟩, by
        have h1 := (hadj (e.symm v) ⟨(e.symm v).val - 1, by omega⟩).mpr
          (Or.inr (by dsimp only []; omega))
        simpa only [Equiv.apply_symm_apply] using h1,
        by simp only [Equiv.symm_apply_apply]; omega⟩)
      (fun v hv ↦ ⟨e ⟨(e.symm v).val + 1, hv⟩, by
        have h1 := (hadj (e.symm v) ⟨(e.symm v).val + 1, hv⟩).mpr (Or.inl rfl)
        simpa only [Equiv.apply_symm_apply] using h1,
        by simp only [Equiv.symm_apply_apply]⟩)

/-- Primitive-recursive reduction mapping a partial recursive code `c` to an `EncodedMachine`
for any non-trivial equivalence class `cls ∈ {DAf, DAF, dAf, dAF, Daf, DaF}`. -/
noncomputable def encodeReduction (cls : EquivClass) (hcls : cls.isNonTrivial)
    (c : Nat.Partrec.Code) : EncodedMachine :=
  match cls, hcls with
  | ⟨.count, .stable, _⟩, _ =>
    (encNlgAut.prodStable
      (encodeHeadMachine (Turing.TM0.Universal.input (Encodable.encode c))).raiseBeta2).syncStable
  | ⟨.exist, .stable, _⟩, _ =>
    (encNqlgAut.prodStable
      (encodeHeadMachine (Turing.TM0.Universal.input (Encodable.encode c)))).syncStable
  | ⟨.count, .halt, _⟩, _ =>
    (encSnowballAut.prodHalt
      (encodeHeadMachine (Turing.TM0.Universal.input (Encodable.encode c))).liftSF).syncHalt
  | ⟨.exist, .halt, _⟩, hcls => False.elim (hcls ⟨rfl, rfl⟩)

/-- `encodeReduction cls hcls` is primitive recursive for every non-trivial equivalence class. -/
theorem primrec_encodeReduction (cls : EquivClass) (hcls : cls.isNonTrivial) :
    Primrec (encodeReduction cls hcls) := by
  have hw : Primrec fun c : Nat.Partrec.Code ↦
      Turing.TM0.Universal.input (Encodable.encode c) :=
    Turing.TM0.Universal.primrec_input.comp Primrec.encode
  have hh : Primrec fun c : Nat.Partrec.Code ↦
      encodeHeadMachine (Turing.TM0.Universal.input (Encodable.encode c)) :=
    primrec_encodeHeadMachine.comp hw
  rcases cls with ⟨det, acc, fair⟩
  cases det <;> cases acc
  · exact False.elim (hcls ⟨rfl, rfl⟩)
  · exact (EncodedMachine.primrec_syncStable.comp
      (EncodedMachine.primrec_prodStable.comp (Primrec.const encNqlgAut) hh)).of_eq fun _ ↦ rfl
  · exact (EncodedMachine.primrec_syncHalt.comp
      (EncodedMachine.primrec_prodHalt.comp (Primrec.const encSnowballAut)
        (EncodedMachine.primrec_liftSF.comp hh))).of_eq fun _ ↦ rfl
  · exact (EncodedMachine.primrec_syncStable.comp
      (EncodedMachine.primrec_prodStable.comp (Primrec.const encNlgAut)
        (EncodedMachine.primrec_raiseBeta2.comp hh))).of_eq fun _ ↦ rfl

private theorem encodeReduction_finish {Λ Q_sync Q_lib : Type}
    {det : Detection} {acc : Acceptance} (fair : Fairness)
    {M_sync : DistributedMachine Λ Q_sync} {M_lib : DistributedMachine Λ Q_lib}
    {e : EncodedMachine} {L : Set (LabelledGraph.{0} Λ)} {P : Prop}
    (hwf : e.WellFormed) (hiso : M_lib.Iso (e.toMachine hwf))
    (hcls : MachineMatchesClass M_lib det acc)
    (hcons : IsConsistentOn M_lib (stdScheduler.{0} .liberal .weak) Set.univ)
    (hsync_iff : ∀ G : LabelledGraph.{0} Λ,
      (∀ σ ∈ (stdScheduler.{0} .liberal .weak).fair G,
        IsAcceptingRun M_lib (inducedRun M_lib G σ)) ↔
      IsAcceptingRun M_sync (syncRun M_sync G))
    (hprod_iff : ∀ G : LabelledGraph.{0} Λ,
      (∀ σ ∈ (stdScheduler.{0} .sync .weak).fair G,
        IsAcceptingRun M_sync (inducedRun M_sync G σ)) ↔ G ∈ L)
    (hlang : (∃ G : LabelledGraph.{0} Λ, G ∈ L) ↔ P) :
    IsValidAutomaton ⟨det, acc, fair⟩ e ∧
    (¬ LanguageEmpty ⟨det, acc, fair⟩ e ↔ P) := by
  have hnonempty : (∃ G : LabelledGraph.{0} Λ,
      ∀ σ ∈ (stdScheduler.{0} .liberal .weak).fair G,
        IsAcceptingRun M_lib (inducedRun M_lib G σ)) ↔ P := by
    rw [← hlang]
    refine exists_congr fun G ↦ ?_
    rw [hsync_iff G, ← hprod_iff G, syncRun_eq_inducedRun]
    constructor
    · intro h σ hσ; rw [sync_fair_eq_syncSchedule .weak G hσ]; exact h
    · intro h; exact h (syncSchedule G) (syncSchedule_mem_fair .weak G)
  cases fair with
  | weak =>
    refine ⟨isValidAutomaton_of_iso hwf hiso hcls hcons, ?_⟩
    rw [not_languageEmpty_iff_of_iso hwf hiso]
    exact hnonempty
  | strong =>
    have hstr := liberal_strong_of_weak hcons
    refine ⟨isValidAutomaton_of_iso hwf hiso hcls hstr.1, ?_⟩
    rw [not_languageEmpty_iff_of_iso hwf hiso]
    exact (exists_congr hstr.2).trans hnonempty

private theorem encodeReduction_DA_spec (fair : Fairness) (c : Nat.Partrec.Code) :
    IsValidAutomaton ⟨.count, .stable, fair⟩
      (encodeReduction ⟨.count, .stable, fair⟩ (by simp [EquivClass.isNonTrivial]) c) ∧
    (¬ LanguageEmpty ⟨.count, .stable, fair⟩
      (encodeReduction ⟨.count, .stable, fair⟩ (by simp [EquivClass.isNonTrivial]) c) ↔
      (c.eval 0).Dom) := by
  set w := Turing.TM0.Universal.input (Encodable.encode c)
  set T := foldedTM Turing.TM0.Universal.M₀' w
  set eQ := foldedStateEquiv w.length
  let A₂ := detHeadOnNlg T eQ
  have hA₂ := detHeadOnNlg_spec T eQ
  have hprod := prodStableMachine_spec nlgAut.{0} A₂ nlgAut_spec.{0}.1 hA₂.1
  have hsync := syncStableMachine_spec (prodStableMachine nlgAut.{0}.machine A₂.machine)
    ((machineMatchesClass_iff _ _ _).mp hprod.1).1 hprod.2.1
  let eH := encodeHeadMachine w
  have hw1 : encNlgAut.WellFormed :=
    encodeConstMachine_wellFormed nlgAut.{0}.machine zmod3EquivFin3 (by omega)
  have hw2 : eH.raiseBeta2.WellFormed :=
    EncodedMachine.raiseBeta2_wellFormed (encodeHeadMachine_wellFormed w)
  have hΛ : encNlgAut.numΛ = eH.raiseBeta2.numΛ := by
    rw [EncodedMachine.raiseBeta2_numΛ]
    exact (encodeHeadMachine_numΛ w).symm
  have hwP : (encNlgAut.prodStable eH.raiseBeta2).WellFormed :=
    EncodedMachine.prodStable_wellFormed hw1 hw2 hΛ
  have hwS : (encNlgAut.prodStable eH.raiseBeta2).syncStable.WellFormed :=
    EncodedMachine.syncStable_wellFormed hwP
  let i1 := encodeConstMachine_iso nlgAut.{0}.machine zmod3EquivFin3 (by omega)
  let i2 := EncodedMachine.raiseBeta2_iso (encodeHeadMachine_wellFormed w)
    (encodeHeadMachine_iso w)
  let iP := EncodedMachine.prodStable_iso hw1 hw2 i1 i2 hΛ fun z ↦ by
    rw [EncodedMachine.raiseBeta2_iso_eΛ, encodeHeadMachine_iso_eΛ]; rfl
  let iS := EncodedMachine.syncStable_iso hwP iP
  have hlang : (∃ G : LabelledGraph.{0} (ZMod 3),
      G ∈ nlgAut.{0}.language ∩ A₂.language) ↔ (c.eval 0).Dom := by
    rw [← Denumerable.ofNat_encode c, ← Turing.TM0.Universal.eval_dom_iff (Encodable.encode c),
      ← foldedTM_haltsOnBlankTape_iff Turing.TM0.Universal.M₀' w, hA₂.2]
    have hr := (reduceSyncDA_spec.{0} T).2
    have hli := lem_intersection nlgAut.{0}
      ((headAutNLG.{0} T).castDomain nlgAut_spec.{0}.2.symm)
      nlgAut_spec.{0}.1
      ((headAutNLG.{0} T).castDomain_inClass nlgAut_spec.{0}.2.symm (headAutNLG_spec.{0} T).1)
    change (intersectAutomaton _ _ _ _).language.Nonempty ↔ _ at hr
    rw [hli.2, RestrictedAutomaton.castDomain_language] at hr
    exact hr
  dsimp only [encodeReduction]
  exact encodeReduction_finish fair hwS iS hsync.1 hsync.2.1 hsync.2.2 hprod.2.2 hlang

private theorem encodeReduction_dA_spec (fair : Fairness) (c : Nat.Partrec.Code) :
    IsValidAutomaton ⟨.exist, .stable, fair⟩
      (encodeReduction ⟨.exist, .stable, fair⟩ (by simp [EquivClass.isNonTrivial]) c) ∧
    (¬ LanguageEmpty ⟨.exist, .stable, fair⟩
      (encodeReduction ⟨.exist, .stable, fair⟩ (by simp [EquivClass.isNonTrivial]) c) ↔
      (c.eval 0).Dom) := by
  set w := Turing.TM0.Universal.input (Encodable.encode c)
  set T := foldedTM Turing.TM0.Universal.M₀' w
  set eQ := foldedStateEquiv w.length
  let A₂ := detHeadOnNqlg T eQ
  have hA₂ := detHeadOnNqlg_spec T eQ
  have hprod := prodStableMachine_spec nqlgAut.{0} A₂ nqlgAut_spec.{0}.1 hA₂.1
  have hsync := syncStableMachine_spec (prodStableMachine nqlgAut.{0}.machine A₂.machine)
    ((machineMatchesClass_iff _ _ _).mp hprod.1).1 hprod.2.1
  let eH := encodeHeadMachine w
  have hw1 : encNqlgAut.WellFormed :=
    encodeConstMachine_wellFormed nqlgAut.{0}.machine zmod3EquivFin3 (by omega)
  have hw2 : eH.WellFormed := encodeHeadMachine_wellFormed w
  have hΛ : encNqlgAut.numΛ = eH.numΛ := (encodeHeadMachine_numΛ w).symm
  have hwP : (encNqlgAut.prodStable eH).WellFormed :=
    EncodedMachine.prodStable_wellFormed hw1 hw2 hΛ
  have hwS : (encNqlgAut.prodStable eH).syncStable.WellFormed :=
    EncodedMachine.syncStable_wellFormed hwP
  let i1 := encodeConstMachine_iso nqlgAut.{0}.machine zmod3EquivFin3 (by omega)
  let i2 := encodeHeadMachine_iso w
  let iP := EncodedMachine.prodStable_iso hw1 hw2 i1 i2 hΛ fun z ↦ by
    rw [encodeHeadMachine_iso_eΛ]; rfl
  let iS := EncodedMachine.syncStable_iso hwP iP
  have hlang : (∃ G : LabelledGraph.{0} (ZMod 3),
      G ∈ nqlgAut.{0}.language ∩ A₂.language) ↔ (c.eval 0).Dom := by
    rw [← Denumerable.ofNat_encode c, ← Turing.TM0.Universal.eval_dom_iff (Encodable.encode c),
      ← foldedTM_haltsOnBlankTape_iff Turing.TM0.Universal.M₀' w, hA₂.2]
    have hr := (reduceSyncdA_spec.{0} T).2
    have hli := lem_intersection nqlgAut.{0}
      ((headAutNQLG.{0} T).castDomain nqlgAut_spec.{0}.2.symm)
      nqlgAut_spec.{0}.1
      ((headAutNQLG.{0} T).castDomain_inClass nqlgAut_spec.{0}.2.symm
        (RestrictedAutomaton.haltToStable_inClass _ (headAutNQLG_spec.{0} T).1))
    change (intersectAutomaton _ _ _ _).language.Nonempty ↔ _ at hr
    rw [hli.2, RestrictedAutomaton.castDomain_language] at hr
    exact hr
  dsimp only [encodeReduction]
  exact encodeReduction_finish fair hwS iS hsync.1 hsync.2.1 hsync.2.2 hprod.2.2 hlang

private theorem encodeReduction_Da_spec (fair : Fairness) (c : Nat.Partrec.Code) :
    IsValidAutomaton ⟨.count, .halt, fair⟩
      (encodeReduction ⟨.count, .halt, fair⟩ (by simp [EquivClass.isNonTrivial]) c) ∧
    (¬ LanguageEmpty ⟨.count, .halt, fair⟩
      (encodeReduction ⟨.count, .halt, fair⟩ (by simp [EquivClass.isNonTrivial]) c) ↔
      (c.eval 0).Dom) := by
  set w := Turing.TM0.Universal.input (Encodable.encode c)
  set T := foldedTM Turing.TM0.Universal.M₀' w
  set eQ := foldedStateEquiv w.length
  let A₂ := detHeadOnSnowball T eQ
  have hA₂ := detHeadOnSnowball_spec T eQ
  have hprod := prodHaltMachine_spec snowballAut.{0} A₂ snowballAut_spec.{0}.1 hA₂.1
  have hsync := syncHaltMachine_spec (prodHaltMachine snowballAut.{0}.machine A₂.machine)
    hprod.1 hprod.2.1
  let eH := encodeHeadMachine w
  have hw1 : encSnowballAut.WellFormed :=
    encodeConstMachine_wellFormed snowballAut.{0}.machine sfLabelEquivFin12 (by omega)
  have hw2 : eH.liftSF.WellFormed :=
    EncodedMachine.liftSF_wellFormed (encodeHeadMachine_wellFormed w) (encodeHeadMachine_numΛ w)
  have hΛ : encSnowballAut.numΛ = eH.liftSF.numΛ := (EncodedMachine.liftSF_numΛ eH).symm
  have hwP : (encSnowballAut.prodHalt eH.liftSF).WellFormed :=
    EncodedMachine.prodHalt_wellFormed hw1 hw2 hΛ
  have hwS : (encSnowballAut.prodHalt eH.liftSF).syncHalt.WellFormed :=
    EncodedMachine.syncHalt_wellFormed hwP
  let i1 := encodeConstMachine_iso snowballAut.{0}.machine sfLabelEquivFin12 (by omega)
  let i2 := EncodedMachine.liftSF_iso (encodeHeadMachine_wellFormed w)
    (encodeHeadMachine_numΛ w) (encodeHeadMachine_iso w) (encodeHeadMachine_iso_eΛ w)
  let iP := EncodedMachine.prodHalt_iso hw1 hw2 i1 i2 hΛ fun l ↦ by
    rw [EncodedMachine.liftSF_iso_eΛ]; rfl
  let iS := EncodedMachine.syncHalt_iso hwP iP
  have hlang : (∃ G : LabelledGraph.{0} SFLabel,
      G ∈ snowballAut.{0}.language ∩ A₂.language) ↔ (c.eval 0).Dom := by
    rw [← Denumerable.ofNat_encode c, ← Turing.TM0.Universal.eval_dom_iff (Encodable.encode c),
      ← foldedTM_haltsOnBlankTape_iff Turing.TM0.Universal.M₀' w, hA₂.2]
    have hr := (reduceSyncDa_spec.{0} T).2
    have hli := lem_intersection snowballAut.{0}
      ((headAutSFNLG.{0} T).restrictSubset snowballAut_spec.{0}.2)
      snowballAut_spec.{0}.1
      ((headAutSFNLG.{0} T).restrictSubset_inClass snowballAut_spec.{0}.2
        (headAutSFNLG_spec.{0} T).1)
    change (intersectAutomaton _ _ _ _).language.Nonempty ↔ _ at hr
    rw [hli.2, RestrictedAutomaton.restrictSubset_language] at hr
    exact hr
  dsimp only [encodeReduction]
  exact encodeReduction_finish fair hwS iS hsync.1 hsync.2.1 hsync.2.2 hprod.2.2 hlang

/-- Every output of `encodeReduction cls hcls` is a valid `cls`-distributed automaton. -/
theorem encodeReduction_isValid (cls : EquivClass) (hcls : cls.isNonTrivial)
    (c : Nat.Partrec.Code) : IsValidAutomaton cls (encodeReduction cls hcls c) := by
  rcases cls with ⟨det, acc, fair⟩
  cases det <;> cases acc
  · exact False.elim (hcls ⟨rfl, rfl⟩)
  · exact (encodeReduction_dA_spec fair c).1
  · exact (encodeReduction_Da_spec fair c).1
  · exact (encodeReduction_DA_spec fair c).1

/-- `encodeReduction cls hcls c` has nonempty language iff `c.eval 0` halts. -/
theorem not_languageEmpty_encodeReduction_iff (cls : EquivClass) (hcls : cls.isNonTrivial)
    (c : Nat.Partrec.Code) :
    ¬ LanguageEmpty cls (encodeReduction cls hcls c) ↔ (c.eval 0).Dom := by
  rcases cls with ⟨det, acc, fair⟩
  cases det <;> cases acc
  · exact False.elim (hcls ⟨rfl, rfl⟩)
  · exact (encodeReduction_dA_spec fair c).2
  · exact (encodeReduction_Da_spec fair c).2
  · exact (encodeReduction_DA_spec fair c).2

/-- **Undecidability of the Emptiness Problem** (`thm:reduction`, `main.tex:257-261`): for every
non-trivial equivalence class `xyz ∈ {d, D}{a, A}{f, F}` (`xy ≠ da`), there is no computable
boolean decider agreeing with `LanguageEmpty cls` on all valid `cls`-distributed automata. -/
theorem emptiness_undecidable (cls : EquivClass) (hcls : cls.isNonTrivial) :
    ¬ ∃ f : EncodedMachine → Bool, Computable f ∧
      ∀ e : EncodedMachine, IsValidAutomaton cls e → (f e = true ↔ LanguageEmpty cls e) := by
  rintro ⟨f, hf, hspec⟩
  apply ComputablePred.halting_problem 0
  rw [ComputablePred.computable_iff]
  refine ⟨fun c ↦ !f (encodeReduction cls hcls c),
    Primrec.not.to_comp.comp (hf.comp (primrec_encodeReduction cls hcls).to_comp), ?_⟩
  funext c
  apply propext
  have hval := encodeReduction_isValid cls hcls c
  have hiff := not_languageEmpty_encodeReduction_iff cls hcls c
  rw [← hiff, ← hspec _ hval]
  cases hfval : f (encodeReduction cls hcls c) <;> simp [hfval]

/-- Corollary: `LanguageEmpty cls` is not a computable predicate for any non-trivial `cls`. -/
theorem not_computablePred_emptiness (cls : EquivClass) (hcls : cls.isNonTrivial) :
    ¬ ComputablePred (LanguageEmpty cls) := by
  intro hcp
  rcases ComputablePred.computable_iff.mp hcp with ⟨f, hf, hfeq⟩
  apply emptiness_undecidable cls hcls
  refine ⟨f, hf, fun e _ ↦ ?_⟩
  have := congrFun hfeq e
  simpa only [eq_iff_iff] using this.symm

/-- Corollary: the conjunction `IsValidAutomaton cls e ∧ LanguageEmpty cls e` is not a computable
predicate for any non-trivial equivalence class `cls`. -/
theorem not_computablePred_valid_and_empty (cls : EquivClass) (hcls : cls.isNonTrivial) :
    ¬ ComputablePred (fun e : EncodedMachine ↦ IsValidAutomaton cls e ∧ LanguageEmpty cls e) := by
  intro hcp
  rcases ComputablePred.computable_iff.mp hcp with ⟨f, hf, hfeq⟩
  apply emptiness_undecidable cls hcls
  refine ⟨f, hf, fun e hv ↦ ?_⟩
  have h1 : (IsValidAutomaton cls e ∧ LanguageEmpty cls e) ↔ f e = true := by
    simpa only [eq_iff_iff] using congrFun hfeq e
  exact ⟨fun h ↦ (h1.mpr h).2, fun h ↦ h1.mp ⟨hv, h⟩⟩

/-! ### Part 4: Concrete Non-Degenerate Joint-Hypothesis Non-Vacuity Witnesses -/

/-- Concrete 2-state, 2-symbol Turing machine that writes `true`, moves right once, and halts at
step `1` (visiting tape cells `0` and `1`). -/
def haltTM : TuringMachine.{0, 0} where
  Q := Bool
  finiteQ := inferInstance
  q0 := false
  acceptStates := {true}
  Γ := Bool
  finiteΓ := inferInstance
  inputAlphabet := {true}
  blank := false
  blank_not_mem := by simp
  delta q _ := match q with
    | false => some (true, true, .right)
    | true => none
  delta_accept f hf _ := by cases hf; rfl

/-- `haltTM` halts on the blank tape at step `1` within `2` tape cells. -/
theorem haltTM_haltsOnBlankTape : haltTM.HaltsOnBlankTape := by
  rw [TuringMachine.haltsOnBlankTape_iff]
  refine ⟨1, ?_⟩
  rw [TuringMachine.haltsAt_iff]
  exact ⟨⟨true, Function.update (fun _ ↦ false) 0 true, 1⟩, rfl, rfl⟩

/-- Concrete 2-state, 2-symbol Turing machine oscillating between cells `0` and `1` forever. -/
def loopTM : TuringMachine.{0, 0} where
  Q := Bool
  finiteQ := inferInstance
  q0 := false
  acceptStates := ∅
  Γ := Bool
  finiteΓ := inferInstance
  inputAlphabet := {true}
  blank := false
  blank_not_mem := by simp
  delta q _ := match q with
    | false => some (true, false, .right)
    | true => some (false, false, .left)
  delta_accept _ hf _ := False.elim hf

/-- `loopTM` never halts on the blank tape. -/
theorem loopTM_not_haltsOnBlankTape : ¬ loopTM.HaltsOnBlankTape := by
  rw [TuringMachine.haltsOnBlankTape_iff]
  rintro ⟨n, hn⟩
  rcases (loopTM.haltsAt_iff n).mp hn with ⟨c, _, hstep⟩
  rw [TuringMachine.step_eq] at hstep
  dsimp only [loopTM] at hstep
  cases hst : c.state <;> simp [hst] at hstep

private def diamondAdj (a b : Fin 4) : Prop :=
  (a.val = 0 ∧ (b.val = 1 ∨ b.val = 2)) ∨
  ((a.val = 1 ∨ a.val = 2) ∧ (b.val = 0 ∨ b.val = 3)) ∨
  (a.val = 3 ∧ (b.val = 1 ∨ b.val = 2))

private def diamondSimpleGraph : SimpleGraph (Fin 4) where
  Adj := diamondAdj
  symm := ⟨fun a b h ↦ by unfold diamondAdj at h ⊢; omega⟩
  loopless := ⟨fun a h ↦ by unfold diamondAdj at h; omega⟩

/-- Concrete 4-vertex, 3-layer diamond graph (`0 — {1, 2} — 3`) with layers `0, 1, 1, 2`:
an `NQLG` that is strictly not an `NLG`. -/
def diamondNQLG : LabelledGraph.{0} (ZMod 3) where
  V := Fin 4
  finiteV := inferInstance
  graph := diamondSimpleGraph
  connected := by
    have : Nonempty (Fin 4) := ⟨0⟩
    refine ⟨fun a b ↦ ?_⟩
    have h01 : diamondSimpleGraph.Adj 0 1 := by unfold diamondSimpleGraph diamondAdj; decide
    have h02 : diamondSimpleGraph.Adj 0 2 := by unfold diamondSimpleGraph diamondAdj; decide
    have h13 : diamondSimpleGraph.Adj 1 3 := by unfold diamondSimpleGraph diamondAdj; decide
    have h0 : ∀ x : Fin 4, diamondSimpleGraph.Reachable 0 x := fun x ↦ by
      fin_cases x
      · exact SimpleGraph.Reachable.refl 0
      · exact h01.reachable
      · exact h02.reachable
      · exact h01.reachable.trans h13.reachable
    exact (h0 a).symm.trans (h0 b)
  label v := match v.val with
    | 0 => 0
    | 1 => 1
    | 2 => 1
    | _ => 2

/-- `diamondNQLG` is an `NQLG` (accepted by `nqlgAut`) and is strictly not an `NLG` (rejected by
`nlgAut`). -/
theorem diamondNQLG_isNQLG_and_not_isNLG : IsNQLG diamondNQLG ∧ ¬ IsNLG diamondNQLG := by
  constructor
  · rw [isNQLG_iff]
    let layer : Fin 4 → Fin 3 := fun v ↦
      if v.val = 0 then 0 else if v.val = 3 then 2 else 1
    refine ⟨3, by omega, layer, ?_, ?_, ?_, ?_⟩
    · intro (v : Fin 4); fin_cases v <;> decide
    · intro (u : Fin 4) (w : Fin 4) hadj
      change diamondAdj u w at hadj
      fin_cases u <;> fin_cases w <;> simp [diamondAdj, layer] at hadj ⊢
    · intro (v : Fin 4) hv
      fin_cases v
      · simp [layer] at hv
      · exact ⟨(0 : Fin 4), by change diamondAdj 1 0; unfold diamondAdj; decide, by decide⟩
      · exact ⟨(0 : Fin 4), by change diamondAdj 2 0; unfold diamondAdj; decide, by decide⟩
      · exact ⟨(1 : Fin 4), by change diamondAdj 3 1; unfold diamondAdj; decide, by decide⟩
    · intro (v : Fin 4) hv
      fin_cases v
      · exact ⟨(1 : Fin 4), by change diamondAdj 0 1; unfold diamondAdj; decide, by decide⟩
      · exact ⟨(3 : Fin 4), by change diamondAdj 1 3; unfold diamondAdj; decide, by decide⟩
      · exact ⟨(3 : Fin 4), by change diamondAdj 2 3; unfold diamondAdj; decide, by decide⟩
      · simp [layer] at hv
  · intro hNLG
    rcases (isNLG_iff diamondNQLG).mp hNLG with ⟨m, _, e, hadj, hlab⟩
    let v0 : diamondNQLG.V := (0 : Fin 4)
    let v1 : diamondNQLG.V := (1 : Fin 4)
    let v2 : diamondNQLG.V := (2 : Fin 4)
    have ha1 : diamondNQLG.graph.Adj (e (e.symm v0)) (e (e.symm v1)) := by
      simp only [Equiv.apply_symm_apply]; change diamondAdj 0 1; unfold diamondAdj; decide
    have ha2 : diamondNQLG.graph.Adj (e (e.symm v0)) (e (e.symm v2)) := by
      simp only [Equiv.apply_symm_apply]; change diamondAdj 0 2; unfold diamondAdj; decide
    have h1 := (hadj (e.symm v0) (e.symm v1)).mp ha1
    have h2 := (hadj (e.symm v0) (e.symm v2)).mp ha2
    have hl0 : ((e.symm v0).val : ZMod 3) = 0 := by
      have := hlab (e.symm v0); simp only [Equiv.apply_symm_apply] at this; exact this.symm
    have hl1 : ((e.symm v1).val : ZMod 3) = 1 := by
      have := hlab (e.symm v1); simp only [Equiv.apply_symm_apply] at this; exact this.symm
    have hl2 : ((e.symm v2).val : ZMod 3) = 1 := by
      have := hlab (e.symm v2); simp only [Equiv.apply_symm_apply] at this; exact this.symm
    have hne : e.symm v1 ≠ e.symm v2 := fun h ↦ by
      have h12 : (1 : Fin 4) = (2 : Fin 4) := e.symm.injective h
      exact absurd h12 (by decide)
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact hne (Fin.ext (by omega))
    · have : ((e.symm v0).val : ZMod 3) = 2 := by
        rw [← h2, Nat.cast_add, Nat.cast_one, hl2]; decide
      rw [hl0] at this; exact absurd this (by decide)
    · have : ((e.symm v0).val : ZMod 3) = 2 := by
        rw [← h1, Nat.cast_add, Nat.cast_one, hl1]; decide
      rw [hl0] at this; exact absurd this (by decide)
    · exact hne (Fin.ext (by omega))

/-- Joint non-vacuity witness for `thm_reduction`: for every non-trivial equivalence class,
`reduceTM` yields an in-class automaton with nonempty language on `haltTM` and empty language on
`loopTM`. -/
theorem witness_thm_reduction (cls : EquivClass) (hcls : cls.isNonTrivial) :
    ((reduceTM.{0} cls hcls haltTM).InClass cls.toAutomatonClass ∧
      (reduceTM.{0} cls hcls haltTM).language.Nonempty) ∧
    ((reduceTM.{0} cls hcls loopTM).InClass cls.toAutomatonClass ∧
      (reduceTM.{0} cls hcls loopTM).language = ∅) := by
  have h1 := thm_reduction.{0} cls hcls haltTM
  have h2 := thm_reduction.{0} cls hcls loopTM
  refine ⟨⟨h1.1, h1.2.mpr haltTM_haltsOnBlankTape⟩, ⟨h2.1, ?_⟩⟩
  rw [Set.eq_empty_iff_forall_notMem]
  intro G hG
  exact loopTM_not_haltsOnBlankTape (h2.2.mp ⟨G, hG⟩)

/-- Joint non-vacuity witness for `snowballAut`: the 3-vertex harmonious graph `L_2` is accepted,
whereas the 3-cycle `sfCycle3Counterexample` is not accepted. -/
theorem witness_snowballAut :
    harmoniousGraph 2 (by omega) ∈ snowballAut.{0}.language ∧
    sfCycle3Counterexample ∉ snowballAut.{0}.language :=
  ⟨harmoniousGraphLift_mem_snowballAut.{0} 2 (by omega),
   fun hmem ↦ sfCycle3Counterexample_isSFNCG_not_isSFNLG.2.1 (snowballAut_spec.{0}.2 hmem)⟩

end

end Papers.arxiv_2504_07339
