module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ludwig Staiger, "A polynomial-time
   algorithm for the automatic Baire property", arXiv:2501.15192,
   https://arxiv.org/abs/2501.15192. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_15192.Algorithms
public import Papers.arxiv_2501_15192.ComplexityNL

/-!
# Polynomial-Time Büchi Construction and Joint Non-Vacuity Witness (Section 4.2)

Formalization of Section 4.2 of Ludwig Staiger, *A Polynomial-Time Algorithm for the Automatic
Baire Property* (`arXiv:2501.15192`): polynomial-time construction of deterministic Büchi automata
`(B₁, T₁)` (weak Büchi) and `(B₂, T₂)` (quadratic state size `|S| + |S|² ≤ 2 |S|²`) witnessing
the automatic Baire property, together with a concrete joint non-vacuity witness.

## Main definitions

* `Papers.arxiv_2501_15192.packedMaxLoopDA`: concrete `Fin (n + n * n)` packing of Theorem 9.
* `Papers.arxiv_2501_15192.baireBuchiConstruction`: Section 4.2 algorithm `M ↦ (B₁, B₂)`.
* `Papers.arxiv_2501_15192.witnessDA`, `witnessMuller`: concrete 3-state, 2-symbol witness.

## Main results

* `Papers.arxiv_2501_15192.baireBuchiConstruction_polyTime`: polynomial-time computability.
* `Papers.arxiv_2501_15192.baireBuchiConstruction_spec`: semantic, topological, weak-Büchi,
  and quadratic size correctness.
* `Papers.arxiv_2501_15192.witness_nontrivial_automatic_baire`: concrete joint non-vacuity.
-/

public section

namespace Papers.arxiv_2501_15192

open Cslib Cslib.Automata Cslib.ωSequence Cslib.ωLanguage Cslib.Complexity
open Turing Turing.MultiTapeTM Set Filter

/-! ### Section 4.2: Quadratic Büchi construction `baireBuchiConstruction` -/

theorem rawMaxLoopNext_lt (A : FinDA) (Zs : List (List ℕ))
    (hbound : ∀ L ∈ Zs, L.length ≤ A.numStates) (q : Fin (A.numStates + A.numStates * A.numStates))
    (x : Fin A.numSymbols) :
    rawMaxLoopNext A.toRaw Zs q.val x.val < A.numStates + A.numStates * A.numStates := by
  let n := A.numStates
  have hn : rawN A.toRaw = n := by rw [rawN_eq, FinDA.toRaw_eq]
  rw [rawMaxLoopNext_eq, hn]
  dsimp only
  let st := if q.val < n then q.val else (q.val - n) / n
  let cnt := if q.val < n then 0 else (q.val - n) % n + 1
  have hst_lt : st < n := by
    dsimp only [st]
    have hqlt : q.val < n + n * n := q.isLt
    split_ifs with hlt
    · exact hlt
    · exact Nat.div_lt_of_lt_mul (by omega)
  have hs'_lt : rawDelta A.toRaw st x.val < n := by
    rw [rawDelta_toRaw A hst_lt x.isLt]
    exact (A.delta ⟨st, hst_lt⟩ x).isLt
  let c' :=
    if cnt == 0 then
      if Zs.any (fun L => L.head? == some (rawDelta A.toRaw st x.val)) then 1 else 0
    else
      (Zs.find? (fun L => L.any (fun u => u == st))).elim 0 fun L =>
        if L.any (fun u => u == rawDelta A.toRaw st x.val) && decide (cnt < L.length) then
          if L[cnt]? == some (rawDelta A.toRaw st x.val) then cnt + 1 else cnt
        else 0
  have hc'_le : c' ≤ n := by
    dsimp only [c']
    cases h0 : (cnt == 0) with
    | true =>
      simp only [↓reduceIte]
      have hnpos := A.numStates_pos
      cases hany : (Zs.any fun L => L.head? == some (rawDelta A.toRaw st x.val)) with
      | true => simp only [↓reduceIte]; omega
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; omega
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hfind : Zs.find? (fun L => L.any (fun u => u == st)) with
      | none => simp
      | some L =>
        change (if ((L.any fun u => u == rawDelta A.toRaw st x.val) &&
            decide (cnt < L.length)) = true then
          if (L[cnt]? == some (rawDelta A.toRaw st x.val)) = true then cnt + 1 else cnt
          else 0) ≤ n
        have hLlen : L.length ≤ n := hbound L (List.mem_of_find?_eq_some hfind)
        cases hcond : ((L.any fun u => u == rawDelta A.toRaw st x.val) &&
            decide (cnt < L.length)) with
        | true =>
          simp only [↓reduceIte]
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          cases hnext : (L[cnt]? == some (rawDelta A.toRaw st x.val)) with
          | true => simp only [↓reduceIte]; omega
          | false => simp only [Bool.false_eq_true, ↓reduceIte]; omega
        | false => simp only [Bool.false_eq_true, ↓reduceIte]; omega
  change (if (c' == 0) = true then rawDelta A.toRaw st x.val
    else n + rawDelta A.toRaw st x.val * n + (c' - 1)) < n + n * n
  cases hc0 : (c' == 0) with
  | true =>
    simp only [↓reduceIte]
    omega
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hmul : rawDelta A.toRaw st x.val * n + (c' - 1) < n * n := by
      have hc1 : c' - 1 < n := by
        have : c' ≠ 0 := by simpa using hc0
        omega
      rw [Nat.mul_comm (rawDelta A.toRaw st x.val)]
      exact Nat.mul_add_lt_mul_of_lt_of_lt hs'_lt hc1
    omega

theorem termLists_length_le (A : FinDA) :
    ∀ L ∈ termLists A.toRaw (reachMat A.toRaw), L.length ≤ A.numStates := by
  intro L hL
  rw [termLists_eq, List.mem_map] at hL
  obtain ⟨_, _, rfl⟩ := hL
  exact (List.length_filter_le _ _).trans (by simp [rawN_eq, FinDA.toRaw_eq])

/-- Packed deterministic automaton on `Fin (n + n * n)` implementing Theorem 9 for `SCC_A^t`. -/
@[expose] def packedMaxLoopDA (A : FinDA) : FinDA where
  numStates := A.numStates + A.numStates * A.numStates
  numSymbols := A.numSymbols
  start := ⟨A.start.val, Nat.lt_of_lt_of_le A.start.isLt (Nat.le_add_right _ _)⟩
  numSymbols_pos := A.numSymbols_pos
  delta q x :=
    ⟨rawMaxLoopNext A.toRaw (termLists A.toRaw (reachMat A.toRaw)) q.val x.val,
      rawMaxLoopNext_lt A _ (termLists_length_le A) q x⟩

/-- **Section 4.2 construction**: Given a finite deterministic Muller automaton `M = (A, T)`,
constructs deterministic Büchi automata `(B₁, B₂)` where `B₁` is a weak Büchi automaton
accepting `L(A, openTable A T)` and `B₂` has `|S| + |S|² ≤ 2 |S|²` states and accepts
`L(A, SCC_A^t)`. -/
@[expose] def baireBuchiConstruction (M : FinMuller) : FinBuchi × FinBuchi :=
  let R := reachMat M.da.toRaw
  let A₁ := mergedFinDA M.da
  let accReps := accTermReps M.toRaw R
  let acc₁ : Fin A₁.numStates → Bool := fun q =>
    accReps.any fun rep => q.val == quotIdx M.da.toRaw R rep
  let Zs := termLists M.da.toRaw R
  let A₂ := packedMaxLoopDA M.da
  let acc₂ : Fin A₂.numStates → Bool := fun q => rawMaxLoopAccept M.da.numStates Zs q.val
  (⟨A₁, acc₁⟩, ⟨A₂, acc₂⟩)

private theorem packedMaxLoopDA_toRaw (A : FinDA) :
    (packedMaxLoopDA A).toRaw =
      (A.numStates + A.numStates * A.numStates, A.numSymbols, A.start.val,
        (List.range (A.numStates + A.numStates * A.numStates)).flatMap fun q =>
          (List.range A.numSymbols).flatMap fun x =>
            (List.range (A.numStates + A.numStates * A.numStates)).map fun q' =>
              rawMaxLoopNext A.toRaw (termLists A.toRaw (reachMat A.toRaw)) q x == q') := by
  rw [FinDA.toRaw_eq]
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
  change (packedMaxLoopDA A).transBits = _
  refine finDA_transBits_eq_range (packedMaxLoopDA A)
    (fun q x => rawMaxLoopNext A.toRaw (termLists A.toRaw (reachMat A.toRaw)) q x) ?_
  intro q x
  rfl

private theorem baireBuchiConstruction_toRaw (M : FinMuller) :
    ((baireBuchiConstruction M).1.toRaw, (baireBuchiConstruction M).2.toRaw) =
      rawBaireBuchi M.toRaw := by
  dsimp only [baireBuchiConstruction]
  rw [rawBaireBuchi_eq]
  have hA₁ := mergedFinDA_toRaw M.da
  have hA₂ := packedMaxLoopDA_toRaw M.da
  have hacc₁ : List.ofFn (fun q : Fin (mergedFinDA M.da).numStates =>
      (accTermReps M.toRaw (reachMat M.da.toRaw)).any fun rep =>
        q.val == quotIdx M.da.toRaw (reachMat M.da.toRaw) rep) =
      (List.range (keptStates M.da.toRaw (reachMat M.da.toRaw)).length).map fun i =>
        (accTermReps M.toRaw (reachMat M.da.toRaw)).any fun rep =>
          i == quotIdx M.da.toRaw (reachMat M.da.toRaw) rep := by
    apply List.ext_getElem (by simp [mergedFinDA_numStates])
    intro i hi _
    simp
  have hacc₂ : List.ofFn (fun q : Fin (packedMaxLoopDA M.da).numStates =>
      rawMaxLoopAccept M.da.numStates (termLists M.da.toRaw (reachMat M.da.toRaw)) q.val) =
      (List.range (M.da.numStates + M.da.numStates * M.da.numStates)).map fun q =>
        rawMaxLoopAccept M.da.numStates (termLists M.da.toRaw (reachMat M.da.toRaw)) q := by
    apply List.ext_getElem (by simp [packedMaxLoopDA])
    intro i hi _
    simp
  have hn : rawN M.da.toRaw = M.da.numStates := by rw [rawN_eq, FinDA.toRaw_eq]
  have hr : rawR M.da.toRaw = M.da.numSymbols := by rw [rawR_eq, FinDA.toRaw_eq]
  have hs0 : rawStart M.da.toRaw = M.da.start.val := by rw [rawStart_eq, FinDA.toRaw_eq]
  have hM1 : M.toRaw.1 = M.da.toRaw := by rw [FinMuller.toRaw_eq]
  rw [hM1]
  refine Prod.ext ?_ ?_
  · dsimp only
    rw [FinBuchi.toRaw_eq]
    exact Prod.ext hA₁ hacc₁
  · dsimp only
    rw [FinBuchi.toRaw_eq, hn, hr, hs0]
    exact Prod.ext hA₂ hacc₂

/-- **Section 4.2 polynomial-time theorem**: `baireBuchiConstruction` is computable in
polynomial time under `encFinMuller` and `encFinBuchi`. -/
theorem baireBuchiConstruction_polyTime :
    ComputableInPolyTime baireBuchiConstruction encFinMuller
      (encPair encFinBuchi encFinBuchi) := by
  have hraw : ComputableInPolyTime (fun M : FinMuller => rawBaireBuchi M.toRaw)
      encFinMuller (encPair encRawBuchi encRawBuchi) :=
    rawBaireBuchi_polyTime.comp
      (ComputableInPolyTime.of_eq (f := FinMuller.toRaw) fun x => by
        rw [encRawMuller_apply, encFinMuller_apply])
  refine hraw.of_enc_eq fun M => ?_
  have h := baireBuchiConstruction_toRaw M
  simp only [encPair_apply, encFinBuchi_apply, encRawBuchi_apply]
  rw [← h]

/-- `B₁` is a weak Büchi automaton accepting `L(A, openTable A T)` (Section 4.2, lines 605–609). -/
private theorem buchi1_spec (M : FinMuller) :
    let B₁ := (baireBuchiConstruction M).1
    ωAcceptor.language B₁.toBuchi =
        mullerLang M.da.toDA (openTable M.da.toDA M.toMuller.accept) ∧
      IsWeakBuchi B₁.toBuchi := by
  set R := reachMat M.da.toRaw
  let B₁ := (baireBuchiConstruction M).1
  -- Every accepting state of `B₁` is an absorbing sink of `mergedFinDA M.da`.
  have hsink : ∀ q : Fin B₁.da.numStates, q ∈ B₁.toBuchi.accept →
      ∀ x : Fin B₁.da.numSymbols, B₁.da.delta q x = q := by
    intro q hq x
    rw [FinBuchi.mem_toBuchi_accept] at hq
    change ((accTermReps M.toRaw R).any fun rep => q.val == quotIdx M.da.toRaw R rep) = true at hq
    simp only [List.any_eq_true, beq_iff_eq] at hq
    obtain ⟨rep, hrep_acc, hq_eq⟩ := hq
    obtain ⟨hrep_mem, _⟩ := (mem_accTermReps_iff M rep).mp hrep_acc
    have hlt := ((mem_termReps_iff M.da rep).mp hrep_mem).1
    have hq_rep : (q : Fin (mergedFinDA M.da).numStates) = quotMap M.da ⟨rep, hlt⟩ :=
      Fin.ext (hq_eq.trans (quotMap_val M.da ⟨rep, hlt⟩).symm)
    refine (congrArg (fun a => (mergedFinDA M.da).delta a x) hq_rep).trans ?_
    refine (quotMap_delta M.da ⟨rep, hlt⟩ x).trans ?_
    refine (?_ : quotMap M.da (M.da.delta ⟨rep, hlt⟩ x) = quotMap M.da ⟨rep, hlt⟩).trans hq_rep.symm
    rw [quotMap_eq_rep_iff M.da hrep_mem]
    let xM : Fin M.da.numSymbols := x
    exact (hasReach_reachMat_iff M.da ⟨rep, hlt⟩ _).mpr ⟨[xM], by
      rw [mtr_cons, FLTS.mtr_nil_eq, FinDA.toDA_tr]⟩
  have hweak : IsWeakBuchi B₁.toBuchi := by
    rw [isWeakBuchi_iff]
    intro Z hZ
    by_cases hdisj : Disjoint Z B₁.toBuchi.accept
    · exact Or.inr hdisj
    · left
      rw [Set.not_disjoint_iff] at hdisj
      obtain ⟨q, hqZ, hqAcc⟩ := hdisj
      have hstay : ∀ w : List (Fin B₁.da.numSymbols), B₁.toBuchi.toDA.mtr q w = q := by
        intro w
        induction w with
        | nil => exact FLTS.mtr_nil_eq
        | cons x xs ih =>
          rw [mtr_cons, FinBuchi.toBuchi_toDA, FinDA.toDA_tr, hsink q hqAcc x,
            ← FinBuchi.toBuchi_toDA]
          exact ih
      intro r hrZ
      obtain ⟨w, -, hw, -⟩ := (mem_loopSet_iff.mp hZ).2 q hqZ r hrZ
      have hrq : r = q := by rw [← hw, hstay w]
      exact hrq ▸ hqAcc
  refine ⟨?_, hweak⟩
  rw [← language_merged_muller M]
  apply ωLanguage.ext
  ext (ξ : ωSequence (Fin M.da.numSymbols))
  have hL : ξ ∈ ωAcceptor.language B₁.toBuchi ↔
      ∃ q, q ∈ ((mergedFinDA M.da).toDA.run ξ).infOcc ∧
        ∃ rep ∈ accTermReps M.toRaw R, q.val = quotIdx M.da.toRaw R rep := by
    have h1 : ξ ∈ ωAcceptor.language B₁.toBuchi ↔
        (((B₁.toBuchi.toDA).run ξ).infOcc ∩ B₁.toBuchi.accept).Nonempty := by
      rw [← buchiLang_eq B₁.toBuchi]
      exact mem_buchiLang_iff_infOcc (A := B₁.toBuchi.toDA) (T := B₁.toBuchi.accept) (ξ := ξ)
    rw [h1, FinBuchi.toBuchi_toDA, Set.Nonempty]
    simp only [Set.mem_inter_iff, FinBuchi.mem_toBuchi_accept]
    change (∃ q, q ∈ ((mergedFinDA M.da).toDA.run ξ).infOcc ∧
        ((accTermReps M.toRaw R).any fun rep => q.val == quotIdx M.da.toRaw R rep) = true) ↔ _
    simp only [List.any_eq_true, beq_iff_eq]
  have hR : ξ ∈ ωAcceptor.language (baireMullerConstruction M).1.toMuller ↔
      ∃ rep ∈ accTermReps M.toRaw R,
        ((mergedFinDA M.da).toDA.run ξ).infOcc =
          { s : Fin (mergedFinDA M.da).numStates | s.val = quotIdx M.da.toRaw R rep } := by
    have h1 : ξ ∈ ωAcceptor.language (baireMullerConstruction M).1.toMuller ↔
        (((baireMullerConstruction M).1.toMuller.toDA).run ξ).infOcc ∈
          (baireMullerConstruction M).1.toMuller.accept := by
      rw [← mullerLang_eq (baireMullerConstruction M).1.toMuller]
      exact mem_mullerLang (A := (baireMullerConstruction M).1.toMuller.toDA)
        (T := (baireMullerConstruction M).1.toMuller.accept) (ξ := ξ)
    rw [h1, FinMuller.toMuller_toDA, FinMuller.mem_toMuller_accept]
    change (∃ f ∈ (accTermReps M.toRaw R).map fun rep =>
        fun q : Fin (mergedFinDA M.da).numStates => q.val == quotIdx M.da.toRaw R rep,
        ((mergedFinDA M.da).toDA.run ξ).infOcc = { s | f s = true }) ↔ _
    simp only [List.mem_map, exists_exists_and_eq_and, beq_iff_eq]
  refine hL.trans (Iff.trans ?_ hR.symm)
  constructor
  · rintro ⟨q, hqInf, rep, hrep_acc, hqval⟩
    refine ⟨rep, hrep_acc, ?_⟩
    have hqAcc : (q : Fin B₁.da.numStates) ∈ B₁.toBuchi.accept :=
      (FinBuchi.mem_toBuchi_accept (B := B₁) (s := q)).mpr (by
        change ((accTermReps M.toRaw R).any fun r => q.val == quotIdx M.da.toRaw R r) = true
        simp only [List.any_eq_true, beq_iff_eq]
        exact ⟨rep, hrep_acc, hqval⟩)
    have hstay : ∀ k m, (mergedFinDA M.da).toDA.run ξ k = q →
        (mergedFinDA M.da).toDA.run ξ (k + m) = q := by
      intro k m hk
      induction m with
      | zero => simpa using hk
      | succ m ih =>
        rw [← Nat.add_assoc]
        refine (DA.run_succ (da := (mergedFinDA M.da).toDA) (xs := ξ) (n := k + m)).trans ?_
        rw [ih, FinDA.toDA_tr]
        exact hsink q hqAcc (ξ (k + m))
    obtain ⟨k0, -, hk0⟩ := Filter.frequently_atTop.mp hqInf 0
    ext r
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hrInf
      obtain ⟨n, hnk, hnr⟩ := Filter.frequently_atTop.mp hrInf k0
      have hrq : r = q := by
        rw [← hnr, show n = k0 + (n - k0) by omega, hstay k0 (n - k0) hk0]
      rw [hrq, hqval]
    · intro hrval
      have hrq : r = q := Fin.ext (hrval.trans hqval.symm)
      exact hrq ▸ hqInf
  · rintro ⟨rep, hrep_acc, hinf_eq⟩
    obtain ⟨q, hqInf⟩ := infOcc_nonempty (mergedFinDA M.da).toDA ξ
    have hqval : q.val = quotIdx M.da.toRaw R rep := by
      have : q ∈ { s : Fin (mergedFinDA M.da).numStates |
          s.val = quotIdx M.da.toRaw R rep } := by
        simpa [hinf_eq] using hqInf
      exact this
    exact ⟨q, hqInf, rep, hrep_acc, hqval⟩

/-- Simulation between `maxLoopBuchiOfLists` and the packed `FinBuchi` `B₂` (Section 4.2). -/
private theorem buchi2_spec (M : FinMuller) :
    ωAcceptor.language (baireBuchiConstruction M).2.toBuchi =
      mullerLang M.da.toDA (terminalSccSet M.da.toDA) := by
  set A := M.da
  set n := A.numStates
  set R := reachMat A.toRaw
  set ZsNat := termLists A.toRaw R
  -- Lift `ZsNat : List (List ℕ)` to `ZsFin : List (List (Fin n))`
  let liftList (rep : ℕ) : List (Fin n) :=
    (List.finRange n).filter fun u => hasReach R n rep u.val
  let ZsFin : List (List (Fin n)) := (termReps A.toRaw R).map liftList
  have hlift_map : ∀ rep, (liftList rep).map Fin.val =
      (List.range n).filter fun u => hasReach R n rep u := by
    intro rep
    have hfr : (List.finRange n).map Fin.val = List.range n :=
      List.ext_getElem (by simp) fun i _ _ => by simp
    conv_rhs => rw [← hfr, List.filter_map]
    rfl
  have hZs_map : ZsFin.map (List.map Fin.val) = ZsNat := by
    simp only [ZsFin, ZsNat, termLists_eq, rawN_eq, FinDA.toRaw_eq, List.map_map]
    refine List.map_congr_left fun rep _ => ?_
    exact hlift_map rep
  have hValid : ValidLoopList ZsFin := by
    rw [validLoopList_iff]
    refine ⟨fun L hL => ?_, ?_⟩
    · obtain ⟨rep, hrep_mem, rfl⟩ := List.mem_map.mp hL
      obtain ⟨hlt, _⟩ := (mem_termReps_iff A rep).mp hrep_mem
      have hself : hasReach R n rep rep = true :=
        (hasReach_reachMat_iff A ⟨rep, hlt⟩ ⟨rep, hlt⟩).mpr ⟨[], FLTS.mtr_nil_eq⟩
      refine ⟨fun hnil => ?_, List.Nodup.filter _ (List.nodup_finRange n)⟩
      have hmem : (⟨rep, hlt⟩ : Fin n) ∈ liftList rep := by
        simp [liftList, hself]
      rw [hnil] at hmem
      cases hmem
    · rw [List.pairwise_map]
      have hnodup : (termReps A.toRaw R).Nodup := by
        rw [termReps_eq]; exact List.Nodup.filter _ List.nodup_range
      refine hnodup.imp_of_mem fun {r₁ r₂} hr₁ hr₂ hne s hs₁ hs₂ => ?_
      have hZ₁ : { u : Fin n | hasReach R n r₁ u.val = true } ∈ terminalSccSet A.toDA :=
        (terminalSccSet_iff_termReps A _).mpr ⟨r₁, hr₁, rfl⟩
      have hZ₂ : { u : Fin n | hasReach R n r₂ u.val = true } ∈ terminalSccSet A.toDA :=
        (terminalSccSet_iff_termReps A _).mpr ⟨r₂, hr₂, rfl⟩
      have hs₁' : hasReach R n r₁ s.val = true := by simpa [liftList] using hs₁
      have hs₂' : hasReach R n r₂ s.val = true := by simpa [liftList] using hs₂
      have hZeq : { u : Fin n | hasReach R n r₁ u.val = true } =
          { u : Fin n | hasReach R n r₂ u.val = true } := by
        by_contra hneq
        exact Set.disjoint_left.mp
          (disjoint_of_mem_sccSet_ne (mem_terminalSccSet.mp hZ₁).1 (mem_terminalSccSet.mp hZ₂).1
            hneq) hs₁' hs₂'
      obtain ⟨hlt₁, hrep₁⟩ := (mem_termReps_iff A r₁).mp hr₁
      obtain ⟨hlt₂, hrep₂⟩ := (mem_termReps_iff A r₂).mp hr₂
      have hr₁Z : (⟨r₁, hlt₁⟩ : Fin n) ∈ { u : Fin n | hasReach R n r₁ u.val = true } :=
        (hasReach_reachMat_iff A ⟨r₁, hlt₁⟩ ⟨r₁, hlt₁⟩).mpr ⟨[], FLTS.mtr_nil_eq⟩
      have hr₂Z : (⟨r₂, hlt₂⟩ : Fin n) ∈ { u : Fin n | hasReach R n r₁ u.val = true } := by
        rw [hZeq]
        exact (hasReach_reachMat_iff A ⟨r₂, hlt₂⟩ ⟨r₂, hlt₂⟩).mpr ⟨[], FLTS.mtr_nil_eq⟩
      have heq := termRepOf_eq_of_same_scc A hZ₁ hr₁Z hr₂Z
      rw [termRepOf_of_isTermRep A hlt₁ hrep₁, termRepOf_of_isTermRep A hlt₂ hrep₂] at heq
      exact hne heq
  have hscc : ∀ L ∈ ZsFin, { s : Fin n | s ∈ L } ∈ sccSet A.toDA := by
    intro L hL
    obtain ⟨rep, hrep_mem, rfl⟩ := List.mem_map.mp hL
    have heq : { s : Fin n | s ∈ liftList rep } =
        { u : Fin n | hasReach R n rep u.val = true } := by
      ext s; simp [liftList]
    rw [heq]
    exact (mem_terminalSccSet.mp ((terminalSccSet_iff_termReps A _).mpr ⟨rep, hrep_mem, rfl⟩)).1
  have hcov : ∀ Z : Set (Fin n),
      Z ∈ terminalSccSet A.toDA ∩ loopSet A.toDA ↔ ∃ L ∈ ZsFin, { s : Fin n | s ∈ L } = Z := by
    intro Z
    have hinter : Z ∈ terminalSccSet A.toDA ∩ loopSet A.toDA ↔ Z ∈ terminalSccSet A.toDA :=
      ⟨fun h => h.1, fun h => ⟨h, (mem_sccSet.mp (mem_terminalSccSet.mp h).1).1⟩⟩
    rw [hinter, terminalSccSet_iff_termReps]
    constructor
    · rintro ⟨rep, hrep_mem, rfl⟩
      exact ⟨liftList rep, List.mem_map_of_mem hrep_mem, by ext s; simp [liftList, R, n]⟩
    · rintro ⟨L, hL, rfl⟩
      obtain ⟨rep, hrep_mem, rfl⟩ := List.mem_map.mp hL
      exact ⟨rep, hrep_mem, by ext s; simp [liftList, R, n]⟩
  -- Packing embedding `pack : MaxLoopState (Fin n) ZsFin → Fin (n + n * n)`
  have hcounter_le : ∀ p : MaxLoopState (Fin n) ZsFin, p.counter ≤ n := by
    intro p
    rcases p.valid with h0 | ⟨L, hL, _, _, hle⟩
    · omega
    · obtain ⟨rep, _, rfl⟩ := List.mem_map.mp hL
      exact hle.trans ((List.length_filter_le _ _).trans (by simp))
  let pack (p : MaxLoopState (Fin n) ZsFin) : Fin (n + n * n) :=
    if h0 : p.counter = 0 then
      ⟨p.state.val, Nat.lt_of_lt_of_le p.state.isLt (Nat.le_add_right _ _)⟩
    else
      ⟨n + p.state.val * n + (p.counter - 1), by
        have hcle := hcounter_le p
        have hlt : p.state.val * n + (p.counter - 1) < n * n := by
          rw [Nat.mul_comm p.state.val]
          exact Nat.mul_add_lt_mul_of_lt_of_lt p.state.isLt (by omega)
        omega⟩
  have hdecode : ∀ p : MaxLoopState (Fin n) ZsFin,
      (if (pack p).val < n then (pack p).val else ((pack p).val - n) / n) = p.state.val ∧
      (if (pack p).val < n then 0 else ((pack p).val - n) % n + 1) = p.counter := by
    intro p
    dsimp only [pack]
    by_cases h0 : p.counter = 0
    · simp [h0, p.state.isLt]
    · simp only [h0, ↓reduceDIte]
      have hge : ¬ n + p.state.val * n + (p.counter - 1) < n := by omega
      have hsub : n + p.state.val * n + (p.counter - 1) - n =
          p.state.val * n + (p.counter - 1) := by
        omega
      have hcle := hcounter_le p
      have hc1lt : p.counter - 1 < n := by omega
      have hnpos : 0 < n := A.numStates_pos
      have hdiv : (p.state.val * n + (p.counter - 1)) / n = p.state.val := by
        rw [Nat.mul_comm, Nat.mul_add_div hnpos, Nat.div_eq_of_lt hc1lt, Nat.add_zero]
      have hmod : (p.state.val * n + (p.counter - 1)) % n = p.counter - 1 := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc1lt]
      simp only [hge, ↓reduceIte, hsub, hdiv, hmod]
      exact ⟨trivial, by omega⟩
  -- Helper lemmas relating `ZsNat = ZsFin.map (List.map Fin.val)` to `ZsFin`
  have hany_head : ∀ s' : Fin n,
      ZsNat.any (fun L => L.head? == some s'.val) =
        (ZsFin.find? fun L => decide (L.head? = some s')).isSome := by
    intro s'
    rw [← hZs_map, List.any_map]
    apply Bool.eq_iff_iff.mpr
    rw [List.any_eq_true, List.find?_isSome]
    constructor
    · rintro ⟨L, hL, hhead⟩
      refine ⟨L, hL, ?_⟩
      simp only [Function.comp_apply, List.head?_map, beq_iff_eq] at hhead
      cases hLh : L.head? with
      | none => simp [hLh] at hhead
      | some a =>
        simp only [hLh, Option.map_some, Option.some.injEq] at hhead
        simp [Fin.ext hhead]
    · rintro ⟨L, hL, hhead⟩
      refine ⟨L, hL, ?_⟩
      simp only [decide_eq_true_eq] at hhead
      simp [hhead]
  have hfind_mem : ∀ st : Fin n,
      ZsNat.find? (fun L => L.any fun u => u == st.val) =
        (ZsFin.find? fun L => decide (st ∈ L)).map (List.map Fin.val) := by
    intro st
    rw [← hZs_map]
    have haux : ∀ ls : List (List (Fin n)),
        (ls.map (List.map Fin.val)).find? (fun L => L.any fun u => u == st.val) =
          (ls.find? fun L => decide (st ∈ L)).map (List.map Fin.val) := by
      intro ls
      induction ls with
      | nil => rfl
      | cons L rest ih =>
        simp only [List.map_cons, List.find?_cons]
        have hpred : (L.map Fin.val).any (fun u => u == st.val) = decide (st ∈ L) := by
          apply Bool.eq_iff_iff.mpr
          simp only [List.any_map, List.any_eq_true, Function.comp_apply, beq_iff_eq,
            decide_eq_true_eq]
          exact ⟨fun ⟨a, ha, hval⟩ => (Fin.ext hval) ▸ ha, fun h => ⟨st, h, rfl⟩⟩
        rw [hpred]
        cases decide (st ∈ L)
        · exact ih
        · rfl
    exact haux ZsFin
  -- Step simulation: `packedMaxLoopDA.delta (pack p) x = pack (maxLoopTr A.toDA ZsFin p x)`
  have hsim : ∀ (p : MaxLoopState (Fin n) ZsFin) (x : Fin A.numSymbols),
      (packedMaxLoopDA A).delta (pack p) x = pack (maxLoopTr A.toDA ZsFin p x) := by
    intro p x
    apply Fin.ext
    change rawMaxLoopNext A.toRaw ZsNat (pack p).val x.val = (pack (maxLoopTr A.toDA ZsFin p x)).val
    rw [rawMaxLoopNext_eq]
    have hn : rawN A.toRaw = n := by rw [rawN_eq, FinDA.toRaw_eq]
    rw [hn]
    obtain ⟨hst, hcnt⟩ := hdecode p
    dsimp only
    rw [hst, hcnt, rawDelta_toRaw A p.state.isLt x.isLt]
    set s' : Fin n := A.delta p.state x
    have hst_next : (maxLoopTr A.toDA ZsFin p x).state = s' :=
      (maxLoopTr_state A.toDA ZsFin p x).trans (FinDA.toDA_tr A p.state x)
    have hc_eq : (if p.counter == 0 then
          if ZsNat.any (fun L => L.head? == some s'.val) then 1 else 0
        else
          (ZsNat.find? (fun L => L.any fun u => u == p.state.val)).elim 0 fun L =>
            if L.any (fun u => u == s'.val) && decide (p.counter < L.length) then
              if L[p.counter]? == some s'.val then p.counter + 1 else p.counter
            else 0) = (maxLoopTr A.toDA ZsFin p x).counter := by
      by_cases hp0 : p.counter = 0
      · simp only [hp0, beq_self_eq_true, ↓reduceIte, hany_head s']
        rcases maxLoopTr_of_counter_zero A.toDA p hp0 x with ⟨h0, hnone⟩ | ⟨h1, L, hL, hhead⟩
        · have hf : ZsFin.find? (fun L => decide (L.head? = some s')) = none := by
            rw [List.find?_eq_none]
            intro L hL
            simpa [FinDA.toDA_tr] using hnone L hL
          simp [hf, h0]
        · have hf : (ZsFin.find? (fun L => decide (L.head? = some s'))).isSome = true := by
            rw [List.find?_isSome]
            exact ⟨L, hL, by simpa [FinDA.toDA_tr] using hhead⟩
          simp [hf, h1]
      · have hp0b : (p.counter == 0) = false := beq_false_of_ne hp0
        simp only [hp0b, Bool.false_eq_true, ↓reduceIte, hfind_mem p.state]
        cases hfind : ZsFin.find? (fun L => decide (p.state ∈ L)) with
        | none =>
          have htr0 : (maxLoopTr A.toDA ZsFin p x).counter = 0 := by
            rcases p.valid with hc0 | ⟨L, hL, hsL, _, _⟩
            · exact absurd hc0 hp0
            · have hf := List.find?_eq_none.mp hfind L hL
              simp [hsL] at hf
          simp [htr0]
        | some L =>
          simp only [Option.map_some, Option.elim_some, List.length_map]
          have hL : L ∈ ZsFin := List.mem_of_find?_eq_some hfind
          have hsL : p.state ∈ L := of_decide_eq_true
            (List.find?_some (p := fun M => decide (p.state ∈ M)) hfind)
          have hmem_eq : (L.map Fin.val).any (fun u => u == s'.val) = decide (s' ∈ L) := by
            apply Bool.eq_iff_iff.mpr
            simp only [List.any_map, List.any_eq_true, Function.comp_apply, beq_iff_eq,
              decide_eq_true_eq]
            exact ⟨fun ⟨a, ha, hv⟩ => (Fin.ext hv) ▸ ha, fun h => ⟨s', h, rfl⟩⟩
          have hget_eq : ((L.map Fin.val)[p.counter]? == some s'.val) =
              decide (L[p.counter]? = some s') := by
            apply Bool.eq_iff_iff.mpr
            simp only [List.getElem?_map, beq_iff_eq, decide_eq_true_eq]
            cases hLc : L[p.counter]? with
            | none => simp
            | some a => simp [Fin.ext_iff]
          rw [hmem_eq, hget_eq]
          have hppos : 1 ≤ p.counter := by omega
          rcases maxLoopTr_of_counter_pos A.toDA hValid p hppos hL hsL x with
            ⟨hnot, h0⟩ | ⟨hs', hlt, hnext, hinc⟩ | ⟨hs', hlt, hne, hsame⟩
          · rw [FinDA.toDA_tr] at hnot
            have hf : (decide (s' ∈ L) && decide (p.counter < L.length)) = false := by
              rw [Bool.and_eq_false_iff]; by_contra h
              push Not at h
              exact hnot ⟨of_decide_eq_true (by cases hd : decide (s' ∈ L) <;> simp_all),
                of_decide_eq_true (by cases hd : decide (p.counter < L.length) <;> simp_all)⟩
            simp [hf, h0]
          · have hs'' : s' ∈ L := by rwa [FinDA.toDA_tr] at hs'
            have hnext' : L[p.counter]? = some s' := by simpa [FinDA.toDA_tr] using hnext
            rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hnext'
            simp [hs'', hlt, hnext', hinc]
          · have hs'' : s' ∈ L := by rwa [FinDA.toDA_tr] at hs'
            have hne' : L[p.counter]? ≠ some s' := by simpa [FinDA.toDA_tr] using hne
            rw [List.getElem?_eq_getElem hlt, ne_eq, Option.some.injEq] at hne'
            simp [hs'', hlt, hne', hsame]
    rw [hc_eq]
    dsimp only [pack]
    by_cases h0 : (maxLoopTr A.toDA ZsFin p x).counter = 0
    · simp [h0, hst_next]
    · simp [h0, hst_next]
  -- Accepting-state simulation
  have hacc : ∀ p : MaxLoopState (Fin n) ZsFin,
      (pack p : Fin (baireBuchiConstruction M).2.da.numStates) ∈
        (baireBuchiConstruction M).2.toBuchi.accept ↔ p ∈ maxLoopAccept ZsFin := by
    intro p
    refine (FinBuchi.mem_toBuchi_accept (B := (baireBuchiConstruction M).2)
      (s := pack p)).trans ?_
    change rawMaxLoopAccept n ZsNat (pack p).val = true ↔ p ∈ maxLoopAccept ZsFin
    rw [rawMaxLoopAccept_eq, mem_maxLoopAccept]
    obtain ⟨hst, hcnt⟩ := hdecode p
    dsimp only
    rw [hst, hcnt, ← hZs_map, List.any_map, List.any_eq_true]
    constructor
    · rintro ⟨L, hL, hcond⟩
      simp only [Function.comp_apply, List.length_map, Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq, List.getElem?_map] at hcond
      rcases hcond with ⟨⟨hc, hlen⟩, hlast⟩
      refine ⟨L, hL, hc, hlen, ?_⟩
      cases hLg : L[L.length - 1]? with
      | none => simp [hLg] at hlast
      | some a =>
        simp only [hLg, Option.map_some, Option.some.injEq] at hlast
        exact congrArg some (Fin.ext hlast)
    · rintro ⟨L, hL, hc, hlen, hlast⟩
      refine ⟨L, hL, ?_⟩
      simp [hc, hlen, hlast]
  -- Run simulation
  have hrun : ∀ (ξ : ωSequence (Fin A.numSymbols)) (k : ℕ),
      (packedMaxLoopDA A).toDA.run ξ k =
        pack ((maxLoopBuchiOfLists A.toDA ZsFin).toDA.run ξ k) := by
    intro ξ k
    induction k with
    | zero =>
      refine (DA.run_zero (da := (packedMaxLoopDA A).toDA) (xs := ξ)).trans ?_
      rw [DA.run_zero, FinDA.toDA_start, maxLoopBuchiOfLists_start]
      apply Fin.ext
      change A.start.val = (pack ⟨A.toDA.start, 0, Or.inl rfl⟩).val
      simp only [pack, ↓reduceDIte, FinDA.toDA_start]
    | succ k ih =>
      refine (DA.run_succ (da := (packedMaxLoopDA A).toDA) (xs := ξ) (n := k)).trans ?_
      rw [ih, DA.run_succ, maxLoopBuchiOfLists_tr]
      exact (FinDA.toDA_tr (packedMaxLoopDA A) (pack _) (ξ k)).trans (hsim _ (ξ k))
  -- Conclude via `buchiLang_maxLoopBuchiOfLists`
  have hmain := buchiLang_maxLoopBuchiOfLists A.toDA (terminalSccSet A.toDA) hValid hscc hcov
  rw [← hmain]
  apply ωLanguage.ext
  ext (ξ : ωSequence (Fin A.numSymbols))
  have hL : ξ ∈ ωAcceptor.language (baireBuchiConstruction M).2.toBuchi ↔
      ∃ᶠ k in atTop,
        ((packedMaxLoopDA A).toDA.run ξ k : Fin (baireBuchiConstruction M).2.da.numStates) ∈
          (baireBuchiConstruction M).2.toBuchi.accept := by
    have h1 : ξ ∈ ωAcceptor.language (baireBuchiConstruction M).2.toBuchi ↔
        ∃ᶠ k in atTop, ((baireBuchiConstruction M).2.toBuchi.toDA).run ξ k ∈
          (baireBuchiConstruction M).2.toBuchi.accept := by
      rw [← buchiLang_eq (baireBuchiConstruction M).2.toBuchi]
      exact mem_buchiLang (A := (baireBuchiConstruction M).2.toBuchi.toDA)
        (T := (baireBuchiConstruction M).2.toBuchi.accept) (ξ := ξ)
    rw [h1, FinBuchi.toBuchi_toDA]
    rfl
  have hR : ξ ∈ ωAcceptor.language (maxLoopBuchiOfLists A.toDA ZsFin) ↔
      ∃ᶠ k in atTop, (maxLoopBuchiOfLists A.toDA ZsFin).toDA.run ξ k ∈ maxLoopAccept ZsFin := by
    rw [← buchiLang_eq (maxLoopBuchiOfLists A.toDA ZsFin),
      mem_buchiLang (A := (maxLoopBuchiOfLists A.toDA ZsFin).toDA)
        (T := (maxLoopBuchiOfLists A.toDA ZsFin).accept) (ξ := ξ),
      maxLoopBuchiOfLists_accept]
  refine hL.trans (Iff.trans ?_ hR.symm)
  exact Filter.frequently_congr (Filter.Eventually.of_forall fun k => by
    have hk : ((packedMaxLoopDA A).toDA.run ξ k : Fin (baireBuchiConstruction M).2.da.numStates) =
        pack ((maxLoopBuchiOfLists A.toDA ZsFin).toDA.run ξ k) := hrun ξ k
    rw [hk]
    exact hacc _)

/-- **Section 4.2 correctness theorem**: On every finite deterministic Muller automaton `M`,
`(B₁, B₂) = baireBuchiConstruction M` satisfies:
1. `L(B₁) = L(A, openTable A T)` is open and `B₁` is a weak Büchi automaton,
2. `L(B₂) = L(A, SCC_A^t)`, so `L(B₂)ᶜ` is a meagre `Σ₂`-set,
3. `L(M) Δ L(B₁) ⊆ L(B₂)ᶜ`,
4. `|S₁| ≤ |S|` and `|S₂| = |S| + |S|² ≤ 2 |S|²` (quadratic state size). -/
theorem baireBuchiConstruction_spec (M : FinMuller) :
    let B₁ := (baireBuchiConstruction M).1
    let B₂ := (baireBuchiConstruction M).2
    ωAcceptor.language B₁.toBuchi =
        mullerLang M.da.toDA (openTable M.da.toDA M.toMuller.accept) ∧
      IsOpen (ωAcceptor.language B₁.toBuchi).toSet ∧
      IsWeakBuchi B₁.toBuchi ∧
      ωAcceptor.language B₂.toBuchi = mullerLang M.da.toDA (terminalSccSet M.da.toDA) ∧
      IsMeagre (ωAcceptor.language B₂.toBuchi).toSetᶜ ∧
      IsSigma2 (ωAcceptor.language B₂.toBuchi).toSetᶜ ∧
      symmDiff (ωAcceptor.language M.toMuller).toSet (ωAcceptor.language B₁.toBuchi).toSet ⊆
        (ωAcceptor.language B₂.toBuchi).toSetᶜ ∧
      B₁.da.numStates ≤ M.da.numStates ∧
      B₂.da.numStates = M.da.numStates + M.da.numStates ^ 2 ∧
      B₂.da.numStates ≤ 2 * M.da.numStates ^ 2 := by
  have : Inhabited (Fin M.da.numSymbols) := ⟨⟨0, M.da.numSymbols_pos⟩⟩
  obtain ⟨hL₁, hweak⟩ := buchi1_spec M
  have hL₂ := buchi2_spec M
  have hcompl : (mullerLang M.da.toDA (terminalSccSet M.da.toDA)ᶜ).toSet =
      (mullerLang M.da.toDA (terminalSccSet M.da.toDA)).toSetᶜ := by
    rw [← mullerLang_compl]; rfl
  have hm := isMeagre_and_isSigma2_mullerLang_compl_terminalScc M.da.toDA
  have hpos := M.da.numStates_pos
  have hcard_eq : (baireBuchiConstruction M).2.da.numStates =
      M.da.numStates + M.da.numStates ^ 2 := by
    change M.da.numStates + M.da.numStates * M.da.numStates = M.da.numStates + M.da.numStates ^ 2
    rw [sq]
  have hcard_le : (baireBuchiConstruction M).2.da.numStates ≤ 2 * M.da.numStates ^ 2 := by
    rw [hcard_eq]
    have hle : M.da.numStates ≤ M.da.numStates ^ 2 := by nlinarith
    omega
  refine ⟨hL₁, ?_, hweak, hL₂, ?_, ?_, ?_, mergedFinDA_numStates_le M.da, hcard_eq, hcard_le⟩
  · rw [hL₁]; exact isOpen_mullerLang_openTable M.da.toDA M.toMuller.accept
  · rw [hL₂]; change IsMeagre (mullerLang M.da.toDA (terminalSccSet M.da.toDA)).toSetᶜ
    rw [← hcompl]; exact hm.1
  · rw [hL₂]; change IsSigma2 (mullerLang M.da.toDA (terminalSccSet M.da.toDA)).toSetᶜ
    rw [← hcompl]; exact hm.2
  · rw [hL₁, hL₂]
    change symmDiff (ωAcceptor.language M.toMuller).toSet
        (mullerLang M.da.toDA (openTable M.da.toDA M.toMuller.accept)).toSet ⊆
      (mullerLang M.da.toDA (terminalSccSet M.da.toDA)).toSetᶜ
    rw [← hcompl, ← mullerLang_eq M.toMuller, FinMuller.toMuller_toDA, mullerLang_symmDiff]
    have hle : mullerLang M.da.toDA
        (symmDiff M.toMuller.accept (openTable M.da.toDA M.toMuller.accept)) ≤
        mullerLang M.da.toDA (terminalSccSet M.da.toDA)ᶜ := by
      rw [mullerLang_le_iff]
      intro Z hZ
      exact ⟨symmDiff_openTable_subset M.da.toDA M.toMuller.accept hZ.1, hZ.2⟩
    exact hle

/-! ### Joint non-vacuity witness on a concrete nontrivial Muller automaton -/

/-- Concrete 3-state, 2-symbol deterministic automaton with non-terminal loop `{0}` and
2-state terminal SCC `{1, 2}`: `δ(0, 0) = 0`, `δ(0, 1) = 1`, `δ(1, _) = 2`, `δ(2, _) = 1`. -/
@[expose] def witnessDA : FinDA where
  numStates := 3
  numSymbols := 2
  start := ⟨0, by decide⟩
  numSymbols_pos := by decide
  delta s x :=
    match s.val, x.val with
    | 0, 0 => ⟨0, by decide⟩
    | 0, _ => ⟨1, by decide⟩
    | 1, _ => ⟨2, by decide⟩
    | _, _ => ⟨1, by decide⟩

/-- Concrete Muller automaton on `witnessDA` accepting `{0}` (i.e. `{0^ω}`). -/
@[expose] def witnessMuller : FinMuller where
  da := witnessDA
  table := [fun s => s.val == 0]

/-- **Joint non-vacuity witness**: `witnessMuller` is a concrete 3-state, 2-symbol automaton
simultaneously inhabiting the loop characterization (`{0}, {1, 2} ∈ LOOP_A`), terminal SCCs
(`{1, 2} ∈ SCC_A^t` of size 2, `{0} ∉ SCC_A^t`), non-emptiness and non-universality of `L(M)`,
Theorem 7 / Corollary 8, Lemma 10 (`loopProblem`, `subsetProblem`), and both Section 4.1 and
Section 4.2 constructions (`baireMullerConstruction`, `baireBuchiConstruction`). -/
theorem witness_nontrivial_automatic_baire :
    let M := witnessMuller
    let Z0 : Set (Fin M.da.numStates) := { ⟨0, by decide⟩ }
    let Z12 : Set (Fin M.da.numStates) := { ⟨1, by decide⟩, ⟨2, by decide⟩ }
    let ξ0 : ωSequence (Fin M.da.numSymbols) := ωSequence.const ⟨0, by decide⟩
    let ξ1 : ωSequence (Fin M.da.numSymbols) := ωSequence.const ⟨1, by decide⟩
    Z0 ∈ loopSet M.da.toDA ∧
      Z0 ∉ terminalSccSet M.da.toDA ∧
      Z12 ∈ terminalSccSet M.da.toDA ∧
      ξ0 ∈ ωAcceptor.language M.toMuller ∧
      ξ1 ∉ ωAcceptor.language M.toMuller ∧
      HasAutomaticBaireProperty (ωAcceptor.language M.toMuller) ∧
      (⟨M.da, fun s => s.val == 0⟩ : LoopInstance) ∈ loopProblem ∧
      (⟨M.da, fun s => s.val == 0, fun s => s.val != 2⟩ : SubsetInstance) ∈ subsetProblem ∧
      IsWeakBuchi (baireBuchiConstruction M).1.toBuchi ∧
      (baireBuchiConstruction M).2.da.numStates = 12 := by
  let M := witnessMuller
  let s0 : Fin M.da.numStates := ⟨0, by decide⟩
  let s1 : Fin M.da.numStates := ⟨1, by decide⟩
  let s2 : Fin M.da.numStates := ⟨2, by decide⟩
  let x0 : Fin M.da.numSymbols := ⟨0, by decide⟩
  let x1 : Fin M.da.numSymbols := ⟨1, by decide⟩
  let Z0 : Set (Fin M.da.numStates) := { s0 }
  let Z12 : Set (Fin M.da.numStates) := { s1, s2 }
  let ξ0 : ωSequence (Fin M.da.numSymbols) := ωSequence.const x0
  let ξ1 : ωSequence (Fin M.da.numSymbols) := ωSequence.const x1
  have : Inhabited (Fin M.da.numSymbols) := ⟨x0⟩
  have hrun0 : ∀ k : ℕ, M.da.toDA.run ξ0 k = s0 := by
    intro k
    induction k with
    | zero => rw [DA.run_zero, FinDA.toDA_start]; rfl
    | succ k ih => rw [DA.run_succ, ih, FinDA.toDA_tr]; rfl
  have hinf0 : (M.da.toDA.run ξ0).infOcc = Z0 := by
    ext s
    simp only [ωSequence.infOcc, Set.mem_ofPred_eq, hrun0, Z0, Filter.frequently_atTop]
    exact ⟨fun h => by obtain ⟨k, -, hk⟩ := h 0; exact hk.symm, fun h n => ⟨n, le_rfl, h.symm⟩⟩
  have hrun1 : ∀ k : ℕ, M.da.toDA.run ξ1 (k + 1) = if k % 2 = 0 then s1 else s2 := by
    intro k
    induction k with
    | zero => rw [DA.run_succ, DA.run_zero, FinDA.toDA_start, FinDA.toDA_tr]; rfl
    | succ k ih =>
      rw [DA.run_succ, ih]
      by_cases hpar : k % 2 = 0
      · have hpar' : (k + 1) % 2 ≠ 0 := by omega
        simp only [hpar, hpar', ↓reduceIte, FinDA.toDA_tr]
        rfl
      · have hpar' : (k + 1) % 2 = 0 := by omega
        simp only [hpar, hpar', ↓reduceIte, FinDA.toDA_tr]
        rfl
  have hinf1 : (M.da.toDA.run ξ1).infOcc = Z12 := by
    ext s
    simp only [ωSequence.infOcc, Set.mem_ofPred_eq, Z12, Filter.frequently_atTop]
    constructor
    · intro h
      obtain ⟨k, hk, hsk⟩ := h 1
      have hrun := hrun1 (k - 1)
      rw [show k - 1 + 1 = k by omega, hsk] at hrun
      split_ifs at hrun <;> [exact Or.inl hrun; exact Or.inr hrun]
    · rintro (rfl | rfl) n
      · refine ⟨2 * n + 1, by omega, ?_⟩
        simpa [Nat.mul_mod_right] using hrun1 (2 * n)
      · refine ⟨2 * n + 2, by omega, ?_⟩
        have hodd : (2 * n + 1) % 2 ≠ 0 := by omega
        simpa [hodd] using hrun1 (2 * n + 1)
  have hZ0_loop : Z0 ∈ loopSet M.da.toDA := mem_loopSet.mpr ⟨ξ0, hinf0⟩
  have hZ12_loop : Z12 ∈ loopSet M.da.toDA := mem_loopSet.mpr ⟨ξ1, hinf1⟩
  have hZ0_not_term : Z0 ∉ terminalSccSet M.da.toDA := by
    intro ht
    have hcl := terminalScc_closed ht (show s0 ∈ Z0 from rfl) [x1]
    have hval : M.da.toDA.mtr s0 [x1] = s1 := by
      rw [mtr_cons, FLTS.mtr_nil_eq, FinDA.toDA_tr]; rfl
    rw [hval] at hcl
    have hne : s1 ≠ s0 := by decide
    exact hne hcl
  have hstay12 : ∀ (u : List (Fin M.da.numSymbols)) (q : Fin M.da.numStates),
      q ∈ Z12 → M.da.toDA.mtr q u ∈ Z12 := by
    intro u
    induction u with
    | nil => intro q hq; simpa [FLTS.mtr_nil_eq] using hq
    | cons c cs ih =>
      intro q hq
      rw [mtr_cons, FinDA.toDA_tr]
      apply ih
      rcases hq with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl rfl
  have hZ12_term : Z12 ∈ terminalSccSet M.da.toDA :=
    (mem_terminalSccSet_iff_closed hZ12_loop).mpr fun q hq u => hstay12 u q hq
  have hξ0 : ξ0 ∈ ωAcceptor.language M.toMuller := by
    rw [← mullerLang_eq, mem_mullerLang, FinMuller.toMuller_toDA, hinf0,
      FinMuller.mem_toMuller_accept]
    refine ⟨fun s => s.val == 0, List.mem_cons_self .., ?_⟩
    ext s; fin_cases s <;> simp [Z0, s0, Fin.ext_iff]
  have hξ1 : ξ1 ∉ ωAcceptor.language M.toMuller := by
    rw [← mullerLang_eq, mem_mullerLang, FinMuller.toMuller_toDA, hinf1,
      FinMuller.mem_toMuller_accept]
    rintro ⟨f, hf, hEq⟩
    change f ∈ [fun s : Fin M.da.numStates => s.val == 0] at hf
    rw [List.mem_singleton] at hf
    subst hf
    have hmem : s1 ∈ Z12 := Or.inl rfl
    rw [hEq] at hmem
    simp [s1] at hmem
  have hreg : IsMullerRegular (ωAcceptor.language M.toMuller) :=
    isMullerRegular_iff.mpr ⟨Fin M.da.numStates, inferInstance, M.toMuller, rfl⟩
  have hloop_inst : (⟨M.da, fun s => s.val == 0⟩ : LoopInstance) ∈ loopProblem := by
    rw [mem_loopProblem]
    have heq : { s : Fin M.da.numStates | (s.val == 0) = true } = Z0 := by
      ext s; fin_cases s <;> simp [Z0, s0, Fin.ext_iff]
    rw [heq]
    exact hZ0_loop
  have hsub_inst : (⟨M.da, fun s => s.val == 0, fun s => s.val != 2⟩ : SubsetInstance) ∈
      subsetProblem := by
    rw [mem_subsetProblem]
    intro s hs
    fin_cases s <;> simp_all
  refine ⟨hZ0_loop, hZ0_not_term, hZ12_term, hξ0, hξ1,
    isMullerRegular_hasAutomaticBaireProperty hreg,
    hloop_inst, hsub_inst, (baireBuchiConstruction_spec M).2.2.1, rfl⟩

end Papers.arxiv_2501_15192
