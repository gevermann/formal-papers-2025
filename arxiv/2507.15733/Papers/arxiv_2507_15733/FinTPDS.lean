module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dietrich Kuske, "The theory of reachability
   in trace-pushdown systems", arXiv:2507.15733, https://arxiv.org/abs/2507.15733, DOI:
   https://doi.org/10.46298/fi.16091. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_15733.Reachability

/-!
# Concrete Finite Representation `FinTPDS` and Computable Tables

This module defines the `Primcodable` finite representation `FinTPDS` of a trace-pushdown system
over `Fin numStates` and `Fin numAlpha`, together with its canonical `DependenceAlphabet`,
`PushdownSystem`, independent-set enumeration `equivIndepSet` (with `∅ ↦ 0`), and primitive
recursiveness of all associated finite lookup tables (`depBool`, `depFn`, `validTrans`,
`isIndepMask`, `indepMaskList`, `numIndepSets`, `indepMaskFn`, `maskToIdxFn`, `efnfStepFn`,
and `reachTableNFA`).
-/

public section

namespace Papers.arxiv_2507_15733

/-- Concrete finite encoding of a trace-pushdown system with state set `Fin numStates`, alphabet
`Fin numAlpha`, symmetric-reflexive closure of `depEdges`, and transition list `trans`. -/
@[ext]
structure FinTPDS where
  /-- Number of control states. -/
  numStates : ℕ
  /-- Size of the pushdown alphabet. -/
  numAlpha : ℕ
  /-- Undirected dependence edges (automatically closed under reflexivity and symmetry). -/
  depEdges : List (ℕ × ℕ)
  /-- Transition tuples `(p, a, w, q)` encoding `(p, a, [w], q)`. -/
  trans : List (ℕ × ℕ × List ℕ × ℕ)
  deriving DecidableEq

namespace FinTPDS

/-- Tuple equivalence realizing `Primcodable FinTPDS`. -/
def toTupleEquiv :
    FinTPDS ≃ (ℕ × ℕ) × (List (ℕ × ℕ) × List (ℕ × ℕ × List ℕ × ℕ)) where
  toFun P := ((P.numStates, P.numAlpha), (P.depEdges, P.trans))
  invFun t := ⟨t.1.1, t.1.2, t.2.1, t.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instPrimcodable : Primcodable FinTPDS :=
  Primcodable.ofEquiv _ toTupleEquiv

theorem primrec_numStates : Primrec FinTPDS.numStates :=
  (Primrec.fst.comp Primrec.fst).comp (Primrec.of_equiv (e := toTupleEquiv))

theorem primrec_numAlpha : Primrec FinTPDS.numAlpha :=
  (Primrec.snd.comp Primrec.fst).comp (Primrec.of_equiv (e := toTupleEquiv))

theorem primrec_depEdges : Primrec FinTPDS.depEdges :=
  (Primrec.fst.comp Primrec.snd).comp (Primrec.of_equiv (e := toTupleEquiv))

theorem primrec_trans : Primrec FinTPDS.trans :=
  (Primrec.snd.comp Primrec.snd).comp (Primrec.of_equiv (e := toTupleEquiv))

theorem primrec_mk {α : Type*} [Primcodable α]
    {ns na : α → ℕ} {de : α → List (ℕ × ℕ)} {tr : α → List (ℕ × ℕ × List ℕ × ℕ)}
    (hns : Primrec ns) (hna : Primrec na) (hde : Primrec de) (htr : Primrec tr) :
    Primrec fun a => FinTPDS.mk (ns a) (na a) (de a) (tr a) :=
  (Primrec.of_equiv_symm (e := toTupleEquiv)).comp ((hns.pair hna).pair (hde.pair htr))

/-- Reflexive-symmetric boolean dependence relation of `P`. -/
@[expose] def depBool (P : FinTPDS) (a b : ℕ) : Bool :=
  (a == b) || P.depEdges.contains (a, b) || P.depEdges.contains (b, a)

/-- Characterization of `depBool P a b = true`. -/
theorem depBool_eq_true_iff (P : FinTPDS) (a b : ℕ) :
    P.depBool a b = true ↔ a = b ∨ (a, b) ∈ P.depEdges ∨ (b, a) ∈ P.depEdges := by
  simp only [depBool, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem, or_assoc]

theorem depBool_refl (P : FinTPDS) (a : ℕ) : P.depBool a a = true := by
  simp [depBool]

theorem depBool_symm (P : FinTPDS) (a b : ℕ) : P.depBool a b = P.depBool b a := by
  have hbeq : (a == b) = (b == a) := by simp [eq_comm]
  simp only [depBool, hbeq]
  cases (b == a) <;> cases P.depEdges.contains (a, b) <;> cases P.depEdges.contains (b, a) <;> rfl

/-- Bounded dependence predicate matching `DependenceAlphabet.depFn` on `Fin P.numAlpha`. -/
def depFn (P : FinTPDS) (a b : ℕ) : Bool :=
  if a < P.numAlpha && b < P.numAlpha then P.depBool a b else false

/-- In-range transitions of `P`. -/
def validTrans (P : FinTPDS) : List (ℕ × ℕ × List ℕ × ℕ) :=
  P.trans.filter fun t =>
    decide (t.1 < P.numStates) && decide (t.2.1 < P.numAlpha) &&
      t.2.2.1.all (fun c => decide (c < P.numAlpha)) && decide (t.2.2.2 < P.numStates)

theorem mem_validTrans {P : FinTPDS} {t : ℕ × ℕ × List ℕ × ℕ} :
    t ∈ P.validTrans ↔
      t ∈ P.trans ∧ t.1 < P.numStates ∧ t.2.1 < P.numAlpha ∧
        (∀ c ∈ t.2.2.1, c < P.numAlpha) ∧ t.2.2.2 < P.numStates := by
  simp [validTrans, and_assoc]

/-- Canonical `DependenceAlphabet` induced by `P : FinTPDS`. -/
@[expose] def toDependenceAlphabet (P : FinTPDS) : DependenceAlphabet (Fin P.numAlpha) where
  rel a b := P.depBool a.val b.val = true
  refl a := P.depBool_refl a.val
  symm := fun {a b} h => by rw [P.depBool_symm b.val a.val]; exact h

instance instDecidableRelDep (P : FinTPDS) : DecidableRel P.toDependenceAlphabet.rel :=
  fun a b => inferInstanceAs (Decidable (P.depBool a.val b.val = true))

theorem toDependenceAlphabet_rel (P : FinTPDS) (a b : Fin P.numAlpha) :
    P.toDependenceAlphabet.rel a b ↔ P.depBool a.val b.val = true := by rfl

/-- Lift a numeric word to `List (Fin S)` if all letters are `< S`. -/
def liftWord (S : ℕ) : List ℕ → Option (List (Fin S))
  | [] => some []
  | a :: ws =>
    if h : a < S then (liftWord S ws).map (⟨a, h⟩ :: ·) else none

theorem liftWord_eq_some_iff {S : ℕ} {w : List ℕ} {w' : List (Fin S)} :
    liftWord S w = some w' ↔ w'.map Fin.val = w := by
  induction w generalizing w' with
  | nil =>
    cases w' <;> simp [liftWord]
  | cons a ws ih =>
    simp only [liftWord]
    by_cases ha : a < S
    · simp only [ha, ↓reduceDIte, Option.map_eq_some_iff]
      constructor
      · rintro ⟨u, hu, rfl⟩
        simp [ih.mp hu]
      · intro hmap
        cases w' with
        | nil => simp at hmap
        | cons x xs =>
          simp only [List.map_cons, List.cons.injEq] at hmap
          refine ⟨xs, ih.mpr hmap.2, ?_⟩
          congr 1
          exact Fin.ext hmap.1.symm
    · simp only [ha, ↓reduceDIte, reduceCtorEq, false_iff]
      intro hmap
      cases w' with
      | nil => simp at hmap
      | cons x xs =>
        simp only [List.map_cons, List.cons.injEq] at hmap
        exact ha (hmap.1 ▸ x.isLt)

/-- Canonical `PushdownSystem` induced by `P : FinTPDS` (exposed so `.D = P.toDependenceAlphabet`
reduces definitionally across modules). -/
@[expose]
def toPushdownSystem (P : FinTPDS) : PushdownSystem (Fin P.numStates) (Fin P.numAlpha) where
  D := P.toDependenceAlphabet
  transitions :=
    (P.validTrans.filterMap fun t =>
      if h1 : t.1 < P.numStates then
        if h2 : t.2.1 < P.numAlpha then
          if h3 : t.2.2.2 < P.numStates then
            (liftWord P.numAlpha t.2.2.1).map fun w' =>
              (⟨t.1, h1⟩, ⟨t.2.1, h2⟩, w', ⟨t.2.2.2, h3⟩)
          else none
        else none
      else none).toFinset

/-- `P` defines a valid trace-pushdown system. -/
def IsTPDS (P : FinTPDS) : Prop :=
  P.toPushdownSystem.IsTPDS

theorem isTPDS_iff (P : FinTPDS) : P.IsTPDS ↔ P.toPushdownSystem.IsTPDS :=
  Iff.rfl

instance instDecidableRelPushdownDep (P : FinTPDS) : DecidableRel P.toPushdownSystem.D.rel :=
  P.instDecidableRelDep

/-- `P` defines a loop-connected trace-pushdown system. -/
def IsLoopConnectedTPDS (P : FinTPDS) : Prop :=
  P.toPushdownSystem.IsTPDS ∧ P.toPushdownSystem.IsLoopConnected

theorem isLoopConnectedTPDS_iff (P : FinTPDS) :
    P.IsLoopConnectedTPDS ↔ P.toPushdownSystem.IsTPDS ∧ P.toPushdownSystem.IsLoopConnected :=
  Iff.rfl

theorem depFn_eq (P : FinTPDS) :
    P.toDependenceAlphabet.depFn (Equiv.refl (Fin P.numAlpha)) = P.depFn := by
  funext a b
  apply Bool.eq_iff_iff.mpr
  rw [P.toDependenceAlphabet.depFn_eq_true_iff]
  simp only [FinTPDS.depFn, Equiv.refl_symm, Equiv.refl_apply, toDependenceAlphabet_rel]
  by_cases ha : a < P.numAlpha
  · by_cases hb : b < P.numAlpha
    · simp [ha, hb]
    · simp [ha, hb]
  · simp [ha]

theorem transMatches_validTrans (P : FinTPDS) :
    P.toPushdownSystem.TransMatches (Equiv.refl _) (Equiv.refl _) P.validTrans := by
  rw [PushdownSystem.transMatches_iff]
  refine ⟨fun t ht => (mem_validTrans.mp ht).2, fun p a w q => ?_⟩
  simp only [toPushdownSystem, List.mem_toFinset, List.mem_filterMap, Equiv.refl_apply]
  constructor
  · rintro ⟨⟨t1, t2, t3, t4⟩, ht, hsome⟩
    obtain ⟨_, h1, h2, _, h3⟩ := mem_validTrans.mp ht
    simp only [h1, h2, h3, ↓reduceDIte, Option.map_eq_some_iff] at hsome
    obtain ⟨w', hw', heq⟩ := hsome
    simp only [Prod.mk.injEq, Fin.ext_iff] at heq
    rcases heq with ⟨rfl, rfl, rfl, rfl⟩
    have hw : w'.map Fin.val = t3 := liftWord_eq_some_iff.mp hw'
    rwa [hw]
  · intro ht
    refine ⟨(p.val, a.val, w.map Fin.val, q.val), ht, ?_⟩
    simp only [p.isLt, a.isLt, q.isLt, ↓reduceDIte, Option.map_eq_some_iff]
    exact ⟨w, liftWord_eq_some_iff.mpr rfl, rfl⟩

theorem mem_transitions_toPushdownSystem {P : FinTPDS} {p q : Fin P.numStates}
    {a : Fin P.numAlpha} {w : List (Fin P.numAlpha)} :
    (p, a, w, q) ∈ P.toPushdownSystem.transitions ↔
      (p.val, a.val, w.map Fin.val, q.val) ∈ P.trans := by
  have htm := P.transMatches_validTrans
  rw [PushdownSystem.transMatches_iff] at htm
  rw [htm.2 p a w q, mem_validTrans]
  simp only [Equiv.refl_apply, p.isLt, a.isLt, q.isLt, List.mem_map, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂, Fin.isLt, implies_true, and_true]

/-! ### Canonical Independent-Set Enumeration -/

/-- Test whether an `S`-bit mask `m` encodes a pairwise independent set of letters. -/
def isIndepMask (P : FinTPDS) (m : ℕ) : Bool :=
  (List.range P.numAlpha).all fun a =>
    !FinNFA.bitAt m a ||
      (List.range P.numAlpha).all fun b =>
        !FinNFA.bitAt m b || (a == b) || !P.depBool a b

theorem isIndepMask_eq_true (P : FinTPDS) (m : ℕ) :
    P.isIndepMask m = true ↔
      ∀ a < P.numAlpha, FinNFA.bitAt m a = true →
        ∀ b < P.numAlpha, FinNFA.bitAt m b = true → a ≠ b → P.depBool a b = false := by
  simp only [isIndepMask, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_eq_eq_not, Bool.not_true, beq_iff_eq]
  constructor
  · intro h a ha hma b hb hmb hne
    rcases h a ha with hfa | hinner
    · exact absurd (hma.symm.trans hfa) (by decide)
    · rcases hinner b hb with (hfb | hab) | hdep
      · exact absurd (hmb.symm.trans hfb) (by decide)
      · exact absurd hab hne
      · exact hdep
  · intro h a ha
    cases hma : FinNFA.bitAt m a
    · exact Or.inl rfl
    · right
      intro b hb
      cases hmb : FinNFA.bitAt m b
      · exact Or.inl (Or.inl rfl)
      · by_cases hab : a = b
        · exact Or.inl (Or.inr hab)
        · exact Or.inr (h a ha hma b hb hmb hab)

/-- Canonical duplicate-free list of bitmasks of all independent sets of `P` (starting with `0`). -/
def indepMaskList (P : FinTPDS) : List ℕ :=
  (List.range (2 ^ P.numAlpha)).filter P.isIndepMask

theorem nodup_indepMaskList (P : FinTPDS) : P.indepMaskList.Nodup :=
  List.nodup_range.filter _

theorem mem_indepMaskList (P : FinTPDS) (m : ℕ) :
    m ∈ P.indepMaskList ↔ m < 2 ^ P.numAlpha ∧ P.isIndepMask m = true := by
  simp [indepMaskList]

theorem zero_head_indepMaskList (P : FinTPDS) :
    ∃ rest, P.indepMaskList = 0 :: rest := by
  have hpos : 0 < 2 ^ P.numAlpha := Nat.pos_of_ne_zero (by positivity)
  have hrange : ∃ tl, List.range (2 ^ P.numAlpha) = 0 :: tl := by
    cases h : 2 ^ P.numAlpha with
    | zero => omega
    | succ k => exact ⟨(List.range k).map Nat.succ, List.range_succ_eq_map⟩
  obtain ⟨tl, htl⟩ := hrange
  have h0 : P.isIndepMask 0 = true := (P.isIndepMask_eq_true 0).mpr (by simp)
  exact ⟨tl.filter P.isIndepMask, by simp [indepMaskList, htl, h0]⟩

/-- Number of independent sets `|𝔉|` of `P`. -/
def numIndepSets (P : FinTPDS) : ℕ := P.indepMaskList.length

theorem numIndepSets_pos (P : FinTPDS) : 0 < P.numIndepSets := by
  obtain ⟨rest, hrest⟩ := P.zero_head_indepMaskList
  simp [numIndepSets, hrest]

/-- Bitmask of independent set index `idx`. -/
def indepMaskFn (P : FinTPDS) (idx : ℕ) : ℕ := P.indepMaskList.getD idx 0

/-- Index of independent set bitmask `m`. -/
def maskToIdxFn (P : FinTPDS) (m : ℕ) : ℕ :=
  ((List.range P.numIndepSets).find? fun idx => decide (P.indepMaskFn idx = m)).getD 0

/-- Boolean `eFNF` step predicate on independent set indices `< P.numIndepSets`. -/
def efnfStepFn (P : FinTPDS) (a b : ℕ) : Bool :=
  if a < P.numIndepSets && b < P.numIndepSets then
    FinNFA.depSubsetMask P.numAlpha P.depFn (P.indepMaskFn a) (P.indepMaskFn b)
  else false

private def maskToIndepSet (P : FinTPDS) (m : ℕ) (hm : P.isIndepMask m = true) :
    P.toDependenceAlphabet.IndepSet where
  toFinset := Finset.univ.filter fun a : Fin P.numAlpha => FinNFA.bitAt m a.val = true
  pairwise_indep := by
    intro a ha b hb hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    rw [P.toDependenceAlphabet.indep_iff_not_rel, toDependenceAlphabet_rel]
    have hval : a.val ≠ b.val := fun h => hne (Fin.ext h)
    rw [(P.isIndepMask_eq_true m).mp hm a.val a.isLt ha b.val b.isLt hb hval]
    decide

private theorem maskOfFinset_maskToIndepSet (P : FinTPDS) {m : ℕ}
    (hlt : m < 2 ^ P.numAlpha) (hm : P.isIndepMask m = true) :
    FinNFA.maskOfFinset (Equiv.refl (Fin P.numAlpha)) (P.maskToIndepSet m hm).toFinset = m := by
  apply FinNFA.eq_of_bitAt_eq (FinNFA.maskOfFinset_lt _ _) hlt
  intro i hi
  apply Bool.eq_iff_iff.mpr
  rw [FinNFA.bitAt_maskOfFinset]
  simp [maskToIndepSet, hi]

private theorem maskOfFinset_mem_indepMaskList (P : FinTPDS)
    (X : P.toDependenceAlphabet.IndepSet) :
    FinNFA.maskOfFinset (Equiv.refl (Fin P.numAlpha)) X.toFinset ∈ P.indepMaskList := by
  rw [mem_indepMaskList]
  refine ⟨FinNFA.maskOfFinset_lt _ _, (P.isIndepMask_eq_true _).mpr ?_⟩
  intro a ha hma b hb hmb hne
  have haX : ⟨a, ha⟩ ∈ X.toFinset := by
    simpa using ((FinNFA.bitAt_maskOfFinset (Equiv.refl _) X.toFinset a).mp hma).2
  have hbX : ⟨b, hb⟩ ∈ X.toFinset := by
    simpa using ((FinNFA.bitAt_maskOfFinset (Equiv.refl _) X.toFinset b).mp hmb).2
  have hind := X.pairwise_indep ⟨a, ha⟩ haX ⟨b, hb⟩ hbX (fun h => hne (congrArg Fin.val h))
  rw [P.toDependenceAlphabet.indep_iff_not_rel, toDependenceAlphabet_rel] at hind
  cases hd : P.depBool a b
  · rfl
  · exact False.elim (hind hd)

/-- Canonical equivalence `P.toDependenceAlphabet.IndepSet ≃ Fin P.numIndepSets` mapping `∅ ↦ 0`. -/
def equivIndepSet (P : FinTPDS) : P.toDependenceAlphabet.IndepSet ≃ Fin P.numIndepSets where
  toFun X :=
    ⟨P.indepMaskList.idxOf (FinNFA.maskOfFinset (Equiv.refl (Fin P.numAlpha)) X.toFinset),
      List.idxOf_lt_length_of_mem (P.maskOfFinset_mem_indepMaskList X)⟩
  invFun i :=
    let hm := (P.mem_indepMaskList (P.indepMaskList[i.val]'i.isLt)).mp (List.getElem_mem i.isLt)
    P.maskToIndepSet (P.indepMaskList[i.val]'i.isLt) hm.2
  left_inv X := by
    apply DependenceAlphabet.IndepSet.ext
    ext a
    simp only [maskToIndepSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (congrArg (fun m => FinNFA.bitAt m a.val = true)
      (List.getElem_idxOf (xs := P.indepMaskList) _)).to_iff.trans
      (FinNFA.bitAt_maskOfFinset_apply (Equiv.refl _) X.toFinset a)
  right_inv i := by
    apply Fin.ext
    dsimp only
    have hm := (P.mem_indepMaskList (P.indepMaskList[i.val]'i.isLt)).mp (List.getElem_mem i.isLt)
    rw [P.maskOfFinset_maskToIndepSet hm.1 hm.2]
    exact P.nodup_indepMaskList.idxOf_getElem i.val i.isLt

theorem equivIndepSet_empty (P : FinTPDS) :
    (P.equivIndepSet (DependenceAlphabet.IndepSet.empty P.toDependenceAlphabet)).val = 0 := by
  dsimp only [equivIndepSet, Equiv.coe_fn_mk]
  rw [DependenceAlphabet.IndepSet.toFinset_empty, FinNFA.maskOfFinset_empty]
  obtain ⟨rest, hrest⟩ := P.zero_head_indepMaskList
  simp [hrest]

theorem indepMaskFn_eq (P : FinTPDS) :
    P.toDependenceAlphabet.indepMaskFn (Equiv.refl (Fin P.numAlpha)) P.equivIndepSet =
      P.indepMaskFn := by
  funext idx
  rw [P.toDependenceAlphabet.indepMaskFn_eq]
  simp only [FinTPDS.indepMaskFn, List.getD_eq_getElem?_getD]
  by_cases h : idx < P.numIndepSets
  · simp only [h, ↓reduceDIte, List.getElem?_eq_getElem h, Option.getD_some]
    dsimp only [equivIndepSet, Equiv.coe_fn_symm_mk]
    have hm := (P.mem_indepMaskList (P.indepMaskList[idx]'h)).mp (List.getElem_mem h)
    exact P.maskOfFinset_maskToIndepSet hm.1 hm.2
  · simp only [h, ↓reduceDIte, List.getElem?_eq_none (not_lt.mp h), Option.getD_none]

theorem maskToIdxFn_eq (P : FinTPDS) :
    P.toDependenceAlphabet.maskToIdxFn (Equiv.refl (Fin P.numAlpha)) P.equivIndepSet =
      P.maskToIdxFn := by
  funext m
  rw [P.toDependenceAlphabet.maskToIdxFn_eq, P.indepMaskFn_eq]
  rfl

theorem efnfStepFn_eq (P : FinTPDS) :
    P.toDependenceAlphabet.efnfStepFn P.equivIndepSet = P.efnfStepFn := by
  funext a b
  apply Bool.eq_iff_iff.mpr
  rw [P.toDependenceAlphabet.efnfStepFn_eq_true_iff]
  simp only [FinTPDS.efnfStepFn, Bool.and_eq_true, decide_eq_true_eq]
  by_cases ha : a < P.numIndepSets
  · by_cases hb : b < P.numIndepSets
    · simp only [ha, hb, and_self, ↓reduceIte, exists_true_left, FinNFA.depSubsetMask_eq_true]
      have hmA : P.indepMaskFn a =
          FinNFA.maskOfFinset (Equiv.refl _) (P.equivIndepSet.symm ⟨a, ha⟩).toFinset := by
        rw [← P.indepMaskFn_eq, P.toDependenceAlphabet.indepMaskFn_eq]
        simp [ha]
      have hmB : P.indepMaskFn b =
          FinNFA.maskOfFinset (Equiv.refl _) (P.equivIndepSet.symm ⟨b, hb⟩).toFinset := by
        rw [← P.indepMaskFn_eq, P.toDependenceAlphabet.indepMaskFn_eq]
        simp [hb]
      rw [hmA, hmB]
      constructor
      · intro h x hx hxb
        have hxB : ⟨x, hx⟩ ∈ (P.equivIndepSet.symm ⟨b, hb⟩).toFinset :=
          ((FinNFA.bitAt_maskOfFinset (Equiv.refl _) _ x).mp hxb).2
        obtain ⟨y, hyA, hyx⟩ := h ⟨x, hx⟩ hxB
        refine ⟨y.val, y.isLt,
          (FinNFA.bitAt_maskOfFinset_apply (Equiv.refl _) _ y).mpr hyA, ?_⟩
        simp [FinTPDS.depFn, y.isLt, hx, (P.toDependenceAlphabet_rel _ _).mp hyx]
      · intro h x hxB
        have hxb : FinNFA.bitAt (FinNFA.maskOfFinset (Equiv.refl _)
            (P.equivIndepSet.symm ⟨b, hb⟩).toFinset) x.val = true :=
          (FinNFA.bitAt_maskOfFinset_apply (Equiv.refl _) _ x).mpr hxB
        obtain ⟨y, hy, hyA, hdep⟩ := h x.val x.isLt hxb
        refine ⟨⟨y, hy⟩, ((FinNFA.bitAt_maskOfFinset (Equiv.refl _) _ y).mp hyA).2, ?_⟩
        simpa [FinTPDS.depFn, hy, x.isLt, toDependenceAlphabet_rel] using hdep
    · simp [ha, hb]
  · simp [ha]

/-- Effective reachability `FinNFA` for `reach_{p,q}` of `P : FinTPDS`. -/
def reachRelNFA (P : FinTPDS) (p q : ℕ) : FinNFA :=
  FinNFA.reachRelNFA P.numStates P.numAlpha P.numIndepSets 0 P.depFn P.efnfStepFn
    P.indepMaskFn P.maskToIdxFn P.validTrans p q

theorem acceptsRel₂_reachRelNFA (P : FinTPDS) (hP : P.IsLoopConnectedTPDS)
    (p q : Fin P.numStates) :
    P.toDependenceAlphabet.AcceptsRel₂ P.equivIndepSet
      (P.reachRelNFA p.val q.val) (P.toPushdownSystem.reachRel p q) := by
  have hr := P.toPushdownSystem.acceptsRel₂_reachRelNFA hP.1 hP.2 (Equiv.refl _) (Equiv.refl _)
    P.equivIndepSet P.transMatches_validTrans p q
  change P.toDependenceAlphabet.AcceptsRel₂ P.equivIndepSet
      (FinNFA.reachRelNFA P.numStates P.numAlpha P.numIndepSets
        (P.equivIndepSet (DependenceAlphabet.IndepSet.empty P.toDependenceAlphabet)).val
        (P.toDependenceAlphabet.depFn (Equiv.refl _))
        (P.toDependenceAlphabet.efnfStepFn P.equivIndepSet)
        (P.toDependenceAlphabet.indepMaskFn (Equiv.refl _) P.equivIndepSet)
        (P.toDependenceAlphabet.maskToIdxFn (Equiv.refl _) P.equivIndepSet)
        P.validTrans p.val q.val)
      (P.toPushdownSystem.reachRel p q) at hr
  rw [P.equivIndepSet_empty, P.depFn_eq, P.efnfStepFn_eq, P.indepMaskFn_eq, P.maskToIdxFn_eq]
    at hr
  exact hr

/-- Replace the transition list of `P` while keeping control states, alphabet, and dependence
relation identical (for the restricted-reachability clause of the Section 5 Remark). -/
@[expose] def restrictTrans (P : FinTPDS) (trans' : List (ℕ × ℕ × List ℕ × ℕ)) : FinTPDS :=
  ⟨P.numStates, P.numAlpha, P.depEdges, trans'⟩

theorem primrec₂_restrictTrans : Primrec₂ FinTPDS.restrictTrans := by
  unfold Primrec₂
  exact primrec_mk (primrec_numStates.comp Primrec.fst) (primrec_numAlpha.comp Primrec.fst)
    (primrec_depEdges.comp Primrec.fst) Primrec.snd

theorem acceptsRel₂_reachRelNFA_restrictTrans (P : FinTPDS) (trans' : List (ℕ × ℕ × List ℕ × ℕ))
    (hP' : (P.restrictTrans trans').IsLoopConnectedTPDS) (p q : Fin P.numStates) :
    P.toDependenceAlphabet.AcceptsRel₂ P.equivIndepSet
      ((P.restrictTrans trans').reachRelNFA p.val q.val)
      ((P.restrictTrans trans').toPushdownSystem.reachRel p q) :=
  (P.restrictTrans trans').acceptsRel₂_reachRelNFA hP' p q

/-! ### Primitive Recursiveness of `FinTPDS` Tables -/

theorem primrec_depBool : Primrec fun p : FinTPDS × ℕ × ℕ => p.1.depBool p.2.1 p.2.2 :=
  Primrec.or.comp
    (Primrec.or.comp
      (Primrec.beq.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
      (primrec₂_list_contains.comp (primrec_depEdges.comp Primrec.fst) Primrec.snd))
    (primrec₂_list_contains.comp (primrec_depEdges.comp Primrec.fst)
      ((Primrec.snd.comp Primrec.snd).pair (Primrec.fst.comp Primrec.snd)))

theorem primrec_depFn : Primrec fun p : FinTPDS × ℕ × ℕ => p.1.depFn p.2.1 p.2.2 :=
  primrec_ite_bool
    (Primrec.and.comp
      (Primrec.nat_lt.decide.comp (Primrec.fst.comp Primrec.snd)
        (primrec_numAlpha.comp Primrec.fst))
      (Primrec.nat_lt.decide.comp (Primrec.snd.comp Primrec.snd)
        (primrec_numAlpha.comp Primrec.fst)))
    primrec_depBool (Primrec.const false)

theorem primrec_validTrans : Primrec FinTPDS.validTrans :=
  primrec_list_filter primrec_trans
    (Primrec.and.comp
      (Primrec.and.comp
        (Primrec.and.comp
          (Primrec.nat_lt.decide.comp (Primrec.fst.comp Primrec.snd)
            (primrec_numStates.comp Primrec.fst))
          (Primrec.nat_lt.decide.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
            (primrec_numAlpha.comp Primrec.fst)))
        (Primrec.list_all (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
          (Primrec.nat_lt.decide.comp Primrec.snd
            (primrec_numAlpha.comp (Primrec.fst.comp Primrec.fst))).to₂))
      (Primrec.nat_lt.decide.comp
        (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
        (primrec_numStates.comp Primrec.fst))).to₂

private theorem primrec_isIndepMask_gen {α : Type*} [Primcodable α]
    {S : α → ℕ} {dep : α → ℕ → ℕ → Bool} {m : α → ℕ}
    (hS : Primrec S) (hdep : Primrec fun p : α × ℕ × ℕ => dep p.1 p.2.1 p.2.2) (hm : Primrec m) :
    Primrec fun x =>
      (List.range (S x)).all fun a =>
        !FinNFA.bitAt (m x) a ||
          (List.range (S x)).all fun b =>
            !FinNFA.bitAt (m x) b || (a == b) || !dep x a b := by
  refine Primrec.list_all (Primrec.list_range.comp hS) ?_
  unfold Primrec₂
  refine Primrec.or.comp (Primrec.not.comp (FinNFA.primrec₂_bitAt.comp (hm.comp Primrec.fst)
    Primrec.snd)) ?_
  refine Primrec.list_all (Primrec.list_range.comp (hS.comp Primrec.fst)) ?_
  unfold Primrec₂
  have hx : Primrec fun z : (α × ℕ) × ℕ => z.1.1 := Primrec.fst.comp Primrec.fst
  have ha : Primrec fun z : (α × ℕ) × ℕ => z.1.2 := Primrec.snd.comp Primrec.fst
  have hb : Primrec fun z : (α × ℕ) × ℕ => z.2 := Primrec.snd
  exact Primrec.or.comp
    (Primrec.or.comp
      (Primrec.not.comp (FinNFA.primrec₂_bitAt.comp (hm.comp hx) hb))
      (Primrec.beq.comp ha hb))
    (Primrec.not.comp (hdep.comp (hx.pair (ha.pair hb))))

theorem primrec₂_isIndepMask : Primrec₂ FinTPDS.isIndepMask :=
  (primrec_isIndepMask_gen (dep := fun p : FinTPDS × ℕ => p.1.depBool)
    (primrec_numAlpha.comp Primrec.fst)
    (primrec_depBool.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd))
    Primrec.snd).to₂

theorem primrec_indepMaskList : Primrec FinTPDS.indepMaskList :=
  primrec_list_filter
    (Primrec.list_range.comp (primrec₂_nat_pow.comp (Primrec.const 2) primrec_numAlpha))
    primrec₂_isIndepMask

theorem primrec_numIndepSets : Primrec FinTPDS.numIndepSets :=
  Primrec.list_length.comp primrec_indepMaskList

theorem primrec₂_indepMaskFn : Primrec₂ FinTPDS.indepMaskFn :=
  (primrec_list_getD (primrec_indepMaskList.comp Primrec.fst) Primrec.snd (Primrec.const 0)).to₂

theorem primrec₂_maskToIdxFn : Primrec₂ FinTPDS.maskToIdxFn :=
  (Primrec.option_getD.comp
    (primrec_list_find? (Primrec.list_range.comp (primrec_numIndepSets.comp Primrec.fst))
      (Primrec.eq.decide.comp
        (primrec₂_indepMaskFn.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
        (Primrec.snd.comp Primrec.fst)).to₂)
    (Primrec.const 0)).to₂

theorem primrec_efnfStepFn : Primrec fun p : FinTPDS × ℕ × ℕ => p.1.efnfStepFn p.2.1 p.2.2 := by
  have hdepZ : Primrec fun q : (FinTPDS × ℕ × ℕ) × ℕ × ℕ => q.1.1.depFn q.2.1 q.2.2 :=
    primrec_depFn.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)
  exact primrec_ite_bool
    (Primrec.and.comp
      (Primrec.nat_lt.decide.comp (Primrec.fst.comp Primrec.snd)
        (primrec_numIndepSets.comp Primrec.fst))
      (Primrec.nat_lt.decide.comp (Primrec.snd.comp Primrec.snd)
        (primrec_numIndepSets.comp Primrec.fst)))
    (FinNFA.primrec_depSubsetMask
      (dep := fun p : FinTPDS × ℕ × ℕ => p.1.depFn)
      (primrec_numAlpha.comp Primrec.fst) hdepZ
      (primrec₂_indepMaskFn.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (primrec₂_indepMaskFn.comp Primrec.fst (Primrec.snd.comp Primrec.snd)))
    (Primrec.const false)

theorem primrec_reachRelNFA :
    Primrec fun p : FinTPDS × ℕ × ℕ => p.1.reachRelNFA p.2.1 p.2.2 := by
  have hdepZ : Primrec fun q : (FinTPDS × ℕ × ℕ) × ℕ × ℕ => q.1.1.depFn q.2.1 q.2.2 :=
    primrec_depFn.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)
  have hefnfZ : Primrec fun q : (FinTPDS × ℕ × ℕ) × ℕ × ℕ => q.1.1.efnfStepFn q.2.1 q.2.2 :=
    primrec_efnfStepFn.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)
  exact FinNFA.primrec_reachRelNFA
    (dep := fun p : FinTPDS × ℕ × ℕ => p.1.depFn)
    (efnfStep := fun p : FinTPDS × ℕ × ℕ => p.1.efnfStepFn)
    (indepMask := fun p : FinTPDS × ℕ × ℕ => p.1.indepMaskFn)
    (maskToIdx := fun p : FinTPDS × ℕ × ℕ => p.1.maskToIdxFn)
    (primrec_numStates.comp Primrec.fst) (primrec_numAlpha.comp Primrec.fst)
    (primrec_numIndepSets.comp Primrec.fst) (Primrec.const 0)
    hdepZ hefnfZ
    (primrec₂_indepMaskFn.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
    (primrec₂_maskToIdxFn.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
    (primrec_validTrans.comp Primrec.fst)
    (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)

end FinTPDS

end Papers.arxiv_2507_15733
