module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Nicol, Markus Frohme, "Deconstructing
   Subset Construction -- Reducing While Determinizing", arXiv:2505.10319,
   https://arxiv.org/abs/2505.10319. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_10319.Applications

/-!
# Counterexample for Unordered-Scan CCLS with Literal Algorithm 1, Repairs, and Witnesses

This module provides a concrete, self-contained 9-state NFA witness (`counterNFA`) over a
3-symbol alphabet (`Fin 3`) demonstrating a subtle interaction between Algorithm 1 line 14
(`main.tex:294-295`, re-querying `c' ← GET_R(C)` when popping from `Q`) and the literal
unordered-scan CCLS registry (`main.tex:470, 478`, skipping singletons when `Q_p ≠ Q_s` and
iterating over an unordered set of lattices):

- `counterNFA` is already simulation-equivalence minimal (`counterSim_iff_faSimilarity` shows
  `counterSim` equals exact `FASimilarity counterNFA` and is antisymmetric, forming a genuine
  `IsSimPartialOrder counterNFA counterSim`).
- Under literal `otfRun` with `cclsRegistryUnordered counterSim` and `alwaysThreshold (Fin 3)`,
  an intermediate minimization merges two explored lattices into a broader lattice scanned ahead of
  the unexplored interval lattice of metastate `{1, 2, 3}` (state `1`). Line 14 then resolves
  `GET({1, 2, 3}) = some 2` instead of `some 1`, leaving reachable state `1` permanently unexplored
  with missing transitions and causing `[0, 2] ∈ language counterNFA` to be rejected
  (`unordered_ccls_algorithm1_counterexample`).
- Both sharp repairs formalized in `CCLSRegistry.lean` and `OTFVariants.lean` succeed on
  `counterNFA` with exact language equivalence (`counterNFA_ccls_repair_correct` and
  `counterNFA_paired_repair_correct`).
- The final section records joint intended-domain non-vacuity witnesses exercising OTF-CCL,
  OTF-CCLS, `ccls_strictly_stronger_put_coverage`, `brz_ccl_isMinimal`, `adaptiveThreshold`, and
  `IsModularNFA`.

## Main definitions

- `Papers.arxiv_2505_10319.counterTr`, `Papers.arxiv_2505_10319.counterNFA`,
  `Papers.arxiv_2505_10319.counterSim`
- `Papers.arxiv_2505_10319.modularWitnessNFA`

## Main results

- `Papers.arxiv_2505_10319.counterSim_isSimPartialOrder`,
  `Papers.arxiv_2505_10319.counterSim_iff_faSimilarity`
- `Papers.arxiv_2505_10319.unordered_ccls_algorithm1_counterexample`
- `Papers.arxiv_2505_10319.counterNFA_ccls_repair_correct`,
  `Papers.arxiv_2505_10319.counterNFA_paired_repair_correct`
- `Papers.arxiv_2505_10319.intended_domain_nonvacuity_witness`
-/

public section

namespace Papers.arxiv_2505_10319

open Cslib Cslib.Automata Cslib.Automata.Acceptor Cslib.LTS

section CounterexampleNFA

/-- Computable transition relation of the 9-state counterexample NFA (`0=init, 1=a, 2=b, 3=c,
4=d, 5=u0, 6=u1, 7=u01, 8=acc`) over `Fin 3`. -/
@[expose]
def counterTr (s : Fin 9) (i : Fin 3) (t : Fin 9) : Bool :=
  match s.val, i.val, t.val with
  | 0, 0, 1 | 0, 0, 2 | 0, 0, 3 => true
  | 0, 1, 1 => true
  | 0, 2, 1 | 0, 2, 3 | 0, 2, 4 => true
  | 1, 0, 5 | 1, 0, 6 => true
  | 1, 1, 5 | 1, 1, 6 => true
  | 1, 2, 8 => true
  | 2, 2, 8 => true
  | 3, 0, 7 => true
  | 4, 1, 7 => true
  | 5, 0, 8 => true
  | 6, 1, 8 => true
  | 7, 0, 8 | 7, 1, 8 => true
  | _, _, _ => false

/-- Concrete 9-state, 3-symbol NFA witnessing the interaction between literal Algorithm 1 line 14
and unordered-scan CCLS (`main.tex:294-295, 470, 478`). -/
@[expose]
def counterNFA : NA.FinAcc (Fin 9) (Fin 3) where
  Tr s i t := counterTr s i t = true
  start := {0}
  accept := {8}

/-- Explicit partial order on `Fin 9` equal to exact `FASimilarity counterNFA`:
`x ⪯ y ↔ x = y ∨ (x = 2 ∧ y = 1) ∨ (x = 5 ∧ y = 7) ∨ (x = 6 ∧ y = 7)`. -/
@[expose]
def counterSim (x y : Fin 9) : Prop :=
  x = y ∨ (x = 2 ∧ y = 1) ∨ (x = 5 ∧ y = 7) ∨ (x = 6 ∧ y = 7)

instance instDecidableCounterSim : DecidableRel counterSim := by
  intro x y
  unfold counterSim
  infer_instance

/-- `counterSim` is a valid simulation partial order on `counterNFA`. -/
theorem counterSim_isSimPartialOrder : IsSimPartialOrder counterNFA counterSim where
  isSim := by
    refine ⟨?_, ?_⟩
    · intro x y hxy hx
      have h : ∀ x y : Fin 9, counterSim x y → x = 8 → y = 8 := by decide
      exact h x y hxy hx
    · intro x y hxy i x' htr
      have h : ∀ x y : Fin 9, counterSim x y → ∀ i : Fin 3, ∀ x' : Fin 9,
          counterTr x i x' = true → ∃ y' : Fin 9, counterTr y i y' = true ∧ counterSim x' y' := by
        decide
      exact h x y hxy i x' htr
  refl x := Or.inl rfl
  trans a b c hab hbc := by
    have h : ∀ a b c : Fin 9, counterSim a b → counterSim b c → counterSim a c := by decide
    exact h a b c hab hbc
  antisymm a b hab hba := by
    have h : ∀ a b : Fin 9, counterSim a b → counterSim b a → a = b := by decide
    exact h a b hab hba

private lemma mem_stateLang_counterNFA_word {s : Fin 9} {w : List (Fin 3)} :
    w ∈ stateLang counterNFA s ↔ counterNFA.MTr s w 8 := by
  rw [mem_stateLang_iff]
  change (∃ t ∈ ({8} : Set (Fin 9)), counterNFA.MTr s w t) ↔ counterNFA.MTr s w 8
  simp only [Set.mem_singleton_iff, exists_eq_left]

private def counterAcceptsBool : Fin 9 → List (Fin 3) → Bool
  | s, [] => decide (s = 8)
  | s, i :: xs => (List.finRange 9).any (fun t ↦
      counterTr s i t && counterAcceptsBool t xs)

private lemma counterAcceptsBool_eq_true_iff (s : Fin 9) (w : List (Fin 3)) :
    counterAcceptsBool s w = true ↔ w ∈ stateLang counterNFA s := by
  rw [mem_stateLang_counterNFA_word]
  induction w generalizing s with
  | nil =>
    simp only [counterAcceptsBool, decide_eq_true_eq]
    exact ⟨fun h ↦ h ▸ MTr.refl, fun h ↦ LTS.MTr.nil_eq counterNFA.toLTS h⟩
  | cons i xs ih =>
    simp only [counterAcceptsBool, List.any_eq_true, List.mem_finRange, true_and,
      Bool.and_eq_true, LTS.MTr.cons_iff]
    constructor
    · rintro ⟨t, htr, hrest⟩
      exact ⟨t, htr, (ih t).mp hrest⟩
    · rintro ⟨t, htr, hrest⟩
      exact ⟨t, htr, (ih t).mpr hrest⟩

private lemma not_faSimilarity_of_word {x y : Fin 9} (w : List (Fin 3))
    (hx : counterAcceptsBool x w = true) (hy : counterAcceptsBool y w = false) :
    ¬ FASimilarity counterNFA x y := by
  intro hsim
  have hmemx : w ∈ stateLang counterNFA x := (counterAcceptsBool_eq_true_iff x w).mp hx
  have hmemy : w ∈ stateLang counterNFA y := hsim.stateLang_le hmemx
  have hty := (counterAcceptsBool_eq_true_iff y w).mpr hmemy
  rw [hy] at hty
  cases hty

private def distWords : List (List (Fin 3)) :=
  [[], [0], [1], [2], [0, 0], [1, 0], [0, 2]]

/-- `counterSim` coincides with the exact coarsest simulation relation `FASimilarity counterNFA`,
confirming that `counterNFA` is already simulation-equivalence minimal
(`FASimulationEquiv counterNFA = Eq`). -/
theorem counterSim_iff_faSimilarity (x y : Fin 9) :
    counterSim x y ↔ FASimilarity counterNFA x y := by
  constructor
  · exact fun h ↦ counterSim_isSimPartialOrder.isSim.le_faSimilarity h
  · intro hsim
    by_contra hnot
    have hall : ∀ a b : Fin 9, ¬ counterSim a b →
        (a = 3 ∧ b = 1) ∨ (a = 4 ∧ b = 1) ∨
        ∃ w ∈ distWords, counterAcceptsBool a w = true ∧ counterAcceptsBool b w = false := by
      decide
    rcases hall x y hnot with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨w, _, hx, hy⟩
    · have htr3 : counterNFA.Tr 3 0 7 := (rfl : counterTr 3 0 7 = true)
      obtain ⟨y', htr, hsim'⟩ := (isFASimulation_faSimilarity counterNFA).2 hsim 0 7 htr3
      have hy'all : ∀ u : Fin 9, counterTr 1 0 u = true → u = 5 ∨ u = 6 := by decide
      rcases hy'all y' htr with rfl | rfl
      · exact not_faSimilarity_of_word [1] (by decide) (by decide) hsim'
      · exact not_faSimilarity_of_word [0] (by decide) (by decide) hsim'
    · have htr4 : counterNFA.Tr 4 1 7 := (rfl : counterTr 4 1 7 = true)
      obtain ⟨y', htr, hsim'⟩ := (isFASimulation_faSimilarity counterNFA).2 hsim 1 7 htr4
      have hy'all : ∀ u : Fin 9, counterTr 1 1 u = true → u = 5 ∨ u = 6 := by decide
      rcases hy'all y' htr with rfl | rfl
      · exact not_faSimilarity_of_word [1] (by decide) (by decide) hsim'
      · exact not_faSimilarity_of_word [0] (by decide) (by decide) hsim'
    · exact not_faSimilarity_of_word w hx hy hsim

end CounterexampleNFA

section ExactCounterexampleExecution

private def counterStep (Q : Finset (Fin 9)) (i : Fin 3) : Finset (Fin 9) :=
  Finset.univ.filter (fun t ↦ ∃ s ∈ Q, counterTr s i t = true)

private lemma counterNFA_startFinset : nfaStartFinset counterNFA = {0} := by
  ext s
  rw [← Finset.mem_coe, coe_nfaStartFinset]
  simp [counterNFA]

private lemma counterNFA_stepFinset (Q : Finset (Fin 9)) (i : Fin 3) :
    nfaStepFinset counterNFA Q i = counterStep Q i := by
  ext t
  rw [← Finset.mem_coe, coe_nfaStepFinset, LTS.mem_setImage]
  simp [counterStep, counterNFA]

private lemma counterNFA_isAccepting (Q : Finset (Fin 9)) :
    isAcceptingMetastate counterNFA Q = decide ((8 : Fin 9) ∈ Q) := by
  cases h : isAcceptingMetastate counterNFA Q with
  | true =>
    have hnil := (isAcceptingMetastate_eq_true_iff counterNFA Q).mp h
    rcases nil_mem_metastateLang_iff.mp hnil with ⟨s, hsQ, hsAcc⟩
    have hs8 : s = 8 := Set.mem_singleton_iff.mp hsAcc
    subst hs8
    exact (decide_eq_true (Finset.mem_coe.mp hsQ)).symm
  | false =>
    symm
    rw [decide_eq_false_iff_not]
    intro h8
    have hnil : [] ∈ metastateLang counterNFA (Q : Set (Fin 9)) :=
      nil_mem_metastateLang_iff.mpr ⟨8, Finset.mem_coe.mpr h8, Set.mem_singleton 8⟩
    have ht := (isAcceptingMetastate_eq_true_iff counterNFA Q).mpr hnil
    rw [h] at ht
    cases ht

private def counterStepSymComp (C : Finset (Fin 9)) (c' : ℕ)
    (acc : PartialDFA (Fin 3) × CCLState (Fin 9) × List (Finset (Fin 9))) (i : Fin 3) :
    PartialDFA (Fin 3) × CCLState (Fin 9) × List (Finset (Fin 9)) :=
  let D := acc.1
  let r := acc.2.1
  let q := acc.2.2
  let N := counterStep C i
  match cclsGetUnordered counterSim r N with
  | some n' =>
    ({ D with trans := fun s a ↦ if s = c' ∧ a = i then some n' else D.trans s a }, r, q)
  | none =>
    let n' := D.cntr + 1
    ({ states := insert n' D.states
       start := D.start
       accept := if (8 : Fin 9) ∈ N then insert n' D.accept else D.accept
       explored := D.explored
       trans := fun s a ↦ if s = c' ∧ a = i then some n' else D.trans s a
       cntr := n' },
     cclsPutUnordered counterSim r N n', N :: q)

private lemma counterStepSym_eq (C : Finset (Fin 9)) (c' : ℕ)
    (acc : PartialDFA (Fin 3) × CCLState (Fin 9) × List (Finset (Fin 9)))
    (i : Fin 3) :
    otfStepSymbol counterNFA (cclsRegistryUnordered counterSim) C c' acc i =
      counterStepSymComp C c' acc i := by
  unfold counterStepSymComp
  dsimp only
  cases hget : cclsGetUnordered counterSim acc.2.1 (counterStep C i) with
  | some n' =>
    have hget' : (cclsRegistryUnordered counterSim).get acc.2.1 (nfaStepFinset counterNFA C i) =
        some n' := by
      rw [cclsRegistryUnordered_get, counterNFA_stepFinset]
      exact hget
    rw [otfStepSymbol_eq_some counterNFA (cclsRegistryUnordered counterSim) C c' acc i hget']
    rfl
  | none =>
    have hget' : (cclsRegistryUnordered counterSim).get acc.2.1 (nfaStepFinset counterNFA C i) =
        none := by
      rw [cclsRegistryUnordered_get, counterNFA_stepFinset]
      exact hget
    rw [otfStepSymbol_eq_none counterNFA (cclsRegistryUnordered counterSim) C c' acc i hget']
    dsimp only
    rw [counterNFA_stepFinset, counterNFA_isAccepting]
    simp only [decide_eq_true_eq]
    rfl

private lemma counterStepSymComp_outside_none (C : Finset (Fin 9)) (c' : ℕ)
    (acc : PartialDFA (Fin 3) × CCLState (Fin 9) × List (Finset (Fin 9))) (i : Fin 3)
    (hc' : c' ∈ acc.1.states)
    (hout : ∀ q, q ∉ acc.1.states → ∀ a : Fin 3, acc.1.trans q a = none) :
    c' ∈ (counterStepSymComp C c' acc i).1.states ∧
    ∀ q, q ∉ (counterStepSymComp C c' acc i).1.states →
      ∀ a : Fin 3, (counterStepSymComp C c' acc i).1.trans q a = none := by
  unfold counterStepSymComp
  dsimp only
  cases cclsGetUnordered counterSim acc.2.1 (counterStep C i) with
  | some n' =>
    refine ⟨hc', fun q hq a ↦ ?_⟩
    have hqne : q ≠ c' := fun h ↦ hq (h ▸ hc')
    simp [hqne, hout q hq a]
  | none =>
    refine ⟨Finset.mem_insert_of_mem hc', fun q hq a ↦ ?_⟩
    have hqne : q ≠ c' := fun h ↦ hq (Finset.mem_insert_of_mem (h ▸ hc'))
    have hq' : q ∉ acc.1.states := fun h ↦ hq (Finset.mem_insert_of_mem h)
    simp [hqne, hout q hq' a]

private def stepNoMin (st : OTFState (Fin 9) (Fin 3) (CCLState (Fin 9)) Unit) :
    OTFState (Fin 9) (Fin 3) (CCLState (Fin 9)) Unit :=
  match st.queue with
  | [] => st
  | C :: rest =>
    match cclsGetUnordered counterSim st.regState C with
    | none => { st with queue := rest, steps := st.steps + 1 }
    | some c' =>
      let res := ([0, 1, 2] : List (Fin 3)).foldl (counterStepSymComp C c')
        (st.dfa, st.regState, rest)
      let D₁ : PartialDFA (Fin 3) := { res.1 with explored := insert c' res.1.explored }
      { dfa := D₁, regState := res.2.1, queue := res.2.2, threshState := (), steps := st.steps + 1 }

private lemma stepNoMin_outside_none (st : OTFState (Fin 9) (Fin 3) (CCLState (Fin 9)) Unit)
    {C : Finset (Fin 9)} {rest : List (Finset (Fin 9))} {c' : ℕ}
    (hq : st.queue = C :: rest)
    (hget : cclsGetUnordered counterSim st.regState C = some c')
    (hc' : c' ∈ st.dfa.states)
    (hout : ∀ q, q ∉ st.dfa.states → ∀ a : Fin 3, st.dfa.trans q a = none) :
    ∀ q, q ∉ (stepNoMin st).dfa.states → ∀ a : Fin 3, (stepNoMin st).dfa.trans q a = none := by
  simp only [stepNoMin, hq, hget]
  have h0 := counterStepSymComp_outside_none C c' (st.dfa, st.regState, rest) 0 hc' hout
  have h1 := counterStepSymComp_outside_none C c' _ 1 h0.1 h0.2
  have h2 := counterStepSymComp_outside_none C c' _ 2 h1.1 h1.2
  exact h2.2

private lemma otfStep_eq_minimize_stepNoMin
    (st : OTFState (Fin 9) (Fin 3) (CCLState (Fin 9)) Unit)
    {C : Finset (Fin 9)} {rest : List (Finset (Fin 9))} {c' : ℕ}
    (hq : st.queue = C :: rest)
    (hget : cclsGetUnordered counterSim st.regState C = some c') :
    let nm := stepNoMin st
    let (D₂, pairs) := nm.dfa.minimize
    otfStep counterNFA (cclsRegistryUnordered counterSim) (alwaysThreshold (Fin 3))
      [0, 1, 2] st =
      { dfa := D₂
        regState := applyUnifyPairs (cclsRegistryUnordered counterSim) nm.regState pairs
        queue := nm.queue
        threshState := ()
        steps := nm.steps } := by
  have hfold : ([0, 1, 2] : List (Fin 3)).foldl
      (otfStepSymbol counterNFA (cclsRegistryUnordered counterSim) C c')
      (st.dfa, st.regState, rest) =
      ([0, 1, 2] : List (Fin 3)).foldl (counterStepSymComp C c') (st.dfa, st.regState, rest) := by
    simp only [List.foldl_cons, List.foldl_nil]
    have h0 := counterStepSym_eq C c' (st.dfa, st.regState, rest) 0
    have h1 := counterStepSym_eq C c' (counterStepSymComp C c' (st.dfa, st.regState, rest) 0) 1
    have h2 := counterStepSym_eq C c'
      (counterStepSymComp C c' (counterStepSymComp C c' (st.dfa, st.regState, rest) 0) 1) 2
    exact (congrArg (fun x ↦ otfStepSymbol counterNFA (cclsRegistryUnordered counterSim) C c'
      (otfStepSymbol counterNFA (cclsRegistryUnordered counterSim) C c' x 1) 2) h0).trans
      ((congrArg (fun x ↦ otfStepSymbol counterNFA (cclsRegistryUnordered counterSim) C c' x 2)
        h1).trans h2)
  have hget' : (cclsRegistryUnordered counterSim).get st.regState C = some c' := by
    rw [cclsRegistryUnordered_get]
    exact hget
  have hstep := otfStep_cons_some_trigger counterNFA (cclsRegistryUnordered counterSim)
    (alwaysThreshold (Fin 3)) [0, 1, 2] st hq hget' _ hfold (alwaysThreshold_check _ _)
  rw [hstep]
  have hnm : stepNoMin st =
      let res := ([0, 1, 2] : List (Fin 3)).foldl (counterStepSymComp C c')
        (st.dfa, st.regState, rest)
      { dfa := { res.1 with explored := insert c' res.1.explored }
        regState := res.2.1, queue := res.2.2, threshState := (), steps := st.steps + 1 } := by
    unfold stepNoMin
    rw [hq]
    dsimp only
    rw [hget]
  dsimp only
  rw [hnm]

private def sigCode (D : PartialDFA (Fin 3)) (q : ℕ) : ℕ :=
  if q ∈ D.accept ∧ q ∈ D.explored then 0
  else if q ∈ D.states ∧ q ∈ D.explored then 1
  else q + 2

private lemma signature_eq_iff_sigCode (D : PartialDFA (Fin 3)) (q₁ q₂ : ℕ) :
    D.signature q₁ = D.signature q₂ ↔ sigCode D q₁ = sigCode D q₂ :=
  PartialDFA.signature_eq_iff_codes D q₁ q₂

private def depth1Bool (D : PartialDFA (Fin 3)) (q₁ q₂ : ℕ) : Bool :=
  (sigCode D q₁ == sigCode D q₂) &&
    ([0, 1, 2] : List (Fin 3)).all (fun i ↦
      match D.trans q₁ i, D.trans q₂ i with
      | none, none => true
      | some a, some b => sigCode D a == sigCode D b
      | _, _ => false)

private lemma refineRel_one_iff_depth1Bool (D : PartialDFA (Fin 3)) (q₁ q₂ : ℕ) :
    PartialDFA.refineRel D 1 q₁ q₂ ↔ depth1Bool D q₁ q₂ = true := by
  rw [PartialDFA.refineRel_one_iff]
  simp only [depth1Bool, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    signature_eq_iff_sigCode]
  constructor
  · rintro ⟨hsig, htr⟩
    refine ⟨hsig, fun i _ ↦ ?_⟩
    have hi := htr i
    cases h1 : D.trans q₁ i with
    | none =>
      cases h2 : D.trans q₂ i with
      | none => rfl
      | some b => rw [h1, h2] at hi; exact hi.elim
    | some a =>
      cases h2 : D.trans q₂ i with
      | none => rw [h1, h2] at hi; exact hi.elim
      | some b => rw [h1, h2] at hi; exact beq_iff_eq.mpr hi
  · rintro ⟨hsig, htr⟩
    refine ⟨hsig, fun i ↦ ?_⟩
    have hi := htr i (by fin_cases i <;> simp)
    cases h1 : D.trans q₁ i with
    | none =>
      cases h2 : D.trans q₂ i with
      | none => trivial
      | some b => rw [h1, h2] at hi; cases hi
    | some a =>
      cases h2 : D.trans q₂ i with
      | none => rw [h1, h2] at hi; cases hi
      | some b => rw [h1, h2] at hi; exact beq_iff_eq.mp hi

private def optStepBool (D : PartialDFA (Fin 3)) (rep : ℕ → ℕ) (q₁ q₂ : ℕ) : Bool :=
  ([0, 1, 2] : List (Fin 3)).all (fun i ↦
    match D.trans q₁ i, D.trans q₂ i with
    | none, none => true
    | some a, some b => decide (a ∈ D.states) && decide (b ∈ D.states) && (rep a == rep b)
    | _, _ => false)

/-- Fast depth-`1` characterization of `PartialDFA.refineEquiv` for concrete small partial DFAs. -/
private lemma refineEquiv_iff_of_depth_one {D : PartialDFA (Fin 3)}
    (E : ℕ → ℕ → Prop)
    (hcard : 1 ≤ D.states.card)
    (hsig : ∀ q₁ ∈ D.states, ∀ q₂ ∈ D.states, E q₁ q₂ → D.signature q₁ = D.signature q₂)
    (hstep : ∀ q₁ ∈ D.states, ∀ q₂ ∈ D.states, E q₁ q₂ → ∀ i : Fin 3,
      optionRel (fun a b ↦ a ∈ D.states ∧ b ∈ D.states ∧ E a b) (D.trans q₁ i) (D.trans q₂ i))
    (hrev : ∀ q₁ ∈ D.states, ∀ q₂ ∈ D.states, PartialDFA.refineRel D 1 q₁ q₂ → E q₁ q₂) :
    ∀ q₁ ∈ D.states, ∀ q₂ ∈ D.states, PartialDFA.refineEquiv D q₁ q₂ ↔ E q₁ q₂ := by
  have hfwd : ∀ k, ∀ q₁ ∈ D.states, ∀ q₂ ∈ D.states, E q₁ q₂ → PartialDFA.refineRel D k q₁ q₂ := by
    intro k
    induction k with
    | zero => exact hsig
    | succ k ih =>
      intro q₁ hq₁ q₂ hq₂ hE
      refine ⟨ih q₁ hq₁ q₂ hq₂ hE, fun i ↦ ?_⟩
      have hopt := hstep q₁ hq₁ q₂ hq₂ hE i
      cases h1 : D.trans q₁ i <;> cases h2 : D.trans q₂ i <;> rw [h1, h2] at hopt
      · trivial
      · exact hopt.elim
      · exact hopt.elim
      · exact ih _ hopt.1 _ hopt.2.1 hopt.2.2
  intro q₁ hq₁ q₂ hq₂
  exact ⟨fun h ↦ hrev q₁ hq₁ q₂ hq₂ (PartialDFA.refineRel_antitone hcard h), hfwd _ q₁ hq₁ q₂ hq₂⟩

/-- Fast specialization of `D.minimize` from a depth-`1` canonical representative function `rep`. -/
private lemma minimize_eq_of_rep {D : PartialDFA (Fin 3)}
    (rep : ℕ → ℕ)
    (hcard : 1 ≤ D.states.card)
    (hstart : D.start ∈ D.states)
    (hacc : D.accept ⊆ D.states)
    (hexp : D.explored ⊆ D.states)
    (hclosed : ∀ q ∈ D.states, ∀ i : Fin 3, ∀ t, D.trans q i = some t → t ∈ D.states)
    (hsig : ∀ q₁ ∈ D.states, ∀ q₂ ∈ D.states, rep q₁ = rep q₂ → sigCode D q₁ = sigCode D q₂)
    (hstep : ∀ q₁ ∈ D.states, ∀ q₂ ∈ D.states, rep q₁ = rep q₂ → optStepBool D rep q₁ q₂ = true)
    (hrev : ∀ q₁ ∈ D.states, ∀ q₂ ∈ D.states, depth1Bool D q₁ q₂ = true → rep q₁ = rep q₂)
    (hrep_mem : ∀ q ∈ D.states, rep q ∈ D.states ∧ rep q = rep (rep q))
    (hrep_min : ∀ q ∈ D.states, ∀ r ∈ D.states, rep q = rep r → rep q ≤ r) :
    D.minimize =
      ({ states := D.states.image rep
         start := rep D.start
         accept := D.accept.image rep
         explored := D.explored.image rep
         trans := fun q i ↦ if q ∈ D.states.image rep then (D.trans q i).map rep else none
         cntr := D.cntr },
       ((List.range (D.cntr + 1)).filter (fun q ↦ decide (q ∈ D.states ∧ rep q ≠ q))).map
         (fun q ↦ (rep q, q))) := by
  have hiff := refineEquiv_iff_of_depth_one (D := D) (fun a b ↦ rep a = rep b) hcard
    (fun q₁ h₁ q₂ h₂ hE ↦ (signature_eq_iff_sigCode D q₁ q₂).mpr (hsig q₁ h₁ q₂ h₂ hE))
    (fun q₁ h₁ q₂ h₂ hE i ↦ by
      have hb := List.all_eq_true.mp (hstep q₁ h₁ q₂ h₂ hE) i (by fin_cases i <;> simp)
      cases h1 : D.trans q₁ i <;> cases h2 : D.trans q₂ i <;> rw [h1, h2] at hb
      · trivial
      · cases hb
      · cases hb
      · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb
        exact ⟨hb.1.1, hb.1.2, hb.2⟩)
    (fun q₁ h₁ q₂ h₂ hrel ↦ hrev q₁ h₁ q₂ h₂ ((refineRel_one_iff_depth1Bool D q₁ q₂).mp hrel))
  have hrep : ∀ q ∈ D.states, D.refineRep q = rep q := by
    intro q hq
    refine Nat.le_antisymm ?_ ?_
    · exact PartialDFA.refineRep_le hq (hrep_mem q hq).1
        ((hiff q hq _ (hrep_mem q hq).1).mpr (hrep_mem q hq).2)
    · have hspec := PartialDFA.refineRep_spec hq
      exact hrep_min q hq _ hspec.1 ((hiff q hq _ hspec.1).mp hspec.2)
  exact PartialDFA.minimize_eq_of_refineRep_eq hstart hacc hexp hclosed hrep
    (fun q hq ↦ (hrep_mem q hq).1)

/-- Specialization of `minimize_eq_of_rep` when `rep = id`: `D.minimize = (D, [])`. -/
private lemma minimize_eq_self_of_depth_one {D : PartialDFA (Fin 3)}
    (hcard : 1 ≤ D.states.card)
    (hstart : D.start ∈ D.states)
    (hacc : D.accept ⊆ D.states)
    (hexp : D.explored ⊆ D.states)
    (hout : ∀ q, q ∉ D.states → ∀ i : Fin 3, D.trans q i = none)
    (hclosed : ∀ q ∈ D.states, ∀ i : Fin 3, ∀ t, D.trans q i = some t → t ∈ D.states)
    (hrev : ∀ q₁ ∈ D.states, ∀ q₂ ∈ D.states, depth1Bool D q₁ q₂ = true → q₁ = q₂) :
    D.minimize = (D, []) := by
  have hm := minimize_eq_of_rep (D := D) id hcard hstart hacc hexp hclosed
    (fun _ _ _ _ h ↦ by dsimp only [id] at h; rw [h])
    (fun q₁ hq₁ q₂ _ h ↦ by
      dsimp only [id] at h
      subst h
      simp only [optStepBool, List.all_eq_true, id]
      intro i _
      cases ht : D.trans q₁ i with
      | none => rfl
      | some t =>
        simp [hclosed q₁ hq₁ i t ht])
    hrev
    (fun q hq ↦ ⟨hq, rfl⟩)
    (fun _ _ _ _ h ↦ by dsimp only [id] at h ⊢; rw [h])
  rw [hm]
  refine Prod.ext ?_ ?_
  · apply PartialDFA.ext
    · simp
    · rfl
    · simp
    · simp
    · funext q i
      simp only [Finset.image_id, Option.map_id]
      split_ifs with hq
      · rfl
      · exact (hout q hq i).symm
    · rfl
  · simp

private def st0 : OTFState (Fin 9) (Fin 3) (CCLState (Fin 9)) Unit :=
  { dfa :=
      { states := {0}
        start := 0
        accept := ∅
        explored := ∅
        trans := fun _ _ ↦ none
        cntr := 0 }
    regState := cclsPutUnordered counterSim { singletons := [], lattices := [] } {0} 0
    queue := [{0}]
    threshState := ()
    steps := 0 }

private lemma otfInit_eq_st0 :
    otfInit counterNFA (cclsRegistryUnordered counterSim) (alwaysThreshold (Fin 3)) = st0 := by
  rw [otfInit_eq_of_start counterNFA (cclsRegistryUnordered counterSim) (alwaysThreshold (Fin 3))
    (b := false) counterNFA_startFinset (by rw [counterNFA_isAccepting]; decide)]
  rw [alwaysThreshold_init, cclsRegistryUnordered_init, cclsRegistryUnordered_put]
  rfl

private def st1 := stepNoMin st0
private def st2 := stepNoMin st1
private def st3 := stepNoMin st2
private def st4 := stepNoMin st3
private def st5 := stepNoMin st4
private def st6 := stepNoMin st5
private def st7Pre := stepNoMin st6

private def rep7 (q : ℕ) : ℕ := if q = 3 then 2 else if q = 7 then 4 else q

private def st7 : OTFState (Fin 9) (Fin 3) (CCLState (Fin 9)) Unit :=
  let D := st7Pre.dfa
  { dfa :=
      { states := D.states.image rep7
        start := rep7 D.start
        accept := D.accept.image rep7
        explored := D.explored.image rep7
        trans := fun q i ↦ if q ∈ D.states.image rep7 then (D.trans q i).map rep7 else none
        cntr := D.cntr }
    regState := applyUnifyPairs (cclsRegistryUnordered counterSim) st7Pre.regState [(2, 3), (4, 7)]
    queue := st7Pre.queue
    threshState := ()
    steps := st7Pre.steps }

private def st8 := stepNoMin st7

private lemma st0_outside : ∀ q, q ∉ st0.dfa.states → ∀ a : Fin 3, st0.dfa.trans q a = none :=
  fun _ _ _ ↦ rfl

private lemma st1_outside : ∀ q, q ∉ st1.dfa.states → ∀ a : Fin 3, st1.dfa.trans q a = none :=
  stepNoMin_outside_none st0 (c' := 0) rfl (by decide) (by decide) st0_outside

private lemma st2_outside : ∀ q, q ∉ st2.dfa.states → ∀ a : Fin 3, st2.dfa.trans q a = none :=
  stepNoMin_outside_none st1 (c' := 3) rfl (by decide) (by decide) st1_outside

private lemma st3_outside : ∀ q, q ∉ st3.dfa.states → ∀ a : Fin 3, st3.dfa.trans q a = none :=
  stepNoMin_outside_none st2 (c' := 5) rfl (by decide) (by decide) st2_outside

private lemma st4_outside : ∀ q, q ∉ st4.dfa.states → ∀ a : Fin 3, st4.dfa.trans q a = none :=
  stepNoMin_outside_none st3 (c' := 6) rfl (by decide) (by decide) st3_outside

private lemma st5_outside : ∀ q, q ∉ st5.dfa.states → ∀ a : Fin 3, st5.dfa.trans q a = none :=
  stepNoMin_outside_none st4 (c' := 4) rfl (by decide) (by decide) st4_outside

private lemma st6_outside : ∀ q, q ∉ st6.dfa.states → ∀ a : Fin 3, st6.dfa.trans q a = none :=
  stepNoMin_outside_none st5 (c' := 2) rfl (by decide) (by decide) st5_outside

private lemma st7_outside : ∀ q, q ∉ st7.dfa.states → ∀ a : Fin 3, st7.dfa.trans q a = none := by
  intro q hq a
  change (if q ∈ st7Pre.dfa.states.image rep7 then (st7Pre.dfa.trans q a).map rep7 else none) = none
  change q ∉ st7Pre.dfa.states.image rep7 at hq
  simp [hq]

private lemma st8_outside : ∀ q, q ∉ st8.dfa.states → ∀ a : Fin 3, st8.dfa.trans q a = none :=
  stepNoMin_outside_none st7 (c' := 2) rfl (by decide) (by decide) st7_outside

private lemma closed_check (D : PartialDFA (Fin 3))
    (h : ∀ q ∈ D.states, ∀ i : Fin 3,
      Option.elim (D.trans q i) true (fun t ↦ decide (t ∈ D.states)) = true) :
    ∀ q ∈ D.states, ∀ i : Fin 3, ∀ t, D.trans q i = some t → t ∈ D.states := by
  intro q hq i t ht
  have hb := h q hq i
  rw [ht] at hb
  exact of_decide_eq_true hb

private lemma otfStep_st0 :
    otfStep counterNFA (cclsRegistryUnordered counterSim) (alwaysThreshold (Fin 3)) [0, 1, 2] st0 =
      st1 := by
  rw [otfStep_eq_minimize_stepNoMin st0 (c' := 0) rfl (by decide)]
  have hm : st1.dfa.minimize = (st1.dfa, []) :=
    minimize_eq_self_of_depth_one (by decide) (by decide) (by decide) (by decide) st1_outside
      (closed_check _ (by decide)) (by decide)
  change { dfa := (st1.dfa.minimize).1
           regState := applyUnifyPairs (cclsRegistryUnordered counterSim)
             st1.regState (st1.dfa.minimize).2
           queue := st1.queue, threshState := (), steps := st1.steps } = st1
  rw [hm]
  rfl

private lemma otfStep_st1 :
    otfStep counterNFA (cclsRegistryUnordered counterSim) (alwaysThreshold (Fin 3)) [0, 1, 2] st1 =
      st2 := by
  rw [otfStep_eq_minimize_stepNoMin st1 (c' := 3) rfl (by decide)]
  have hm : st2.dfa.minimize = (st2.dfa, []) :=
    minimize_eq_self_of_depth_one (by decide) (by decide) (by decide) (by decide) st2_outside
      (closed_check _ (by decide)) (by decide)
  change { dfa := (st2.dfa.minimize).1
           regState := applyUnifyPairs (cclsRegistryUnordered counterSim)
             st2.regState (st2.dfa.minimize).2
           queue := st2.queue, threshState := (), steps := st2.steps } = st2
  rw [hm]
  rfl

private lemma otfStep_st2 :
    otfStep counterNFA (cclsRegistryUnordered counterSim) (alwaysThreshold (Fin 3)) [0, 1, 2] st2 =
      st3 := by
  rw [otfStep_eq_minimize_stepNoMin st2 (c' := 5) rfl (by decide)]
  have hm : st3.dfa.minimize = (st3.dfa, []) :=
    minimize_eq_self_of_depth_one (by decide) (by decide) (by decide) (by decide) st3_outside
      (closed_check _ (by decide)) (by decide)
  change { dfa := (st3.dfa.minimize).1
           regState := applyUnifyPairs (cclsRegistryUnordered counterSim)
             st3.regState (st3.dfa.minimize).2
           queue := st3.queue, threshState := (), steps := st3.steps } = st3
  rw [hm]
  rfl

private lemma otfStep_st3 :
    otfStep counterNFA (cclsRegistryUnordered counterSim) (alwaysThreshold (Fin 3)) [0, 1, 2] st3 =
      st4 := by
  rw [otfStep_eq_minimize_stepNoMin st3 (c' := 6) rfl (by decide)]
  have hm : st4.dfa.minimize = (st4.dfa, []) :=
    minimize_eq_self_of_depth_one (by decide) (by decide) (by decide) (by decide) st4_outside
      (closed_check _ (by decide)) (by decide)
  change { dfa := (st4.dfa.minimize).1
           regState := applyUnifyPairs (cclsRegistryUnordered counterSim)
             st4.regState (st4.dfa.minimize).2
           queue := st4.queue, threshState := (), steps := st4.steps } = st4
  rw [hm]
  rfl

private lemma otfStep_st4 :
    otfStep counterNFA (cclsRegistryUnordered counterSim) (alwaysThreshold (Fin 3)) [0, 1, 2] st4 =
      st5 := by
  rw [otfStep_eq_minimize_stepNoMin st4 (c' := 4) rfl (by decide)]
  have hm : st5.dfa.minimize = (st5.dfa, []) :=
    minimize_eq_self_of_depth_one (by decide) (by decide) (by decide) (by decide) st5_outside
      (closed_check _ (by decide)) (by decide)
  change { dfa := (st5.dfa.minimize).1
           regState := applyUnifyPairs (cclsRegistryUnordered counterSim)
             st5.regState (st5.dfa.minimize).2
           queue := st5.queue, threshState := (), steps := st5.steps } = st5
  rw [hm]
  rfl

private lemma otfStep_st5 :
    otfStep counterNFA (cclsRegistryUnordered counterSim) (alwaysThreshold (Fin 3)) [0, 1, 2] st5 =
      st6 := by
  rw [otfStep_eq_minimize_stepNoMin st5 (c' := 2) rfl (by decide)]
  have hm : st6.dfa.minimize = (st6.dfa, []) :=
    minimize_eq_self_of_depth_one (by decide) (by decide) (by decide) (by decide) st6_outside
      (closed_check _ (by decide)) (by decide)
  change { dfa := (st6.dfa.minimize).1
           regState := applyUnifyPairs (cclsRegistryUnordered counterSim)
             st6.regState (st6.dfa.minimize).2
           queue := st6.queue, threshState := (), steps := st6.steps } = st6
  rw [hm]
  rfl

private lemma otfStep_st6 :
    otfStep counterNFA (cclsRegistryUnordered counterSim) (alwaysThreshold (Fin 3)) [0, 1, 2] st6 =
      st7 := by
  rw [otfStep_eq_minimize_stepNoMin st6 (c' := 7) rfl (by decide)]
  have hm := minimize_eq_of_rep (D := st7Pre.dfa) rep7
    (by decide) (by decide) (by decide) (by decide) (closed_check _ (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hpairs : ((List.range (st7Pre.dfa.cntr + 1)).filter
      (fun q ↦ decide (q ∈ st7Pre.dfa.states ∧ rep7 q ≠ q))).map (fun q ↦ (rep7 q, q)) =
      [(2, 3), (4, 7)] := by decide
  rw [hpairs] at hm
  change { dfa := (st7Pre.dfa.minimize).1
           regState := applyUnifyPairs (cclsRegistryUnordered counterSim)
             st7Pre.regState (st7Pre.dfa.minimize).2
           queue := st7Pre.queue, threshState := (), steps := st7Pre.steps } = st7
  rw [hm]
  rfl

private lemma otfStep_st7 :
    otfStep counterNFA (cclsRegistryUnordered counterSim) (alwaysThreshold (Fin 3)) [0, 1, 2] st7 =
      st8 := by
  rw [otfStep_eq_minimize_stepNoMin st7 (c' := 2) rfl (by decide)]
  have hm : st8.dfa.minimize = (st8.dfa, []) :=
    minimize_eq_self_of_depth_one (by decide) (by decide) (by decide) (by decide) st8_outside
      (closed_check _ (by decide)) (by decide)
  change { dfa := (st8.dfa.minimize).1
           regState := applyUnifyPairs (cclsRegistryUnordered counterSim)
             st8.regState (st8.dfa.minimize).2
           queue := st8.queue, threshState := (), steps := st8.steps } = st8
  rw [hm]
  rfl

private lemma otfRunFuel_counter_step (n : ℕ)
    (st : OTFState (Fin 9) (Fin 3) (CCLState (Fin 9)) Unit)
    (h : st.queue.isEmpty = false) :
    otfRunFuel counterNFA (cclsRegistryUnordered counterSim) (alwaysThreshold (Fin 3))
        [0, 1, 2] (n + 1) st =
      otfRunFuel counterNFA (cclsRegistryUnordered counterSim) (alwaysThreshold (Fin 3))
        [0, 1, 2] n (otfStep counterNFA (cclsRegistryUnordered counterSim)
          (alwaysThreshold (Fin 3)) [0, 1, 2] st) := by
  change (if st.queue.isEmpty then st else _) = _
  simp only [h, Bool.false_eq_true, ↓reduceIte]
  rfl

private lemma otfRunFuel_counter_stop (n : ℕ)
    (st : OTFState (Fin 9) (Fin 3) (CCLState (Fin 9)) Unit)
    (h : st.queue.isEmpty = true) :
    otfRunFuel counterNFA (cclsRegistryUnordered counterSim) (alwaysThreshold (Fin 3))
        [0, 1, 2] (n + 1) st = st := by
  change (if st.queue.isEmpty then st else _) = st
  simp only [h, ↓reduceIte]

private lemma otfRun_counterNFA_unordered_eq :
    otfRun counterNFA (cclsRegistryUnordered counterSim) (alwaysThreshold (Fin 3)) [0, 1, 2] =
      st8 := by
  rw [otfRun_eq_runFuel_of_card counterNFA (cclsRegistryUnordered counterSim)
    (alwaysThreshold (Fin 3)) [0, 1, 2] (k := 512) (by decide), otfInit_eq_st0]
  rw [otfRunFuel_counter_step 511 st0 (by decide), otfStep_st0]
  rw [otfRunFuel_counter_step 510 st1 (by decide), otfStep_st1]
  rw [otfRunFuel_counter_step 509 st2 (by decide), otfStep_st2]
  rw [otfRunFuel_counter_step 508 st3 (by decide), otfStep_st3]
  rw [otfRunFuel_counter_step 507 st4 (by decide), otfStep_st4]
  rw [otfRunFuel_counter_step 506 st5 (by decide), otfStep_st5]
  rw [otfRunFuel_counter_step 505 st6 (by decide), otfStep_st6]
  rw [otfRunFuel_counter_step 504 st7 (by decide), otfStep_st7]
  exact otfRunFuel_counter_stop 503 st8 (by decide)

/-- **Counterexample Theorem for Literal Algorithm 1 + Unordered-Scan CCLS**
(`main.tex:294-295, 470, 478`):
on the simulation-equivalence-minimal 9-state NFA `counterNFA` with exact simulation partial order
`counterSim = FASimilarity counterNFA`, executing literal Algorithm 1 (`otfRun`) with
`cclsRegistryUnordered counterSim` and `alwaysThreshold (Fin 3)` terminates in 8 steps with an
empty worklist, yet leaves reachable state `1` permanently unexplored (`¬ states ⊆ explored`),
rejects `[0, 2] ∈ language counterNFA`, and therefore fails to preserve language equivalence. -/
theorem unordered_ccls_algorithm1_counterexample :
    let fin := otfRun counterNFA (cclsRegistryUnordered counterSim) (alwaysThreshold (Fin 3))
      [0, 1, 2]
    fin.queue = [] ∧
    1 ∈ fin.dfa.states ∧
    1 ∉ fin.dfa.explored ∧
    ¬ (fin.dfa.states ⊆ fin.dfa.explored) ∧
    ([0, 2] : List (Fin 3)) ∈ language counterNFA ∧
    ([0, 2] : List (Fin 3)) ∉ language fin.dfa.toNAFinAcc ∧
    language fin.dfa.toNAFinAcc ≠ language counterNFA := by
  dsimp only
  rw [otfRun_counterNFA_unordered_eq]
  have hnil : st8.queue = [] := by decide
  have h1s : 1 ∈ st8.dfa.states := by decide
  have h1e : 1 ∉ st8.dfa.explored := by decide
  have hnot_sub : ¬ st8.dfa.states ⊆ st8.dfa.explored := fun hsub ↦ h1e (hsub h1s)
  have hmem_nfa : ([0, 2] : List (Fin 3)) ∈ language counterNFA := by
    refine ⟨0, Set.mem_singleton 0, 8, Set.mem_singleton 8, ?_⟩
    exact MTr.stepL (s2 := 1) (rfl : counterTr 0 0 1 = true)
      (MTr.stepL (s2 := 8) (rfl : counterTr 1 2 8 = true) MTr.refl)
  have hnot_dfa : ([0, 2] : List (Fin 3)) ∉ language st8.dfa.toNAFinAcc := by
    rintro ⟨s0, hs0, sf, _, hmtr⟩
    have hs0' : s0 = 0 := by
      have hstart : st8.dfa.start = 0 := by decide
      rw [← hstart]
      exact Set.mem_singleton_iff.mp hs0
    subst hs0'
    rcases LTS.MTr.cons_iff.mp hmtr with ⟨s1, htr0, hrest1⟩
    have ht0 : st8.dfa.trans 0 0 = some 1 := by decide
    have hs1 : s1 = 1 := Option.some.inj (htr0.2.symm.trans ht0)
    subst hs1
    rcases LTS.MTr.cons_iff.mp hrest1 with ⟨s2, htr1, _⟩
    change 1 ∈ st8.dfa.states ∧ st8.dfa.trans 1 2 = some s2 at htr1
    have ht1 : st8.dfa.trans 1 2 = none := by decide
    rw [ht1] at htr1
    cases htr1.2
  have hneq : language st8.dfa.toNAFinAcc ≠ language counterNFA := fun hEq ↦
    hnot_dfa (hEq ▸ hmem_nfa)
  exact ⟨hnil, h1s, h1e, hnot_sub, hmem_nfa, hnot_dfa, hneq⟩

/-- **Repair 1 verified on `counterNFA`**: replacing `cclsRegistryUnordered` with the
binding-preserving `cclsRegistry counterSim` restores exact termination, full exploration, and
language equivalence under literal Algorithm 1 (`otfRun`). -/
theorem counterNFA_ccls_repair_correct :
    let fin := otfRun counterNFA (cclsRegistry counterSim) (alwaysThreshold (Fin 3)) [0, 1, 2]
    fin.queue = [] ∧
    ∃ (hwf : fin.dfa.WellFormed) (htot : fin.dfa.states ⊆ fin.dfa.explored),
      language (fin.dfa.toDAFinAcc hwf htot) = language counterNFA := by
  have hα : ∀ i : Fin 3, i ∈ ([0, 1, 2] : List (Fin 3)) := by decide
  obtain ⟨hnil, _, hwf, htot, _, hlang⟩ :=
    otf_ccls_terminates_and_correct counterSim_isSimPartialOrder (alwaysThreshold (Fin 3))
      [0, 1, 2] hα
  exact ⟨hnil, hwf, htot, hlang⟩

/-- **Repair 2 verified on `counterNFA`**: keeping `cclsRegistryUnordered counterSim` unchanged and
running the paired-worklist variant `otfRunPaired` restores exact termination, full exploration,
and language equivalence. -/
theorem counterNFA_paired_repair_correct :
    let fin := otfRunPaired counterNFA (cclsRegistryUnordered counterSim) (alwaysThreshold (Fin 3))
      [0, 1, 2]
    fin.queue = [] ∧
    ∃ (hwf : fin.dfa.WellFormed) (htot : fin.dfa.states ⊆ fin.dfa.explored),
      language (fin.dfa.toDAFinAcc hwf htot) = language counterNFA := by
  have hα : ∀ i : Fin 3, i ∈ ([0, 1, 2] : List (Fin 3)) := by decide
  obtain ⟨hnil, _, hwf, htot, hlang⟩ :=
    otfPaired_cclsUnordered_terminates_and_correct counterSim_isSimPartialOrder
      (alwaysThreshold (Fin 3)) [0, 1, 2] hα
  exact ⟨hnil, hwf, htot, hlang⟩

end ExactCounterexampleExecution

section IntendedDomainWitnesses

/-- Concrete nontrivial 4-state, 2-symbol modular Tabakov–Vardi NFA (`n = 4`, `k = 2`) witnessing
`IsModularNFA` (`main.tex:628-631`). -/
@[expose]
def modularWitnessNFA : NA.FinAcc (Fin 4) (Fin 2) where
  Tr q a q' := q'.val % 2 = (q.val + a.val) % 2
  start := {0, 1}
  accept := {2, 3}

/-- `modularWitnessNFA` satisfies `IsModularNFA` for `k = 2 > 0`. -/
theorem modularWitnessNFA_isModular : IsModularNFA (by omega : 0 < 2) modularWitnessNFA where
  class_has_start i := by
    fin_cases i
    · exact ⟨0, Set.mem_insert 0 {1}, rfl⟩
    · exact ⟨1, Set.mem_insert_of_mem 0 (Set.mem_singleton 1), rfl⟩
  class_has_accept i := by
    fin_cases i
    · exact ⟨2, Set.mem_insert 2 {3}, rfl⟩
    · exact ⟨3, Set.mem_insert_of_mem 2 (Set.mem_singleton 3), rfl⟩
  tr_mod _ _ _ h := h

/-- **Intended-Domain Joint Non-Vacuity Witness**:
simultaneously instantiates the main canonization, registry-separation, Brzozowski-OTF, adaptive
threshold, and modular NFA theorems on concrete nontrivial finite automata (`counterNFA` with 9
states / 3 symbols and `modularWitnessNFA` with 4 states / 2 symbols). -/
theorem intended_domain_nonvacuity_witness :
    -- 1. OTF-CCL with adaptiveThreshold canonizes `counterNFA`
    (∃ (hwf : ((otfRun counterNFA (cclRegistry (Fin 9)) (adaptiveThreshold (Fin 3))
        [0, 1, 2]).dfa.minimize).1.WellFormed)
      (htot : ((otfRun counterNFA (cclRegistry (Fin 9)) (adaptiveThreshold (Fin 3))
        [0, 1, 2]).dfa.minimize).1.states ⊆
        ((otfRun counterNFA (cclRegistry (Fin 9)) (adaptiveThreshold (Fin 3))
        [0, 1, 2]).dfa.minimize).1.explored),
      (((otfRun counterNFA (cclRegistry (Fin 9)) (adaptiveThreshold (Fin 3))
        [0, 1, 2]).dfa.minimize).1.toDAFinAcc hwf htot).IsMinimalAutomaton
        (language counterNFA)) ∧
    -- 2. OTF-CCLS with adaptiveThreshold canonizes `counterNFA`
    (∃ (hwf : ((otfRun counterNFA (cclsRegistry counterSim) (adaptiveThreshold (Fin 3))
        [0, 1, 2]).dfa.minimize).1.WellFormed)
      (htot : ((otfRun counterNFA (cclsRegistry counterSim) (adaptiveThreshold (Fin 3))
        [0, 1, 2]).dfa.minimize).1.states ⊆
        ((otfRun counterNFA (cclsRegistry counterSim) (adaptiveThreshold (Fin 3))
        [0, 1, 2]).dfa.minimize).1.explored),
      (((otfRun counterNFA (cclsRegistry counterSim) (adaptiveThreshold (Fin 3))
        [0, 1, 2]).dfa.minimize).1.toDAFinAcc hwf htot).IsMinimalAutomaton
        (language counterNFA)) ∧
    -- 3. Strict PUT-coverage separation between CCLS and CCL on `{1, 2, 3}` vs `{1, 3}`
    ((cclsRegistry counterSim).get
        ((cclsRegistry counterSim).put (cclsRegistry counterSim).init {1, 2, 3} 1) {1, 3} =
          some 1 ∧
      (cclRegistry (Fin 9)).get
        ((cclRegistry (Fin 9)).put (cclRegistry (Fin 9)).init {1, 2, 3} 1) {1, 3} = none) ∧
    -- 4. BRZ-OTF (OTF-CCL + phase 2) canonizes `counterNFA` without phase-2 minimization
    (∃ (hwf : (otfRun counterNFA.reverse (cclRegistry (Fin 9)) (adaptiveThreshold (Fin 3))
        [0, 1, 2]).dfa.WellFormed)
      (htot : (otfRun counterNFA.reverse (cclRegistry (Fin 9)) (adaptiveThreshold (Fin 3))
        [0, 1, 2]).dfa.states ⊆
        (otfRun counterNFA.reverse (cclRegistry (Fin 9)) (adaptiveThreshold (Fin 3))
        [0, 1, 2]).dfa.explored),
      (brzozowskiPhase2 ((otfRun counterNFA.reverse (cclRegistry (Fin 9))
        (adaptiveThreshold (Fin 3)) [0, 1, 2]).dfa.toDAFinAcc hwf htot)).IsMinimalAutomaton
        (language counterNFA)) ∧
    -- 5. Nontrivial modular NFA transition invariant on `modularWitnessNFA`
    IsModularNFA (by omega : 0 < 2) modularWitnessNFA := by
  have hα : ∀ i : Fin 3, i ∈ ([0, 1, 2] : List (Fin 3)) := by decide
  refine ⟨otf_ccl_canonize_isMinimal counterNFA (adaptiveThreshold (Fin 3)) [0, 1, 2] hα,
    otf_ccls_canonize_isMinimal counterSim_isSimPartialOrder (adaptiveThreshold (Fin 3))
      [0, 1, 2] hα,
    ccls_strictly_stronger_put_coverage counterSim_isSimPartialOrder (Q := {1, 2, 3}) (X := {1, 3})
      (q := 1) (by decide) (by decide) (by decide),
    brz_ccl_isMinimal counterNFA (adaptiveThreshold (Fin 3)) [0, 1, 2] hα,
    modularWitnessNFA_isModular⟩

end IntendedDomainWitnesses

end Papers.arxiv_2505_10319
