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

public import Papers.arxiv_2512_09374.OracleCatalyticSATRound1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-Round `CL^{NP}_{2-round}` Unique-SAT Reduction and `FSAT`

Proves the complete end-to-end two-round non-adaptive oracle catalytic logspace correctness for
both SAT theorems in `oracle.tex`:

* **Unique-SAT Lemma (`oracle.tex:248-254`)**: `uniqueSAT_reduction_mem_CLNonAdaptiveRoundsNP_two` —
  on any CNF formula `φ`, computes an extension `ψ = φ ++ φ'` in streaming `CL^{NP}_{2-round}`
  (under standard Lean axioms) that has a unique satisfying assignment on its variables when `φ`
  is satisfiable, and is unsatisfiable when `φ` is unsatisfiable.
* **Theorem `thm:fsat` (`oracle.tex:266-275`)**: `searchSAT_mem_CLNonAdaptiveRoundsNP_two` —
  `FSAT ∈ CL^{NP}_{2-round}` (streaming search variant returning `some y` with `SAT.verifier (φ, y)`
  when `φ` is satisfiable, and `none` otherwise).
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM Cslib Cslib.Complexity Cslib.Logic.PL

/-! ### 1. Output Specifications -/

section SatOutputSpecs

/-- Unique-SAT reduction relation (`oracle.tex:248-254`): `ψ = φ ++ φ'` has a unique satisfying
assignment on its variables if `φ` is satisfiable, and is unsatisfiable otherwise. -/
@[expose] def UniqueSATSpec (φ ψ : CNF ℕ) : Prop :=
  (∃ φ' : CNF ℕ, ψ = φ ++ φ') ∧
  (φ.Satisfiable → UniqueSatisfyingOnVars ψ) ∧
  (¬ φ.Satisfiable → ¬ ψ.Satisfiable)

/-- Total relations computed in streaming `CL^A_{k-round}` (allowing the witness `b` with `R a b`
to depend on the initial catalytic tape `τ₀`, emitting raw `encOut b`). -/
@[expose] def CLNonAdaptiveRoundsStreamRelation (k : ℕ) (A : Set (List Bool)) {α β : Type}
    (R : α → β → Prop) (enc : α ↪ List Bool) (encOut : β ↪ List Bool) : Prop :=
  ∃ (pc : Polynomial ℕ) (kWork : ℕ) (State : Type) (_ : Finite State)
    (M : CatalyticNonAdaptiveStreamMachine k kWork State) (cs₁ cs₂ cu₁ cu₂ cc₁ cc₂ : ℕ),
    ∀ a, M.ValidOn A (enc a)
      (cc₁ * pc.eval (enc a).length + cc₂)
      (cs₁ * Nat.log2 (enc a).length + cs₂)
      (cu₁ * Nat.log2 (enc a).length + cu₂)
      (fun out => ∃ b, R a b ∧ out = encOut b)

/-- Total relations computed in streaming `CL^{NP}_{k-round}`. -/
@[expose] def CLNonAdaptiveRoundsStreamRelationNP (k : ℕ) {α β : Type} (R : α → β → Prop)
    (enc : α ↪ List Bool) (encOut : β ↪ List Bool) : Prop :=
  ∃ A ∈ NP encBits, CLNonAdaptiveRoundsStreamRelation k A R enc encOut

end SatOutputSpecs

/-! ### 2. Stage-Composition Helpers and Factored Round-1 Case Lemmas -/

section Round1Cases

private theorem log2_mono_nat {a b : ℕ} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
  exact Nat.log_mono_right h

private theorem stageFrom3_0_spec {k0 k1 k2 catLen : ℕ} {S0 S1 S2 : Type*}
    (M0 : CatalyticTM k0 S0) (M1 : CatalyticTM k1 S1) (M2 : CatalyticTM k2 S2)
    (inp : List Bool) (τ : Fin catLen → Bool) (t : ℕ) :
    (((stageFrom3 M0 M1 M2 ⟨0, by decide⟩).run inp τ t).tapes.state = none ↔
      (M0.run inp τ t).tapes.state = none) ∧
    ((stageFrom3 M0 M1 M2 ⟨0, by decide⟩).run inp τ t).tapes.output =
      (M0.run inp τ t).tapes.output ∧
    ((stageFrom3 M0 M1 M2 ⟨0, by decide⟩).run inp τ t).catTape = (M0.run inp τ t).catTape ∧
    (stageFrom3 M0 M1 M2 ⟨0, by decide⟩).workSpace
        ((stageFrom3 M0 M1 M2 ⟨0, by decide⟩).initCfg inp τ) t ≤
      M0.workSpace (M0.initCfg inp τ) t + max k0 (max k1 k2) := by
  rw [stageFrom3_zero]
  have he := embedStateTM_spec (Sum.inl : S0 → S0 ⊕ S1 ⊕ S2)
    (fun s => match s with | .inl a => some a | _ => none) (fun _ => rfl)
    (padCatalyticTM (le_max_left k0 (max k1 k2)) M0) inp τ t
  have hp := padCatalyticTM_spec (le_max_left k0 (max k1 k2)) M0 inp τ t
  exact ⟨he.1.trans (by rw [hp.1]), he.2.1.trans hp.2.1, he.2.2.1.trans hp.2.2.1,
    he.2.2.2.le.trans hp.2.2.2⟩

private theorem stageFrom3_1_spec {k0 k1 k2 catLen : ℕ} {S0 S1 S2 : Type*}
    (M0 : CatalyticTM k0 S0) (M1 : CatalyticTM k1 S1) (M2 : CatalyticTM k2 S2)
    (inp : List Bool) (τ : Fin catLen → Bool) (t : ℕ) :
    (((stageFrom3 M0 M1 M2 ⟨1, by decide⟩).run inp τ t).tapes.state = none ↔
      (M1.run inp τ t).tapes.state = none) ∧
    ((stageFrom3 M0 M1 M2 ⟨1, by decide⟩).run inp τ t).tapes.output =
      (M1.run inp τ t).tapes.output ∧
    ((stageFrom3 M0 M1 M2 ⟨1, by decide⟩).run inp τ t).catTape = (M1.run inp τ t).catTape ∧
    (stageFrom3 M0 M1 M2 ⟨1, by decide⟩).workSpace
        ((stageFrom3 M0 M1 M2 ⟨1, by decide⟩).initCfg inp τ) t ≤
      M1.workSpace (M1.initCfg inp τ) t + max k0 (max k1 k2) := by
  rw [stageFrom3_one]
  have he := embedStateTM_spec (fun s : S1 => (Sum.inr (Sum.inl s) : S0 ⊕ S1 ⊕ S2))
    (fun s => match s with | .inr (.inl a) => some a | _ => none) (fun _ => rfl)
    (padCatalyticTM ((le_max_left k1 k2).trans (le_max_right k0 (max k1 k2))) M1) inp τ t
  have hp := padCatalyticTM_spec
    ((le_max_left k1 k2).trans (le_max_right k0 (max k1 k2))) M1 inp τ t
  exact ⟨he.1.trans (by rw [hp.1]), he.2.1.trans hp.2.1, he.2.2.1.trans hp.2.2.1,
    he.2.2.2.le.trans hp.2.2.2⟩

private theorem stageFrom3_2_spec {k0 k1 k2 catLen : ℕ} {S0 S1 S2 : Type*}
    (M0 : CatalyticTM k0 S0) (M1 : CatalyticTM k1 S1) (M2 : CatalyticTM k2 S2)
    (inp : List Bool) (τ : Fin catLen → Bool) (t : ℕ) :
    (((stageFrom3 M0 M1 M2 ⟨2, by decide⟩).run inp τ t).tapes.state = none ↔
      (M2.run inp τ t).tapes.state = none) ∧
    ((stageFrom3 M0 M1 M2 ⟨2, by decide⟩).run inp τ t).tapes.output =
      (M2.run inp τ t).tapes.output ∧
    ((stageFrom3 M0 M1 M2 ⟨2, by decide⟩).run inp τ t).catTape = (M2.run inp τ t).catTape ∧
    (stageFrom3 M0 M1 M2 ⟨2, by decide⟩).workSpace
        ((stageFrom3 M0 M1 M2 ⟨2, by decide⟩).initCfg inp τ) t ≤
      M2.workSpace (M2.initCfg inp τ) t + max k0 (max k1 k2) := by
  rw [stageFrom3_two]
  have he := embedStateTM_spec (fun s : S2 => (Sum.inr (Sum.inr s) : S0 ⊕ S1 ⊕ S2))
    (fun s => match s with | .inr (.inr a) => some a | _ => none) (fun _ => rfl)
    (padCatalyticTM ((le_max_right k1 k2).trans (le_max_right k0 (max k1 k2))) M2) inp τ t
  have hp := padCatalyticTM_spec
    ((le_max_right k1 k2).trans (le_max_right k0 (max k1 k2))) M2 inp τ t
  exact ⟨he.1.trans (by rw [hp.1]), he.2.1.trans hp.2.1, he.2.2.1.trans hp.2.2.1,
    he.2.2.2.le.trans hp.2.2.2⟩

private abbrev satR1Goal (modeUnique : Bool) (pN pFree : Polynomial ℕ) (cW : ℕ)
    (φ : CNF ℕ) {catLen : ℕ} (cu₁ cu₂ : ℕ) (τ₀ : Fin catLen → Bool)
    (cfg1Out : List Bool) (cfg1Cat : Fin catLen → Bool) : Prop :=
  let x := encCNF φ
  let n := x.length
  let pCat := pFree + pN
  let sp1 := splitPairBits cfg1Out
  let R1 := satRound1 modeUnique pN pCat cW
  let qs1 := R1.qGen ((x, sp1.1), List.ofFn cfg1Cat)
  let ans1 := qs1.map fun q => @decide (q ∈ satOracle) (Classical.propDecidable _)
  let init1 := R1.initStep.apply x 0 false sp1.1 (List.ofFn cfg1Cat) ([] ++ sp1.2)
  let r1 := R1.exec satOracle x sp1.1 (List.ofFn cfg1Cat) ([] ++ sp1.2)
  sp1.1.length ≤ cu₁ * Nat.log2 n + cu₂ ∧
  (∀ t ≤ ans1.length,
    ((ans1.zipIdx.take t).foldl
      (fun st p => R1.ansStep.apply x p.2 p.1 st.1 st.2.1 st.2.2) init1).1.length ≤
        cu₁ * Nat.log2 n + cu₂) ∧
  r1.1.length ≤ cu₁ * Nat.log2 n + cu₂ ∧
  listToTape catLen r1.2.1 = τ₀ ∧
  (if modeUnique then ∃ ψ : CNF ℕ, UniqueSATSpec φ ψ ∧ r1.2.2 = encCNF ψ
   else ValidSearchOutput encBits (fun y => SAT.verifier (φ, y) = true) r1.2.2)

private theorem satR1_case_unsat (modeUnique : Bool) (pN pFree : Polynomial ℕ) (cW : ℕ)
    (φ : CNF ℕ) {catLen cu₁ cu₂ : ℕ} (τ₀ : Fin catLen → Bool) (cfg1Out : List Bool)
    (cfg1Cat : Fin catLen → Bool)
    (hcW : 1 ≤ cW)
    (hnsat : ¬ φ.Satisfiable)
    (hcfg1_o : cfg1Out = frame (pack8 (satWBits cW (encCNF φ).length) 1 0 0 0 0 0 0 0))
    (hcfg1_c : cfg1Cat = τ₀)
    (huB_size : 32 * (cW + 1) * (Nat.size (encCNF φ).length + 1) ≤
      cu₁ * Nat.log2 (encCNF φ).length + cu₂) :
    satR1Goal modeUnique pN pFree cW φ cu₁ cu₂ τ₀ cfg1Out cfg1Cat := by
  classical
  unfold satR1Goal
  intro x n pCat sp1 R1 qs1 ans1 init1 r1
  have hw_ge2 : 2 ≤ satWBits cW n := by
    rw [satWBits_eq]; have : 1 ≤ Nat.size (n + 1) := Nat.size_pos.mpr (Nat.succ_pos n); nlinarith
  have h1_lt : 1 < 2 ^ satWBits cW n :=
    lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right two_pos hw_ge2)
  set uP := pack8 (satWBits cW n) 1 0 0 0 0 0 0 0
  have hcap : uP.take (16 * cW * (Nat.size n + 1)) = uP :=
    List.take_of_length_le (satR0_uLen_pack8 cW n _ _ _ _ _ _ _ _)
  have hsp1_eq : sp1 = (uP, []) := by
    dsimp only [sp1]; rw [hcfg1_o]
    simpa [encPair_apply, encBits_apply] using splitPairBits_encPair uP []
  have hsp1_1 : sp1.1 = uP := congrArg Prod.fst hsp1_eq
  have hsp1_2 : sp1.2 = [] := congrArg Prod.snd hsp1_eq
  have hmd1 : satR1EntryMode cW x.length uP = 1 := by
    rw [satR1EntryMode_eq]
    rw [ite_eq_right (by dsimp only [uP]; rw [length_pack8]; omega), getReg_pack8_0 h1_lt]
  have hqs1_nil : qs1 = [] := by
    dsimp only [qs1, R1]; rw [satRound1_qGen,
      sliceQueryList_eq]; dsimp only; rw [satR1QCount_eq]; dsimp only
    rw [hsp1_1, hcap, hmd1]; simp
  have hans1_nil : ans1 = [] := by simp [ans1, hqs1_nil]
  have hinit1_eq : init1 = (uP, List.ofFn τ₀,
      if modeUnique then x ++ [false] else []) := by
    dsimp only [init1, R1]; simp only [OneWayInPlaceStreamStep.apply_eq, satRound1_initStep_stateFn,
      satRound1_initStep_tapeFn, satRound1_initStep_emitFn,
      ctxReadSlice_eq,
      satR1InitOut_eq, satR1InitEmit_eq]
    rw [hsp1_1, hsp1_2, hcfg1_c, hcap, List.nil_append]
    have hk' : satR1EntryKComp pN cW x.length uP = 0 := by rw [satR1EntryKComp_eq]; rw [hmd1]; simp
    have hiw' : satR1EntryIsoW cW x.length uP = 0 := by rw [satR1EntryIsoW_eq]; rw [hmd1]; simp
    rw [hmd1, hk', hiw', ite_eq_left rfl]; rfl
  have hr1_eq : r1 = init1 := by
    dsimp only [r1]; rw [NonAdaptiveStreamRound.exec_eq,
      NonAdaptiveStreamRound.processAnswers_eq]
    change (ans1.zipIdx.foldl _ init1) = init1
    rw [hans1_nil]; rfl
  refine ⟨by rw [hsp1_1]; exact (satR0_uLen_le_uBound cW n _ _ _ _ _ _ _ _).trans huB_size,
    fun t ht => by
      rw [hans1_nil] at ht ⊢
      have ht0 : t = 0 := by simp only [List.length_nil, Nat.le_zero] at ht; exact ht
      subst ht0; rw [List.zipIdx_nil, List.take_nil, List.foldl_nil, hinit1_eq]
      exact (satR0_uLen_le_uBound cW n _ _ _ _ _ _ _ _).trans huB_size,
    by rw [hr1_eq, hinit1_eq]; exact (satR0_uLen_le_uBound cW n _ _ _ _ _ _ _ _).trans huB_size,
    by rw [hr1_eq, hinit1_eq]; exact listToTape_ofFn τ₀, ?_⟩
  rw [hr1_eq, hinit1_eq]
  cases modeUnique with
  | true =>
    refine ⟨uniqueUnsat φ, ⟨(uniqueUnsat_spec φ).1, fun hs => absurd hs hnsat,
      fun _ => (uniqueUnsat_spec φ).2⟩, (encCNF_uniqueUnsat φ).symm⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    dsimp only [ValidSearchOutput_eq]
    have hno : ¬ ∃ y, SAT.verifier (φ, y) = true := fun ⟨y, hy⟩ => hnsat ⟨SAT.assignment φ y, hy⟩
    simp [hno, encOption]

private theorem satR1_case_iso (modeUnique : Bool) (pN pFree : Polynomial ℕ) (cW : ℕ)
    (φ : CNF ℕ) {catLen cu₁ cu₂ kComp wMin : ℕ} (τ₀ : Fin catLen → Bool)
    (cfg1Out : List Bool) (cfg1Cat : Fin catLen → Bool) (js : ℕ → ℕ) (yStar : List Bool)
    (hcW : 1 ≤ cW)
    (hcatLen_eq : catLen = (pFree + pN).eval (encCNF φ).length)
    (hL_le : pN.eval (encCNF φ).length * satL (encCNF φ).length ≤
      pFree.eval (encCNF φ).length)
    (hidxB1 : satIsoCount modeUnique (encCNF φ).length +
      pN.eval (encCNF φ).length * satStride1 (encCNF φ).length <
        2 ^ satWBits cW (encCNF φ).length)
    (hwB : satWMax (encCNF φ).length + pN.eval (encCNF φ).length +
      satM (encCNF φ).length + 4 < 2 ^ satWBits cW (encCNF φ).length)
    (hsat : φ.Satisfiable)
    (hkC : kComp < pN.eval (encCNF φ).length)
    (hjs : ∀ r < kComp, IsSatThresh (satBaseOff pN (pFree + pN) (encCNF φ).length)
      (satL (encCNF φ).length) (satB (encCNF φ).length) φ (List.ofFn τ₀) r (js r))
    (hiso : IsSatIso (satBaseOff pN (pFree + pN) (encCNF φ).length)
      (satL (encCNF φ).length) (satB (encCNF φ).length) φ (List.ofFn τ₀) kComp wMin yStar)
    (hcfg1_o : cfg1Out = frame (pack8 (satWBits cW (encCNF φ).length) 2 kComp wMin 0 0 0 0 0))
    (hcfg1_c : List.ofFn cfg1Cat =
      satCompPref (satBaseOff pN (pFree + pN) (encCNF φ).length) (satL (encCNF φ).length)
        (satHLen (encCNF φ).length) (satB (encCNF φ).length) (List.ofFn τ₀) js kComp ++
      satRawSuf (satBaseOff pN (pFree + pN) (encCNF φ).length) (pN.eval (encCNF φ).length)
        (satL (encCNF φ).length) (List.ofFn τ₀) kComp ++
      List.replicate kComp false)
    (huB_size : 32 * (cW + 1) * (Nat.size (encCNF φ).length + 1) ≤
      cu₁ * Nat.log2 (encCNF φ).length + cu₂) :
    satR1Goal modeUnique pN pFree cW φ cu₁ cu₂ τ₀ cfg1Out cfg1Cat := by
  classical
  unfold satR1Goal
  intro x n pCat sp1 R1 qs1 ans1 init1 r1
  set N := pN.eval n
  set pref := satIsoCount modeUnique n
  set s1 := satStride1 n
  set w := satWBits cW n
  have hcat_τ : pCat.eval n = (List.ofFn τ₀).length := by rw [List.length_ofFn, hcatLen_eq]
  have hbase_eq := satBaseOff_eqs pN pFree n hL_le
  have h2_lt : 2 < 2 ^ w := by
    have : satWMax n + N + satM n + 4 < 2 ^ w := hwB
    omega
  have hw_ge2 : 2 ≤ w := by
    dsimp only [w]; rw [satWBits_eq]; have : 1 ≤ Nat.size (n + 1) :=
      Nat.size_pos.mpr (Nat.succ_pos n); nlinarith
  have hkC_w : kComp < 2 ^ w := by
    have : satWMax n + N + satM n + 4 < 2 ^ w := hwB
    have : kComp < N := hkC
    omega
  have hwMin_w : wMin < 2 ^ w := by
    have h1 : wMin ≤ satWMax n := hiso.1
    have h2 : satWMax n + N + satM n + 4 < 2 ^ w := hwB
    omega
  set uP := pack8 w 2 kComp wMin 0 0 0 0 0
  have hcap : uP.take (16 * cW * (Nat.size n + 1)) = uP :=
    List.take_of_length_le (satR0_uLen_pack8 cW n _ _ _ _ _ _ _ _)
  have hsp1_eq : sp1 = (uP, []) := by
    dsimp only [sp1]; rw [hcfg1_o]
    simpa [encPair_apply, encBits_apply] using splitPairBits_encPair uP []
  have hsp1_1 : sp1.1 = uP := congrArg Prod.fst hsp1_eq
  have hsp1_2 : sp1.2 = [] := congrArg Prod.snd hsp1_eq
  have hmd2 : satR1EntryMode cW x.length uP = 2 := by
    rw [satR1EntryMode_eq]
    rw [ite_eq_right (by dsimp only [uP]; rw [length_pack8]; omega), getReg_pack8_0 h2_lt]
  have hk2 : satR1EntryKComp pN cW x.length uP = kComp := by
    rw [satR1EntryKComp_eq]; rw [hmd2]; simp only [Nat.reduceEqDiff, ↓reduceIte]
    exact getReg_pack8_1 hkC_w
  have hiw2 : satR1EntryIsoW cW x.length uP = wMin := by
    rw [satR1EntryIsoW_eq]; rw [hmd2]; simp only [↓reduceIte]
    exact getReg_pack8_2 hwMin_w
  have hans1_eq : ans1 = (List.range (pref + kComp * s1)).map
      (satR1Ans modeUnique pN pCat cW φ uP (List.ofFn cfg1Cat)) := by
    dsimp only [ans1, qs1, R1]; rw [satRound1_qGen,
      sliceQueryList_eq]; dsimp only; rw [satR1QCount_eq]; dsimp only
    rw [List.map_map, hsp1_1, hcap]
    have hcnt : (if satR1EntryMode cW x.length uP = 1 then 0 else
        (if satR1EntryMode cW x.length uP = 2 then satIsoCount modeUnique x.length else 0) +
          satR1EntryKComp pN cW x.length uP * satStride1 x.length) = pref + kComp * s1 := by
      rw [hmd2, hk2]; simp [pref, s1, n]
    rw [hcnt]
    refine List.map_congr_left fun idx _ => ?_
    rfl
  have hinit1_eq : init1 = (uP, List.ofFn cfg1Cat, if modeUnique then [] else [true]) := by
    dsimp only [init1, R1]; simp only [OneWayInPlaceStreamStep.apply_eq, satRound1_initStep_stateFn,
      satRound1_initStep_tapeFn, satRound1_initStep_emitFn,
      ctxReadSlice_eq,
      satR1InitOut_eq, satR1InitEmit_eq]
    rw [hsp1_1, hsp1_2, hcap, List.nil_append, hmd2, hk2, hiw2,
      ite_eq_right (by decide : (2 : ℕ) ≠ 1), ite_eq_left rfl]; rfl
  have hwB_iso : satWMax n + N + 4 < 2 ^ w := by
    have : satWMax n + N + satM n + 4 < 2 ^ w := hwB
    omega
  obtain ⟨hiso_bd, a7, ha7_le, hiso_end⟩ :=
    satR1_isoPrefix_trace modeUnique pN pFree cW φ (List.ofFn τ₀) js hcW hcat_τ hL_le
      hkC hjs hiso hidxB1 hwB_iso
  have ha7_lt : a7 < 2 ^ w := by omega
  have hτ1_cblk : ∀ i < kComp,
      ((List.ofFn cfg1Cat).drop (satBaseOff pN pCat n + i * satL' n)).take (satL' n) =
        satCBlk (satBaseOff pN pCat n) (satL n) (satHLen n) (satB n) (List.ofFn τ₀) i (js i) := by
    intro i hi
    rw [hcfg1_c, List.append_assoc]
    exact drop_take_satCBlk_of_compPref (base := satBaseOff pN pCat n) (L := satL n)
      (hLen := satHLen n) (B := satB n) (τ₀ := List.ofFn τ₀) (js := js)
      rfl (by have := satL_ge_two n; omega)
      (by
        have h1 : kComp * satL n ≤ N * satL n := Nat.mul_le_mul_right _ hkC.le
        have h2 : satBaseOff pN pCat n + N * satL n = (List.ofFn τ₀).length :=
          hbase_eq.1.trans hcat_τ
        omega)
      hi (fun r hr => Nat.mul_le_mul_right (satB n) (hjs r hr).1)
  set outIso := if modeUnique then encCNF (uniqueExt φ yStar)
    else encOption encBits (some yStar)
  have hk_idxB : (if (2 : ℕ) = 2 then satIsoCount modeUnique n else 0) +
      kComp * satStride1 n < 2 ^ w := by
    simp only [↓reduceIte]
    change pref + kComp * s1 < 2 ^ w
    have h1 : kComp * s1 ≤ N * s1 := Nat.mul_le_mul_right s1 hkC.le
    have h2 : pref + N * s1 < 2 ^ w := hidxB1
    omega
  obtain ⟨hrest_bd, hrest_end⟩ := satR1_restoreLoop modeUnique pN pFree cW φ (List.ofFn τ₀)
    uP (List.ofFn cfg1Cat) outIso (List.replicate kComp false) js (Or.inr rfl)
    hcat_τ hL_le hkC.le hjs ⟨hmd2, hk2, hiw2⟩ hτ1_cblk List.length_replicate hwMin_w
    ha7_lt hk_idxB hwB
  set stepFn1 := fun (st : List Bool × List Bool × List Bool) (idx : ℕ) =>
    R1.ansStep.apply x idx (satR1Ans modeUnique pN pCat cW φ uP (List.ofFn cfg1Cat) idx)
      st.1 st.2.1 st.2.2
  have hfold_take : ∀ t ≤ pref + kComp * s1,
      (ans1.zipIdx.take t).foldl (fun st p => R1.ansStep.apply x p.2 p.1 st.1 st.2.1 st.2.2)
        init1 = (List.range t).foldl stepFn1 init1 := fun t ht => by
    rw [hans1_eq]
    exact foldl_zipIdx_take_range (fun st idx b => R1.ansStep.apply x idx b st.1 st.2.1 st.2.2)
      _ _ ht
  have hiso_bd' : ∀ d ≤ pref,
      ((List.range d).foldl stepFn1 (uP, List.ofFn cfg1Cat,
        if modeUnique then [] else [true])).1.length ≤ 32 * (cW + 1) * (Nat.size n + 1) := by
    intro d hd; dsimp only [stepFn1]; rw [hcfg1_c]; exact hiso_bd d hd
  have hiso_end' :
      (List.range pref).foldl stepFn1 (uP, List.ofFn cfg1Cat,
        if modeUnique then [] else [true]) =
      (pack8 w 2 kComp wMin 0 0 0 0 a7, List.ofFn cfg1Cat, outIso) := by
    dsimp only [stepFn1]; rw [hcfg1_c]; exact hiso_end
  have hτ1_eq : satR1Tape pN pFree φ (List.ofFn τ₀) js kComp (List.replicate kComp false) =
      List.ofFn cfg1Cat := hcfg1_c.symm
  have hrest_bd' : ∀ d ≤ kComp * s1,
      ((List.range d).foldl (fun st r => stepFn1 st (pref + r))
        (pack8 w 2 kComp wMin 0 0 0 0 a7, List.ofFn cfg1Cat, outIso)).1.length ≤
          32 * (cW + 1) * (Nat.size n + 1) := by
    intro d hd
    have h := hrest_bd d hd
    simp only [↓reduceIte] at h
    rw [hτ1_eq] at h
    exact h
  have hrest_end' :
      (List.range (kComp * s1)).foldl (fun st r => stepFn1 st (pref + r))
        (pack8 w 2 kComp wMin 0 0 0 0 a7, List.ofFn cfg1Cat, outIso) =
      (pack8 w 2 kComp wMin 0 0 0 0 (if kComp = 0 then a7 else 0), List.ofFn τ₀, outIso) := by
    have h := hrest_end
    simp only [↓reduceIte] at h
    rw [hτ1_eq] at h
    exact h
  have hbd_all : ∀ t ≤ pref + kComp * s1,
      ((List.range t).foldl stepFn1 init1).1.length ≤ 32 * (cW + 1) * (Nat.size n + 1) := by
    intro t ht
    rw [hinit1_eq]
    by_cases htp : t ≤ pref
    · exact hiso_bd' t htp
    · rw [show t = pref + (t - pref) by omega, foldl_range_add, hiso_end']
      exact hrest_bd' (t - pref) (by omega)
  have hr1_eq : r1 = (List.range (pref + kComp * s1)).foldl stepFn1 init1 := by
    change R1.processAnswers x sp1.1 (List.ofFn cfg1Cat) ([] ++ sp1.2) ans1 = _
    rw [NonAdaptiveStreamRound.processAnswers_eq]
    have h1 := hfold_take (pref + kComp * s1) le_rfl
    have hlen1 : ans1.length = pref + kComp * s1 := by rw [hans1_eq]; simp
    rw [← hlen1, List.take_of_length_le (by simp)] at h1
    rw [← hlen1]; exact h1
  have hr1_snd : r1.2 = (List.ofFn τ₀, outIso) := by
    rw [hr1_eq, hinit1_eq, foldl_range_add, hiso_end', hrest_end']
  refine ⟨by rw [hsp1_1]; exact (satR0_uLen_le_uBound cW n _ _ _ _ _ _ _ _).trans huB_size,
    fun t ht => by
      have hlen1 : ans1.length = pref + kComp * s1 := by rw [hans1_eq]; simp
      rw [hfold_take t (by omega)]
      exact (hbd_all t (by omega)).trans huB_size,
    by rw [hr1_eq]; exact (hbd_all _ le_rfl).trans huB_size,
    by rw [congrArg Prod.fst hr1_snd]; exact listToTape_ofFn τ₀, ?_⟩
  rw [congrArg Prod.snd hr1_snd]
  have hver_star : SAT.verifier (φ, yStar) = true := satCanonical_verifier hiso.2.2.1
  cases modeUnique with
  | true =>
    obtain ⟨hext_app, huniq⟩ := uniqueExt_spec hver_star
    exact ⟨uniqueExt φ yStar, ⟨hext_app, fun _ => huniq, fun hns => absurd hsat hns⟩, rfl⟩
  | false =>
    dsimp only [ValidSearchOutput_eq]
    have hex : ∃ y, SAT.verifier (φ, y) = true := ⟨yStar, hver_star⟩
    simp only [hex, ↓reduceIte]
    exact ⟨yStar, hver_star, rfl⟩

private theorem satR1_case_comp (modeUnique : Bool) (pN pFree : Polynomial ℕ) (cW : ℕ)
    (φ : CNF ℕ) {catLen cu₁ cu₂ : ℕ} (τ₀ : Fin catLen → Bool)
    (cfg1Out : List Bool) (cfg1Cat : Fin catLen → Bool) (js : ℕ → ℕ) (trail' : List Bool)
    (hcW : 1 ≤ cW)
    (hcatLen_eq : catLen = (pFree + pN).eval (encCNF φ).length)
    (hL_le : pN.eval (encCNF φ).length * satL (encCNF φ).length ≤
      pFree.eval (encCNF φ).length)
    (hidxB1 : satIsoCount modeUnique (encCNF φ).length +
      pN.eval (encCNF φ).length * satStride1 (encCNF φ).length <
        2 ^ satWBits cW (encCNF φ).length)
    (hwB : satWMax (encCNF φ).length + pN.eval (encCNF φ).length +
      satM (encCNF φ).length + 4 < 2 ^ satWBits cW (encCNF φ).length)
    (hsat : φ.Satisfiable)
    (htrail_len : trail'.length = pN.eval (encCNF φ).length)
    (hjs : ∀ r < pN.eval (encCNF φ).length,
      IsSatThresh (satBaseOff pN (pFree + pN) (encCNF φ).length)
        (satL (encCNF φ).length) (satB (encCNF φ).length) φ (List.ofFn τ₀) r (js r))
    (hcfg1_o : cfg1Out = satStage1Out modeUnique (encCNF φ))
    (hcfg1_c : List.ofFn cfg1Cat =
      satCompPref (satBaseOff pN (pFree + pN) (encCNF φ).length) (satL (encCNF φ).length)
        (satHLen (encCNF φ).length) (satB (encCNF φ).length) (List.ofFn τ₀) js
        (pN.eval (encCNF φ).length) ++ trail')
    (hcu2_pos : 1 ≤ cu₂)
    (huB_size : 32 * (cW + 1) * (Nat.size (encCNF φ).length + 1) ≤
      cu₁ * Nat.log2 (encCNF φ).length + cu₂) :
    satR1Goal modeUnique pN pFree cW φ cu₁ cu₂ τ₀ cfg1Out cfg1Cat := by
  classical
  unfold satR1Goal
  intro x n pCat sp1 R1 qs1 ans1 init1 r1
  set N := pN.eval n
  set s1 := satStride1 n
  set w := satWBits cW n
  have hcat_τ : pCat.eval n = (List.ofFn τ₀).length := by rw [List.length_ofFn, hcatLen_eq]
  have hbase_eq := satBaseOff_eqs pN pFree n hL_le
  have h0_lt : 0 < 2 ^ w := Nat.two_pow_pos _
  set rFind := satFindReg x
  set body :=
    if rFind.2 then
      if modeUnique then encCNF (uniqueExt φ rFind.1) else encOption encBits (some rFind.1)
    else
      if modeUnique then encCNF (uniqueUnsat φ) else encOption encBits none
  have hsp1_eq : sp1 = ([true], body) := by
    dsimp only [sp1]; rw [hcfg1_o]; rw [satStage1Out_eq]
    rw [cnfDecoder.decode_enc φ, splitPairBits_encPair]
  have hsp1_1 : sp1.1 = [true] := congrArg Prod.fst hsp1_eq
  have hsp1_2 : sp1.2 = body := congrArg Prod.snd hsp1_eq
  have hmd0 : satR1EntryMode cW x.length [true] = 0 := by simp [satR1EntryMode_eq]
  have hk0 : satR1EntryKComp pN cW x.length [true] = N := by
    rw [satR1EntryKComp_eq]; simp [satR1EntryMode_eq, N, n]
  have hiw0 : satR1EntryIsoW cW x.length [true] = 0 := by
    rw [satR1EntryIsoW_eq]; simp [satR1EntryMode_eq]
  have htake1 : ([true] : List Bool).take (16 * cW * (Nat.size n + 1)) = [true] :=
    List.take_of_length_le (by simp only [List.length_singleton]; nlinarith)
  have hans1_eq : ans1 = (List.range (N * s1)).map
      (satR1Ans modeUnique pN pCat cW φ [true] (List.ofFn cfg1Cat)) := by
    dsimp only [ans1, qs1, R1]; rw [satRound1_qGen,
      sliceQueryList_eq]; dsimp only; rw [satR1QCount_eq]; dsimp only
    rw [List.map_map, hsp1_1, htake1]
    have hcnt : (if satR1EntryMode cW x.length [true] = 1 then 0 else
        (if satR1EntryMode cW x.length [true] = 2 then satIsoCount modeUnique x.length else 0) +
          satR1EntryKComp pN cW x.length [true] * satStride1 x.length) = N * s1 := by
      rw [hmd0, hk0]; simp [s1, n]
    rw [hcnt]
    refine List.map_congr_left fun idx _ => ?_
    rfl
  have hinit1_eq : init1 = (pack8 w 0 N 0 0 0 0 0 0, List.ofFn cfg1Cat, body) := by
    dsimp only [init1, R1]; simp only [OneWayInPlaceStreamStep.apply_eq, satRound1_initStep_stateFn,
      satRound1_initStep_tapeFn, satRound1_initStep_emitFn,
      ctxReadSlice_eq,
      satR1InitOut_eq, satR1InitEmit_eq]
    rw [hsp1_1, hsp1_2, htake1, List.nil_append, hmd0, hk0, hiw0,
      ite_eq_right (by decide : (0 : ℕ) ≠ 1), ite_eq_right (by decide : (0 : ℕ) ≠ 2),
      List.append_nil]
  have hτ1_cblk : ∀ i < N,
      ((List.ofFn cfg1Cat).drop (satBaseOff pN pCat n + i * satL' n)).take (satL' n) =
        satCBlk (satBaseOff pN pCat n) (satL n) (satHLen n) (satB n) (List.ofFn τ₀) i (js i) := by
    intro i hi
    rw [hcfg1_c]
    exact drop_take_satCBlk_of_compPref (base := satBaseOff pN pCat n) (L := satL n)
      (hLen := satHLen n) (B := satB n) (τ₀ := List.ofFn τ₀) (js := js)
      rfl (by have := satL_ge_two n; omega)
      (by rw [List.length_ofFn, hcatLen_eq]; exact hbase_eq.1.le) hi
      (fun r hr => Nat.mul_le_mul_right (satB n) (hjs r hr).1)
  have hidx_comp : (if (0 : ℕ) = 2 then satIsoCount modeUnique n else 0) + N * s1 < 2 ^ w := by
    simp only [Nat.reduceEqDiff, ↓reduceIte, zero_add]
    have : satIsoCount modeUnique n + N * s1 < 2 ^ w := hidxB1
    omega
  obtain ⟨hrest_bd, hrest_end⟩ := satR1_restoreLoop modeUnique pN pFree cW φ (List.ofFn τ₀)
    [true] (List.ofFn cfg1Cat) body trail' js (Or.inl rfl)
    hcat_τ hL_le le_rfl hjs ⟨hmd0, hk0, hiw0⟩ hτ1_cblk htrail_len h0_lt h0_lt hidx_comp hwB
  set stepFn1 := fun (st : List Bool × List Bool × List Bool) (idx : ℕ) =>
    R1.ansStep.apply x idx (satR1Ans modeUnique pN pCat cW φ [true] (List.ofFn cfg1Cat) idx)
      st.1 st.2.1 st.2.2
  have hfold_take : ∀ t ≤ N * s1,
      (ans1.zipIdx.take t).foldl (fun st p => R1.ansStep.apply x p.2 p.1 st.1 st.2.1 st.2.2)
        init1 = (List.range t).foldl stepFn1 init1 := fun t ht => by
    rw [hans1_eq]
    exact foldl_zipIdx_take_range (fun st idx b => R1.ansStep.apply x idx b st.1 st.2.1 st.2.2)
      _ _ ht
  have hτStart_eq : satR1Tape pN pFree φ (List.ofFn τ₀) js (pN.eval (encCNF φ).length) trail' =
      List.ofFn cfg1Cat := by
    rw [satR1Tape_eq]; dsimp only
    rw [satRawSuf_N, List.append_nil, hcfg1_c]
  have hrest_bd' : ∀ d ≤ N * s1,
      ((List.range d).foldl stepFn1 (pack8 w 0 N 0 0 0 0 0 0, List.ofFn cfg1Cat, body)).1.length ≤
        32 * (cW + 1) * (Nat.size n + 1) := by
    intro d hd
    have h := hrest_bd d hd
    simp only [Nat.reduceEqDiff, ↓reduceIte, zero_add] at h
    rw [hτStart_eq] at h
    exact h
  have hrest_end' :
      (List.range (N * s1)).foldl stepFn1 (pack8 w 0 N 0 0 0 0 0 0, List.ofFn cfg1Cat, body) =
      (pack8 w 0 N 0 0 0 0 0 0, List.ofFn τ₀, body) := by
    have h := hrest_end
    simp only [Nat.reduceEqDiff, ↓reduceIte, zero_add, ite_self] at h
    rw [hτStart_eq] at h
    exact h
  have hr1_eq : r1 = (List.range (N * s1)).foldl stepFn1 init1 := by
    change R1.processAnswers x sp1.1 (List.ofFn cfg1Cat) ([] ++ sp1.2) ans1 = _
    rw [NonAdaptiveStreamRound.processAnswers_eq]
    have h1 := hfold_take (N * s1) le_rfl
    have hlen1 : ans1.length = N * s1 := by rw [hans1_eq]; simp
    rw [← hlen1, List.take_of_length_le (by simp)] at h1
    rw [← hlen1]
    exact h1
  have hr1_snd : r1.2 = (List.ofFn τ₀, body) := by
    rw [hr1_eq, hinit1_eq, hrest_end']
  refine ⟨by rw [hsp1_1]; simp only [List.length_singleton]; omega,
    fun t ht => by
      have hlen1 : ans1.length = N * s1 := by rw [hans1_eq]; simp
      rw [hfold_take t (by omega), hinit1_eq]
      exact (hrest_bd' t (by omega)).trans huB_size,
    by rw [hr1_eq, hinit1_eq]; exact (hrest_bd' (N * s1) le_rfl).trans huB_size,
    by rw [congrArg Prod.fst hr1_snd]; exact listToTape_ofFn τ₀, ?_⟩
  rw [congrArg Prod.snd hr1_snd]
  obtain ⟨hfind_ok, hfind_sat⟩ := satFindReg_spec φ
  have htrue : rFind.2 = true := hfind_sat hsat
  have hcan : satCanonical (x.length + 1) φ rFind.1 = true := (hfind_ok htrue).2
  have hver : SAT.verifier (φ, rFind.1) = true := satCanonical_verifier hcan
  dsimp only [body]
  rw [htrue, ite_eq_left rfl]
  cases modeUnique with
  | true =>
    obtain ⟨hext_app, huniq⟩ := uniqueExt_spec hver
    exact ⟨uniqueExt φ rFind.1, ⟨hext_app, fun _ => huniq, fun hns => absurd hsat hns⟩, rfl⟩
  | false =>
    dsimp only [ValidSearchOutput_eq]
    have hex : ∃ y, SAT.verifier (φ, y) = true := ⟨rFind.1, hver⟩
    simp only [hex, ↓reduceIte]
    exact ⟨rFind.1, hver, rfl⟩

private theorem satR1_dispatch (modeUnique : Bool) (pN pFree : Polynomial ℕ) (cW : ℕ)
    (φ : CNF ℕ) {catLen cu₁ cu₂ : ℕ} (τ₀ : Fin catLen → Bool)
    (cfg1Out : List Bool) (cfg1Cat : Fin catLen → Bool)
    (hcW : 1 ≤ cW) (hcu2 : 1 ≤ cu₂)
    (hcatLen_eq : catLen = (pFree + pN).eval (encCNF φ).length)
    (hL_le : pN.eval (encCNF φ).length * satL (encCNF φ).length ≤
      pFree.eval (encCNF φ).length)
    (hidxB1 : satIsoCount modeUnique (encCNF φ).length +
      pN.eval (encCNF φ).length * satStride1 (encCNF φ).length <
        2 ^ satWBits cW (encCNF φ).length)
    (hwB : satWMax (encCNF φ).length + pN.eval (encCNF φ).length +
      satM (encCNF φ).length + 4 < 2 ^ satWBits cW (encCNF φ).length)
    (huB_size : 32 * (cW + 1) * (Nat.size (encCNF φ).length + 1) ≤
      cu₁ * Nat.log2 (encCNF φ).length + cu₂)
    (hcases :
      (¬ φ.Satisfiable ∧
        cfg1Out = frame (pack8 (satWBits cW (encCNF φ).length) 1 0 0 0 0 0 0 0) ∧
        cfg1Cat = τ₀) ∨
      (φ.Satisfiable ∧
        ∃ (kComp : ℕ) (js : ℕ → ℕ) (wMin : ℕ) (yStar : List Bool),
          kComp < pN.eval (encCNF φ).length ∧
          (∀ r < kComp, IsSatThresh (satBaseOff pN (pFree + pN) (encCNF φ).length)
            (satL (encCNF φ).length) (satB (encCNF φ).length) φ (List.ofFn τ₀) r (js r)) ∧
          IsSatIso (satBaseOff pN (pFree + pN) (encCNF φ).length)
            (satL (encCNF φ).length) (satB (encCNF φ).length) φ (List.ofFn τ₀) kComp wMin yStar ∧
          cfg1Out = frame (pack8 (satWBits cW (encCNF φ).length) 2 kComp wMin 0 0 0 0 0) ∧
          List.ofFn cfg1Cat =
            satCompPref (satBaseOff pN (pFree + pN) (encCNF φ).length) (satL (encCNF φ).length)
              (satHLen (encCNF φ).length) (satB (encCNF φ).length) (List.ofFn τ₀) js kComp ++
            satRawSuf (satBaseOff pN (pFree + pN) (encCNF φ).length) (pN.eval (encCNF φ).length)
              (satL (encCNF φ).length) (List.ofFn τ₀) kComp ++
            List.replicate kComp false) ∨
      (φ.Satisfiable ∧
        ∃ (js : ℕ → ℕ) (trail' : List Bool),
          trail'.length = pN.eval (encCNF φ).length ∧
          (∀ r < pN.eval (encCNF φ).length,
            IsSatThresh (satBaseOff pN (pFree + pN) (encCNF φ).length)
              (satL (encCNF φ).length) (satB (encCNF φ).length) φ (List.ofFn τ₀) r (js r)) ∧
          cfg1Out = satStage1Out modeUnique (encCNF φ) ∧
          List.ofFn cfg1Cat =
            satCompPref (satBaseOff pN (pFree + pN) (encCNF φ).length) (satL (encCNF φ).length)
              (satHLen (encCNF φ).length) (satB (encCNF φ).length) (List.ofFn τ₀) js
              (pN.eval (encCNF φ).length) ++ trail')) :
    satR1Goal modeUnique pN pFree cW φ cu₁ cu₂ τ₀ cfg1Out cfg1Cat := by
  rcases hcases with ⟨hnsat, ho, hc⟩ | ⟨hsat, kComp, js, wMin, yStar, hkC, hjs, hiso, ho, hc⟩ |
      ⟨hsat, js, trail', htl, hjs, ho, hc⟩
  · exact satR1_case_unsat modeUnique pN pFree cW φ τ₀ cfg1Out cfg1Cat hcW hnsat ho hc huB_size
  · exact satR1_case_iso modeUnique pN pFree cW φ τ₀ cfg1Out cfg1Cat js yStar hcW hcatLen_eq
      hL_le hidxB1 hwB hsat hkC hjs hiso ho hc huB_size
  · exact satR1_case_comp modeUnique pN pFree cW φ τ₀ cfg1Out cfg1Cat js trail' hcW hcatLen_eq
      hL_le hidxB1 hwB hsat htl hjs ho hc hcu2 huB_size

private theorem stageRun_succ_stream {k kWork catLen : ℕ} {State : Type*}
    (M : CatalyticNonAdaptiveStreamMachine k kWork State) (A : Set (List Bool)) (x : List Bool)
    (stageTime : Fin (k + 1) → (Fin catLen → Bool) → ℕ) (τ₀ : Fin catLen → Bool)
    {j : ℕ} (hj : j + 1 ≤ k + 1) {u : List Bool} {τ : Fin catLen → Bool} {out : List Bool}
    (hprev : M.stageRun A x catLen stageTime τ₀ j (by omega) = (u, τ, out)) :
    M.stageRun A x catLen stageTime τ₀ (j + 1) hj =
      let cfg := (M.stage ⟨j, by omega⟩).run (encPair encBits encBits (x, u)) τ
        (stageTime ⟨j, by omega⟩ τ₀)
      if hlt : j < k then
        let sp := splitPairBits cfg.tapes.output
        let after := (M.round ⟨j, hlt⟩).exec A x sp.1 (List.ofFn cfg.catTape) (out ++ sp.2)
        (after.1, listToTape catLen after.2.1, after.2.2)
      else
        (cfg.tapes.output, cfg.catTape, out ++ cfg.tapes.output) := by
  rw [CatalyticNonAdaptiveStreamMachine.stageRun_succ]
  dsimp only
  generalize M.stageRun A x catLen stageTime τ₀ j (by omega) = prev at hprev ⊢
  subst hprev; rfl

private theorem validStage_of_prev {k kWork catLen s uBound : ℕ} {State : Type*}
    (M : CatalyticNonAdaptiveStreamMachine k kWork State) (A : Set (List Bool)) (x : List Bool)
    (stageTime : Fin (k + 1) → (Fin catLen → Bool) → ℕ) (τ₀ : Fin catLen → Bool)
    (j : Fin (k + 1)) {u : List Bool} {τ : Fin catLen → Bool} {out : List Bool}
    (hprev : M.stageRun A x catLen stageTime τ₀ j.val (by omega) = (u, τ, out))
    (h :
      let inp := encPair encBits encBits (x, u)
      let cfg := (M.stage j).run inp τ (stageTime j τ₀)
      u.length ≤ uBound ∧
      cfg.tapes.state = none ∧
      (M.stage j).workSpace ((M.stage j).initCfg inp τ) (stageTime j τ₀) ≤ s ∧
      ∀ hl : j.val < k,
        let sp := splitPairBits cfg.tapes.output
        sp.1.length ≤ uBound ∧
        let R := M.round ⟨j.val, hl⟩
        let qs := R.qGen ((x, sp.1), List.ofFn cfg.catTape)
        let ans := qs.map fun q => @decide (q ∈ A) (Classical.propDecidable _)
        let init := R.initStep.apply x 0 false sp.1 (List.ofFn cfg.catTape) (out ++ sp.2)
        ∀ i ≤ ans.length,
          ((ans.zipIdx.take i).foldl
            (fun st p => R.ansStep.apply x p.2 p.1 st.1 st.2.1 st.2.2) init).1.length ≤ uBound) :
    let prev := M.stageRun A x catLen stageTime τ₀ j.val (by omega)
    let inp := encPair encBits encBits (x, prev.1)
    let cfg := (M.stage j).run inp prev.2.1 (stageTime j τ₀)
    prev.1.length ≤ uBound ∧
    cfg.tapes.state = none ∧
    (M.stage j).workSpace ((M.stage j).initCfg inp prev.2.1) (stageTime j τ₀) ≤ s ∧
    ∀ hl : j.val < k,
      let sp := splitPairBits cfg.tapes.output
      sp.1.length ≤ uBound ∧
      let R := M.round ⟨j.val, hl⟩
      let qs := R.qGen ((x, sp.1), List.ofFn cfg.catTape)
      let ans := qs.map fun q => @decide (q ∈ A) (Classical.propDecidable _)
      let init := R.initStep.apply x 0 false sp.1 (List.ofFn cfg.catTape) (prev.2.2 ++ sp.2)
      ∀ i ≤ ans.length,
        ((ans.zipIdx.take i).foldl
          (fun st p => R.ansStep.apply x p.2 p.1 st.1 st.2.1 st.2.2) init).1.length ≤ uBound := by
  dsimp only
  generalize M.stageRun A x catLen stageTime τ₀ j.val (by omega) = prev at hprev ⊢
  subst hprev; exact h

private theorem exec_triple_eq_of_x {catLen : ℕ} (R : NonAdaptiveStreamRound) (A : Set (List Bool))
    {x₁ x₂ : List Bool} (hx : x₁ = x₂) (u τ out : List Bool) (τ₀ : Fin catLen → Bool)
    (h : listToTape catLen (R.exec A x₂ u τ out).2.1 = τ₀) :
    ((R.exec A x₁ u τ out).1, listToTape catLen (R.exec A x₁ u τ out).2.1,
      (R.exec A x₁ u τ out).2.2) =
    ((R.exec A x₂ u τ out).1, τ₀, (R.exec A x₂ u τ out).2.2) := by
  subst hx; rw [h]

private theorem round_bound_of_x (R : NonAdaptiveStreamRound) (A : Set (List Bool))
    {x₁ x₂ : List Bool} (hx : x₁ = x₂) (u τ out : List Bool) {uBound : ℕ}
    (h :
      let qs := R.qGen ((x₂, u), τ)
      let ans := qs.map fun q => @decide (q ∈ A) (Classical.propDecidable _)
      let init := R.initStep.apply x₂ 0 false u τ out
      ∀ i ≤ ans.length,
        ((ans.zipIdx.take i).foldl
          (fun st p => R.ansStep.apply x₂ p.2 p.1 st.1 st.2.1 st.2.2) init).1.length ≤ uBound) :
    let qs := R.qGen ((x₁, u), τ)
    let ans := qs.map fun q => @decide (q ∈ A) (Classical.propDecidable _)
    let init := R.initStep.apply x₁ 0 false u τ out
    ∀ i ≤ ans.length,
      ((ans.zipIdx.take i).foldl
        (fun st p => R.ansStep.apply x₁ p.2 p.1 st.1 st.2.1 st.2.2) init).1.length ≤ uBound := by
  subst hx; exact h

private theorem twoRoundStream_validOn {kMax catLen s uBound : ℕ} {State : Type*}
    (M : CatalyticNonAdaptiveStreamMachine 2 kMax State) (A : Set (List Bool)) (x : List Bool)
    (POut : List Bool → Prop)
    (R0 R1 : NonAdaptiveStreamRound)
    (hR0 : M.round ⟨0, by decide⟩ = R0) (hR1 : M.round ⟨1, by decide⟩ = R1)
    (h0_spec : ∀ τ : Fin catLen → Bool,
      ((M.stage ⟨0, by decide⟩).run (encPair encBits encBits (x, [])) τ 1).tapes.state = none ∧
      ((M.stage ⟨0, by decide⟩).run (encPair encBits encBits (x, [])) τ 1).tapes.output = [] ∧
      ((M.stage ⟨0, by decide⟩).run (encPair encBits encBits (x, [])) τ 1).catTape = τ ∧
      (M.stage ⟨0, by decide⟩).workSpace
        ((M.stage ⟨0, by decide⟩).initCfg (encPair encBits encBits (x, [])) τ) 1 ≤ s)
    (h2_spec : ∀ (u : List Bool) (τ : Fin catLen → Bool),
      ((M.stage ⟨2, by decide⟩).run (encPair encBits encBits (x, u)) τ 1).tapes.state = none ∧
      ((M.stage ⟨2, by decide⟩).run (encPair encBits encBits (x, u)) τ 1).tapes.output = [] ∧
      ((M.stage ⟨2, by decide⟩).run (encPair encBits encBits (x, u)) τ 1).catTape = τ ∧
      (M.stage ⟨2, by decide⟩).workSpace
        ((M.stage ⟨2, by decide⟩).initCfg (encPair encBits encBits (x, u)) τ) 1 ≤ s)
    (hflow : ∀ τ₀ : Fin catLen → Bool,
      let r0 := R0.exec A x [] (List.ofFn τ₀) []
      let qs0 := R0.qGen ((x, []), List.ofFn τ₀)
      let ans0 := qs0.map fun q => @decide (q ∈ A) (Classical.propDecidable _)
      let init0 := R0.initStep.apply x 0 false [] (List.ofFn τ₀) []
      (∀ i ≤ ans0.length,
        ((ans0.zipIdx.take i).foldl
          (fun st p => R0.ansStep.apply x p.2 p.1 st.1 st.2.1 st.2.2) init0).1.length ≤ uBound) ∧
      r0.1.length ≤ uBound ∧
      r0.2.2 = [] ∧
      ∃ t1 : ℕ,
        let cfg1 := (M.stage ⟨1, by decide⟩).run (encPair encBits encBits (x, r0.1))
          (listToTape catLen r0.2.1) t1
        let sp1 := splitPairBits cfg1.tapes.output
        let qs1 := R1.qGen ((x, sp1.1), List.ofFn cfg1.catTape)
        let ans1 := qs1.map fun q => @decide (q ∈ A) (Classical.propDecidable _)
        let init1 := R1.initStep.apply x 0 false sp1.1 (List.ofFn cfg1.catTape) ([] ++ sp1.2)
        let r1 := R1.exec A x sp1.1 (List.ofFn cfg1.catTape) ([] ++ sp1.2)
        cfg1.tapes.state = none ∧
        (M.stage ⟨1, by decide⟩).workSpace
          ((M.stage ⟨1, by decide⟩).initCfg (encPair encBits encBits (x, r0.1))
            (listToTape catLen r0.2.1)) t1 ≤ s ∧
        sp1.1.length ≤ uBound ∧
        (∀ i ≤ ans1.length,
          ((ans1.zipIdx.take i).foldl
            (fun st p => R1.ansStep.apply x p.2 p.1 st.1 st.2.1 st.2.2) init1).1.length ≤ uBound) ∧
        r1.1.length ≤ uBound ∧
        listToTape catLen r1.2.1 = τ₀ ∧
        POut r1.2.2) :
    M.ValidOn A x catLen s uBound POut := by
  classical
  let stageTime : Fin 3 → (Fin catLen → Bool) → ℕ := fun j τ₀ =>
    match j with
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => Classical.choose (hflow τ₀).2.2.2
    | ⟨2, _⟩ => 1
  refine ⟨stageTime, fun τ₀ => ?_⟩
  obtain ⟨hr0_bd, hr0_u, hr0_out, h1ex⟩ := hflow τ₀
  obtain ⟨h1_halt, h1_ws, hsp1_u, hr1_bd, hr1_u, hr1_cat, hr1_out⟩ := Classical.choose_spec h1ex
  set r0 := R0.exec A x [] (List.ofFn τ₀) []
  set t1 := Classical.choose h1ex
  set cfg1 := (M.stage ⟨1, by decide⟩).run (encPair encBits encBits (x, r0.1))
    (listToTape catLen r0.2.1) t1
  set sp1 := splitPairBits cfg1.tapes.output
  set r1 := R1.exec A x sp1.1 (List.ofFn cfg1.catTape) ([] ++ sp1.2)
  have hst0_t : ∀ h : 0 < 3, stageTime ⟨0, h⟩ τ₀ = 1 := fun _ => rfl
  have hst1_t : ∀ h : 1 < 3, stageTime ⟨1, h⟩ τ₀ = t1 := fun _ => rfl
  have hst2_t : ∀ h : 2 < 3, stageTime ⟨2, h⟩ τ₀ = 1 := fun _ => rfl
  have hR0' : ∀ h : 0 < 2, M.round ⟨0, h⟩ = R0 := fun _ => hR0
  have hR1' : ∀ h : 1 < 2, M.round ⟨1, h⟩ = R1 := fun _ => hR1
  have hrun0 : M.stageRun A x catLen stageTime τ₀ 0 (by decide) = ([], τ₀, []) := rfl
  have hrun1 : M.stageRun A x catLen stageTime τ₀ 1 (by decide) =
      (r0.1, listToTape catLen r0.2.1, r0.2.2) := by
    rw [stageRun_succ_stream M A x stageTime τ₀ (by decide) hrun0]
    simp only [Nat.zero_lt_two, ↓reduceDIte, hst0_t, hR0']
    have h0 := h0_spec τ₀
    rw [h0.2.1, h0.2.2.1, splitPairBits_nil]; rfl
  have hrun2 : M.stageRun A x catLen stageTime τ₀ 2 (by decide) = (r1.1, τ₀, r1.2.2) := by
    rw [stageRun_succ_stream M A x stageTime τ₀ (by decide) hrun1]
    simp only [show (1 : ℕ) < 2 by decide, ↓reduceDIte, hst1_t, hR1', hr0_out]
    exact Prod.ext rfl (Prod.ext hr1_cat rfl)
  have hrun3 : M.stageRun A x catLen stageTime τ₀ 3 le_rfl = ([], τ₀, r1.2.2) := by
    rw [stageRun_succ_stream M A x stageTime τ₀ le_rfl hrun2]
    simp only [Nat.lt_irrefl, ↓reduceDIte, hst2_t]
    have h2 := h2_spec r1.1 τ₀
    rw [h2.2.1, h2.2.2.1, List.append_nil]
  refine ⟨fun j => ?_, by rw [hrun3], by rw [hrun3]; exact hr1_out⟩
  fin_cases j
  · refine validStage_of_prev M A x stageTime τ₀ ⟨0, by decide⟩ hrun0 ?_
    have h0 := h0_spec τ₀
    dsimp only; rw [hst0_t (by decide)]
    refine ⟨by simp, h0.1, h0.2.2.2, fun _ => ?_⟩
    rw [h0.2.1, h0.2.2.1, splitPairBits_nil, hR0' (by decide)]
    exact ⟨by simp, hr0_bd⟩
  · refine validStage_of_prev M A x stageTime τ₀ ⟨1, by decide⟩ hrun1 ?_
    dsimp only; rw [hst1_t (by decide)]
    refine ⟨hr0_u, h1_halt, h1_ws, fun _ => ?_⟩
    rw [hr0_out, hR1' (by decide)]
    exact ⟨hsp1_u, hr1_bd⟩
  · refine validStage_of_prev M A x stageTime τ₀ ⟨2, by decide⟩ hrun2 ?_
    have h2 := h2_spec r1.1 τ₀
    dsimp only; rw [hst2_t (by decide)]
    exact ⟨hr1_u, h2.1, h2.2.2.2, fun hl => absurd hl (Nat.lt_irrefl 2)⟩

end Round1Cases

/-! ### 3. Unified Two-Round Assembly, Unique-SAT Lemma, and `thm:fsat` -/

section MainTheorems

/-- Polynomial upper-bounding every register value and query index in both Round 0 and Round 1. -/
private noncomputable def satBoundPoly (pN : Polynomial ℕ) : Polynomial ℕ :=
  let pm : Polynomial ℕ := Polynomial.X + Polynomial.C 1
  let pw : Polynomial ℕ := Polynomial.C 8 * pm * pm + Polynomial.C 1
  pN * (pw * (Polynomial.C 2 * pm + Polynomial.C 1) + Polynomial.C 2) +
    pN * (Polynomial.C 2 * pw + Polynomial.C 2) +
    Polynomial.C 8 * pm + pw + pN + Polynomial.C 16

private theorem satBoundPoly_ge (pN : Polynomial ℕ) (n : ℕ) :
    pN.eval n * satStride0 n +
    satIsoCount true n + pN.eval n * satStride1 n +
    satWMax n + pN.eval n + satM n + 10 ≤ (satBoundPoly pN).eval n := by
  unfold satBoundPoly; rw [satStride0_eq, satStride1_eq, satIsoCount_eq, satWMax_eq, satM_eq]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    ↓reduceIte]
  nlinarith

/-- Unified two-round `CL^{NP}_{2-round}` assembly proving both Unique-SAT (`modeUnique = true`)
and `FSAT` (`modeUnique = false`). -/
private theorem sat_twoRound_core (modeUnique : Bool) :
    ∃ (pc : Polynomial ℕ) (kWork : ℕ) (State : Type) (_ : Finite State)
      (M : CatalyticNonAdaptiveStreamMachine 2 kWork State) (cs₁ cs₂ cu₁ cu₂ cc₁ cc₂ : ℕ),
      ∀ φ : CNF ℕ, M.ValidOn satOracle (encCNF φ)
        (cc₁ * pc.eval (encCNF φ).length + cc₂)
        (cs₁ * Nat.log2 (encCNF φ).length + cs₂)
        (cu₁ * Nat.log2 (encCNF φ).length + cu₂)
        (fun out =>
          if modeUnique then ∃ ψ : CNF ℕ, UniqueSATSpec φ ψ ∧ out = encCNF ψ
          else ValidSearchOutput encBits (fun y => SAT.verifier (φ, y) = true) out) := by
  obtain ⟨kS, QS, hFinQS, tmS, pS, htmS⟩ := satStage1Out_inPolySpace modeUnique
  let pN : Polynomial ℕ :=
    Polynomial.C (2 * kS) * (Polynomial.C 2 * pS + Polynomial.C 1) + Polynomial.C 1
  let pFree : Polynomial ℕ := pN * satPMaxL
  let pCat : Polynomial ℕ := pFree + pN
  obtain ⟨cW0, hcW0⟩ := exists_cW_poly (satBoundPoly pN)
  let cW : ℕ := cW0 + 1
  have hcW_pos : 1 ≤ cW := Nat.succ_pos cW0
  have hcW_gt : ∀ n, (satBoundPoly pN).eval n < 2 ^ satWBits cW n := fun n =>
    lt_of_lt_of_le (hcW0 n) (Nat.pow_le_pow_right two_pos
      (Nat.mul_le_mul_right _ (Nat.le_succ cW0)))
  obtain ⟨K1, S1, hFinS1, M1, cS1, hM1_byp, hM1_comp⟩ :=
    pspaceInFreeSlice_stageTM tmS pFree pS
  let kMax : ℕ := max 0 (max K1 0)
  let M : CatalyticNonAdaptiveStreamMachine 2 kMax (Unit ⊕ S1 ⊕ Unit) :=
    { stage := stageFrom3 idStageTM M1 idStageTM
      round := fun j =>
        if j.val = 0 then satRound0 pN pCat cW else satRound1 modeUnique pN pCat cW }
  let cu₁ : ℕ := 32 * (cW + 1)
  let cu₂ : ℕ := 64 * (cW + 1) + 4
  let C_inp : ℕ := 2 + cu₁ + cu₂ + 4
  let cs₁ : ℕ := cS1
  let cs₂ : ℕ := cS1 * (Nat.log2 (C_inp + 1) + 3) + kMax
  refine ⟨pCat, kMax, Unit ⊕ S1 ⊕ Unit, inferInstance, M, cs₁, cs₂, cu₁, cu₂, 1, 0, fun φ => ?_⟩
  set x := encCNF φ
  set n := x.length
  set catLen := 1 * pCat.eval n + 0
  have hcatLen_eq : catLen = pCat.eval n := by simp [catLen]
  set N := pN.eval n
  have hN_pos : 1 ≤ N := by dsimp only [N, pN]; simp
  have hN_free : pFree.eval n + 2 * kS * (2 * pS.eval n + 1) ≤ catLen := by
    rw [hcatLen_eq]; dsimp only [pCat, pN]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]; omega
  have hL_le : N * satL n ≤ pFree.eval n := by
    dsimp only [pFree, N]; rw [Polynomial.eval_mul]
    exact Nat.mul_le_mul_left N (satL_le_pMaxL n)
  have hB_all : N * satStride0 n + satIsoCount true n + N * satStride1 n +
      satWMax n + N + satM n + 10 < 2 ^ satWBits cW n :=
    lt_of_le_of_lt (satBoundPoly_ge pN n) (hcW_gt n)
  have hidxB0 : N * satStride0 n < 2 ^ satWBits cW n := by omega
  have hidxB1 : satIsoCount modeUnique n + N * satStride1 n < 2 ^ satWBits cW n := by
    have : satIsoCount modeUnique n ≤ satIsoCount true n := by
      cases modeUnique
      · simp [satIsoCount_eq, satM_eq]; omega
      · exact le_rfl
    omega
  have hwB : satWMax n + N + satM n + 4 < 2 ^ satWBits cW n := by omega
  have huB_size : 32 * (cW + 1) * (Nat.size n + 1) ≤ cu₁ * Nat.log2 n + cu₂ := by
    have := natSize_le_log2_add_one n; dsimp only [cu₁, cu₂]; nlinarith
  have hws_from_u : ∀ u : List Bool, u.length ≤ cu₁ * Nat.log2 n + cu₂ →
      cS1 * (Nat.log2 (encPair encBits encBits (x, u)).length + 1) + kMax ≤
        cs₁ * Nat.log2 n + cs₂ := by
    intro u hu
    have hlog_le : Nat.log2 n ≤ n := Nat.log2_le_self n
    have hlen : (encPair encBits encBits (x, u)).length ≤ C_inp * (n + 1) := by
      rw [length_encPair, encBits_apply, encBits_apply]; dsimp only [C_inp]; nlinarith
    have hlg := (log2_mono_nat hlen).trans (log2_mul_succ_le C_inp n)
    dsimp only [cs₁, cs₂]; nlinarith
  have hbase_eq := satBaseOff_eqs pN pFree n hL_le
  have hst0_spec : ∀ (inp : List Bool) (τ : Fin catLen → Bool),
      ((M.stage ⟨0, by decide⟩).run inp τ 1).tapes.state = none ∧
      ((M.stage ⟨0, by decide⟩).run inp τ 1).tapes.output = [] ∧
      ((M.stage ⟨0, by decide⟩).run inp τ 1).catTape = τ ∧
      (M.stage ⟨0, by decide⟩).workSpace ((M.stage ⟨0, by decide⟩).initCfg inp τ) 1 ≤ kMax := by
    intro inp τ
    have hs := stageFrom3_0_spec idStageTM M1 idStageTM inp τ 1
    obtain ⟨hh, ho, hc, hws⟩ := idStageTM_run inp τ
    exact ⟨hs.1.mpr hh, hs.2.1.trans ho, hs.2.2.1.trans hc,
      hs.2.2.2.trans (by dsimp only [kMax]; omega)⟩
  have hst1_spec : ∀ (inp : List Bool) (τ : Fin catLen → Bool) (t : ℕ),
      (((M.stage ⟨1, by decide⟩).run inp τ t).tapes.state = none ↔
        (M1.run inp τ t).tapes.state = none) ∧
      ((M.stage ⟨1, by decide⟩).run inp τ t).tapes.output = (M1.run inp τ t).tapes.output ∧
      ((M.stage ⟨1, by decide⟩).run inp τ t).catTape = (M1.run inp τ t).catTape ∧
      (M.stage ⟨1, by decide⟩).workSpace ((M.stage ⟨1, by decide⟩).initCfg inp τ) t ≤
        M1.workSpace (M1.initCfg inp τ) t + kMax :=
    fun inp τ t => stageFrom3_1_spec idStageTM M1 idStageTM inp τ t
  have hst2_spec : ∀ (inp : List Bool) (τ : Fin catLen → Bool),
      ((M.stage ⟨2, by decide⟩).run inp τ 1).tapes.state = none ∧
      ((M.stage ⟨2, by decide⟩).run inp τ 1).tapes.output = [] ∧
      ((M.stage ⟨2, by decide⟩).run inp τ 1).catTape = τ ∧
      (M.stage ⟨2, by decide⟩).workSpace ((M.stage ⟨2, by decide⟩).initCfg inp τ) 1 ≤ kMax := by
    intro inp τ
    have hs := stageFrom3_2_spec idStageTM M1 idStageTM inp τ 1
    obtain ⟨hh, ho, hc, hws⟩ := idStageTM_run inp τ
    exact ⟨hs.1.mpr hh, hs.2.1.trans ho, hs.2.2.1.trans hc,
      hs.2.2.2.trans (by dsimp only [kMax]; omega)⟩
  classical
  have hst1_ex : ∀ τ₀ : Fin catLen → Bool,
      let r0 := (satRound0 pN pCat cW).exec satOracle x [] (List.ofFn τ₀) []
      let τ1 := listToTape catLen r0.2.1
      ∃ t1 : ℕ,
        ((M.stage ⟨1, by decide⟩).run (encPair encBits encBits (x, r0.1)) τ1 t1).tapes.state =
          none ∧
        (M.stage ⟨1, by decide⟩).workSpace
          ((M.stage ⟨1, by decide⟩).initCfg (encPair encBits encBits (x, r0.1)) τ1) t1 ≤
          cs₁ * Nat.log2 n + cs₂ ∧
        ((¬ φ.Satisfiable ∧
          ((M.stage ⟨1, by decide⟩).run (encPair encBits encBits (x, r0.1)) τ1 t1).tapes.output =
            frame (pack8 (satWBits cW n) 1 0 0 0 0 0 0 0) ∧
          ((M.stage ⟨1, by decide⟩).run (encPair encBits encBits (x, r0.1)) τ1 t1).catTape = τ₀) ∨
         (φ.Satisfiable ∧
          ∃ (kComp : ℕ) (js : ℕ → ℕ) (wMin : ℕ) (yStar : List Bool),
            kComp < N ∧
            (∀ r < kComp, IsSatThresh (satBaseOff pN pCat n) (satL n) (satB n) φ (List.ofFn τ₀)
              r (js r)) ∧
            IsSatIso (satBaseOff pN pCat n) (satL n) (satB n) φ (List.ofFn τ₀) kComp wMin yStar ∧
            ((M.stage ⟨1, by decide⟩).run (encPair encBits encBits (x, r0.1)) τ1 t1).tapes.output =
              frame (pack8 (satWBits cW n) 2 kComp wMin 0 0 0 0 0) ∧
            List.ofFn
                ((M.stage ⟨1, by decide⟩).run (encPair encBits encBits (x, r0.1)) τ1 t1).catTape
              = satCompPref (satBaseOff pN pCat n) (satL n) (satHLen n) (satB n) (List.ofFn τ₀) js
                  kComp ++
                satRawSuf (satBaseOff pN pCat n) N (satL n) (List.ofFn τ₀) kComp ++
                List.replicate kComp false) ∨
         (φ.Satisfiable ∧
          ∃ (js : ℕ → ℕ) (trail' : List Bool),
            trail'.length = N ∧
            (∀ r < N, IsSatThresh (satBaseOff pN pCat n) (satL n) (satB n) φ (List.ofFn τ₀)
              r (js r)) ∧
            ((M.stage ⟨1, by decide⟩).run (encPair encBits encBits (x, r0.1)) τ1 t1).tapes.output =
              satStage1Out modeUnique x ∧
            List.ofFn
                ((M.stage ⟨1, by decide⟩).run (encPair encBits encBits (x, r0.1)) τ1 t1).catTape
              = satCompPref (satBaseOff pN pCat n) (satL n) (satHLen n) (satB n) (List.ofFn τ₀) js
                  N ++ trail')) := by
    intro τ₀ r0 τ1
    have hcat_τ : pCat.eval n = (List.ofFn τ₀).length := by rw [List.length_ofFn, hcatLen_eq]
    obtain ⟨_, hr0_case⟩ := satRound0_trace pN pFree cW φ (List.ofFn τ₀) hN_pos hcat_τ hL_le hidxB0
    rcases hr0_case with ⟨hnsat, hr0_eq⟩ | ⟨hsat, kComp, js, wMin, yStar, hkC, hjs, hiso, hr0_eq⟩ |
        ⟨hsat, js, hjs, hr0_eq⟩
    · have hr0_1 : r0.1 = false :: frame (pack8 (satWBits cW n) 1 0 0 0 0 0 0 0) :=
        congrArg Prod.fst hr0_eq
      have hτ1_eq : τ1 = τ₀ := by
        dsimp only [τ1]; rw [congrArg (fun p => p.2.1) hr0_eq]; exact listToTape_ofFn τ₀
      obtain ⟨t1, hh, ho, hc, hws⟩ := hM1_byp x (frame (pack8 (satWBits cW n) 1 0 0 0 0 0 0 0))
        catLen τ₀
      have hsp := hst1_spec (encPair encBits encBits (x, r0.1)) τ1 t1
      rw [hr0_1, hτ1_eq] at hsp ⊢
      refine ⟨t1, hsp.1.mpr hh,
        hsp.2.2.2.trans ((Nat.add_le_add_right hws kMax).trans
          (hws_from_u _ ((length_frame_pack8_le cW n _ _ _ _ _ _ _ _).trans huB_size))),
        Or.inl ⟨hnsat, hsp.2.1.trans ho, hsp.2.2.1.trans hc⟩⟩
    · have hr0_1 : r0.1 = false :: frame (pack8 (satWBits cW n) 2 kComp wMin 0 0 0 0 0) :=
        congrArg Prod.fst hr0_eq
      have hr0_τ : r0.2.1 = satCompPref (satBaseOff pN pCat n) (satL n) (satHLen n) (satB n)
          (List.ofFn τ₀) js kComp ++
          satRawSuf (satBaseOff pN pCat n) N (satL n) (List.ofFn τ₀) kComp ++
          List.replicate kComp false := congrArg (fun p => p.2.1) hr0_eq
      have hr0_len : r0.2.1.length = catLen := by
        have hlen := (satRound0 pN pCat cW).processAnswers_tape_length x [] (List.ofFn τ₀) []
          (((satRound0 pN pCat cW).qGen ((x, []), List.ofFn τ₀)).map
            fun q => decide (q ∈ satOracle))
        simpa [r0, NonAdaptiveStreamRound.exec_eq] using hlen
      obtain ⟨t1, hh, ho, hc, hws⟩ :=
        hM1_byp x (frame (pack8 (satWBits cW n) 2 kComp wMin 0 0 0 0 0)) catLen τ1
      have hsp := hst1_spec (encPair encBits encBits (x, r0.1)) τ1 t1
      rw [hr0_1] at hsp ⊢
      refine ⟨t1, hsp.1.mpr hh,
        hsp.2.2.2.trans ((Nat.add_le_add_right hws kMax).trans
          (hws_from_u _ ((length_frame_pack8_le cW n _ _ _ _ _ _ _ _).trans huB_size))),
        Or.inr (Or.inl ⟨hsat, kComp, js, wMin, yStar, hkC, hjs, hiso, hsp.2.1.trans ho, ?_⟩)⟩
      rw [hsp.2.2.1, hc]; dsimp only [τ1]; rw [ofFn_listToTape hr0_len, hr0_τ]
    · have hr0_1 : r0.1 = [true] := congrArg Prod.fst hr0_eq
      have hr0_τ : r0.2.1 = satCompPref (satBaseOff pN pCat n) (satL n) (satHLen n) (satB n)
          (List.ofFn τ₀) js N ++ List.replicate N false := congrArg (fun p => p.2.1) hr0_eq
      have hr0_len : r0.2.1.length = catLen := by
        have hlen := (satRound0 pN pCat cW).processAnswers_tape_length x [] (List.ofFn τ₀) []
          (((satRound0 pN pCat cW).qGen ((x, []), List.ofFn τ₀)).map
            fun q => decide (q ∈ satOracle))
        simpa [r0, NonAdaptiveStreamRound.exec_eq] using hlen
      obtain ⟨tTM, hcompTM⟩ := htmS x
      obtain ⟨t1, hh, ho, hpref_eq, hws⟩ := hM1_comp x [] (satStage1Out modeUnique x) tTM catLen τ1
        hcompTM hN_free
      have hsp := hst1_spec (encPair encBits encBits (x, [true])) τ1 t1
      set τOut := ((M.stage ⟨1, by decide⟩).run (encPair encBits encBits (x, [true])) τ1 t1).catTape
      have hcp_len : (satCompPref (satBaseOff pN pCat n) (satL n) (satHLen n) (satB n)
          (List.ofFn τ₀) js N).length = pFree.eval n := by
        rw [length_satCompPref (base := satBaseOff pN pCat n) (L := satL n) (hLen := satHLen n)
          (B := satB n) (τ₀ := List.ofFn τ₀) (js := js) N rfl (by have := satL_ge_two n; omega)
          (by rw [List.length_ofFn, hcatLen_eq]; exact hbase_eq.1.le)
          (fun r hr => Nat.mul_le_mul_right (satB n) (hjs r hr).1)]
        exact hbase_eq.2
      have hof_eq : List.ofFn τOut =
          satCompPref (satBaseOff pN pCat n) (satL n) (satHLen n) (satB n) (List.ofFn τ₀) js N ++
            (List.ofFn τOut).drop (pFree.eval n) := by
        conv_lhs => rw [← List.take_append_drop (pFree.eval n) (List.ofFn τOut)]
        congr 1
        refine List.ext_getElem (by rw [List.length_take, List.length_ofFn, hcp_len]; omega)
          fun idx h1 h2 => ?_
        have hidx_f : idx < pFree.eval n := by omega
        have hidx_c : idx < catLen := by omega
        rw [List.getElem_take, List.getElem_ofFn]
        have h1' : τOut ⟨idx, hidx_c⟩ = τ1 ⟨idx, hidx_c⟩ := by
          rw [hsp.2.2.1]; exact hpref_eq ⟨idx, hidx_c⟩ hidx_f
        rw [h1']
        have h2' : τ1 ⟨idx, hidx_c⟩ = (List.ofFn τ1)[idx]'(by simp [hidx_c]) := by simp
        rw [h2']
        have hof1 : List.ofFn τ1 = satCompPref (satBaseOff pN pCat n) (satL n) (satHLen n) (satB n)
            (List.ofFn τ₀) js N ++ List.replicate N false := by
          dsimp only [τ1]; rw [ofFn_listToTape hr0_len, hr0_τ]
        simp_rw [hof1]
        rw [List.getElem_append_left h2]
      rw [hr0_1]
      refine ⟨t1, hsp.1.mpr hh,
        hsp.2.2.2.trans ((Nat.add_le_add_right hws kMax).trans
          (hws_from_u _ (by simp only [List.length_singleton]; dsimp only [cu₂]; omega))),
        Or.inr (Or.inr ⟨hsat, js, (List.ofFn τOut).drop (pFree.eval n), ?_, hjs,
          hsp.2.1.trans ho, hof_eq⟩)⟩
      rw [List.length_drop, List.length_ofFn, hcatLen_eq]
      dsimp only [pCat, N]; simp
  refine twoRoundStream_validOn M satOracle (encCNF φ) _
    (satRound0 pN (pFree + pN) cW) (satRound1 modeUnique pN (pFree + pN) cW) rfl rfl
    (fun τ => by
      have h0 := hst0_spec (encPair encBits encBits (x, [])) τ
      exact ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.trans (by dsimp only [cs₂]; omega)⟩)
    (fun u τ => by
      have h2 := hst2_spec (encPair encBits encBits (x, u)) τ
      exact ⟨h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.trans (by dsimp only [cs₂]; omega)⟩)
    (fun τ₀ => ?_)
  have hcat_τ : pCat.eval n = (List.ofFn τ₀).length := by rw [List.length_ofFn, hcatLen_eq]
  have hr0_trace := satRound0_trace pN pFree cW φ (List.ofFn τ₀) hN_pos hcat_τ hL_le hidxB0
  set r0 := (satRound0 pN (pFree + pN) cW).exec satOracle (encCNF φ) [] (List.ofFn τ₀) []
  have hr0_out : r0.2.2 = [] := by
    rcases hr0_trace.2 with ⟨_, heq⟩ | ⟨_, _, _, _, _, _, _, _, heq⟩ | ⟨_, _, _, heq⟩ <;>
      exact congrArg (fun p => p.2.2) heq
  have hr0_u_le : r0.1.length ≤ cu₁ * Nat.log2 n + cu₂ := by
    rcases hr0_trace.2 with ⟨_, heq⟩ | ⟨_, _, _, _, _, _, _, _, heq⟩ | ⟨_, _, _, heq⟩
    · rw [congrArg Prod.fst heq]; exact (length_frame_pack8_le cW n _ _ _ _ _ _ _ _).trans huB_size
    · rw [congrArg Prod.fst heq]; exact (length_frame_pack8_le cW n _ _ _ _ _ _ _ _).trans huB_size
    · rw [congrArg Prod.fst heq]; simp only [List.length_singleton]; dsimp only [cu₂]; omega
  obtain ⟨t1, h1_halt, h1_ws, h1_cases⟩ := hst1_ex τ₀
  have hr1_all := satR1_dispatch modeUnique pN pFree cW φ τ₀
    ((M.stage ⟨1, by decide⟩).run (encPair encBits encBits (x, r0.1))
      (listToTape catLen r0.2.1) t1).tapes.output
    ((M.stage ⟨1, by decide⟩).run (encPair encBits encBits (x, r0.1))
      (listToTape catLen r0.2.1) t1).catTape
    hcW_pos (by dsimp only [cu₂]; omega) hcatLen_eq hL_le hidxB1 hwB huB_size h1_cases
  exact ⟨fun i hi => (hr0_trace.1 i hi).trans huB_size, hr0_u_le, hr0_out, t1,
    h1_halt, h1_ws, hr1_all.1, hr1_all.2.1, hr1_all.2.2.1, hr1_all.2.2.2.1, hr1_all.2.2.2.2⟩

/-- **Unique-SAT Lemma (`oracle.tex:248-254`)**:
There is a streaming `CL^{NP}_{2-round}` algorithm that takes a Boolean CNF formula `φ` and
outputs an extension `ψ = φ ++ φ'` which has a unique satisfying assignment on its variables when
`φ` is satisfiable and is unsatisfiable when `φ` is unsatisfiable. -/
theorem uniqueSAT_reduction_mem_CLNonAdaptiveRoundsNP_two :
    CLNonAdaptiveRoundsStreamRelationNP 2 UniqueSATSpec encCNF encCNF := by
  refine ⟨satOracle, satOracle_mem_NP, ?_⟩
  obtain ⟨pc, kW, S, hF, M, cs1, cs2, cu1, cu2, cc1, cc2, hval⟩ := sat_twoRound_core true
  exact ⟨pc, kW, S, hF, M, cs1, cs2, cu1, cu2, cc1, cc2, fun φ => by simpa using hval φ⟩

/-- **Theorem `thm:fsat` (`oracle.tex:266-275`)**:
`FSAT ∈ CL^{NP}_{2-round}` — finding a satisfying assignment of a CNF formula (or reporting
`none` when unsatisfiable) is computable in streaming two-round non-adaptive oracle catalytic
logspace with an `NP` oracle. -/
theorem searchSAT_mem_CLNonAdaptiveRoundsNP_two :
    CLNonAdaptiveRoundsStreamSearchNP 2
      (fun (φ : CNF ℕ) (y : List Bool) => SAT.verifier (φ, y) = true) encCNF encBits := by
  refine ⟨satOracle, satOracle_mem_NP, ?_⟩
  obtain ⟨pc, kW, S, hF, M, cs1, cs2, cu1, cu2, cc1, cc2, hval⟩ := sat_twoRound_core false
  exact ⟨pc, kW, S, hF, M, cs1, cs2, cu1, cu2, cc1, cc2, fun φ => by simpa using hval φ⟩

end MainTheorems

end Papers.arxiv_2512_09374
