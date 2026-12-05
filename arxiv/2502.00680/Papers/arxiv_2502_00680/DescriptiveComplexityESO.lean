module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Klaus Meer, Adrian Wurm, "Some structural
   complexity results for $\exists\mathbb R$", arXiv:2502.00680,
   https://arxiv.org/abs/2502.00680, DOI: https://doi.org/10.1007/978-3-031-95908-0_22. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2502_00680.DescriptiveComplexityESOSimSound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Theorem 3: Descriptive Complexity Characterization `∃ℝ = ESO^0`

This module completes the reverse inclusion `ExistsR ⊆ DiscreteESO0` by proving completeness of
the `ESO^0` BSS-simulation formula (`simMatrix_complete`), combines it with
`DiscreteESO0_subset_ExistsR` to establish **Theorem 3** (`satz:dkt-fuer-exr`) of Meer and Wurm
(`arXiv:2502.00680`), and deduces closure of `∃ℝ` under intersection and the pair-of-structures
formulation `theorem3_structures`.

## Main results

* `Papers.arxiv_2502_00680.ExistsR_subset_DiscreteESO0`: every language in `∃ℝ` is definable on
  discrete `ℝ`-structures by an `ESO^0` sentence.
* `Papers.arxiv_2502_00680.ExistsR_eq_DiscreteESO0`: **Theorem 3** (`∃ℝ = ESO^0` on discrete
  `ℝ`-structures).
* `Papers.arxiv_2502_00680.inter_mem_ExistsR`: closure of `∃ℝ` under finite intersection.
* `Papers.arxiv_2502_00680.theorem3_structures`: pair-of-structures formulation of Theorem 3.
-/

public section

namespace Papers.arxiv_2502_00680

private theorem simMatrix_complete {M : RationalBSSMachine} (hfree : M.IsOracleFree)
    {p : Polynomial ℕ} {m : ℕ} (hm : 2 ≤ m) {w : List Bool} (hw : 2 ≤ w.length) :
    (∃ z : List ℝ, M.toReal.AcceptsIn ∅ (bitsToReals w) z (p.eval w.length)) →
      (wrapSimESO0 m M.numRegs (simMatrix M p m)).eval (DiscreteRStructure w) := by
  have hn : 0 < w.length := by omega
  have h1w : 1 ≤ w.length := by omega
  have hm1 : 1 ≤ m := by omega
  have hcast : ∀ {a b : ℕ} (hab : a = b) (f : Fin m → Fin a),
      tupleVal (fun i => Fin.cast hab (f i)) = tupleVal f := by
    intro a b hab f; subst hab; rfl
  rw [eval_wrapSimESO0]
  rintro ⟨z, hAcc⟩
  let Idx : (Fin m → Fin w.length) → ℝ := fun u => (tupleVal u : ℝ)
  let PC : (Fin m → Fin w.length) → ℝ :=
    fun t => (stateCode M.code.length (M.toReal.run ∅ (bitsToReals w) z (tupleVal t)) : ℝ)
  let Head : (Fin m → Fin w.length) → ℝ :=
    fun t => ((M.toReal.run ∅ (bitsToReals w) z (tupleVal t)).head : ℝ)
  let Wit : (Fin m → Fin w.length) → ℝ :=
    fun h => (BSSConfig.init (bitsToReals w) z).wit (tupleVal h)
  let Tape : (Fin (2 * m) → Fin w.length) → ℝ := fun th =>
    let t : Fin m → Fin w.length := fun i => th ⟨i.val, by have := i.isLt; omega⟩
    let h : Fin m → Fin w.length := fun i => th ⟨m + i.val, by have := i.isLt; omega⟩
    (M.toReal.run ∅ (bitsToReals w) z (tupleVal t)).tape (tupleVal h)
  let Regs : Fin M.numRegs → (Fin m → Fin w.length) → ℝ :=
    fun r t => (M.toReal.run ∅ (bitsToReals w) z (tupleVal t)).regs r.val
  refine ⟨Idx, PC, Head, Wit, Tape, Regs, ?_⟩
  have hOrd := hasStdOrder_simStruct w Idx PC Head Wit Tape Regs
  have hsz := simStruct_size w Idx PC Head Wit Tape Regs
  have helim : (Fin.elim0 : Fin 0 → Fin (simStruct w Idx PC Head Wit Tape Regs).size) =
      fun i => Fin.cast hsz.symm (Fin.elim0 i) := funext fun i => Fin.elim0 i
  have happ : ∀ {d₁ d₂ : ℕ} (f : Fin d₁ → Fin w.length)
      (g : Fin d₂ → Fin (simStruct w Idx PC Head Wit Tape Regs).size),
      Fin.append (fun i => Fin.cast hsz.symm (f i)) g =
        fun i => Fin.cast hsz.symm (Fin.append f (fun j => Fin.cast hsz (g j)) i) := by
    intro d₁ d₂ f g
    funext i
    refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
    · simp only [Fin.append_left]
    · simp only [Fin.append_right, Fin.cast_cast, Fin.cast_refl, id_eq]
  have hTapePair : ∀ (t h : Fin m → Fin w.length),
      Tape (fun i => if hi : i.val < m then t ⟨i.val, hi⟩
        else h ⟨i.val - m, by have := i.isLt; omega⟩) =
        (M.toReal.run ∅ (bitsToReals w) z (tupleVal t)).tape (tupleVal h) := by
    intro t h
    have h1 : (fun i : Fin m => if hi : i.val < m then t ⟨i.val, hi⟩
        else h ⟨i.val - m, by have := i.isLt; omega⟩) = t := by
      funext i; simp [i.isLt]
    have h2 : (fun i : Fin m => if hi : m + i.val < m then t ⟨m + i.val, hi⟩
        else h ⟨m + i.val - m, by have := i.isLt; omega⟩) = h := by
      funext i
      have hnot : ¬ (m + i.val < m) := by omega
      simp [hnot]
    dsimp only [Tape]
    rw [h1, h2]
  rw [eval_simMatrix_iff]
  refine ⟨(eval_phiIdx_iff hn).mpr fun _ => rfl, ?_, ?_, ?_⟩
  · -- `phiInit`
    rw [eval_phiInit_iff]; dsimp only
    intro tD
    let t : Fin m → Fin w.length := fun i => Fin.cast hsz (tD i)
    have happ0 : Fin.append (Fin.elim0 : Fin 0 → Fin (simStruct w Idx PC Head Wit Tape Regs).size)
        tD = fun i => Fin.cast hsz.symm (Fin.append Fin.elim0 t i) := by
      rw [helim, happ]
    rw [happ0]; simp only [evalFO0_foTupleIsMin hOrd]
    intro htmin
    have htv0 : tupleVal t = 0 := by
      have : (fun i => FO0IdxTerm.eval (simStruct w Idx PC Head Wit Tape Regs)
          (fun j => Fin.cast hsz.symm (Fin.append Fin.elim0 t j))
          (tupleTerms (tupleBlock 0 m (by omega)) i)) = fun i => Fin.cast hsz.symm (t i) := by
        funext i; simp
      rw [this, hcast] at htmin; exact htmin
    have htEq : (fun i => Fin.append Fin.elim0 t (tupleBlock 0 m (by omega) i)) = t := by
      funext i; simp
    refine ⟨by rw [eval_tPC, htEq]; simp only [PC, htv0, BSSMachine.run_zero,
            stateCode_of_halted_none (BSSConfig.init_halted _ _), BSSConfig.init_pc,
            Nat.zero_min, Nat.cast_zero],
      by rw [eval_tHead, htEq]; simp only [Head, htv0, BSSMachine.run_zero, BSSConfig.init_head,
            Nat.cast_zero],
      by intro r; rw [eval_tReg, htEq]; simp only [Regs, htv0, BSSMachine.run_zero,
            BSSConfig.init_regs],
      ?_, ?_, ?_⟩
    · intro hD uD
      let h : Fin m → Fin w.length := fun i => Fin.cast hsz (hD i)
      let u : Fin m → Fin w.length := fun i => Fin.cast hsz (uD i)
      let ρ3 := Fin.append (Fin.append (Fin.append Fin.elim0 t) h) u
      have happ3 : Fin.append (Fin.append (fun j => Fin.cast hsz.symm
            (Fin.append Fin.elim0 t j)) hD) uD = fun i => Fin.cast hsz.symm (ρ3 i) := by
        rw [happ, happ]
      have hvt : (fun i => ρ3 (tupleBlock 0 m (by omega) i)) = t := by
        funext i; dsimp only [ρ3]
        have hix : tupleBlock (d := 0 + m + m + m) 0 m (by omega) i =
            Fin.castAdd m (Fin.castAdd m (Fin.natAdd 0 i)) := by ext; simp
        rw [hix, Fin.append_left, Fin.append_left, Fin.append_right]
      have hvh : (fun i => ρ3 (tupleBlock m m (by omega) i)) = h := by
        funext i; dsimp only [ρ3]
        have hix : tupleBlock (d := 0 + m + m + m) m m (by omega) i =
            Fin.castAdd m (Fin.natAdd (0 + m) i) := by ext; simp
        rw [hix, Fin.append_left, Fin.append_right]
      have hvu : (fun i => ρ3 (tupleBlock (2 * m) m (by omega) i)) = u := by
        funext i; dsimp only [ρ3]
        have hix : tupleBlock (d := 0 + m + m + m) (2 * m) m (by omega) i =
            Fin.natAdd (0 + m + m) i := by ext; simp; omega
        rw [hix, Fin.append_right]
      rw [happ3]
      simp only [eval_foIsLastDigit hm1 hn, eval_tTape, eval_tIdx]
      rintro ⟨hhmin, hulast⟩
      have hh0 : tupleVal h = 0 := by
        have : (fun i => FO0IdxTerm.eval (simStruct w Idx PC Head Wit Tape Regs)
            (fun j => Fin.cast hsz.symm (ρ3 j))
            (tupleTerms (tupleBlock m m (by omega)) i)) = fun i => Fin.cast hsz.symm (h i) := by
          funext i; simp only [tupleTerms_apply, FO0IdxTerm.eval_var]
          congr 1; exact congrFun hvh i
        rw [this, hcast] at hhmin; exact hhmin
      rw [hvu] at hulast ⊢
      have htpEq : (fun i : Fin (2 * m) =>
          if hi : i.val < m then ρ3 (tupleBlock 0 m (by omega) ⟨i.val, hi⟩)
          else ρ3 (tupleBlock m m (by omega) ⟨i.val - m, by have := i.isLt; omega⟩)) =
          (fun i => if hi : i.val < m then t ⟨i.val, hi⟩
            else h ⟨i.val - m, by have := i.isLt; omega⟩) := by
        funext i; split_ifs with hi
        · exact congrFun hvt ⟨i.val, hi⟩
        · exact congrFun hvh ⟨i.val - m, by have := i.isLt; omega⟩
      rw [htpEq, hTapePair, htv0, hh0, BSSMachine.run_zero, BSSConfig.init_tape_zero,
        length_bitsToReals]
      simp only [Idx, hulast, Nat.cast_sub h1w, Nat.cast_one]
      ring
    · intro aD uD hD
      let a : Fin w.length := Fin.cast hsz aD
      let u : Fin m → Fin w.length := fun i => Fin.cast hsz (uD i)
      let h : Fin m → Fin w.length := fun i => Fin.cast hsz (hD i)
      let ρI := Fin.append (Fin.append (Fin.snoc (Fin.append Fin.elim0 t) a) u) h
      have happI : Fin.append (Fin.append (Fin.snoc
            (fun j => Fin.cast hsz.symm (Fin.append Fin.elim0 t j)) aD) uD) hD =
          fun i => Fin.cast hsz.symm (ρI i) := by
        have hsn : Fin.snoc (fun j => Fin.cast hsz.symm (Fin.append Fin.elim0 t j)) aD =
            fun j => Fin.cast hsz.symm
              (Fin.snoc (α := fun _ => Fin w.length) (Fin.append Fin.elim0 t) a j) := by
          funext j; refine Fin.lastCases ?_ (fun j' => ?_) j <;> simp [a]
        rw [hsn, happ, happ]
      have hvt : (fun i => ρI (tupleBlock 0 m (by omega) i)) = t := by
        funext i; dsimp only [ρI]
        have hix : tupleBlock (d := 0 + m + 1 + m + m) 0 m (by omega) i =
            Fin.castAdd m (Fin.castAdd m (Fin.castSucc (Fin.natAdd 0 i))) := by
          ext; simp
        rw [hix, Fin.append_left, Fin.append_left, Fin.snoc_castSucc, Fin.append_right]
      have hva : ρI ⟨m, by omega⟩ = a := by
        dsimp only [ρI]
        have hix : (⟨m, by omega⟩ : Fin (0 + m + 1 + m + m)) =
            Fin.castAdd m (Fin.castAdd m (Fin.last (0 + m))) := by ext; simp
        rw [hix, Fin.append_left, Fin.append_left, Fin.snoc_last]
      have hvu : (fun i => ρI (tupleBlock (m + 1) m (by omega) i)) = u := by
        funext i; dsimp only [ρI]
        have hix : tupleBlock (d := 0 + m + 1 + m + m) (m + 1) m (by omega) i =
            Fin.castAdd m (Fin.natAdd (0 + m + 1) i) := by ext; simp
        rw [hix, Fin.append_left, Fin.append_right]
      have hvh : (fun i => ρI (tupleBlock (m + 1 + m) m (by omega) i)) = h := by
        funext i; dsimp only [ρI]
        have hix : tupleBlock (d := 0 + m + 1 + m + m) (m + 1 + m) m (by omega) i =
            Fin.natAdd (0 + m + 1 + m) i := by ext; simp
        rw [hix, Fin.append_right]
      rw [happI]
      simp only [eval_foIsSingleDigit hm1 hn, evalFO0_foTupleSucc hOrd]
      rintro ⟨huDig, hsucc⟩
      rw [hvu, hva] at huDig
      have hhEq : tupleVal h = a.val + 1 := by
        have h1' : (fun i => FO0IdxTerm.eval (simStruct w Idx PC Head Wit Tape Regs)
            (fun j => Fin.cast hsz.symm (ρI j))
            (tupleTerms (tupleBlock (m + 1) m (by omega)) i)) =
            fun i => Fin.cast hsz.symm (u i) := by
          funext i; simp only [tupleTerms_apply, FO0IdxTerm.eval_var]
          congr 1; exact congrFun hvu i
        have h2' : (fun i => FO0IdxTerm.eval (simStruct w Idx PC Head Wit Tape Regs)
            (fun j => Fin.cast hsz.symm (ρI j))
            (tupleTerms (tupleBlock (m + 1 + m) m (by omega)) i)) =
            fun i => Fin.cast hsz.symm (h i) := by
          funext i; simp only [tupleTerms_apply, FO0IdxTerm.eval_var]
          congr 1; exact congrFun hvh i
        rw [h1', h2', hcast hsz.symm h, hcast hsz.symm u, huDig] at hsucc; exact hsucc
      simp only [eval_tTape, simStruct_rel0, Fin.val_cast, hva]
      have htpEq : (fun i : Fin (2 * m) =>
          if hi : i.val < m then ρI (tupleBlock 0 m (by omega) ⟨i.val, hi⟩)
          else ρI (tupleBlock (m + 1 + m) m (by omega)
            ⟨i.val - m, by have := i.isLt; omega⟩)) =
          (fun i => if hi : i.val < m then t ⟨i.val, hi⟩
            else h ⟨i.val - m, by have := i.isLt; omega⟩) := by
        funext i; split_ifs with hi
        · exact congrFun hvt ⟨i.val, hi⟩
        · exact congrFun hvh ⟨i.val - m, by have := i.isLt; omega⟩
      have hlt : a.val < (bitsToReals w).length := by rw [length_bitsToReals]; exact a.isLt
      rw [htpEq, hTapePair, htv0, hhEq, BSSMachine.run_zero,
        BSSConfig.init_tape_succ_lt _ _ hlt, bitsToReals_getElem w hlt]
      cases hbit : w[a.val]'a.isLt <;> simp
    · intro hD uD
      let h : Fin m → Fin w.length := fun i => Fin.cast hsz (hD i)
      let u : Fin m → Fin w.length := fun i => Fin.cast hsz (uD i)
      let ρ3 := Fin.append (Fin.append (Fin.append Fin.elim0 t) h) u
      have happ3 : Fin.append (Fin.append (fun j => Fin.cast hsz.symm
            (Fin.append Fin.elim0 t j)) hD) uD = fun i => Fin.cast hsz.symm (ρ3 i) := by
        rw [happ, happ]
      have hvt : (fun i => ρ3 (tupleBlock 0 m (by omega) i)) = t := by
        funext i; dsimp only [ρ3]
        have hix : tupleBlock (d := 0 + m + m + m) 0 m (by omega) i =
            Fin.castAdd m (Fin.castAdd m (Fin.natAdd 0 i)) := by ext; simp
        rw [hix, Fin.append_left, Fin.append_left, Fin.append_right]
      have hvh : (fun i => ρ3 (tupleBlock m m (by omega) i)) = h := by
        funext i; dsimp only [ρ3]
        have hix : tupleBlock (d := 0 + m + m + m) m m (by omega) i =
            Fin.castAdd m (Fin.natAdd (0 + m) i) := by ext; simp
        rw [hix, Fin.append_left, Fin.append_right]
      have hvu : (fun i => ρ3 (tupleBlock (2 * m) m (by omega) i)) = u := by
        funext i; dsimp only [ρ3]
        have hix : tupleBlock (d := 0 + m + m + m) (2 * m) m (by omega) i =
            Fin.natAdd (0 + m + m) i := by ext; simp; omega
        rw [hix, Fin.append_right]
      rw [happ3]
      simp only [eval_foIsLastDigit hm1 hn, eval_tIdx, eval_tTape]
      rintro ⟨hulast, hgt⟩
      rw [hvu] at hulast hgt
      rw [hvh] at hgt
      simp only [Idx, hulast, Nat.cast_sub h1w, Nat.cast_one] at hgt
      have hgtNat : w.length < tupleVal h := by
        have : (w.length : ℝ) < (tupleVal h : ℝ) := by linarith
        exact_mod_cast this
      have htpEq : (fun i : Fin (2 * m) =>
          if hi : i.val < m then ρ3 (tupleBlock 0 m (by omega) ⟨i.val, hi⟩)
          else ρ3 (tupleBlock m m (by omega) ⟨i.val - m, by have := i.isLt; omega⟩)) =
          (fun i => if hi : i.val < m then t ⟨i.val, hi⟩
            else h ⟨i.val - m, by have := i.isLt; omega⟩) := by
        funext i; split_ifs with hi
        · exact congrFun hvt ⟨i.val, hi⟩
        · exact congrFun hvh ⟨i.val - m, by have := i.isLt; omega⟩
      rw [htpEq, hTapePair, htv0, BSSMachine.run_zero,
        BSSConfig.init_tape_of_gt _ _ (by rw [length_bitsToReals]; exact hgtNat)]
  · -- `phiStep`
    rw [eval_phiStep_iff]; dsimp only
    intro tD t'D
    let t : Fin m → Fin w.length := fun i => Fin.cast hsz (tD i)
    let t' : Fin m → Fin w.length := fun i => Fin.cast hsz (t'D i)
    let ρ2 := Fin.append (Fin.append Fin.elim0 t) t'
    have happ2 : Fin.append (Fin.append
          (Fin.elim0 : Fin 0 → Fin (simStruct w Idx PC Head Wit Tape Regs).size) tD) t'D =
        fun i => Fin.cast hsz.symm (ρ2 i) := by
      rw [helim, happ, happ]
    have hvt : (fun i => ρ2 (tupleBlock 0 m (by omega) i)) = t := by
      funext i; dsimp only [ρ2]
      have hix : tupleBlock (d := 0 + m + m) 0 m (by omega) i =
          Fin.castAdd m (Fin.natAdd 0 i) := by ext; simp
      rw [hix, Fin.append_left, Fin.append_right]
    have hvt' : (fun i => ρ2 (tupleBlock m m (by omega) i)) = t' := by
      funext i; dsimp only [ρ2]
      have hix : tupleBlock (d := 0 + m + m) m m (by omega) i =
          Fin.natAdd (0 + m) i := by ext; simp
      rw [hix, Fin.append_right]
    rw [happ2]; simp only [evalFO0_foTupleSucc hOrd]
    intro hsucc
    have ht'Eq : tupleVal t' = tupleVal t + 1 := by
      have h1' : (fun i => FO0IdxTerm.eval (simStruct w Idx PC Head Wit Tape Regs)
          (fun j => Fin.cast hsz.symm (ρ2 j))
          (tupleTerms (tupleBlock 0 m (by omega)) i)) = fun i => Fin.cast hsz.symm (t i) := by
        funext i; simp only [tupleTerms_apply, FO0IdxTerm.eval_var]; congr 1; exact congrFun hvt i
      have h2' : (fun i => FO0IdxTerm.eval (simStruct w Idx PC Head Wit Tape Regs)
          (fun j => Fin.cast hsz.symm (ρ2 j))
          (tupleTerms (tupleBlock m m (by omega)) i)) = fun i => Fin.cast hsz.symm (t' i) := by
        funext i; simp only [tupleTerms_apply, FO0IdxTerm.eval_var]; congr 1; exact congrFun hvt' i
      rw [h1', h2', hcast hsz.symm t', hcast hsz.symm t] at hsucc; exact hsucc
    let cfg := M.toReal.run ∅ (bitsToReals w) z (tupleVal t)
    have hcfg : M.toReal.run ∅ (bitsToReals w) z (tupleVal t) = cfg := rfl
    have hNextCfg : M.toReal.run ∅ (bitsToReals w) z (tupleVal t') = M.toReal.step ∅ cfg := by
      rw [ht'Eq, BSSMachine.run_succ]
    have mkKeepTp : (M.toReal.step ∅ cfg).tape = cfg.tape →
        (tapeUnchanged m M.numRegs (tupleBlock 0 m (by omega)) (tupleBlock m m (by omega))).eval
          (simStruct w Idx PC Head Wit Tape Regs) (fun j => Fin.cast hsz.symm (ρ2 j)) := by
      intro htp
      rw [eval_tapeUnchanged_iff]; intro hD
      let h : Fin m → Fin w.length := fun i => Fin.cast hsz (hD i)
      have happ3 : Fin.append (fun j => Fin.cast hsz.symm (ρ2 j)) hD =
          fun j => Fin.cast hsz.symm (Fin.append ρ2 h j) := happ ρ2 hD
      rw [happ3, eval_tTape, eval_tTape]
      have hvh : (fun i => Fin.append ρ2 h (tupleBlock (0 + m + m) m le_rfl i)) = h := by
        funext i
        have hix : tupleBlock (d := 0 + m + m + m) (0 + m + m) m le_rfl i =
            Fin.natAdd (0 + m + m) i := by ext; simp
        rw [hix, Fin.append_right]
      have hvtL : (fun i => Fin.append ρ2 h
          (Fin.castAdd m (tupleBlock 0 m (by omega) i))) = t := by
        funext i; rw [Fin.append_left]; exact congrFun hvt i
      have hvt'L : (fun i => Fin.append ρ2 h
          (Fin.castAdd m (tupleBlock m m (by omega) i))) = t' := by
        funext i; rw [Fin.append_left]; exact congrFun hvt' i
      have htp1 : (fun i : Fin (2 * m) =>
          if hi : i.val < m then
            Fin.append ρ2 h (Fin.castAdd m (tupleBlock m m (by omega) ⟨i.val, hi⟩))
          else Fin.append ρ2 h (tupleBlock (0 + m + m) m le_rfl
            ⟨i.val - m, by have := i.isLt; omega⟩)) =
          (fun i => if hi : i.val < m then t' ⟨i.val, hi⟩
            else h ⟨i.val - m, by have := i.isLt; omega⟩) := by
        funext i; split_ifs with hi
        · exact congrFun hvt'L ⟨i.val, hi⟩
        · exact congrFun hvh ⟨i.val - m, by have := i.isLt; omega⟩
      have htp0 : (fun i : Fin (2 * m) =>
          if hi : i.val < m then
            Fin.append ρ2 h (Fin.castAdd m (tupleBlock 0 m (by omega) ⟨i.val, hi⟩))
          else Fin.append ρ2 h (tupleBlock (0 + m + m) m le_rfl
            ⟨i.val - m, by have := i.isLt; omega⟩)) =
          (fun i => if hi : i.val < m then t ⟨i.val, hi⟩
            else h ⟨i.val - m, by have := i.isLt; omega⟩) := by
        funext i; split_ifs with hi
        · exact congrFun hvtL ⟨i.val, hi⟩
        · exact congrFun hvh ⟨i.val - m, by have := i.isLt; omega⟩
      rw [htp1, htp0, hTapePair, hTapePair, hNextCfg, htp]
    have mkKeepRg : (M.toReal.step ∅ cfg).regs = cfg.regs →
        (regsUnchanged m M.numRegs (tupleBlock 0 m (by omega)) (tupleBlock m m (by omega))).eval
          (simStruct w Idx PC Head Wit Tape Regs) (fun j => Fin.cast hsz.symm (ρ2 j)) := by
      intro hrg
      rw [eval_regsUnchanged_iff]
      intro r
      simp only [eval_tReg, hvt, hvt', Regs, hNextCfg, hrg, hcfg]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [eval_tPC, hvt, PC]
      intro hCeq
      have hsc : stateCode M.code.length cfg = M.code.length := by exact_mod_cast hCeq
      have hHalt : cfg.halted = none := by
        cases hh : cfg.halted with
        | none => rfl
        | some b => cases b with
          | true => rw [stateCode_of_halted_true hh] at hsc; omega
          | false => rw [stateCode_of_halted_false hh] at hsc; omega
      have hGe : M.code.length ≤ cfg.pc := by
        rw [stateCode_of_halted_none hHalt, min_eq_right_iff] at hsc; exact hsc
      have hNone : M.toReal.code[cfg.pc]? = none :=
        List.getElem?_eq_none (by rw [BSSMachine.toReal_code_length]; exact hGe)
      have hStepEq : M.toReal.step ∅ cfg = { cfg with halted := some false } :=
        BSSMachine.step_of_none hHalt hNone
      refine ⟨by
          rw [hvt']; simp only [hNextCfg, hStepEq]
          rw [stateCode_of_halted_false rfl]; push_cast; rfl,
        by rw [eval_tHead, eval_tHead, hvt, hvt']; simp only [Head, hNextCfg, hStepEq, hcfg],
        mkKeepRg (by rw [hStepEq]), mkKeepTp (by rw [hStepEq])⟩
    · simp only [eval_tPC, hvt, PC]
      intro hCeq
      have hsc : stateCode M.code.length cfg = M.code.length + 1 := by
        have : (stateCode M.code.length cfg : ℝ) = ((M.code.length + 1 : ℕ) : ℝ) := by
          push_cast; exact hCeq
        exact_mod_cast this
      have hHalt : cfg.halted = some true := by
        cases hh : cfg.halted with
        | none => rw [stateCode_of_halted_none hh] at hsc; omega
        | some b => cases b with
          | true => rfl
          | false => rw [stateCode_of_halted_false hh] at hsc; omega
      have hStepEq : M.toReal.step ∅ cfg = cfg := BSSMachine.step_of_halted hHalt
      refine ⟨by rw [hvt']; simp only [hNextCfg, hStepEq,
            stateCode_of_halted_true hHalt]; push_cast; rfl,
        by rw [eval_tHead, eval_tHead, hvt, hvt']; simp only [Head, hNextCfg, hStepEq, hcfg],
        mkKeepRg (by rw [hStepEq]), mkKeepTp (by rw [hStepEq])⟩
    · simp only [eval_tPC, hvt, PC]
      intro hCeq
      have hsc : stateCode M.code.length cfg = M.code.length + 2 := by
        have : (stateCode M.code.length cfg : ℝ) = ((M.code.length + 2 : ℕ) : ℝ) := by
          push_cast; exact hCeq
        exact_mod_cast this
      have hHalt : cfg.halted = some false := by
        cases hh : cfg.halted with
        | none => rw [stateCode_of_halted_none hh] at hsc; omega
        | some b => cases b with
          | true => rw [stateCode_of_halted_true hh] at hsc; omega
          | false => rfl
      have hStepEq : M.toReal.step ∅ cfg = cfg := BSSMachine.step_of_halted hHalt
      refine ⟨by rw [hvt']; simp only [hNextCfg, hStepEq,
            stateCode_of_halted_false hHalt]; push_cast; rfl,
        by rw [eval_tHead, eval_tHead, hvt, hvt']; simp only [Head, hNextCfg, hStepEq, hcfg],
        mkKeepRg (by rw [hStepEq]), mkKeepTp (by rw [hStepEq])⟩
    · rintro ⟨inst, pcIdx⟩ hMemZip hpcEq
      rw [eval_tPC, hvt] at hpcEq
      obtain ⟨hpcLt, hInstEq⟩ : pcIdx < M.code.length ∧ M.code[pcIdx]? = some inst := by
        rw [List.mem_iff_getElem] at hMemZip
        obtain ⟨j, hj, hget⟩ := hMemZip
        simp only [List.length_zipIdx] at hj
        simp only [List.getElem_zipIdx, Prod.mk.injEq, zero_add] at hget
        obtain ⟨h1, h2⟩ := hget
        exact ⟨by omega, by subst h2; simp [hj, h1]⟩
      have hsc : stateCode M.code.length cfg = pcIdx := by
        dsimp only [PC] at hpcEq; exact_mod_cast hpcEq
      have hHalt : cfg.halted = none := by
        cases hh : cfg.halted with
        | none => rfl
        | some b => cases b with
          | true => rw [stateCode_of_halted_true hh] at hsc; omega
          | false => rw [stateCode_of_halted_false hh] at hsc; omega
      have hpcVal : cfg.pc = pcIdx := by
        rw [stateCode_of_halted_none hHalt] at hsc; omega
      have hCodeAt : M.toReal.code[cfg.pc]? = some (inst.map ((↑) : ℚ → ℝ)) := by
        rw [hpcVal, BSSMachine.toReal_code_getElem?, hInstEq, Option.map_some]
      have hMaxReg : inst.maxReg < M.numRegs :=
        M.maxReg_lt_numRegs (List.mem_of_getElem? hInstEq)
      have hInstFree : inst.IsOracleFree := hfree _ (List.mem_of_getElem? hInstEq)
      cases inst with
      | const dst c next =>
        have hStepEq := BSSMachine.step_const (A := ∅) hHalt hCodeAt
        rw [instrFormula_const]
        simp only [FO0Formula.eval_bigAnd, List.mem_cons, List.not_mem_nil,
          or_false, forall_eq_or_imp, forall_eq]
        refine ⟨by
            simp [-tupleBlock_apply, eval_tPC, hvt', PC, hNextCfg, hStepEq,
              stateCode_of_halted_none, hHalt],
          by simp [-tupleBlock_apply, eval_tHead, hvt, hvt', Head, hNextCfg, hStepEq, hcfg],
          by
            rw [eval_regsUpdate_iff]; intro r; split_ifs with hr <;>
              simp [-tupleBlock_apply, eval_tReg, hvt, hvt', Regs, hNextCfg, hStepEq, hr, hcfg],
          mkKeepTp (by rw [hStepEq])⟩
      | copy dst src next =>
        have hsrc : src < M.numRegs := by simp at hMaxReg; omega
        have hStepEq := BSSMachine.step_copy (A := ∅) hHalt hCodeAt
        rw [instrFormula_copy]
        simp only [FO0Formula.eval_bigAnd, List.mem_cons, List.not_mem_nil,
          or_false, forall_eq_or_imp, forall_eq]
        refine ⟨by
            simp [-tupleBlock_apply, eval_tPC, hvt', PC, hNextCfg, hStepEq,
              stateCode_of_halted_none, hHalt],
          by simp [-tupleBlock_apply, eval_tHead, hvt, hvt', Head, hNextCfg, hStepEq, hcfg],
          by
            rw [eval_regsUpdate_iff]; intro r; split_ifs with hr <;>
              simp [-tupleBlock_apply, eval_tReg, eval_regTermAt hsrc, hvt, hvt', Regs, hNextCfg,
                hStepEq, hr, hcfg],
          mkKeepTp (by rw [hStepEq])⟩
      | add dst a b next =>
        have ha : a < M.numRegs := by simp at hMaxReg; omega
        have hb : b < M.numRegs := by simp at hMaxReg; omega
        have hStepEq := BSSMachine.step_add (A := ∅) hHalt hCodeAt
        rw [instrFormula_add]
        simp only [FO0Formula.eval_bigAnd, List.mem_cons, List.not_mem_nil,
          or_false, forall_eq_or_imp, forall_eq]
        refine ⟨by
            simp [-tupleBlock_apply, eval_tPC, hvt', PC, hNextCfg, hStepEq,
              stateCode_of_halted_none, hHalt],
          by simp [-tupleBlock_apply, eval_tHead, hvt, hvt', Head, hNextCfg, hStepEq, hcfg],
          by
            rw [eval_regsUpdate_iff]; intro r; split_ifs with hr <;>
              simp [-tupleBlock_apply, eval_tReg, eval_regTermAt ha, eval_regTermAt hb, hvt, hvt',
                Regs, hNextCfg, hStepEq, hr, hcfg],
          mkKeepTp (by rw [hStepEq])⟩
      | sub dst a b next =>
        have ha : a < M.numRegs := by simp at hMaxReg; omega
        have hb : b < M.numRegs := by simp at hMaxReg; omega
        have hStepEq := BSSMachine.step_sub (A := ∅) hHalt hCodeAt
        rw [instrFormula_sub]
        simp only [FO0Formula.eval_bigAnd, List.mem_cons, List.not_mem_nil,
          or_false, forall_eq_or_imp, forall_eq]
        refine ⟨by
            simp [-tupleBlock_apply, eval_tPC, hvt', PC, hNextCfg, hStepEq,
              stateCode_of_halted_none, hHalt],
          by simp [-tupleBlock_apply, eval_tHead, hvt, hvt', Head, hNextCfg, hStepEq, hcfg],
          by
            rw [eval_regsUpdate_iff]; intro r; split_ifs with hr <;>
              simp [-tupleBlock_apply, eval_tReg, eval_regTermAt ha, eval_regTermAt hb, hvt, hvt',
                Regs, hNextCfg, hStepEq, hr, hcfg],
          mkKeepTp (by rw [hStepEq])⟩
      | mul dst a b next =>
        have ha : a < M.numRegs := by simp at hMaxReg; omega
        have hb : b < M.numRegs := by simp at hMaxReg; omega
        have hStepEq := BSSMachine.step_mul (A := ∅) hHalt hCodeAt
        rw [instrFormula_mul]
        simp only [FO0Formula.eval_bigAnd, List.mem_cons, List.not_mem_nil,
          or_false, forall_eq_or_imp, forall_eq]
        refine ⟨by
            simp [-tupleBlock_apply, eval_tPC, hvt', PC, hNextCfg, hStepEq,
              stateCode_of_halted_none, hHalt],
          by simp [-tupleBlock_apply, eval_tHead, hvt, hvt', Head, hNextCfg, hStepEq, hcfg],
          by
            rw [eval_regsUpdate_iff]; intro r; split_ifs with hr <;>
              simp [-tupleBlock_apply, eval_tReg, eval_regTermAt ha, eval_regTermAt hb, hvt, hvt',
                Regs, hNextCfg, hStepEq, hr, hcfg],
          mkKeepTp (by rw [hStepEq])⟩
      | div dst a b next =>
        have hdst : dst < M.numRegs := by simp at hMaxReg; omega
        have ha : a < M.numRegs := by simp at hMaxReg; omega
        have hb : b < M.numRegs := by simp at hMaxReg; omega
        have hStepEq := BSSMachine.step_div (A := ∅) hHalt hCodeAt
        rw [instrFormula_div]
        simp only [FO0Formula.eval_and, FO0Formula.eval_imp, FO0Formula.eval_not,
          FO0Formula.eval_numEq, eval_regTermAt hb, hvt, Regs, hcfg, FO0NumTerm.eval_rat,
          Rat.cast_zero]
        constructor
        · intro hbz
          simp only [hbz, ↓reduceIte] at hStepEq
          simp only [FO0Formula.eval_bigAnd, List.mem_cons, List.not_mem_nil, or_false,
            forall_eq_or_imp, forall_eq]
          refine ⟨by
            simp [-tupleBlock_apply, eval_tPC, hvt', PC, hNextCfg, hStepEq,
              stateCode_of_halted_false],
            by simp [-tupleBlock_apply, eval_tHead, hvt, hvt', Head, hNextCfg, hStepEq, hcfg],
            mkKeepRg (by rw [hStepEq]), mkKeepTp (by rw [hStepEq])⟩
        · intro hbnz
          simp only [hbnz, ↓reduceIte] at hStepEq
          simp only [FO0Formula.eval_bigAnd, List.mem_cons, List.not_mem_nil, or_false,
            forall_eq_or_imp, forall_eq]
          refine ⟨by
            simp [-tupleBlock_apply, eval_tPC, hvt', PC, hNextCfg, hStepEq,
              stateCode_of_halted_none, hHalt],
            by simp [-tupleBlock_apply, eval_tHead, hvt, hvt', Head, hNextCfg, hStepEq, hcfg],
            by
              simp only [FO0Formula.eval_numEq, FO0NumTerm.eval_mul, eval_regTermAt hdst,
                eval_regTermAt ha, eval_regTermAt hb, hvt, hvt', hNextCfg, hStepEq, hcfg,
                Function.update_self]
              exact div_mul_cancel₀ _ hbnz,
            by
              rw [eval_regsExcept_iff]; intro r hr
              simp [-tupleBlock_apply, eval_tReg, hvt, hvt', hNextCfg, hStepEq, hr, hcfg],
            mkKeepTp (by rw [hStepEq])⟩
      | load dst next =>
        have hdst : dst < M.numRegs := by simp at hMaxReg; omega
        have hStepEq := BSSMachine.step_load (A := ∅) hHalt hCodeAt
        rw [instrFormula_load]
        simp only [FO0Formula.eval_bigAnd, List.mem_cons, List.not_mem_nil,
          or_false, forall_eq_or_imp, forall_eq]
        refine ⟨by
            simp [-tupleBlock_apply, eval_tPC, hvt', PC, hNextCfg, hStepEq,
              stateCode_of_halted_none, hHalt],
          by simp [-tupleBlock_apply, eval_tHead, hvt, hvt', Head, hNextCfg, hStepEq, hcfg],
          by
            rw [eval_regsExcept_iff]; intro r hr
            simp [-tupleBlock_apply, eval_tReg, hvt, hvt', Regs, hNextCfg, hStepEq, hr, hcfg],
          ?_, mkKeepTp (by rw [hStepEq])⟩
        rw [FO0Formula.eval_forallTuple]; intro hD
        let h : Fin m → Fin w.length := fun i => Fin.cast hsz (hD i)
        have happ3 : Fin.append (fun j => Fin.cast hsz.symm (ρ2 j)) hD =
            fun j => Fin.cast hsz.symm (Fin.append ρ2 h j) := happ ρ2 hD
        rw [happ3]
        simp only [FO0Formula.eval_imp, FO0Formula.eval_numEq, eval_tIdx, eval_tHead,
          eval_regTermAt hdst, eval_tTape]
        have hvh : (fun i => Fin.append ρ2 h (tupleBlock (0 + m + m) m le_rfl i)) = h := by
          funext i
          have hix : tupleBlock (d := 0 + m + m + m) (0 + m + m) m le_rfl i =
              Fin.natAdd (0 + m + m) i := by ext; simp
          rw [hix, Fin.append_right]
        have hvtL : (fun i => Fin.append ρ2 h
            (Fin.castAdd m (tupleBlock 0 m (by omega) i))) = t := by
          funext i; rw [Fin.append_left]; exact congrFun hvt i
        have hvt'L : (fun i => Fin.append ρ2 h
            (Fin.castAdd m (tupleBlock m m (by omega) i))) = t' := by
          funext i; rw [Fin.append_left]; exact congrFun hvt' i
        rw [hvh, hvtL, hvt'L]
        intro hhEq
        have hhNat : tupleVal h = cfg.head := by
          dsimp only [Idx, Head] at hhEq; exact_mod_cast hhEq
        have htp0 : (fun i : Fin (2 * m) =>
            if hi : i.val < m then
              Fin.append ρ2 h (Fin.castAdd m (tupleBlock 0 m (by omega) ⟨i.val, hi⟩))
            else Fin.append ρ2 h (tupleBlock (0 + m + m) m le_rfl
              ⟨i.val - m, by have := i.isLt; omega⟩)) =
            (fun i => if hi : i.val < m then t ⟨i.val, hi⟩
              else h ⟨i.val - m, by have := i.isLt; omega⟩) := by
          funext i; split_ifs with hi
          · exact congrFun hvtL ⟨i.val, hi⟩
          · exact congrFun hvh ⟨i.val - m, by have := i.isLt; omega⟩
        rw [htp0, hTapePair, hhNat]
        simp [Regs, hNextCfg, hStepEq, hcfg]
      | loadWitness dst next =>
        have hdst : dst < M.numRegs := by simp at hMaxReg; omega
        have hStepEq := BSSMachine.step_loadWitness (A := ∅) hHalt hCodeAt
        rw [instrFormula_loadWitness]
        simp only [FO0Formula.eval_bigAnd, List.mem_cons, List.not_mem_nil,
          or_false, forall_eq_or_imp, forall_eq]
        refine ⟨by
            simp [-tupleBlock_apply, eval_tPC, hvt', PC, hNextCfg, hStepEq,
              stateCode_of_halted_none, hHalt],
          by simp [-tupleBlock_apply, eval_tHead, hvt, hvt', Head, hNextCfg, hStepEq, hcfg],
          by
            rw [eval_regsExcept_iff]; intro r hr
            simp [-tupleBlock_apply, eval_tReg, hvt, hvt', Regs, hNextCfg, hStepEq, hr, hcfg],
          ?_, mkKeepTp (by rw [hStepEq])⟩
        rw [FO0Formula.eval_forallTuple]; intro hD
        let h : Fin m → Fin w.length := fun i => Fin.cast hsz (hD i)
        have happ3 : Fin.append (fun j => Fin.cast hsz.symm (ρ2 j)) hD =
            fun j => Fin.cast hsz.symm (Fin.append ρ2 h j) := happ ρ2 hD
        rw [happ3]
        simp only [FO0Formula.eval_imp, FO0Formula.eval_numEq, eval_tIdx, eval_tHead,
          eval_regTermAt hdst, eval_tWit]
        have hvh : (fun i => Fin.append ρ2 h (tupleBlock (0 + m + m) m le_rfl i)) = h := by
          funext i
          have hix : tupleBlock (d := 0 + m + m + m) (0 + m + m) m le_rfl i =
              Fin.natAdd (0 + m + m) i := by ext; simp
          rw [hix, Fin.append_right]
        have hvtL : (fun i => Fin.append ρ2 h
            (Fin.castAdd m (tupleBlock 0 m (by omega) i))) = t := by
          funext i; rw [Fin.append_left]; exact congrFun hvt i
        have hvt'L : (fun i => Fin.append ρ2 h
            (Fin.castAdd m (tupleBlock m m (by omega) i))) = t' := by
          funext i; rw [Fin.append_left]; exact congrFun hvt' i
        rw [hvh, hvtL, hvt'L]
        intro hhEq
        have hhNat : tupleVal h = cfg.head := by
          dsimp only [Idx, Head] at hhEq; exact_mod_cast hhEq
        simp only [Regs, Wit, hNextCfg, hStepEq, Function.update_self, hhNat]
        exact congrFun (M.toReal.run_wit ∅ (bitsToReals w) z (tupleVal t)) cfg.head
      | store r next =>
        have hr : r < M.numRegs := by simp at hMaxReg; omega
        have hStepEq := BSSMachine.step_store (A := ∅) hHalt hCodeAt
        rw [instrFormula_store]
        simp only [FO0Formula.eval_bigAnd, List.mem_cons, List.not_mem_nil,
          or_false, forall_eq_or_imp, forall_eq]
        refine ⟨by
            simp [-tupleBlock_apply, eval_tPC, hvt', PC, hNextCfg, hStepEq,
              stateCode_of_halted_none, hHalt],
          by simp [-tupleBlock_apply, eval_tHead, hvt, hvt', Head, hNextCfg, hStepEq, hcfg],
          mkKeepRg (by rw [hStepEq]), ?_⟩
        rw [FO0Formula.eval_forallTuple]; intro hD
        let h : Fin m → Fin w.length := fun i => Fin.cast hsz (hD i)
        have happ3 : Fin.append (fun j => Fin.cast hsz.symm (ρ2 j)) hD =
            fun j => Fin.cast hsz.symm (Fin.append ρ2 h j) := happ ρ2 hD
        rw [happ3]
        simp only [FO0Formula.eval_and, FO0Formula.eval_imp, FO0Formula.eval_not,
          FO0Formula.eval_numEq, eval_tIdx, eval_tHead, eval_tTape, eval_regTermAt hr]
        have hvh : (fun i => Fin.append ρ2 h (tupleBlock (0 + m + m) m le_rfl i)) = h := by
          funext i
          have hix : tupleBlock (d := 0 + m + m + m) (0 + m + m) m le_rfl i =
              Fin.natAdd (0 + m + m) i := by ext; simp
          rw [hix, Fin.append_right]
        have hvtL : (fun i => Fin.append ρ2 h
            (Fin.castAdd m (tupleBlock 0 m (by omega) i))) = t := by
          funext i; rw [Fin.append_left]; exact congrFun hvt i
        have hvt'L : (fun i => Fin.append ρ2 h
            (Fin.castAdd m (tupleBlock m m (by omega) i))) = t' := by
          funext i; rw [Fin.append_left]; exact congrFun hvt' i
        have htp1 : (fun i : Fin (2 * m) =>
            if hi : i.val < m then
              Fin.append ρ2 h (Fin.castAdd m (tupleBlock m m (by omega) ⟨i.val, hi⟩))
            else Fin.append ρ2 h (tupleBlock (0 + m + m) m le_rfl
              ⟨i.val - m, by have := i.isLt; omega⟩)) =
            (fun i => if hi : i.val < m then t' ⟨i.val, hi⟩
              else h ⟨i.val - m, by have := i.isLt; omega⟩) := by
          funext i; split_ifs with hi
          · exact congrFun hvt'L ⟨i.val, hi⟩
          · exact congrFun hvh ⟨i.val - m, by have := i.isLt; omega⟩
        have htp0 : (fun i : Fin (2 * m) =>
            if hi : i.val < m then
              Fin.append ρ2 h (Fin.castAdd m (tupleBlock 0 m (by omega) ⟨i.val, hi⟩))
            else Fin.append ρ2 h (tupleBlock (0 + m + m) m le_rfl
              ⟨i.val - m, by have := i.isLt; omega⟩)) =
            (fun i => if hi : i.val < m then t ⟨i.val, hi⟩
              else h ⟨i.val - m, by have := i.isLt; omega⟩) := by
          funext i; split_ifs with hi
          · exact congrFun hvtL ⟨i.val, hi⟩
          · exact congrFun hvh ⟨i.val - m, by have := i.isLt; omega⟩
        rw [hvh, hvtL, htp1, htp0, hTapePair, hTapePair]
        constructor
        · intro hhEq
          have hhNat : tupleVal h = cfg.head := by
            dsimp only [Idx, Head] at hhEq; exact_mod_cast hhEq
          simp [Regs, hNextCfg, hStepEq, hhNat, hcfg]
        · intro hhNe
          have hhNat : tupleVal h ≠ cfg.head := fun heq => hhNe (by
            dsimp only [Idx, Head]; exact_mod_cast heq)
          simp [hNextCfg, hStepEq, hhNat, hcfg]
      | moveLeft next =>
        have hStepEq := BSSMachine.step_moveLeft (A := ∅) hHalt hCodeAt
        rw [instrFormula_moveLeft]
        simp only [FO0Formula.eval_bigAnd, List.mem_cons, List.not_mem_nil,
          or_false, forall_eq_or_imp, forall_eq]
        refine ⟨by
            simp [-tupleBlock_apply, eval_tPC, hvt', PC, hNextCfg, hStepEq,
              stateCode_of_halted_none, hHalt],
          ?_, mkKeepRg (by rw [hStepEq]), mkKeepTp (by rw [hStepEq])⟩
        simp only [FO0Formula.eval_or, FO0Formula.eval_and, FO0Formula.eval_numEq,
          FO0Formula.eval_numLt, eval_tHead, hvt, hvt', Head, hNextCfg, hStepEq, hcfg,
          FO0NumTerm.eval_rat, FO0NumTerm.eval_sub, Rat.cast_zero, Rat.cast_one]
        cases hhd : cfg.head with
        | zero => left; simp
        | succ n' =>
          right
          simp only [Nat.cast_add, Nat.cast_one, add_tsub_cancel_right, and_true]
          positivity
      | moveRight next =>
        have hStepEq := BSSMachine.step_moveRight (A := ∅) hHalt hCodeAt
        rw [instrFormula_moveRight]
        simp only [FO0Formula.eval_bigAnd, List.mem_cons, List.not_mem_nil,
          or_false, forall_eq_or_imp, forall_eq]
        refine ⟨by
            simp [-tupleBlock_apply, eval_tPC, hvt', PC, hNextCfg, hStepEq,
              stateCode_of_halted_none, hHalt],
          by simp [-tupleBlock_apply, eval_tHead, hvt, hvt', Head, hNextCfg, hStepEq, hcfg,
            Nat.cast_add],
          mkKeepRg (by rw [hStepEq]), mkKeepTp (by rw [hStepEq])⟩
      | branchGe r nextGe nextLt =>
        have hr : r < M.numRegs := by simp at hMaxReg; omega
        have hStepEq := BSSMachine.step_branchGe (A := ∅) hHalt hCodeAt
        rw [instrFormula_branchGe]
        simp only [FO0Formula.eval_bigAnd, List.mem_cons, List.not_mem_nil,
          or_false, forall_eq_or_imp, forall_eq]
        refine ⟨?_,
          by simp [-tupleBlock_apply, eval_tHead, hvt, hvt', Head, hNextCfg, hStepEq, hcfg],
          mkKeepRg (by rw [hStepEq]), mkKeepTp (by rw [hStepEq])⟩
        simp only [FO0Formula.eval_or, FO0Formula.eval_and, FO0Formula.eval_numLe,
          FO0Formula.eval_numLt, FO0Formula.eval_numEq, eval_tPC, eval_regTermAt hr, hvt, hvt',
          PC, Regs, hNextCfg, hStepEq, hcfg, FO0NumTerm.eval_rat, Rat.cast_zero]
        by_cases hge : 0 ≤ cfg.regs r
        · left; simp [hge, stateCode_of_halted_none, hHalt]
        · right; simp [hge, not_le.mp hge, stateCode_of_halted_none, hHalt]
      | queryClear next =>
        have hStepEq := BSSMachine.step_queryClear (A := ∅) hHalt hCodeAt
        rw [instrFormula_queryClear]
        simp only [FO0Formula.eval_bigAnd, List.mem_cons, List.not_mem_nil,
          or_false, forall_eq_or_imp, forall_eq]
        refine ⟨by
            simp [-tupleBlock_apply, eval_tPC, hvt', PC, hNextCfg, hStepEq,
              stateCode_of_halted_none, hHalt],
          by simp [-tupleBlock_apply, eval_tHead, hvt, hvt', Head, hNextCfg, hStepEq, hcfg],
          mkKeepRg (by rw [hStepEq]), mkKeepTp (by rw [hStepEq])⟩
      | queryPush r next =>
        have hStepEq := BSSMachine.step_queryPush (A := ∅) hHalt hCodeAt
        rw [instrFormula_queryPush]
        simp only [FO0Formula.eval_bigAnd, List.mem_cons, List.not_mem_nil,
          or_false, forall_eq_or_imp, forall_eq]
        refine ⟨by
            simp [-tupleBlock_apply, eval_tPC, hvt', PC, hNextCfg, hStepEq,
              stateCode_of_halted_none, hHalt],
          by simp [-tupleBlock_apply, eval_tHead, hvt, hvt', Head, hNextCfg, hStepEq, hcfg],
          mkKeepRg (by rw [hStepEq]), mkKeepTp (by rw [hStepEq])⟩
      | queryOracle _ _ => exact False.elim hInstFree
      | accept =>
        have hStepEq := BSSMachine.step_accept (A := ∅) hHalt hCodeAt
        rw [instrFormula_accept]
        simp only [FO0Formula.eval_bigAnd, List.mem_cons, List.not_mem_nil,
          or_false, forall_eq_or_imp, forall_eq]
        refine ⟨by
            simp [-tupleBlock_apply, eval_tPC, hvt', PC, hNextCfg, hStepEq,
              stateCode_of_halted_true],
          by simp [-tupleBlock_apply, eval_tHead, hvt, hvt', Head, hNextCfg, hStepEq, hcfg],
          mkKeepRg (by rw [hStepEq]), mkKeepTp (by rw [hStepEq])⟩
      | reject =>
        have hStepEq := BSSMachine.step_reject (A := ∅) hHalt hCodeAt
        rw [instrFormula_reject]
        simp only [FO0Formula.eval_bigAnd, List.mem_cons, List.not_mem_nil,
          or_false, forall_eq_or_imp, forall_eq]
        refine ⟨by
            simp [-tupleBlock_apply, eval_tPC, hvt', PC, hNextCfg, hStepEq,
              stateCode_of_halted_false],
          by simp [-tupleBlock_apply, eval_tHead, hvt, hvt', Head, hNextCfg, hStepEq, hcfg],
          mkKeepRg (by rw [hStepEq]), mkKeepTp (by rw [hStepEq])⟩
  · -- `phiAcc`
    rw [eval_phiAcc_iff]; dsimp only
    intro tD uD
    let t : Fin m → Fin w.length := fun i => Fin.cast hsz (tD i)
    let u : Fin m → Fin w.length := fun i => Fin.cast hsz (uD i)
    let ρA := Fin.append (Fin.append Fin.elim0 t) u
    have happA : Fin.append (Fin.append
          (Fin.elim0 : Fin 0 → Fin (simStruct w Idx PC Head Wit Tape Regs).size) tD) uD =
        fun i => Fin.cast hsz.symm (ρA i) := by
      rw [helim, happ, happ]
    have hvtA : (fun i => ρA (tupleBlock 0 m (by omega) i)) = t := by
      funext i; dsimp only [ρA]
      have hix : tupleBlock (d := 0 + m + m) 0 m (by omega) i =
          Fin.castAdd m (Fin.natAdd 0 i) := by ext; simp
      rw [hix, Fin.append_left, Fin.append_right]
    have hvuA : (fun i => ρA (tupleBlock m m (by omega) i)) = u := by
      funext i; dsimp only [ρA]
      have hix : tupleBlock (d := 0 + m + m) m m (by omega) i =
          Fin.natAdd (0 + m) i := by ext; simp
      rw [hix, Fin.append_right]
    rw [happA]
    simp only [eval_foIsLastDigit hm1 hn]
    rintro ⟨hulast, hteq⟩
    rw [hvuA] at hulast
    have hxAcc : (FO0NumTerm.add (tIdx (m := m) (R := M.numRegs) (tupleBlock m m (by omega)))
        (.rat 1)).eval
        (simStruct w Idx PC Head Wit Tape Regs) (fun i => Fin.cast hsz.symm (ρA i)) =
        (w.length : ℝ) := by
      simp only [FO0NumTerm.eval_add, FO0NumTerm.eval_rat, eval_tIdx, hvuA, Idx, hulast,
        Nat.cast_sub h1w, Nat.cast_one, Rat.cast_one]
      ring
    rw [eval_tIdx, eval_polyToNumTerm _ _ p _ w.length hxAcc, hvtA] at hteq
    have htNat : tupleVal t = p.eval w.length := by
      dsimp only [Idx] at hteq; exact_mod_cast hteq
    rw [eval_tPC, hvtA]
    rw [BSSMachine.acceptsIn_iff] at hAcc
    simp only [PC, htNat, stateCode_of_halted_true hAcc]; push_cast; rfl


private theorem simMatrix_iff {M : RationalBSSMachine} (hfree : M.IsOracleFree)
    {p : Polynomial ℕ} {m : ℕ} (hm : 2 ≤ m) {w : List Bool} (hw : 2 ≤ w.length)
    (hpB : p.eval w.length + 2 ≤ w.length ^ m)
    (hnB : w.length + 2 ≤ w.length ^ m) :
    (wrapSimESO0 m M.numRegs (simMatrix M p m)).eval (DiscreteRStructure w) ↔
      ∃ z : List ℝ, M.toReal.AcceptsIn ∅ (bitsToReals w) z (p.eval w.length) :=
  ⟨simMatrix_sound hfree hm hw hpB hnB, simMatrix_complete hfree hm hw⟩

/-! ### Reverse direction of Theorem 3 and main equivalence -/

/-- **Reverse direction of Theorem 3 (`ExistsR ⊆ DiscreteESO0`)**: every language in `∃ℝ` is
definable on discrete `ℝ`-structures by an `ESO^0` sentence. -/
theorem ExistsR_subset_DiscreteESO0 : ExistsR ⊆ DiscreteESO0 := by
  classical
  intro L hL
  rw [← BP_NPR0_eq_ExistsR] at hL
  obtain ⟨M, hfree, p, hM⟩ := hL
  obtain ⟨m, hm, hBnd⟩ := exists_exp_bound p M.numRegs
  let φSmall0 : FO0Formula (simSig m M.numRegs) 0 :=
    if ([] : List Bool) ∈ L then liftFromDiscrete m M.numRegs foIsEmpty else .bot
  let φSmall10 : FO0Formula (simSig m M.numRegs) 0 :=
    if [false] ∈ L then liftFromDiscrete m M.numRegs foIsSingle0 else .bot
  let φSmall11 : FO0Formula (simSig m M.numRegs) 0 :=
    if [true] ∈ L then liftFromDiscrete m M.numRegs foIsSingle1 else .bot
  let φMain : FO0Formula (simSig m M.numRegs) 0 :=
    .and (liftFromDiscrete m M.numRegs foHasTwo) (simMatrix M p m)
  let ψ : ESO0Formula discreteSig :=
    wrapSimESO0 m M.numRegs (FO0Formula.bigOr [φSmall0, φSmall10, φSmall11, φMain])
  refine ⟨ψ, fun w => ?_⟩
  have hcast0 : ∀ (D : RStructure (simSig m M.numRegs)) (hsz : D.size = w.length),
      (fun i : Fin 0 => Fin.cast hsz.symm (Fin.elim0 i)) = Fin.elim0 :=
    fun _ _ => funext fun i => Fin.elim0 i
  have hEmptyEv (Idx PC Head Wit Tape Regs) :
      (liftFromDiscrete m M.numRegs foIsEmpty).eval (simStruct w Idx PC Head Wit Tape Regs)
        Fin.elim0 ↔ w = [] := by
    refine Iff.trans ?_ (evalFO0_foIsEmpty w)
    rw [← hcast0 _ (simStruct_size w Idx PC Head Wit Tape Regs)]
    exact eval_liftFromDiscrete w Idx PC Head Wit Tape Regs Fin.elim0 foIsEmpty
  have hS0Ev (Idx PC Head Wit Tape Regs) :
      (liftFromDiscrete m M.numRegs foIsSingle0).eval (simStruct w Idx PC Head Wit Tape Regs)
        Fin.elim0 ↔ w = [false] := by
    refine Iff.trans ?_ (evalFO0_foIsSingle0 w)
    rw [← hcast0 _ (simStruct_size w Idx PC Head Wit Tape Regs)]
    exact eval_liftFromDiscrete w Idx PC Head Wit Tape Regs Fin.elim0 foIsSingle0
  have hS1Ev (Idx PC Head Wit Tape Regs) :
      (liftFromDiscrete m M.numRegs foIsSingle1).eval (simStruct w Idx PC Head Wit Tape Regs)
        Fin.elim0 ↔ w = [true] := by
    refine Iff.trans ?_ (evalFO0_foIsSingle1 w)
    rw [← hcast0 _ (simStruct_size w Idx PC Head Wit Tape Regs)]
    exact eval_liftFromDiscrete w Idx PC Head Wit Tape Regs Fin.elim0 foIsSingle1
  have hTwoEv (Idx PC Head Wit Tape Regs) :
      (liftFromDiscrete m M.numRegs foHasTwo).eval (simStruct w Idx PC Head Wit Tape Regs)
        Fin.elim0 ↔ 2 ≤ w.length := by
    refine Iff.trans ?_ (evalFO0_foHasTwo w)
    rw [← hcast0 _ (simStruct_size w Idx PC Head Wit Tape Regs)]
    exact eval_liftFromDiscrete w Idx PC Head Wit Tape Regs Fin.elim0 foHasTwo
  by_cases hw : 2 ≤ w.length
  · obtain ⟨hpB, _, hnB⟩ := hBnd w.length hw
    rw [hM w, ← simMatrix_iff hfree hm hw hpB hnB, eval_wrapSimESO0, eval_wrapSimESO0]
    refine exists_congr fun Idx => exists_congr fun PC => exists_congr fun Head =>
      exists_congr fun Wit => exists_congr fun Tape => exists_congr fun Regs => ?_
    simp only [FO0Formula.eval_bigOr, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left, φSmall0, φSmall10, φSmall11, φMain, FO0Formula.eval_and]
    have hne0 : w ≠ [] := by intro h; subst h; simp at hw
    have hne10 : w ≠ [false] := by intro h; subst h; simp at hw
    have hne11 : w ≠ [true] := by intro h; subst h; simp at hw
    have hf0 : ¬ (if ([] : List Bool) ∈ L then liftFromDiscrete m M.numRegs foIsEmpty
        else .bot).eval (simStruct w Idx PC Head Wit Tape Regs) Fin.elim0 := by
      split_ifs
      · rw [hEmptyEv]; exact hne0
      · exact FO0Formula.eval_bot _ _
    have hf10 : ¬ (if [false] ∈ L then liftFromDiscrete m M.numRegs foIsSingle0
        else .bot).eval (simStruct w Idx PC Head Wit Tape Regs) Fin.elim0 := by
      split_ifs
      · rw [hS0Ev]; exact hne10
      · exact FO0Formula.eval_bot _ _
    have hf11 : ¬ (if [true] ∈ L then liftFromDiscrete m M.numRegs foIsSingle1
        else .bot).eval (simStruct w Idx PC Head Wit Tape Regs) Fin.elim0 := by
      split_ifs
      · rw [hS1Ev]; exact hne11
      · exact FO0Formula.eval_bot _ _
    simp [hf0, hf10, hf11, hTwoEv, hw]
  · rw [eval_wrapSimESO0]
    have hcases : w = [] ∨ w = [false] ∨ w = [true] := by
      cases w with
      | nil => exact Or.inl rfl
      | cons b t =>
        cases t with
        | nil => cases b <;> simp
        | cons _ _ => simp at hw
    rcases hcases with rfl | rfl | rfl
    · constructor
      · intro hmem
        refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ _ => 0, ?_⟩
        simp only [FO0Formula.eval_bigOr, List.mem_cons, List.not_mem_nil, or_false,
          exists_eq_or_imp, exists_eq_left]
        left; simp [φSmall0, hmem, hEmptyEv]
      · rintro ⟨Idx, PC, Head, Wit, Tape, Regs, hsat⟩
        simp only [FO0Formula.eval_bigOr, List.mem_cons, List.not_mem_nil, or_false,
          exists_eq_or_imp, exists_eq_left, φSmall0, φSmall10, φSmall11, φMain,
          FO0Formula.eval_and] at hsat
        rcases hsat with h0 | h10 | h11 | ⟨htwo, _⟩
        · split_ifs at h0 with hmem
          · exact hmem
          · exact False.elim (FO0Formula.eval_bot _ _ h0)
        · split_ifs at h10
          · rw [hS0Ev] at h10; cases h10
          · exact False.elim (FO0Formula.eval_bot _ _ h10)
        · split_ifs at h11
          · rw [hS1Ev] at h11; cases h11
          · exact False.elim (FO0Formula.eval_bot _ _ h11)
        · rw [hTwoEv] at htwo; simp at htwo
    · constructor
      · intro hmem
        refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ _ => 0, ?_⟩
        simp only [FO0Formula.eval_bigOr, List.mem_cons, List.not_mem_nil, or_false,
          exists_eq_or_imp, exists_eq_left]
        right; left; simp [φSmall10, hmem, hS0Ev]
      · rintro ⟨Idx, PC, Head, Wit, Tape, Regs, hsat⟩
        simp only [FO0Formula.eval_bigOr, List.mem_cons, List.not_mem_nil, or_false,
          exists_eq_or_imp, exists_eq_left, φSmall0, φSmall10, φSmall11, φMain,
          FO0Formula.eval_and] at hsat
        rcases hsat with h0 | h10 | h11 | ⟨htwo, _⟩
        · split_ifs at h0
          · rw [hEmptyEv] at h0; cases h0
          · exact False.elim (FO0Formula.eval_bot _ _ h0)
        · split_ifs at h10 with hmem
          · exact hmem
          · exact False.elim (FO0Formula.eval_bot _ _ h10)
        · split_ifs at h11
          · rw [hS1Ev] at h11; cases h11
          · exact False.elim (FO0Formula.eval_bot _ _ h11)
        · rw [hTwoEv] at htwo; simp at htwo
    · constructor
      · intro hmem
        refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ _ => 0, ?_⟩
        simp only [FO0Formula.eval_bigOr, List.mem_cons, List.not_mem_nil, or_false,
          exists_eq_or_imp, exists_eq_left]
        right; right; left; simp [φSmall11, hmem, hS1Ev]
      · rintro ⟨Idx, PC, Head, Wit, Tape, Regs, hsat⟩
        simp only [FO0Formula.eval_bigOr, List.mem_cons, List.not_mem_nil, or_false,
          exists_eq_or_imp, exists_eq_left, φSmall0, φSmall10, φSmall11, φMain,
          FO0Formula.eval_and] at hsat
        rcases hsat with h0 | h10 | h11 | ⟨htwo, _⟩
        · split_ifs at h0
          · rw [hEmptyEv] at h0; cases h0
          · exact False.elim (FO0Formula.eval_bot _ _ h0)
        · split_ifs at h10
          · rw [hS0Ev] at h10; cases h10
          · exact False.elim (FO0Formula.eval_bot _ _ h10)
        · split_ifs at h11 with hmem
          · exact hmem
          · exact False.elim (FO0Formula.eval_bot _ _ h11)
        · rw [hTwoEv] at htwo; simp at htwo

/-- **Theorem 3 (`satz:dkt-fuer-exr`)**: the complexity class `∃ℝ` coincides with the class of
Boolean languages definable by existential second-order logic `ESO^0` on discrete `ℝ`-structures. -/
theorem ExistsR_eq_DiscreteESO0 : ExistsR = DiscreteESO0 :=
  Set.Subset.antisymm ExistsR_subset_DiscreteESO0 DiscreteESO0_subset_ExistsR


/-! ### Conjunction of `ESO^0` sentences and pair-of-structures Theorem 3 -/

/-- Embedding of real-function symbols between signatures with identical discrete parts. -/
private structure RealFunEmbed (σ₁ σ₂ : RSignature) where
  hRels : σ₁.numRels = σ₂.numRels
  hRelAr : ∀ r : Fin σ₁.numRels, σ₂.relArity (Fin.cast hRels r) = σ₁.relArity r
  hIdx : σ₁.numIdxFuns = σ₂.numIdxFuns
  hIdxAr : ∀ f : Fin σ₁.numIdxFuns, σ₂.idxFunArity (Fin.cast hIdx f) = σ₁.idxFunArity f
  mapFun : Fin σ₁.numRealFuns → Fin σ₂.numRealFuns
  hFunAr : ∀ g : Fin σ₁.numRealFuns, σ₂.realFunArity (mapFun g) = σ₁.realFunArity g

private def RealFunEmbed.id (σ : RSignature) : RealFunEmbed σ σ where
  hRels := rfl
  hRelAr _ := rfl
  hIdx := rfl
  hIdxAr _ := rfl
  mapFun g := g
  hFunAr _ := rfl

private def RealFunEmbed.addRight {σ₁ σ₂ : RSignature} (e : RealFunEmbed σ₁ σ₂) (k : ℕ) :
    RealFunEmbed σ₁ (σ₂.addRealFun k) where
  hRels := e.hRels
  hRelAr := e.hRelAr
  hIdx := e.hIdx
  hIdxAr := e.hIdxAr
  mapFun g := (e.mapFun g).castSucc
  hFunAr g := by
    change Fin.snoc (α := fun _ => ℕ) σ₂.realFunArity k (e.mapFun g).castSucc = _
    rw [Fin.snoc_castSucc, e.hFunAr]

private def RealFunEmbed.extend {σ₁ σ₂ : RSignature} (e : RealFunEmbed σ₁ σ₂) (k : ℕ) :
    RealFunEmbed (σ₁.addRealFun k) (σ₂.addRealFun k) where
  hRels := e.hRels
  hRelAr := e.hRelAr
  hIdx := e.hIdx
  hIdxAr := e.hIdxAr
  mapFun g := Fin.lastCases (motive := fun _ => Fin (σ₂.numRealFuns + 1))
    (Fin.last σ₂.numRealFuns) (fun g0 => (e.mapFun g0).castSucc) g
  hFunAr g := by
    refine Fin.lastCases (motive := fun g : Fin (σ₁.numRealFuns + 1) =>
      Fin.snoc (α := fun _ => ℕ) σ₂.realFunArity k
        (Fin.lastCases (motive := fun _ => Fin (σ₂.numRealFuns + 1))
          (Fin.last σ₂.numRealFuns) (fun g0 => (e.mapFun g0).castSucc) g) =
      Fin.snoc (α := fun _ => ℕ) σ₁.realFunArity k g) ?_ (fun g0 => ?_) g
    · rw [Fin.lastCases_last, Fin.snoc_last, Fin.snoc_last]
    · rw [Fin.lastCases_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, e.hFunAr]

private def pullbackStruct {σ₁ σ₂ : RSignature} (e : RealFunEmbed σ₁ σ₂)
    (D : RStructure σ₂) : RStructure σ₁ where
  size := D.size
  relInterp r args := D.relInterp (Fin.cast e.hRels r) (fun i => args (Fin.cast (e.hRelAr r) i))
  idxFunInterp f args :=
    D.idxFunInterp (Fin.cast e.hIdx f) (fun i => args (Fin.cast (e.hIdxAr f) i))
  realFunInterp g args := D.realFunInterp (e.mapFun g) (fun i => args (Fin.cast (e.hFunAr g) i))

private def mapIdxEmbed {σ₁ σ₂ : RSignature} {d : ℕ} (e : RealFunEmbed σ₁ σ₂) :
    FO0IdxTerm σ₁ d → FO0IdxTerm σ₂ d
  | .var v => .var v
  | .app f args =>
    .app (Fin.cast e.hIdx f) fun i => mapIdxEmbed e (args (Fin.cast (e.hIdxAr f) i))

private def mapNumEmbed {σ₁ σ₂ : RSignature} {d : ℕ} (e : RealFunEmbed σ₁ σ₂) :
    FO0NumTerm σ₁ d → FO0NumTerm σ₂ d
  | .rat q => .rat q
  | .app g args =>
    .app (e.mapFun g) fun i => mapIdxEmbed e (args (Fin.cast (e.hFunAr g) i))
  | .add a b => .add (mapNumEmbed e a) (mapNumEmbed e b)
  | .sub a b => .sub (mapNumEmbed e a) (mapNumEmbed e b)
  | .mul a b => .mul (mapNumEmbed e a) (mapNumEmbed e b)
  | .sg a => .sg (mapNumEmbed e a)

private def mapFOEmbed {σ₁ σ₂ : RSignature} (e : RealFunEmbed σ₁ σ₂) :
    {d : ℕ} → FO0Formula σ₁ d → FO0Formula σ₂ d
  | _, .idxEq a b => .idxEq (mapIdxEmbed e a) (mapIdxEmbed e b)
  | _, .numEq a b => .numEq (mapNumEmbed e a) (mapNumEmbed e b)
  | _, .numLt a b => .numLt (mapNumEmbed e a) (mapNumEmbed e b)
  | _, .numLe a b => .numLe (mapNumEmbed e a) (mapNumEmbed e b)
  | _, .rel r args =>
    .rel (Fin.cast e.hRels r) fun i => mapIdxEmbed e (args (Fin.cast (e.hRelAr r) i))
  | _, .not φ => .not (mapFOEmbed e φ)
  | _, .and φ ψ => .and (mapFOEmbed e φ) (mapFOEmbed e ψ)
  | _, .or φ ψ => .or (mapFOEmbed e φ) (mapFOEmbed e ψ)
  | _, .existsVar φ => .existsVar (mapFOEmbed e φ)
  | _, .forallVar φ => .forallVar (mapFOEmbed e φ)

private def mapESOEmbed : {σ₁ σ₂ : RSignature} → RealFunEmbed σ₁ σ₂ →
    ESO0Formula σ₁ → ESO0Formula σ₂
  | _, _, e, .fo φ => .fo (mapFOEmbed e φ)
  | _, _, e, .existsFun k ψ => .existsFun k (mapESOEmbed (e.extend k) ψ)

private theorem eval_mapIdxEmbed {σ₁ σ₂ : RSignature} {d : ℕ} (e : RealFunEmbed σ₁ σ₂)
    (D : RStructure σ₂) (ρ : Fin d → Fin D.size) (t : FO0IdxTerm σ₁ d) :
    (mapIdxEmbed e t).eval D ρ = t.eval (pullbackStruct e D) ρ := by
  induction t with
  | var _ => rfl
  | app f args ih =>
    simp only [mapIdxEmbed, FO0IdxTerm.eval_app, pullbackStruct]
    congr 1; funext i; exact ih _

private theorem eval_mapNumEmbed {σ₁ σ₂ : RSignature} {d : ℕ} (e : RealFunEmbed σ₁ σ₂)
    (D : RStructure σ₂) (ρ : Fin d → Fin D.size) (t : FO0NumTerm σ₁ d) :
    (mapNumEmbed e t).eval D ρ = t.eval (pullbackStruct e D) ρ := by
  induction t with
  | rat _ => rfl
  | app g args =>
    simp only [mapNumEmbed, FO0NumTerm.eval_app, pullbackStruct]
    congr 1; funext i; exact eval_mapIdxEmbed e D ρ _
  | add _ _ ih₁ ih₂ =>
    simp only [mapNumEmbed, FO0NumTerm.eval_add, ih₁, ih₂]
    exact (FO0NumTerm.eval_add (pullbackStruct e D) ρ _ _).symm
  | sub _ _ ih₁ ih₂ =>
    simp only [mapNumEmbed, FO0NumTerm.eval_sub, ih₁, ih₂]
    exact (FO0NumTerm.eval_sub (pullbackStruct e D) ρ _ _).symm
  | mul _ _ ih₁ ih₂ =>
    simp only [mapNumEmbed, FO0NumTerm.eval_mul, ih₁, ih₂]
    exact (FO0NumTerm.eval_mul (pullbackStruct e D) ρ _ _).symm
  | sg _ ih =>
    simp only [mapNumEmbed, FO0NumTerm.eval_sg, ih]
    exact (FO0NumTerm.eval_sg (pullbackStruct e D) ρ _).symm

private theorem eval_mapFOEmbed {σ₁ σ₂ : RSignature} {d : ℕ} (e : RealFunEmbed σ₁ σ₂)
    (D : RStructure σ₂) (ρ : Fin d → Fin D.size) (φ : FO0Formula σ₁ d) :
    (mapFOEmbed e φ).eval D ρ ↔ φ.eval (pullbackStruct e D) ρ := by
  induction φ with
  | idxEq _ _ =>
    simp only [mapFOEmbed, FO0Formula.eval_idxEq, eval_mapIdxEmbed]
    exact (FO0Formula.eval_idxEq (pullbackStruct e D) ρ _ _).symm
  | numEq _ _ =>
    simp only [mapFOEmbed, FO0Formula.eval_numEq, eval_mapNumEmbed]
    exact (FO0Formula.eval_numEq (pullbackStruct e D) ρ _ _).symm
  | numLt _ _ =>
    simp only [mapFOEmbed, FO0Formula.eval_numLt, eval_mapNumEmbed]
    exact (FO0Formula.eval_numLt (pullbackStruct e D) ρ _ _).symm
  | numLe _ _ =>
    simp only [mapFOEmbed, FO0Formula.eval_numLe, eval_mapNumEmbed]
    exact (FO0Formula.eval_numLe (pullbackStruct e D) ρ _ _).symm
  | rel r args =>
    simp only [mapFOEmbed, FO0Formula.eval_rel, pullbackStruct]
    have hf : (fun i => (mapIdxEmbed e (args (Fin.cast (e.hRelAr r) i))).eval D ρ) =
        fun i => (args (Fin.cast (e.hRelAr r) i)).eval (pullbackStruct e D) ρ :=
      funext fun i => eval_mapIdxEmbed e D ρ _
    exact iff_of_eq (congrArg _ hf)
  | not _ ih =>
    simp only [mapFOEmbed, FO0Formula.eval_not, ih]
    exact (FO0Formula.eval_not (pullbackStruct e D) ρ _).symm
  | and _ _ ih₁ ih₂ =>
    simp only [mapFOEmbed, FO0Formula.eval_and, ih₁, ih₂]
    exact (FO0Formula.eval_and (pullbackStruct e D) ρ _ _).symm
  | or _ _ ih₁ ih₂ =>
    simp only [mapFOEmbed, FO0Formula.eval_or, ih₁, ih₂]
    exact (FO0Formula.eval_or (pullbackStruct e D) ρ _ _).symm
  | existsVar _ ih =>
    simp only [mapFOEmbed, FO0Formula.eval_existsVar]
    exact exists_congr fun a => ih (Fin.snoc ρ a)
  | forallVar _ ih =>
    simp only [mapFOEmbed, FO0Formula.eval_forallVar]
    exact forall_congr' fun a => ih (Fin.snoc ρ a)

private theorem pullback_extend {σ₁ σ₂ : RSignature} (e : RealFunEmbed σ₁ σ₂)
    (D : RStructure σ₂) (k : ℕ) (Y : (Fin k → Fin D.size) → ℝ) :
    pullbackStruct (e.extend k) (D.extendRealFun k Y) =
      (pullbackStruct e D).extendRealFun k Y := by
  cases D with
  | mk sz rel idx rf =>
    change RStructure.mk sz _ _ _ = RStructure.mk sz _ _ _
    congr 1
    funext g
    refine funext (Fin.lastCases (motive := fun g : Fin (σ₁.numRealFuns + 1) =>
      ∀ args : Fin ((σ₁.addRealFun k).realFunArity g) → Fin sz,
        (pullbackStruct (e.extend k)
          ((RStructure.mk sz rel idx rf).extendRealFun k Y)).realFunInterp g args =
        ((pullbackStruct e
          (RStructure.mk sz rel idx rf)).extendRealFun k Y).realFunInterp g args)
      ?_ (fun g0 => ?_) g)
    · intro args
      have aux : ∀ (g₂ : Fin (σ₂.numRealFuns + 1))
          (har : (σ₂.addRealFun k).realFunArity g₂ =
            (σ₁.addRealFun k).realFunArity (Fin.last σ₁.numRealFuns)),
          g₂ = Fin.last σ₂.numRealFuns →
          ((RStructure.mk sz rel idx rf).extendRealFun k Y).realFunInterp g₂
            (fun i => args (Fin.cast har i)) =
          ((pullbackStruct e (RStructure.mk sz rel idx rf)).extendRealFun k Y).realFunInterp
            (Fin.last σ₁.numRealFuns) args := by
        rintro _ har rfl
        refine (RStructure.extendRealFun_last _ _ _ _).trans ?_
        refine Eq.trans ?_ (RStructure.extendRealFun_last _ _ _ _).symm
        congr 1
      exact aux ((e.extend k).mapFun (Fin.last σ₁.numRealFuns))
        ((e.extend k).hFunAr (Fin.last σ₁.numRealFuns)) (by simp [RealFunEmbed.extend])
    · intro args
      have aux : ∀ (g₂ : Fin (σ₂.numRealFuns + 1))
          (har : (σ₂.addRealFun k).realFunArity g₂ =
            (σ₁.addRealFun k).realFunArity g0.castSucc),
          g₂ = (e.mapFun g0).castSucc →
          ((RStructure.mk sz rel idx rf).extendRealFun k Y).realFunInterp g₂
            (fun i => args (Fin.cast har i)) =
          ((pullbackStruct e (RStructure.mk sz rel idx rf)).extendRealFun k Y).realFunInterp
            g0.castSucc args := by
        rintro _ har rfl
        simp only [RStructure.extendRealFun_castSucc, pullbackStruct]
        congr 1
      exact aux ((e.extend k).mapFun g0.castSucc)
        ((e.extend k).hFunAr g0.castSucc) (by simp [RealFunEmbed.extend])

private theorem eval_mapESOEmbed {σ₁ σ₂ : RSignature} (e : RealFunEmbed σ₁ σ₂)
    (ψ : ESO0Formula σ₁) :
    ∀ D : RStructure σ₂, (mapESOEmbed e ψ).eval D ↔ ψ.eval (pullbackStruct e D) := by
  induction ψ generalizing σ₂ with
  | fo φ => intro D; exact eval_mapFOEmbed e D Fin.elim0 φ
  | existsFun k ψ ih =>
    intro D
    simp only [mapESOEmbed, ESO0Formula.eval_existsFun]
    refine exists_congr fun Y => ?_
    rw [ih (e.extend k) (D.extendRealFun k Y), pullback_extend]

private theorem pullback_addRight_id {σ : RSignature} (D : RStructure σ) (k : ℕ)
    (Y : (Fin k → Fin D.size) → ℝ) :
    pullbackStruct ((RealFunEmbed.id σ).addRight k) (D.extendRealFun k Y) = D := by
  cases D with
  | mk sz rel idx rf =>
    change RStructure.mk sz rel idx _ = RStructure.mk sz rel idx rf
    congr 1
    funext g args
    refine (RStructure.extendRealFun_castSucc (RStructure.mk sz rel idx rf) k Y g _).trans ?_
    congr 1

private def andFOESO {σ : RSignature} (φ : FO0Formula σ 0) :
    ESO0Formula σ → ESO0Formula σ
  | .fo φ₂ => .fo (.and φ φ₂)
  | .existsFun k ψ₂ => .existsFun k (andFOESO (liftFormulaAdd k φ) ψ₂)

private theorem eval_andFOESO {σ : RSignature} (φ : FO0Formula σ 0) (ψ : ESO0Formula σ) :
    ∀ D : RStructure σ, (andFOESO φ ψ).eval D ↔ φ.eval D Fin.elim0 ∧ ψ.eval D := by
  induction ψ with
  | fo φ₂ => intro D; rfl
  | existsFun k ψ₂ ih =>
    intro D
    simp only [andFOESO, ESO0Formula.eval_existsFun]
    constructor
    · rintro ⟨Y, h⟩
      obtain ⟨hφ, hψ⟩ := (ih (liftFormulaAdd k φ) (D.extendRealFun k Y)).mp h
      exact ⟨(eval_liftFormulaAdd D k Y Fin.elim0 φ).mp hφ, Y, hψ⟩
    · rintro ⟨hφ, Y, hψ⟩
      exact ⟨Y, (ih (liftFormulaAdd k φ) (D.extendRealFun k Y)).mpr
        ⟨(eval_liftFormulaAdd D k Y Fin.elim0 φ).mpr hφ, hψ⟩⟩

/-- Conjunction of two `ESO^0` sentences over the same `RSignature`. -/
def ESO0Formula.and : {σ : RSignature} → ESO0Formula σ → ESO0Formula σ → ESO0Formula σ
  | _, .fo φ₁, ψ₂ => andFOESO φ₁ ψ₂
  | σ, .existsFun k ψ₁, ψ₂ =>
    .existsFun k (ESO0Formula.and ψ₁ (mapESOEmbed ((RealFunEmbed.id σ).addRight k) ψ₂))

/-- Evaluation of the conjunction of two `ESO^0` sentences. -/
theorem ESO0Formula.eval_and {σ : RSignature} (ψ₁ ψ₂ : ESO0Formula σ) :
    ∀ D : RStructure σ, (ψ₁.and ψ₂).eval D ↔ ψ₁.eval D ∧ ψ₂.eval D := by
  induction ψ₁ with
  | fo φ₁ => intro D; exact eval_andFOESO φ₁ ψ₂ D
  | existsFun k ψ₁ ih =>
    intro D
    simp only [ESO0Formula.and, ESO0Formula.eval_existsFun]
    constructor
    · rintro ⟨Y, h⟩
      obtain ⟨h1, h2⟩ := (ih (mapESOEmbed ((RealFunEmbed.id _).addRight k) ψ₂)
        (D.extendRealFun k Y)).mp h
      rw [eval_mapESOEmbed, pullback_addRight_id] at h2
      exact ⟨⟨Y, h1⟩, h2⟩
    · rintro ⟨⟨Y, h1⟩, h2⟩
      refine ⟨Y, (ih (mapESOEmbed ((RealFunEmbed.id _).addRight k) ψ₂)
        (D.extendRealFun k Y)).mpr ⟨h1, ?_⟩⟩
      rw [eval_mapESOEmbed, pullback_addRight_id]
      exact h2

/-- `DiscreteESO0` is closed under finite intersection. -/
theorem inter_mem_DiscreteESO0 {L₁ L₂ : Set (List Bool)}
    (h₁ : L₁ ∈ DiscreteESO0) (h₂ : L₂ ∈ DiscreteESO0) : L₁ ∩ L₂ ∈ DiscreteESO0 := by
  obtain ⟨ψ₁, hψ₁⟩ := h₁
  obtain ⟨ψ₂, hψ₂⟩ := h₂
  refine ⟨ψ₁.and ψ₂, fun w => ?_⟩
  rw [Set.mem_inter_iff, hψ₁ w, hψ₂ w, ESO0Formula.eval_and]

/-- `∃ℝ` is closed under finite intersection. -/
theorem inter_mem_ExistsR {L₁ L₂ : Set (List Bool)}
    (h₁ : L₁ ∈ ExistsR) (h₂ : L₂ ∈ ExistsR) : L₁ ∩ L₂ ∈ ExistsR := by
  rw [ExistsR_eq_DiscreteESO0] at h₁ h₂ ⊢
  exact inter_mem_DiscreteESO0 h₁ h₂

/-- **Theorem 3 (`satz:dkt-fuer-exr`, pair-of-structures formulation)**: for any `∃ℝ`-recognizable
set `F` of discrete `ℝ`-structures and subset `Fplus ⊆ F`, the decision problem `(F, Fplus)` belongs
to `∃ℝ` if and only if there is an `ESO^0` sentence `ψ` such that `Fplus = {D ∈ F | D ⊨ ψ}`. -/
theorem theorem3_structures {F Fplus : Set (List Bool)} (hF : F ∈ ExistsR) (hSub : Fplus ⊆ F) :
    Fplus ∈ ExistsR ↔ ∃ ψ : ESO0Formula discreteSig,
      Fplus = {w | w ∈ F ∧ ψ.eval (DiscreteRStructure w)} := by
  constructor
  · intro hFp
    rw [ExistsR_eq_DiscreteESO0] at hFp
    obtain ⟨ψ, hψ⟩ := hFp
    refine ⟨ψ, Set.ext fun w => ?_⟩
    simp only [Set.mem_ofPred_eq, ← hψ w]
    exact ⟨fun hw => ⟨hSub hw, hw⟩, fun h => h.2⟩
  · rintro ⟨ψ, rfl⟩
    have hPsi : {w | ψ.eval (DiscreteRStructure w)} ∈ ExistsR := by
      rw [ExistsR_eq_DiscreteESO0]
      exact ⟨ψ, fun _ => Iff.rfl⟩
    exact inter_mem_ExistsR hF hPsi

end Papers.arxiv_2502_00680
