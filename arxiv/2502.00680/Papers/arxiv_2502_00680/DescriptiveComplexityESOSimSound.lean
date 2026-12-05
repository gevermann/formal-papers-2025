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


public import Papers.arxiv_2502_00680.DescriptiveComplexityESOSimDefs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Soundness of the `ESO^0` BSS Simulation for Theorem 3

This module proves the soundness direction (`simMatrix_sound`) of the `ESO^0` simulation formula
for polynomial-time oracle-free rational BSS machines, used in the reverse inclusion
`ExistsR ⊆ DiscreteESO0` of Theorem 3 (`satz:dkt-fuer-exr`) of Meer and Wurm (`arXiv:2502.00680`).

## Main results

* `Papers.arxiv_2502_00680.simMatrix_sound`: satisfaction of
  `wrapSimESO0 m M.numRegs (simMatrix M p m)` on `DiscreteRStructure w` yields a real witness
  accepted by `M` in `p.eval w.length` steps.
-/

public section

namespace Papers.arxiv_2502_00680

/-- Soundness of the `ESO^0` simulation formula for an oracle-free `RationalBSSMachine`. -/
theorem simMatrix_sound {M : RationalBSSMachine} (hfree : M.IsOracleFree)
    {p : Polynomial ℕ} {m : ℕ} (hm : 2 ≤ m) {w : List Bool} (hw : 2 ≤ w.length)
    (hpB : p.eval w.length + 2 ≤ w.length ^ m)
    (hnB : w.length + 2 ≤ w.length ^ m) :
    (wrapSimESO0 m M.numRegs (simMatrix M p m)).eval (DiscreteRStructure w) →
      ∃ z : List ℝ, M.toReal.AcceptsIn ∅ (bitsToReals w) z (p.eval w.length) := by
  have hn : 0 < w.length := by omega
  have hm1 : 1 ≤ m := by omega
  have hcast : ∀ {a b : ℕ} (hab : a = b) (f : Fin m → Fin a),
      tupleVal (fun i => Fin.cast hab (f i)) = tupleVal f := by
    intro a b hab f; subst hab; rfl
  rw [eval_wrapSimESO0]
  rintro ⟨Idx, PC, Head, Wit, Tape, Regs, hSat⟩
  have hOrd := hasStdOrder_simStruct w Idx PC Head Wit Tape Regs
  have hsz := simStruct_size w Idx PC Head Wit Tape Regs
  rw [eval_simMatrix_iff] at hSat
  obtain ⟨hIdxF, hInitF, hStepF, hAccF⟩ := hSat
  have hIdx : ∀ u : Fin m → Fin w.length, Idx u = (tupleVal u : ℝ) :=
    (eval_phiIdx_iff hn).mp hIdxF
  let z : List ℝ := List.ofFn fun i : Fin (w.length ^ m) => Wit (tupleOfVal hn m i.val)
  have hz_wit : ∀ j (hj : j < w.length ^ m),
      (BSSConfig.init (bitsToReals w) z).wit j = Wit (tupleOfVal hn m j) := by
    intro j hj
    rw [BSSConfig.init_wit_of_lt _ _ (by simpa [z] using hj)]
    simp [z]
  let pairTup (t h : Fin m → Fin w.length) : Fin (2 * m) → Fin w.length :=
    fun i => if hi : i.val < m then t ⟨i.val, hi⟩
      else h ⟨i.val - m, by have := i.isLt; omega⟩
  let inv (k : ℕ) (hk : k < w.length ^ m) : Prop :=
    let t := tupleOfVal hn m k
    let cfg := M.toReal.run ∅ (bitsToReals w) z k
    PC t = (stateCode M.code.length cfg : ℝ) ∧
    Head t = (cfg.head : ℝ) ∧
    (∀ r : Fin M.numRegs, Regs r t = cfg.regs r.val) ∧
    (∀ h : Fin m → Fin w.length, Tape (pairTup t h) = cfg.tape (tupleVal h))
  have hInv : ∀ k (hk : k < w.length ^ m), inv k hk := by
    intro k
    induction k with
    | zero =>
      intro hk
      let t0 := tupleOfVal hn m 0
      have ht0_tv : tupleVal t0 = 0 := tupleVal_tupleOfVal hn m 0 hk
      rw [eval_phiInit_iff] at hInitF
      have hI0 := hInitF (fun i => Fin.cast hsz.symm (t0 i))
      have happ0 : Fin.append (Fin.elim0 : Fin 0 → Fin (simStruct w Idx PC Head Wit Tape Regs).size)
          (fun i => Fin.cast hsz.symm (t0 i)) =
          fun i => Fin.cast hsz.symm (Fin.append Fin.elim0 t0 i) := by
        rw [← append_cast]; congr 1; funext i; exact Fin.elim0 i
      rw [happ0, evalFO0_foTupleIsMin hOrd] at hI0
      have hmin0 : tupleVal (fun i => FO0IdxTerm.eval (simStruct w Idx PC Head Wit Tape Regs)
          (fun j => Fin.cast hsz.symm (Fin.append Fin.elim0 t0 j))
          (tupleTerms (tupleBlock 0 m (by omega)) i)) = 0 := by
        have : (fun i => FO0IdxTerm.eval (simStruct w Idx PC Head Wit Tape Regs)
            (fun j => Fin.cast hsz.symm (Fin.append Fin.elim0 t0 j))
            (tupleTerms (tupleBlock 0 m (by omega)) i)) =
            fun i => Fin.cast hsz.symm (t0 i) := by
          funext i; simp
        rw [this, hcast, ht0_tv]
      obtain ⟨hPC0, hHd0, hRg0, hTp0, hTpIn, hTpHi⟩ := hI0 hmin0
      have ht0Eq : (fun i => Fin.append Fin.elim0 t0 (tupleBlock 0 m (by omega) i)) = t0 := by
        funext i; simp
      rw [eval_tPC, ht0Eq] at hPC0
      rw [eval_tHead, ht0Eq] at hHd0
      refine ⟨by rw [BSSMachine.run_zero, stateCode_of_halted_none (BSSConfig.init_halted _ _),
            BSSConfig.init_pc, Nat.zero_min, Nat.cast_zero]; exact hPC0,
        by rw [BSSMachine.run_zero, BSSConfig.init_head, Nat.cast_zero]; exact hHd0,
        fun r => ?_, fun h => ?_⟩
      · have hrr := hRg0 r
        rw [eval_tReg, ht0Eq] at hrr
        rw [BSSMachine.run_zero, BSSConfig.init_regs]
        exact hrr
      · let uLast := tupleOfVal hn m (w.length - 1)
        have huLast_tv : tupleVal uLast = w.length - 1 :=
          tupleVal_tupleOfVal hn m (w.length - 1) (by omega)
        by_cases hh0 : tupleVal h = 0
        · have h2 := hTp0 (fun i => Fin.cast hsz.symm (h i)) (fun i => Fin.cast hsz.symm (uLast i))
          have happ3 : Fin.append (Fin.append (fun j => Fin.cast hsz.symm
                (Fin.append Fin.elim0 t0 j)) (fun i => Fin.cast hsz.symm (h i)))
                (fun i => Fin.cast hsz.symm (uLast i)) =
              fun i => Fin.cast hsz.symm
                (Fin.append (Fin.append (Fin.append Fin.elim0 t0) h) uLast i) := by
            rw [append_cast, append_cast]
          rw [happ3] at h2
          simp only [evalFO0_foTupleIsMin hOrd, eval_foIsLastDigit hm1 hn, eval_tTape,
            eval_tIdx] at h2
          have hvt : (fun i => Fin.append (Fin.append (Fin.append Fin.elim0 t0) h) uLast
              (tupleBlock 0 m (by omega) i)) = t0 := by
            funext i
            have hix : tupleBlock (d := 0 + m + m + m) 0 m (by omega) i =
                Fin.castAdd m (Fin.castAdd m (Fin.natAdd 0 i)) := by ext; simp
            rw [hix, Fin.append_left, Fin.append_left, Fin.append_right]
          have hvh : (fun i => Fin.append (Fin.append (Fin.append Fin.elim0 t0) h) uLast
              (tupleBlock m m (by omega) i)) = h := by
            funext i
            have hix : tupleBlock (d := 0 + m + m + m) m m (by omega) i =
                Fin.castAdd m (Fin.natAdd (0 + m) i) := by ext; simp
            rw [hix, Fin.append_left, Fin.append_right]
          have hvu : (fun i => Fin.append (Fin.append (Fin.append Fin.elim0 t0) h) uLast
              (tupleBlock (2 * m) m (by omega) i)) = uLast := by
            funext i
            have hix : tupleBlock (d := 0 + m + m + m) (2 * m) m (by omega) i =
                Fin.natAdd (0 + m + m) i := by ext; simp; omega
            rw [hix, Fin.append_right]
          have h2' := h2 ⟨by
              have : (fun i => FO0IdxTerm.eval (simStruct w Idx PC Head Wit Tape Regs)
                  (fun j => Fin.cast hsz.symm
                    (Fin.append (Fin.append (Fin.append Fin.elim0 t0) h) uLast j))
                  (tupleTerms (tupleBlock m m (by omega)) i)) =
                  fun i => Fin.cast hsz.symm (h i) := by
                funext i; simp only [tupleTerms_apply, FO0IdxTerm.eval_var]
                congr 1; exact congrFun hvh i
              rw [this, hcast, hh0],
            by rw [hvu, huLast_tv]⟩
          rw [hvu, hIdx, huLast_tv] at h2'
          have htpEq : (fun i : Fin (2 * m) =>
              if hi : i.val < m then
                Fin.append (Fin.append (Fin.append Fin.elim0 t0) h) uLast
                  (tupleBlock 0 m (by omega) ⟨i.val, hi⟩)
              else
                Fin.append (Fin.append (Fin.append Fin.elim0 t0) h) uLast
                  (tupleBlock m m (by omega) ⟨i.val - m, by have := i.isLt; omega⟩)) =
              pairTup t0 h := by
            funext i; dsimp only [pairTup]; split_ifs with hi
            · exact congrFun hvt ⟨i.val, hi⟩
            · exact congrFun hvh ⟨i.val - m, by have := i.isLt; omega⟩
          rw [htpEq] at h2'
          rw [h2', BSSMachine.run_zero, hh0, BSSConfig.init_tape_zero, length_bitsToReals]
          have : ((w.length - 1 : ℕ) : ℝ) + 1 = (w.length : ℝ) := by
            rw [Nat.cast_sub (by omega)]; push_cast; ring
          exact this
        · by_cases hhLe : tupleVal h ≤ w.length
          · let idx : Fin w.length := ⟨tupleVal h - 1, by omega⟩
            let uDig := tupleOfVal hn m idx.val
            have huDig_tv : tupleVal uDig = idx.val :=
              tupleVal_tupleOfVal hn m idx.val (by omega)
            have h3 := hTpIn (Fin.cast hsz.symm idx) (fun i => Fin.cast hsz.symm (uDig i))
              (fun i => Fin.cast hsz.symm (h i))
            let ρBase := Fin.append (Fin.append (Fin.snoc (Fin.append Fin.elim0 t0) idx) uDig) h
            have happI : Fin.append (Fin.append (Fin.snoc
                  (fun j => Fin.cast hsz.symm (Fin.append Fin.elim0 t0 j))
                  (Fin.cast hsz.symm idx))
                  (fun i => Fin.cast hsz.symm (uDig i)))
                  (fun i => Fin.cast hsz.symm (h i)) =
                fun i => Fin.cast hsz.symm (ρBase i) := by
              have hsn : Fin.snoc (fun j => Fin.cast hsz.symm (Fin.append Fin.elim0 t0 j))
                  (Fin.cast hsz.symm idx) =
                  fun j => Fin.cast hsz.symm
                    (Fin.snoc (α := fun _ => Fin w.length) (Fin.append Fin.elim0 t0) idx j) := by
                funext j; refine Fin.lastCases ?_ (fun j' => ?_) j <;> simp
              rw [hsn, append_cast, append_cast]
            rw [happI] at h3
            simp only [eval_foIsSingleDigit hm1 hn, evalFO0_foTupleSucc hOrd] at h3
            have hvt : (fun i => ρBase (tupleBlock 0 m (by omega) i)) = t0 := by
              funext i; dsimp only [ρBase]
              have hix : tupleBlock (d := 0 + m + 1 + m + m) 0 m (by omega) i =
                  Fin.castAdd m (Fin.castAdd m (Fin.castSucc (Fin.natAdd 0 i))) := by
                ext; simp
              rw [hix, Fin.append_left, Fin.append_left, Fin.snoc_castSucc, Fin.append_right]
            have hvi : ρBase ⟨m, by omega⟩ = idx := by
              dsimp only [ρBase]
              have hix : (⟨m, by omega⟩ : Fin (0 + m + 1 + m + m)) =
                  Fin.castAdd m (Fin.castAdd m (Fin.last (0 + m))) := by ext; simp
              rw [hix, Fin.append_left, Fin.append_left, Fin.snoc_last]
            have hvu : (fun i => ρBase (tupleBlock (m + 1) m (by omega) i)) = uDig := by
              funext i; dsimp only [ρBase]
              have hix : tupleBlock (d := 0 + m + 1 + m + m) (m + 1) m (by omega) i =
                  Fin.castAdd m (Fin.natAdd (0 + m + 1) i) := by ext; simp
              rw [hix, Fin.append_left, Fin.append_right]
            have hvh : (fun i => ρBase (tupleBlock (m + 1 + m) m (by omega) i)) = h := by
              funext i; dsimp only [ρBase]
              have hix : tupleBlock (d := 0 + m + 1 + m + m) (m + 1 + m) m (by omega) i =
                  Fin.natAdd (0 + m + 1 + m) i := by ext; simp
              rw [hix, Fin.append_right]
            have h3' := h3 ⟨by rw [hvu, hvi, huDig_tv], by
              have h1' : (fun i => FO0IdxTerm.eval (simStruct w Idx PC Head Wit Tape Regs)
                  (fun j => Fin.cast hsz.symm (ρBase j))
                  (tupleTerms (tupleBlock (m + 1) m (by omega)) i)) =
                  fun i => Fin.cast hsz.symm (uDig i) := by
                funext i; simp only [tupleTerms_apply, FO0IdxTerm.eval_var]
                congr 1; exact congrFun hvu i
              have h2' : (fun i => FO0IdxTerm.eval (simStruct w Idx PC Head Wit Tape Regs)
                  (fun j => Fin.cast hsz.symm (ρBase j))
                  (tupleTerms (tupleBlock (m + 1 + m) m (by omega)) i)) =
                  fun i => Fin.cast hsz.symm (h i) := by
                funext i; simp only [tupleTerms_apply, FO0IdxTerm.eval_var]
                congr 1; exact congrFun hvh i
              rw [h1', h2', hcast, hcast, huDig_tv]; dsimp only [idx]; omega⟩
            simp only [eval_tTape, simStruct_rel0, Fin.val_cast, hvi] at h3'
            have htpEq : (fun i : Fin (2 * m) =>
                if hi : i.val < m then ρBase (tupleBlock 0 m (by omega) ⟨i.val, hi⟩)
                else ρBase (tupleBlock (m + 1 + m) m (by omega)
                  ⟨i.val - m, by have := i.isLt; omega⟩)) = pairTup t0 h := by
              funext i; dsimp only [pairTup]; split_ifs with hi
              · exact congrFun hvt ⟨i.val, hi⟩
              · exact congrFun hvh ⟨i.val - m, by have := i.isLt; omega⟩
            rw [htpEq] at h3'
            rw [BSSMachine.run_zero, BSSConfig.init_tape_apply]
            have hlt : tupleVal h - 1 < (bitsToReals w).length := by
              rw [length_bitsToReals]; omega
            simp only [hh0, ↓reduceIte, hlt, ↓reduceDIte, bitsToReals_getElem w hlt]
            cases hbit : w[tupleVal h - 1]'(by omega)
            · simpa using h3'.2 (by simp [idx, hbit])
            · simpa using h3'.1 hbit
          · have h2 := hTpHi (fun i => Fin.cast hsz.symm (h i))
              (fun i => Fin.cast hsz.symm (uLast i))
            have happ3 : Fin.append (Fin.append (fun j => Fin.cast hsz.symm
                  (Fin.append Fin.elim0 t0 j)) (fun i => Fin.cast hsz.symm (h i)))
                  (fun i => Fin.cast hsz.symm (uLast i)) =
                fun i => Fin.cast hsz.symm
                  (Fin.append (Fin.append (Fin.append Fin.elim0 t0) h) uLast i) := by
              rw [append_cast, append_cast]
            rw [happ3] at h2
            simp only [eval_foIsLastDigit hm1 hn, eval_tIdx, eval_tTape] at h2
            have hvt : (fun i => Fin.append (Fin.append (Fin.append Fin.elim0 t0) h) uLast
                (tupleBlock 0 m (by omega) i)) = t0 := by
              funext i
              have hix : tupleBlock (d := 0 + m + m + m) 0 m (by omega) i =
                  Fin.castAdd m (Fin.castAdd m (Fin.natAdd 0 i)) := by ext; simp
              rw [hix, Fin.append_left, Fin.append_left, Fin.append_right]
            have hvh : (fun i => Fin.append (Fin.append (Fin.append Fin.elim0 t0) h) uLast
                (tupleBlock m m (by omega) i)) = h := by
              funext i
              have hix : tupleBlock (d := 0 + m + m + m) m m (by omega) i =
                  Fin.castAdd m (Fin.natAdd (0 + m) i) := by ext; simp
              rw [hix, Fin.append_left, Fin.append_right]
            have hvu : (fun i => Fin.append (Fin.append (Fin.append Fin.elim0 t0) h) uLast
                (tupleBlock (2 * m) m (by omega) i)) = uLast := by
              funext i
              have hix : tupleBlock (d := 0 + m + m + m) (2 * m) m (by omega) i =
                  Fin.natAdd (0 + m + m) i := by ext; simp; omega
              rw [hix, Fin.append_right]
            rw [hvu, hvh, hIdx, hIdx, huLast_tv] at h2
            have hgt : ((w.length - 1 : ℕ) : ℝ) + 1 < (tupleVal h : ℝ) := by
              have hR : (w.length : ℝ) < (tupleVal h : ℝ) := Nat.cast_lt.mpr (by omega)
              rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith
            have h2' := h2 ⟨rfl, hgt⟩
            have htpEq : (fun i : Fin (2 * m) =>
                if hi : i.val < m then
                  Fin.append (Fin.append (Fin.append Fin.elim0 t0) h) uLast
                    (tupleBlock 0 m (by omega) ⟨i.val, hi⟩)
                else
                  Fin.append (Fin.append (Fin.append Fin.elim0 t0) h) uLast
                    (tupleBlock m m (by omega) ⟨i.val - m, by have := i.isLt; omega⟩)) =
                pairTup t0 h := by
              funext i; dsimp only [pairTup]; split_ifs with hi
              · exact congrFun hvt ⟨i.val, hi⟩
              · exact congrFun hvh ⟨i.val - m, by have := i.isLt; omega⟩
            rw [htpEq] at h2'
            rw [h2', BSSMachine.run_zero,
              BSSConfig.init_tape_of_gt _ _ (by rw [length_bitsToReals]; omega)]
    | succ k ih =>
      intro hk
      obtain ⟨hPCk, hHdk, hRgk, hTpk⟩ := ih (by omega)
      let tk := tupleOfVal hn m k
      let tk' := tupleOfVal hn m (k + 1)
      let cfg := M.toReal.run ∅ (bitsToReals w) z k
      change PC tk = (stateCode M.code.length cfg : ℝ) at hPCk
      change Head tk = (cfg.head : ℝ) at hHdk
      change ∀ r : Fin M.numRegs, Regs r tk = cfg.regs r.val at hRgk
      change ∀ h : Fin m → Fin w.length, Tape (pairTup tk h) = cfg.tape (tupleVal h) at hTpk
      have hHeadLe : cfg.head ≤ k := (M.toReal.head_and_qlen_le ∅ (bitsToReals w) z k).1
      rw [eval_phiStep_iff] at hStepF
      have hS2 := hStepF (fun i => Fin.cast hsz.symm (tk i)) (fun i => Fin.cast hsz.symm (tk' i))
      let ρ2 := Fin.append (Fin.append Fin.elim0 tk) tk'
      have happ2 : Fin.append (Fin.append
            (Fin.elim0 : Fin 0 → Fin (simStruct w Idx PC Head Wit Tape Regs).size)
            (fun i => Fin.cast hsz.symm (tk i))) (fun i => Fin.cast hsz.symm (tk' i)) =
          fun i => Fin.cast hsz.symm (ρ2 i) := by
        funext i
        refine Fin.addCases (fun i₁ => Fin.addCases (fun i₀ => Fin.elim0 i₀)
          (fun j => by simp only [ρ2, Fin.append_left, Fin.append_right]) i₁)
          (fun i₂ => by simp only [ρ2, Fin.append_right]) i
      have hvt : (fun i => ρ2 (tupleBlock 0 m (by omega) i)) = tk := by
        funext i; dsimp only [ρ2]
        have hix : tupleBlock (d := 0 + m + m) 0 m (by omega) i =
            Fin.castAdd m (Fin.natAdd 0 i) := by ext; simp
        rw [hix, Fin.append_left, Fin.append_right]
      have hvt' : (fun i => ρ2 (tupleBlock m m (by omega) i)) = tk' := by
        funext i; dsimp only [ρ2]
        have hix : tupleBlock (d := 0 + m + m) m m (by omega) i =
            Fin.natAdd (0 + m) i := by ext; simp
        rw [hix, Fin.append_right]
      rw [happ2] at hS2
      simp only [evalFO0_foTupleSucc hOrd] at hS2
      have hsuccOk : tupleVal (fun i => FO0IdxTerm.eval (simStruct w Idx PC Head Wit Tape Regs)
          (fun j => Fin.cast hsz.symm (ρ2 j))
          (tupleTerms (tupleBlock m m (by omega)) i)) =
          tupleVal (fun i => FO0IdxTerm.eval (simStruct w Idx PC Head Wit Tape Regs)
          (fun j => Fin.cast hsz.symm (ρ2 j))
          (tupleTerms (tupleBlock 0 m (by omega)) i)) + 1 := by
        have h1' : (fun i => FO0IdxTerm.eval (simStruct w Idx PC Head Wit Tape Regs)
            (fun j => Fin.cast hsz.symm (ρ2 j))
            (tupleTerms (tupleBlock 0 m (by omega)) i)) = fun i => Fin.cast hsz.symm (tk i) := by
          funext i; simp only [tupleTerms_apply, FO0IdxTerm.eval_var]; congr 1; exact congrFun hvt i
        have h2' : (fun i => FO0IdxTerm.eval (simStruct w Idx PC Head Wit Tape Regs)
            (fun j => Fin.cast hsz.symm (ρ2 j))
            (tupleTerms (tupleBlock m m (by omega)) i)) = fun i => Fin.cast hsz.symm (tk' i) := by
          funext i; simp only [tupleTerms_apply, FO0IdxTerm.eval_var]
          congr 1; exact congrFun hvt' i
        rw [h1', h2', hcast, hcast, tupleVal_tupleOfVal hn m k (by omega),
          tupleVal_tupleOfVal hn m (k + 1) hk]
      obtain ⟨hC0, hC1, hC2, hInstAll⟩ := hS2 hsuccOk
      have extractKeepTp : ∀ (hT : (tapeUnchanged m M.numRegs (tupleBlock 0 m (by omega))
          (tupleBlock m m (by omega))).eval (simStruct w Idx PC Head Wit Tape Regs)
            (fun j => Fin.cast hsz.symm (ρ2 j))),
          ∀ h : Fin m → Fin w.length, Tape (pairTup tk' h) = Tape (pairTup tk h) := by
        intro hT h
        rw [eval_tapeUnchanged_iff] at hT
        have hTh := hT (fun i => Fin.cast hsz.symm (h i))
        rw [append_cast, eval_tTape, eval_tTape] at hTh
        have h1 : (fun i : Fin (2 * m) =>
            if hi : i.val < m then
              Fin.append ρ2 h (Fin.castAdd m (tupleBlock m m (by omega) ⟨i.val, hi⟩))
            else Fin.append ρ2 h (tupleBlock (0 + m + m) m le_rfl
              ⟨i.val - m, by have := i.isLt; omega⟩)) = pairTup tk' h := by
          funext i; dsimp only [pairTup]; split_ifs with hi
          · rw [Fin.append_left]; exact congrFun hvt' ⟨i.val, hi⟩
          · have hix : tupleBlock (d := 0 + m + m + m) (0 + m + m) m le_rfl
                ⟨i.val - m, by have := i.isLt; omega⟩ =
                Fin.natAdd (0 + m + m) ⟨i.val - m, by have := i.isLt; omega⟩ := by
              ext; simp
            rw [hix, Fin.append_right]
        have h2 : (fun i : Fin (2 * m) =>
            if hi : i.val < m then
              Fin.append ρ2 h (Fin.castAdd m (tupleBlock 0 m (by omega) ⟨i.val, hi⟩))
            else Fin.append ρ2 h (tupleBlock (0 + m + m) m le_rfl
              ⟨i.val - m, by have := i.isLt; omega⟩)) = pairTup tk h := by
          funext i; dsimp only [pairTup]; split_ifs with hi
          · rw [Fin.append_left]; exact congrFun hvt ⟨i.val, hi⟩
          · have hix : tupleBlock (d := 0 + m + m + m) (0 + m + m) m le_rfl
                ⟨i.val - m, by have := i.isLt; omega⟩ =
                Fin.natAdd (0 + m + m) ⟨i.val - m, by have := i.isLt; omega⟩ := by
              ext; simp
            rw [hix, Fin.append_right]
        rw [h1, h2] at hTh
        exact hTh
      have extractKeepRg : ∀ (hR : (regsUnchanged m M.numRegs (tupleBlock 0 m (by omega))
          (tupleBlock m m (by omega))).eval (simStruct w Idx PC Head Wit Tape Regs)
            (fun j => Fin.cast hsz.symm (ρ2 j))),
          ∀ r : Fin M.numRegs, Regs r tk' = Regs r tk := by
        intro hR r
        rw [eval_regsUnchanged_iff] at hR
        simpa only [eval_tReg, hvt, hvt'] using hR r
      have extractExceptRg : ∀ {dst : ℕ} (hR : (regsExcept m M.numRegs (tupleBlock 0 m (by omega))
          (tupleBlock m m (by omega)) dst).eval (simStruct w Idx PC Head Wit Tape Regs)
            (fun j => Fin.cast hsz.symm (ρ2 j))),
          ∀ r : Fin M.numRegs, r.val ≠ dst → Regs r tk' = Regs r tk := by
        intro dst hR r hr
        rw [eval_regsExcept_iff] at hR
        simpa only [eval_tReg, hvt, hvt'] using hR r hr
      have extractUpdRg : ∀ {dst : ℕ} {val : FO0NumTerm (simSig m M.numRegs) (0 + m + m)}
          (hR : (regsUpdate m M.numRegs (tupleBlock 0 m (by omega))
            (tupleBlock m m (by omega)) dst val).eval (simStruct w Idx PC Head Wit Tape Regs)
              (fun j => Fin.cast hsz.symm (ρ2 j))),
          ∀ r : Fin M.numRegs, Regs r tk' = if r.val = dst then
            val.eval (simStruct w Idx PC Head Wit Tape Regs) (fun j => Fin.cast hsz.symm (ρ2 j))
          else Regs r tk := by
        intro dst val hR r
        rw [eval_regsUpdate_iff] at hR
        have hrr := hR r
        split_ifs at hrr with heq
        · simp only [heq, ↓reduceIte, eval_tReg, hvt'] at hrr ⊢
          exact hrr
        · simp only [heq, ↓reduceIte, eval_tReg, hvt, hvt'] at hrr ⊢
          exact hrr
      dsimp only [inv]
      rw [BSSMachine.run_succ]
      change PC tk' = (stateCode M.code.length (M.toReal.step ∅ cfg) : ℝ) ∧
        Head tk' = ((M.toReal.step ∅ cfg).head : ℝ) ∧
        (∀ r : Fin M.numRegs, Regs r tk' = (M.toReal.step ∅ cfg).regs r.val) ∧
        (∀ h : Fin m → Fin w.length, Tape (pairTup tk' h) = (M.toReal.step ∅ cfg).tape (tupleVal h))
      cases hHalt : cfg.halted with
      | some b =>
        rw [BSSMachine.step_of_halted hHalt]
        cases b with
        | true =>
          rw [eval_tPC, hvt] at hC1
          have hpcEq : PC tk = (M.code.length : ℝ) + 1 := by
            rw [hPCk, stateCode_of_halted_true hHalt]; push_cast; rfl
          obtain ⟨h1, h2, h3, h4⟩ := hC1 hpcEq
          rw [eval_tPC, hvt'] at h1
          rw [eval_tHead, eval_tHead, hvt, hvt'] at h2
          refine ⟨by rw [h1, stateCode_of_halted_true hHalt]; push_cast; rfl, by rw [h2, hHdk],
            fun r => by rw [extractKeepRg h3 r, hRgk r],
            fun h => by rw [extractKeepTp h4 h, hTpk h]⟩
        | false =>
          rw [eval_tPC, hvt] at hC2
          have hpcEq : PC tk = (M.code.length : ℝ) + 2 := by
            rw [hPCk, stateCode_of_halted_false hHalt]; push_cast; rfl
          obtain ⟨h1, h2, h3, h4⟩ := hC2 hpcEq
          rw [eval_tPC, hvt'] at h1
          rw [eval_tHead, eval_tHead, hvt, hvt'] at h2
          refine ⟨by rw [h1, stateCode_of_halted_false hHalt]; push_cast; rfl, by rw [h2, hHdk],
            fun r => by rw [extractKeepRg h3 r, hRgk r],
            fun h => by rw [extractKeepTp h4 h, hTpk h]⟩
      | none =>
        by_cases hpcLt : cfg.pc < M.code.length
        · have hMemZip : (M.code[cfg.pc]'hpcLt, cfg.pc) ∈ M.code.zipIdx := by
            rw [List.mem_iff_getElem]
            exact ⟨cfg.pc, by simp [hpcLt], by simp⟩
          have hInstF := hInstAll _ hMemZip
          rw [eval_tPC, hvt] at hInstF
          have hpcEq : PC tk = (cfg.pc : ℝ) := by
            rw [hPCk, stateCode_of_halted_none hHalt, Nat.min_eq_left hpcLt.le]
          have hbody := hInstF hpcEq
          have hCodeAt : M.toReal.code[cfg.pc]? =
              some ((M.code[cfg.pc]'hpcLt).map ((↑) : ℚ → ℝ)) := by
            rw [BSSMachine.toReal_code_getElem?, List.getElem?_eq_getElem hpcLt, Option.map_some]
          have hMaxReg : (M.code[cfg.pc]'hpcLt).maxReg < M.numRegs :=
            M.maxReg_lt_numRegs (List.getElem_mem hpcLt)
          have hInstFree : (M.code[cfg.pc]'hpcLt).IsOracleFree :=
            hfree _ (List.getElem_mem hpcLt)
          generalize hgi : M.code[cfg.pc]'hpcLt = inst at hbody hCodeAt hMaxReg hInstFree
          cases inst with
          | const dst c next =>
            rw [BSSMachine.step_const hHalt (by simpa using hCodeAt)]
            rw [instrFormula_const] at hbody
            simp only [FO0Formula.eval_bigAnd, List.mem_cons, List.not_mem_nil,
              or_false, forall_eq_or_imp, forall_eq] at hbody
            obtain ⟨h1, h2, h3, h4⟩ := hbody
            simp only [FO0Formula.eval_numEq, eval_tPC, eval_tHead, hvt, hvt',
              FO0NumTerm.eval_rat] at h1 h2
            refine ⟨by rw [stateCode_of_halted_none (by exact hHalt), h1]; simp, by simp [h2, hHdk],
              fun r => ?_, fun h => by simp [extractKeepTp h4 h, hTpk h]⟩
            have hur := extractUpdRg h3 r
            simp only [FO0NumTerm.eval_rat] at hur
            rw [hur]; simp only [Function.update]
            by_cases hr : r.val = dst <;> simp [hr, hRgk r]
          | copy dst src next =>
            have hsrc : src < M.numRegs := by simp at hMaxReg; omega
            rw [BSSMachine.step_copy hHalt (by simpa using hCodeAt)]
            rw [instrFormula_copy] at hbody
            simp only [FO0Formula.eval_bigAnd, List.mem_cons, List.not_mem_nil,
              or_false, forall_eq_or_imp, forall_eq] at hbody
            obtain ⟨h1, h2, h3, h4⟩ := hbody
            simp only [FO0Formula.eval_numEq, eval_tPC, eval_tHead, hvt, hvt',
              FO0NumTerm.eval_rat] at h1 h2
            refine ⟨by rw [stateCode_of_halted_none (by exact hHalt), h1]; simp, by simp [h2, hHdk],
              fun r => ?_, fun h => by simp [extractKeepTp h4 h, hTpk h]⟩
            have hur := extractUpdRg h3 r
            rw [eval_regTermAt hsrc, hvt, hRgk ⟨src, hsrc⟩] at hur
            rw [hur]; simp only [Function.update]
            by_cases hr : r.val = dst <;> simp [hr, hRgk r]
          | add dst a b next =>
            have ha : a < M.numRegs := by simp at hMaxReg; omega
            have hb : b < M.numRegs := by simp at hMaxReg; omega
            rw [BSSMachine.step_add hHalt (by simpa using hCodeAt)]
            rw [instrFormula_add] at hbody
            simp only [FO0Formula.eval_bigAnd, List.mem_cons, List.not_mem_nil,
              or_false, forall_eq_or_imp, forall_eq] at hbody
            obtain ⟨h1, h2, h3, h4⟩ := hbody
            simp only [FO0Formula.eval_numEq, eval_tPC, eval_tHead, hvt, hvt',
              FO0NumTerm.eval_rat] at h1 h2
            refine ⟨by rw [stateCode_of_halted_none (by exact hHalt), h1]; simp, by simp [h2, hHdk],
              fun r => ?_, fun h => by simp [extractKeepTp h4 h, hTpk h]⟩
            have hur := extractUpdRg h3 r
            simp only [FO0NumTerm.eval_add, eval_regTermAt ha, eval_regTermAt hb, hvt,
              hRgk ⟨a, ha⟩, hRgk ⟨b, hb⟩] at hur
            rw [hur]; simp only [Function.update]
            by_cases hr : r.val = dst <;> simp [hr, hRgk r]
          | sub dst a b next =>
            have ha : a < M.numRegs := by simp at hMaxReg; omega
            have hb : b < M.numRegs := by simp at hMaxReg; omega
            rw [BSSMachine.step_sub hHalt (by simpa using hCodeAt)]
            rw [instrFormula_sub] at hbody
            simp only [FO0Formula.eval_bigAnd, List.mem_cons, List.not_mem_nil,
              or_false, forall_eq_or_imp, forall_eq] at hbody
            obtain ⟨h1, h2, h3, h4⟩ := hbody
            simp only [FO0Formula.eval_numEq, eval_tPC, eval_tHead, hvt, hvt',
              FO0NumTerm.eval_rat] at h1 h2
            refine ⟨by rw [stateCode_of_halted_none (by exact hHalt), h1]; simp, by simp [h2, hHdk],
              fun r => ?_, fun h => by simp [extractKeepTp h4 h, hTpk h]⟩
            have hur := extractUpdRg h3 r
            simp only [FO0NumTerm.eval_sub, eval_regTermAt ha, eval_regTermAt hb, hvt,
              hRgk ⟨a, ha⟩, hRgk ⟨b, hb⟩] at hur
            rw [hur]; simp only [Function.update]
            by_cases hr : r.val = dst <;> simp [hr, hRgk r]
          | mul dst a b next =>
            have ha : a < M.numRegs := by simp at hMaxReg; omega
            have hb : b < M.numRegs := by simp at hMaxReg; omega
            rw [BSSMachine.step_mul hHalt (by simpa using hCodeAt)]
            rw [instrFormula_mul] at hbody
            simp only [FO0Formula.eval_bigAnd, List.mem_cons, List.not_mem_nil,
              or_false, forall_eq_or_imp, forall_eq] at hbody
            obtain ⟨h1, h2, h3, h4⟩ := hbody
            simp only [FO0Formula.eval_numEq, eval_tPC, eval_tHead, hvt, hvt',
              FO0NumTerm.eval_rat] at h1 h2
            refine ⟨by rw [stateCode_of_halted_none (by exact hHalt), h1]; simp, by simp [h2, hHdk],
              fun r => ?_, fun h => by simp [extractKeepTp h4 h, hTpk h]⟩
            have hur := extractUpdRg h3 r
            simp only [FO0NumTerm.eval_mul, eval_regTermAt ha, eval_regTermAt hb, hvt,
              hRgk ⟨a, ha⟩, hRgk ⟨b, hb⟩] at hur
            rw [hur]; simp only [Function.update]
            by_cases hr : r.val = dst <;> simp [hr, hRgk r]
          | div dst a b next =>
            have hdst : dst < M.numRegs := by simp at hMaxReg; omega
            have ha : a < M.numRegs := by simp at hMaxReg; omega
            have hb : b < M.numRegs := by simp at hMaxReg; omega
            rw [BSSMachine.step_div hHalt (by simpa using hCodeAt)]
            rw [instrFormula_div] at hbody
            simp only [FO0Formula.eval_and, FO0Formula.eval_imp, FO0Formula.eval_not,
              FO0Formula.eval_numEq, eval_regTermAt hb, hvt, hRgk ⟨b, hb⟩,
              FO0NumTerm.eval_rat, Rat.cast_zero] at hbody
            by_cases hbz : cfg.regs b = 0
            · simp only [hbz, ↓reduceIte]
              have hb0 := hbody.1 hbz
              simp only [FO0Formula.eval_bigAnd, List.mem_cons, List.not_mem_nil, or_false,
                forall_eq_or_imp, forall_eq] at hb0
              obtain ⟨h1, h2, h3, h4⟩ := hb0
              simp only [FO0Formula.eval_numEq, eval_tPC, eval_tHead, hvt, hvt',
                FO0NumTerm.eval_rat, Rat.cast_add, Rat.cast_natCast, Rat.cast_ofNat] at h1 h2
              refine ⟨by rw [h1, stateCode_of_halted_false rfl]; push_cast; rfl, by rw [h2, hHdk],
                fun r => by rw [extractKeepRg h3 r, hRgk r],
                fun h => by rw [extractKeepTp h4 h, hTpk h]⟩
            · simp only [hbz, ↓reduceIte]
              have hb1 := hbody.2 hbz
              simp only [FO0Formula.eval_bigAnd, List.mem_cons, List.not_mem_nil, or_false,
                forall_eq_or_imp, forall_eq] at hb1
              obtain ⟨h1, h2, h3, h4, h5⟩ := hb1
              simp only [FO0Formula.eval_numEq, eval_tPC, eval_tHead, FO0NumTerm.eval_rat,
                FO0NumTerm.eval_mul, eval_regTermAt hdst, eval_regTermAt ha, eval_regTermAt hb,
                hvt, hvt', hRgk ⟨a, ha⟩, hRgk ⟨b, hb⟩] at h1 h2 h3
              refine ⟨by rw [stateCode_of_halted_none (by exact hHalt), h1]; simp, by rw [h2, hHdk],
                fun r => ?_, fun h => by rw [extractKeepTp h5 h, hTpk h]⟩
              by_cases hr : r.val = dst
              · have hreq : r = ⟨dst, hdst⟩ := Fin.ext hr
                subst hreq
                simp only [Function.update_self]
                exact (eq_div_iff hbz).mpr h3
              · simp only [Function.update_of_ne hr]
                rw [extractExceptRg h4 r hr, hRgk r]
          | load dst next =>
            have hdst : dst < M.numRegs := by simp at hMaxReg; omega
            rw [BSSMachine.step_load hHalt (by simpa using hCodeAt)]
            rw [instrFormula_load] at hbody
            simp only [FO0Formula.eval_bigAnd, List.mem_cons, List.not_mem_nil,
              or_false, forall_eq_or_imp, forall_eq] at hbody
            obtain ⟨h1, h2, h3, h4, h5⟩ := hbody
            simp only [FO0Formula.eval_numEq, eval_tPC, eval_tHead, hvt, hvt',
              FO0NumTerm.eval_rat] at h1 h2
            refine ⟨by rw [stateCode_of_halted_none (by exact hHalt), h1]; simp, by simp [h2, hHdk],
              fun r => ?_, fun h => by simp [extractKeepTp h5 h, hTpk h]⟩
            by_cases hr : r.val = dst
            · have hreq : r = ⟨dst, hdst⟩ := Fin.ext hr
              subst hreq
              simp only [Function.update_self]
              rw [FO0Formula.eval_forallTuple] at h4
              let hHd := tupleOfVal hn m cfg.head
              have h4h := h4 (fun i => Fin.cast hsz.symm (hHd i))
              rw [append_cast] at h4h
              simp only [FO0Formula.eval_imp, FO0Formula.eval_numEq, eval_tIdx, eval_tHead,
                eval_regTermAt hdst, eval_tTape] at h4h
              have hvh : (fun i => Fin.append ρ2 hHd (tupleBlock (0 + m + m) m le_rfl i)) =
                  hHd := by
                funext i
                have hix : tupleBlock (d := 0 + m + m + m) (0 + m + m) m le_rfl i =
                    Fin.natAdd (0 + m + m) i := by ext; simp
                rw [hix, Fin.append_right]
              have hvtL : (fun i => Fin.append ρ2 hHd
                  (Fin.castAdd m (tupleBlock 0 m (by omega) i))) = tk := by
                funext i; rw [Fin.append_left]; exact congrFun hvt i
              have hvt'L : (fun i => Fin.append ρ2 hHd
                  (Fin.castAdd m (tupleBlock m m (by omega) i))) = tk' := by
                funext i; rw [Fin.append_left]; exact congrFun hvt' i
              rw [hvh, hvtL, hvt'L, hIdx, tupleVal_tupleOfVal hn m cfg.head (by omega), hHdk]
                at h4h
              have hres := h4h rfl
              have htpEq : (fun i : Fin (2 * m) =>
                  if hi : i.val < m then
                    Fin.append ρ2 hHd (Fin.castAdd m (tupleBlock 0 m (by omega) ⟨i.val, hi⟩))
                  else Fin.append ρ2 hHd (tupleBlock (0 + m + m) m le_rfl
                    ⟨i.val - m, by have := i.isLt; omega⟩)) = pairTup tk hHd := by
                funext i; dsimp only [pairTup]; split_ifs with hi
                · exact congrFun hvtL ⟨i.val, hi⟩
                · exact congrFun hvh ⟨i.val - m, by have := i.isLt; omega⟩
              rw [htpEq, hTpk hHd, tupleVal_tupleOfVal hn m cfg.head (by omega)] at hres
              exact hres
            · simp only [Function.update_of_ne hr]
              rw [extractExceptRg h3 r hr, hRgk r]
          | loadWitness dst next =>
            have hdst : dst < M.numRegs := by simp at hMaxReg; omega
            rw [BSSMachine.step_loadWitness hHalt (by simpa using hCodeAt)]
            rw [instrFormula_loadWitness] at hbody
            simp only [FO0Formula.eval_bigAnd, List.mem_cons, List.not_mem_nil,
              or_false, forall_eq_or_imp, forall_eq] at hbody
            obtain ⟨h1, h2, h3, h4, h5⟩ := hbody
            simp only [FO0Formula.eval_numEq, eval_tPC, eval_tHead, hvt, hvt',
              FO0NumTerm.eval_rat] at h1 h2
            refine ⟨by rw [stateCode_of_halted_none (by exact hHalt), h1]; simp, by simp [h2, hHdk],
              fun r => ?_, fun h => by simp [extractKeepTp h5 h, hTpk h]⟩
            by_cases hr : r.val = dst
            · have hreq : r = ⟨dst, hdst⟩ := Fin.ext hr
              subst hreq
              simp only [Function.update_self]
              rw [FO0Formula.eval_forallTuple] at h4
              let hHd := tupleOfVal hn m cfg.head
              have h4h := h4 (fun i => Fin.cast hsz.symm (hHd i))
              rw [append_cast] at h4h
              simp only [FO0Formula.eval_imp, FO0Formula.eval_numEq, eval_tIdx, eval_tHead,
                eval_regTermAt hdst, eval_tWit] at h4h
              have hvh : (fun i => Fin.append ρ2 hHd (tupleBlock (0 + m + m) m le_rfl i)) =
                  hHd := by
                funext i
                have hix : tupleBlock (d := 0 + m + m + m) (0 + m + m) m le_rfl i =
                    Fin.natAdd (0 + m + m) i := by ext; simp
                rw [hix, Fin.append_right]
              have hvtL : (fun i => Fin.append ρ2 hHd
                  (Fin.castAdd m (tupleBlock 0 m (by omega) i))) = tk := by
                funext i; rw [Fin.append_left]; exact congrFun hvt i
              have hvt'L : (fun i => Fin.append ρ2 hHd
                  (Fin.castAdd m (tupleBlock m m (by omega) i))) = tk' := by
                funext i; rw [Fin.append_left]; exact congrFun hvt' i
              rw [hvh, hvtL, hvt'L, hIdx, tupleVal_tupleOfVal hn m cfg.head (by omega), hHdk]
                at h4h
              have hres := h4h rfl
              rw [hres, ← hz_wit cfg.head (by omega)]
              exact (congrFun (M.toReal.run_wit ∅ (bitsToReals w) z k) cfg.head).symm
            · simp only [Function.update_of_ne hr]
              rw [extractExceptRg h3 r hr, hRgk r]
          | store r next =>
            have hr : r < M.numRegs := by simp at hMaxReg; omega
            rw [BSSMachine.step_store hHalt (by simpa using hCodeAt)]
            rw [instrFormula_store] at hbody
            simp only [FO0Formula.eval_bigAnd, List.mem_cons, List.not_mem_nil,
              or_false, forall_eq_or_imp, forall_eq] at hbody
            obtain ⟨h1, h2, h3, h4⟩ := hbody
            simp only [FO0Formula.eval_numEq, eval_tPC, eval_tHead, hvt, hvt',
              FO0NumTerm.eval_rat] at h1 h2
            refine ⟨by rw [stateCode_of_halted_none (by exact hHalt), h1]; simp, by simp [h2, hHdk],
              fun r' => by simp [extractKeepRg h3 r', hRgk r'], fun h => ?_⟩
            rw [FO0Formula.eval_forallTuple] at h4
            have h4h := h4 (fun i => Fin.cast hsz.symm (h i))
            rw [append_cast] at h4h
            simp only [FO0Formula.eval_and, FO0Formula.eval_imp, FO0Formula.eval_not,
              FO0Formula.eval_numEq, eval_tIdx, eval_tHead, eval_tTape, eval_regTermAt hr] at h4h
            have hvh : (fun i => Fin.append ρ2 h (tupleBlock (0 + m + m) m le_rfl i)) = h := by
              funext i
              have hix : tupleBlock (d := 0 + m + m + m) (0 + m + m) m le_rfl i =
                  Fin.natAdd (0 + m + m) i := by ext; simp
              rw [hix, Fin.append_right]
            have hvtL : (fun i => Fin.append ρ2 h
                (Fin.castAdd m (tupleBlock 0 m (by omega) i))) = tk := by
              funext i; rw [Fin.append_left]; exact congrFun hvt i
            have hvt'L : (fun i => Fin.append ρ2 h
                (Fin.castAdd m (tupleBlock m m (by omega) i))) = tk' := by
              funext i; rw [Fin.append_left]; exact congrFun hvt' i
            have htp1 : (fun i : Fin (2 * m) =>
                if hi : i.val < m then
                  Fin.append ρ2 h (Fin.castAdd m (tupleBlock m m (by omega) ⟨i.val, hi⟩))
                else Fin.append ρ2 h (tupleBlock (0 + m + m) m le_rfl
                  ⟨i.val - m, by have := i.isLt; omega⟩)) = pairTup tk' h := by
              funext i; dsimp only [pairTup]; split_ifs with hi
              · exact congrFun hvt'L ⟨i.val, hi⟩
              · exact congrFun hvh ⟨i.val - m, by have := i.isLt; omega⟩
            have htp0 : (fun i : Fin (2 * m) =>
                if hi : i.val < m then
                  Fin.append ρ2 h (Fin.castAdd m (tupleBlock 0 m (by omega) ⟨i.val, hi⟩))
                else Fin.append ρ2 h (tupleBlock (0 + m + m) m le_rfl
                  ⟨i.val - m, by have := i.isLt; omega⟩)) = pairTup tk h := by
              funext i; dsimp only [pairTup]; split_ifs with hi
              · exact congrFun hvtL ⟨i.val, hi⟩
              · exact congrFun hvh ⟨i.val - m, by have := i.isLt; omega⟩
            rw [hvh, hvtL, hIdx, hHdk, htp1, htp0, hRgk ⟨r, hr⟩, hTpk h] at h4h
            by_cases hheq : tupleVal h = cfg.head
            · dsimp only; rw [hheq, Function.update_self]
              exact h4h.1 (by rw [hheq])
            · dsimp only; rw [Function.update_of_ne hheq]
              exact h4h.2 (by exact_mod_cast hheq)
          | moveLeft next =>
            rw [BSSMachine.step_moveLeft hHalt (by simpa using hCodeAt)]
            rw [instrFormula_moveLeft] at hbody
            simp only [FO0Formula.eval_bigAnd, List.mem_cons, List.not_mem_nil,
              or_false, forall_eq_or_imp, forall_eq] at hbody
            obtain ⟨h1, h2, h3, h4⟩ := hbody
            simp only [FO0Formula.eval_or, FO0Formula.eval_and, FO0Formula.eval_numEq,
              FO0Formula.eval_numLt, eval_tPC, eval_tHead, hvt, hvt', FO0NumTerm.eval_rat,
              FO0NumTerm.eval_sub, Rat.cast_zero, Rat.cast_one, hHdk] at h1 h2
            refine ⟨by rw [stateCode_of_halted_none (by exact hHalt), h1]; simp, ?_,
              fun r => by simp [extractKeepRg h3 r, hRgk r],
              fun h => by simp [extractKeepTp h4 h, hTpk h]⟩
            rcases h2 with ⟨hc0, hh'⟩ | ⟨hcpos, hh'⟩
            · have hc0' : cfg.head = 0 := by exact_mod_cast hc0
              rw [hh', hc0']; simp
            · have hpos : 0 < cfg.head := by exact_mod_cast hcpos
              rw [hh', Nat.cast_sub hpos]; simp
          | moveRight next =>
            rw [BSSMachine.step_moveRight hHalt (by simpa using hCodeAt)]
            rw [instrFormula_moveRight] at hbody
            simp only [FO0Formula.eval_bigAnd, List.mem_cons, List.not_mem_nil,
              or_false, forall_eq_or_imp, forall_eq] at hbody
            obtain ⟨h1, h2, h3, h4⟩ := hbody
            simp only [FO0Formula.eval_numEq, eval_tPC, eval_tHead, hvt, hvt', FO0NumTerm.eval_rat,
              FO0NumTerm.eval_add, Rat.cast_one, hHdk] at h1 h2
            refine ⟨by rw [stateCode_of_halted_none (by exact hHalt), h1]; simp,
              by simp [h2, Nat.cast_add],
              fun r => by simp [extractKeepRg h3 r, hRgk r],
              fun h => by simp [extractKeepTp h4 h, hTpk h]⟩
          | branchGe r nextGe nextLt =>
            have hr : r < M.numRegs := by simp at hMaxReg; omega
            rw [BSSMachine.step_branchGe hHalt (by simpa using hCodeAt)]
            rw [instrFormula_branchGe] at hbody
            simp only [FO0Formula.eval_bigAnd, List.mem_cons, List.not_mem_nil,
              or_false, forall_eq_or_imp, forall_eq] at hbody
            obtain ⟨h1, h2, h3, h4⟩ := hbody
            simp only [FO0Formula.eval_or, FO0Formula.eval_and, FO0Formula.eval_numLe,
              FO0Formula.eval_numLt, FO0Formula.eval_numEq, eval_tPC, eval_tHead, eval_regTermAt hr,
              hvt, hvt', FO0NumTerm.eval_rat, Rat.cast_zero, hRgk ⟨r, hr⟩] at h1 h2
            refine ⟨?_, by simp [h2, hHdk],
              fun r' => by simp [extractKeepRg h3 r', hRgk r'],
              fun h => by simp [extractKeepTp h4 h, hTpk h]⟩
            rw [stateCode_of_halted_none (by exact hHalt)]
            rcases h1 with ⟨hge, hpc'⟩ | ⟨hlt, hpc'⟩
            · simp [hge, hpc']
            · simp [not_le.mpr hlt, hpc']
          | queryClear next =>
            rw [BSSMachine.step_queryClear hHalt (by simpa using hCodeAt)]
            rw [instrFormula_queryClear] at hbody
            simp only [FO0Formula.eval_bigAnd, List.mem_cons, List.not_mem_nil,
              or_false, forall_eq_or_imp, forall_eq] at hbody
            obtain ⟨h1, h2, h3, h4⟩ := hbody
            simp only [FO0Formula.eval_numEq, eval_tPC, eval_tHead, hvt, hvt',
              FO0NumTerm.eval_rat] at h1 h2
            refine ⟨by rw [stateCode_of_halted_none (by exact hHalt), h1]; simp, by simp [h2, hHdk],
              fun r => by simp [extractKeepRg h3 r, hRgk r],
              fun h => by simp [extractKeepTp h4 h, hTpk h]⟩
          | queryPush r next =>
            rw [BSSMachine.step_queryPush hHalt (by simpa using hCodeAt)]
            rw [instrFormula_queryPush] at hbody
            simp only [FO0Formula.eval_bigAnd, List.mem_cons, List.not_mem_nil,
              or_false, forall_eq_or_imp, forall_eq] at hbody
            obtain ⟨h1, h2, h3, h4⟩ := hbody
            simp only [FO0Formula.eval_numEq, eval_tPC, eval_tHead, hvt, hvt',
              FO0NumTerm.eval_rat] at h1 h2
            refine ⟨by rw [stateCode_of_halted_none (by exact hHalt), h1]; simp, by simp [h2, hHdk],
              fun r => by simp [extractKeepRg h3 r, hRgk r],
              fun h => by simp [extractKeepTp h4 h, hTpk h]⟩
          | queryOracle _ _ => exact False.elim hInstFree
          | accept =>
            rw [BSSMachine.step_accept hHalt (by simpa using hCodeAt)]
            rw [instrFormula_accept] at hbody
            simp only [FO0Formula.eval_bigAnd, List.mem_cons, List.not_mem_nil,
              or_false, forall_eq_or_imp, forall_eq] at hbody
            obtain ⟨h1, h2, h3, h4⟩ := hbody
            simp only [FO0Formula.eval_numEq, eval_tPC, eval_tHead, hvt, hvt', FO0NumTerm.eval_rat,
              Rat.cast_add, Rat.cast_natCast, Rat.cast_one] at h1 h2
            refine ⟨by rw [stateCode_of_halted_true rfl, h1]; push_cast; rfl, by simp [h2, hHdk],
              fun r => by simp [extractKeepRg h3 r, hRgk r],
              fun h => by simp [extractKeepTp h4 h, hTpk h]⟩
          | reject =>
            rw [BSSMachine.step_reject hHalt (by simpa using hCodeAt)]
            rw [instrFormula_reject] at hbody
            simp only [FO0Formula.eval_bigAnd, List.mem_cons, List.not_mem_nil,
              or_false, forall_eq_or_imp, forall_eq] at hbody
            obtain ⟨h1, h2, h3, h4⟩ := hbody
            simp only [FO0Formula.eval_numEq, eval_tPC, eval_tHead, hvt, hvt', FO0NumTerm.eval_rat,
              Rat.cast_add, Rat.cast_natCast, Rat.cast_ofNat] at h1 h2
            refine ⟨by rw [stateCode_of_halted_false rfl, h1]; push_cast; rfl, by simp [h2, hHdk],
              fun r => by simp [extractKeepRg h3 r, hRgk r],
              fun h => by simp [extractKeepTp h4 h, hTpk h]⟩
        · rw [eval_tPC, hvt] at hC0
          have hpcEq : PC tk = (M.code.length : ℝ) := by
            rw [hPCk, stateCode_of_halted_none hHalt, Nat.min_eq_right (not_lt.mp hpcLt)]
          obtain ⟨h1, h2, h3, h4⟩ := hC0 hpcEq
          rw [eval_tPC, hvt'] at h1
          rw [eval_tHead, eval_tHead, hvt, hvt'] at h2
          have hNone : M.toReal.code[cfg.pc]? = none :=
            List.getElem?_eq_none (by rw [BSSMachine.toReal_code_length]; omega)
          rw [BSSMachine.step_of_none hHalt hNone]
          refine ⟨by rw [h1, stateCode_of_halted_false rfl]; push_cast; rfl, by rw [h2, hHdk],
            fun r => by rw [extractKeepRg h3 r, hRgk r],
            fun h => by rw [extractKeepTp h4 h, hTpk h]⟩
  -- Extract acceptance at `k = p.eval w.length < w.length ^ m`.
  let tP := tupleOfVal hn m (p.eval w.length)
  let uLast := tupleOfVal hn m (w.length - 1)
  rw [eval_phiAcc_iff] at hAccF
  have hA2 := hAccF (fun i => Fin.cast hsz.symm (tP i)) (fun i => Fin.cast hsz.symm (uLast i))
  let ρA := Fin.append (Fin.append Fin.elim0 tP) uLast
  have happA : Fin.append (Fin.append
        (Fin.elim0 : Fin 0 → Fin (simStruct w Idx PC Head Wit Tape Regs).size)
        (fun i => Fin.cast hsz.symm (tP i))) (fun i => Fin.cast hsz.symm (uLast i)) =
      fun i => Fin.cast hsz.symm (ρA i) := by
    funext i
    refine Fin.addCases (fun i₁ => Fin.addCases (fun i₀ => Fin.elim0 i₀)
      (fun j => by simp only [ρA, Fin.append_left, Fin.append_right]) i₁)
      (fun i₂ => by simp only [ρA, Fin.append_right]) i
  have hvtA : (fun i => ρA (tupleBlock 0 m (by omega) i)) = tP := by
    funext i; dsimp only [ρA]
    have hix : tupleBlock (d := 0 + m + m) 0 m (by omega) i =
        Fin.castAdd m (Fin.natAdd 0 i) := by ext; simp
    rw [hix, Fin.append_left, Fin.append_right]
  have hvuA : (fun i => ρA (tupleBlock m m (by omega) i)) = uLast := by
    funext i; dsimp only [ρA]
    have hix : tupleBlock (d := 0 + m + m) m m (by omega) i =
        Fin.natAdd (0 + m) i := by ext; simp
    rw [hix, Fin.append_right]
  have huLast_tv : tupleVal uLast = w.length - 1 :=
    tupleVal_tupleOfVal hn m (w.length - 1) (by omega)
  have hxAcc : (FO0NumTerm.add (tIdx (tupleBlock (d := 0 + m + m) m m (by omega))) (.rat 1)).eval
      (simStruct w Idx PC Head Wit Tape Regs) (fun i => Fin.cast hsz.symm (ρA i)) =
      (w.length : ℝ) := by
    simp only [FO0NumTerm.eval_add, FO0NumTerm.eval_rat, eval_tIdx, hvuA, hIdx, huLast_tv,
      Rat.cast_one]
    rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
  rw [happA] at hA2
  simp only [eval_foIsLastDigit hm1 hn, eval_tIdx, eval_tPC] at hA2
  rw [eval_polyToNumTerm _ _ p _ w.length hxAcc] at hA2
  rw [hvtA, hvuA, hIdx, tupleVal_tupleOfVal hn m (p.eval w.length) (by omega), huLast_tv] at hA2
  have hPCAcc : PC tP = (M.code.length : ℝ) + 1 := hA2 ⟨rfl, rfl⟩
  have hInvP := (hInv (p.eval w.length) (by omega)).1
  have hCodeEq : stateCode M.code.length
      (M.toReal.run ∅ (bitsToReals w) z (p.eval w.length)) = M.code.length + 1 := by
    have : (stateCode M.code.length
        (M.toReal.run ∅ (bitsToReals w) z (p.eval w.length)) : ℝ) =
        ((M.code.length + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  refine ⟨z, ?_⟩
  rw [BSSMachine.acceptsIn_iff]
  cases hha : (M.toReal.run ∅ (bitsToReals w) z (p.eval w.length)).halted with
  | none => rw [stateCode_of_halted_none hha] at hCodeEq; omega
  | some b => cases b with
    | true => rfl
    | false => rw [stateCode_of_halted_false hha] at hCodeEq; omega

end Papers.arxiv_2502_00680
