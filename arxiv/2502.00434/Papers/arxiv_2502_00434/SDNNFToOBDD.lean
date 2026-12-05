module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexis de Colnet, Stefan Szeider, Tianwei
   Zhang, "Compilation and Fast Model Counting beyond CNF", arXiv:2502.00434,
   https://arxiv.org/abs/2502.00434, DOI: https://doi.org/10.24963/ijcai.2024/367. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_00434.SlimHierarchy

/-!
# Compiling Right-Linear Complete SDNNFs into Complete OBDDs

Formalization of the complete-SDNNF-to-complete-OBDD compilation theorem from Section 3.1
(`\label{section:slim_constraint}`, line 446) of Alexis de Colnet, Stefan Szeider, and
Tianwei Zhang, *Compilation and Fast Model Counting beyond CNF* (`arXiv:2502.00434`):

1. **Right-linear complete SDNNFs to complete OBDDs**: `NNFCircuit.toCompleteOBDD_of_rightLinear`
   (width `≤ 2 ^ (2 ^ D.sdnnfWidth τ lam)`) and `IsSlimForCompleteSDNNF.isSlimForCompleteOBDD`
   (`h`-slim for complete SDNNFs implies `(fun n ↦ 2 ^ (2 ^ h n))`-slim for complete OBDDs).
2. **Concrete nontrivial witness**: `sdnnfToOBDD_witness` compiling `xorSDNNF2` over `xorVtree2`
   into a complete OBDD of width `≤ 2 ^ (2 ^ 3)`.

## Source correspondence

Corresponds to `main.tex`:
- Unnumbered lemma (`\label{section:slim_constraint}`, line 446):
  `NNFCircuit.toCompleteOBDD_of_rightLinear`, `IsSlimForCompleteSDNNF.isSlimForCompleteOBDD`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2502_00434

/-! ### 1. Compiling Right-Linear Complete SDNNFs into Complete OBDDs -/

section SDNNFToOBDD

private def singleVarOBDD {V : Type*} {n : ℕ} (π : Fin n ≃ V) (k₀ : Fin n) (c0 c1 : Bool) :
    CompleteOBDD V π where
  levelWidth i := if i.val ≤ k₀.val then 1 else 2
  root :=
    if h : (0 : Fin (n + 1)).val < n then
      OBDDNode.ofFin h ⟨0, by split_ifs <;> omega⟩
    else OBDDNode.ofBool h c0
  low i s :=
    if hi : i.succ.val < n then
      if hle : i.succ.val ≤ k₀.val then OBDDNode.ofFin hi ⟨0, by split_ifs <;> omega⟩
      else if heq : i.val = k₀.val then OBDDNode.ofFin hi ⟨0, by split_ifs <;> omega⟩
      else OBDDNode.ofFin hi ⟨s.val, by
        have hs := s.isLt
        change s.val < if i.val ≤ k₀.val then 1 else 2 at hs
        split_ifs at hs ⊢ <;> omega⟩
    else OBDDNode.ofBool hi (if i.val = k₀.val then c0 else if s.val = 1 then c1 else c0)
  high i s :=
    if hi : i.succ.val < n then
      if hle : i.succ.val ≤ k₀.val then OBDDNode.ofFin hi ⟨0, by split_ifs <;> omega⟩
      else if heq : i.val = k₀.val then
        OBDDNode.ofFin hi ⟨1, by
          dsimp only
          simp only [show ¬ i.succ.val ≤ k₀.val by simp; omega, ↓reduceIte]
          omega⟩
      else OBDDNode.ofFin hi ⟨s.val, by
        have hs := s.isLt
        change s.val < if i.val ≤ k₀.val then 1 else 2 at hs
        split_ifs at hs ⊢ <;> omega⟩
    else OBDDNode.ofBool hi (if i.val = k₀.val then c1 else if s.val = 1 then c1 else c0)

private lemma singleVarOBDD_spec {V : Type*} {n : ℕ} (π : Fin n ≃ V) (k₀ : Fin n) (c0 c1 : Bool) :
    (singleVarOBDD π k₀ c0 c1).width ≤ 2 ∧
    ∀ α, (singleVarOBDD π k₀ c0 c1).eval α = if α (π k₀) then c1 else c0 := by
  let B := singleVarOBDD π k₀ c0 c1
  refine ⟨by
    rw [CompleteOBDD.width_def]
    exact Finset.sup_le fun i _ ↦ (by dsimp only [B, singleVarOBDD]; split_ifs <;> omega),
    fun α ↦ ?_⟩
  have hreach : ∀ j : Fin (n + 1),
      (∀ hj : j.val < n, j.val ≤ k₀.val → ((B.reachNode α j).toFin hj).val = 0) ∧
      (∀ hj : j.val < n, k₀.val < j.val →
        ((B.reachNode α j).toFin hj).val = if α (π k₀) then 1 else 0) ∧
      (∀ hj : ¬ j.val < n, (B.reachNode α j).toBool hj = if α (π k₀) then c1 else c0) := by
    intro j; induction j using Fin.induction with
    | zero =>
      refine ⟨fun hj _ ↦ ?_, fun _ hgt ↦ by simp at hgt,
        fun hj ↦ by have := k₀.isLt; simp at hj; omega⟩
      rw [CompleteOBDD.reachNode_zero]
      dsimp only [B, singleVarOBDD]
      simp only [hj, ↓reduceDIte, OBDDNode.toFin_ofFin]
    | succ j ih =>
      rw [CompleteOBDD.reachNode_succ]
      refine ⟨fun hs hle ↦ ?_, fun hs hgt ↦ ?_, fun hs ↦ ?_⟩
      · cases hα : α (π j)
        · change ((B.low j _).toFin hs).val = 0
          dsimp only [B, singleVarOBDD]
          simp only [hs, ↓reduceDIte, hle, OBDDNode.toFin_ofFin]
        · change ((B.high j _).toFin hs).val = 0
          dsimp only [B, singleVarOBDD]
          simp only [hs, ↓reduceDIte, hle, OBDDNode.toFin_ofFin]
      · by_cases hjk : j.val = k₀.val
        · have hj_eq : j = k₀ := Fin.ext hjk
          have hns : ¬ j.succ.val ≤ k₀.val := by simp; omega
          cases hα : α (π j)
          · change ((B.low j _).toFin hs).val = _
            dsimp only [B, singleVarOBDD]
            simp only [hs, ↓reduceDIte, hns, hjk, OBDDNode.toFin_ofFin, ← hj_eq, hα,
              Bool.false_eq_true, ↓reduceIte]
          · change ((B.high j _).toFin hs).val = _
            dsimp only [B, singleVarOBDD]
            simp only [hs, ↓reduceDIte, hns, hjk, OBDDNode.toFin_ofFin, ← hj_eq, hα, ↓reduceIte]
        · have hlt : k₀.val < j.val := by simp at hgt; omega
          have hih := ih.2.1 j.isLt hlt
          have hns : ¬ j.succ.val ≤ k₀.val := by simp; omega
          cases hα : α (π j)
          · change ((B.low j _).toFin hs).val = _
            dsimp only [B, singleVarOBDD]
            simp only [hs, ↓reduceDIte, hns, hjk, OBDDNode.toFin_ofFin]
            exact hih
          · change ((B.high j _).toFin hs).val = _
            dsimp only [B, singleVarOBDD]
            simp only [hs, ↓reduceDIte, hns, hjk, OBDDNode.toFin_ofFin]
            exact hih
      · by_cases hjk : j.val = k₀.val
        · have hj_eq : j = k₀ := Fin.ext hjk
          cases hα : α (π j)
          · change (B.low j _).toBool hs = _
            dsimp only [B, singleVarOBDD]
            simp only [hs, ↓reduceDIte, hjk, OBDDNode.toBool_ofBool, ← hj_eq, hα,
              Bool.false_eq_true, ↓reduceIte]
          · change (B.high j _).toBool hs = _
            dsimp only [B, singleVarOBDD]
            simp only [hs, ↓reduceDIte, hjk, OBDDNode.toBool_ofBool, ← hj_eq, hα, ↓reduceIte]
        · have hlt : k₀.val < j.val := by have := k₀.isLt; simp at hs; omega
          have hih := ih.2.1 j.isLt hlt
          cases hα : α (π j) <;> cases hαk : α (π k₀)
          · change (B.low j _).toBool hs = _
            dsimp only [B, singleVarOBDD]
            simp only [hs, ↓reduceDIte, hjk, OBDDNode.toBool_ofBool, Bool.false_eq_true, ↓reduceIte]
            change (if ((B.reachNode α j.castSucc).toFin j.isLt).val = 1 then c1 else c0) = c0
            rw [hih, hαk]
            simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_ne_one]
          · change (B.low j _).toBool hs = _
            dsimp only [B, singleVarOBDD]
            simp only [hs, ↓reduceDIte, hjk, OBDDNode.toBool_ofBool, ↓reduceIte]
            change (if ((B.reachNode α j.castSucc).toFin j.isLt).val = 1 then c1 else c0) = c1
            rw [hih, hαk]
            simp only [↓reduceIte]
          · change (B.high j _).toBool hs = _
            dsimp only [B, singleVarOBDD]
            simp only [hs, ↓reduceDIte, hjk, OBDDNode.toBool_ofBool, Bool.false_eq_true, ↓reduceIte]
            change (if ((B.reachNode α j.castSucc).toFin j.isLt).val = 1 then c1 else c0) = c0
            rw [hih, hαk]
            simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_ne_one]
          · change (B.high j _).toBool hs = _
            dsimp only [B, singleVarOBDD]
            simp only [hs, ↓reduceDIte, hjk, OBDDNode.toBool_ofBool, ↓reduceIte]
            change (if ((B.reachNode α j.castSucc).toFin j.isLt).val = 1 then c1 else c0) = c1
            rw [hih, hαk]
            simp only [↓reduceIte]
  rw [B.eval_eq_toBool_reachNode_last α]
  exact (hreach (Fin.last n)).2.2 (Nat.lt_irrefl n)

private def evalStep {V : Type*} {n : ℕ} (D : NNFCircuit V) {τ : Vtree V}
    (lam : Fin D.numGates → {p : List Bool // p ∈ τ.ValidPos})
    (i : Fin n) (b : Bool)
    (β : {g : Fin D.numGates // (lam g).1 = Vtree.spinePos (i.val + 1)} → Bool)
    (g : Fin D.numGates) : Bool :=
  if hlam : (lam g).1 = Vtree.spinePos (i.val + 1) then β ⟨g, hlam⟩
  else match D.gates g with
    | .const c => c
    | .lit _ pos => if pos then b else !b
    | .and g₁ g₂ => evalStep D lam i b β ⟨g₁.1, Nat.lt_trans g₁.2 g.2⟩ &&
        evalStep D lam i b β ⟨g₂.1, Nat.lt_trans g₂.2 g.2⟩
    | .or g₁ g₂ => evalStep D lam i b β ⟨g₁.1, Nat.lt_trans g₁.2 g.2⟩ ||
        evalStep D lam i b β ⟨g₂.1, Nat.lt_trans g₂.2 g.2⟩
termination_by g.val

private def evalLast {V : Type*} (D : NNFCircuit V) (b : Bool) (g : Fin D.numGates) : Bool :=
  match D.gates g with
  | .const c => c
  | .lit _ pos => if pos then b else !b
  | .and _ _ => false
  | .or g₁ g₂ => evalLast D b ⟨g₁.1, Nat.lt_trans g₁.2 g.2⟩ ||
      evalLast D b ⟨g₂.1, Nat.lt_trans g₂.2 g.2⟩
termination_by g.val

private def RLOFib {V : Type*} {n : ℕ} (D : NNFCircuit V) {τ : Vtree V}
    (lam : Fin D.numGates → {p : List Bool // p ∈ τ.ValidPos}) (i : Fin n) : Type :=
  {g : Fin D.numGates // (lam g).1 = Vtree.spinePos i.val}

private def RLOState {V : Type*} {n : ℕ} (D : NNFCircuit V) {τ : Vtree V}
    (lam : Fin D.numGates → {p : List Bool // p ∈ τ.ValidPos}) (k₀ : Fin n)
    (i : Fin n) : Type :=
  if i.val < k₀.val then Unit else ((RLOFib D lam i → Bool) → Bool)

private noncomputable instance instFintypeRLOFib {V : Type*} {n : ℕ} (D : NNFCircuit V)
    {τ : Vtree V} (lam : Fin D.numGates → {p : List Bool // p ∈ τ.ValidPos})
    (i : Fin n) : Fintype (RLOFib D lam i) := by
  classical
  dsimp only [RLOFib]
  infer_instance

private noncomputable instance instFintypeRLOState {V : Type*} {n : ℕ} (D : NNFCircuit V)
    {τ : Vtree V} (lam : Fin D.numGates → {p : List Bool // p ∈ τ.ValidPos}) (k₀ : Fin n)
    (i : Fin n) : Fintype (RLOState D lam k₀ i) := by
  classical
  dsimp only [RLOState]
  split_ifs <;> infer_instance

private def rloToFun {V : Type*} {n : ℕ} {D : NNFCircuit V} {τ : Vtree V}
    {lam : Fin D.numGates → {p : List Bool // p ∈ τ.ValidPos}} {k₀ i : Fin n}
    (h : ¬ i.val < k₀.val) (s : RLOState D lam k₀ i) : (RLOFib D lam i → Bool) → Bool :=
  _root_.cast (by simp only [RLOState, h, ↓reduceIte]) s

private def rloOfFun {V : Type*} {n : ℕ} {D : NNFCircuit V} {τ : Vtree V}
    {lam : Fin D.numGates → {p : List Bool // p ∈ τ.ValidPos}} {k₀ i : Fin n}
    (h : ¬ i.val < k₀.val) (f : (RLOFib D lam i → Bool) → Bool) : RLOState D lam k₀ i :=
  _root_.cast (by simp only [RLOState, h, ↓reduceIte]) f

private def rloOfUnit {V : Type*} {n : ℕ} {D : NNFCircuit V} {τ : Vtree V}
    {lam : Fin D.numGates → {p : List Bool // p ∈ τ.ValidPos}} {k₀ i : Fin n}
    (h : i.val < k₀.val) (u : Unit) : RLOState D lam k₀ i :=
  _root_.cast (by simp only [RLOState, h, ↓reduceIte]) u

private lemma rloToFun_ofFun {V : Type*} {n : ℕ} {D : NNFCircuit V} {τ : Vtree V}
    {lam : Fin D.numGates → {p : List Bool // p ∈ τ.ValidPos}} {k₀ i : Fin n}
    (h : ¬ i.val < k₀.val) (f : (RLOFib D lam i → Bool) → Bool) :
    rloToFun h (rloOfFun (D := D) (lam := lam) (k₀ := k₀) h f) = f := by
  simp [rloToFun, rloOfFun]

/-- **Right-linear complete SDNNF to complete OBDD (Section 3.1, line 446)**: every complete SDNNF
`D` structured by a right-linear vtree `τ` (`τ.vars = List.ofFn π`) compiles to an equivalent
complete `π`-OBDD of width at most `2 ^ (2 ^ D.sdnnfWidth τ lam)`. -/
theorem NNFCircuit.toCompleteOBDD_of_rightLinear {V : Type*} {n : ℕ} {π : Fin n ≃ V}
    (D : NNFCircuit V) (τ : Vtree V) (lam : Fin D.numGates → {p : List Bool // p ∈ τ.ValidPos})
    (hlin : τ.IsRightLinear) (hvars : τ.vars = List.ofFn π)
    (hstr : D.IsCompleteStructuredBy τ lam) :
    ∃ B : CompleteOBDD V π, B.width ≤ 2 ^ (2 ^ D.sdnnfWidth τ lam) ∧ ∀ α, B.eval α = D.eval α := by
  classical
  have hlen : τ.vars.length = n := by rw [hvars, List.length_ofFn]
  have hn1 : 1 ≤ n := hlen ▸ τ.one_le_vars_length
  have hw1 : 1 ≤ D.sdnnfWidth τ lam := by
    have hmem : D.output ∈ Finset.univ.filter fun g ↦ lam g = lam D.output :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    exact (Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨D.output, hmem⟩)).trans
      (D.card_fiber_le_sdnnfWidth τ lam (lam D.output))
  obtain ⟨hsp, hclass⟩ := Vtree.rightLinear_pos_spec τ n π hlin hvars
  rcases hclass (lam D.output).1 (lam D.output).2 with ⟨k₀, hDout⟩ | ⟨k₀, hk₀, hDout⟩
  · let Fib : Fin n → Type := RLOFib D lam
    let State := RLOState D lam k₀
    let eState (i : Fin n) : State i ≃ Fin (Fintype.card (State i)) := Fintype.equivFin (State i)
    let stepFn (i : Fin n) (b : Bool) (s : State i) :
        OBDDNode (fun j ↦ Fintype.card (State j)) i.succ :=
      if hi : i.succ.val < n then
        let j : Fin n := ⟨i.val + 1, hi⟩
        if hj : j.val < k₀.val then OBDDNode.ofFin hi (eState j (rloOfUnit hj ()))
        else if hik : i.val < k₀.val then
          have hjk : j = k₀ := Fin.ext (by dsimp only [j] at hj ⊢; omega)
          OBDDNode.ofFin hi (eState j (rloOfFun hj fun β ↦ β ⟨D.output, by rw [hDout, hjk]⟩))
        else
          let Fi := rloToFun hik s
          OBDDNode.ofFin hi (eState j (rloOfFun hj fun β ↦ Fi fun g ↦ evalStep D lam i b β g.1))
      else
        have hik : ¬ i.val < k₀.val := by have := k₀.isLt; simp at hi; omega
        OBDDNode.ofBool hi (rloToFun hik s fun g ↦ evalLast D b g.1)
    let B : CompleteOBDD V π :=
      { levelWidth := fun i ↦ Fintype.card (State i)
        root :=
          let i0 : Fin n := ⟨0, hn1⟩
          if h0 : (0 : ℕ) < k₀.val then OBDDNode.ofFin hn1 (eState i0 (rloOfUnit h0 ()))
          else
            have hk0 : k₀ = i0 := Fin.ext (by dsimp only [i0]; omega)
            OBDDNode.ofFin hn1 (eState i0 (rloOfFun h0 fun β ↦ β ⟨D.output, by rw [hDout, hk0]⟩))
        low := fun i idx ↦ stepFn i false ((eState i).symm idx)
        high := fun i idx ↦ stepFn i true ((eState i).symm idx) }
    have hstep_eq : ∀ (α : V → Bool) (i : Fin n) (hi : i.val + 1 < n) (g : Fin D.numGates),
        ((lam g).1 = Vtree.spinePos i.val ∨ (lam g).1 = Vtree.spinePos i.val ++ [false]) →
        evalStep D lam i (α (π i)) (fun g' ↦ D.evalGate α g'.1) g = D.evalGate α g := by
      intro α i hi
      have rec_eq : ∀ k : ℕ, ∀ g : Fin D.numGates, g.val = k →
          ((lam g).1 = Vtree.spinePos i.val ∨ (lam g).1 = Vtree.spinePos i.val ++ [false]) →
          evalStep D lam i (α (π i)) (fun g' ↦ D.evalGate α g'.1) g = D.evalGate α g := by
        intro k; induction k using Nat.strong_induction_on with
        | ind k ih =>
          rintro g rfl hpos
          have hne : (lam g).1 ≠ Vtree.spinePos (i.val + 1) := by
            rcases hpos with h1 | h1
            · intro h2; have := congrArg List.length (h1.symm.trans h2); simp at this
            · intro h2; exact Vtree.spinePos_ne_append_false (h2.symm.trans h1)
          conv_lhs => rw [evalStep]
          simp only [hne, ↓reduceDIte]
          match hg : D.gates g with
          | .const c => dsimp only; rw [NNFCircuit.evalGate_const hg]
          | .lit v pos =>
            dsimp only; rw [NNFCircuit.evalGate_lit hg]
            have hsub := hstr.1 g v pos hg
            rcases hpos with h1 | h1
            · obtain ⟨al, ar, halr⟩ := ((hsp i).2.1 hi).1
              rw [h1, halr] at hsub; cases hsub
            · rw [h1, ((hsp i).2.1 hi).2] at hsub; cases hsub; rfl
          | .or g₁ g₂ =>
            dsimp only; rw [NNFCircuit.evalGate_or hg]
            obtain ⟨he1, he2⟩ := hstr.2.1 g g₁ g₂ hg
            rw [ih g₁.1 g₁.2 ⟨g₁.1, Nat.lt_trans g₁.2 g.2⟩ rfl (by rw [← he1]; exact hpos),
              ih g₂.1 g₂.2 ⟨g₂.1, Nat.lt_trans g₂.2 g.2⟩ rfl (by rw [← he2]; exact hpos)]
          | .and g₁ g₂ =>
            dsimp only; rw [NNFCircuit.evalGate_and hg]
            obtain ⟨hint, hdir⟩ := hstr.2.2 g g₁ g₂ hg
            have hsp_i : (lam g).1 = Vtree.spinePos i.val := by
              rcases hpos with h1 | h1
              · exact h1
              · obtain ⟨al, ar, halr⟩ := hint
                rw [h1, ((hsp i).2.1 hi).2] at halr; cases halr
            rcases hdir with ⟨d1, d2⟩ | ⟨d1, d2⟩
            · rw [hsp_i] at d1 d2; rw [Vtree.spinePos_succ] at d2
              have e1 := ih g₁.1 g₁.2 ⟨g₁.1, Nat.lt_trans g₁.2 g.2⟩ rfl (.inr d1)
              have e2 : evalStep D lam i (α (π i)) (fun g' ↦ D.evalGate α g'.1)
                  ⟨g₂.1, Nat.lt_trans g₂.2 g.2⟩ = D.evalGate α ⟨g₂.1, Nat.lt_trans g₂.2 g.2⟩ := by
                conv_lhs => rw [evalStep]
                simp [d2]
              rw [e1, e2]
            · rw [hsp_i] at d1 d2; rw [Vtree.spinePos_succ] at d1
              have e1 : evalStep D lam i (α (π i)) (fun g' ↦ D.evalGate α g'.1)
                  ⟨g₁.1, Nat.lt_trans g₁.2 g.2⟩ = D.evalGate α ⟨g₁.1, Nat.lt_trans g₁.2 g.2⟩ := by
                conv_lhs => rw [evalStep]
                simp [d1]
              have e2 := ih g₂.1 g₂.2 ⟨g₂.1, Nat.lt_trans g₂.2 g.2⟩ rfl (.inr d2)
              rw [e1, e2]
      exact fun g ↦ rec_eq g.val g rfl
    have hlast_eq : ∀ (α : V → Bool) (i : Fin n), ¬ i.val + 1 < n → ∀ g : Fin D.numGates,
        (lam g).1 = Vtree.spinePos i.val → evalLast D (α (π i)) g = D.evalGate α g := by
      intro α i hnot
      have rec_eq : ∀ k : ℕ, ∀ g : Fin D.numGates, g.val = k →
          (lam g).1 = Vtree.spinePos i.val → evalLast D (α (π i)) g = D.evalGate α g := by
        intro k; induction k using Nat.strong_induction_on with
        | ind k ih =>
          rintro g rfl hpos
          conv_lhs => rw [evalLast]
          match hg : D.gates g with
          | .const c => dsimp only; rw [NNFCircuit.evalGate_const hg]
          | .lit v pos =>
            dsimp only; rw [NNFCircuit.evalGate_lit hg]
            have hsub := hstr.1 g v pos hg
            rw [hpos, (hsp i).2.2 hnot] at hsub; cases hsub; rfl
          | .and g₁ g₂ =>
            obtain ⟨⟨al, ar, halr⟩, _⟩ := hstr.2.2 g g₁ g₂ hg
            rw [hpos, (hsp i).2.2 hnot] at halr; cases halr
          | .or g₁ g₂ =>
            dsimp only; rw [NNFCircuit.evalGate_or hg]
            obtain ⟨he1, he2⟩ := hstr.2.1 g g₁ g₂ hg
            rw [ih g₁.1 g₁.2 ⟨g₁.1, Nat.lt_trans g₁.2 g.2⟩ rfl (by rw [← he1]; exact hpos),
              ih g₂.1 g₂.2 ⟨g₂.1, Nat.lt_trans g₂.2 g.2⟩ rfl (by rw [← he2]; exact hpos)]
      exact fun g ↦ rec_eq g.val g rfl
    have hBw : B.width ≤ 2 ^ (2 ^ D.sdnnfWidth τ lam) := by
      rw [CompleteOBDD.width_def]
      refine Finset.sup_le fun i _ ↦ ?_
      change Fintype.card (State i) ≤ _
      by_cases hik : i.val < k₀.val
      · have hcard : Fintype.card (State i) = 1 := by
          simp only [State, RLOState, hik, ↓reduceIte, Fintype.card_unique]
        rw [hcard]; exact Nat.one_le_pow _ _ (by decide)
      · have hcard : Fintype.card (State i) = 2 ^ (2 ^ Fintype.card (RLOFib D lam i)) := by
          dsimp only [State, RLOState]
          simp only [hik, ↓reduceIte, Fintype.card_fun, Fintype.card_bool]
        have hfib : Fintype.card (RLOFib D lam i) ≤ D.sdnnfWidth τ lam := by
          have h1 : Fintype.card (RLOFib D lam i) =
              (Finset.univ.filter fun g : Fin D.numGates ↦
                lam g = ⟨Vtree.spinePos i.val, (hsp i).1⟩).card := by
            dsimp only [RLOFib]
            rw [Fintype.card_subtype]; congr 1; ext g; simp [Subtype.ext_iff]
          rw [h1]; exact D.card_fiber_le_sdnnfWidth τ lam ⟨Vtree.spinePos i.val, (hsp i).1⟩
        rw [hcard]
        exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) hfib)
    have hBev : ∀ α, B.eval α = D.eval α := by
      intro α
      have hinv : ∀ m : Fin (n + 1),
          (∀ (hm : m.val < n) (hmk : ¬ m.val < k₀.val),
            rloToFun (i := ⟨m.val, hm⟩) hmk
              ((eState ⟨m.val, hm⟩).symm ((B.reachNode α m).toFin hm))
              (fun g ↦ D.evalGate α g.1) = D.eval α) ∧
          (∀ hm : ¬ m.val < n, (B.reachNode α m).toBool hm = D.eval α) := by
        intro m; induction m using Fin.induction with
        | zero =>
          refine ⟨fun hm hmk ↦ ?_, fun hm ↦ by simp at hm; omega⟩
          rw [CompleteOBDD.reachNode_zero]
          have h0 : ¬ (0 : ℕ) < k₀.val := hmk
          have hk0_eq : k₀ = ⟨0, hn1⟩ := Fin.ext (by dsimp only; omega)
          have hroot : B.root = OBDDNode.ofFin hn1 (eState ⟨0, hn1⟩ (rloOfFun h0
              fun β ↦ β ⟨D.output, by rw [hDout, hk0_eq]⟩)) := by
            dsimp only [B]; simp only [h0, ↓reduceDIte]
          rw [hroot]
          have hfin0 : (OBDDNode.ofFin (w := B.levelWidth) (i := (0 : Fin (n + 1))) hn1
              (eState ⟨0, hn1⟩ (rloOfFun h0
                fun β ↦ β ⟨D.output, by rw [hDout, hk0_eq]⟩))).toFin hm =
              eState ⟨0, hn1⟩ (rloOfFun h0 fun β ↦ β ⟨D.output, by rw [hDout, hk0_eq]⟩) :=
            OBDDNode.toFin_ofFin hn1 _
          rw [hfin0]
          change rloToFun (i := ⟨0, hn1⟩) h0 ((eState ⟨0, hn1⟩).symm (eState ⟨0, hn1⟩
            (rloOfFun h0 fun β ↦ β ⟨D.output, by rw [hDout, hk0_eq]⟩)))
            (fun g ↦ D.evalGate α g.1) = D.eval α
          rw [Equiv.symm_apply_apply, rloToFun_ofFun, NNFCircuit.eval_def]
        | succ j ih =>
          have hst_eq : B.reachNode α j.succ =
              stepFn j (α (π j)) ((eState j).symm ((B.reachNode α j.castSucc).toFin j.isLt)) := by
            rw [CompleteOBDD.reachNode_succ]
            cases α (π j) <;> simp [B]
          rw [hst_eq]
          refine ⟨fun hs hsk ↦ ?_, fun hs ↦ ?_⟩
          · dsimp only [stepFn]; simp only [hs, ↓reduceDIte]
            have hsk' : ¬ (⟨j.val + 1, hs⟩ : Fin n).val < k₀.val := hsk
            simp only [hsk', ↓reduceDIte]
            by_cases hjk : j.val < k₀.val
            · simp only [hjk, ↓reduceDIte]
              change rloToFun (i := ⟨j.val + 1, hs⟩) hsk'
                ((eState ⟨j.val + 1, hs⟩).symm (OBDDNode.toFin (i := j.succ) hs
                  (OBDDNode.ofFin (w := B.levelWidth) (i := j.succ) hs
                    (eState ⟨j.val + 1, hs⟩ (rloOfFun hsk' _))))) (fun g ↦ D.evalGate α g.1) =
                D.eval α
              rw [OBDDNode.toFin_ofFin, Equiv.symm_apply_apply, rloToFun_ofFun,
                NNFCircuit.eval_def]
            · simp only [hjk, ↓reduceDIte]
              change rloToFun (i := ⟨j.val + 1, hs⟩) hsk'
                ((eState ⟨j.val + 1, hs⟩).symm (OBDDNode.toFin (i := j.succ) hs
                  (OBDDNode.ofFin (w := B.levelWidth) (i := j.succ) hs
                    (eState ⟨j.val + 1, hs⟩ (rloOfFun hsk' _))))) (fun g ↦ D.evalGate α g.1) =
                D.eval α
              rw [OBDDNode.toFin_ofFin, Equiv.symm_apply_apply, rloToFun_ofFun]
              have hfun : (fun g : RLOFib D lam j ↦ evalStep D lam j (α (π j))
                  (fun g' ↦ D.evalGate α g'.1) g.1) =
                  (fun g : RLOFib D lam j ↦ D.evalGate α g.1) :=
                funext fun g ↦ hstep_eq α j hs g.1 (.inl g.2)
              change rloToFun hjk ((eState j).symm ((B.reachNode α j.castSucc).toFin j.isLt))
                  (fun g : RLOFib D lam j ↦ evalStep D lam j (α (π j))
                    (fun g' ↦ D.evalGate α g'.1) g.1) = D.eval α
              rw [hfun]; exact ih.1 j.isLt hjk
          · dsimp only [stepFn]; simp only [hs, ↓reduceDIte, OBDDNode.toBool_ofBool]
            have hjk : ¬ j.val < k₀.val := by have := k₀.isLt; simp at hs; omega
            have hfun : (fun g : RLOFib D lam j ↦ evalLast D (α (π j)) g.1) =
                (fun g : RLOFib D lam j ↦ D.evalGate α g.1) :=
              funext fun g ↦ hlast_eq α j hs g.1 g.2
            rw [hfun]; exact ih.1 j.isLt hjk
      rw [B.eval_eq_toBool_reachNode_last α]
      exact (hinv (Fin.last n)).2 (Nat.lt_irrefl n)
    exact ⟨B, hBw, hBev⟩
  · have hsub : D.subcircuitVars D.output ⊆ {π k₀} := by
      have h1 := hstr.subcircuitVars_subset D.output
      have h2 : τ.posVars (lam D.output).1 = {π k₀} := by
        rw [Vtree.posVars_of_subtreeAt (hDout ▸ ((hsp k₀).2.1 hk₀).2)]
        ext v; simp [Vtree.mem_varSet_iff]
      exact h2 ▸ h1
    let c0 := D.eval (fun _ ↦ false)
    let c1 := D.eval (fun _ ↦ true)
    obtain ⟨hBw, hBev⟩ := singleVarOBDD_spec π k₀ c0 c1
    refine ⟨singleVarOBDD π k₀ c0 c1, hBw.trans (by
      have h4 : 4 ≤ 2 ^ (2 ^ D.sdnnfWidth τ lam) :=
        Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.pow_le_pow_right (by decide : 0 < 2) hw1)
      omega), fun α ↦ ?_⟩
    rw [hBev α, NNFCircuit.eval_def]
    cases hα : α (π k₀)
    · exact (D.evalGate_congr_on_subcircuitVars D.output fun v hv ↦ by
        obtain rfl : v = π k₀ := Set.mem_singleton_iff.mp (hsub hv); exact hα.symm)
    · exact (D.evalGate_congr_on_subcircuitVars D.output fun v hv ↦ by
        obtain rfl : v = π k₀ := Set.mem_singleton_iff.mp (hsub hv); exact hα.symm)

/-- **Unnumbered Lemma (Section 3.1, line 446)**: any class of Boolean functions that is `h`-slim
for complete SDNNFs is `(fun n ↦ 2 ^ (2 ^ h n))`-slim for complete OBDDs. -/
theorem IsSlimForCompleteSDNNF.isSlimForCompleteOBDD
    {ℱ : ∀ n : ℕ, Set ((Fin n → Bool) → Bool)} {h : ℕ → ℕ}
    (hslim : IsSlimForCompleteSDNNF ℱ h) :
    IsSlimForCompleteOBDD ℱ (fun n ↦ 2 ^ (2 ^ h n)) := by
  rw [isSlimForCompleteOBDD_iff]
  intro n f hf π
  by_cases hn : n = 0
  · subst hn
    let B : CompleteOBDD (Fin 0) π :=
      { levelWidth := Fin.elim0
        root := OBDDNode.ofBool (Nat.lt_irrefl 0) (f Fin.elim0)
        low := fun i ↦ i.elim0
        high := fun i ↦ i.elim0 }
    refine ⟨B, by rw [CompleteOBDD.width_def]; simp, fun α ↦ ?_⟩
    rw [B.eval_eq_toBool_reachNode_last α]
    have h0 : Fin.last 0 = (0 : Fin 1) := by rfl
    change OBDDNode.toBool _ (B.reachNode α 0) = f α
    rw [CompleteOBDD.reachNode_zero]
    simp only [B, OBDDNode.toBool_ofBool]
    exact congrArg f (funext fun i ↦ i.elim0)
  · have hne : List.ofFn π ≠ [] := by
      intro h0; have := congrArg List.length h0
      simp only [List.length_ofFn, List.length_nil] at this; exact hn this
    let τ := Vtree.ofList (List.ofFn π) hne
    have hvars : τ.vars = List.ofFn π := Vtree.vars_ofList _ hne
    have hlin : τ.IsRightLinear := Vtree.isRightLinear_ofList _ hne
    have hfull : τ.IsFullOver := by
      rw [Vtree.isFullOver_iff, hvars]
      exact ⟨List.nodup_ofFn.mpr π.injective,
        fun v ↦ List.mem_ofFn.mpr ⟨π.symm v, π.apply_symm_apply v⟩⟩
    obtain ⟨D, lam, hcomp, hDw, hDev⟩ := (isSlimForCompleteSDNNF_iff.mp hslim) n f hf τ hfull
    obtain ⟨B, hBw, hBev⟩ := D.toCompleteOBDD_of_rightLinear τ lam hlin hvars hcomp
    exact hasCompleteOBDDWidthLe_iff.mpr ⟨B,
      hBw.trans (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) hDw)),
      fun α ↦ (hBev α).trans (hDev α)⟩

end SDNNFToOBDD

/-! ### 2. Concrete Nontrivial Witness -/

section Witnesses

/-- Positive witness for `NNFCircuit.toCompleteOBDD_of_rightLinear` compiling `xorSDNNF2` over
`xorVtree2` into a complete OBDD of width at most `2 ^ (2 ^ 3)`. -/
theorem sdnnfToOBDD_witness :
    HasCompleteOBDDWidthLe xorSDNNF2.eval (Equiv.refl (Fin 2)) (2 ^ (2 ^ 3)) := by
  have hx_lin : xorVtree2.IsRightLinear := by
    change (Vtree.node (.leaf (0 : Fin 2)) (.leaf 1)).IsRightLinear
    simp
  have hx_vars : xorVtree2.vars = List.ofFn (Equiv.refl (Fin 2)) := by decide
  have hx_w := xorSDNNF2_witness
  obtain ⟨Bx, hBxw, hBxev⟩ :=
    xorSDNNF2.toCompleteOBDD_of_rightLinear xorVtree2 xorLam2 hx_lin hx_vars hx_w.1
  rw [hx_w.2.2.2.1] at hBxw
  exact ⟨Bx, hBxw, hBxev⟩

end Witnesses

end Papers.arxiv_2502_00434
