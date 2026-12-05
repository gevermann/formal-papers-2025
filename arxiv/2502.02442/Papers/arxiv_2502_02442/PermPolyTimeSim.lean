module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian Orzel, Srikanth Srinivasan, Sébastien
   Tavenas, Amir Yehudayoff, "The Algebraic Cost of a Boolean Sum", arXiv:2502.02442,
   https://arxiv.org/abs/2502.02442. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Arithmetic.Permanent
public import Papers.arxiv_2502_02442.SharpPHardness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Foundations.Data.Matrix.Permanent.Blocks

/-!
# Polynomial-Time Formula Simulation for the Rational Permanent

Constructs the polynomial-time RPN stack compiler `permSimFormula` realizing Property (1) of
Theorem 1 (`boolean_sum.tex:304, 308-310`) for `permFamily ℚ`.

## Main definitions

* `Papers.arxiv_2502_02442.permSimFormula`: polynomial-time compiler from RPN arithmetic
  formulas over `ℚ` to rooted permanent substitution matrices.

## Main results

* `Papers.arxiv_2502_02442.computableInPolyTime_permSimFormula`: polynomial-time certificate.
* `Papers.arxiv_2502_02442.permSimFormula_spec`: exact correctness on every rational arithmetic
  formula `F`.
-/

public section

namespace Papers.arxiv_2502_02442

open Cslib Cslib.Circuits Cslib.Circuits.Arithmetic MvPolynomial Matrix Turing.MultiTapeTM

/-- Matrix dimension and row-major substitution list. -/
abbrev MatCode := ℕ × SubstCode

/-- Binary encoding of `MatCode`. -/
@[expose] def encMatCode : MatCode ↪ List Bool := encPair encUnary encSubst

theorem substOfList_of_range {d N : ℕ} (f : ℕ → ℕ ⊕ ℚ) (i j : Fin d) :
    substOfList (m := d * d) (n := N) ((List.range (d * d)).map f) (finProdFinEquiv (i, j)) =
      match f (i.1 * d + j.1) with
      | .inl v => if h : v < N then .inl ⟨v, h⟩ else .inr 0
      | .inr q => .inr q := by
  have hlt : (finProdFinEquiv (i, j)).1 < d * d := (finProdFinEquiv (i, j)).2
  have hval : (finProdFinEquiv (i, j)).1 = i.1 * d + j.1 := by
    simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm]
  rw [substOfList_apply]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt, Option.map_some,
    Option.getD_some, hval]
  rfl

theorem entry_of_matrix_map_proj {d N : ℕ} (ρ : SubstCode) (i j : Fin d) :
    ((genericMatrix ℚ d).map (projection (substOfList (m := d * d) (n := N) ρ))) i j =
      (substOfList (m := d * d) (n := N) ρ (finProdFinEquiv (i, j))).elim X C := by
  simp only [Matrix.map_apply, genericMatrix, Matrix.of_apply, projection_X]

theorem mem_length_le_encList' {α : Type*} (enc : α ↪ List Bool) {l : List α} {a : α}
    (ha : a ∈ l) : (enc a).length ≤ (encList enc l).length := by
  induction l with
  | nil => cases ha
  | cons b l ih =>
    rw [encList_cons, List.length_append]
    rcases List.mem_cons.1 ha with rfl | hmem
    · have : (enc a).length ≤ (frame (enc a)).length := by simp; omega
      omega
    · exact (ih hmem).trans (Nat.le_add_left _ _)

theorem length_le_length_encList' {α : Type*} (enc : α ↪ List Bool) (l : List α) :
    l.length ≤ (encList enc l).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [encList_cons, List.length_append, List.length_cons]
    have hframe : 1 ≤ (frame (enc a)).length := by simp
    omega

theorem unary_divMod_poly {α : Type} {e : α ↪ List Bool} {a b : α → ℕ}
    (ha : ComputableInPolyTime a e encUnary) (hb : ComputableInPolyTime b e encUnary) :
    ComputableInPolyTime (fun x => a x / b x) e encUnary ∧
    ComputableInPolyTime (fun x => a x % b x) e encUnary :=
  ⟨ComputableInPolyTime.unary_div' ha hb, ComputableInPolyTime.unary_mod.comp (ha.prod hb)⟩

theorem bool_and_poly {α : Type} {e : α ↪ List Bool} {p q : α → Bool}
    (hp : ComputableInPolyTime p e encBool) (hq : ComputableInPolyTime q e encBool) :
    ComputableInPolyTime (fun x => p x && q x) e encBool := by
  have heq : (fun x => p x && q x) = fun x => if p x then q x else false := by
    funext x; cases p x <;> rfl
  rw [heq]
  exact ComputableInPolyTime.ite' hp hq (ComputableInPolyTime.const false)

theorem bool_or_poly {α : Type} {e : α ↪ List Bool} {p q : α → Bool}
    (hp : ComputableInPolyTime p e encBool) (hq : ComputableInPolyTime q e encBool) :
    ComputableInPolyTime (fun x => p x || q x) e encBool := by
  have heq : (fun x => p x || q x) = fun x => if p x then true else q x := by
    funext x; cases p x <;> rfl
  rw [heq]
  exact ComputableInPolyTime.ite' hp (ComputableInPolyTime.const true) hq

private noncomputable def matOfCode (N d : ℕ) (ρ : SubstCode) :
    Matrix (Fin d) (Fin d) (MvPolynomial (Fin N) ℚ) :=
  (genericMatrix ℚ d).map (projection (substOfList (m := d * d) (n := N) ρ))

private noncomputable def matInternal (N d : ℕ) (ρ : SubstCode) :
    Matrix (Fin (d - 1)) (Fin (d - 1)) (MvPolynomial (Fin N) ℚ) :=
  Matrix.of fun i j => matOfCode N d ρ ⟨i.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩

private def IsRootedMat (N : ℕ) (P : MvPolynomial (Fin N) ℚ) (M : MatCode) : Prop :=
  1 ≤ M.1 ∧ M.2.length = M.1 * M.1 ∧ ValidSubst (M.1 * M.1) N M.2 ∧
    (matOfCode N M.1 M.2).permanent = P ∧ (matInternal N M.1 M.2).permanent = 1

/-- Entry of `rootedMulCode A B` at flat index `idx` of a `(m + n) × (m + n)` matrix. -/
private def rootedMulEntry (A B : MatCode) (idx : ℕ) : ℕ ⊕ ℚ :=
  let m := A.1
  let n := B.1
  let d := m + n
  let r := idx / d
  let c := idx % d
  let c' := if c == 0 then m else if c == m then 0 else c
  if decide (r < m) then
    if decide (c' < m) then A.2.getD (r * m + c') (.inr 0) else .inr 0
  else
    if decide (c' < m) then
      if (r == m) && (c' == 0) then .inr 1 else .inr 0
    else B.2.getD ((r - m) * n + (c' - m)) (.inr 0)

private def rootedMulCode (A B : MatCode) : MatCode :=
  let d := A.1 + B.1
  (d, (List.range (d * d)).map (rootedMulEntry A B))

/-- Entry of `rootedAddCode A B` at flat index `idx` of a `(m + n) × (m + n)` matrix. -/
private def rootedAddEntry (A B : MatCode) (idx : ℕ) : ℕ ⊕ ℚ :=
  let m := A.1
  let n := B.1
  let d := m + n
  let r := idx / d
  let c := idx % d
  if decide (r < m) && decide (c < m) then A.2.getD (r * m + c) (.inr 0)
  else if (r == 0) && decide (m ≤ c) then B.2.getD (c - m) (.inr 0)
  else if (r == m) && ((c == 0) || (c == m)) then .inr 1
  else if decide (m < r) && decide (m ≤ c) then B.2.getD ((r - m) * n + (c - m)) (.inr 0)
  else .inr 0

private def rootedAddCode (A B : MatCode) : MatCode :=
  let d := A.1 + B.1
  (d, (List.range (d * d)).map (rootedAddEntry A B))

private def permRPNStep (stack : List MatCode) (tok : ℕ ⊕ ArithOp ℚ) : List MatCode :=
  tok.elim
    (fun v => (1, [.inl v]) :: stack)
    (fun op => (ArithOp.equivSum op).elim
      (fun isMul =>
        if decide (2 ≤ stack.length) then
          let B := stack.headD (1, [.inr 0])
          let rest := stack.tail
          let A := rest.headD (1, [.inr 0])
          (if isMul then rootedMulCode A B else rootedAddCode A B) :: rest.tail
        else stack)
      (fun q => (1, [.inr q]) :: stack))

/-- Polynomial-time RPN stack compiler realizing formula simulation for `permFamily ℚ`. -/
def permSimFormula (code : ArithFormulaCode) : ℕ × ℚ × SubstCode :=
  let top := (code.2.foldl permRPNStep []).headD (1, [.inr 0])
  (top.1, 1, top.2)

private theorem getD_mem_or_default {α : Type*} (l : List α) (k : ℕ) (d : α) :
    l.getD k d ∈ l ∨ l.getD k d = d := by
  by_cases hk : k < l.length
  · left
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
    exact List.getElem_mem hk
  · right
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    rfl

private theorem matOfCode_apply_of_valid {N d : ℕ} {ρ : SubstCode} (i j : Fin d) :
    matOfCode N d ρ i j =
      match ρ.getD (i.1 * d + j.1) (.inr 0) with
      | .inl v => if h : v < N then X ⟨v, h⟩ else C 0
      | .inr q => C q := by
  rw [matOfCode, entry_of_matrix_map_proj, substOfList_apply]
  have hidx : (finProdFinEquiv (i, j)).1 = i.1 * d + j.1 := by
    simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm]
  rw [hidx]
  cases ρ.getD (i.1 * d + j.1) (.inr 0) with
  | inl v =>
    by_cases hv : v < N <;> simp [hv]
  | inr q => simp

private theorem rootedMulEntry_mem_or {A B : MatCode} {idx : ℕ} :
    rootedMulEntry A B idx ∈ A.2 ∨ rootedMulEntry A B idx ∈ B.2 ∨
      rootedMulEntry A B idx = .inr 0 ∨ rootedMulEntry A B idx = .inr 1 := by
  unfold rootedMulEntry
  dsimp only
  by_cases h1 : decide (idx / (A.1 + B.1) < A.1) = true
  · simp only [h1, ↓reduceIte]
    by_cases h2 : decide ((if (idx % (A.1 + B.1) == 0) = true then A.1
        else if (idx % (A.1 + B.1) == A.1) = true then 0 else idx % (A.1 + B.1)) < A.1) = true
    · simp only [h2, ↓reduceIte]
      rcases getD_mem_or_default A.2 _ (.inr 0) with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl h))
    · simp only [h2]; exact Or.inr (Or.inr (Or.inl rfl))
  · simp only [h1]
    by_cases h2 : decide ((if (idx % (A.1 + B.1) == 0) = true then A.1
        else if (idx % (A.1 + B.1) == A.1) = true then 0 else idx % (A.1 + B.1)) < A.1) = true
    · simp only [h2, ↓reduceIte]
      by_cases h3 : ((idx / (A.1 + B.1) == A.1) &&
          ((if (idx % (A.1 + B.1) == 0) = true then A.1
            else if (idx % (A.1 + B.1) == A.1) = true then 0 else idx % (A.1 + B.1)) == 0)) = true
      · simp only [h3, ↓reduceIte]; exact Or.inr (Or.inr (Or.inr rfl))
      · simp only [h3]; exact Or.inr (Or.inr (Or.inl rfl))
    · simp only [h2]
      rcases getD_mem_or_default B.2 _ (.inr 0) with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))

private theorem rootedAddEntry_mem_or {A B : MatCode} {idx : ℕ} :
    rootedAddEntry A B idx ∈ A.2 ∨ rootedAddEntry A B idx ∈ B.2 ∨
      rootedAddEntry A B idx = .inr 0 ∨ rootedAddEntry A B idx = .inr 1 := by
  unfold rootedAddEntry
  dsimp only
  split_ifs
  · rcases getD_mem_or_default A.2 _ (.inr 0) with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
  · rcases getD_mem_or_default B.2 _ (.inr 0) with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr rfl))
  · rcases getD_mem_or_default B.2 _ (.inr 0) with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inl rfl))

private theorem isRootedMat_leafVar {N : ℕ} (i : Fin N) :
    IsRootedMat N (X i) (1, [.inl i.1]) := by
  refine ⟨le_rfl, by simp, ⟨by simp, fun v hv => ?_⟩, ?_, ?_⟩
  · simp only [List.mem_singleton, Sum.inl.injEq] at hv
    exact hv ▸ i.2
  · rw [Matrix.permanent_unique, matOfCode_apply_of_valid]
    simp [i.2]
  · simp [Matrix.permanent]

private theorem isRootedMat_leafConst {N : ℕ} (q : ℚ) :
    IsRootedMat N (C q) (1, [.inr q]) := by
  refine ⟨le_rfl, by simp, ⟨by simp, by simp⟩, ?_, ?_⟩
  · rw [Matrix.permanent_unique, matOfCode_apply_of_valid]
    simp
  · simp [Matrix.permanent]

private theorem isRootedMat_rootedMul {N : ℕ} {P Q : MvPolynomial (Fin N) ℚ} {A B : MatCode}
    (hA : IsRootedMat N P A) (hB : IsRootedMat N Q B) :
    IsRootedMat N (P * Q) (rootedMulCode A B) := by
  rcases A with ⟨m, Aρ⟩
  rcases B with ⟨n, Bρ⟩
  rcases hA with ⟨hm1, hAlen, hAval, hAperm, hAint⟩
  rcases hB with ⟨hn1, hBlen, hBval, hBperm, hBint⟩
  dsimp only at hm1 hAlen hAval hAperm hAint hn1 hBlen hBval hBperm hBint
  let ρM := (List.range ((m + n) * (m + n))).map (rootedMulEntry (m, Aρ) (n, Bρ))
  have hd_pos : 0 < m + n := by omega
  have hvalid : ValidSubst ((m + n) * (m + n)) N ρM := by
    refine ⟨by simp [ρM], fun v hv => ?_⟩
    obtain ⟨idx, -, hidx⟩ := List.mem_map.1 hv
    rcases rootedMulEntry_mem_or (A := (m, Aρ)) (B := (n, Bρ)) (idx := idx) with h1 | h2 | h3 | h4
    · exact hAval.2 v (hidx ▸ h1)
    · exact hBval.2 v (hidx ▸ h2)
    · rw [hidx] at h3; cases h3
    · rw [hidx] at h4; cases h4
  have hentry (i j : Fin (m + n)) :
      matOfCode N (m + n) ρM i j =
        let c' := if j.1 = 0 then m else if j.1 = m then 0 else j.1
        if hi : i.1 < m then
          if hc : c' < m then matOfCode N m Aρ ⟨i.1, hi⟩ ⟨c', hc⟩ else 0
        else
          if hc : c' < m then (if i.1 = m ∧ c' = 0 then 1 else 0)
          else matOfCode N n Bρ ⟨i.1 - m, by omega⟩
            ⟨c' - m, by dsimp [c']; split_ifs <;> omega⟩ := by
    rw [matOfCode, entry_of_matrix_map_proj]
    dsimp only [ρM]
    rw [substOfList_of_range]
    have hdiv : (i.1 * (m + n) + j.1) / (m + n) = i.1 := by
      rw [Nat.mul_comm i.1 (m + n), Nat.mul_add_div hd_pos, Nat.div_eq_of_lt j.2, add_zero]
    have hmod : (i.1 * (m + n) + j.1) % (m + n) = j.1 := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.2]
    unfold rootedMulEntry
    dsimp only
    rw [hdiv, hmod]
    have hc'_eq :
        (if (j.1 == 0) = true then m else if (j.1 == m) = true then 0 else j.1) =
          (if j.1 = 0 then m else if j.1 = m then 0 else j.1) := by
      simp
    rw [hc'_eq]
    by_cases hi : i.1 < m
    · by_cases hc : (if j.1 = 0 then m else if j.1 = m then 0 else j.1) < m
      · simp only [hi, hc, decide_true, ↓reduceIte, ↓reduceDIte]
        rw [matOfCode_apply_of_valid]
        cases Aρ.getD (i.1 * m + (if j.1 = 0 then m else if j.1 = m then 0 else j.1)) (.inr 0) with
        | inl v => by_cases hv : v < N <;> simp [hv]
        | inr q => simp
      · simp [hi, hc]
    · by_cases hc : (if j.1 = 0 then m else if j.1 = m then 0 else j.1) < m
      · by_cases h1 : i.1 = m ∧ (if j.1 = 0 then m else if j.1 = m then 0 else j.1) = 0
        · simp [h1.1, h1.2, show 0 < m by omega]
        · have h1' : ((i.1 == m) &&
              ((if j.1 = 0 then m else if j.1 = m then 0 else j.1) == 0)) = false := by
            simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
            by_cases h1a : i.1 = m
            · right; intro h1b; exact h1 ⟨h1a, h1b⟩
            · left; exact h1a
          simp only [hi, hc, h1', h1, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
            ↓reduceDIte, Sum.elim_inr, map_zero]
      · simp only [hi, hc, decide_false, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
        rw [matOfCode_apply_of_valid]
        cases Bρ.getD ((i.1 - m) * n +
            ((if j.1 = 0 then m else if j.1 = m then 0 else j.1) - m)) (.inr 0) with
        | inl v => by_cases hv : v < N <;> simp [hv]
        | inr q => simp
  refine ⟨by dsimp [rootedMulCode]; omega, by simp [rootedMulCode], hvalid, ?_, ?_⟩
  · change (matOfCode N (m + n) ρM).permanent = P * Q
    let sw : Equiv.Perm (Fin (m + n)) := Equiv.swap ⟨0, by omega⟩ ⟨m, by omega⟩
    let e : Fin m ⊕ Fin n ≃ Fin (m + n) := finSumFinEquiv
    have hsub : ((matOfCode N (m + n) ρM).submatrix e (sw ∘ e)) =
        Matrix.fromBlocks (matOfCode N m Aρ) 0
          (Matrix.of fun i j => if i.1 = 0 ∧ j.1 = 0 then (1 : MvPolynomial (Fin N) ℚ) else 0)
          (matOfCode N n Bρ) := by
      refine Matrix.ext fun x y => ?_
      have hsw_val (k : Fin (m + n)) :
          (if (sw k).1 = 0 then m else if (sw k).1 = m then 0 else (sw k).1) = k.1 := by
        by_cases hk0 : k = ⟨0, by omega⟩
        · subst hk0; simp [sw, show m ≠ 0 by omega]
        · by_cases hkm : k = ⟨m, by omega⟩
          · subst hkm; simp [sw]
          · have hfix : sw k = k := Equiv.swap_apply_of_ne_of_ne hk0 hkm
            have hk0' : k.1 ≠ 0 := fun h => hk0 (Fin.ext h)
            have hkm' : k.1 ≠ m := fun h => hkm (Fin.ext h)
            simp [hfix, hk0', hkm']
      rcases x with i | i <;> rcases y with j | j
      · simp only [Matrix.submatrix_apply, Function.comp_apply, hentry, hsw_val, e,
          finSumFinEquiv_apply_left, Fin.val_castAdd, i.2, j.2, ↓reduceDIte, Fin.eta,
          Matrix.fromBlocks_apply₁₁]
      · simp only [Matrix.submatrix_apply, Function.comp_apply, hentry, hsw_val, e,
          finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_castAdd, Fin.val_natAdd,
          i.2, ↓reduceDIte, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
        have hnot : ¬ (m + j.1 < m) := by omega
        simp [hnot]
      · simp only [Matrix.submatrix_apply, Function.comp_apply, hentry, hsw_val, e,
          finSumFinEquiv_apply_right, finSumFinEquiv_apply_left, Fin.val_natAdd, Fin.val_castAdd,
          j.2, ↓reduceDIte, Matrix.fromBlocks_apply₂₁, Matrix.of_apply]
        have hnot : ¬ (m + i.1 < m) := by omega
        simp only [hnot, ↓reduceDIte]
        simp
      · simp only [Matrix.submatrix_apply, Function.comp_apply, hentry, hsw_val, e,
          finSumFinEquiv_apply_right, Fin.val_natAdd, Matrix.fromBlocks_apply₂₂]
        have hnot1 : ¬ (m + i.1 < m) := by omega
        have hnot2 : ¬ (m + j.1 < m) := by omega
        simp only [hnot1, hnot2, ↓reduceDIte]
        congr 1 <;> (apply Fin.ext; dsimp; omega)
    rw [← Matrix.permanent_submatrix_equiv_equiv e (e.trans sw)]
    change ((matOfCode N (m + n) ρM).submatrix e (sw ∘ e)).permanent = P * Q
    rw [hsub, Matrix.permanent_fromBlocks_zero₁₂, hAperm, hBperm]
  · change (matInternal N (m + n) ρM).permanent = 1
    let eInt : Fin (m - 1) ⊕ (Unit ⊕ Fin (n - 1)) ≃ Fin (m + n - 1) :=
      { toFun := fun x =>
          match x with
          | .inl i => ⟨i.1, by omega⟩
          | .inr (.inl ()) => ⟨m - 1, by omega⟩
          | .inr (.inr j) => ⟨m + j.1, by omega⟩
        invFun := fun k =>
          if h1 : k.1 < m - 1 then .inl ⟨k.1, h1⟩
          else if h2 : k.1 = m - 1 then .inr (.inl ())
          else .inr (.inr ⟨k.1 - m, by omega⟩)
        left_inv := by
          rintro (i | (⟨⟩ | j))
          · simp [i.2]
          · simp
          · have h1 : ¬ (m + j.1 < m - 1) := by omega
            have h2 : ¬ (m + j.1 = m - 1) := by omega
            simp only [h1, h2, ↓reduceDIte]
            congr 2; apply Fin.ext; dsimp; omega
        right_inv := by
          intro k
          dsimp only
          split_ifs with h1 h2
          · rfl
          · exact Fin.ext h2.symm
          · exact Fin.ext (by dsimp; omega) }
    rw [← Matrix.permanent_submatrix_equiv_equiv eInt eInt]
    have hblk : (matInternal N (m + n) ρM).submatrix eInt eInt =
        Matrix.fromBlocks (matInternal N m Aρ)
          (Matrix.of fun i y =>
            match y with
            | .inl () => matOfCode N m Aρ ⟨i.1 + 1, by omega⟩ ⟨0, by omega⟩
            | .inr _ => 0)
          0
          (Matrix.fromBlocks (1 : Matrix Unit Unit _)
            (Matrix.of fun _ j => matOfCode N n Bρ ⟨0, by omega⟩ ⟨j.1 + 1, by omega⟩)
            0 (matInternal N n Bρ)) := by
      have hm_ne0 : m ≠ 0 := by omega
      refine Matrix.ext fun x y => ?_
      rcases x with i | (⟨⟩ | i) <;> rcases y with j | (⟨⟩ | j)
      · simp only [Matrix.submatrix_apply, matInternal, Matrix.of_apply, hentry, eInt,
          Equiv.coe_fn_mk, Matrix.fromBlocks_apply₁₁]
        have hi : i.1 + 1 < m := by omega
        have hjm : j.1 + 1 ≠ m := by omega
        have hjm' : j.1 + 1 < m := by omega
        simp [hi, hjm, hjm']
      · simp only [Matrix.submatrix_apply, matInternal, Matrix.of_apply, hentry, eInt,
          Equiv.coe_fn_mk, Matrix.fromBlocks_apply₁₂]
        have hi : i.1 + 1 < m := by omega
        have hjm : m - 1 + 1 = m := by omega
        simp [hi, hjm, hm_ne0, show 0 < m by omega]
      · simp only [Matrix.submatrix_apply, matInternal, Matrix.of_apply, hentry, eInt,
          Equiv.coe_fn_mk, Matrix.fromBlocks_apply₁₂]
        have hi : i.1 + 1 < m := by omega
        have hjm : m + j.1 + 1 ≠ m := by omega
        have hnot : ¬ (m + j.1 + 1 < m) := by omega
        simp [hi, hjm, hnot]
      · simp only [Matrix.submatrix_apply, matInternal, Matrix.of_apply, hentry, eInt,
          Equiv.coe_fn_mk, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
        have hi : ¬ (m - 1 + 1 < m) := by omega
        have hjm : j.1 + 1 ≠ m := by omega
        have hjm' : j.1 + 1 < m := by omega
        simp [hi, hjm, hjm']
      · simp only [Matrix.submatrix_apply, matInternal, Matrix.of_apply, hentry, eInt,
          Equiv.coe_fn_mk, Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₁₁,
          Matrix.one_apply_eq]
        have hjm : m - 1 + 1 = m := by omega
        simp [hjm, hm_ne0, show 0 < m by omega]
      · simp only [Matrix.submatrix_apply, matInternal, Matrix.of_apply, hentry, eInt,
          Equiv.coe_fn_mk, Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₁₂]
        have hi : ¬ (m - 1 + 1 < m) := by omega
        have hj0 : m + j.1 + 1 ≠ 0 := by omega
        have hjm : m + j.1 + 1 ≠ m := by omega
        have hnot : ¬ (m + j.1 + 1 < m) := by omega
        simp only [hi, hj0, hjm, hnot, ↓reduceIte, ↓reduceDIte]
        congr 1 <;> (apply Fin.ext; dsimp; omega)
      · simp only [Matrix.submatrix_apply, matInternal, Matrix.of_apply, hentry, eInt,
          Equiv.coe_fn_mk, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
        have hi : ¬ (m + i.1 + 1 < m) := by omega
        have hjm : j.1 + 1 ≠ m := by omega
        have hjm' : j.1 + 1 < m := by omega
        have hne : m + i.1 + 1 ≠ m := by omega
        simp [hi, hjm, hjm', hne]
      · simp only [Matrix.submatrix_apply, matInternal, Matrix.of_apply, hentry, eInt,
          Equiv.coe_fn_mk, Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
        have hi : ¬ (m + i.1 + 1 < m) := by omega
        have hjm : m - 1 + 1 = m := by omega
        have hne : m + i.1 + 1 ≠ m := by omega
        simp [hi, hjm, hm_ne0, hne, show 0 < m by omega]
      · simp only [Matrix.submatrix_apply, matInternal, Matrix.of_apply, hentry, eInt,
          Equiv.coe_fn_mk, Matrix.fromBlocks_apply₂₂]
        have hi : ¬ (m + i.1 + 1 < m) := by omega
        have hj0 : m + j.1 + 1 ≠ 0 := by omega
        have hjm : m + j.1 + 1 ≠ m := by omega
        have hnot : ¬ (m + j.1 + 1 < m) := by omega
        simp only [hi, hj0, hjm, hnot, ↓reduceIte, ↓reduceDIte]
        congr 1 <;> (apply Fin.ext; dsimp; omega)
    rw [hblk, Matrix.permanent_fromBlocks_zero₂₁, Matrix.permanent_fromBlocks_zero₂₁,
      Matrix.permanent_one, hAint, hBint, mul_one, mul_one]

private theorem isRootedMat_rootedAdd {N : ℕ} {P Q : MvPolynomial (Fin N) ℚ} {A B : MatCode}
    (hA : IsRootedMat N P A) (hB : IsRootedMat N Q B) :
    IsRootedMat N (P + Q) (rootedAddCode A B) := by
  rcases A with ⟨m, Aρ⟩
  rcases B with ⟨n, Bρ⟩
  rcases hA with ⟨hm1, hAlen, hAval, hAperm, hAint⟩
  rcases hB with ⟨hn1, hBlen, hBval, hBperm, hBint⟩
  dsimp only at hm1 hAlen hAval hAperm hAint hn1 hBlen hBval hBperm hBint
  let ρA := (List.range ((m + n) * (m + n))).map (rootedAddEntry (m, Aρ) (n, Bρ))
  have hd_pos : 0 < m + n := by omega
  have hvalid : ValidSubst ((m + n) * (m + n)) N ρA := by
    refine ⟨by simp [ρA], fun v hv => ?_⟩
    obtain ⟨idx, -, hidx⟩ := List.mem_map.1 hv
    rcases rootedAddEntry_mem_or (A := (m, Aρ)) (B := (n, Bρ)) (idx := idx) with h1 | h2 | h3 | h4
    · exact hAval.2 v (hidx ▸ h1)
    · exact hBval.2 v (hidx ▸ h2)
    · rw [hidx] at h3; cases h3
    · rw [hidx] at h4; cases h4
  have hentry (i j : Fin (m + n)) :
      matOfCode N (m + n) ρA i j =
        if hi : i.1 < m then
          if hj : j.1 < m then matOfCode N m Aρ ⟨i.1, hi⟩ ⟨j.1, hj⟩
          else if i.1 = 0 then matOfCode N n Bρ ⟨0, by omega⟩ ⟨j.1 - m, by omega⟩
          else 0
        else if i.1 = m then
          if j.1 = 0 ∨ j.1 = m then 1 else 0
        else if hj : m ≤ j.1 then
          matOfCode N n Bρ ⟨i.1 - m, by omega⟩ ⟨j.1 - m, by omega⟩
        else 0 := by
    rw [matOfCode, entry_of_matrix_map_proj]
    dsimp only [ρA]
    rw [substOfList_of_range]
    have hdiv : (i.1 * (m + n) + j.1) / (m + n) = i.1 := by
      rw [Nat.mul_comm i.1 (m + n), Nat.mul_add_div hd_pos, Nat.div_eq_of_lt j.2, add_zero]
    have hmod : (i.1 * (m + n) + j.1) % (m + n) = j.1 := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.2]
    unfold rootedAddEntry
    dsimp only
    rw [hdiv, hmod]
    by_cases hi : i.1 < m
    · by_cases hj : j.1 < m
      · simp only [hi, hj, decide_true, Bool.and_self, ↓reduceIte, ↓reduceDIte]
        rw [matOfCode_apply_of_valid]
        cases Aρ.getD (i.1 * m + j.1) (.inr 0) with
        | inl v => by_cases hv : v < N <;> simp [hv]
        | inr q => simp
      · have hle : m ≤ j.1 := by omega
        by_cases hi0 : i.1 = 0
        · have hm0 : 0 < m := by omega
          simp only [hj, hle, hi0, hm0, decide_true, decide_false, Bool.and_false,
            beq_self_eq_true, Bool.true_and, ↓reduceIte, ↓reduceDIte]
          rw [matOfCode_apply_of_valid]
          have h0 : 0 * n + (j.1 - m) = j.1 - m := by omega
          rw [h0]
          cases Bρ.getD (j.1 - m) (.inr 0) with
          | inl v => by_cases hv : v < N <;> simp [hv]
          | inr q => simp
        · have hne_m : i.1 ≠ m := by omega
          have hnot_gt : ¬ (m < i.1) := by omega
          simp [hi, hj, hi0, hne_m, hnot_gt]
    · have hm0 : m ≠ 0 := by omega
      by_cases him : i.1 = m
      · by_cases hj : j.1 = 0 ∨ j.1 = m
        · rcases hj with hj0 | hjm
          · simp [him, hm0, hj0]
          · simp [him, hm0, hjm]
        · push Not at hj
          simp [him, hm0, hj.1, hj.2]
      · have hgt : m < i.1 := by omega
        have hi0 : i.1 ≠ 0 := by omega
        by_cases hj : m ≤ j.1
        · have hi0b : (i.1 == 0) = false := beq_eq_false_iff_ne.2 hi0
          have himb : (i.1 == m) = false := beq_eq_false_iff_ne.2 him
          simp only [hi, him, hi0b, himb, hgt, hj, decide_false, decide_true, Bool.false_and,
            Bool.and_self, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
          rw [matOfCode_apply_of_valid]
          cases Bρ.getD ((i.1 - m) * n + (j.1 - m)) (.inr 0) with
          | inl v => by_cases hv : v < N <;> simp [hv]
          | inr q => simp
        · simp [hi, him, hgt, hj]
  have hperm_row0 {k : ℕ} (hk : 1 ≤ k) (M : Matrix (Fin k) (Fin k) (MvPolynomial (Fin N) ℚ)) :
      (Matrix.of fun i j : Fin k => if i.1 = 0 then (if j.1 = 0 then 1 else 0) else M i j).permanent
        = (Matrix.of fun i j : Fin (k - 1) =>
            M ⟨i.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩).permanent := by
    let eK : Unit ⊕ Fin (k - 1) ≃ Fin k :=
      { toFun := fun x => match x with | .inl () => ⟨0, by omega⟩ | .inr i => ⟨i.1 + 1, by omega⟩
        invFun := fun i => if h : i.1 = 0 then .inl () else .inr ⟨i.1 - 1, by omega⟩
        left_inv := by rintro (⟨⟩ | i) <;> simp
        right_inv := by
          intro i; dsimp only
          split_ifs with h
          · exact Fin.ext (by dsimp; omega)
          · exact Fin.ext (by dsimp; omega) }
    rw [← Matrix.permanent_submatrix_equiv_equiv eK eK]
    have hblk :
        (Matrix.of fun i j : Fin k =>
          if i.1 = 0 then (if j.1 = 0 then 1 else 0) else M i j).submatrix eK eK =
        Matrix.fromBlocks (1 : Matrix Unit Unit _) 0
          (Matrix.of fun i _ => M ⟨i.1 + 1, by omega⟩ ⟨0, by omega⟩)
          (Matrix.of fun i j : Fin (k - 1) => M ⟨i.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩) := by
      refine Matrix.ext fun x y => ?_
      rcases x with ⟨⟩ | i <;> rcases y with ⟨⟩ | j <;> simp [eK]
    rw [hblk, Matrix.permanent_fromBlocks_zero₁₂, Matrix.permanent_one, one_mul]
  refine ⟨by dsimp [rootedAddCode]; omega, by simp [rootedAddCode], hvalid, ?_, ?_⟩
  · change (matOfCode N (m + n) ρA).permanent = P + Q
    let r0 : Fin (m + n) := ⟨m, by omega⟩
    let M := matOfCode N (m + n) ρA
    let M1 : Matrix (Fin (m + n)) (Fin (m + n)) (MvPolynomial (Fin N) ℚ) :=
      M.updateRow r0 (fun j => if j.1 = m then 1 else 0)
    let M2 : Matrix (Fin (m + n)) (Fin (m + n)) (MvPolynomial (Fin N) ℚ) :=
      M.updateRow r0 (fun j => if j.1 = 0 then 1 else 0)
    have hsplit : M = M1.updateRow r0 (M1 r0 + M2 r0) := by
      refine Matrix.ext fun i j => ?_
      by_cases hi : i = r0
      · subst hi
        simp only [M, M1, M2, Matrix.updateRow_self, Pi.add_apply, hentry, r0, lt_self_iff_false,
          ↓reduceDIte, ↓reduceIte]
        by_cases hj0 : j.1 = 0
        · simp [hj0, show (0 : ℕ) ≠ m by omega]
        · by_cases hjm : j.1 = m <;> simp [hj0, hjm, show m ≠ 0 by omega]
      · simp [M1, hi]
    have hupd : M1.updateRow r0 (M2 r0) = M2 := by
      refine Matrix.ext fun i j => ?_
      by_cases hi : i = r0
      · subst hi; simp [M1, M2]
      · simp [M1, M2, hi]
    let e : Fin m ⊕ Fin n ≃ Fin (m + n) := finSumFinEquiv
    have hM1 : M1.permanent = P := by
      rw [← Matrix.permanent_submatrix_equiv_equiv e e]
      have hblk : M1.submatrix e e =
          Matrix.fromBlocks (matOfCode N m Aρ)
            (Matrix.of fun i j => if i.1 = 0 then matOfCode N n Bρ ⟨0, by omega⟩ j else 0)
            0
            (Matrix.of fun i j : Fin n =>
              if i.1 = 0 then (if j.1 = 0 then 1 else 0) else matOfCode N n Bρ i j) := by
        refine Matrix.ext fun x y => ?_
        rcases x with i | i <;> rcases y with j | j
        · have hne : Fin.castAdd n i ≠ r0 := fun h => by
            have := congrArg Fin.val h; simp [r0] at this; omega
          simp [M1, M, e, hne, hentry, i.2, j.2]
        · have hne : Fin.castAdd n i ≠ r0 := fun h => by
            have := congrArg Fin.val h; simp [r0] at this; omega
          have hnot : ¬ (m + j.1 < m) := by omega
          simp [M1, M, e, hne, hentry, i.2, hnot]
        · by_cases hi0 : i.1 = 0
          · have heq : Fin.natAdd m i = r0 := Fin.ext (by simp [r0, hi0])
            have hne : j.1 ≠ m := by omega
            simp [M1, e, heq, hne]
          · have hne : Fin.natAdd m i ≠ r0 := fun h => by
              have := congrArg Fin.val h; simp [r0] at this; omega
            have hnot1 : ¬ (m + i.1 < m) := by omega
            have hnot2 : ¬ (m ≤ j.1) := by omega
            simp [M1, M, e, hne, hentry, hi0, hnot1, hnot2]
        · by_cases hi0 : i.1 = 0
          · have heq : Fin.natAdd m i = r0 := Fin.ext (by simp [r0, hi0])
            simp [M1, e, heq, hi0]
          · have hne : Fin.natAdd m i ≠ r0 := fun h => by
              have := congrArg Fin.val h; simp [r0] at this; omega
            have hnot1 : ¬ (m + i.1 < m) := by omega
            have hne_m : m + i.1 ≠ m := by omega
            have hle : m ≤ m + j.1 := by omega
            simp only [Matrix.submatrix_apply, M1, M, e, finSumFinEquiv_apply_right,
              Matrix.updateRow_ne hne, hentry, Fin.val_natAdd, hnot1, hne_m, hle, ↓reduceDIte,
              ↓reduceIte, Matrix.fromBlocks_apply₂₂, Matrix.of_apply, hi0]
            congr 1 <;> (apply Fin.ext; dsimp; omega)
      rw [hblk, Matrix.permanent_fromBlocks_zero₂₁, hperm_row0 hn1, hAperm]
      have hBint' : (Matrix.of fun i j : Fin (n - 1) =>
          matOfCode N n Bρ ⟨i.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩).permanent = 1 := hBint
      rw [hBint', mul_one]
    have hM2 : M2.permanent = Q := by
      let sw : Equiv.Perm (Fin (m + n)) := Equiv.swap ⟨0, by omega⟩ r0
      rw [← Matrix.permanent_submatrix_equiv_equiv (e.trans sw) e]
      have hblk : M2.submatrix (sw ∘ e) e =
          Matrix.fromBlocks
            (Matrix.of fun i j : Fin m =>
              if i.1 = 0 then (if j.1 = 0 then 1 else 0) else matOfCode N m Aρ i j)
            0
            (Matrix.of fun i j => if i.1 = 0 then matOfCode N m Aρ ⟨0, by omega⟩ j else 0)
            (matOfCode N n Bρ) := by
        refine Matrix.ext fun x y => ?_
        rcases x with i | i <;> rcases y with j | j
        · by_cases hi0 : i.1 = 0
          · have hsw : sw (Fin.castAdd n i) = r0 := by
              have h0 : Fin.castAdd n i = ⟨0, by omega⟩ := Fin.ext (by simp [hi0])
              rw [h0]; exact Equiv.swap_apply_left _ _
            simp [M2, e, hsw, hi0]
          · have hne0 : Fin.castAdd n i ≠ ⟨0, by omega⟩ := fun h => by
              have := congrArg Fin.val h; simp at this; omega
            have hnem : Fin.castAdd n i ≠ r0 := fun h => by
              have := congrArg Fin.val h; simp [r0] at this; omega
            have hsw : sw (Fin.castAdd n i) = Fin.castAdd n i :=
              Equiv.swap_apply_of_ne_of_ne hne0 hnem
            simp [M2, M, e, hsw, hnem, hentry, hi0, i.2, j.2]
        · by_cases hi0 : i.1 = 0
          · have hsw : sw (Fin.castAdd n i) = r0 := by
              have h0 : Fin.castAdd n i = ⟨0, by omega⟩ := Fin.ext (by simp [hi0])
              rw [h0]; exact Equiv.swap_apply_left _ _
            simp [M2, e, hsw, show m ≠ 0 by omega]
          · have hne0 : Fin.castAdd n i ≠ ⟨0, by omega⟩ := fun h => by
              have := congrArg Fin.val h; simp at this; omega
            have hnem : Fin.castAdd n i ≠ r0 := fun h => by
              have := congrArg Fin.val h; simp [r0] at this; omega
            have hsw : sw (Fin.castAdd n i) = Fin.castAdd n i :=
              Equiv.swap_apply_of_ne_of_ne hne0 hnem
            have hnot : ¬ (m + j.1 < m) := by omega
            simp [M2, M, e, hsw, hnem, hentry, hi0, i.2, hnot]
        · by_cases hi0 : i.1 = 0
          · have hsw : sw (Fin.natAdd m i) = ⟨0, by omega⟩ := by
              have hm : Fin.natAdd m i = r0 := Fin.ext (by simp [r0, hi0])
              rw [hm]; exact Equiv.swap_apply_right _ _
            have hnem : (⟨0, by omega⟩ : Fin (m + n)) ≠ r0 := fun h => by
              have := congrArg Fin.val h; simp [r0] at this; omega
            simp [M2, M, e, hsw, hnem, hentry, hi0, show 0 < m by omega, j.2]
          · have hne0 : Fin.natAdd m i ≠ ⟨0, by omega⟩ := fun h => by
              have := congrArg Fin.val h; simp at this; omega
            have hnem : Fin.natAdd m i ≠ r0 := fun h => by
              have := congrArg Fin.val h; simp [r0] at this; omega
            have hsw : sw (Fin.natAdd m i) = Fin.natAdd m i :=
              Equiv.swap_apply_of_ne_of_ne hne0 hnem
            have hnot1 : ¬ (m + i.1 < m) := by omega
            have hnot2 : ¬ (m ≤ j.1) := by omega
            simp [M2, M, e, hsw, hnem, hentry, hi0, hnot1, hnot2]
        · by_cases hi0 : i.1 = 0
          · have hsw : sw (Fin.natAdd m i) = ⟨0, by omega⟩ := by
              have hm : Fin.natAdd m i = r0 := Fin.ext (by simp [r0, hi0])
              rw [hm]; exact Equiv.swap_apply_right _ _
            have hnem : (⟨0, by omega⟩ : Fin (m + n)) ≠ r0 := fun h => by
              have := congrArg Fin.val h; simp [r0] at this; omega
            have hnot : ¬ (m + j.1 < m) := by omega
            simp only [Matrix.submatrix_apply, Function.comp_apply, M2, M, e,
              finSumFinEquiv_apply_right, hsw, Matrix.updateRow_ne hnem, hentry, Fin.val_natAdd,
              show 0 < m by omega, hnot, ↓reduceDIte, ↓reduceIte, Matrix.fromBlocks_apply₂₂]
            congr 1 <;> (apply Fin.ext; dsimp; omega)
          · have hne0 : Fin.natAdd m i ≠ ⟨0, by omega⟩ := fun h => by
              have := congrArg Fin.val h; simp at this; omega
            have hnem : Fin.natAdd m i ≠ r0 := fun h => by
              have := congrArg Fin.val h; simp [r0] at this; omega
            have hsw : sw (Fin.natAdd m i) = Fin.natAdd m i :=
              Equiv.swap_apply_of_ne_of_ne hne0 hnem
            have hnot1 : ¬ (m + i.1 < m) := by omega
            have hne_m : m + i.1 ≠ m := by omega
            have hle : m ≤ m + j.1 := by omega
            simp only [Matrix.submatrix_apply, Function.comp_apply, M2, M, e,
              finSumFinEquiv_apply_right, hsw, Matrix.updateRow_ne hnem, hentry, Fin.val_natAdd,
              hnot1, hne_m, hle, ↓reduceDIte, ↓reduceIte, Matrix.fromBlocks_apply₂₂]
            congr 1 <;> (apply Fin.ext; dsimp; omega)
      change (M2.submatrix (sw ∘ e) e).permanent = Q
      rw [hblk, Matrix.permanent_fromBlocks_zero₁₂, hperm_row0 hm1, hBperm]
      have hAint' : (Matrix.of fun i j : Fin (m - 1) =>
          matOfCode N m Aρ ⟨i.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩).permanent = 1 := hAint
      rw [hAint', one_mul]
    change M.permanent = P + Q
    rw [hsplit, Matrix.permanent_updateRow_add, Matrix.updateRow_eq_self, hupd, hM1, hM2]
  · change (matInternal N (m + n) ρA).permanent = 1
    let eInt : Fin (m - 1) ⊕ Fin n ≃ Fin (m + n - 1) :=
      finSumFinEquiv.trans (finCongr (by omega))
    rw [← Matrix.permanent_submatrix_equiv_equiv eInt eInt]
    have hblk : (matInternal N (m + n) ρA).submatrix eInt eInt =
        Matrix.fromBlocks (matInternal N m Aρ) 0 0
          (Matrix.of fun i j : Fin n =>
            if i.1 = 0 then (if j.1 = 0 then 1 else 0) else matOfCode N n Bρ i j) := by
      refine Matrix.ext fun x y => ?_
      rcases x with i | i <;> rcases y with j | j
      · have hi : i.1 + 1 < m := by omega
        have hj : j.1 + 1 < m := by omega
        simp [matInternal, hentry, eInt, hi, hj]
      · have hi : i.1 + 1 < m := by omega
        have hj : ¬ (m - 1 + j.1 + 1 < m) := by omega
        simp [matInternal, hentry, eInt, hi, hj]
      · have hi : ¬ (m - 1 + i.1 + 1 < m) := by omega
        by_cases hi0 : i.1 = 0
        · have him : m - 1 + i.1 + 1 = m := by omega
          have hjm : j.1 + 1 ≠ m := by omega
          simp [matInternal, hentry, eInt, him, hjm]
        · have hnem : m - 1 + i.1 + 1 ≠ m := by omega
          have hle : ¬ (m ≤ j.1 + 1) := by omega
          simp [matInternal, hentry, eInt, hi, hnem, hle]
      · by_cases hi0 : i.1 = 0
        · have him' : m - 1 + 1 = m := by omega
          have hiff : m - 1 + j.1 + 1 = m ↔ j.1 = 0 := by omega
          simp [matInternal, hentry, eInt, hi0, him', hiff]
        · have hi : ¬ (m - 1 + i.1 + 1 < m) := by omega
          have hnem : m - 1 + i.1 + 1 ≠ m := by omega
          have hle : m ≤ m - 1 + j.1 + 1 := by omega
          simp only [Matrix.submatrix_apply, matInternal, Matrix.of_apply, hentry, eInt,
            Equiv.trans_apply, finSumFinEquiv_apply_right, finCongr_apply, Fin.val_cast,
            Fin.val_natAdd, hi, hnem, hle, ↓reduceDIte, ↓reduceIte, Matrix.fromBlocks_apply₂₂, hi0]
          congr 1 <;> (apply Fin.ext; dsimp; omega)
    rw [hblk, Matrix.permanent_fromBlocks_zero₂₁, hperm_row0 hn1, hAint]
    have hBint' : (Matrix.of fun i j : Fin (n - 1) =>
        matOfCode N n Bρ ⟨i.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩).permanent = 1 := hBint
    rw [hBint', one_mul]

private theorem foldl_permRPNStep_formula {N : ℕ} (F : Formula (arithSignature ℚ) N)
    (stack : List MatCode) :
    ∃ M : MatCode, IsRootedMat N (fPoly F) M ∧
      (formulaRPNTokens F).foldl permRPNStep stack = M :: stack := by
  induction F generalizing stack with
  | input i =>
    refine ⟨(1, [.inl i.1]), ?_, by simp [formulaRPNTokens_input, permRPNStep]⟩
    rw [fPoly_input]
    exact isRootedMat_leafVar i
  | gate op args ih =>
    cases op with
    | const c =>
      refine ⟨(1, [.inr c]), ?_, by simp [formulaRPNTokens_const, permRPNStep, ArithOp.equivSum]⟩
      have hpoly : fPoly (.gate (.const c) args) = C c := by
        rw [fPoly_eq, Formula.eval_gate, arithInterpretationWith_const]
      rw [hpoly]
      exact isRootedMat_leafConst c
    | add =>
      obtain ⟨M0, hM0, hfold0⟩ := ih 0 stack
      obtain ⟨M1, hM1, hfold1⟩ := ih 1 (M0 :: stack)
      refine ⟨rootedAddCode M0 M1, ?_, ?_⟩
      · have hpoly : fPoly (.gate .add args) = fPoly (args 0) + fPoly (args 1) := by
          rw [fPoly_eq, Formula.eval_gate, arithInterpretationWith_add, ← fPoly_eq, ← fPoly_eq]
        rw [hpoly]
        exact isRootedMat_rootedAdd hM0 hM1
      · simp only [formulaRPNTokens_add, List.foldl_append, hfold0, hfold1, List.foldl_cons,
          List.foldl_nil, permRPNStep, Sum.elim_inr, ArithOp.equivSum, Equiv.coe_fn_mk,
          Sum.elim_inl, List.length_cons]
        simp
    | mul =>
      obtain ⟨M0, hM0, hfold0⟩ := ih 0 stack
      obtain ⟨M1, hM1, hfold1⟩ := ih 1 (M0 :: stack)
      refine ⟨rootedMulCode M0 M1, ?_, ?_⟩
      · have hpoly : fPoly (.gate .mul args) = fPoly (args 0) * fPoly (args 1) := by
          rw [fPoly_eq, Formula.eval_gate, arithInterpretationWith_mul, ← fPoly_eq, ← fPoly_eq]
        rw [hpoly]
        exact isRootedMat_rootedMul hM0 hM1
      · simp only [formulaRPNTokens_mul, List.foldl_append, hfold0, hfold1, List.foldl_cons,
          List.foldl_nil, permRPNStep, Sum.elim_inr, ArithOp.equivSum, Equiv.coe_fn_mk,
          Sum.elim_inl, List.length_cons]
        simp

/-- Correctness of `permSimFormula` on every rational arithmetic formula. -/
theorem permSimFormula_spec {N : ℕ} (F : Formula (arithSignature ℚ) N) :
    let res := permSimFormula (formulaToRPN F)
    res.2.1 ≠ 0 ∧ ValidSubst ((permFamily ℚ).vars res.1) N res.2.2 ∧
      fPoly F = C res.2.1 * projection (substOfList res.2.2) ((permFamily ℚ).poly res.1) := by
  obtain ⟨M, ⟨_, _, hval, hperm, _⟩, hfold⟩ := foldl_permRPNStep_formula F []
  have hres : permSimFormula (formulaToRPN F) = (M.1, 1, M.2) := by
    simp [permSimFormula, formulaToRPN_snd, hfold]
  rw [hres]
  refine ⟨one_ne_zero, hval, ?_⟩
  simp only [map_one, one_mul]
  change fPoly F = (projection (substOfList (m := M.1 * M.1) (n := N) M.2))
    (genericMatrix ℚ M.1).permanent
  rw [AlgHom.map_permanent]
  exact hperm.symm

private theorem computableInPolyTime_rootedMulCode :
    ComputableInPolyTime (fun p : MatCode × MatCode => rootedMulCode p.1 p.2)
      (encPair encMatCode encMatCode) encMatCode := by
  let eP := encPair encMatCode encMatCode
  have hA : ComputableInPolyTime (fun p : MatCode × MatCode => p.1) eP encMatCode :=
    ComputableInPolyTime.fst _ _
  have hB : ComputableInPolyTime (fun p : MatCode × MatCode => p.2) eP encMatCode :=
    ComputableInPolyTime.snd _ _
  have hm : ComputableInPolyTime (fun p : MatCode × MatCode => p.1.1) eP encUnary := hA.fst'
  have hn : ComputableInPolyTime (fun p : MatCode × MatCode => p.2.1) eP encUnary := hB.fst'
  have hd : ComputableInPolyTime (fun p : MatCode × MatCode => p.1.1 + p.2.1) eP encUnary :=
    ComputableInPolyTime.unary_add' hm hn
  have hrange : ComputableInPolyTime
      (fun p : MatCode × MatCode => List.range ((p.1.1 + p.2.1) * (p.1.1 + p.2.1)))
      eP (encList encUnary) :=
    ComputableInPolyTime.unary_range' (ComputableInPolyTime.unary_mul' hd hd)
  have hentry : ComputableInPolyTime
      (fun q : (MatCode × MatCode) × ℕ => rootedMulEntry q.1.1 q.1.2 q.2)
      (encPair eP encUnary) (encSum encUnary encRat) := by
    let eQ := encPair eP encUnary
    have hq1 : ComputableInPolyTime (fun q : (MatCode × MatCode) × ℕ => q.1) eQ eP :=
      ComputableInPolyTime.fst _ _
    have hidx : ComputableInPolyTime (fun q : (MatCode × MatCode) × ℕ => q.2) eQ encUnary :=
      ComputableInPolyTime.snd _ _
    have hm' := hm.comp hq1
    have hn' := hn.comp hq1
    have hd' := hd.comp hq1
    have hA2 : ComputableInPolyTime (fun q : (MatCode × MatCode) × ℕ => q.1.1.2) eQ encSubst :=
      (hA.snd').comp hq1
    have hB2 : ComputableInPolyTime (fun q : (MatCode × MatCode) × ℕ => q.1.2.2) eQ encSubst :=
      (hB.snd').comp hq1
    obtain ⟨hr, hc⟩ := unary_divMod_poly hidx hd'
    have hc' : ComputableInPolyTime
        (fun q : (MatCode × MatCode) × ℕ =>
          if (q.2 % (q.1.1.1 + q.1.2.1) == 0) then q.1.1.1
          else if (q.2 % (q.1.1.1 + q.1.2.1) == q.1.1.1) then 0
          else q.2 % (q.1.1.1 + q.1.2.1))
        eQ encUnary :=
      ComputableInPolyTime.ite'
        (ComputableInPolyTime.unary_beq hc (ComputableInPolyTime.const 0)) hm'
        (ComputableInPolyTime.ite'
          (ComputableInPolyTime.unary_beq hc hm') (ComputableInPolyTime.const 0) hc)
    have hlt_r : ComputableInPolyTime
        (fun q : (MatCode × MatCode) × ℕ => decide (q.2 / (q.1.1.1 + q.1.2.1) < q.1.1.1))
        eQ encBool := ComputableInPolyTime.unary_lt.comp (hr.prod hm')
    have hlt_c' : ComputableInPolyTime
        (fun q : (MatCode × MatCode) × ℕ =>
          decide ((if (q.2 % (q.1.1.1 + q.1.2.1) == 0) then q.1.1.1
            else if (q.2 % (q.1.1.1 + q.1.2.1) == q.1.1.1) then 0
            else q.2 % (q.1.1.1 + q.1.2.1)) < q.1.1.1))
        eQ encBool := ComputableInPolyTime.unary_lt.comp (hc'.prod hm')
    have hgetA := ComputableInPolyTime.listGetDWithInput hA2
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hr hm') hc')
      (Sum.inr (0 : ℚ))
    have hgetB := ComputableInPolyTime.listGetDWithInput hB2
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.unary_sub' hr hm') hn')
        (ComputableInPolyTime.unary_sub' hc' hm'))
      (Sum.inr (0 : ℚ))
    have h1cond := bool_and_poly
      (ComputableInPolyTime.unary_beq hr hm')
      (ComputableInPolyTime.unary_beq hc' (ComputableInPolyTime.const 0))
    exact ComputableInPolyTime.ite' hlt_r
      (ComputableInPolyTime.ite' hlt_c' hgetA (ComputableInPolyTime.const (Sum.inr (0 : ℚ))))
      (ComputableInPolyTime.ite' hlt_c'
        (ComputableInPolyTime.ite' h1cond
          (ComputableInPolyTime.const (Sum.inr (1 : ℚ)))
          (ComputableInPolyTime.const (Sum.inr (0 : ℚ))))
        hgetB)
  exact hd.prod (ComputableInPolyTime.mapWithInput hrange hentry)

private theorem computableInPolyTime_rootedAddCode :
    ComputableInPolyTime (fun p : MatCode × MatCode => rootedAddCode p.1 p.2)
      (encPair encMatCode encMatCode) encMatCode := by
  let eP := encPair encMatCode encMatCode
  have hA : ComputableInPolyTime (fun p : MatCode × MatCode => p.1) eP encMatCode :=
    ComputableInPolyTime.fst _ _
  have hB : ComputableInPolyTime (fun p : MatCode × MatCode => p.2) eP encMatCode :=
    ComputableInPolyTime.snd _ _
  have hm : ComputableInPolyTime (fun p : MatCode × MatCode => p.1.1) eP encUnary := hA.fst'
  have hn : ComputableInPolyTime (fun p : MatCode × MatCode => p.2.1) eP encUnary := hB.fst'
  have hd : ComputableInPolyTime (fun p : MatCode × MatCode => p.1.1 + p.2.1) eP encUnary :=
    ComputableInPolyTime.unary_add' hm hn
  have hrange : ComputableInPolyTime
      (fun p : MatCode × MatCode => List.range ((p.1.1 + p.2.1) * (p.1.1 + p.2.1)))
      eP (encList encUnary) :=
    ComputableInPolyTime.unary_range' (ComputableInPolyTime.unary_mul' hd hd)
  have hentry : ComputableInPolyTime
      (fun q : (MatCode × MatCode) × ℕ => rootedAddEntry q.1.1 q.1.2 q.2)
      (encPair eP encUnary) (encSum encUnary encRat) := by
    let eQ := encPair eP encUnary
    have hq1 : ComputableInPolyTime (fun q : (MatCode × MatCode) × ℕ => q.1) eQ eP :=
      ComputableInPolyTime.fst _ _
    have hidx : ComputableInPolyTime (fun q : (MatCode × MatCode) × ℕ => q.2) eQ encUnary :=
      ComputableInPolyTime.snd _ _
    have hm' := hm.comp hq1
    have hn' := hn.comp hq1
    have hd' := hd.comp hq1
    have hA2 : ComputableInPolyTime (fun q : (MatCode × MatCode) × ℕ => q.1.1.2) eQ encSubst :=
      (hA.snd').comp hq1
    have hB2 : ComputableInPolyTime (fun q : (MatCode × MatCode) × ℕ => q.1.2.2) eQ encSubst :=
      (hB.snd').comp hq1
    obtain ⟨hr, hc⟩ := unary_divMod_poly hidx hd'
    have hrm_lt := ComputableInPolyTime.unary_lt.comp (hr.prod hm')
    have hcm_lt := ComputableInPolyTime.unary_lt.comp (hc.prod hm')
    have hmc_le := ComputableInPolyTime.unary_le.comp (hm'.prod hc)
    have hmr_lt := ComputableInPolyTime.unary_lt.comp (hm'.prod hr)
    have hgetA := ComputableInPolyTime.listGetDWithInput hA2
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hr hm') hc)
      (Sum.inr (0 : ℚ))
    have hgetB0 := ComputableInPolyTime.listGetDWithInput hB2
      (ComputableInPolyTime.unary_sub' hc hm') (Sum.inr (0 : ℚ))
    have hgetB := ComputableInPolyTime.listGetDWithInput hB2
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.unary_sub' hr hm') hn')
        (ComputableInPolyTime.unary_sub' hc hm'))
      (Sum.inr (0 : ℚ))
    exact ComputableInPolyTime.ite' (bool_and_poly hrm_lt hcm_lt) hgetA
      (ComputableInPolyTime.ite'
        (bool_and_poly (ComputableInPolyTime.unary_beq hr (ComputableInPolyTime.const 0)) hmc_le)
        hgetB0
        (ComputableInPolyTime.ite'
          (bool_and_poly (ComputableInPolyTime.unary_beq hr hm')
            (bool_or_poly (ComputableInPolyTime.unary_beq hc (ComputableInPolyTime.const 0))
              (ComputableInPolyTime.unary_beq hc hm')))
          (ComputableInPolyTime.const (Sum.inr (1 : ℚ)))
          (ComputableInPolyTime.ite' (bool_and_poly hmr_lt hmc_le) hgetB
            (ComputableInPolyTime.const (Sum.inr (0 : ℚ))))))
  exact hd.prod (ComputableInPolyTime.mapWithInput hrange hentry)

/-- Polynomial-time certificate for `permSimFormula`. -/
theorem computableInPolyTime_permSimFormula :
    ComputableInPolyTime permSimFormula encArithFormulaCode
      (encPair encUnary (encPair encRat encSubst)) := by
  let encTok : (ℕ ⊕ ArithOp ℚ) ↪ List Bool := encSum encUnary (ArithOp.encoding encRat)
  let encStack : List MatCode ↪ List Bool := encList encMatCode
  have hstep : ComputableInPolyTime (fun p : List MatCode × (ℕ ⊕ ArithOp ℚ) => permRPNStep p.1 p.2)
      (encPair encStack encTok) encStack := by
    let eP := encPair encStack encTok
    refine ComputableInPolyTime.sumElimWithInput (ComputableInPolyTime.snd _ _) ?_ ?_
    · have hv : ComputableInPolyTime (fun q : (List MatCode × (ℕ ⊕ ArithOp ℚ)) × ℕ => q.2)
          (encPair eP encUnary) encUnary := ComputableInPolyTime.snd _ _
      have hst : ComputableInPolyTime (fun q : (List MatCode × (ℕ ⊕ ArithOp ℚ)) × ℕ => q.1.1)
          (encPair eP encUnary) encStack :=
        (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
      have hleaf : ComputableInPolyTime
          (fun q : (List MatCode × (ℕ ⊕ ArithOp ℚ)) × ℕ => ((1, [.inl q.2]) : MatCode))
          (encPair eP encUnary) encMatCode :=
        (ComputableInPolyTime.const 1).prod
          (ComputableInPolyTime.cons'
            ((ComputableInPolyTime.sumInl encUnary encRat).comp hv)
            (ComputableInPolyTime.const []))
      exact ComputableInPolyTime.cons' hleaf hst
    · have hop : ComputableInPolyTime
          (fun q : (List MatCode × (ℕ ⊕ ArithOp ℚ)) × ArithOp ℚ => ArithOp.equivSum q.2)
          (encPair eP (ArithOp.encoding encRat)) (encSum encBool encRat) :=
        (ComputableInPolyTime.of_eq (f := ArithOp.equivSum)
          (encIn := ArithOp.encoding encRat) (encOut := encSum encBool encRat)
          fun _ => rfl).comp (ComputableInPolyTime.snd _ _)
      refine ComputableInPolyTime.sumElimWithInput hop ?_ ?_
      · let eB := encPair (encPair eP (ArithOp.encoding encRat)) encBool
        have hst : ComputableInPolyTime
            (fun r : ((List MatCode × (ℕ ⊕ ArithOp ℚ)) × ArithOp ℚ) × Bool => r.1.1.1)
            eB encStack :=
          (ComputableInPolyTime.fst _ _).comp
            ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
        have hlen := (ComputableInPolyTime.length_list encMatCode).comp hst
        have hge2 := ComputableInPolyTime.unary_le.comp ((ComputableInPolyTime.const 2).prod hlen)
        have hB := (ComputableInPolyTime.headD (encA := encMatCode) (encL := encStack)
          (1, [.inr 0])).comp hst
        have hrest := (ComputableInPolyTime.listTail encMatCode).comp hst
        have hA := (ComputableInPolyTime.headD (encA := encMatCode) (encL := encStack)
          (1, [.inr 0])).comp hrest
        have htail2 := (ComputableInPolyTime.listTail encMatCode).comp hrest
        have hcomb := ComputableInPolyTime.ite' (ComputableInPolyTime.snd _ _)
          (computableInPolyTime_rootedMulCode.comp (hA.prod hB))
          (computableInPolyTime_rootedAddCode.comp (hA.prod hB))
        exact ComputableInPolyTime.ite' hge2 (ComputableInPolyTime.cons' hcomb htail2) hst
      · let eR := encPair (encPair eP (ArithOp.encoding encRat)) encRat
        have hst : ComputableInPolyTime
            (fun r : ((List MatCode × (ℕ ⊕ ArithOp ℚ)) × ArithOp ℚ) × ℚ => r.1.1.1)
            eR encStack :=
          (ComputableInPolyTime.fst _ _).comp
            ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
        have hleaf : ComputableInPolyTime
            (fun r : ((List MatCode × (ℕ ⊕ ArithOp ℚ)) × ArithOp ℚ) × ℚ =>
              ((1, [.inr r.2]) : MatCode))
            eR encMatCode :=
          (ComputableInPolyTime.const 1).prod
            (ComputableInPolyTime.cons'
              ((ComputableInPolyTime.sumInr encUnary encRat).comp (ComputableInPolyTime.snd _ _))
              (ComputableInPolyTime.const []))
        exact ComputableInPolyTime.cons' hleaf hst
  let maxTokLen (code : ArithFormulaCode) : ℕ :=
    (encArithFormulaCode code).length + (encRat 0).length + (encRat 1).length + 4
  let L (code : ArithFormulaCode) : ℕ := code.2.length
  let matBound (code : ArithFormulaCode) : ℕ :=
    2 * L code + 1 + (L code * L code) * (2 * maxTokLen code + 1)
  let stackBound (code : ArithFormulaCode) : ℕ :=
    L code * (2 * matBound code + 1)
  have hL_poly : PolyBounded (fun code => (encArithFormulaCode code).length) L :=
    ((ComputableInPolyTime.length_list encTok).comp (ComputableInPolyTime.snd _ _)).polyBounded
  have hTok_poly : PolyBounded (fun code => (encArithFormulaCode code).length) maxTokLen :=
    PolyBounded.self.add (PolyBounded.const ((encRat 0).length + (encRat 1).length + 4))
  have hStack_poly : PolyBounded (fun code => (encArithFormulaCode code).length) stackBound :=
    hL_poly.mul
      (((PolyBounded.const 2).mul
        ((((PolyBounded.const 2).mul hL_poly).add (PolyBounded.const 1)).add
          ((hL_poly.mul hL_poly).mul (((PolyBounded.const 2).mul hTok_poly).add
            (PolyBounded.const 1))))).add (PolyBounded.const 1))
  let Inv (code : ArithFormulaCode) (consumed : List (ℕ ⊕ ArithOp ℚ)) (st : List MatCode) : Prop :=
    (st.map Prod.fst).sum ≤ consumed.length ∧
    (∀ M ∈ st, 1 ≤ M.1 ∧ M.2.length = M.1 * M.1 ∧
      ∀ e ∈ M.2, (encSum encUnary encRat e).length ≤ maxTokLen code)
  have hfold : ComputableInPolyTime (fun code : ArithFormulaCode => code.2.foldl permRPNStep [])
      encArithFormulaCode encStack := by
    refine (ComputableInPolyTime.foldl_spec
      (ComputableInPolyTime.snd encUnary (encList encTok))
      (ComputableInPolyTime.const []) hstep Inv ?_ ?_ hStack_poly ?_).1
    · intro code; simp [Inv]
    · intro code consumed st tok hpref ⟨hsum, hmem⟩
      have htok_mem : tok ∈ code.2 := hpref.subset (by simp)
      have htok_le : (encTok tok).length ≤ (encArithFormulaCode code).length :=
        (mem_length_le_encList' encTok htok_mem).trans
          (length_le_encPair_right encUnary (encList encTok) code)
      cases tok with
      | inl v =>
        refine ⟨by simp [permRPNStep]; omega, fun M hM => ?_⟩
        rcases List.mem_cons.1 hM with rfl | hM'
        · refine ⟨le_rfl, by simp, fun e he => ?_⟩
          simp only [List.mem_singleton] at he; subst he
          have hv_le : (encSum encUnary encRat (.inl v)).length = (encTok (.inl v)).length := by
            simp [encTok]
          rw [hv_le]; dsimp only [maxTokLen]; omega
        · exact hmem M hM'
      | inr op =>
        cases op with
        | const q =>
          refine ⟨by simp [permRPNStep, ArithOp.equivSum]; omega, fun M hM => ?_⟩
          rcases List.mem_cons.1 hM with rfl | hM'
          · refine ⟨le_rfl, by simp, fun e he => ?_⟩
            simp only [List.mem_singleton] at he; subst he
            have hq_le : (encSum encUnary encRat (.inr q)).length ≤
                (encTok (.inr (.const q))).length := by
              simp [encTok, ArithOp.encoding, ArithOp.equivSum]
            dsimp only [maxTokLen]; omega
          · exact hmem M hM'
        | add =>
          cases st with
          | nil => exact ⟨by simp [permRPNStep, ArithOp.equivSum], hmem⟩
          | cons B st1 =>
            cases st1 with
            | nil =>
              refine ⟨?_, ?_⟩
              · simp [permRPNStep, ArithOp.equivSum] at hsum ⊢; omega
              · simpa [permRPNStep, ArithOp.equivSum] using hmem
            | cons A rest =>
              have hB := hmem B (List.mem_cons_self ..)
              have hA := hmem A (List.mem_cons_of_mem B (List.mem_cons_self ..))
              simp only [permRPNStep, Sum.elim_inr, ArithOp.equivSum, Equiv.coe_fn_mk,
                Sum.elim_inl, List.length_cons, Nat.le_add_left, decide_true, ↓reduceIte,
                List.headD_cons, List.tail_cons, Bool.false_eq_true]
              refine ⟨?_, fun M hM => ?_⟩
              · simp only [List.map_cons, List.sum_cons, rootedAddCode, List.length_append,
                  List.length_singleton] at hsum ⊢
                omega
              · rcases List.mem_cons.1 hM with rfl | hM'
                · refine ⟨by dsimp [rootedAddCode]; omega, by simp [rootedAddCode], fun e he => ?_⟩
                  obtain ⟨idx, -, rfl⟩ := List.mem_map.1 he
                  rcases rootedAddEntry_mem_or (A := A) (B := B) (idx := idx) with h1 | h2 | h3 | h4
                  · exact hA.2.2 _ h1
                  · exact hB.2.2 _ h2
                  · rw [h3, length_encSum]; simp only [Sum.elim_inr]; dsimp only [maxTokLen]; omega
                  · rw [h4, length_encSum]; simp only [Sum.elim_inr]; dsimp only [maxTokLen]; omega
                · exact hmem M (List.mem_cons_of_mem B (List.mem_cons_of_mem A hM'))
        | mul =>
          cases st with
          | nil => exact ⟨by simp [permRPNStep, ArithOp.equivSum], hmem⟩
          | cons B st1 =>
            cases st1 with
            | nil =>
              refine ⟨?_, ?_⟩
              · simp [permRPNStep, ArithOp.equivSum] at hsum ⊢; omega
              · simpa [permRPNStep, ArithOp.equivSum] using hmem
            | cons A rest =>
              have hB := hmem B (List.mem_cons_self ..)
              have hA := hmem A (List.mem_cons_of_mem B (List.mem_cons_self ..))
              simp only [permRPNStep, Sum.elim_inr, ArithOp.equivSum, Equiv.coe_fn_mk,
                Sum.elim_inl, List.length_cons, Nat.le_add_left, decide_true, ↓reduceIte,
                List.headD_cons, List.tail_cons]
              refine ⟨?_, fun M hM => ?_⟩
              · simp only [List.map_cons, List.sum_cons, rootedMulCode, List.length_append,
                  List.length_singleton] at hsum ⊢
                omega
              · rcases List.mem_cons.1 hM with rfl | hM'
                · refine ⟨by dsimp [rootedMulCode]; omega, by simp [rootedMulCode], fun e he => ?_⟩
                  obtain ⟨idx, -, rfl⟩ := List.mem_map.1 he
                  rcases rootedMulEntry_mem_or (A := A) (B := B) (idx := idx) with h1 | h2 | h3 | h4
                  · exact hA.2.2 _ h1
                  · exact hB.2.2 _ h2
                  · rw [h3, length_encSum]; simp only [Sum.elim_inr]; dsimp only [maxTokLen]; omega
                  · rw [h4, length_encSum]; simp only [Sum.elim_inr]; dsimp only [maxTokLen]; omega
                · exact hmem M (List.mem_cons_of_mem B (List.mem_cons_of_mem A hM'))
    · intro code consumed st hpref ⟨hsum, hmem⟩
      have hcons_le : consumed.length ≤ L code := hpref.length_le
      have hst_len : st.length ≤ L code := by
        have hle : st.length ≤ (st.map Prod.fst).sum := by
          clear hsum hcons_le hpref
          induction st with
          | nil => simp
          | cons M rest ih =>
            have hM := (hmem M (List.mem_cons_self ..)).1
            have hrest := ih fun N hN => hmem N (List.mem_cons_of_mem M hN)
            simp only [List.length_cons, List.map_cons, List.sum_cons]
            omega
        omega
      refine (length_encList_le encMatCode st (b := matBound code) fun M hM => ?_).trans
        (Nat.mul_le_mul_right _ hst_len)
      have hM_info := hmem M hM
      have hM1_le : M.1 ≤ L code := by
        have hle : M.1 ≤ (st.map Prod.fst).sum := List.le_sum_of_mem (List.mem_map.2 ⟨M, hM, rfl⟩)
        omega
      have hM2_enc : (encSubst M.2).length ≤ (L code * L code) * (2 * maxTokLen code + 1) := by
        refine (length_encList_le (encSum encUnary encRat) M.2 hM_info.2.2).trans ?_
        rw [hM_info.2.1]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hM1_le hM1_le)
      rw [encMatCode, length_encPair]
      simp only [encUnary_apply, List.length_replicate, matBound]
      omega
  have htop : ComputableInPolyTime
      (fun code : ArithFormulaCode => (code.2.foldl permRPNStep []).headD (1, [.inr 0]))
      encArithFormulaCode encMatCode :=
    (ComputableInPolyTime.headD (encA := encMatCode) (encL := encStack) (1, [.inr 0])).comp hfold
  exact htop.fst'.prod ((ComputableInPolyTime.const (1 : ℚ)).prod htop.snd')

end Papers.arxiv_2502_02442
