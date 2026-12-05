module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex B. Grilo, Álvaro Yángüez, "Quantum
   pseudoresources imply cryptography", arXiv:2504.15025, https://arxiv.org/abs/2504.15025, DOI:
   https://doi.org/10.62056/ahbngyl7s. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_15025.LOCC
public import CslibFrontier.Computability.Circuit.Quantum.Parallel
public import Mathlib.Algebra.Polynomial.Eval.Defs

import Mathlib.Data.Fin.Tuple.Basic

/-!
# LOCC Circuit Descriptions and Deferred Measurement (`arXiv:2504.15025`, Def. 2.2)

This module formalizes circuit descriptions of LOCC maps and efficient LOCC families
(Definition 2.2, `main.tex:239–252`) over `Cslib.Quantum.GateCode`:
* `remapGateCode`, `Circuit.ofCodes_map_remap`: remapping well-formed gate codes along any wire
  embedding `Fin m ↪ Fin N`.
* `LOCCCircuit`: `r`-round alternating circuits `(C_{A,i}, C_{B,i})` with local ancillas `A'`, `B'`,
  communication register `C` measured in the computational basis after each party's turn, and
  explicit gate count including ancilla creations and qubit measurements.
* `LOCCCircuit.toLOCCMap`: exact translation into a finite-round `LOCCMap`.
* `LOCCCircuit.deferredGates` & `LOCCCircuit.deferred_partialTrace_eq_apply`: polynomial-size
  unitary deferred-measurement circuit whose partial trace over trash/communication/environment
  qubits equals `C.apply ρ` identically.
* `keyedInputState` & `loccMap_attachKey`: classical key attachment `|k⟩⟨k|_{A'} ⊗ ρ ⊗ |k⟩⟨k|_{B'}`
  (`main.tex:337`).
* `EfficientLOCCFamily`: polynomially gate-bounded families of `LOCCCircuit`s (`main.tex:250`).
-/

public section

namespace Papers.arxiv_2504_15025

open Matrix Finset Cslib.Quantum
open scoped MatrixOrder ComplexOrder Kronecker

section WireRemapAndCopy

/-! ### General wire remapping and CNOT block copying for `GateCode` -/

/-- Apply a wire index map `f : ℕ → ℕ` to every qubit referenced by a `GateCode`. -/
@[expose] def remapGateCode (f : ℕ → ℕ) (g : GateCode) : GateCode :=
  (g.1, f g.2.1, g.2.2.map f)

theorem remapGateCode_eq (f : ℕ → ℕ) (g : GateCode) :
    remapGateCode f g = (g.1, f g.2.1, g.2.2.map f) := by
  rfl

theorem GateCode.toPlacedGate?_remap {m N : ℕ} (e : Fin m ↪ Fin N) {f : ℕ → ℕ}
    (hf : ∀ i : Fin m, f i = e i) {g : GateCode} (hg : GateCode.WellFormed m g) :
    GateCode.toPlacedGate? N (remapGateCode f g) =
      (GateCode.toPlacedGate? m g).map (PlacedGate.mapWires e) := by
  have key {k : ℕ} (U : Gate k) (A : Fin k ↪ Fin m) (A' : Fin k ↪ Fin N)
      (hA : ∀ i, (A' i : ℕ) = e (A i)) :
      (⟨k, U, A'⟩ : PlacedGate N) = PlacedGate.mapWires e ⟨k, U, A⟩ := by
    simp only [PlacedGate.mapWires, PlacedGate.mk.injEq, heq_eq_eq, true_and]
    exact Function.Embedding.ext fun i => Fin.ext (hA i)
  have hlt_map : ∀ {x : ℕ} (hx : x < m), f x < N := fun {x} hx => by
    rw [hf ⟨x, hx⟩]; exact (e ⟨x, hx⟩).2
  have hne_map : ∀ {x y : ℕ} (hx : x < m) (hy : y < m), x ≠ y → f x ≠ f y :=
    fun {x y} hx hy hxy heq => by
      rw [hf ⟨x, hx⟩, hf ⟨y, hy⟩] at heq
      have hfin : e ⟨x, hx⟩ = e ⟨y, hy⟩ := Fin.ext heq
      exact hxy (congrArg Fin.val (e.injective hfin))
  match g, hg with
  | (true, t, []), hg =>
    have ht : t < m := hg.1
    simp only [remapGateCode, GateCode.toPlacedGate?, ht, hlt_map ht, ↓reduceDIte, Option.map_some,
      List.map_nil, Option.some.injEq]
    exact key _ _ _ fun i => by fin_cases i; exact hf ⟨t, ht⟩
  | (true, t, _ :: _), hg => exact absurd hg.2 (List.cons_ne_nil _ _)
  | (false, t, []), hg =>
    have ht : t < m := hg.2.2 t (List.mem_cons_self ..)
    simp only [remapGateCode, GateCode.toPlacedGate?, ht, hlt_map ht, ↓reduceDIte, Option.map_some,
      List.map_nil, Option.some.injEq]
    exact key _ _ _ fun i => by fin_cases i; exact hf ⟨t, ht⟩
  | (false, t, [c]), hg =>
    obtain ⟨-, hnd, hlt⟩ := hg
    have ht : t < m := hlt t (by simp)
    have hc : c < m := hlt c (by simp)
    have hct : c ≠ t := by simp at hnd; omega
    simp only [remapGateCode, GateCode.toPlacedGate?, List.map_cons, List.map_nil,
      dite_eq_left (show c < m ∧ t < m ∧ c ≠ t from ⟨hc, ht, hct⟩),
      dite_eq_left (show f c < N ∧ f t < N ∧ f c ≠ f t from
        ⟨hlt_map hc, hlt_map ht, hne_map hc ht hct⟩),
      Option.map_some, Option.some.injEq]
    exact key _ _ _ fun i => by
      fin_cases i
      · exact hf ⟨c, hc⟩
      · exact hf ⟨t, ht⟩
  | (false, t, [c₁, c₂]), hg =>
    obtain ⟨-, hnd, hlt⟩ := hg
    have ht : t < m := hlt t (by simp)
    have hc₁ : c₁ < m := hlt c₁ (by simp)
    have hc₂ : c₂ < m := hlt c₂ (by simp)
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      not_false_eq_true, and_true] at hnd
    have h12 : c₁ ≠ c₂ := hnd.2
    have h1t : c₁ ≠ t := fun h => hnd.1 (Or.inl h.symm)
    have h2t : c₂ ≠ t := fun h => hnd.1 (Or.inr h.symm)
    simp only [remapGateCode, GateCode.toPlacedGate?, List.map_cons, List.map_nil,
      dite_eq_left (show c₁ < m ∧ c₂ < m ∧ t < m ∧ c₁ ≠ c₂ ∧ c₁ ≠ t ∧ c₂ ≠ t from
        ⟨hc₁, hc₂, ht, h12, h1t, h2t⟩),
      dite_eq_left (show f c₁ < N ∧ f c₂ < N ∧ f t < N ∧ f c₁ ≠ f c₂ ∧ f c₁ ≠ f t ∧ f c₂ ≠ f t
        from ⟨hlt_map hc₁, hlt_map hc₂, hlt_map ht, hne_map hc₁ hc₂ h12, hne_map hc₁ ht h1t,
          hne_map hc₂ ht h2t⟩),
      Option.map_some, Option.some.injEq]
    exact key _ _ _ fun i => by
      fin_cases i
      · exact hf ⟨c₁, hc₁⟩
      · exact hf ⟨c₂, hc₂⟩
      · exact hf ⟨t, ht⟩
  | (false, t, _ :: _ :: _ :: _), hg => exact absurd hg.1 (by simp)

theorem GateCode.WellFormed.remap {m N : ℕ} (e : Fin m ↪ Fin N) {f : ℕ → ℕ}
    (hf : ∀ i : Fin m, f i = e i) {g : GateCode} (hg : GateCode.WellFormed m g) :
    GateCode.WellFormed N (remapGateCode f g) := by
  rw [← GateCode.isSome_toPlacedGate?_iff, GateCode.toPlacedGate?_remap e hf hg, Option.isSome_map]
  exact GateCode.isSome_toPlacedGate?_iff.mpr hg

theorem Circuit.ofCodes_map_remap {m N : ℕ} (e : Fin m ↪ Fin N) {f : ℕ → ℕ}
    (hf : ∀ i : Fin m, f i = e i) {gs : List GateCode}
    (hgs : ∀ g ∈ gs, GateCode.WellFormed m g) :
    Circuit.ofCodes N (gs.map (remapGateCode f)) =
      (Circuit.ofCodes m gs).mapWires e := by
  simp only [Circuit.ofCodes, Circuit.mapWires, List.filterMap_map, List.map_filterMap]
  exact List.filterMap_congr fun g hg => GateCode.toPlacedGate?_remap e hf (hgs g hg)

/-- `k` parallel CNOTs copying wires `src + j` onto `dst + j` for `j < k`. -/
@[expose] def cnotCopy (src dst : ℕ) : ℕ → List GateCode
  | 0 => []
  | k + 1 => cnotCopy src dst k ++ [(false, dst + k, [src + k])]

theorem cnotCopy_length (src dst k : ℕ) : (cnotCopy src dst k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [cnotCopy, ih]

theorem cnotCopy_wellFormed {src dst k N : ℕ} (hdisj : src + k ≤ dst) (hN : dst + k ≤ N) :
    ∀ g ∈ cnotCopy src dst k, GateCode.WellFormed N g := by
  induction k with
  | zero => intro g hg; cases hg
  | succ k ih =>
    intro g hg
    simp only [cnotCopy, List.mem_append, List.mem_singleton] at hg
    rcases hg with h1 | rfl
    · exact ih (by omega) (by omega) g h1
    · refine ⟨by simp, ?_, ?_⟩
      · simp; omega
      · intro w hw
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl <;> omega

/-- Basis permutation implemented by `cnotCopy src dst k`: XORs `src + j` into `dst + j`. -/
@[expose] def xorBlock {N : ℕ} (src dst k : ℕ) (hdisj : src + k ≤ dst) (_hN : dst + k ≤ N)
    (x : Fin N → Bool) : Fin N → Bool :=
  fun i => if h : dst ≤ i ∧ (i : ℕ) < dst + k then x i ^^ x ⟨src + (i - dst), by omega⟩ else x i

theorem xorBlock_apply {N : ℕ} (src dst k : ℕ) (hdisj : src + k ≤ dst) (hN : dst + k ≤ N)
    (x : Fin N → Bool) (i : Fin N) :
    xorBlock src dst k hdisj hN x i =
      if h : dst ≤ i ∧ (i : ℕ) < dst + k then x i ^^ x ⟨src + (i - dst), by omega⟩ else x i := by
  rfl

theorem xorBlock_involutive {N : ℕ} (src dst k : ℕ) (hdisj : src + k ≤ dst) (hN : dst + k ≤ N)
    (x : Fin N → Bool) :
    xorBlock src dst k hdisj hN (xorBlock src dst k hdisj hN x) = x := by
  funext i
  simp only [xorBlock]
  by_cases hi : dst ≤ (i : ℕ) ∧ (i : ℕ) < dst + k
  · have hns : ¬(dst ≤ src + (i.1 - dst) ∧ src + (i.1 - dst) < dst + k) := by omega
    simp only [hi, hns, and_self, ↓reduceDIte]
    cases x i <;> cases x ⟨src + (i.1 - dst), by omega⟩ <;> rfl
  · simp only [hi, ↓reduceDIte]

theorem eval_ofCodes_cnotCopy_ket {N : ℕ} (src dst k : ℕ) (hdisj : src + k ≤ dst)
    (hN : dst + k ≤ N) (x : Fin N → Bool) :
    Circuit.eval (Circuit.ofCodes N (cnotCopy src dst k)) (ket x) =
      ket (xorBlock src dst k hdisj hN x) := by
  induction k with
  | zero =>
    simp only [cnotCopy, Circuit.ofCodes_nil, Circuit.eval_nil]
    congr 1; funext i; simp [xorBlock]
  | succ k ih =>
    rw [cnotCopy, Circuit.ofCodes_append, Circuit.eval_append, ih (by omega) (by omega)]
    have hwf : GateCode.WellFormed N (false, dst + k, [src + k]) :=
      cnotCopy_wellFormed hdisj hN _ (by simp [cnotCopy])
    obtain ⟨g, hg⟩ : ∃ g, GateCode.toPlacedGate? N (false, dst + k, [src + k]) = some g :=
      Option.isSome_iff_exists.mp (GateCode.isSome_toPlacedGate?_iff.mpr hwf)
    have hof : Circuit.ofCodes N [(false, dst + k, [src + k])] = [g] := by
      simp [Circuit.ofCodes, hg]
    rw [hof, Circuit.eval_cons, Circuit.eval_nil,
      GateCode.eval_toPlacedGate_ket hg (by omega)]
    congr 1; funext i
    simp only [List.all_cons, List.all_nil, Bool.and_true, List.getD_eq_getElem?_getD,
      List.getElem?_ofFn, show src + k < N by omega, ↓reduceDIte, Option.getD_some,
      Function.update, xorBlock]
    by_cases heq : i = ⟨dst + k, by omega⟩
    · subst heq
      have h1 : ¬(dst + k < dst + k) := by omega
      have h2 : ¬(dst ≤ src + k ∧ src + k < dst + k) := by omega
      have h3 : dst ≤ dst + k ∧ dst + k < dst + (k + 1) := by omega
      have hidx : (⟨src + (dst + k - dst), by omega⟩ : Fin N) = ⟨src + k, by omega⟩ := by
        ext; dsimp; omega
      simp only [↓reduceDIte, h1, and_false, h2, h3, and_self, hidx]
    · have hne : (i : ℕ) ≠ dst + k := fun h => heq (Fin.ext h)
      have hiff : (dst ≤ (i : ℕ) ∧ (i : ℕ) < dst + k) ↔
          (dst ≤ (i : ℕ) ∧ (i : ℕ) < dst + (k + 1)) := by omega
      simp only [heq, ↓reduceDIte]
      by_cases h1 : dst ≤ (i : ℕ) ∧ (i : ℕ) < dst + k
      · simp only [h1, hiff.mp h1]
      · simp only [h1, hiff.not.mp h1, ↓reduceDIte]

theorem matrix_ofCodes_cnotCopy_apply {N : ℕ} (src dst k : ℕ) (hdisj : src + k ≤ dst)
    (hN : dst + k ≤ N) (y x : Fin N → Bool) :
    (Circuit.matrix (Circuit.ofCodes N (cnotCopy src dst k)) : Matrix _ _ ℂ) y x =
      if y = xorBlock src dst k hdisj hN x then 1 else 0 := by
  rw [← Circuit.eval_ket_apply, eval_ofCodes_cnotCopy_ket, ket_apply]

end WireRemapAndCopy

section BitVectorHelpers

/-! ### Bit-vector splitting, ancilla attachment, and keyed input states -/

/-- Concatenate an `m`-bit string and a `k`-bit string into an `(m + k)`-bit string. -/
@[expose] def bitAppend {m k : ℕ} (x : Fin m → Bool) (y : Fin k → Bool) : Fin (m + k) → Bool :=
  fun i => if h : (i : ℕ) < m then x ⟨i, h⟩ else y ⟨i - m, by omega⟩

theorem bitAppend_apply {m k : ℕ} (x : Fin m → Bool) (y : Fin k → Bool) (i : Fin (m + k)) :
    bitAppend x y i = if h : (i : ℕ) < m then x ⟨i, h⟩ else y ⟨i - m, by omega⟩ := by
  rfl

theorem bitAppend_left {m k : ℕ} (x : Fin m → Bool) (y : Fin k → Bool) (i : Fin m) :
    bitAppend x y ⟨i, by omega⟩ = x i := by
  simp [bitAppend, i.2]

theorem bitAppend_right {m k : ℕ} (x : Fin m → Bool) (y : Fin k → Bool) (j : Fin k) :
    bitAppend x y ⟨m + j, by omega⟩ = y j := by
  have h : ¬(m + (j : ℕ) < m) := by omega
  simp only [bitAppend, h, ↓reduceDIte]
  congr 1; ext; dsimp; omega

/-- Equivalence `(Fin m → Bool) × (Fin k → Bool) ≃ (Fin (m + k) → Bool)`. -/
@[expose] def bitAppendEquiv (m k : ℕ) :
    (Fin m → Bool) × (Fin k → Bool) ≃ (Fin (m + k) → Bool) where
  toFun p := bitAppend p.1 p.2
  invFun z := (fun i => z ⟨i, by omega⟩, fun j => z ⟨m + j, by omega⟩)
  left_inv p := by
    ext i
    · exact bitAppend_left p.1 p.2 i
    · exact bitAppend_right p.1 p.2 i
  right_inv z := by
    funext i
    simp only [bitAppend]
    split_ifs with h
    · rfl
    · congr 1; ext; dsimp; omega

theorem bitAppendEquiv_apply {m k : ℕ} (p : (Fin m → Bool) × (Fin k → Bool)) :
    bitAppendEquiv m k p = bitAppend p.1 p.2 := by
  rfl

theorem bitAppendEquiv_symm_apply {m k : ℕ} (z : Fin (m + k) → Bool) :
    (bitAppendEquiv m k).symm z =
      (fun i : Fin m => z ⟨i, by omega⟩, fun j : Fin k => z ⟨m + j, by omega⟩) := by
  rfl

/-- Isometry attaching `t` ancilla qubits initialized in `|0⟩` to an `n`-qubit register. -/
@[expose] def attachZeroMatrix (n t : ℕ) : Matrix (Fin (n + t) → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun y x => if y = bitAppend x (fun _ => false) then 1 else 0

theorem attachZeroMatrix_apply (n t : ℕ) (y : Fin (n + t) → Bool) (x : Fin n → Bool) :
    attachZeroMatrix n t y x = if y = bitAppend x (fun _ => false) then 1 else 0 := by
  rfl

theorem attachZeroMatrix_conjTranspose_mul (n t : ℕ) :
    (attachZeroMatrix n t)ᴴ * attachZeroMatrix n t = 1 := by
  ext x₁ x₂
  simp only [Matrix.mul_apply, conjTranspose_apply, attachZeroMatrix, of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (bitAppend x₁ (fun _ : Fin t => false))]
  · by_cases h : x₁ = x₂
    · subst h; simp
    · have hne : bitAppend x₁ (fun _ : Fin t => false) ≠ bitAppend x₂ (fun _ : Fin t => false) :=
        fun heq => h (funext fun i => by simpa [bitAppend_left] using congrFun heq ⟨i, by omega⟩)
      simp [h, hne]
  · intro y _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Local Kraus operator projecting the last `w - out` trash qubits onto basis state `t`. -/
@[expose] def discardTrashKraus {w out : ℕ} (h : out ≤ w) (t : Fin (w - out) → Bool) :
    Matrix (Fin out → Bool) (Fin w → Bool) ℂ :=
  Matrix.of fun y x =>
    if (∀ i : Fin out, x ⟨i, by omega⟩ = y i) ∧
        (∀ j : Fin (w - out), x ⟨out + j, by omega⟩ = t j) then 1 else 0

theorem discardTrashKraus_apply {w out : ℕ} (h : out ≤ w) (t : Fin (w - out) → Bool)
    (y : Fin out → Bool) (x : Fin w → Bool) :
    discardTrashKraus h t y x =
      if (∀ i : Fin out, x ⟨i, by omega⟩ = y i) ∧
          (∀ j : Fin (w - out), x ⟨out + j, by omega⟩ = t j) then 1 else 0 := by
  rfl

theorem discardTrashKraus_complete {w out : ℕ} (h : out ≤ w) :
    ∑ t : Fin (w - out) → Bool, (discardTrashKraus h t)ᴴ * discardTrashKraus h t = 1 := by
  ext x₁ x₂
  rw [Matrix.sum_apply, Matrix.one_apply]
  have hterm : ∀ t : Fin (w - out) → Bool,
      ((discardTrashKraus h t)ᴴ * discardTrashKraus h t) x₁ x₂ =
        if x₁ = x₂ ∧ (∀ j : Fin (w - out), x₁ ⟨out + j, by omega⟩ = t j) then 1 else 0 := by
    intro t
    simp only [Matrix.mul_apply, conjTranspose_apply, discardTrashKraus, of_apply]
    let y₁ : Fin out → Bool := fun i => x₁ ⟨i, by omega⟩
    rw [Finset.sum_eq_single y₁]
    · by_cases hx : x₁ = x₂
      · subst hx
        by_cases ht : ∀ j : Fin (w - out), x₁ ⟨out + j, by omega⟩ = t j
        · simp [y₁, ht]
        · simp [y₁, ht]
      · simp only [hx, false_and, ↓reduceIte]
        have hnot : ¬((∀ i : Fin out, x₂ ⟨i, by omega⟩ = y₁ i) ∧
            (∀ j : Fin (w - out), x₂ ⟨out + j, by omega⟩ = t j)) ∨
            ¬(∀ j : Fin (w - out), x₁ ⟨out + j, by omega⟩ = t j) := by
          by_contra hboth
          push Not at hboth
          apply hx; funext p
          by_cases hp : (p : ℕ) < out
          · exact (hboth.1.1 ⟨p, hp⟩).symm
          · have h1 := hboth.2 ⟨p - out, by omega⟩
            have h2 := hboth.1.2 ⟨p - out, by omega⟩
            have hp_eq : (⟨out + (p - out), by omega⟩ : Fin w) = p := Fin.ext (by dsimp; omega)
            rw [hp_eq] at h1 h2
            exact h1.trans h2.symm
        rcases hnot with h2 | h1
        · simp [h2]
        · simp [h1]
    · intro y _ hne
      have hnot : ¬(∀ i : Fin out, x₁ ⟨i, by omega⟩ = y i) := fun hall =>
        hne (funext fun i => (hall i).symm)
      simp [hnot]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  simp_rw [hterm]
  by_cases hx : x₁ = x₂
  · subst hx
    simp only [true_and, ↓reduceIte]
    rw [Finset.sum_eq_single (fun j : Fin (w - out) => x₁ ⟨out + j, by omega⟩)]
    · simp
    · intro t _ hne
      have hnot : ¬(∀ j : Fin (w - out), x₁ ⟨out + j, by omega⟩ = t j) := fun hall =>
        hne (funext fun j => (hall j).symm)
      simp [hnot]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · simp [hx]

/-- Classical key attachment `|k⟩⟨k|_{A'} ⊗ ρ_{AB} ⊗ |k⟩⟨k|_{B'}` on `(κ + nA) : (κ + nB)`
(`main.tex:337`). -/
@[expose] def keyedInputState {κ nA nB : ℕ} (k : Fin κ → Bool)
    (ρ : Matrix ((Fin nA → Bool) × (Fin nB → Bool))
      ((Fin nA → Bool) × (Fin nB → Bool)) ℂ) :
    Matrix ((Fin (κ + nA) → Bool) × (Fin (κ + nB) → Bool))
      ((Fin (κ + nA) → Bool) × (Fin (κ + nB) → Bool)) ℂ :=
  let V : Matrix (Fin (κ + nA) → Bool) (Fin nA → Bool) ℂ :=
    Matrix.of fun y x => if y = bitAppend k x then 1 else 0
  let W : Matrix (Fin (κ + nB) → Bool) (Fin nB → Bool) ℂ :=
    Matrix.of fun y x => if y = bitAppend k x then 1 else 0
  (V ⊗ₖ W) * ρ * (V ⊗ₖ W)ᴴ

theorem keyedInputState_zero_key {nA nB : ℕ} (k : Fin 0 → Bool)
    (ρ : Matrix ((Fin nA → Bool) × (Fin nB → Bool))
      ((Fin nA → Bool) × (Fin nB → Bool)) ℂ) :
    keyedInputState k ρ =
      Matrix.reindex
        (Equiv.prodCongr
          (Equiv.arrowCongr (finCongr (Nat.zero_add nA).symm) (Equiv.refl Bool))
          (Equiv.arrowCongr (finCongr (Nat.zero_add nB).symm) (Equiv.refl Bool)))
        (Equiv.prodCongr
          (Equiv.arrowCongr (finCongr (Nat.zero_add nA).symm) (Equiv.refl Bool))
          (Equiv.arrowCongr (finCongr (Nat.zero_add nB).symm) (Equiv.refl Bool))) ρ := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  have hba : ∀ {m : ℕ} (x : Fin m → Bool),
      bitAppend k x = x ∘ finCongr (Nat.zero_add m) := fun {m} x => by
    funext i
    have h0 : ¬((i : ℕ) < 0) := by omega
    simp only [bitAppend, h0, ↓reduceDIte, Function.comp_apply, finCongr_apply]
    exact congrArg x (Fin.ext (by dsimp))
  have hiff : ∀ {m : ℕ} (z : Fin (0 + m) → Bool) (x : Fin m → Bool),
      z = bitAppend k x ↔
        x = Equiv.arrowCongr (finCongr (Nat.zero_add m)) (Equiv.refl Bool) z := by
    intro m z x
    constructor
    · intro h; funext i
      have hi := congrFun h (finCongr (Nat.zero_add m).symm i)
      simpa [hba, Equiv.arrowCongr_apply] using hi.symm
    · rintro rfl; funext i
      simp [hba, Equiv.arrowCongr_apply]
  simp only [keyedInputState, Matrix.mul_apply, conjTranspose_apply, kroneckerMap_apply, of_apply,
    Fintype.sum_prod_type, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.prodCongr_symm,
    Equiv.prodCongr_apply, Equiv.arrowCongr_symm, Equiv.refl_symm, finCongr_symm, hiff]
  let ea := Equiv.arrowCongr (finCongr (Nat.zero_add nA)) (Equiv.refl Bool)
  let eb := Equiv.arrowCongr (finCongr (Nat.zero_add nB)) (Equiv.refl Bool)
  rw [Finset.sum_eq_single (ea a₂) (fun _ _ h => by simp [ea, h])
    (fun h => absurd (Finset.mem_univ _) h)]
  rw [Finset.sum_eq_single (eb b₂) (fun _ _ h => by simp [eb, h])
    (fun h => absurd (Finset.mem_univ _) h)]
  rw [Finset.sum_eq_single (ea a₁) (fun _ _ h => by simp [ea, h])
    (fun h => absurd (Finset.mem_univ _) h)]
  rw [Finset.sum_eq_single (eb b₁) (fun _ _ h => by simp [eb, h])
    (fun h => absurd (Finset.mem_univ _) h)]
  simp [ea, eb]

/-- Attaching a classical key `k` locally on both Alice's and Bob's sides is an LOCC map. -/
def loccMap_attachKey {κ nA nB : ℕ} (k : Fin κ → Bool) :
    LOCCMap (Fin nA → Bool) (Fin nB → Bool) (Fin (κ + nA) → Bool) (Fin (κ + nB) → Bool) :=
  let V : Matrix (Fin (κ + nA) → Bool) (Fin nA → Bool) ℂ :=
    Matrix.of fun y x => if y = bitAppend k x then 1 else 0
  let W : Matrix (Fin (κ + nB) → Bool) (Fin nB → Bool) ℂ :=
    Matrix.of fun y x => if y = bitAppend k x then 1 else 0
  have hiso : ∀ (m : ℕ),
      let M : Matrix (Fin (κ + m) → Bool) (Fin m → Bool) ℂ :=
        Matrix.of fun y x => if y = bitAppend k x then 1 else 0
      Mᴴ * M = 1 := by
    intro m; dsimp only
    ext x₁ x₂
    simp only [Matrix.mul_apply, conjTranspose_apply, of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (bitAppend k x₁)]
    · by_cases h : x₁ = x₂
      · subst h; simp
      · have hne : bitAppend k x₁ ≠ bitAppend k x₂ := fun heq =>
          h (funext fun i => by simpa [bitAppend_right] using congrFun heq ⟨κ + i, by omega⟩)
        simp [h, hne]
    · intro y _ hne; simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  .localOp 1 1 (fun _ => V) (fun _ => W) (by simpa using hiso nA) (by simpa using hiso nB)

theorem loccMap_attachKey_apply {κ nA nB : ℕ} (k : Fin κ → Bool)
    (ρ : Matrix ((Fin nA → Bool) × (Fin nB → Bool))
      ((Fin nA → Bool) × (Fin nB → Bool)) ℂ) :
    (loccMap_attachKey k).apply ρ = keyedInputState k ρ := by
  simp [loccMap_attachKey, keyedInputState, LOCCMap.apply_localOp]

theorem isDensityMatrix_keyedInputState {κ nA nB : ℕ} (k : Fin κ → Bool)
    {ρ : Matrix ((Fin nA → Bool) × (Fin nB → Bool))
      ((Fin nA → Bool) × (Fin nB → Bool)) ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (keyedInputState k ρ) := by
  rw [← loccMap_attachKey_apply]
  exact (loccMap_attachKey k).isDensityMatrix_apply hρ

end BitVectorHelpers

section LOCCCircuit

/-! ### Definition 2.2: Circuit description of an LOCC map (`main.tex:239–252`) -/

/-- **Circuit description of an LOCC map** (Definition 2.2, `main.tex:239–252`):
Alice holds input `A` (`nA` qubits) and ancilla `A'` (`tA` qubits); Bob holds input `B` (`nB`
qubits) and ancilla `B'` (`tB` qubits); both share a `c`-qubit communication register `C`.
In each of `rounds` rounds, Alice runs `gatesA i` on `(A, A', C)` and measures `C`, then Bob runs
`gatesB i` on `(B, B', C)` and measures `C`. Finally, Alice outputs `outA ≤ nA + tA` qubits and
Bob outputs `outB ≤ nB + tB` qubits (tracing out any remaining local ancilla qubits). -/
structure LOCCCircuit (nA nB outA outB : ℕ) where
  /-- Number of Alice's local ancilla qubits `A'`. -/
  tA : ℕ
  /-- Number of Bob's local ancilla qubits `B'`. -/
  tB : ℕ
  /-- Number of classical communication qubits `C`. -/
  c : ℕ
  /-- Number of alternating Alice–Bob communication rounds. -/
  rounds : ℕ
  houtA : outA ≤ nA + tA
  houtB : outB ≤ nB + tB
  /-- Alice's gate list in each round on `(A, A', C)`. -/
  gatesA : Fin rounds → List GateCode
  /-- Bob's gate list in each round on `(B, B', C)`. -/
  gatesB : Fin rounds → List GateCode
  wfA : ∀ i, ∀ g ∈ gatesA i, GateCode.WellFormed (nA + tA + c) g
  wfB : ∀ i, ∀ g ∈ gatesB i, GateCode.WellFormed (nB + tB + c) g

/-- Total gate count of an LOCC circuit, including ancilla creations (`tA + tB + c`), local gates,
and computational-basis measurements of the `c`-qubit communication register twice per round
(`main.tex:250`). -/
def LOCCCircuit.gateCount {nA nB outA outB : ℕ} (C : LOCCCircuit nA nB outA outB) : ℕ :=
  C.tA + C.tB + C.c +
    ∑ i : Fin C.rounds, ((C.gatesA i).length + (C.gatesB i).length + 2 * C.c)

theorem LOCCCircuit.gateCount_eq {nA nB outA outB : ℕ} (C : LOCCCircuit nA nB outA outB) :
    C.gateCount = C.tA + C.tB + C.c +
      ∑ i : Fin C.rounds, ((C.gatesA i).length + (C.gatesB i).length + 2 * C.c) := by
  rfl

/-- Alice's round-`i` Kraus operator on `(A, A')` given incoming message `x` and outcome `y`. -/
@[expose] noncomputable def LOCCCircuit.aliceKraus {nA nB outA outB : ℕ}
    (C : LOCCCircuit nA nB outA outB)
    (i : Fin C.rounds) (x y : Fin C.c → Bool) :
    Matrix (Fin (nA + C.tA) → Bool) (Fin (nA + C.tA) → Bool) ℂ :=
  let U : Matrix (Fin (nA + C.tA + C.c) → Bool) (Fin (nA + C.tA + C.c) → Bool) ℂ :=
    Circuit.matrix (Circuit.ofCodes (nA + C.tA + C.c) (C.gatesA i))
  Matrix.of fun a' a => U (bitAppend a' y) (bitAppend a x)

/-- Bob's round-`i` Kraus operator on `(B, B')` given incoming message `y` and outcome `z`. -/
@[expose] noncomputable def LOCCCircuit.bobKraus {nA nB outA outB : ℕ}
    (C : LOCCCircuit nA nB outA outB)
    (i : Fin C.rounds) (y z : Fin C.c → Bool) :
    Matrix (Fin (nB + C.tB) → Bool) (Fin (nB + C.tB) → Bool) ℂ :=
  let U : Matrix (Fin (nB + C.tB + C.c) → Bool) (Fin (nB + C.tB + C.c) → Bool) ℂ :=
    Circuit.matrix (Circuit.ofCodes (nB + C.tB + C.c) (C.gatesB i))
  Matrix.of fun b' b => U (bitAppend b' z) (bitAppend b y)

private theorem loccCircuit_kraus_complete {w c : ℕ} (U : unitaryGroup (Fin (w + c) → Bool) ℂ)
    (x : Fin c → Bool) :
    ∑ y : Fin c → Bool,
      (Matrix.of fun (a' a : Fin w → Bool) =>
          U.1 (bitAppend a' y) (bitAppend a x))ᴴ *
      (Matrix.of fun (a' a : Fin w → Bool) =>
          U.1 (bitAppend a' y) (bitAppend a x)) = 1 := by
  ext a₁ a₂
  rw [Matrix.sum_apply, Matrix.one_apply]
  have hU : U.1ᴴ * U.1 = 1 := by
    simpa only [Unitary.coe_star, star_eq_conjTranspose] using Unitary.coe_star_mul_self U
  have hent := congrFun (congrFun hU (bitAppend a₁ x)) (bitAppend a₂ x)
  rw [Matrix.mul_apply, Matrix.one_apply] at hent
  have hsum : ∑ y : Fin c → Bool,
        ((Matrix.of fun (a' a : Fin w → Bool) =>
            U.1 (bitAppend a' y) (bitAppend a x))ᴴ *
          (Matrix.of fun (a' a : Fin w → Bool) =>
            U.1 (bitAppend a' y) (bitAppend a x))) a₁ a₂ =
      ∑ z : Fin (w + c) → Bool,
        U.1ᴴ (bitAppend a₁ x) z * U.1 z (bitAppend a₂ x) := by
    simp only [Matrix.mul_apply, conjTranspose_apply, of_apply]
    rw [Finset.sum_comm]
    have hprod := Fintype.sum_prod_type (fun p : (Fin w → Bool) × (Fin c → Bool) =>
      star (U.1 (bitAppend p.1 p.2) (bitAppend a₁ x)) * U.1 (bitAppend p.1 p.2) (bitAppend a₂ x))
    rw [← hprod]
    exact Fintype.sum_equiv (bitAppendEquiv w c) _ _ fun p => rfl
  rw [hsum, hent]
  have hiff : bitAppend a₁ x = bitAppend a₂ x ↔ a₁ = a₂ := by
    constructor
    · intro h
      funext i
      simpa [bitAppend_left] using congrFun h ⟨i, by omega⟩
    · intro h; subst h; rfl
  simp [hiff]

private theorem LOCCCircuit.aliceKraus_complete {nA nB outA outB : ℕ}
    (C : LOCCCircuit nA nB outA outB) (i : Fin C.rounds) (x : Fin C.c → Bool) :
    ∑ y : Fin C.c → Bool, (C.aliceKraus i x y)ᴴ * C.aliceKraus i x y = 1 :=
  loccCircuit_kraus_complete (Circuit.matrix (Circuit.ofCodes (nA + C.tA + C.c) (C.gatesA i))) x

private theorem LOCCCircuit.bobKraus_complete {nA nB outA outB : ℕ}
    (C : LOCCCircuit nA nB outA outB) (i : Fin C.rounds) (y : Fin C.c → Bool) :
    ∑ z : Fin C.c → Bool, (C.bobKraus i y z)ᴴ * C.bobKraus i y z = 1 :=
  loccCircuit_kraus_complete (Circuit.matrix (Circuit.ofCodes (nB + C.tB + C.c) (C.gatesB i))) y

/-- Suffix rounds `C.rounds - rem .. C.rounds - 1` of `C`, starting with communication register
in basis state `x`, ending with local trash discard onto `(outA, outB)`. -/
@[expose] noncomputable def LOCCCircuit.roundsMap {nA nB outA outB : ℕ}
    (C : LOCCCircuit nA nB outA outB) :
    ∀ (rem : ℕ), rem ≤ C.rounds → (Fin C.c → Bool) →
      LOCCMap (Fin (nA + C.tA) → Bool) (Fin (nB + C.tB) → Bool)
        (Fin outA → Bool) (Fin outB → Bool)
  | 0, _, _ =>
      let eA := Fintype.equivFin (Fin (nA + C.tA - outA) → Bool)
      let eB := Fintype.equivFin (Fin (nB + C.tB - outB) → Bool)
      .localOp (Fintype.card (Fin (nA + C.tA - outA) → Bool))
        (Fintype.card (Fin (nB + C.tB - outB) → Bool))
        (fun i => discardTrashKraus C.houtA (eA.symm i))
        (fun j => discardTrashKraus C.houtB (eB.symm j))
        (by
          rw [Fintype.sum_equiv eA.symm
            (fun i => (discardTrashKraus C.houtA (eA.symm i))ᴴ *
              discardTrashKraus C.houtA (eA.symm i))
            (fun t => (discardTrashKraus C.houtA t)ᴴ * discardTrashKraus C.houtA t)
            fun _ => rfl]
          exact discardTrashKraus_complete C.houtA)
        (by
          rw [Fintype.sum_equiv eB.symm
            (fun j => (discardTrashKraus C.houtB (eB.symm j))ᴴ *
              discardTrashKraus C.houtB (eB.symm j))
            (fun t => (discardTrashKraus C.houtB t)ᴴ * discardTrashKraus C.houtB t)
            fun _ => rfl]
          exact discardTrashKraus_complete C.houtB)
  | rem + 1, hrem, x =>
      let i : Fin C.rounds := ⟨C.rounds - (rem + 1), by omega⟩
      let eC := Fintype.equivFin (Fin C.c → Bool)
      .aliceMsg (Fintype.card (Fin C.c → Bool)) (Fin (nA + C.tA) → Bool)
        (fun y => C.aliceKraus i x (eC.symm y))
        (by
          rw [Fintype.sum_equiv eC.symm
            (fun y => (C.aliceKraus i x (eC.symm y))ᴴ * C.aliceKraus i x (eC.symm y))
            (fun y => (C.aliceKraus i x y)ᴴ * C.aliceKraus i x y)
            fun _ => rfl]
          exact C.aliceKraus_complete i x)
        (fun y =>
          .bobMsg (Fintype.card (Fin C.c → Bool)) (Fin (nB + C.tB) → Bool)
            (fun z => C.bobKraus i (eC.symm y) (eC.symm z))
            (by
              rw [Fintype.sum_equiv eC.symm
                (fun z => (C.bobKraus i (eC.symm y) (eC.symm z))ᴴ *
                  C.bobKraus i (eC.symm y) (eC.symm z))
                (fun z => (C.bobKraus i (eC.symm y) z)ᴴ * C.bobKraus i (eC.symm y) z)
                fun _ => rfl]
              exact C.bobKraus_complete i (eC.symm y))
            (fun z => C.roundsMap rem (by omega) (eC.symm z)))

/-- The finite-round `LOCCMap` implemented by an `LOCCCircuit` (Definition 2.2). -/
@[expose] noncomputable def LOCCCircuit.toLOCCMap {nA nB outA outB : ℕ}
    (C : LOCCCircuit nA nB outA outB) :
    LOCCMap (Fin nA → Bool) (Fin nB → Bool) (Fin outA → Bool) (Fin outB → Bool) :=
  (C.roundsMap C.rounds le_rfl (fun _ => false)).comp
    (.localOp 1 1 (fun _ => attachZeroMatrix nA C.tA) (fun _ => attachZeroMatrix nB C.tB)
      (by simp [attachZeroMatrix_conjTranspose_mul])
      (by simp [attachZeroMatrix_conjTranspose_mul]))

/-- Action of an `LOCCCircuit` on a bipartite density matrix on
`(Fin nA → Bool) × (Fin nB → Bool)`. -/
noncomputable def LOCCCircuit.apply {nA nB outA outB : ℕ} (C : LOCCCircuit nA nB outA outB)
    (ρ : Matrix ((Fin nA → Bool) × (Fin nB → Bool))
      ((Fin nA → Bool) × (Fin nB → Bool)) ℂ) :
    Matrix ((Fin outA → Bool) × (Fin outB → Bool))
      ((Fin outA → Bool) × (Fin outB → Bool)) ℂ :=
  C.toLOCCMap.apply ρ

theorem LOCCCircuit.apply_eq_toLOCCMap {nA nB outA outB : ℕ} (C : LOCCCircuit nA nB outA outB)
    (ρ : Matrix ((Fin nA → Bool) × (Fin nB → Bool))
      ((Fin nA → Bool) × (Fin nB → Bool)) ℂ) :
    C.apply ρ = C.toLOCCMap.apply ρ := by
  rfl

theorem LOCCCircuit.toLOCCMap_apply {nA nB outA outB : ℕ} (C : LOCCCircuit nA nB outA outB)
    (ρ : Matrix ((Fin nA → Bool) × (Fin nB → Bool))
      ((Fin nA → Bool) × (Fin nB → Bool)) ℂ) :
    C.toLOCCMap.apply ρ =
      (C.roundsMap C.rounds le_rfl (fun _ => false)).apply
        ((attachZeroMatrix nA C.tA ⊗ₖ attachZeroMatrix nB C.tB) * ρ *
          (attachZeroMatrix nA C.tA ⊗ₖ attachZeroMatrix nB C.tB)ᴴ) := by
  simp only [LOCCCircuit.toLOCCMap, LOCCMap.comp_apply, LOCCMap.apply_localOp,
    Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]

theorem LOCCCircuit.roundsMap_zero_apply {nA nB outA outB : ℕ} (C : LOCCCircuit nA nB outA outB)
    (x : Fin C.c → Bool)
    (ρ : Matrix ((Fin (nA + C.tA) → Bool) × (Fin (nB + C.tB) → Bool))
      ((Fin (nA + C.tA) → Bool) × (Fin (nB + C.tB) → Bool)) ℂ) :
    (C.roundsMap 0 (Nat.zero_le _) x).apply ρ =
      ∑ tA : Fin (nA + C.tA - outA) → Bool, ∑ tB : Fin (nB + C.tB - outB) → Bool,
        (discardTrashKraus C.houtA tA ⊗ₖ discardTrashKraus C.houtB tB) * ρ *
          (discardTrashKraus C.houtA tA ⊗ₖ discardTrashKraus C.houtB tB)ᴴ := by
  simp only [LOCCCircuit.roundsMap, LOCCMap.apply_localOp]
  let eA := Fintype.equivFin (Fin (nA + C.tA - outA) → Bool)
  let eB := Fintype.equivFin (Fin (nB + C.tB - outB) → Bool)
  rw [Fintype.sum_equiv eA.symm _ (fun tA =>
    ∑ j : Fin (Fintype.card (Fin (nB + C.tB - outB) → Bool)),
      (discardTrashKraus C.houtA tA ⊗ₖ discardTrashKraus C.houtB (eB.symm j)) * ρ *
        (discardTrashKraus C.houtA tA ⊗ₖ discardTrashKraus C.houtB (eB.symm j))ᴴ) (fun _ => rfl)]
  refine Finset.sum_congr rfl fun tA _ =>
    Fintype.sum_equiv eB.symm _ _ (fun _ => rfl)

theorem LOCCCircuit.isDensityMatrix_apply {nA nB outA outB : ℕ} (C : LOCCCircuit nA nB outA outB)
    {ρ : Matrix ((Fin nA → Bool) × (Fin nB → Bool))
      ((Fin nA → Bool) × (Fin nB → Bool)) ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (C.apply ρ) :=
  C.toLOCCMap.isDensityMatrix_apply hρ

theorem LOCCCircuit.isSeparable_apply {nA nB outA outB : ℕ} (C : LOCCCircuit nA nB outA outB)
    {σ : Matrix ((Fin nA → Bool) × (Fin nB → Bool))
      ((Fin nA → Bool) × (Fin nB → Bool)) ℂ} (hσ : IsSeparable σ) :
    IsSeparable (C.apply σ) :=
  C.toLOCCMap.isSeparable_apply hσ

/-! ### Transcript expansion and polynomial-size unitary deferred-measurement dilation -/

/-- Classical measurement transcript for the first `r` rounds: `(yA_i, yB_i)` for `i < r`. -/
abbrev LOCCTranscript (r c : ℕ) := Fin r → (Fin c → Bool) × (Fin c → Bool)

/-- Last communication-register value after `r` rounds (`0` if `r = 0`, else `yB_{r-1}`). -/
@[expose] def lastCommBit {c : ℕ} : ∀ (r : ℕ), LOCCTranscript r c → (Fin c → Bool)
  | 0, _ => fun _ => false
  | k + 1, t => (t ⟨k, Nat.lt_succ_self k⟩).2

theorem lastCommBit_zero {c : ℕ} (t : LOCCTranscript 0 c) :
    lastCommBit 0 t = fun _ => false := by
  rfl

theorem lastCommBit_succ {c : ℕ} (k : ℕ) (t : LOCCTranscript (k + 1) c) :
    lastCommBit (k + 1) t = (t ⟨k, Nat.lt_succ_self k⟩).2 := by
  rfl

/-- Cumulative Alice Kraus operator for transcript `t` over the first `r` rounds. -/
@[expose] noncomputable def LOCCCircuit.transcriptKrausA {nA nB outA outB : ℕ}
    (C : LOCCCircuit nA nB outA outB) :
    ∀ (r : ℕ), r ≤ C.rounds → LOCCTranscript r C.c →
      Matrix (Fin (nA + C.tA) → Bool) (Fin (nA + C.tA) → Bool) ℂ
  | 0, _, _ => 1
  | k + 1, hk, t =>
      let tInit : LOCCTranscript k C.c := fun j => t ⟨j, by omega⟩
      C.aliceKraus ⟨k, by omega⟩ (lastCommBit k tInit) (t ⟨k, Nat.lt_succ_self k⟩).1 *
        C.transcriptKrausA k (by omega) tInit

theorem LOCCCircuit.transcriptKrausA_zero {nA nB outA outB : ℕ} (C : LOCCCircuit nA nB outA outB)
    (h0 : 0 ≤ C.rounds) (t : LOCCTranscript 0 C.c) :
    C.transcriptKrausA 0 h0 t = 1 := by
  rfl

theorem LOCCCircuit.transcriptKrausA_succ {nA nB outA outB : ℕ} (C : LOCCCircuit nA nB outA outB)
    (k : ℕ) (hk : k + 1 ≤ C.rounds) (t : LOCCTranscript (k + 1) C.c) :
    C.transcriptKrausA (k + 1) hk t =
      C.aliceKraus ⟨k, by omega⟩ (lastCommBit k (fun j => t ⟨j, by omega⟩))
          (t ⟨k, Nat.lt_succ_self k⟩).1 *
        C.transcriptKrausA k (by omega) (fun j => t ⟨j, by omega⟩) := by
  rfl

/-- Cumulative Bob Kraus operator for transcript `t` over the first `r` rounds. -/
@[expose] noncomputable def LOCCCircuit.transcriptKrausB {nA nB outA outB : ℕ}
    (C : LOCCCircuit nA nB outA outB) :
    ∀ (r : ℕ), r ≤ C.rounds → LOCCTranscript r C.c →
      Matrix (Fin (nB + C.tB) → Bool) (Fin (nB + C.tB) → Bool) ℂ
  | 0, _, _ => 1
  | k + 1, hk, t =>
      let tInit : LOCCTranscript k C.c := fun j => t ⟨j, by omega⟩
      C.bobKraus ⟨k, by omega⟩ (t ⟨k, Nat.lt_succ_self k⟩).1 (t ⟨k, Nat.lt_succ_self k⟩).2 *
        C.transcriptKrausB k (by omega) tInit

theorem LOCCCircuit.transcriptKrausB_zero {nA nB outA outB : ℕ} (C : LOCCCircuit nA nB outA outB)
    (h0 : 0 ≤ C.rounds) (t : LOCCTranscript 0 C.c) :
    C.transcriptKrausB 0 h0 t = 1 := by
  rfl

theorem LOCCCircuit.transcriptKrausB_succ {nA nB outA outB : ℕ} (C : LOCCCircuit nA nB outA outB)
    (k : ℕ) (hk : k + 1 ≤ C.rounds) (t : LOCCTranscript (k + 1) C.c) :
    C.transcriptKrausB (k + 1) hk t =
      C.bobKraus ⟨k, by omega⟩ (t ⟨k, Nat.lt_succ_self k⟩).1 (t ⟨k, Nat.lt_succ_self k⟩).2 *
        C.transcriptKrausB k (by omega) (fun j => t ⟨j, by omega⟩) := by
  rfl

theorem LOCCCircuit.roundsMap_apply_eq_transcript {nA nB outA outB : ℕ}
    (C : LOCCCircuit nA nB outA outB) :
    ∀ (r : ℕ) (hr : r ≤ C.rounds)
      (ρ : Matrix ((Fin (nA + C.tA) → Bool) × (Fin (nB + C.tB) → Bool))
        ((Fin (nA + C.tA) → Bool) × (Fin (nB + C.tB) → Bool)) ℂ),
      (C.roundsMap C.rounds le_rfl (fun _ => false)).apply ρ =
        ∑ t : LOCCTranscript r C.c,
          (C.roundsMap (C.rounds - r) (by omega) (lastCommBit r t)).apply
            ((C.transcriptKrausA r hr t ⊗ₖ C.transcriptKrausB r hr t) * ρ *
              (C.transcriptKrausA r hr t ⊗ₖ C.transcriptKrausB r hr t)ᴴ) := by
  intro r
  induction r with
  | zero =>
    intro _ ρ
    simp only [Nat.sub_zero, LOCCCircuit.transcriptKrausA, LOCCCircuit.transcriptKrausB,
      kronecker_one_one, conjTranspose_one, Matrix.one_mul, Matrix.mul_one, lastCommBit]
    have huniv : (Finset.univ : Finset (LOCCTranscript 0 C.c)) = {fun i => Fin.elim0 i} := by
      ext f; simp [funext_iff]
    rw [huniv, Finset.sum_singleton]
  | succ k ih =>
    intro hk ρ
    rw [ih (by omega) ρ]
    have hrem : C.rounds - k = (C.rounds - (k + 1)) + 1 := by omega
    have hidx : (⟨C.rounds - ((C.rounds - (k + 1)) + 1), by omega⟩ : Fin C.rounds) =
        ⟨k, by omega⟩ := Fin.ext (by dsimp; omega)
    let eT : LOCCTranscript (k + 1) C.c ≃
        LOCCTranscript k C.c × ((Fin C.c → Bool) × (Fin C.c → Bool)) :=
      { toFun := fun t => (fun j => t ⟨j, by omega⟩, t ⟨k, Nat.lt_succ_self k⟩)
        invFun := fun p j => if h : (j : ℕ) < k then p.1 ⟨j, h⟩ else p.2
        left_inv := fun t => by
          funext j
          by_cases h : (j : ℕ) < k
          · simp [h]
          · have hj : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by dsimp; omega)
            subst hj; simp
        right_inv := fun p => by
          ext j <;> simp }
    symm
    rw [Fintype.sum_equiv eT
      (fun t => (C.roundsMap (C.rounds - (k + 1)) (by omega) (lastCommBit (k + 1) t)).apply
        ((C.transcriptKrausA (k + 1) hk t ⊗ₖ C.transcriptKrausB (k + 1) hk t) * ρ *
          (C.transcriptKrausA (k + 1) hk t ⊗ₖ C.transcriptKrausB (k + 1) hk t)ᴴ))
      (fun q => (C.roundsMap (C.rounds - (k + 1)) (by omega)
          (lastCommBit (k + 1) (eT.symm q))).apply
        ((C.transcriptKrausA (k + 1) hk (eT.symm q) ⊗ₖ
            C.transcriptKrausB (k + 1) hk (eT.symm q)) * ρ *
          (C.transcriptKrausA (k + 1) hk (eT.symm q) ⊗ₖ
            C.transcriptKrausB (k + 1) hk (eT.symm q))ᴴ))
      (fun t => by simp), Fintype.sum_prod_type]
    symm
    refine Finset.sum_congr rfl fun tInit _ => ?_
    have hstep : ∀ M : Matrix ((Fin (nA + C.tA) → Bool) × (Fin (nB + C.tB) → Bool))
        ((Fin (nA + C.tA) → Bool) × (Fin (nB + C.tB) → Bool)) ℂ,
        (C.roundsMap (C.rounds - k) (by omega) (lastCommBit k tInit)).apply M =
          ∑ p : (Fin C.c → Bool) × (Fin C.c → Bool),
            (C.roundsMap (C.rounds - (k + 1)) (by omega) p.2).apply
              ((C.aliceKraus ⟨k, by omega⟩ (lastCommBit k tInit) p.1 ⊗ₖ
                  C.bobKraus ⟨k, by omega⟩ p.1 p.2) * M *
                (C.aliceKraus ⟨k, by omega⟩ (lastCommBit k tInit) p.1 ⊗ₖ
                  C.bobKraus ⟨k, by omega⟩ p.1 p.2)ᴴ) := by
      intro M
      have hcast : C.roundsMap (C.rounds - k) (by omega) (lastCommBit k tInit) =
          C.roundsMap ((C.rounds - (k + 1)) + 1) (by omega) (lastCommBit k tInit) := by
        congr 1
      rw [hcast, LOCCCircuit.roundsMap, LOCCMap.apply_aliceMsg]
      let eC := Fintype.equivFin (Fin C.c → Bool)
      have hsum1 : ∑ y : Fin (Fintype.card (Fin C.c → Bool)),
            (LOCCMap.bobMsg (Fintype.card (Fin C.c → Bool)) (Fin (nB + C.tB) → Bool)
              (fun z => C.bobKraus ⟨C.rounds - ((C.rounds - (k + 1)) + 1), by omega⟩
                (eC.symm y) (eC.symm z))
              (by
                rw [Fintype.sum_equiv eC.symm
                  (fun z => (C.bobKraus _ (eC.symm y) (eC.symm z))ᴴ *
                    C.bobKraus _ (eC.symm y) (eC.symm z))
                  (fun z => (C.bobKraus _ (eC.symm y) z)ᴴ * C.bobKraus _ (eC.symm y) z)
                  fun _ => rfl]
                exact C.bobKraus_complete _ (eC.symm y))
              (fun z => C.roundsMap (C.rounds - (k + 1)) (by omega) (eC.symm z))).apply
                ((C.aliceKraus ⟨C.rounds - ((C.rounds - (k + 1)) + 1), by omega⟩
                    (lastCommBit k tInit) (eC.symm y) ⊗ₖ 1) * M *
                  (C.aliceKraus ⟨C.rounds - ((C.rounds - (k + 1)) + 1), by omega⟩
                    (lastCommBit k tInit) (eC.symm y) ⊗ₖ 1)ᴴ) =
          ∑ y : Fin C.c → Bool,
            ∑ z : Fin C.c → Bool,
              (C.roundsMap (C.rounds - (k + 1)) (by omega) z).apply
                ((1 ⊗ₖ C.bobKraus ⟨C.rounds - ((C.rounds - (k + 1)) + 1), by omega⟩ y z) *
                  ((C.aliceKraus ⟨C.rounds - ((C.rounds - (k + 1)) + 1), by omega⟩
                      (lastCommBit k tInit) y ⊗ₖ 1) * M *
                    (C.aliceKraus ⟨C.rounds - ((C.rounds - (k + 1)) + 1), by omega⟩
                      (lastCommBit k tInit) y ⊗ₖ 1)ᴴ) *
                  (1 ⊗ₖ C.bobKraus ⟨C.rounds - ((C.rounds - (k + 1)) + 1), by omega⟩ y z)ᴴ) := by
        refine Fintype.sum_equiv eC.symm _ _ fun y => ?_
        rw [LOCCMap.apply_bobMsg]
        exact Fintype.sum_equiv eC.symm _ _ fun _ => rfl
      rw [hsum1, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
      rw [hidx]
      congr 1
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, kronecker_mul, Matrix.one_mul, Matrix.mul_one,
        Matrix.mul_assoc, kronecker_conjTranspose, kronecker_conjTranspose,
        kronecker_conjTranspose, conjTranspose_one, kronecker_mul, conjTranspose_one,
        Matrix.mul_one, Matrix.one_mul]
    rw [hstep]
    refine Finset.sum_congr rfl fun p _ => ?_
    have ht_init : (fun j : Fin k => eT.symm (tInit, p) ⟨j, by omega⟩) = tInit := by
      funext j; simp [eT, j.2]
    have ht_last : eT.symm (tInit, p) ⟨k, Nat.lt_succ_self k⟩ = p := by
      simp [eT]
    have hlast : lastCommBit (k + 1) (eT.symm (tInit, p)) = p.2 := by
      simp [lastCommBit, ht_last]
    have hKA : C.transcriptKrausA (k + 1) hk (eT.symm (tInit, p)) =
        C.aliceKraus ⟨k, by omega⟩ (lastCommBit k tInit) p.1 *
          C.transcriptKrausA k (by omega) tInit := by
      simp [LOCCCircuit.transcriptKrausA, ht_init, ht_last]
    have hKB : C.transcriptKrausB (k + 1) hk (eT.symm (tInit, p)) =
        C.bobKraus ⟨k, by omega⟩ p.1 p.2 * C.transcriptKrausB k (by omega) tInit := by
      simp [LOCCCircuit.transcriptKrausB, ht_init, ht_last]
    rw [hlast, hKA, hKB]
    congr 1
    rw [← kronecker_mul, conjTranspose_mul]
    simp only [Matrix.mul_assoc]

/-- Width (total number of qubits) of the deferred-measurement unitary circuit for `C`:
`A (nA) | B (nB) | A' (tA) | B' (tB) | C (c) | E_{A,0}, E_{B,0}, ..., E_{A,r-1}, E_{B,r-1}`. -/
@[expose] def LOCCCircuit.deferredWidth {nA nB outA outB : ℕ} (C : LOCCCircuit nA nB outA outB) :
    ℕ :=
  nA + nB + C.tA + C.tB + C.c + 2 * C.rounds * C.c

theorem LOCCCircuit.deferredWidth_eq {nA nB outA outB : ℕ} (C : LOCCCircuit nA nB outA outB) :
    C.deferredWidth = nA + nB + C.tA + C.tB + C.c + 2 * C.rounds * C.c := by
  rfl

/-- Wire index of Alice's local qubit `j < nA + tA + c` inside the deferred-measurement register. -/
@[expose] def LOCCCircuit.aliceWireFn {nA nB outA outB : ℕ} (C : LOCCCircuit nA nB outA outB)
    (j : ℕ) : ℕ :=
  if j < nA then j
  else if j < nA + C.tA then nB + j
  else nA + nB + C.tA + C.tB + (j - (nA + C.tA))

theorem LOCCCircuit.aliceWireFn_eq {nA nB outA outB : ℕ} (C : LOCCCircuit nA nB outA outB)
    (j : ℕ) :
    C.aliceWireFn j =
      if j < nA then j
      else if j < nA + C.tA then nB + j
      else nA + nB + C.tA + C.tB + (j - (nA + C.tA)) := by
  rfl

/-- Wire index of Bob's local qubit `j < nB + tB + c` inside the deferred-measurement register. -/
@[expose] def LOCCCircuit.bobWireFn {nA nB outA outB : ℕ} (C : LOCCCircuit nA nB outA outB)
    (j : ℕ) : ℕ :=
  if j < nB then nA + j
  else if j < nB + C.tB then nA + C.tA + j
  else nA + nB + C.tA + C.tB + (j - (nB + C.tB))

theorem LOCCCircuit.bobWireFn_eq {nA nB outA outB : ℕ} (C : LOCCCircuit nA nB outA outB)
    (j : ℕ) :
    C.bobWireFn j =
      if j < nB then nA + j
      else if j < nB + C.tB then nA + C.tA + j
      else nA + nB + C.tA + C.tB + (j - (nB + C.tB)) := by
  rfl

/-- Wire embedding of Alice's local register `(A, A', C)` into `Fin C.deferredWidth`. -/
@[expose] def LOCCCircuit.aliceEmb {nA nB outA outB : ℕ} (C : LOCCCircuit nA nB outA outB) :
    Fin (nA + C.tA + C.c) ↪ Fin C.deferredWidth where
  toFun j := ⟨C.aliceWireFn j, by
    dsimp only [LOCCCircuit.aliceWireFn, LOCCCircuit.deferredWidth]
    split_ifs <;> omega⟩
  inj' j₁ j₂ h := by
    have hv := congrArg Fin.val h
    dsimp only [LOCCCircuit.aliceWireFn] at hv
    split_ifs at hv <;> exact Fin.ext (by omega)

theorem LOCCCircuit.aliceEmb_apply_val {nA nB outA outB : ℕ} (C : LOCCCircuit nA nB outA outB)
    (j : Fin (nA + C.tA + C.c)) :
    (C.aliceEmb j : ℕ) = C.aliceWireFn j := by
  rfl

theorem LOCCCircuit.aliceEmb_apply {nA nB outA outB : ℕ} (C : LOCCCircuit nA nB outA outB)
    (j : Fin (nA + C.tA + C.c)) :
    C.aliceEmb j = ⟨C.aliceWireFn j, by
      rw [LOCCCircuit.aliceWireFn_eq, LOCCCircuit.deferredWidth_eq]; split_ifs <;> omega⟩ := by
  rfl

/-- Wire embedding of Bob's local register `(B, B', C)` into `Fin C.deferredWidth`. -/
@[expose] def LOCCCircuit.bobEmb {nA nB outA outB : ℕ} (C : LOCCCircuit nA nB outA outB) :
    Fin (nB + C.tB + C.c) ↪ Fin C.deferredWidth where
  toFun j := ⟨C.bobWireFn j, by
    dsimp only [LOCCCircuit.bobWireFn, LOCCCircuit.deferredWidth]
    split_ifs <;> omega⟩
  inj' j₁ j₂ h := by
    have hv := congrArg Fin.val h
    dsimp only [LOCCCircuit.bobWireFn] at hv
    split_ifs at hv <;> exact Fin.ext (by omega)

theorem LOCCCircuit.bobEmb_apply_val {nA nB outA outB : ℕ} (C : LOCCCircuit nA nB outA outB)
    (j : Fin (nB + C.tB + C.c)) :
    (C.bobEmb j : ℕ) = C.bobWireFn j := by
  rfl

theorem LOCCCircuit.bobEmb_apply {nA nB outA outB : ℕ} (C : LOCCCircuit nA nB outA outB)
    (j : Fin (nB + C.tB + C.c)) :
    C.bobEmb j = ⟨C.bobWireFn j, by
      rw [LOCCCircuit.bobWireFn_eq, LOCCCircuit.deferredWidth_eq]; split_ifs <;> omega⟩ := by
  rfl

/-- Deferred-measurement gates for the first `r` rounds (`r ≤ C.rounds`). -/
@[expose] def LOCCCircuit.deferredPrefix {nA nB outA outB : ℕ} (C : LOCCCircuit nA nB outA outB) :
    ∀ (r : ℕ), r ≤ C.rounds → List GateCode
  | 0, _ => []
  | k + 1, hk =>
      let baseC := nA + nB + C.tA + C.tB
      let baseE := baseC + C.c
      C.deferredPrefix k (by omega) ++
        (C.gatesA ⟨k, by omega⟩).map (remapGateCode C.aliceWireFn) ++
        cnotCopy baseC (baseE + 2 * k * C.c) C.c ++
        (C.gatesB ⟨k, by omega⟩).map (remapGateCode C.bobWireFn) ++
        cnotCopy baseC (baseE + (2 * k + 1) * C.c) C.c

theorem LOCCCircuit.deferredPrefix_zero {nA nB outA outB : ℕ} (C : LOCCCircuit nA nB outA outB)
    (h0 : 0 ≤ C.rounds) :
    C.deferredPrefix 0 h0 = [] := by
  rfl

theorem LOCCCircuit.deferredPrefix_succ {nA nB outA outB : ℕ} (C : LOCCCircuit nA nB outA outB)
    (k : ℕ) (hk : k + 1 ≤ C.rounds) :
    C.deferredPrefix (k + 1) hk =
      let baseC := nA + nB + C.tA + C.tB
      let baseE := baseC + C.c
      C.deferredPrefix k (by omega) ++
        (C.gatesA ⟨k, by omega⟩).map (remapGateCode C.aliceWireFn) ++
        cnotCopy baseC (baseE + 2 * k * C.c) C.c ++
        (C.gatesB ⟨k, by omega⟩).map (remapGateCode C.bobWireFn) ++
        cnotCopy baseC (baseE + (2 * k + 1) * C.c) C.c := by
  rfl

/-- Full deferred-measurement unitary gate list for `C` (all `C.rounds` rounds). -/
@[expose] def LOCCCircuit.deferredGates {nA nB outA outB : ℕ} (C : LOCCCircuit nA nB outA outB) :
    List GateCode :=
  C.deferredPrefix C.rounds le_rfl

theorem LOCCCircuit.deferredGates_eq {nA nB outA outB : ℕ} (C : LOCCCircuit nA nB outA outB) :
    C.deferredGates = C.deferredPrefix C.rounds le_rfl := by
  rfl

theorem LOCCCircuit.deferredPrefix_wellFormed {nA nB outA outB : ℕ}
    (C : LOCCCircuit nA nB outA outB) (r : ℕ) (hr : r ≤ C.rounds) :
    ∀ g ∈ C.deferredPrefix r hr, GateCode.WellFormed C.deferredWidth g := by
  induction r with
  | zero => intro g hg; cases hg
  | succ k ih =>
    intro g hg
    simp only [LOCCCircuit.deferredPrefix, List.mem_append] at hg
    rcases hg with (((hprev | hA) | hcopyA) | hB) | hcopyB
    · exact ih (by omega) g hprev
    · obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hA
      exact GateCode.WellFormed.remap C.aliceEmb (fun _ => rfl) (C.wfA ⟨k, by omega⟩ g₀ hg₀)
    · refine cnotCopy_wellFormed (by omega) ?_ g hcopyA
      dsimp only [LOCCCircuit.deferredWidth]
      have hmul : (2 * k + 1) * C.c ≤ 2 * C.rounds * C.c := Nat.mul_le_mul_right C.c (by omega)
      linarith
    · obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hB
      exact GateCode.WellFormed.remap C.bobEmb (fun _ => rfl) (C.wfB ⟨k, by omega⟩ g₀ hg₀)
    · refine cnotCopy_wellFormed (by omega) ?_ g hcopyB
      dsimp only [LOCCCircuit.deferredWidth]
      have hmul : (2 * k + 2) * C.c ≤ 2 * C.rounds * C.c := Nat.mul_le_mul_right C.c (by omega)
      linarith

theorem LOCCCircuit.deferredGates_wellFormed {nA nB outA outB : ℕ}
    (C : LOCCCircuit nA nB outA outB) :
    ∀ g ∈ C.deferredGates, GateCode.WellFormed C.deferredWidth g :=
  C.deferredPrefix_wellFormed C.rounds le_rfl

theorem LOCCCircuit.deferredGates_length_le {nA nB outA outB : ℕ}
    (C : LOCCCircuit nA nB outA outB) :
    C.deferredGates.length ≤ C.gateCount := by
  have hpref : ∀ (r : ℕ) (hr : r ≤ C.rounds),
      (C.deferredPrefix r hr).length =
        ∑ i : Fin r,
          ((C.gatesA ⟨i, by omega⟩).length + (C.gatesB ⟨i, by omega⟩).length + 2 * C.c) := by
    intro r
    induction r with
    | zero => intro _; simp [LOCCCircuit.deferredPrefix]
    | succ k ih =>
      intro hk
      simp only [LOCCCircuit.deferredPrefix, List.length_append, List.length_map, cnotCopy_length,
        ih (by omega), Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
      ring
  rw [LOCCCircuit.deferredGates, hpref C.rounds le_rfl, LOCCCircuit.gateCount_eq]
  have hsum_eq : ∑ i : Fin C.rounds,
      ((C.gatesA ⟨i, by omega⟩).length + (C.gatesB ⟨i, by omega⟩).length + 2 * C.c) =
      ∑ i : Fin C.rounds, ((C.gatesA i).length + (C.gatesB i).length + 2 * C.c) :=
    Finset.sum_congr rfl fun i _ => rfl
  rw [hsum_eq]
  omega

theorem LOCCCircuit.deferredWidth_le {nA nB outA outB : ℕ} (C : LOCCCircuit nA nB outA outB) :
    C.deferredWidth ≤ nA + nB + 2 * C.gateCount := by
  have h2rc : 2 * C.rounds * C.c ≤ C.gateCount := by
    rw [LOCCCircuit.gateCount_eq]
    have hsum : ∑ _i : Fin C.rounds, 2 * C.c ≤
        ∑ i : Fin C.rounds, ((C.gatesA i).length + (C.gatesB i).length + 2 * C.c) :=
      Finset.sum_le_sum fun _ _ => Nat.le_add_left _ _
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    have : C.rounds * (2 * C.c) = 2 * C.rounds * C.c := by ring
    omega
  dsimp only [LOCCCircuit.deferredWidth]
  rw [LOCCCircuit.gateCount_eq] at h2rc ⊢
  omega

/-- Extract Alice's `(A, A')` bits from a deferred-measurement basis state. -/
@[expose] def LOCCCircuit.extractAA {nA nB outA outB : ℕ} (C : LOCCCircuit nA nB outA outB)
    (y : Fin C.deferredWidth → Bool) : Fin (nA + C.tA) → Bool :=
  fun j => y (C.aliceEmb ⟨j, by omega⟩)

theorem LOCCCircuit.extractAA_apply {nA nB outA outB : ℕ} (C : LOCCCircuit nA nB outA outB)
    (y : Fin C.deferredWidth → Bool) (j : Fin (nA + C.tA)) :
    C.extractAA y j = y (C.aliceEmb ⟨j, by omega⟩) := by
  rfl

/-- Extract Bob's `(B, B')` bits from a deferred-measurement basis state. -/
@[expose] def LOCCCircuit.extractBB {nA nB outA outB : ℕ} (C : LOCCCircuit nA nB outA outB)
    (y : Fin C.deferredWidth → Bool) : Fin (nB + C.tB) → Bool :=
  fun j => y (C.bobEmb ⟨j, by omega⟩)

theorem LOCCCircuit.extractBB_apply {nA nB outA outB : ℕ} (C : LOCCCircuit nA nB outA outB)
    (y : Fin C.deferredWidth → Bool) (j : Fin (nB + C.tB)) :
    C.extractBB y j = y (C.bobEmb ⟨j, by omega⟩) := by
  rfl

/-- Extract communication register `C` bits from a deferred-measurement basis state. -/
@[expose] def LOCCCircuit.extractComm {nA nB outA outB : ℕ} (C : LOCCCircuit nA nB outA outB)
    (y : Fin C.deferredWidth → Bool) : Fin C.c → Bool :=
  fun j => y ⟨nA + nB + C.tA + C.tB + j, by dsimp [LOCCCircuit.deferredWidth]; omega⟩

theorem LOCCCircuit.extractComm_apply {nA nB outA outB : ℕ} (C : LOCCCircuit nA nB outA outB)
    (y : Fin C.deferredWidth → Bool) (j : Fin C.c) :
    C.extractComm y j =
      y ⟨nA + nB + C.tA + C.tB + j, by rw [LOCCCircuit.deferredWidth_eq]; omega⟩ := by
  rfl

/-- Extract the first `r` rounds' transcript from environment wires `E_{A,i}, E_{B,i}`. -/
@[expose] def LOCCCircuit.extractTranscript {nA nB outA outB : ℕ} (C : LOCCCircuit nA nB outA outB)
    (r : ℕ) (hr : r ≤ C.rounds) (y : Fin C.deferredWidth → Bool) : LOCCTranscript r C.c :=
  let baseE := nA + nB + C.tA + C.tB + C.c
  fun i =>
    (fun j => y ⟨baseE + 2 * (i : ℕ) * C.c + j, by
      dsimp only [LOCCCircuit.deferredWidth, baseE]
      have : (2 * (i : ℕ) + 1) * C.c ≤ 2 * C.rounds * C.c := Nat.mul_le_mul_right C.c (by omega)
      linarith [j.2]⟩,
     fun j => y ⟨baseE + (2 * (i : ℕ) + 1) * C.c + j, by
      dsimp only [LOCCCircuit.deferredWidth, baseE]
      have : (2 * (i : ℕ) + 2) * C.c ≤ 2 * C.rounds * C.c := Nat.mul_le_mul_right C.c (by omega)
      linarith [j.2]⟩)

theorem LOCCCircuit.extractTranscript_apply {nA nB outA outB : ℕ} (C : LOCCCircuit nA nB outA outB)
    (r : ℕ) (hr : r ≤ C.rounds) (y : Fin C.deferredWidth → Bool) (i : Fin r) :
    C.extractTranscript r hr y i =
      (fun j : Fin C.c => y ⟨nA + nB + C.tA + C.tB + C.c + 2 * (i : ℕ) * C.c + j, by
          rw [LOCCCircuit.deferredWidth_eq]
          have : (2 * (i : ℕ) + 1) * C.c ≤ 2 * C.rounds * C.c :=
            Nat.mul_le_mul_right C.c (by omega)
          linarith [j.2]⟩,
       fun j : Fin C.c => y ⟨nA + nB + C.tA + C.tB + C.c + (2 * (i : ℕ) + 1) * C.c + j, by
          rw [LOCCCircuit.deferredWidth_eq]
          have : (2 * (i : ℕ) + 2) * C.c ≤ 2 * C.rounds * C.c :=
            Nat.mul_le_mul_right C.c (by omega)
          linarith [j.2]⟩) := by
  rfl

/-- **Efficient family of LOCC maps** (Definition 2.2, `main.tex:250`): a family of LOCC circuits
whose total gate count (including ancilla creation and qubit measurements) is bounded by a
polynomial in the security parameter `λ`. -/
structure EfficientLOCCFamily (nA nB outA outB : ℕ → ℕ) where
  /-- The LOCC circuit `Γ^λ` at security parameter `λ`. -/
  circuits : ∀ lam : ℕ, LOCCCircuit (nA lam) (nB lam) (outA lam) (outB lam)
  poly_gateCount : ∃ p : Polynomial ℕ, ∀ lam : ℕ, (circuits lam).gateCount ≤ p.eval lam

end LOCCCircuit

end Papers.arxiv_2504_15025
