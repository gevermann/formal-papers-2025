module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sowmitra Das, "Measurement-Assisted
   Clifford Synthesis", arXiv:2511.19732, https://arxiv.org/abs/2511.19732. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_19732.Synthesis
public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Gate-Level Circuit Realization, Two-Qubit Gate Counts, and Bipartite Connectivity

Formalizes the gate-level `Cslib.Quantum.Circuit` realization of the measurement-assisted Clifford
synthesis circuit `A - CP_n - CP_1 - M_A - P_1`, its exact two-qubit gate counts, and its bipartite
ancilla-to-data connectivity (Abstract `main.tex:42`, Introduction `main.tex:56`, Construction
`main.tex:147-148`, Outlook `main.tex:438`) of Sowmitra Das, *"Measurement-Assisted Clifford
Synthesis"* (`arXiv:2511.19732`).

## Main definitions

* `Papers.arxiv_2511_19732.singlePauliGate`, `Papers.arxiv_2511_19732.ctrlSinglePauliGate`:
  1-qubit and controlled 2-qubit Pauli gates in `Cslib.Quantum.Gate`.
* `Papers.arxiv_2511_19732.registerEquiv`: canonical wire assignment mapping the `3n`-qubit
  circuit register `Fin (2 * n + n)` to `AncillaBasis (Fin n) × (Fin n → Bool)`.
* `Papers.arxiv_2511_19732.cpnCircuit`, `Papers.arxiv_2511_19732.cp1Circuit`: explicit
  gate-level `Cslib.Quantum.Circuit (2 * n + n)` implementations of Stages `CP_n` and `CP_1`.

## Main results

* `Papers.arxiv_2511_19732.cpnCircuit_matrix_eq`,
  `Papers.arxiv_2511_19732.cp1Circuit_matrix_eq`: exact unitary equivalence of the
  `Cslib.Quantum.Circuit` gate decompositions with `stageCPnOfTableau T` and `stageCP1 n`.
* `Papers.arxiv_2511_19732.synthesisCircuit_twoQubit_bipartite`: every 2-qubit gate has control
  in the ancilla register and target in the data register (Outlook `main.tex:438`).
* `Papers.arxiv_2511_19732.cpnCircuit_twoQubitCount_eq_weight`,
  `Papers.arxiv_2511_19732.cp1Circuit_twoQubitCount`,
  `Papers.arxiv_2511_19732.total_twoQubitCount_gt_weight`: Stage `CP_n` uses exactly
  `T.weight` two-qubit gates, while Stage `CP_1` adds `2n` two-qubit gates, giving total
  `T.weight + 2n > T.weight` for every `n ≥ 1`.
-/

public section

namespace Papers.arxiv_2511_19732

open Matrix Finset Cslib.Quantum Cslib.BitString
open scoped Kronecker

/-! ### Wire layout and single- and two-qubit Pauli gates in `Cslib.Quantum.Gate` -/

/-- Wire index of ancilla `a_{iz}` (`2 * i`) in the `(2 * n + n)`-qubit synthesis register. -/
def zAncWire {n : ℕ} (i : Fin n) : Fin (2 * n + n) :=
  ⟨2 * i.1, by omega⟩

/-- Wire index of ancilla `a_{ix}` (`2 * i + 1`) in the `(2 * n + n)`-qubit synthesis register. -/
def xAncWire {n : ℕ} (i : Fin n) : Fin (2 * n + n) :=
  ⟨2 * i.1 + 1, by omega⟩

/-- Wire index of data qubit `s_j` (`2 * n + j`) in the `(2 * n + n)`-qubit synthesis register. -/
def dataWire {n : ℕ} (j : Fin n) : Fin (2 * n + n) :=
  ⟨2 * n + j.1, by omega⟩

@[simp] theorem dataWire_val {n : ℕ} (j : Fin n) : (dataWire j).1 = 2 * n + j.1 := by rfl

/-- Wire index of ancilla `r : Fin (2 * n)` (`r = 2i` for `a_{iz}`, `r = 2i + 1` for `a_{ix}`). -/
def ancWire {n : ℕ} (r : Fin (2 * n)) : Fin (2 * n + n) :=
  ⟨r.1, by omega⟩

@[simp] theorem ancWire_val {n : ℕ} (r : Fin (2 * n)) : (ancWire r).1 = r.1 := by rfl

theorem ancWire_ne_dataWire {n : ℕ} (r : Fin (2 * n)) (j : Fin n) :
    ancWire r ≠ dataWire j := by
  intro h
  have := congrArg Fin.val h
  simp only [ancWire_val, dataWire_val] at this
  omega

/-- Equivalence identifying `Fin (2 * n + n) → Bool` with
`AncillaBasis (Fin n) × (Fin n → Bool)`. -/
def registerEquiv (n : ℕ) :
    (Fin (2 * n + n) → Bool) ≃ AncillaBasis (Fin n) × (Fin n → Bool) where
  toFun x :=
    ((fun i => x (zAncWire i), fun i => x (xAncWire i)), fun j => x (dataWire j))
  invFun p w :=
    if hw : w.1 < 2 * n then
      if w.1 % 2 = 0 then p.1.1 ⟨w.1 / 2, by omega⟩ else p.1.2 ⟨w.1 / 2, by omega⟩
    else
      p.2 ⟨w.1 - 2 * n, by omega⟩
  left_inv x := by
    funext w
    by_cases hw : w.1 < 2 * n
    · simp only [hw, ↓reduceDIte]
      by_cases he : w.1 % 2 = 0
      · simp only [he, ↓reduceIte, zAncWire]
        congr 1; exact Fin.ext (by dsimp; omega)
      · simp only [he, ↓reduceIte, xAncWire]
        congr 1; exact Fin.ext (by dsimp; omega)
    · simp only [hw, ↓reduceDIte, dataWire]
      congr 1; exact Fin.ext (by dsimp; omega)
  right_inv p := by
    ext i
    · have h1 : (zAncWire i).1 < 2 * n := by dsimp [zAncWire]; omega
      have h2 : (zAncWire i).1 % 2 = 0 := by dsimp [zAncWire]; omega
      simp only [h1, ↓reduceDIte, h2, ↓reduceIte]
      have hfi : (⟨(zAncWire i).1 / 2, by omega⟩ : Fin n) = i :=
        Fin.ext (by change (2 * i.1) / 2 = i.1; omega)
      exact congrArg p.1.1 hfi
    · have h1 : (xAncWire i).1 < 2 * n := by dsimp [xAncWire]; omega
      have h2 : (xAncWire i).1 % 2 ≠ 0 := by dsimp [xAncWire]; omega
      simp only [h1, ↓reduceDIte, h2, ↓reduceIte]
      have hfi : (⟨(xAncWire i).1 / 2, by omega⟩ : Fin n) = i :=
        Fin.ext (by change (2 * i.1 + 1) / 2 = i.1; omega)
      exact congrArg p.1.2 hfi
    · have h1 : ¬ (dataWire i).1 < 2 * n := by dsimp [dataWire]; omega
      simp only [h1, ↓reduceDIte]
      have hfi : (⟨(dataWire i).1 - 2 * n, by omega⟩ : Fin n) = i :=
        Fin.ext (by change (2 * n + i.1) - 2 * n = i.1; omega)
      exact congrArg p.2 hfi

/-- Single-qubit Pauli gate `P_u : Gate 1` for `u : Bool × Bool`, reindexing `singlePauli u`. -/
noncomputable def singlePauliGate (u : Bool × Bool) : Gate 1 :=
  ⟨(singlePauli u).submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool),
    Matrix.submatrix_equiv_mem_unitary.mpr (singlePauli_mem_unitaryGroup u)⟩

theorem singlePauliGate_apply (u : Bool × Bool) (y x : Fin 1 → Bool) :
    (singlePauliGate u : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      singlePauli u (y 0) (x 0) := by rfl

/-- Controlled two-qubit Pauli gate `Ctrl(P_u) : Gate 2`, built directly via
`Cslib.Quantum.Gate.controlled`. -/
noncomputable def ctrlSinglePauliGate (u : Bool × Bool) : Gate 2 :=
  Gate.controlled (singlePauliGate u)

/-- Wire embedding placing a 1-qubit gate on wire `q`. -/
def wireEmb1 {N : ℕ} (q : Fin N) : Fin 1 ↪ Fin N :=
  ⟨fun _ => q, fun i j _ => Subsingleton.elim i j⟩

@[simp] theorem wireEmb1_apply {N : ℕ} (q : Fin N) (a : Fin 1) : wireEmb1 q a = q := by rfl

/-- Wire embedding placing a 2-qubit gate on control wire `c` and target wire `t` (`c ≠ t`). -/
def wireEmb2 {N : ℕ} (c t : Fin N) (hct : c ≠ t) : Fin 2 ↪ Fin N :=
  ⟨fun i => if i = 0 then c else t, fun i j hij => by
    fin_cases i <;> fin_cases j <;> simp_all [Ne.symm hct]⟩

@[simp] theorem wireEmb2_zero {N : ℕ} (c t : Fin N) (hct : c ≠ t) :
    wireEmb2 c t hct 0 = c := by rfl

@[simp] theorem wireEmb2_one {N : ℕ} (c t : Fin N) (hct : c ≠ t) :
    wireEmb2 c t hct 1 = t := by rfl

/-- Placed single-qubit `Z` gate on ancilla wire `r` (implements the sign `-1` of a controlled
signed Pauli string). -/
noncomputable def placedAncZ {n : ℕ} (r : Fin (2 * n)) : PlacedGate (2 * n + n) :=
  ⟨1, Gate.pauliZ, wireEmb1 (ancWire r)⟩

@[simp] theorem placedAncZ_arity {n : ℕ} (r : Fin (2 * n)) : (placedAncZ r).arity = 1 := by rfl

theorem placedAncZ_wires_apply {n : ℕ} (r : Fin (2 * n)) (a : Fin (placedAncZ r).arity) :
    (placedAncZ r).wires a = ancWire r := by rfl

/-- Placed two-qubit controlled-Pauli gate `Ctrl_{r}(P_u)` with control on ancilla `r` and target
on data qubit `j`. -/
noncomputable def placedCtrlPauli {n : ℕ} (r : Fin (2 * n)) (j : Fin n) (u : Bool × Bool) :
    PlacedGate (2 * n + n) :=
  ⟨2, ctrlSinglePauliGate u, wireEmb2 (ancWire r) (dataWire j) (ancWire_ne_dataWire r j)⟩

@[simp] theorem placedCtrlPauli_arity {n : ℕ} (r : Fin (2 * n)) (j : Fin n) (u : Bool × Bool) :
    (placedCtrlPauli r j u).arity = 2 := by rfl

theorem placedCtrlPauli_wires_apply {n : ℕ} (r : Fin (2 * n)) (j : Fin n) (u : Bool × Bool)
    (a : Fin (placedCtrlPauli r j u).arity) :
    (placedCtrlPauli r j u).wires a = if a.1 = 0 then ancWire r else dataWire j := by
  rcases a with ⟨k, hk⟩
  change k < 2 at hk
  match k, hk with
  | 0, _ => rfl
  | 1, _ => rfl
  | k + 2, hk => omega

/-! ### Exact matrix action of ancilla-diagonal single-data-qubit circuits -/

/-- Read ancilla bit `r : Fin (2 * n)` from `a : AncillaBasis (Fin n)` (`2i ↦ a.1 i`,
`2i + 1 ↦ a.2 i`). -/
def ancBit {n : ℕ} (a : AncillaBasis (Fin n)) (r : Fin (2 * n)) : Bool :=
  if r.1 % 2 = 0 then a.1 ⟨r.1 / 2, by omega⟩ else a.2 ⟨r.1 / 2, by omega⟩

theorem ancBit_even {n : ℕ} (a : AncillaBasis (Fin n)) (i : Fin n) (h : 2 * i.1 < 2 * n) :
    ancBit a ⟨2 * i.1, h⟩ = a.1 i := by
  have he : (2 * i.1) % 2 = 0 := by omega
  simp [ancBit, he]

theorem ancBit_odd {n : ℕ} (a : AncillaBasis (Fin n)) (i : Fin n) (h : 2 * i.1 + 1 < 2 * n) :
    ancBit a ⟨2 * i.1 + 1, h⟩ = a.2 i := by
  have hd : (⟨(2 * i.1 + 1) / 2, by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
  simp [ancBit, hd]

theorem ancBit_registerEquiv {n : ℕ} (x : Fin (2 * n + n) → Bool) (r : Fin (2 * n)) :
    ancBit (registerEquiv n x).1 r = x (ancWire r) := by
  simp only [ancBit, registerEquiv, Equiv.coe_fn_mk]
  by_cases he : r.1 % 2 = 0
  · simp only [he, ↓reduceIte, zAncWire, ancWire]
    congr 1; exact Fin.ext (by dsimp; omega)
  · simp only [he, ↓reduceIte, xAncWire, ancWire]
    congr 1; exact Fin.ext (by dsimp; omega)

/-- Matrix on `AncillaBasis (Fin n) × (Fin n → Bool)` that is block-diagonal in the ancilla
register and acts as a tensor product of single-qubit operators `W a j` with global scalar
`φ a` on each block `a`. -/
def ancillaFactorMatrix {n : ℕ} (φ : AncillaBasis (Fin n) → ℂ)
    (W : AncillaBasis (Fin n) → Fin n → Matrix Bool Bool ℂ) :
    Matrix (AncillaBasis (Fin n) × (Fin n → Bool))
      (AncillaBasis (Fin n) × (Fin n → Bool)) ℂ :=
  fun p q => if p.1 = q.1 then φ p.1 * ∏ j : Fin n, W p.1 j (p.2 j) (q.2 j) else 0

theorem ancillaFactorMatrix_apply {n : ℕ} (φ : AncillaBasis (Fin n) → ℂ)
    (W : AncillaBasis (Fin n) → Fin n → Matrix Bool Bool ℂ)
    (p q : AncillaBasis (Fin n) × (Fin n → Bool)) :
    ancillaFactorMatrix φ W p q =
      if p.1 = q.1 then φ p.1 * ∏ j : Fin n, W p.1 j (p.2 j) (q.2 j) else 0 := by rfl

theorem ancillaFactorMatrix_one (n : ℕ) :
    ancillaFactorMatrix (fun _ : AncillaBasis (Fin n) => (1 : ℂ))
      (fun _ _ => (1 : Matrix Bool Bool ℂ)) = 1 := by
  ext ⟨a, y⟩ ⟨b, w⟩
  simp only [ancillaFactorMatrix, one_mul, Matrix.one_apply, Prod.mk.injEq]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte, true_and]
    by_cases hyw : y = w
    · subst hyw; simp
    · simp only [hyw, ↓reduceIte]
      have hex : ∃ j : Fin n, y j ≠ w j := by
        by_contra h; push Not at h; exact hyw (funext h)
      obtain ⟨j₀, hj₀⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])
  · simp [hab]

theorem ancillaFactorMatrix_mul {n : ℕ}
    (φ₁ φ₂ : AncillaBasis (Fin n) → ℂ)
    (W₁ W₂ : AncillaBasis (Fin n) → Fin n → Matrix Bool Bool ℂ) :
    ancillaFactorMatrix φ₁ W₁ * ancillaFactorMatrix φ₂ W₂ =
      ancillaFactorMatrix (fun a => φ₁ a * φ₂ a) (fun a j => W₁ a j * W₂ a j) := by
  ext ⟨a, y⟩ ⟨b, w⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, ancillaFactorMatrix]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single a]
    · have hterm : ∀ z : Fin n → Bool,
          ancillaFactorMatrix φ₁ W₁ (a, y) (a, z) * ancillaFactorMatrix φ₂ W₂ (a, z) (a, w) =
            (φ₁ a * φ₂ a) * ∏ j : Fin n, (W₁ a j (y j) (z j) * W₂ a j (z j) (w j)) := fun z => by
        simp only [ancillaFactorMatrix, ↓reduceIte, Finset.prod_mul_distrib]
        ring
      simp_rw [hterm, ← Finset.mul_sum]
      congr 1
      have hprod := (Fintype.prod_sum (fun (j : Fin n) (t : Bool) =>
        W₁ a j (y j) t * W₂ a j t (w j))).symm
      simpa [Matrix.mul_apply] using hprod
    · intro c _ hc
      refine Finset.sum_eq_zero fun z _ => ?_
      simp [ancillaFactorMatrix, Ne.symm hc]
    · simp
  · simp only [hab, ↓reduceIte]
    refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun z _ => ?_
    by_cases hac : a = c
    · subst hac; simp [ancillaFactorMatrix, hab]
    · simp [ancillaFactorMatrix, hac]

/-- Conjugating a `(2 * n + n)`-qubit circuit matrix into
`AncillaBasis (Fin n) × (Fin n → Bool)`. -/
noncomputable def reindexCircuitMatrix {n : ℕ} (C : Circuit (2 * n + n)) :
    Matrix (AncillaBasis (Fin n) × (Fin n → Bool))
      (AncillaBasis (Fin n) × (Fin n → Bool)) ℂ :=
  (Circuit.matrix C : Matrix _ _ ℂ).submatrix (registerEquiv n).symm (registerEquiv n).symm

theorem reindexCircuitMatrix_nil (n : ℕ) :
    reindexCircuitMatrix ([] : Circuit (2 * n + n)) = 1 := by
  simp [reindexCircuitMatrix, Matrix.submatrix_one_equiv]

theorem reindexCircuitMatrix_cons {n : ℕ} (g : PlacedGate (2 * n + n))
    (C : Circuit (2 * n + n)) :
    reindexCircuitMatrix (g :: C) =
      reindexCircuitMatrix C *
        ((g.matrix : Matrix _ _ ℂ).submatrix (registerEquiv n).symm (registerEquiv n).symm) := by
  simp [reindexCircuitMatrix, Matrix.submatrix_mul_equiv]

theorem reindexCircuitMatrix_append {n : ℕ} (C D : Circuit (2 * n + n)) :
    reindexCircuitMatrix (C ++ D) = reindexCircuitMatrix D * reindexCircuitMatrix C := by
  simp [reindexCircuitMatrix, Matrix.submatrix_mul_equiv]

/-- Exact action of `placedAncZ r` after reindexing: diagonal sign `(-1)^{a_r}` on ancillas. -/
theorem placedAncZ_reindexed {n : ℕ} (r : Fin (2 * n)) :
    ((placedAncZ r).matrix : Matrix _ _ ℂ).submatrix (registerEquiv n).symm
        (registerEquiv n).symm =
      ancillaFactorMatrix (fun a => (signVal (ancBit a r) : ℂ)) (fun _ _ => 1) := by
  ext ⟨a, y⟩ ⟨b, w⟩
  rw [Matrix.submatrix_apply, PlacedGate.matrix_apply, ancillaFactorMatrix]
  set x := (registerEquiv n).symm (b, w)
  set z := (registerEquiv n).symm (a, y)
  have hxz_iff :
      (∀ q : Fin (2 * n + n),
          (¬∃ i : Fin (placedAncZ r).arity, (placedAncZ r).wires i = q) → z q = x q) ∧
        z (ancWire r) = x (ancWire r) ↔ (a, y) = (b, w) := by
    constructor
    · rintro ⟨hoff, hon⟩
      have hzx : z = x := by
        funext q
        by_cases hq : q = ancWire r
        · exact hq ▸ hon
        · exact hoff q fun ⟨i, hi⟩ => hq (by rw [placedAncZ_wires_apply] at hi; exact hi.symm)
      exact (registerEquiv n).symm.injective hzx
    · rintro h
      have hzx : z = x := congrArg (registerEquiv n).symm h
      exact ⟨fun q _ => congrFun hzx q, congrFun hzx (ancWire r)⟩
  have hbit : z (ancWire r) = ancBit a r := by
    have h := ancBit_registerEquiv z r
    simpa [z] using h.symm
  have hgate :
      ((placedAncZ r).gate : Matrix (Fin (placedAncZ r).arity → Bool)
          (Fin (placedAncZ r).arity → Bool) ℂ) (z ∘ (placedAncZ r).wires)
          (x ∘ (placedAncZ r).wires) =
        if z (ancWire r) = x (ancWire r) then
          if z (ancWire r) = true then -1 else 1
        else 0 := by
    change (Gate.pauliZ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
      (z ∘ (placedAncZ r).wires) (x ∘ (placedAncZ r).wires) = _
    rw [Gate.pauliZ_apply]
    rfl
  rw [hgate]
  by_cases h1 : ∀ q : Fin (2 * n + n),
      (¬∃ i : Fin (placedAncZ r).arity, (placedAncZ r).wires i = q) → z q = x q
  · simp only [eq_true h1, ↓reduceIte]
    by_cases h2 : z (ancWire r) = x (ancWire r)
    · simp only [eq_true h2, ↓reduceIte]
      have hpair : (a, y) = (b, w) := hxz_iff.mp ⟨h1, h2⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      simp only [hbit, signVal, ↓reduceIte, Matrix.one_apply, Finset.prod_const_one, mul_one]
      cases ancBit a r <;> simp
    · simp only [eq_false h2, ↓reduceIte]
      have hne : (a, y) ≠ (b, w) := fun hp => h2 (hxz_iff.mpr hp).2
      by_cases hab : a = b
      · subst hab
        have hyw : y ≠ w := fun hy => hne (Prod.ext rfl hy)
        have hex : ∃ j : Fin n, y j ≠ w j := by
          by_contra h; push Not at h; exact hyw (funext h)
        obtain ⟨j₀, hj₀⟩ := hex
        simp only [↓reduceIte]
        rw [Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀]), mul_zero]
      · simp only [hab, ↓reduceIte]
  · simp only [eq_false h1, ↓reduceIte]
    have hne : (a, y) ≠ (b, w) := fun hp => h1 (hxz_iff.mpr hp).1
    by_cases hab : a = b
    · subst hab
      have hyw : y ≠ w := fun hy => hne (Prod.ext rfl hy)
      have hex : ∃ j : Fin n, y j ≠ w j := by
        by_contra h; push Not at h; exact hyw (funext h)
      obtain ⟨j₀, hj₀⟩ := hex
      simp only [↓reduceIte]
      rw [Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀]), mul_zero]
    · simp only [hab, ↓reduceIte]

/-- Exact action of `placedCtrlPauli r j u` after reindexing: diagonal in ancilla `a`, applies
`singlePauli u` on data qubit `j` iff `ancBit a r = true`, and identity on all other data qubits. -/
theorem placedCtrlPauli_reindexed {n : ℕ} (r : Fin (2 * n)) (j : Fin n) (u : Bool × Bool) :
    ((placedCtrlPauli r j u).matrix : Matrix _ _ ℂ).submatrix (registerEquiv n).symm
        (registerEquiv n).symm =
      ancillaFactorMatrix (fun _ => 1)
        (fun a k => if k = j then (if ancBit a r then singlePauli u else 1) else 1) := by
  ext ⟨a, y⟩ ⟨b, w⟩
  rw [Matrix.submatrix_apply, PlacedGate.matrix_apply, ancillaFactorMatrix]
  set x := (registerEquiv n).symm (b, w)
  set z := (registerEquiv n).symm (a, y)
  have hbit_z : z (ancWire r) = ancBit a r := by
    have h := ancBit_registerEquiv z r; simpa [z] using h.symm
  have hbit_x : x (ancWire r) = ancBit b r := by
    have h := ancBit_registerEquiv x r; simpa [x] using h.symm
  have hdata_z : ∀ k : Fin n, z (dataWire k) = y k := fun k => by
    have h := (registerEquiv n).apply_symm_apply (a, y)
    exact congrFun (congrArg Prod.snd h) k
  have hdata_x : ∀ k : Fin n, x (dataWire k) = w k := fun k => by
    have h := (registerEquiv n).apply_symm_apply (b, w)
    exact congrFun (congrArg Prod.snd h) k
  have hagree_iff :
      (∀ q : Fin (2 * n + n),
          (¬∃ i : Fin (placedCtrlPauli r j u).arity, (placedCtrlPauli r j u).wires i = q) →
            z q = x q) ∧
        z (ancWire r) = x (ancWire r) ↔
        a = b ∧ ∀ k : Fin n, k ≠ j → y k = w k := by
    constructor
    · rintro ⟨hoff, hon⟩
      have hzx_off : ∀ q : Fin (2 * n + n), q ≠ dataWire j → z q = x q := by
        intro q hqj
        by_cases hqr : q = ancWire r
        · exact hqr ▸ hon
        · exact hoff q fun ⟨i, hi⟩ => by
            rw [placedCtrlPauli_wires_apply] at hi
            split_ifs at hi
            · exact hqr hi.symm
            · exact hqj hi.symm
      refine ⟨?_, fun k hk => ?_⟩
      · have heq_a : (registerEquiv n z).1 = (registerEquiv n x).1 := by
          ext i
          · exact hzx_off (zAncWire i) fun h => by
              have hval := congrArg Fin.val h
              dsimp [zAncWire, dataWire] at hval; omega
          · exact hzx_off (xAncWire i) fun h => by
              have hval := congrArg Fin.val h
              dsimp [xAncWire, dataWire] at hval; omega
        simpa [z, x] using heq_a
      · rw [← hdata_z k, ← hdata_x k]
        exact hzx_off (dataWire k) fun h => by
          apply hk; apply Fin.ext
          have hval := congrArg Fin.val h
          dsimp [dataWire] at hval; omega
    · rintro ⟨rfl, hdata⟩
      have hzx_off : ∀ q : Fin (2 * n + n), q ≠ dataWire j → z q = x q := by
        intro q hqj
        by_cases hlt : q.1 < 2 * n
        · simp only [z, x, registerEquiv, Equiv.coe_fn_symm_mk, hlt, ↓reduceDIte]
        · have hk : (⟨q.1 - 2 * n, by omega⟩ : Fin n) ≠ j := by
            intro h; apply hqj; apply Fin.ext
            have hval := congrArg Fin.val h
            dsimp [dataWire] at hval ⊢; omega
          simp only [z, x, registerEquiv, Equiv.coe_fn_symm_mk, hlt, ↓reduceDIte]
          exact hdata _ hk
      refine ⟨fun q hq => hzx_off q fun h =>
          hq ⟨⟨1, by rw [placedCtrlPauli_arity]; omega⟩,
            by rw [placedCtrlPauli_wires_apply]; simp [h]⟩,
        hzx_off (ancWire r) (ancWire_ne_dataWire r j)⟩
  have hprod_eval : ∀ (c : AncillaBasis (Fin n)),
      (∏ k : Fin n, (if k = j then (if ancBit c r then singlePauli u else 1) else 1) (y k) (w k)) =
        if ∀ k : Fin n, k ≠ j → y k = w k then
          (if ancBit c r then singlePauli u else 1) (y j) (w j)
        else 0 := by
    intro c
    by_cases hall : ∀ k : Fin n, k ≠ j → y k = w k
    · simp only [eq_true hall, ↓reduceIte]
      rw [Finset.prod_eq_single j]
      · simp
      · intro k _ hk; simp [hk, Matrix.one_apply, hall k hk]
      · simp
    · simp only [eq_false hall, ↓reduceIte]
      push Not at hall
      obtain ⟨k₀, hk₀, hne⟩ := hall
      exact Finset.prod_eq_zero (Finset.mem_univ k₀) (by simp [hk₀, hne])
  have hgate :
      ((placedCtrlPauli r j u).gate : Matrix (Fin (placedCtrlPauli r j u).arity → Bool)
          (Fin (placedCtrlPauli r j u).arity → Bool) ℂ) (z ∘ (placedCtrlPauli r j u).wires)
          (x ∘ (placedCtrlPauli r j u).wires) =
        if z (ancWire r) = x (ancWire r) then
          if x (ancWire r) then singlePauli u (y j) (w j) else if y j = w j then 1 else 0
        else 0 := by
    let fz : Fin 2 → Bool := z ∘ (placedCtrlPauli r j u).wires
    let fx : Fin 2 → Bool := x ∘ (placedCtrlPauli r j u).wires
    change (Gate.controlled (singlePauliGate u) : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) fz fx = _
    rw [Gate.controlled_apply]
    have h0z : fz 0 = z (ancWire r) := rfl
    have h0x : fx 0 = x (ancWire r) := rfl
    have h1z : fz 1 = y j := hdata_z j
    have h1x : fx 1 = w j := hdata_x j
    rw [h0z, h0x, singlePauliGate_apply, h1z, h1x]
  rw [hgate]
  simp only [one_mul]
  by_cases hcond :
      (∀ q : Fin (2 * n + n),
          (¬∃ i : Fin (placedCtrlPauli r j u).arity, (placedCtrlPauli r j u).wires i = q) →
            z q = x q) ∧
        z (ancWire r) = x (ancWire r)
  · obtain ⟨h1, h2⟩ := hcond
    have hr := hagree_iff.mp ⟨h1, h2⟩
    rcases hr with ⟨rfl, hdata⟩
    simp only [eq_true h1, hbit_z, hbit_x, ↓reduceIte, hprod_eval a, eq_true hdata]
    cases ancBit a r <;> simp [Matrix.one_apply]
  · by_cases h1 : ∀ q : Fin (2 * n + n),
        (¬∃ i : Fin (placedCtrlPauli r j u).arity, (placedCtrlPauli r j u).wires i = q) →
          z q = x q
    · have h2 : z (ancWire r) ≠ x (ancWire r) := fun h2 => hcond ⟨h1, h2⟩
      simp only [eq_true h1, eq_false h2, ↓reduceIte]
      by_cases hab : a = b
      · subst hab; exact (h2 (by rw [hbit_z, hbit_x])).elim
      · simp only [hab, ↓reduceIte]
    · simp only [eq_false h1, ↓reduceIte]
      have hnot : ¬ (a = b ∧ ∀ k : Fin n, k ≠ j → y k = w k) := fun hr => h1 (hagree_iff.mpr hr).1
      by_cases hab : a = b
      · subst hab
        have hndata : ¬ ∀ k : Fin n, k ≠ j → y k = w k := fun hd => hnot ⟨rfl, hd⟩
        simp only [↓reduceIte, hprod_eval a, eq_false hndata]
      · simp only [hab, ↓reduceIte]

/-! ### Explicit gate-level circuits for `CP_n` and `CP_1` -/

/-- Sign bit of row `r : Fin (2 * n)` of a stabilizer tableau
(`2i ↦ zSign i`, `2i + 1 ↦ xSign i`). -/
def tableauRowSign {n : ℕ} (T : StabilizerTableau (Fin n)) (r : Fin (2 * n)) : Bool :=
  if r.1 % 2 = 0 then T.zSign ⟨r.1 / 2, by omega⟩ else T.xSign ⟨r.1 / 2, by omega⟩

/-- Local Pauli `(xBit, zBit)` at data qubit `j` in row `r : Fin (2 * n)` of tableau `T`. -/
def tableauEntry {n : ℕ} (T : StabilizerTableau (Fin n)) (r : Fin (2 * n)) (j : Fin n) :
    Bool × Bool :=
  if r.1 % 2 = 0 then
    (T.zRowX ⟨r.1 / 2, by omega⟩ j, T.zRowZ ⟨r.1 / 2, by omega⟩ j)
  else
    (T.xRowX ⟨r.1 / 2, by omega⟩ j, T.xRowZ ⟨r.1 / 2, by omega⟩ j)

theorem tableauEntry_eq_ite {n : ℕ} (T : StabilizerTableau (Fin n)) (r : Fin (2 * n)) (j : Fin n) :
    tableauEntry T r j =
      if r.1 % 2 = 0 then
        (T.zRowX ⟨r.1 / 2, by omega⟩ j, T.zRowZ ⟨r.1 / 2, by omega⟩ j)
      else
        (T.xRowX ⟨r.1 / 2, by omega⟩ j, T.xRowZ ⟨r.1 / 2, by omega⟩ j) := by rfl

/-- Gate-level decomposition of a single controlled signed Pauli string on row `r` of tableau `T`:
an ancilla `Z` gate on `r` if the sign bit is `true`, followed by one two-qubit controlled-Pauli
gate per non-identity entry `j` of row `r`. -/
noncomputable def cpnRowCircuit {n : ℕ} (T : StabilizerTableau (Fin n)) (r : Fin (2 * n)) :
    Circuit (2 * n + n) :=
  (if tableauRowSign T r then [placedAncZ r] else []) ++
    (List.finRange n).flatMap fun j =>
      let u := tableauEntry T r j
      if u.1 || u.2 then [placedCtrlPauli r j u] else []

theorem cpnRowCircuit_eq_append {n : ℕ} (T : StabilizerTableau (Fin n)) (r : Fin (2 * n)) :
    cpnRowCircuit T r =
      (if tableauRowSign T r then [placedAncZ r] else []) ++
        (List.finRange n).flatMap fun j =>
          let u := tableauEntry T r j
          if u.1 || u.2 then [placedCtrlPauli r j u] else [] := by rfl

/-- Gate-level circuit for Stage 2 (`CP_n`) built from tableau `T` (`main.tex:147`, Figure 1). -/
noncomputable def cpnCircuit {n : ℕ} (T : StabilizerTableau (Fin n)) : Circuit (2 * n + n) :=
  (List.finRange (2 * n)).flatMap (cpnRowCircuit T)

theorem cpnCircuit_eq_flatMap {n : ℕ} (T : StabilizerTableau (Fin n)) :
    cpnCircuit T = (List.finRange (2 * n)).flatMap (cpnRowCircuit T) := by rfl

/-- Gate-level circuit for Stage 3 (`CP_1`) (`main.tex:148`, Figure 1):
`Ctrl_{a_{nx}}(X_n), Ctrl_{a_{nz}}(Z_n), ..., Ctrl_{a_{1x}}(X_1), Ctrl_{a_{1z}}(Z_1)`. -/
noncomputable def cp1Circuit (n : ℕ) : Circuit (2 * n + n) :=
  (List.finRange n).reverse.flatMap fun i =>
    [placedCtrlPauli ⟨2 * i.1 + 1, by omega⟩ i (true, false),
      placedCtrlPauli ⟨2 * i.1, by omega⟩ i (false, true)]

theorem cp1Circuit_eq_flatMap (n : ℕ) :
    cp1Circuit n =
      (List.finRange n).reverse.flatMap fun i =>
        [placedCtrlPauli ⟨2 * i.1 + 1, by omega⟩ i (true, false),
          placedCtrlPauli ⟨2 * i.1, by omega⟩ i (false, true)] := by rfl

/-- Number of two-qubit (`arity = 2`) gates in a quantum circuit. -/
def twoQubitGateCount {N : ℕ} (C : Circuit N) : ℕ :=
  (C.filter fun g => decide (g.arity = 2)).length

/-- **Exact Stage `CP_n` two-qubit gate count** (Abstract `main.tex:42`, Intro `main.tex:56`):
the number of two-qubit gates in `cpnCircuit T` equals `T.weight`, the exact number of
non-identity entries in the stabilizer tableau `T`. -/
theorem cpnCircuit_twoQubitCount_eq_weight {n : ℕ} (T : StabilizerTableau (Fin n)) :
    twoQubitGateCount (cpnCircuit T) = T.weight := by
  have hrow : ∀ r : Fin (2 * n),
      twoQubitGateCount (cpnRowCircuit T r) =
        (Finset.univ.filter fun j : Fin n =>
          (tableauEntry T r j).1 || (tableauEntry T r j).2).card := by
    intro r
    have hsign : twoQubitGateCount (if tableauRowSign T r then [placedAncZ r] else []) = 0 := by
      cases tableauRowSign T r <;> rfl
    have htail : ∀ L : List (Fin n),
        twoQubitGateCount
            (L.flatMap fun j =>
              let u := tableauEntry T r j
              if u.1 || u.2 then [placedCtrlPauli r j u] else []) =
          (L.filter fun j => (tableauEntry T r j).1 || (tableauEntry T r j).2).length := by
      intro L
      induction L with
      | nil => rfl
      | cons j L ih =>
        simp only [List.flatMap_cons, twoQubitGateCount, List.filter_append, List.length_append,
          List.filter_cons]
        cases h : (tableauEntry T r j).1 || (tableauEntry T r j).2
        · simpa [twoQubitGateCount] using ih
        · have h1 : ([placedCtrlPauli r j (tableauEntry T r j)].filter
              fun g => decide (g.arity = 2)).length = 1 := rfl
          simp only [↓reduceIte, h1, List.length_cons]
          rw [add_comm 1]
          exact congrArg (· + 1) ih
    rw [cpnRowCircuit, twoQubitGateCount, List.filter_append, List.length_append]
    change twoQubitGateCount (if tableauRowSign T r then [placedAncZ r] else []) +
      twoQubitGateCount ((List.finRange n).flatMap _) = _
    rw [hsign, zero_add, htail]
    have hcard :
        ((List.finRange n).filter
            fun j => (tableauEntry T r j).1 || (tableauEntry T r j).2).length =
          (Finset.univ.filter fun j : Fin n =>
            (tableauEntry T r j).1 || (tableauEntry T r j).2).card := by
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
      congr 1; ext j; simp
    exact hcard
  have hflat : ∀ L : List (Fin (2 * n)),
      twoQubitGateCount (L.flatMap (cpnRowCircuit T)) =
        (L.map fun r => twoQubitGateCount (cpnRowCircuit T r)).sum := by
    intro L
    induction L with
    | nil => rfl
    | cons r L ih =>
      simp only [List.flatMap_cons, twoQubitGateCount, List.filter_append, List.length_append,
        List.map_cons, List.sum_cons]
      exact congrArg _ ih
  rw [cpnCircuit, hflat]
  have hsum_fin :
      ((List.finRange (2 * n)).map fun r => twoQubitGateCount (cpnRowCircuit T r)).sum =
        ∑ r : Fin (2 * n), twoQubitGateCount (cpnRowCircuit T r) := by
    rw [← Fin.sum_univ_def]
  rw [hsum_fin]
  simp_rw [hrow]
  rw [StabilizerTableau.weight_eq_sum]
  let e : Fin n ⊕ Fin n ≃ Fin (2 * n) :=
    { toFun := Sum.elim (fun i => ⟨2 * i.1, by omega⟩) (fun i => ⟨2 * i.1 + 1, by omega⟩)
      invFun := fun r =>
        if r.1 % 2 = 0 then Sum.inl ⟨r.1 / 2, by omega⟩ else Sum.inr ⟨r.1 / 2, by omega⟩
      left_inv := fun s => by
        cases s with
        | inl i =>
          simp only [Sum.elim_inl, Nat.mul_mod_right, ↓reduceIte]
          congr 1; exact Fin.ext (by dsimp; omega)
        | inr i =>
          have hne : (2 * i.1 + 1) % 2 ≠ 0 := by omega
          simp only [Sum.elim_inr, hne, ↓reduceIte]
          congr 1; exact Fin.ext (by dsimp; omega)
      right_inv := fun r => by
        by_cases he : r.1 % 2 = 0 <;> simp only [he, ↓reduceIte, Sum.elim_inl, Sum.elim_inr] <;>
          exact Fin.ext (by dsimp; omega) }
  rw [← e.sum_comp, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have heZ : (2 * i.1) % 2 = 0 := by omega
  have heX : (2 * i.1 + 1) % 2 ≠ 0 := by omega
  have hdZ : (⟨(2 * i.1) / 2, by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
  have hdX : (⟨(2 * i.1 + 1) / 2, by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
  simp only [e, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, tableauEntry, heZ, heX, ↓reduceIte,
    hdZ, hdX, pauliWeight_eq_card_filter]

/-- **Exact Stage `CP_1` two-qubit gate count**: `cp1Circuit n` uses exactly `2 * n` two-qubit
gates. -/
theorem cp1Circuit_twoQubitCount (n : ℕ) : twoQubitGateCount (cp1Circuit n) = 2 * n := by
  have hflat : ∀ L : List (Fin n),
      twoQubitGateCount
          (L.flatMap fun i =>
            [placedCtrlPauli ⟨2 * i.1 + 1, by omega⟩ i (true, false),
              placedCtrlPauli ⟨2 * i.1, by omega⟩ i (false, true)]) =
        2 * L.length := by
    intro L
    induction L with
    | nil => simp [twoQubitGateCount]
    | cons i L ih =>
      simp only [List.flatMap_cons, twoQubitGateCount, List.filter_append, List.length_append,
        List.length_cons]
      have h2 : ([placedCtrlPauli ⟨2 * i.1 + 1, by omega⟩ i (true, false),
          placedCtrlPauli ⟨2 * i.1, by omega⟩ i (false, true)].filter
          fun g => decide (g.arity = 2)).length = 2 := rfl
      rw [h2]
      change 2 + twoQubitGateCount _ = _
      rw [ih]; omega
  rw [cp1Circuit, hflat, List.length_reverse, List.length_finRange]

/-- **Total two-qubit gate count** of `CP_n ++ CP_1`: equals `T.weight + 2 * n`. -/
theorem total_twoQubitCount {n : ℕ} (T : StabilizerTableau (Fin n)) :
    twoQubitGateCount (cpnCircuit T ++ cp1Circuit n) = T.weight + 2 * n := by
  rw [twoQubitGateCount, List.filter_append, List.length_append]
  exact congrArg₂ (· + ·) (cpnCircuit_twoQubitCount_eq_weight T) (cp1Circuit_twoQubitCount n)

/-- **Formalization-note witness** (Abstract `main.tex:42`, Introduction `main.tex:56`):
for every `n ≥ 1` and every stabilizer tableau `T`, the total number of two-qubit gates in
`CP_n ++ CP_1` strictly exceeds `T.weight` by `2 * n` (the `2n` controlled single-qubit gates of
Stage `CP_1`). -/
theorem total_twoQubitCount_gt_weight {n : ℕ} (hn : 1 ≤ n) (T : StabilizerTableau (Fin n)) :
    T.weight < twoQubitGateCount (cpnCircuit T ++ cp1Circuit n) := by
  rw [total_twoQubitCount]
  omega

/-- **Exact bipartite ancilla-to-data connectivity** (Outlook `main.tex:438`):
every two-qubit gate in `cpnCircuit T ++ cp1Circuit n` has its control wire (`wires 0`) in the
ancilla register (`< 2 * n`) and its target wire (`wires 1`) in the data register (`≥ 2 * n`),
with zero intra-ancilla and zero intra-data two-qubit gates. -/
theorem synthesisCircuit_twoQubit_bipartite {n : ℕ} (T : StabilizerTableau (Fin n))
    (g : PlacedGate (2 * n + n)) (hg : g ∈ cpnCircuit T ++ cp1Circuit n) (h2 : g.arity = 2) :
    (g.wires ⟨0, by omega⟩).1 < 2 * n ∧ 2 * n ≤ (g.wires ⟨1, by omega⟩).1 := by
  rcases List.mem_append.mp hg with hcpn | hcp1
  · rw [cpnCircuit, List.mem_flatMap] at hcpn
    obtain ⟨r, _, hrow⟩ := hcpn
    rw [cpnRowCircuit, List.mem_append] at hrow
    rcases hrow with hsign | htail
    · by_cases hs : tableauRowSign T r
      · simp only [hs, ↓reduceIte, List.mem_singleton] at hsign
        subst hsign; simp [placedAncZ] at h2
      · simp [hs] at hsign
    · rw [List.mem_flatMap] at htail
      obtain ⟨j, _, hj⟩ := htail
      by_cases hu : (tableauEntry T r j).1 || (tableauEntry T r j).2
      · simp only [hu, ↓reduceIte, List.mem_singleton] at hj
        subst hj
        simp only [placedCtrlPauli_wires_apply, ancWire_val, dataWire_val, ↓reduceIte,
          show (1 : ℕ) ≠ 0 by decide]
        exact ⟨r.2, by omega⟩
      · simp [hu] at hj
  · rw [cp1Circuit, List.mem_flatMap] at hcp1
    obtain ⟨i, _, hi⟩ := hcp1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
      simp only [placedCtrlPauli_wires_apply, ancWire_val, dataWire_val, ↓reduceIte,
        show (1 : ℕ) ≠ 0 by decide] <;> omega

/-! ### Exact unitary equivalence of `cpnCircuit` and `cp1Circuit` -/

theorem cpnRowCircuit_reindexed {n : ℕ} (T : StabilizerTableau (Fin n)) (r : Fin (2 * n)) :
    reindexCircuitMatrix (cpnRowCircuit T r) =
      ancillaFactorMatrix
        (fun a => if ancBit a r then (signVal (tableauRowSign T r) : ℂ) else 1)
        (fun a j => if ancBit a r then singlePauli (tableauEntry T r j) else 1) := by
  have htail : ∀ L : List (Fin n), L.Nodup →
      reindexCircuitMatrix
          (L.flatMap fun j =>
            let u := tableauEntry T r j
            if u.1 || u.2 then [placedCtrlPauli r j u] else []) =
        ancillaFactorMatrix (fun _ => 1)
          (fun a k => if k ∈ L then
            (if ancBit a r then singlePauli (tableauEntry T r k) else 1) else 1) := by
    intro L hnd
    induction L with
    | nil =>
      simp only [List.flatMap_nil, reindexCircuitMatrix_nil, List.not_mem_nil, ↓reduceIte]
      exact (ancillaFactorMatrix_one n).symm
    | cons j L ih =>
      rw [List.nodup_cons] at hnd
      rcases hnd with ⟨hjL, hndL⟩
      rw [List.flatMap_cons, reindexCircuitMatrix_append, ih hndL]
      have hhead :
          reindexCircuitMatrix
              (if (tableauEntry T r j).1 || (tableauEntry T r j).2 then
                [placedCtrlPauli r j (tableauEntry T r j)] else []) =
            ancillaFactorMatrix (fun _ => 1)
              (fun a k => if k = j then
                (if ancBit a r then singlePauli (tableauEntry T r j) else 1) else 1) := by
        cases hu : (tableauEntry T r j).1 || (tableauEntry T r j).2
        · simp only [Bool.false_eq_true, ↓reduceIte, reindexCircuitMatrix_nil]
          have hI : singlePauli (tableauEntry T r j) = 1 := by
            rcases h : tableauEntry T r j with ⟨a, b⟩
            rw [h] at hu
            cases a <;> cases b <;> simp at hu ⊢
          rw [hI]
          have h1 : (fun (a : AncillaBasis (Fin n)) (k : Fin n) =>
              if k = j then (if ancBit a r then (1 : Matrix Bool Bool ℂ) else 1) else 1) =
              fun _ _ => 1 := by funext a k; split_ifs <;> rfl
          rw [h1, ancillaFactorMatrix_one]
        · simp only [↓reduceIte, reindexCircuitMatrix_cons, reindexCircuitMatrix_nil,
            Matrix.one_mul]
          exact placedCtrlPauli_reindexed r j (tableauEntry T r j)
      rw [hhead, ancillaFactorMatrix_mul]
      congr 1
      · funext a; simp
      · funext a k
        by_cases hkj : k = j
        · subst hkj; simp [hjL]
        · simp [hkj]
  have hsign :
      reindexCircuitMatrix (if tableauRowSign T r then [placedAncZ r] else []) =
        ancillaFactorMatrix
          (fun a => if ancBit a r then (signVal (tableauRowSign T r) : ℂ) else 1)
          (fun _ _ => 1) := by
    cases hs : tableauRowSign T r
    · simp only [Bool.false_eq_true, ↓reduceIte, reindexCircuitMatrix_nil, signVal_false,
        Complex.ofReal_one, ite_self]
      exact (ancillaFactorMatrix_one n).symm
    · simp only [↓reduceIte, reindexCircuitMatrix_cons, reindexCircuitMatrix_nil, Matrix.one_mul,
        signVal_true, Complex.ofReal_neg, Complex.ofReal_one]
      rw [placedAncZ_reindexed r]
      congr 1; funext a; cases ancBit a r <;> simp [signVal]
  rw [cpnRowCircuit, reindexCircuitMatrix_append, htail (List.finRange n) (List.nodup_finRange n),
    hsign, ancillaFactorMatrix_mul]
  congr 1
  · funext a; simp
  · funext a k; simp

private theorem cpnRowCircuit_eq_ctrlOp {n : ℕ} (T : StabilizerTableau (Fin n)) (i : Fin n) :
    reindexCircuitMatrix (cpnRowCircuit T ⟨2 * i.1, by omega⟩) =
        ctrlOp (fun a => a.1 i) (T.zRowOp i) ∧
      reindexCircuitMatrix (cpnRowCircuit T ⟨2 * i.1 + 1, by omega⟩) =
        ctrlOp (fun a => a.2 i) (T.xRowOp i) := by
  have heZ : (2 * i.1) % 2 = 0 := by omega
  have heX : (2 * i.1 + 1) % 2 ≠ 0 := by omega
  have hdZ : (⟨(2 * i.1) / 2, by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
  have hdX : (⟨(2 * i.1 + 1) / 2, by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
  constructor
  · rw [cpnRowCircuit_reindexed]
    ext ⟨a, y⟩ ⟨b, w⟩
    simp only [ancillaFactorMatrix, ctrlOp_apply, ancBit, tableauRowSign, tableauEntry,
      heZ, hdZ, ↓reduceIte]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte]
      by_cases ha : a.1 i
      · simp only [ha, ↓reduceIte, StabilizerTableau.zRowOp_eq_smul,
          Matrix.smul_apply, smul_eq_mul, hermPauliString_apply_eq_prod]
      · simp only [ha, Bool.false_eq_true, ↓reduceIte, one_mul]
        have h1 := congrFun (congrFun (ancillaFactorMatrix_one n) (a, y)) (a, w)
        simp only [ancillaFactorMatrix, Matrix.one_apply, Prod.mk.injEq, true_and, one_mul,
          ↓reduceIte] at h1
        simpa [Matrix.one_apply] using h1
    · simp [hab]
  · rw [cpnRowCircuit_reindexed]
    ext ⟨a, y⟩ ⟨b, w⟩
    simp only [ancillaFactorMatrix, ctrlOp_apply, ancBit, tableauRowSign, tableauEntry,
      heX, hdX, ↓reduceIte]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte]
      by_cases ha : a.2 i
      · simp only [ha, ↓reduceIte, StabilizerTableau.xRowOp_eq_smul,
          Matrix.smul_apply, smul_eq_mul, hermPauliString_apply_eq_prod]
      · simp only [ha, Bool.false_eq_true, ↓reduceIte, one_mul]
        have h1 := congrFun (congrFun (ancillaFactorMatrix_one n) (a, y)) (a, w)
        simp only [ancillaFactorMatrix, Matrix.one_apply, Prod.mk.injEq, true_and, one_mul,
          ↓reduceIte] at h1
        simpa [Matrix.one_apply] using h1
    · simp [hab]

/-- **Exact gate-level equivalence for Stage `CP_n`**: `cpnCircuit T` realizes `stageCPnOfTableau T`
identically after wire reindexing. -/
theorem cpnCircuit_matrix_eq {n : ℕ} (T : StabilizerTableau (Fin n)) :
    reindexCircuitMatrix (cpnCircuit T) = stageCPnOfTableau T := by
  have hfold : ∀ L : List (Fin n),
      ∀ (C₀ : Circuit (2 * n + n)),
        reindexCircuitMatrix
            (C₀ ++ L.flatMap fun i =>
              cpnRowCircuit T ⟨2 * i.1, by omega⟩ ++ cpnRowCircuit T ⟨2 * i.1 + 1, by omega⟩) =
          L.foldl
            (fun acc i =>
              ctrlOp (fun a => a.2 i) (T.xRowOp i) *
                ctrlOp (fun a => a.1 i) (T.zRowOp i) * acc)
            (reindexCircuitMatrix C₀) := by
    intro L
    induction L with
    | nil => intro C₀; simp
    | cons i L ih =>
      intro C₀
      rw [List.flatMap_cons, ← List.append_assoc, ih, List.foldl_cons]
      congr 1
      rw [reindexCircuitMatrix_append, reindexCircuitMatrix_append,
        (cpnRowCircuit_eq_ctrlOp T i).1, (cpnRowCircuit_eq_ctrlOp T i).2, Matrix.mul_assoc]
  have hlist :
      (List.finRange (2 * n)).flatMap (cpnRowCircuit T) =
        (List.finRange n).flatMap fun i =>
          cpnRowCircuit T ⟨2 * i.1, by omega⟩ ++ cpnRowCircuit T ⟨2 * i.1 + 1, by omega⟩ := by
    let rowOrNil : ℕ → Circuit (2 * n + n) :=
      fun r => if h : r < 2 * n then cpnRowCircuit T ⟨r, h⟩ else []
    have hmap1 : ∀ m : ℕ, (f : Fin m → Circuit (2 * n + n)) →
        (List.finRange m).flatMap f =
          (List.range m).flatMap fun r => if h : r < m then f ⟨r, h⟩ else [] := by
      intro m f
      have hfm : (List.finRange m).map f =
          (List.range m).map fun r => if h : r < m then f ⟨r, h⟩ else [] := by
        apply List.ext_getElem
        · simp
        · intro j hj1 hj2
          simp only [List.getElem_map, List.getElem_finRange, List.getElem_range]
          have hjm : j < m := by simpa using hj1
          simp [hjm]
      rw [List.flatMap_def, List.flatMap_def, hfm]
    have hgen : ∀ k : ℕ,
        (List.range (2 * k)).flatMap rowOrNil =
          (List.range k).flatMap fun i => rowOrNil (2 * i) ++ rowOrNil (2 * i + 1) := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, List.range_succ,
          List.range_succ (n := 2 * k), List.range_succ (n := k)]
        simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.append_assoc, ih]
    rw [hmap1 (2 * n) (cpnRowCircuit T), hmap1 n, hgen n]
    refine List.flatMap_congr fun i hi => ?_
    have hin : i < n := List.mem_range.mp hi
    have h2i : 2 * i < 2 * n := by omega
    have h2i1 : 2 * i + 1 < 2 * n := by omega
    simp [rowOrNil, hin, h2i, h2i1]
  have h1 := hfold (List.finRange n) []
  rw [List.nil_append, reindexCircuitMatrix_nil] at h1
  rw [cpnCircuit, hlist, h1, stageCPnOfTableau_eq_foldl]

/-- **Exact gate-level equivalence for Stage `CP_1`**: `cp1Circuit n` realizes `stageCP1 n`
identically after wire reindexing. -/
theorem cp1Circuit_matrix_eq (n : ℕ) :
    reindexCircuitMatrix (cp1Circuit n) = stageCP1 n := by
  have hpair : ∀ i : Fin n,
      reindexCircuitMatrix
          [placedCtrlPauli ⟨2 * i.1 + 1, by omega⟩ i (true, false),
            placedCtrlPauli ⟨2 * i.1, by omega⟩ i (false, true)] =
        ctrlOp (fun a => a.1 i) (siteZ i) * ctrlOp (fun a => a.2 i) (siteX i) := by
    intro i
    have heZ : (2 * i.1) % 2 = 0 := by omega
    have heX : (2 * i.1 + 1) % 2 ≠ 0 := by omega
    have hdZ : (⟨(2 * i.1) / 2, by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
    have hdX : (⟨(2 * i.1 + 1) / 2, by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
    rw [reindexCircuitMatrix_cons, reindexCircuitMatrix_cons, reindexCircuitMatrix_nil,
      Matrix.one_mul, placedCtrlPauli_reindexed, placedCtrlPauli_reindexed]
    congr 1
    · ext ⟨a, y⟩ ⟨b, w⟩
      simp only [ancillaFactorMatrix, ctrlOp_apply, ancBit, heZ, hdZ, ↓reduceIte, one_mul]
      by_cases hab : a = b
      · subst hab
        simp only [↓reduceIte]
        by_cases ha : a.1 i
        · simp only [ha, ↓reduceIte, siteZ_eq_hermPauliString, hermPauliString_apply_eq_prod]
          refine Finset.prod_congr rfl fun k _ => ?_
          by_cases hki : k = i
          · subst hki
            simp [Pi.single_eq_same, show (0 : Bool) = false from rfl]
          · simp [hki, show (0 : Bool) = false from rfl]
        · simp only [ha, Bool.false_eq_true, ↓reduceIte, ite_self]
          have h1 := congrFun (congrFun (ancillaFactorMatrix_one n) (a, y)) (a, w)
          simp only [ancillaFactorMatrix, Matrix.one_apply, Prod.mk.injEq, true_and, one_mul,
            ↓reduceIte] at h1
          simpa [Matrix.one_apply] using h1
      · simp [hab]
    · ext ⟨a, y⟩ ⟨b, w⟩
      simp only [ancillaFactorMatrix, ctrlOp_apply, ancBit, heX, hdX, ↓reduceIte, one_mul]
      by_cases hab : a = b
      · subst hab
        simp only [↓reduceIte]
        by_cases ha : a.2 i
        · simp only [ha, ↓reduceIte, siteX_eq_hermPauliString, hermPauliString_apply_eq_prod]
          refine Finset.prod_congr rfl fun k _ => ?_
          by_cases hki : k = i
          · subst hki
            simp [Pi.single_eq_same, show (0 : Bool) = false from rfl]
          · simp [hki, show (0 : Bool) = false from rfl]
        · simp only [ha, Bool.false_eq_true, ↓reduceIte, ite_self]
          have h1 := congrFun (congrFun (ancillaFactorMatrix_one n) (a, y)) (a, w)
          simp only [ancillaFactorMatrix, Matrix.one_apply, Prod.mk.injEq, true_and, one_mul,
            ↓reduceIte] at h1
          simpa [Matrix.one_apply] using h1
      · simp [hab]
  have hrev : ∀ L : List (Fin n),
      reindexCircuitMatrix
          (L.reverse.flatMap fun i =>
            [placedCtrlPauli ⟨2 * i.1 + 1, by omega⟩ i (true, false),
              placedCtrlPauli ⟨2 * i.1, by omega⟩ i (false, true)]) =
        seqCtrlPairsRev L := by
    intro L
    induction L with
    | nil => simp [seqCtrlPairsRev_nil, reindexCircuitMatrix_nil]
    | cons i L ih =>
      rw [List.reverse_cons, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, reindexCircuitMatrix_append, ih, hpair i, seqCtrlPairsRev_cons]
  rw [cp1Circuit_eq_flatMap, stageCP1_eq_seqCtrlPairsRev]
  exact hrev (List.finRange n)

end Papers.arxiv_2511_19732

